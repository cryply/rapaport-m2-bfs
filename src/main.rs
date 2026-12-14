// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Boris Ivanov <boris@borisivanov.com>

// Disk-backed layered BFS on the Rapaport M2 quotient with r identical
// highest labels. The state space is cut into C(n,r) chunks by the positions
// of the repeated label; each chunk holds k! arrangements of the k = n-r
// distinct labels. Every generator maps a whole chunk onto one chunk, so a
// destination chunk of layer d+1 is built from at most three source chunks of
// layer d, minus the same chunk in layers d and d-1. Only three layers are
// kept on disk. The run can be resumed after an interruption.
//
// usage: m2disk <n> <r> <dir> <threads>
//        m2disk dump <n> <r> <dir> <d>
use std::env;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

struct Space {
    n: usize,
    r: usize,
    k: usize,
    kfact: u64,
    fact: Vec<u64>,
    binom: Vec<Vec<u64>>,
    gens: [Vec<usize>; 3],
}

impl Space {
    fn new(n: usize, r: usize) -> Space {
        let k = n - r;
        let mut fact = vec![1u64; k + 1];
        for i in 1..=k {
            fact[i] = fact[i - 1] * i as u64;
        }
        let mut binom = vec![vec![0u64; r + 2]; n + 1];
        for i in 0..=n {
            binom[i][0] = 1;
            for j in 1..=(r + 1).min(i) {
                binom[i][j] = binom[i - 1][j - 1] + if j <= i - 1 { binom[i - 1][j] } else { 0 };
            }
        }
        let mut s: Vec<usize> = (0..n).collect();
        s.swap(0, 1);
        let mut i_gen: Vec<usize> = (0..n).collect();
        let mut i = 0;
        while i + 1 < n {
            i_gen.swap(i, i + 1);
            i += 2;
        }
        let mut k_gen: Vec<usize> = (0..n).collect();
        let mut i = 1;
        while i + 1 < n {
            k_gen.swap(i, i + 1);
            i += 2;
        }
        Space { n, r, k, kfact: fact[k], fact, binom, gens: [s, i_gen, k_gen] }
    }

    fn chunks(&self) -> usize {
        self.binom[self.n][self.r] as usize
    }

    fn mask_of(&self, chunk: usize) -> u32 {
        let mut c = chunk as u64;
        let mut mask = 0u32;
        let mut top = self.n;
        for i in (1..=self.r).rev() {
            let mut p = top - 1;
            while self.binom[p][i] > c {
                p -= 1;
            }
            c -= self.binom[p][i];
            mask |= 1 << p;
            top = p;
        }
        mask
    }

    fn chunk_of(&self, mask: u32) -> usize {
        let mut c = 0u64;
        let mut seen = 0usize;
        for pos in 0..self.n {
            if mask & (1 << pos) != 0 {
                seen += 1;
                c += self.binom[pos][seen];
            }
        }
        c as usize
    }

    fn map_mask(&self, mask: u32, g: usize) -> u32 {
        let mut out = 0u32;
        for pos in 0..self.n {
            if mask & (1 << pos) != 0 {
                out |= 1 << self.gens[g][pos];
            }
        }
        out
    }

    // For destination mask and generator g: slot j of the destination
    // sequence takes the label from slot sigma[j] of the source sequence.
    fn sigma(&self, dst_mask: u32, g: usize) -> Vec<u8> {
        let src_mask = self.map_mask(dst_mask, g);
        let mut src_slot = vec![0u8; self.n];
        let mut slot = 0u8;
        for pos in 0..self.n {
            if src_mask & (1 << pos) == 0 {
                src_slot[pos] = slot;
                slot += 1;
            }
        }
        let mut out = Vec::with_capacity(self.k);
        for pos in 0..self.n {
            if dst_mask & (1 << pos) == 0 {
                out.push(src_slot[self.gens[g][pos]]);
            }
        }
        out
    }

    fn unrank(&self, mut p: u64, seq: &mut [u8]) {
        let mut avail: [u8; 32] = [0; 32];
        for i in 0..self.k {
            avail[i] = i as u8;
        }
        let mut left = self.k;
        for i in 0..self.k {
            let f = self.fact[left - 1];
            let q = (p / f) as usize;
            p %= f;
            seq[i] = avail[q];
            for j in q..left - 1 {
                avail[j] = avail[j + 1];
            }
            left -= 1;
        }
    }

    fn rank(&self, seq: &[u8]) -> u64 {
        let mut used = 0u32;
        let mut p = 0u64;
        for i in 0..self.k {
            let bit = 1u32 << seq[i];
            let smaller = seq[i] as u32 - (used & (bit - 1)).count_ones();
            p += smaller as u64 * self.fact[self.k - 1 - i];
            used |= bit;
        }
        p
    }
}

fn layer_dir(root: &Path, d: usize) -> PathBuf {
    root.join(format!("L{:04}", d))
}

fn chunk_path(root: &Path, d: usize, chunk: usize) -> PathBuf {
    layer_dir(root, d).join(format!("c{:06}.bin", chunk))
}

// File format: byte 0 is a tag. Tag 0: raw bitmap. Tag 1: LEB128 gaps
// between consecutive set offsets (first gap counted from -1).
fn for_each_member<F: FnMut(u64)>(path: &Path, mut f: F) -> bool {
    let data = match fs::read(path) {
        Ok(d) => d,
        Err(_) => return false,
    };
    if data.is_empty() {
        return false;
    }
    if data[0] == 0 {
        for (i, &byte) in data[1..].iter().enumerate() {
            let mut b = byte;
            while b != 0 {
                let t = b.trailing_zeros() as u64;
                b &= b - 1;
                f(i as u64 * 8 + t);
            }
        }
    } else {
        let mut pos: i64 = -1;
        let mut i = 1;
        while i < data.len() {
            let mut v = 0u64;
            let mut shift = 0;
            loop {
                let b = data[i];
                i += 1;
                v |= ((b & 0x7f) as u64) << shift;
                if b & 0x80 == 0 {
                    break;
                }
                shift += 7;
            }
            pos += v as i64;
            f(pos as u64);
        }
    }
    true
}

fn write_chunk(path: &Path, bm: &[u64], count: u64, kfact: u64) -> u64 {
    let raw_len = ((kfact + 7) / 8) as usize;
    let mut out: Vec<u8> = Vec::new();
    if count as usize * 2 >= raw_len {
        out.push(0);
        for w in bm {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.truncate(1 + raw_len);
    } else {
        out.push(1);
        let mut prev: i64 = -1;
        'outer: for (wi, &word) in bm.iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let t = w.trailing_zeros() as i64;
                w &= w - 1;
                let pos = wi as i64 * 64 + t;
                let mut v = (pos - prev) as u64;
                prev = pos;
                loop {
                    let b = (v & 0x7f) as u8;
                    v >>= 7;
                    if v == 0 {
                        out.push(b);
                        break;
                    }
                    out.push(b | 0x80);
                }
                if out.len() > raw_len {
                    out.clear();
                    out.push(0);
                    for w2 in bm {
                        out.extend_from_slice(&w2.to_le_bytes());
                    }
                    out.truncate(1 + raw_len);
                    break 'outer;
                }
            }
        }
    }
    let tmp = path.with_extension("tmp");
    let mut fh = fs::File::create(&tmp).unwrap();
    fh.write_all(&out).unwrap();
    drop(fh);
    fs::rename(&tmp, path).unwrap();
    out.len() as u64
}

fn build_chunk(sp: &Space, root: &Path, d: usize, dst: usize, bm: &mut [u64]) -> (u64, u64) {
    for w in bm.iter_mut() {
        *w = 0;
    }
    let dst_mask = sp.mask_of(dst);
    let mut seq = vec![0u8; sp.k];
    let mut img = vec![0u8; sp.k];
    let mut any = false;
    for g in 0..3 {
        let src = sp.chunk_of(sp.map_mask(dst_mask, g));
        let sigma = sp.sigma(dst_mask, g);
        let hit = for_each_member(&chunk_path(root, d, src), |p| {
            sp.unrank(p, &mut seq);
            for j in 0..sp.k {
                img[j] = seq[sigma[j] as usize];
            }
            let q = sp.rank(&img);
            bm[(q / 64) as usize] |= 1u64 << (q % 64);
        });
        any |= hit;
    }
    if !any {
        return (0, 0);
    }
    for_each_member(&chunk_path(root, d, dst), |p| {
        bm[(p / 64) as usize] &= !(1u64 << (p % 64));
    });
    if d > 0 {
        for_each_member(&chunk_path(root, d - 1, dst), |p| {
            bm[(p / 64) as usize] &= !(1u64 << (p % 64));
        });
    }
    let count: u64 = bm.iter().map(|w| w.count_ones() as u64).sum();
    if count == 0 {
        return (0, 0);
    }
    let bytes = write_chunk(&chunk_path(root, d + 1, dst), bm, count, sp.kfact);
    (count, bytes)
}

fn label_char(x: u8) -> char {
    if x < 10 {
        (b'0' + x) as char
    } else {
        (b'a' + x - 10) as char
    }
}

fn state_string(sp: &Space, chunk: usize, p: u64) -> String {
    let mask = sp.mask_of(chunk);
    let mut seq = vec![0u8; sp.k];
    sp.unrank(p, &mut seq);
    let mut s = String::new();
    let mut j = 0;
    for pos in 0..sp.n {
        if mask & (1 << pos) != 0 {
            s.push(label_char(sp.k as u8));
        } else {
            s.push(label_char(seq[j]));
            j += 1;
        }
    }
    s
}

fn main() {
    let a: Vec<String> = env::args().collect();
    if a.len() < 5 || (a[1] == "dump" && a.len() < 6) {
        eprintln!("usage: m2disk <n> <r> <dir> <threads> | m2disk dump <n> <r> <dir> <d>");
        std::process::exit(2);
    }
    if a[1] == "dump" {
        // m2disk dump <n> <r> <dir> <d>: print every state of layer d.
        let n: usize = a[2].parse().unwrap();
        let r: usize = a[3].parse().unwrap();
        let root = PathBuf::from(&a[4]);
        let d: usize = a[5].parse().unwrap();
        let sp = Space::new(n, r);
        let out = std::io::stdout();
        let mut w = std::io::BufWriter::new(out.lock());
        for chunk in 0..sp.chunks() {
            for_each_member(&chunk_path(&root, d, chunk), |p| {
                writeln!(w, "{}", state_string(&sp, chunk, p)).unwrap();
            });
        }
        return;
    }
    let n: usize = a[1].parse().unwrap();
    let r: usize = a[2].parse().unwrap();
    let root = PathBuf::from(&a[3]);
    let threads: usize = a[4].parse().unwrap();
    let sp = Space::new(n, r);
    let nchunks = sp.chunks();
    let total = nchunks as u64 * sp.kfact;
    let words = ((sp.kfact + 63) / 64) as usize;
    fs::create_dir_all(&root).unwrap();
    let log_path = root.join("layers.log");

    // Resume: every completed layer has one line "d count bytes secs".
    let mut layers: Vec<u64> = Vec::new();
    if let Ok(text) = fs::read_to_string(&log_path) {
        for line in text.lines() {
            let t: Vec<&str> = line.split_whitespace().collect();
            if t.len() >= 2 {
                layers.push(t[1].parse().unwrap());
            }
        }
    }
    if layers.is_empty() {
        let mut arr_mask = 0u32;
        for pos in sp.k..n {
            arr_mask |= 1 << pos;
        }
        let c0 = sp.chunk_of(arr_mask);
        let _ = fs::remove_dir_all(layer_dir(&root, 0));
        fs::create_dir_all(layer_dir(&root, 0)).unwrap();
        let mut bm = vec![0u64; words];
        bm[0] = 1;
        let bytes = write_chunk(&chunk_path(&root, 0, c0), &bm, 1, sp.kfact);
        fs::write(&log_path, format!("0 1 {} 0.0\n", bytes)).unwrap();
        layers.push(1);
    } else {
        println!("resuming after layer {}", layers.len() - 1);
    }

    let start = Instant::now();
    loop {
        let d = layers.len() - 1;
        let next_dir = layer_dir(&root, d + 1);
        let _ = fs::remove_dir_all(&next_dir);
        fs::create_dir_all(&next_dir).unwrap();
        let t0 = Instant::now();
        let cursor = AtomicUsize::new(0);
        let count = AtomicU64::new(0);
        let bytes = AtomicU64::new(0);
        thread::scope(|s| {
            for _ in 0..threads {
                let (sp, root, cursor, count, bytes) = (&sp, &root, &cursor, &count, &bytes);
                s.spawn(move || {
                    let mut bm = vec![0u64; words];
                    loop {
                        let dst = cursor.fetch_add(1, Ordering::Relaxed);
                        if dst >= nchunks {
                            break;
                        }
                        let (c, b) = build_chunk(sp, root, d, dst, &mut bm);
                        count.fetch_add(c, Ordering::Relaxed);
                        bytes.fetch_add(b, Ordering::Relaxed);
                    }
                });
            }
        });
        let cnt = count.load(Ordering::Relaxed);
        if cnt == 0 {
            let _ = fs::remove_dir_all(&next_dir);
            break;
        }
        let mut log = fs::OpenOptions::new().append(true).open(&log_path).unwrap();
        writeln!(log, "{} {} {} {:.1}", d + 1, cnt, bytes.load(Ordering::Relaxed), t0.elapsed().as_secs_f64()).unwrap();
        drop(log);
        layers.push(cnt);
        if d >= 1 {
            let _ = fs::remove_dir_all(layer_dir(&root, d - 1));
        }
    }

    let reached: u64 = layers.iter().sum();
    let ecc = layers.len() - 1;
    println!(
        "n={} r={} states={} reached={} complete={} eccentricity={} farthest={} secs={:.1}",
        n, r, total, reached, reached == total, ecc, layers[ecc], start.elapsed().as_secs_f64()
    );
    let mut shown = 0;
    for chunk in 0..nchunks {
        for_each_member(&chunk_path(&root, ecc, chunk), |p| {
            if shown < 40 {
                println!("farthest {}", state_string(&sp, chunk, p));
                shown += 1;
            }
        });
    }
}
