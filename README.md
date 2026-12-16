# rapaport-m2-bfs

Exact breadth-first search on the Rapaport M2 Cayley graph with repeated
labels, with the layers kept on disk instead of in memory.

## Background

This program was written for the CayleyPy project, which studies diameters
and growth of Cayley graphs, and in particular for its Rapaport M2 effort:

https://rooms.dlgt.io/cayleypy-rapaportm2-solve-math-mystery-from-1959-926b

The problem statement and the state notation come from that project. The
code here is an independent implementation and contains no code from it.
Results computed with this program are published by the project, not in this
repository.

## The problem

Take a row of n tiles and three moves, each of which is an involution on
positions 0..n-1:

- S swaps positions 0 and 1;
- I swaps the pairs (0 1), (2 3), (4 5), ...;
- K swaps the pairs (1 2), (3 4), (5 6), ...

Every move costs 1. With n distinct tiles this is the Cayley graph of the
symmetric group S_n under the generators S, I, K.

This program handles the variant where the r highest tiles are identical.
A state is then an arrangement of k = n - r distinct tiles and r copies of
one repeated tile, so there are n! / r! states. The program starts from the
sorted arrangement and computes, for every distance d, how many states lie at
exactly distance d. The last non-empty layer gives the eccentricity of the
sorted state and the states that are farthest from it.

## How it works

All three moves are involutions, so every neighbour of a state at distance d
lies at distance d-1, d or d+1. The search therefore needs only three layers
at a time and no global visited set:

    layer(d+1) = neighbours(layer(d)) - layer(d) - layer(d-1)

The state space is cut into C(n, r) chunks by the set of positions that hold
the repeated tile. Inside a chunk a state is the Lehmer rank of the
arrangement of the k distinct tiles, so a chunk is a bitmap of k! bits. Each
move sends a whole chunk onto exactly one chunk with a fixed permutation of
the slots, so a chunk of layer d+1 is built from at most three chunks of
layer d. Chunks are independent and are built in parallel.

Only the layers d-1, d and d+1 are kept on disk; older layers are deleted as
the search advances. Peak memory is one k!-bit bitmap per thread.

## Build

    cargo build --release

There are no dependencies outside the Rust standard library.

## Run

    target/release/m2disk <n> <r> <dir> <threads>

`<dir>` is a working directory for the layers. Example:

    target/release/m2disk 12 6 /tmp/m2-12-6 8

The last lines of the output look like this:

    n=12 r=6 states=665280 reached=665280 complete=true eccentricity=... farthest=... secs=...
    farthest <state>
    ...

`complete=true` means the layer sizes add up to n! / r! exactly, that is,
every state was reached once and only once. Up to 40 farthest states are
printed. A state is written left to right with the characters 0-9a-h for the
labels 0..17; the repeated tile is written as the character of label k.

To list every state of a layer that is still on disk (the last two layers are
left there when the run ends):

    target/release/m2disk dump <n> <r> <dir> <d>

### Options

    target/release/m2disk <n> <r> <dir> <threads> [root=head] [free=<letters>]

`root=head` starts from the root with the repeats packed at the left end
(`000123...`) instead of the right end (`0123...ccc`). The graph is the same,
only the start vertex changes. In this mode states are printed with the
repeated tile as `0` and the distinct tiles as `1..k`; pass `root=head` to
`dump` as well to get the same notation.

`free=` takes letters out of `S`, `I`, `K` and makes those moves cost 0, the
others still cost 1. For example `free=I` counts only S and K, and `free=IK`
counts only S. The layers are then the distance classes of the weighted metric:
each layer is first built from the paid moves and then closed under the free
moves. At least one move must keep cost 1.

Both options were checked against a plain in-memory search on 140 small
configurations (10 sizes, both roots, every choice of free moves).

## Files in the working directory

    <dir>/layers.log        one line per finished layer: d count bytes seconds
    <dir>/L0042/c000017.bin chunk 17 of layer 42 (absent when empty)
    <dir>/tmpA, <dir>/tmpB  scratch for the closure under free moves

A chunk file starts with a tag byte: 0 for a raw bitmap, 1 for LEB128 coded
gaps between consecutive members (the first gap is counted from -1). The
smaller encoding is chosen per chunk.

## Resuming

`layers.log` is appended only after a layer is complete. If the run is
interrupted, start it again with the same arguments: it reads `layers.log`,
discards the unfinished layer and continues from the last finished one.

## Checking a result

- `complete=true` is the built-in check: a lost or duplicated state would
  make the sum of the layer sizes differ from n! / r!.
- For small n the layer sizes can be compared with a plain in-memory BFS over
  all n! permutations, taking for every arrangement the minimum distance over
  its r! labelled versions.
- The farthest states can be checked with any independent solver that decides
  whether a state can be sorted within a given number of moves.

Note that the completeness check validates the count of states, not the code
that generates neighbours. Treat a new value as confirmed only after an
independent check.

## Cost

Run time is roughly proportional to the number of states times three. Disk
use peaks at the three widest layers together; the gap coding keeps it near
one byte per state.

## License

MIT, see LICENSE.
