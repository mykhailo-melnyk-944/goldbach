[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24638381.svg)](https://doi.org/10.5281/zenodo.24638381)

# goldbach

Code accompanying the note "Goldbach partitions and the Sierpiński triangle" (arXiv: coming soon).

For the definitions, statements and results see the note; this repository contains only the
programs, tests, analysis scripts and small data files.

```sh
git clone https://github.com/mykhailo-melnyk-944/goldbach.git
cd goldbach
```

## Requirements

* a C compiler with POSIX threads: gcc or clang, or `zig cc` (`pip install ziglang`), which also
  works on Windows;
* Python 3.10+ with numpy ≥ 2.0 (the scripts use `np.bitwise_count`), matplotlib and pytest.

Tested on Windows 10 with Python 3.13, numpy 2.2, matplotlib 3.10, pytest 8.3 and zig 0.16.

## Building `src/astar.c`

```sh
# Linux / macOS
mkdir -p bin
cc -O2 -march=native -pthread -o bin/astar src/astar.c -lm

# Windows
pip install ziglang
mkdir bin
python -m ziglang cc -O2 -march=native -o bin/astar.exe src/astar.c
```

Modes (details at the top of `src/astar.c`):

| Command | What it computes |
|---|---|
| `astar scan N [threads] [dumpN dumpfile]` | a\*(n) for all even 8 ≤ n ≤ N: exceptions, records, histograms; optional uint16 dump of a\*(n) for n ≤ dumpN |
| `astar count A D outfile` | G_A(n) for all even n ≤ D, written as uint32 |
| `astar carries N [threads]` | for a = 3, the number of even 10 ≤ n ≤ N without a pair with at most c carries, c = 0..3 |
| `astar ext N [threads]` | a\*(n), the Chen-type a\*_C(n), the binary vertex rule a_bin(n) and the explicit vertex a_k(n) for all even 10 ≤ n ≤ N |
| `astar tries X [outfile]` | number of vertices tried until the first covering one, for the even n ≤ X not covered by a = 3 |
| `astar mult full N0 N1 [early]`, `astar mult sample N0 N1 count seed` | covering multiplicity M(p, n) of Goldbach pairs |

## Building `src/thmcheck.c`

`src/thmcheck.c` checks the theorems of Section 3 of the note and produces Tables 3 and 6. It is
written independently of `astar.c` and has its own multiprecision arithmetic (no external
libraries). Compositeness is always proved, by a divisor or a Miller–Rabin witness. Large primes
are proved by Pratt certificates, which are checked by `src/pratt_verify.py` (Python standard
library only).

```sh
# Linux / macOS
cc -O2 -o bin/thmcheck src/thmcheck.c

# Windows
python -m ziglang cc -O2 -o bin/thmcheck.exe src/thmcheck.c
```

Modes (details at the top of `src/thmcheck.c`):

| Command | What it computes |
|---|---|
| `thmcheck classes LMAX` | for L = 2..LMAX, the largest of the least primes in the odd classes mod 2^L |
| `thmcheck smallpair N` | Theorem A on the least Goldbach pair for all even 10 ≤ n ≤ N, and a\*(n) by direct search |
| `thmcheck windows` | Goldbach pairs with p in the windows (u, u+d), u ⪯ w, for the nine records n = w + d (Theorem C) |
| `thmcheck explicit K D [CERT]` | n = 2^K + D: exhaustive search over the odd primes a ≤ D, a witness pair for the least prime above D, Pratt certificates |
| `thmcheck family D K0 L KMAX` | the families of Theorem D: divisors, orders of 2, their lcm, and the check for k ≡ K0 (mod L) |
| `thmcheck dk KMIN KMAX [DMAX]` | D(k), the largest even d with 2^k + d − π composite for all odd primes π < d |
| `thmcheck cases DMAX NK KMAX` | a\*(2^k + d) = least prime above d for the first NK admissible k (k < KMAX ≤ 64) |
| `thmcheck pratt N`, `thmcheck prp K C1 C2` | a Pratt certificate for N < 2^126; probable primes 2^K + c (used by the tests) |

## Building `src/rscan.c`

`src/rscan.c` is a second sieve-based scan, written independently of `astar.c` (it uses the
arithmetic core `src/rcore.h`). It produces `data/hard101_6e10.txt`, the input of `src/analysis4.py`.

```sh
# Linux / macOS
cc -O2 -march=native -o bin/rscan src/rscan.c -lm -lpthread

# Windows
python -m ziglang cc -O2 -march=native -o bin/rscan.exe src/rscan.c
```

| Command | What it computes |
|---|---|
| `rscan hard N B T OUTLIST` | a\*(n) for every even 10 ≤ n ≤ N not covered by a = 3; counts of n ≤ X with a\*(n) > 3, ≥ 11 and ≥ B for X = 10^2, …, N; the records; writes `n a*` for every n with a\*(n) ≥ B to OUTLIST (T threads) |
| `rscan mult X0 X1 COUNT SEED T` | for COUNT random even n in [X0, X1), which Goldbach pairs are covered by no vertex, with two heuristic models |
| `rscan lemma X THETA T` | the counting lemma of Section 3 for H = X^THETA: the even n ≤ X with no Goldbach pair p ≤ H < q, the n for which Theorem A gives no vertex, and the bound π(H)·H |

To recompute `data/hard101_6e10.txt`:

```sh
bin/rscan hard 60000000000 101 4 data/hard101_6e10.txt
```

This takes about 39 min with 4 threads (2337 s on the machine below) and about 3.75 GB of memory
(bit sieve, N/16 bytes). A quick check: `bin/rscan hard 1000000000 101 4 out.txt` (about 30 s)
gives the 298 lines of the file with n ≤ 10^9.

## Tests

```sh
python -m pytest tests
```

Tests that need `bin/astar`, `bin/thmcheck` or `bin/rscan` are skipped if the program has not
been built.

## Scripts and the note

Run everything from the repository root. The scripts write CSV files to `data/`, LaTeX macros and
table rows to `output/tex/` and figures to `output/figures/`.

| Script | Output | In the note |
|---|---|---|
| `src/analysis.py` | `output/figures/T3_n14.pdf` | Figure 1 |
| `src/analysis.py` | `output/tex/table_fixed_a.tex` | Table 1 |
| `src/analysis.py` | `output/figures/astar_distribution.pdf` | Figure 2 |
| `src/analysis.py` | `output/tex/table_records.tex` | Table 2 |
| `src/analysis.py` | `output/figures/records_growth.pdf` | Figure 3 |
| `src/analysis2.py` | `output/figures/multiplicity.pdf` | Figure 4 |
| `src/analysis.py` | `output/figures/astar_popcount_sparse.pdf` | Figure 5 |
| `src/analysis3.py` | `output/tex/table_explicit.tex` | Table 3 |
| `src/analysis2.py` | `output/tex/table_binrule.tex` | Table 4 |
| `src/analysis2.py` | `output/tex/table_G3_popcount.tex` | Table 5 |
| `src/analysis.py` | `output/figures/G3_vs_n_and_heuristic.pdf` | Figure 6 |
| `src/analysis3.py` | `output/tex/table_dk.tex` | Table 6 |
| `src/analysis.py` | `output/tex/table_carries.tex` | Table 7 |
| `src/analysis2.py` | `output/tex/table_chen_records.tex` | Table 8 |
| `src/analysis3.py` | `output/tex/numbers3.tex` | the numbers of Section 3 (Theorems A, C and D) and of the D(k) paragraph |
| `src/analysis4.py` | `output/tex/numbers4.tex` | the numbers of Section 6 on the explicit vertex a_k(n) and the rule R_k |
| `src/analysis.py`, `src/analysis2.py` | `output/tex/numbers*.tex` | all other numbers in the text |

`*_comma.tex` variants (decimal comma) are written next to each `.tex` file.
`src/analysis2.py` needs the outputs of the C runs listed at its top (for example
`astar ext 60000000000 4 > data/ext_6e10.txt`); the outputs used for the note are included in `data/`.
`src/analysis3.py` reads the outputs of `bin/thmcheck` in `data/thm/` (included). It recreates them
with `python src/analysis3.py --run`, which takes a few minutes. `data/thm/pratt_*.txt` are the
Pratt certificates of the witnesses in Table 3; check them with
`python src/pratt_verify.py data/thm/pratt_*.txt`.
`src/analysis4.py` reads `data/astar_upto_1e8.bin` (not included, see below; `src/analysis.py`
creates it) and `data/hard101_6e10.txt` (included): all even n ≤ 6·10^10 with a\*(n) ≥ 101, written by
`bin/rscan hard` (see above). It runs in a few minutes.

`src/goldbach_ref.py` is a simple Python reference implementation used by the tests.
`sierpinski.py` is an interactive, zoomable Sierpiński triangle (matplotlib).

## Running time and memory up to 6·10^10

Measured on a 4-core Intel i5-2500K (3.3 GHz) with 4 threads:

| Run | Time | Memory |
|---|---|---|
| `astar scan 60000000000 4` | sieve 44 s + scan 1202 s (about 21 min) | about 3.75 GB (bit sieve, N/16 bytes) |
| `astar ext 60000000000 4` | about 2 h 54 min | about 3.75 GB |
| `rscan hard 60000000000 101 4 …` | 2337 s (about 39 min) | about 3.75 GB |

## Data files not included (too large)

| File | Size | How to get it |
|---|---|---|
| `data/astar_upto_1e8.bin` | 100 MB | `bin/astar scan 100000000 4 100000000 data/astar_upto_1e8.bin` (`src/analysis.py` does this itself if the file is missing) |
| `data/G3_upto_1e6.csv` | 6.7 MB | written by `python src/analysis.py` |
| `data/mult_early_1e6.txt` | 72 MB | `bin/astar mult full 10 1000000 1 > data/mult_early_1e6.txt` |

## How to cite

Melnyk, M. (2026). Goldbach partitions and the Sierpiński triangle. Zenodo.
https://doi.org/10.5281/zenodo.24638381

## License

MIT, see [LICENSE](LICENSE).
