# Langford-type arrangements of poset elements

Archived version: [doi:10.5281/zenodo.25810667](https://doi.org/10.5281/zenodo.25810667).

Langford's classical problem asks for a row containing two copies of each of `1, ..., n` in which the two
copies of `k` are separated by exactly `k` entries (possible iff `n = 0, 3 (mod 4)`). Here the chain is replaced
by an arbitrary finite poset `P`. A **Langford sequence** of `P` is a word in which every element `x` occurs
twice, such that

- **(L1)** the two copies of `x` enclose exactly `d(x) = |{y : y <= x}|` entries, and
- **(L2)** every enclosed entry is comparable with `x`.

Equivalently, the closed windows of incomparable elements are disjoint. For a chain (L2) is empty and the
problem is Langford's. This repository recomputes, by exhaustive backtracking search, the counts and examples
around this notion.

## What the script checks

`poset_langford.py` prints `PASS` or `FAIL` for each claim:

| claim | range checked (full run) |
|---|---|
| classical counts 2, 2, 0, 0, 52, 300 (`n = 3..8`); chains Langford iff `n = 0, 3 (mod 4)`; the Skolem variant 1, 0, 0, 6, 10, 0, 0, 504; chains with a hole (Linek-Jiang condition) | `n <= 12`, `k <= 8` |
| the quoted sequence of `D(54)`; disjoint windows and reversal on 400 random posets; the multisets `{d(x)}` form the Catalan family | posets with `n <= 6` |
| the Hall-type example on `{a, b, c, d, e}`, the two rigid examples ("`B_2` with a top" and `a < b < c, d < e`), weak orders | |
| Table 1 values: connected posets, and how many pass parity / parity + antichain + top / parity + Hall / are Langford | all 2045 posets with 7 elements, all smaller ones |
| Table 3 values: reconstruction numbers of connected Langford posets (`r = 1`, `r = 2`, determined by the whole set, twins isomorphic or not) | `n <= 7` |
| Table 2 values: rooted trees as down-trees and up-trees; Langford up-trees have at most two leaves; at most three up-trees pass the Hall-type inequality without being Langford | all rooted trees with `n <= 10` |
| spiders `S(p, q)` (iff exactly one of `p, q` is `0, 1 (mod 4)`), `S(1, 1, 3)`, `S(1, 2) (+) C_k`, `C_3 (+) C_k`, `C_4 (+) C_k` | `p, q <= 6`, `k <= 15` |
| divisor lattices: every exponent pattern with at most 16 divisors classified by search; `p^2 q`, `p^2 q^2`, `p^3 q^3` impossible although `p^3 q^3` passes every necessary condition; the antichain weights 49 and 125 | |
| `D(p^a q)`: the four quoted sequences (`m = 4, 7, 8, 11`), the block lemma for all admissible `m <= 2000`, and the full construction (defect-5 block plus the block lemma) checked as a Langford sequence | construction for `12 <= m <= 24` |
| Table 4 values: `D(54)`, `D(108)`, `D(324)`, `D(1458)` have 12, 10, 2, 5544 sequences; for 54, 108 and 1458 one sequence alone determines the poset | |
| `D(324)`: the quoted sequence, and three other posets on the same ground set with the same two sequences, none isomorphic to `D(324)`, the first a lattice | |
| the multiset `{tau(e) : e | N}` determines the exponents of `N` | every pattern with `tau(N) <= 240` |
| chains are recognised by `{d(x)} = {1..n}`; two non-isomorphic seven-element posets with the same six sequences | |

Not rerun here (long searches): `D(972)` (44 sequences up to reversal, reconstruction number 2), the
non-existence for `D(432) = p^4 q^3`, and the SAT computations for `D(p^a q^2)`, `a <= 36`.

## Running

```bash
python3 poset_langford.py           # all checks, about two and a half minutes
python3 poset_langford.py --quick   # smaller ranges, about 30 seconds
python3 -m unittest discover -s tests
```

Python 3.8 or later, standard library only. The exit status is 0 exactly when every check passes. The output of
a full run is in `RESULTS.txt`.

## The game

The game LangPos at <https://langpos.arith.land> is built on these values: its classical chains, the posets
with Hasse diagrams (buildable ones and impossible ones with their reasons), the divisor lab, the twins and the
research room all rely on the searches checked here.

## License: MIT

See `LICENSE`.
