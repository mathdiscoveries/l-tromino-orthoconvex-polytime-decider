# Two archived tables read by `compute.py`

The rows below are copied unchanged from the review of November 27, 2026 that is kept with the finding as `verdict-D2C.md`. Nothing else of that review is needed here. `compute.py` recomputes the first table and reads the second.

## Census of the 5 x 5 box

Nonempty, edge-connected, row- and column-convex regions that fit in a 5 x 5 box, one per translation class, decided by an encoding for the CaDiCaL solver.

| Area | Total | Tileable | Non-Skew | Non-Skew Tileable | Disagreements |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 | 0 | 0 |
| 2 | 2 | 0 | 0 | 0 | 0 |
| 3 | 6 | 4 | 0 | 0 | 0 |
| 4 | 19 | 0 | 4 | 0 | 0 |
| 5 | 59 | 0 | 21 | 0 | 0 |
| 6 | 174 | 58 | 88 | 28 | 0 |
| 7 | 460 | 0 | 278 | 0 | 0 |
| 8 | 1,044 | 0 | 698 | 0 | 0 |
| 9 | 2,002 | 520 | 1,421 | 312 | 0 |
| 10 | 2,944 | 0 | 2,188 | 0 | 0 |
| 11 | 3,702 | 0 | 2,850 | 0 | 0 |
| 12 | 4,021 | 1,681 | 3,187 | 1,319 | 0 |
| 13 | 3,931 | 0 | 3,181 | 0 | 0 |
| 14 | 3,470 | 0 | 2,848 | 0 | 0 |
| 15 | 2,822 | 2,006 | 2,330 | 1,682 | 0 |
| 16 | 2,067 | 0 | 1,702 | 0 | 0 |
| 17 | 1,388 | 0 | 1,126 | 0 | 0 |
| 18 | 844 | 748 | 668 | 588 | 0 |
| 19 | 466 | 0 | 352 | 0 | 0 |
| 20 | 230 | 0 | 164 | 0 | 0 |
| 21 | 105 | 97 | 65 | 61 | 0 |
| 22 | 40 | 0 | 20 | 0 | 0 |
| 23 | 14 | 0 | 4 | 0 | 0 |
| 24 | 4 | 4 | 0 | 0 | 0 |
| 25 | 1 | 0 | 0 | 0 | 0 |
| **Total** | **29,816** | **5,118** | **23,195** | **3,990** | **0** |

## Random regions and deep bulges

280 regions, none of them skew. `deleted_seams` counts deleted horizontal seam edges, not seams. The next to last column counts the tilings that were checked cell by cell. The last column counts the regions whose tree decomposition was checked.

| Suite | Count | Area Range | `deleted_seams` | `max_delta` | CaDiCaL SAT (`full == seam`) | `orthoconvex_decide` Finished & Exact | Witness Cell-Checked | Decomp Audited (`rad <= 45`, `bag <= 690`, RI, elbows) |
|---|---:|---|---|---|---|---|---|---|
| **Random non-skew** (`test_orthoconvex_sat.cpp`, `diag_random_d2c.py`) | `240` | `177..3,932` | `0..6` (`4` deep-seam: `rand_200, 222, 229, 236`) | up to `36` | **`149` SAT, `91` UNSAT, `0` seam mismatches** | **`204/240`** within 3s (`113` `budgeted_sat`, `62` `budgeted_unsat`, `29` `mod3`; **`0` mismatches**; `36` SAT hit `bounded_dp` > 3s) | **`113/113`** PASS | **`27/27`** PASS (`max_rad = 35`, `max_bag = 301`) |
| **Deep-seam wide non-skew bulges** (`test_deep_seams.cpp`, `check_deep_seams_py.py`) | `40` | `5,322..7,851` | **`8..75`** (all `40` past threshold!) | up to **`45`** | **`22` SAT, `18` UNSAT** (`8` spire, `8` nontrivial 2×2-exit trap with every cell in $\ge 1$ L, `2` mod-3), **`0` seam mismatches** | **`34/40`** within 5s (`16` `budgeted_sat`, `16` `budgeted_unsat`, `2` `mod3`; **`0` mismatches**; `6` SAT hit `bounded_dp` > 5s) | **`16/16`** PASS | **`40/40`** PASS (`max_rad = 38`, `max_bag = 326`) |
