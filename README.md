# A polynomial-time decider and tiling constructor for L-tromino tilings of defect-free orthogonally convex regions

Lean 4 + Mathlib formalization packaged for the Palomar Registry. The comparison covers 1 of 1 main results and 1 of 1 abstract claims (both Theorem 1, `LTrominoOrthoconvexMain.orthoconvex_polytime_decider`), checked end to end in the Lean 4 kernel (zero `sorry`, zero `native_decide`, standard axioms only). Of the companion preprint's 2 proved claims, Proposition 4 (explicit-cell specified defects) has a written proof outside Lean.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/l-tromino-orthoconvex-polytime-decider
- **Repository:** https://github.com/mathdiscoveries/l-tromino-orthoconvex-polytime-decider
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Javier T. Akagi, Carlos F. Gaona, Fabricio Mendoza, Manjil P. Saikia, Marcos Villagra**, *"Hard and Easy Instances of L-Tromino Tilings"* ([arXiv:1710.04640](https://arxiv.org/abs/1710.04640)) — Full text of arXiv:1710.04640v4 read. Section 6 (Open Problem 2, p. 21) poses the general defect-free orthogonally convex complexity question resolved here; Theorem 3 and Corollary 4 give polynomial-time L-tromino decision and construction on defect-free Aztec rectangles and Aztec diamonds, which are special cases of Theorem 1.
- **Mridul Aanjaneya**, *"Tromino Tilings of Domino Deficient Rectangles"* ([arXiv:cs/0606059](https://arxiv.org/abs/cs/0606059)) — Full text of arXiv:cs/0606059v2 read. Aanjaneya states the ordinary rectangle theorem as Theorem 1 in §1 (p. 1) and gives a constructive proof in §2 (p. 3). The result is due to I-Ping Chu and Richard Johnsonbaugh, 'Tiling Boards with Trominoes', J. Recreational Math. 18 (1985-86), 188-193 (original journal issue unread). Theorem 3 gives constructive tilings for corner-domino-deficient rectangles, which remain defect-free orthogonally convex and are special cases of Theorem 1; counting and hole-creating domino removals lie outside Theorem 1.
- **J. Marshall Ash, Solomon W. Golomb**, *"Tiling Deficient Rectangles with Trominoes"* ([doi:10.1080/0025570X.2004.11953226](https://doi.org/10.1080/0025570X.2004.11953226)) — Mathematics Magazine 77(1) (2004), 46-55; full text read from the author-hosted copy. The Dog-eared Rectangle Theorem gives constructive L-tromino decision and tiling for rectangles (sides >= 2) with a single corner cell removed, which remain defect-free orthogonally convex and are special cases of Theorem 1; non-corner single-cell removals lie outside Theorem 1.
- **Thierry Meyrath**, *"Tiling Deficient Staircase Regions with L-trominoes"* ([doi:10.1080/0025570X.2025.2565116](https://doi.org/10.1080/0025570X.2025.2565116)) — Mathematics Magazine 98(5) (2025), 412-424; full text read from the University of Luxembourg ORBilu postprint. Proposition 2 gives constructive L-tromino decision and tilings for ordinary staircases S(n) (n = 0, 2, 3, 5 mod 6, n not in {3, 5}), crediting Fathi Drissi, 'Pavage d'un escalier par des L-triominos', Le Petit Vert 155 (Sept. 2023), 35-39 (https://partage.apmeplorraine.fr/petitVert/PV155.pdf; full text read, no DOI/arXiv/Zbl record). Meyrath's single-cell-deficient staircase results also overlap Theorem 1 on decision and construction for those residual staircases that remain defect-free orthogonally convex (for example removing the top corner cell).

## Provenance and Review Status

Generated and checked by AI systems built and directed by Tyler B. Hughes. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
