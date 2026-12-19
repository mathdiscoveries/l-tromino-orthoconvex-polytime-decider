# A polynomial-time decider and tiling constructor for L-tromino tilings of defect-free orthogonally convex regions

Lean 4 + Mathlib formalization packaged for the Palomar Registry. The comparison covers 1 of 1 main results and 1 of 1 abstract claims (both Theorem 1, `LTrominoOrthoconvexMain.orthoconvex_polytime_decider`). Recorded local checks (`lake build` and `LTrominoOrthoconvexMain/Verify.lean`) verify `Solution.lean` and the audited implementation library with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Quot.sound`, `Classical.choice`), while `Challenge.lean` holds the 1 intentional Palomar Comparator `sorry` placeholder. Independent Palomar Comparator verification of `Solution.lean` against `Challenge.lean` and automated editorial review run in the Palomar submission pipeline after submission. Of the companion preprint's 2 proved claims, Proposition 4 (explicit-cell specified defects) has a written proof outside Lean.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/l-tromino-orthoconvex-polytime-decider
- **Repository:** https://github.com/mathdiscoveries/l-tromino-orthoconvex-polytime-decider
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Javier T. Akagi, Carlos F. Gaona, Fabricio Mendoza, Manjil P. Saikia, and Marcos Villagra**, *"Hard and Easy Instances of L-Tromino Tilings"* (`https://arxiv.org/abs/1710.04640`, `https://doi.org/10.1007/978-3-030-10564-8_7`, LNCS 11355 / WALCOM 2019, 82–95) — Full text of arXiv:1710.04640v4 read. Section 6 (Open Problem 2, p. 21) poses the general defect-free orthogonally convex complexity question resolved here; Theorem 3 and Corollary 4 give polynomial-time L-tromino decision and construction on defect-free Aztec rectangles and Aztec diamonds, which are special cases of Theorem 1.
- **Mridul Aanjaneya**, *"Tromino Tilings of Domino Deficient Rectangles"* (`https://arxiv.org/abs/cs/0606059`) — Full text of arXiv:cs/0606059v2 read. Aanjaneya states the ordinary rectangle theorem as Theorem 1 in §1 (p. 1) and gives a constructive proof in §2 (p. 3). The result is due to I-Ping Chu and Richard Johnsonbaugh, 'Tiling Boards with Trominoes', J. Recreational Math. 18 (1985-86), 188-193 (original journal issue unread). Theorem 3 gives constructive tilings for corner-domino-deficient rectangles, which remain defect-free orthogonally convex and are special cases of Theorem 1; counting and hole-creating domino removals lie outside Theorem 1.
- **J. Marshall Ash and Solomon W. Golomb**, *"Tiling Deficient Rectangles with Trominoes"* (`https://doi.org/10.1080/0025570X.2004.11953226`) — Mathematics Magazine 77(1) (2004), 46-55; full text read from the author-hosted copy. The Dog-eared Rectangle Theorem gives constructive L-tromino decision and tiling for rectangles (sides >= 2) with a single corner cell removed, which remain defect-free orthogonally convex and are special cases of Theorem 1; non-corner single-cell removals lie outside Theorem 1.
- **Thierry Meyrath**, *"Tiling Deficient Staircase Regions with L-trominoes"* (`https://doi.org/10.1080/0025570X.2025.2565116`) — Mathematics Magazine 98(5) (2025), 412-424; full text read from the University of Luxembourg ORBilu postprint. Proposition 2 gives constructive L-tromino decision and tilings for ordinary staircases S(n) (n = 0, 2, 3, 5 mod 6, n not in {3, 5}), crediting Fathi Drissi, 'Pavage d'un escalier par des L-triominos', Le Petit Vert 155 (Sept. 2023), 35-39 (https://partage.apmeplorraine.fr/petitVert/PV155.pdf; full text read, no DOI/arXiv/Zbl record). Meyrath's single-cell-deficient staircase results also overlap Theorem 1 on decision and construction for those residual staircases that remain defect-free orthogonally convex (for example removing the top corner cell).
- **Cristopher Moore and John Michael Robson**, *"Hard Tiling Problems with Simple Tiles"* (`https://doi.org/10.1007/s00454-001-0047-6`, `https://arxiv.org/abs/math/0003039`, *Discrete Comput. Geom.* 26(4) (2001), 573–590) — Full text of arXiv:math/0003039v1 read. Section 3 proves NP-completeness of right-tromino tiling for general regions with holes; Section 5 Question 2 asks whether right-tromino existence is in P for simply connected regions.
- **D. Jiang**, *"Tiling Ferrers Diagrams Handout"* (`https://arxiv.org/abs/2312.06698`, 2023) — Full text of arXiv:2312.06698v1 read. Background reference on domino tilings of Ferrers diagrams via chessboard colouring and bipartite matching (§§3.3, 4).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
