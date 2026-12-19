/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Polynomial-time L-tromino tiling decider for orthogonally convex regions

Statement-first specification of the companion paper's headline theorem
resolving Open Problem 2 of Akagi, Gaona, Mendoza, Saikia, and Villagra
(arXiv:1710.04640v4, p. 21). Theorem 1 of the companion preprint proves that,
given a duplicate-free list of cells of a defect-free orthogonally convex
region, `solveCellsCost` decides tileability in at most `2^3952 (n + 1)^3`
counted steps and returns a tiling on every positive instance.

This wrapper target (`LTrominoOrthoconvexMain`) provides the coordinate-free
interface over `LTrominoOrthoconvexDecide`: it accepts ANY finite orthogonally
convex cell set `R = L.toFinset`
at arbitrary integer grid coordinates `(r, c) ∈ ℤ × ℤ` (presented as any
duplicate-free list `L : List Cell`), explicitly computes and costs the
vertical and horizontal translation into a compact 0-based row-interval `Shape`
of length at most `n = R.card` (placing all translated coordinates inside
`[0, n) × [0, n)`), runs the exact sweep-order decider `decideCost` proved in
`LTrominoOrthoconvexDecide`, shifts any recovered witness back into `R`'s
original coordinates (also counted), and bundles soundness, completeness,
witness recovery (`ExactCover` and `IsTiling`), and the cubic step-count bound
`≤ 2 ^ 3952 * (n + 1) ^ 3` purely in `n = R.card` into a single headline
theorem `orthoconvex_polytime_decider`.

## Cost model

Every recursive step across all four phases (`boundsAccC`, `buildRowsC` /
`rowSpanAccC`, `decideCost`, `shiftWitnessC` / `shiftTileC`) is explicitly
counted in the `.2` component of `solveCellsCost`, with zero library `List` or
`Finset` functions invoked inside the algorithm. Single word operations on
integer coordinates and indices are unit-cost (word-RAM), and after the initial
`(-r0, -c0)` translation all coordinates inside `decideCost` lie in
`[-13, n + 13]` (`O(log n)` bits).
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexMain

/-! ## Geometry, L-tromino tilings, and orthogonal convexity -/

/-- A square-grid cell `(row, column)`. -/
abbrev Cell := ℤ × ℤ

/-- A positive witness: a list of tiles, each a list of three cells. -/
abbrev Witness := List (List Cell)

/-- The four cells of the 2-by-2 square anchored at `(row, col)`. -/
def corners (row col : ℤ) : Finset Cell :=
  ({row, row + 1} : Finset ℤ) ×ˢ ({col, col + 1} : Finset ℤ)

/-- A witness entry listing three distinct corners of some 2-by-2 square. -/
def LegalTile (tile : List Cell) : Prop :=
  tile.length = 3 ∧ tile.toFinset.card = 3 ∧
    ∃ row col : ℤ, tile.toFinset ⊆ corners row col

/-- A witness covers precisely `region`, each cell exactly once, using legal L-trominoes. -/
def ExactCover (region : Finset Cell) (tiles : Witness) : Prop :=
  (∀ tile ∈ tiles, LegalTile tile) ∧
    ∀ cell : Cell, tiles.flatten.count cell = if cell ∈ region then 1 else 0

/-- An L-tromino placement in any of the four orientations: a 2-by-2 square with one cell removed. -/
def IsL (P : Finset Cell) : Prop :=
  ∃ r c : ℤ, ∃ q ∈ corners r c, P = (corners r c).erase q

/-- A geometric tiling of `R`: pairwise disjoint L-trominoes whose union is `R`. -/
def IsTiling (R : Finset Cell) (τ : Finset (Finset Cell)) : Prop :=
  (∀ P ∈ τ, IsL P) ∧ (τ : Set (Finset Cell)).PairwiseDisjoint id ∧ τ.sup id = R

/-- `R` can be tiled by the four orientations of an L-tromino. -/
def Tileable (R : Finset Cell) : Prop := ∃ τ, IsTiling R τ

/-- Every row meets `R` in an interval (or the empty set). -/
def RowConvex (R : Finset Cell) : Prop :=
  ∀ r a b c : ℤ, (r, a) ∈ R → (r, b) ∈ R → a ≤ c → c ≤ b → (r, c) ∈ R

/-- Every column meets `R` in an interval (or the empty set). -/
def ColConvex (R : Finset Cell) : Prop :=
  ∀ c a b r : ℤ, (a, c) ∈ R → (b, c) ∈ R → a ≤ r → r ≤ b → (r, c) ∈ R

/-- Two square-grid cells share an edge. -/
def GridAdj (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
    (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

/-- The grid graph induced on `R` is connected (in particular `R` is nonempty). -/
def EdgeConnected (R : Finset Cell) : Prop :=
  ((SimpleGraph.fromRel GridAdj).induce (R : Set Cell)).Connected

/-- Finite edge-connected row- and column-convex cell set (admitting `R = ∅` as well). -/
def Orthoconvex (R : Finset Cell) : Prop :=
  R = ∅ ∨ (RowConvex R ∧ ColConvex R ∧ EdgeConnected R)

/-! ## Compact row-interval representation and core decider (copies of `LTrominoOrthoconvexDecide`) -/

/-- A closed row interval `(left, right)`. -/
abbrev RowInterval : Type := ℤ × ℤ

/-- A 0-based list of row intervals (`none` is an empty row). -/
abbrev Shape : Type := List (Option RowInterval)

/-- Block label of a cell in column `c` of a row with ends `e`. -/
def blockLabel (e : ℤ × ℤ) (c : ℤ) : ℤ :=
  max ((e.1 + 3) / 8) (min c (e.2 - 3) / 8)

/-- Lexicographic order on integer triples. -/
abbrev LexLe (a b : ℤ × ℤ × ℤ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)))

/-- The four L placements whose lexicographically least cell is `(r, c)`. -/
def lsAt (r c : ℤ) : List (List Cell) :=
  [[(r, c), (r, c + 1), (r + 1, c)],
   [(r, c), (r, c + 1), (r + 1, c + 1)],
   [(r, c), (r + 1, c), (r + 1, c + 1)],
   [(r, c), (r + 1, c - 1), (r + 1, c)]]

/-- Counted list lookup `l[k]?`. -/
def nthC {α : Type} : List α → ℕ → Option α × ℕ
  | [], _ => (none, 1)
  | a :: _, 0 => (some a, 1)
  | _ :: l, k + 1 =>
    let r := nthC l k
    (r.1, r.2 + 1)

/-- Counted row-interval lookup. -/
def rowEndsC (s : Shape) (r : ℤ) : (ℤ × ℤ) × ℕ :=
  if 0 ≤ r then
    let e := nthC s r.toNat
    ((match e.1 with
      | some (some x) => x
      | _ => (0, -1)), e.2 + 1)
  else ((0, -1), 1)

/-- Counted cell membership test in `s`. -/
def memC (s : Shape) (p : Cell) : Bool × ℕ :=
  let e := rowEndsC s p.1
  (decide (e.1.1 ≤ p.2 ∧ p.2 ≤ e.1.2), e.2 + 1)

/-- Counted block label of cell `p` in `s`. -/
def labelC (s : Shape) (p : Cell) : ℤ × ℕ :=
  let e := rowEndsC s p.1
  (blockLabel e.1 p.2, e.2 + 1)

/-- Counted sweep-key comparison. -/
def keyLeC (s : Shape) (p q : Cell) : Bool × ℕ :=
  let a := labelC s p
  let b := labelC s q
  (decide (LexLe (a.1, p.1, p.2) (b.1, q.1, q.2)), a.2 + b.2 + 1)

/-- Counted ordered insertion by sweep key. -/
def insertC (s : Shape) (p : Cell) : List Cell → List Cell × ℕ
  | [] => ([p], 1)
  | q :: l =>
    let c := keyLeC s p q
    if c.1 then (p :: q :: l, c.2 + 1)
    else
      let r := insertC s p l
      (q :: r.1, c.2 + r.2 + 1)

/-- Counted insertion sort by sweep key. -/
def sortC (s : Shape) : List Cell → List Cell × ℕ
  | [] => ([], 1)
  | p :: l =>
    let r := sortC s l
    let a := insertC s p r.1
    (a.1, r.2 + a.2 + 1)

/-- Counted enumeration of `k` cells in row `i` starting at column `c`. -/
def rowCellsC (i : ℤ) : ℤ → ℕ → List Cell → List Cell × ℕ
  | _, 0, tail => (tail, 1)
  | c, k + 1, tail =>
    let r := rowCellsC i (c + 1) k tail
    ((i, c) :: r.1, r.2 + 1)

/-- Counted enumeration of shape cells from row index `i`. -/
def cellsFromC : ℕ → Shape → List Cell × ℕ
  | _, [] => ([], 1)
  | i, row :: s =>
    let r := cellsFromC (i + 1) s
    match row with
    | some (l, u) =>
      let a := rowCellsC (i : ℤ) l (u - l + 1).toNat r.1
      (a.1, r.2 + a.2 + 1)
    | none => (r.1, r.2 + 1)

/-- Counted enumeration of all cells in `s`. -/
def cellsC (s : Shape) : List Cell × ℕ := cellsFromC 0 s

/-- Counted test that row `r` holds the 8-column collar of seam `x`. -/
def collarRowC (s : Shape) (x r : ℤ) : Bool × ℕ :=
  let e := rowEndsC s r
  (decide (e.1.1 ≤ x - 4 ∧ x + 3 ≤ e.1.2), e.2 + 1)

/-- Counted test that `k` consecutive rows from `r` hold the collar of seam `x`. -/
def collarRowsC (s : Shape) (x : ℤ) : ℤ → ℕ → Bool × ℕ
  | _, 0 => (true, 1)
  | r, k + 1 =>
    let a := collarRowC s x r
    if a.1 then
      let b := collarRowsC s x (r + 1) k
      (b.1, a.2 + b.2 + 1)
    else (false, a.2 + 1)

/-- Counted test that the horizontal seam edge at `(r, x - 1)–(r, x)` is deleted. -/
def deletedC (s : Shape) (x r : ℤ) : Bool × ℕ :=
  if x % 8 = 0 then
    let a := collarRowsC s x (r - 13) 26
    (a.1, a.2 + 1)
  else (false, 1)

/-- Counted check that no right-neighbour edge from `a` in `l` is deleted. -/
def pairsOkC (s : Shape) (a : Cell) : List Cell → Bool × ℕ
  | [] => (true, 1)
  | b :: l =>
    let r := pairsOkC s a l
    if a.1 = b.1 ∧ a.2 + 1 = b.2 then
      let d := deletedC s b.2 a.1
      (!d.1 && r.1, d.2 + r.2 + 1)
    else (r.1, r.2 + 1)

/-- Counted check that no horizontal edge in `P` is deleted. -/
def edgesOkC (s : Shape) (P : List Cell) : List Cell → Bool × ℕ
  | [] => (true, 1)
  | a :: l =>
    let x := pairsOkC s a P
    let r := edgesOkC s P l
    (x.1 && r.1, x.2 + r.2 + 1)

/-- Counted check that every cell in a list lies in `s`. -/
def allInC (s : Shape) : List Cell → Bool × ℕ
  | [] => (true, 1)
  | p :: l =>
    let a := memC s p
    let r := allInC s l
    (a.1 && r.1, a.2 + r.2 + 1)

/-- Counted filter for allowed placements. -/
def filterAllowedC (s : Shape) : List (List Cell) → List (List Cell) → List (List Cell) × ℕ
  | [], tail => (tail, 1)
  | P :: l, tail =>
    let a := allInC s P
    let b := edgesOkC s P P
    let r := filterAllowedC s l tail
    (if a.1 && b.1 then P :: r.1 else r.1, a.2 + b.2 + r.2 + 1)

/-- Counted enumeration of all allowed L placements for cells in a list. -/
def allowedC (s : Shape) : List Cell → List (List Cell) × ℕ
  | [] => ([], 1)
  | p :: l =>
    let r := allowedC s l
    let a := filterAllowedC s (lsAt p.1 p.2) r.1
    (a.1, r.2 + a.2 + 1)

/-- Counted first-occurrence index lookup in a cell list. -/
def indexC (p : Cell) : List Cell → Option ℕ × ℕ
  | [] => (none, 1)
  | q :: l =>
    if p = q then (some 0, 1)
    else
      let r := indexC p l
      ((match r.1 with
        | some k => some (k + 1)
        | none => none), r.2 + 1)

/-- Counted sorted distinct insertion of a natural number. -/
def insertNatC (k : ℕ) : List ℕ → Option (List ℕ) × ℕ
  | [] => (some [k], 1)
  | a :: A =>
    if k < a then (some (k :: a :: A), 1)
    else if k = a then (none, 1)
    else
      let r := insertNatC k A
      ((match r.1 with
        | some B => some (a :: B)
        | none => none), r.2 + 1)

/-- Counted sorted distinct sweep positions of the cells in `P`. -/
def positionsC (L : List Cell) : List Cell → Option (List ℕ) × ℕ
  | [] => (some [], 1)
  | p :: P =>
    let a := positionsC L P
    let b := indexC p L
    match a.1, b.1 with
    | some ks, some k =>
      let c := insertNatC k ks
      (c.1, a.2 + b.2 + c.2 + 1)
    | _, _ => (none, a.2 + b.2 + 1)

/-- A prepared placement: first sweep index, remaining sorted indices, and cells. -/
abbrev Prepared := ℕ × List ℕ × List Cell

/-- Counted preparation of candidate placements along `L`. -/
def prepC (L : List Cell) : List (List Cell) → List Prepared × ℕ
  | [] => ([], 1)
  | P :: Ps =>
    let a := positionsC L P
    let r := prepC L Ps
    match a.1 with
    | some (k :: ks) => ((k, ks, P) :: r.1, a.2 + r.2 + 1)
    | _ => (r.1, a.2 + r.2 + 1)

/-- A sweep DP state: sorted already-covered future indices and chosen tiles. -/
abbrev State := List ℕ × Witness

/-- Counted equality test on sorted index lists. -/
def eqNatsC : List ℕ → List ℕ → Bool × ℕ
  | [], [] => (true, 1)
  | a :: A, b :: B =>
    if a = b then
      let r := eqNatsC A B
      (r.1, r.2 + 1)
    else (false, 1)
  | _, _ => (false, 1)

/-- Counted state-table deduplicating insertion. -/
def addStateC (x : State) : List State → List State × ℕ
  | [] => ([x], 1)
  | y :: acc =>
    let e := eqNatsC x.1 y.1
    if e.1 then (y :: acc, e.2 + 1)
    else
      let r := addStateC x acc
      (y :: r.1, e.2 + r.2 + 1)

/-- Counted disjoint merge of sorted index lists. -/
def insertAllC : List ℕ → List ℕ → Option (List ℕ) × ℕ
  | [], A => (some A, 1)
  | k :: ks, A =>
    let a := insertNatC k A
    match a.1 with
    | some B =>
      let r := insertAllC ks B
      (r.1, a.2 + r.2 + 1)
    | none => (none, a.2 + 1)

/-- Counted branching of a sweep state over candidate placements. -/
def branchC (x : State) : List Prepared → List State → List State × ℕ
  | [], acc => (acc, 1)
  | q :: qs, acc =>
    let a := insertAllC q.2.1 x.1
    match a.1 with
    | some B =>
      let b := addStateC (B, q.2.2 :: x.2) acc
      let r := branchC x qs b.1
      (r.1, a.2 + b.2 + r.2 + 1)
    | none =>
      let r := branchC x qs acc
      (r.1, a.2 + r.2 + 1)

/-- Counted single-state transition at sweep position `i`. -/
def succC (i : ℕ) (cands : List Prepared) (x : State) (acc : List State) :
    List State × ℕ :=
  match x.1 with
  | k :: A =>
    if k = i then
      let b := addStateC (A, x.2) acc
      (b.1, b.2 + 1)
    else branchC x cands acc
  | [] => branchC x cands acc

/-- Counted sweep transition over a state table. -/
def stepC (i : ℕ) (cands : List Prepared) : List State → List State → List State × ℕ
  | [], acc => (acc, 1)
  | x :: xs, acc =>
    let a := succC i cands x acc
    let r := stepC i cands xs a.1
    (r.1, a.2 + r.2 + 1)

/-- Counted filter of prepared placements starting at position `i`. -/
def candsC (i : ℕ) : List Prepared → List Prepared × ℕ
  | [] => ([], 1)
  | q :: qs =>
    let r := candsC i qs
    (if q.1 = i then q :: r.1 else r.1, r.2 + 1)

/-- Counted sweep loop over positions `i, i + 1, ...`. -/
def runC (Qs : List Prepared) : ℕ → List Cell → List State → List State × ℕ
  | _, [], xs => (xs, 1)
  | i, _ :: L, xs =>
    let c := candsC i Qs
    let a := stepC i c.1 xs []
    let r := runC Qs (i + 1) L a.1
    (r.1, c.2 + a.2 + r.2 + 1)

/-- Counted exact-cover sweep along `L` with placements `Ps`. -/
def sweepC (L : List Cell) (Ps : List (List Cell)) : Option Witness × ℕ :=
  let q := prepC L Ps
  let r := runC q.1 0 L [([], [])]
  match r.1 with
  | x :: _ => (some x.2, q.2 + r.2 + 1)
  | [] => (none, q.2 + r.2 + 1)

/-- Counted decider on a 0-based `Shape`. -/
def decideCost (s : Shape) : Option Witness × ℕ :=
  let c := cellsC s
  let o := sortC s c.1
  let a := allowedC s c.1
  let w := sweepC o.1 a.1
  (w.1, c.2 + o.2 + a.2 + w.2)

/-! ## Arbitrary-coordinate cell-list frontend and witness translation -/

/-- Translate a cell by `(dr, dc)`. -/
def shiftCell (dr dc : ℤ) (p : Cell) : Cell :=
  (p.1 + dr, p.2 + dc)

/-- Counted translation of every cell in a tile by `(dr, dc)`. -/
def shiftTileC (dr dc : ℤ) : List Cell → List Cell × ℕ
  | [] => ([], 1)
  | p :: ps =>
    let r := shiftTileC dr dc ps
    (shiftCell dr dc p :: r.1, r.2 + 1)

/-- Counted translation of every tile in a witness by `(dr, dc)`. -/
def shiftWitnessC (dr dc : ℤ) : Witness → Witness × ℕ
  | [] => ([], 1)
  | t :: ts =>
    let a := shiftTileC dr dc t
    let r := shiftWitnessC dr dc ts
    (a.1 :: r.1, a.2 + r.2 + 1)

/-- Counted bounding-box scan computing `(minRow, maxRow, minCol)` and cell count. -/
def boundsAccC : ℤ → ℤ → ℤ → List Cell → (ℤ × ℤ × ℤ) × ℕ
  | r0, r1, c0, [] => ((r0, r1, c0), 1)
  | r0, r1, c0, p :: ps =>
    let r := boundsAccC (min r0 p.1) (max r1 p.1) (min c0 p.2) ps
    (r.1, r.2 + 1)

/-- Counted scan finding `(minCol - c0, maxCol - c0)` among cells of `L` in row `r`. -/
def rowSpanAccC (r c0 : ℤ) : Option RowInterval → List Cell → Option RowInterval × ℕ
  | acc, [] => (acc, 1)
  | acc, p :: ps =>
    let acc' :=
      if p.1 = r then
        match acc with
        | none => some (p.2 - c0, p.2 - c0)
        | some (lo, hi) => some (min lo (p.2 - c0), max hi (p.2 - c0))
      else acc
    let res := rowSpanAccC r c0 acc' ps
    (res.1, res.2 + 1)

/-- Counted construction of `k` row intervals starting at row `r`, columns shifted by `-c0`. -/
def buildRowsC (c0 : ℤ) (L : List Cell) : ℤ → ℕ → Shape × ℕ
  | _, 0 => ([], 1)
  | r, k + 1 =>
    let row := rowSpanAccC r c0 none L
    let rest := buildRowsC c0 L (r + 1) k
    (row.1 :: rest.1, row.2 + rest.2 + 1)

/-- Computable polynomial-time decider and witness-recovery procedure
returning `(witness?, steps)`. Under the input promise that `L : List Cell` is
a duplicate-free list whose cell set `R = L.toFinset` at arbitrary integer
coordinates is orthogonally convex (including the empty-set convention `R = ∅`,
for which `solveCellsCost [] = (some [], 1)`), `orthoconvex_polytime_decider`
guarantees exact L-tromino tileability decision, valid tiling witness recovery
(`ExactCover` and `IsTiling`), and the cubic counted-step bound
`≤ 2 ^ 3952 * (R.card + 1) ^ 3`. Inputs outside this promise are not guaranteed
to be decided faithfully. -/
def solveCellsCost : List Cell → Option Witness × ℕ
  | [] => (some [], 1)
  | p :: ps =>
    let L := p :: ps
    let b := boundsAccC p.1 p.1 p.2 ps
    let r0 := b.1.1
    let r1 := b.1.2.1
    let c0 := b.1.2.2
    let h := min (r1 - r0 + 1).toNat b.2
    let sh := buildRowsC c0 L r0 h
    let dec := decideCost sh.1
    match dec.1 with
    | none => (none, b.2 + sh.2 + dec.2 + 1)
    | some w =>
      let sw := shiftWitnessC r0 c0 w
      (some sw.1, b.2 + sh.2 + dec.2 + sw.2 + 1)

/-! ## Headline theorem -/

/-- **Main Theorem** (Theorem 1 of the companion preprint):
For every finite edge-connected row- and column-convex set `R = L.toFinset`
of `n = R.card` square-grid cells (and also `R = ∅`), given as any
duplicate-free list `L : List Cell` at arbitrary grid coordinates, the explicit
computable algorithm `solveCellsCost L` decides whether the four orientations
of an L-tromino tile `R`, recovers a valid tiling witness (`ExactCover` and
`IsTiling`) on every positive instance, and finishes in at most
`2 ^ 3952 * (n + 1) ^ 3` counted algorithmic steps (measured by the explicitly
instrumented recursive-step counter returned in `(solveCellsCost L).2`). -/
theorem orthoconvex_polytime_decider (L : List Cell)
    (hnodup : L.Nodup) (horth : Orthoconvex L.toFinset) :
    ((solveCellsCost L).1.isSome = true ↔ Tileable L.toFinset) ∧
    (∀ w : Witness, (solveCellsCost L).1 = some w →
      ExactCover L.toFinset w ∧
      IsTiling L.toFinset (w.map List.toFinset).toFinset) ∧
    (solveCellsCost L).2 ≤ 2 ^ 3952 * (L.toFinset.card + 1) ^ 3 := by
  sorry

end LTrominoOrthoconvexMain
