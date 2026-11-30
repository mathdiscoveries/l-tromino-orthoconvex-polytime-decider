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
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Lattice.Nat

/-!
The definitions of `LTrominoOrthoconvexDecide.Spec`, copied verbatim (by
`decide-proof/mk_defs.py` in the run folder) so the proof library can use
them without importing the frozen Spec, whose theorems the gate compares
with the proved ones in `Basic.lean`.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexDecide

/-! ## Reused definitions (verbatim copies) -/

/-- A cell `(row, column)`. Copy of `LTrominoOrthoconvexWitness.Cell`. -/
abbrev Cell := ℤ × ℤ

/-- A positive answer: a list of tiles, each a list of cells. Copy of
`LTrominoOrthoconvexWitness.Witness`. -/
abbrev Witness := List (List Cell)

/-- Four cell centres of a unit square anchored at (row, col). Copy of
`LTrominoOrthoconvexWitness.corners`. -/
def corners (row col : ℤ) : Finset Cell :=
  ({row, row + 1} : Finset ℤ) ×ˢ ({col, col + 1} : Finset ℤ)

/-- A witness entry lists three distinct corners of some unit square. Copy
of `LTrominoOrthoconvexWitness.LegalTile`. -/
def LegalTile (tile : List Cell) : Prop :=
  tile.length = 3 ∧ tile.toFinset.card = 3 ∧
    ∃ row col : ℤ, tile.toFinset ⊆ corners row col

/-- Copy of `LTrominoOrthoconvexWitness.checkTile`. -/
def checkTile (tile : List Cell) : Bool :=
  match tile with
  | [a, b, c] => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c) &&
      decide (max a.1 (max b.1 c.1) - min a.1 (min b.1 c.1) = 1) &&
      decide (max a.2 (max b.2 c.2) - min a.2 (min b.2 c.2) = 1)
  | _ => false

/-- A positive witness covers precisely the supplied cells, each exactly once.
Copy of `LTrominoOrthoconvexWitness.ExactCover`. -/
def ExactCover (region : Finset Cell) (tiles : Witness) : Prop :=
  (∀ tile ∈ tiles, LegalTile tile) ∧
    ∀ cell : Cell, tiles.flatten.count cell = if cell ∈ region then 1 else 0

/-- The candidate can be absent (the decider's null response). Copy of
`LTrominoOrthoconvexWitness.accepts`. -/
def accepts (region : Finset Cell) (candidate : Option Witness) : Bool :=
  match candidate with
  | none => false
  | some tiles =>
      tiles.all checkTile && decide tiles.flatten.Nodup && (tiles.flatten.toFinset == region)

/-- A row interval `(left, right)`, inclusive at both ends. Copy of
`LTrominoOrthoconvexBlind.RowInterval`. -/
abbrev RowInterval : Type := ℤ × ℤ

/-- The shape input: entry `i` (0-based) is row `i`; `none` is an empty row.
Copy of `LTrominoOrthoconvexBlind.Shape`. -/
abbrev Shape : Type := List (Option RowInterval)

/-- Enumeration of the shape's cells, row by row (row index = 0-based list
position), columns from `left` to `right` inclusive. Copy of
`LTrominoOrthoconvexBlind.shapeCells`. -/
def shapeCells (s : Shape) : List Cell :=
  s.zipIdx.flatMap fun x =>
    match x with
    | (some (l, r), i) =>
        (List.range (r - l + 1).toNat).map fun (k : ℕ) => ((i : ℤ), l + (k : ℤ))
    | (none, _) => []

/-! ## Shared definitions -/

/-- The region of a row-interval input: the set of its cells. -/
def region (s : Shape) : Finset Cell := (shapeCells s).toFinset

/-- An L placement: a unit square of cell centres with one corner removed. -/
def IsL (P : Finset Cell) : Prop :=
  ∃ r c : ℤ, ∃ q ∈ corners r c, P = (corners r c).erase q

/-- A tiling of `R`: pairwise disjoint L placements whose union is `R`. -/
def IsTiling (R : Finset Cell) (τ : Finset (Finset Cell)) : Prop :=
  (∀ P ∈ τ, IsL P) ∧ (τ : Set (Finset Cell)).PairwiseDisjoint id ∧ τ.sup id = R

/-- `R` has a tiling by L-trominoes in all four orientations. -/
def Tileable (R : Finset Cell) : Prop := ∃ τ, IsTiling R τ

/-- Every row meets `R` in an interval. -/
def RowConvex (R : Finset Cell) : Prop :=
  ∀ r a b c : ℤ, (r, a) ∈ R → (r, b) ∈ R → a ≤ c → c ≤ b → (r, c) ∈ R

/-- Every column meets `R` in an interval. -/
def ColConvex (R : Finset Cell) : Prop :=
  ∀ c a b r : ℤ, (a, c) ∈ R → (b, c) ∈ R → a ≤ r → r ≤ b → (r, c) ∈ R

/-- Two cells share an edge: same row and adjacent columns, or same column
and adjacent rows. -/
def GridAdj (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
    (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

/-- The cells of `R` are connected through shared edges: the grid graph
induced on `R` is connected (so in particular `R` is nonempty). -/
def EdgeConnected (R : Finset Cell) : Prop :=
  ((SimpleGraph.fromRel GridAdj).induce (R : Set Cell)).Connected

/-- The source's region class. Proof: "Let R be a finite edge-connected set
of n square-grid cells. Every row and every column meets R in an interval or
the empty set." Statement, P1: "every line parallel to a coordinate axis
meets the region in an interval or the empty set". The empty region is
admitted by convention ("It also handles the empty input by convention"). -/
def Orthoconvex (R : Finset Cell) : Prop :=
  R = ∅ ∨ (RowConvex R ∧ ColConvex R ∧ EdgeConnected R)

/-! ## Piece (2a): the per-collar local relation -/

/-- Row `r` of the collar of the seam at `x` lies in `R`: the cells of row
`r` in columns `x - 4 .. x + 3`. The seam at `x` is the grid line between
columns `x - 1` and `x`. Proof: "For each seam its collar consists of the
four columns on either side." -/
def CollarRow (R : Finset Cell) (x r : ℤ) : Prop :=
  ∀ c : ℤ, x - 4 ≤ c → c ≤ x + 3 → (r, c) ∈ R

/-- The seam edge between `(r, x - 1)` and `(r, x)` is deleted: `x` is a
designated seam (`x ≡ o` modulo 8) and the 26-by-8 rectangle of rows
`r - 13 .. r + 12` and the collar's columns lies in `R`. Proof: "Choose every
eighth vertical grid seam, between columns 8j-1 and 8j." This is every edge
the surgery can remove (the maximal cut), not only the proof's edges whose
two ends have delta above 32 (see `surgery_G`). -/
def Deleted (R : Finset Cell) (o x r : ℤ) : Prop :=
  (x - o) % 8 = 0 ∧ ∀ s : ℤ, r - 13 ≤ s → s ≤ r + 12 → CollarRow R x s

/-- An allowed placement: an L inside `R` whose horizontal grid edge (its two
cells in one row) is not a deleted seam edge. An L's other grid edge is
vertical, and no vertical edge is deleted. -/
def Allowed (R : Finset Cell) (o : ℤ) (P : Finset Cell) : Prop :=
  IsL P ∧ P ⊆ R ∧ ∀ r x : ℤ, (r, x - 1) ∈ P → (r, x) ∈ P → ¬ Deleted R o x r

/-- The least row of a cell of `P` (`0` for the empty set, which is never a
placement). -/
def minRow (P : Finset Cell) : ℤ :=
  if h : P.Nonempty then P.inf' h Prod.fst else 0

/-- `P` lies in the collar's columns `x - 4 .. x + 3` and its least row is in
`[L, U]`. -/
def InCollar (x L U : ℤ) (P : Finset Cell) : Prop :=
  (∀ p ∈ P, x - 4 ≤ p.2 ∧ p.2 ≤ x + 3) ∧ L ≤ minRow P ∧ minRow P ≤ U

/-- `P` has a cell in column `x - 1` and a cell in column `x`: it crosses the
seam at `x`. -/
def CrossesSeam (x : ℤ) (P : Finset Cell) : Prop :=
  (∃ p ∈ P, p.2 = x - 1) ∧ ∃ p ∈ P, p.2 = x

/-- The Manhattan distance from `p` to the nearest cell outside `R`. Proof:
"Write delta(v) for the Manhattan distance from a cell v to an absent cell of
the infinite grid." `R` is finite, so the set of distances is nonempty and
`sInf` is its least element. -/
noncomputable def delta (R : Finset Cell) (p : Cell) : ℕ :=
  sInf {d : ℕ | ∃ q : Cell, q ∉ R ∧ (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = d}

/-- An L inside `R` all of whose grid edges belong to the proof's graph `G`:
"Form the plane grid graph G on R by keeping every vertical edge and every
non-designated horizontal edge. Keep a designated seam edge if at least one
endpoint has delta at most 32." -/
def AllowedG (R : Finset Cell) (o : ℤ) (P : Finset Cell) : Prop :=
  IsL P ∧ P ⊆ R ∧ ∀ r x : ℤ, (r, x - 1) ∈ P → (r, x) ∈ P → (x - o) % 8 = 0 →
    delta R (r, x - 1) ≤ 32 ∨ delta R (r, x) ≤ 32

/-! ## Piece (2b): the sweep order -/

/-- Ends of row `r` of the input (`(0, -1)` for a missing or empty row). -/
def rowEnds (s : Shape) (r : ℤ) : ℤ × ℤ :=
  if 0 ≤ r then (match s[r.toNat]? with | some (some e) => e | _ => (0, -1))
  else (0, -1)

/-- The block label of a cell in column `c` of a row with ends `e`:
`max ((l + 3) / 8) (min c (u - 3) / 8)`, with `/` floor division (`Int.ediv`
by 8). Equivalently, the row is cut at its complete seams (multiples `x` of
8 with `l + 4 ≤ x ≤ u - 3`) and the pieces are numbered upward from
`(l + 3) / 8`. -/
def blockLabel (e : ℤ × ℤ) (c : ℤ) : ℤ :=
  max ((e.1 + 3) / 8) (min c (e.2 - 3) / 8)

/-- The block label of cell `p` of shape `s`. -/
def label (s : Shape) (p : Cell) : ℤ := blockLabel (rowEnds s p.1) p.2

/-- The sweep key of a cell: its block label, its row, its column. -/
def sweepKey (s : Shape) (p : Cell) : ℤ × ℤ × ℤ := (label s p, p.1, p.2)

/-- Lexicographic order on triples of integers. -/
abbrev LexLe (a b : ℤ × ℤ × ℤ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)))

/-- The cells of `s` sorted by sweep key (by block label, then row, then
column). -/
def sweepOrder (s : Shape) : List Cell :=
  (shapeCells s).insertionSort fun p q => LexLe (sweepKey s p) (sweepKey s q)

/-- Strict (row, column) order on cells. -/
def CellLt (p q : Cell) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- The four L placements whose least cell in (row, column) order is
`(r, c)`, each listed in increasing (row, column) order: the square at
`(r, c)` without `(r + 1, c + 1)`, without `(r + 1, c)`, without `(r, c + 1)`,
and the square at `(r, c - 1)` without `(r, c - 1)`. -/
def lsAt (r c : ℤ) : List (List Cell) :=
  [[(r, c), (r, c + 1), (r + 1, c)],
   [(r, c), (r, c + 1), (r + 1, c + 1)],
   [(r, c), (r + 1, c), (r + 1, c + 1)],
   [(r, c), (r + 1, c - 1), (r + 1, c)]]

/-- Cells strictly after position `i` that lie in a placement meeting the
first `i + 1` cells: the only cells a sweep state can hold after position
`i`. -/
def frontier (L : List Cell) (Ps : List (List Cell)) (i : ℕ) : Finset Cell :=
  ((L.drop (i + 1)).filter fun u =>
    Ps.any fun P => P.contains u && P.any fun w => (L.take (i + 1)).contains w
  ).toFinset

/-! ## The decider, with its step count

Each function returns `(value, steps)`; see the cost model in the module
documentation. -/

/-- Entry `k` of a list (`l[k]?`), one step per entry passed. -/
def nthC {α : Type} : List α → ℕ → Option α × ℕ
  | [], _ => (none, 1)
  | a :: _, 0 => (some a, 1)
  | _ :: l, k + 1 =>
    let r := nthC l k
    (r.1, r.2 + 1)

/-- `rowEnds`, counted: the lookup of row `r`. -/
def rowEndsC (s : Shape) (r : ℤ) : (ℤ × ℤ) × ℕ :=
  if 0 ≤ r then
    let e := nthC s r.toNat
    ((match e.1 with
      | some (some x) => x
      | _ => (0, -1)), e.2 + 1)
  else ((0, -1), 1)

/-- Whether `p` is a cell of `s`, counted. -/
def memC (s : Shape) (p : Cell) : Bool × ℕ :=
  let e := rowEndsC s p.1
  (decide (e.1.1 ≤ p.2 ∧ p.2 ≤ e.1.2), e.2 + 1)

/-- `label`, counted. -/
def labelC (s : Shape) (p : Cell) : ℤ × ℕ :=
  let e := rowEndsC s p.1
  (blockLabel e.1 p.2, e.2 + 1)

/-- Whether the sweep key of `p` is at most that of `q`, counted. -/
def keyLeC (s : Shape) (p q : Cell) : Bool × ℕ :=
  let a := labelC s p
  let b := labelC s q
  (decide (LexLe (a.1, p.1, p.2) (b.1, q.1, q.2)), a.2 + b.2 + 1)

/-- Insert `p` before the first entry whose key is at least its own
(`List.orderedInsert`), counted. -/
def insertC (s : Shape) (p : Cell) : List Cell → List Cell × ℕ
  | [] => ([p], 1)
  | q :: l =>
    let c := keyLeC s p q
    if c.1 then (p :: q :: l, c.2 + 1)
    else
      let r := insertC s p l
      (q :: r.1, c.2 + r.2 + 1)

/-- Insertion sort by sweep key (`List.insertionSort`), counted. -/
def sortC (s : Shape) : List Cell → List Cell × ℕ
  | [] => ([], 1)
  | p :: l =>
    let r := sortC s l
    let a := insertC s p r.1
    (a.1, r.2 + a.2 + 1)

/-- The cells `(i, c), (i, c + 1), …, (i, c + k - 1)` in front of `tail`,
one step per cell. -/
def rowCellsC (i : ℤ) : ℤ → ℕ → List Cell → List Cell × ℕ
  | _, 0, tail => (tail, 1)
  | c, k + 1, tail =>
    let r := rowCellsC i (c + 1) k tail
    ((i, c) :: r.1, r.2 + 1)

/-- The cells of the rows of `s`, the first of them being row `i`,
counted. -/
def cellsFromC : ℕ → Shape → List Cell × ℕ
  | _, [] => ([], 1)
  | i, row :: s =>
    let r := cellsFromC (i + 1) s
    match row with
    | some (l, u) =>
      let a := rowCellsC (i : ℤ) l (u - l + 1).toNat r.1
      (a.1, r.2 + a.2 + 1)
    | none => (r.1, r.2 + 1)

/-- `shapeCells`, counted. -/
def cellsC (s : Shape) : List Cell × ℕ := cellsFromC 0 s

/-- Row `r` holds the collar of the seam at `x` (columns `x - 4 .. x + 3`),
counted. -/
def collarRowC (s : Shape) (x r : ℤ) : Bool × ℕ :=
  let e := rowEndsC s r
  (decide (e.1.1 ≤ x - 4 ∧ x + 3 ≤ e.1.2), e.2 + 1)

/-- Rows `r, r + 1, …, r + k - 1` all hold the collar of the seam at `x`,
counted. -/
def collarRowsC (s : Shape) (x : ℤ) : ℤ → ℕ → Bool × ℕ
  | _, 0 => (true, 1)
  | r, k + 1 =>
    let a := collarRowC s x r
    if a.1 then
      let b := collarRowsC s x (r + 1) k
      (b.1, a.2 + b.2 + 1)
    else (false, a.2 + 1)

/-- `Deleted (region s) 0 x r`, counted. -/
def deletedC (s : Shape) (x r : ℤ) : Bool × ℕ :=
  if x % 8 = 0 then
    let a := collarRowsC s x (r - 13) 26
    (a.1, a.2 + 1)
  else (false, 1)

/-- For every `b` in the list with `b` the right neighbour of `a` in its row,
the edge between them is not deleted; counted. -/
def pairsOkC (s : Shape) (a : Cell) : List Cell → Bool × ℕ
  | [] => (true, 1)
  | b :: l =>
    let r := pairsOkC s a l
    if a.1 = b.1 ∧ a.2 + 1 = b.2 then
      let d := deletedC s b.2 a.1
      (!d.1 && r.1, d.2 + r.2 + 1)
    else (r.1, r.2 + 1)

/-- No horizontal edge between two cells of `P` (`a` from the second
argument) is deleted; counted. -/
def edgesOkC (s : Shape) (P : List Cell) : List Cell → Bool × ℕ
  | [] => (true, 1)
  | a :: l =>
    let x := pairsOkC s a P
    let r := edgesOkC s P l
    (x.1 && r.1, x.2 + r.2 + 1)

/-- Every cell of the list is a cell of `s`; counted. -/
def allInC (s : Shape) : List Cell → Bool × ℕ
  | [] => (true, 1)
  | p :: l =>
    let a := memC s p
    let r := allInC s l
    (a.1 && r.1, a.2 + r.2 + 1)

/-- The allowed placements of the list, in front of `tail`; counted. -/
def filterAllowedC (s : Shape) : List (List Cell) → List (List Cell) → List (List Cell) × ℕ
  | [], tail => (tail, 1)
  | P :: l, tail =>
    let a := allInC s P
    let b := edgesOkC s P P
    let r := filterAllowedC s l tail
    (if a.1 && b.1 then P :: r.1 else r.1, a.2 + b.2 + r.2 + 1)

/-- For each cell of the list, the allowed placements whose least cell it is;
counted. -/
def allowedC (s : Shape) : List Cell → List (List Cell) × ℕ
  | [] => ([], 1)
  | p :: l =>
    let r := allowedC s l
    let a := filterAllowedC s (lsAt p.1 p.2) r.1
    (a.1, r.2 + a.2 + 1)

/-- The position of the first occurrence of `p` in a list, counted. -/
def indexC (p : Cell) : List Cell → Option ℕ × ℕ
  | [] => (none, 1)
  | q :: l =>
    if p = q then (some 0, 1)
    else
      let r := indexC p l
      ((match r.1 with
        | some k => some (k + 1)
        | none => none), r.2 + 1)

/-- Insert `k` into an increasing list of naturals; `none` if `k` is already
there. Counted. -/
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

/-- The positions in `L` of the cells of `P`, as an increasing list; `none`
if a cell of `P` is not in `L` or two cells of `P` have the same position.
Counted. -/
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

/-- A placement prepared for the sweep: its first position in `L`, its other
positions (increasing), and its cells. -/
abbrev Prepared := ℕ × List ℕ × List Cell

/-- The placements of `Ps` whose cells are distinct cells of `L`, prepared;
counted. -/
def prepC (L : List Cell) : List (List Cell) → List Prepared × ℕ
  | [] => ([], 1)
  | P :: Ps =>
    let a := positionsC L P
    let r := prepC L Ps
    match a.1 with
    | some (k :: ks) => ((k, ks, P) :: r.1, a.2 + r.2 + 1)
    | _ => (r.1, a.2 + r.2 + 1)

/-- A sweep state: the positions, at or after the current one, already
covered (an increasing list), and the placements chosen so far. -/
abbrev State := List ℕ × Witness

/-- Equality of two lists of naturals, counted. -/
def eqNatsC : List ℕ → List ℕ → Bool × ℕ
  | [], [] => (true, 1)
  | a :: A, b :: B =>
    if a = b then
      let r := eqNatsC A B
      (r.1, r.2 + 1)
    else (false, 1)
  | _, _ => (false, 1)

/-- Append state `x` to `acc` unless a state with the same covered positions
is already there (the first witness is kept); counted. -/
def addStateC (x : State) : List State → List State × ℕ
  | [] => ([x], 1)
  | y :: acc =>
    let e := eqNatsC x.1 y.1
    if e.1 then (y :: acc, e.2 + 1)
    else
      let r := addStateC x acc
      (y :: r.1, e.2 + r.2 + 1)

/-- Insert every position of the first list into the second; `none` on a
collision. Counted. -/
def insertAllC : List ℕ → List ℕ → Option (List ℕ) × ℕ
  | [], A => (some A, 1)
  | k :: ks, A =>
    let a := insertNatC k A
    match a.1 with
    | some B =>
      let r := insertAllC ks B
      (r.1, a.2 + r.2 + 1)
    | none => (none, a.2 + 1)

/-- The successors of state `x` by each candidate placement that misses its
covered positions, added to `acc`; counted. -/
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

/-- The successors of state `x` at position `i`, added to `acc`: if position
`i` is covered, drop it; otherwise branch on the candidates (the prepared
placements whose first position is `i`). Counted. -/
def succC (i : ℕ) (cands : List Prepared) (x : State) (acc : List State) :
    List State × ℕ :=
  match x.1 with
  | k :: A =>
    if k = i then
      let b := addStateC (A, x.2) acc
      (b.1, b.2 + 1)
    else branchC x cands acc
  | [] => branchC x cands acc

/-- One sweep step at position `i` over a list of states; counted. -/
def stepC (i : ℕ) (cands : List Prepared) : List State → List State → List State × ℕ
  | [], acc => (acc, 1)
  | x :: xs, acc =>
    let a := succC i cands x acc
    let r := stepC i cands xs a.1
    (r.1, a.2 + r.2 + 1)

/-- The prepared placements whose first position is `i`; counted. -/
def candsC (i : ℕ) : List Prepared → List Prepared × ℕ
  | [] => ([], 1)
  | q :: qs =>
    let r := candsC i qs
    (if q.1 = i then q :: r.1 else r.1, r.2 + 1)

/-- Sweep positions `i, i + 1, …`, one per entry of the list; counted. -/
def runC (Qs : List Prepared) : ℕ → List Cell → List State → List State × ℕ
  | _, [], xs => (xs, 1)
  | i, _ :: L, xs =>
    let c := candsC i Qs
    let a := stepC i c.1 xs []
    let r := runC Qs (i + 1) L a.1
    (r.1, c.2 + a.2 + r.2 + 1)

/-- The exact-cover sweep along `L` with placements `Ps`, counted: the
witness of the first surviving state, or `none`. -/
def sweepC (L : List Cell) (Ps : List (List Cell)) : Option Witness × ℕ :=
  let q := prepC L Ps
  let r := runC q.1 0 L [([], [])]
  match r.1 with
  | x :: _ => (some x.2, q.2 + r.2 + 1)
  | [] => (none, q.2 + r.2 + 1)

/-- The decider with its step count: the cells, their sweep order, the
allowed placements, the sweep. -/
def decideCost (s : Shape) : Option Witness × ℕ :=
  let c := cellsC s
  let o := sortC s c.1
  let a := allowedC s c.1
  let w := sweepC o.1 a.1
  (w.1, c.2 + o.2 + a.2 + w.2)

/-! ## Piece (2b): the allowed placements and the width -/

/-- The allowed placements (seam residue 0), each as the list of its three
cells. -/
def allowedList (s : Shape) : List (List Cell) := (allowedC s (shapeCells s)).1

/-! ## Piece (3): the dynamic programme -/

/-- The exact-cover sweep along `L` with placements `Ps`. -/
def sweep (L : List Cell) (Ps : List (List Cell)) : Option Witness :=
  (sweepC L Ps).1

/-- The sweep states after the first `i + 1` cells of `L`. -/
def statesAt (L : List Cell) (Ps : List (List Cell)) (i : ℕ) : List State :=
  (runC (prepC L Ps).1 0 (L.take (i + 1)) [([], [])]).1

/-- The decider: the first component of `decideCost`. -/
def decideTiling (s : Shape) : Option Witness := (decideCost s).1

/-! ## Piece (4): the running time -/

end LTrominoOrthoconvexDecide
