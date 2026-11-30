/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Logic.Relation

/-!
The definitions of `LTrominoOrthoconvexSeam.Spec`, copied verbatim (by
`mk_defs.py` in the run folder) so the proof library can use them without importing
the frozen Spec, whose theorem the gate compares with the proved one.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexSeam

/-- A profile: the sites of the current row (columns `0, …, 7`) already
covered by tiles started on the preceding row. -/
abbrev Profile := Finset (Fin 8)

/-- The four row shapes. -/
inductive Shape where
  /-- All eight sites are present. -/
  | full
  /-- Site 0 is unavailable. -/
  | noFirst
  /-- Site 7 is unavailable. -/
  | noLast
  /-- Sites 0 and 7 are unavailable. -/
  | noEnds
  deriving DecidableEq

/-- The sites present in a row of shape `m`. -/
def Shape.sites : Shape → Finset (Fin 8)
  | .full => Finset.univ
  | .noFirst => Finset.univ.erase 0
  | .noLast => Finset.univ.erase 7
  | .noEnds => (Finset.univ.erase 0).erase 7

/-- An L-tromino placed on the current row (row `0`) and the next row
(row `1`): the 2-by-2 block at columns `col` and `col + 1`, minus the corner
`gap`, whose row is `gap.1` and whose column is `col + gap.2`. The four values
of `gap` are the four orientations. -/
structure Placement where
  /-- The left column of the 2-by-2 block. -/
  col : Fin 7
  /-- The omitted corner: its row, and its column offset from `col`. -/
  gap : Fin 2 × Fin 2
  deriving DecidableEq

/-- The three cells (row, column) of a placement. -/
def Placement.cells (p : Placement) : Finset (Fin 2 × Fin 8) :=
  Finset.univ.filter fun x =>
    (x.2.val = p.col.val ∨ x.2.val = p.col.val + 1) ∧
      ¬ (x.1 = p.gap.1 ∧ x.2.val = p.col.val + p.gap.2.val)

/-- The columns of the cells of a placement on row `r`. -/
def Placement.row (p : Placement) (r : Fin 2) : Finset (Fin 8) :=
  Finset.univ.filter fun c => (r, c) ∈ p.cells

/-- `P` is a set of pairwise disjoint placements whose current-row cells are
exactly the sites of `m` outside `u` and whose next-row cells are exactly
`v`, where `u` lies inside `m`. -/
def Fills (P : Finset Placement) (m : Shape) (u v : Profile) : Prop :=
  u ⊆ m.sites ∧ (P : Set Placement).PairwiseDisjoint Placement.cells ∧
    P.biUnion (fun p => p.row 0) = m.sites \ u ∧ P.biUnion (fun p => p.row 1) = v

/-- The transfer relation `T_m`: some set of placements fills the row. -/
def T (m : Shape) (u v : Profile) : Prop :=
  ∃ P : Finset Placement, Fills P m u v

/-- The sealed relation `S_m`: some set of placements fills the row without
using the block at columns 3 and 4, so no tile crosses the edge between
columns 3 and 4. -/
def S (m : Shape) (u v : Profile) : Prop :=
  ∃ P : Finset Placement, Fills P m u v ∧ ∀ p ∈ P, p.col ≠ 3

/-- Composition along a word: the relation of the first letter, then the
relation of the rest. The empty word gives equality of profiles. -/
def along (R : Shape → Profile → Profile → Prop) : List Shape → Profile → Profile → Prop
  | [] => Eq
  | m :: w => Relation.Comp (R m) (along R w)

end LTrominoOrthoconvexSeam
