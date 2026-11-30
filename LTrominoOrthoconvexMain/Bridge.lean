/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexMain.Defs
public import LTrominoOrthoconvexDecide

/-!
Definitional and structural-induction bridges equating every copied decider
function in `LTrominoOrthoconvexMain.Defs` with its counterpart in
`LTrominoOrthoconvexDecide.Defs`.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexMain

theorem nthC_eq {α : Type} (l : List α) (k : ℕ) :
    nthC l k = LTrominoOrthoconvexDecide.nthC l k := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [nthC, LTrominoOrthoconvexDecide.nthC, ih]

theorem rowEndsC_eq (s : Shape) (r : ℤ) :
    rowEndsC s r = LTrominoOrthoconvexDecide.rowEndsC s r := by
  simp only [rowEndsC, LTrominoOrthoconvexDecide.rowEndsC, nthC_eq]
  split_ifs
  · cases (LTrominoOrthoconvexDecide.nthC s r.toNat).1 with
    | none => rfl
    | some o => cases o <;> rfl
  · rfl

theorem memC_eq (s : Shape) (p : Cell) :
    memC s p = LTrominoOrthoconvexDecide.memC s p := by
  simp only [memC, LTrominoOrthoconvexDecide.memC, rowEndsC_eq]

theorem labelC_eq (s : Shape) (p : Cell) :
    labelC s p = LTrominoOrthoconvexDecide.labelC s p := by
  simp only [labelC, LTrominoOrthoconvexDecide.labelC, rowEndsC_eq]
  rfl

theorem keyLeC_eq (s : Shape) (p q : Cell) :
    keyLeC s p q = LTrominoOrthoconvexDecide.keyLeC s p q := by
  simp only [keyLeC, LTrominoOrthoconvexDecide.keyLeC, labelC_eq]

theorem insertC_eq (s : Shape) (p : Cell) (l : List Cell) :
    insertC s p l = LTrominoOrthoconvexDecide.insertC s p l := by
  induction l with
  | nil => rfl
  | cons q l ih => simp only [insertC, LTrominoOrthoconvexDecide.insertC, keyLeC_eq, ih]

theorem sortC_eq (s : Shape) (l : List Cell) :
    sortC s l = LTrominoOrthoconvexDecide.sortC s l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [sortC, LTrominoOrthoconvexDecide.sortC, ih, insertC_eq]

theorem rowCellsC_eq (i : ℤ) (c : ℤ) (k : ℕ) (tail : List Cell) :
    rowCellsC i c k tail = LTrominoOrthoconvexDecide.rowCellsC i c k tail := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => simp only [rowCellsC, LTrominoOrthoconvexDecide.rowCellsC, ih]

theorem cellsFromC_eq (i : ℕ) (s : Shape) :
    cellsFromC i s = LTrominoOrthoconvexDecide.cellsFromC i s := by
  induction s generalizing i with
  | nil => rfl
  | cons row s ih =>
    cases row with
    | none => simp only [cellsFromC, LTrominoOrthoconvexDecide.cellsFromC, ih]
    | some lu =>
      rcases lu with ⟨l, u⟩
      simp only [cellsFromC, LTrominoOrthoconvexDecide.cellsFromC, ih, rowCellsC_eq]

theorem cellsC_eq (s : Shape) :
    cellsC s = LTrominoOrthoconvexDecide.cellsC s :=
  cellsFromC_eq 0 s

theorem collarRowC_eq (s : Shape) (x r : ℤ) :
    collarRowC s x r = LTrominoOrthoconvexDecide.collarRowC s x r := by
  simp only [collarRowC, LTrominoOrthoconvexDecide.collarRowC, rowEndsC_eq]

theorem collarRowsC_eq (s : Shape) (x r : ℤ) (k : ℕ) :
    collarRowsC s x r k = LTrominoOrthoconvexDecide.collarRowsC s x r k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => simp only [collarRowsC, LTrominoOrthoconvexDecide.collarRowsC, collarRowC_eq, ih]

theorem deletedC_eq (s : Shape) (x r : ℤ) :
    deletedC s x r = LTrominoOrthoconvexDecide.deletedC s x r := by
  simp only [deletedC, LTrominoOrthoconvexDecide.deletedC, collarRowsC_eq]

theorem pairsOkC_eq (s : Shape) (a : Cell) (l : List Cell) :
    pairsOkC s a l = LTrominoOrthoconvexDecide.pairsOkC s a l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [pairsOkC, LTrominoOrthoconvexDecide.pairsOkC, deletedC_eq, ih]

theorem edgesOkC_eq (s : Shape) (P l : List Cell) :
    edgesOkC s P l = LTrominoOrthoconvexDecide.edgesOkC s P l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [edgesOkC, LTrominoOrthoconvexDecide.edgesOkC, pairsOkC_eq, ih]

theorem allInC_eq (s : Shape) (l : List Cell) :
    allInC s l = LTrominoOrthoconvexDecide.allInC s l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [allInC, LTrominoOrthoconvexDecide.allInC, memC_eq, ih]

theorem filterAllowedC_eq (s : Shape) (l tail : List (List Cell)) :
    filterAllowedC s l tail = LTrominoOrthoconvexDecide.filterAllowedC s l tail := by
  induction l with
  | nil => rfl
  | cons P l ih =>
    simp only [filterAllowedC, LTrominoOrthoconvexDecide.filterAllowedC, allInC_eq, edgesOkC_eq, ih]

theorem allowedC_eq (s : Shape) (l : List Cell) :
    allowedC s l = LTrominoOrthoconvexDecide.allowedC s l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [allowedC, LTrominoOrthoconvexDecide.allowedC, ih, filterAllowedC_eq]
    rfl

theorem indexC_eq (p : Cell) (l : List Cell) :
    indexC p l = LTrominoOrthoconvexDecide.indexC p l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [indexC, LTrominoOrthoconvexDecide.indexC, ih]
    split_ifs
    · rfl
    · cases (LTrominoOrthoconvexDecide.indexC p l).1 <;> rfl

theorem insertNatC_eq (k : ℕ) (A : List ℕ) :
    insertNatC k A = LTrominoOrthoconvexDecide.insertNatC k A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [insertNatC, LTrominoOrthoconvexDecide.insertNatC, ih]
    split_ifs
    · rfl
    · rfl
    · cases (LTrominoOrthoconvexDecide.insertNatC k A).1 <;> rfl

theorem positionsC_eq (L P : List Cell) :
    positionsC L P = LTrominoOrthoconvexDecide.positionsC L P := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    simp only [positionsC, LTrominoOrthoconvexDecide.positionsC, ih, indexC_eq, insertNatC_eq]
    cases (LTrominoOrthoconvexDecide.positionsC L P).1 <;>
      cases (LTrominoOrthoconvexDecide.indexC p L).1 <;> rfl

theorem prepC_eq (L : List Cell) (Ps : List (List Cell)) :
    prepC L Ps = LTrominoOrthoconvexDecide.prepC L Ps := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih =>
    simp only [prepC, LTrominoOrthoconvexDecide.prepC, positionsC_eq, ih]
    cases (LTrominoOrthoconvexDecide.positionsC L P).1 with
    | none => rfl
    | some ks => cases ks <;> rfl

theorem eqNatsC_eq (A B : List ℕ) :
    eqNatsC A B = LTrominoOrthoconvexDecide.eqNatsC A B := by
  induction A generalizing B with
  | nil => cases B <;> rfl
  | cons a A ih =>
    cases B with
    | nil => rfl
    | cons b B => simp only [eqNatsC, LTrominoOrthoconvexDecide.eqNatsC, ih]

theorem addStateC_eq (x : State) (acc : List State) :
    addStateC x acc = LTrominoOrthoconvexDecide.addStateC x acc := by
  induction acc with
  | nil => rfl
  | cons y acc ih =>
    simp only [addStateC, LTrominoOrthoconvexDecide.addStateC, eqNatsC_eq, ih]

theorem insertAllC_eq (ks A : List ℕ) :
    insertAllC ks A = LTrominoOrthoconvexDecide.insertAllC ks A := by
  induction ks generalizing A with
  | nil => rfl
  | cons k ks ih =>
    simp only [insertAllC, LTrominoOrthoconvexDecide.insertAllC, insertNatC_eq]
    cases (LTrominoOrthoconvexDecide.insertNatC k A).1 with
    | none => rfl
    | some B => simp only [ih]

theorem branchC_eq (x : State) (qs : List Prepared) (acc : List State) :
    branchC x qs acc = LTrominoOrthoconvexDecide.branchC x qs acc := by
  induction qs generalizing acc with
  | nil => rfl
  | cons q qs ih =>
    simp only [branchC, LTrominoOrthoconvexDecide.branchC, insertAllC_eq]
    cases (LTrominoOrthoconvexDecide.insertAllC q.2.1 x.1).1 with
    | none => simp only [ih]
    | some B => simp only [addStateC_eq, ih]

theorem succC_eq (i : ℕ) (cands : List Prepared) (x : State) (acc : List State) :
    succC i cands x acc = LTrominoOrthoconvexDecide.succC i cands x acc := by
  cases h : x.1 with
  | nil => simp only [succC, LTrominoOrthoconvexDecide.succC, h, branchC_eq]
  | cons k A => simp only [succC, LTrominoOrthoconvexDecide.succC, h, addStateC_eq, branchC_eq]

theorem stepC_eq (i : ℕ) (cands : List Prepared) (xs acc : List State) :
    stepC i cands xs acc = LTrominoOrthoconvexDecide.stepC i cands xs acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [stepC, LTrominoOrthoconvexDecide.stepC, succC_eq, ih]

theorem candsC_eq (i : ℕ) (qs : List Prepared) :
    candsC i qs = LTrominoOrthoconvexDecide.candsC i qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [candsC, LTrominoOrthoconvexDecide.candsC, ih]

theorem runC_eq (Qs : List Prepared) (i : ℕ) (L : List Cell) (xs : List State) :
    runC Qs i L xs = LTrominoOrthoconvexDecide.runC Qs i L xs := by
  induction L generalizing i xs with
  | nil => rfl
  | cons p L ih => simp only [runC, LTrominoOrthoconvexDecide.runC, candsC_eq, stepC_eq, ih]

theorem sweepC_eq (L : List Cell) (Ps : List (List Cell)) :
    sweepC L Ps = LTrominoOrthoconvexDecide.sweepC L Ps := by
  simp only [sweepC, LTrominoOrthoconvexDecide.sweepC, prepC_eq, runC_eq]
  cases (LTrominoOrthoconvexDecide.runC (LTrominoOrthoconvexDecide.prepC L Ps).1 0 L [([], [])]).1 <;>
    rfl

theorem decideCost_eq (s : Shape) :
    decideCost s = LTrominoOrthoconvexDecide.decideCost s := by
  simp only [decideCost, LTrominoOrthoconvexDecide.decideCost, cellsC_eq, sortC_eq, allowedC_eq,
    sweepC_eq]

end LTrominoOrthoconvexMain
