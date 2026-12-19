/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexMain
public import LTrominoOrthoconvexDecide.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Nodup

/-!
Hypothesis-satisfiability witness and complete affirmative/negative definition tests for
`Challenge.lean` (`LTrominoOrthoconvexMain`), including kernel-checked evaluations of
`solveCellsCost` on negative-coordinate orthoconvex inputs.
-/

public section
set_option autoImplicit false

namespace LTrominoOrthoconvexMain.Sanity

open LTrominoOrthoconvexMain

/-! ### Reused definitions match `LTrominoOrthoconvexDecide.Defs` by `rfl` -/

theorem corners_eq : corners = LTrominoOrthoconvexDecide.corners := rfl
theorem legalTile_eq : LegalTile = LTrominoOrthoconvexDecide.LegalTile := rfl
theorem exactCover_eq : ExactCover = LTrominoOrthoconvexDecide.ExactCover := rfl
theorem isL_eq : IsL = LTrominoOrthoconvexDecide.IsL := rfl
theorem isTiling_eq : IsTiling = LTrominoOrthoconvexDecide.IsTiling := rfl
theorem tileable_eq : Tileable = LTrominoOrthoconvexDecide.Tileable := rfl
theorem orthoconvex_eq : Orthoconvex = LTrominoOrthoconvexDecide.Orthoconvex := rfl

/-! ### Every finite cell set admits a duplicate-free list presentation -/

theorem forall_finset_has_list (R : Finset Cell) :
    ∃ L : List Cell, L.Nodup ∧ L.toFinset = R :=
  ⟨R.toList, R.nodup_toList, Finset.toList_toFinset R⟩

/-! ### Concrete negative-coordinate regions -/

def negL : List Cell := [(-5, -3), (-5, -2), (-4, -3)]
def negBar : List Cell := [(-5, -3), (-5, -2), (-5, -1)]
def negRect23 : List Cell := [(-5, -3), (-5, -2), (-5, -1), (-4, -3), (-4, -2), (-4, -1)]
def lShape : Shape := [some (0, 1), some (0, 0)]

private theorem rowConvex_of_check (R : Finset Cell)
    (h : ∀ p ∈ R, ∀ q ∈ R, p.1 = q.1 → ∀ c ∈ Finset.Icc p.2 q.2, (p.1, c) ∈ R) :
    RowConvex R := by
  intro r a b c ha hb hac hcb
  exact h (r, a) ha (r, b) hb rfl c (Finset.mem_Icc.mpr ⟨hac, hcb⟩)

private theorem colConvex_of_check (R : Finset Cell)
    (h : ∀ p ∈ R, ∀ q ∈ R, p.2 = q.2 → ∀ r ∈ Finset.Icc p.1 q.1, (r, p.2) ∈ R) :
    ColConvex R := by
  intro c a b r ha hb har hrb
  exact h (a, c) ha (b, c) hb rfl r (Finset.mem_Icc.mpr ⟨har, hrb⟩)

private theorem edgeConnected_of_center (R : Finset Cell) (z : Cell) (hz : z ∈ R)
    (h : ∀ p ∈ R, p = z ∨ (z ≠ p ∧ ((z.1 = p.1 ∧ (z.2 + 1 = p.2 ∨ p.2 + 1 = z.2)) ∨
      (z.2 = p.2 ∧ (z.1 + 1 = p.1 ∨ p.1 + 1 = z.1))))) :
    EdgeConnected R := by
  rw [EdgeConnected, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨z, hz⟩, ?_⟩
  rintro ⟨p, hp⟩
  rcases h p hp with rfl | ⟨hne, hadj⟩
  · exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl hadj⟩

theorem negL_orthoconvex : Orthoconvex negL.toFinset :=
  Or.inr ⟨rowConvex_of_check _ (by decide +kernel), colConvex_of_check _ (by decide +kernel),
    edgeConnected_of_center _ (-5, -3) (by decide +kernel) (by decide +kernel)⟩

/-- Kernel-bound hypothesis-satisfiability witness for `orthoconvex_polytime_decider` on a
nontrivial negative-coordinate L-tromino. -/
theorem orthoconvex_polytime_decider_nonvacuous :
    ∃ (L : List Cell) (_ : L.Nodup) (_ : Orthoconvex L.toFinset), True :=
  ⟨negL, by decide, negL_orthoconvex, trivial⟩

/-! ### Kernel execution tests of `solveCellsCost` -/

theorem solveCellsCost_negL_aff :
    (solveCellsCost negL).1 = some [[(-5, -3), (-5, -2), (-4, -3)]] := by
  decide +kernel

theorem solveCellsCost_negBar_none :
    (solveCellsCost negBar).1 = none := by
  decide +kernel

theorem solveCellsCost_negBar_neg :
    (solveCellsCost negBar).1 ≠ some [] := by
  decide +kernel

theorem solveCellsCost_negRect23_isSome :
    (solveCellsCost negRect23).1.isSome = true := by
  decide +kernel

theorem solveCellsCost_empty :
    solveCellsCost [] = (some [], 1) := rfl

/-! ### Affirmative and negative tests for every non-Sort Spec definition -/

-- Geometry (11)
theorem corners_aff : corners 0 0 = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
theorem corners_neg : corners 0 0 ≠ ∅ := by decide

theorem legalTile_aff : LegalTile [(-5, -3), (-5, -2), (-4, -3)] :=
  ⟨rfl, by decide, -5, -3, by decide⟩
theorem legalTile_neg : ¬ LegalTile [] := by
  rintro ⟨hlen, -⟩
  exact absurd hlen (by decide)

theorem exactCover_aff : ExactCover negL.toFinset [negL] := by
  refine ⟨?_, ?_⟩
  · intro tile ht
    rw [List.mem_singleton] at ht
    subst ht
    exact legalTile_aff
  · intro p
    have hnd : ([negL] : Witness).flatten.Nodup := by decide +kernel
    have htf : ([negL] : Witness).flatten.toFinset = negL.toFinset := by decide +kernel
    by_cases h : p ∈ ([negL] : Witness).flatten
    · rw [ite_eq_left (by rw [← htf]; exact List.mem_toFinset.mpr h)]
      exact List.count_eq_one_of_mem hnd h
    · rw [ite_eq_right (by rw [← htf]; exact fun hm => h (List.mem_toFinset.mp hm))]
      exact List.count_eq_zero_of_not_mem h

theorem exactCover_neg : ¬ ExactCover negBar.toFinset [] := by
  rintro ⟨-, hcnt⟩
  have h0 := hcnt (-5, -3)
  have hm : (-5, -3) ∈ negBar.toFinset := by decide +kernel
  rw [ite_eq_left hm] at h0
  simp at h0

theorem isL_aff : IsL negL.toFinset :=
  ⟨-5, -3, (-4, -2), by decide, by decide +kernel⟩
theorem isL_neg : ¬ IsL ∅ := by
  rintro ⟨r, c, q, hq, he⟩
  have h1 : ((corners r c).erase q).card = 3 := by
    rw [Finset.card_erase_of_mem hq, corners, Finset.card_product,
      Finset.card_pair (by omega), Finset.card_pair (by omega)]
  rw [← he] at h1
  exact absurd h1 (by decide)

theorem isTiling_aff : IsTiling negL.toFinset {negL.toFinset} := by
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    rw [Finset.mem_singleton] at hP
    subst hP
    exact isL_aff
  · rw [Finset.coe_singleton]
    exact Set.pairwiseDisjoint_singleton _ _
  · rw [Finset.sup_singleton]
    rfl

theorem isTiling_neg : ¬ IsTiling negBar.toFinset ∅ := by
  rintro ⟨-, -, hsup⟩
  have h0 : (-5, -3) ∈ negBar.toFinset := by decide +kernel
  rw [← hsup] at h0
  simp at h0

theorem tileable_aff : Tileable negL.toFinset := ⟨{negL.toFinset}, isTiling_aff⟩
theorem tileable_neg : ¬ Tileable {(0, 0)} := by
  rintro ⟨τ, hL, -, hsup⟩
  have h0 : (0, 0) ∈ τ.sup id := by rw [hsup]; exact Finset.mem_singleton_self _
  obtain ⟨P, hP, -⟩ := Finset.mem_sup.mp h0
  have hsub : P ⊆ {(0, 0)} := by rw [← hsup]; exact Finset.le_sup (f := id) hP
  obtain ⟨r, c, q, hq, rfl⟩ := hL P hP
  have hcard : ((corners r c).erase q).card = 3 := by
    rw [Finset.card_erase_of_mem hq, corners, Finset.card_product,
      Finset.card_pair (by omega), Finset.card_pair (by omega)]
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_singleton] at hle
  omega

theorem rowConvex_aff : RowConvex negL.toFinset :=
  (negL_orthoconvex.resolve_left (by decide +kernel)).1
theorem rowConvex_neg : ¬ RowConvex {(0, 0), (0, 2)} := by
  intro h
  have h1 : (0, 1) ∈ ({(0, 0), (0, 2)} : Finset Cell) :=
    h 0 0 2 1 (by decide) (by decide) (by omega) (by omega)
  exact absurd h1 (by decide)

theorem colConvex_aff : ColConvex negL.toFinset :=
  (negL_orthoconvex.resolve_left (by decide +kernel)).2.1
theorem colConvex_neg : ¬ ColConvex {(0, 0), (2, 0)} := by
  intro h
  have h1 : (1, 0) ∈ ({(0, 0), (2, 0)} : Finset Cell) :=
    h 0 0 2 1 (by decide) (by decide) (by omega) (by omega)
  exact absurd h1 (by decide)

theorem gridAdj_aff : GridAdj (0, 0) (0, 1) := Or.inl ⟨rfl, Or.inl rfl⟩
theorem gridAdj_neg : ¬ GridAdj (0, 0) (1, 1) := by
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega

theorem edgeConnected_aff : EdgeConnected negL.toFinset :=
  (negL_orthoconvex.resolve_left (by decide +kernel)).2.2
theorem edgeConnected_neg : ¬ EdgeConnected ∅ := by
  intro h
  rcases h.nonempty with ⟨⟨p, hp⟩⟩
  exact Finset.notMem_empty p hp

theorem orthoconvex_neg : ¬ Orthoconvex {(0, 0), (0, 2)} := by
  rintro (he | ⟨hrc, -, -⟩)
  · exact absurd he (by decide)
  · exact rowConvex_neg hrc

-- Wrapper frontend (6 remaining + solveCellsCost above)
theorem shiftCell_aff : shiftCell 5 3 (-5, -3) = (0, 0) := by decide
theorem shiftCell_neg : shiftCell 5 3 (-5, -3) ≠ (-5, -3) := by decide

theorem shiftTileC_aff : shiftTileC 5 3 [(-5, -3)] = ([(0, 0)], 2) := by decide
theorem shiftTileC_neg : shiftTileC 5 3 [(-5, -3)] ≠ ([(-5, -3)], 2) := by decide

theorem shiftWitnessC_aff : shiftWitnessC 5 3 [[(-5, -3)]] = ([[(0, 0)]], 4) := by decide
theorem shiftWitnessC_neg : shiftWitnessC 5 3 [[(-5, -3)]] ≠ ([], 4) := by decide

theorem boundsAccC_aff : boundsAccC (-5) (-5) (-3) [(-5, -2), (-4, -3)] = ((-5, -4, -3), 3) := by
  decide
theorem boundsAccC_neg : boundsAccC (-5) (-5) (-3) [(-5, -2), (-4, -3)] ≠ ((0, 0, 0), 3) := by
  decide

theorem rowSpanAccC_aff : rowSpanAccC (-5) (-3) none negL = (some (0, 1), 4) := by decide
theorem rowSpanAccC_neg : rowSpanAccC (-5) (-3) none negL ≠ (none, 4) := by decide

theorem buildRowsC_aff : buildRowsC (-3) negL (-5) 2 = ([some (0, 1), some (0, 0)], 11) := by
  decide
theorem buildRowsC_neg : buildRowsC (-3) negL (-5) 2 ≠ ([], 11) := by decide

-- Core decider helpers (35)
theorem blockLabel_aff : blockLabel (0, 1) 0 = 0 := by decide
theorem blockLabel_neg : blockLabel (0, 1) 0 ≠ 1 := by decide
theorem lexLe_aff : LexLe (0, 0, 0) (0, 0, 1) := Or.inr ⟨rfl, Or.inr ⟨rfl, by decide⟩⟩
theorem lexLe_neg : ¬ LexLe (1, 0, 0) (0, 0, 0) := by rintro (h | ⟨h, _⟩) <;> omega
theorem lsAt_aff : (lsAt 0 0).length = 4 := rfl
theorem lsAt_neg : lsAt 0 0 ≠ [] := by decide
theorem nthC_aff : nthC ([10, 20] : List ℕ) 1 = (some 20, 2) := rfl
theorem nthC_neg : nthC ([] : List ℕ) 0 ≠ (some 0, 1) := by decide
theorem rowEndsC_aff : rowEndsC lShape 0 = ((0, 1), 2) := by decide
theorem rowEndsC_neg : rowEndsC lShape 0 ≠ ((0, 0), 2) := by decide
theorem memC_aff : memC lShape (0, 0) = (true, 3) := by decide
theorem memC_neg : memC lShape (0, 5) ≠ (true, 3) := by decide
theorem labelC_aff : labelC lShape (0, 0) = (0, 3) := by decide
theorem labelC_neg : labelC lShape (0, 0) ≠ (1, 3) := by decide
theorem keyLeC_aff : keyLeC lShape (0, 0) (0, 1) = (true, 7) := by decide
theorem keyLeC_neg : keyLeC lShape (0, 1) (0, 0) ≠ (true, 7) := by decide
theorem insertC_aff : insertC lShape (0, 0) [] = ([(0, 0)], 1) := rfl
theorem insertC_neg : insertC lShape (0, 0) [] ≠ ([], 1) := by decide
theorem sortC_aff : sortC lShape [] = ([], 1) := rfl
theorem sortC_neg : sortC lShape [] ≠ ([(0, 0)], 1) := by decide
theorem rowCellsC_aff : rowCellsC 0 0 0 [] = ([], 1) := rfl
theorem rowCellsC_neg : rowCellsC 0 0 0 [] ≠ ([(0, 0)], 1) := by decide
theorem cellsFromC_aff : cellsFromC 0 [] = ([], 1) := rfl
theorem cellsFromC_neg : cellsFromC 0 [] ≠ ([(0, 0)], 1) := by decide
theorem cellsC_aff : cellsC [] = ([], 1) := rfl
theorem cellsC_neg : cellsC [] ≠ ([(0, 0)], 1) := by decide
theorem collarRowC_aff : collarRowC lShape 0 0 = (false, 3) := by decide
theorem collarRowC_neg : collarRowC lShape 0 0 ≠ (true, 3) := by decide
theorem collarRowsC_aff : collarRowsC lShape 0 0 0 = (true, 1) := rfl
theorem collarRowsC_neg : collarRowsC lShape 0 0 0 ≠ (false, 1) := by decide
theorem deletedC_aff : deletedC lShape 1 0 = (false, 1) := by decide
theorem deletedC_neg : deletedC lShape 1 0 ≠ (true, 1) := by decide
theorem pairsOkC_aff : pairsOkC lShape (0, 0) [] = (true, 1) := rfl
theorem pairsOkC_neg : pairsOkC lShape (0, 0) [] ≠ (false, 1) := by decide
theorem edgesOkC_aff : edgesOkC lShape [] [] = (true, 1) := rfl
theorem edgesOkC_neg : edgesOkC lShape [] [] ≠ (false, 1) := by decide
theorem allInC_aff : allInC lShape [] = (true, 1) := rfl
theorem allInC_neg : allInC lShape [] ≠ (false, 1) := by decide
theorem filterAllowedC_aff : filterAllowedC lShape [] [] = ([], 1) := rfl
theorem filterAllowedC_neg : filterAllowedC lShape [] [] ≠ ([[]], 1) := by decide
theorem allowedC_aff : allowedC lShape [] = ([], 1) := rfl
theorem allowedC_neg : allowedC lShape [] ≠ ([[]], 1) := by decide
theorem indexC_aff : indexC (0, 0) [] = (none, 1) := rfl
theorem indexC_neg : indexC (0, 0) [] ≠ (some 0, 1) := by decide
theorem insertNatC_aff : insertNatC 0 [] = (some [0], 1) := rfl
theorem insertNatC_neg : insertNatC 0 [] ≠ (none, 1) := by decide
theorem positionsC_aff : positionsC [] [] = (some [], 1) := rfl
theorem positionsC_neg : positionsC [] [] ≠ (none, 1) := by decide
theorem prepC_aff : prepC [] [] = ([], 1) := rfl
theorem prepC_neg : prepC [] [] ≠ ([(0, [], [])], 1) := by decide
theorem eqNatsC_aff : eqNatsC [] [] = (true, 1) := rfl
theorem eqNatsC_neg : eqNatsC [] [] ≠ (false, 1) := by decide
theorem addStateC_aff : addStateC ([], []) [] = ([([], [])], 1) := rfl
theorem addStateC_neg : addStateC ([], []) [] ≠ ([], 1) := by decide
theorem insertAllC_aff : insertAllC [] [] = (some [], 1) := rfl
theorem insertAllC_neg : insertAllC [] [] ≠ (none, 1) := by decide
theorem branchC_aff : branchC ([], []) [] [] = ([], 1) := rfl
theorem branchC_neg : branchC ([], []) [] [] ≠ ([([], [])], 1) := by decide
theorem succC_aff : succC 0 [] ([], []) [] = ([], 1) := rfl
theorem succC_neg : succC 0 [] ([], []) [] ≠ ([([], [])], 1) := by decide
theorem stepC_aff : stepC 0 [] [] [] = ([], 1) := rfl
theorem stepC_neg : stepC 0 [] [] [] ≠ ([([], [])], 1) := by decide
theorem candsC_aff : candsC 0 [] = ([], 1) := rfl
theorem candsC_neg : candsC 0 [] ≠ ([(0, [], [])], 1) := by decide
theorem runC_aff : runC [] 0 [] [] = ([], 1) := rfl
theorem runC_neg : runC [] 0 [] [] ≠ ([([], [])], 1) := by decide
theorem sweepC_aff : sweepC [] [] = (some [], 3) := rfl
theorem sweepC_neg : sweepC [] [] ≠ (none, 3) := by decide
theorem decideCost_aff : (decideCost lShape).2 = 490 := by decide +kernel
theorem decideCost_neg : (decideCost lShape).2 ≠ 0 := by decide +kernel

end LTrominoOrthoconvexMain.Sanity
