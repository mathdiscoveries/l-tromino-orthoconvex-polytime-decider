/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexDecide.Cost

/-!
# Deciding L-tromino tilings of orthogonally convex regions (proved statements)

Proves all fifteen frozen statements of `LTrominoOrthoconvexDecide.Spec` with
zero `sorry`, zero `native_decide`, and only the three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexDecide

theorem tileable_iff_exactCover (R : Finset Cell) :
    Tileable R ↔ ∃ w : Witness, ExactCover R w :=
  tileable_iff_exactCover_proof R

theorem collar_surgery (R : Finset Cell) (τ : Finset (Finset Cell))
    (hτ : IsTiling R τ) (x L U : ℤ) (hlen : L + 23 ≤ U)
    (hI : ∀ r : ℤ, L ≤ r → r ≤ U → CollarRow R x r) :
    ∃ τ' : Finset (Finset Cell), IsTiling R τ' ∧
      (∀ P : Finset Cell, (P ∈ τ ↔ P ∈ τ') ∨ InCollar x L U P) ∧
      ∀ P ∈ τ', InCollar x L U P → L + 12 ≤ minRow P → minRow P ≤ U - 12 →
        ¬ CrossesSeam x P :=
  collar_surgery_proof R τ hτ x L U hlen hI

theorem surgery (R : Finset Cell) (o : ℤ) :
    Tileable R ↔ ∃ τ, IsTiling R τ ∧ ∀ P ∈ τ, Allowed R o P :=
  surgery_proof R o

theorem surgery_G (R : Finset Cell) (o : ℤ) :
    Tileable R ↔ ∃ τ, IsTiling R τ ∧ ∀ P ∈ τ, AllowedG R o P :=
  surgery_G_proof R o

theorem mem_allowedList (s : Shape) (P : List Cell) :
    P ∈ allowedList s ↔ Allowed (region s) 0 P.toFinset ∧ P.Pairwise CellLt :=
  mem_allowedList_proof s P

theorem frontier_card_le (s : Shape) (hs : Orthoconvex (region s)) (i : ℕ) :
    (frontier (sweepOrder s) (allowedList s) i).card ≤ 1964 :=
  frontier_card_le_proof s hs i

theorem sweep_sound (L : List Cell) (Ps : List (List Cell))
    (w : List (List Cell)) (h : sweep L Ps = some w) :
    (∀ P ∈ w, P ∈ Ps) ∧ ∀ p : Cell, w.flatten.count p = if p ∈ L then 1 else 0 :=
  sweep_sound_proof L Ps w h

theorem sweep_complete (L : List Cell) (Ps : List (List Cell)) (hL : L.Nodup)
    (hPs : ∀ P ∈ Ps, P ≠ [] ∧ P.Nodup ∧ ∀ p ∈ P, p ∈ L)
    (w : List (List Cell)) (hw : (∀ P ∈ w, P ∈ Ps) ∧
      ∀ p : Cell, w.flatten.count p = if p ∈ L then 1 else 0) :
    (sweep L Ps).isSome :=
  sweep_complete_proof L Ps hL hPs w hw

theorem sweep_states_le (L : List Cell) (Ps : List (List Cell)) (i : ℕ) :
    (statesAt L Ps i).length ≤ 2 ^ (frontier L Ps i).card :=
  sweep_states_le_proof L Ps i

theorem decide_sound (s : Shape) (w : Witness) (h : decideTiling s = some w) :
    ExactCover (region s) w :=
  decide_sound_proof s w h

theorem decide_complete (s : Shape) (h : ∃ w : Witness, ExactCover (region s) w) :
    (decideTiling s).isSome :=
  decide_complete_proof s h

theorem accepts_decide (s : Shape) :
    accepts (region s) (decideTiling s) = true ↔ ∃ w : Witness, ExactCover (region s) w :=
  accepts_decide_proof s

theorem decide_empty : decideTiling [] = some [] :=
  decide_empty_proof

theorem steps_le (s : Shape) (hs : Orthoconvex (region s)) :
    (decideCost s).2 ≤ 2 ^ 3948 * (s.length + (region s).card + 1) ^ 3 :=
  steps_le_proof s hs

theorem steps_poly : ∃ C k : ℕ, ∀ s : Shape, Orthoconvex (region s) →
    (decideCost s).2 ≤ C * (s.length + (region s).card + 1) ^ k :=
  steps_poly_proof

end LTrominoOrthoconvexDecide
