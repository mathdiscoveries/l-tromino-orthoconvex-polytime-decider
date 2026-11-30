/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.List.Count

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexWitness

abbrev Cell := ℤ × ℤ
abbrev Witness := List (List Cell)

/-- Four cell centres of a unit square anchored at (row, col). -/
def corners (row col : ℤ) : Finset Cell :=
  ({row, row + 1} : Finset ℤ) ×ˢ ({col, col + 1} : Finset ℤ)

/-- A witness entry lists three distinct corners of some unit square. -/
def LegalTile (tile : List Cell) : Prop :=
  tile.length = 3 ∧ tile.toFinset.card = 3 ∧
    ∃ row col : ℤ, tile.toFinset ⊆ corners row col

def checkTile (tile : List Cell) : Bool :=
  match tile with
  | [a, b, c] => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c) &&
      decide (max a.1 (max b.1 c.1) - min a.1 (min b.1 c.1) = 1) &&
      decide (max a.2 (max b.2 c.2) - min a.2 (min b.2 c.2) = 1)
  | _ => false

/-- A positive witness covers precisely the supplied cells, each exactly once. -/
def ExactCover (region : Finset Cell) (tiles : Witness) : Prop :=
  (∀ tile ∈ tiles, LegalTile tile) ∧
    ∀ cell : Cell, tiles.flatten.count cell = if cell ∈ region then 1 else 0

/-- The candidate can be absent (the decider's null response). -/
def accepts (region : Finset Cell) (candidate : Option Witness) : Bool :=
  match candidate with
  | none => false
  | some tiles =>
      tiles.all checkTile && decide tiles.flatten.Nodup && (tiles.flatten.toFinset == region)

private theorem span_members (a b c : ℤ)
    (h : max a (max b c) - min a (min b c) = 1) :
    let m := min a (min b c)
    (a = m ∨ a = m + 1) ∧ (b = m ∨ b = m + 1) ∧ (c = m ∨ c = m + 1) := by
  dsimp only
  have la := min_le_left a (min b c)
  have lb := le_trans (min_le_right a (min b c)) (min_le_left b c)
  have lc := le_trans (min_le_right a (min b c)) (min_le_right b c)
  have ua := le_max_left a (max b c)
  have ub := le_trans (le_max_left b c) (le_max_right a (max b c))
  have uc := le_trans (le_max_right b c) (le_max_right a (max b c))
  omega

private theorem two_levels_span {a b c k : ℤ}
    (ha : a = k ∨ a = k+1) (hb : b = k ∨ b = k+1) (hc : c = k ∨ c = k+1)
    (varies : ¬(a = b ∧ b = c)) :
    max a (max b c) - min a (min b c) = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp_all

/-- Three distinct points on two parallel levels cannot all have the same other coordinate. -/
private theorem axis_varies {a b c x y z k : ℤ}
    (ab : ¬(a = b ∧ x = y)) (ac : ¬(a = c ∧ x = z)) (bc : ¬(b = c ∧ y = z))
    (hx : x = k ∨ x = k+1) (hy : y = k ∨ y = k+1) (hz : z = k ∨ z = k+1) :
    ¬(a = b ∧ b = c) := by
  rintro ⟨rfl,rfl⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all

private theorem triple_correct (a b c : Cell) :
    checkTile [a,b,c] = true ↔ LegalTile [a,b,c] := by
  have nodup_iff : [a,b,c].Nodup ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    simp [List.nodup_cons, and_assoc]
  have card_iff : [a,b,c].toFinset.card = 3 ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m := Multiset.ofList [a,b,c])).trans nodup_iff
  simp only [checkTile, Bool.and_eq_true, decide_eq_true_eq, LegalTile, List.length_cons,
    List.length_nil, Nat.reduceAdd, true_and]
  constructor
  · rintro ⟨⟨distinct,rows⟩,cols⟩
    refine ⟨card_iff.mpr distinct, min a.1 (min b.1 c.1), min a.2 (min b.2 c.2), ?_⟩
    obtain ⟨ra,rb,rc⟩ := span_members _ _ _ rows
    obtain ⟨ca,cb,cc⟩ := span_members _ _ _ cols
    intro p hp
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [corners, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    rcases hp with rfl | rfl | rfl
    · exact ⟨ra,ca⟩
    · exact ⟨rb,cb⟩
    · exact ⟨rc,cc⟩
  · rintro ⟨card,r,s,inside⟩
    have distinct := card_iff.mp card
    have coord (p : Cell) (hp : p ∈ [a,b,c]) :
        (p.1 = r ∨ p.1 = r+1) ∧ (p.2 = s ∨ p.2 = s+1) := by
      simpa [corners] using inside (List.mem_toFinset.mpr hp)
    obtain ⟨ra,ca⟩ := coord a (by simp)
    obtain ⟨rb,cb⟩ := coord b (by simp)
    obtain ⟨rc,cc⟩ := coord c (by simp)
    have ab : ¬(a.1=b.1 ∧ a.2=b.2) := fun h => distinct.1 (Prod.ext h.1 h.2)
    have ac : ¬(a.1=c.1 ∧ a.2=c.2) := fun h => distinct.2.1 (Prod.ext h.1 h.2)
    have bc : ¬(b.1=c.1 ∧ b.2=c.2) := fun h => distinct.2.2 (Prod.ext h.1 h.2)
    exact ⟨⟨distinct, two_levels_span ra rb rc (axis_varies ab ac bc ca cb cc)⟩,
      two_levels_span ca cb cc (axis_varies (fun h => ab ⟨h.2,h.1⟩)
        (fun h => ac ⟨h.2,h.1⟩) (fun h => bc ⟨h.2,h.1⟩) ra rb rc)⟩

theorem checkTile_iff (tile : List Cell) : checkTile tile = true ↔ LegalTile tile := by
  match tile with
  | [a,b,c] => exact triple_correct a b c
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [checkTile, LegalTile]

private theorem exact_counts (cells : List Cell) (region : Finset Cell) :
    cells.Nodup ∧ cells.toFinset = region ↔
      ∀ p : Cell, cells.count p = if p ∈ region then 1 else 0 := by
  constructor
  · rintro ⟨unique,rfl⟩ p
    have upper := List.nodup_iff_count_le_one.mp unique p
    by_cases h : p ∈ cells
    · have lower := List.count_pos_iff.mpr h
      simp [h, show cells.count p = 1 by omega]
    · simp [h, List.count_eq_zero_of_not_mem h]
  · intro counts
    refine ⟨List.nodup_iff_count_le_one.mpr ?_, ?_⟩
    · intro p
      rw [counts]; split <;> decide
    · ext p
      rw [List.mem_toFinset, ← List.count_pos_iff, counts]
      by_cases hp : p ∈ region <;> simp [hp]

theorem accepts_iff (region : Finset Cell) (candidate : Option Witness) :
    accepts region candidate = true ↔ ∃ tiles, candidate = some tiles ∧ ExactCover region tiles := by
  cases candidate with
  | none => simp [accepts]
  | some tiles =>
    simp [accepts, ExactCover, List.all_eq_true, checkTile_iff, and_assoc]
    intro _
    simpa using exact_counts tiles.flatten region

end LTrominoOrthoconvexWitness
