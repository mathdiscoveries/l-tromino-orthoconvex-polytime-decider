/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexWitness.Basic

public section
set_option autoImplicit false

namespace LTrominoOrthoconvexWitness

private theorem length_flatten_legal (tiles : Witness)
    (legal : ∀ tile ∈ tiles, LegalTile tile) :
    tiles.flatten.length = 3 * tiles.length := by
  induction tiles with
  | nil => rfl
  | cons tile rest ih =>
    have head := (legal tile (by simp)).1
    have tail := ih (fun t ht => legal t (List.mem_cons_of_mem _ ht))
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

/-- Each tile contributes exactly three distinct cells to the covered region. -/
theorem ExactCover.card_eq_three_mul {region : Finset Cell} {tiles : Witness}
    (cover : ExactCover region tiles) : region.card = 3 * tiles.length := by
  have accepted := (accepts_iff region (some tiles)).mpr ⟨tiles, rfl, cover⟩
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at accepted
  obtain ⟨⟨_, unique⟩, same⟩ := accepted
  rw [← same, List.toFinset_card_of_nodup unique]
  exact length_flatten_legal tiles cover.1

/-- A positive witness for a region of n cells lists exactly n / 3 tiles. -/
theorem accepted_tile_count {region : Finset Cell} {tiles : Witness}
    (accepted : accepts region (some tiles) = true) : tiles.length = region.card / 3 := by
  have cover : ExactCover region tiles := by
    simpa using (accepts_iff region (some tiles)).mp accepted
  rw [cover.card_eq_three_mul]
  omega

end LTrominoOrthoconvexWitness
