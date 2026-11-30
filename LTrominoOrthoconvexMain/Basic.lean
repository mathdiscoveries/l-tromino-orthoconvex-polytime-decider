/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexMain.Defs
public import LTrominoOrthoconvexMain.Bridge
public import LTrominoOrthoconvexDecide
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Proof of `LTrominoOrthoconvexMain.orthoconvex_polytime_decider`:
vertical and horizontal translation into a compact 0-based `Shape` of height
at most `n = L.toFinset.card`, transfer of `Orthoconvex`, `Tileable`,
`ExactCover`, and `IsTiling`, and total cubic step bound in `n`.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexMain

/-! ## Translation invariance -/

private def shiftRegion (dr dc : ℤ) (R : Finset Cell) : Finset Cell :=
  R.image (shiftCell dr dc)

private theorem shiftCell_add (dr1 dc1 dr2 dc2 : ℤ) (p : Cell) :
    shiftCell dr1 dc1 (shiftCell dr2 dc2 p) = shiftCell (dr1 + dr2) (dc1 + dc2) p := by
  rcases p with ⟨r, c⟩
  simp only [shiftCell, Prod.mk.injEq]
  omega

private theorem shiftCell_inv (dr dc : ℤ) (p : Cell) :
    shiftCell dr dc (shiftCell (-dr) (-dc) p) = p := by
  rcases p with ⟨r, c⟩
  simp only [shiftCell, Prod.mk.injEq]
  omega

private theorem shiftCell_inv' (dr dc : ℤ) (p : Cell) :
    shiftCell (-dr) (-dc) (shiftCell dr dc p) = p := by
  rcases p with ⟨r, c⟩
  simp only [shiftCell, Prod.mk.injEq]
  omega

private theorem shiftCell_inj (dr dc : ℤ) : Function.Injective (shiftCell dr dc) := by
  rintro ⟨r1, c1⟩ ⟨r2, c2⟩ h
  simp only [shiftCell, Prod.mk.injEq] at h ⊢
  omega

private theorem mem_shiftRegion {dr dc : ℤ} {R : Finset Cell} {p : Cell} :
    p ∈ shiftRegion dr dc R ↔ shiftCell (-dr) (-dc) p ∈ R := by
  simp only [shiftRegion, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [shiftCell_inv']
  · intro h
    exact ⟨shiftCell (-dr) (-dc) p, h, shiftCell_inv dr dc p⟩

private theorem card_shiftRegion (dr dc : ℤ) (R : Finset Cell) :
    (shiftRegion dr dc R).card = R.card :=
  Finset.card_image_of_injective R (shiftCell_inj dr dc)

private theorem shiftRegion_inv (dr dc : ℤ) (R : Finset Cell) :
    shiftRegion dr dc (shiftRegion (-dr) (-dc) R) = R := by
  ext p
  rw [mem_shiftRegion, mem_shiftRegion, neg_neg, neg_neg, shiftCell_inv]

private theorem shiftRegion_corners (dr dc r c : ℤ) :
    shiftRegion dr dc (corners r c) = corners (r + dr) (c + dc) := by
  ext ⟨a, b⟩
  rw [mem_shiftRegion]
  simp only [shiftCell, corners, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem isL_shiftRegion {dr dc : ℤ} {P : Finset Cell} (hP : IsL P) :
    IsL (shiftRegion dr dc P) := by
  rcases hP with ⟨r, c, q, hq, rfl⟩
  refine ⟨r + dr, c + dc, shiftCell dr dc q, ?_, ?_⟩
  · rw [← shiftRegion_corners]
    exact Finset.mem_image_of_mem _ hq
  · rw [← shiftRegion_corners, shiftRegion, shiftRegion, Finset.image_erase (shiftCell_inj dr dc)]

private theorem isTiling_shiftRegion {dr dc : ℤ} {R : Finset Cell}
    {τ : Finset (Finset Cell)} (hτ : IsTiling R τ) :
    IsTiling (shiftRegion dr dc R) (τ.image (shiftRegion dr dc)) := by
  rcases hτ with ⟨hL, hdisj, hsup⟩
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨Q, hQ, rfl⟩
    exact isL_shiftRegion (hL Q hQ)
  · intro A hA B hB hne
    rw [Finset.mem_coe] at hA hB
    rcases Finset.mem_image.mp hA with ⟨A0, hA0, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨B0, hB0, rfl⟩
    have hne0 : A0 ≠ B0 := fun h => hne (by rw [h])
    have hd0 : Disjoint A0 B0 := hdisj hA0 hB0 hne0
    exact Finset.disjoint_left.mpr fun p hpA hpB =>
      Finset.disjoint_left.mp hd0 (mem_shiftRegion.mp hpA) (mem_shiftRegion.mp hpB)
  · ext p
    rw [Finset.mem_sup, mem_shiftRegion, ← hsup, Finset.mem_sup]
    constructor
    · rintro ⟨P, hP, hp⟩
      rcases Finset.mem_image.mp hP with ⟨Q, hQ, rfl⟩
      exact ⟨Q, hQ, mem_shiftRegion.mp hp⟩
    · rintro ⟨Q, hQ, hq⟩
      exact ⟨shiftRegion dr dc Q, Finset.mem_image_of_mem _ hQ, mem_shiftRegion.mpr hq⟩

private theorem tileable_shiftRegion (dr dc : ℤ) (R : Finset Cell) :
    Tileable (shiftRegion dr dc R) ↔ Tileable R := by
  constructor
  · rintro ⟨τ, hτ⟩
    have h := isTiling_shiftRegion (dr := -dr) (dc := -dc) hτ
    have hinv : shiftRegion (-dr) (-dc) (shiftRegion dr dc R) = R := by
      ext p
      rw [mem_shiftRegion, mem_shiftRegion, neg_neg, neg_neg, shiftCell_inv']
    rw [hinv] at h
    exact ⟨_, h⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨_, isTiling_shiftRegion hτ⟩

private theorem rowConvex_shiftRegion {dr dc : ℤ} {R : Finset Cell} (h : RowConvex R) :
    RowConvex (shiftRegion dr dc R) := by
  intro r a b c ha hb hac hcb
  rw [mem_shiftRegion] at ha hb ⊢
  simp only [shiftCell] at ha hb ⊢
  exact h (r + -dr) (a + -dc) (b + -dc) (c + -dc) ha hb (by omega) (by omega)

private theorem colConvex_shiftRegion {dr dc : ℤ} {R : Finset Cell} (h : ColConvex R) :
    ColConvex (shiftRegion dr dc R) := by
  intro c a b r ha hb har hrb
  rw [mem_shiftRegion] at ha hb ⊢
  simp only [shiftCell] at ha hb ⊢
  exact h (c + -dc) (a + -dr) (b + -dr) (r + -dr) ha hb (by omega) (by omega)

private theorem gridAdj_shiftCell {dr dc : ℤ} {p q : Cell} (h : GridAdj p q) :
    GridAdj (shiftCell dr dc p) (shiftCell dr dc q) := by
  rcases p with ⟨r1, c1⟩
  rcases q with ⟨r2, c2⟩
  simp only [GridAdj, shiftCell] at h ⊢
  omega

private theorem walk_shift {dr dc : ℤ} {R : Finset Cell}
    {u v : ↑(R : Set Cell)}
    (w : ((SimpleGraph.fromRel GridAdj).induce (R : Set Cell)).Walk u v) :
    ((SimpleGraph.fromRel GridAdj).induce (shiftRegion dr dc R : Set Cell)).Reachable
      ⟨shiftCell dr dc u.1, Finset.mem_image_of_mem _ u.2⟩
      ⟨shiftCell dr dc v.1, Finset.mem_image_of_mem _ v.2⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    have hadj : ((SimpleGraph.fromRel GridAdj).induce (shiftRegion dr dc R : Set Cell)).Adj
        ⟨shiftCell dr dc a.1, Finset.mem_image_of_mem _ a.2⟩
        ⟨shiftCell dr dc b.1, Finset.mem_image_of_mem _ b.2⟩ := by
      rw [SimpleGraph.induce_adj, SimpleGraph.fromRel_adj] at hab ⊢
      refine ⟨fun h => hab.1 (shiftCell_inj dr dc h), ?_⟩
      rcases hab.2 with h1 | h2
      · exact Or.inl (gridAdj_shiftCell h1)
      · exact Or.inr (gridAdj_shiftCell h2)
    exact hadj.reachable.trans ih

private theorem edgeConnected_shiftRegion {dr dc : ℤ} {R : Finset Cell} (h : EdgeConnected R) :
    EdgeConnected (shiftRegion dr dc R) := by
  rw [EdgeConnected, SimpleGraph.connected_iff_exists_forall_reachable] at h ⊢
  rcases h with ⟨⟨z, hz⟩, hreach⟩
  refine ⟨⟨shiftCell dr dc z, Finset.mem_image_of_mem _ hz⟩, ?_⟩
  rintro ⟨p, hp⟩
  have hp' : shiftCell (-dr) (-dc) p ∈ R := mem_shiftRegion.mp hp
  rcases hreach ⟨shiftCell (-dr) (-dc) p, hp'⟩ with ⟨w⟩
  have hr := walk_shift (dr := dr) (dc := dc) w
  convert hr using 1
  exact Subtype.ext (shiftCell_inv dr dc p).symm

private theorem orthoconvex_shiftRegion {dr dc : ℤ} {R : Finset Cell} (h : Orthoconvex R) :
    Orthoconvex (shiftRegion dr dc R) := by
  rcases h with rfl | ⟨hrc, hcc, hec⟩
  · exact Or.inl (by simp [shiftRegion])
  · exact Or.inr ⟨rowConvex_shiftRegion hrc, colConvex_shiftRegion hcc,
      edgeConnected_shiftRegion hec⟩

/-! ## Witness translation and `ExactCover → IsTiling` -/

private theorem shiftTileC_fst (dr dc : ℤ) (t : List Cell) :
    (shiftTileC dr dc t).1 = t.map (shiftCell dr dc) := by
  induction t with
  | nil => rfl
  | cons p ps ih => simp only [shiftTileC, List.map_cons, ih]

private theorem shiftTileC_snd (dr dc : ℤ) (t : List Cell) :
    (shiftTileC dr dc t).2 = t.length + 1 := by
  induction t with
  | nil => rfl
  | cons p ps ih => simp only [shiftTileC, List.length_cons, ih]

private theorem shiftWitnessC_fst (dr dc : ℤ) (w : Witness) :
    (shiftWitnessC dr dc w).1 = w.map (fun t => t.map (shiftCell dr dc)) := by
  induction w with
  | nil => rfl
  | cons t ts ih => simp only [shiftWitnessC, List.map_cons, shiftTileC_fst, ih]

private theorem shiftWitnessC_snd (dr dc : ℤ) (w : Witness) :
    (shiftWitnessC dr dc w).2 = w.flatten.length + 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    simp only [shiftWitnessC, List.flatten_cons, List.length_append, List.length_cons,
      shiftTileC_snd, ih]
    omega

private theorem count_map_shiftCell (dr dc : ℤ) (l : List Cell) (p : Cell) :
    (l.map (shiftCell dr dc)).count p = l.count (shiftCell (-dr) (-dc) p) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons, List.count_cons, ih]
    have hiff : (shiftCell dr dc q == p) = (q == shiftCell (-dr) (-dc) p) := by
      by_cases h : shiftCell dr dc q = p
      · have h' : q = shiftCell (-dr) (-dc) p := by rw [← h, shiftCell_inv']
        rw [beq_iff_eq.mpr h, beq_iff_eq.mpr h']
      · have h' : q ≠ shiftCell (-dr) (-dc) p := fun heq => h (by rw [heq, shiftCell_inv])
        rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
    rw [hiff]

private theorem flatten_shiftWitness (dr dc : ℤ) (w : Witness) :
    (shiftWitnessC dr dc w).1.flatten = w.flatten.map (shiftCell dr dc) := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    simp only [shiftWitnessC, List.flatten_cons, List.map_append, shiftTileC_fst, ih]

private theorem legalTile_shift {dr dc : ℤ} {t : List Cell} (ht : LegalTile t) :
    LegalTile (t.map (shiftCell dr dc)) := by
  rcases ht with ⟨hlen, hcard, r, c, hsub⟩
  have htf : (t.map (shiftCell dr dc)).toFinset = shiftRegion dr dc t.toFinset := by
    ext p
    simp only [List.mem_toFinset, List.mem_map, shiftRegion, Finset.mem_image]
  refine ⟨by rw [List.length_map, hlen], by rw [htf, card_shiftRegion, hcard], r + dr, c + dc, ?_⟩
  rw [htf, ← shiftRegion_corners]
  exact Finset.image_subset_image hsub

private theorem exactCover_shiftWitness {dr dc : ℤ} {R : Finset Cell} {w : Witness}
    (hw : ExactCover R w) :
    ExactCover (shiftRegion dr dc R) (shiftWitnessC dr dc w).1 := by
  rcases hw with ⟨hleg, hcnt⟩
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [shiftWitnessC_fst] at ht
    rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩
    exact legalTile_shift (hleg t0 ht0)
  · intro p
    rw [flatten_shiftWitness, count_map_shiftCell, hcnt]
    simp only [mem_shiftRegion]

private theorem exactCover_to_isTiling {R : Finset Cell} {w : Witness} (hw : ExactCover R w) :
    IsTiling R (w.map List.toFinset).toFinset := by
  rcases hw with ⟨hleg, hcnt⟩
  have hnd : w.flatten.Nodup :=
    List.nodup_iff_count_le_one.mpr fun p => by
      rw [hcnt p]
      split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    rw [List.mem_toFinset] at hP
    rcases List.mem_map.mp hP with ⟨t, ht, rfl⟩
    rcases hleg t ht with ⟨_, hcard, r, c, hsub⟩
    exact (LTrominoOrthoconvexDecide.isL_iff_card_subset t.toFinset).mpr ⟨hcard, r, c, hsub⟩
  · intro A hA B hB hne
    rw [Finset.mem_coe, List.mem_toFinset] at hA hB
    rcases List.mem_map.mp hA with ⟨t1, ht1, rfl⟩
    rcases List.mem_map.mp hB with ⟨t2, ht2, rfl⟩
    exact LTrominoOrthoconvexDecide.disjoint_of_flatten_nodup w hnd t1 ht1 t2 ht2 hne
  · ext p
    rw [Finset.mem_sup]
    constructor
    · rintro ⟨P, hP, hp⟩
      rw [List.mem_toFinset] at hP
      rcases List.mem_map.mp hP with ⟨t, ht, rfl⟩
      have hmem : p ∈ w.flatten := List.mem_flatten.mpr ⟨t, ht, List.mem_toFinset.mp hp⟩
      have hpos : 0 < w.flatten.count p := List.count_pos_iff.mpr hmem
      rw [hcnt p] at hpos
      by_contra hpR
      rw [ite_eq_right hpR] at hpos
      omega
    · intro hpR
      have hpos : 0 < w.flatten.count p := by rw [hcnt p, ite_eq_left hpR]; omega
      rcases List.mem_flatten.mp (List.count_pos_iff.mp hpos) with ⟨t, ht, hpt⟩
      exact ⟨t.toFinset, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩),
        List.mem_toFinset.mpr hpt⟩

private theorem exactCover_lengths {R : Finset Cell} {w : Witness} (hw : ExactCover R w) :
    w.flatten.length = R.card ∧ w.length ≤ R.card := by
  rcases hw with ⟨hleg, hcnt⟩
  have hnd : w.flatten.Nodup :=
    List.nodup_iff_count_le_one.mpr fun p => by
      rw [hcnt p]
      split <;> omega
  have htf : w.flatten.toFinset = R := by
    ext p
    rw [List.mem_toFinset]
    constructor
    · intro hm
      have hpos : 0 < w.flatten.count p := List.count_pos_iff.mpr hm
      rw [hcnt p] at hpos
      by_contra hpR
      rw [ite_eq_right hpR] at hpos
      omega
    · intro hpR
      have hpos : 0 < w.flatten.count p := by rw [hcnt p, ite_eq_left hpR]; omega
      exact List.count_pos_iff.mp hpos
  have hflen : w.flatten.length = R.card := by
    rw [← htf, List.toFinset_card_of_nodup hnd]
  have hwlen : w.length ≤ w.flatten.length := by
    have hge : ∀ l : Witness, (∀ t ∈ l, t.length = 3) → l.length ≤ l.flatten.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons t ts ih =>
        simp only [List.length_cons, List.flatten_cons, List.length_append]
        have ht3 := hl t (List.mem_cons_self ..)
        have hts := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
        omega
    exact hge w fun t ht => (hleg t ht).1
  exact ⟨hflen, hwlen.trans hflen.le⟩

/-! ## Bounding box and discrete IVT for edge-connected regions -/

private theorem boundsAccC_snd (r0 r1 c0 : ℤ) (ps : List Cell) :
    (boundsAccC r0 r1 c0 ps).2 = ps.length + 1 := by
  induction ps generalizing r0 r1 c0 with
  | nil => rfl
  | cons p ps ih => simp only [boundsAccC, List.length_cons, ih]

private theorem boundsAccC_spec (r0 r1 c0 : ℤ) (ps : List Cell) :
    let res := (boundsAccC r0 r1 c0 ps).1
    (res.1 ≤ r0 ∧ r1 ≤ res.2.1 ∧ res.2.2 ≤ c0) ∧
    (∀ q ∈ ps, res.1 ≤ q.1 ∧ q.1 ≤ res.2.1 ∧ res.2.2 ≤ q.2) ∧
    (res.1 = r0 ∨ ∃ q ∈ ps, q.1 = res.1) ∧
    (res.2.1 = r1 ∨ ∃ q ∈ ps, q.1 = res.2.1) ∧
    (res.2.2 = c0 ∨ ∃ q ∈ ps, q.2 = res.2.2) := by
  induction ps generalizing r0 r1 c0 with
  | nil =>
    refine ⟨⟨le_rfl, le_rfl, le_rfl⟩, fun _ h => absurd h List.not_mem_nil,
      Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  | cons p ps ih =>
    simp only [boundsAccC]
    rcases ih (min r0 p.1) (max r1 p.1) (min c0 p.2) with
      ⟨⟨h1, h2, h3⟩, hall, hr0, hr1, hc0⟩
    refine ⟨⟨le_trans h1 (min_le_left _ _), le_trans (le_max_left _ _) h2,
      le_trans h3 (min_le_left _ _)⟩, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨le_trans h1 (min_le_right _ _), le_trans (le_max_right _ _) h2,
          le_trans h3 (min_le_right _ _)⟩
      · exact hall q hq'
    · rcases hr0 with heq | ⟨q, hq, hqe⟩
      · rcases min_choice r0 p.1 with hm | hm
        · exact Or.inl (heq.trans hm)
        · exact Or.inr ⟨p, List.mem_cons_self .., (heq.trans hm).symm⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqe⟩
    · rcases hr1 with heq | ⟨q, hq, hqe⟩
      · rcases max_choice r1 p.1 with hm | hm
        · exact Or.inl (heq.trans hm)
        · exact Or.inr ⟨p, List.mem_cons_self .., (heq.trans hm).symm⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqe⟩
    · rcases hc0 with heq | ⟨q, hq, hqe⟩
      · rcases min_choice c0 p.2 with hm | hm
        · exact Or.inl (heq.trans hm)
        · exact Or.inr ⟨p, List.mem_cons_self .., (heq.trans hm).symm⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqe⟩

private theorem walk_row_ivt {R : Finset Cell} {u v : ↑(R : Set Cell)}
    (w : ((SimpleGraph.fromRel GridAdj).induce (R : Set Cell)).Walk u v) :
    ∀ r : ℤ, u.1.1 ≤ r → r ≤ v.1.1 → ∃ x ∈ R, x.1 = r := by
  induction w with
  | @nil a =>
    intro r h1 h2
    exact ⟨a.1, a.2, by omega⟩
  | @cons a b c hab _ ih =>
    intro r h1 h2
    have hstep : b.1.1 ≤ a.1.1 + 1 := by
      rw [SimpleGraph.induce_adj, SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with h | h <;> simp only [GridAdj] at h <;> omega
    by_cases hbr : b.1.1 ≤ r
    · exact ih r hbr h2
    · exact ⟨a.1, a.2, by omega⟩

private theorem row_span_le_card {R : Finset Cell} (hec : EdgeConnected R)
    {u v : Cell} (hu : u ∈ R) (hv : v ∈ R) :
    (v.1 - u.1 + 1).toNat ≤ R.card := by
  have hsub : Finset.Icc u.1 v.1 ⊆ R.image Prod.fst := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
    rcases hec.preconnected ⟨u, hu⟩ ⟨v, hv⟩ with ⟨w⟩
    rcases walk_row_ivt w r h1 h2 with ⟨x, hxR, hxr⟩
    exact Finset.mem_image.mpr ⟨x, hxR, hxr⟩
  have hcard : (Finset.Icc u.1 v.1).card ≤ (R.image Prod.fst).card := Finset.card_le_card hsub
  have hicc : (Finset.Icc u.1 v.1).card = (v.1 - u.1 + 1).toNat := by
    rw [Int.card_Icc]
    congr 1
    omega
  rw [hicc] at hcard
  exact hcard.trans Finset.card_image_le

/-! ## Compact `Shape` construction (`rowSpanAccC` and `buildRowsC`) -/

private theorem rowSpanAccC_snd (r c0 : ℤ) (acc : Option RowInterval) (L : List Cell) :
    (rowSpanAccC r c0 acc L).2 = L.length + 1 := by
  induction L generalizing acc with
  | nil => rfl
  | cons p ps ih => simp only [rowSpanAccC, List.length_cons, ih]

private theorem rowSpanAccC_none_iff (r c0 : ℤ) (L : List Cell) :
    (rowSpanAccC r c0 none L).1 = none ↔ ∀ p ∈ L, p.1 ≠ r := by
  have hsome : ∀ (lo hi : ℤ) (M : List Cell), (rowSpanAccC r c0 (some (lo, hi)) M).1 ≠ none := by
    intro lo hi M
    induction M generalizing lo hi with
    | nil => simp [rowSpanAccC]
    | cons p ps ih =>
      simp only [rowSpanAccC]
      split_ifs
      · exact ih _ _
      · exact ih _ _
  induction L with
  | nil => simp [rowSpanAccC]
  | cons p ps ih =>
    simp only [rowSpanAccC, List.mem_cons, forall_eq_or_imp]
    by_cases hpr : p.1 = r
    · simp only [hpr, ↓reduceIte]
      exact ⟨fun h => absurd h (hsome _ _ _), fun h => absurd rfl h.1⟩
    · simp only [hpr, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      exact ih

private theorem rowSpanAccC_some_acc (r c0 lo0 hi0 : ℤ) (h0 : lo0 ≤ hi0) (L : List Cell) :
    ∃ lo hi : ℤ,
      (rowSpanAccC r c0 (some (lo0, hi0)) L).1 = some (lo, hi) ∧
      lo ≤ lo0 ∧ hi0 ≤ hi ∧
      (∀ p ∈ L, p.1 = r → lo ≤ p.2 - c0 ∧ p.2 - c0 ≤ hi) ∧
      (lo = lo0 ∨ ∃ p ∈ L, p.1 = r ∧ p.2 - c0 = lo) ∧
      (hi = hi0 ∨ ∃ p ∈ L, p.1 = r ∧ p.2 - c0 = hi) := by
  induction L generalizing lo0 hi0 with
  | nil =>
    exact ⟨lo0, hi0, rfl, le_rfl, le_rfl, fun _ h => absurd h List.not_mem_nil,
      Or.inl rfl, Or.inl rfl⟩
  | cons p ps ih =>
    simp only [rowSpanAccC]
    by_cases hpr : p.1 = r
    · simp only [hpr, ↓reduceIte]
      have h0' : min lo0 (p.2 - c0) ≤ max hi0 (p.2 - c0) :=
        le_trans (min_le_left _ _) (le_trans h0 (le_max_left _ _))
      rcases ih (min lo0 (p.2 - c0)) (max hi0 (p.2 - c0)) h0' with
        ⟨lo, hi, heq, hlo, hhi, hall, hlo_ex, hhi_ex⟩
      refine ⟨lo, hi, heq, le_trans hlo (min_le_left _ _), le_trans (le_max_left _ _) hhi,
        ?_, ?_, ?_⟩
      · intro q hq hqr
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨le_trans hlo (min_le_right _ _), le_trans (le_max_right _ _) hhi⟩
        · exact hall q hq' hqr
      · rcases hlo_ex with hl | ⟨q, hq, hqr, hqc⟩
        · rcases min_choice lo0 (p.2 - c0) with hm | hm
          · exact Or.inl (hl.trans hm)
          · exact Or.inr ⟨p, List.mem_cons_self .., hpr, (hl.trans hm).symm⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqr, hqc⟩
      · rcases hhi_ex with hh | ⟨q, hq, hqr, hqc⟩
        · rcases max_choice hi0 (p.2 - c0) with hm | hm
          · exact Or.inl (hh.trans hm)
          · exact Or.inr ⟨p, List.mem_cons_self .., hpr, (hh.trans hm).symm⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqr, hqc⟩
    · simp only [hpr, ↓reduceIte]
      rcases ih lo0 hi0 h0 with ⟨lo, hi, heq, hlo, hhi, hall, hlo_ex, hhi_ex⟩
      refine ⟨lo, hi, heq, hlo, hhi, ?_, ?_, ?_⟩
      · intro q hq hqr
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact absurd hqr hpr
        · exact hall q hq' hqr
      · rcases hlo_ex with hl | ⟨q, hq, hqr, hqc⟩
        · exact Or.inl hl
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqr, hqc⟩
      · rcases hhi_ex with hh | ⟨q, hq, hqr, hqc⟩
        · exact Or.inl hh
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqr, hqc⟩

private theorem rowSpanAccC_some_spec {r c0 lo hi : ℤ} {L : List Cell}
    (h : (rowSpanAccC r c0 none L).1 = some (lo, hi)) :
    lo ≤ hi ∧
    (∃ p ∈ L, p.1 = r ∧ p.2 - c0 = lo) ∧
    (∃ p ∈ L, p.1 = r ∧ p.2 - c0 = hi) ∧
    (∀ p ∈ L, p.1 = r → lo ≤ p.2 - c0 ∧ p.2 - c0 ≤ hi) := by
  induction L with
  | nil => simp [rowSpanAccC] at h
  | cons p ps ih =>
    simp only [rowSpanAccC] at h
    by_cases hpr : p.1 = r
    · simp only [hpr, ↓reduceIte] at h
      rcases rowSpanAccC_some_acc r c0 (p.2 - c0) (p.2 - c0) le_rfl ps with
        ⟨lo', hi', heq, hlo, hhi, hall, hlo_ex, hhi_ex⟩
      rw [heq] at h
      have hpair : lo' = lo ∧ hi' = hi := by simpa using h
      rcases hpair with ⟨rfl, rfl⟩
      refine ⟨le_trans hlo hhi, ?_, ?_, ?_⟩
      · rcases hlo_ex with rfl | ⟨q, hq, hqr, hqc⟩
        · exact ⟨p, List.mem_cons_self .., hpr, rfl⟩
        · exact ⟨q, List.mem_cons_of_mem _ hq, hqr, hqc⟩
      · rcases hhi_ex with rfl | ⟨q, hq, hqr, hqc⟩
        · exact ⟨p, List.mem_cons_self .., hpr, rfl⟩
        · exact ⟨q, List.mem_cons_of_mem _ hq, hqr, hqc⟩
      · intro q hq hqr
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hlo, hhi⟩
        · exact hall q hq' hqr
    · simp only [hpr, ↓reduceIte] at h
      rcases ih h with ⟨hle, ⟨p1, hp1, h1r, h1c⟩, ⟨p2, hp2, h2r, h2c⟩, hall⟩
      refine ⟨hle, ⟨p1, List.mem_cons_of_mem _ hp1, h1r, h1c⟩,
        ⟨p2, List.mem_cons_of_mem _ hp2, h2r, h2c⟩, ?_⟩
      intro q hq hqr
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd hqr hpr
      · exact hall q hq' hqr

private theorem buildRowsC_snd (c0 : ℤ) (L : List Cell) (r : ℤ) (k : ℕ) :
    (buildRowsC c0 L r k).2 = k * (L.length + 2) + 1 := by
  induction k generalizing r with
  | zero => simp [buildRowsC]
  | succ k ih =>
    simp only [buildRowsC, rowSpanAccC_snd, ih]
    ring

private theorem buildRowsC_length (c0 : ℤ) (L : List Cell) (r : ℤ) (k : ℕ) :
    (buildRowsC c0 L r k).1.length = k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => simp only [buildRowsC, List.length_cons, ih]

private theorem buildRowsC_getElem? (c0 : ℤ) (L : List Cell) (r : ℤ) (k i : ℕ) (hi : i < k) :
    (buildRowsC c0 L r k).1[i]? = some (rowSpanAccC (r + (i : ℤ)) c0 none L).1 := by
  induction k generalizing r i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      simp only [buildRowsC, List.getElem?_cons_zero, Nat.cast_zero, add_zero]
    | succ i =>
      simp only [buildRowsC, List.getElem?_cons_succ]
      have hr : r + 1 + (i : ℤ) = r + ((i + 1 : ℕ) : ℤ) := by omega
      rw [← hr]
      exact ih (r + 1) i (by omega)

private theorem mem_decide_region_iff (s : Shape) (p : Cell) :
    p ∈ LTrominoOrthoconvexDecide.region s ↔
      0 ≤ p.1 ∧ ∃ l u : ℤ, s[p.1.toNat]? = some (some (l, u)) ∧ l ≤ p.2 ∧ p.2 ≤ u := by
  rcases p with ⟨r, c⟩
  simp only [LTrominoOrthoconvexDecide.region, LTrominoOrthoconvexDecide.shapeCells,
    List.mem_toFinset, List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨row, i⟩, hget, hmem⟩
    cases hrow : row with
    | none => simp [hrow] at hmem
    | some lu =>
      rcases lu with ⟨l, u⟩
      simp only [hrow, List.mem_map, List.mem_range, Prod.mk.injEq] at hmem
      rcases hmem with ⟨k, hk, hri, hck⟩
      refine ⟨by omega, l, u, ?_, by omega, by omega⟩
      have hto : r.toNat = i := by omega
      rw [hto]
      simpa [hrow] using hget
  · rintro ⟨hr0, l, u, hget, hlc, hcu⟩
    refine ⟨(some (l, u), r.toNat), ?_, ?_⟩
    · simpa using hget
    · simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
      refine ⟨(c - l).toNat, by omega, by omega, by omega⟩

private theorem region_buildRowsC {c0 r0 : ℤ} {h : ℕ} {L : List Cell}
    (hrc : RowConvex L.toFinset)
    (hrows : ∀ p ∈ L, r0 ≤ p.1 ∧ p.1 < r0 + (h : ℤ)) :
    LTrominoOrthoconvexDecide.region (buildRowsC c0 L r0 h).1 =
      shiftRegion (-r0) (-c0) L.toFinset := by
  ext ⟨i, c⟩
  rw [mem_decide_region_iff, mem_shiftRegion, List.mem_toFinset]
  simp only [shiftCell, neg_neg]
  constructor
  · rintro ⟨hi0, lo, hi, hget, hlo, hhi⟩
    have hlt : i.toNat < h := by
      by_contra hge
      have hnone : (buildRowsC c0 L r0 h).1[i.toNat]? = none :=
        List.getElem?_eq_none (by rw [buildRowsC_length]; omega)
      rw [hnone] at hget
      simp at hget
    rw [buildRowsC_getElem? c0 L r0 h i.toNat hlt] at hget
    have hspan : (rowSpanAccC (r0 + (i.toNat : ℤ)) c0 none L).1 = some (lo, hi) := by
      simpa using hget
    rcases rowSpanAccC_some_spec hspan with ⟨_, ⟨p1, hp1, hp1r, hp1c⟩, ⟨p2, hp2, hp2r, hp2c⟩, _⟩
    have hrow_eq : r0 + (i.toNat : ℤ) = i + r0 := by omega
    rw [hrow_eq] at hp1r hp2r
    have hp1m : (i + r0, p1.2) ∈ L.toFinset := by
      rw [List.mem_toFinset, ← hp1r]
      exact hp1
    have hp2m : (i + r0, p2.2) ∈ L.toFinset := by
      rw [List.mem_toFinset, ← hp2r]
      exact hp2
    have hmid := hrc (i + r0) p1.2 p2.2 (c + c0) hp1m hp2m (by omega) (by omega)
    exact List.mem_toFinset.mp hmid
  · intro hm
    rcases hrows (i + r0, c + c0) hm with ⟨h1, h2⟩
    have hi0 : 0 ≤ i := by omega
    have hlt : i.toNat < h := by omega
    have hnotnone : (rowSpanAccC (r0 + (i.toNat : ℤ)) c0 none L).1 ≠ none := by
      intro hnone
      have hall := (rowSpanAccC_none_iff (r0 + (i.toNat : ℤ)) c0 L).mp hnone
      exact hall (i + r0, c + c0) hm (by dsimp only; omega)
    cases hspan : (rowSpanAccC (r0 + (i.toNat : ℤ)) c0 none L).1 with
    | none => exact absurd hspan hnotnone
    | some lu =>
      rcases lu with ⟨lo, hi⟩
      rcases rowSpanAccC_some_spec hspan with ⟨_, _, _, hall⟩
      have hbounds := hall (i + r0, c + c0) hm (by dsimp only; omega)
      refine ⟨hi0, lo, hi, ?_, by omega, by omega⟩
      rw [buildRowsC_getElem? c0 L r0 h i.toNat hlt, hspan]

/-! ## Cost arithmetic helper (opaque against big-exponent expansion) -/

private theorem combine_cost_gen (A P n b sh dec sw : ℕ)
    (hA : 16 ≤ A) (hP : 1 ≤ P)
    (hb : b ≤ n) (hsh : sh ≤ n * (n + 2) + 1)
    (hdec : dec ≤ P * (2 * n + 1) ^ 3)
    (hsw : sw ≤ 3 * n + 1) :
    b + sh + dec + sw + 1 ≤ A * P * (n + 1) ^ 3 := by
  have h2n : (2 * n + 1) ^ 3 ≤ 8 * (n + 1) ^ 3 := by
    have : 2 * n + 1 ≤ 2 * (n + 1) := by omega
    calc (2 * n + 1) ^ 3 ≤ (2 * (n + 1)) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 8 * (n + 1) ^ 3 := by ring
  have hsmall : b + sh + sw + 1 ≤ 8 * (n + 1) ^ 3 := by
    have hle1 : b + sh + sw + 1 ≤ n + (n * (n + 2) + 1) + (3 * n + 1) + 1 := by omega
    have hle2 : n + (n * (n + 2) + 1) + (3 * n + 1) + 1 ≤ 8 * (n + 1) ^ 3 := by
      have hdiff : 8 * (n + 1) ^ 3 =
          (n + (n * (n + 2) + 1) + (3 * n + 1) + 1) +
            (8 * n ^ 3 + 23 * n ^ 2 + 18 * n + 5) := by ring
      omega
    exact hle1.trans hle2
  have h1 : P * (2 * n + 1) ^ 3 ≤ P * (8 * (n + 1) ^ 3) :=
    Nat.mul_le_mul_left P h2n
  have h8 : 8 * (n + 1) ^ 3 ≤ P * (8 * (n + 1) ^ 3) := by
    calc 8 * (n + 1) ^ 3 = 1 * (8 * (n + 1) ^ 3) := (Nat.one_mul _).symm
      _ ≤ P * (8 * (n + 1) ^ 3) := Nat.mul_le_mul_right _ hP
  have h16 : P * (8 * (n + 1) ^ 3) + P * (8 * (n + 1) ^ 3) = 16 * P * (n + 1) ^ 3 := by
    ring
  have hAP : 16 * P * (n + 1) ^ 3 ≤ A * P * (n + 1) ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right P hA)
  calc b + sh + dec + sw + 1
      = dec + (b + sh + sw + 1) := by omega
    _ ≤ P * (8 * (n + 1) ^ 3) + P * (8 * (n + 1) ^ 3) :=
        Nat.add_le_add (hdec.trans h1) (hsmall.trans h8)
    _ = 16 * P * (n + 1) ^ 3 := h16
    _ ≤ A * P * (n + 1) ^ 3 := hAP

private theorem two_pow_ge_one (a : ℕ) : 1 ≤ (2 : ℕ) ^ a :=
  Nat.one_le_pow a 2 (by decide)

private theorem two_pow_mul_two_pow (a b : ℕ) : (2 : ℕ) ^ a * (2 : ℕ) ^ b = (2 : ℕ) ^ (a + b) :=
  (Nat.pow_add 2 a b).symm

private theorem pow3952_eq : (2 : ℕ) ^ 3952 = (2 : ℕ) ^ 4 * (2 : ℕ) ^ 3948 :=
  (two_pow_mul_two_pow 4 3948).symm

private theorem combine_cost (n b sh dec sw : ℕ)
    (hb : b ≤ n) (hsh : sh ≤ n * (n + 2) + 1)
    (hdec : dec ≤ 2 ^ 3948 * (2 * n + 1) ^ 3)
    (hsw : sw ≤ 3 * n + 1) :
    b + sh + dec + sw + 1 ≤ 2 ^ 3952 * (n + 1) ^ 3 := by
  rw [pow3952_eq]
  exact combine_cost_gen (2 ^ 4) (2 ^ 3948) n b sh dec sw
    (by decide) (two_pow_ge_one 3948) hb hsh hdec hsw

/-! ## Headline theorem proof -/

theorem orthoconvex_polytime_decider (L : List Cell)
    (hnodup : L.Nodup) (horth : Orthoconvex L.toFinset) :
    ((solveCellsCost L).1.isSome = true ↔ Tileable L.toFinset) ∧
    (∀ w : Witness, (solveCellsCost L).1 = some w →
      ExactCover L.toFinset w ∧
      IsTiling L.toFinset (w.map List.toFinset).toFinset) ∧
    (solveCellsCost L).2 ≤ 2 ^ 3952 * (L.toFinset.card + 1) ^ 3 := by
  cases L with
  | nil =>
    simp only [solveCellsCost, List.toFinset_nil, Finset.card_empty, Option.isSome_some,
      true_iff, Option.some.injEq]
    refine ⟨⟨∅, fun _ h => absurd h (Finset.notMem_empty _),
      by simp, by simp⟩, ?_, ?_⟩
    · rintro w rfl
      refine ⟨⟨fun _ h => absurd h List.not_mem_nil, fun _ => by simp⟩,
        fun _ h => absurd h (Finset.notMem_empty _), by simp, by simp⟩
    · rw [Nat.zero_add, one_pow, Nat.mul_one]
      exact two_pow_ge_one 3952
  | cons p ps =>
    set L : List Cell := p :: ps with hLdef
    have hcard_eq : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnodup
    have hne : L.toFinset ≠ ∅ := by
      intro hempty
      have hp : p ∈ L.toFinset := List.mem_toFinset.mpr (List.mem_cons_self ..)
      rw [hempty] at hp
      exact Finset.notMem_empty _ hp
    rcases horth with hempty | ⟨hrc, hcc, hec⟩
    · exact absurd hempty hne
    set b := boundsAccC p.1 p.1 p.2 ps
    set r0 := b.1.1
    set r1 := b.1.2.1
    set c0 := b.1.2.2
    have hb2 : b.2 = L.length := by
      change (boundsAccC p.1 p.1 p.2 ps).2 = (p :: ps).length
      rw [boundsAccC_snd, List.length_cons]
    rcases boundsAccC_spec p.1 p.1 p.2 ps with
      ⟨⟨hr0p, hr1p, hc0p⟩, hall_ps, hr0_ex, hr1_ex, _⟩
    have hmem_r0 : ∃ u ∈ L.toFinset, u.1 = r0 := by
      rcases hr0_ex with heq | ⟨q, hq, hqe⟩
      · exact ⟨p, List.mem_toFinset.mpr (List.mem_cons_self ..), heq.symm⟩
      · exact ⟨q, List.mem_toFinset.mpr (List.mem_cons_of_mem _ hq), hqe⟩
    have hmem_r1 : ∃ v ∈ L.toFinset, v.1 = r1 := by
      rcases hr1_ex with heq | ⟨q, hq, hqe⟩
      · exact ⟨p, List.mem_toFinset.mpr (List.mem_cons_self ..), heq.symm⟩
      · exact ⟨q, List.mem_toFinset.mpr (List.mem_cons_of_mem _ hq), hqe⟩
    rcases hmem_r0 with ⟨u0, hu0, hu0r⟩
    rcases hmem_r1 with ⟨v1, hv1, hv1r⟩
    have hr01 : r0 ≤ r1 := le_trans hr0p hr1p
    have hspan_le : (r1 - r0 + 1).toNat ≤ L.length := by
      rw [← hcard_eq, ← hu0r, ← hv1r]
      exact row_span_le_card hec hu0 hv1
    set h : ℕ := min (r1 - r0 + 1).toNat b.2
    have hh_eq : h = (r1 - r0 + 1).toNat := by
      dsimp only [h]
      rw [hb2]
      exact Nat.min_eq_left hspan_le
    have hh_le : h ≤ L.toFinset.card := by
      rw [hcard_eq, hh_eq]
      exact hspan_le
    set sh := buildRowsC c0 L r0 h
    have hrows : ∀ q ∈ L, r0 ≤ q.1 ∧ q.1 < r0 + (h : ℤ) := by
      intro q hq
      have hq1 : r0 ≤ q.1 ∧ q.1 ≤ r1 := by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hr0p, hr1p⟩
        · exact ⟨(hall_ps q hq').1, (hall_ps q hq').2.1⟩
      omega
    have hreg : LTrominoOrthoconvexDecide.region sh.1 = shiftRegion (-r0) (-c0) L.toFinset :=
      region_buildRowsC hrc hrows
    have hsh_len : sh.1.length = h := buildRowsC_length c0 L r0 h
    have hsh_snd : sh.2 = h * (L.length + 2) + 1 := buildRowsC_snd c0 L r0 h
    have horth_sh : LTrominoOrthoconvexDecide.Orthoconvex (LTrominoOrthoconvexDecide.region sh.1) := by
      rw [hreg]
      exact orthoconvex_shiftRegion (Or.inr ⟨hrc, hcc, hec⟩)
    set dec := decideCost sh.1
    have hdec_eq : dec = LTrominoOrthoconvexDecide.decideCost sh.1 := decideCost_eq sh.1
    have hdec_steps : dec.2 ≤ 2 ^ 3948 * (2 * L.toFinset.card + 1) ^ 3 := by
      have hraw := LTrominoOrthoconvexDecide.steps_le sh.1 horth_sh
      rw [← hdec_eq] at hraw
      have harg : sh.1.length + (LTrominoOrthoconvexDecide.region sh.1).card + 1 ≤
          2 * L.toFinset.card + 1 := by
        rw [hsh_len, hreg, card_shiftRegion]
        omega
      exact hraw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg 3))
    have htile_iff : Tileable L.toFinset ↔
        ∃ w : Witness, LTrominoOrthoconvexDecide.ExactCover (LTrominoOrthoconvexDecide.region sh.1) w := by
      rw [← tileable_shiftRegion (-r0) (-c0) L.toFinset, ← hreg]
      exact LTrominoOrthoconvexDecide.tileable_iff_exactCover (LTrominoOrthoconvexDecide.region sh.1)
    have hsolve_eq : solveCellsCost L =
        match dec.1 with
        | none => (none, b.2 + sh.2 + dec.2 + 1)
        | some w =>
          let sw := shiftWitnessC r0 c0 w
          (some sw.1, b.2 + sh.2 + dec.2 + sw.2 + 1) := rfl
    rw [hsolve_eq]
    cases hdec1 : dec.1 with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, reduceCtorEq, false_implies,
        implies_true, true_and]
      refine ⟨?_, ?_⟩
      · intro htile
        have hex := htile_iff.mp htile
        have hcomp := LTrominoOrthoconvexDecide.decide_complete sh.1 hex
        change (LTrominoOrthoconvexDecide.decideCost sh.1).1.isSome = true at hcomp
        rw [← hdec_eq, hdec1] at hcomp
        simp at hcomp
      · have hle := combine_cost L.toFinset.card b.2 sh.2 dec.2 0
          (by rw [hb2, hcard_eq])
          (by rw [hsh_snd, ← hcard_eq]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hh_le) 1)
          hdec_steps
          (by omega)
        omega
    | some w0 =>
      simp only [Option.isSome_some, true_iff, Option.some.injEq]
      have hw0_ec : ExactCover (LTrominoOrthoconvexDecide.region sh.1) w0 := by
        apply LTrominoOrthoconvexDecide.decide_sound sh.1 w0
        change (LTrominoOrthoconvexDecide.decideCost sh.1).1 = some w0
        rw [← hdec_eq, hdec1]
      have hw_ec : ExactCover L.toFinset (shiftWitnessC r0 c0 w0).1 := by
        have h1 := exactCover_shiftWitness (dr := r0) (dc := c0) hw0_ec
        rw [hreg, shiftRegion_inv] at h1
        exact h1
      have hw_til : IsTiling L.toFinset ((shiftWitnessC r0 c0 w0).1.map List.toFinset).toFinset :=
        exactCover_to_isTiling hw_ec
      have htile : Tileable L.toFinset := ⟨_, hw_til⟩
      refine ⟨htile, ?_, ?_⟩
      · rintro w rfl
        exact ⟨hw_ec, hw_til⟩
      · rcases exactCover_lengths hw0_ec with ⟨hflen, hwlen⟩
        rw [hreg, card_shiftRegion] at hflen hwlen
        have hsw_le : (shiftWitnessC r0 c0 w0).2 ≤ 3 * L.toFinset.card + 1 := by
          rw [shiftWitnessC_snd, hflen]
          omega
        exact combine_cost L.toFinset.card b.2 sh.2 dec.2 (shiftWitnessC r0 c0 w0).2
          (by rw [hb2, hcard_eq])
          (by rw [hsh_snd, ← hcard_eq]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hh_le) 1)
          hdec_steps
          hsw_le

end LTrominoOrthoconvexMain
