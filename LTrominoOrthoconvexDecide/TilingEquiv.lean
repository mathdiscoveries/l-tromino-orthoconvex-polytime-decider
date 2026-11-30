/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexDecide.Defs

/-!
# Tiling and exact-cover equivalence

Basic geometric properties of `corners`, `IsL`, `minRow`, and the proof of
`tileable_iff_exactCover`.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexDecide

theorem mem_corners {r c : ℤ} {p : Cell} :
    p ∈ corners r c ↔ (p.1 = r ∨ p.1 = r + 1) ∧ (p.2 = c ∨ p.2 = c + 1) := by
  simp only [corners, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]

theorem card_corners (r c : ℤ) : (corners r c).card = 4 := by
  have h1 : ({r, r + 1} : Finset ℤ).card = 2 := Finset.card_pair (by omega)
  have h2 : ({c, c + 1} : Finset ℤ).card = 2 := Finset.card_pair (by omega)
  rw [corners, Finset.card_product, h1, h2]

theorem isL_iff_card_subset (P : Finset Cell) :
    IsL P ↔ P.card = 3 ∧ ∃ r c : ℤ, P ⊆ corners r c := by
  constructor
  · rintro ⟨r, c, q, hq, rfl⟩
    refine ⟨?_, r, c, Finset.erase_subset q (corners r c)⟩
    rw [Finset.card_erase_of_mem hq, card_corners]
  · rintro ⟨hcard, r, c, hsub⟩
    have hunion : corners r c \ P ∪ P = corners r c := Finset.sdiff_union_of_subset hsub
    have hsum : (corners r c \ P).card + P.card = (corners r c).card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, hunion]
    have hsdiff : (corners r c \ P).card = 1 := by
      rw [card_corners, hcard] at hsum
      omega
    obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp hsdiff
    have hqmem : q ∈ corners r c \ P := by
      rw [hqeq]
      exact Finset.mem_singleton_self q
    have hqc : q ∈ corners r c := (Finset.mem_sdiff.mp hqmem).1
    have hqP : q ∉ P := (Finset.mem_sdiff.mp hqmem).2
    refine ⟨r, c, q, hqc, ?_⟩
    ext x
    rw [Finset.mem_erase]
    constructor
    · intro hx
      exact ⟨fun hxq => hqP (hxq ▸ hx), hsub hx⟩
    · rintro ⟨hne, hxc⟩
      by_contra hxP
      have hx : x ∈ corners r c \ P := Finset.mem_sdiff.mpr ⟨hxc, hxP⟩
      rw [hqeq, Finset.mem_singleton] at hx
      exact hne hx

theorem isL_card {P : Finset Cell} (hP : IsL P) : P.card = 3 :=
  (isL_iff_card_subset P).mp hP |>.1

theorem isL_nonempty {P : Finset Cell} (hP : IsL P) : P.Nonempty :=
  Finset.card_pos.mp (by rw [isL_card hP]; omega)

theorem isL_rows_cols {P : Finset Cell} {r c : ℤ} (hP : IsL P) (hsub : P ⊆ corners r c) :
    (∀ p ∈ P, (p.1 = r ∨ p.1 = r + 1) ∧ (p.2 = c ∨ p.2 = c + 1)) ∧
    (∃ p ∈ P, p.1 = r) ∧ (∃ p ∈ P, p.1 = r + 1) ∧
    (∃ p ∈ P, p.2 = c) ∧ (∃ p ∈ P, p.2 = c + 1) := by
  have hcard : P.card = 3 := isL_card hP
  have hunion : corners r c \ P ∪ P = corners r c := Finset.sdiff_union_of_subset hsub
  have hsum : (corners r c \ P).card + P.card = (corners r c).card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, hunion]
  have hsdiff : (corners r c \ P).card = 1 := by rw [card_corners, hcard] at hsum; omega
  obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp hsdiff
  have mem_of_ne : ∀ p ∈ corners r c, p ≠ q₀ → p ∈ P := by
    intro p hpc hpne
    by_contra hpP
    have : p ∈ corners r c \ P := Finset.mem_sdiff.mpr ⟨hpc, hpP⟩
    rw [hq₀, Finset.mem_singleton] at this
    exact hpne this
  have h00 : (r, c) ∈ corners r c := mem_corners.mpr ⟨Or.inl rfl, Or.inl rfl⟩
  have h01 : (r, c + 1) ∈ corners r c := mem_corners.mpr ⟨Or.inl rfl, Or.inr rfl⟩
  have h10 : (r + 1, c) ∈ corners r c := mem_corners.mpr ⟨Or.inr rfl, Or.inl rfl⟩
  have h11 : (r + 1, c + 1) ∈ corners r c := mem_corners.mpr ⟨Or.inr rfl, Or.inr rfl⟩
  refine ⟨fun p hp => mem_corners.mp (hsub hp), ?_, ?_, ?_, ?_⟩
  · by_cases h : (r, c) = q₀
    · exact ⟨(r, c + 1), mem_of_ne _ h01 (by intro e; rw [← h] at e; simp at e), rfl⟩
    · exact ⟨(r, c), mem_of_ne _ h00 h, rfl⟩
  · by_cases h : (r + 1, c) = q₀
    · exact ⟨(r + 1, c + 1), mem_of_ne _ h11 (by intro e; rw [← h] at e; simp at e), rfl⟩
    · exact ⟨(r + 1, c), mem_of_ne _ h10 h, rfl⟩
  · by_cases h : (r, c) = q₀
    · exact ⟨(r + 1, c), mem_of_ne _ h10 (by intro e; rw [← h] at e; simp at e), rfl⟩
    · exact ⟨(r, c), mem_of_ne _ h00 h, rfl⟩
  · by_cases h : (r, c + 1) = q₀
    · exact ⟨(r + 1, c + 1), mem_of_ne _ h11 (by intro e; rw [← h] at e; simp at e), rfl⟩
    · exact ⟨(r, c + 1), mem_of_ne _ h01 h, rfl⟩

theorem minRow_of_sub_corners {P : Finset Cell} {r c : ℤ} (hP : IsL P) (hsub : P ⊆ corners r c) :
    minRow P = r := by
  have hne : P.Nonempty := isL_nonempty hP
  obtain ⟨hb, ⟨p, hp, hpr⟩, -, -, -⟩ := isL_rows_cols hP hsub
  rw [minRow, dite_eq_left hne]
  apply le_antisymm
  · exact (Finset.inf'_le Prod.fst hp).trans_eq hpr
  · exact (Finset.le_inf'_iff hne Prod.fst).mpr fun q hq => by
      rcases (hb q hq).1 with h1 | h1 <;> omega

theorem isL_anchor_unique {P : Finset Cell} {r₁ c₁ r₂ c₂ : ℤ}
    (hP : IsL P) (h1 : P ⊆ corners r₁ c₁) (h2 : P ⊆ corners r₂ c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  have hr : r₁ = r₂ := by rw [← minRow_of_sub_corners hP h1, minRow_of_sub_corners hP h2]
  obtain ⟨-, -, -, ⟨p, hp, hpc⟩, ⟨q, hq, hqc⟩⟩ := isL_rows_cols hP h1
  obtain ⟨hb2, -, -, -, -⟩ := isL_rows_cols hP h2
  have hp2 := (hb2 p hp).2
  have hq2 := (hb2 q hq).2
  exact ⟨hr, by omega⟩

private theorem count_flatten_map_toList :
    ∀ (L : List (Finset Cell)), L.Pairwise Disjoint →
      ∀ p : Cell, (L.map Finset.toList).flatten.count p = if ∃ P ∈ L, p ∈ P then 1 else 0
  | [], _, _ => by simp
  | P :: Ls, hpd, p => by
    rw [List.pairwise_cons] at hpd
    obtain ⟨hP, hLs⟩ := hpd
    simp only [List.map_cons, List.flatten_cons, List.count_append,
      count_flatten_map_toList Ls hLs p]
    by_cases hp : p ∈ P
    · have hcntP : P.toList.count p = 1 :=
        List.count_eq_one_of_mem (Finset.nodup_toList P) (Finset.mem_toList.mpr hp)
      have hnot : ¬ ∃ Q ∈ Ls, p ∈ Q := by
        rintro ⟨Q, hQ, hpQ⟩
        exact Finset.disjoint_left.mp (hP Q hQ) hp hpQ
      have hex : ∃ Q ∈ P :: Ls, p ∈ Q := ⟨P, List.mem_cons_self, hp⟩
      rw [hcntP, ite_eq_right hnot, ite_eq_left hex]
    · have hcntP : P.toList.count p = 0 :=
        List.count_eq_zero_of_not_mem (by simpa [Finset.mem_toList] using hp)
      have heq : (∃ Q ∈ P :: Ls, p ∈ Q) ↔ (∃ Q ∈ Ls, p ∈ Q) := by
        constructor
        · rintro ⟨Q, hQ, hpQ⟩
          rcases List.mem_cons.mp hQ with rfl | hQ
          · exact absurd hpQ hp
          · exact ⟨Q, hQ, hpQ⟩
        · rintro ⟨Q, hQ, hpQ⟩
          exact ⟨Q, List.mem_cons_of_mem P hQ, hpQ⟩
      rw [hcntP, Nat.zero_add]
      by_cases h : ∃ Q ∈ Ls, p ∈ Q
      · rw [ite_eq_left h, ite_eq_left (heq.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (mt heq.mp h)]

theorem disjoint_of_flatten_nodup :
    ∀ (w : List (List Cell)), w.flatten.Nodup →
      ∀ t₁ ∈ w, ∀ t₂ ∈ w, t₁.toFinset ≠ t₂.toFinset → Disjoint t₁.toFinset t₂.toFinset
  | [], _, _, ht₁, _, _, _ => absurd ht₁ List.not_mem_nil
  | t :: ts, hnd, t₁, ht₁, t₂, ht₂, hne => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    obtain ⟨_, hnts, hdis⟩ := hnd
    rcases List.mem_cons.mp ht₁ with rfl | ht₁' <;> rcases List.mem_cons.mp ht₂ with rfl | ht₂'
    · exact absurd rfl hne
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
        hdis p (List.mem_toFinset.mp hp1) p (List.mem_flatten.mpr ⟨t₂, ht₂', List.mem_toFinset.mp hp2⟩) rfl
    · exact Finset.disjoint_right.mpr fun p hp2 hp1 =>
        hdis p (List.mem_toFinset.mp hp2) p (List.mem_flatten.mpr ⟨t₁, ht₁', List.mem_toFinset.mp hp1⟩) rfl
    · exact disjoint_of_flatten_nodup ts hnts t₁ ht₁' t₂ ht₂' hne

theorem tileable_iff_exactCover_proof (R : Finset Cell) :
    Tileable R ↔ ∃ w : Witness, ExactCover R w := by
  constructor
  · rintro ⟨τ, hL, hdisj, hsup⟩
    refine ⟨τ.toList.map Finset.toList, ?_, ?_⟩
    · intro tile htile
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp htile
      have hP' : P ∈ τ := Finset.mem_toList.mp hP
      obtain ⟨hcard, r, c, hsub⟩ := (isL_iff_card_subset P).mp (hL P hP')
      have htf : P.toList.toFinset = P := Finset.toList_toFinset P
      refine ⟨by rw [Finset.length_toList, hcard], by rw [htf, hcard], r, c, by rw [htf]; exact hsub⟩
    · intro p
      have hpd : τ.toList.Pairwise Disjoint :=
        (Finset.nodup_toList τ).imp_of_mem fun {A B} hA hB hne =>
          hdisj (Finset.mem_toList.mp hA) (Finset.mem_toList.mp hB) hne
      rw [count_flatten_map_toList τ.toList hpd p]
      have hiff : (∃ P ∈ τ.toList, p ∈ P) ↔ p ∈ R := by
        rw [← hsup, Finset.mem_sup]
        simp only [Finset.mem_toList, id_eq]
      by_cases h : p ∈ R
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  · rintro ⟨w, hleg, hcnt⟩
    let τ : Finset (Finset Cell) := (w.map List.toFinset).toFinset
    have hnd : w.flatten.Nodup :=
      List.nodup_iff_count_le_one.mpr fun p => by
        rw [hcnt p]
        split <;> omega
    refine ⟨τ, ?_, ?_, ?_⟩
    · intro P hP
      rw [List.mem_toFinset] at hP
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hP
      obtain ⟨_, hcard, r, c, hsub⟩ := hleg t ht
      exact (isL_iff_card_subset t.toFinset).mpr ⟨hcard, r, c, hsub⟩
    · intro A hA B hB hne
      rw [Finset.mem_coe, List.mem_toFinset] at hA hB
      obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hA
      obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hB
      exact disjoint_of_flatten_nodup w hnd t₁ ht₁ t₂ ht₂ hne
    · ext p
      rw [Finset.mem_sup]
      constructor
      · rintro ⟨P, hP, hp⟩
        rw [List.mem_toFinset] at hP
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hP
        have hmem : p ∈ w.flatten := List.mem_flatten.mpr ⟨t, ht, List.mem_toFinset.mp hp⟩
        have hpos : 0 < w.flatten.count p := List.count_pos_iff.mpr hmem
        rw [hcnt p] at hpos
        by_contra hpR
        rw [ite_eq_right hpR] at hpos
        omega
      · intro hpR
        have hpos : 0 < w.flatten.count p := by rw [hcnt p, ite_eq_left hpR]; omega
        obtain ⟨t, ht, hpt⟩ := List.mem_flatten.mp (List.count_pos_iff.mp hpos)
        exact ⟨t.toFinset, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩),
          List.mem_toFinset.mpr hpt⟩

end LTrominoOrthoconvexDecide
