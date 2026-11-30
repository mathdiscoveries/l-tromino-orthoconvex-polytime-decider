/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexDecide.Allowed
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-!
# Piece (2b): orthogonal convexity and the sweep frontier bound

Proves `frontier_card_le`: for any orthogonally convex shape `s`, at every
position `i` of `sweepOrder s`, the frontier has at most `1964` cells (in fact
at most `1480`). Follows design.md Section 5 (Lemmas U0, U, U1, W, L1, L2, L3,
K, F).
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexDecide

/-! ### Row intervals, connectivity, and unimodality (Lemmas U0, U, U1, W) -/

/-- Row `r` of shape `s` contains at least one cell. -/
def RowNonempty (s : Shape) (r : ℤ) : Prop :=
  (rowEnds s r).1 ≤ (rowEnds s r).2

theorem rowNonempty_iff_exists (s : Shape) (r : ℤ) :
    RowNonempty s r ↔ ∃ c : ℤ, (r, c) ∈ region s := by
  simp only [RowNonempty, mem_region]
  constructor
  · intro h
    exact ⟨(rowEnds s r).1, le_refl _, h⟩
  · rintro ⟨c, h1, h2⟩
    omega

/-- A predicate on `ℤ` holds on a contiguous interval of integers. -/
def IsIntInterval (P : ℤ → Prop) : Prop :=
  ∀ a b c : ℤ, P a → P c → a ≤ b → b ≤ c → P b

private theorem walk_crosses_row {R : Finset Cell} :
    ∀ {a b : (R : Set Cell)},
      ((SimpleGraph.fromRel GridAdj).induce (R : Set Cell)).Walk a b →
      ∀ r : ℤ, a.1.1 ≤ r → r < b.1.1 → ∃ c : ℤ, (r, c) ∈ R ∧ (r + 1, c) ∈ R
  | _, _, .nil, _, h1, h2 => by omega
  | a, b, .cons hadj w, r, h1, h2 => by
    rename_i v
    by_cases hv : v.1.1 ≤ r
    · exact walk_crosses_row w r hv h2
    · rw [SimpleGraph.induce_adj, SimpleGraph.fromRel_adj] at hadj
      obtain ⟨_, hrel⟩ := hadj
      have hga : GridAdj a.1 v.1 ∨ GridAdj v.1 a.1 := hrel
      have hstep : a.1.1 = r ∧ v.1.1 = r + 1 ∧ a.1.2 = v.1.2 := by
        unfold GridAdj at hga
        omega
      refine ⟨a.1.2, ?_, ?_⟩
      · have ha : a.1 = (r, a.1.2) := Prod.ext hstep.1 rfl
        exact ha ▸ a.2
      · have hv' : v.1 = (r + 1, a.1.2) := Prod.ext hstep.2.1 hstep.2.2.symm
        exact hv' ▸ v.2

theorem lemma_U0 {s : Shape} (hconn : EdgeConnected (region s))
    {r₁ r₂ : ℤ} (h1 : RowNonempty s r₁) (h2 : RowNonempty s r₂)
    {r : ℤ} (hr1 : r₁ ≤ r) (hr2 : r < r₂) :
    ∃ c : ℤ, (r, c) ∈ region s ∧ (r + 1, c) ∈ region s := by
  obtain ⟨c₁, hc₁⟩ := (rowNonempty_iff_exists s r₁).mp h1
  obtain ⟨c₂, hc₂⟩ := (rowNonempty_iff_exists s r₂).mp h2
  have hreach := hconn.preconnected ⟨(r₁, c₁), hc₁⟩ ⟨(r₂, c₂), hc₂⟩
  exact hreach.elim fun w => walk_crosses_row w r hr1 hr2

theorem rowNonempty_interval {s : Shape} (hconn : EdgeConnected (region s)) :
    IsIntInterval (RowNonempty s) := by
  intro a b c ha hc hab hbc
  by_cases hbc' : b = c
  · exact hbc' ▸ hc
  · obtain ⟨col, hcol, _⟩ := lemma_U0 hconn ha hc hab (by omega)
    exact (rowNonempty_iff_exists s b).mpr ⟨col, hcol⟩

private theorem ivt_up {s : Shape} (hconn : EdgeConnected (region s)) (c : ℤ) :
    ∀ (d : ℕ) (r₁ : ℤ),
      RowNonempty s r₁ → RowNonempty s (r₁ + d) →
      (rowEnds s r₁).2 < c → c < (rowEnds s (r₁ + d)).1 →
      ∃ r' : ℤ, r₁ < r' ∧ r' < r₁ + d ∧ (r', c) ∈ region s
  | 0, r₁, h1, _, hu, hl => by
    simp only [Nat.cast_zero, add_zero] at hl
    unfold RowNonempty at h1
    omega
  | 1, r₁, h1, h2, hu, hl => by
    obtain ⟨c₀, hc0, hc1⟩ := lemma_U0 hconn h1 h2 (le_refl r₁) (by omega)
    simp only [mem_region] at hc0 hc1
    simp only [Nat.cast_one] at hl
    omega
  | d + 2, r₁, h1, h2, hu, hl => by
    have hnext_ne : RowNonempty s (r₁ + 1) :=
      rowNonempty_interval hconn r₁ (r₁ + 1) (r₁ + (d + 2 : ℕ)) h1 h2 (by omega) (by omega)
    by_cases hmem : (r₁ + 1, c) ∈ region s
    · exact ⟨r₁ + 1, by omega, by omega, hmem⟩
    · simp only [mem_region] at hmem
      obtain ⟨c₀, hc0, hc1⟩ := lemma_U0 hconn h1 h2 (le_refl r₁) (by omega)
      simp only [mem_region] at hc0 hc1
      have hu1 : (rowEnds s (r₁ + 1)).2 < c := by omega
      have he : r₁ + 1 + ((d + 1 : ℕ) : ℤ) = r₁ + ((d + 2 : ℕ) : ℤ) := by omega
      obtain ⟨r', hr1', hr2', hrc⟩ := ivt_up hconn c (d + 1) (r₁ + 1) hnext_ne (he.symm ▸ h2) hu1 (he.symm ▸ hl)
      exact ⟨r', by omega, by omega, hrc⟩

private theorem ivt_down {s : Shape} (hconn : EdgeConnected (region s)) (c : ℤ) :
    ∀ (d : ℕ) (r₁ : ℤ),
      RowNonempty s r₁ → RowNonempty s (r₁ + d) →
      c < (rowEnds s r₁).1 → (rowEnds s (r₁ + d)).2 < c →
      ∃ r' : ℤ, r₁ < r' ∧ r' < r₁ + d ∧ (r', c) ∈ region s
  | 0, r₁, h1, _, hl, hu => by
    simp only [Nat.cast_zero, add_zero] at hu
    unfold RowNonempty at h1
    omega
  | 1, r₁, h1, h2, hl, hu => by
    obtain ⟨c₀, hc0, hc1⟩ := lemma_U0 hconn h1 h2 (le_refl r₁) (by omega)
    simp only [mem_region] at hc0 hc1
    simp only [Nat.cast_one] at hu
    omega
  | d + 2, r₁, h1, h2, hl, hu => by
    have hnext_ne : RowNonempty s (r₁ + 1) :=
      rowNonempty_interval hconn r₁ (r₁ + 1) (r₁ + (d + 2 : ℕ)) h1 h2 (by omega) (by omega)
    by_cases hmem : (r₁ + 1, c) ∈ region s
    · exact ⟨r₁ + 1, by omega, by omega, hmem⟩
    · simp only [mem_region] at hmem
      obtain ⟨c₀, hc0, hc1⟩ := lemma_U0 hconn h1 h2 (le_refl r₁) (by omega)
      simp only [mem_region] at hc0 hc1
      have hl1 : c < (rowEnds s (r₁ + 1)).1 := by omega
      have he : r₁ + 1 + ((d + 1 : ℕ) : ℤ) = r₁ + ((d + 2 : ℕ) : ℤ) := by omega
      obtain ⟨r', hr1', hr2', hrc⟩ := ivt_down hconn c (d + 1) (r₁ + 1) hnext_ne (he.symm ▸ h2) hl1 (he.symm ▸ hu)
      exact ⟨r', by omega, by omega, hrc⟩

theorem lemma_U_left {s : Shape} (hcol : ColConvex (region s))
    (hconn : EdgeConnected (region s))
    {r₁ r₂ r₃ : ℤ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hne1 : RowNonempty s r₁) (hne2 : RowNonempty s r₂) (hne3 : RowNonempty s r₃) :
    (rowEnds s r₂).1 ≤ max (rowEnds s r₁).1 (rowEnds s r₃).1 := by
  by_contra hgt
  have h1 : (rowEnds s r₁).1 < (rowEnds s r₂).1 := by omega
  have h3 : (rowEnds s r₃).1 < (rowEnds s r₂).1 := by omega
  let c : ℤ := (rowEnds s r₂).1 - 1
  have hnot2 : (r₂, c) ∉ region s := by simp only [mem_region]; omega
  have hex1 : ∃ r' : ℤ, r' < r₂ ∧ (r', c) ∈ region s := by
    by_cases hm : (r₁, c) ∈ region s
    · exact ⟨r₁, h12, hm⟩
    · simp only [mem_region] at hm
      have hu1 : (rowEnds s r₁).2 < c := by omega
      have hd : r₁ + ((r₂ - r₁).toNat : ℤ) = r₂ := by omega
      obtain ⟨r', _, hr2', hrc⟩ :=
        ivt_up hconn c (r₂ - r₁).toNat r₁ hne1 (hd.symm ▸ hne2) hu1 (by rw [hd]; omega)
      exact ⟨r', by omega, hrc⟩
  have hex3 : ∃ r'' : ℤ, r₂ < r'' ∧ (r'', c) ∈ region s := by
    by_cases hm : (r₃, c) ∈ region s
    · exact ⟨r₃, h23, hm⟩
    · simp only [mem_region] at hm
      have hu3 : (rowEnds s r₃).2 < c := by omega
      have hd : r₂ + ((r₃ - r₂).toNat : ℤ) = r₃ := by omega
      obtain ⟨r'', hr2'', _, hrc⟩ :=
        ivt_down hconn c (r₃ - r₂).toNat r₂ hne2 (hd.symm ▸ hne3) (by omega) (by rw [hd]; omega)
      exact ⟨r'', hr2'', hrc⟩
  obtain ⟨r', hr', hmem'⟩ := hex1
  obtain ⟨r'', hr'', hmem''⟩ := hex3
  exact hnot2 (hcol c r' r'' r₂ hmem' hmem'' (by omega) (by omega))

theorem lemma_U_right {s : Shape} (hcol : ColConvex (region s))
    (hconn : EdgeConnected (region s))
    {r₁ r₂ r₃ : ℤ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hne1 : RowNonempty s r₁) (hne2 : RowNonempty s r₂) (hne3 : RowNonempty s r₃) :
    min (rowEnds s r₁).2 (rowEnds s r₃).2 ≤ (rowEnds s r₂).2 := by
  by_contra hlt
  have h1 : (rowEnds s r₂).2 < (rowEnds s r₁).2 := by omega
  have h3 : (rowEnds s r₂).2 < (rowEnds s r₃).2 := by omega
  let c : ℤ := (rowEnds s r₂).2 + 1
  have hnot2 : (r₂, c) ∉ region s := by simp only [mem_region]; omega
  have hex1 : ∃ r' : ℤ, r' < r₂ ∧ (r', c) ∈ region s := by
    by_cases hm : (r₁, c) ∈ region s
    · exact ⟨r₁, h12, hm⟩
    · simp only [mem_region] at hm
      have hl1 : c < (rowEnds s r₁).1 := by omega
      have hd : r₁ + ((r₂ - r₁).toNat : ℤ) = r₂ := by omega
      obtain ⟨r', _, hr2', hrc⟩ :=
        ivt_down hconn c (r₂ - r₁).toNat r₁ hne1 (hd.symm ▸ hne2) hl1 (by rw [hd]; omega)
      exact ⟨r', by omega, hrc⟩
  have hex3 : ∃ r'' : ℤ, r₂ < r'' ∧ (r'', c) ∈ region s := by
    by_cases hm : (r₃, c) ∈ region s
    · exact ⟨r₃, h23, hm⟩
    · simp only [mem_region] at hm
      have hl3 : c < (rowEnds s r₃).1 := by omega
      have hd : r₂ + ((r₃ - r₂).toNat : ℤ) = r₃ := by omega
      obtain ⟨r'', hr2'', _, hrc⟩ :=
        ivt_up hconn c (r₃ - r₂).toNat r₂ hne2 (hd.symm ▸ hne3) (by omega) (by rw [hd]; omega)
      exact ⟨r'', hr2'', hrc⟩
  obtain ⟨r', hr', hmem'⟩ := hex1
  obtain ⟨r'', hr'', hmem''⟩ := hex3
  exact hnot2 (hcol c r' r'' r₂ hmem' hmem'' (by omega) (by omega))

theorem cor_U1_left {s : Shape} (hcol : ColConvex (region s))
    (hconn : EdgeConnected (region s)) (k : ℤ) :
    IsIntInterval (fun r => RowNonempty s r ∧ (rowEnds s r).1 ≤ k) := by
  intro a b c ⟨ha, hla⟩ ⟨hc, hlc⟩ hab hbc
  by_cases hba : a = b
  · exact hba ▸ ⟨ha, hla⟩
  · by_cases hbc' : b = c
    · exact hbc' ▸ ⟨hc, hlc⟩
    · have hb : RowNonempty s b := rowNonempty_interval hconn a b c ha hc hab hbc
      have hlb := lemma_U_left hcol hconn (by omega) (by omega) ha hb hc
      exact ⟨hb, by omega⟩

theorem cor_U1_right {s : Shape} (hcol : ColConvex (region s))
    (hconn : EdgeConnected (region s)) (k : ℤ) :
    IsIntInterval (fun r => RowNonempty s r ∧ k ≤ (rowEnds s r).2) := by
  intro a b c ⟨ha, hua⟩ ⟨hc, huc⟩ hab hbc
  by_cases hba : a = b
  · exact hba ▸ ⟨ha, hua⟩
  · by_cases hbc' : b = c
    · exact hbc' ▸ ⟨hc, huc⟩
    · have hb : RowNonempty s b := rowNonempty_interval hconn a b c ha hc hab hbc
      have hub := lemma_U_right hcol hconn (by omega) (by omega) ha hb hc
      exact ⟨hb, by omega⟩

theorem lemma_W_interval {R : Finset Cell} (hcol : ColConvex R) (x : ℤ) :
    IsIntInterval (fun r => CollarRow R x r) := by
  intro a b c ha hc hab hbc col hc1 hc2
  exact hcol col a c b (ha col hc1 hc2) (hc col hc1 hc2) hab hbc

open Classical in
theorem lemma_W_kept_le {R : Finset Cell} (hcol : ColConvex R) (x : ℤ) (hx : x % 8 = 0) :
    let kept := ((R.image Prod.fst).filter fun r => CollarRow R x r ∧ ¬ Deleted R 0 x r)
    kept.card ≤ 25 := by
  dsimp only
  let comp : Finset ℤ := (R.image Prod.fst).filter fun r => CollarRow R x r
  by_cases hne : comp.Nonempty
  · let L := comp.min' hne
    let U := comp.max' hne
    have hcomp_iff : ∀ r : ℤ, CollarRow R x r ↔ L ≤ r ∧ r ≤ U := by
      intro r
      constructor
      · intro hr
        have hrm : r ∈ comp :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(r, x - 4), hr (x - 4) (by omega) (by omega), rfl⟩, hr⟩
        exact ⟨Finset.min'_le comp r hrm, Finset.le_max' comp r hrm⟩
      · rintro ⟨h1, h2⟩
        have hL : CollarRow R x L := (Finset.mem_filter.mp (Finset.min'_mem comp hne)).2
        have hU : CollarRow R x U := (Finset.mem_filter.mp (Finset.max'_mem comp hne)).2
        exact lemma_W_interval hcol x L r U hL hU h1 h2
    have hsub : ((R.image Prod.fst).filter fun r => CollarRow R x r ∧ ¬ Deleted R 0 x r) ⊆
        Finset.Icc L (L + 12) ∪ Finset.Icc (U - 11) U := by
      intro r hr
      obtain ⟨_, hC, hnotD⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrL, hrU⟩ := (hcomp_iff r).mp hC
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      by_contra hmid
      apply hnotD
      refine ⟨by omega, fun t ht1 ht2 => (hcomp_iff t).mpr ⟨by omega, by omega⟩⟩
    calc
      ((R.image Prod.fst).filter fun r => CollarRow R x r ∧ ¬ Deleted R 0 x r).card
          ≤ (Finset.Icc L (L + 12) ∪ Finset.Icc (U - 11) U).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc L (L + 12)).card + (Finset.Icc (U - 11) U).card := Finset.card_union_le _ _
      _ = 13 + 12 := by simp [Int.card_Icc]; omega
      _ = 25 := by norm_num
  · have hemp : ((R.image Prod.fst).filter fun r => CollarRow R x r ∧ ¬ Deleted R 0 x r) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro h1 h2 _
      exact absurd ⟨r, Finset.mem_filter.mpr ⟨h1, h2⟩⟩ hne
    rw [hemp]
    simp

/-! ### Label arithmetic (Lemmas L1 and L2) -/

theorem lemma_L1_step {s : Shape} {r c : ℤ}
    (_h1 : (r, c) ∈ region s) (_h2 : (r, c + 1) ∈ region s) :
    (label s (r, c + 1) = label s (r, c) ∨ label s (r, c + 1) = label s (r, c) + 1) ∧
    (label s (r, c + 1) = label s (r, c) + 1 ↔
      (c + 1) % 8 = 0 ∧ CollarRow (region s) (c + 1) r) ∧
    (label s (r, c + 1) = label s (r, c) + 1 →
      label s (r, c) = (c + 1) / 8 - 1 ∧ label s (r, c + 1) = (c + 1) / 8) := by
  have hcol : CollarRow (region s) (c + 1) r ↔
      (rowEnds s r).1 ≤ c + 1 - 4 ∧ c + 1 + 3 ≤ (rowEnds s r).2 := by
    simp only [CollarRow, mem_region]
    constructor
    · intro h
      exact ⟨(h (c + 1 - 4) (by omega) (by omega)).1, (h (c + 1 + 3) (by omega) (by omega)).2⟩
    · rintro ⟨ha, hb⟩ col hc1 hc2
      exact ⟨by omega, by omega⟩
  rw [hcol]
  simp only [label, blockLabel]
  omega

theorem lemma_L1_col_bounds {s : Shape} {r c t : ℤ}
    (h : (r, c) ∈ region s) (hl : label s (r, c) = t) :
    8 * t - 3 ≤ c ∧ c ≤ 8 * t + 10 := by
  simp only [mem_region] at h
  simp only [label, blockLabel] at hl
  omega

theorem lemma_L2_props {s : Shape} {r c : ℤ} (h : (r, c) ∈ region s) :
    let C := c / 8
    (label s (r, c) = C - 1 ∨ label s (r, c) = C ∨ label s (r, c) = C + 1) ∧
    (label s (r, c) = C + 1 ↔ 8 * C + 5 ≤ (rowEnds s r).1) ∧
    (label s (r, c) = C - 1 ↔ (rowEnds s r).2 ≤ 8 * C + 2 ∧ (rowEnds s r).1 ≤ 8 * C - 4) ∧
    (label s (r, c) = C + 1 → 5 ≤ c % 8) ∧
    (label s (r, c) = C - 1 → c % 8 ≤ 2) := by
  simp only [mem_region] at h
  simp only [label, blockLabel]
  omega

theorem lemma_L2_vert_diff {s : Shape} {r₁ r₂ c : ℤ}
    (h1 : (r₁, c) ∈ region s) (h2 : (r₂, c) ∈ region s) :
    label s (r₁, c) - label s (r₂, c) ≤ 1 ∧ label s (r₂, c) - label s (r₁, c) ≤ 1 := by
  have p1 := lemma_L2_props h1
  have p2 := lemma_L2_props h2
  dsimp only at p1 p2
  omega

theorem lemma_L2_vert_col_range {s : Shape} {r₁ r₂ c t : ℤ}
    (h1 : (r₁, c) ∈ region s) (h2 : (r₂, c) ∈ region s)
    (ht : (label s (r₁, c) = t ∧ label s (r₂, c) = t + 1) ∨
      (label s (r₁, c) = t + 1 ∧ label s (r₂, c) = t)) :
    8 * t ≤ c ∧ c ≤ 8 * t + 15 := by
  have p1 := lemma_L2_props h1
  have p2 := lemma_L2_props h2
  dsimp only at p1 p2
  omega

/-! ### Boundary counting along a column (Lemma L3) -/

/-- Boundary transitions of predicate `P` inside `S`. -/
def bdSet (S : Finset ℤ) (P : ℤ → Prop) [DecidablePred P] : Finset ℤ :=
  S.filter fun r => r + 1 ∈ S ∧ (P r ↔ ¬ P (r + 1))

theorem bdSet_interval_le_two {S : Finset ℤ} {P : ℤ → Prop} [DecidablePred P]
    (hP : IsIntInterval P) : (bdSet S P).card ≤ 2 := by
  classical
  let SP := S.filter P
  by_cases hne : SP.Nonempty
  · let m := SP.min' hne
    let M := SP.max' hne
    have hiff : ∀ r ∈ S, P r ↔ m ≤ r ∧ r ≤ M := by
      intro r hr
      constructor
      · intro hPr
        have hrm : r ∈ SP := Finset.mem_filter.mpr ⟨hr, hPr⟩
        exact ⟨Finset.min'_le SP r hrm, Finset.le_max' SP r hrm⟩
      · rintro ⟨h1, h2⟩
        have hm : P m := (Finset.mem_filter.mp (Finset.min'_mem SP hne)).2
        have hM : P M := (Finset.mem_filter.mp (Finset.max'_mem SP hne)).2
        exact hP m r M hm hM h1 h2
    have hsub : bdSet S P ⊆ ({m - 1, M} : Finset ℤ) := by
      intro r hr
      obtain ⟨hrS, hr1S, hch⟩ := Finset.mem_filter.mp hr
      rw [hiff r hrS, hiff (r + 1) hr1S] at hch
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · have hemp : bdSet S P = ∅ := by
      ext r
      simp only [bdSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hrS hr1S hch
      have hn1 : ¬ P r := fun h => hne ⟨r, Finset.mem_filter.mpr ⟨hrS, h⟩⟩
      have hn2 : ¬ P (r + 1) := fun h => hne ⟨r + 1, Finset.mem_filter.mpr ⟨hr1S, h⟩⟩
      exact hn1 (hch.mpr hn2)
    rw [hemp]
    simp

theorem lemma_L3 {s : Shape} (hcol : ColConvex (region s))
    (hconn : EdgeConnected (region s)) (c : ℤ) :
    let J := (region s).image Prod.fst |>.filter fun r => (r, c) ∈ region s
    (J.filter fun r => (r + 1, c) ∈ region s ∧ label s (r, c) ≠ label s (r + 1, c)).card ≤ 6 := by
  classical
  dsimp only
  let J := ((region s).image Prod.fst).filter fun r => (r, c) ∈ region s
  have hmemJ : ∀ r : ℤ, r ∈ J ↔ (r, c) ∈ region s := by
    intro r
    simp only [J, Finset.mem_filter, Finset.mem_image, and_iff_right_iff_imp]
    intro h
    exact ⟨(r, c), h, rfl⟩
  let C := c / 8
  by_cases hhi : 5 ≤ c % 8
  · let P : ℤ → Prop := fun r => RowNonempty s r ∧ (rowEnds s r).1 ≤ 8 * C + 4
    have hsub : (J.filter fun r => (r + 1, c) ∈ region s ∧ label s (r, c) ≠ label s (r + 1, c)) ⊆
        bdSet J P := by
      intro r hr
      obtain ⟨hrJ, hr1R, hneq⟩ := Finset.mem_filter.mp hr
      have hrR : (r, c) ∈ region s := (hmemJ r).mp hrJ
      have hr1J : r + 1 ∈ J := (hmemJ (r + 1)).mpr hr1R
      have hr_ne : RowNonempty s r := (rowNonempty_iff_exists s r).mpr ⟨c, hrR⟩
      have hr1_ne : RowNonempty s (r + 1) := (rowNonempty_iff_exists s (r + 1)).mpr ⟨c, hr1R⟩
      have p1 := lemma_L2_props hrR
      have p2 := lemma_L2_props hr1R
      dsimp only [C] at p1 p2 ⊢
      refine Finset.mem_filter.mpr ⟨hrJ, hr1J, ?_⟩
      simp only [P]
      constructor
      · intro hPr hPr1
        have hl1 : label s (r, c) = C := by omega
        have hl2 : label s (r + 1, c) = C := by omega
        exact hneq (hl1.trans hl2.symm)
      · intro hnotPr1
        by_contra hnotPr
        have hl1 : label s (r, c) = C + 1 := by
          apply p1.2.1.mpr
          by_contra hlt
          exact hnotPr ⟨hr_ne, by omega⟩
        have hl2 : label s (r + 1, c) = C + 1 := by
          apply p2.2.1.mpr
          by_contra hlt
          exact hnotPr1 ⟨hr1_ne, by omega⟩
        exact hneq (hl1.trans hl2.symm)
    exact (Finset.card_le_card hsub).trans ((bdSet_interval_le_two (cor_U1_left hcol hconn (8 * C + 4))).trans (by omega))
  · by_cases hlo : c % 8 ≤ 2
    · let P1 : ℤ → Prop := fun r => RowNonempty s r ∧ (rowEnds s r).1 ≤ 8 * C - 4
      let P2 : ℤ → Prop := fun r => RowNonempty s r ∧ 8 * C + 3 ≤ (rowEnds s r).2
      have hsub : (J.filter fun r => (r + 1, c) ∈ region s ∧ label s (r, c) ≠ label s (r + 1, c)) ⊆
          bdSet J P1 ∪ bdSet J P2 := by
        intro r hr
        obtain ⟨hrJ, hr1R, hneq⟩ := Finset.mem_filter.mp hr
        have hrR : (r, c) ∈ region s := (hmemJ r).mp hrJ
        have hr1J : r + 1 ∈ J := (hmemJ (r + 1)).mpr hr1R
        have hr_ne : RowNonempty s r := (rowNonempty_iff_exists s r).mpr ⟨c, hrR⟩
        have hr1_ne : RowNonempty s (r + 1) := (rowNonempty_iff_exists s (r + 1)).mpr ⟨c, hr1R⟩
        have p1 := lemma_L2_props hrR
        have p2 := lemma_L2_props hr1R
        dsimp only [C] at p1 p2 ⊢
        rw [Finset.mem_union]
        by_contra hneither
        have hn1 : r ∉ bdSet J P1 := fun h => hneither (Or.inl h)
        have hn2 : r ∉ bdSet J P2 := fun h => hneither (Or.inr h)
        have h1eq : P1 r ↔ P1 (r + 1) := by
          by_cases h1 : P1 r <;> by_cases h2 : P1 (r + 1)
          · exact ⟨fun _ => h2, fun _ => h1⟩
          · exact absurd (Finset.mem_filter.mpr ⟨hrJ, hr1J, ⟨fun _ => h2, fun _ => h1⟩⟩) hn1
          · exact absurd (Finset.mem_filter.mpr ⟨hrJ, hr1J, ⟨fun hp => absurd hp h1, fun hn => absurd h2 hn⟩⟩) hn1
          · exact ⟨fun hp => absurd hp h1, fun hp => absurd hp h2⟩
        have h2eq : P2 r ↔ P2 (r + 1) := by
          by_cases h1 : P2 r <;> by_cases h2 : P2 (r + 1)
          · exact ⟨fun _ => h2, fun _ => h1⟩
          · exact absurd (Finset.mem_filter.mpr ⟨hrJ, hr1J, ⟨fun _ => h2, fun _ => h1⟩⟩) hn2
          · exact absurd (Finset.mem_filter.mpr ⟨hrJ, hr1J, ⟨fun hp => absurd hp h1, fun hn => absurd h2 hn⟩⟩) hn2
          · exact ⟨fun hp => absurd hp h1, fun hp => absurd hp h2⟩
        simp only [P1, P2, hr_ne, hr1_ne, true_and] at h1eq h2eq
        have h2le : (rowEnds s r).2 ≤ 8 * C + 2 ↔ (rowEnds s (r + 1)).2 ≤ 8 * C + 2 := by
          constructor <;> intro h
          · by_contra hgt
            have : 8 * C + 3 ≤ (rowEnds s r).2 := h2eq.mpr (by omega)
            omega
          · by_contra hgt
            have : 8 * C + 3 ≤ (rowEnds s (r + 1)).2 := h2eq.mp (by omega)
            omega
        have hcm1 : label s (r, c) = C - 1 ↔ label s (r + 1, c) = C - 1 := by
          rw [p1.2.2.1, p2.2.2.1]
          exact and_congr h2le h1eq
        have h1ne : label s (r, c) ≠ C + 1 := fun h => by have := p1.2.2.2.1 h; omega
        have h2ne : label s (r + 1, c) ≠ C + 1 := fun h => by have := p2.2.2.2.1 h; omega
        have h1c : label s (r, c) = C - 1 ∨ label s (r, c) = C := by
          rcases p1.1 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h h1ne
        have h2c : label s (r + 1, c) = C - 1 ∨ label s (r + 1, c) = C := by
          rcases p2.1 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h h2ne
        rcases h1c with h1 | h1 <;> rcases h2c with h2 | h2
        · exact hneq (h1.trans h2.symm)
        · have := hcm1.mp h1; omega
        · have := hcm1.mpr h2; omega
        · exact hneq (h1.trans h2.symm)
      calc
        (J.filter fun r => (r + 1, c) ∈ region s ∧ label s (r, c) ≠ label s (r + 1, c)).card
            ≤ (bdSet J P1 ∪ bdSet J P2).card := Finset.card_le_card hsub
        _ ≤ (bdSet J P1).card + (bdSet J P2).card := Finset.card_union_le _ _
        _ ≤ 2 + 2 := Nat.add_le_add
            (bdSet_interval_le_two (cor_U1_left hcol hconn (8 * C - 4)))
            (bdSet_interval_le_two (cor_U1_right hcol hconn (8 * C + 3)))
        _ ≤ 6 := by omega
    · have hemp : (J.filter fun r => (r + 1, c) ∈ region s ∧ label s (r, c) ≠ label s (r + 1, c)) = ∅ := by
        ext r
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hrJ hr1R hneq
        have hrR := (hmemJ r).mp hrJ
        have p1 := lemma_L2_props hrR
        have p2 := lemma_L2_props hr1R
        dsimp only [C] at p1 p2
        have h1a : label s (r, c) ≠ C + 1 := fun h => by have := p1.2.2.2.1 h; omega
        have h1b : label s (r, c) ≠ C - 1 := fun h => by have := p1.2.2.2.2 h; omega
        have h2a : label s (r + 1, c) ≠ C + 1 := fun h => by have := p2.2.2.2.1 h; omega
        have h2b : label s (r + 1, c) ≠ C - 1 := fun h => by have := p2.2.2.2.2 h; omega
        have hl1 : label s (r, c) = C := by
          rcases p1.1 with h | h | h
          · exact absurd h h1b
          · exact h
          · exact absurd h h1a
        have hl2 : label s (r + 1, c) = C := by
          rcases p2.1 with h | h | h
          · exact absurd h h2b
          · exact h
          · exact absurd h h2a
        exact hneq (hl1.trans hl2.symm)
      rw [hemp]
      simp

/-! ### Inter-block edges (Lemma K) -/

private theorem sum_le_card_mul {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℕ) (k : ℕ)
    (hf : ∀ x ∈ s, f x ≤ k) : ∑ x ∈ s, f x ≤ s.card * k := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : f a ≤ k := hf a (Finset.mem_insert_self a s)
    have h2 : ∑ x ∈ s, f x ≤ s.card * k := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hcard : (insert a s).card = s.card + 1 := by simp [ha]
    rw [Finset.sum_insert ha, hcard, Nat.add_mul, Nat.one_mul]
    omega

/-- Oriented horizontal or vertical allowed grid edges of `region s` joining labels `t` and `t + 1`. -/
noncomputable def interHorEdges (s : Shape) (t : ℤ) : Finset (Cell × Cell) := by
  classical
  exact ((region s) ×ˢ (region s)).filter fun e =>
    e.1.1 = e.2.1 ∧ e.1.2 + 1 = e.2.2 ∧ ¬ Deleted (region s) 0 e.2.2 e.1.1 ∧
      ((label s e.1 = t ∧ label s e.2 = t + 1) ∨ (label s e.1 = t + 1 ∧ label s e.2 = t))

noncomputable def interVerEdges (s : Shape) (t : ℤ) : Finset (Cell × Cell) := by
  classical
  exact ((region s) ×ˢ (region s)).filter fun e =>
    e.1.2 = e.2.2 ∧ e.1.1 + 1 = e.2.1 ∧
      ((label s e.1 = t ∧ label s e.2 = t + 1) ∨ (label s e.1 = t + 1 ∧ label s e.2 = t))

noncomputable def interEdges (s : Shape) (t : ℤ) : Finset (Cell × Cell) :=
  interHorEdges s t ∪ interVerEdges s t

theorem card_interHorEdges_le {s : Shape} (hcol : ColConvex (region s)) (t : ℤ) :
    (interHorEdges s t).card ≤ 25 := by
  classical
  let x : ℤ := 8 * (t + 1)
  let kept := ((region s).image Prod.fst).filter fun r =>
    CollarRow (region s) x r ∧ ¬ Deleted (region s) 0 x r
  have hle : (interHorEdges s t).card ≤ kept.card := by
    refine Finset.card_le_card_of_injOn (fun e => e.1.1) ?_ ?_
    · rintro ⟨⟨r, c⟩, ⟨r', c'⟩⟩ he
      simp only [Finset.mem_coe, interHorEdges, Finset.mem_filter, Finset.mem_product] at he
      obtain ⟨⟨he1, he2⟩, hr, hc, hnd, hlab⟩ := he
      subst hr
      subst hc
      have hl := lemma_L1_step he1 he2
      have hstep : label s (r, c + 1) = label s (r, c) + 1 := by omega
      have ⟨hmod, hC⟩ := hl.2.1.mp hstep
      have hvals := hl.2.2 hstep
      have hx_eq : c + 1 = x := by simp only [x]; omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(r, c), he1, rfl⟩, hx_eq ▸ hC, hx_eq ▸ hnd⟩)
    · rintro ⟨⟨r₁, c₁⟩, ⟨r₁', c₁'⟩⟩ he₁ ⟨⟨r₂, c₂⟩, ⟨r₂', c₂'⟩⟩ he₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, interHorEdges, Finset.mem_filter, Finset.mem_product] at he₁ he₂
      obtain ⟨⟨h1a, h1b⟩, hr1, hc1, _, hl1⟩ := he₁
      obtain ⟨⟨h2a, h2b⟩, hr2, hc2, _, hl2⟩ := he₂
      subst hr1; subst hc1; subst hr2; subst hc2
      have l1 := lemma_L1_step h1a h1b
      have l2 := lemma_L1_step h2a h2b
      have s1 : label s (r₁, c₁ + 1) = label s (r₁, c₁) + 1 := by omega
      have s2 : label s (r₂, c₂ + 1) = label s (r₂, c₂) + 1 := by omega
      have v1 := l1.2.2 s1
      have v2 := l2.2.2 s2
      have m1 := (l1.2.1.mp s1).1
      have m2 := (l2.2.1.mp s2).1
      have hcol_eq : c₁ = c₂ := by omega
      subst heq; subst hcol_eq; rfl
  exact hle.trans (lemma_W_kept_le hcol x (by simp only [x]; omega))

theorem card_interVerEdges_le {s : Shape} (hcol : ColConvex (region s))
    (hconn : EdgeConnected (region s)) (t : ℤ) :
    (interVerEdges s t).card ≤ 96 := by
  classical
  let cols : Finset ℤ := Finset.Icc (8 * t) (8 * t + 15)
  let perCol (c : ℤ) : Finset (Cell × Cell) :=
    (((region s).image Prod.fst |>.filter fun r => (r, c) ∈ region s).filter fun r =>
      (r + 1, c) ∈ region s ∧ label s (r, c) ≠ label s (r + 1, c)).image
      fun r => ((r, c), (r + 1, c))
  have hsub : interVerEdges s t ⊆ cols.biUnion perCol := by
    rintro ⟨⟨r, c⟩, ⟨r', c'⟩⟩ he
    simp only [interVerEdges, Finset.mem_filter, Finset.mem_product] at he
    obtain ⟨⟨he1, he2⟩, hc, hr, hlab⟩ := he
    subst hc
    subst hr
    have hcr := lemma_L2_vert_col_range he1 he2 hlab
    rw [Finset.mem_biUnion]
    refine ⟨c, Finset.mem_Icc.mpr hcr, ?_⟩
    simp only [perCol, Finset.mem_image, Finset.mem_filter]
    exact ⟨r, ⟨⟨⟨(r, c), he1, rfl⟩, he1⟩, he2, by omega⟩, rfl⟩
  calc
    (interVerEdges s t).card
        ≤ (cols.biUnion perCol).card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ cols, (perCol c).card := Finset.card_biUnion_le
    _ ≤ cols.card * 6 := sum_le_card_mul cols (fun c => (perCol c).card) 6 fun c _ =>
        (Finset.card_image_le).trans (lemma_L3 hcol hconn c)
    _ = 96 := by simp only [cols, Int.card_Icc]; omega

theorem lemma_K {s : Shape} (hcol : ColConvex (region s))
    (hconn : EdgeConnected (region s)) (t : ℤ) :
    (interEdges s t).card ≤ 121 := by
  calc
    (interEdges s t).card
        ≤ (interHorEdges s t).card + (interVerEdges s t).card := Finset.card_union_le _ _
    _ ≤ 25 + 96 := Nat.add_le_add (card_interHorEdges_le hcol t) (card_interVerEdges_le hcol hconn t)
    _ = 121 := by norm_num

/-! ### `sweepOrder` sortedness and the 6-cell edge box (Lemma F) -/

theorem lexLe_refl (a : ℤ × ℤ × ℤ) : LexLe a a := by
  unfold LexLe
  omega

theorem lexLe_trans {a b c : ℤ × ℤ × ℤ} (h1 : LexLe a b) (h2 : LexLe b c) : LexLe a c := by
  unfold LexLe at *
  omega

theorem lexLe_total (a b : ℤ × ℤ × ℤ) : LexLe a b ∨ LexLe b a := by
  unfold LexLe
  omega

private theorem pairwise_orderedInsert {α : Type} (r : α → α → Prop) [DecidableRel r]
    (htrans : ∀ a b c, r a b → r b c → r a c) (htotal : ∀ a b, r a b ∨ r b a)
    (a : α) : ∀ (l : List α), l.Pairwise r → (l.orderedInsert r a).Pairwise r
  | [], _ => by simp [List.orderedInsert_nil]
  | b :: l, hpw => by
    rw [List.orderedInsert_cons]
    rw [List.pairwise_cons] at hpw
    by_cases h : r a b
    · rw [ite_eq_left h, List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, hpw.1, hpw.2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h
      · exact htrans a b x h (hpw.1 x hx')
    · rw [ite_eq_right h, List.pairwise_cons]
      have hba : r b a := (htotal a b).resolve_left h
      refine ⟨?_, pairwise_orderedInsert r htrans htotal a l hpw.2⟩
      intro x hx
      have hmem : x = a ∨ x ∈ l := by
        have hp := List.perm_orderedInsert r a l
        exact List.mem_cons.mp (hp.mem_iff.mp hx)
      rcases hmem with rfl | hx'
      · exact hba
      · exact hpw.1 x hx'

private theorem pairwise_insertionSort {α : Type} (r : α → α → Prop) [DecidableRel r]
    (htrans : ∀ a b c, r a b → r b c → r a c) (htotal : ∀ a b, r a b ∨ r b a) :
    ∀ (l : List α), (l.insertionSort r).Pairwise r
  | [] => by simp [List.insertionSort_nil]
  | a :: l => by
    rw [List.insertionSort_cons]
    exact pairwise_orderedInsert r htrans htotal a _ (pairwise_insertionSort r htrans htotal l)

theorem sweepOrder_pairwise (s : Shape) :
    (sweepOrder s).Pairwise (fun p q => LexLe (sweepKey s p) (sweepKey s q)) :=
  pairwise_insertionSort (fun p q => LexLe (sweepKey s p) (sweepKey s q))
    (fun _ _ _ h1 h2 => lexLe_trans h1 h2) (fun _ _ => lexLe_total _ _) (shapeCells s)

private theorem pairwise_take_drop {α : Type} {r : α → α → Prop}
    (hrefl : ∀ a, r a a) :
    ∀ (L : List α), L.Pairwise r → ∀ (i : ℕ) (h : i < L.length),
      (∀ w ∈ L.take (i + 1), r w L[i]) ∧ (∀ u ∈ L.drop (i + 1), r L[i] u)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: L, hpw, 0, _ => by
    rw [List.pairwise_cons] at hpw
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact hrefl w
    · intro u hu
      simp only [List.drop_succ_cons, List.drop_zero] at hu
      exact hpw.1 u hu
  | a :: L, hpw, i + 1, h => by
    rw [List.pairwise_cons] at hpw
    have hi : i < L.length := Nat.lt_of_succ_lt_succ h
    obtain ⟨h1, h2⟩ := pairwise_take_drop hrefl L hpw.2 i hi
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [List.take_succ_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact hpw.1 L[i] (List.getElem_mem hi)
      · exact h1 w hw'
    · intro u hu
      simp only [List.drop_succ_cons] at hu
      exact h2 u hu

/-- The 6-cell box containing every L-tromino that uses oriented grid edge `e`. -/
def edgeBox (e : Cell × Cell) : Finset Cell :=
  if e.1.1 = e.2.1 then
    ({e.1.1 - 1, e.1.1, e.1.1 + 1} : Finset ℤ) ×ˢ ({e.1.2, e.1.2 + 1} : Finset ℤ)
  else
    ({e.1.1, e.1.1 + 1} : Finset ℤ) ×ˢ ({e.1.2 - 1, e.1.2, e.1.2 + 1} : Finset ℤ)

theorem card_edgeBox_le (e : Cell × Cell) : (edgeBox e).card ≤ 6 := by
  unfold edgeBox
  split_ifs
  · rw [Finset.card_product]
    have h1 : ({e.1.1 - 1, e.1.1, e.1.1 + 1} : Finset ℤ).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have h2 : ({e.1.2, e.1.2 + 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    exact Nat.mul_le_mul h1 h2
  · rw [Finset.card_product]
    have h1 : ({e.1.1, e.1.1 + 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    have h2 : ({e.1.2 - 1, e.1.2, e.1.2 + 1} : Finset ℤ).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    exact Nat.mul_le_mul h1 h2

theorem isL_subset_edgeBox {P : Finset Cell} (hL : IsL P) {e : Cell × Cell}
    (he1 : e.1 ∈ P) (he2 : e.2 ∈ P)
    (hgrid : (e.1.1 = e.2.1 ∧ e.1.2 + 1 = e.2.2) ∨ (e.1.2 = e.2.2 ∧ e.1.1 + 1 = e.2.1)) :
    P ⊆ edgeBox e := by
  obtain ⟨r, c, q, _, rfl⟩ := hL
  have hsub : (corners r c).erase q ⊆ corners r c := Finset.erase_subset _ _
  have h1 := mem_corners.mp (hsub he1)
  have h2 := mem_corners.mp (hsub he2)
  intro u hu
  have hu' := mem_corners.mp (hsub hu)
  unfold edgeBox
  rcases hgrid with ⟨hr, hc⟩ | ⟨hc, hr⟩
  · rw [ite_eq_left hr]
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    omega
  · rw [ite_eq_right (by omega : e.1.1 ≠ e.2.1)]
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    omega

private theorem isL_has_two_edges {P : Finset Cell} (hL : IsL P) :
    ∃ m a b : Cell,
      P = {m, a, b} ∧
      ((m.1 = a.1 ∧ (m.2 + 1 = a.2 ∨ a.2 + 1 = m.2)) ∧
       (m.2 = b.2 ∧ (m.1 + 1 = b.1 ∨ b.1 + 1 = m.1))) := by
  obtain ⟨r, c, q, hqc, rfl⟩ := hL
  have hq4 := mem_corners.mp hqc
  rcases hq4 with ⟨hr | hr, hc | hc⟩
  · have hq : q = (r, c) := Prod.ext hr hc
    subst hq
    refine ⟨(r + 1, c + 1), (r + 1, c), (r, c + 1), ?_, ⟨rfl, Or.inr rfl⟩, ⟨rfl, Or.inr rfl⟩⟩
    ext x
    simp only [Finset.mem_erase, ne_eq, mem_corners, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega
  · have hq : q = (r, c + 1) := Prod.ext hr hc
    subst hq
    refine ⟨(r + 1, c), (r + 1, c + 1), (r, c), ?_, ⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩⟩
    ext x
    simp only [Finset.mem_erase, ne_eq, mem_corners, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega
  · have hq : q = (r + 1, c) := Prod.ext hr hc
    subst hq
    refine ⟨(r, c + 1), (r, c), (r + 1, c + 1), ?_, ⟨rfl, Or.inr rfl⟩, ⟨rfl, Or.inl rfl⟩⟩
    ext x
    simp only [Finset.mem_erase, ne_eq, mem_corners, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega
  · have hq : q = (r + 1, c + 1) := Prod.ext hr hc
    subst hq
    refine ⟨(r, c), (r, c + 1), (r + 1, c), ?_, ⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inl rfl⟩⟩
    ext x
    simp only [Finset.mem_erase, ne_eq, mem_corners, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega

private theorem edge_label_cross (lm la lb lu lw t : ℤ)
    (hma : lm - la ≤ 1 ∧ la - lm ≤ 1) (hmb : lm - lb ≤ 1 ∧ lb - lm ≤ 1)
    (hu : lu = lm ∨ lu = la ∨ lu = lb) (hw : lw = lm ∨ lw = la ∨ lw = lb)
    (hut : t ≤ lu) (hwt : lw ≤ t)
    (hnot : ¬ (lm = t ∧ la = t ∧ lb = t)) :
    ((lm = t - 1 ∧ la = t) ∨ (lm = t ∧ la = t - 1)) ∨
    ((lm = t ∧ la = t + 1) ∨ (lm = t + 1 ∧ la = t)) ∨
    ((lm = t - 1 ∧ lb = t) ∨ (lm = t ∧ lb = t - 1)) ∨
    ((lm = t ∧ lb = t + 1) ∨ (lm = t + 1 ∧ lb = t)) := by
  have hlm : lm = t - 1 ∨ lm = t ∨ lm = t + 1 := by omega
  rcases hlm with rfl | rfl | rfl <;> omega

theorem frontier_card_le_proof (s : Shape) (hs : Orthoconvex (region s)) (i : ℕ) :
    (frontier (sweepOrder s) (allowedList s) i).card ≤ 1964 := by
  classical
  rcases hs with hemp | ⟨_, hcol, hconn⟩
  · have hlen : (sweepOrder s).length = 0 := by rw [length_sweepOrder, hemp]; simp
    have hnil : sweepOrder s = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hnil]
    simp [frontier]
  · let L := sweepOrder s
    let Ps := allowedList s
    by_cases hi : i < L.length
    · let z : Cell := L[i]
      let t : ℤ := label s z
      let r₀ : ℤ := z.1
      obtain ⟨htake, hdrop⟩ :=
        pairwise_take_drop (fun a => lexLe_refl (sweepKey s a)) L (sweepOrder_pairwise s) i hi
      let sameBox : Finset Cell := ({r₀, r₀ + 1} : Finset ℤ) ×ˢ Finset.Icc (8 * t - 3) (8 * t + 10)
      let E : Finset (Cell × Cell) := interEdges s (t - 1) ∪ interEdges s t
      have hsub : frontier L Ps i ⊆ sameBox ∪ E.biUnion edgeBox := by
        intro u hu
        simp only [frontier, List.mem_toFinset, List.mem_filter, List.any_eq_true,
          Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hu
        obtain ⟨hu_drop, P, hP_mem, huP, w, hwP, hw_take⟩ := hu
        have hP_all : Allowed (region s) 0 P.toFinset :=
          ((mem_allowedList_proof s P).mp hP_mem).1
        obtain ⟨hPL, hPsub, hPedg⟩ := hP_all
        have hu_lex : LexLe (sweepKey s z) (sweepKey s u) := hdrop u hu_drop
        have hw_lex : LexLe (sweepKey s w) (sweepKey s z) := htake w hw_take
        have hu_t : t ≤ label s u := by
          unfold LexLe sweepKey at hu_lex
          dsimp only [t]
          omega
        have hw_t : label s w ≤ t := by
          unfold LexLe sweepKey at hw_lex
          dsimp only [t]
          omega
        obtain ⟨m, a, b, hPmab, ⟨hma_r, hma_c⟩, ⟨hmb_c, hmb_r⟩⟩ := isL_has_two_edges hPL
        have hmP : m ∈ P.toFinset := by rw [hPmab]; simp
        have haP : a ∈ P.toFinset := by rw [hPmab]; simp
        have hbP : b ∈ P.toFinset := by rw [hPmab]; simp
        have hmR : m ∈ region s := hPsub hmP
        have haR : a ∈ region s := hPsub haP
        have hbR : b ∈ region s := hPsub hbP
        have huP' : u ∈ P.toFinset := List.mem_toFinset.mpr huP
        have hwP' : w ∈ P.toFinset := List.mem_toFinset.mpr hwP
        rw [Finset.mem_union]
        by_cases hall : label s m = t ∧ label s a = t ∧ label s b = t
        · left
          have hu_eq : label s u = t := by
            rw [hPmab, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at huP'
            rcases huP' with rfl | rfl | rfl <;> omega
          have hw_eq : label s w = t := by
            rw [hPmab, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwP'
            rcases hwP' with rfl | rfl | rfl <;> omega
          have hu_rge : r₀ ≤ u.1 := by
            unfold LexLe sweepKey at hu_lex
            dsimp only [r₀, t] at *
            omega
          have hw_rle : w.1 ≤ r₀ := by
            unfold LexLe sweepKey at hw_lex
            dsimp only [r₀, t] at *
            omega
          have huw_row : u.1 - w.1 ≤ 1 := by
            obtain ⟨r', c', q', _, hPeq⟩ := hPL
            have hsubc : P.toFinset ⊆ corners r' c' := hPeq ▸ Finset.erase_subset _ _
            have h1 := (mem_corners.mp (hsubc huP')).1
            have h2 := (mem_corners.mp (hsubc hwP')).1
            omega
          have hu_cols := lemma_L1_col_bounds (hPsub huP') hu_eq
          simp only [sameBox, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_Icc]
          omega
        · right
          -- Oriented horizontal edge `eh` between `m` and `a`, vertical edge `ev` between `m` and `b`.
          let eh : Cell × Cell := if m.2 + 1 = a.2 then (m, a) else (a, m)
          let ev : Cell × Cell := if m.1 + 1 = b.1 then (m, b) else (b, m)
          have heh_grid : eh.1.1 = eh.2.1 ∧ eh.1.2 + 1 = eh.2.2 := by
            dsimp only [eh]; split_ifs <;> (dsimp only; omega)
          have hev_grid : ev.1.2 = ev.2.2 ∧ ev.1.1 + 1 = ev.2.1 := by
            dsimp only [ev]; split_ifs <;> (dsimp only; omega)
          have heh_mem : eh.1 ∈ P.toFinset ∧ eh.2 ∈ P.toFinset := by
            dsimp only [eh]; split_ifs <;> exact ⟨‹_›, ‹_›⟩
          have hev_mem : ev.1 ∈ P.toFinset ∧ ev.2 ∈ P.toFinset := by
            dsimp only [ev]; split_ifs <;> exact ⟨‹_›, ‹_›⟩
          have heh_notD : ¬ Deleted (region s) 0 eh.2.2 eh.1.1 := by
            have h1 : (eh.1.1, eh.2.2 - 1) ∈ P.toFinset := by
              have : (eh.1.1, eh.2.2 - 1) = eh.1 := Prod.ext rfl (by omega)
              rw [this]; exact heh_mem.1
            have h2 : (eh.1.1, eh.2.2) ∈ P.toFinset := by
              have : (eh.1.1, eh.2.2) = eh.2 := Prod.ext heh_grid.1 rfl
              rw [this]; exact heh_mem.2
            exact hPedg eh.1.1 eh.2.2 h1 h2
          have hdiff_ma : label s m - label s a ≤ 1 ∧ label s a - label s m ≤ 1 := by
            rcases hma_c with hma | ham
            · have ha' : (m.1, m.2 + 1) = a := Prod.ext hma_r hma
              have hl := (lemma_L1_step hmR (ha'.symm ▸ haR)).1
              have hm_eq : (m.1, m.2) = m := rfl
              rw [ha', hm_eq] at hl; omega
            · have hm' : (a.1, a.2 + 1) = m := Prod.ext hma_r.symm ham
              have hl := (lemma_L1_step haR (hm'.symm ▸ hmR)).1
              have ha_eq : (a.1, a.2) = a := rfl
              rw [hm', ha_eq] at hl; omega
          have hdiff_mb : label s m - label s b ≤ 1 ∧ label s b - label s m ≤ 1 := by
            have ha' : (m.1, m.2) ∈ region s := hmR
            have hb' : (b.1, m.2) ∈ region s := by
              have : (b.1, m.2) = b := Prod.ext rfl hmb_c
              rw [this]; exact hbR
            have hl := lemma_L2_vert_diff ha' hb'
            have e1 : (m.1, m.2) = m := rfl
            have e2 : (b.1, m.2) = b := Prod.ext rfl hmb_c
            rw [e1, e2] at hl
            exact hl
          have hu_cases : label s u = label s m ∨ label s u = label s a ∨ label s u = label s b := by
            rw [hPmab, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at huP'
            rcases huP' with rfl | rfl | rfl <;> simp
          have hw_cases : label s w = label s m ∨ label s w = label s a ∨ label s w = label s b := by
            rw [hPmab, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwP'
            rcases hwP' with rfl | rfl | rfl <;> simp
          have hcross := edge_label_cross (label s m) (label s a) (label s b) (label s u) (label s w) t
            hdiff_ma hdiff_mb hu_cases hw_cases hu_t hw_t hall
          have hor :
              ((label s eh.1 = t - 1 ∧ label s eh.2 = t) ∨ (label s eh.1 = t ∧ label s eh.2 = t - 1)) ∨
              ((label s eh.1 = t ∧ label s eh.2 = t + 1) ∨ (label s eh.1 = t + 1 ∧ label s eh.2 = t)) ∨
              ((label s ev.1 = t - 1 ∧ label s ev.2 = t) ∨ (label s ev.1 = t ∧ label s ev.2 = t - 1)) ∨
              ((label s ev.1 = t ∧ label s ev.2 = t + 1) ∨ (label s ev.1 = t + 1 ∧ label s ev.2 = t)) := by
            dsimp only [eh, ev]
            split_ifs <;> (
              dsimp only
              rcases hcross with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
                (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2])
          rw [Finset.mem_biUnion]
          rcases hor with h1 | h2 | h3 | h4
          · refine ⟨eh, Finset.mem_union_left _ (Finset.mem_union_left _ ?_),
              isL_subset_edgeBox hPL heh_mem.1 heh_mem.2 (Or.inl heh_grid) huP'⟩
            simp only [interHorEdges, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hPsub heh_mem.1, hPsub heh_mem.2⟩, heh_grid.1, heh_grid.2, heh_notD, by simpa using h1⟩
          · refine ⟨eh, Finset.mem_union_right _ (Finset.mem_union_left _ ?_),
              isL_subset_edgeBox hPL heh_mem.1 heh_mem.2 (Or.inl heh_grid) huP'⟩
            simp only [interHorEdges, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hPsub heh_mem.1, hPsub heh_mem.2⟩, heh_grid.1, heh_grid.2, heh_notD, h2⟩
          · refine ⟨ev, Finset.mem_union_left _ (Finset.mem_union_right _ ?_),
              isL_subset_edgeBox hPL hev_mem.1 hev_mem.2 (Or.inr hev_grid) huP'⟩
            simp only [interVerEdges, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hPsub hev_mem.1, hPsub hev_mem.2⟩, hev_grid.1, hev_grid.2, by simpa using h3⟩
          · refine ⟨ev, Finset.mem_union_right _ (Finset.mem_union_right _ ?_),
              isL_subset_edgeBox hPL hev_mem.1 hev_mem.2 (Or.inr hev_grid) huP'⟩
            simp only [interVerEdges, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hPsub hev_mem.1, hPsub hev_mem.2⟩, hev_grid.1, hev_grid.2, h4⟩
      have hsame_card : sameBox.card ≤ 28 := by
        simp only [sameBox, Finset.card_product]
        have h1 : ({r₀, r₀ + 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
        have h2 : (Finset.Icc (8 * t - 3) (8 * t + 10)).card = 14 := by
          simp only [Int.card_Icc]; omega
        rw [h2]
        omega
      have hE_card : E.card ≤ 242 := by
        calc
          E.card ≤ (interEdges s (t - 1)).card + (interEdges s t).card := Finset.card_union_le _ _
          _ ≤ 121 + 121 := Nat.add_le_add (lemma_K hcol hconn (t - 1)) (lemma_K hcol hconn t)
          _ = 242 := by norm_num
      calc
        (frontier L Ps i).card
            ≤ (sameBox ∪ E.biUnion edgeBox).card := Finset.card_le_card hsub
        _ ≤ sameBox.card + (E.biUnion edgeBox).card := Finset.card_union_le _ _
        _ ≤ sameBox.card + ∑ e ∈ E, (edgeBox e).card := Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ sameBox.card + E.card * 6 := Nat.add_le_add_left
            (sum_le_card_mul E (fun e => (edgeBox e).card) 6 fun e _ => card_edgeBox_le e) _
        _ ≤ 28 + 242 * 6 := Nat.add_le_add hsame_card (Nat.mul_le_mul_right 6 hE_card)
        _ ≤ 1964 := by norm_num
    · dsimp only [L] at hi
      have hdrop_nil : (sweepOrder s).drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simp [frontier, hdrop_nil]

end LTrominoOrthoconvexDecide
