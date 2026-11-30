/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexDecide.Surgery
public import LTrominoOrthoconvexDecide.Allowed
public import LTrominoOrthoconvexWitness.Basic
import Mathlib.Tactic.Tauto

/-!
# Piece (3): sweep dynamic programme soundness, completeness, and state count

Proves `sweep_sound`, `sweep_complete`, `sweep_states_le`, `decide_sound`,
`decide_complete`, `accepts_decide`, and `decide_empty`.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexDecide

/-! ### `indexC`, `insertNatC`, `insertAllC`, `positionsC`, `prepC` -/

theorem indexC_some_iff (p : Cell) :
    ∀ (L : List Cell) (k : ℕ),
      (indexC p L).1 = some k ↔ L[k]? = some p ∧ ∀ j < k, L[j]? ≠ some p
  | [], _ => by simp [indexC]
  | q :: L, k => by
    simp only [indexC]
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Option.some.injEq, Nat.zero_ne_add_one, false_iff, not_and, not_forall,
          Classical.not_not]
        intro _
        exact ⟨0, Nat.zero_lt_succ k', by simp⟩
    · rw [ite_eq_right hpq]
      cases h : (indexC p L).1 with
      | none =>
        simp only [reduceCtorEq, false_iff, not_and]
        intro hget hmin
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          exact hpq hget.symm
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hget
          have hsub := (indexC_some_iff p L k').mpr ⟨hget, fun j hj => by
            have := hmin (j + 1) (Nat.succ_lt_succ hj)
            simpa using this⟩
          rw [h] at hsub
          simp at hsub
      | some m =>
        simp only [Option.some.injEq]
        have hm := (indexC_some_iff p L m).mp h
        constructor
        · rintro rfl
          refine ⟨by simpa using hm.1, fun j hj => ?_⟩
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, ne_eq, Option.some.injEq]
            exact Ne.symm hpq
          | succ j' =>
            simpa using hm.2 j' (Nat.lt_of_succ_lt_succ hj)
        · rintro ⟨hget, hmin⟩
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            exact absurd hget.symm hpq
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hget
            have hk' : (indexC p L).1 = some k' :=
              (indexC_some_iff p L k').mpr ⟨hget, fun j hj => by
                have := hmin (j + 1) (Nat.succ_lt_succ hj)
                simpa using this⟩
            rw [h, Option.some.injEq] at hk'
            omega

theorem indexC_lt_length {p : Cell} {L : List Cell} {k : ℕ}
    (h : (indexC p L).1 = some k) : k < L.length := by
  have hget := ((indexC_some_iff p L k).mp h).1
  by_contra hge
  rw [List.getElem?_eq_none (by omega)] at hget
  simp at hget

theorem indexC_some_of_mem {p : Cell} : ∀ {L : List Cell}, p ∈ L → ∃ k, (indexC p L).1 = some k
  | [], h => absurd h List.not_mem_nil
  | q :: L, h => by
    simp only [indexC]
    by_cases hpq : p = q
    · exact ⟨0, by rw [ite_eq_left hpq]⟩
    · rw [ite_eq_right hpq]
      rcases List.mem_cons.mp h with rfl | hL
      · exact absurd rfl hpq
      · obtain ⟨k, hk⟩ := indexC_some_of_mem hL
        exact ⟨k + 1, by rw [hk]⟩

theorem indexC_of_nodup {L : List Cell} (hnd : L.Nodup) {k : ℕ} (hk : k < L.length) :
    (indexC L[k] L).1 = some k := by
  rw [indexC_some_iff]
  refine ⟨List.getElem?_eq_getElem hk, fun j hj heq => ?_⟩
  have hjlt : j < L.length := lt_trans hj hk
  rw [List.getElem?_eq_getElem hjlt, Option.some.injEq] at heq
  have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, hjlt⟩) (a₂ := ⟨k, hk⟩) heq
  simp only [Fin.mk.injEq] at this
  omega

theorem indexC_inj {p q : Cell} {L : List Cell} {k : ℕ}
    (hp : (indexC p L).1 = some k) (hq : (indexC q L).1 = some k) : p = q := by
  have h1 := ((indexC_some_iff p L k).mp hp).1
  have h2 := ((indexC_some_iff q L k).mp hq).1
  rw [h1, Option.some.injEq] at h2
  exact h2

theorem eqNatsC_fst : ∀ (A B : List ℕ), (eqNatsC A B).1 = true ↔ A = B
  | [], [] => by simp [eqNatsC]
  | [], _ :: _ => by simp [eqNatsC]
  | _ :: _, [] => by simp [eqNatsC]
  | a :: A, b :: B => by
    simp only [eqNatsC]
    by_cases h : a = b
    · subst h
      rw [ite_eq_left rfl, eqNatsC_fst A B]
      simp
    · rw [ite_eq_right h]
      simp [h]

theorem pairwise_lt_eq {A B : List ℕ} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (heq : ∀ k, k ∈ A ↔ k ∈ B) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b B =>
      have := (heq b).mpr List.mem_cons_self
      exact absurd this List.not_mem_nil
  | cons a A ih =>
    cases B with
    | nil =>
      have := (heq a).mp List.mem_cons_self
      exact absurd this List.not_mem_nil
    | cons b B =>
      rw [List.pairwise_cons] at hA hB
      have hab : a = b := by
        have haB : a ∈ b :: B := (heq a).mp List.mem_cons_self
        have hbA : b ∈ a :: A := (heq b).mpr List.mem_cons_self
        rcases List.mem_cons.mp haB with h1 | h1
        · exact h1
        · rcases List.mem_cons.mp hbA with h2 | h2
          · exact h2.symm
          · have := hB.1 a h1
            have := hA.1 b h2
            omega
      subst hab
      congr 1
      apply ih hA.2 hB.2
      intro k
      have hk := heq k
      simp only [List.mem_cons] at hk
      constructor
      · intro hkA
        have hka : a < k := hA.1 k hkA
        rcases hk.mp (Or.inr hkA) with rfl | hkB
        · omega
        · exact hkB
      · intro hkB
        have hka : a < k := hB.1 k hkB
        rcases hk.mpr (Or.inr hkB) with rfl | hkA
        · omega
        · exact hkA

theorem insertNatC_sound (k : ℕ) :
    ∀ (A B : List ℕ), A.Pairwise (· < ·) → (insertNatC k A).1 = some B →
      B.Pairwise (· < ·) ∧ k ∉ A ∧ ∀ x, x ∈ B ↔ x = k ∨ x ∈ A
  | [], B, _, h => by
    simp only [insertNatC, Option.some.injEq] at h
    subst h
    simp
  | a :: A, B, hpw, h => by
    rw [List.pairwise_cons] at hpw
    simp only [insertNatC] at h
    by_cases hlt : k < a
    · rw [ite_eq_left hlt, Option.some.injEq] at h
      subst h
      refine ⟨List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_cons.mpr hpw⟩, ?_, by simp⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hlt
        · exact lt_trans hlt (hpw.1 x hx')
      · simp only [List.mem_cons, not_or]
        exact ⟨by omega, fun hkA => by have := hpw.1 k hkA; omega⟩
    · rw [ite_eq_right hlt] at h
      by_cases heq : k = a
      · rw [ite_eq_left heq] at h
        simp at h
      · rw [ite_eq_right heq] at h
        cases hr : (insertNatC k A).1 with
        | none =>
          simp [hr] at h
        | some B' =>
          simp only [hr, Option.some.injEq] at h
          subst h
          obtain ⟨hB'pw, hkA, hB'mem⟩ := insertNatC_sound k A B' hpw.2 hr
          refine ⟨List.pairwise_cons.mpr ⟨fun x hx => ?_, hB'pw⟩, ?_, ?_⟩
          · rcases (hB'mem x).mp hx with rfl | hxA
            · omega
            · exact hpw.1 x hxA
          · simp only [List.mem_cons, not_or]
            exact ⟨heq, hkA⟩
          · intro x
            simp only [List.mem_cons, hB'mem]
            tauto

theorem insertNatC_complete (k : ℕ) :
    ∀ (A : List ℕ), A.Pairwise (· < ·) → k ∉ A → ∃ B, (insertNatC k A).1 = some B
  | [], _, _ => ⟨[k], rfl⟩
  | a :: A, hpw, hnot => by
    rw [List.pairwise_cons] at hpw
    simp only [List.mem_cons, not_or] at hnot
    simp only [insertNatC]
    by_cases hlt : k < a
    · exact ⟨k :: a :: A, by rw [ite_eq_left hlt]⟩
    · rw [ite_eq_right hlt, ite_eq_right hnot.1]
      obtain ⟨B', hB'⟩ := insertNatC_complete k A hpw.2 hnot.2
      exact ⟨a :: B', by rw [hB']⟩

theorem insertAllC_sound :
    ∀ (ks A B : List ℕ), A.Pairwise (· < ·) → (insertAllC ks A).1 = some B →
      B.Pairwise (· < ·) ∧ (∀ x ∈ ks, x ∉ A) ∧ ∀ x, x ∈ B ↔ x ∈ ks ∨ x ∈ A
  | [], A, B, hpw, h => by
    simp only [insertAllC, Option.some.injEq] at h
    subst h
    exact ⟨hpw, fun _ h => absurd h List.not_mem_nil, by simp⟩
  | k :: ks, A, B, hpw, h => by
    simp only [insertAllC] at h
    cases ha : (insertNatC k A).1 with
    | none =>
      simp [ha] at h
    | some A' =>
      simp only [ha] at h
      obtain ⟨hA'pw, hkA, hA'mem⟩ := insertNatC_sound k A A' hpw ha
      obtain ⟨hBpw, hksA', hBmem⟩ := insertAllC_sound ks A' B hA'pw h
      refine ⟨hBpw, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hkA
        · intro hxA
          exact hksA' x hx' ((hA'mem x).mpr (Or.inr hxA))
      · intro x
        rw [hBmem, hA'mem, List.mem_cons]
        tauto

theorem insertAllC_complete :
    ∀ (ks A : List ℕ), ks.Nodup → A.Pairwise (· < ·) → (∀ x ∈ ks, x ∉ A) →
      ∃ B, (insertAllC ks A).1 = some B
  | [], A, _, _, _ => ⟨A, rfl⟩
  | k :: ks, A, hnd, hpw, hdis => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hkks, hksnd⟩ := hnd
    obtain ⟨A', hA'⟩ := insertNatC_complete k A hpw (hdis k List.mem_cons_self)
    obtain ⟨hA'pw, _, hA'mem⟩ := insertNatC_sound k A A' hpw hA'
    obtain ⟨B, hB⟩ := insertAllC_complete ks A' hksnd hA'pw fun x hx => by
      rw [hA'mem]
      rintro (rfl | hxA)
      · exact hkks hx
      · exact hdis x (List.mem_cons_of_mem k hx) hxA
    exact ⟨B, by simp only [insertAllC, hA', hB]⟩

theorem positionsC_sound (L : List Cell) :
    ∀ (P : List Cell) (ks : List ℕ), (positionsC L P).1 = some ks →
      ks.Pairwise (· < ·) ∧ P.Nodup ∧ (∀ p ∈ P, p ∈ L) ∧
      (∀ k, k ∈ ks ↔ ∃ p ∈ P, (indexC p L).1 = some k)
  | [], ks, h => by
    simp only [positionsC, Option.some.injEq] at h
    subst h
    simp
  | p :: P, ks, h => by
    simp only [positionsC] at h
    cases ha : (positionsC L P).1 with
    | none => simp [ha] at h
    | some ks' =>
      cases hb : (indexC p L).1 with
      | none => simp [ha, hb] at h
      | some k =>
        simp only [ha, hb] at h
        obtain ⟨hks'pw, hPnd, hPL, hks'mem⟩ := positionsC_sound L P ks' ha
        obtain ⟨hkspw, hknotin, hksmem⟩ := insertNatC_sound k ks' ks hks'pw h
        have hpL : p ∈ L := by
          have hget := ((indexC_some_iff p L k).mp hb).1
          exact List.mem_of_getElem? hget
        have hpnotin : p ∉ P := fun hpP =>
          hknotin ((hks'mem k).mpr ⟨p, hpP, hb⟩)
        refine ⟨hkspw, List.nodup_cons.mpr ⟨hpnotin, hPnd⟩, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hpL
          · exact hPL q hq'
        · intro m
          rw [hksmem, hks'mem]
          constructor
          · rintro (rfl | ⟨q, hq, hqm⟩)
            · exact ⟨p, List.mem_cons_self, hb⟩
            · exact ⟨q, List.mem_cons_of_mem p hq, hqm⟩
          · rintro ⟨q, hq, hqm⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · rw [hb, Option.some.injEq] at hqm
              exact Or.inl hqm.symm
            · exact Or.inr ⟨q, hq', hqm⟩

theorem positionsC_complete {L : List Cell} (hL : L.Nodup) :
    ∀ (P : List Cell), P.Nodup → (∀ p ∈ P, p ∈ L) → ∃ ks, (positionsC L P).1 = some ks
  | [], _, _ => ⟨[], rfl⟩
  | p :: P, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hpP, hPnd⟩ := hnd
    obtain ⟨ks', hks'⟩ := positionsC_complete hL P hPnd fun q hq => hsub q (List.mem_cons_of_mem p hq)
    obtain ⟨hks'pw, _, _, hks'mem⟩ := positionsC_sound L P ks' hks'
    obtain ⟨k, hk⟩ := indexC_some_of_mem (hsub p List.mem_cons_self)
    have hknotin : k ∉ ks' := by
      rw [hks'mem]
      rintro ⟨q, hqP, hqk⟩
      exact hpP (indexC_inj hk hqk ▸ hqP)
    obtain ⟨ks, hks⟩ := insertNatC_complete k ks' hks'pw hknotin
    exact ⟨ks, by simp only [positionsC, hks', hk, hks]⟩

theorem mem_prepC_iff (L : List Cell) :
    ∀ (Ps : List (List Cell)) (q : Prepared),
      q ∈ (prepC L Ps).1 ↔ q.2.2 ∈ Ps ∧ (positionsC L q.2.2).1 = some (q.1 :: q.2.1)
  | [], q => by simp [prepC]
  | P :: Ps, q => by
    simp only [prepC]
    cases ha : (positionsC L P).1 with
    | none =>
      simp only [mem_prepC_iff L Ps q, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · simp [ha] at h2
        · exact ⟨h1, h2⟩
    | some ks =>
      cases ks with
      | nil =>
        simp only [mem_prepC_iff L Ps q, List.mem_cons]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · simp [ha] at h2
          · exact ⟨h1, h2⟩
      | cons k ks' =>
        simp only [List.mem_cons, mem_prepC_iff L Ps q]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl rfl, ha⟩
          · exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · rw [ha, Option.some.injEq, List.cons.injEq] at h2
            rcases q with ⟨q1, q2, q3⟩
            simp only at h2
            rcases h2 with ⟨rfl, rfl⟩
            exact Or.inl rfl
          · exact Or.inr ⟨h1, h2⟩

theorem mem_candsC_iff (i : ℕ) :
    ∀ (Qs : List Prepared) (q : Prepared), q ∈ (candsC i Qs).1 ↔ q ∈ Qs ∧ q.1 = i
  | [], _ => by simp [candsC]
  | a :: Qs, q => by
    simp only [candsC]
    by_cases h : a.1 = i
    · rw [ite_eq_left h, List.mem_cons, mem_candsC_iff i Qs q, List.mem_cons]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · rw [ite_eq_right h, mem_candsC_iff i Qs q, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 h
        · exact ⟨h1, h2⟩

/-! ### `addStateC`, `branchC`, `succC`, `stepC`, `runC` invariants -/

/-- A first-index position `k` of `L` is the first occurrence of some cell. -/
def IsFirstIdx (L : List Cell) (k : ℕ) : Prop :=
  ∃ p : Cell, (indexC p L).1 = some k

/-- Invariant held by every sweep state after processing positions `0 .. i - 1`. -/
def GoodState (L : List Cell) (Ps : List (List Cell)) (i : ℕ) (x : State) : Prop :=
  x.1.Pairwise (· < ·) ∧
  (∀ k ∈ x.1, i ≤ k ∧ IsFirstIdx L k) ∧
  (∀ k < i, IsFirstIdx L k) ∧
  (∀ P ∈ x.2, P ∈ Ps ∧ ∃ k ks, (k, ks, P) ∈ (prepC L Ps).1 ∧ k < i) ∧
  x.2.flatten.Nodup ∧
  (∀ p : Cell, p ∈ x.2.flatten ↔ ∃ k, (indexC p L).1 = some k ∧ (k < i ∨ k ∈ x.1))

theorem addStateC_mem (x : State) :
    ∀ (acc : List State),
      (∀ y ∈ (addStateC x acc).1, y = x ∨ y ∈ acc) ∧
      ((acc.map Prod.fst).Nodup → ((addStateC x acc).1.map Prod.fst).Nodup) ∧
      (∀ A : List ℕ, (∃ y ∈ acc, y.1 = A) ∨ x.1 = A ↔ ∃ y ∈ (addStateC x acc).1, y.1 = A)
  | [] => by simp [addStateC]
  | y :: acc => by
    obtain ⟨hmem, hnd, hex⟩ := addStateC_mem x acc
    simp only [addStateC]
    by_cases he : (eqNatsC x.1 y.1).1 = true
    · rw [ite_eq_left he]
      have hxy : x.1 = y.1 := (eqNatsC_fst x.1 y.1).mp he
      refine ⟨fun z hz => Or.inr hz, id, fun A => ?_⟩
      constructor
      · rintro (h | h)
        · exact h
        · exact ⟨y, List.mem_cons_self, hxy.symm.trans h⟩
      · exact Or.inl
    · rw [ite_eq_right he]
      have hne : x.1 ≠ y.1 := fun e => he ((eqNatsC_fst x.1 y.1).mpr e)
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inr List.mem_cons_self
        · rcases hmem z hz' with rfl | hz''
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem y hz'')
      · intro hnodup
        rw [List.map_cons, List.nodup_cons] at hnodup ⊢
        refine ⟨?_, hnd hnodup.2⟩
        intro hmemy
        obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hmemy
        rcases hmem z hz with rfl | hz'
        · exact hne hzy
        · exact hnodup.1 (List.mem_map.mpr ⟨z, hz', hzy⟩)
      · intro A
        simp only [List.mem_cons]
        constructor
        · rintro (⟨z, rfl | hz', hzA⟩ | hxA)
          · exact ⟨z, Or.inl rfl, hzA⟩
          · obtain ⟨z', hz', hz'A⟩ := (hex A).mp (Or.inl ⟨z, hz', hzA⟩)
            exact ⟨z', Or.inr hz', hz'A⟩
          · obtain ⟨z', hz', hz'A⟩ := (hex A).mp (Or.inr hxA)
            exact ⟨z', Or.inr hz', hz'A⟩
        · rintro ⟨z, rfl | hz', hzA⟩
          · exact Or.inl ⟨z, Or.inl rfl, hzA⟩
          · rcases (hex A).mpr ⟨z, hz', hzA⟩ with ⟨z', hz'', hz'A⟩ | hxA
            · exact Or.inl ⟨z', Or.inr hz'', hz'A⟩
            · exact Or.inr hxA

theorem branchC_preserves (L : List Cell) (Ps : List (List Cell)) (i : ℕ)
    (x : State) (hx : GoodState L Ps i x) (hnoti : i ∉ x.1) :
    ∀ (qs : List Prepared) (acc : List State),
      (∀ q ∈ qs, q ∈ (prepC L Ps).1 ∧ q.1 = i) →
      (∀ y ∈ acc, GoodState L Ps (i + 1) y) →
      (acc.map Prod.fst).Nodup →
      (∀ y ∈ (branchC x qs acc).1, GoodState L Ps (i + 1) y) ∧
      ((branchC x qs acc).1.map Prod.fst).Nodup ∧
      (∀ A : List ℕ, (∃ y ∈ acc, y.1 = A) → ∃ y ∈ (branchC x qs acc).1, y.1 = A)
  | [], acc, _, hacc, hnd => ⟨hacc, hnd, fun _ h => h⟩
  | q :: qs, acc, hqs, hacc, hnd => by
    simp only [branchC]
    have hq := hqs q List.mem_cons_self
    have hqs' : ∀ q' ∈ qs, q' ∈ (prepC L Ps).1 ∧ q'.1 = i :=
      fun q' hq' => hqs q' (List.mem_cons_of_mem q hq')
    cases ha : (insertAllC q.2.1 x.1).1 with
    | none =>
      exact branchC_preserves L Ps i x hx hnoti qs acc hqs' hacc hnd
    | some B =>
      have hnew : GoodState L Ps (i + 1) (B, q.2.2 :: x.2) := by
        obtain ⟨hxpw, hxk, hxlt, hxP, hxnd, hxflat⟩ := hx
        obtain ⟨hBpw, hqdis, hBmem⟩ := insertAllC_sound q.2.1 x.1 B hxpw ha
        obtain ⟨hPPs, hPpos⟩ := (mem_prepC_iff L Ps q).mp hq.1
        obtain ⟨hpospw, hPnd, _, hposmem⟩ := positionsC_sound L q.2.2 (q.1 :: q.2.1) hPpos
        rw [List.pairwise_cons] at hpospw
        have hq1 : q.1 = i := hq.2
        have hi_first : IsFirstIdx L i := by
          have := (hposmem i).mp (hq1 ▸ List.mem_cons_self)
          obtain ⟨p, _, hp⟩ := this
          exact ⟨p, hp⟩
        refine ⟨hBpw, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk
          rcases (hBmem k).mp hk with hkks | hkx
          · have hlt := hpospw.1 k hkks
            obtain ⟨p, _, hp⟩ := (hposmem k).mp (List.mem_cons_of_mem q.1 hkks)
            exact ⟨by omega, ⟨p, hp⟩⟩
          · obtain ⟨hle, hfi⟩ := hxk k hkx
            have hne : k ≠ i := fun e => hnoti (e ▸ hkx)
            exact ⟨by omega, hfi⟩
        · intro k hk
          by_cases hki : k = i
          · exact hki ▸ hi_first
          · exact hxlt k (by omega)
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hPx
          · exact ⟨hPPs, q.1, q.2.1, hq.1, by omega⟩
          · obtain ⟨h1, k, ks, h2, h3⟩ := hxP P hPx
            exact ⟨h1, k, ks, h2, by omega⟩
        · rw [List.flatten_cons, List.nodup_append]
          refine ⟨hPnd, hxnd, fun p hpP q hpflat hpq => ?_⟩
          subst hpq
          obtain ⟨k, hpk, hkcond⟩ := (hxflat p).mp hpflat
          have hkmem : k ∈ q.1 :: q.2.1 := (hposmem k).mpr ⟨p, hpP, hpk⟩
          rcases List.mem_cons.mp hkmem with rfl | hkks
          · rcases hkcond with hlt | hkx
            · omega
            · exact hnoti (hq1 ▸ hkx)
          · have hlt := hpospw.1 k hkks
            rcases hkcond with hlt2 | hkx
            · omega
            · exact hqdis k hkks hkx
        · intro p
          rw [List.flatten_cons, List.mem_append, hxflat]
          constructor
          · rintro (hpP | ⟨k, hpk, hkcond⟩)
            · have hpmem : p ∈ L := by
                have := (positionsC_sound L q.2.2 (q.1 :: q.2.1) hPpos).2.2.1 p hpP
                exact this
              obtain ⟨k, hpk⟩ := indexC_some_of_mem hpmem
              have hkmem : k ∈ q.1 :: q.2.1 := (hposmem k).mpr ⟨p, hpP, hpk⟩
              rcases List.mem_cons.mp hkmem with rfl | hkks
              · exact ⟨q.1, hpk, Or.inl (by omega)⟩
              · exact ⟨k, hpk, Or.inr ((hBmem k).mpr (Or.inl hkks))⟩
            · rcases hkcond with hlt | hkx
              · exact ⟨k, hpk, Or.inl (by omega)⟩
              · exact ⟨k, hpk, Or.inr ((hBmem k).mpr (Or.inr hkx))⟩
          · rintro ⟨k, hpk, hlt | hkB⟩
            · by_cases hki : k = i
              · subst hki
                obtain ⟨p', hp'P, hp'k⟩ := (hposmem k).mp (hq1 ▸ List.mem_cons_self)
                have := indexC_inj hpk hp'k
                exact Or.inl (this ▸ hp'P)
              · exact Or.inr ⟨k, hpk, Or.inl (by omega)⟩
            · rcases (hBmem k).mp hkB with hkks | hkx
              · obtain ⟨p', hp'P, hp'k⟩ := (hposmem k).mp (List.mem_cons_of_mem q.1 hkks)
                have := indexC_inj hpk hp'k
                exact Or.inl (this ▸ hp'P)
              · exact Or.inr ⟨k, hpk, Or.inr hkx⟩
      have hadd := addStateC_mem (B, q.2.2 :: x.2) acc
      have hacc' : ∀ y ∈ (addStateC (B, q.2.2 :: x.2) acc).1, GoodState L Ps (i + 1) y := by
        intro y hy
        rcases hadd.1 y hy with rfl | hy'
        · exact hnew
        · exact hacc y hy'
      have hnd' := hadd.2.1 hnd
      obtain ⟨h1, h2, h3⟩ := branchC_preserves L Ps i x hx hnoti qs _ hqs' hacc' hnd'
      exact ⟨h1, h2, fun A hA => h3 A ((hadd.2.2 A).mp (Or.inl hA))⟩

private theorem branchC_contains (x : State) :
    ∀ (qs : List Prepared) (acc : List State) (q : Prepared) (B : List ℕ),
      q ∈ qs → (insertAllC q.2.1 x.1).1 = some B →
      ∃ y ∈ (branchC x qs acc).1, y.1 = B
  | [], _, _, _, hq, _ => absurd hq List.not_mem_nil
  | q₀ :: qs, acc, q, B, hq, hB => by
    simp only [branchC]
    rcases List.mem_cons.mp hq with rfl | hq'
    · rw [hB]
      have hadd := (addStateC_mem (B, q.2.2 :: x.2) acc).2.2 B |>.mp (Or.inr rfl)
      have hpres : ∀ (qs' : List Prepared) (a : List State),
          (∃ y ∈ a, y.1 = B) → ∃ y ∈ (branchC x qs' a).1, y.1 = B := by
        intro qs'
        induction qs' with
        | nil => intro a h; exact h
        | cons r rs ih =>
          intro a h
          simp only [branchC]
          cases (insertAllC r.2.1 x.1).1 with
          | none => exact ih a h
          | some B' => exact ih _ ((addStateC_mem _ a).2.2 B |>.mp (Or.inl h))
      exact hpres qs _ hadd
    · cases (insertAllC q₀.2.1 x.1).1 with
      | none => exact branchC_contains x qs acc q B hq' hB
      | some B' => exact branchC_contains x qs _ q B hq' hB

theorem succC_preserves (L : List Cell) (Ps : List (List Cell)) (i : ℕ)
    (cands : List Prepared) (hcands : ∀ q ∈ cands, q ∈ (prepC L Ps).1 ∧ q.1 = i)
    (x : State) (hx : GoodState L Ps i x) (acc : List State)
    (hacc : ∀ y ∈ acc, GoodState L Ps (i + 1) y) (hnd : (acc.map Prod.fst).Nodup) :
    (∀ y ∈ (succC i cands x acc).1, GoodState L Ps (i + 1) y) ∧
    ((succC i cands x acc).1.map Prod.fst).Nodup ∧
    (∀ A : List ℕ, (∃ y ∈ acc, y.1 = A) → ∃ y ∈ (succC i cands x acc).1, y.1 = A) := by
  unfold succC
  cases hx1 : x.1 with
  | nil =>
    exact branchC_preserves L Ps i x hx (by rw [hx1]; simp) cands acc hcands hacc hnd
  | cons k A =>
    dsimp only
    by_cases hki : k = i
    · subst hki
      rw [ite_eq_left rfl]
      dsimp only
      have hnew : GoodState L Ps (k + 1) (A, x.2) := by
        obtain ⟨hxpw, hxk, hxlt, hxP, hxnd, hxflat⟩ := hx
        rw [hx1, List.pairwise_cons] at hxpw
        have hi_first : IsFirstIdx L k := (hxk k (by rw [hx1]; exact List.mem_cons_self)).2
        refine ⟨hxpw.2, ?_, ?_, ?_, hxnd, ?_⟩
        · intro m hm
          have hlt := hxpw.1 m hm
          have hfi := (hxk m (by rw [hx1]; exact List.mem_cons_of_mem k hm)).2
          exact ⟨by omega, hfi⟩
        · intro m hm
          by_cases hmk : m = k
          · exact hmk ▸ hi_first
          · exact hxlt m (by omega)
        · intro P hP
          obtain ⟨h1, k', ks', h2, h3⟩ := hxP P hP
          exact ⟨h1, k', ks', h2, by omega⟩
        · intro p
          rw [hxflat p, hx1]
          constructor
          · rintro ⟨m, hpm, hlt | hm⟩
            · exact ⟨m, hpm, Or.inl (by omega)⟩
            · rcases List.mem_cons.mp hm with rfl | hm'
              · exact ⟨m, hpm, Or.inl (by omega)⟩
              · exact ⟨m, hpm, Or.inr hm'⟩
          · rintro ⟨m, hpm, hlt | hm⟩
            · by_cases hmk : m = k
              · exact ⟨m, hpm, Or.inr (hmk ▸ List.mem_cons_self)⟩
              · exact ⟨m, hpm, Or.inl (by omega)⟩
            · exact ⟨m, hpm, Or.inr (List.mem_cons_of_mem k hm)⟩
      have hadd := addStateC_mem (A, x.2) acc
      refine ⟨fun y hy => ?_, hadd.2.1 hnd, fun B hB => (hadd.2.2 B).mp (Or.inl hB)⟩
      rcases hadd.1 y hy with rfl | hy'
      · exact hnew
      · exact hacc y hy'
    · rw [ite_eq_right hki]
      have hnoti : i ∉ x.1 := by
        rw [hx1, List.mem_cons]
        rintro (rfl | hiA)
        · exact hki rfl
        · have hxpw := hx.1
          rw [hx1, List.pairwise_cons] at hxpw
          have hlt := hxpw.1 i hiA
          have hge := (hx.2.1 k (by rw [hx1]; exact List.mem_cons_self)).1
          omega
      exact branchC_preserves L Ps i x hx hnoti cands acc hcands hacc hnd

theorem stepC_preserves (L : List Cell) (Ps : List (List Cell)) (i : ℕ)
    (cands : List Prepared) (hcands : ∀ q ∈ cands, q ∈ (prepC L Ps).1 ∧ q.1 = i) :
    ∀ (xs acc : List State),
      (∀ x ∈ xs, GoodState L Ps i x) →
      (∀ y ∈ acc, GoodState L Ps (i + 1) y) →
      (acc.map Prod.fst).Nodup →
      (∀ y ∈ (stepC i cands xs acc).1, GoodState L Ps (i + 1) y) ∧
      ((stepC i cands xs acc).1.map Prod.fst).Nodup ∧
      (∀ A : List ℕ, (∃ y ∈ acc, y.1 = A) → ∃ y ∈ (stepC i cands xs acc).1, y.1 = A)
  | [], acc, _, hacc, hnd => ⟨hacc, hnd, fun _ h => h⟩
  | x :: xs, acc, hxs, hacc, hnd => by
    simp only [stepC]
    obtain ⟨h1, h2, h3⟩ := succC_preserves L Ps i cands hcands x (hxs x List.mem_cons_self) acc hacc hnd
    obtain ⟨h4, h5, h6⟩ := stepC_preserves L Ps i cands hcands xs _
      (fun z hz => hxs z (List.mem_cons_of_mem x hz)) h1 h2
    exact ⟨h4, h5, fun A hA => h6 A (h3 A hA)⟩

theorem runC_preserves (L : List Cell) (Ps : List (List Cell)) :
    ∀ (rem : List Cell) (i : ℕ) (xs : List State),
      (∀ x ∈ xs, GoodState L Ps i x) →
      (xs.map Prod.fst).Nodup →
      (∀ y ∈ (runC (prepC L Ps).1 i rem xs).1, GoodState L Ps (i + rem.length) y) ∧
      ((runC (prepC L Ps).1 i rem xs).1.map Prod.fst).Nodup
  | [], i, xs, hxs, hnd => by
    simp only [runC, List.length_nil, Nat.add_zero]
    exact ⟨hxs, hnd⟩
  | _ :: rem, i, xs, hxs, hnd => by
    simp only [runC, List.length_cons]
    have hcands : ∀ q ∈ (candsC i (prepC L Ps).1).1, q ∈ (prepC L Ps).1 ∧ q.1 = i :=
      fun q hq => (mem_candsC_iff i (prepC L Ps).1 q).mp hq
    obtain ⟨h1, h2, _⟩ := stepC_preserves L Ps i _ hcands xs [] hxs
      (fun _ h => absurd h List.not_mem_nil) List.nodup_nil
    have hres := runC_preserves L Ps rem (i + 1) _ h1 h2
    have heq : i + 1 + rem.length = i + (rem.length + 1) := by omega
    rwa [heq] at hres

theorem init_goodState (L : List Cell) (Ps : List (List Cell)) :
    GoodState L Ps 0 ([], []) := by
  refine ⟨List.Pairwise.nil, by simp, by simp, by simp, List.nodup_nil, ?_⟩
  simp

/-! ### `sweep_sound` -/

theorem sweep_sound_proof (L : List Cell) (Ps : List (List Cell))
    (w : List (List Cell)) (h : sweep L Ps = some w) :
    (∀ P ∈ w, P ∈ Ps) ∧ ∀ p : Cell, w.flatten.count p = if p ∈ L then 1 else 0 := by
  simp only [sweep, sweepC] at h
  cases hr : (runC (prepC L Ps).1 0 L [([], [])]).1 with
  | nil => simp [hr] at h
  | cons x xs =>
    simp only [hr, Option.some.injEq] at h
    subst h
    have hgood := (runC_preserves L Ps L 0 [([], [])]
      (fun y hy => by simp at hy; subst hy; exact init_goodState L Ps)
      (by simp)).1 x (by rw [hr]; exact List.mem_cons_self)
    simp only [Nat.zero_add] at hgood
    obtain ⟨_, hxk, _, hxP, hxnd, hxflat⟩ := hgood
    refine ⟨fun P hP => (hxP P hP).1, fun p => ?_⟩
    have hmem_iff : p ∈ x.2.flatten ↔ p ∈ L := by
      rw [hxflat]
      constructor
      · rintro ⟨k, hpk, _⟩
        exact List.mem_of_getElem? ((indexC_some_iff p L k).mp hpk).1
      · intro hpL
        obtain ⟨k, hpk⟩ := indexC_some_of_mem hpL
        exact ⟨k, hpk, Or.inl (indexC_lt_length hpk)⟩
    by_cases hp : p ∈ L
    · rw [ite_eq_left hp]
      exact List.count_eq_one_of_mem hxnd (hmem_iff.mpr hp)
    · rw [ite_eq_right hp]
      exact List.count_eq_zero_of_not_mem (mt hmem_iff.mp hp)

/-! ### `sweep_states_le` -/

theorem sweep_states_le_proof (L : List Cell) (Ps : List (List Cell)) (i : ℕ) :
    (statesAt L Ps i).length ≤ 2 ^ (frontier L Ps i).card := by
  unfold statesAt
  obtain ⟨hgood, hnd⟩ := runC_preserves L Ps (L.take (i + 1)) 0 [([], [])]
    (fun y hy => by simp at hy; subst hy; exact init_goodState L Ps)
    (by simp)
  set states := (runC (prepC L Ps).1 0 (L.take (i + 1)) [([], [])]).1
  simp only [Nat.zero_add] at hgood
  by_cases hlen : i + 1 ≤ L.length
  · have htake_len : (L.take (i + 1)).length = i + 1 := List.length_take_of_le hlen
    rw [htake_len] at hgood
    let toSet : State → Finset Cell := fun x => (x.1.filterMap fun k => L[k]?).toFinset
    have hsub : ∀ x ∈ states, toSet x ∈ (frontier L Ps i).powerset := by
      intro x hx
      rw [Finset.mem_powerset]
      intro u hu
      simp only [toSet, List.mem_toFinset, List.mem_filterMap] at hu
      obtain ⟨k, hkx, hkget⟩ := hu
      obtain ⟨_, hxk, _, hxP, _, hxflat⟩ := hgood x hx
      obtain ⟨hge, p₀, hp₀⟩ := hxk k hkx
      have hp₀u : p₀ = u := by
        have hg := ((indexC_some_iff p₀ L k).mp hp₀).1
        rw [hkget, Option.some.injEq] at hg
        exact hg.symm
      subst p₀
      have hklt : k < L.length := indexC_lt_length hp₀
      have hu_drop : u ∈ L.drop (i + 1) := by
        have hget_drop : (L.drop (i + 1))[k - (i + 1)]? = some u := by
          rw [List.getElem?_drop]
          have : i + 1 + (k - (i + 1)) = k := by omega
          rw [this]
          exact hkget
        exact List.mem_of_getElem? hget_drop
      have hu_flat : u ∈ x.2.flatten := (hxflat u).mpr ⟨k, hp₀, Or.inr hkx⟩
      obtain ⟨P, hPx, huP⟩ := List.mem_flatten.mp hu_flat
      obtain ⟨hPPs, k₀, ks₀, hqprep, hk₀lt⟩ := hxP P hPx
      obtain ⟨_, hPpos⟩ := (mem_prepC_iff L Ps (k₀, ks₀, P)).mp hqprep
      obtain ⟨_, _, _, hposmem⟩ := positionsC_sound L P (k₀ :: ks₀) hPpos
      obtain ⟨w, hwP, hwk₀⟩ := (hposmem k₀).mp List.mem_cons_self
      have hw_take : w ∈ L.take (i + 1) := by
        have hget_take : (L.take (i + 1))[k₀]? = some w := by
          rw [List.getElem?_take_of_lt hk₀lt]
          exact ((indexC_some_iff w L k₀).mp hwk₀).1
        exact List.mem_of_getElem? hget_take
      simp only [frontier, List.mem_toFinset, List.mem_filter, List.any_eq_true,
        Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq]
      exact ⟨hu_drop, P, hPPs, huP, w, hwP, hw_take⟩
    have hinj : ∀ x ∈ states, ∀ y ∈ states, toSet x = toSet y → x.1 = y.1 := by
      intro x hx y hy hxy
      apply pairwise_lt_eq (hgood x hx).1 (hgood y hy).1
      intro k
      constructor
      · intro hkx
        obtain ⟨_, p, hp⟩ := (hgood x hx).2.1 k hkx
        have hget : L[k]? = some p := ((indexC_some_iff p L k).mp hp).1
        have hp_in : p ∈ toSet y := by
          rw [← hxy]
          simp only [toSet, List.mem_toFinset, List.mem_filterMap]
          exact ⟨k, hkx, hget⟩
        simp only [toSet, List.mem_toFinset, List.mem_filterMap] at hp_in
        obtain ⟨k', hk'y, hk'get⟩ := hp_in
        obtain ⟨_, p', hp'⟩ := (hgood y hy).2.1 k' hk'y
        have hget' : L[k']? = some p' := ((indexC_some_iff p' L k').mp hp').1
        rw [hk'get, Option.some.injEq] at hget'
        subst hget'
        rw [hp, Option.some.injEq] at hp'
        exact hp' ▸ hk'y
      · intro hky
        obtain ⟨_, p, hp⟩ := (hgood y hy).2.1 k hky
        have hget : L[k]? = some p := ((indexC_some_iff p L k).mp hp).1
        have hp_in : p ∈ toSet x := by
          rw [hxy]
          simp only [toSet, List.mem_toFinset, List.mem_filterMap]
          exact ⟨k, hky, hget⟩
        simp only [toSet, List.mem_toFinset, List.mem_filterMap] at hp_in
        obtain ⟨k', hk'x, hk'get⟩ := hp_in
        obtain ⟨_, p', hp'⟩ := (hgood x hx).2.1 k' hk'x
        have hget' : L[k']? = some p' := ((indexC_some_iff p' L k').mp hp').1
        rw [hk'get, Option.some.injEq] at hget'
        subst hget'
        rw [hp, Option.some.injEq] at hp'
        exact hp' ▸ hk'x
    have hnd_map : (states.map toSet).Nodup := by
      have hpw_fst : states.Pairwise (fun x y => x.1 ≠ y.1) := by
        simpa [List.Nodup, List.pairwise_map] using hnd
      rw [List.Nodup, List.pairwise_map]
      exact hpw_fst.imp_of_mem fun hx hy hne heq => hne (hinj _ hx _ hy heq)
    calc
      states.length = (states.map toSet).length := (List.length_map toSet).symm
      _ = (states.map toSet).toFinset.card := (List.toFinset_card_of_nodup hnd_map).symm
      _ ≤ (frontier L Ps i).powerset.card := Finset.card_le_card fun S hS => by
          rw [List.mem_toFinset] at hS
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hS
          exact hsub x hx
      _ = 2 ^ (frontier L Ps i).card := Finset.card_powerset _
  · have htake_len : (L.take (i + 1)).length = L.length := by
      simp only [List.length_take]; omega
    rw [htake_len] at hgood
    have hall_nil : ∀ x ∈ states, x.1 = [] := by
      intro x hx
      cases h : x.1 with
      | nil => rfl
      | cons k A =>
        obtain ⟨hge, p, hp⟩ := (hgood x hx).2.1 k (by rw [h]; exact List.mem_cons_self)
        have hlt := indexC_lt_length hp
        omega
    have hle1 : states.length ≤ 1 := by
      cases hst : states with
      | nil => simp
      | cons x xs =>
        cases xs with
        | nil => simp
        | cons y ys =>
          rw [hst] at hnd hall_nil
          rw [List.map_cons, List.map_cons, List.nodup_cons] at hnd
          have hx0 := hall_nil x List.mem_cons_self
          have hy0 := hall_nil y (List.mem_cons_of_mem x List.mem_cons_self)
          exact absurd (List.mem_cons.mpr (Or.inl (hx0.trans hy0.symm))) hnd.1
    exact hle1.trans (Nat.one_le_two_pow)

/-! ### `sweep_complete` -/

private theorem stepC_step_exact (_L : List Cell) (_Ps : List (List Cell)) (i : ℕ)
    (cands : List Prepared) (x : State) (xs acc : List State)
    (hx_mem : x ∈ xs) (B : List ℕ)
    (hstep : (∃ A, x.1 = i :: A ∧ A = B) ∨
      (i ∉ x.1 ∧ ∃ q ∈ cands, (insertAllC q.2.1 x.1).1 = some B)) :
    ∃ y ∈ (stepC i cands xs acc).1, y.1 = B := by
  have hpres_step : ∀ (ys a : List State), (∃ y ∈ a, y.1 = B) →
      ∃ y ∈ (stepC i cands ys a).1, y.1 = B := by
    intro ys
    induction ys with
    | nil => intro a h; exact h
    | cons z zs ih =>
      intro a h
      simp only [stepC]
      apply ih
      unfold succC
      cases z.1 with
      | nil =>
        have hb : ∀ (qs : List Prepared) (a' : List State), (∃ y ∈ a', y.1 = B) →
            ∃ y ∈ (branchC z qs a').1, y.1 = B := by
          intro qs
          induction qs with
          | nil => intro a' ha'; exact ha'
          | cons r rs ihr =>
            intro a' ha'
            simp only [branchC]
            cases (insertAllC r.2.1 z.1).1 with
            | none => exact ihr a' ha'
            | some B' => exact ihr _ ((addStateC_mem _ a').2.2 B |>.mp (Or.inl ha'))
        exact hb cands a h
      | cons k A =>
        dsimp only
        by_cases hki : k = i
        · rw [ite_eq_left hki]
          dsimp only
          exact (addStateC_mem _ a).2.2 B |>.mp (Or.inl h)
        · rw [ite_eq_right hki]
          have hb : ∀ (qs : List Prepared) (a' : List State), (∃ y ∈ a', y.1 = B) →
              ∃ y ∈ (branchC z qs a').1, y.1 = B := by
            intro qs
            induction qs with
            | nil => intro a' ha'; exact ha'
            | cons r rs ihr =>
              intro a' ha'
              simp only [branchC]
              cases (insertAllC r.2.1 z.1).1 with
              | none => exact ihr a' ha'
              | some B' => exact ihr _ ((addStateC_mem _ a').2.2 B |>.mp (Or.inl ha'))
          exact hb cands a h
  induction xs generalizing acc with
  | nil => exact absurd hx_mem List.not_mem_nil
  | cons z zs ih =>
    simp only [stepC]
    rcases List.mem_cons.mp hx_mem with rfl | hx_zs
    · apply hpres_step
      unfold succC
      rcases hstep with ⟨A, hx1, rfl⟩ | ⟨hnoti, q, hq, hB⟩
      · rw [hx1]
        dsimp only
        rw [ite_eq_left rfl]
        dsimp only
        exact (addStateC_mem (A, x.2) acc).2.2 A |>.mp (Or.inr rfl)
      · cases hx1 : x.1 with
        | nil => exact branchC_contains x cands acc q B hq hB
        | cons k A =>
          dsimp only
          have hki : k ≠ i := fun e => hnoti (hx1 ▸ e ▸ List.mem_cons_self)
          rw [ite_eq_right hki]
          exact branchC_contains x cands acc q B hq hB
    · exact ih _ hx_zs

theorem sweep_complete_proof (L : List Cell) (Ps : List (List Cell)) (hL : L.Nodup)
    (hPs : ∀ P ∈ Ps, P ≠ [] ∧ P.Nodup ∧ ∀ p ∈ P, p ∈ L)
    (w : List (List Cell)) (hw : (∀ P ∈ w, P ∈ Ps) ∧
      ∀ p : Cell, w.flatten.count p = if p ∈ L then 1 else 0) :
    (sweep L Ps).isSome := by
  classical
  obtain ⟨hwPs, hwcnt⟩ := hw
  have hw_nd : w.flatten.Nodup :=
    List.nodup_iff_count_le_one.mpr fun p => by rw [hwcnt p]; split <;> omega
  have hprep_w : ∀ P ∈ w, ∃ k ks, (k, ks, P) ∈ (prepC L Ps).1 := by
    intro P hP
    have hPPs := hwPs P hP
    obtain ⟨hne, hPnd, hPL⟩ := hPs P hPPs
    obtain ⟨ks, hks⟩ := positionsC_complete hL P hPnd hPL
    cases ks with
    | nil =>
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil P hne
      obtain ⟨k, hpk⟩ := indexC_some_of_mem (hPL p hp)
      have := ((positionsC_sound L P [] hks).2.2.2 k).mpr ⟨p, hp, hpk⟩
      exact absurd this List.not_mem_nil
    | cons k ks' =>
      exact ⟨k, ks', (mem_prepC_iff L Ps (k, ks', P)).mpr ⟨hPPs, hks⟩⟩
  let firstOf (P : List Cell) : ℕ :=
    match (positionsC L P).1 with
    | some (k :: _) => k
    | _ => L.length
  let target (i : ℕ) : List ℕ :=
    (List.range L.length).filter fun k =>
      decide (i ≤ k ∧ ∃ P ∈ w, firstOf P < i ∧
        ∃ p ∈ P, (indexC p L).1 = some k)
  have htarget_pw : ∀ i, (target i).Pairwise (· < ·) := fun i =>
    List.Pairwise.filter _ List.pairwise_lt_range
  have htarget_mem : ∀ i k, k ∈ target i ↔
      k < L.length ∧ i ≤ k ∧ ∃ P ∈ w, firstOf P < i ∧ ∃ p ∈ P, (indexC p L).1 = some k := by
    intro i k
    simp only [target, List.mem_filter, List.mem_range, decide_eq_true_eq]
  have hrun_inv : ∀ (rem : List Cell) (i : ℕ) (xs : List State),
      i + rem.length ≤ L.length →
      (∃ x ∈ xs, x.1 = target i) →
      ∃ y ∈ (runC (prepC L Ps).1 i rem xs).1, y.1 = target (i + rem.length) := by
    intro rem
    induction rem with
    | nil => intro i xs _ h; simpa [runC] using h
    | cons _ rem ih =>
      intro i xs hlen ⟨x, hx_mem, hx_eq⟩
      simp only [runC, List.length_cons] at hlen ⊢
      have hilt : i < L.length := by omega
      have hstep_res : ∃ y ∈ (stepC i (candsC i (prepC L Ps).1).1 xs []).1,
          y.1 = target (i + 1) := by
        apply stepC_step_exact L Ps i _ x xs [] hx_mem (target (i + 1))
        by_cases hi_in : i ∈ target i
        · left
          cases hti : target i with
          | nil => rw [hti] at hi_in; exact absurd hi_in List.not_mem_nil
          | cons k A =>
            have hki : k = i := by
              have hge := ((htarget_mem i k).mp (hti ▸ List.mem_cons_self)).2.1
              have hpw := htarget_pw i
              rw [hti, List.pairwise_cons] at hpw
              rcases List.mem_cons.mp (hti ▸ hi_in) with rfl | hiA
              · rfl
              · have := hpw.1 i hiA; omega
            subst k
            refine ⟨A, hx_eq.trans hti, ?_⟩
            refine pairwise_lt_eq ?_ (htarget_pw (i + 1)) ?_
            · have hpw := htarget_pw i; rw [hti, List.pairwise_cons] at hpw; exact hpw.2
            · intro m
              have hpw := htarget_pw i; rw [hti, List.pairwise_cons] at hpw
              constructor
              · intro hmA
                have hgt := hpw.1 m hmA
                obtain ⟨hmlt, _, P, hPw, hfirst, p, hpP, hpm⟩ :=
                  (htarget_mem i m).mp (hti ▸ List.mem_cons_of_mem i hmA)
                exact (htarget_mem (i + 1) m).mpr ⟨hmlt, by omega, P, hPw, by omega, p, hpP, hpm⟩
              · intro hm1
                obtain ⟨hmlt, hmge, P, hPw, hfirst, p, hpP, hpm⟩ := (htarget_mem (i + 1) m).mp hm1
                have hnoti_first : firstOf P ≠ i := by
                  intro hfi
                  -- `L[i]` is covered by both `P` and the tile witnessing `i ∈ target i`, contradicting `hw_nd`.
                  obtain ⟨_, _, P₀, hP₀w, hfirst₀, p₀, hp₀P₀, hp₀i⟩ := (htarget_mem i i).mp hi_in
                  obtain ⟨kP, ksP, hqP⟩ := hprep_w P hPw
                  have hPpos := ((mem_prepC_iff L Ps _).mp hqP).2
                  have hkPeq : kP = i := by
                    simp only [firstOf, hPpos] at hfi
                    exact hfi
                  obtain ⟨p₁, hp₁P, hp₁i⟩ :=
                    ((positionsC_sound L P (kP :: ksP) hPpos).2.2.2 i).mp (hkPeq ▸ List.mem_cons_self)
                  have hp_eq : p₁ = p₀ := indexC_inj hp₁i hp₀i
                  subst hp_eq
                  have hneP : P ≠ P₀ := fun e => by rw [e] at hfi; omega
                  have hdisj := disjoint_of_flatten_nodup w hw_nd P hPw P₀ hP₀w (fun e => by
                    have hcnt1 := hwcnt p₁
                    have h1 : p₁ ∈ P := hp₁P
                    have h2 : p₁ ∈ P₀ := hp₀P₀
                    -- wait: P ≠ P₀ and both in w with p₁ in both gives count ≥ 2!
                    exact hneP (by
                      -- Actually prove directly from `w.flatten.Nodup`: two distinct occurrences in w are disjoint!
                      exfalso
                      have hsplit : ∀ (ws : List (List Cell)), ws.flatten.Nodup →
                          ∀ A ∈ ws, ∀ B ∈ ws, A ≠ B → ∀ z ∈ A, z ∉ B := by
                        intro ws
                        induction ws with
                        | nil => intro _ _ h; exact absurd h List.not_mem_nil
                        | cons C Cs ihC =>
                          intro hndC A hA B hB hneAB z hzA hzB
                          rw [List.flatten_cons, List.nodup_append] at hndC
                          rcases List.mem_cons.mp hA with rfl | hAC <;>
                            rcases List.mem_cons.mp hB with rfl | hBC
                          · exact hneAB rfl
                          · exact hndC.2.2 z hzA z (List.mem_flatten.mpr ⟨B, hBC, hzB⟩) rfl
                          · exact hndC.2.2 z hzB z (List.mem_flatten.mpr ⟨A, hAC, hzA⟩) rfl
                          · exact ihC hndC.2.1 A hAC B hBC hneAB z hzA hzB
                      exact hsplit w hw_nd P hPw P₀ hP₀w hneP p₁ hp₁P hp₀P₀))
                  exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hp₁P) (List.mem_toFinset.mpr hp₀P₀)
                have hmin : m ∈ target i :=
                  (htarget_mem i m).mpr ⟨hmlt, by omega, P, hPw, by omega, p, hpP, hpm⟩
                rw [hti, List.mem_cons] at hmin
                exact hmin.resolve_left (by omega)
        · right
          refine ⟨hx_eq ▸ hi_in, ?_⟩
          have hli_mem : L[i] ∈ L := List.getElem_mem hilt
          have hcnt_pos : 0 < w.flatten.count L[i] := by rw [hwcnt L[i], ite_eq_left hli_mem]; omega
          obtain ⟨P, hPw, hliP⟩ := List.mem_flatten.mp (List.count_pos_iff.mp hcnt_pos)
          obtain ⟨kP, ksP, hqP⟩ := hprep_w P hPw
          have hPpos := ((mem_prepC_iff L Ps _).mp hqP).2
          obtain ⟨hpospw, _, _, hposmem⟩ := positionsC_sound L P (kP :: ksP) hPpos
          rw [List.pairwise_cons] at hpospw
          have hidx_i : (indexC L[i] L).1 = some i := indexC_of_nodup hL hilt
          have hi_in_pos : i ∈ kP :: ksP := (hposmem i).mpr ⟨L[i], hliP, hidx_i⟩
          have hfirst_eq : firstOf P = kP := by simp [firstOf, hPpos]
          have hkPi : kP = i := by
            rcases List.mem_cons.mp hi_in_pos with h1 | h2
            · exact h1.symm
            · have hlt := hpospw.1 i h2
              exact absurd ((htarget_mem i i).mpr ⟨hilt, le_refl i, P, hPw, hfirst_eq ▸ hlt, L[i], hliP, hidx_i⟩) hi_in
          rw [hkPi] at hpospw hposmem hPpos hfirst_eq hqP
          have hdis : ∀ m ∈ ksP, m ∉ x.1 := by
            intro m hm hmx
            rw [hx_eq, htarget_mem] at hmx
            obtain ⟨_, _, P₀, hP₀w, hfirst₀, p₀, hp₀P₀, hp₀m⟩ := hmx
            obtain ⟨p₁, hp₁P, hp₁m⟩ := (hposmem m).mp (List.mem_cons_of_mem i hm)
            have heqp : p₁ = p₀ := indexC_inj hp₁m hp₀m
            subst heqp
            have hneP : P ≠ P₀ := fun e => by rw [e] at hfirst_eq; omega
            have hsplit : ∀ (ws : List (List Cell)), ws.flatten.Nodup →
                ∀ A ∈ ws, ∀ B ∈ ws, A ≠ B → ∀ z ∈ A, z ∉ B := by
              intro ws
              induction ws with
              | nil => intro _ _ h; exact absurd h List.not_mem_nil
              | cons C Cs ihC =>
                intro hndC A hA B hB hneAB z hzA hzB
                rw [List.flatten_cons, List.nodup_append] at hndC
                rcases List.mem_cons.mp hA with rfl | hAC <;>
                  rcases List.mem_cons.mp hB with rfl | hBC
                · exact hneAB rfl
                · exact hndC.2.2 z hzA z (List.mem_flatten.mpr ⟨B, hBC, hzB⟩) rfl
                · exact hndC.2.2 z hzB z (List.mem_flatten.mpr ⟨A, hAC, hzA⟩) rfl
                · exact ihC hndC.2.1 A hAC B hBC hneAB z hzA hzB
            exact hsplit w hw_nd P hPw P₀ hP₀w hneP p₁ hp₁P hp₀P₀
          have hks_nd : ksP.Nodup := hpospw.2.imp fun h => Nat.ne_of_lt h
          obtain ⟨B, hB⟩ := insertAllC_complete ksP x.1 hks_nd (hx_eq ▸ htarget_pw i) hdis
          obtain ⟨hBpw, _, hBmem⟩ := insertAllC_sound ksP x.1 B (hx_eq ▸ htarget_pw i) hB
          have hBeq : B = target (i + 1) := by
            apply pairwise_lt_eq hBpw (htarget_pw (i + 1))
            intro m
            rw [hBmem, hx_eq, htarget_mem, htarget_mem]
            constructor
            · rintro (hmks | ⟨hmlt, hmge, P₀, hP₀w, hfirst₀, p₀, hp₀P₀, hp₀m⟩)
              · obtain ⟨p, hpP, hpm⟩ := (hposmem m).mp (List.mem_cons_of_mem i hmks)
                have hgt := hpospw.1 m hmks
                exact ⟨indexC_lt_length hpm, by omega, P, hPw, by omega, p, hpP, hpm⟩
              · have hne : m ≠ i := fun e => hi_in ((htarget_mem i i).mpr
                  ⟨hilt, le_refl i, P₀, hP₀w, hfirst₀, p₀, hp₀P₀, e ▸ hp₀m⟩)
                exact ⟨hmlt, by omega, P₀, hP₀w, by omega, p₀, hp₀P₀, hp₀m⟩
            · rintro ⟨hmlt, hmge, P₀, hP₀w, hfirst₀, p₀, hp₀P₀, hp₀m⟩
              by_cases hfi : firstOf P₀ = i
              · left
                have hP₀eq : P₀ = P := by
                  obtain ⟨k₀, ks₀, hq₀⟩ := hprep_w P₀ hP₀w
                  have hP₀pos := ((mem_prepC_iff L Ps _).mp hq₀).2
                  have hk₀i : k₀ = i := by simp only [firstOf, hP₀pos] at hfi; exact hfi
                  obtain ⟨p₁, hp₁P₀, hp₁i⟩ :=
                    ((positionsC_sound L P₀ (k₀ :: ks₀) hP₀pos).2.2.2 i).mp (hk₀i ▸ List.mem_cons_self)
                  have heqp : p₁ = L[i] := indexC_inj hp₁i hidx_i
                  subst heqp
                  by_contra hne
                  have hsplit : ∀ (ws : List (List Cell)), ws.flatten.Nodup →
                      ∀ A ∈ ws, ∀ B ∈ ws, A ≠ B → ∀ z ∈ A, z ∉ B := by
                    intro ws
                    induction ws with
                    | nil => intro _ _ h; exact absurd h List.not_mem_nil
                    | cons C Cs ihC =>
                      intro hndC A hA B hB hneAB z hzA hzB
                      rw [List.flatten_cons, List.nodup_append] at hndC
                      rcases List.mem_cons.mp hA with rfl | hAC <;>
                        rcases List.mem_cons.mp hB with rfl | hBC
                      · exact hneAB rfl
                      · exact hndC.2.2 z hzA z (List.mem_flatten.mpr ⟨B, hBC, hzB⟩) rfl
                      · exact hndC.2.2 z hzB z (List.mem_flatten.mpr ⟨A, hAC, hzA⟩) rfl
                      · exact ihC hndC.2.1 A hAC B hBC hneAB z hzA hzB
                  exact hsplit w hw_nd P₀ hP₀w P hPw hne L[i] hp₁P₀ hliP
                subst hP₀eq
                have hm_pos : m ∈ i :: ksP := (hposmem m).mpr ⟨p₀, hp₀P₀, hp₀m⟩
                exact (List.mem_cons.mp hm_pos).resolve_left (by omega)
              · right
                exact ⟨hmlt, by omega, P₀, hP₀w, by omega, p₀, hp₀P₀, hp₀m⟩
          refine ⟨(i, ksP, P), (mem_candsC_iff i _ _).mpr ⟨hqP, rfl⟩, hBeq ▸ hB⟩
      have hres := ih (i + 1) _ (by omega) hstep_res
      have heq : i + 1 + rem.length = i + (rem.length + 1) := by omega
      rwa [heq] at hres
  have h0 : target 0 = [] := by
    cases ht : target 0 with
    | nil => rfl
    | cons k _ =>
      have := ((htarget_mem 0 k).mp (ht ▸ List.mem_cons_self)).2.2
      obtain ⟨_, _, hlt, _⟩ := this
      omega
  obtain ⟨y, hy, _⟩ := hrun_inv L 0 [([], [])] (by omega) ⟨([], []), List.mem_cons_self, h0.symm⟩
  simp only [sweep, sweepC]
  cases hr : (runC (prepC L Ps).1 0 L [([], [])]).1 with
  | nil => rw [hr] at hy; exact absurd hy List.not_mem_nil
  | cons _ _ => simp

/-! ### Top-level decider theorems -/

theorem decideTiling_eq_sweep (s : Shape) :
    decideTiling s = sweep (sweepOrder s) (allowedList s) := by
  simp only [decideTiling, decideCost, sweep, allowedList, cellsC_fst, sortC_fst, sweepOrder]

theorem decide_sound_proof (s : Shape) (w : Witness) (h : decideTiling s = some w) :
    ExactCover (region s) w := by
  rw [decideTiling_eq_sweep] at h
  obtain ⟨hmem, hcnt⟩ := sweep_sound_proof (sweepOrder s) (allowedList s) w h
  refine ⟨fun tile htile => ?_, fun p => ?_⟩
  · obtain ⟨⟨hL, _, _⟩, hpw⟩ := (mem_allowedList_proof s tile).mp (hmem tile htile)
    have hnd : tile.Nodup := hpw.imp fun hlt => fun e => cellLt_irrefl _ (e ▸ hlt)
    obtain ⟨hcard, r, c, hsub⟩ := (isL_iff_card_subset tile.toFinset).mp hL
    exact ⟨by rw [← List.toFinset_card_of_nodup hnd, hcard], hcard, r, c, hsub⟩
  · rw [hcnt p]
    by_cases hp : p ∈ region s
    · rw [ite_eq_left ((mem_sweepOrder s p).mpr hp), ite_eq_left hp]
    · rw [ite_eq_right (mt (mem_sweepOrder s p).mp hp), ite_eq_right hp]

private theorem exists_sorted_list_of_isL {P : Finset Cell} (hL : IsL P) :
    ∃ t : List Cell, t.toFinset = P ∧ t.Pairwise CellLt := by
  obtain ⟨r, c, q, hqc, rfl⟩ := hL
  have hq4 := mem_corners.mp hqc
  rcases hq4 with ⟨hr | hr, hc | hc⟩
  · have hq : q = (r, c) := Prod.ext hr hc
    subst hq
    refine ⟨[(r, c + 1), (r + 1, c), (r + 1, c + 1)], ?_, by simp [CellLt]⟩
    ext x
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty,
      or_false, Finset.mem_erase, ne_eq, mem_corners, Prod.ext_iff]
    omega
  · have hq : q = (r, c + 1) := Prod.ext hr hc
    subst hq
    refine ⟨[(r, c), (r + 1, c), (r + 1, c + 1)], ?_, by simp [CellLt]⟩
    ext x
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty,
      or_false, Finset.mem_erase, ne_eq, mem_corners, Prod.ext_iff]
    omega
  · have hq : q = (r + 1, c) := Prod.ext hr hc
    subst hq
    refine ⟨[(r, c), (r, c + 1), (r + 1, c + 1)], ?_, by simp [CellLt]⟩
    ext x
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty,
      or_false, Finset.mem_erase, ne_eq, mem_corners, Prod.ext_iff]
    omega
  · have hq : q = (r + 1, c + 1) := Prod.ext hr hc
    subst hq
    refine ⟨[(r, c), (r, c + 1), (r + 1, c)], ?_, by simp [CellLt]⟩
    ext x
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty,
      or_false, Finset.mem_erase, ne_eq, mem_corners, Prod.ext_iff]
    omega

theorem decide_complete_proof (s : Shape) (h : ∃ w : Witness, ExactCover (region s) w) :
    (decideTiling s).isSome := by
  classical
  rw [decideTiling_eq_sweep]
  have htile : Tileable (region s) := (tileable_iff_exactCover_proof (region s)).mpr h
  obtain ⟨τ, ⟨hτL, hτpd, hτsup⟩, hτall⟩ := (surgery_proof (region s) 0).mp htile
  let toSorted (P : Finset Cell) : List Cell :=
    if hP : IsL P then Classical.choose (exists_sorted_list_of_isL hP) else []
  have htoSorted : ∀ P ∈ τ, (toSorted P).toFinset = P ∧ (toSorted P).Pairwise CellLt := by
    intro P hP
    have hL := hτL P hP
    simp only [toSorted, dite_eq_left hL]
    exact Classical.choose_spec (exists_sorted_list_of_isL hL)
  let w' : List (List Cell) := τ.toList.map toSorted
  have hcnt_w' : ∀ (Ls : List (Finset Cell)), (∀ P ∈ Ls, P ∈ τ) → Ls.Pairwise Disjoint →
      ∀ p : Cell, (Ls.map toSorted).flatten.count p = if ∃ P ∈ Ls, p ∈ P then 1 else 0 := by
    intro Ls
    induction Ls with
    | nil => intro _ _ _; simp
    | cons P Ls ih =>
      intro hmem hpd p
      rw [List.pairwise_cons] at hpd
      have hPτ := hmem P List.mem_cons_self
      obtain ⟨htf, hpw⟩ := htoSorted P hPτ
      have hndP : (toSorted P).Nodup := hpw.imp fun hlt => fun e => cellLt_irrefl _ (e ▸ hlt)
      simp only [List.map_cons, List.flatten_cons, List.count_append,
        ih (fun Q hQ => hmem Q (List.mem_cons_of_mem P hQ)) hpd.2 p]
      by_cases hp : p ∈ P
      · have hpL : p ∈ toSorted P := List.mem_toFinset.mp (htf.symm ▸ hp)
        have hc1 : (toSorted P).count p = 1 := List.count_eq_one_of_mem hndP hpL
        have hnot : ¬ ∃ Q ∈ Ls, p ∈ Q := by
          rintro ⟨Q, hQ, hpQ⟩
          exact Finset.disjoint_left.mp (hpd.1 Q hQ) hp hpQ
        rw [hc1, ite_eq_right hnot, ite_eq_left ⟨P, List.mem_cons_self, hp⟩]
      · have hpL : p ∉ toSorted P := fun h' => hp (htf ▸ List.mem_toFinset.mpr h')
        have hc0 : (toSorted P).count p = 0 := List.count_eq_zero_of_not_mem hpL
        have heq : (∃ Q ∈ P :: Ls, p ∈ Q) ↔ (∃ Q ∈ Ls, p ∈ Q) := by
          constructor
          · rintro ⟨Q, hQ, hpQ⟩
            rcases List.mem_cons.mp hQ with rfl | hQ'
            · exact absurd hpQ hp
            · exact ⟨Q, hQ', hpQ⟩
          · rintro ⟨Q, hQ, hpQ⟩
            exact ⟨Q, List.mem_cons_of_mem P hQ, hpQ⟩
        rw [hc0, Nat.zero_add]
        by_cases hex : ∃ Q ∈ Ls, p ∈ Q
        · rw [ite_eq_left hex, ite_eq_left (heq.mpr hex)]
        · rw [ite_eq_right hex, ite_eq_right (mt heq.mp hex)]
  refine sweep_complete_proof (sweepOrder s) (allowedList s) (sweepOrder_nodup s) ?_ w' ?_
  · intro P hP
    obtain ⟨⟨hPL, hPsub, _⟩, hpw⟩ := (mem_allowedList_proof s P).mp hP
    have hnd : P.Nodup := hpw.imp fun hlt => fun e => cellLt_irrefl _ (e ▸ hlt)
    have hne : P ≠ [] := by
      intro hnil
      have := isL_card hPL
      rw [hnil] at this
      simp at this
    exact ⟨hne, hnd, fun p hp => (mem_sweepOrder s p).mpr (hPsub (List.mem_toFinset.mpr hp))⟩
  · refine ⟨fun t ht => ?_, fun p => ?_⟩
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp ht
      have hPτ := Finset.mem_toList.mp hP
      obtain ⟨htf, hpw⟩ := htoSorted P hPτ
      exact (mem_allowedList_proof s (toSorted P)).mpr ⟨htf.symm ▸ hτall P hPτ, hpw⟩
    · have hpd : τ.toList.Pairwise Disjoint :=
        (Finset.nodup_toList τ).imp_of_mem fun hA hB hne =>
          hτpd (Finset.mem_toList.mp hA) (Finset.mem_toList.mp hB) hne
      rw [hcnt_w' τ.toList (fun P hP => Finset.mem_toList.mp hP) hpd p]
      have hiff : (∃ P ∈ τ.toList, p ∈ P) ↔ p ∈ sweepOrder s := by
        rw [mem_sweepOrder, ← hτsup, Finset.mem_sup]
        simp only [Finset.mem_toList, id_eq]
      by_cases hp : p ∈ sweepOrder s
      · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
      · rw [ite_eq_right (mt hiff.mp hp), ite_eq_right hp]

theorem accepts_decide_proof (s : Shape) :
    accepts (region s) (decideTiling s) = true ↔ ∃ w : Witness, ExactCover (region s) w := by
  have hiff : accepts (region s) (decideTiling s) = true ↔
      ∃ tiles, decideTiling s = some tiles ∧ ExactCover (region s) tiles :=
    LTrominoOrthoconvexWitness.accepts_iff (region s) (decideTiling s)
  rw [hiff]
  constructor
  · rintro ⟨tiles, _, hex⟩
    exact ⟨tiles, hex⟩
  · intro hex
    have hsome := decide_complete_proof s hex
    cases hd : decideTiling s with
    | none => rw [hd] at hsome; simp at hsome
    | some w => exact ⟨w, rfl, decide_sound_proof s w hd⟩

theorem decide_empty_proof : decideTiling [] = some [] := by
  decide +kernel

end LTrominoOrthoconvexDecide
