/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexDecide.TilingEquiv
public import Mathlib.Data.List.Nodup

/-!
# Functional correctness of the cells, sorting, and allowed-placement routines

Proves `mem_shapeCells`, `shapeCells_nodup`, `cellsC_fst`, `sortC_fst`,
`sweepOrder_perm`, `sweepOrder_nodup`, `deletedC_fst`, and `mem_allowedList`.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexDecide

/-! ### Lookups and shape cells -/

theorem nthC_fst {α : Type} : ∀ (l : List α) (k : ℕ), (nthC l k).1 = l[k]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => by simp only [nthC, nthC_fst l k, List.getElem?_cons_succ]

theorem rowEndsC_fst (s : Shape) (r : ℤ) : (rowEndsC s r).1 = rowEnds s r := by
  unfold rowEndsC rowEnds
  split
  · simp only [nthC_fst]
  · rfl

theorem mem_zipIdx_gen {α : Type} :
    ∀ (s : List α) (n : ℕ) (a : α) (i : ℕ),
      (a, i) ∈ s.zipIdx n ↔ n ≤ i ∧ s[i - n]? = some a
  | [], _, _, _ => by simp
  | x :: xs, n, a, i => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq, mem_zipIdx_gen xs (n + 1)]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hge, hget⟩)
      · simp
      · refine ⟨by omega, ?_⟩
        have h1 : i - n = (i - (n + 1)) + 1 := by omega
        rw [h1]
        exact hget
    · rintro ⟨hge, hget⟩
      by_cases h : i = n
      · subst h
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        exact Or.inl ⟨hget.symm, rfl⟩
      · right
        refine ⟨by omega, ?_⟩
        have h1 : i - n = (i - (n + 1)) + 1 := by omega
        rw [h1] at hget
        exact hget

theorem mem_shapeCells (s : Shape) (p : Cell) :
    p ∈ shapeCells s ↔ (rowEnds s p.1).1 ≤ p.2 ∧ p.2 ≤ (rowEnds s p.1).2 := by
  rcases p with ⟨r, c⟩
  simp only [shapeCells, List.mem_flatMap, rowEnds]
  constructor
  · rintro ⟨⟨row, i⟩, hmem, hp⟩
    rw [mem_zipIdx_gen s 0] at hmem
    obtain ⟨_, hget⟩ := hmem
    simp only [Nat.sub_zero] at hget
    cases row with
    | none => simp at hp
    | some lr =>
      rcases lr with ⟨l, u⟩
      simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hp
      obtain ⟨k, hk, rfl, rfl⟩ := hp
      have h0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
      rw [ite_eq_left h0, Int.toNat_natCast, hget]
      dsimp only
      omega
  · intro h
    split at h
    · cases hget : s[r.toNat]? with
      | none =>
        rw [hget] at h
        dsimp only at h
        omega
      | some row =>
        cases row with
        | none =>
          rw [hget] at h
          dsimp only at h
          omega
        | some lr =>
          rcases lr with ⟨l, u⟩
          rw [hget] at h
          dsimp only at h
          refine ⟨(some (l, u), r.toNat), ?_, ?_⟩
          · rw [mem_zipIdx_gen s 0]
            exact ⟨Nat.zero_le _, by simpa using hget⟩
          · simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
            refine ⟨(c - l).toNat, by omega, ?_, ?_⟩ <;> omega
    · omega

theorem mem_region (s : Shape) (p : Cell) :
    p ∈ region s ↔ (rowEnds s p.1).1 ≤ p.2 ∧ p.2 ≤ (rowEnds s p.1).2 := by
  rw [region, List.mem_toFinset, mem_shapeCells]

theorem memC_fst (s : Shape) (p : Cell) :
    (memC s p).1 = true ↔ p ∈ region s := by
  simp only [memC, rowEndsC_fst, decide_eq_true_eq, mem_region]

theorem labelC_fst (s : Shape) (p : Cell) : (labelC s p).1 = label s p := by
  simp only [labelC, rowEndsC_fst, label]

theorem keyLeC_fst (s : Shape) (p q : Cell) :
    (keyLeC s p q).1 = decide (LexLe (sweepKey s p) (sweepKey s q)) := by
  simp only [keyLeC, labelC_fst, sweepKey]
  exact decide_eq_decide.mpr Iff.rfl

/-! ### Functional equality of `cellsC` and `sortC` -/

theorem rowCellsC_fst (i : ℤ) :
    ∀ (k : ℕ) (c : ℤ) (tail : List Cell),
      (rowCellsC i c k tail).1 =
        ((List.range k).map fun (j : ℕ) => (i, c + (j : ℤ))) ++ tail
  | 0, _, tail => by simp [rowCellsC]
  | k + 1, c, tail => by
    simp only [rowCellsC, rowCellsC_fst i k (c + 1) tail, List.range_succ_eq_map,
      List.map_cons, List.map_map, List.cons_append, Nat.cast_zero, add_zero]
    congr 2
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    congr 1
    omega

theorem cellsFromC_fst :
    ∀ (s : Shape) (i : ℕ),
      (cellsFromC i s).1 =
        (s.zipIdx i).flatMap fun x =>
          match x with
          | (some (l, r), j) =>
            (List.range (r - l + 1).toNat).map fun (k : ℕ) => ((j : ℤ), l + (k : ℤ))
          | (none, _) => []
  | [], _ => rfl
  | none :: s, i => by
    simp only [cellsFromC, List.zipIdx_cons, List.flatMap_cons, List.nil_append,
      cellsFromC_fst s (i + 1)]
  | some (l, u) :: s, i => by
    simp only [cellsFromC, List.zipIdx_cons, List.flatMap_cons,
      rowCellsC_fst (i : ℤ) (u - l + 1).toNat l, cellsFromC_fst s (i + 1)]

theorem cellsC_fst (s : Shape) : (cellsC s).1 = shapeCells s :=
  cellsFromC_fst s 0

private theorem cellsFromC_nodup_and_ge :
    ∀ (s : Shape) (i : ℕ),
      (cellsFromC i s).1.Nodup ∧ ∀ p ∈ (cellsFromC i s).1, (i : ℤ) ≤ p.1
  | [], _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | none :: s, i => by
    obtain ⟨hnd, hge⟩ := cellsFromC_nodup_and_ge s (i + 1)
    exact ⟨hnd, fun p hp => by have := hge p hp; omega⟩
  | some (l, u) :: s, i => by
    obtain ⟨hnd, hge⟩ := cellsFromC_nodup_and_ge s (i + 1)
    simp only [cellsFromC, rowCellsC_fst]
    have hrow_nd : ((List.range (u - l + 1).toNat).map fun (k : ℕ) => ((i : ℤ), l + (k : ℤ))).Nodup := by
      refine List.Nodup.map ?_ List.nodup_range
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      omega
    refine ⟨List.nodup_append.mpr ⟨hrow_nd, hnd, ?_⟩, ?_⟩
    · intro p hp1 q hp2 hpq
      subst hpq
      simp only [List.mem_map, List.mem_range] at hp1
      obtain ⟨_, _, rfl⟩ := hp1
      have := hge _ hp2
      omega
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · simp only [List.mem_map, List.mem_range] at hp1
        obtain ⟨_, _, rfl⟩ := hp1
        omega
      · have := hge p hp2
        omega

theorem shapeCells_nodup (s : Shape) : (shapeCells s).Nodup := by
  rw [← cellsC_fst]
  exact (cellsFromC_nodup_and_ge s 0).1

theorem insertC_fst (s : Shape) (p : Cell) :
    ∀ (l : List Cell),
      (insertC s p l).1 =
        l.orderedInsert (fun a b => LexLe (sweepKey s a) (sweepKey s b)) p
  | [] => by simp [insertC, List.orderedInsert_nil]
  | q :: l => by
    simp only [insertC, keyLeC_fst, List.orderedInsert_cons, insertC_fst s p l]
    by_cases h : LexLe (sweepKey s p) (sweepKey s q) <;> simp [h]

theorem sortC_fst (s : Shape) :
    ∀ (l : List Cell),
      (sortC s l).1 = l.insertionSort (fun a b => LexLe (sweepKey s a) (sweepKey s b))
  | [] => by simp [sortC, List.insertionSort_nil]
  | p :: l => by
    simp only [sortC, sortC_fst s l, insertC_fst, List.insertionSort_cons]

theorem sortC_cellsC_fst (s : Shape) : (sortC s (cellsC s).1).1 = sweepOrder s := by
  rw [sortC_fst, cellsC_fst, sweepOrder]

theorem sweepOrder_perm (s : Shape) : (sweepOrder s).Perm (shapeCells s) :=
  List.perm_insertionSort _ _

theorem sweepOrder_nodup (s : Shape) : (sweepOrder s).Nodup :=
  (sweepOrder_perm s).nodup_iff.mpr (shapeCells_nodup s)

theorem mem_sweepOrder (s : Shape) (p : Cell) : p ∈ sweepOrder s ↔ p ∈ region s := by
  rw [(sweepOrder_perm s).mem_iff, region, List.mem_toFinset]

theorem length_sweepOrder (s : Shape) : (sweepOrder s).length = (region s).card := by
  rw [(sweepOrder_perm s).length_eq, region, List.toFinset_card_of_nodup (shapeCells_nodup s)]

/-! ### Functional equality of `deletedC` and `allowedC` -/

theorem collarRowC_fst (s : Shape) (x r : ℤ) :
    (collarRowC s x r).1 = true ↔ CollarRow (region s) x r := by
  simp only [collarRowC, rowEndsC_fst, decide_eq_true_eq, CollarRow, mem_region]
  constructor
  · rintro ⟨h1, h2⟩ c hc1 hc2
    exact ⟨by omega, by omega⟩
  · intro h
    exact ⟨(h (x - 4) (by omega) (by omega)).1, (h (x + 3) (by omega) (by omega)).2⟩

theorem collarRowsC_fst (s : Shape) (x : ℤ) :
    ∀ (k : ℕ) (r : ℤ),
      (collarRowsC s x r k).1 = true ↔ ∀ j : ℕ, j < k → CollarRow (region s) x (r + j)
  | 0, _ => by simp [collarRowsC]
  | k + 1, r => by
    simp only [collarRowsC]
    by_cases h0 : (collarRowC s x r).1 = true
    · rw [ite_eq_left h0, collarRowsC_fst s x k (r + 1)]
      have hr : CollarRow (region s) x r := (collarRowC_fst s x r).mp h0
      constructor
      · intro hk j hj
        cases j with
        | zero => simpa using hr
        | succ j' =>
          have := hk j' (by omega)
          have heq : r + ((j' + 1 : ℕ) : ℤ) = r + 1 + (j' : ℤ) := by omega
          rwa [heq]
      · intro h j hj
        have := h (j + 1) (by omega)
        have heq : r + 1 + (j : ℤ) = r + ((j + 1 : ℕ) : ℤ) := by omega
        rwa [heq]
    · rw [ite_eq_right h0]
      simp only [Bool.false_eq_true, false_iff, not_forall]
      refine ⟨0, by omega, ?_⟩
      simpa using mt (collarRowC_fst s x r).mpr h0

theorem deletedC_fst (s : Shape) (x r : ℤ) :
    (deletedC s x r).1 = true ↔ Deleted (region s) 0 x r := by
  simp only [deletedC, Deleted, sub_zero]
  by_cases hm : x % 8 = 0
  · rw [ite_eq_left hm, collarRowsC_fst]
    constructor
    · intro h
      refine ⟨hm, fun t ht1 ht2 => ?_⟩
      have hj := h (t - (r - 13)).toNat (by omega)
      have heq : r - 13 + ((t - (r - 13)).toNat : ℤ) = t := by omega
      rwa [heq] at hj
    · rintro ⟨_, h⟩ j hj
      exact h (r - 13 + j) (by omega) (by omega)
  · rw [ite_eq_right hm]
    simp [hm]

theorem pairsOkC_fst (s : Shape) (a : Cell) :
    ∀ (l : List Cell),
      (pairsOkC s a l).1 = true ↔
        ∀ b ∈ l, a.1 = b.1 ∧ a.2 + 1 = b.2 → ¬ Deleted (region s) 0 b.2 a.1
  | [] => by simp [pairsOkC]
  | b :: l => by
    simp only [pairsOkC, List.mem_cons]
    by_cases h : a.1 = b.1 ∧ a.2 + 1 = b.2
    · rw [ite_eq_left h, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        deletedC_fst, pairsOkC_fst s a l]
      constructor
      · rintro ⟨hnd, hl⟩ c (rfl | hc) h'
        · exact hnd
        · exact hl c hc h'
      · intro hall
        exact ⟨hall b (Or.inl rfl) h, fun c hc => hall c (Or.inr hc)⟩
    · rw [ite_eq_right h, pairsOkC_fst s a l]
      constructor
      · intro hl c hc h'
        rcases hc with rfl | hc
        · exact absurd h' h
        · exact hl c hc h'
      · intro hall c hc
        exact hall c (Or.inr hc)

theorem edgesOkC_fst (s : Shape) (P : List Cell) :
    ∀ (l : List Cell),
      (edgesOkC s P l).1 = true ↔
        ∀ a ∈ l, ∀ b ∈ P, a.1 = b.1 ∧ a.2 + 1 = b.2 → ¬ Deleted (region s) 0 b.2 a.1
  | [] => by simp [edgesOkC]
  | a :: l => by
    simp only [edgesOkC, Bool.and_eq_true, pairsOkC_fst, edgesOkC_fst s P l, List.mem_cons]
    constructor
    · rintro ⟨ha, hl⟩ x (rfl | hx)
      · exact ha
      · exact hl x hx
    · intro h
      exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

theorem edgesOkC_self_fst (s : Shape) (P : List Cell) :
    (edgesOkC s P P).1 = true ↔
      ∀ r x : ℤ, (r, x - 1) ∈ P.toFinset → (r, x) ∈ P.toFinset → ¬ Deleted (region s) 0 x r := by
  rw [edgesOkC_fst]
  constructor
  · intro h r x h1 h2
    exact h (r, x - 1) (List.mem_toFinset.mp h1) (r, x) (List.mem_toFinset.mp h2) ⟨rfl, by omega⟩
  · intro h a ha b hb ⟨h1, h2⟩
    have ha' : (a.1, b.2 - 1) ∈ P.toFinset := by
      have : (a.1, b.2 - 1) = a := Prod.ext rfl (by omega)
      rw [this]
      exact List.mem_toFinset.mpr ha
    have hb' : (a.1, b.2) ∈ P.toFinset := by
      have : (a.1, b.2) = b := Prod.ext h1 rfl
      rw [this]
      exact List.mem_toFinset.mpr hb
    exact h a.1 b.2 ha' hb'

theorem allInC_fst (s : Shape) :
    ∀ (P : List Cell), (allInC s P).1 = true ↔ P.toFinset ⊆ region s
  | [] => by simp [allInC]
  | p :: l => by
    simp only [allInC, Bool.and_eq_true, memC_fst, allInC_fst s l, List.toFinset_cons,
      Finset.insert_subset_iff]

theorem mem_filterAllowedC (s : Shape) :
    ∀ (ls tail : List (List Cell)) (P : List Cell),
      P ∈ (filterAllowedC s ls tail).1 ↔
        (P ∈ ls ∧ P.toFinset ⊆ region s ∧
          ∀ r x : ℤ, (r, x - 1) ∈ P.toFinset → (r, x) ∈ P.toFinset →
            ¬ Deleted (region s) 0 x r) ∨ P ∈ tail
  | [], tail, P => by simp [filterAllowedC]
  | Q :: ls, tail, P => by
    simp only [filterAllowedC]
    by_cases hok : ((allInC s Q).1 && (edgesOkC s Q Q).1) = true
    · rw [ite_eq_left hok, List.mem_cons, mem_filterAllowedC s ls tail P]
      rw [Bool.and_eq_true, allInC_fst, edgesOkC_self_fst] at hok
      constructor
      · rintro (rfl | ⟨⟨h1, h2, h3⟩ | h4⟩)
        · exact Or.inl ⟨List.mem_cons_self, hok.1, hok.2⟩
        · exact Or.inl ⟨List.mem_cons_of_mem Q h1, h2, h3⟩
        · exact Or.inr h4
      · rintro (⟨h1, h2, h3⟩ | h4)
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨h1', h2, h3⟩)
        · exact Or.inr (Or.inr h4)
    · rw [ite_eq_right hok, mem_filterAllowedC s ls tail P]
      have hbad : ¬ (Q.toFinset ⊆ region s ∧
          ∀ r x : ℤ, (r, x - 1) ∈ Q.toFinset → (r, x) ∈ Q.toFinset →
            ¬ Deleted (region s) 0 x r) := by
        intro h
        apply hok
        rw [Bool.and_eq_true, allInC_fst, edgesOkC_self_fst]
        exact h
      constructor
      · rintro (⟨h1, h2, h3⟩ | h4)
        · exact Or.inl ⟨List.mem_cons_of_mem Q h1, h2, h3⟩
        · exact Or.inr h4
      · rintro (⟨h1, h2, h3⟩ | h4)
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact absurd ⟨h2, h3⟩ hbad
          · exact Or.inl ⟨h1', h2, h3⟩
        · exact Or.inr h4

theorem mem_allowedC (s : Shape) :
    ∀ (cells : List Cell) (P : List Cell),
      P ∈ (allowedC s cells).1 ↔
        ∃ p ∈ cells, P ∈ lsAt p.1 p.2 ∧ P.toFinset ⊆ region s ∧
          ∀ r x : ℤ, (r, x - 1) ∈ P.toFinset → (r, x) ∈ P.toFinset →
            ¬ Deleted (region s) 0 x r
  | [], P => by simp [allowedC]
  | q :: cells, P => by
    simp only [allowedC, mem_filterAllowedC, mem_allowedC s cells P, List.mem_cons]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨p, hp, h1, h2, h3⟩)
      · exact ⟨q, Or.inl rfl, h1, h2, h3⟩
      · exact ⟨p, Or.inr hp, h1, h2, h3⟩
    · rintro ⟨p, rfl | hp, h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨p, hp, h1, h2, h3⟩

/-! ### Classification of `CellLt`-sorted L-placements via `lsAt` -/

theorem cellLt_irrefl (p : Cell) : ¬ CellLt p p := by
  simp [CellLt]

theorem mem_lsAt_head {r c : ℤ} {P : List Cell} (h : P ∈ lsAt r c) : (r, c) ∈ P := by
  simp only [lsAt, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

private theorem cellLt_trans {p q s : Cell} (h1 : CellLt p q) (h2 : CellLt q s) : CellLt p s := by
  unfold CellLt at *; omega

private theorem cellLt_asymm {p q : Cell} (h1 : CellLt p q) : ¬ CellLt q p := by
  unfold CellLt at *; omega

private theorem sorted_triple_eq {x y z a b d : Cell}
    (hxy : CellLt x y) (hyz : CellLt y z)
    (hab : CellLt a b) (hbd : CellLt b d)
    (ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z) (hd : d = x ∨ d = y ∨ d = z) :
    a = x ∧ b = y ∧ d = z := by
  have hxz : CellLt x z := cellLt_trans hxy hyz
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
  all_goals first
    | exact ⟨rfl, rfl, rfl⟩
    | exact absurd hab (cellLt_irrefl _)
    | exact absurd hbd (cellLt_irrefl _)
    | exact absurd hab (cellLt_asymm hxy)
    | exact absurd hab (cellLt_asymm hyz)
    | exact absurd hab (cellLt_asymm hxz)
    | exact absurd hbd (cellLt_asymm hxy)
    | exact absurd hbd (cellLt_asymm hyz)
    | exact absurd hbd (cellLt_asymm hxz)

private theorem corners_cases {r c : ℤ} {p : Cell} (hp : p ∈ corners r c) :
    p = (r, c) ∨ p = (r, c + 1) ∨ p = (r + 1, c) ∨ p = (r + 1, c + 1) := by
  rcases mem_corners.mp hp with ⟨hr | hr, hc | hc⟩
  · exact Or.inl (Prod.ext hr hc)
  · exact Or.inr (Or.inl (Prod.ext hr hc))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext hr hc)))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext hr hc)))

theorem lsAt_iff_isL_pairwise (P : List Cell) :
    (∃ r c : ℤ, P ∈ lsAt r c) ↔ IsL P.toFinset ∧ P.Pairwise CellLt := by
  constructor
  · rintro ⟨r, c, hP⟩
    simp only [lsAt, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · refine ⟨⟨r, c, (r + 1, c + 1), mem_corners.mpr ⟨Or.inr rfl, Or.inr rfl⟩, ?_⟩, ?_⟩
      · ext x
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false, Finset.mem_erase, ne_eq, mem_corners, Prod.ext_iff]
        omega
      · simp [CellLt]
    · refine ⟨⟨r, c, (r + 1, c), mem_corners.mpr ⟨Or.inr rfl, Or.inl rfl⟩, ?_⟩, ?_⟩
      · ext x
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false, Finset.mem_erase, ne_eq, mem_corners, Prod.ext_iff]
        omega
      · simp [CellLt]
    · refine ⟨⟨r, c, (r, c + 1), mem_corners.mpr ⟨Or.inl rfl, Or.inr rfl⟩, ?_⟩, ?_⟩
      · ext x
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false, Finset.mem_erase, ne_eq, mem_corners, Prod.ext_iff]
        omega
      · simp [CellLt]
    · refine ⟨⟨r, c - 1, (r, c - 1), mem_corners.mpr ⟨Or.inl rfl, Or.inl rfl⟩, ?_⟩, ?_⟩
      · ext x
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false, Finset.mem_erase, ne_eq, mem_corners, Prod.ext_iff]
        omega
      · simp [CellLt]
  · rintro ⟨hL, hpw⟩
    have hnd : P.Nodup := hpw.imp fun h => fun e => cellLt_irrefl _ (e ▸ h)
    have hlen : P.length = 3 := by
      rw [← List.toFinset_card_of_nodup hnd, isL_card hL]
    match P with
    | [a, b, d] =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq] at hpw
      obtain ⟨⟨hab, _⟩, hbd, _⟩ := hpw
      obtain ⟨r, c, q, hqc, hPeq⟩ := hL
      have hmem : ∀ x : Cell, x = a ∨ x = b ∨ x = d ↔ x ≠ q ∧ x ∈ corners r c := by
        intro x
        have := congrArg (x ∈ ·) hPeq
        simpa [List.toFinset_cons, Finset.mem_erase] using this
      have ha' := (hmem a).mp (Or.inl rfl)
      have hb' := (hmem b).mp (Or.inr (Or.inl rfl))
      have hd' := (hmem d).mp (Or.inr (Or.inr rfl))
      have ha4 := corners_cases ha'.2
      have hb4 := corners_cases hb'.2
      have hd4 := corners_cases hd'.2
      rcases corners_cases hqc with rfl | rfl | rfl | rfl
      · refine ⟨r, c + 1, ?_⟩
        simp only [lsAt, List.mem_cons, List.not_mem_nil, or_false]
        right; right; right
        have h3 := sorted_triple_eq
          (x := (r, c + 1)) (y := (r + 1, c)) (z := (r + 1, c + 1))
          (Or.inl (by omega)) (Or.inr ⟨rfl, by omega⟩) hab hbd
          (ha4.resolve_left ha'.1) (hb4.resolve_left hb'.1) (hd4.resolve_left hd'.1)
        rcases h3 with ⟨rfl, rfl, rfl⟩
        simp
      · refine ⟨r, c, ?_⟩
        simp only [lsAt, List.mem_cons, List.not_mem_nil, or_false]
        right; right; left
        have drop : ∀ {p : Cell}, p ≠ (r, c + 1) →
            (p = (r, c) ∨ p = (r, c + 1) ∨ p = (r + 1, c) ∨ p = (r + 1, c + 1)) →
            p = (r, c) ∨ p = (r + 1, c) ∨ p = (r + 1, c + 1) := by
          rintro p hne (h | h | h | h)
          · exact Or.inl h
          · exact absurd h hne
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have h3 := sorted_triple_eq
          (x := (r, c)) (y := (r + 1, c)) (z := (r + 1, c + 1))
          (Or.inl (by omega)) (Or.inr ⟨rfl, by omega⟩) hab hbd
          (drop ha'.1 ha4) (drop hb'.1 hb4) (drop hd'.1 hd4)
        rcases h3 with ⟨rfl, rfl, rfl⟩
        rfl
      · refine ⟨r, c, ?_⟩
        simp only [lsAt, List.mem_cons, List.not_mem_nil, or_false]
        right; left
        have drop : ∀ {p : Cell}, p ≠ (r + 1, c) →
            (p = (r, c) ∨ p = (r, c + 1) ∨ p = (r + 1, c) ∨ p = (r + 1, c + 1)) →
            p = (r, c) ∨ p = (r, c + 1) ∨ p = (r + 1, c + 1) := by
          rintro p hne (h | h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd h hne
          · exact Or.inr (Or.inr h)
        have h3 := sorted_triple_eq
          (x := (r, c)) (y := (r, c + 1)) (z := (r + 1, c + 1))
          (Or.inr ⟨rfl, by omega⟩) (Or.inl (by omega)) hab hbd
          (drop ha'.1 ha4) (drop hb'.1 hb4) (drop hd'.1 hd4)
        rcases h3 with ⟨rfl, rfl, rfl⟩
        rfl
      · refine ⟨r, c, ?_⟩
        simp only [lsAt, List.mem_cons, List.not_mem_nil, or_false]
        left
        have drop : ∀ {p : Cell}, p ≠ (r + 1, c + 1) →
            (p = (r, c) ∨ p = (r, c + 1) ∨ p = (r + 1, c) ∨ p = (r + 1, c + 1)) →
            p = (r, c) ∨ p = (r, c + 1) ∨ p = (r + 1, c) := by
          rintro p hne (h | h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact absurd h hne
        have h3 := sorted_triple_eq
          (x := (r, c)) (y := (r, c + 1)) (z := (r + 1, c))
          (Or.inr ⟨rfl, by omega⟩) (Or.inl (by omega)) hab hbd
          (drop ha'.1 ha4) (drop hb'.1 hb4) (drop hd'.1 hd4)
        rcases h3 with ⟨rfl, rfl, rfl⟩
        rfl
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen

theorem mem_allowedList_proof (s : Shape) (P : List Cell) :
    P ∈ allowedList s ↔ Allowed (region s) 0 P.toFinset ∧ P.Pairwise CellLt := by
  rw [allowedList, mem_allowedC]
  constructor
  · rintro ⟨p, _, hls, hsub, hedg⟩
    obtain ⟨hL, hpw⟩ := (lsAt_iff_isL_pairwise P).mp ⟨p.1, p.2, hls⟩
    exact ⟨⟨hL, hsub, hedg⟩, hpw⟩
  · rintro ⟨⟨hL, hsub, hedg⟩, hpw⟩
    obtain ⟨r, c, hls⟩ := (lsAt_iff_isL_pairwise P).mpr ⟨hL, hpw⟩
    have hrc : (r, c) ∈ shapeCells s := by
      have hmem : (r, c) ∈ P.toFinset := List.mem_toFinset.mpr (mem_lsAt_head hls)
      exact List.mem_toFinset.mp (hsub hmem)
    exact ⟨(r, c), hrc, hls, hsub, hedg⟩

end LTrominoOrthoconvexDecide
