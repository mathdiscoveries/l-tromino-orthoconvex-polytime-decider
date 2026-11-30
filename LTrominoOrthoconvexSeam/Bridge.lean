/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexSeam.Defs
public import LTrominoOrthoconvexSeam.Compute

/-!
# From the definitions to profile numbers

`code` numbers the profiles `0, …, 255` (bit `i` for site `i`) and `decode`
inverts it. `reach_iff` shows that a reach table passing `okReach` holds
exactly the pairs (current-row cells, next-row cells) of the pairwise
disjoint sets of allowed placements; `T_iff` and `S_iff` then read `T` and
`S` from the tables, and `along_iff` carries this along words.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexSeam

/-! ### Numbering the profiles -/

/-- The number of a profile: bit `i` is set when site `i` is in it. -/
def code (s : Profile) : Nat := bitsBelow (fun k => decide (∃ i ∈ s, i.val = k)) 8

/-- The profile of a number: the sites whose bits are set. -/
def decode (n : Nat) : Profile := Finset.univ.filter fun i : Fin 8 => n.testBit i

theorem testBit_code (s : Profile) (k : Nat) :
    (code s).testBit k = decide (∃ i ∈ s, i.val = k) := by
  rw [code, testBit_bitsBelow]
  by_cases hk : k < 8
  · rw [decide_eq_true hk, Bool.true_and]
  · have : ¬ ∃ i ∈ s, i.val = k := by
      rintro ⟨i, -, rfl⟩
      exact hk i.isLt
    rw [decide_eq_false hk, decide_eq_false this, Bool.false_and]

theorem code_lt (s : Profile) : code s < 256 := bitsBelow_lt _ 8

theorem mem_decode (n : Nat) (i : Fin 8) : i ∈ decode n ↔ n.testBit i = true := by
  simp [decode]

theorem decode_code (s : Profile) : decode (code s) = s := by
  ext i
  rw [mem_decode, testBit_code]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, e⟩
    rwa [← Fin.ext e]
  · intro h
    exact ⟨i, h, rfl⟩

theorem code_decode (n : Nat) (hn : n < 256) : code (decode n) = n := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_code]
  by_cases hk : k < 8
  · have e : (∃ i ∈ decode n, i.val = k) ↔ n.testBit k = true := by
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (mem_decode n i).1 hi
      · intro h
        exact ⟨⟨k, hk⟩, (mem_decode n _).2 h, rfl⟩
    by_cases h : n.testBit k = true
    · rw [decide_eq_true (e.2 h), h]
    · have : ¬ ∃ i ∈ decode n, i.val = k := fun h' => h (e.1 h')
      rw [decide_eq_false this]
      cases hb : n.testBit k
      · rfl
      · exact absurd hb h
  · have h1 : ¬ ∃ i ∈ decode n, i.val = k := by
      rintro ⟨i, -, rfl⟩
      exact hk i.isLt
    have h2 : n.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn
        (Nat.pow_le_pow_right (by omega) (by omega) : 2 ^ 8 ≤ 2 ^ k))
    rw [decide_eq_false h1, h2]

theorem code_inj {s t : Profile} (h : code s = code t) : s = t := by
  rw [← decode_code s, h, decode_code]

theorem code_empty : code ∅ = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp [testBit_code]

theorem testBit_code_fin (s : Profile) (i : Fin 8) : (code s).testBit i = decide (i ∈ s) := by
  rw [testBit_code]
  apply decide_eq_decide.2
  constructor
  · rintro ⟨j, hj, e⟩
    rwa [← Fin.ext e]
  · intro h
    exact ⟨i, h, rfl⟩

theorem testBit_code_lt (s : Profile) (k : Nat) (hk : k < 8) :
    (code s).testBit k = decide ((⟨k, hk⟩ : Fin 8) ∈ s) :=
  testBit_code_fin s ⟨k, hk⟩

theorem testBit_code_ge (s : Profile) (k : Nat) (hk : 8 ≤ k) : (code s).testBit k = false := by
  rw [testBit_code]
  simp only [decide_eq_false_iff_not, not_exists, not_and]
  intro i _ e
  have := i.isLt
  omega

theorem code_union (s t : Profile) : code (s ∪ t) = code s ||| code t := by
  have hlt : code s ||| code t < 256 := Nat.or_lt_two_pow (n := 8) (code_lt s) (code_lt t)
  rw [← code_decode _ hlt]
  congr 1
  ext i
  rw [mem_decode, Nat.testBit_or, testBit_code_fin, testBit_code_fin, Finset.mem_union]
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

theorem code_sdiff {s t : Profile} (h : s ⊆ t) : code (t \ s) = code t ^^^ code s := by
  have hlt : code t ^^^ code s < 256 := Nat.xor_lt_two_pow (n := 8) (code_lt t) (code_lt s)
  rw [← code_decode _ hlt]
  congr 1
  ext i
  rw [mem_decode, Nat.testBit_xor, testBit_code_fin, testBit_code_fin, Finset.mem_sdiff]
  by_cases hs : i ∈ s
  · simp [hs, h hs]
  · by_cases ht : i ∈ t <;> simp [hs, ht]

theorem code_and_eq_zero {s t : Profile} : code s &&& code t = 0 ↔ Disjoint s t := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i hs ht
    have := congrArg (fun x => Nat.testBit x i) h
    simp [testBit_code_fin, hs, ht] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 8
    · rw [testBit_code_lt s k hk, testBit_code_lt t k hk]
      by_cases hs : (⟨k, hk⟩ : Fin 8) ∈ s
      · simp [hs, h hs]
      · simp [hs]
    · rw [testBit_code_ge s k (by omega)]
      rfl

theorem code_and_eq_self {s t : Profile} : code s &&& code t = code s ↔ s ⊆ t := by
  constructor
  · intro h i hs
    have := congrArg (fun x => Nat.testBit x i) h
    simpa [testBit_code_fin, hs] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 8
    · rw [testBit_code_lt s k hk, testBit_code_lt t k hk]
      by_cases hs : (⟨k, hk⟩ : Fin 8) ∈ s
      · simp [hs, h hs]
      · simp [hs]
    · rw [testBit_code_ge s k (by omega)]
      rfl

/-! ### Placements as masks -/

/-- Cells and rows of a placement agree. -/
theorem mem_cells (p : Placement) (x : Fin 2 × Fin 8) : x ∈ p.cells ↔ x.2 ∈ p.row x.1 := by
  simp [Placement.row]

theorem disjoint_cells (p q : Placement) :
    Disjoint p.cells q.cells ↔ Disjoint (p.row 0) (q.row 0) ∧ Disjoint (p.row 1) (q.row 1) := by
  simp only [Finset.disjoint_left, mem_cells]
  constructor
  · intro h
    exact ⟨fun c hp hq => @h (0, c) hp hq, fun c hp hq => @h (1, c) hp hq⟩
  · rintro ⟨h0, h1⟩ ⟨r, c⟩ hp hq
    have key : ∀ r' : Fin 2, ∀ c' : Fin 8, c' ∈ p.row r' → c' ∉ q.row r' :=
      Fin.forall_fin_two.2 ⟨fun _ hp' hq' => h0 hp' hq', fun _ hp' hq' => h1 hp' hq'⟩
    exact key r c hp hq

/-- The rows of every placement, as masks. -/
theorem code_row_all : ∀ (col : Fin 7) (g : Fin 2 × Fin 2) (r : Fin 2),
    code (Placement.row ⟨col, g⟩ r) = pmask col g.1 g.2 r := by
  decide +kernel

theorem code_row0 (p : Placement) : code (p.row 0) = pmask p.col p.gap.1 p.gap.2 0 :=
  code_row_all p.col p.gap 0

theorem code_row1 (p : Placement) : code (p.row 1) = pmask p.col p.gap.1 p.gap.2 1 :=
  code_row_all p.col p.gap 1

theorem pmask_pos : ∀ (col : Fin 7) (g : Fin 2 × Fin 2), 0 < pmask col g.1 g.2 0 := by
  decide +kernel

/-! ### Reach tables -/

/-- Some pairwise disjoint set of placements satisfying `good` has
current-row cells `A` and next-row cells `B`. -/
def Reach (good : Placement → Prop) (A B : Profile) : Prop :=
  ∃ P : Finset Placement, (P : Set Placement).PairwiseDisjoint Placement.cells ∧
    (∀ p ∈ P, good p) ∧ (P.biUnion fun p => p.row 0) = A ∧ (P.biUnion fun p => p.row 1) = B

section Table

variable (R DM : Tree) (sealed : Bool) (hR : okReach R DM sealed = true)
  (good : Placement → Prop) (hgood : ∀ p : Placement, good p ↔ goodCol sealed p.col = true)

include hR hgood in
theorem reach_complete (P : Finset Placement)
    (hP : (P : Set Placement).PairwiseDisjoint Placement.cells) (hg : ∀ p ∈ P, good p) :
    (R.get (code (P.biUnion fun p => p.row 0))).testBit
      (code (P.biUnion fun p => p.row 1)) = true := by
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, Finset.biUnion_empty, code_empty]
    exact reach_base R DM sealed hR
  | @insert q P hq ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hP
    obtain ⟨hP', hqP⟩ := hP
    have hg' : ∀ p ∈ P, good p := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    have hgq : goodCol sealed q.col = true := (hgood q).1 (hg q (Finset.mem_insert_self q P))
    have hdis : ∀ r ∈ P, Disjoint (q.row 0) (r.row 0) ∧ Disjoint (q.row 1) (r.row 1) := by
      intro r hr
      have hne : q ≠ r := fun e => hq (e ▸ hr)
      exact (disjoint_cells q r).1 (hqP r hr hne)
    have hd0 : Disjoint (q.row 0) (P.biUnion fun p => p.row 0) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun r hr => (hdis r hr).1
    have hd1 : Disjoint (q.row 1) (P.biUnion fun p => p.row 1) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun r hr => (hdis r hr).2
    have h0 := code_and_eq_zero.2 hd0.symm
    have h1 := code_and_eq_zero.2 hd1.symm
    rw [code_row0] at h0
    rw [code_row1] at h1
    have := reach_close R DM sealed hR _ q.col q.gap.1 q.gap.2 (code_lt _)
      q.col.isLt q.gap.1.isLt q.gap.2.isLt hgq h0 _ (ih hP' hg') h1
    rw [Finset.biUnion_insert, Finset.biUnion_insert, code_union, code_union, code_row0,
      code_row1, Nat.or_comm (pmask _ _ _ 0), Nat.or_comm (pmask _ _ _ 1),
      or_eq_add_of_and_eq_zero _ _ h1]
    exact this

include hR hgood in
theorem reach_sound : ∀ a, a < 256 → ∀ b, (R.get a).testBit b = true →
    ∃ P : Finset Placement, (P : Set Placement).PairwiseDisjoint Placement.cells ∧
      (∀ p ∈ P, good p) ∧ code (P.biUnion fun p => p.row 0) = a ∧
        code (P.biUnion fun p => p.row 1) = b := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro ha b hb
    rcases reach_gen R DM sealed hR a ha b hb with ⟨rfl, rfl⟩ |
      ⟨col, gr, go, hc, hr, ho, hg, hsub, hlt, hle, hrow, hdisj⟩
    · refine ⟨∅, ?_, ?_, ?_, ?_⟩
      · rw [Finset.coe_empty]
        exact Set.pairwiseDisjoint_empty
      · intro p hp
        exact absurd hp (Finset.notMem_empty p)
      · rw [Finset.biUnion_empty, code_empty]
      · rw [Finset.biUnion_empty, code_empty]
    · obtain ⟨P, hP, hgP, hcur, hnxt⟩ := ih _ hlt (by omega) _ hrow
      let q : Placement := ⟨⟨col, hc⟩, (⟨gr, hr⟩, ⟨go, ho⟩)⟩
      have hq0 : code (q.row 0) = pmask col gr go 0 := code_row0 q
      have hq1 : code (q.row 1) = pmask col gr go 1 := code_row1 q
      have hd0 : Disjoint (q.row 0) (P.biUnion fun p => p.row 0) := by
        rw [← code_and_eq_zero, hq0, hcur]
        exact and_xor_of_and_eq hsub
      have hd1 : Disjoint (q.row 1) (P.biUnion fun p => p.row 1) := by
        rw [← code_and_eq_zero, hq1, hnxt, Nat.and_comm]
        exact hdisj
      have hqP : q ∉ P := by
        intro hm
        have hsub' : q.row 0 ⊆ P.biUnion fun p => p.row 0 :=
          Finset.subset_biUnion_of_mem (fun p => p.row 0) hm
        have hempty : q.row 0 = ∅ :=
          Finset.disjoint_self_iff_empty _ |>.1 (Finset.disjoint_of_subset_right hsub' hd0)
        have hpos : 0 < pmask col gr go 0 := pmask_pos ⟨col, hc⟩ (⟨gr, hr⟩, ⟨go, ho⟩)
        rw [← hq0, hempty, code_empty] at hpos
        exact Nat.lt_irrefl 0 hpos
      refine ⟨insert q P, ?_, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hP, fun r hr _ => (disjoint_cells q r).2 ⟨?_, ?_⟩⟩
        · exact Finset.disjoint_of_subset_right
            (Finset.subset_biUnion_of_mem (fun p => p.row 0) hr) hd0
        · exact Finset.disjoint_of_subset_right
            (Finset.subset_biUnion_of_mem (fun p => p.row 1) hr) hd1
      · intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact (hgood _).2 hg
        · exact hgP p hp
      · rw [Finset.biUnion_insert, code_union, hq0, hcur]
        exact or_xor_of_and_eq hsub
      · rw [Finset.biUnion_insert, code_union, hq1, hnxt, Nat.or_comm,
          or_eq_add_of_and_eq_zero _ _ hdisj]
        omega

include hR hgood in
theorem reach_iff (A B : Profile) :
    Reach good A B ↔ (R.get (code A)).testBit (code B) = true := by
  constructor
  · rintro ⟨P, hP, hg, rfl, rfl⟩
    exact reach_complete R DM sealed hR good hgood P hP hg
  · intro h
    obtain ⟨P, hP, hg, hcur, hnxt⟩ :=
      reach_sound R DM sealed hR good hgood _ (code_lt A) _ h
    exact ⟨P, hP, hg, code_inj hcur, code_inj hnxt⟩

end Table

/-! ### The relations on profile numbers -/

/-- The letter of a row shape. -/
def letter : Shape → Nat
  | .full => 0
  | .noFirst => 1
  | .noLast => 2
  | .noEnds => 3

theorem letter_lt (m : Shape) : letter m < 4 := by
  cases m <;> decide

theorem code_sites (m : Shape) : code m.sites = shapeMask (letter m) := by
  cases m <;> decide +kernel

theorem fills_iff (good : Placement → Prop) (m : Shape) (u v : Profile) :
    (∃ P : Finset Placement, Fills P m u v ∧ ∀ p ∈ P, good p) ↔
      u ⊆ m.sites ∧ Reach good (m.sites \ u) v := by
  constructor
  · rintro ⟨P, ⟨hu, hP, h0, h1⟩, hg⟩
    exact ⟨hu, P, hP, hg, h0, h1⟩
  · rintro ⟨hu, P, hP, hg, h0, h1⟩
    exact ⟨P, ⟨hu, hP, h0, h1⟩, hg⟩

theorem goodT (p : Placement) : True ↔ goodCol false p.col = true := by
  simp [goodCol]

theorem goodS_all : ∀ c : Fin 7, c ≠ 3 ↔ goodCol true c = true := by
  decide +kernel

theorem goodS (p : Placement) : p.col ≠ 3 ↔ goodCol true p.col = true := goodS_all p.col

theorem rel_iff (R DM : Tree) (sealed : Bool) (hR : okReach R DM sealed = true)
    (good : Placement → Prop) (hgood : ∀ p : Placement, good p ↔ goodCol sealed p.col = true)
    (m : Shape) (u v : Profile) :
    (∃ P : Finset Placement, Fills P m u v ∧ ∀ p ∈ P, good p) ↔
      TnOf R (letter m) (code u) (code v) := by
  rw [fills_iff, TnOf, rowR, ← code_sites]
  split
  · rename_i hc
    have hu : u ⊆ m.sites := code_and_eq_self.1 hc
    rw [← code_sdiff hu, ← reach_iff R DM sealed hR good hgood]
    exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
  · rename_i hc
    have hu : ¬ u ⊆ m.sites := fun h => hc (code_and_eq_self.2 h)
    simp [hu]

/-- `T` read from a checked reach table of all placements. -/
theorem T_iff (R DM : Tree) (hR : okReach R DM false = true) (m : Shape) (u v : Profile) :
    T m u v ↔ TnOf R (letter m) (code u) (code v) := by
  rw [← rel_iff R DM false hR (fun _ => True) goodT m u v]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, hP, fun _ _ => trivial⟩
  · rintro ⟨P, hP, -⟩
    exact ⟨P, hP⟩

/-- `S` read from a checked reach table of the placements off column 3. -/
theorem S_iff (R DM : Tree) (hR : okReach R DM true = true) (m : Shape) (u v : Profile) :
    S m u v ↔ TnOf R (letter m) (code u) (code v) :=
  rel_iff R DM true hR (fun p => p.col ≠ 3) goodS m u v

/-- `along` on profiles and `AlongN` on their numbers agree when the
relations do letter by letter. -/
theorem along_iff (Q : Shape → Profile → Profile → Prop) (Qn : Nat → Nat → Nat → Prop)
    (h : ∀ m u v, Q m u v ↔ Qn (letter m) (code u) (code v)) :
    ∀ (w : List Shape) (u v : Profile),
      along Q w u v ↔ AlongN Qn (w.map letter) (code u) (code v)
  | [], u, v => by
    constructor
    · intro e
      exact congrArg code e
    · intro e
      exact code_inj e
  | m :: w, u, v => by
    constructor
    · rintro ⟨z, hz, hw⟩
      exact ⟨code z, code_lt z, (h m u z).1 hz, (along_iff Q Qn h w z v).1 hw⟩
    · rintro ⟨z, hz, hq, hw⟩
      refine ⟨decode z, (h m u _).2 ?_, (along_iff Q Qn h w _ v).2 ?_⟩
      · rwa [code_decode z hz]
      · rwa [code_decode z hz]

end LTrominoOrthoconvexSeam
