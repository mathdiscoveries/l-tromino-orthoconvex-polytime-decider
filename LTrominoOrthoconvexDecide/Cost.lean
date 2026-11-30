/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexDecide.Width
public import LTrominoOrthoconvexDecide.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Piece (4): running-time bounds in the word-RAM cost model

Proves `steps_le` and `steps_poly`: for every orthogonally convex input `s`,
`(decideCost s).2 ≤ 2 ^ 3948 * (s.length + (region s).card + 1) ^ 3`.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexDecide

/-! ### Elementary tick bounds for preprocessing routines -/

theorem nthC_snd_le {α : Type} : ∀ (l : List α) (k : ℕ), (nthC l k).2 ≤ l.length + 1
  | [], _ => by simp [nthC]
  | _ :: _, 0 => by simp [nthC]
  | _ :: l, k + 1 => by
    have ih := nthC_snd_le l k
    simp only [nthC, List.length_cons]
    omega

theorem rowEndsC_snd_le (s : Shape) (r : ℤ) : (rowEndsC s r).2 ≤ s.length + 2 := by
  unfold rowEndsC
  split
  · dsimp only
    have := nthC_snd_le s r.toNat
    omega
  · dsimp only; omega

theorem memC_snd_le (s : Shape) (p : Cell) : (memC s p).2 ≤ s.length + 3 := by
  have := rowEndsC_snd_le s p.1
  simp only [memC]
  omega

theorem labelC_snd_le (s : Shape) (p : Cell) : (labelC s p).2 ≤ s.length + 3 := by
  have := rowEndsC_snd_le s p.1
  simp only [labelC]
  omega

theorem keyLeC_snd_le (s : Shape) (p q : Cell) : (keyLeC s p q).2 ≤ 2 * s.length + 7 := by
  have h1 := labelC_snd_le s p
  have h2 := labelC_snd_le s q
  simp only [keyLeC]
  omega

theorem insertC_snd_le (s : Shape) (p : Cell) :
    ∀ (l : List Cell), (insertC s p l).2 ≤ (2 * s.length + 8) * (l.length + 1)
  | [] => by simp only [insertC, List.length_nil]; omega
  | q :: l => by
    have hk := keyLeC_snd_le s p q
    have ih := insertC_snd_le s p l
    simp only [insertC, List.length_cons]
    split <;> (dsimp only; nlinarith)

theorem sortC_length (s : Shape) (l : List Cell) : (sortC s l).1.length = l.length := by
  rw [sortC_fst]
  exact (List.perm_insertionSort _ l).length_eq

theorem sortC_snd_le (s : Shape) :
    ∀ (l : List Cell), (sortC s l).2 ≤ (2 * s.length + 9) * (l.length + 1) ^ 2
  | [] => by simp only [sortC, List.length_nil]; omega
  | p :: l => by
    have ih := sortC_snd_le s l
    have hi := insertC_snd_le s p (sortC s l).1
    rw [sortC_length] at hi
    simp only [sortC, List.length_cons]
    nlinarith

theorem rowCellsC_snd_len (i : ℤ) :
    ∀ (k : ℕ) (c : ℤ) (tail : List Cell),
      (rowCellsC i c k tail).2 = k + 1 ∧ (rowCellsC i c k tail).1.length = k + tail.length
  | 0, _, tail => by simp [rowCellsC]
  | k + 1, c, tail => by
    obtain ⟨h2, hl⟩ := rowCellsC_snd_len i k (c + 1) tail
    simp only [rowCellsC, List.length_cons]
    omega

theorem cellsFromC_snd_le :
    ∀ (s : Shape) (i : ℕ), (cellsFromC i s).2 ≤ 2 * s.length + (cellsFromC i s).1.length + 1
  | [], _ => by simp [cellsFromC]
  | none :: s, i => by
    have ih := cellsFromC_snd_le s (i + 1)
    simp only [cellsFromC, List.length_cons]
    omega
  | some (l, u) :: s, i => by
    have ih := cellsFromC_snd_le s (i + 1)
    obtain ⟨h2, hl⟩ := rowCellsC_snd_len (i : ℤ) (u - l + 1).toNat l (cellsFromC (i + 1) s).1
    simp only [cellsFromC, List.length_cons]
    omega

theorem cellsC_snd_le (s : Shape) : (cellsC s).2 ≤ 2 * s.length + (region s).card + 1 := by
  have h := cellsFromC_snd_le s 0
  have hlen : (cellsFromC 0 s).1.length = (region s).card := by
    change (cellsC s).1.length = (region s).card
    rw [cellsC_fst, region, List.toFinset_card_of_nodup (shapeCells_nodup s)]
  simpa [cellsC, hlen] using h

theorem collarRowC_snd_le (s : Shape) (x r : ℤ) : (collarRowC s x r).2 ≤ s.length + 3 := by
  have := rowEndsC_snd_le s r
  simp only [collarRowC]
  omega

theorem collarRowsC_snd_le (s : Shape) (x : ℤ) :
    ∀ (k : ℕ) (r : ℤ), (collarRowsC s x r k).2 ≤ (s.length + 4) * k + 1
  | 0, _ => by simp [collarRowsC]
  | k + 1, r => by
    have h1 := collarRowC_snd_le s x r
    have h2 := collarRowsC_snd_le s x k (r + 1)
    simp only [collarRowsC]
    split <;> (dsimp only; nlinarith)

theorem deletedC_snd_le (s : Shape) (x r : ℤ) : (deletedC s x r).2 ≤ 26 * s.length + 106 := by
  unfold deletedC
  split
  · dsimp only
    have := collarRowsC_snd_le s x 26 (r - 13)
    omega
  · dsimp only; omega

theorem pairsOkC_snd_le (s : Shape) (a : Cell) :
    ∀ (l : List Cell), (pairsOkC s a l).2 ≤ (26 * s.length + 107) * l.length + 1
  | [] => by simp [pairsOkC]
  | b :: l => by
    have ih := pairsOkC_snd_le s a l
    have hd := deletedC_snd_le s b.2 a.1
    simp only [pairsOkC, List.length_cons]
    split <;> (dsimp only; nlinarith)

theorem edgesOkC_snd_le (s : Shape) (P : List Cell) :
    ∀ (l : List Cell),
      (edgesOkC s P l).2 ≤ ((26 * s.length + 107) * P.length + 2) * l.length + 1
  | [] => by simp [edgesOkC]
  | a :: l => by
    have hp := pairsOkC_snd_le s a P
    have ih := edgesOkC_snd_le s P l
    simp only [edgesOkC, List.length_cons]
    nlinarith

theorem allInC_snd_le (s : Shape) :
    ∀ (P : List Cell), (allInC s P).2 ≤ (s.length + 4) * P.length + 1
  | [] => by simp [allInC]
  | p :: P => by
    have hm := memC_snd_le s p
    have ih := allInC_snd_le s P
    simp only [allInC, List.length_cons]
    nlinarith

theorem filterAllowedC_bounds (s : Shape) :
    ∀ (ls tail : List (List Cell)), (∀ P ∈ ls, P.length = 3) →
      (filterAllowedC s ls tail).2 ≤ (237 * s.length + 984) * ls.length + 1 ∧
      (filterAllowedC s ls tail).1.length ≤ ls.length + tail.length
  | [], tail, _ => by simp [filterAllowedC]
  | P :: ls, tail, h3 => by
    have hP3 : P.length = 3 := h3 P List.mem_cons_self
    obtain ⟨ih2, ihl⟩ := filterAllowedC_bounds s ls tail fun Q hQ => h3 Q (List.mem_cons_of_mem P hQ)
    have ha := allInC_snd_le s P
    have hb := edgesOkC_snd_le s P P
    rw [hP3] at ha hb
    simp only [filterAllowedC, List.length_cons]
    refine ⟨by nlinarith, ?_⟩
    split
    · simp only [List.length_cons]; omega
    · omega

theorem allowedC_bounds (s : Shape) :
    ∀ (cells : List Cell),
      (allowedC s cells).2 ≤ (948 * s.length + 3938) * cells.length + 1 ∧
      (allowedC s cells).1.length ≤ 4 * cells.length
  | [] => by simp [allowedC]
  | p :: cells => by
    obtain ⟨ih2, ihl⟩ := allowedC_bounds s cells
    have hls3 : ∀ P ∈ lsAt p.1 p.2, P.length = 3 := by
      intro P hP
      simp only [lsAt, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨hf2, hfl⟩ := filterAllowedC_bounds s (lsAt p.1 p.2) (allowedC s cells).1 hls3
    have hlen4 : (lsAt p.1 p.2).length = 4 := rfl
    rw [hlen4] at hf2 hfl
    simp only [allowedC, List.length_cons]
    refine ⟨by nlinarith, by omega⟩

theorem allowedList_length_le (s : Shape) : (allowedList s).length ≤ 4 * (region s).card := by
  have h := (allowedC_bounds s (shapeCells s)).2
  have hlen : (shapeCells s).length = (region s).card := by
    rw [region, List.toFinset_card_of_nodup (shapeCells_nodup s)]
  simpa [allowedList, hlen] using h

theorem allowedList_elem_length (s : Shape) {P : List Cell} (hP : P ∈ allowedList s) :
    P.length = 3 := by
  obtain ⟨⟨hL, _, _⟩, hpw⟩ := (mem_allowedList_proof s P).mp hP
  have hnd : P.Nodup := hpw.imp fun hlt => fun e => cellLt_irrefl _ (e ▸ hlt)
  rw [← List.toFinset_card_of_nodup hnd, isL_card hL]

/-! ### Tick bounds for `prepC` and sweep primitives -/

theorem indexC_snd_le (p : Cell) : ∀ (L : List Cell), (indexC p L).2 ≤ L.length + 1
  | [] => by simp [indexC]
  | q :: L => by
    have ih := indexC_snd_le p L
    simp only [indexC, List.length_cons]
    split <;> (dsimp only; omega)

theorem insertNatC_bounds (k : ℕ) :
    ∀ (A : List ℕ), (insertNatC k A).2 ≤ A.length + 1 ∧
      ∀ B, (insertNatC k A).1 = some B → B.length = A.length + 1
  | [] => by
    simp only [insertNatC, List.length_nil, Option.some.injEq]
    exact ⟨le_refl _, fun B h => by subst h; rfl⟩
  | a :: A => by
    obtain ⟨ih2, ihl⟩ := insertNatC_bounds k A
    simp only [insertNatC, List.length_cons]
    split_ifs with h1 h2
    · exact ⟨by dsimp only; omega, fun B h => by simp only [Option.some.injEq] at h; subst h; simp⟩
    · exact ⟨by dsimp only; omega, fun B h => by simp at h⟩
    · refine ⟨by dsimp only; omega, fun B h => ?_⟩
      cases hr : (insertNatC k A).1 with
      | none => simp [hr] at h
      | some B' =>
        simp only [hr, Option.some.injEq] at h
        subst h
        simp only [List.length_cons, ihl B' hr]

theorem positionsC_bounds (L : List Cell) :
    ∀ (P : List Cell),
      (positionsC L P).2 ≤ (L.length + P.length + 3) * P.length + 1 ∧
      ∀ ks, (positionsC L P).1 = some ks → ks.length = P.length
  | [] => by
    simp only [positionsC, List.length_nil, Option.some.injEq]
    exact ⟨by omega, fun ks h => by subst h; rfl⟩
  | p :: P => by
    obtain ⟨ih2, ihl⟩ := positionsC_bounds L P
    have hb := indexC_snd_le p L
    simp only [positionsC, List.length_cons]
    cases ha : (positionsC L P).1 with
    | none =>
      dsimp only
      refine ⟨by nlinarith, fun ks h => by simp at h⟩
    | some ks' =>
      cases hbi : (indexC p L).1 with
      | none =>
        dsimp only
        refine ⟨by nlinarith, fun ks h => by simp at h⟩
      | some k =>
        dsimp only
        obtain ⟨hc2, hcl⟩ := insertNatC_bounds k ks'
        have hksl := ihl ks' ha
        rw [hksl] at hc2
        refine ⟨by nlinarith, fun ks h => by rw [hcl ks h, hksl]⟩

theorem prepC_bounds (L : List Cell) :
    ∀ (Ps : List (List Cell)), (∀ P ∈ Ps, P.length = 3) →
      (prepC L Ps).2 ≤ (3 * L.length + 20) * Ps.length + 1 ∧
      (prepC L Ps).1.length ≤ Ps.length ∧
      ∀ q ∈ (prepC L Ps).1, q.2.1.length = 2
  | [], _ => by simp [prepC]
  | P :: Ps, h3 => by
    have hP3 : P.length = 3 := h3 P List.mem_cons_self
    obtain ⟨ih2, ihl, ihq⟩ := prepC_bounds L Ps fun Q hQ => h3 Q (List.mem_cons_of_mem P hQ)
    obtain ⟨hp2, hpl⟩ := positionsC_bounds L P
    rw [hP3] at hp2
    simp only [prepC, List.length_cons]
    cases ha : (positionsC L P).1 with
    | none =>
      dsimp only
      exact ⟨by nlinarith, by omega, ihq⟩
    | some ks =>
      cases ks with
      | nil =>
        dsimp only
        exact ⟨by nlinarith, by omega, ihq⟩
      | cons k ks' =>
        dsimp only
        have hks3 : (k :: ks').length = 3 := (hpl _ ha).trans hP3
        simp only [List.length_cons] at hks3
        refine ⟨by nlinarith, by simp only [List.length_cons]; omega, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · dsimp only; omega
        · exact ihq q hq'

theorem eqNatsC_snd_le : ∀ (A B : List ℕ), (eqNatsC A B).2 ≤ A.length + 1
  | [], [] => by simp [eqNatsC]
  | [], _ :: _ => by simp [eqNatsC]
  | _ :: _, [] => by simp [eqNatsC]
  | a :: A, b :: B => by
    have ih := eqNatsC_snd_le A B
    simp only [eqNatsC, List.length_cons]
    split <;> (dsimp only; omega)

theorem addStateC_snd_le (x : State) :
    ∀ (acc : List State), (addStateC x acc).2 ≤ (x.1.length + 2) * acc.length + 1
  | [] => by simp [addStateC]
  | y :: acc => by
    have he := eqNatsC_snd_le x.1 y.1
    have ih := addStateC_snd_le x acc
    simp only [addStateC, List.length_cons]
    split <;> (dsimp only; nlinarith)

theorem insertAllC_bounds :
    ∀ (ks A : List ℕ),
      (insertAllC ks A).2 ≤ (A.length + ks.length + 2) * ks.length + 1 ∧
      ∀ B, (insertAllC ks A).1 = some B → B.length = A.length + ks.length
  | [], A => by
    simp only [insertAllC, List.length_nil, Option.some.injEq]
    exact ⟨by omega, fun B h => by subst h; omega⟩
  | k :: ks, A => by
    obtain ⟨ha2, hal⟩ := insertNatC_bounds k A
    simp only [insertAllC, List.length_cons]
    cases ha : (insertNatC k A).1 with
    | none =>
      dsimp only
      exact ⟨by nlinarith, fun B h => by simp at h⟩
    | some A' =>
      dsimp only
      obtain ⟨hr2, hrl⟩ := insertAllC_bounds ks A'
      have hA'l : A'.length = A.length + 1 := hal A' ha
      rw [hA'l] at hr2
      refine ⟨by nlinarith, fun B h => by rw [hrl B h, hA'l]; omega⟩

theorem candsC_bounds (i : ℕ) :
    ∀ (Qs : List Prepared), (candsC i Qs).2 = Qs.length + 1 ∧ (candsC i Qs).1.length ≤ Qs.length
  | [] => by simp [candsC]
  | q :: Qs => by
    obtain ⟨h2, hl⟩ := candsC_bounds i Qs
    simp only [candsC, List.length_cons]
    refine ⟨by omega, ?_⟩
    split
    · simp only [List.length_cons]; omega
    · omega

/-! ### Frontier-bounded state counts and lengths -/

theorem length_fst_goodState_le (L : List Cell) (Ps : List (List Cell)) (i : ℕ) (x : State)
    (hx : GoodState L Ps (i + 1) x) :
    x.1.length ≤ (frontier L Ps i).card := by
  by_cases hlen : i + 1 ≤ L.length
  · let f : ℕ → Cell := fun k => (L[k]?).getD (0, 0)
    have hsub : ∀ k ∈ x.1, f k ∈ frontier L Ps i := by
      intro k hkx
      obtain ⟨_, hxk, _, hxP, _, hxflat⟩ := hx
      obtain ⟨hge, p, hp⟩ := hxk k hkx
      have hget : L[k]? = some p := ((indexC_some_iff p L k).mp hp).1
      have hfk : f k = p := by simp [f, hget]
      rw [hfk]
      have hklt : k < L.length := indexC_lt_length hp
      have hp_drop : p ∈ L.drop (i + 1) := by
        have hg : (L.drop (i + 1))[k - (i + 1)]? = some p := by
          rw [List.getElem?_drop]
          have : i + 1 + (k - (i + 1)) = k := by omega
          rwa [this]
        exact List.mem_of_getElem? hg
      have hp_flat : p ∈ x.2.flatten := (hxflat p).mpr ⟨k, hp, Or.inr hkx⟩
      obtain ⟨P, hPx, hpP⟩ := List.mem_flatten.mp hp_flat
      obtain ⟨hPPs, k₀, ks₀, hqprep, hk₀lt⟩ := hxP P hPx
      obtain ⟨_, hPpos⟩ := (mem_prepC_iff L Ps (k₀, ks₀, P)).mp hqprep
      obtain ⟨_, _, _, hposmem⟩ := positionsC_sound L P (k₀ :: ks₀) hPpos
      obtain ⟨w, hwP, hwk₀⟩ := (hposmem k₀).mp List.mem_cons_self
      have hw_take : w ∈ L.take (i + 1) := by
        have hg : (L.take (i + 1))[k₀]? = some w := by
          rw [List.getElem?_take_of_lt hk₀lt]
          exact ((indexC_some_iff w L k₀).mp hwk₀).1
        exact List.mem_of_getElem? hg
      simp only [frontier, List.mem_toFinset, List.mem_filter, List.any_eq_true,
        Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq]
      exact ⟨hp_drop, P, hPPs, hpP, w, hwP, hw_take⟩
    have hinj : ∀ k₁ ∈ x.1, ∀ k₂ ∈ x.1, f k₁ = f k₂ → k₁ = k₂ := by
      intro k₁ hk1 k₂ hk2 hfeq
      obtain ⟨_, p₁, hp1⟩ := hx.2.1 k₁ hk1
      obtain ⟨_, p₂, hp2⟩ := hx.2.1 k₂ hk2
      have h1 : f k₁ = p₁ := by simp [f, ((indexC_some_iff p₁ L k₁).mp hp1).1]
      have h2 : f k₂ = p₂ := by simp [f, ((indexC_some_iff p₂ L k₂).mp hp2).1]
      rw [h1, h2] at hfeq
      subst hfeq
      rw [hp1, Option.some.injEq] at hp2
      exact hp2
    have hnd_x : x.1.Nodup := hx.1.imp fun h => Nat.ne_of_lt h
    have hnd_map : (x.1.map f).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact hnd_x.imp_of_mem fun h1 h2 hne heq => hne (hinj _ h1 _ h2 heq)
    calc
      x.1.length = (x.1.map f).length := (List.length_map f).symm
      _ = (x.1.map f).toFinset.card := (List.toFinset_card_of_nodup hnd_map).symm
      _ ≤ (frontier L Ps i).card := Finset.card_le_card fun u hu => by
          rw [List.mem_toFinset] at hu
          obtain ⟨k, hkx, rfl⟩ := List.mem_map.mp hu
          exact hsub k hkx
  · cases hx1 : x.1 with
    | nil => simp
    | cons k A =>
      obtain ⟨hge, p, hp⟩ := hx.2.1 k (by rw [hx1]; exact List.mem_cons_self)
      have hklt := indexC_lt_length hp
      omega

theorem card_goodStates_le (L : List Cell) (Ps : List (List Cell)) (i : ℕ) (xs : List State)
    (hgood : ∀ x ∈ xs, GoodState L Ps (i + 1) x) (hnd : (xs.map Prod.fst).Nodup) :
    xs.length ≤ 2 ^ (frontier L Ps i).card := by
  by_cases hlen : i + 1 ≤ L.length
  · let toSet : State → Finset Cell := fun x => (x.1.filterMap fun k => L[k]?).toFinset
    have hsub : ∀ x ∈ xs, toSet x ∈ (frontier L Ps i).powerset := by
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
        have hg : (L.drop (i + 1))[k - (i + 1)]? = some u := by
          rw [List.getElem?_drop]
          have : i + 1 + (k - (i + 1)) = k := by omega
          rw [this]
          exact hkget
        exact List.mem_of_getElem? hg
      have hu_flat : u ∈ x.2.flatten := (hxflat u).mpr ⟨k, hp₀, Or.inr hkx⟩
      obtain ⟨P, hPx, huP⟩ := List.mem_flatten.mp hu_flat
      obtain ⟨hPPs, k₀, ks₀, hqprep, hk₀lt⟩ := hxP P hPx
      obtain ⟨_, hPpos⟩ := (mem_prepC_iff L Ps (k₀, ks₀, P)).mp hqprep
      obtain ⟨_, _, _, hposmem⟩ := positionsC_sound L P (k₀ :: ks₀) hPpos
      obtain ⟨w, hwP, hwk₀⟩ := (hposmem k₀).mp List.mem_cons_self
      have hw_take : w ∈ L.take (i + 1) := by
        have hg : (L.take (i + 1))[k₀]? = some w := by
          rw [List.getElem?_take_of_lt hk₀lt]
          exact ((indexC_some_iff w L k₀).mp hwk₀).1
        exact List.mem_of_getElem? hg
      simp only [frontier, List.mem_toFinset, List.mem_filter, List.any_eq_true,
        Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq]
      exact ⟨hu_drop, P, hPPs, huP, w, hwP, hw_take⟩
    have hinj : ∀ x ∈ xs, ∀ y ∈ xs, toSet x = toSet y → x.1 = y.1 := by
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
    have hnd_map : (xs.map toSet).Nodup := by
      have hpw_fst : xs.Pairwise (fun x y => x.1 ≠ y.1) := by
        simpa [List.Nodup, List.pairwise_map] using hnd
      rw [List.Nodup, List.pairwise_map]
      exact hpw_fst.imp_of_mem fun hx hy hne heq => hne (hinj _ hx _ hy heq)
    calc
      xs.length = (xs.map toSet).length := (List.length_map toSet).symm
      _ = (xs.map toSet).toFinset.card := (List.toFinset_card_of_nodup hnd_map).symm
      _ ≤ (frontier L Ps i).powerset.card := Finset.card_le_card fun S hS => by
          rw [List.mem_toFinset] at hS
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hS
          exact hsub x hx
      _ = 2 ^ (frontier L Ps i).card := Finset.card_powerset _
  · have hall_nil : ∀ x ∈ xs, x.1 = [] := by
      intro x hx
      cases h : x.1 with
      | nil => rfl
      | cons k A =>
        obtain ⟨hge, p, hp⟩ := (hgood x hx).2.1 k (by rw [h]; exact List.mem_cons_self)
        have hlt := indexC_lt_length hp
        omega
    have hle1 : xs.length ≤ 1 := by
      cases xs with
      | nil => simp
      | cons x xs' =>
        cases xs' with
        | nil => simp
        | cons y ys =>
          rw [List.map_cons, List.map_cons, List.nodup_cons] at hnd
          have hx0 := hall_nil x List.mem_cons_self
          have hy0 := hall_nil y (List.mem_cons_of_mem x List.mem_cons_self)
          exact absurd (List.mem_cons.mpr (Or.inl (hx0.trans hy0.symm))) hnd.1
    exact hle1.trans Nat.one_le_two_pow

/-! ### Opaque power bounds and algebraic steps (avoiding big-exponent expansion) -/

private theorem two_pow_ge_one (k : ℕ) : 1 ≤ (2 : ℕ) ^ k :=
  Nat.one_le_two_pow

private theorem two_pow_le_of_le {a b : ℕ} (h : a ≤ b) : (2 : ℕ) ^ a ≤ (2 : ℕ) ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem two_pow_mul_two_pow (a b : ℕ) : (2 : ℕ) ^ a * (2 : ℕ) ^ b = (2 : ℕ) ^ (a + b) :=
  (Nat.pow_add 2 a b).symm

private theorem pow1964_ge_10000 : 10000 ≤ (2 : ℕ) ^ 1964 :=
  (by decide : 10000 ≤ (2 : ℕ) ^ 14).trans (two_pow_le_of_le (by decide : 14 ≤ 1964))

private theorem pow1964_mul_self : (2 : ℕ) ^ 1964 * (2 : ℕ) ^ 1964 = (2 : ℕ) ^ 3928 :=
  two_pow_mul_two_pow 1964 1964

private theorem pow3948_eq : (2 : ℕ) ^ 3948 = (2 : ℕ) ^ 20 * (2 : ℕ) ^ 3928 :=
  (two_pow_mul_two_pow 20 3928).symm

private theorem alg_branch_none (S a b q : ℕ) (hS : 10000 ≤ S) (ha : a ≤ 4000)
    (hb : b ≤ 1970 * S * q + 1) : a + b + 1 ≤ 1970 * S * (q + 1) + 1 := by
  nlinarith

private theorem alg_branch_some (S a b c q : ℕ) (hS : 10000 ≤ S) (ha : a ≤ 4000)
    (hb : b ≤ 1968 * S + 1) (hc : c ≤ 1970 * S * q + 1) :
    a + b + c + 1 ≤ 1970 * S * (q + 1) + 1 := by
  nlinarith

private theorem alg_succ_branch (S b c : ℕ) (hS : 10000 ≤ S) (hb : b ≤ 1970 * S * c + 1) :
    b ≤ 1970 * S * (c + 1) := by
  nlinarith

private theorem alg_succ_hit (S a c : ℕ) (hS : 10000 ≤ S) (ha : a ≤ 1966 * S + 1) :
    a + 1 ≤ 1970 * S * (c + 1) := by
  nlinarith

private theorem alg_step (S a b c x : ℕ) (ha : a ≤ 1970 * S * (c + 1))
    (hb : b ≤ (1970 * S * (c + 1) + 1) * x + 1) :
    a + b + 1 ≤ (1970 * S * (c + 1) + 1) * (x + 1) + 1 := by
  nlinarith

private theorem alg_run (S S2 n rem cl c2 st rn x : ℕ)
    (hS : 1 ≤ S) (hS2 : 1 ≤ S2) (hSS : S * S = S2)
    (hcl : cl ≤ 4 * n) (hc2 : c2 ≤ 4 * n + 1) (hx : x ≤ S)
    (hst : st ≤ (1970 * S * (cl + 1) + 1) * x + 1)
    (hrn : rn ≤ 7885 * S2 * (n + 1) * rem + 1) :
    c2 + st + rn + 1 ≤ 7885 * S2 * (n + 1) * (rem + 1) + 1 := by
  have h1 : 1970 * S * (cl + 1) + 1 ≤ 7881 * S * (n + 1) := by nlinarith
  have h2 : (1970 * S * (cl + 1) + 1) * x ≤ 7881 * S * (n + 1) * S := Nat.mul_le_mul h1 hx
  have h3 : 7881 * S * (n + 1) * S = 7881 * S2 * (n + 1) := by rw [← hSS]; ring
  nlinarith

private theorem alg_steps_le (P20 S2 M n cells sort al prep run : ℕ)
    (h20 : 1000000 ≤ P20) (hS2 : 1 ≤ S2)
    (hcells : cells ≤ 2 * M + n + 1)
    (hsort : sort ≤ (2 * M + 9) * (n + 1) ^ 2)
    (hal : al ≤ (948 * M + 3938) * n + 1)
    (hprep : prep ≤ (3 * n + 20) * (4 * n) + 1)
    (hrun : run ≤ 7885 * S2 * (n + 1) * n + 1) :
    cells + sort + al + (prep + run + 1) ≤ P20 * S2 * (M + n + 1) ^ 3 := by
  set N := M + n + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : (n + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsort_b : (2 * M + 9) * (n + 1) ^ 2 ≤ 9 * N ^ 3 := by
    have h1 : (2 * M + 9) * (n + 1) ^ 2 ≤ (9 * N) * N ^ 2 := Nat.mul_le_mul (by omega) hNsq
    have h2 : (9 * N) * N ^ 2 = 9 * N ^ 3 := by ring
    omega
  have hNcu : N ^ 2 ≤ N ^ 3 := by
    have h1 : N ^ 2 * 1 ≤ N ^ 2 * N := Nat.mul_le_mul_left _ hN1
    have h2 : N ^ 2 * 1 = N ^ 2 := by ring
    have h3 : N ^ 2 * N = N ^ 3 := by ring
    omega
  have hN3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N (by omega)
  have hN2_pos : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N (by omega)
  have hall_b : (948 * M + 3938) * n + 1 ≤ 3939 * N ^ 2 := by
    have h1 : (948 * M + 3938) * n ≤ (3938 * N) * N := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (3938 * N) * N + N ^ 2 = 3939 * N ^ 2 := by ring
    omega
  have hprep_b : (3 * n + 20) * (4 * n) + 1 ≤ 100 * N ^ 2 := by
    have h1 : (3 * n + 20) * (4 * n) ≤ (20 * N) * (4 * N) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (20 * N) * (4 * N) + 20 * N ^ 2 = 100 * N ^ 2 := by ring
    omega
  have hcells_b : 2 * M + n + 1 ≤ 2 * N ^ 2 := by
    have h1 : N * 1 ≤ N * N := Nat.mul_le_mul_left N hN1
    have h2 : N * 1 = N := by ring
    have h3 : N * N = N ^ 2 := by ring
    omega
  have hpre : cells + sort + al + prep + 2 ≤ 6000 * N ^ 3 := by omega
  have hn2 : (n + 1) * n ≤ N ^ 3 := by
    have h1 : (n + 1) * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (n + 1) * (n + 1) = (n + 1) ^ 2 := by ring
    omega
  have hrun1 : 7885 * S2 * (n + 1) * n ≤ 7885 * S2 * N ^ 3 := by
    have h1 : (7885 * S2) * ((n + 1) * n) ≤ (7885 * S2) * N ^ 3 := Nat.mul_le_mul_left _ hn2
    have h2 : (7885 * S2) * ((n + 1) * n) = 7885 * S2 * (n + 1) * n := by ring
    have h3 : (7885 * S2) * N ^ 3 = 7885 * S2 * N ^ 3 := by ring
    omega
  have h6000 : 6000 * N ^ 3 ≤ 6000 * (S2 * N ^ 3) := by
    have h1 : 1 * N ^ 3 ≤ S2 * N ^ 3 := Nat.mul_le_mul_right _ hS2
    have h2 : 6000 * (1 * N ^ 3) ≤ 6000 * (S2 * N ^ 3) := Nat.mul_le_mul_left _ h1
    have h3 : 6000 * (1 * N ^ 3) = 6000 * N ^ 3 := by ring
    omega
  have hcomb : (6000 + 7885) * (S2 * N ^ 3) ≤ P20 * (S2 * N ^ 3) :=
    Nat.mul_le_mul_right _ (by omega)
  have ha1 : 7885 * S2 * N ^ 3 = 7885 * (S2 * N ^ 3) := by ring
  have ha2 : P20 * S2 * N ^ 3 = P20 * (S2 * N ^ 3) := by ring
  have ha3 : 6000 * (S2 * N ^ 3) + 7885 * (S2 * N ^ 3) = (6000 + 7885) * (S2 * N ^ 3) := by ring
  omega

/-! ### Bounded-width sweep cost (`branchC`, `succC`, `stepC`, `runC`) -/

private theorem branchC_snd_le (s : Shape) (hs : Orthoconvex (region s)) (i : ℕ)
    (x : State) (hx : GoodState (sweepOrder s) (allowedList s) i x)
    (hxlen : x.1.length ≤ 1964) (hnoti : i ∉ x.1) :
    ∀ (qs : List Prepared) (acc : List State),
      (∀ q ∈ qs, q ∈ (prepC (sweepOrder s) (allowedList s)).1 ∧ q.1 = i ∧ q.2.1.length = 2) →
      (∀ y ∈ acc, GoodState (sweepOrder s) (allowedList s) (i + 1) y) →
      (acc.map Prod.fst).Nodup →
      (branchC x qs acc).2 ≤ (1970 * 2 ^ 1964) * qs.length + 1
  | [], _, _, _, _ => by
    unfold branchC
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    exact le_refl _
  | q :: qs, acc, hqs, hacc, hnd => by
    have hq := hqs q List.mem_cons_self
    have hqs' : ∀ q' ∈ qs, q' ∈ (prepC (sweepOrder s) (allowedList s)).1 ∧ q'.1 = i ∧ q'.2.1.length = 2 :=
      fun q' hq' => hqs q' (List.mem_cons_of_mem q hq')
    obtain ⟨ha2, hal⟩ := insertAllC_bounds q.2.1 x.1
    rw [hq.2.2] at ha2
    have hacc_len : acc.length ≤ 2 ^ 1964 :=
      (card_goodStates_le (sweepOrder s) (allowedList s) i acc hacc hnd).trans
        (two_pow_le_of_le (frontier_card_le_proof s hs i))
    simp only [branchC, List.length_cons]
    cases ha : (insertAllC q.2.1 x.1).1 with
    | none =>
      dsimp only
      have ih := branchC_snd_le s hs i x hx hxlen hnoti qs acc hqs' hacc hnd
      have h1 : (insertAllC q.2.1 x.1).2 ≤ 4000 := by omega
      exact alg_branch_none (2 ^ 1964) _ _ qs.length pow1964_ge_10000 h1 ih
    | some B =>
      dsimp only
      have hBlen : B.length ≤ 1966 := by
        have := hal B ha
        rw [hq.2.2] at this
        omega
      have hb2 := addStateC_snd_le (B, q.2.2 :: x.2) acc
      dsimp only at hb2
      have hadd_le : (addStateC (B, q.2.2 :: x.2) acc).2 ≤ 1968 * 2 ^ 1964 + 1 := by
        have : (B.length + 2) * acc.length ≤ 1968 * 2 ^ 1964 := Nat.mul_le_mul (by omega) hacc_len
        exact hb2.trans (Nat.add_le_add_right this 1)
      have hstep1 := branchC_preserves (sweepOrder s) (allowedList s) i x hx hnoti [q] acc
        (fun q' hq' => by simp at hq'; subst hq'; exact ⟨hq.1, hq.2.1⟩) hacc hnd
      simp only [branchC, ha] at hstep1
      have ih := branchC_snd_le s hs i x hx hxlen hnoti qs _ hqs' hstep1.1 hstep1.2.1
      have h1 : (insertAllC q.2.1 x.1).2 ≤ 4000 := by omega
      exact alg_branch_some (2 ^ 1964) _ _ _ qs.length pow1964_ge_10000 h1 hadd_le ih

private theorem succC_snd_le (s : Shape) (hs : Orthoconvex (region s)) (i : ℕ)
    (cands : List Prepared)
    (hcands : ∀ q ∈ cands, q ∈ (prepC (sweepOrder s) (allowedList s)).1 ∧ q.1 = i ∧ q.2.1.length = 2)
    (x : State) (hx : GoodState (sweepOrder s) (allowedList s) i x) (hxlen : x.1.length ≤ 1964)
    (acc : List State) (hacc : ∀ y ∈ acc, GoodState (sweepOrder s) (allowedList s) (i + 1) y)
    (hnd : (acc.map Prod.fst).Nodup) :
    (succC i cands x acc).2 ≤ (1970 * 2 ^ 1964) * (cands.length + 1) := by
  unfold succC
  cases hx1 : x.1 with
  | nil =>
    dsimp only
    have hb := branchC_snd_le s hs i x hx hxlen (by rw [hx1]; simp) cands acc hcands hacc hnd
    exact alg_succ_branch (2 ^ 1964) _ cands.length pow1964_ge_10000 hb
  | cons k A =>
    dsimp only
    by_cases hki : k = i
    · rw [ite_eq_left hki]
      dsimp only
      have hAlen : A.length ≤ 1964 := by
        rw [hx1, List.length_cons] at hxlen
        omega
      have hacc_len : acc.length ≤ 2 ^ 1964 :=
        (card_goodStates_le (sweepOrder s) (allowedList s) i acc hacc hnd).trans
          (two_pow_le_of_le (frontier_card_le_proof s hs i))
      have hb := addStateC_snd_le (A, x.2) acc
      dsimp only at hb
      have hmul : (A.length + 2) * acc.length ≤ 1966 * 2 ^ 1964 := Nat.mul_le_mul (by omega) hacc_len
      exact alg_succ_hit (2 ^ 1964) _ cands.length pow1964_ge_10000 (hb.trans (Nat.add_le_add_right hmul 1))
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
      have hb := branchC_snd_le s hs i x hx hxlen hnoti cands acc hcands hacc hnd
      exact alg_succ_branch (2 ^ 1964) _ cands.length pow1964_ge_10000 hb

private theorem stepC_snd_le (s : Shape) (hs : Orthoconvex (region s)) (i : ℕ)
    (cands : List Prepared)
    (hcands : ∀ q ∈ cands, q ∈ (prepC (sweepOrder s) (allowedList s)).1 ∧ q.1 = i ∧ q.2.1.length = 2) :
    ∀ (xs acc : List State),
      (∀ x ∈ xs, GoodState (sweepOrder s) (allowedList s) i x ∧ x.1.length ≤ 1964) →
      (∀ y ∈ acc, GoodState (sweepOrder s) (allowedList s) (i + 1) y) →
      (acc.map Prod.fst).Nodup →
      (stepC i cands xs acc).2 ≤ ((1970 * 2 ^ 1964) * (cands.length + 1) + 1) * xs.length + 1
  | [], _, _, _, _ => by
    unfold stepC
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    exact le_refl _
  | x :: xs, acc, hxs, hacc, hnd => by
    have hx := hxs x List.mem_cons_self
    have hsuc := succC_snd_le s hs i cands hcands x hx.1 hx.2 acc hacc hnd
    have hpres := succC_preserves (sweepOrder s) (allowedList s) i cands
      (fun q hq => ⟨(hcands q hq).1, (hcands q hq).2.1⟩) x hx.1 acc hacc hnd
    have ih := stepC_snd_le s hs i cands hcands xs _
      (fun z hz => hxs z (List.mem_cons_of_mem x hz)) hpres.1 hpres.2.1
    simp only [stepC, List.length_cons]
    exact alg_step (2 ^ 1964) _ _ cands.length xs.length hsuc ih

private theorem runC_snd_le (s : Shape) (hs : Orthoconvex (region s)) :
    ∀ (rem : List Cell) (i : ℕ) (xs : List State),
      (∀ x ∈ xs, GoodState (sweepOrder s) (allowedList s) i x ∧ x.1.length ≤ 1964) →
      (xs.map Prod.fst).Nodup →
      xs.length ≤ 2 ^ 1964 →
      (runC (prepC (sweepOrder s) (allowedList s)).1 i rem xs).2 ≤
        (7885 * 2 ^ 3928 * ((region s).card + 1)) * rem.length + 1
  | [], _, _, _, _, _ => by
    unfold runC
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    exact le_refl _
  | _ :: rem, i, xs, hxs, hnd, hxlen => by
    let Qs := (prepC (sweepOrder s) (allowedList s)).1
    have hprep := prepC_bounds (sweepOrder s) (allowedList s) (fun P hP => allowedList_elem_length s hP)
    have hQs_len : Qs.length ≤ 4 * (region s).card :=
      hprep.2.1.trans (allowedList_length_le s)
    obtain ⟨hc2, hcl⟩ := candsC_bounds i Qs
    have hcands_len : (candsC i Qs).1.length ≤ 4 * (region s).card := hcl.trans hQs_len
    have hc2_le : (candsC i Qs).2 ≤ 4 * (region s).card + 1 := hc2 ▸ Nat.succ_le_succ hQs_len
    have hcands_prop : ∀ q ∈ (candsC i Qs).1, q ∈ Qs ∧ q.1 = i ∧ q.2.1.length = 2 := by
      intro q hq
      obtain ⟨h1, h2⟩ := (mem_candsC_iff i Qs q).mp hq
      exact ⟨h1, h2, hprep.2.2 q h1⟩
    have hst := stepC_snd_le s hs i (candsC i Qs).1 hcands_prop xs [] hxs
      (fun _ h => absurd h List.not_mem_nil) List.nodup_nil
    have hpres := stepC_preserves (sweepOrder s) (allowedList s) i (candsC i Qs).1
      (fun q hq => ⟨(hcands_prop q hq).1, (hcands_prop q hq).2.1⟩) xs []
      (fun x hx => (hxs x hx).1) (fun _ h => absurd h List.not_mem_nil) List.nodup_nil
    have hxs'_len : (stepC i (candsC i Qs).1 xs []).1.length ≤ 2 ^ 1964 :=
      (card_goodStates_le (sweepOrder s) (allowedList s) i _ hpres.1 hpres.2.1).trans
        (two_pow_le_of_le (frontier_card_le_proof s hs i))
    have hxs'_good : ∀ y ∈ (stepC i (candsC i Qs).1 xs []).1,
        GoodState (sweepOrder s) (allowedList s) (i + 1) y ∧ y.1.length ≤ 1964 := by
      intro y hy
      have hyG := hpres.1 y hy
      exact ⟨hyG, (length_fst_goodState_le (sweepOrder s) (allowedList s) i y hyG).trans
        (frontier_card_le_proof s hs i)⟩
    have ih := runC_snd_le s hs rem (i + 1) _ hxs'_good hpres.2.1 hxs'_len
    simp only [runC, List.length_cons]
    exact alg_run (2 ^ 1964) (2 ^ 3928) (region s).card rem.length (candsC i Qs).1.length
      (candsC i Qs).2 (stepC i (candsC i Qs).1 xs []).2 _ xs.length
      (two_pow_ge_one 1964) (two_pow_ge_one 3928) pow1964_mul_self hcands_len hc2_le hxlen hst ih

/-! ### `steps_le` and `steps_poly` -/

theorem steps_le_proof (s : Shape) (hs : Orthoconvex (region s)) :
    (decideCost s).2 ≤ 2 ^ 3948 * (s.length + (region s).card + 1) ^ 3 := by
  have hcells := cellsC_snd_le s
  have hsort := sortC_snd_le s (cellsC s).1
  have hlen_cells : (cellsC s).1.length = (region s).card := by
    rw [cellsC_fst, region, List.toFinset_card_of_nodup (shapeCells_nodup s)]
  rw [hlen_cells] at hsort
  have hall := (allowedC_bounds s (cellsC s).1).1
  rw [hlen_cells] at hall
  have hprep := (prepC_bounds (sweepOrder s) (allowedList s)
    (fun P hP => allowedList_elem_length s hP)).1
  have hlen_sw : (sweepOrder s).length = (region s).card := length_sweepOrder s
  have hlen_al : (allowedList s).length ≤ 4 * (region s).card := allowedList_length_le s
  have hprep_le : (prepC (sweepOrder s) (allowedList s)).2 ≤
      (3 * (region s).card + 20) * (4 * (region s).card) + 1 := by
    rw [hlen_sw] at hprep
    exact hprep.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen_al) 1)
  have hrun := runC_snd_le s hs (sweepOrder s) 0 [([], [])]
    (fun x hx => by simp at hx; subst hx; exact ⟨init_goodState _ _, by simp⟩)
    (by simp) (two_pow_ge_one 1964)
  rw [hlen_sw] at hrun
  have hsweep_eq : (sweepC (sortC s (cellsC s).1).1 (allowedC s (cellsC s).1).1).2 =
      (prepC (sweepOrder s) (allowedList s)).2 +
        (runC (prepC (sweepOrder s) (allowedList s)).1 0 (sweepOrder s) [([], [])]).2 + 1 := by
    rw [sortC_cellsC_fst, cellsC_fst]
    change (sweepC (sweepOrder s) (allowedList s)).2 = _
    simp only [sweepC]
    cases (runC (prepC (sweepOrder s) (allowedList s)).1 0 (sweepOrder s) [([], [])]).1 <;> rfl
  have hdecide_eq : (decideCost s).2 =
      (cellsC s).2 + (sortC s (cellsC s).1).2 + (allowedC s (cellsC s).1).2 +
        (sweepC (sortC s (cellsC s).1).1 (allowedC s (cellsC s).1).1).2 := rfl
  rw [hdecide_eq, hsweep_eq, pow3948_eq]
  exact alg_steps_le (2 ^ 20) (2 ^ 3928) s.length (region s).card _ _ _ _ _
    (by decide) (two_pow_ge_one 3928) hcells hsort hall hprep_le hrun

theorem steps_poly_proof : ∃ C k : ℕ, ∀ s : Shape, Orthoconvex (region s) →
    (decideCost s).2 ≤ C * (s.length + (region s).card + 1) ^ k :=
  ⟨2 ^ 3948, 3, steps_le_proof⟩

end LTrominoOrthoconvexDecide
