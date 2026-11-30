/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.List.Lemmas

/-!
# Computable transfer tables

Everything here is plain `Nat` arithmetic, so the kernel evaluates it with its
built-in big-number operations. A profile is an eight-bit number (bit `c` is
site `c`); a set of profiles is a 256-bit number (bit `x` is profile `x`).

* A reach table `R` has, in row `a`, the set of next-row masks `b` such that
  some pairwise disjoint set of allowed placements has current-row cells `a`
  and next-row cells `b`. `okReach` checks a table in the kernel: closed under
  adding one disjoint placement, and every entry generated from a smaller
  row. `Bridge.lean` turns the two checks into `T` and `S`.
* `rowR` reads the transfer row of a shape from a reach table, and `TnOf`
  a single entry.
* `img rows s` is the union of the rows indexed by the bits of `s`: the image
  of the set `s` under the relation whose rows are `rows`.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexSeam

/-! ### Data in trees -/

/-- A binary tree of numbers; leaf `i` sits at the path given by the binary
digits of `i`, least significant first. -/
inductive Tree where
  | leaf (v : Nat)
  | node (lo hi : Tree)

/-- Leaf `i` of a tree. -/
def Tree.get : Tree → Nat → Nat
  | .leaf v, _ => v
  | .node lo hi, i => if i % 2 = 0 then lo.get (i / 2) else hi.get (i / 2)

/-- `allBelow f n` checks `f i` for every `i < n`. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem allBelow_spec (f : Nat → Bool) (n : Nat) (h : allBelow f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.2 i hi
    · exact h.1

/-- `allFrom f lo n` checks `f i` for `lo ≤ i < lo + n`. -/
def allFrom (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => f (lo + n) && allFrom f lo n

theorem allFrom_spec (f : Nat → Bool) (lo n : Nat) (h : allFrom f lo n = true) :
    ∀ i, lo ≤ i → i < lo + n → f i = true := by
  induction n with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    intro i h1 h2
    simp only [allFrom, Bool.and_eq_true] at h
    by_cases e : i = lo + n
    · exact e ▸ h.1
    · exact ih h.2 i h1 (by omega)

/-! ### Bit lemmas -/

theorem testBit_div_two' (x i : Nat) : (x / 2).testBit i = x.testBit (i + 1) := by
  rw [Nat.testBit_add_one]

theorem or_div_two (a b : Nat) : (a ||| b) / 2 = a / 2 ||| b / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_div_two', Nat.testBit_or]

theorem and_div_two (a b : Nat) : (a &&& b) / 2 = a / 2 &&& b / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_div_two', Nat.testBit_and]

theorem mod_two_eq_one_iff (x : Nat) : x % 2 = 1 ↔ x.testBit 0 = true := by
  simp [Nat.testBit_zero]

/-- Disjoint bits add without carries. -/
theorem or_eq_add_of_and_eq_zero : ∀ (a b : Nat), a &&& b = 0 → a ||| b = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro b h
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have hlt : a / 2 < a := Nat.div_lt_self ha (by decide)
      have h2 : a / 2 &&& b / 2 = 0 := by rw [← and_div_two, h]
      have e := ih _ hlt _ h2
      have h0 : (a &&& b).testBit 0 = false := by rw [h]; rfl
      rw [Nat.testBit_and] at h0
      have hab := Nat.div_add_mod (a ||| b) 2
      have ha2 := Nat.div_add_mod a 2
      have hb2 := Nat.div_add_mod b 2
      rw [or_div_two, e] at hab
      have hm : (a ||| b) % 2 = a % 2 + b % 2 := by
        have hor : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or ..
        have hma := Nat.mod_two_eq_zero_or_one a
        have hmb := Nat.mod_two_eq_zero_or_one b
        have hmo := Nat.mod_two_eq_zero_or_one (a ||| b)
        simp only [Nat.testBit_zero] at hor h0
        rcases hma with hma | hma <;> rcases hmb with hmb | hmb <;>
          rcases hmo with hmo | hmo <;> simp_all
      omega

theorem and_xor_of_and_eq {p a : Nat} (h : p &&& a = p) : p &&& (a ^^^ p) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hk := congrArg (fun x => Nat.testBit x k) h
  simp only [Nat.testBit_and] at hk
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
  cases hp : p.testBit k <;> cases ha : a.testBit k <;> simp_all

theorem or_xor_of_and_eq {p a : Nat} (h : p &&& a = p) : p ||| (a ^^^ p) = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hk := congrArg (fun x => Nat.testBit x k) h
  simp only [Nat.testBit_and] at hk
  simp only [Nat.testBit_or, Nat.testBit_xor]
  cases hp : p.testBit k <;> cases ha : a.testBit k <;> simp_all

/-- `bitsBelow f n` is the set (as a mask) of the `i < n` with `f i`. -/
def bitsBelow (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsBelow f n ||| (if f n then 2 ^ n else 0)

theorem testBit_bitsBelow (f : Nat → Bool) (n y : Nat) :
    (bitsBelow f n).testBit y = (decide (y < n) && f y) := by
  induction n with
  | zero => simp [bitsBelow]
  | succ n ih =>
    simp only [bitsBelow, Nat.testBit_or, ih]
    by_cases hy : y = n
    · subst hy
      cases f y <;> simp
    · have : (decide (y < n + 1)) = decide (y < n) := by
        apply decide_eq_decide.2; omega
      rw [this]
      cases hf : f n <;> simp [Ne.symm hy]

theorem bitsBelow_lt (f : Nat → Bool) (n : Nat) : bitsBelow f n < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_bitsBelow]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
  exact Or.inl hi

/-- Union of `f i` over `i < n`. -/
def orBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f n ||| orBelow f n

theorem testBit_orBelow (f : Nat → Nat) (n y : Nat) :
    (orBelow f n).testBit y = true ↔ ∃ i, i < n ∧ (f i).testBit y = true := by
  induction n with
  | zero => simp [orBelow]
  | succ n ih =>
    simp only [orBelow, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases e : i = n
      · subst e; exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩

/-- `all4 f` checks `f 0` to `f 3`. -/
def all4 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2 && f 3

theorem all4_spec (f : Nat → Bool) (h : all4 f = true) (l : Nat) (hl : l < 4) : f l = true := by
  simp only [all4, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> assumption

/-! ### Placements and reach tables -/

/-- Row `r` (0 current, 1 next) of the placement on columns `col` and
`col + 1` without the corner at row `gr`, column `col + go`, as a mask. -/
def pmask (col gr go r : Nat) : Nat :=
  if r = gr then 3 * 2 ^ col - 2 ^ (col + go) else 3 * 2 ^ col

/-- Placement on column `col` allowed: always unless `sealed`, and then
every column but 3. -/
def goodCol (sealed : Bool) (col : Nat) : Bool := !sealed || col != 3

/-- The set `{b + p1 : b ∈ row, b ∈ dm}`, a shift of the set `row ∩ dm`. -/
def shiftIn (row dm p1 : Nat) : Nat := (row &&& dm) <<< p1

theorem testBit_shiftIn (row dm p1 y : Nat) :
    (shiftIn row dm p1).testBit y = true ↔
      p1 ≤ y ∧ row.testBit (y - p1) = true ∧ dm.testBit (y - p1) = true := by
  simp only [shiftIn, Nat.testBit_shiftLeft, Nat.testBit_and, Bool.and_eq_true,
    decide_eq_true_eq, ge_iff_le]

/-- Table of the masks of the `b < 256` disjoint from the next-row mask of
each placement `k = 4 col + 2 gr + go`. -/
def okDM (DM : Tree) : Bool :=
  allBelow (fun k => DM.get k ==
    bitsBelow (fun b => b &&& pmask (k / 4) (k / 2 % 2) (k % 2) 1 == 0) 256) 28

/-- Every row of the table is a set of masks below 256. -/
def okTab (R : Tree) : Bool := allBelow (fun a => decide (R.get a < 2 ^ 256)) 256

/-- Closure of the table under adding one allowed placement disjoint from
the current cells `a`: the shifted row lies in the row of `a ||| p0`. -/
def okCloseAt (R DM : Tree) (sealed : Bool) (a col gr go : Nat) : Bool :=
  !goodCol sealed col || a &&& pmask col gr go 0 != 0 ||
    shiftIn (R.get a) (DM.get (4 * col + 2 * gr + go)) (pmask col gr go 1) &&&
        R.get (a ||| pmask col gr go 0) ==
      shiftIn (R.get a) (DM.get (4 * col + 2 * gr + go)) (pmask col gr go 1)

def okClose (R DM : Tree) (sealed : Bool) : Bool :=
  allBelow (fun a => allBelow (fun col => allBelow (fun gr => allBelow (fun go =>
    okCloseAt R DM sealed a col gr go) 2) 2) 7) 256

/-- The part of row `a` generated from smaller rows by one placement. -/
def genFrom (R DM : Tree) (sealed : Bool) (a col gr go : Nat) : Nat :=
  if goodCol sealed col && pmask col gr go 0 &&& a == pmask col gr go 0 &&
      decide (a ^^^ pmask col gr go 0 < a) then
    shiftIn (R.get (a ^^^ pmask col gr go 0)) (DM.get (4 * col + 2 * gr + go)) (pmask col gr go 1)
  else 0

def genAll (R DM : Tree) (sealed : Bool) (a : Nat) : Nat :=
  (if a = 0 then 1 else 0) ||| orBelow (fun col => orBelow (fun gr => orBelow (fun go =>
    genFrom R DM sealed a col gr go) 2) 2) 7

/-- Generation: every entry of row `a` is `(0, 0)` or comes from a smaller row. -/
def okGen (R DM : Tree) (sealed : Bool) : Bool :=
  allBelow (fun a => R.get a &&& genAll R DM sealed a == R.get a) 256

/-- All checks of a reach table: the empty set of placements gives `(0, 0)`,
the masks, the bounds, closure and generation. -/
def okReach (R DM : Tree) (sealed : Bool) : Bool :=
  (R.get 0).testBit 0 && okDM DM && okTab R && okClose R DM sealed && okGen R DM sealed

theorem reach_base (R DM : Tree) (sealed : Bool) (h : okReach R DM sealed = true) :
    (R.get 0).testBit 0 = true := by
  simp only [okReach, Bool.and_eq_true] at h
  exact h.1.1.1.1

theorem dm_spec (DM : Tree) (h : okDM DM = true) (col gr go : Nat) (hc : col < 7)
    (hr : gr < 2) (ho : go < 2) (b : Nat) :
    (DM.get (4 * col + 2 * gr + go)).testBit b = true ↔
      b < 256 ∧ b &&& pmask col gr go 1 = 0 := by
  have hk := allBelow_spec _ _ h (4 * col + 2 * gr + go) (by omega)
  simp only [beq_iff_eq] at hk
  rw [hk, testBit_bitsBelow]
  have e1 : (4 * col + 2 * gr + go) / 4 = col := by omega
  have e2 : (4 * col + 2 * gr + go) / 2 % 2 = gr := by omega
  have e3 : (4 * col + 2 * gr + go) % 2 = go := by omega
  rw [e1, e2, e3]
  simp

theorem tab_lt (R : Tree) (h : okTab R = true) (a : Nat) (ha : a < 256) : R.get a < 2 ^ 256 := by
  have := allBelow_spec _ _ h a ha
  simpa using this

theorem lt_of_testBit_tab {r b : Nat} (hr : r < 2 ^ 256) (h : r.testBit b = true) : b < 256 := by
  apply Classical.byContradiction
  intro hb
  have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega)
    (Nat.le_of_not_lt hb)))
  rw [this] at h
  exact Bool.false_ne_true h

/-- Closure of a checked reach table. -/
theorem reach_close (R DM : Tree) (sealed : Bool) (h : okReach R DM sealed = true)
    (a col gr go : Nat) (ha : a < 256) (hc : col < 7) (hr : gr < 2) (ho : go < 2)
    (hg : goodCol sealed col = true) (hd : a &&& pmask col gr go 0 = 0) (b : Nat)
    (hb : (R.get a).testBit b = true) (hbd : b &&& pmask col gr go 1 = 0) :
    (R.get (a ||| pmask col gr go 0)).testBit (b + pmask col gr go 1) = true := by
  simp only [okReach, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, hdm⟩, htab⟩, hcl⟩, -⟩ := h
  have hb256 := lt_of_testBit_tab (tab_lt R htab a ha) hb
  have h1 := allBelow_spec _ _ hcl a ha
  have h2 := allBelow_spec _ _ h1 col hc
  have h3 := allBelow_spec _ _ h2 gr hr
  have h4 := allBelow_spec _ _ h3 go ho
  simp only [okCloseAt, hg, Bool.not_true, Bool.false_or, hd, bne_self_eq_false,
    beq_iff_eq] at h4
  have hs : (shiftIn (R.get a) (DM.get (4 * col + 2 * gr + go)) (pmask col gr go 1)).testBit
      (b + pmask col gr go 1) = true := by
    rw [testBit_shiftIn, Nat.add_sub_cancel]
    exact ⟨by omega, hb, (dm_spec DM hdm col gr go hc hr ho b).2 ⟨hb256, hbd⟩⟩
  rw [← h4, Nat.testBit_and, Bool.and_eq_true] at hs
  exact hs.2

/-- Generation in a checked reach table. -/
theorem reach_gen (R DM : Tree) (sealed : Bool) (h : okReach R DM sealed = true)
    (a : Nat) (ha : a < 256) (b : Nat) (hb : (R.get a).testBit b = true) :
    (a = 0 ∧ b = 0) ∨ ∃ col gr go, col < 7 ∧ gr < 2 ∧ go < 2 ∧ goodCol sealed col = true ∧
      pmask col gr go 0 &&& a = pmask col gr go 0 ∧ a ^^^ pmask col gr go 0 < a ∧
      pmask col gr go 1 ≤ b ∧
      (R.get (a ^^^ pmask col gr go 0)).testBit (b - pmask col gr go 1) = true ∧
      (b - pmask col gr go 1) &&& pmask col gr go 1 = 0 := by
  simp only [okReach, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, hdm⟩, -⟩, -⟩, hgen⟩ := h
  have h1 := allBelow_spec _ _ hgen a ha
  simp only [beq_iff_eq] at h1
  rw [← h1, Nat.testBit_and, Bool.and_eq_true] at hb
  have hb2 := hb.2
  simp only [genAll, Nat.testBit_or, Bool.or_eq_true, testBit_orBelow] at hb2
  rcases hb2 with h0 | ⟨col, hc, gr, hr, go, ho, hf⟩
  · left
    by_cases a0 : a = 0
    · simp only [a0, ↓reduceIte, Nat.testBit_one_eq_true_iff_self_eq_zero] at h0
      exact ⟨a0, h0⟩
    · simp [a0] at h0
  · right
    simp only [genFrom] at hf
    split at hf
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨hg, hsub⟩, hlt⟩ := hcond
      rw [testBit_shiftIn] at hf
      obtain ⟨hle, hrow, hdmb⟩ := hf
      exact ⟨col, gr, go, hc, hr, ho, hg, hsub, hlt, hle, hrow,
        ((dm_spec DM hdm col gr go hc hr ho _).1 hdmb).2⟩
    · simp at hf

/-! ### Transfer rows -/

/-- The masks of the four row shapes, by letter: all sites, without site 0,
without site 7, without both. -/
def shapeMask : Nat → Nat
  | 0 => 255
  | 1 => 254
  | 2 => 127
  | _ => 126

/-- Row `x` of the transfer matrix of shape mask `sm` read from the reach
table `R`: the sites of `sm` outside `x` must be covered. -/
def rowR (R : Tree) (sm x : Nat) : Nat :=
  if x &&& sm = x then R.get (sm ^^^ x) else 0

/-- The relation of letter `l` on profile numbers given by the reach table `R`. -/
def TnOf (R : Tree) (l x y : Nat) : Prop := (rowR R (shapeMask l) x).testBit y = true

/-- Composition along a word of letters on profile numbers below 256. -/
def AlongN (R : Nat → Nat → Nat → Prop) : List Nat → Nat → Nat → Prop
  | [], x, y => x = y
  | l :: w, x, y => ∃ z, z < 256 ∧ R l x z ∧ AlongN R w z y

/-! ### Sets of profiles and their images -/

/-- The union of `rows[x]` over the bits `x` of `s`. -/
def img : List Nat → Nat → Nat
  | [], _ => 0
  | r :: rs, s => (if s % 2 = 1 then r else 0) ||| img rs (s / 2)

theorem testBit_img (rows : List Nat) (s j : Nat) :
    (img rows s).testBit j = true ↔
      ∃ x, x < rows.length ∧ s.testBit x = true ∧ (rows.getD x 0).testBit j = true := by
  induction rows generalizing s with
  | nil => simp [img]
  | cons r rs ih =>
    simp only [img, Nat.testBit_or, Bool.or_eq_true, ih, List.length_cons]
    constructor
    · rintro (h | ⟨x, hx, hs, hr⟩)
      · by_cases hs : s % 2 = 1
        · refine ⟨0, by omega, ?_, ?_⟩
          · simp [Nat.testBit_zero, hs]
          · simpa [hs] using h
        · simp [hs] at h
      · refine ⟨x + 1, by omega, ?_, ?_⟩
        · rw [Nat.testBit_add_one]; exact hs
        · simpa using hr
    · rintro ⟨x, hx, hs, hr⟩
      cases x with
      | zero =>
        left
        have : s % 2 = 1 := by simpa [Nat.testBit_zero] using hs
        simpa [this] using hr
      | succ x =>
        right
        refine ⟨x, by omega, ?_, ?_⟩
        · rw [Nat.testBit_add_one] at hs; exact hs
        · simpa using hr

theorem testBit_low_high (a b k : Nat) (ha : a < 2 ^ 256) :
    (a ||| (b <<< 256)).testBit k = if k < 256 then a.testBit k else b.testBit (k - 256) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  split
  · have h : ¬ (k ≥ 256) := by omega
    simp [h]
  · have h1 : a.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have h : k ≥ 256 := by omega
    simp [h1, h]

/-- Four 256-bit masks side by side, letter `l` at bits `256 l` to `256 l + 255`. -/
def pack (f : Nat → Nat) : Nat :=
  f 0 ||| ((f 1 ||| ((f 2 ||| (f 3 <<< 256)) <<< 256)) <<< 256)

theorem testBit_pack (f : Nat → Nat) (hf : ∀ l, l < 4 → f l < 2 ^ 256) (l y : Nat)
    (hl : l < 4) (hy : y < 256) :
    (pack f).testBit (256 * l + y) = (f l).testBit y := by
  unfold pack
  rw [testBit_low_high _ _ _ (hf 0 (by omega))]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
  · simp only [show 256 * 0 + y < 256 by omega, ↓reduceIte]
    rw [show 256 * 0 + y = y by omega]
  · simp only [show ¬ (256 * 1 + y < 256) by omega, ↓reduceIte]
    rw [testBit_low_high _ _ _ (hf 1 (by omega)), show 256 * 1 + y - 256 = y by omega]
    simp only [hy, ↓reduceIte]
  · simp only [show ¬ (256 * 2 + y < 256) by omega, ↓reduceIte]
    rw [testBit_low_high _ _ _ (hf 1 (by omega)), show 256 * 2 + y - 256 = 256 + y by omega]
    simp only [show ¬ (256 + y < 256) by omega, ↓reduceIte]
    rw [testBit_low_high _ _ _ (hf 2 (by omega)), show 256 + y - 256 = y by omega]
    simp only [hy, ↓reduceIte]
  · simp only [show ¬ (256 * 3 + y < 256) by omega, ↓reduceIte]
    rw [testBit_low_high _ _ _ (hf 1 (by omega)), show 256 * 3 + y - 256 = 512 + y by omega]
    simp only [show ¬ (512 + y < 256) by omega, ↓reduceIte]
    rw [testBit_low_high _ _ _ (hf 2 (by omega)), show 512 + y - 256 = 256 + y by omega]
    simp only [show ¬ (256 + y < 256) by omega, ↓reduceIte]
    rw [show 256 + y - 256 = y by omega]

/-- Entry `l` (16 bits) of a packed quadruple of indices. -/
def quad (q l : Nat) : Nat := (q >>> (16 * l)) % 65536

end LTrominoOrthoconvexSeam
