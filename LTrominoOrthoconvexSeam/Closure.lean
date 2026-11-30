/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexSeam.Compute

/-!
# The closure argument on profile numbers

A certificate `Cert` lists sets of profiles (256-bit numbers `X i`) with the
indices of their images under each letter, the forward levels of the prefix,
the closed set of middle pairs and the ranked difference pairs of the suffix.
`Cert.Valid` collects the finite checks; `Cert.seamN` derives the seam lemma
on profile numbers from them, for words of every length.

* Prefix (`reach`): the image of a singleton under any word of length 12 is a
  set of level 12.
* Middle (`mid`): every middle pair `(i, j)` maps, under any word `b`, to a
  middle pair holding the images of `X i` under `T(b)` and of `X j` under `S(b)`.
  Each level-12 set `i` starts the pair `(i, i)`.
* Suffix (`diff`): a difference pair `(i, j)` of rank `n` has
  `T(c)[X i] ⊆ T(c)[X j]` for every word `c` of length at least `n`; each step
  either makes the two images equal or reaches a pair of smaller rank. Every
  unequal middle pair is a difference pair of rank at most 12.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexSeam

/-- Low 16 bits of a packed pair or triple. -/
def fstOf (d : Nat) : Nat := d % 65536

/-- Bits 16 to 31 of a packed pair or triple. -/
def sndOf (d : Nat) : Nat := d / 65536 % 65536

/-- Bits from 32 on of a packed triple: the rank of a difference pair. -/
def rankOf (d : Nat) : Nat := d / 4294967296

/-- The finite certificate of the seam lemma. -/
structure Cert where
  /-- Number of sets. -/
  N : Nat
  /-- Sets below this index also carry sealed images. -/
  NS : Nat
  /-- Number of middle pairs. -/
  NM : Nat
  /-- Number of difference pairs. -/
  ND : Nat
  /-- The sets of profiles. -/
  X : Tree
  /-- Packed indices of the four unrestricted images of each set. -/
  TQ : Tree
  /-- Packed indices of the four sealed images of each set below `NS`. -/
  SQ : Tree
  /-- Reach table of all placements. -/
  RT : Tree
  /-- Reach table of the placements off the block at columns 3 and 4. -/
  RS : Tree
  /-- Masks of the next-row masks disjoint from each placement. -/
  DM : Tree
  /-- Unrestricted transfer rows, four letters packed side by side. -/
  rowsT : List Nat
  /-- Sealed transfer rows, four letters packed side by side. -/
  rowsS : List Nat
  /-- Membership masks of the forward levels 0 to 12. -/
  lev : Tree
  /-- The index of the singleton of each profile. -/
  SG : Tree
  /-- For a level-12 set `i`, the position of the middle pair `(i, i)`. -/
  MP : Tree
  /-- Middle pairs, packed. -/
  M : Tree
  /-- Positions of the four successors of each middle pair. -/
  MS : Tree
  /-- For an unequal middle pair, the position of its difference pair. -/
  MD : Tree
  /-- Difference pairs with their ranks, packed. -/
  D : Tree
  /-- Positions of the successors of each difference pair. -/
  DS : Tree

namespace Cert

variable (c : Cert)

/-- Index of the image of set `i` under letter `l`. -/
def tOf (i l : Nat) : Nat := quad (c.TQ.get i) l

/-- Index of the sealed image of set `i` under letter `l`. -/
def sOf (i l : Nat) : Nat := quad (c.SQ.get i) l

end Cert

/-- Row check: the packed rows are the transfer rows read from the reach
table `R`. -/
def okRows (rows : List Nat) (R : Tree) : Bool :=
  rows.length == 256 && allBelow (fun x =>
    rows.getD x 0 == pack (fun l => rowR R (shapeMask l) x) &&
      (List.range 4).all fun l => decide (rowR R (shapeMask l) x < 2 ^ 256)) 256

namespace Cert

variable (c : Cert)

/-- Image check of set `i` against the rows `rows` and the indices `t`. -/
def okImg (rows : List Nat) (t : Nat → Nat → Nat) (i : Nat) : Bool :=
  decide (c.X.get i < 2 ^ 256) &&
    ((List.range 4).all fun l => decide (t i l < c.N) && decide (c.X.get (t i l) < 2 ^ 256)) &&
    img rows (c.X.get i) == pack (fun l => c.X.get (t i l))

/-- Level check: a set of level `k` has its four images in level `k + 1`. -/
def okLev (k i : Nat) : Bool :=
  !((c.lev.get k).testBit i) || (List.range 4).all fun l => (c.lev.get (k + 1)).testBit (c.tOf i l)

/-- Start check: a set of level 12 starts the middle pair `(i, i)`. -/
def okStart (i : Nat) : Bool :=
  !((c.lev.get 12).testBit i) ||
    (decide (c.MP.get i < c.NM) && fstOf (c.M.get (c.MP.get i)) == i &&
      sndOf (c.M.get (c.MP.get i)) == i)

/-- Singleton check: `SG x` is the set `{x}` and lies in level 0. -/
def okSing (x : Nat) : Bool :=
  decide (c.SG.get x < c.N) && c.X.get (c.SG.get x) == 2 ^ x && (c.lev.get 0).testBit (c.SG.get x)

/-- Middle-pair check: indices in range, successors present, and an unequal
pair has a difference pair of rank at most 12. -/
def okM (k : Nat) : Bool :=
  decide (fstOf (c.M.get k) < c.N) && decide (sndOf (c.M.get k) < c.NS) &&
    ((List.range 4).all fun l =>
      decide (quad (c.MS.get k) l < c.NM) &&
        fstOf (c.M.get (quad (c.MS.get k) l)) == c.tOf (fstOf (c.M.get k)) l &&
        sndOf (c.M.get (quad (c.MS.get k) l)) == c.sOf (sndOf (c.M.get k)) l) &&
    (fstOf (c.M.get k) == sndOf (c.M.get k) ||
      (decide (c.MD.get k < c.ND) && fstOf (c.D.get (c.MD.get k)) == fstOf (c.M.get k) &&
        sndOf (c.D.get (c.MD.get k)) == sndOf (c.M.get k) &&
        decide (rankOf (c.D.get (c.MD.get k)) ≤ 12)))

/-- Difference-pair check: positive rank, and for each letter either equal
images or a successor pair of smaller rank. -/
def okD (k : Nat) : Bool :=
  decide (fstOf (c.D.get k) < c.N) && decide (sndOf (c.D.get k) < c.N) &&
    decide (1 ≤ rankOf (c.D.get k)) &&
    (List.range 4).all fun l =>
      c.tOf (fstOf (c.D.get k)) l == c.tOf (sndOf (c.D.get k)) l ||
        (decide (quad (c.DS.get k) l < c.ND) &&
          fstOf (c.D.get (quad (c.DS.get k) l)) == c.tOf (fstOf (c.D.get k)) l &&
          sndOf (c.D.get (quad (c.DS.get k) l)) == c.tOf (sndOf (c.D.get k)) l &&
          decide (rankOf (c.D.get (quad (c.DS.get k) l)) + 1 ≤ rankOf (c.D.get k)))

/-- All finite checks of the certificate. -/
structure Valid : Prop where
  reachT : okReach c.RT c.DM false = true
  reachS : okReach c.RS c.DM true = true
  rowsT : okRows c.rowsT c.RT = true
  rowsS : okRows c.rowsS c.RS = true
  imgT : ∀ i, i < c.N → c.okImg c.rowsT c.tOf i = true
  imgS : ∀ i, i < c.NS → c.okImg c.rowsS c.sOf i = true
  lev : ∀ k, k < 12 → ∀ i, i < c.N → c.okLev k i = true
  start : ∀ i, i < c.N → c.okStart i = true
  sing : ∀ x, x < 256 → c.okSing x = true
  mid : ∀ k, k < c.NM → c.okM k = true
  diff : ∀ k, k < c.ND → c.okD k = true

/-- Membership of profile `y` in the set `s`. -/
abbrev In (s y : Nat) : Prop := s.testBit y = true

theorem lt_of_in {s y : Nat} (hs : s < 2 ^ 256) (h : In s y) : y < 256 := by
  apply Classical.byContradiction
  intro hy
  have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega)
    (Nat.le_of_not_lt hy)))
  simp [In, this] at h

end Cert

theorem rows_spec (rows : List Nat) (R : Tree)
    (h : okRows rows R = true) :
    rows.length = 256 ∧ ∀ x, x < 256 → ∀ l, l < 4 → ∀ y, y < 256 →
      (rows.getD x 0).testBit (256 * l + y) = (rowR R (shapeMask l) x).testBit y := by
  simp only [okRows, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun x hx l hl y hy => ?_⟩
  have hx' := allBelow_spec _ _ h.2 x hx
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hx'
  rw [hx'.1]
  exact testBit_pack _ hx'.2 l y hl hy

namespace Cert

variable (c : Cert)

theorem img_spec (rows : List Nat) (R : Tree)
    (hr : okRows rows R = true) (t : Nat → Nat → Nat) (i : Nat)
    (h : c.okImg rows t i = true) :
    c.X.get i < 2 ^ 256 ∧ ∀ l, l < 4 → t i l < c.N ∧ c.X.get (t i l) < 2 ^ 256 ∧
      ∀ y, y < 256 → (In (c.X.get (t i l)) y ↔
        ∃ x, x < 256 ∧ In (c.X.get i) x ∧ TnOf R l x y) := by
  obtain ⟨hlen, hrow⟩ := rows_spec rows R hr
  simp only [okImg, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine ⟨h0, fun l hl => ⟨(h1 l hl).1, (h1 l hl).2, fun y hy => ?_⟩⟩
  have hb : ∀ l, l < 4 → c.X.get (t i l) < 2 ^ 256 := fun l hl => (h1 l hl).2
  rw [In, ← testBit_pack _ hb l y hl hy, ← h2, testBit_img, hlen]
  constructor
  · rintro ⟨x, hx, hs, hrx⟩
    exact ⟨x, hx, hs, by unfold TnOf; rw [← hrow x hx l hl y hy]; exact hrx⟩
  · rintro ⟨x, hx, hs, hrx⟩
    exact ⟨x, hx, hs, by rw [hrow x hx l hl y hy]; exact hrx⟩

variable {c}

/-- The image facts of the unrestricted relation. -/
theorem imgT_spec (hv : c.Valid) (i : Nat) (hi : i < c.N) :
    c.X.get i < 2 ^ 256 ∧ ∀ l, l < 4 → c.tOf i l < c.N ∧ c.X.get (c.tOf i l) < 2 ^ 256 ∧
      ∀ y, y < 256 → (In (c.X.get (c.tOf i l)) y ↔
        ∃ x, x < 256 ∧ In (c.X.get i) x ∧ TnOf c.RT l x y) :=
  c.img_spec c.rowsT c.RT hv.rowsT c.tOf i (hv.imgT i hi)

/-- The image facts of the sealed relation. -/
theorem imgS_spec (hv : c.Valid) (i : Nat) (hi : i < c.NS) :
    c.X.get i < 2 ^ 256 ∧ ∀ l, l < 4 → c.sOf i l < c.N ∧ c.X.get (c.sOf i l) < 2 ^ 256 ∧
      ∀ y, y < 256 → (In (c.X.get (c.sOf i l)) y ↔
        ∃ x, x < 256 ∧ In (c.X.get i) x ∧ TnOf c.RS l x y) :=
  c.img_spec c.rowsS c.RS hv.rowsS c.sOf i (hv.imgS i hi)

/-- Prefix: from a set of level `12 - w.length`, the image under `w` is a set of
level 12. -/
theorem reach (hv : c.Valid) (w : List Nat) (hw : ∀ l ∈ w, l < 4) (hlen : w.length ≤ 12)
    (i : Nat) (hi : i < c.N) (hlev : (c.lev.get (12 - w.length)).testBit i = true) :
    ∃ i', i' < c.N ∧ (c.lev.get 12).testBit i' = true ∧ ∀ y, y < 256 →
      (In (c.X.get i') y ↔ ∃ x, x < 256 ∧ In (c.X.get i) x ∧ AlongN (TnOf c.RT) w x y) := by
  induction w generalizing i with
  | nil =>
    refine ⟨i, hi, by simpa using hlev, fun y hy => ⟨fun h => ⟨y, hy, h, rfl⟩, ?_⟩⟩
    rintro ⟨x, -, hx, rfl⟩
    exact hx
  | cons l w ih =>
    have hl : l < 4 := hw l (by simp)
    have hw' : ∀ l ∈ w, l < 4 := fun l' h' => hw l' (by simp [h'])
    have hlen' : w.length ≤ 12 := by simp only [List.length_cons] at hlen; omega
    obtain ⟨hXi, hT⟩ := imgT_spec hv i hi
    obtain ⟨htN, htX, himg⟩ := hT l hl
    have hk : 12 - (l :: w).length < 12 := by simp only [List.length_cons] at hlen ⊢; omega
    have hlev' := hv.lev _ hk i hi
    simp only [okLev, hlev, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range]
      at hlev'
    have hnext : (c.lev.get (12 - w.length)).testBit (c.tOf i l) = true := by
      have := hlev' l hl
      have e : 12 - (l :: w).length + 1 = 12 - w.length := by
        simp only [List.length_cons] at hlen ⊢; omega
      rwa [e] at this
    obtain ⟨i', hi', hlev12, hX⟩ := ih hw' hlen' (c.tOf i l) htN hnext
    refine ⟨i', hi', hlev12, fun y hy => ?_⟩
    rw [hX y hy]
    constructor
    · rintro ⟨z, hz, hzi, hzw⟩
      obtain ⟨x, hx, hxi, hxz⟩ := (himg z hz).1 hzi
      exact ⟨x, hx, hxi, z, hz, hxz, hzw⟩
    · rintro ⟨x, hx, hxi, z, hz, hxz, hzw⟩
      exact ⟨z, hz, (himg z hz).2 ⟨x, hx, hxi, hxz⟩, hzw⟩

/-- Middle: every middle pair maps under any word to a middle pair holding the
unrestricted and the sealed images. -/
theorem mid (hv : c.Valid) (w : List Nat) (hw : ∀ l ∈ w, l < 4) (k : Nat) (hk : k < c.NM) :
    ∃ k', k' < c.NM ∧ ∀ y, y < 256 →
      (In (c.X.get (fstOf (c.M.get k'))) y ↔
        ∃ x, x < 256 ∧ In (c.X.get (fstOf (c.M.get k))) x ∧ AlongN (TnOf c.RT) w x y) ∧
      (In (c.X.get (sndOf (c.M.get k'))) y ↔
        ∃ x, x < 256 ∧ In (c.X.get (sndOf (c.M.get k))) x ∧ AlongN (TnOf c.RS) w x y) := by
  induction w generalizing k with
  | nil =>
    refine ⟨k, hk, fun y hy => ⟨⟨fun h => ⟨y, hy, h, rfl⟩, ?_⟩, ⟨fun h => ⟨y, hy, h, rfl⟩, ?_⟩⟩⟩
    · rintro ⟨x, -, hx, rfl⟩; exact hx
    · rintro ⟨x, -, hx, rfl⟩; exact hx
  | cons l w ih =>
    have hl : l < 4 := hw l (by simp)
    have hw' : ∀ l ∈ w, l < 4 := fun l' h' => hw l' (by simp [h'])
    have hm := hv.mid k hk
    simp only [okM, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hm
    obtain ⟨⟨⟨hiN, hjS⟩, hsucc⟩, -⟩ := hm
    obtain ⟨⟨hk1, hfst⟩, hsnd⟩ := hsucc l hl
    obtain ⟨k', hk', hX⟩ := ih hw' _ hk1
    obtain ⟨-, hT⟩ := imgT_spec hv _ hiN
    obtain ⟨-, -, himgT⟩ := hT l hl
    obtain ⟨-, hS⟩ := imgS_spec hv _ hjS
    obtain ⟨-, -, himgS⟩ := hS l hl
    refine ⟨k', hk', fun y hy => ⟨?_, ?_⟩⟩
    · rw [(hX y hy).1, hfst]
      constructor
      · rintro ⟨z, hz, hzi, hzw⟩
        obtain ⟨x, hx, hxi, hxz⟩ := (himgT z hz).1 hzi
        exact ⟨x, hx, hxi, z, hz, hxz, hzw⟩
      · rintro ⟨x, hx, hxi, z, hz, hxz, hzw⟩
        exact ⟨z, hz, (himgT z hz).2 ⟨x, hx, hxi, hxz⟩, hzw⟩
    · rw [(hX y hy).2, hsnd]
      constructor
      · rintro ⟨z, hz, hzi, hzw⟩
        obtain ⟨x, hx, hxi, hxz⟩ := (himgS z hz).1 hzi
        exact ⟨x, hx, hxi, z, hz, hxz, hzw⟩
      · rintro ⟨x, hx, hxi, z, hz, hxz, hzw⟩
        exact ⟨z, hz, (himgS z hz).2 ⟨x, hx, hxi, hxz⟩, hzw⟩

/-- Suffix: a difference pair of rank at most the word length loses nothing. -/
theorem diff (hv : c.Valid) (w : List Nat) (hw : ∀ l ∈ w, l < 4) (k : Nat) (hk : k < c.ND)
    (hrank : rankOf (c.D.get k) ≤ w.length) (y : Nat)
    (h : ∃ x, x < 256 ∧ In (c.X.get (fstOf (c.D.get k))) x ∧ AlongN (TnOf c.RT) w x y) :
    ∃ x, x < 256 ∧ In (c.X.get (sndOf (c.D.get k))) x ∧ AlongN (TnOf c.RT) w x y := by
  induction w generalizing k with
  | nil =>
    have hd := hv.diff k hk
    simp only [okD, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨⟨-, -⟩, h1⟩, -⟩ := hd
    simp only [List.length_nil] at hrank
    omega
  | cons l w ih =>
    have hl : l < 4 := hw l (by simp)
    have hw' : ∀ l ∈ w, l < 4 := fun l' h' => hw l' (by simp [h'])
    have hd := hv.diff k hk
    simp only [okD, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true,
      List.mem_range, decide_eq_true_eq] at hd
    obtain ⟨⟨⟨hiN, hjN⟩, -⟩, hsucc⟩ := hd
    obtain ⟨-, hTi⟩ := imgT_spec hv _ hiN
    obtain ⟨-, -, himgi⟩ := hTi l hl
    obtain ⟨-, hTj⟩ := imgT_spec hv _ hjN
    obtain ⟨-, -, himgj⟩ := hTj l hl
    obtain ⟨x, hx, hxi, z, hz, hxz, hzw⟩ := h
    have hzi := (himgi z hz).2 ⟨x, hx, hxi, hxz⟩
    rcases hsucc l hl with heq | ⟨⟨⟨hk1, hfst⟩, hsnd⟩, hr⟩
    · rw [heq] at hzi
      obtain ⟨x', hx', hxj, hxz'⟩ := (himgj z hz).1 hzi
      exact ⟨x', hx', hxj, z, hz, hxz', hzw⟩
    · have hrank' : rankOf (c.D.get (quad (c.DS.get k) l)) ≤ w.length := by
        simp only [List.length_cons] at hrank; omega
      obtain ⟨z', hz', hzj, hzw'⟩ :=
        ih hw' _ hk1 hrank' ⟨z, hz, by rw [hfst]; exact hzi, hzw⟩
      rw [hsnd] at hzj
      obtain ⟨x', hx', hxj, hxz'⟩ := (himgj z' hz').1 hzj
      exact ⟨x', hx', hxj, z', hz', hxz', hzw'⟩

theorem alongN_mono {R R' : Nat → Nat → Nat → Prop} (hR : ∀ l x y, R l x y → R' l x y) :
    ∀ (w : List Nat) (x y : Nat), AlongN R w x y → AlongN R' w x y
  | [], _, _, h => h
  | _ :: w, _, _, ⟨z, hz, h1, h2⟩ => ⟨z, hz, hR _ _ _ h1, alongN_mono hR w _ _ h2⟩

/-- The seam lemma on profile numbers. -/
theorem seamN (hv : c.Valid) (a b w : List Nat) (ha4 : ∀ l ∈ a, l < 4) (hb4 : ∀ l ∈ b, l < 4)
    (hw4 : ∀ l ∈ w, l < 4) (ha : a.length = 12) (hw : w.length = 12) (x y : Nat) (hx : x < 256)
    (h : ∃ p q, p < 256 ∧ q < 256 ∧ AlongN (TnOf c.RT) a x p ∧ AlongN (TnOf c.RT) b p q ∧
      AlongN (TnOf c.RT) w q y) :
    ∃ p q, p < 256 ∧ q < 256 ∧ AlongN (TnOf c.RT) a x p ∧ AlongN (TnOf c.RS) b p q ∧
      AlongN (TnOf c.RT) w q y := by
  obtain ⟨p, q, hp, hq, hap, hbq, hwy⟩ := h
  have hs := hv.sing x hx
  simp only [okSing, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  obtain ⟨⟨hsN, hsX⟩, hs0⟩ := hs
  have hlev0 : (c.lev.get (12 - a.length)).testBit (c.SG.get x) = true := by rw [ha]; exact hs0
  obtain ⟨i1, hi1, hl12, hX1⟩ := reach hv a ha4 (by omega) _ hsN hlev0
  have hX1' : ∀ y, y < 256 → (In (c.X.get i1) y ↔ AlongN (TnOf c.RT) a x y) := by
    intro y hy
    rw [hX1 y hy, hsX]
    constructor
    · rintro ⟨x', -, hx', hxy⟩
      have : x' = x := by
        simp only [In, Nat.testBit_two_pow, decide_eq_true_eq] at hx'
        exact hx'.symm
      exact this ▸ hxy
    · intro hxy
      exact ⟨x, hx, by simp [In], hxy⟩
  have hst := hv.start i1 hi1
  simp only [okStart, hl12, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hst
  obtain ⟨⟨hk0, hf0⟩, hs0'⟩ := hst
  obtain ⟨k', hk', hM⟩ := mid hv b hb4 _ hk0
  rw [hf0] at hM
  rw [hs0'] at hM
  have hqU : In (c.X.get (fstOf (c.M.get k'))) q :=
    ((hM q hq).1).2 ⟨p, hp, (hX1' p hp).2 hap, hbq⟩
  have hm := hv.mid k' hk'
  simp only [okM, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hm
  obtain ⟨-, hdiff⟩ := hm
  have hV : ∃ q', q' < 256 ∧ In (c.X.get (sndOf (c.M.get k'))) q' ∧ AlongN (TnOf c.RT) w q' y := by
    rcases hdiff with heq | ⟨⟨⟨hkd, hfd⟩, hsd⟩, hrd⟩
    · exact ⟨q, hq, heq ▸ hqU, hwy⟩
    · have := diff hv w hw4 _ hkd (by omega) y ⟨q, hq, by rw [hfd]; exact hqU, hwy⟩
      rwa [hsd] at this
  obtain ⟨q', hq', hqV, hwy'⟩ := hV
  obtain ⟨p', hp', hp1, hbq'⟩ := ((hM q' hq').2).1 hqV
  exact ⟨p', q', hp', hq', (hX1' p' hp').1 hp1, hbq', hwy'⟩

end Cert

end LTrominoOrthoconvexSeam
