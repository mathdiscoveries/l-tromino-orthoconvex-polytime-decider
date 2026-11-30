/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexDecide.TilingEquiv
public import LTrominoOrthoconvexSeam.Basic

/-!
# Piece (2a): collar surgery and global seam surgery

Connects global L-tromino tilings inside an 8-column collar to
`LTrominoOrthoconvexSeam.seam`, and proves `collar_surgery`, `surgery`, and
`surgery_G`.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexDecide

abbrev SShape := LTrominoOrthoconvexSeam.Shape
abbrev SProfile := LTrominoOrthoconvexSeam.Profile
abbrev SPlacement := LTrominoOrthoconvexSeam.Placement

/-! ### Collar coordinates and local/global placement bijection -/

/-- Site `k : Fin 8` of row `r` in the collar of the seam at `x`. -/
def collarCell (x r : ℤ) (k : Fin 8) : Cell :=
  (r, x - 4 + (k.val : ℤ))

theorem collarCell_inj {x r₁ r₂ : ℤ} {k₁ k₂ : Fin 8}
    (h : collarCell x r₁ k₁ = collarCell x r₂ k₂) : r₁ = r₂ ∧ k₁ = k₂ := by
  simp only [collarCell, Prod.mk.injEq] at h
  exact ⟨h.1, Fin.ext (by omega)⟩

/-- Global L-placement corresponding to a local seam placement on rows `(r, r + 1)`. -/
def toGlobal (x r : ℤ) (p : SPlacement) : Finset Cell :=
  (corners r (x - 4 + (p.col.val : ℤ))).erase
    (r + (p.gap.1.val : ℤ), x - 4 + (p.col.val : ℤ) + (p.gap.2.val : ℤ))

theorem toGlobal_isL (x r : ℤ) (p : SPlacement) : IsL (toGlobal x r p) := by
  refine ⟨r, x - 4 + (p.col.val : ℤ),
    (r + (p.gap.1.val : ℤ), x - 4 + (p.col.val : ℤ) + (p.gap.2.val : ℤ)), ?_, rfl⟩
  rw [mem_corners]
  have h1 := p.gap.1.isLt
  have h2 := p.gap.2.isLt
  omega

theorem toGlobal_sub_corners (x r : ℤ) (p : SPlacement) :
    toGlobal x r p ⊆ corners r (x - 4 + (p.col.val : ℤ)) :=
  Finset.erase_subset _ _

theorem minRow_toGlobal (x r : ℤ) (p : SPlacement) : minRow (toGlobal x r p) = r :=
  minRow_of_sub_corners (toGlobal_isL x r p) (toGlobal_sub_corners x r p)

theorem toGlobal_inCollar_cols (x r : ℤ) (p : SPlacement) :
    ∀ q ∈ toGlobal x r p, x - 4 ≤ q.2 ∧ q.2 ≤ x + 3 := by
  intro q hq
  have hc := mem_corners.mp (toGlobal_sub_corners x r p hq)
  have hp := p.col.isLt
  omega

theorem toGlobal_rows (x r : ℤ) (p : SPlacement) :
    ∀ q ∈ toGlobal x r p, q.1 = r ∨ q.1 = r + 1 := by
  intro q hq
  exact (mem_corners.mp (toGlobal_sub_corners x r p hq)).1

theorem collarCell_mem_toGlobal_iff (x r : ℤ) (p : SPlacement) (dr : Fin 2) (k : Fin 8) :
    collarCell x (r + (dr.val : ℤ)) k ∈ toGlobal x r p ↔ (dr, k) ∈ p.cells := by
  simp only [toGlobal, collarCell, Finset.mem_erase, ne_eq, mem_corners,
    LTrominoOrthoconvexSeam.Placement.cells, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq, Fin.ext_iff]
  have hdr := dr.isLt
  have hg1 := p.gap.1.isLt
  have hg2 := p.gap.2.isLt
  omega

theorem mem_toGlobal_row0 (x r : ℤ) (p : SPlacement) (k : Fin 8) :
    collarCell x r k ∈ toGlobal x r p ↔ k ∈ p.row 0 := by
  have h := collarCell_mem_toGlobal_iff x r p 0 k
  simpa [LTrominoOrthoconvexSeam.Placement.row] using h

theorem mem_toGlobal_row1 (x r : ℤ) (p : SPlacement) (k : Fin 8) :
    collarCell x (r + 1) k ∈ toGlobal x r p ↔ k ∈ p.row 1 := by
  have h := collarCell_mem_toGlobal_iff x r p 1 k
  simpa [LTrominoOrthoconvexSeam.Placement.row] using h

theorem mem_toGlobal_exists (x r : ℤ) (p : SPlacement) (q : Cell) :
    q ∈ toGlobal x r p ↔
      (∃ k ∈ p.row 0, q = collarCell x r k) ∨ (∃ k ∈ p.row 1, q = collarCell x (r + 1) k) := by
  constructor
  · intro hq
    have hcols := toGlobal_inCollar_cols x r p q hq
    have hrows := toGlobal_rows x r p q hq
    let k : Fin 8 := ⟨(q.2 - (x - 4)).toNat, by omega⟩
    have hq2 : q.2 = x - 4 + (k.val : ℤ) := by simp only [k]; omega
    rcases hrows with hr0 | hr1
    · left
      have hqe : q = collarCell x r k := Prod.ext hr0 hq2
      refine ⟨k, (mem_toGlobal_row0 x r p k).mp (hqe ▸ hq), hqe⟩
    · right
      have hqe : q = collarCell x (r + 1) k := Prod.ext hr1 hq2
      refine ⟨k, (mem_toGlobal_row1 x r p k).mp (hqe ▸ hq), hqe⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact (mem_toGlobal_row0 x r p k).mpr hk
    · exact (mem_toGlobal_row1 x r p k).mpr hk

theorem toGlobal_inj {x r₁ r₂ : ℤ} {p₁ p₂ : SPlacement}
    (h : toGlobal x r₁ p₁ = toGlobal x r₂ p₂) : r₁ = r₂ ∧ p₁ = p₂ := by
  have hr : r₁ = r₂ := by rw [← minRow_toGlobal x r₁ p₁, h, minRow_toGlobal]
  subst hr
  have hcolv : p₁.col.val = p₂.col.val := by
    have hsub2 : toGlobal x r₁ p₁ ⊆ corners r₁ (x - 4 + (p₂.col.val : ℤ)) :=
      h ▸ toGlobal_sub_corners x r₁ p₂
    have ha := isL_anchor_unique (toGlobal_isL x r₁ p₁) (toGlobal_sub_corners x r₁ p₁) hsub2
    omega
  have hcol : p₁.col = p₂.col := Fin.ext hcolv
  have hgap : p₁.gap = p₂.gap := by
    let q₁ : Cell := (r₁ + (p₁.gap.1.val : ℤ), x - 4 + (p₁.col.val : ℤ) + (p₁.gap.2.val : ℤ))
    let q₂ : Cell := (r₁ + (p₂.gap.1.val : ℤ), x - 4 + (p₂.col.val : ℤ) + (p₂.gap.2.val : ℤ))
    have hq1_not : q₁ ∉ toGlobal x r₁ p₁ := Finset.notMem_erase q₁ _
    have hq1_c : q₁ ∈ corners r₁ (x - 4 + (p₂.col.val : ℤ)) := by
      rw [← hcolv, mem_corners]
      dsimp only [q₁]
      have := p₁.gap.1.isLt; have := p₁.gap.2.isLt; omega
    have hq1_not2 : q₁ ∉ toGlobal x r₁ p₂ := h ▸ hq1_not
    have hqeq : q₁ = q₂ := by
      by_contra hne
      exact hq1_not2 (Finset.mem_erase.mpr ⟨hne, hq1_c⟩)
    simp only [q₁, q₂, hcolv, Prod.mk.injEq] at hqeq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  cases p₁; cases p₂
  simp only at hcol hgap
  subst hcol; subst hgap
  exact ⟨rfl, rfl⟩

theorem toGlobal_disjoint_iff (x r : ℤ) (p₁ p₂ : SPlacement) :
    Disjoint (toGlobal x r p₁) (toGlobal x r p₂) ↔ Disjoint p₁.cells p₂.cells := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h ⟨dr, k⟩ h1 h2
    exact h ((collarCell_mem_toGlobal_iff x r p₁ dr k).mpr h1)
      ((collarCell_mem_toGlobal_iff x r p₂ dr k).mpr h2)
  · intro h q h1 h2
    rcases (mem_toGlobal_exists x r p₁ q).mp h1 with ⟨k, hk1, rfl⟩ | ⟨k, hk1, rfl⟩
    · have hk2 := (mem_toGlobal_row0 x r p₂ k).mp h2
      exact h ((LTrominoOrthoconvexSeam.mem_cells p₁ (0, k)).mpr hk1)
        ((LTrominoOrthoconvexSeam.mem_cells p₂ (0, k)).mpr hk2)
    · have hk2 := (mem_toGlobal_row1 x r p₂ k).mp h2
      exact h ((LTrominoOrthoconvexSeam.mem_cells p₁ (1, k)).mpr hk1)
        ((LTrominoOrthoconvexSeam.mem_cells p₂ (1, k)).mpr hk2)

theorem toGlobal_crossesSeam_iff (x r : ℤ) (p : SPlacement) :
    CrossesSeam x (toGlobal x r p) ↔ p.col = 3 := by
  have hrc := isL_rows_cols (toGlobal_isL x r p) (toGlobal_sub_corners x r p)
  obtain ⟨hb, -, -, ⟨p₁, hp1, hpc1⟩, ⟨p₂, hp2, hpc2⟩⟩ := hrc
  constructor
  · rintro ⟨⟨a, ha, ha2⟩, ⟨b, hb', hb2⟩⟩
    have ha' := (hb a ha).2
    have hb'' := (hb b hb').2
    exact Fin.ext (by omega)
  · intro hcol
    have hv : p.col.val = 3 := congrArg Fin.val hcol
    exact ⟨⟨p₁, hp1, by omega⟩, ⟨p₂, hp2, by omega⟩⟩

theorem toGlobal_surj {x : ℤ} {P : Finset Cell} (hL : IsL P)
    (hcols : ∀ q ∈ P, x - 4 ≤ q.2 ∧ q.2 ≤ x + 3) :
    ∃ p : SPlacement, toGlobal x (minRow P) p = P := by
  obtain ⟨r, c, q, hqc, hPeq⟩ := hL
  have hsub : P ⊆ corners r c := hPeq ▸ Finset.erase_subset q (corners r c)
  have hmin : minRow P = r := minRow_of_sub_corners ⟨r, c, q, hqc, hPeq⟩ hsub
  obtain ⟨-, -, -, ⟨p₁, hp1, hpc1⟩, ⟨p₂, hp2, hpc2⟩⟩ :=
    isL_rows_cols ⟨r, c, q, hqc, hPeq⟩ hsub
  have hc1 := hcols p₁ hp1
  have hc2 := hcols p₂ hp2
  have hq4 := mem_corners.mp hqc
  let col : Fin 7 := ⟨(c - (x - 4)).toNat, by omega⟩
  let g1 : Fin 2 := ⟨(q.1 - r).toNat, by omega⟩
  let g2 : Fin 2 := ⟨(q.2 - c).toNat, by omega⟩
  refine ⟨⟨col, (g1, g2)⟩, ?_⟩
  rw [hmin, hPeq, toGlobal]
  dsimp only
  have hce : x - 4 + (col.val : ℤ) = c := by simp only [col]; omega
  have hqe : (r + (g1.val : ℤ), c + (g2.val : ℤ)) = q :=
    Prod.ext (by simp only [g1]; omega) (by simp only [g2]; omega)
  rw [hce, hqe]

/-! ### Exterior tiles touch only sites 0 or 7 -/

theorem exterior_tile_only_ends {x r : ℤ} {P : Finset Cell} (hL : IsL P)
    (hext : ¬ ∀ q ∈ P, x - 4 ≤ q.2 ∧ q.2 ≤ x + 3) {k : Fin 8}
    (hk : collarCell x r k ∈ P) : k = 0 ∨ k = 7 := by
  obtain ⟨r₀, c₀, q₀, _, rfl⟩ := hL
  have hsub : (corners r₀ c₀).erase q₀ ⊆ corners r₀ c₀ := Finset.erase_subset _ _
  have ⟨q, hqP, hqout⟩ : ∃ q ∈ (corners r₀ c₀).erase q₀, ¬ (x - 4 ≤ q.2 ∧ q.2 ≤ x + 3) := by
    by_contra h
    exact hext fun q hq => by
      by_contra hbad
      exact h ⟨q, hq, hbad⟩
  have hq2 := (mem_corners.mp (hsub hqP)).2
  have hk2 := (mem_corners.mp (hsub hk)).2
  simp only [collarCell] at hk2
  have hklt := k.isLt
  by_cases h0 : k.val = 0
  · exact Or.inl (Fin.ext h0)
  · right
    exact Fin.ext (by omega)

/-! ### Words of shapes and `along` composition -/

/-- The word of `n` consecutive shapes starting at row `r`. -/
def shapeWord (f : ℤ → SShape) (r : ℤ) : ℕ → List SShape
  | 0 => []
  | n + 1 => f r :: shapeWord f (r + 1) n

theorem shapeWord_length (f : ℤ → SShape) : ∀ (n : ℕ) (r : ℤ), (shapeWord f r n).length = n
  | 0, _ => rfl
  | n + 1, r => by simp [shapeWord, shapeWord_length f n (r + 1)]

theorem shapeWord_append (f : ℤ → SShape) :
    ∀ (n m : ℕ) (r : ℤ), shapeWord f r (n + m) = shapeWord f r n ++ shapeWord f (r + n) m
  | 0, m, r => by simp [shapeWord]
  | n + 1, m, r => by
    have h1 : n + 1 + m = (n + m) + 1 := by omega
    rw [h1, shapeWord, shapeWord, List.cons_append, shapeWord_append f n m (r + 1)]
    have h2 : r + 1 + (n : ℤ) = r + ((n + 1 : ℕ) : ℤ) := by omega
    rw [h2]

theorem along_append (Q : SShape → SProfile → SProfile → Prop) :
    ∀ (w₁ w₂ : List SShape) (u v : SProfile),
      LTrominoOrthoconvexSeam.along Q (w₁ ++ w₂) u v ↔
        Relation.Comp (LTrominoOrthoconvexSeam.along Q w₁)
          (LTrominoOrthoconvexSeam.along Q w₂) u v
  | [], w₂, u, v => by
    simp only [List.nil_append, LTrominoOrthoconvexSeam.along, Relation.Comp]
    exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | m :: w₁, w₂, u, v => by
    simp only [List.cons_append, LTrominoOrthoconvexSeam.along, Relation.Comp]
    constructor
    · rintro ⟨z, hmz, hrest⟩
      obtain ⟨w, h1, h2⟩ := (along_append Q w₁ w₂ z v).mp hrest
      exact ⟨w, ⟨z, hmz, h1⟩, h2⟩
    · rintro ⟨w, ⟨z, hmz, h1⟩, h2⟩
      exact ⟨z, hmz, (along_append Q w₁ w₂ z v).mpr ⟨w, h1, h2⟩⟩

theorem along_of_steps (Q : SShape → SProfile → SProfile → Prop) (f : ℤ → SShape)
    (u : ℤ → SProfile) :
    ∀ (n : ℕ) (r : ℤ),
      (∀ j : ℕ, j < n → Q (f (r + j)) (u (r + j)) (u (r + j + 1))) →
      LTrominoOrthoconvexSeam.along Q (shapeWord f r n) (u r) (u (r + n))
  | 0, r, _ => by simp [shapeWord, LTrominoOrthoconvexSeam.along]
  | n + 1, r, h => by
    simp only [shapeWord, LTrominoOrthoconvexSeam.along, Relation.Comp]
    refine ⟨u (r + 1), by simpa using h 0 (by omega), ?_⟩
    have htail := along_of_steps Q f u n (r + 1) (fun j hj => by
      have hj' := h (j + 1) (by omega)
      have e1 : r + ((j + 1 : ℕ) : ℤ) = r + 1 + (j : ℤ) := by omega
      rwa [e1] at hj')
    have e3 : r + 1 + (n : ℤ) = r + ((n + 1 : ℕ) : ℤ) := by omega
    rwa [e3] at htail

/-! ### Exact band union algebra and realizing a path -/

/-- The collar cells available on rows `r .. r + n - 1` according to shape function `f`. -/
def collarBand (x : ℤ) (f : ℤ → SShape) (r : ℤ) (n : ℕ) : Finset Cell :=
  (Finset.range n).biUnion fun j => (f (r + j)).sites.image (collarCell x (r + j))

theorem mem_collarBand {x : ℤ} {f : ℤ → SShape} {r : ℤ} {n : ℕ} {q : Cell} :
    q ∈ collarBand x f r n ↔
      ∃ j < n, ∃ k ∈ (f (r + j)).sites, q = collarCell x (r + j) k := by
  simp only [collarBand, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, k, hk, hq⟩
    exact ⟨j, hj, k, hk, hq.symm⟩
  · rintro ⟨j, hj, k, hk, hq⟩
    exact ⟨j, hj, k, hk, hq.symm⟩

theorem collarBand_succ (x : ℤ) (f : ℤ → SShape) (r : ℤ) (n : ℕ) :
    collarBand x f r (n + 1) =
      (f r).sites.image (collarCell x r) ∪ collarBand x f (r + 1) n := by
  ext q
  simp only [mem_collarBand, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, k, hk, rfl⟩
    cases j with
    | zero =>
      left
      exact ⟨k, by simpa using hk, by simp [collarCell]⟩
    | succ j' =>
      right
      have e : r + ((j' + 1 : ℕ) : ℤ) = r + 1 + (j' : ℤ) := by omega
      rw [e] at hk ⊢
      exact ⟨j', by omega, k, hk, rfl⟩
  · rintro (⟨k, hk, hq⟩ | ⟨j, hj, k, hk, hq⟩)
    · exact ⟨0, by omega, k, by simpa using hk, by simpa [collarCell] using hq.symm⟩
    · have e : r + ((j + 1 : ℕ) : ℤ) = r + 1 + (j : ℤ) := by omega
      exact ⟨j + 1, by omega, k, by rwa [e], by rwa [e]⟩

theorem collarBand_append (x : ℤ) (f : ℤ → SShape) :
    ∀ (n m : ℕ) (r : ℤ),
      collarBand x f r (n + m) = collarBand x f r n ∪ collarBand x f (r + n) m
  | 0, m, r => by simp [collarBand]
  | n + 1, m, r => by
    have h1 : n + 1 + m = (n + m) + 1 := by omega
    rw [h1, collarBand_succ, collarBand_succ, collarBand_append x f n m (r + 1),
      Finset.union_assoc]
    have e : r + 1 + (n : ℤ) = r + ((n + 1 : ℕ) : ℤ) := by omega
    rw [e]

private theorem finset_eq_of_union_disjoint {α : Type} [DecidableEq α] {A B C : Finset α}
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hu : A ∪ C = B ∪ C) : A = B := by
  ext a
  have h := congrArg (a ∈ ·) hu
  simp only [Finset.mem_union] at h
  by_cases ha : a ∈ C
  · exact iff_of_false (Finset.disjoint_right.mp hAC ha) (Finset.disjoint_right.mp hBC ha)
  · simpa [ha] using h

private theorem union_reassoc {α : Type} [DecidableEq α] (A B C : Finset α) :
    A ∪ B ∪ C = B ∪ (A ∪ C) := by
  rw [Finset.union_assoc, Finset.union_left_comm]

private theorem realize_one_row (x r : ℤ) (m : SShape) (u v : SProfile)
    (P : Finset SPlacement) (hF : LTrominoOrthoconvexSeam.Fills P m u v) :
    let σ := P.image (toGlobal x r)
    (∀ Q ∈ σ, IsL Q ∧ InCollar x r r Q) ∧
    (σ : Set (Finset Cell)).PairwiseDisjoint id ∧
    Disjoint (σ.sup id) (u.image (collarCell x r)) ∧
    σ.sup id ∪ u.image (collarCell x r) = m.sites.image (collarCell x r) ∪ v.image (collarCell x (r + 1)) ∧
    (∀ q ∈ σ.sup id, q.1 = r ∨ q.1 = r + 1) := by
  obtain ⟨hu, hPdisj, hrow0, hrow1⟩ := hF
  dsimp only
  have hsup : ∀ q : Cell, q ∈ (P.image (toGlobal x r)).sup id ↔
      (∃ k ∈ m.sites \ u, q = collarCell x r k) ∨ (∃ k ∈ v, q = collarCell x (r + 1) k) := by
    intro q
    rw [Finset.mem_sup]
    simp only [Finset.mem_image, id_eq]
    constructor
    · rintro ⟨Q, ⟨p, hp, rfl⟩, hq⟩
      rcases (mem_toGlobal_exists x r p q).mp hq with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · left
        exact ⟨k, hrow0 ▸ Finset.mem_biUnion.mpr ⟨p, hp, hk⟩, rfl⟩
      · right
        exact ⟨k, hrow1 ▸ Finset.mem_biUnion.mpr ⟨p, hp, hk⟩, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · rw [← hrow0, Finset.mem_biUnion] at hk
        obtain ⟨p, hp, hkp⟩ := hk
        exact ⟨toGlobal x r p, ⟨p, hp, rfl⟩, (mem_toGlobal_row0 x r p k).mpr hkp⟩
      · rw [← hrow1, Finset.mem_biUnion] at hk
        obtain ⟨p, hp, hkp⟩ := hk
        exact ⟨toGlobal x r p, ⟨p, hp, rfl⟩, (mem_toGlobal_row1 x r p k).mpr hkp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨toGlobal_isL x r p, toGlobal_inCollar_cols x r p,
      by rw [minRow_toGlobal], by rw [minRow_toGlobal]⟩
  · intro A hA B hB hne
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨p₁, hp1, rfl⟩ := hA
    obtain ⟨p₂, hp2, rfl⟩ := hB
    have hpne : p₁ ≠ p₂ := fun e => hne (congrArg (toGlobal x r) e)
    exact (toGlobal_disjoint_iff x r p₁ p₂).mpr (hPdisj hp1 hp2 hpne)
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq2
    rcases (hsup _).mp hq1 with ⟨k', hk', heq⟩ | ⟨k', _, heq⟩
    · obtain ⟨_, rfl⟩ := collarCell_inj heq
      exact (Finset.mem_sdiff.mp hk').2 hk
    · have := (collarCell_inj heq).1
      omega
  · ext q
    simp only [Finset.mem_union, hsup, Finset.mem_image]
    constructor
    · rintro ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
      · exact Or.inl ⟨k, (Finset.mem_sdiff.mp hk).1, rfl⟩
      · exact Or.inr ⟨k, hk, rfl⟩
      · exact Or.inl ⟨k, hu hk, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · by_cases hku : k ∈ u
        · exact Or.inr ⟨k, hku, rfl⟩
        · exact Or.inl (Or.inl ⟨k, Finset.mem_sdiff.mpr ⟨hk, hku⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
  · intro q hq
    rcases (hsup q).mp hq with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem realize_along (x : ℤ) (sealed : Bool) (f : ℤ → SShape) :
    ∀ (n : ℕ) (r : ℤ) (u v : SProfile),
      LTrominoOrthoconvexSeam.along
        (if sealed then LTrominoOrthoconvexSeam.S else LTrominoOrthoconvexSeam.T)
        (shapeWord f r n) u v →
      ∃ σ : Finset (Finset Cell),
        (∀ Q ∈ σ, IsL Q ∧ InCollar x r (r + n - 1) Q ∧ (sealed = true → ¬ CrossesSeam x Q)) ∧
        (σ : Set (Finset Cell)).PairwiseDisjoint id ∧
        Disjoint (σ.sup id) (u.image (collarCell x r)) ∧
        σ.sup id ∪ u.image (collarCell x r) =
          collarBand x f r n ∪ v.image (collarCell x (r + n)) ∧
        (∀ q ∈ σ.sup id, r ≤ q.1 ∧ q.1 ≤ r + n)
  | 0, r, u, v, h => by
    simp only [shapeWord, LTrominoOrthoconvexSeam.along] at h
    subst h
    refine ⟨∅, by simp, by simp, by simp, ?_, by simp⟩
    simp [collarBand]
  | n + 1, r, u, v, h => by
    simp only [shapeWord, LTrominoOrthoconvexSeam.along, Relation.Comp] at h
    obtain ⟨w, hstep, htail⟩ := h
    obtain ⟨P, hF, hPgood⟩ : ∃ P : Finset SPlacement,
        LTrominoOrthoconvexSeam.Fills P (f r) u w ∧ (sealed = true → ∀ p ∈ P, p.col ≠ 3) := by
      cases sealed
      · simp only [Bool.false_eq_true, ↓reduceIte, LTrominoOrthoconvexSeam.T] at hstep
        obtain ⟨P, hF⟩ := hstep
        exact ⟨P, hF, fun hc => Bool.noConfusion hc⟩
      · simp only [↓reduceIte, LTrominoOrthoconvexSeam.S] at hstep
        obtain ⟨P, hF, hS⟩ := hstep
        exact ⟨P, hF, fun _ => hS⟩
    obtain ⟨σt, hσt_prop, hσt_pd, hσt_disW, hσt_eq, hσt_rows⟩ :=
      realize_along x sealed f n (r + 1) w v htail
    let σ₀ : Finset (Finset Cell) := P.image (toGlobal x r)
    have h0 := realize_one_row x r (f r) u w P hF
    obtain ⟨h0_prop, h0_pd, h0_disU, h0_eq, h0_rows⟩ := h0
    have hsup_disj : Disjoint (σ₀.sup id) (σt.sup id) := by
      rw [Finset.disjoint_left]
      intro q hq0 hqt
      have hqt_row := (hσt_rows q hqt).1
      have hq0_row := h0_rows q hq0
      have hq_mem : q ∈ (f r).sites.image (collarCell x r) ∪ w.image (collarCell x (r + 1)) := by
        rw [← h0_eq]
        exact Finset.mem_union_left _ hq0
      rcases Finset.mem_union.mp hq_mem with hqr | hqw
      · obtain ⟨k, _, hqk⟩ := Finset.mem_image.mp hqr
        have : q.1 = r := by rw [← hqk]; rfl
        omega
      · exact Finset.disjoint_left.mp hσt_disW hqt hqw
    have hsup_union : (σ₀ ∪ σt).sup id = σ₀.sup id ∪ σt.sup id := Finset.sup_union
    refine ⟨σ₀ ∪ σt, ?_, ?_, ?_, ?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_union.mp hQ with hQ0 | hQt
      · obtain ⟨hL, hcols, hmin1, hmin2⟩ := h0_prop Q hQ0
        refine ⟨hL, ⟨hcols, by omega, by omega⟩, ?_⟩
        intro hs
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hQ0
        rw [toGlobal_crossesSeam_iff]
        exact hPgood hs p hp
      · obtain ⟨hL, ⟨hcols, hmin1, hmin2⟩, hnc⟩ := hσt_prop Q hQt
        exact ⟨hL, ⟨hcols, by omega, by omega⟩, hnc⟩
    · intro A hA B hB hne
      rw [Finset.mem_coe, Finset.mem_union] at hA hB
      rcases hA with hA0 | hAt <;> rcases hB with hB0 | hBt
      · exact h0_pd hA0 hB0 hne
      · exact hsup_disj.mono (Finset.le_sup (f := id) hA0) (Finset.le_sup (f := id) hBt)
      · exact (hsup_disj.mono (Finset.le_sup (f := id) hB0) (Finset.le_sup (f := id) hAt)).symm
      · exact hσt_pd hAt hBt hne
    · rw [hsup_union, Finset.disjoint_union_left]
      refine ⟨h0_disU, Finset.disjoint_left.mpr fun q hqt hqu => ?_⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hqu
      have := (hσt_rows _ hqt).1
      simp only [collarCell] at this
      omega
    · have er : r + 1 + (n : ℤ) = r + ((n + 1 : ℕ) : ℤ) := by omega
      rw [hsup_union, collarBand_succ, ← er]
      calc
        σ₀.sup id ∪ σt.sup id ∪ u.image (collarCell x r)
            = σt.sup id ∪ (σ₀.sup id ∪ u.image (collarCell x r)) := union_reassoc _ _ _
        _ = σt.sup id ∪ ((f r).sites.image (collarCell x r) ∪ w.image (collarCell x (r + 1))) := by
              rw [h0_eq]
        _ = (f r).sites.image (collarCell x r) ∪ (σt.sup id ∪ w.image (collarCell x (r + 1))) :=
              Finset.union_left_comm _ _ _
        _ = (f r).sites.image (collarCell x r) ∪
              (collarBand x f (r + 1) n ∪ v.image (collarCell x (r + 1 + n))) := by
              rw [hσt_eq]
        _ = (f r).sites.image (collarCell x r) ∪ collarBand x f (r + 1) n ∪
              v.image (collarCell x (r + 1 + n)) := (Finset.union_assoc _ _ _).symm
    · intro q hq
      rw [hsup_union, Finset.mem_union] at hq
      rcases hq with hq0 | hqt
      · have := h0_rows q hq0; omega
      · have := hσt_rows q hqt; omega

private theorem merge_realized {x r : ℤ} {f : ℤ → SShape} {n₁ n₂ : ℕ}
    {u w v : SProfile} {σ₁ σ₂ : Finset (Finset Cell)}
    (h1_pd : (σ₁ : Set (Finset Cell)).PairwiseDisjoint id)
    (h2_pd : (σ₂ : Set (Finset Cell)).PairwiseDisjoint id)
    (h1_disU : Disjoint (σ₁.sup id) (u.image (collarCell x r)))
    (h2_disW : Disjoint (σ₂.sup id) (w.image (collarCell x (r + n₁))))
    (h1_eq : σ₁.sup id ∪ u.image (collarCell x r) =
      collarBand x f r n₁ ∪ w.image (collarCell x (r + n₁)))
    (h2_eq : σ₂.sup id ∪ w.image (collarCell x (r + n₁)) =
      collarBand x f (r + n₁) n₂ ∪ v.image (collarCell x (r + n₁ + n₂)))
    (h2_rows : ∀ q ∈ σ₂.sup id, r + n₁ ≤ q.1 ∧ q.1 ≤ r + n₁ + n₂) :
    ((σ₁ ∪ σ₂ : Finset (Finset Cell)) : Set (Finset Cell)).PairwiseDisjoint id ∧
    Disjoint ((σ₁ ∪ σ₂).sup id) (u.image (collarCell x r)) ∧
    (σ₁ ∪ σ₂).sup id ∪ u.image (collarCell x r) =
      collarBand x f r (n₁ + n₂) ∪ v.image (collarCell x (r + (n₁ + n₂ : ℕ))) := by
  have hsup_disj : Disjoint (σ₁.sup id) (σ₂.sup id) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hq_mem : q ∈ collarBand x f r n₁ ∪ w.image (collarCell x (r + n₁)) := by
      rw [← h1_eq]
      exact Finset.mem_union_left _ hq1
    rcases Finset.mem_union.mp hq_mem with hqb | hqw
    · obtain ⟨j, hj, k, _, hqk⟩ := mem_collarBand.mp hqb
      have hr2 := (h2_rows q hq2).1
      rw [hqk] at hr2
      simp only [collarCell] at hr2
      omega
    · exact Finset.disjoint_left.mp h2_disW hq2 hqw
  have hsup_union : (σ₁ ∪ σ₂).sup id = σ₁.sup id ∪ σ₂.sup id := Finset.sup_union
  refine ⟨?_, ?_, ?_⟩
  · intro A hA B hB hne
    rw [Finset.mem_coe, Finset.mem_union] at hA hB
    rcases hA with hA1 | hA2 <;> rcases hB with hB1 | hB2
    · exact h1_pd hA1 hB1 hne
    · exact hsup_disj.mono (Finset.le_sup (f := id) hA1) (Finset.le_sup (f := id) hB2)
    · exact (hsup_disj.mono (Finset.le_sup (f := id) hB1) (Finset.le_sup (f := id) hA2)).symm
    · exact h2_pd hA2 hB2 hne
  · rw [hsup_union, Finset.disjoint_union_left]
    refine ⟨h1_disU, Finset.disjoint_left.mpr fun q hq2 hqu => ?_⟩
    by_cases hn1 : n₁ = 0
    · subst hn1
      have hqw : q ∈ w.image (collarCell x (r + (0 : ℕ))) := by
        have hq_mem : q ∈ collarBand x f r 0 ∪ w.image (collarCell x (r + (0 : ℕ))) := by
          rw [← h1_eq]
          exact Finset.mem_union_right _ hqu
        simpa [collarBand] using hq_mem
      exact Finset.disjoint_left.mp h2_disW hq2 hqw
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hqu
      have hr2 := (h2_rows _ hq2).1
      simp only [collarCell] at hr2
      omega
  · have er : r + (n₁ : ℤ) + (n₂ : ℤ) = r + ((n₁ + n₂ : ℕ) : ℤ) := by omega
    rw [hsup_union, collarBand_append, ← er]
    calc
      σ₁.sup id ∪ σ₂.sup id ∪ u.image (collarCell x r)
          = σ₂.sup id ∪ (σ₁.sup id ∪ u.image (collarCell x r)) := union_reassoc _ _ _
      _ = σ₂.sup id ∪ (collarBand x f r n₁ ∪ w.image (collarCell x (r + n₁))) := by
            rw [h1_eq]
      _ = collarBand x f r n₁ ∪ (σ₂.sup id ∪ w.image (collarCell x (r + n₁))) :=
            Finset.union_left_comm _ _ _
      _ = collarBand x f r n₁ ∪
            (collarBand x f (r + n₁) n₂ ∪ v.image (collarCell x (r + n₁ + n₂))) := by
            rw [h2_eq]
      _ = collarBand x f r n₁ ∪ collarBand x f (r + n₁) n₂ ∪
            v.image (collarCell x (r + n₁ + n₂)) := (Finset.union_assoc _ _ _).symm

/-! ### `collar_surgery` -/

def allSPlacements : Finset SPlacement :=
  (Finset.univ : Finset (Fin 7 × Fin 2 × Fin 2)).image fun y => ⟨y.1, y.2⟩

theorem mem_allSPlacements (p : SPlacement) : p ∈ allSPlacements := by
  rcases p with ⟨c, g⟩
  exact Finset.mem_image.mpr ⟨(c, g), Finset.mem_univ _, rfl⟩

theorem collar_surgery_proof (R : Finset Cell) (τ : Finset (Finset Cell))
    (hτ : IsTiling R τ) (x L U : ℤ) (hlen : L + 23 ≤ U)
    (hI : ∀ r : ℤ, L ≤ r → r ≤ U → CollarRow R x r) :
    ∃ τ' : Finset (Finset Cell), IsTiling R τ' ∧
      (∀ P : Finset Cell, (P ∈ τ ↔ P ∈ τ') ∨ InCollar x L U P) ∧
      ∀ P ∈ τ', InCollar x L U P → L + 12 ≤ minRow P → minRow P ≤ U - 12 →
        ¬ CrossesSeam x P := by
  classical
  obtain ⟨hτL, hτpd, hτsup⟩ := hτ
  let τ_ext : Finset (Finset Cell) :=
    τ.filter fun P => ¬ ∀ q ∈ P, x - 4 ≤ q.2 ∧ q.2 ≤ x + 3
  let τ_out : Finset (Finset Cell) := τ.filter fun P => ¬ InCollar x L U P
  let τ_in : Finset (Finset Cell) := τ.filter fun P => InCollar x L U P
  let rowShape : ℤ → SShape := fun r =>
    if ∃ P ∈ τ_ext, collarCell x r 0 ∈ P then
      if ∃ P ∈ τ_ext, collarCell x r 7 ∈ P then .noEnds else .noFirst
    else
      if ∃ P ∈ τ_ext, collarCell x r 7 ∈ P then .noLast else .full
  have hsites : ∀ (r : ℤ) (k : Fin 8),
      k ∈ (rowShape r).sites ↔ ¬ ∃ P ∈ τ_ext, collarCell x r k ∈ P := by
    intro r k
    dsimp only [rowShape]
    by_cases h0 : ∃ P ∈ τ_ext, collarCell x r 0 ∈ P <;>
      by_cases h7 : ∃ P ∈ τ_ext, collarCell x r 7 ∈ P
    · rw [ite_eq_left h0, ite_eq_left h7]
      simp only [LTrominoOrthoconvexSeam.Shape.sites, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hk7, hk0⟩ ⟨P, hP, hq⟩
        have hPmem := (Finset.mem_filter.mp hP).1
        have hPext := (Finset.mem_filter.mp hP).2
        rcases exterior_tile_only_ends (hτL P hPmem) hPext hq with rfl | rfl
        · exact hk0 rfl
        · exact hk7 rfl
      · intro hnot
        exact ⟨fun e => hnot (e ▸ h7), fun e => hnot (e ▸ h0)⟩
    · rw [ite_eq_left h0, ite_eq_right h7]
      simp only [LTrominoOrthoconvexSeam.Shape.sites, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hk0 ⟨P, hP, hq⟩
        have hPmem := (Finset.mem_filter.mp hP).1
        have hPext := (Finset.mem_filter.mp hP).2
        rcases exterior_tile_only_ends (hτL P hPmem) hPext hq with rfl | rfl
        · exact hk0 rfl
        · exact h7 ⟨P, hP, hq⟩
      · intro hnot e
        exact hnot (e ▸ h0)
    · rw [ite_eq_right h0, ite_eq_left h7]
      simp only [LTrominoOrthoconvexSeam.Shape.sites, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hk7 ⟨P, hP, hq⟩
        have hPmem := (Finset.mem_filter.mp hP).1
        have hPext := (Finset.mem_filter.mp hP).2
        rcases exterior_tile_only_ends (hτL P hPmem) hPext hq with rfl | rfl
        · exact h0 ⟨P, hP, hq⟩
        · exact hk7 rfl
      · intro hnot e
        exact hnot (e ▸ h7)
    · rw [ite_eq_right h0, ite_eq_right h7]
      simp only [LTrominoOrthoconvexSeam.Shape.sites, Finset.mem_univ, true_iff]
      rintro ⟨P, hP, hq⟩
      have hPmem := (Finset.mem_filter.mp hP).1
      have hPext := (Finset.mem_filter.mp hP).2
      rcases exterior_tile_only_ends (hτL P hPmem) hPext hq with rfl | rfl
      · exact h0 ⟨P, hP, hq⟩
      · exact h7 ⟨P, hP, hq⟩
  let u : ℤ → SProfile := fun r =>
    Finset.univ.filter fun k : Fin 8 =>
      ∃ P ∈ τ, (∀ q ∈ P, x - 4 ≤ q.2 ∧ q.2 ≤ x + 3) ∧ minRow P = r - 1 ∧ collarCell x r k ∈ P
  have hmem_u : ∀ (r : ℤ) (k : Fin 8), k ∈ u r ↔
      ∃ P ∈ τ, (∀ q ∈ P, x - 4 ≤ q.2 ∧ q.2 ≤ x + 3) ∧ minRow P = r - 1 ∧ collarCell x r k ∈ P := by
    intro r k
    simp [u]
  have hTstep : ∀ r : ℤ, L ≤ r → r ≤ U → LTrominoOrthoconvexSeam.T (rowShape r) (u r) (u (r + 1)) := by
    intro r hrL hrU
    let Pr : Finset SPlacement := allSPlacements.filter fun p => toGlobal x r p ∈ τ
    refine ⟨Pr, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hsites]
      obtain ⟨P, hP, hPcols, _, hqP⟩ := (hmem_u r k).mp hk
      rintro ⟨Q, hQ, hqQ⟩
      have hQmem := (Finset.mem_filter.mp hQ).1
      have hQext := (Finset.mem_filter.mp hQ).2
      have hne : P ≠ Q := fun e => hQext (e ▸ hPcols)
      exact Finset.disjoint_left.mp (hτpd hP hQmem hne) hqP hqQ
    · intro p₁ hp₁ p₂ hp₂ hne
      have h1 : toGlobal x r p₁ ∈ τ := (Finset.mem_filter.mp hp₁).2
      have h2 : toGlobal x r p₂ ∈ τ := (Finset.mem_filter.mp hp₂).2
      have hneG : toGlobal x r p₁ ≠ toGlobal x r p₂ := fun e => hne (toGlobal_inj e).2
      exact (toGlobal_disjoint_iff x r p₁ p₂).mp (hτpd h1 h2 hneG)
    · ext k
      rw [Finset.mem_biUnion, Finset.mem_sdiff, hsites, hmem_u]
      constructor
      · rintro ⟨p, hp, hkp⟩
        have hpmem : toGlobal x r p ∈ τ := (Finset.mem_filter.mp hp).2
        have hq : collarCell x r k ∈ toGlobal x r p := (mem_toGlobal_row0 x r p k).mpr hkp
        refine ⟨?_, ?_⟩
        · rintro ⟨Q, hQ, hqQ⟩
          have hQmem := (Finset.mem_filter.mp hQ).1
          have hQext := (Finset.mem_filter.mp hQ).2
          have hne : toGlobal x r p ≠ Q := fun e => hQext (e ▸ toGlobal_inCollar_cols x r p)
          exact Finset.disjoint_left.mp (hτpd hpmem hQmem hne) hq hqQ
        · rintro ⟨Q, hQ, _, hQmin, hqQ⟩
          have hne : toGlobal x r p ≠ Q := by
            intro e
            have := minRow_toGlobal x r p
            rw [e] at this
            omega
          exact Finset.disjoint_left.mp (hτpd hpmem hQ hne) hq hqQ
      · rintro ⟨hnotext, hnotu⟩
        have hcellR : collarCell x r k ∈ R := by
          have hklt := k.isLt
          exact hI r hrL hrU (x - 4 + (k.val : ℤ)) (by omega) (by omega)
        rw [← hτsup, Finset.mem_sup] at hcellR
        obtain ⟨P, hP, hqP⟩ := hcellR
        have hPcols : ∀ q ∈ P, x - 4 ≤ q.2 ∧ q.2 ≤ x + 3 := by
          by_contra hbad
          exact hnotext ⟨P, Finset.mem_filter.mpr ⟨hP, hbad⟩, hqP⟩
        have hProw : r = minRow P ∨ r = minRow P + 1 := by
          obtain ⟨r₀, c₀, _, _, hPeq⟩ := hτL P hP
          have hsub : P ⊆ corners r₀ c₀ := hPeq ▸ Finset.erase_subset _ _
          have hm := minRow_of_sub_corners (hτL P hP) hsub
          have hr' := (mem_corners.mp (hsub hqP)).1
          simp only [collarCell] at hr'
          omega
        have hPmin : minRow P = r := by
          rcases hProw with h1 | h2
          · exact h1.symm
          · exact absurd ⟨P, hP, hPcols, by omega, hqP⟩ hnotu
        obtain ⟨p, hp⟩ := toGlobal_surj (hτL P hP) hPcols
        rw [hPmin] at hp
        refine ⟨p, Finset.mem_filter.mpr ⟨mem_allSPlacements p, hp.symm ▸ hP⟩, ?_⟩
        exact (mem_toGlobal_row0 x r p k).mp (hp.symm ▸ hqP)
    · ext k
      rw [Finset.mem_biUnion, hmem_u]
      constructor
      · rintro ⟨p, hp, hkp⟩
        exact ⟨toGlobal x r p, (Finset.mem_filter.mp hp).2, toGlobal_inCollar_cols x r p,
          by rw [minRow_toGlobal]; omega, (mem_toGlobal_row1 x r p k).mpr hkp⟩
      · rintro ⟨P, hP, hPcols, hPmin, hqP⟩
        have hminr : minRow P = r := by omega
        obtain ⟨p, hp⟩ := toGlobal_surj (hτL P hP) hPcols
        rw [hminr] at hp
        refine ⟨p, Finset.mem_filter.mpr ⟨mem_allSPlacements p, hp.symm ▸ hP⟩, ?_⟩
        exact (mem_toGlobal_row1 x r p k).mp (hp.symm ▸ hqP)
  have hτin_disU : Disjoint (τ_in.sup id) ((u L).image (collarCell x L)) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_sup] at hq1
    obtain ⟨P, hP, hqP⟩ := hq1
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq2
    obtain ⟨Q, hQ, _, hQmin, hqQ⟩ := (hmem_u L k).mp hk
    have hPmem := (Finset.mem_filter.mp hP).1
    obtain ⟨_, hPminL, _⟩ := (Finset.mem_filter.mp hP).2
    have hne : P ≠ Q := by
      intro e
      rw [e] at hPminL
      omega
    exact Finset.disjoint_left.mp (hτpd hPmem hQ hne) hqP hqQ
  let N : ℕ := (U - L + 1).toNat
  have hNge : 24 ≤ N := by simp only [N]; omega
  have hLN : L + (N : ℤ) = U + 1 := by simp only [N]; omega
  have hτin_eq : τ_in.sup id ∪ (u L).image (collarCell x L) =
      collarBand x rowShape L N ∪ (u (L + N)).image (collarCell x (L + N)) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_sup, id_eq, Finset.mem_image, mem_collarBand]
    constructor
    · rintro (⟨P, hP, hqP⟩ | ⟨k, hk, rfl⟩)
      · have hPmem := (Finset.mem_filter.mp hP).1
        obtain ⟨hPcols, hPminL, hPminU⟩ := (Finset.mem_filter.mp hP).2
        have hqcols := hPcols q hqP
        have hqrow : q.1 = minRow P ∨ q.1 = minRow P + 1 := by
          obtain ⟨r₀, c₀, _, _, hPeq⟩ := hτL P hPmem
          have hsub : P ⊆ corners r₀ c₀ := hPeq ▸ Finset.erase_subset _ _
          have hm := minRow_of_sub_corners (hτL P hPmem) hsub
          have hr' := (mem_corners.mp (hsub hqP)).1
          omega
        let k : Fin 8 := ⟨(q.2 - (x - 4)).toNat, by omega⟩
        have hqe : q = collarCell x q.1 k := Prod.ext rfl (by simp only [collarCell, k]; omega)
        by_cases htop : q.1 ≤ U
        · left
          refine ⟨(q.1 - L).toNat, by simp only [N]; omega, k, ?_, ?_⟩
          · have er : L + ((q.1 - L).toNat : ℤ) = q.1 := by omega
            rw [er, hsites]
            rintro ⟨Q, hQ, hqQ⟩
            have hQmem := (Finset.mem_filter.mp hQ).1
            have hQext := (Finset.mem_filter.mp hQ).2
            have hne : P ≠ Q := fun e => hQext (e ▸ hPcols)
            exact Finset.disjoint_left.mp (hτpd hPmem hQmem hne) hqP (hqe.symm ▸ hqQ)
          · have er : L + ((q.1 - L).toNat : ℤ) = q.1 := by omega
            rw [er]
            exact hqe
        · right
          have hqU1 : q.1 = U + 1 := by omega
          refine ⟨k, ?_, ?_⟩
          · rw [hLN, hmem_u]
            exact ⟨P, hPmem, hPcols, by omega, hqU1 ▸ (hqe ▸ hqP)⟩
          · rw [hLN, ← hqU1]
            exact hqe.symm
      · left
        refine ⟨0, by omega, k, ?_, by simp [collarCell]⟩
        simp only [Nat.cast_zero, add_zero, hsites]
        obtain ⟨P, hP, hPcols, _, hqP⟩ := (hmem_u L k).mp hk
        rintro ⟨Q, hQ, hqQ⟩
        have hQmem := (Finset.mem_filter.mp hQ).1
        have hQext := (Finset.mem_filter.mp hQ).2
        have hne : P ≠ Q := fun e => hQext (e ▸ hPcols)
        exact Finset.disjoint_left.mp (hτpd hP hQmem hne) hqP hqQ
    · rintro (⟨j, hj, k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · have hjLU : L ≤ L + (j : ℤ) ∧ L + (j : ℤ) ≤ U := by simp only [N] at hj; omega
        have hcellR : collarCell x (L + j) k ∈ R := by
          have hklt := k.isLt
          exact hI (L + j) hjLU.1 hjLU.2 (x - 4 + (k.val : ℤ)) (by omega) (by omega)
        rw [← hτsup, Finset.mem_sup] at hcellR
        obtain ⟨P, hP, hqP⟩ := hcellR
        have hPcols : ∀ q' ∈ P, x - 4 ≤ q'.2 ∧ q'.2 ≤ x + 3 := by
          by_contra hbad
          exact ((hsites _ k).mp hk) ⟨P, Finset.mem_filter.mpr ⟨hP, hbad⟩, hqP⟩
        have hProw : L + (j : ℤ) = minRow P ∨ L + (j : ℤ) = minRow P + 1 := by
          obtain ⟨r₀, c₀, _, _, hPeq⟩ := hτL P hP
          have hsub : P ⊆ corners r₀ c₀ := hPeq ▸ Finset.erase_subset _ _
          have hm := minRow_of_sub_corners (hτL P hP) hsub
          have hr' := (mem_corners.mp (hsub hqP)).1
          simp only [collarCell] at hr'
          omega
        by_cases hminL : L ≤ minRow P
        · left
          exact ⟨P, Finset.mem_filter.mpr ⟨hP, hPcols, hminL, by omega⟩, hqP⟩
        · right
          have hj0 : j = 0 := by omega
          subst hj0
          refine ⟨k, (hmem_u L k).mpr ⟨P, hP, hPcols, by omega, by simpa using hqP⟩, by simp⟩
      · left
        rw [hLN, hmem_u] at hk
        obtain ⟨P, hP, hPcols, hPmin, hqP⟩ := hk
        refine ⟨P, Finset.mem_filter.mpr ⟨hP, hPcols, by omega, by omega⟩, ?_⟩
        rwa [hLN]
  let mid : ℕ := N - 24
  let a := shapeWord rowShape L 12
  let b := shapeWord rowShape (L + 12) mid
  let c := shapeWord rowShape (L + (12 + mid : ℕ)) 12
  have halong : LTrominoOrthoconvexSeam.along LTrominoOrthoconvexSeam.T
      (shapeWord rowShape L N) (u L) (u (L + N)) :=
    along_of_steps LTrominoOrthoconvexSeam.T rowShape u N L fun j hj =>
      hTstep (L + j) (by omega) (by simp only [N] at hj; omega)
  have hsplit : shapeWord rowShape L N = (a ++ b) ++ c := by
    have hNeq : N = (12 + mid) + 12 := by omega
    rw [hNeq, shapeWord_append, shapeWord_append]
    rfl
  have halong' : Relation.Comp
      (Relation.Comp (LTrominoOrthoconvexSeam.along LTrominoOrthoconvexSeam.T a)
        (LTrominoOrthoconvexSeam.along LTrominoOrthoconvexSeam.T b))
      (LTrominoOrthoconvexSeam.along LTrominoOrthoconvexSeam.T c) (u L) (u (L + N)) := by
    rw [hsplit, along_append] at halong
    obtain ⟨w, hab, hc⟩ := halong
    exact ⟨w, (along_append _ a b (u L) w).mp hab, hc⟩
  have hseam := LTrominoOrthoconvexSeam.seam a b c
    (shapeWord_length rowShape 12 L)
    (shapeWord_length rowShape 12 (L + (12 + mid : ℕ)))
  have hsealed : Relation.Comp
      (Relation.Comp (LTrominoOrthoconvexSeam.along LTrominoOrthoconvexSeam.T a)
        (LTrominoOrthoconvexSeam.along LTrominoOrthoconvexSeam.S b))
      (LTrominoOrthoconvexSeam.along LTrominoOrthoconvexSeam.T c) (u L) (u (L + N)) := by
    have := congrFun (congrFun hseam (u L)) (u (L + N))
    exact this.mp halong'
  obtain ⟨v₂, ⟨v₁, ha_path, hb_path⟩, hc_path⟩ := hsealed
  obtain ⟨σa, ha_prop, ha_pd, ha_disU, ha_eq, _⟩ :=
    realize_along x false rowShape 12 L (u L) v₁ ha_path
  obtain ⟨σb, hb_prop, hb_pd, hb_disV1, hb_eq, hb_rows⟩ :=
    realize_along x true rowShape mid (L + 12) v₁ v₂ hb_path
  obtain ⟨σc, hc_prop, hc_pd, hc_disV2, hc_eq, hc_rows⟩ :=
    realize_along x false rowShape 12 (L + (12 + mid : ℕ)) v₂ (u (L + N)) hc_path
  obtain ⟨hab_pd, hab_disU, hab_eq⟩ :=
    merge_realized ha_pd hb_pd ha_disU hb_disV1 ha_eq hb_eq hb_rows
  obtain ⟨habc_pd, habc_disU, habc_eq⟩ :=
    merge_realized hab_pd hc_pd hab_disU hc_disV2 hab_eq hc_eq hc_rows
  let τ'_in : Finset (Finset Cell) := (σa ∪ σb) ∪ σc
  have hNsum : (12 + mid) + 12 = N := by omega
  have hτ'_in_eq : τ'_in.sup id ∪ (u L).image (collarCell x L) =
      collarBand x rowShape L N ∪ (u (L + N)).image (collarCell x (L + N)) := by
    simpa [τ'_in, hNsum] using habc_eq
  have hsup_eq : τ'_in.sup id = τ_in.sup id :=
    finset_eq_of_union_disjoint habc_disU hτin_disU (hτ'_in_eq.trans hτin_eq.symm)
  have hout_in_disj : Disjoint (τ_out.sup id) (τ_in.sup id) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_sup] at hq1 hq2
    obtain ⟨A, hA, hqA⟩ := hq1
    obtain ⟨B, hB, hqB⟩ := hq2
    have hne : A ≠ B := fun e => (Finset.mem_filter.mp hA).2 (e ▸ (Finset.mem_filter.mp hB).2)
    exact Finset.disjoint_left.mp (hτpd (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hne)
      hqA hqB
  have hout_new_disj : Disjoint (τ_out.sup id) (τ'_in.sup id) := hsup_eq ▸ hout_in_disj
  have hτ_part : τ_out ∪ τ_in = τ := by
    ext P
    simp only [τ_out, τ_in, Finset.mem_union, Finset.mem_filter]
    by_cases h : InCollar x L U P <;> simp [h]
  have hτ'_in_prop : ∀ P ∈ τ'_in, IsL P ∧ InCollar x L U P ∧
      (L + 12 ≤ minRow P → minRow P ≤ U - 12 → ¬ CrossesSeam x P) := by
    intro P hP
    rcases Finset.mem_union.mp hP with hPab | hPc
    · rcases Finset.mem_union.mp hPab with hPa | hPb
      · obtain ⟨hL, ⟨hcols, hm1, hm2⟩, _⟩ := ha_prop P hPa
        exact ⟨hL, ⟨hcols, by omega, by omega⟩, fun h1 _ => by omega⟩
      · obtain ⟨hL, ⟨hcols, hm1, hm2⟩, hnc⟩ := hb_prop P hPb
        exact ⟨hL, ⟨hcols, by omega, by omega⟩, fun _ _ => hnc rfl⟩
    · obtain ⟨hL, ⟨hcols, hm1, hm2⟩, _⟩ := hc_prop P hPc
      exact ⟨hL, ⟨hcols, by omega, by omega⟩, fun _ h2 => by omega⟩
  refine ⟨τ_out ∪ τ'_in, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro P hP
      rcases Finset.mem_union.mp hP with hPo | hPi
      · exact hτL P (Finset.mem_filter.mp hPo).1
      · exact (hτ'_in_prop P hPi).1
    · intro A hA B hB hne
      rw [Finset.mem_coe, Finset.mem_union] at hA hB
      rcases hA with hAo | hAi <;> rcases hB with hBo | hBi
      · exact hτpd (Finset.mem_filter.mp hAo).1 (Finset.mem_filter.mp hBo).1 hne
      · exact hout_new_disj.mono (Finset.le_sup (f := id) hAo) (Finset.le_sup (f := id) hBi)
      · exact (hout_new_disj.mono (Finset.le_sup (f := id) hBo) (Finset.le_sup (f := id) hAi)).symm
      · exact habc_pd hAi hBi hne
    · rw [Finset.sup_union, hsup_eq, ← Finset.sup_union, hτ_part, hτsup]
  · intro P
    by_cases hin : InCollar x L U P
    · exact Or.inr hin
    · left
      simp only [Finset.mem_union, τ_out, Finset.mem_filter]
      constructor
      · intro hP
        exact Or.inl ⟨hP, hin⟩
      · rintro (⟨hP, _⟩ | hPi)
        · exact hP
        · exact absurd (hτ'_in_prop P hPi).2.1 hin
  · intro P hP hin hm1 hm2
    rcases Finset.mem_union.mp hP with hPo | hPi
    · exact absurd hin (Finset.mem_filter.mp hPo).2
    · exact (hτ'_in_prop P hPi).2.2 hm1 hm2

/-! ### `surgery` and `surgery_G` -/

private theorem exists_maximal_collar_run (R : Finset Cell) (x r : ℤ)
    (h26 : ∀ s : ℤ, r - 13 ≤ s → s ≤ r + 12 → CollarRow R x s) :
    ∃ L U : ℤ, L ≤ r - 13 ∧ r + 12 ≤ U ∧
      (∀ s : ℤ, L ≤ s → s ≤ U → CollarRow R x s) ∧
      ¬ CollarRow R x (L - 1) ∧ ¬ CollarRow R x (U + 1) := by
  classical
  have hR_bdd : ∃ M : ℕ, ∀ p ∈ R, p.1.natAbs ≤ M := by
    by_cases hne : R.Nonempty
    · exact ⟨(R.image fun p => p.1.natAbs).max' (hne.image _), fun p hp =>
        Finset.le_max' (R.image fun p => p.1.natAbs) p.1.natAbs (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩
    · exact ⟨0, fun p hp => absurd ⟨p, hp⟩ hne⟩
  obtain ⟨M, hM⟩ := hR_bdd
  have hnot_collar : ∀ s : ℤ, (M : ℤ) < s ∨ s < -(M : ℤ) → ¬ CollarRow R x s := by
    intro s hs hC
    have hmem : (s, x - 4) ∈ R := hC (x - 4) (by omega) (by omega)
    have hle := hM (s, x - 4) hmem
    omega
  have hex_low : ∀ k : ℕ, ∀ a : ℤ,
      (∀ s : ℤ, a ≤ s → s ≤ r + 12 → CollarRow R x s) →
      (a - -(M : ℤ) ≤ k) →
      ∃ L : ℤ, L ≤ a ∧ (∀ s : ℤ, L ≤ s → s ≤ r + 12 → CollarRow R x s) ∧
        ¬ CollarRow R x (L - 1) := by
    intro k
    induction k with
    | zero =>
      intro a ha hle
      refine ⟨a, le_refl _, ha, ?_⟩
      exact hnot_collar (a - 1) (Or.inr (by omega))
    | succ k ih =>
      intro a ha hle
      by_cases hprev : CollarRow R x (a - 1)
      · obtain ⟨L, hLa, hLall, hLnot⟩ := ih (a - 1) (fun s hs1 hs2 => by
          by_cases heq : s = a - 1
          · exact heq ▸ hprev
          · exact ha s (by omega) hs2) (by omega)
        exact ⟨L, by omega, hLall, hLnot⟩
      · exact ⟨a, le_refl _, ha, hprev⟩
  obtain ⟨L, hLle, hLall, hLnot⟩ :=
    hex_low ((r - 13 - -(M : ℤ)).toNat + 1) (r - 13) h26 (by omega)
  have hex_high : ∀ k : ℕ, ∀ b : ℤ,
      (∀ s : ℤ, L ≤ s → s ≤ b → CollarRow R x s) →
      ((M : ℤ) - b ≤ k) →
      ∃ U : ℤ, b ≤ U ∧ (∀ s : ℤ, L ≤ s → s ≤ U → CollarRow R x s) ∧
        ¬ CollarRow R x (U + 1) := by
    intro k
    induction k with
    | zero =>
      intro b hb hle
      refine ⟨b, le_refl _, hb, ?_⟩
      exact hnot_collar (b + 1) (Or.inl (by omega))
    | succ k ih =>
      intro b hb hle
      by_cases hnext : CollarRow R x (b + 1)
      · obtain ⟨U, hUb, hUall, hUnot⟩ := ih (b + 1) (fun s hs1 hs2 => by
          by_cases heq : s = b + 1
          · exact heq ▸ hnext
          · exact hb s hs1 (by omega)) (by omega)
        exact ⟨U, by omega, hUall, hUnot⟩
      · exact ⟨b, le_refl _, hb, hnext⟩
  obtain ⟨U, hUge, hUall, hUnot⟩ :=
    hex_high (((M : ℤ) - (r + 12)).toNat + 1) (r + 12) hLall (by omega)
  exact ⟨L, U, hLle, hUge, hUall, hLnot, hUnot⟩

theorem surgery_proof (R : Finset Cell) (o : ℤ) :
    Tileable R ↔ ∃ τ, IsTiling R τ ∧ ∀ P ∈ τ, Allowed R o P := by
  classical
  constructor
  · rintro ⟨τ, hτ⟩
    suffices h : ∀ n : ℕ, ∀ τ : Finset (Finset Cell), IsTiling R τ →
        (τ.filter fun P => ¬ Allowed R o P).card ≤ n →
        ∃ τ', IsTiling R τ' ∧ ∀ P ∈ τ', Allowed R o P from
      h _ τ hτ (le_refl _)
    intro n
    induction n with
    | zero =>
      intro τ hτ h0
      refine ⟨τ, hτ, fun P hP => ?_⟩
      by_contra hbad
      have hmem : P ∈ τ.filter fun P => ¬ Allowed R o P := Finset.mem_filter.mpr ⟨hP, hbad⟩
      have hpos : 0 < (τ.filter fun P => ¬ Allowed R o P).card := Finset.card_pos.mpr ⟨P, hmem⟩
      omega
    | succ n ih =>
      intro τ hτ hle
      by_cases hempty : (τ.filter fun P => ¬ Allowed R o P) = ∅
      · refine ⟨τ, hτ, fun P hP => ?_⟩
        by_contra hbad
        have : P ∈ τ.filter fun P => ¬ Allowed R o P := Finset.mem_filter.mpr ⟨hP, hbad⟩
        rw [hempty] at this
        exact Finset.notMem_empty P this
      · obtain ⟨P₀, hP₀f⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hP₀mem : P₀ ∈ τ := (Finset.mem_filter.mp hP₀f).1
        have hP₀bad : ¬ Allowed R o P₀ := (Finset.mem_filter.mp hP₀f).2
        have hP₀L : IsL P₀ := hτ.1 P₀ hP₀mem
        have hP₀sub : P₀ ⊆ R := by
          rw [← hτ.2.2]
          exact Finset.le_sup (f := id) hP₀mem
        have hex : ∃ r x : ℤ, (r, x - 1) ∈ P₀ ∧ (r, x) ∈ P₀ ∧ Deleted R o x r := by
          by_contra hno
          apply hP₀bad
          refine ⟨hP₀L, hP₀sub, fun r x h1 h2 hD => hno ⟨r, x, h1, h2, hD⟩⟩
        obtain ⟨r₀, x, h1, h2, hmod, h26⟩ := hex
        obtain ⟨L, U, hLle, hUge, hI, hLnot, hUnot⟩ :=
          exists_maximal_collar_run R x r₀ h26
        obtain ⟨τ', hτ', hsame, hnoCross⟩ :=
          collar_surgery_proof R τ hτ x L U (by omega) hI
        have hP₀_in : InCollar x L U P₀ := by
          obtain ⟨r', c', q', hq', hP₀eq⟩ := hP₀L
          have hsub' : P₀ ⊆ corners r' c' := hP₀eq ▸ Finset.erase_subset _ _
          have hmin : minRow P₀ = r' := minRow_of_sub_corners ⟨r', c', q', hq', hP₀eq⟩ hsub'
          have h1c := mem_corners.mp (hsub' h1)
          have h2c := mem_corners.mp (hsub' h2)
          refine ⟨fun q hq => ?_, ?_, ?_⟩
          · have hqc := (mem_corners.mp (hsub' hq)).2
            omega
          · omega
          · omega
        have hsub_bad : (τ'.filter fun P => ¬ Allowed R o P) ⊆
            (τ.filter fun P => ¬ Allowed R o P).erase P₀ := by
          intro P hPf
          have hPmem : P ∈ τ' := (Finset.mem_filter.mp hPf).1
          have hPbad : ¬ Allowed R o P := (Finset.mem_filter.mp hPf).2
          have hPnotIn : ¬ InCollar x L U P := by
            intro hPin
            apply hPbad
            refine ⟨hτ'.1 P hPmem, ?_, ?_⟩
            · rw [← hτ'.2.2]
              exact Finset.le_sup (f := id) hPmem
            · intro r' x' hp1 hp2 hDel
              have hPcols := hPin.1
              have hPminL := hPin.2.1
              have hPminU := hPin.2.2
              have hx'eq : x' = x := by
                have hc1 := hPcols (r', x' - 1) hp1
                have hc2 := hPcols (r', x') hp2
                have hm1 : (x' - o) % 8 = 0 := hDel.1
                have hm2 : (x - o) % 8 = 0 := hmod
                omega
              rw [hx'eq] at hp1 hp2 hDel
              have hr'row : r' = minRow P ∨ r' = minRow P + 1 := by
                obtain ⟨ra, ca, _, _, hPeq⟩ := hτ'.1 P hPmem
                have hsub' : P ⊆ corners ra ca := hPeq ▸ Finset.erase_subset _ _
                have hm := minRow_of_sub_corners (hτ'.1 P hPmem) hsub'
                have h1r := (mem_corners.mp (hsub' hp1)).1
                omega
              have hr'low : L + 13 ≤ r' := by
                by_contra hlt
                exact hLnot (hDel.2 (L - 1) (by omega) (by omega))
              have hr'high : r' ≤ U - 12 := by
                by_contra hgt
                exact hUnot (hDel.2 (U + 1) (by omega) (by omega))
              have hcross : CrossesSeam x P := ⟨⟨(r', x - 1), hp1, rfl⟩, ⟨(r', x), hp2, rfl⟩⟩
              exact hnoCross P hPmem hPin (by omega) (by omega) hcross
          have hPold : P ∈ τ := by
            rcases hsame P with hiff | hin
            · exact hiff.mpr hPmem
            · exact absurd hin hPnotIn
          have hPne : P ≠ P₀ := fun e => hPnotIn (e ▸ hP₀_in)
          exact Finset.mem_erase.mpr ⟨hPne, Finset.mem_filter.mpr ⟨hPold, hPbad⟩⟩
        have hcard_lt : (τ'.filter fun P => ¬ Allowed R o P).card ≤ n := by
          have h1 := Finset.card_le_card hsub_bad
          rw [Finset.card_erase_of_mem hP₀f] at h1
          omega
        exact ih τ' hτ' hcard_lt
  · rintro ⟨τ, hτ, _⟩
    exact ⟨τ, hτ⟩

theorem allowed_imp_allowedG {R : Finset Cell} {o : ℤ} {P : Finset Cell}
    (h : Allowed R o P) : AllowedG R o P := by
  obtain ⟨hL, hsub, hedg⟩ := h
  refine ⟨hL, hsub, fun r x h1 h2 hmod => ?_⟩
  by_contra hgt
  have hgt2 : 32 < delta R (r, x) := by
    by_contra hle
    exact hgt (Or.inr (by omega))
  apply hedg r x h1 h2
  refine ⟨hmod, fun s hs1 hs2 c hc1 hc2 => ?_⟩
  by_contra hnotR
  have hd_mem : (r - s).natAbs + (x - c).natAbs ∈
      {d : ℕ | ∃ q : Cell, q ∉ R ∧ ((r, x).1 - q.1).natAbs + ((r, x).2 - q.2).natAbs = d} :=
    ⟨(s, c), hnotR, rfl⟩
  have hle : delta R (r, x) ≤ (r - s).natAbs + (x - c).natAbs := Nat.sInf_le hd_mem
  omega

theorem surgery_G_proof (R : Finset Cell) (o : ℤ) :
    Tileable R ↔ ∃ τ, IsTiling R τ ∧ ∀ P ∈ τ, AllowedG R o P := by
  constructor
  · intro h
    obtain ⟨τ, hτ, hall⟩ := (surgery_proof R o).mp h
    exact ⟨τ, hτ, fun P hP => allowed_imp_allowedG (hall P hP)⟩
  · rintro ⟨τ, hτ, _⟩
    exact ⟨τ, hτ⟩

end LTrominoOrthoconvexDecide
