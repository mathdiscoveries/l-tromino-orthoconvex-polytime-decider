/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexSeam.Bridge
public import LTrominoOrthoconvexSeam.Valid

/-!
# The seam lemma

`seam` is the statement of `LTrominoOrthoconvexSeam.Spec`, proved from the
checked certificate: `Cert.seamN` gives it on profile numbers, and
`T_iff`, `S_iff` and `along_iff` translate between profiles and numbers.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexSeam

theorem T_cert (m : Shape) (u v : Profile) :
    T m u v ↔ TnOf cert.RT (letter m) (code u) (code v) :=
  T_iff cert.RT cert.DM cert_valid.reachT m u v

theorem S_cert (m : Shape) (u v : Profile) :
    S m u v ↔ TnOf cert.RS (letter m) (code u) (code v) :=
  S_iff cert.RS cert.DM cert_valid.reachS m u v

theorem along_T (w : List Shape) (u v : Profile) :
    along T w u v ↔ AlongN (TnOf cert.RT) (w.map letter) (code u) (code v) :=
  along_iff T (TnOf cert.RT) T_cert w u v

theorem along_S (w : List Shape) (u v : Profile) :
    along S w u v ↔ AlongN (TnOf cert.RS) (w.map letter) (code u) (code v) :=
  along_iff S (TnOf cert.RS) S_cert w u v

theorem letters_lt (w : List Shape) : ∀ l ∈ w.map letter, l < 4 := by
  intro l hl
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 hl
  exact letter_lt m

theorem S_imp_T (m : Shape) (u v : Profile) (h : S m u v) : T m u v := by
  obtain ⟨P, hP, -⟩ := h
  exact ⟨P, hP⟩

theorem along_S_imp_T : ∀ (w : List Shape) (u v : Profile), along S w u v → along T w u v
  | [], _, _, h => h
  | m :: w, _, _, ⟨z, hz, hw⟩ => ⟨z, S_imp_T m _ _ hz, along_S_imp_T w _ _ hw⟩

/-- **Seam lemma.** For a prefix word `a` of length 12, any middle word `b`
and a suffix word `c` of length 12, `T(a) T(b) T(c) = T(a) S(b) T(c)` as
relations on profiles. -/
theorem seam (a b c : List Shape) (ha : a.length = 12) (hc : c.length = 12) :
    Relation.Comp (Relation.Comp (along T a) (along T b)) (along T c) =
      Relation.Comp (Relation.Comp (along T a) (along S b)) (along T c) := by
  funext u v
  apply propext
  constructor
  · rintro ⟨q, ⟨p, hap, hbq⟩, hcv⟩
    obtain ⟨p', q', hp', hq', h1, h2, h3⟩ :=
      Cert.seamN cert_valid (a.map letter) (b.map letter) (c.map letter) (letters_lt a)
        (letters_lt b) (letters_lt c) (by simp [ha]) (by simp [hc]) (code u) (code v)
        (code_lt u) ⟨code p, code q, code_lt p, code_lt q, (along_T a u p).1 hap,
          (along_T b p q).1 hbq, (along_T c q v).1 hcv⟩
    refine ⟨decode q', ⟨decode p', (along_T a u _).2 ?_, (along_S b _ _).2 ?_⟩,
      (along_T c _ v).2 ?_⟩
    · rwa [code_decode p' hp']
    · rwa [code_decode p' hp', code_decode q' hq']
    · rwa [code_decode q' hq']
  · rintro ⟨q, ⟨p, hap, hbq⟩, hcv⟩
    exact ⟨q, ⟨p, hap, along_S_imp_T b p q hbq⟩, hcv⟩

end LTrominoOrthoconvexSeam
