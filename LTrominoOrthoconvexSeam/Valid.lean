/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexSeam.Check.Reach
public import LTrominoOrthoconvexSeam.Check.Rows
public import LTrominoOrthoconvexSeam.Check.ImgT0
public import LTrominoOrthoconvexSeam.Check.ImgT1
public import LTrominoOrthoconvexSeam.Check.ImgT2
public import LTrominoOrthoconvexSeam.Check.ImgT3
public import LTrominoOrthoconvexSeam.Check.ImgT4
public import LTrominoOrthoconvexSeam.Check.ImgS0
public import LTrominoOrthoconvexSeam.Check.ImgS1
public import LTrominoOrthoconvexSeam.Check.Lev0
public import LTrominoOrthoconvexSeam.Check.Lev1
public import LTrominoOrthoconvexSeam.Check.Lev2
public import LTrominoOrthoconvexSeam.Check.Start
public import LTrominoOrthoconvexSeam.Check.Mid
public import LTrominoOrthoconvexSeam.Check.Diff

/-!
The certificate passes every check: `cert_valid` assembles the
kernel checks of `Check/` (written by `gen3/mkcheck.py` in the run folder).
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexSeam

theorem cert_N : cert.N = 4891 := rfl

theorem cert_NS : cert.NS = 1591 := rfl

theorem cert_NM : cert.NM = 1719 := rfl

theorem cert_ND : cert.ND = 3345 := rfl

theorem cert_valid : cert.Valid where
  reachT := Check.reachT
  reachS := Check.reachS
  rowsT := Check.rowsT
  rowsS := Check.rowsS
  imgT := by
    rw [cert_N]
    intro i hi
    by_cases h0 : i < 1000
    · exact (allFrom_spec _ 0 1000 Check.imgT_0 i (by omega) (by omega))
    by_cases h1 : i < 2000
    · exact (allFrom_spec _ 1000 1000 Check.imgT_1 i (by omega) (by omega))
    by_cases h2 : i < 3000
    · exact (allFrom_spec _ 2000 1000 Check.imgT_2 i (by omega) (by omega))
    by_cases h3 : i < 4000
    · exact (allFrom_spec _ 3000 1000 Check.imgT_3 i (by omega) (by omega))
    exact (allFrom_spec _ 4000 891 Check.imgT_4 i (by omega) (by omega))
  imgS := by
    rw [cert_NS]
    intro i hi
    by_cases h0 : i < 1000
    · exact (allFrom_spec _ 0 1000 Check.imgS_0 i (by omega) (by omega))
    exact (allFrom_spec _ 1000 591 Check.imgS_1 i (by omega) (by omega))
  lev := by
    intro k hk i hi
    rw [cert_N] at hi
    match k, hk with
    | 0, _ => exact allBelow_spec _ _ Check.lev_0 i hi
    | 1, _ => exact allBelow_spec _ _ Check.lev_1 i hi
    | 2, _ => exact allBelow_spec _ _ Check.lev_2 i hi
    | 3, _ => exact allBelow_spec _ _ Check.lev_3 i hi
    | 4, _ => exact allBelow_spec _ _ Check.lev_4 i hi
    | 5, _ => exact allBelow_spec _ _ Check.lev_5 i hi
    | 6, _ => exact allBelow_spec _ _ Check.lev_6 i hi
    | 7, _ => exact allBelow_spec _ _ Check.lev_7 i hi
    | 8, _ => exact allBelow_spec _ _ Check.lev_8 i hi
    | 9, _ => exact allBelow_spec _ _ Check.lev_9 i hi
    | 10, _ => exact allBelow_spec _ _ Check.lev_10 i hi
    | 11, _ => exact allBelow_spec _ _ Check.lev_11 i hi
    | _ + 12, hk => omega
  start := by
    rw [cert_N]
    exact allBelow_spec _ _ Check.start
  sing := allBelow_spec _ _ Check.sing
  mid := by
    rw [cert_NM]
    exact allBelow_spec _ _ Check.mid
  diff := by
    rw [cert_ND]
    exact allBelow_spec _ _ Check.diff

end LTrominoOrthoconvexSeam
