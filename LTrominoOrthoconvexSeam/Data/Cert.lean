/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexSeam.Data.Reach
public import LTrominoOrthoconvexSeam.Data.RowsT
public import LTrominoOrthoconvexSeam.Data.RowsS
public import LTrominoOrthoconvexSeam.Data.X0
public import LTrominoOrthoconvexSeam.Data.X1
public import LTrominoOrthoconvexSeam.Data.X2
public import LTrominoOrthoconvexSeam.Data.X3
public import LTrominoOrthoconvexSeam.Data.X4
public import LTrominoOrthoconvexSeam.Data.X5
public import LTrominoOrthoconvexSeam.Data.X6
public import LTrominoOrthoconvexSeam.Data.X7
public import LTrominoOrthoconvexSeam.Data.TQa
public import LTrominoOrthoconvexSeam.Data.TQb
public import LTrominoOrthoconvexSeam.Data.Small
public import LTrominoOrthoconvexSeam.Data.MP
public import LTrominoOrthoconvexSeam.Data.MidA
public import LTrominoOrthoconvexSeam.Data.MidB
public import LTrominoOrthoconvexSeam.Data.Diff
public import LTrominoOrthoconvexSeam.Data.DiffS
public import LTrominoOrthoconvexSeam.Closure

/-!
The certificate of the seam lemma, assembled from the data modules
written by `gen3/mkdata.py` in the run folder.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexSeam

open Data

/-- The sets of profiles. -/
noncomputable def Data.X : Tree :=
  .node (.node (.node (X_0) (X_4)) (.node (X_2) (X_6))) (.node (.node (X_1) (X_5)) (.node (X_3) (X_7)))

/-- Packed indices of the unrestricted images. -/
noncomputable def Data.TQ : Tree :=
  .node (.node (TQ_0) (TQ_2)) (.node (TQ_1) (TQ_3))

/-- The certificate. -/
noncomputable def cert : Cert where
  N := 4891
  NS := 1591
  NM := 1719
  ND := 3345
  X := Data.X
  RT := Data.RT
  RS := Data.RS
  DM := Data.DM
  rowsT := Data.rowsT
  rowsS := Data.rowsS
  TQ := Data.TQ
  SQ := Data.SQ
  lev := Data.lev
  SG := Data.SG
  MP := Data.MP
  M := Data.M
  MS := Data.MS
  MD := Data.MD
  D := Data.D
  DS := Data.DS

end LTrominoOrthoconvexSeam
