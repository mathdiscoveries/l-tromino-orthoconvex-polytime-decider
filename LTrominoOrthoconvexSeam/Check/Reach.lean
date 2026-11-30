/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexSeam.Data.Cert

/-!
Kernel checks of the seam certificate (reach tables), written by `gen3/mkcheck.py`
in the run folder.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexSeam.Check

theorem reachT :
    okReach cert.RT cert.DM false = true := by
  decide +kernel

theorem reachS :
    okReach cert.RS cert.DM true = true := by
  decide +kernel


end LTrominoOrthoconvexSeam.Check
