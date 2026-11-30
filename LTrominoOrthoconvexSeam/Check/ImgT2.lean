/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexSeam.Data.Cert

/-!
Kernel checks of the seam certificate (unrestricted images 2000 to 2999), written by `gen3/mkcheck.py`
in the run folder.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexSeam.Check

theorem imgT_2 :
    allFrom (fun i => cert.okImg cert.rowsT cert.tOf i) 2000 1000 = true := by
  decide +kernel


end LTrominoOrthoconvexSeam.Check
