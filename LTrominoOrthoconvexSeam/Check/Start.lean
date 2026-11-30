/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexSeam.Data.Cert

/-!
Kernel checks of the seam certificate (level-12 starts and singletons), written by `gen3/mkcheck.py`
in the run folder.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexSeam.Check

theorem start :
    allBelow (fun i => cert.okStart i) 4891 = true := by
  decide +kernel

theorem sing :
    allBelow (fun x => cert.okSing x) 256 = true := by
  decide +kernel


end LTrominoOrthoconvexSeam.Check
