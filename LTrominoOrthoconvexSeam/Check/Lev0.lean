/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexSeam.Data.Cert

/-!
Kernel checks of the seam certificate (forward levels 0 to 3), written by `gen3/mkcheck.py`
in the run folder.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexSeam.Check

theorem lev_0 :
    allBelow (fun i => cert.okLev 0 i) 4891 = true := by
  decide +kernel

theorem lev_1 :
    allBelow (fun i => cert.okLev 1 i) 4891 = true := by
  decide +kernel

theorem lev_2 :
    allBelow (fun i => cert.okLev 2 i) 4891 = true := by
  decide +kernel

theorem lev_3 :
    allBelow (fun i => cert.okLev 3 i) 4891 = true := by
  decide +kernel


end LTrominoOrthoconvexSeam.Check
