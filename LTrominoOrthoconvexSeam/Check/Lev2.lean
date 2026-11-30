/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexSeam.Data.Cert

/-!
Kernel checks of the seam certificate (forward levels 8 to 11), written by `gen3/mkcheck.py`
in the run folder.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexSeam.Check

theorem lev_8 :
    allBelow (fun i => cert.okLev 8 i) 4891 = true := by
  decide +kernel

theorem lev_9 :
    allBelow (fun i => cert.okLev 9 i) 4891 = true := by
  decide +kernel

theorem lev_10 :
    allBelow (fun i => cert.okLev 10 i) 4891 = true := by
  decide +kernel

theorem lev_11 :
    allBelow (fun i => cert.okLev 11 i) 4891 = true := by
  decide +kernel


end LTrominoOrthoconvexSeam.Check
