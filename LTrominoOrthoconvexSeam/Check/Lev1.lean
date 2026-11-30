/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexSeam.Data.Cert

/-!
Kernel checks of the seam certificate (forward levels 4 to 7), written by `gen3/mkcheck.py`
in the run folder.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoOrthoconvexSeam.Check

theorem lev_4 :
    allBelow (fun i => cert.okLev 4 i) 4891 = true := by
  decide +kernel

theorem lev_5 :
    allBelow (fun i => cert.okLev 5 i) 4891 = true := by
  decide +kernel

theorem lev_6 :
    allBelow (fun i => cert.okLev 6 i) 4891 = true := by
  decide +kernel

theorem lev_7 :
    allBelow (fun i => cert.okLev 7 i) 4891 = true := by
  decide +kernel


end LTrominoOrthoconvexSeam.Check
