/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoOrthoconvexSeam.Basic

/-!
The eight-column seam lemma for L-tromino tilings: sealing the middle of a
word of row shapes, between a prefix and a suffix of twelve letters each,
does not change the composed transfer relation. The proof checks a finite
certificate in the kernel and extends it to words of every length.
-/

set_option autoImplicit false
