/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

-- Lean proofs of the statements of Grothendieck's working notes (Montpellier) and of the
-- Buffalo lectures, built on Mathlib and AxiomMath's Stacks library, and the open problems of both,
-- stated as propositions.
public import Grothendieck
public import Mordell.AbelianVariety.AbelianScheme.BaseChange
public import Mordell.AbelianVariety.Ample.Sum
public import Mordell.AbelianVariety.PhiMap
public import Mordell.AbelianVariety.PicZero
public import Mordell.AbelianVariety.PicZeroTranslation
public import Mordell.AbelianVariety.Rigidity
public import Mordell.AbelianVariety.TheoremOfTheSquare
public import Mordell.AlgebraicGeometry.Ample
public import Mordell.AlgebraicGeometry.VeryAmple.Twist
public import MMP.AlgebraicGeometry.Intersection.Nef
public import Buffalo
public import OpenProblems
public import ExternalPapers

@[expose] public section
