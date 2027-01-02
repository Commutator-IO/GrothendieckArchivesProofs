/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

-- The proofs that cannot be imported together with those of `GrothendieckArchivesProofs`. Tau Ceti
-- and the Stacks library (and, for one name, Tau Ceti and lean-pool) declare some names in common,
-- and a file cannot import two declarations of one name. Each proof file imports one of the two
-- only, but a module that imports every proof file would import both. `lake build` builds this
-- module and `BuffaloRoot.lean` with `GrothendieckArchivesProofs`, and the CI runs its checks on
-- the three.
public import Buffalo.AlgebraicGeometry.AGPart05e
public import Buffalo.AlgebraicGeometry.AGPart05j
public import Buffalo.AlgebraicGeometry.AGPart05k
public import Buffalo.AlgebraicGeometry.AGPart05l
public import Buffalo.AlgebraicGeometry.AGPart05m
public import Buffalo.AlgebraicGeometry.AGPart05n
public import Buffalo.AlgebraicGeometry.AGPart05o
public import Buffalo.AlgebraicGeometry.AGPart05p
public import Buffalo.AlgebraicGeometry.AGPart06h
public import Buffalo.AlgebraicGeometry.AGPart06i
public import Buffalo.AlgebraicGeometry.AGPart06k
public import Buffalo.AlgebraicGeometry.GroupesPart02s
public import Buffalo.AlgebraicGeometry.GroupesPart02zu
public import Buffalo.AlgebraicGeometry.GroupesPart02zv
public import Buffalo.AlgebraicGeometry.GroupesPart03Radical
public import Buffalo.AlgebraicGeometry.GroupesPart03UnipChoice
public import Buffalo.AlgebraicGeometry.GroupesPart03UnipPoly
public import Buffalo.AlgebraicGeometry.GroupesPart03UnipRel
public import Buffalo.AlgebraicGeometry.GroupesPart03UnipSeries
public import Buffalo.AlgebraicGeometry.GroupesPart03za
public import Buffalo.Topology.SheafTorsorClasses
public import Grothendieck.AlgebraicGeometry.Folder64LegendreQuotient
public import Grothendieck.Combinatorics.Folder79
public import Literature.Combinatorics.Alderliefste2612_00009Distance
public import Literature.Combinatorics.Alderliefste2612_00009Flags
public import Literature.Combinatorics.Alderliefste2612_00009PSL13
public import Literature.Combinatorics.Alderliefste2612_00481Components
public import Literature.Combinatorics.Alderliefste2612_00481Envelope
public import Literature.Combinatorics.Alderliefste2612_00481Functions
public import Literature.Combinatorics.Alderliefste2612_00481Symmetries
public import Literature.Geometry.Alderliefste2612_00011v4SupportPlanes

/-!
# The proofs that cannot be imported with those of `GrothendieckArchivesProofs`
-/

@[expose] public section
