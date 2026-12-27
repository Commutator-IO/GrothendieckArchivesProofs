/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.PursuingStacks.DiskShapes
public import OpenProblems.HomotopyHypothesis

/-!
# Disk realisations of coherators

Step 5 of issue #412. A morphism of globular theories `C → topTheory` (the theory of glued disks
of `DiskShapes.lean`) is a disk realisation of `C` in the sense of
`OpenProblems/HomotopyHypothesis.lean` (`diskRealizationOfMorphism`): globular sums go to the
pushouts `diskShapes_sums`, globes to disks, and the source and target inclusions to the
hemisphere inclusions (`chainMap_succ`).

* `diskRealizationTheta0`: a disk realisation of `Θ₀`.
* `nonempty_diskRealization_of_contractible`: if every admissible pair of `topTheory` has a filler,
  every coherator has a disk realisation (by Ara 2013, 2.14, `exists_morphism_of_contractible`);
  then the hypotheses of `HomotopyHypothesis` are inhabited by the canonical coherator
  (`exists_coherator_diskRealization_of_contractible`).
-/

@[expose] public section

namespace Literature.PursuingStacks.Coherators.Disks

open CategoryTheory CategoryTheory.Limits OAI.Grothendieck OpenProblems.InfinityGroupoids

/-- The face `n < n + 1` of side `ε` is GAP's hemisphere inclusion. -/
theorem chainMap_succ (n : ℕ) (ε : Bool) : chainMap (Nat.lt_succ_self n) ε = hemisphere n ε := by
  refine TopCat.hom_ext (ContinuousMap.ext fun p => ULift.ext (Subtype.ext ?_))
  ext i
  change chainCoord ε p.down.val i.val = hemiPoint n ε p.down.val i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.val_last, chainCoord_self]
    simp only [hemiPoint, PiLp.toLp_apply, Fin.snoc_last]
    rfl
  | cast j =>
    rw [Fin.val_castSucc, chainCoord_lt ε _ j.isLt]
    simp only [hemiPoint, PiLp.toLp_apply, Fin.snoc_castSucc]

/-- **A morphism to the theory of glued disks is a disk realisation.** -/
noncomputable def diskRealizationOfMorphism {C : GlobularTheory.{0}}
    (a : GlobularTheory.Morphism C topTheory) : DiskRealization C where
  functor := toTop a
  sums S b h hl hr := by
    rw [toTop_map_base, toTop_map_base, toTop_map_base, toTop_map_base]
    exact diskShapes_sums S b h hl hr
  disk n := globeIso n
  face n ε := by
    have e := globeIso_face (Nat.lt_succ_self n) ε
    rw [chainMap_succ] at e
    exact (congrArg (fun f => f ≫ (globeIso (n + 1)).hom)
      (toTop_map_base a (Shape.face (Nat.lt_succ_self n) ε))).trans e

/-- **A disk realisation of `Θ₀`.** -/
noncomputable def diskRealizationTheta0 : DiskRealization theta0.{0} :=
  diskRealizationOfMorphism (theta0Lift topTheory)

/-- If the theory of glued disks is contractible, every coherator has a disk realisation. -/
theorem nonempty_diskRealization_of_contractible (htop : Contractible topTheory)
    {C : GlobularTheory.{0}} (hC : C.IsCoherator) : Nonempty (DiskRealization C) :=
  let ⟨P⟩ := hC.1
  let ⟨a⟩ := exists_morphism_of_contractible P htop
  ⟨diskRealizationOfMorphism a⟩

/-- If the theory of glued disks is contractible, the hypotheses of `HomotopyHypothesis` are
inhabited: by the canonical coherator and a disk realisation of it. -/
theorem exists_coherator_diskRealization_of_contractible (htop : Contractible topTheory) :
    ∃ C : GlobularTheory.{0}, ∃ _ : C.IsCoherator, Nonempty (DiskRealization C) :=
  ⟨canonicalCoherator, canonicalCoherator_isCoherator,
    nonempty_diskRealization_of_contractible htop canonicalCoherator_isCoherator⟩

end Literature.PursuingStacks.Coherators.Disks
