/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_3PiZero
public import Grothendieck.NumberTheory.Folder140_3ZHat
import Grothendieck.Attr

/-!
# The two rings `Ẑ` of folder 140-3

`Folder140_3PiZero` takes for `Ẑ` the profinite completion of `ℤ` of Tau Ceti,
`Additive TauCeti.zHat`; `Folder140_3Adelic` and `Folder140_3GL2` take the ring `ZHat` of the
compatible families of residues. This file identifies them. The statements are ours, except
`closure_eq_piHat_zHat`.

* `ZHat.equivTauCeti`: the isomorphism of rings. It commutes with the reductions modulo `n`,
  `ZHat.toZMod_equivTauCeti`, and is the only homomorphism of rings that does,
  `ZHat.equivTauCeti_unique`; it is a homeomorphism, `ZHat.homeoTauCeti`.
* `closure_eq_piHat_zHat`: page 604, the closure of `Π₀` in `SL(2, Ẑ)`, for the ring `ZHat`.

## References

* A. Grothendieck, cote 140-3, p. 604; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Matrix (SpecialLinearGroup)
open scoped MatrixGroups

namespace ZHat

/-- The homomorphism from the `Ẑ` of Tau Ceti to the compatible families of residues. -/
noncomputable def ofTauCeti : Additive TauCeti.zHat.{0} →+* ZHat :=
  (RingHom.pi fun n => TauCeti.zHat.toZMod n).codRestrict ZHat fun x _ _ h =>
    TauCeti.zHat.cast_toZMod h x

lemma toZMod_ofTauCeti (n : ℕ+) (x : Additive TauCeti.zHat.{0}) :
    toZMod n (ofTauCeti x) = TauCeti.zHat.toZMod n x := rfl

lemma bijective_ofTauCeti : Function.Bijective ofTauCeti := by
  refine ⟨fun x y h => TauCeti.zHat.ext_of_toZMod fun n => ?_, fun x => ?_⟩
  · rw [← toZMod_ofTauCeti, h, toZMod_ofTauCeti]
  · obtain ⟨a, ha, -⟩ := TauCeti.zHat.existsUnique_forall_toZMod_eq.{0} x.val x.property
    exact ⟨a, ext_toZMod ha⟩

/-- The isomorphism of `ZHat` with the profinite completion of `ℤ`, the `Ẑ` of Tau Ceti. -/
noncomputable def equivTauCeti : ZHat ≃+* Additive TauCeti.zHat.{0} :=
  (RingEquiv.ofBijective ofTauCeti bijective_ofTauCeti).symm

lemma ofTauCeti_equivTauCeti (x : ZHat) : ofTauCeti (equivTauCeti x) = x :=
  (RingEquiv.ofBijective ofTauCeti bijective_ofTauCeti).apply_symm_apply x

lemma toZMod_equivTauCeti (n : ℕ+) (x : ZHat) :
    TauCeti.zHat.toZMod n (equivTauCeti x) = toZMod n x := by
  rw [← toZMod_ofTauCeti, ofTauCeti_equivTauCeti]

lemma toZMod_equivTauCeti_symm (n : ℕ+) (x : Additive TauCeti.zHat.{0}) :
    toZMod n (equivTauCeti.symm x) = TauCeti.zHat.toZMod n x := rfl

lemma continuous_equivTauCeti : Continuous equivTauCeti :=
  TauCeti.zHat.continuous_iff_forall_continuous_toZMod.2 fun n => by
    simpa only [toZMod_equivTauCeti] using continuous_toZMod n

lemma continuous_ofTauCeti : Continuous ofTauCeti :=
  Continuous.subtype_mk (continuous_pi fun n => TauCeti.zHat.continuous_toZMod n) _

/-- `ZHat.equivTauCeti` is a homeomorphism. -/
noncomputable def homeoTauCeti : ZHat ≃ₜ Additive TauCeti.zHat.{0} where
  toEquiv := equivTauCeti.toEquiv
  continuous_toFun := continuous_equivTauCeti
  continuous_invFun := continuous_ofTauCeti

/-- `ZHat.equivTauCeti` is the only homomorphism of rings that commutes with the reductions. -/
lemma equivTauCeti_unique (f : ZHat →+* Additive TauCeti.zHat.{0})
    (hf : ∀ n x, TauCeti.zHat.toZMod n (f x) = toZMod n x) (x : ZHat) : f x = equivTauCeti x :=
  TauCeti.zHat.ext_of_toZMod fun n => by rw [hf, toZMod_equivTauCeti]

end ZHat

namespace PiZero

open Folder140_4Tower

/-- The homomorphism `SL(2, ℤ) → SL(2, Ẑ)`, for the ring `Folder140_3.ZHat`. -/
noncomputable abbrev toZHat' : SL(2, ℤ) →* SL(2, Folder140_3.ZHat) :=
  SpecialLinearGroup.map (Int.castRingHom Folder140_3.ZHat)

/-- `SL(2, ℤ)` is dense in `SL(2, Ẑ)`, for the ring `Folder140_3.ZHat`. -/
theorem denseRange_toZHat' : DenseRange toZHat' := by
  let f : SL(2, ZHat) →* SL(2, Folder140_3.ZHat) := SpecialLinearGroup.map ZHat.ofTauCeti
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    exact ZHat.continuous_ofTauCeti.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal))
  have hs : Function.Surjective f := fun x => by
    refine ⟨SpecialLinearGroup.map
      (ZHat.equivTauCeti : Folder140_3.ZHat →+* ZHat) x, ?_⟩
    exact Subtype.ext (Matrix.ext fun i j => ZHat.ofTauCeti_equivTauCeti (x i j))
  have h : (toZHat' : SL(2, ℤ) → SL(2, Folder140_3.ZHat)) = f ∘ toZHat := by
    funext g
    exact Subtype.ext (Matrix.ext fun i j =>
      (map_intCast ZHat.ofTauCeti (g i j)).symm)
  rw [h]
  exact hs.denseRange.comp denseRange_toZHat hf

/-- The frame given by `SL(2, Ẑ)`, for the ring `Folder140_3.ZHat`. -/
noncomputable def frameZHat' : Frame SL(2, Folder140_3.ZHat) where
  incl := toZHat'
  dense := denseRange_toZHat'
  red := SpecialLinearGroup.map (ZHat.toZMod 4)
  cont := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    exact (ZHat.continuous_toZMod 4).comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal))
  red_incl g := by
    ext i j
    exact map_intCast (ZHat.toZMod 4) (g i j)

/-- Page 604, `closure_eq_piHat` for the ring `Folder140_3.ZHat`: the closed subgroup `Π̂₀` of
`SL(2, Ẑ)` generated by `−ℓ₀`, `−ℓ₁`, `−ℓ_∞` is the group of the elements whose class modulo 4 is in
the image of `Π₀`. -/
@[montpellier "140-3, 604"]
theorem closure_eq_piHat_zHat : (Subgroup.closure
      {toZHat' lam0, toZHat' lam1, toZHat' lamInf}).topologicalClosure =
    piHat (ZHat.toZMod 4) := by
  have h := frameZHat'.piHat_eq
  rw [Frame.piHat, Pi0, MonoidHom.map_closure, Set.image_insert_eq, Set.image_pair] at h
  exact h

end PiZero

end Grothendieck.Folder140_3
