/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.RingTheory.Dualizing.ResidueFieldHull.Matlis
import Grothendieck.Attr

/-!
# Folder 94, pages 15–16: the Matlis-duality step of Prop. 4

Finding `94-representability-criterion`. Prop. 4 of the reading is the stalk form of the
criterion: over the completion of a local ring of `A`, a left exact functor `F` that commutes
with filtered colimits and has finite values on finite modules is `Hom(P, −)` with `P` finite.
On modules of finite length the functor is first written, after Matlis dualisation, as
`F(M) ≅ Hom(D M, Q)` with `Q` Artinian (`D = Hom(−, E)`, `E` an injective hull of the residue
field); Matlis duality then turns this into `F(M) ≅ Hom(D Q, M)`, so that `P = D Q`, which is
Noetherian, represents `F`. This file proves that last step, with Stacks Tag 08Z9.

## Main results

* `homDualEquiv`: for `R` complete local Noetherian and `M`, `Q` Artinian,
  `Hom(D Q, M) ≃ Hom(D M, Q)`, `R`-linearly, by `g ↦ D g ≫ ev_Q⁻¹`.
* `homDualIso`: the same, natural in the Artinian module `M`.
* `isNoetherian_dual`: `D Q` is Noetherian for `Q` Artinian.
* `exists_representing_of_iso_homDual` (main theorem): a functor `F` on Artinian modules with
  `F ≅ Hom(D −, Q)` for an Artinian `Q` is isomorphic to `Hom(P, −)` with `P = D Q` Noetherian,
  in particular finitely generated.

## Hypotheses

The isomorphism `F ≅ Hom(D −, Q)` is a **hypothesis**: it is what the pro-representability of
the left exact functor `F` on modules of finite length gives after dualisation, with `Q` Artinian
by the finiteness of `F(k)`; neither that step nor the passage from Artinian modules to all finite
modules through the `𝔪`-adic completion condition is proved here.

## Implementation notes

The Matlis dual is `(linearYoneda R (ModuleCat R)).obj E`, as in the Stacks file. The equivalence
sends `g : D Q ⟶ M` to `φ ↦ ev_Q⁻¹ (g ≫ φ)` and `ψ : D M ⟶ Q` to `χ ↦ ev_M⁻¹ (ψ ≫ χ)`; both
composites are the identity by the formula `χ (ev_Q⁻¹ θ) = θ χ`
(`apply_matlisEvaluation_inv`), where `ev` is invertible on Artinian modules
(`Dualizing.isIso_matlisEvaluation_of_isArtinian`, Tag 08Z9). Noetherianity of `D Q` is read off
the anti-equivalence `Dualizing.matlisDuality` (Tag 08Z9).

## Not formalised

* The pro-representability of `F` on modules of finite length and the identification of `Q`.
* The extension from Artinian modules to finite modules by the `𝔪`-adic completion condition,
  the passage from the completion of `A_𝔭` to `A_𝔭`, and the rest of Théorème 12 (Rem. 5 bis,
  Lemme 5, conditions (v) and (vi)).

## References

* A. Grothendieck, folder 94, pp. 15–16, Prop. 4 (finding `94-representability-criterion`)
* Stacks Project, tag 08Z9
-/

@[expose] public section

open CategoryTheory Dualizing

universe u v

namespace Grothendieck.Folder94Matlis

variable (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  (E : ModuleCat.{max u v} R) (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
  (hi : Module.IsInjectiveHull i)

/-- The Matlis dual `D = Hom_R(−, E)`, as a functor `(ModuleCat R)ᵒᵖ ⥤ ModuleCat R`. -/
noncomputable abbrev dual : (ModuleCat.{max u v} R)ᵒᵖ ⥤ ModuleCat.{max u v} R :=
  (linearYoneda R (ModuleCat.{max u v} R)).obj E

/-- The evaluation `M ≅ D D M` of an Artinian module (Tag 08Z9). -/
noncomputable def evIso (M : ModuleCat.{max u v} R) [IsArtinian R M] :
    M ≅ (matlisBidual R E).obj M :=
  have := isIso_matlisEvaluation_of_isArtinian R E M i hi
  asIso ((matlisEvaluation R E).app M)

/-- `χ (ev_Q⁻¹ θ) = θ χ` for `Q` Artinian, `θ ∈ D D Q` and `χ ∈ D Q`. -/
theorem apply_matlisEvaluation_inv (Q : ModuleCat.{max u v} R) [IsArtinian R Q]
    (θ : (matlisBidual R E).obj Q) (χ : Q ⟶ E) :
    χ ((evIso R E i hi Q).inv θ) = (show ModuleCat.of R (Q ⟶ E) ⟶ E from θ) χ := by
  conv_rhs => rw [← (evIso R E i hi Q).inv_hom_id_apply θ]
  rfl

/-- **Matlis duality, the Hom swap (Tag 08Z9).** For `M`, `Q` Artinian over a complete local
Noetherian ring, `Hom(D Q, M) ≃ Hom(D M, Q)`, by `g ↦ (φ ↦ ev_Q⁻¹ (g ≫ φ))`. -/
@[montpellier "94, 15"]
noncomputable def homDualEquiv (M Q : ModuleCat.{max u v} R) [IsArtinian R M] [IsArtinian R Q] :
    (ModuleCat.of R (Q ⟶ E) ⟶ M) ≃ₗ[R] (ModuleCat.of R (M ⟶ E) ⟶ Q) where
  toFun g := (dual R E).map g.op ≫ (evIso R E i hi Q).inv
  map_add' g h := by
    ext φ
    exact (congrArg (evIso R E i hi Q).inv.hom (Preadditive.add_comp _ _ _ g h φ)).trans
      (map_add (evIso R E i hi Q).inv.hom _ _)
  map_smul' c g := by
    ext φ
    exact (congrArg (evIso R E i hi Q).inv.hom
      (Linear.smul_comp (ModuleCat.of R (Q ⟶ E)) M E c g φ)).trans
      (map_smul (evIso R E i hi Q).inv.hom c _)
  invFun ψ := (dual R E).map ψ.op ≫ (evIso R E i hi M).inv
  left_inv g := by
    ext χ
    refine ((evIso R E i hi M).toLinearEquiv.symm_apply_eq).2 ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)
    exact apply_matlisEvaluation_inv R E i hi Q (g ≫ φ) χ
  right_inv ψ := by
    ext φ
    refine ((evIso R E i hi Q).toLinearEquiv.symm_apply_eq).2 ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun χ => ?_)
    exact apply_matlisEvaluation_inv R E i hi M (ψ ≫ χ) φ

include hi in
/-- `D Q` is Noetherian when `Q` is Artinian: the object of `NoetherianModules R` that
`Dualizing.matlisDuality` (Tag 08Z9) attaches to `Q`. -/
theorem isNoetherian_dual (Q : ModuleCat.{max u v} R) [hQ : IsArtinian R Q] :
    IsNoetherian R (ModuleCat.of R (Q ⟶ E)) :=
  ((matlisDuality R E i hi).functor.obj (Opposite.op ⟨Q, hQ⟩)).property

instance (M : ArtinianModules.{u, v} R) : IsArtinian R M.obj :=
  M.property

/-- The functor `M ↦ Hom(D M, Q)` on Artinian modules. -/
noncomputable abbrev homDualFunctor (Q : ModuleCat.{max u v} R) :
    ArtinianModules.{u, v} R ⥤ ModuleCat.{max u v} R :=
  ObjectProperty.ι _ ⋙ (dual R E).rightOp ⋙ (linearYoneda R (ModuleCat.{max u v} R)).obj Q

/-- The functor `M ↦ Hom(P, M)` on Artinian modules. -/
noncomputable abbrev homFunctor (P : ModuleCat.{max u v} R) :
    ArtinianModules.{u, v} R ⥤ ModuleCat.{max u v} R :=
  ObjectProperty.ι _ ⋙ (linearCoyoneda R (ModuleCat.{max u v} R)).obj (Opposite.op P)

/-- **`homDualEquiv`, natural in `M` (Tag 08Z9).** On Artinian modules,
`Hom(D −, Q) ≅ Hom(D Q, −)` for `Q` Artinian. -/
@[montpellier "94, 15"]
noncomputable def homDualIso (Q : ModuleCat.{max u v} R) [IsArtinian R Q] :
    homDualFunctor R E Q ≅ homFunctor R (ModuleCat.of R (Q ⟶ E)) :=
  (NatIso.ofComponents (fun M => (homDualEquiv R E i hi M.obj Q).toModuleIso)
    (fun {M N} f => by
      ext g
      exact ModuleCat.hom_ext (LinearMap.ext fun φ => rfl))).symm

include hi in
/-- **Folder 94, Prop. 4, the Matlis-duality step (Tag 08Z9).** Let `R` be a complete local
Noetherian ring and `E` an injective hull of its residue field. If a functor `F` on Artinian
`R`-modules is isomorphic to `M ↦ Hom(D M, Q)` for an Artinian `Q` (a hypothesis: the dualised
pro-representation of `F`), then `F ≅ Hom(P, −)` for a Noetherian, hence finitely generated,
module `P`, namely `P = D Q`. -/
@[montpellier "94, 15–16"]
theorem exists_representing_of_iso_homDual (F : ArtinianModules.{u, v} R ⥤ ModuleCat.{max u v} R)
    (Q : ModuleCat.{max u v} R) [IsArtinian R Q] (α : F ≅ homDualFunctor R E Q) :
    ∃ P : ModuleCat.{max u v} R, IsNoetherian R P ∧ Module.Finite R P ∧
      Nonempty (F ≅ homFunctor R P) :=
  have := isNoetherian_dual R E i hi Q
  ⟨_, this, inferInstance, ⟨α ≪≫ homDualIso R E i hi Q⟩⟩

end Grothendieck.Folder94Matlis
