/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FundamentalLocalizers.Adjunction
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Grothendieck.Attr

/-!
# Folder 157-2, chapter VI: the Lemme of p. 122 and the adjunction `ρ ⊣ C̄`

Issue #414. Checked on the facsimile, pp. 121–127.

On p. 121 the functor `C` on `A = Cat_{/S}` (built from paths in `S`), which sends `Σ = W_S` into
`Σ₀ = W_S^d`, and the arrows `i_X : X → C(X)`, in `Σ`, are to make the functor `C̄` induced by
`C` a right adjoint of `ρ : AΣ₀⁻¹ → AΣ⁻¹`, with `p_X = i_X⁻¹` in `AΣ⁻¹`. Of the two triangle
identities, the first is « tautologique »; the second amounts to the
**Lemme** of p. 122: `i_{C(X)} = C(i_X) : C(X) ⇉ C²(X)` in `(Cat_{/S})(W_S^d)⁻¹`.

The proof (p. 123) uses the composition of paths `r : C²(X) → C(X)`, a common retraction of the
two arrows, and the fact that `C` sends `W_S` into `W_S^d`, so that `C(i_X)` is in `W_S^d`;
then `r` is invertible in the localized category. `lemme_p122` is this argument, for an
arbitrary category `A`, classes `Σ₀`, `Σ`, functor `C`, transformation `i` and retractions `r`.

In the same abstract setting (`Σ₀ ⊂ Σ`, `C(Σ) ⊂ Σ₀`, `i_X ∈ Σ`, `r`), `adjonction_p121` builds
the adjunction `ρ ⊣ C̄` between the localized categories, the unit induced by `i` and the counit
by `i⁻¹`; the second triangle identity uses `lemme_p122`. `cBar_pleinementFidele`: `C̄` is fully
faithful. With `A = Cat_{/S}` these are IV of the Théorème-Scholie of pp. 124–127 (« Les foncteurs
`ρ, i` sont adjoints l'un de l'autre dans cet ordre », « les foncteurs `i, j` sont pleinement
fidèles »). The construction of `C` from paths in `S`, the fact that it sends `W_S` into
`W_S^d`, and the categories of the diagram of p. 8 used by the Théorème-Scholie are not
formalised.

The proofs of `lemme_p122` and of the two triangle identities are those of lean-pool's
`FundamentalLocalizers.Adjunction`, adapted from this file.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory

variable {A D₀ D : Type*} [Category A] [Category D₀] [Category D]

/-- **Lemme** of p. 122, with the proof of p. 123 (`V₀`, `V` for `Σ₀`, `Σ`): if `C(Σ) ⊂ Σ₀`,
`i_X ∈ Σ`, and `r : C²(X) → C(X)` is a retraction of both `i_{C(X)}` and `C(i_X)`, then
`i_{C(X)} = C(i_X)` in the localization of `A` by `Σ₀`. -/
@[montpellier "157-2, 122"]
theorem lemme_p122 (V₀ V : MorphismProperty A) (L₀ : A ⥤ D₀) [L₀.IsLocalization V₀]
    (C : A ⥤ A) (hC : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), V f → V₀ (C.map f)) (i : 𝟭 A ⟶ C)
    (hi : ∀ X, V (i.app X)) (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _)
    (X : A) : L₀.map (i.app (C.obj X)) = L₀.map (C.map (i.app X)) :=
  LeanPool.FundamentalLocalizers.map_app_obj_eq_map_map_app V₀ V L₀ C hC i hi r hr₁ hr₂ X

/-! ### The adjunction `ρ ⊣ C̄` (p. 121; Théorème-Scholie, IV, pp. 126–127) -/

section Adjonction

variable {V₀ V : MorphismProperty A} (hV : V₀ ≤ V) (L₀ : A ⥤ D₀) [L₀.IsLocalization V₀]
  (L : A ⥤ D) [L.IsLocalization V] {C : A ⥤ A} (hC : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), V f → V₀ (C.map f))

/-- `ρ : AΣ₀⁻¹ → AΣ⁻¹`, induced by the identity of `A` (`Σ₀ ⊂ Σ`). -/
noncomputable def rhoLoc : D₀ ⥤ D :=
  Localization.lift L (fun _ _ f hf => Localization.inverts L V f (hV f hf)) L₀

/-- `C̄ : AΣ⁻¹ → AΣ₀⁻¹`, induced by `C` (`C(Σ) ⊂ Σ₀`). -/
noncomputable def cBar : D ⥤ D₀ :=
  Localization.lift (C ⋙ L₀) (fun _ _ f hf => Localization.inverts L₀ V₀ _ (hC f hf)) L

noncomputable instance : Localization.Lifting L₀ V₀ L (rhoLoc hV L₀ L) :=
  Localization.liftingLift _ _ _

noncomputable instance : Localization.Lifting L V (C ⋙ L₀) (cBar L₀ L hC) :=
  Localization.liftingLift _ _ _

/-- `L₀ ⋙ ρ ⋙ C̄ ≅ C ⋙ L₀`. -/
noncomputable instance liftingRhoC :
    Localization.Lifting L₀ V₀ (C ⋙ L₀) (rhoLoc hV L₀ L ⋙ cBar L₀ L hC) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Localization.Lifting.iso L₀ V₀ L (rhoLoc hV L₀ L)) _ ≪≫
    Localization.Lifting.iso L V (C ⋙ L₀) (cBar L₀ L hC)⟩

/-- `L ⋙ C̄ ⋙ ρ ≅ C ⋙ L`. -/
noncomputable instance liftingCRho :
    Localization.Lifting L V (C ⋙ L) (cBar L₀ L hC ⋙ rhoLoc hV L₀ L) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Localization.Lifting.iso L V (C ⋙ L₀) (cBar L₀ L hC)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft C (Localization.Lifting.iso L₀ V₀ L (rhoLoc hV L₀ L))⟩

variable (i : 𝟭 A ⟶ C) (hi : ∀ X, V (i.app X))

/-- `C ⋙ L ≅ L`, the inverse of `L(i)`. -/
noncomputable def invI : C ⋙ L ≅ L :=
  NatIso.ofComponents (fun X => haveI := Localization.inverts L V _ (hi X)
    (asIso (L.map (i.app X))).symm) (fun {X Y} f => by
      have := Localization.inverts L V _ (hi X)
      have := Localization.inverts L V _ (hi Y)
      change L.map (C.map f) ≫ inv (L.map (i.app Y)) = inv (L.map (i.app X)) ≫ L.map f
      rw [IsIso.eq_inv_comp, ← Category.assoc, ← L.map_comp, IsIso.comp_inv_eq, ← L.map_comp]
      exact congrArg L.map (i.naturality f).symm)

/-- The unit `i : id → C̄ ρ` on `AΣ₀⁻¹`, induced by `i`. -/
noncomputable def uniteP : 𝟭 D₀ ⟶ rhoLoc hV L₀ L ⋙ cBar L₀ L hC :=
  Localization.liftNatTrans L₀ V₀ L₀ (C ⋙ L₀) _ _ (Functor.whiskerRight i L₀)

/-- The counit `p : ρ C̄ → id` on `AΣ⁻¹`, induced by `i⁻¹` (`p_X = i_X⁻¹`). -/
noncomputable def coUniteP : cBar L₀ L hC ⋙ rhoLoc hV L₀ L ≅ 𝟭 D :=
  Localization.liftNatIso L V (C ⋙ L) L _ _ (invI L i hi)

lemma uniteP_app (X : A) : (uniteP hV L₀ L hC i).app (L₀.obj X) =
    L₀.map (i.app X) ≫ (Localization.Lifting.iso L V (C ⋙ L₀) (cBar L₀ L hC)).inv.app X ≫
      (cBar L₀ L hC).map ((Localization.Lifting.iso L₀ V₀ L (rhoLoc hV L₀ L)).inv.app X) := by
  simp [uniteP, Localization.liftNatTrans_app, liftingRhoC]

lemma coUniteP_app (X : A) : (coUniteP hV L₀ L hC i hi).hom.app (L.obj X) =
    (rhoLoc hV L₀ L).map ((Localization.Lifting.iso L V (C ⋙ L₀) (cBar L₀ L hC)).hom.app X) ≫
      (Localization.Lifting.iso L₀ V₀ L (rhoLoc hV L₀ L)).hom.app (C.obj X) ≫
        (invI L i hi).hom.app X := by
  simp [coUniteP, Localization.liftNatIso, Localization.liftNatTrans_app, liftingCRho]

lemma triangle_gauche :
    Functor.whiskerRight (uniteP hV L₀ L hC i) (rhoLoc hV L₀ L) ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (rhoLoc hV L₀ L) (coUniteP hV L₀ L hC i hi).hom =
      NatTrans.id (𝟭 D₀ ⋙ rhoLoc hV L₀ L) :=
  LeanPool.FundamentalLocalizers.left_triangle hV L₀ L hC i hi

lemma triangle_droit (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _) :
    Functor.whiskerLeft (cBar L₀ L hC) (uniteP hV L₀ L hC i) ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (coUniteP hV L₀ L hC i hi).hom (cBar L₀ L hC) =
      NatTrans.id (cBar L₀ L hC ⋙ 𝟭 D₀) :=
  LeanPool.FundamentalLocalizers.right_triangle hV L₀ L hC i hi r hr₁ hr₂

/-- The adjunction `ρ ⊣ C̄` of p. 121 (unit `i`, counit `p = i⁻¹`), whose second triangle identity
is the Lemme of p. 122. With `A = Cat_{/S}`, `Σ₀ = W_S^d`, `Σ = W_S`, this is IV of the
Théorème-Scholie (p. 126): `ρ` is left adjoint to the induction functor `i = C̄`. -/
@[montpellier "157-2, 121"]
noncomputable def adjonction_p121 (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _) :
    rhoLoc hV L₀ L ⊣ cBar L₀ L hC :=
  Adjunction.mkOfUnitCounit
    { unit := uniteP hV L₀ L hC i
      counit := (coUniteP hV L₀ L hC i hi).hom
      left_triangle := triangle_gauche hV L₀ L hC i hi
      right_triangle := triangle_droit hV L₀ L hC i hi r hr₁ hr₂ }

include hV hi in
/-- IV of the Théorème-Scholie (p. 127): « les foncteurs `i, j` sont pleinement fidèles »; here
`C̄`, whose counit is invertible. -/
@[montpellier "157-2, 127"]
theorem cBar_pleinementFidele (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _) :
    Nonempty (cBar L₀ L hC).FullyFaithful := by
  have : IsIso (adjonction_p121 hV L₀ L hC i hi r hr₁ hr₂).counit := by
    change IsIso (coUniteP hV L₀ L hC i hi).hom
    infer_instance
  exact ⟨(adjonction_p121 hV L₀ L hC i hi r hr₁ hr₂).fullyFaithfulROfIsIsoCounit⟩

end Adjonction

end Grothendieck.Folder157
