/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart03c
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits
public import StacksFrontier.AlgebraicGeometry.Cohomology.Cech.AffineVanishing
public import StacksFrontier.AlgebraicGeometry.RelativeMayerVietoris.Qcoh
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde
public import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.AffineTensor
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, parts 03–06: quasi-coherent modules

The sheaf `M~` associated to an `A`-module `M`: exactness of `M ↦ M~`, tensor products, inverse
and direct images for a morphism of affine schemes, vanishing of the cohomology on an affine
scheme; direct images and inductive limits of quasi-coherent modules on arbitrary schemes. Except
for the exactness, these are results of AxiomMath/Stacks (tags 01HV, 01I8, 01I9, 01IB, 01LC,
01LA).

## References

* the Buffalo lectures on algebraic geometry (1973), videos `51wmmpHand0`, `thSz9ZHDK9o` and
  `Oqhr-Gt66es` (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

universe u

namespace Buffalo.AG

noncomputable section

/-! ### Exactness and tensor products -/

section Exactness

variable {R : CommRingCat.{u}}

/-- The homomorphism `M~(U) → N~(U)` induced by an injective homomorphism `M → N` is injective: a
section is a family of elements of the localizations, and localization is exact. -/
theorem tilde_map_app_injective {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (hf : Function.Injective f.hom) (U : (Spec R).Opensᵒᵖ) :
    Function.Injective ((tilde.map f).val.app U) := by
  have hloc (p : PrimeSpectrum R) :
      Function.Injective (StructureSheaf.Localizations.comapFun f.hom p) := by
    intro a b hab
    induction a using LocalizedModule.induction_on with | h a s => ?_
    induction b using LocalizedModule.induction_on with | h b t => ?_
    simp only [StructureSheaf.Localizations.comapFun_mk, LocalizedModule.mk_eq,
      Submonoid.smul_def] at hab ⊢
    obtain ⟨c, hc⟩ := hab
    refine ⟨⟨c.val, c.property⟩, hf ?_⟩
    rw [map_smul, map_smul, map_smul, map_smul]
    exact hc
  intro s t hst
  exact Subtype.ext (funext fun p => hloc p.val (congrArg (fun x => x.val p) hst))

theorem mono_tilde_map {M N : ModuleCat.{u} R} (f : M ⟶ N) [Mono f] : Mono (tilde.map f) :=
  (SheafOfModules.forget _).mono_of_mono_map <| PresheafOfModules.mono_of_injective fun U =>
    tilde_map_app_injective f ((ModuleCat.mono_iff_injective f).mp ‹_›) U

variable (R) in
/-- thSz9ZHDK9o-3728 (1:02:08) [prop] The functor `M ↦ M~` is exact (it commutes with finite
projective and inductive limits); it commutes with arbitrary inductive limits by `prop_3728`, and
with the tensor product by `prop_4112_iso`. -/
@[buffalo "thSz9ZHDK9o-3728"]
theorem prop_3728_exact :
    PreservesFiniteLimits (tilde.functor R) ∧ PreservesFiniteColimits (tilde.functor R) := by
  refine ⟨?_, inferInstance⟩
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hS
  have := hS.mono_f
  exact ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mp inferInstance
    S hS).1, mono_tilde_map S.f⟩

end Exactness

/-- thSz9ZHDK9o-4112 (1:08:32) [prop] `(M ⊗_A N)~ ≃ M~ ⊗_{𝒪_X} N~`, the tensor product of sheaves
of modules being the sheaf associated to the presheaf of tensor products; the isomorphism sends
the section `m ⊗ n` to the tensor product of the sections `m` and `n`
(`tildeTensorIso_hom_tmul`). -/
@[buffalo "thSz9ZHDK9o-4112", buffalo "thSz9ZHDK9o-3728"]
def prop_4112_iso (R : CommRingCat.{u}) (M N : ModuleCat.{u} R) :
    tilde (M ⊗ N) ≅ specTensorSheaf R (tilde M) (tilde N) :=
  tildeTensorIso R M N

/-- thSz9ZHDK9o-4112 (1:08:32) [prop] The isomorphism `(M ⊗_A N)~ ≃ M~ ⊗ N~` is natural in `M` and
`N`. -/
@[buffalo "thSz9ZHDK9o-4112"]
theorem prop_4112_natural (R : CommRingCat.{u}) {M M' N N' : ModuleCat.{u} R} (f : M ⟶ M')
    (g : N ⟶ N') : tilde.map (f ⊗ₘ g) ≫ (prop_4112_iso R M' N').hom =
      (prop_4112_iso R M N).hom ≫ tildeTensorSheafMap R f g :=
  tildeTensorIso_natural R f g

/-! ### Inverse and direct images for affine schemes -/

/-- thSz9ZHDK9o-9961 (2:46:01) [prop] For a homomorphism `φ : A → B`, `φ^* M~ ≃ (M ⊗_A B)~`,
naturally in the `A`-module `M`: the inverse image corresponds to the extension of scalars. -/
@[buffalo "thSz9ZHDK9o-9961"]
def prop_9961_iso (A B : CommRingCat.{u}) (φ : A ⟶ B) :
    tilde.functor A ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor B :=
  pullbackTildeIso A B φ

/-- thSz9ZHDK9o-34651 (9:37:31) [prop] For `f : Spec A ⟶ Spec K` and an `A`-module `M`, the direct
image `f_* M~` is the sheaf associated to `M` viewed as a `K`-module, naturally in `M`. -/
@[buffalo "thSz9ZHDK9o-34651"]
def prop_34651_iso (K A : CommRingCat.{u}) (φ : K ⟶ A) :
    tilde.functor A ⋙ Scheme.Modules.pushforward (Spec.map φ) ≅
      ModuleCat.restrictScalars φ.hom ⋙ tilde.functor K :=
  pushforwardTildeIso K A φ

/-! ### Cohomology of affine schemes -/

/-- 51wmmpHand0-37457 (10:24:17) [prop] For `i > 0`, `H^i(Spec A, M~) = 0`, the cohomology being
the right derived functor of the global sections on the `𝒪_X`-modules. (`M~` is a sheaf with
sections `M_f` on `X_f`: mathlib's `tilde`.) -/
@[buffalo "51wmmpHand0-37457"]
theorem prop_37457_acyclic (A : CommRingCat.{u}) (M : ModuleCat.{u} A) (i : ℕ) (hi : 0 < i) :
    IsZero (Hgroup (Spec A).ringCatSheaf ⊤ i (tilde M)) :=
  Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen (Spec A) (tilde M) ⊤
    (isAffineOpen_top _) i hi

/-! ### Quasi-coherent modules on arbitrary schemes -/

/-- Oqhr-Gt66es-16474 (4:34:34) [prop] If `f : X ⟶ S` is quasi-compact and quasi-separated
("coherent" in the lectures) and `F` is a quasi-coherent `𝒪_X`-module, `f_* F` is quasi-coherent.
This is also the first assertion of 4647 (1:17:27). -/
@[buffalo "Oqhr-Gt66es-16474", buffalo "Oqhr-Gt66es-4647"]
theorem prop_16474 {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : X.Modules) [F.IsQuasicoherent] :
    ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent :=
  Stacks.AlgebraicGeometry.RelativeMayerVietoris.pushforward_isQuasicoherent f F

/-- thSz9ZHDK9o-36274 (10:04:34) [prop] An inductive limit of quasi-coherent `𝒪_S`-modules is
quasi-coherent, for an arbitrary scheme `S`. -/
@[buffalo "thSz9ZHDK9o-36274"]
theorem prop_36274_scheme {S : Scheme.{u}} {J : Type u} [SmallCategory J] (D : J ⥤ S.Modules)
    (hD : ∀ j, (D.obj j).IsQuasicoherent) {c : Cocone D} (hc : IsColimit c) :
    c.pt.IsQuasicoherent :=
  Stacks.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_of_isColimit hD hc

end

end Buffalo.AG
