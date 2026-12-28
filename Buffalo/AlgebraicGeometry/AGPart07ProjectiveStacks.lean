/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07AmpleConeStacks
public import Buffalo.AlgebraicGeometry.AGPart07AmpleStacks
public import Buffalo.AlgebraicGeometry.AGPart07QuasiAffineStacks
public import StacksFrontier.AlgebraicGeometry.AmpleRelativeFiniteType.VeryAmple
public import StacksFrontier.AlgebraicGeometry.AmpleCharacterization.NineClauses
public import StacksFrontier.AlgebraicGeometry.AmplePullbackDatum.Composition
public import StacksFrontier.AlgebraicGeometry.ChowNoetherian.Refinements
public import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective
public import StacksFrontier.AlgebraicGeometry.Limits.ChowLemmaAffineBase
public import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.PseudoMorphism
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SectionClosedImmersion
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundleProperFiniteType.Basic
public import StacksFrontier.AlgebraicGeometry.ProperCoherentImage.ChowProjective
public import StacksFrontier.AlgebraicGeometry.RelativeAmpleBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.TensorPowerProduct.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: projective bundles, ample and very ample sheaves

For a quasi-coherent module `E` on a scheme `Y`, `ℙ(E)` is `Proj` of the symmetric algebra of `E`
(`Stacks.SymGraded.schemeProjectiveBundle`). The statements on projective, ample and very ample are
deduced from the development of Stacks 01OA to 02NO in the AxiomMath/Stacks library.

## Main results

* `Buffalo.AG.Part07.def_25093`, `prop_25222_scheme`, `prop_25350_scheme`, `prop_30771_scheme`,
  `prop_30835_scheme`: projective morphisms.
* `Buffalo.AG.Part07.thm_28486`: Chow's lemma.
* `Buffalo.AG.Part07.def_25800`, `prop_31756_iff`, `prop_32333_scheme`: ample against very ample.
* `Buffalo.AG.Part07.prop_26840_scheme`, `prop_32398_scheme`, `prop_31560`, `prop_30898_scheme`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (6:58:13 to 8:59:58)
* Stacks Project, tags 01OD, 01PS, 01Q3, 01VM, 01VT, 01W8, 01WC, 0200, 0B3I, 0890, 0893, 0C4K
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory

universe u

namespace Buffalo.AG.Part07

section Projective

/-- Oqhr-Gt66es-25093 (6:58:13) [def] `f : X ⟶ Y` is projective if there is a closed immersion over
`Y` of `X` into `ℙ(E)`, with `E` quasi-coherent of finite type over `Y`. -/
@[buffalo "Oqhr-Gt66es-25093"]
theorem def_25093 {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsProjective f ↔ ∃ (E : Y.Modules) (_ : E.IsQuasicoherent) (_ : E.IsFiniteType)
      (hqc : Stacks.SymGraded.IsQuasicoherentPieces E)
      (i : X ⟶ (Stacks.SymGraded.schemeProjectiveBundle E hqc).scheme),
      IsClosedImmersion i ∧ i ≫ (Stacks.SymGraded.schemeProjectiveBundle E hqc).toBase = f :=
  Iff.rfl

/-- Oqhr-Gt66es-25093 (6:58:13) [def] (complement) `f : X ⟶ Y` is quasi-projective in the naive
sense if there is a quasi-compact immersion over `Y` of `X` into `ℙ(E)`, with `E` quasi-coherent of
finite type over `Y`. -/
@[buffalo "Oqhr-Gt66es-25093"]
def IsNaivelyQuasiProjective {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ (E : Y.Modules) (_ : E.IsQuasicoherent) (_ : E.IsFiniteType)
    (hqc : Stacks.SymGraded.IsQuasicoherentPieces E)
    (i : X ⟶ (Stacks.SymGraded.schemeProjectiveBundle E hqc).scheme),
    IsImmersion i ∧ QuasiCompact i ∧
      i ≫ (Stacks.SymGraded.schemeProjectiveBundle E hqc).toBase = f

/-- A projective morphism is quasi-projective in the naive sense. -/
theorem IsNaivelyQuasiProjective.of_isProjective {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : IsProjective f) : IsNaivelyQuasiProjective f := by
  obtain ⟨E, h₁, h₂, hqc, i, hi, h⟩ := hf
  exact ⟨E, h₁, h₂, hqc, i, inferInstance, inferInstance, h⟩

/-- Oqhr-Gt66es-25222 (7:00:22) [prop] and 28613 (7:56:53) [prop] If `E` is quasi-coherent, `ℙ(E)`
is separated over `Y`; if moreover `E` is of finite type, `ℙ(E)` is of finite type over `Y`, and
proper. -/
@[buffalo "Oqhr-Gt66es-25222", buffalo "Oqhr-Gt66es-28613"]
theorem prop_25222_scheme {Y : Scheme.{u}} (E : Y.Modules) [E.IsQuasicoherent]
    (hqc : Stacks.SymGraded.IsQuasicoherentPieces E) :
    IsSeparated (Stacks.SymGraded.schemeProjectiveBundle E hqc).toBase ∧
      (E.IsFiniteType → LocallyOfFiniteType (Stacks.SymGraded.schemeProjectiveBundle E hqc).toBase ∧
        QuasiCompact (Stacks.SymGraded.schemeProjectiveBundle E hqc).toBase ∧
        IsProper (Stacks.SymGraded.schemeProjectiveBundle E hqc).toBase) := by
  refine ⟨Stacks.SymGraded.isSeparated_projectiveBundleToBase E, fun _ => ?_⟩
  have h := isProper_schemeProjectiveBundleToBase E hqc
  exact ⟨inferInstance, inferInstance, h⟩

/-- Oqhr-Gt66es-25350 (7:02:30) [prop] and 27544 (7:39:04) [prop] (projective half) Projective
morphisms, in the sense of closed subschemes of some `ℙ(E)`, are stable under base change. -/
@[buffalo "Oqhr-Gt66es-25350", buffalo "Oqhr-Gt66es-27544"]
theorem prop_25350_scheme {X Y X' Y' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {g : Y' ⟶ Y} (h : IsPullback p f' f g) (hf : IsProjective f) : IsProjective f' :=
  IsProjective.of_isPullback h.flip hf

/-- Oqhr-Gt66es-30771 (8:32:51) [prop] and 28411 (7:53:31) [prop] (first half) A projective morphism
is proper; a proper morphism is separated and universally closed. -/
@[buffalo "Oqhr-Gt66es-30771", buffalo "Oqhr-Gt66es-28411"]
theorem prop_30771_scheme {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (IsProjective f → IsProper f) ∧ (IsProper f → IsSeparated f ∧ UniversallyClosed f) :=
  ⟨fun hf => isProper_of_isLocallyProjective hf.isLocallyProjective,
    fun _ => ⟨inferInstance, inferInstance⟩⟩

/-- Oqhr-Gt66es-30835 (8:33:55) [prop] Closed immersions are finite, finite morphisms are projective
and projective morphisms are quasi-projective. -/
@[buffalo "Oqhr-Gt66es-30835"]
theorem prop_30835_scheme {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (IsClosedImmersion f → IsFinite f) ∧ (IsFinite f → IsProjective f) ∧
      (IsProjective f → IsQuasiProjective f) :=
  ⟨fun _ => inferInstance, fun _ => Stacks.FiniteMorphismProjective.isProjective_of_isFinite f,
    fun hf => hf.isQuasiProjective⟩

/-- Oqhr-Gt66es-30898 (8:34:58) [prop] Affine morphisms and quasi-compact immersions are
quasi-affine; a quasi-affine morphism of finite type is quasi-projective. -/
@[buffalo "Oqhr-Gt66es-30898"]
theorem prop_30898_scheme {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (IsAffineHom f → IsQuasiAffineHom f) ∧ (IsImmersion f → QuasiCompact f → IsQuasiAffineHom f) ∧
      (IsQuasiAffineHom f → LocallyOfFiniteType f → IsQuasiProjective f) :=
  ⟨fun _ => inferInstance, fun _ h => (prop_33935_scheme (Z := Y).1 f).2 h, fun h h' =>
    ⟨⟨h', inferInstance⟩, Stacks.Ample.unitModule X, inferInstance, (prop_27098_scheme f).1.2 h⟩⟩

/-- Oqhr-Gt66es-28486 (7:54:46) [thm] Chow's lemma: for every proper scheme `X` over a field `k`
there are a projective `k`-scheme `X'` and a proper surjective `k`-morphism `π : X' ⟶ X` which is an
isomorphism over a dense open `U` of `X` with dense inverse image; `π` is itself projective. -/
@[buffalo "Oqhr-Gt66es-28486"]
theorem thm_28486 (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    ∃ (X' : Scheme.{u}) (π : X' ⟶ X) (U : X.Opens), IsProjective (π ≫ f) ∧ IsProper π ∧
      IsProjective π ∧ Surjective π ∧ Dense (U : Set X) ∧ Dense ((π ⁻¹ᵁ U : X'.Opens) : Set X') ∧
      IsIso (π ∣_ U) := by
  obtain ⟨n, X₀, π₀, i₀, U, h₁, h₂, h₃, h₄, hU, h₅⟩ :=
    hasChowModificationIsoOnDenseOpen_of_isAffine f
  let i₁ : X₀ ⟶ ProjectiveSpace n (Spec (.of k)) := i₀
  have : IsImmersion i₁ := h₃
  obtain ⟨X', π, i, h₁, h₂, h₃, h₄, -, h₅, h₆⟩ :=
    exists_isSchemeTheoreticallyDense_chowModification f π₀ i₁ U h₄ hU h₅
  refine ⟨X', π, U, ?_, h₁, isProjective_chowModification π i h₄, h₂, hU, ?_, h₅⟩
  · have : IsImmersion (Y := projectiveSpaceOver n (Spec (.of k))) i := h₃
    exact (isProjectiveMorphism_of_isImmersion_projectiveSpaceOver i h₄.symm).isProjective
  · exact dense_of_isSchemeTheoreticallyDense _ h₆

end Projective

section Ample

open Stacks.Ample Stacks.AmpleLocallyClosed
open Stacks.AlgebraicGeometry.RelativeProj (relativeProj)
open Stacks.Tag01VMRelativeVeryAmple (symAlgebra)

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules) [IsInvertibleModule X L]

/-- Oqhr-Gt66es-25800 (7:10:00) [def] The invertible sheaf `L` on `X` is very ample relative to
`f : X ⟶ Y` if there are a quasi-coherent module `E` on `Y` and an immersion `i : X ⟶ ℙ(E)` over `Y`
such that `L` is the inverse image of the fundamental sheaf `𝒪(1)` of `ℙ(E)`; the quotient
`f^*E ⟶ L` is the inverse image of the canonical one on `ℙ(E)`. -/
@[buffalo "Oqhr-Gt66es-25800"]
theorem def_25800 :
    Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f L ↔
      ∃ (E : S.Modules) (hE : E.IsQuasicoherent),
        have := hE
        ∃ i : X ⟶ (relativeProj (symAlgebra E)).scheme,
          IsImmersion i ∧ i ≫ (relativeProj (symAlgebra E)).toBase = f ∧
            Nonempty (L ≅ (Scheme.Modules.pullback i).obj (Stacks.Tag01VMVeryAmple.twistOne E)) :=
  Iff.rfl

/-- Oqhr-Gt66es-32333 (8:58:53) [prop] and 26648 (7:24:08) [prop] For `f` quasi-compact, if a power
`L^{⊗ n}`, `n > 0`, is very ample relative to `Y`, then `L` is ample relative to `Y`. If `f` is of
finite type and `Y` is affine, conversely `L` ample relative to `Y` implies that `L^{⊗ n}` is very
ample for all `n` large enough. -/
@[buffalo "Oqhr-Gt66es-32333", buffalo "Oqhr-Gt66es-26648"]
theorem prop_32333_scheme [QuasiCompact f] :
    ((∃ n : ℕ, 1 ≤ n ∧
      Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f (tensorPowModule X L (n : ℤ))) →
      Stacks.RelativeAmple.IsRelativelyAmple f L) ∧
    (∀ [IsAffine S] [LocallyOfFiniteType f], Stacks.RelativeAmple.IsRelativelyAmple f L →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f (tensorPowModule X L (n : ℤ))) :=
  ⟨Stacks.AmpleRelativeFiniteType.isRelativelyAmple_of_exists_isRelativelyVeryAmple f L
      inferInstance,
    fun {_ _} h => ((Stacks.AmpleRelativeFiniteType.tfae_six f L).out 2 4).1 h⟩

/-- Oqhr-Gt66es-31756 (8:49:16) [prop] For `X` of finite type over an affine `Y`, `L` is ample if
and only if some power `L^{⊗ n}`, `n > 0`, is very ample relative to `Y`, and if and only if all
the powers of large exponent are. The « if » part without finiteness is `prop_31756`. -/
@[buffalo "Oqhr-Gt66es-31756"]
theorem prop_31756_iff [IsAffine S] [LocallyOfFiniteType f] [QuasiCompact f] :
    (IsAmple X L ↔ ∃ n : ℕ, 1 ≤ n ∧
      Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f (tensorPowModule X L (n : ℤ))) ∧
    (IsAmple X L ↔ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f (tensorPowModule X L (n : ℤ))) :=
  ⟨Stacks.AmpleRelativeFiniteType.isAmple_iff_exists_isRelativelyVeryAmple f L,
    Stacks.AmpleRelativeFiniteType.isAmple_iff_eventually_isRelativelyVeryAmple f L⟩

/-- Oqhr-Gt66es-26840 (7:27:20) [prop] Sheaves ample relative to the base are stable under base
change; on a given scheme the tensor product of two ample invertible sheaves is ample; for `n > 0`,
`L` is ample if and only if `L^{⊗ n}` is. -/
@[buffalo "Oqhr-Gt66es-26840"]
theorem prop_26840_scheme :
    (∀ {S' : Scheme.{u}} (g : S' ⟶ S), Stacks.RelativeAmple.IsRelativelyAmple f L →
      Stacks.RelativeAmple.IsRelativelyAmple (pullback.snd f g)
        (pullbackModule (pullback.fst f g) L)) ∧
    (∀ (M : X.Modules) [IsInvertibleModule X M], IsAmple X L → IsAmple X M →
      IsAmple X (Stacks.RelativeVeryAmple.tensorModules X L M)) ∧
    ∀ n : ℕ, 1 ≤ n → (IsAmple X L ↔ IsAmple X (tensorPowModule X L (n : ℤ))) := by
  exact ⟨fun g h =>
      Stacks.RelativeAmpleBaseChange.isRelativelyAmple_modulePullback_unconditional f g L h,
    fun M _ hL hM => isAmple_tensor L M hL hM, fun n hn => prop_26840 L n hn⟩

/-- Oqhr-Gt66es-32398 (8:59:58) [prop] (ample case) Let `f : X ⟶ Y`, `g : Y ⟶ Z` with `Z`
quasi-compact, `L` ample relative to `f` and `M` ample relative to `g`. Then `L ⊗ f^* M^{⊗ n}` is
ample relative to `g ∘ f` for all `n` large enough. -/
@[buffalo "Oqhr-Gt66es-32398"]
theorem prop_32398_scheme {Z : Scheme.{u}} [CompactSpace Z] (g : S ⟶ Z) (M : S.Modules)
    [IsInvertibleModule S M] (hL : Stacks.RelativeAmple.IsRelativelyAmple f L)
    (hM : Stacks.RelativeAmple.IsRelativelyAmple g M) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Stacks.RelativeAmple.IsRelativelyAmple (f ≫ g)
      (Stacks.AmplePullbackPart1.tensorPullbackPowModule f L M n) :=
  Stacks.AmplePullbackDatum.exists_threshold_isRelativelyAmple_comp f g L M hL hM

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-- Oqhr-Gt66es-31560 (8:46:00) [prop] For `X` quasi-compact and quasi-separated, `L` is ample if
and only if for every quasi-coherent `F` of finite type `F ⊗ L^{⊗ n}` is generated by its global
sections for `n` large; and if and only if every quasi-coherent ideal of finite type is a quotient
of a finite sum of copies of some `L^{⊗ -n}`, `n > 0`, that is, becomes generated by finitely many
sections after a twist by `L^{⊗ n}`. -/
@[buffalo "Oqhr-Gt66es-31560"]
theorem prop_31560 [CompactSpace X] [QuasiSeparatedSpace X] :
    (IsAmple X L ↔ ∀ F : X.Modules, F.IsQuasicoherent →
      SheafOfModules.IsFiniteType.{u, u, u} F → ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n →
        SheafOfModules.IsGeneratedByGlobalSections.{u, u, u}
          ((F ⊗ tensorPowModule X L n : X.Modules))) ∧
    (IsAmple X L ↔ ∀ (J : X.Modules) (j : J ⟶ unitModule X), Mono j → J.IsQuasicoherent →
      SheafOfModules.IsFiniteType.{u, u, u} J → ∃ (n : ℤ) (ι : Type u) (_ : Finite ι), 0 < n ∧
        ∃ (b : Bicone fun _ : ι => tensorPowModule X L (-n)) (_ : b.IsBilimit) (p : b.pt ⟶ J),
          Epi p) := by
  constructor
  · refine ((Stacks.AmpleCharacterization.tfae_isAmple (L := L)).out 1 7).trans ?_
    exact ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩
  · refine ((Stacks.AmpleCharacterization.tfae_isAmple (L := L)).out 1 9).trans ?_
    exact ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩

/-- Oqhr-Gt66es-31560 (8:46:00) [prop] (second assertion) For `X` quasi-compact and quasi-separated,
`L` is ample if and only if for every quasi-coherent ideal `J` of finite type, `J ⊗ L^{⊗ n}` is
generated by its global sections for `n` large. -/
@[buffalo "Oqhr-Gt66es-31560"]
theorem prop_31560_ideal [CompactSpace X] [QuasiSeparatedSpace X] :
    IsAmple X L ↔ ∀ (J : X.Modules) (j : J ⟶ unitModule X), Mono j → J.IsQuasicoherent →
      SheafOfModules.IsFiniteType.{u, u, u} J → ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n →
        SheafOfModules.IsGeneratedByGlobalSections.{u, u, u}
          ((J ⊗ tensorPowModule X L n : X.Modules)) := by
  refine ⟨fun h J _ _ hJ hJ' => (prop_31560 L).1.1 h J hJ hJ', fun h => ?_⟩
  refine (prop_31560 L).2.2 fun J j hj hJ hJ' => ?_
  obtain ⟨n₀, hgen⟩ := h J j hj hJ hJ'
  obtain ⟨σ₀⟩ := hgen (max n₀ 1) (le_max_left _ _)
  obtain ⟨σ, hfin⟩ := Stacks.AmpleEventualGeneration.isFinGen_of_generatingSections
    (Stacks.AmpleCharacterization.isFiniteType_tensor J (tensorPowModule X L (max n₀ 1)) hJ'
      (Stacks.AmpleEventualGeneration.isFiniteType_of_isInvertibleModule _)) σ₀
  have : Finite σ.I := hfin
  obtain ⟨b, hb, p, hp, -⟩ := Stacks.AmpleGlobalGeneration.exists_epi_biproduct_of_epi_free L
    (max n₀ 1) J ((J ⊗ tensorPowModule X L (max n₀ 1)).freeHomEquiv.symm σ.s) σ.epi
  exact ⟨max n₀ 1, σ.I, hfin, lt_of_lt_of_le zero_lt_one (le_max_right _ _), b, hb, p, hp⟩

end Ample

end Buffalo.AG.Part07
