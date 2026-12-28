/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07BundleQuotientsStacks
public import Buffalo.AlgebraicGeometry.AGPart07TensorQuotientStacks
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: the projective bundle of a twisted module

For a quasi-coherent module `E` and an invertible module `I` on `Y`, the projective bundles `ℙ(E)`
and `ℙ(E ⊗ I)` are isomorphic over `Y`, and the fundamental sheaf of `ℙ(E ⊗ I)` corresponds to that
of `ℙ(E)` twisted by the inverse image of `I`. The morphism `ℙ(E) ⟶ ℙ(E ⊗ I)` is given by the
fundamental quotient of `ℙ(E)`, twisted; it is an isomorphism because twisting is a bijection from
the invertible quotients of `E_T` to those of `(E ⊗ I)_T`, for every `T` over `Y`.

## Main results

* `Buffalo.AG.Part07.twistQuotient`: the quotient `(E ⊗ I)_T ⟶ L ⊗ I_T` given by `E_T ⟶ L`.
* `Buffalo.AG.Part07.Classifies`: the morphism to `ℙ(E)` given by a quotient of `f^*E`.
* `Buffalo.AG.Part07.prop_32997`: the isomorphism `ℙ(E) ≅ ℙ(E ⊗ I)`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (9:09:57)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.RelativeProj Stacks.Divisors Buffalo.AG.Part07.BundleQuotient
open Buffalo.AG.Part07.TensorQuotient

universe u

namespace Buffalo.AG.Part07

section Quotients

variable {Y T : Scheme.{u}} (f : T ⟶ Y) {E : Y.Modules} (I : Y.Modules)

theorem isInvertible_pullback' (hI : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj
      Y.ringCatSheaf.property I) :
    AlgebraicGeometry.SheafOfModules.IsInvertible T.sheaf.obj T.ringCatSheaf.property
      ((Scheme.Modules.pullback f).obj I) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
    (@Stacks.Modules.isInvertible_pullback _ _ f I
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hI))

theorem tensorMor_right_id {M M' : T.Modules} (a : M ⟶ M') (K : T.Modules) :
    tensorMor a (𝟙 K) = (twistFunctor K).map a := by
  have h : twistMap M' (𝟙 K) = 𝟙 _ := CategoryTheory.Functor.map_id _ K
  rw [tensorMor, h, Category.comp_id]

/-- For a module `I` on `Y` and `f : T ⟶ Y`, the morphism `f^*(E ⊗ I) ⟶ L ⊗ f^*I` given by a
morphism `f^*E ⟶ L`. -/
def twistQuotient {L : T.Modules} (q : (Scheme.Modules.pullback f).obj E ⟶ L) :
    (Scheme.Modules.pullback f).obj ((twistFunctor I).obj E) ⟶
      (twistFunctor ((Scheme.Modules.pullback f).obj I)).obj L :=
  (pullbackTwistIso f E I).hom ≫ tensorMor q (𝟙 _)

instance epi_twistQuotient {L : T.Modules} (q : (Scheme.Modules.pullback f).obj E ⟶ L) [Epi q] :
    Epi (twistQuotient f I q) := by
  have := epi_tensorMor q (𝟙 ((Scheme.Modules.pullback f).obj I))
  exact epi_comp _ _

variable (hI : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property I)

include hI in
/-- Two quotients with isomorphic twists are isomorphic. -/
theorem exists_iso_of_twistQuotient {L L' : T.Modules}
    (q : (Scheme.Modules.pullback f).obj E ⟶ L) (q' : (Scheme.Modules.pullback f).obj E ⟶ L')
    (α : (twistFunctor ((Scheme.Modules.pullback f).obj I)).obj L ≅
      (twistFunctor ((Scheme.Modules.pullback f).obj I)).obj L')
    (hα : twistQuotient f I q ≫ α.hom = twistQuotient f I q') : ∃ i : L ≅ L', q ≫ i.hom = q' := by
  have := isInvertible_pullback' f I hI
  have := isEquivalence_twistFunctor ((Scheme.Modules.pullback f).obj I)
  refine ⟨(twistFunctor ((Scheme.Modules.pullback f).obj I)).preimageIso α, ?_⟩
  apply (twistFunctor ((Scheme.Modules.pullback f).obj I)).map_injective
  rw [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
  rw [twistQuotient, twistQuotient, Category.assoc, cancel_epi, tensorMor_right_id,
    tensorMor_right_id] at hα
  exact hα

include hI in
/-- Every invertible quotient of `f^*(E ⊗ I)` is the twist of an invertible quotient of
`f^*E`. -/
theorem exists_twistQuotient_iso {N : T.Modules}
    (hN : AlgebraicGeometry.SheafOfModules.IsInvertible T.sheaf.obj T.ringCatSheaf.property N)
    (r : (Scheme.Modules.pullback f).obj ((twistFunctor I).obj E) ⟶ N) [Epi r] :
    ∃ (L : T.Modules) (_ : AlgebraicGeometry.SheafOfModules.IsInvertible T.sheaf.obj
        T.ringCatSheaf.property L) (q : (Scheme.Modules.pullback f).obj E ⟶ L) (_ : Epi q)
      (i : (twistFunctor ((Scheme.Modules.pullback f).obj I)).obj L ≅ N),
      twistQuotient f I q ≫ i.hom = r := by
  have hJ := isInvertible_pullback' f I hI
  have := isEquivalence_twistFunctor ((Scheme.Modules.pullback f).obj I)
  let G := twistFunctor ((Scheme.Modules.pullback f).obj I)
  let ε : G.obj (G.objPreimage N) ≅ N := G.objObjPreimageIso N
  let q : (Scheme.Modules.pullback f).obj E ⟶ G.objPreimage N :=
    G.preimage ((pullbackTwistIso f E I).inv ≫ r ≫ ε.inv)
  have hq : G.map q = (pullbackTwistIso f E I).inv ≫ r ≫ ε.inv := G.map_preimage _
  have hepi : Epi q := by
    have : Epi (G.map q) := by
      rw [hq]
      infer_instance
    exact G.epi_of_epi_map this
  refine ⟨G.objPreimage N, isInvertible_of_twist _ _ _ ε hN hJ, q, hepi, ε, ?_⟩
  rw [twistQuotient, tensorMor_right_id]
  change ((pullbackTwistIso f E I).hom ≫ G.map q) ≫ ε.hom = r
  rw [hq]
  simp

end Quotients

theorem isQuasicoherent_pullback' {T Y : Scheme.{u}} (f : T ⟶ Y) (M : Y.Modules)
    [hM : M.IsQuasicoherent] : ((Scheme.Modules.pullback f).obj M).IsQuasicoherent :=
  @AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent T.toRingedSpace
    Y.toRingedSpace f.toLRSHom.toShHom M hM

section Classifies

variable {Y : Scheme.{u}} (E : Y.Modules) [E.IsQuasicoherent] {T T' : Scheme.{u}}

/-- The morphism `h : T ⟶ ℙ(E)` over `Y` is given by the quotient `q : f^*E ⟶ N`. -/
def Classifies (h : T ⟶ projectiveBundle Y E) (f : T ⟶ Y) {N : T.Modules}
    (q : (Scheme.Modules.pullback f).obj E ⟶ N) : Prop :=
  ∃ (e : h ≫ projectiveBundleToBase Y E = f)
    (ι : (Scheme.Modules.pullback h).obj (tautologicalDatum E).twist ≅ N),
    pullbackQuotient h e (tautologicalDatum E).univ ≫ ι.hom = q

variable {E}

theorem exists_classifies (f : T ⟶ Y) {N : T.Modules}
    (hN : AlgebraicGeometry.SheafOfModules.IsInvertible T.sheaf.obj T.ringCatSheaf.property N)
    (q : (Scheme.Modules.pullback f).obj E ⟶ N) [hq : Epi q] :
    ∃ h : T ⟶ projectiveBundle Y E, Classifies E h f q := by
  have := isQuasicoherent_pullback' f E
  obtain ⟨⟨h, hh⟩, h₀⟩ := (prop_25734 f E).surjective (Quotient.mk _ ⟨N, hN, q, hq⟩)
  obtain ⟨ι, hι⟩ := Quotient.exact h₀
  refine ⟨h, hh, ι, Eq.trans ?_ hι⟩
  refine eq_whisker (Eq.trans ?_ (Category.id_comp _).symm) _
  exact Category.assoc _ _ _

theorem Classifies.eq {h h' : T ⟶ projectiveBundle Y E} {f : T ⟶ Y} {N : T.Modules}
    {q : (Scheme.Modules.pullback f).obj E ⟶ N} (H : Classifies E h f q)
    (H' : Classifies E h' f q) : h = h' := by
  have := isQuasicoherent_pullback' f E
  obtain ⟨e, ι, hι⟩ := H
  obtain ⟨e', ι', hι'⟩ := H'
  refine congrArg Subtype.val ((prop_25734 f E).injective (a₁ := ⟨h, e⟩) (a₂ := ⟨h', e'⟩) ?_)
  refine Quotient.sound ⟨ι ≪≫ ι'.symm, ?_⟩
  have key : pullbackQuotient h e (tautologicalDatum E).univ ≫ (ι ≪≫ ι'.symm).hom =
      pullbackQuotient h' e' (tautologicalDatum E).univ := by
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hι, ← hι', Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have k {g : T ⟶ projectiveBundle Y E} (hg : g ≫ projectiveBundleToBase Y E = f) :
      ((tautologicalDatum E).overQuotient _ (Iso.refl _) g hg).q =
        pullbackQuotient g hg (tautologicalDatum E).univ :=
    (Category.id_comp _).trans (Category.assoc _ _ _).symm
  exact (eq_whisker (k e) _).trans (key.trans (k e').symm)

theorem Classifies.comp_iso {h : T ⟶ projectiveBundle Y E} {f : T ⟶ Y} {N N' : T.Modules}
    {q : (Scheme.Modules.pullback f).obj E ⟶ N} (H : Classifies E h f q) (i : N ≅ N') :
    Classifies E h f (q ≫ i.hom) := by
  obtain ⟨e, ι, rfl⟩ := H
  exact ⟨e, ι ≪≫ i, (Category.assoc _ _ _).symm⟩

theorem Classifies.exists_iso {h : T ⟶ projectiveBundle Y E} {f : T ⟶ Y} {N N' : T.Modules}
    {q : (Scheme.Modules.pullback f).obj E ⟶ N} {q' : (Scheme.Modules.pullback f).obj E ⟶ N'}
    (H : Classifies E h f q) (H' : Classifies E h f q') : ∃ i : N ≅ N', q ≫ i.hom = q' := by
  obtain ⟨e, ι, rfl⟩ := H
  obtain ⟨e', ι', rfl⟩ := H'
  exact ⟨ι.symm ≪≫ ι',
    (Category.assoc _ _ _).trans (whisker_eq _ (Iso.hom_inv_id_assoc ι ι'.hom))⟩

theorem Classifies.pullback {h : T ⟶ projectiveBundle Y E} {f : T ⟶ Y} {N : T.Modules}
    {q : (Scheme.Modules.pullback f).obj E ⟶ N} (H : Classifies E h f q) (a : T' ⟶ T)
    {f' : T' ⟶ Y} (ha : a ≫ f = f') : Classifies E (a ≫ h) f' (pullbackQuotient a ha q) := by
  obtain ⟨e, ι, rfl⟩ := H
  have e' : (a ≫ h) ≫ projectiveBundleToBase Y E = f' := by rw [Category.assoc, e, ha]
  refine ⟨e', ((compIso a h (a ≫ h) rfl).app _).symm ≪≫ (Scheme.Modules.pullback a).mapIso ι, ?_⟩
  rw [pullbackQuotient_comp, pullbackQuotient_pullbackQuotient a h rfl e ha e']
  exact (Category.assoc _ _ _).symm

end Classifies

theorem isInvertibleModule_iff {X : Scheme.{u}} (N : X.Modules) :
    Stacks.Ample.IsInvertibleModule X N ↔
      AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N :=
  Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _

section Bundle

variable {Y : Scheme.{u}} (E I : Y.Modules) [E.IsQuasicoherent]

theorem classifies_id : Classifies E (𝟙 _) (projectiveBundleToBase Y E)
    (tautologicalDatum E).univ := by
  refine ⟨Category.id_comp _, (Scheme.Modules.pullbackId _).app _, ?_⟩
  have h := (Scheme.Modules.pullbackId (projectiveBundle Y E)).hom.naturality
    (tautologicalDatum E).univ
  have k : (Scheme.Modules.pullbackComp (𝟙 _) (projectiveBundleToBase Y E)).inv.app E ≫
      (Scheme.Modules.pullbackId _).hom.app
        ((Scheme.Modules.pullback (projectiveBundleToBase Y E)).obj E) =
      (Scheme.Modules.pullbackCongr (Category.id_comp (projectiveBundleToBase Y E))).hom.app E := by
    have h₀ := NatTrans.congr_app
      (Scheme.Modules.pseudofunctor_right_unitality (f := projectiveBundleToBase Y E)) E
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      eqToHom_app] at h₀
    refine Eq.trans ?_ (h₀.trans ?_)
    · exact whisker_eq _ (Category.comp_id _).symm
    · simp [Scheme.Modules.pullbackCongr, eqToHom_app]
  refine (Category.assoc _ _ _).trans ((whisker_eq _ h).trans ?_)
  change ((Scheme.Modules.pullbackCongr _).inv.app E ≫
    (Scheme.Modules.pullbackComp _ _).inv.app E) ≫ (Scheme.Modules.pullbackId _).hom.app _ ≫
      (tautologicalDatum E).univ = _
  rw [Category.assoc, reassoc_of% k, Iso.inv_hom_id_app_assoc]

variable {E I}

/-- If `u : ℙ(E) ⟶ ℙ(E ⊗ I)` is given by the twist of the fundamental quotient and `h` is given by
the quotient `q`, then `h ≫ u` is given by the twist of `q`. -/
theorem Classifies.comp_twist [((twistFunctor I).obj E).IsQuasicoherent]
    {u : projectiveBundle Y E ⟶ projectiveBundle Y ((twistFunctor I).obj E)}
    (hu : Classifies _ u (projectiveBundleToBase Y E)
      (twistQuotient (projectiveBundleToBase Y E) I (tautologicalDatum E).univ))
    {T : Scheme.{u}} {f : T ⟶ Y} {h : T ⟶ projectiveBundle Y E} {L : T.Modules}
    {q : (Scheme.Modules.pullback f).obj E ⟶ L} (hq : Classifies E h f q) :
    Classifies _ (h ≫ u) f (twistQuotient f I q) := by
  obtain ⟨e, ι, rfl⟩ := hq
  have h₁ := hu.pullback h e
  rw [twistQuotient, pullbackQuotient_tensor] at h₁
  have h₂ := h₁.comp_iso (pullbackTwistIso h _ _ ≪≫
    tensorMorIso ι ((compIso h (projectiveBundleToBase Y E) f e).app I))
  have h₃ : pullbackQuotient h e (𝟙 ((Scheme.Modules.pullback (projectiveBundleToBase Y E)).obj I))
      ≫ (compIso h (projectiveBundleToBase Y E) f e).hom.app I = 𝟙 _ := by
    rw [pullbackQuotient, CategoryTheory.Functor.map_id]
    exact (eq_whisker (Category.comp_id _) _).trans (Iso.inv_hom_id_app _ _)
  have h₄ : ((pullbackTwistIso f E I).hom ≫
      tensorMor (pullbackQuotient h e (tautologicalDatum E).univ) (pullbackQuotient h e (𝟙 _)) ≫
        (pullbackTwistIso h _ _).inv) ≫ (pullbackTwistIso h _ _ ≪≫
          tensorMorIso ι ((compIso h (projectiveBundleToBase Y E) f e).app I)).hom =
      twistQuotient f I (pullbackQuotient h e (tautologicalDatum E).univ ≫ ι.hom) := by
    rw [Iso.trans_hom, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    refine whisker_eq _ ((tensorMor_comp _ _ _ _).symm.trans ?_)
    exact congrArg _ h₃
  rwa [h₄] at h₂

variable (E I)

/-- For `E` quasi-coherent and `I` invertible, the twist of the fundamental quotient of `ℙ(E)`
defines an isomorphism `ℙ(E) ≅ ℙ(E ⊗ I)`. -/
theorem exists_iso_classifies_twist
    (hI : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property I)
    [((twistFunctor I).obj E).IsQuasicoherent] :
    ∃ e : projectiveBundle Y E ≅ projectiveBundle Y ((twistFunctor I).obj E),
      Classifies _ e.hom (projectiveBundleToBase Y E)
        (twistQuotient (projectiveBundleToBase Y E) I (tautologicalDatum E).univ) := by
  let π := projectiveBundleToBase Y E
  let π' := projectiveBundleToBase Y ((twistFunctor I).obj E)
  let D := tautologicalDatum E
  let D' := tautologicalDatum ((twistFunctor I).obj E)
  have : Epi D.univ := D.epi_univ
  have : Epi D'.univ := D'.epi_univ
  obtain ⟨u, hu⟩ := exists_classifies π (isInvertible_twist _ _ D.invertible
    (isInvertible_pullback' π I hI)) (twistQuotient π I D.univ)
  obtain ⟨L, hL, q, hq, i, hi⟩ := exists_twistQuotient_iso π' I hI D'.invertible D'.univ
  obtain ⟨v, hv⟩ := exists_classifies π' hL q
  have hvu : v ≫ u = 𝟙 _ := by
    have h := (hu.comp_twist hv).comp_iso i
    rw [hi] at h
    exact h.eq (classifies_id _)
  have huv : u ≫ v = 𝟙 _ := by
    have h₁ := hv.pullback u hu.choose
    have h₂ := hu.comp_twist h₁
    rw [Category.assoc, hvu, Category.comp_id] at h₂
    obtain ⟨j, hj⟩ := h₂.exists_iso hu
    obtain ⟨k, hk⟩ := exists_iso_of_twistQuotient π I hI _ _ j hj
    have h₃ := h₁.comp_iso k
    rw [hk] at h₃
    exact h₃.eq (classifies_id _)
  exact ⟨⟨u, v, huv, hvu⟩, hu⟩

/-- Oqhr-Gt66es-32997 (9:09:57) [prop] For `E` quasi-coherent and `I` invertible on `Y`, there is an
isomorphism `e : ℙ(E) ≅ ℙ(E ⊗ I)` over `Y` and an isomorphism of the inverse image of the
fundamental sheaf of `ℙ(E ⊗ I)` with that of `ℙ(E)` twisted by the inverse image of `I`, which
carries the fundamental quotient of `ℙ(E ⊗ I)` to that of `ℙ(E)`, twisted. The module `E ⊗ I` is
always quasi-coherent (`Scheme.Modules.isQuasicoherent_tensorObj`). -/
@[buffalo "Oqhr-Gt66es-32997"]
theorem prop_32997
    (hI : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property I)
    [((twistFunctor I).obj E).IsQuasicoherent] :
    ∃ (e : projectiveBundle Y E ≅ projectiveBundle Y ((twistFunctor I).obj E))
      (he : e.hom ≫ projectiveBundleToBase Y ((twistFunctor I).obj E) =
        projectiveBundleToBase Y E)
      (β : (Scheme.Modules.pullback e.hom).obj
          (tautologicalDatum ((twistFunctor I).obj E)).twist ≅
        (twistFunctor ((Scheme.Modules.pullback (projectiveBundleToBase Y E)).obj I)).obj
          (tautologicalDatum E).twist),
      (tautologicalDatum ((twistFunctor I).obj E)).overQuotientMap e.hom he ≫ β.hom =
        (pullbackTwistIso (projectiveBundleToBase Y E) E I).hom ≫
          (twistFunctor _).map (tautologicalDatum E).univ := by
  obtain ⟨e, he, β, hβ⟩ := exists_iso_classifies_twist E I hI
  refine ⟨e, he, β, ?_⟩
  rw [twistQuotient, tensorMor_right_id] at hβ
  exact (eq_whisker (Category.assoc _ _ _).symm _).trans hβ

end Bundle

end Buffalo.AG.Part07

end
