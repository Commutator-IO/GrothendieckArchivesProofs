/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart08c
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Limits
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: a monomorphism of schemes which is not an immersion

The sum of an open subscheme `U` of `X` and of a monomorphism `Z ⟶ X` whose image does not meet `U`
is a monomorphism to `X`. For the affine line, `U` the complement of the origin and `Z` the origin,
it is bijective and it is not an immersion.

## Main results

* `Buffalo.AG.Part08.mono_coprodDesc`: the general statement.
* `Buffalo.AG.Part08.cex_10967_scheme`: the example.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (3:02:47)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace Buffalo.AG.Part08

/-- Two morphisms into a scheme which land in the source of an open immersion `i` over an open `V`,
and which agree after a morphism `m` with `i ≫ m` a monomorphism, agree on `V`. -/
theorem ι_comp_eq_of_mono {T Y X W : Scheme.{u}} (i : W ⟶ Y) [IsOpenImmersion i] (m : Y ⟶ X)
    [Mono (i ≫ m)] (a b : T ⟶ Y) (hab : a ≫ m = b ≫ m) (V : T.Opens)
    (ha : ∀ t ∈ V, a t ∈ Set.range i) (hb : ∀ t ∈ V, b t ∈ Set.range i) :
    V.ι ≫ a = V.ι ≫ b := by
  have ha' : Set.range (V.ι ≫ a) ⊆ Set.range i := by
    rintro _ ⟨t, rfl⟩
    exact ha _ t.property
  have hb' : Set.range (V.ι ≫ b) ⊆ Set.range i := by
    rintro _ ⟨t, rfl⟩
    exact hb _ t.property
  rw [← IsOpenImmersion.lift_fac i (V.ι ≫ a) ha', ← IsOpenImmersion.lift_fac i (V.ι ≫ b) hb']
  congr 1
  rw [← cancel_mono (i ≫ m), IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc,
    Category.assoc, Category.assoc, hab]

/-- The sum of an open subscheme `U` of `X` and of a monomorphism `z : Z ⟶ X` whose image does not
meet `U` is a monomorphism. -/
theorem mono_coprodDesc {X Z : Scheme.{u}} (U : X.Opens) (z : Z ⟶ X) [Mono z]
    (hz : ∀ t : Z, z t ∉ U) : Mono (coprod.desc U.ι z) := by
  set m := coprod.desc U.ι z with hm
  have h₁ : (coprod.inl : U.toScheme ⟶ U.toScheme ⨿ Z) ≫ m = U.ι := coprod.inl_desc _ _
  have h₂ : (coprod.inr : Z ⟶ U.toScheme ⨿ Z) ≫ m = z := coprod.inr_desc _ _
  have hcov : ∀ y : (U.toScheme ⨿ Z : Scheme.{u}),
      y ∈ Set.range (coprod.inl : U.toScheme ⟶ U.toScheme ⨿ Z) ∨
        y ∈ Set.range (coprod.inr : Z ⟶ U.toScheme ⨿ Z) := fun y =>
    (isCompl_range_inl_inr U.toScheme Z).codisjoint.top_le (Set.mem_univ y)
  have hU : ∀ y : (U.toScheme ⨿ Z : Scheme.{u}),
      y ∈ Set.range (coprod.inl : U.toScheme ⟶ U.toScheme ⨿ Z) ↔ m y ∈ U := by
    intro y
    constructor
    · rintro ⟨t, rfl⟩
      rw [← Scheme.Hom.comp_apply, h₁]
      exact t.property
    · intro hy
      refine (hcov y).resolve_right ?_
      rintro ⟨t, rfl⟩
      rw [← Scheme.Hom.comp_apply, h₂] at hy
      exact hz t hy
  have hZ : ∀ y : (U.toScheme ⨿ Z : Scheme.{u}),
      m y ∉ U → y ∈ Set.range (coprod.inr : Z ⟶ U.toScheme ⨿ Z) := fun y hy =>
    (hcov y).resolve_left fun h => hy ((hU y).1 h)
  have : Mono ((coprod.inl : U.toScheme ⟶ U.toScheme ⨿ Z) ≫ m) := h₁ ▸ inferInstance
  have : Mono ((coprod.inr : Z ⟶ U.toScheme ⨿ Z) ≫ m) := h₂ ▸ inferInstance
  refine ⟨fun {T} a b hab => ?_⟩
  have habt : ∀ t : T, m (a t) = m (b t) := fun t => by
    rw [← Scheme.Hom.comp_apply, hab, Scheme.Hom.comp_apply]
  let V₁ : T.Opens := a ⁻¹ᵁ (coprod.inl : U.toScheme ⟶ U.toScheme ⨿ Z).opensRange
  let V₂ : T.Opens := a ⁻¹ᵁ (coprod.inr : Z ⟶ U.toScheme ⨿ Z).opensRange
  have hV : ∀ t : T, t ∈ V₁ ∨ t ∈ V₂ := fun t => hcov (a t)
  have hdisj : ∀ t ∈ V₂, m (a t) ∉ U := by
    rintro t ⟨w, hw⟩
    rw [← hw, ← Scheme.Hom.comp_apply, h₂]
    exact hz w
  have e₁ := ι_comp_eq_of_mono coprod.inl m a b hab V₁ (fun t ht => ht)
    fun t ht => (hU _).2 (habt t ▸ (hU _).1 ht)
  have e₂ := ι_comp_eq_of_mono coprod.inr m a b hab V₂ (fun t ht => ht)
    fun t ht => hZ _ (habt t ▸ hdisj t ht)
  let c : Bool → T.Opens := fun i => cond i V₁ V₂
  have hc : iSup c = ⊤ := by
    refine top_le_iff.1 fun t _ => ?_
    rcases hV t with h | h
    · exact Opens.mem_iSup.2 ⟨true, h⟩
    · exact Opens.mem_iSup.2 ⟨false, h⟩
  refine (T.openCoverOfIsOpenCover c hc).hom_ext _ _ fun i => ?_
  cases i
  · exact e₂
  · exact e₁

section Line

open Polynomial

variable (k : Type u) [Field k]

/-- The complement of the origin in the affine line. -/
noncomputable def puncturedLine : (Spec (.of k[X])).Opens :=
  PrimeSpectrum.basicOpen (X : k[X])

/-- The origin of the affine line. -/
noncomputable def lineOrigin : Spec (.of k) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (constantCoeff (R := k)))

instance : IsClosedImmersion (lineOrigin k) :=
  IsClosedImmersion.spec_of_surjective _ fun a => ⟨C a, by simp⟩

theorem lineOrigin_notMem (t : Spec (.of k)) : lineOrigin k t ∉ puncturedLine k := by
  intro h
  refine h ?_
  change constantCoeff (X : k[X]) ∈ t.asIdeal
  simp

/-- vuys5SNs2eQ-10967 (3:02:47) [cex] For a field `k`, the morphism `(𝔸¹ ∖ {0}) ⊔ {0} ⟶ 𝔸¹` is a
monomorphism of schemes and it is not an immersion. -/
@[buffalo "vuys5SNs2eQ-10967"]
theorem cex_10967_scheme :
    Mono (coprod.desc (puncturedLine k).ι (lineOrigin k)) ∧
      ¬ IsImmersion (coprod.desc (puncturedLine k).ι (lineOrigin k)) := by
  refine ⟨mono_coprodDesc _ _ (lineOrigin_notMem k), fun h => ?_⟩
  set m := coprod.desc (puncturedLine k).ι (lineOrigin k) with hm
  let o : Spec (.of k) := (⊥ : PrimeSpectrum k)
  have h₁ : (coprod.inl : (puncturedLine k).toScheme ⟶ _ ⨿ Spec (.of k)) ≫ m =
      (puncturedLine k).ι := coprod.inl_desc _ _
  have h₂ : (coprod.inr : Spec (.of k) ⟶ (puncturedLine k).toScheme ⨿ _) ≫ m = lineOrigin k :=
    coprod.inr_desc _ _
  obtain ⟨V, hV, hpre⟩ := m.isEmbedding.isInducing.isOpen_iff.1
    (coprod.inr : Spec (.of k) ⟶ (puncturedLine k).toScheme ⨿ _).isOpenEmbedding.isOpen_range
  have hV' : V = {lineOrigin k o} := by
    ext y
    constructor
    · intro hy
      by_cases hyU : y ∈ puncturedLine k
      · let w : (puncturedLine k).toScheme := ⟨y, hyU⟩
        have hw : m ((coprod.inl : (puncturedLine k).toScheme ⟶ _ ⨿ Spec (.of k)) w) = y := by
          rw [← Scheme.Hom.comp_apply, h₁]
          rfl
        have hy' : (coprod.inl : (puncturedLine k).toScheme ⟶ _ ⨿ Spec (.of k)) w ∈ m ⁻¹' V := by
          rw [Set.mem_preimage, hw]
          exact hy
        rw [hpre] at hy'
        exact absurd hy' (Set.disjoint_left.1
          (isCompl_range_inl_inr (puncturedLine k).toScheme (Spec (.of k))).disjoint ⟨_, rfl⟩)
      · have hX : (X : k[X]) ∈ y.asIdeal := not_not.1 hyU
        refine PrimeSpectrum.ext ?_
        have hmax : (Ideal.span {(X : k[X])}).IsMaximal :=
          PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
        have e₁ := hmax.eq_of_le y.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hX)
        have e₂ := hmax.eq_of_le (lineOrigin k o).isPrime.ne_top
          ((Ideal.span_singleton_le_iff_mem _).2 (not_not.1 (lineOrigin_notMem k o)))
        exact e₁.symm.trans e₂
    · rintro rfl
      have : (coprod.inr : Spec (.of k) ⟶ (puncturedLine k).toScheme ⨿ _) o ∈ m ⁻¹' V := by
        rw [hpre]
        exact ⟨o, rfl⟩
      rw [← h₂, Scheme.Hom.comp_apply]
      exact this
  rw [hV'] at hV
  have h0 := eq_bot_of_isOpen_singleton (R := k[X]) (lineOrigin k o) hV
  have hX : (X : k[X]) ∈ (lineOrigin k o).asIdeal := not_not.1 (lineOrigin_notMem k o)
  rw [h0] at hX
  exact X_ne_zero ((Submodule.mem_bot _).1 hX)

end Line

end Buffalo.AG.Part08
