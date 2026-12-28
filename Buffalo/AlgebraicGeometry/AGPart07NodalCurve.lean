/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07c
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: cuspidal and nodal curves

Let `k` be a field. The nodal curve is `Spec A`, where `A ⊆ k[t]` is the ring of the polynomials
with `p(0) = p(1)`: the affine line with the points `0` and `1` identified. Its normalization is
`n : Spec k[t] ⟶ Spec A`. Remove the point `1` from the source and let `f` be the restriction of `n`
to `D(t - 1) = Spec k[t, 1/(t - 1)]`.

## Main results

* `Buffalo.AG.Part07.isIntegralHom_nodeNormalization`: `n` is integral.
* `Buffalo.AG.Part07.mono_puncturedNode`: `f` is a monomorphism.
* `Buffalo.AG.Part07.isHomeomorph_puncturedNode`: `f` is a homeomorphism.
* `Buffalo.AG.Part07.not_universallyClosed_puncturedNode`,
  `not_universallyOpen_puncturedNode`, `not_isImmersion_puncturedNode`: `f` is neither universally
  closed nor universally open, and it is not an immersion.
* `Buffalo.AG.Part07.cex_35338`, `cex_35806`, `Buffalo.AG.Part08.cex_11096`: the entries.
* `Buffalo.AG.Part07.ex_35209_universal`: the normalization of the cusp is a universal
  homeomorphism.

## References

* the Buffalo lectures on algebraic geometry (1973), videos `Oqhr-Gt66es` (9:46:49 to 9:56:46) and
  `vuys5SNs2eQ` (3:04:56)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace Buffalo.AG.Part07

variable (k : Type u) [Field k]

/-! ### The nodal curve -/

/-- The ring of the nodal curve: the polynomials which take the same value at `0` and at `1`. -/
noncomputable def nodeRing : Subalgebra k k[X] :=
  AlgHom.equalizer (aeval (0 : k)) (aeval (1 : k))

theorem mem_nodeRing {p : k[X]} : p ∈ nodeRing k ↔ p.eval 0 = p.eval 1 := by
  simp [nodeRing, AlgHom.mem_equalizer, coe_aeval_eq_eval]

/-- `k[t]` is integral over the ring of the nodal curve. -/
instance isIntegral_nodeRing : Algebra.IsIntegral (nodeRing k) k[X] := by
  have hc : (X * (X - C 1) : k[X]) ∈ nodeRing k := by simp [mem_nodeRing]
  have hX : IsIntegral (nodeRing k) (X : k[X]) := by
    refine ⟨(X ^ 2 - X - C ⟨_, hc⟩ : (nodeRing k)[X]), by monicity!, ?_⟩
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    change (X ^ 2 - X - X * (X - C 1) : k[X]) = 0
    rw [map_one]
    ring
  constructor
  intro p
  induction p using Polynomial.induction_on with
  | C a => exact isIntegral_algebraMap (x := (⟨C a, Subalgebra.algebraMap_mem _ a⟩ : nodeRing k))
  | add p q hp hq => exact hp.add hq
  | monomial n a h => rw [pow_succ, ← mul_assoc]; exact h.mul hX

/-- The normalization `Spec k[t] ⟶ Spec A` of the nodal curve. -/
noncomputable def nodeNormalization : Spec (.of k[X]) ⟶ Spec (.of (nodeRing k)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (nodeRing k) k[X]))

/-- The inclusion in `Spec k[t]` of the complement of the point `1`. -/
noncomputable def punctureInclusion :
    Spec (.of (Localization.Away (X - C 1 : k[X]))) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away (X - C 1 : k[X]))))

/-- The normalization of the nodal curve with one of the two points above the double point
removed. -/
noncomputable def puncturedNode :
    Spec (.of (Localization.Away (X - C 1 : k[X]))) ⟶ Spec (.of (nodeRing k)) :=
  punctureInclusion k ≫ nodeNormalization k

instance isIntegralHom_nodeNormalization : IsIntegralHom (nodeNormalization k) :=
  IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 (isIntegral_nodeRing k))

instance surjective_nodeNormalization : Surjective (nodeNormalization k) :=
  ⟨Algebra.IsIntegral.comap_surjective (nodeRing k) k[X]⟩

instance isOpenImmersion_punctureInclusion : IsOpenImmersion (punctureInclusion k) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of k[X]) (X - C 1)

/-- Two morphisms out of `k[t, 1/(t - 1)]` which agree on the ring of the nodal curve are equal. -/
theorem nodeRing_ringHom_ext {T : Type*} [CommRing T]
    (g h : Localization.Away (X - C 1 : k[X]) →+* T)
    (H : ∀ p ∈ nodeRing k, g (algebraMap _ _ p) = h (algebraMap _ _ p)) : g = h := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X - C 1 : k[X]))
  refine Polynomial.ringHom_ext (fun a => H _ (Subalgebra.algebraMap_mem _ a)) ?_
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (X - C 1 : k[X]))
    (X - C 1 : k[X])
  change g (algebraMap k[X] _ X) = h (algebraMap k[X] _ X)
  have hx := hu.map g
  have hy := hu.map h
  have h₁ := H (X * (X - C 1)) (by simp [mem_nodeRing])
  have h₂ := H (X * X * (X - C 1)) (by simp [mem_nodeRing])
  simp only [map_sub, map_mul, map_one] at hx hy h₁ h₂
  generalize g (algebraMap k[X] _ X) = x at *
  generalize h (algebraMap k[X] _ X) = y at *
  have e₁ : (x - y) * y = 0 := by
    rw [← hy.mul_left_eq_zero]
    linear_combination x * -h₁ + h₂
  have e₂ : (x - y) * x = 0 := by
    rw [← hx.mul_left_eq_zero]
    linear_combination -y * h₁ + h₂
  linear_combination e₁ + e₂ - h₁

/-- The punctured normalization is a monomorphism of schemes. -/
instance mono_puncturedNode : Mono (puncturedNode k) := by
  let φ : CommRingCat.of (nodeRing k) ⟶ .of (Localization.Away (X - C 1 : k[X])) :=
    CommRingCat.ofHom (algebraMap (nodeRing k) k[X]) ≫ CommRingCat.ofHom (algebraMap k[X] _)
  have hφ : Epi φ := ⟨fun g h H => CommRingCat.hom_ext (nodeRing_ringHom_ext k g.hom h.hom
    fun p hp => congrArg (fun r : CommRingCat.of (nodeRing k) ⟶ _ => r.hom ⟨p, hp⟩) H)⟩
  have e : puncturedNode k = Scheme.Spec.map φ.op := (Spec.map_comp _ _).symm
  rw [e]
  infer_instance

/-- The closed point `a` of the affine line. -/
noncomputable def linePoint (a : k) : Spec (.of k[X]) :=
  ⟨Ideal.span {X - C a}, (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).2 (prime_X_sub_C a)⟩

variable {k}

theorem eq_linePoint {a : k} {x : Spec (.of k[X])} (h : (X - C a : k[X]) ∈ x.asIdeal) :
    x = linePoint k a := by
  refine PrimeSpectrum.ext (Eq.symm ?_)
  have : (Ideal.span {X - C a} : Ideal k[X]).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C a)
  exact this.eq_of_le x.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 h)

variable (k)

theorem mem_range_punctureInclusion {x : Spec (.of k[X])} :
    x ∈ Set.range (punctureInclusion k) ↔ x ≠ linePoint k 1 := by
  have h : Set.range (punctureInclusion k) =
      (PrimeSpectrum.basicOpen (X - C 1 : k[X]) : Set (PrimeSpectrum k[X])) :=
    PrimeSpectrum.localization_away_comap_range _ _
  rw [h]
  constructor
  · rintro hx rfl
    exact hx (Ideal.mem_span_singleton_self _)
  · exact fun hx hx' => hx (eq_linePoint hx')

/-- The points `0` and `1` have the same image in the nodal curve. -/
theorem nodeNormalization_linePoint :
    nodeNormalization k (linePoint k 0) = nodeNormalization k (linePoint k 1) := by
  refine PrimeSpectrum.ext (Ideal.ext fun p => ?_)
  change (p : k[X]) ∈ Ideal.span {X - C 0} ↔ (p : k[X]) ∈ Ideal.span {X - C 1}
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, dvd_iff_isRoot, dvd_iff_isRoot,
    IsRoot.def, IsRoot.def, (mem_nodeRing k).1 p.property]

theorem linePoint_zero_ne_one : linePoint k 0 ≠ linePoint k 1 := by
  intro h
  have h' : (X - C 0 : k[X]) ∈ Ideal.span {X - C 1} :=
    (congrArg PrimeSpectrum.asIdeal h).le (Ideal.mem_span_singleton_self _)
  rw [Ideal.mem_span_singleton, dvd_iff_isRoot] at h'
  simp at h'

instance surjective_puncturedNode : Surjective (puncturedNode k) := by
  refine ⟨fun q => ?_⟩
  obtain ⟨p, rfl⟩ := (nodeNormalization k).surjective q
  by_cases hp : p = linePoint k 1
  · obtain ⟨x, hx⟩ := (mem_range_punctureInclusion k).2 (linePoint_zero_ne_one k)
    exact ⟨x, by rw [puncturedNode, Scheme.Hom.comp_apply, hx, hp, nodeNormalization_linePoint]⟩
  · obtain ⟨x, rfl⟩ := (mem_range_punctureInclusion k).2 hp
    exact ⟨x, rfl⟩

/-- On the affine line, a non-empty open set with the point `1` added is open. -/
theorem isOpen_union_linePoint {V : Set (Spec (.of k[X]))} (hV : IsOpen V) (hne : V.Nonempty) :
    IsOpen (V ∪ {linePoint k 1}) := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨_, ⟨g, rfl⟩, hyg, hgV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hy hV
  have hg : g ≠ 0 := by
    rintro rfl
    exact hyg (zero_mem _)
  obtain ⟨q, hq, hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg 1
  rw [isOpen_iff_forall_mem_open]
  rintro z (hz | rfl)
  · exact ⟨V, Set.subset_union_left, hV, hz⟩
  · refine ⟨(PrimeSpectrum.basicOpen q : Set (PrimeSpectrum k[X])), fun x hx => ?_,
      (PrimeSpectrum.basicOpen q).isOpen, ?_⟩
    · by_cases hxg : g ∈ x.asIdeal
      · refine Or.inr (eq_linePoint (x.isPrime.mem_of_pow_mem (rootMultiplicity 1 g) ?_))
        rw [hq] at hxg
        exact (x.isPrime.mem_or_mem hxg).resolve_right hx
      · exact Or.inl (hgV hxg)
    · exact fun h => hq' (Ideal.mem_span_singleton.1 h)

/-- The punctured normalization is a homeomorphism of the underlying spaces. -/
theorem isHomeomorph_puncturedNode : IsHomeomorph (puncturedNode k) := by
  refine ⟨(puncturedNode k).continuous, fun U hU => ?_, (puncturedNode k).injective,
    (puncturedNode k).surjective⟩
  let V := punctureInclusion k '' U
  have hV : IsOpen V := (punctureInclusion k).isOpenEmbedding.isOpenMap U hU
  have himg : puncturedNode k '' U = nodeNormalization k '' V := by
    rw [← Set.image_comp]
    rfl
  have hq : Topology.IsQuotientMap (nodeNormalization k) :=
    (nodeNormalization k).isClosedMap.isQuotientMap (nodeNormalization k).continuous
      (nodeNormalization k).surjective
  rw [himg, ← hq.isOpen_preimage]
  have hsub : nodeNormalization k ⁻¹' (nodeNormalization k '' V) ⊆ V ∪ {linePoint k 1} := by
    rintro x ⟨_, ⟨v, hv, rfl⟩, hx⟩
    by_cases hx1 : x = linePoint k 1
    · exact Or.inr hx1
    · obtain ⟨w, rfl⟩ := (mem_range_punctureInclusion k).2 hx1
      have : v = w := (puncturedNode k).injective hx
      exact Or.inl ⟨v, hv, by rw [this]⟩
  by_cases h1 : linePoint k 1 ∈ nodeNormalization k ⁻¹' (nodeNormalization k '' V)
  · have hne : V.Nonempty := by
      obtain ⟨v, hv, -⟩ := h1
      exact ⟨v, hv⟩
    rw [Set.Subset.antisymm hsub (Set.union_subset (Set.subset_preimage_image _ _)
      (Set.singleton_subset_iff.2 h1))]
    exact isOpen_union_linePoint k hV hne
  · have : nodeNormalization k ⁻¹' (nodeNormalization k '' V) = V := by
      refine Set.Subset.antisymm (fun x hx => (hsub hx).resolve_right ?_)
        (Set.subset_preimage_image _ _)
      rintro rfl
      exact h1 hx
    rwa [this]

/-- The punctured normalization is not universally closed. -/
theorem not_universallyClosed_puncturedNode : ¬ UniversallyClosed (puncturedNode k) := by
  intro h
  have : UniversallyClosed (punctureInclusion k ≫ nodeNormalization k) := h
  have hj : UniversallyClosed (punctureInclusion k) :=
    .of_comp_of_isSeparated _ (nodeNormalization k)
  have hc : IsClopen (Set.range (punctureInclusion k)) :=
    ⟨(punctureInclusion k).isClosedMap.isClosed_range,
      (punctureInclusion k).isOpenEmbedding.isOpen_range⟩
  have : PreconnectedSpace (Spec (.of k[X])) :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum k[X]))
  have hu := hc.eq_univ ⟨_, (mem_range_punctureInclusion k).2 (linePoint_zero_ne_one k)⟩
  exact (mem_range_punctureInclusion k).1 (hu ▸ Set.mem_univ (linePoint k 1)) rfl

/-- The punctured normalization is not universally open. -/
theorem not_universallyOpen_puncturedNode : ¬ UniversallyOpen (puncturedNode k) := by
  intro h
  refine not_universallyClosed_puncturedNode k ⟨fun X' Y' i₁ i₂ f' H => ?_⟩
  have h₁ : UniversallyOpen f' := MorphismProperty.of_isPullback H.flip ‹_›
  have h₂ : Mono f' := MorphismProperty.of_isPullback (P := .monomorphisms _) H.flip
    (inferInstanceAs (Mono (puncturedNode k)))
  have h₃ : Surjective f' := MorphismProperty.of_isPullback H.flip inferInstance
  exact (IsHomeomorph.mk f'.continuous f'.isOpenMap ⟨f'.injective, f'.surjective⟩).isClosedMap

/-- The punctured normalization is not an immersion. -/
theorem not_isImmersion_puncturedNode : ¬ IsImmersion (puncturedNode k) := by
  intro h
  have : IsClosedImmersion (puncturedNode k) :=
    .of_isPreimmersion _ (by rw [(puncturedNode k).surjective.range_eq]; exact isClosed_univ)
  exact not_universallyClosed_puncturedNode k inferInstance

/-- Oqhr-Gt66es-35338 (9:48:58) [cex] and 35272 (9:47:52) [disc] The normalization of the nodal
curve, with one of the two points above the double point removed, is a homeomorphism onto the curve,
but it is not a universal homeomorphism: some base change of it is not closed, and some base change
is not open. -/
@[buffalo "Oqhr-Gt66es-35338", buffalo "Oqhr-Gt66es-35272"]
theorem cex_35338 :
    (IsIntegralHom (nodeNormalization k) ∧ Surjective (nodeNormalization k)) ∧
      IsOpenImmersion (punctureInclusion k) ∧
      Set.range (punctureInclusion k) = {linePoint k 1}ᶜ ∧
      nodeNormalization k (linePoint k 0) = nodeNormalization k (linePoint k 1) ∧
      IsHomeomorph (puncturedNode k) ∧ ¬ UniversallyClosed (puncturedNode k) ∧
      ¬ UniversallyOpen (puncturedNode k) :=
  ⟨⟨inferInstance, inferInstance⟩, inferInstance,
    Set.ext fun _ => mem_range_punctureInclusion k, nodeNormalization_linePoint k,
    isHomeomorph_puncturedNode k, not_universallyClosed_puncturedNode k,
    not_universallyOpen_puncturedNode k⟩

/-- Oqhr-Gt66es-35806 (9:56:46) [ex] and [prop] (negative half) The punctured normalization of the
nodal curve is bijective and open but not universally open; so open morphisms are not stable under
base change. -/
@[buffalo "Oqhr-Gt66es-35806"]
theorem cex_35806 :
    (Function.Bijective (puncturedNode k) ∧ IsOpenMap (puncturedNode k) ∧
      ¬ UniversallyOpen (puncturedNode k)) ∧
    ¬ MorphismProperty.IsStableUnderBaseChange (topologically.{u} @IsOpenMap) := by
  have h := isHomeomorph_puncturedNode k
  refine ⟨⟨h.bijective, h.isOpenMap, not_universallyOpen_puncturedNode k⟩, fun hs => ?_⟩
  refine not_universallyOpen_puncturedNode k ⟨fun X' Y' i₁ i₂ f' H => ?_⟩
  exact MorphismProperty.of_isPullback (P := topologically @IsOpenMap) H.flip h.isOpenMap

/-! ### The cusp -/

/-- Oqhr-Gt66es-35209 (9:46:49) [ex] The normalization `Spec k[t] ⟶ Spec k[t², t³]` of the cusp is
integral, radicial and surjective, hence a universal homeomorphism. -/
@[buffalo "Oqhr-Gt66es-35209"]
theorem ex_35209_universal :
    let f := Spec.map (CommRingCat.ofHom (algebraMap (cuspRing k) k[X]))
    IsIntegralHom f ∧ UniversallyInjective f ∧ Surjective f ∧
      ∀ {X' Y' : Scheme.{u}} {p : X' ⟶ Spec (.of k[X])} {q : Y' ⟶ Spec (.of (cuspRing k))}
        {f' : X' ⟶ Y'}, IsPullback p f' f q → IsHomeomorph f' := by
  intro f
  have := cusp_isIntegral k
  have h₁ : IsIntegralHom f :=
    IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 (cusp_isIntegral k))
  have h₂ : UniversallyInjective f := by
    refine ((tfae_universallyInjective f).out 1 2).2 ?_
    intro K instK g h H
    obtain ⟨φ, rfl⟩ := Spec.map_surjective g
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective h
    simp only [f, ← Spec.map_comp] at H
    have H' := Spec.map_injective H
    have key (p : k[X]) (hp : p ∈ cuspRing k) : φ.hom p = ψ.hom p :=
      congrArg (fun r : CommRingCat.of (cuspRing k) ⟶ CommRingCat.of K => r.hom ⟨p, hp⟩) H'
    congr 1
    refine CommRingCat.hom_ext (Polynomial.ringHom_ext
      (fun a => key _ (Subalgebra.algebraMap_mem _ a)) ?_)
    have e₂ := key (X ^ 2) (Algebra.subset_adjoin (by simp))
    have e₃ := key (X ^ 3) (Algebra.subset_adjoin (by simp))
    rw [map_pow, map_pow] at e₂ e₃
    by_cases h0 : φ.hom X = 0
    · rw [h0, zero_pow two_ne_zero, eq_comm, pow_eq_zero_iff two_ne_zero] at e₂
      rw [h0, e₂]
    · have h0' : φ.hom X ^ 2 ≠ 0 := pow_ne_zero 2 h0
      apply mul_left_cancel₀ h0'
      calc φ.hom X ^ 2 * φ.hom X = φ.hom X ^ 3 := by ring
        _ = ψ.hom X ^ 2 * ψ.hom X := by rw [e₃]; ring
        _ = φ.hom X ^ 2 * ψ.hom X := by rw [e₂]
  have h₃ : Surjective f := ⟨Algebra.IsIntegral.comap_surjective (cuspRing k) k[X]⟩
  refine ⟨h₁, h₂, h₃, fun {X' Y' p q f'} H => ?_⟩
  have h₁' : IsIntegralHom f' := MorphismProperty.of_isPullback H h₁
  have h₂' : UniversallyInjective f' := MorphismProperty.of_isPullback H h₂
  have h₃' : Surjective f' := MorphismProperty.of_isPullback H h₃
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨f'.continuous, f'.isClosedMap, f'.injective, f'.surjective⟩

end Buffalo.AG.Part07

namespace Buffalo.AG.Part08

/-- vuys5SNs2eQ-11096 (3:04:56) [cex] The normalization of the nodal curve, with one of the two
points above the double point removed, is a bijective monomorphism which is not an immersion. -/
@[buffalo "vuys5SNs2eQ-11096"]
theorem cex_11096 (k : Type u) [Field k] :
    Function.Bijective (Part07.puncturedNode k) ∧ Mono (Part07.puncturedNode k) ∧
      ¬ IsImmersion (Part07.puncturedNode k) :=
  ⟨(Part07.isHomeomorph_puncturedNode k).bijective, inferInstance,
    Part07.not_isImmersion_puncturedNode k⟩

end Buffalo.AG.Part08
