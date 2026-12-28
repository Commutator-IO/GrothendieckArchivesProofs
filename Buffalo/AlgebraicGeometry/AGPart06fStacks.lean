/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart06c
public import Buffalo.AlgebraicGeometry.AGPart06g
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.DoubledOriginIntersection
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.DoubledOriginNotSeparated
public import StacksFrontier.AlgebraicGeometry.Scheme.Separation.DoubledOrigin
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionFinitePresentation.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 06: affine spaces with doubled origin

The line, the plane and the infinite-dimensional space with doubled origin, as glued schemes: their
diagonals, the intersection of their charts, and the counterexamples of the lecture on separated
and quasi-separated schemes. The glued schemes are those of AxiomMath/Stacks (tags 01JD, 01KL).
Then immersions locally of finite presentation (tag 01TV).

## References

* the Buffalo lectures on algebraic geometry (1973), 25 June 1973, video `Oqhr-Gt66es`,
  3:03:07–4:21:17 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace Buffalo.AG.Part06

noncomputable section

/-! ### The plane with doubled origin -/

/-- Oqhr-Gt66es-14762 (4:06:02) [cex] The plane with doubled origin has two affine open sets whose
intersection, isomorphic to the complement of the origin in the plane, is not affine. -/
@[buffalo "Oqhr-Gt66es-14762"]
theorem cex_14762 (k : Type u) [Field k] :
    ∃ U V : (affineSpaceWithDoubledZero k 2).Opens, IsAffineOpen U ∧ IsAffineOpen V ∧
      Nonempty ((U ⊓ V).toScheme ≅ (puncturedAffinePlaneOf k).puncturedScheme) ∧
      ¬ IsAffineOpen (U ⊓ V) :=
  ⟨(chartInclusion k 2 0).opensRange, (chartInclusion k 2 1).opensRange,
    isAffineOpen_opensRange _, isAffineOpen_opensRange _,
    intersection_iso_puncturedAffinePlane (puncturedAffinePlaneOf k),
    not_isAffineOpen_chartIntersection k 2 (by omega)⟩

/-- Oqhr-Gt66es-10987 (3:03:07) [ex] The diagonal of the plane with doubled origin, relative to any
affine scheme, is not an affine morphism. -/
@[buffalo "Oqhr-Gt66es-10987"]
theorem ex_10987 (k : Type u) [Field k] {S : Scheme.{u}} [IsAffine S]
    (f : affineSpaceWithDoubledZero k 2 ⟶ S) : ¬ IsAffineHom (pullback.diagonal f) := by
  intro h
  obtain ⟨U, V, hU, hV, -, hn⟩ := cex_14762 k
  exact hn (isAffineHom_diagonal_iff.1 h ⊤ (isAffineOpen_top S) U le_top V le_top hU hV)

/-! ### The line with doubled origin -/

/-- The structure morphism of affine space with doubled origin. -/
def doubledZeroStructure (k : Type u) [Field k] (n : ℕ) :
    affineSpaceWithDoubledZero k n ⟶ Spec (.of k) :=
  coordinateMorphism k n ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C :
    k →+* MvPolynomial (Fin n) k))

/-- The fibre product of two charts of the line with doubled origin is affine. -/
theorem isAffine_pullback_charts (k : Type u) [Field k] (i j : ULift.{u} (Fin 2)) :
    IsAffine (pullback ((doubledZeroGlueData k 1).ι i) ((doubledZeroGlueData k 1).ι j)) := by
  let G := doubledZeroGlueData k 1
  let e := (G.vPullbackConeIsLimit i j).conePointUniqueUpToIso
    (limit.isLimit (cospan (G.ι i) (G.ι j)))
  have hV : IsAffine (G.V (i, j)) := by
    by_cases hij : i = j
    · subst hij
      have : IsAffine (G.U i) := inferInstanceAs (IsAffine (Spec _))
      have : IsIso (G.f i i) := G.f_id i
      exact .of_isIso (G.f i i)
    · have h1 : IsAffineOpen (G.f i j).opensRange := by
        have h2 : puncturedAffineSpace k 1 =
            PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) :=
          iSup_unique fun i : Fin 1 =>
            PrimeSpectrum.basicOpen (MvPolynomial.X i : MvPolynomial (Fin 1) k)
        have h3 := (opensRange_glueData_f k 1 hij).trans h2
        exact h3 ▸ IsAffineOpen.Spec_basicOpen _
      have : IsAffine (G.f i j).opensRange.toScheme := h1
      exact .of_isIso (G.f i j).isoOpensRange.hom
  have hV' : IsAffine (G.vPullbackCone i j).pt := hV
  exact .of_isIso e.symm.hom

set_option backward.isDefEq.respectTransparency.types false in
/-- The affine line with doubled origin has an affine diagonal. -/
theorem isAffineHom_diagonal_doubledLine (k : Type u) [Field k] {S : Scheme.{u}} [IsAffine S]
    (f : affineSpaceWithDoubledZero k 1 ⟶ S) : IsAffineHom (pullback.diagonal f) := by
  let P : MorphismProperty Scheme.{u} := @IsAffineHom
  let Q : AffineTargetMorphismProperty.{u} := fun X _ _ _ => IsAffine X
  have h0 : HasAffineProperty P Q :=
    inferInstanceAs (HasAffineProperty @IsAffineHom fun X _ _ _ => IsAffine X)
  have h1 : Q.IsLocal := h0.isLocal_affineProperty
  have h2 : ∀ i, IsAffine ((doubledZeroGlueData k 1).openCover.X i) := fun i =>
    inferInstanceAs (IsAffine (Spec _))
  exact (HasAffineProperty.diagonal_iff P (Q := Q)).1
    (AffineTargetMorphismProperty.diagonal_of_openCover_source (Q := Q) f
      (doubledZeroGlueData k 1).openCover fun i j => isAffine_pullback_charts k i j)

/-- Oqhr-Gt66es-14219 (3:56:59) [cex] The affine line with doubled origin is not separated over
`k`, although its diagonal is affine: there are two different morphisms from the line to it which
coincide on the complement of the origin. -/
@[buffalo "Oqhr-Gt66es-14219"]
theorem cex_14219 (k : Type u) [Field k] :
    IsAffineHom (pullback.diagonal (doubledZeroStructure k 1)) ∧
    ¬ IsSeparated (doubledZeroStructure k 1) ∧
    ∃ u v : Spec (.of (MvPolynomial (Fin 1) k)) ⟶ affineSpaceWithDoubledZero k 1,
      u ≫ doubledZeroStructure k 1 = v ≫ doubledZeroStructure k 1 ∧
      (puncturedAffineSpace k 1).ι ≫ u = (puncturedAffineSpace k 1).ι ≫ v ∧ u ≠ v := by
  refine ⟨isAffineHom_diagonal_doubledLine k _, fun h => ?_,
    chartInclusion k 1 0, chartInclusion k 1 1, ?_, ?_, fun h => ?_⟩
  · have : IsSeparated (coordinateMorphism k 1 ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (Fin 1) k))) := h
    exact not_isSeparated_coordinateMorphism k 1 one_pos (IsSeparated.of_comp _ (Spec.map
      (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin 1) k))))
  · rw [doubledZeroStructure, ← Category.assoc, ← Category.assoc,
      (coordinateMorphismData k 1).property 0, (coordinateMorphismData k 1).property 1]
  · exact comp_chartInclusion_eq k 1 _ (by rw [Scheme.Opens.range_ι])
  · exact chartInclusion_origin_ne k 1 (by rw [h])

/-- Oqhr-Gt66es-14155 (3:55:55) [prop] In a separated scheme, the intersection of two affine open
sets is affine (`prop_14155`). The converse is false: in the affine line with doubled origin, which
is not separated, the intersection of two affine open sets is affine. -/
@[buffalo "Oqhr-Gt66es-14155"]
theorem prop_14155_converse_false (k : Type u) [Field k] :
    (∀ U V : (affineSpaceWithDoubledZero k 1).Opens, IsAffineOpen U → IsAffineOpen V →
      IsAffineOpen (U ⊓ V)) ∧ ¬ (affineSpaceWithDoubledZero k 1).IsSeparated := by
  refine ⟨fun U V hU hV => ?_, fun h => (cex_14219 k).2.1 inferInstance⟩
  exact isAffineHom_diagonal_iff.1 (cex_14219 k).1 ⊤ (isAffineOpen_top _) U le_top V le_top hU hV

/-! ### The complement of the zero section -/

/-- The zero section of the affine space `𝔸ⁿ` over `Spec A`. -/
def zeroSection (A : Type u) [CommRing A] (n : ℕ) :
    Spec (.of A) ⟶ Spec (.of (MvPolynomial (Fin n) A)) :=
  Spec.map (CommRingCat.ofHom MvPolynomial.constantCoeff)

/-- A point of affine space lies on the zero section if and only if the coordinates vanish. -/
theorem mem_range_zeroSection_iff {A : Type u} [CommRing A] {n : ℕ}
    (x : PrimeSpectrum (MvPolynomial (Fin n) A)) :
    x ∈ Set.range (PrimeSpectrum.comap (MvPolynomial.constantCoeff :
      MvPolynomial (Fin n) A →+* A)) ↔ ∀ i, MvPolynomial.X i ∈ x.asIdeal := by
  rw [range_comap_of_surjective _ _ fun a => ⟨MvPolynomial.C a, by simp⟩,
    PrimeSpectrum.mem_zeroLocus]
  refine ⟨fun h i => h (by simp [RingHom.mem_ker]), fun h f hf => ?_⟩
  have hf' : f ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin n))) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro d hd
    by_contra hn
    push Not at hn
    have hd0 : d = 0 := Finsupp.ext fun i => hn i trivial
    subst hd0
    exact MvPolynomial.mem_support_iff.1 hd (by
      rw [← MvPolynomial.constantCoeff_eq]; exact hf)
  refine Ideal.span_le.2 ?_ hf'
  rintro _ ⟨i, -, rfl⟩
  exact h i

/-- The complement of the zero section of `𝔸ⁿ` over `Spec A`: the union of the basic open sets of
the coordinates. -/
def zeroSectionCompl (A : Type u) [CommRing A] (n : ℕ) :
    (Spec (.of (MvPolynomial (Fin n) A))).Opens :=
  ⨆ i, PrimeSpectrum.basicOpen (MvPolynomial.X i : MvPolynomial (Fin n) A)

theorem mem_zeroSectionCompl_iff {A : Type u} [CommRing A] {n : ℕ}
    (x : PrimeSpectrum (MvPolynomial (Fin n) A)) :
    x ∈ zeroSectionCompl A n ↔ ∃ i, MvPolynomial.X i ∉ x.asIdeal :=
  Opens.mem_iSup

theorem coe_zeroSectionCompl (A : Type u) [CommRing A] (n : ℕ) :
    (zeroSectionCompl A n : Set (Spec (.of (MvPolynomial (Fin n) A)))) =
      (Set.range (zeroSection A n))ᶜ := by
  ext x
  refine (mem_zeroSectionCompl_iff x).trans ?_
  rw [← not_forall]
  exact (not_congr (mem_range_zeroSection_iff x)).symm

/-- Oqhr-Gt66es-14698 (4:04:58) [ex] The complement of the zero section of `𝔸ⁿ_S`, for `S = Spec A`
nonempty, is affine for `n = 1` and is not for `n ≥ 2` (it is empty for `n = 0`). -/
@[buffalo "Oqhr-Gt66es-14698"]
theorem ex_14698_iff (A : Type u) [CommRing A] [Nontrivial A] (n : ℕ) :
    IsAffineOpen (zeroSectionCompl A n) ↔ n ≤ 1 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    obtain ⟨m, hm⟩ := Ideal.exists_maximal A
    let _ : Field (A ⧸ m) := Ideal.Quotient.field m
    let k := A ⧸ m
    let p : Fin n → Fin 2 := fun i => if i.val = 0 then 0 else 1
    have hp : Function.Surjective p := by
      intro i
      fin_cases i
      · exact ⟨⟨0, by omega⟩, by simp [p]⟩
      · exact ⟨⟨1, by omega⟩, by simp [p]⟩
    let φ : MvPolynomial (Fin n) A →+* MvPolynomial (Fin 2) k :=
      (MvPolynomial.rename p).toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk m))
    have hφ : Function.Surjective φ := (MvPolynomial.rename_surjective p hp).comp
      (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)
    let f : Spec (.of (MvPolynomial (Fin 2) k)) ⟶ Spec (.of (MvPolynomial (Fin n) A)) :=
      Spec.map (CommRingCat.ofHom φ)
    have hf : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ hφ
    have hU : f ⁻¹ᵁ zeroSectionCompl A n = (puncturedAffinePlaneOf k).U := by
      refine Opens.ext (Set.ext fun x => ?_)
      have h1 : f x ∈ zeroSectionCompl A n ↔ ∃ i, MvPolynomial.X i ∉ x.asIdeal := by
        refine (mem_zeroSectionCompl_iff (f x)).trans ?_
        have h2 (i : Fin n) : φ (MvPolynomial.X i) = MvPolynomial.X (p i) := by
          change MvPolynomial.rename p (MvPolynomial.map _ (MvPolynomial.X i)) = _
          rw [MvPolynomial.map_X, MvPolynomial.rename_X]
        refine Iff.trans (b := ∃ i, MvPolynomial.X (p i) ∉ x.asIdeal) ?_ ?_
        · exact exists_congr fun i => not_congr (by
            rw [← h2 i]; exact Iff.rfl)
        · exact ⟨fun ⟨i, hi⟩ => ⟨p i, hi⟩, fun ⟨i, hi⟩ => by
            obtain ⟨j, rfl⟩ := hp i; exact ⟨j, hi⟩⟩
      refine h1.trans ?_
      rw [puncturedAffinePlaneOf_U]
      refine Iff.trans ?_ (Set.mem_union x _ _).symm
      rw [Fin.exists_fin_two]
      exact Iff.rfl
    have h1 : IsAffineOpen (f ⁻¹ᵁ zeroSectionCompl A n) := h.preimage f
    rw [hU] at h1
    exact not_isAffine_puncturedScheme (puncturedAffinePlaneOf k) h1
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · have h1 : zeroSectionCompl A 0 = ⊥ := iSup_of_empty _
      rw [h1]
      exact isAffineOpen_bot _
    · have h2 : zeroSectionCompl A 1 =
          PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 1) A) :=
        iSup_unique fun i : Fin 1 =>
          PrimeSpectrum.basicOpen (MvPolynomial.X i : MvPolynomial (Fin 1) A)
      rw [h2]
      exact IsAffineOpen.Spec_basicOpen _

/-! ### The infinite-dimensional space with doubled origin -/

section Infinite

variable (k : Type u) [Field k]

theorem overlapι_of_ne {i j : Fin 2} (h : i ≠ j) :
    doubledOriginOverlapι k i j = eqToHom (by simp [doubledOriginOverlap, h]) ≫
      (puncturedInfiniteAffineSpace k).ι := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

theorem overlapι_self (i : Fin 2) :
    doubledOriginOverlapι k i i = eqToHom (by simp [doubledOriginOverlap]) := by
  fin_cases i <;> rfl

theorem overlapSwap_eq (i j : Fin 2) :
    doubledOriginOverlapSwap k i j =
      eqToHom (by simp [doubledOriginOverlap, eq_comm (a := i)]) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem doubledOriginGlueData_V (i j : Fin 2) :
    doubledOriginOverlap k i j = (doubledOriginGlueData k).V (.up i, .up j) := by
  by_cases h : i = j <;>
    simp [doubledOriginOverlap, doubledOriginGlueData, CategoryTheory.GlueData.ofGlueData', h]

theorem comp_dite_eq {C : Type*} [Category* C] {W X Y Z : C} {p : Prop} {_ : Decidable p}
    (a : W ⟶ X) (t : p → (X ⟶ Y)) (e : ¬p → (X ⟶ Y)) (b : Y ⟶ Z) (g : W ⟶ Z)
    (h1 : ∀ h, a ≫ t h ≫ b = g) (h2 : ∀ h, a ≫ e h ≫ b = g) :
    a ≫ (if h : p then t h else e h) ≫ b = g := by
  by_cases h : p
  · rw [dite_eq_left h, h1]
  · rw [dite_eq_right h, h2]

theorem eqToHom_comp_three {C : Type*} [Category* C] {W X Y Z : C} (e₁ : W = X) (e₂ : X = Y)
    (e₃ : Y = Z) (e₄ : W = Z) : eqToHom e₁ ≫ eqToHom e₂ ≫ eqToHom e₃ = eqToHom e₄ := by
  subst e₁ e₂ e₃
  simp

theorem eqToHom_comp_five {C : Type*} [Category* C] {W X Y Z T : C} (e₁ : W = X) (e₂ : X = Y)
    (e₃ : Y = Z) (e₄ : Z = T) (e₅ : W = T) :
    eqToHom e₁ ≫ (eqToHom e₂ ≫ 𝟙 Y ≫ eqToHom e₃) ≫ eqToHom e₄ = eqToHom e₅ := by
  subst e₁ e₂ e₃ e₄
  simp

/-- Two copies of `Spec k[t₀, t₁, …]` glued along the complement of the origin. -/
def doubledOrigin : DoubledOriginData k where
  glueData := doubledOriginGlueData k
  indexEquiv := Equiv.ulift.symm
  chartIso _ := Iso.refl _
  overlapIso i j := eqToIso (doubledOriginGlueData_V k i j)
  overlap_f i j := by
    refine comp_dite_eq _ _ _ _ _ (fun h => ?_) fun h => ?_
    · obtain rfl : i = j := Equiv.ulift.symm.injective h
      rw [overlapι_self]
      refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
      exact eqToHom_trans (doubledOriginGlueData_V k i i) _
    · have h' : i ≠ j := fun e => h (congrArg _ e)
      rw [overlapι_of_ne k h']
      refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact congrArg (· ≫ (puncturedInfiniteAffineSpace k).ι)
        (eqToHom_trans (doubledOriginGlueData_V k i j) _)
  transition i j := by
    rw [overlapSwap_eq]
    refine comp_dite_eq _ _ _ _ _ (fun h => ?_) fun h => ?_
    · exact eqToHom_comp_three (doubledOriginGlueData_V k i j) _
        (doubledOriginGlueData_V k j i).symm _
    · exact eqToHom_comp_five (doubledOriginGlueData_V k i j) _ _
        (doubledOriginGlueData_V k j i).symm _

/-- The union of the basic open sets of the coordinates is the complement of the origin. -/
theorem coe_puncturedInfiniteAffineSpace :
    (puncturedInfiniteAffineSpace k : Set (infiniteAffineSpace k)) = {origin k}ᶜ := by
  ext x
  have h1 : x ∈ puncturedInfiniteAffineSpace k ↔ ∃ i, MvPolynomial.X i ∉ x.asIdeal := by
    refine Opens.mem_iSup.trans (exists_congr fun i => ?_)
    rw [basicOpen_eq_of_affine]
    exact Iff.rfl
  refine h1.trans ?_
  rw [← not_forall]
  refine not_congr ⟨fun h => eq_origin_of_X_mem x h, fun h i => ?_⟩
  rw [Set.mem_singleton_iff.1 h]
  change MvPolynomial.constantCoeff (MvPolynomial.X i : MvPolynomial ℕ k) = 0
  simp

/-- Oqhr-Gt66es-15677 (4:21:17) [cex] The complement of the origin in `Spec k[t₀, t₁, …]` is not
quasi-compact, and two copies glued along this open set form a scheme that is not quasi-separated:
neither absolutely nor over `k`. -/
@[buffalo "Oqhr-Gt66es-15677"]
theorem cex_15677_glued :
    (puncturedInfiniteAffineSpace k : Set (infiniteAffineSpace k)) = {origin k}ᶜ ∧
    ¬ IsCompact (puncturedInfiniteAffineSpace k : Set (infiniteAffineSpace k)) ∧
    ¬ QuasiSeparatedSpace (doubledOrigin k).scheme ∧
    ¬ QuasiSeparated (structureMorphism (doubledOrigin k)).val := by
  refine ⟨coe_puncturedInfiniteAffineSpace k, ?_, not_quasiSeparatedSpace_scheme _,
    structureMorphism_not_quasiSeparated _⟩
  rw [coe_puncturedInfiniteAffineSpace]
  exact cex_15677 k

end Infinite

/-! ### Immersions locally of finite presentation -/

/-- A closed immersion `j : X ⟶ U` into an open subscheme `U` of `Y`: the composite `X ⟶ Y` is
locally of finite presentation iff the ideal of `X` in `U` is of finite type. -/
theorem locallyOfFinitePresentation_comp_ι_iff {X Y : Scheme.{u}} (U : Y.Opens)
    (j : X ⟶ U.toScheme) [IsClosedImmersion j] :
    LocallyOfFinitePresentation (j ≫ U.ι) ↔ ∀ V : U.toScheme.affineOpens, (j.ker.ideal V).FG :=
  ⟨fun h => (locallyOfFinitePresentation_iff_fg_ker j).1
      (locallyOfFinitePresentation_of_comp j U.ι h),
    fun h => by
      have := (locallyOfFinitePresentation_iff_fg_ker j).2 h
      infer_instance⟩

/-- Oqhr-Gt66es-12547 (3:29:07) [prop] An immersion `f : X ⟶ Y` is locally of finite presentation
if and only if the quasi-coherent ideal defining it, on an open set `U` of `Y` in which `X` is
closed, is of finite type (finitely generated over every affine open set of `U`). -/
@[buffalo "Oqhr-Gt66es-12547"]
theorem prop_12547_immersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsImmersion f] (U : Y.Opens)
    (j : X ⟶ U.toScheme) [IsClosedImmersion j] (hj : j ≫ U.ι = f) :
    LocallyOfFinitePresentation f ↔ ∀ V : U.toScheme.affineOpens, (j.ker.ideal V).FG := by
  rw [← hj]
  exact locallyOfFinitePresentation_comp_ι_iff U j

/-- The open set and the closed immersion of `prop_12547_immersion` exist for every immersion. -/
theorem prop_12547_exists {X Y : Scheme.{u}} (f : X ⟶ Y) [IsImmersion f] :
    ∃ (U : Y.Opens) (j : X ⟶ U.toScheme), IsClosedImmersion j ∧ j ≫ U.ι = f :=
  ⟨f.coborderRange, f.liftCoborder, inferInstance, f.liftCoborder_ι⟩

end

end Buffalo.AG.Part06
