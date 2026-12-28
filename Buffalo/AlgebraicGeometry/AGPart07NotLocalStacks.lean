/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07LineCharts
public import Buffalo.AlgebraicGeometry.AGPart07LineFamily
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange

/-!
# Buffalo, algebraic geometry, part 07: projective morphisms are not local on the base

Over a field `k` take a projective space `ℙᴺ` and two embeddings of the line in it which multiply
the degrees of invertible modules by `1` and by some other integer. Over the projective line glue
the constant families `ℙᴺ` and `ℙ¹` along the first embedding above `0` and along the second one
above `∞`. The result is projective over each of the two charts of the projective line. An
invertible module on it has the same degree on all the projective spaces and on all the lines of
the two families, so that the two gluings force this degree to be zero; hence no invertible module
is relatively ample.

## Main results

* `Buffalo.AG.Part07.degree_eq_zero`: the degree argument.
* `Buffalo.AG.Part07.exists_locally_projective`: the morphism.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Ample
open Stacks.SheafOfModules Stacks.PicardUFD

universe u

namespace Buffalo.AG.Part07

/-- The degree argument. Let `σ₁` and `σ₂` be two morphisms from the line to a projective space
over a field which multiply the degrees by `1` and by `n ≠ 1`. Suppose that the constant families
of projective spaces and of lines over the spectra of two factorial rings are mapped to a scheme
`X`, that the lines are glued along `σ₁` at a point of the first base and along `σ₂` at a point of
the second one, and that the two families have a common member. Then every invertible module on
`X` is trivial on the members of the families of projective spaces. -/
theorem degree_eq_zero (k A₀ A₁ : Type u) [Field k] [CommRing A₀] [IsDomain A₀]
    [UniqueFactorizationMonoid A₀] [CommRing A₁] [IsDomain A₁] [UniqueFactorizationMonoid A₁]
    {N : ℕ} (hN : 1 ≤ N) {n : ℤ} (hn : n ≠ 1)
    {σ₁ σ₂ : projectiveSpaceOver 1 (Spec (.of k)) ⟶ projectiveSpaceOver N (Spec (.of k))}
    (h₁ : ∀ d, pullbackPicardHom σ₁ (projectiveTwistClassHom N _ d) =
      projectiveTwistClassHom 1 _ d)
    (h₂ : ∀ d, pullbackPicardHom σ₂ (projectiveTwistClassHom N _ d) =
      projectiveTwistClassHom 1 _ (n * d))
    {X : Scheme.{u}} (c₀ : projectiveSpaceOver N (Spec (.of A₀)) ⟶ X)
    (d₀ : projectiveSpaceOver 1 (Spec (.of A₀)) ⟶ X)
    (c₁ : projectiveSpaceOver N (Spec (.of A₁)) ⟶ X)
    (d₁ : projectiveSpaceOver 1 (Spec (.of A₁)) ⟶ X)
    (z₀ v₀ : Spec (.of k) ⟶ Spec (.of A₀)) (z₁ v₁ : Spec (.of k) ⟶ Spec (.of A₁))
    (r₀ : projectiveSpaceOverMap 1 z₀ ≫ d₀ = σ₁ ≫ projectiveSpaceOverMap N z₀ ≫ c₀)
    (r₁ : projectiveSpaceOverMap 1 z₁ ≫ d₁ = σ₂ ≫ projectiveSpaceOverMap N z₁ ≫ c₁)
    (rc : projectiveSpaceOverMap N v₀ ≫ c₀ = projectiveSpaceOverMap N v₁ ≫ c₁)
    (rd : projectiveSpaceOverMap 1 v₀ ≫ d₀ = projectiveSpaceOverMap 1 v₁ ≫ d₁)
    (x : X.picardGroup) : pullbackPicardHom (projectiveSpaceOverMap N z₀ ≫ c₀) x = 0 := by
  obtain ⟨m₀, hm₀⟩ := (bijective_projectiveTwistClassHom A₀ N hN).surjective
    (pullbackPicardHom c₀ x)
  obtain ⟨m₁, hm₁⟩ := (bijective_projectiveTwistClassHom A₁ N hN).surjective
    (pullbackPicardHom c₁ x)
  obtain ⟨e₀, he₀⟩ := (bijective_projectiveTwistClassHom A₀ 1 one_pos).surjective
    (pullbackPicardHom d₀ x)
  obtain ⟨e₁, he₁⟩ := (bijective_projectiveTwistClassHom A₁ 1 one_pos).surjective
    (pullbackPicardHom d₁ x)
  have injN := (bijective_projectiveTwistClassHom k N hN).injective
  have inj1 := (bijective_projectiveTwistClassHom k 1 one_pos).injective
  have E₀ : e₀ = m₀ := by
    have h := congrArg (fun φ => pullbackPicardHom φ x) r₀
    simp only [pullbackPicardHom_comp_apply] at h
    rw [← hm₀, ← he₀, pullbackPicardHom_projectiveTwistClassHom,
      pullbackPicardHom_projectiveTwistClassHom, h₁] at h
    exact inj1 h
  have E₁ : e₁ = n * m₁ := by
    have h := congrArg (fun φ => pullbackPicardHom φ x) r₁
    simp only [pullbackPicardHom_comp_apply] at h
    rw [← hm₁, ← he₁, pullbackPicardHom_projectiveTwistClassHom,
      pullbackPicardHom_projectiveTwistClassHom, h₂] at h
    exact inj1 h
  have E₂ : m₀ = m₁ := by
    have h := congrArg (fun φ => pullbackPicardHom φ x) rc
    simp only [pullbackPicardHom_comp_apply] at h
    rw [← hm₀, ← hm₁, pullbackPicardHom_projectiveTwistClassHom,
      pullbackPicardHom_projectiveTwistClassHom] at h
    exact injN h
  have E₃ : e₀ = e₁ := by
    have h := congrArg (fun φ => pullbackPicardHom φ x) rd
    simp only [pullbackPicardHom_comp_apply] at h
    rw [← he₀, ← he₁, pullbackPicardHom_projectiveTwistClassHom,
      pullbackPicardHom_projectiveTwistClassHom] at h
    exact inj1 h
  have h₀ : m₀ = 0 := by
    have h : (n - 1) * m₀ = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      rw [E₀, E₁, ← E₂] at E₃
      exact E₃.symm
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hn)
  rw [pullbackPicardHom_comp_apply, ← hm₀, h₀, map_zero, map_zero]

/-- A morphism whose base change to an open subscheme is projective is projective over the
corresponding open set. -/
theorem isProjective_morphismRestrict {X Y U X' : Scheme.{u}} {f : X ⟶ Y} {i : U ⟶ Y}
    [IsOpenImmersion i] {b : X' ⟶ X} {p : X' ⟶ U} (h : IsPullback b p f i)
    (hp : IsProjective p) : IsProjective (f ∣_ i.opensRange) := by
  have h₁ := isPullback_morphismRestrict f i.opensRange
  have h₂ : i.isoOpensRange.inv ≫ i = i.opensRange.ι := i.isoOpensRange_inv_comp
  let q : (f ⁻¹ᵁ i.opensRange).toScheme ⟶ X' :=
    h.lift (f ⁻¹ᵁ i.opensRange).ι (f ∣_ i.opensRange ≫ i.isoOpensRange.inv)
      (by rw [Category.assoc, h₂]; exact h₁.w.symm)
  have h₃ : IsPullback q (f ∣_ i.opensRange) p i.isoOpensRange.inv := by
    refine IsPullback.of_right (h₁₂ := b) (h₂₂ := i) (v₁₃ := f) ?_ (h.lift_snd _ _ _) h
    rw [h.lift_fst, h₂]
    exact h₁.flip
  exact IsProjective.of_isPullback h₃.flip hp

/-- The coordinate of a chart of the projective line is invertible on the intersection with the
other one. -/
theorem isUnit_lineChart (k : Type u) [CommRing k] (i : Fin 2) {V U : Scheme.{u}}
    {j : V ⟶ Spec (.of (MvPolynomial PUnit.{u + 1} k))} {j' : V ⟶ U}
    {ι : U ⟶ projectiveSpaceOver 1 (Spec (.of k))} (h : j ≫ lineChart k i = j' ≫ ι)
    (hι : Set.range ι ⊆ Set.range (lineChart k (1 - i))) :
    IsUnit (j.appTop (specFun (MvPolynomial.X PUnit.unit))) := by
  refine V.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun x hx => ?_
  refine (Scheme.mem_basicOpen V _ x hx).1 ?_
  have h₁ : j x ∈ PrimeSpectrum.basicOpen
      (MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{u + 1} k) := by
    refine (lineChart_mem_range_iff k i _).1 (hι ⟨j' x, ?_⟩)
    rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
  have h₂ := Scheme.preimage_basicOpen_top j (specFun (MvPolynomial.X PUnit.unit))
  have h₃ := basicOpen_eq_of_affine (R := .of (MvPolynomial PUnit.{u + 1} k))
    (MvPolynomial.X PUnit.unit)
  rw [← h₂]
  change j x ∈ (Spec (.of (MvPolynomial PUnit.{u + 1} k))).basicOpen _
  exact h₃ ▸ h₁

/-- Over the projective line over a field there is a morphism which is projective over each of the
two charts and for which no invertible module is relatively ample. -/
theorem exists_locally_projective (k : Type u) [Field k] :
    ∃ (X : Scheme.{u}) (f : X ⟶ projectiveSpaceOver 1 (Spec (.of k))),
      (∀ i, IsProjective (f ∣_ (lineChart k i).opensRange)) ∧
      ∀ (L : X.Modules) [IsInvertibleModule X L], ¬ Stacks.RelativeAmple.IsRelativelyAmple f L := by
  obtain ⟨N, n, σ₁, σ₂, hN, hn, hc₁, hc₂, hσ₁, hσ₂, hd₁, hd₂⟩ := exists_embeddings k
  let A := MvPolynomial PUnit.{u + 1} k
  let g : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom MvPolynomial.C)
  let s : Γ(Spec (.of A), ⊤) := specFun (MvPolynomial.X PUnit.unit)
  let z : Spec (.of k) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (MvPolynomial.eval 0))
  let ι₀ := lineChart k 0
  let ι₁ := lineChart k 1
  let j₀ := pullback.fst ι₀ ι₁
  let j₁ := pullback.snd ι₀ ι₁
  have hj : IsPullback j₀ j₁ ι₀ ι₁ := IsPullback.of_hasPullback _ _
  have hzg : z ≫ g = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact MvPolynomial.eval_C a
  have hz : z.appTop s = 0 := by
    rw [specMap_appTop_specFun, MvPolynomial.eval_X, specFun, Pi.zero_apply, map_zero]
  have hu₀ : IsUnit (j₀.appTop s) := isUnit_lineChart k 0 hj.w subset_rfl
  have hu₁ : IsUnit (j₁.appTop s) := isUnit_lineChart k 1 hj.w.symm subset_rfl
  -- a point of the intersection of the two charts
  let v₀ : Spec (.of k) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (MvPolynomial.eval 1))
  have hv : Set.range (v₀ ≫ ι₀) ⊆ Set.range ι₁ := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    refine (lineChart_mem_range_iff k 0 _).2 ?_
    change MvPolynomial.eval 1 (MvPolynomial.X PUnit.unit) ∉ x.asIdeal
    rw [MvPolynomial.eval_X, Pi.one_apply]
    exact (Ideal.ne_top_iff_one _).1 x.isPrime.ne_top
  let v : Spec (.of k) ⟶ pullback ι₀ ι₁ :=
    pullback.lift v₀ (IsOpenImmersion.lift ι₁ (v₀ ≫ ι₀) hv)
      (IsOpenImmersion.lift_fac ι₁ (v₀ ≫ ι₀) hv).symm
  obtain ⟨X, f, b₀, b₁, hb, hf₀, hf₁⟩ := exists_glue hj (mem_range_lineChart k)
    (isPullback_lineFamily σ₁ hσ₁ g s j₀ hu₀) (isPullback_lineFamily σ₂ hσ₂ g s j₁ hu₁)
  refine ⟨X, f, fun i => ?_, ?_⟩
  · fin_cases i
    · exact isProjective_morphismRestrict hf₀ (isProjective_lineFamily σ₁ hσ₁ g s)
    · exact isProjective_morphismRestrict hf₁ (isProjective_lineFamily σ₂ hσ₂ g s)
  intro L hL hA
  have hbN := congrArg (coprod.inl ≫ ·) hb
  have hbL := congrArg (coprod.inr ≫ ·) hb
  simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.assoc] at hbN hbL
  have hzero := degree_eq_zero k A A hN hn hd₁ hd₂ (spaceIn σ₁ hσ₁ g s ≫ b₀)
    (lineIn σ₁ hσ₁ g s ≫ b₀) (spaceIn σ₂ hσ₂ g s ≫ b₁) (lineIn σ₂ hσ₂ g s ≫ b₁)
    z (v ≫ j₀) z (v ≫ j₁)
    (by simpa only [Category.assoc] using congrArg (· ≫ b₀) (comp_lineIn σ₁ hσ₁ g s z hzg hz))
    (by simpa only [Category.assoc] using congrArg (· ≫ b₁) (comp_lineIn σ₂ hσ₂ g s z hzg hz))
    (by rw [← projectiveSpaceOverMap_comp, ← projectiveSpaceOverMap_comp, Category.assoc,
      Category.assoc, hbN])
    (by rw [← projectiveSpaceOverMap_comp, ← projectiveSpaceOverMap_comp, Category.assoc,
      Category.assoc, hbL])
    (X.picardClass L hL)
  -- the restriction of `L` to the first chart is ample
  have hA₀ := (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple _ _).1
    (Stacks.RelativeAmpleBaseChange.isRelativelyAmple_modulePullback_unconditional f ι₀ L hA)
  have hzc : IsClosedImmersion z := by
    have : IsClosedImmersion (z ≫ g) := by rw [hzg]; infer_instance
    exact IsClosedImmersion.of_comp z g
  have hzN : IsClosedImmersion (projectiveSpaceOverMap N z) :=
    MorphismProperty.of_isPullback (isPullback_projMap N z).flip hzc
  let h : projectiveSpaceOver N (Spec (.of k)) ⟶ pullback f ι₀ :=
    projectiveSpaceOverMap N z ≫ spaceIn σ₁ hσ₁ g s ≫ hf₀.isoPullback.hom
  have hh : h ≫ pullback.fst f ι₀ = projectiveSpaceOverMap N z ≫ spaceIn σ₁ hσ₁ g s ≫ b₀ := by
    simp only [h, Category.assoc, IsPullback.isoPullback_hom_fst]
  have hAz := Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom h _ hA₀
  refine picardClass_ne_zero_of_isAmple k hN _ hAz ?_
  rw [← hh, pullbackPicardHom_comp_apply] at hzero
  refine Eq.trans ?_ hzero
  exact ((congrArg _ (pullbackPicardHom_picardClass _ _ _)).trans
    (pullbackPicardHom_picardClass _ _ _)).symm

end Buffalo.AG.Part07

end
