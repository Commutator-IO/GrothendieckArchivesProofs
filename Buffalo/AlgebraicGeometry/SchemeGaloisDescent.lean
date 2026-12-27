/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.SchemeDescent
public import StacksFrontier.AlgebraicGeometry.Variety.Geometric.GaloisInvariantClosed
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: Galois descent of morphisms of schemes

Let `K/k` be a Galois extension, finite or not, with group `Γ`, and `X`, `Y` schemes over `k`. The
`k`-morphisms `X ⟶ Y` are the `K`-morphisms `X_K ⟶ Y_K` which commute with the action of `Γ`.

## Main results

* `Buffalo.AG.exists_algebraMap_eq_of_invariant`: the invariants of `A ⊗[k] K` are `A`.
* `Buffalo.AG.existsUnique_of_galois_invariant`: a morphism `X_K ⟶ Y` invariant under `Γ` comes from
  a unique morphism `X ⟶ Y`.
* `Buffalo.AG.galois_equivariant_iff_existsUnique`: a `K`-morphism `X_K ⟶ Y_K` which commutes with
  `Γ` comes from a unique `k`-morphism `X ⟶ Y`.

## Implementation notes

An open subset of `X_K` stable under `Γ` is the inverse image of an open subset of `X`, because `Γ`
is transitive on the fibres of `X_K ⟶ X`. This reduces the first statement to `X` and `Y` affine,
where it is the computation of the invariants. The self-map of `X_K` defined by `σ` is
`AlgebraicGeometry.galoisBaseChangeMap`.

## References

* the Buffalo lectures on algebraic geometry (1973), videos `3ULFIl_2Wis` and `vuys5SNs2eQ`
* Stacks Project, tag 0CDR
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct

universe u

namespace Buffalo.AG

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- For `K/k` Galois and `A` a `k`-algebra, the elements of `A ⊗[k] K` invariant under the Galois
group are the elements of `A`. -/
theorem exists_algebraMap_eq_of_invariant [IsGalois k K] {A : Type u} [CommRing A] [Algebra k A]
    (x : A ⊗[k] K) (hx : ∀ σ : K ≃ₐ[k] K, tensorGaloisAut k K A σ x = x) :
    ∃ a : A, a ⊗ₜ[k] (1 : K) = x := by
  let b := Module.Free.chooseBasis k A
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := K) b
  have he : ∀ (σ : K ≃ₐ[k] K) (y : A ⊗[k] K) (i), e (tensorGaloisAut k K A σ y) i = σ (e y i) := by
    intro σ y i
    induction y using TensorProduct.inductionOn with
    | tmul a c => simp [e, tensorGaloisAut_apply]
    | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
  have hfix : ∀ i, ∃ c : k, algebraMap k K c = e x i := by
    intro i
    have h : e x i ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[k] K)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ _
      rw [← he, hx]
    rw [InfiniteGalois.fixedField_bot] at h
    exact IntermediateField.mem_bot.1 h
  choose c hc using hfix
  refine ⟨∑ i ∈ (e x).support, c i • b i, e.injective (Finsupp.ext fun i => ?_)⟩
  classical
  rw [TensorProduct.sum_tmul, map_sum, Finsupp.finsetSum_apply]
  have h1 : ∀ j, e ((c j • b j) ⊗ₜ[k] (1 : K)) i = if j = i then e x j else 0 := by
    intro j
    rw [← hc]
    simp [e, Finsupp.single_apply, Algebra.algebraMap_eq_smul_one]
  simp only [h1, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

variable {k K} {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The projection `X_K ⟶ X` of the scheme deduced from `X` by the extension of scalars `K/k`. -/
noncomputable abbrev extFst (K : Type u) [Field K] [Algebra k K] (f : X ⟶ Spec (.of k)) :
    pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ X := pullback.fst _ _

/-- The affine case: a morphism `(Spec R)_K ⟶ Spec B` invariant under the Galois group comes from
a morphism `Spec R ⟶ Spec B`. -/
theorem exists_of_galois_invariant_affine [IsGalois k K] {R B : CommRingCat.{u}} [Algebra k R]
    (φ : pullback (Spec.map (CommRingCat.ofHom (algebraMap k R)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ Spec B)
    (hφ : ∀ σ : K ≃ₐ[k] K,
      galoisBaseChangeMap k K _ (Spec.map (CommRingCat.ofHom (algebraMap k R))) σ ≫ φ = φ) :
    ∃ h : Spec R ⟶ Spec B, extFst K _ ≫ h = φ := by
  let ε := pullbackSpecIso k R K
  obtain ⟨t, ht⟩ : ∃ t : B ⟶ .of (R ⊗[k] K), Spec.map t = ε.inv ≫ φ :=
    ⟨Spec.preimage _, Spec.map_preimage _⟩
  have hinv : ∀ (σ : K ≃ₐ[k] K) (b : B), tensorGaloisAut k K R σ (t.hom b) = t.hom b := by
    intro σ b
    have h1 : Spec.map (t ≫ CommRingCat.ofHom (tensorGaloisAut k K R σ).toRingEquiv.toRingHom) =
        Spec.map t := by
      rw [Spec.map_comp, ht]
      have h2 := hφ σ
      have h3 := galoisBaseChangeMap_pullbackSpecIso k K R σ
      rw [h3] at h2
      rw [← cancel_epi ε.hom, Iso.hom_inv_id_assoc]
      simpa only [Category.assoc] using h2
    exact congrArg (fun s => s.hom b) (Spec.map_injective h1)
  choose s hs using fun b => exists_algebraMap_eq_of_invariant k K (t.hom b) fun σ => hinv σ b
  have hinj : Function.Injective fun a : R => a ⊗ₜ[k] (1 : K) :=
    Algebra.TensorProduct.includeLeft_injective (S := k) (algebraMap k K).injective
  let s' : B →+* R :=
    { toFun := s
      map_one' := hinj ((hs 1).trans (map_one _))
      map_zero' := hinj (by simpa using hs 0)
      map_mul' := fun a b => hinj (by
        change s (a * b) ⊗ₜ[k] (1 : K) = (s a * s b) ⊗ₜ[k] (1 : K)
        rw [hs, map_mul, ← hs a, ← hs b, Algebra.TensorProduct.tmul_mul_tmul, one_mul])
      map_add' := fun a b => hinj (by
        change s (a + b) ⊗ₜ[k] (1 : K) = (s a + s b) ⊗ₜ[k] (1 : K)
        rw [hs, map_add, ← hs a, ← hs b, TensorProduct.add_tmul]) }
  refine ⟨Spec.map (CommRingCat.ofHom s'), ?_⟩
  have h4 : t = CommRingCat.ofHom s' ≫
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := R) (B := K)) := by
    ext b
    exact (hs b).symm
  have h5 : ε.inv ≫ φ = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := R) (B := K))) ≫
        Spec.map (CommRingCat.ofHom s') := by
    rw [← ht, h4, Spec.map_comp]
  rw [← cancel_epi ε.inv, h5, ← pullbackSpecIso_inv_fst, Category.assoc]

/-- An open subset of `X_K` stable under the Galois group is the inverse image of an open subset of
`X`. -/
theorem exists_opens_of_galois_stable [IsGalois k K]
    (O : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).Opens)
    (hO : ∀ σ : K ≃ₐ[k] K, galoisBaseChangeMap k K X f σ ⁻¹ᵁ O = O) :
    ∃ U : X.Opens, extFst K f ⁻¹ᵁ U = O := by
  obtain ⟨T, hT, h⟩ := exists_closed_subset_with_preimage_eq_of_galois_invariant k K X f
    (O : Set _)ᶜ O.isOpen.isClosed_compl fun σ => by
      rw [Set.preimage_compl]
      exact congrArg compl (congrArg TopologicalSpace.Opens.carrier (hO σ))
  refine ⟨⟨Tᶜ, hT.isOpen_compl⟩, TopologicalSpace.Opens.ext ?_⟩
  change _ ⁻¹' Tᶜ = _
  rw [Set.preimage_compl, h, compl_compl]

/-- The affine case, for an arbitrary morphism `Spec R ⟶ Spec k`. -/
theorem exists_of_galois_invariant_affine' [IsGalois k K] {R B : CommRingCat.{u}}
    (f₀ : Spec R ⟶ Spec (.of k))
    (φ : pullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ Spec B)
    (hφ : ∀ σ : K ≃ₐ[k] K, galoisBaseChangeMap k K _ f₀ σ ≫ φ = φ) :
    ∃ h : Spec R ⟶ Spec B, extFst K f₀ ≫ h = φ := by
  obtain ⟨α, rfl⟩ : ∃ α, Spec.map α = f₀ := ⟨Spec.preimage f₀, Spec.map_preimage f₀⟩
  let : Algebra k R := α.hom.toAlgebra
  exact exists_of_galois_invariant_affine φ hφ

/-- The morphism `Z_K ⟶ X_K` deduced from `i : Z ⟶ X`. -/
noncomputable abbrev extMap (K : Type u) [Field K] [Algebra k K] {Z : Scheme.{u}} (i : Z ⟶ X)
    (f : X ⟶ Spec (.of k)) :
    pullback (i ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
  pullback.map _ _ _ _ i (𝟙 _) (𝟙 _) (by simp) (by simp)

theorem galoisBaseChangeMap_extMap {Z : Scheme.{u}} (i : Z ⟶ X) (σ : K ≃ₐ[k] K) :
    galoisBaseChangeMap k K Z (i ≫ f) σ ≫ extMap K i f =
      extMap K i f ≫ galoisBaseChangeMap k K X f σ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, galoisBaseChangeMap_fst, pullback.lift_fst]
    rw [reassoc_of% galoisBaseChangeMap_fst]
  · simp only [Category.assoc, galoisBaseChangeMap_snd, pullback.lift_snd, Category.comp_id]
    rw [pullback.lift_snd_assoc, Category.comp_id]

instance surjective_spec_field : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
  ⟨fun y => ⟨(⊥ : PrimeSpectrum K), Subsingleton.elim (α := PrimeSpectrum k) _ y⟩⟩

variable {f}

/-- Locally on `X`, a morphism `X_K ⟶ Y` invariant under the Galois group comes from `X`. -/
theorem exists_local_of_galois_invariant [IsGalois k K]
    (φ : pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ Y)
    (hφ : ∀ σ : K ≃ₐ[k] K, galoisBaseChangeMap k K X f σ ≫ φ = φ) (x : X) :
    ∃ (R : CommRingCat.{u}) (i : Spec R ⟶ X) (h : Spec R ⟶ Y), IsOpenImmersion i ∧
      x ∈ Set.range i ∧ extFst K (i ≫ f) ≫ h = extMap K i f ≫ φ := by
  have hs : Surjective (extFst K f) := inferInstance
  obtain ⟨y, hy⟩ := hs.surj x
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := φ y) (U := ⊤) trivial
  obtain ⟨U, hU⟩ := exists_opens_of_galois_stable f (φ ⁻¹ᵁ V) fun σ => by
    rw [← Scheme.Hom.comp_preimage, hφ]
  have hxU : x ∈ U := by
    have : y ∈ extFst K f ⁻¹ᵁ U := hU ▸ hyV
    rw [← hy]
    exact this
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset hxU
  have hr : Set.range (extMap K hW.fromSpec f ≫ φ) ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    have h1 : extFst K f (extMap K hW.fromSpec f z) = hW.fromSpec (extFst K _ z) := by
      have h4 : extMap K hW.fromSpec f ≫ extFst K f = extFst K _ ≫ hW.fromSpec :=
        pullback.lift_fst _ _ _
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h4]
    have h2 : hW.fromSpec (extFst K _ z) ∈ (W : Set X) := by
      rw [← hW.range_fromSpec]
      exact Set.mem_range_self _
    have h3 : extMap K hW.fromSpec f z ∈ extFst K f ⁻¹ᵁ U := by
      change extFst K f (extMap K hW.fromSpec f z) ∈ U
      rw [h1]
      exact hWU h2
    rw [hU] at h3
    rw [Scheme.Hom.comp_apply]
    exact h3
  obtain ⟨h, hh⟩ := exists_of_galois_invariant_affine' (hW.fromSpec ≫ f)
    (IsOpenImmersion.lift hV.fromSpec _ hr) fun σ => by
      rw [← cancel_mono hV.fromSpec, Category.assoc, IsOpenImmersion.lift_fac,
        reassoc_of% galoisBaseChangeMap_extMap, hφ]
  refine ⟨_, hW.fromSpec, h ≫ hV.fromSpec, inferInstance, ?_, ?_⟩
  · rwa [hW.range_fromSpec]
  · rw [reassoc_of% hh, IsOpenImmersion.lift_fac]

/-- Let `K/k` be a Galois extension, finite or not, and `X`, `Y` schemes, `X` over `k`. A morphism
`X_K ⟶ Y` invariant under the Galois group comes from a unique morphism `X ⟶ Y`. -/
theorem existsUnique_of_galois_invariant [IsGalois k K]
    (φ : pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ Y)
    (hφ : ∀ σ : K ≃ₐ[k] K, galoisBaseChangeMap k K X f σ ≫ φ = φ) :
    ∃! ψ : X ⟶ Y, extFst K f ≫ ψ = φ := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
  have key : ∀ {Z : Scheme.{u}} (a b : Z ⟶ pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap k K)))), a ≫ extFst K f = b ≫ extFst K f → a ≫ φ = b ≫ φ := by
    intro Z a b hab
    choose R i h hi hx H using exists_local_of_galois_invariant φ hφ
    have : ∀ x, IsOpenImmersion (i x) := hi
    let 𝒰 : X.OpenCover :=
      { I₀ := X
        X := fun x => Spec (R x)
        f := i
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          exact ⟨fun x => ⟨x, hx x⟩, inferInstance⟩ }
    have hloc : ∀ (x : X) {P : Scheme.{u}} (c : P ⟶ pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap k K)))) (r : P ⟶ Spec (R x)), c ≫ extFst K f = r ≫ i x →
          c ≫ φ = r ≫ h x := by
      intro x P c r hc
      let l : P ⟶ pullback (i x ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
        pullback.lift r (c ≫ pullback.snd _ _) (by
          rw [Category.assoc, ← pullback.condition, ← reassoc_of% hc])
      have hl : l ≫ extMap K (i x) f = c := by
        apply pullback.hom_ext
        · simp [l, hc]
        · simp [l]
      rw [← hl, Category.assoc, ← H, pullback.lift_fst_assoc]
    refine Scheme.Cover.hom_ext (𝒰.pullback₁ (a ≫ extFst K f)) _ _ fun x => ?_
    have h1 : pullback.fst (a ≫ extFst K f) (i x) ≫ a ≫ extFst K f = pullback.snd _ _ ≫ i x :=
      pullback.condition
    change pullback.fst (a ≫ extFst K f) (i x) ≫ a ≫ φ = pullback.fst _ (i x) ≫ b ≫ φ
    rw [← Category.assoc, ← Category.assoc, hloc x _ (pullback.snd _ _) (by simpa using h1),
      hloc x _ (pullback.snd (a ≫ extFst K f) (i x)) (by rw [Category.assoc, ← hab]; exact h1)]
  refine ⟨EffectiveEpi.desc (extFst K f) φ key, EffectiveEpi.fac _ _ _, fun ψ hψ => ?_⟩
  rw [← cancel_epi (extFst K f), hψ, EffectiveEpi.fac]

variable {g : Y ⟶ Spec (.of k)}

/-- 3ULFIl_2Wis-19972 (5:32:52) and 20510 (5:41:50) [prop] Let `K/k` be a Galois extension, finite
or not, and `X`, `Y` two `k`-schemes. A `K`-morphism `φ : X_K ⟶ Y_K` commutes with the action of the
Galois group if and only if it comes from a `k`-morphism `X ⟶ Y`, which is then unique. -/
@[buffalo "3ULFIl_2Wis-19972", buffalo "3ULFIl_2Wis-20510"]
theorem galois_equivariant_iff_existsUnique [IsGalois k K]
    (φ : pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶
      pullback g (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (hφ : φ ≫ pullback.snd _ _ = pullback.snd _ _) :
    (∀ σ : K ≃ₐ[k] K, galoisBaseChangeMap k K X f σ ≫ φ = φ ≫ galoisBaseChangeMap k K Y g σ) ↔
      ∃! ψ : X ⟶ Y, ψ ≫ g = f ∧ extFst K f ≫ ψ = φ ≫ extFst K g := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
  constructor
  · intro H
    obtain ⟨ψ, hψ, hu⟩ := existsUnique_of_galois_invariant (φ ≫ extFst K g) fun σ => by
      rw [reassoc_of% H, galoisBaseChangeMap_fst]
    refine ⟨ψ, ⟨?_, hψ⟩, fun ψ' h => hu ψ' h.2⟩
    rw [← cancel_epi (extFst K f), reassoc_of% hψ, pullback.condition, reassoc_of% hφ,
      pullback.condition]
  · rintro ⟨ψ, ⟨-, hψ⟩, -⟩ σ
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, galoisBaseChangeMap_fst, ← hψ,
        reassoc_of% galoisBaseChangeMap_fst]
    · rw [Category.assoc, Category.assoc, galoisBaseChangeMap_snd, reassoc_of% hφ, hφ,
        galoisBaseChangeMap_snd]

end Buffalo.AG
