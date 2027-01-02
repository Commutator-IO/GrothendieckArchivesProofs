/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.SchemeGaloisDescent
public import Buffalo.AlgebraicGeometry.SchemeGaloisGroupScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: actions of the Galois group scheme

Let `K/k` be a Galois extension, finite or not, with group `Γ`, and `Γ_k` the limit of the constant
group schemes of the finite quotients. An action of `Γ_k` on a `K`-scheme, compatible with the
action on `Spec K`, is determined by the action of the elements of `Γ`.

## Main results

* `Buffalo.AG.eq_zero_of_forall_lift_eq_zero`: for a `K`-algebra `B`, the homomorphism
  `B ⊗[k] K → ∏_σ B`, `b ⊗ y ↦ (b σ(y))_σ` is injective.
* `Buffalo.AG.Part09.prop_20447_scheme`: two actions of `Γ_k` with the same restriction to `Γ`
  are equal.

## Implementation notes

The action is a morphism `X' ×_k Spec K ⟶ X'`. The locus where two such morphisms agree is a
subscheme stable under `Γ`, which contains the graphs of the elements of `Γ`: it is everything as a
set because `Γ` is transitive on the fibres, and as a scheme because of the injectivity above.

## References

* the Buffalo lectures on algebraic geometry (1973), video `3ULFIl_2Wis` (5:40:47)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct MonObj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

universe u

namespace Buffalo.AG

section Algebra

variable {k K B : Type u} [Field k] [Field K] [Algebra k K] [CommRing B] [Algebra k B] [Algebra K B]
  [IsScalarTower k K B]

/-- The homomorphism `B ⊗[k] K → B`, `b ⊗ y ↦ b σ(y)`. -/
noncomputable def graphHom (B : Type u) [CommRing B] [Algebra k B] [Algebra K B]
    [IsScalarTower k K B] (σ : K ≃ₐ[k] K) : B ⊗[k] K →ₐ[k] B :=
  Algebra.TensorProduct.lift (AlgHom.id k B) ((Algebra.ofId K B).restrictScalars k |>.comp
    (σ : K →ₐ[k] K)) fun _ _ => Commute.all _ _

theorem graphHom_tmul (σ : K ≃ₐ[k] K) (b : B) (y : K) :
    graphHom B σ (b ⊗ₜ y) = b * algebraMap K B (σ y) := by
  simp [graphHom, Algebra.ofId_apply]

/-- An element of `B ⊗[k] K` whose images in `B` by all the `b ⊗ y ↦ b σ(y)` vanish is zero. -/
theorem eq_zero_of_forall_lift_eq_zero [IsGalois k K] (t : B ⊗[k] K)
    (h : ∀ σ : K ≃ₐ[k] K, graphHom B σ t = 0) : t = 0 := by
  classical
  let e := Module.Free.chooseBasis k K
  let E := TensorProduct.equivFinsuppOfBasisRight (M := B) e
  let c := E t
  have ht : t = ∑ i ∈ c.support, c i ⊗ₜ[k] e i := by
    apply E.injective
    ext j
    rw [map_sum, sum_apply]
    have h1 : ∀ i, E (c i ⊗ₜ[k] e i) j = if i = j then c i else 0 := by
      intro i
      rw [if_congr (eq_comm (a := i) (b := j)) rfl rfl]
      simp [E, Finsupp.single_apply]
    simp only [h1, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq, ite_not]
    split_ifs with h <;> simp [c] at h ⊢
    simp [h]
  let s : Finset K := c.support.image e
  have hs : LinearIndepOn (FixedPoints.subfield (K ≃ₐ[k] K) K) id (s : Set K) := by
    have h₁ : LinearIndependent k (fun i : c.support => e i) :=
      e.linearIndependent.comp _ Subtype.val_injective
    rw [linearIndepOn_finset_iff]
    intro g hg y hy
    have hfix : ∀ x : FixedPoints.subfield (K ≃ₐ[k] K) K, ∃ a : k, algebraMap k K a = x := by
      intro x
      have hx : (x : K) ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[k] K)) := by
        rw [IntermediateField.mem_fixedField_iff]
        exact fun σ _ => x.property σ
      rw [InfiniteGalois.fixedField_bot] at hx
      exact IntermediateField.mem_bot.1 hx
    choose a ha using hfix
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    have h₂ : ∑ i ∈ c.support, a (g (e i)) • e i = 0 := by
      rw [← hg, Finset.sum_image fun i _ j _ hij => e.injective hij]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, ha]
      rfl
    have h₃ := (linearIndependent_iff'.1 e.linearIndependent) c.support _ h₂ i hi
    refine Subtype.ext ?_
    rw [← ha, h₃, map_zero]
    rfl
  have hl := FixedPoints.linearIndependent_smul_of_linearIndependent (K ≃ₐ[k] K) K hs
  have hz : ∀ i ∈ c.support, c i = 0 := by
    intro i hi
    rw [← Module.forall_dual_apply_eq_zero_iff K]
    intro lam
    have hf (j) (hj : j ∈ c.support) :
        ∑ l ∈ c.support with e l = e j, lam (c l) = lam (c j) :=
      Finset.sum_eq_single_of_mem j (Finset.mem_filter.2 ⟨hj, rfl⟩) fun l hl hlj =>
        absurd (e.injective (Finset.mem_filter.1 hl).2) hlj
    have h₁ : ∑ y ∈ s, (fun y => ∑ j ∈ c.support with e j = y, lam (c j)) y •
        MulAction.toFun (K ≃ₐ[k] K) K y = 0 := by
      funext σ
      have h₂ := congrArg lam (h σ)
      rw [ht, map_sum, map_sum, map_zero] at h₂
      rw [Finset.sum_apply, Pi.zero_apply, ← h₂, Finset.sum_image fun i _ j _ hij =>
        e.injective hij]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Pi.smul_apply, graphHom_tmul, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
        smul_eq_mul, mul_comm]
      congr 1
      exact hf j hj
    have h₃ := (linearIndepOn_finset_iff.1 hl) _ h₁ (e i) (Finset.mem_image_of_mem _ hi)
    change ∑ j ∈ c.support with e j = e i, lam (c j) = 0 at h₃
    exact (hf i hi).symm.trans h₃
  rw [ht]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hz i hi, zero_tmul]

end Algebra

section Geometry

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A subscheme of `X_K` which is stable under the Galois group and contains the image of a section
of `X_K ⟶ X` contains all the points of `X_K`. -/
theorem surjective_of_isImmersion_of_stable [IsGalois k K] {X E : Scheme.{u}}
    {f : X ⟶ Spec (.of k)}
    (i : E ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) [IsImmersion i]
    (hi : ∀ σ : K ≃ₐ[k] K, ∀ p ∈ Set.range i, galoisBaseChangeMap k K X f σ p ∈ Set.range i)
    (hX : ∀ x : X, ∃ p ∈ Set.range i, extFst K f p = x) : Surjective i := by
  let g := galoisBaseChangeMap k K X f
  have hg (σ : K ≃ₐ[k] K) (p) : g σ (g σ⁻¹ p) = p := by
    have h : g σ⁻¹ ≫ g σ = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, galoisBaseChangeMap_fst, galoisBaseChangeMap_fst, Category.id_comp]
      · rw [Category.assoc, galoisBaseChangeMap_snd, reassoc_of% galoisBaseChangeMap_snd,
          Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have : σ⁻¹.toRingEquiv.toRingHom.comp σ.toRingEquiv.toRingHom = RingHom.id K :=
          RingHom.ext fun x => AlgEquiv.symm_apply_apply σ x
        rw [this]
        exact (congrArg _ (Spec.map_id _)).trans (Category.comp_id _)
    rw [← Scheme.Hom.comp_apply, h]
    rfl
  have hs (σ : K ≃ₐ[k] K) : g σ ⁻¹' Set.range i = Set.range i := by
    refine Set.Subset.antisymm (fun p hp => ?_) fun p hp => hi σ p hp
    have h := hi σ⁻¹ _ hp
    have h' := hg σ⁻¹ p
    rw [inv_inv] at h'
    rwa [h'] at h
  have hgh (σ : K ≃ₐ[k] K) : IsHomeomorph (g σ) :=
    isHomeomorph_iff_exists_inverse.2 ⟨(g σ).continuous, g σ⁻¹, fun p => by
      have h' := hg σ⁻¹ p
      rwa [inv_inv] at h', hg σ, (g σ⁻¹).continuous⟩
  have hc (σ : K ≃ₐ[k] K) : g σ ⁻¹' closure (Set.range i) = closure (Set.range i) := by
    rw [(hgh σ).isOpenMap.preimage_closure_eq_closure_preimage (g σ).continuous, hs]
  have hcl : IsClosed (closure (Set.range i) \ Set.range i) := by
    have h := (isLocallyClosed_iff_isOpen_coborder.1 i.isLocallyClosed_range).isClosed_compl
    rwa [coborder, compl_compl] at h
  obtain ⟨T₁, hT₁, h₁⟩ := exists_closed_subset_with_preimage_eq_of_galois_invariant k K X f
    (closure (Set.range i) \ Set.range i) hcl
    fun σ => by rw [Set.preimage_sdiff]; exact congrArg₂ _ (hc σ) (hs σ)
  obtain ⟨T₀, hT₀, h₀⟩ := exists_closed_subset_with_preimage_eq_of_galois_invariant k K X f
    (closure (Set.range i)) isClosed_closure hc
  refine ⟨fun p => ?_⟩
  obtain ⟨q, hq, hqp⟩ := hX (extFst K f p)
  have hp₀ : p ∈ closure (Set.range i) := by
    rw [← h₀]
    have h₂ : q ∈ extFst K f ⁻¹' T₀ := h₀ ▸ subset_closure hq
    change extFst K f p ∈ T₀
    rw [← hqp]
    exact h₂
  by_contra hp
  have hp₁ : p ∈ extFst K f ⁻¹' T₁ := h₁ ▸ ⟨hp₀, hp⟩
  have hq₁ : q ∈ extFst K f ⁻¹' T₁ := by
    change extFst K f q ∈ T₁
    rw [hqp]
    exact hp₁
  rw [h₁] at hq₁
  exact hq₁.2 hq

/-- The graph of `σ`: the morphism `V ⟶ V ×_k Spec K` defined by the identity and by the structure
morphism followed by `Spec σ`. -/
noncomputable def graph {V : Scheme.{u}} (s : V ⟶ Spec (.of K)) (σ : K ≃ₐ[k] K) :
    V ⟶ pullback (s ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
  pullback.lift (𝟙 V) (s ≫ (specAut k K σ).left) (by
    rw [Category.id_comp, Category.assoc]
    exact congrArg (s ≫ ·) (Over.w (specAut k K σ)).symm)

/-- For `V` affine, a function on `V ×_k Spec K` whose restrictions to the graphs of the elements of
the Galois group vanish is zero. -/
theorem eq_zero_of_forall_graph [IsGalois k K] {B : CommRingCat.{u}} (s : Spec B ⟶ Spec (.of K))
    (t : Γ(pullback (s ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))), ⊤))
    (h : ∀ σ : K ≃ₐ[k] K, (graph s σ).appTop t = 0) : t = 0 := by
  obtain ⟨β, rfl⟩ : ∃ β, Spec.map β = s := ⟨Spec.preimage s, Spec.map_preimage s⟩
  let : Algebra K B := β.hom.toAlgebra
  let : Algebra k B := (β.hom.comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K B := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  let ε : pullback (Spec.map β ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≅ Spec (.of (B ⊗[k] K)) :=
    pullback.congrHom (Spec.map_comp _ _).symm rfl ≪≫ pullbackSpecIso k B K
  have hε₁ : ε.inv ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := B) (B := K))) := by
    refine Eq.trans ?_ (pullbackSpecIso_inv_fst k B K)
    refine (Category.assoc _ _ _).trans (congrArg ((pullbackSpecIso k B K).inv ≫ ·) ?_)
    rw [pullback.congrHom_inv]
    exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hε₂ : ε.inv ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := k) (A := B) (B := K)).toRingHom) := by
    refine Eq.trans ?_ (pullbackSpecIso_inv_snd k B K)
    refine (Category.assoc _ _ _).trans (congrArg ((pullbackSpecIso k B K).inv ≫ ·) ?_)
    rw [pullback.congrHom_inv]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hgr (σ : K ≃ₐ[k] K) : Spec.map (CommRingCat.ofHom (graphHom B σ).toRingHom) ≫ ε.inv =
      graph (Spec.map β) σ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hε₁, ← Spec.map_comp, graph, pullback.lift_fst, ← Spec.map_id]
      congr 1
      ext b
      change graphHom B σ (b ⊗ₜ 1) = b
      rw [graphHom_tmul, map_one, map_one, _root_.mul_one]
    · rw [Category.assoc, hε₂, ← Spec.map_comp, graph, pullback.lift_snd]
      refine Eq.trans ?_ (Spec.map_comp _ _)
      congr 1
      ext y
      change graphHom B σ (1 ⊗ₜ y) = algebraMap K B (σ y)
      rw [graphHom_tmul, _root_.one_mul]
  let t' : B ⊗[k] K := (Scheme.ΓSpecIso (.of (B ⊗[k] K))).hom (ε.inv.appTop t)
  have ht' : t' = 0 := eq_zero_of_forall_lift_eq_zero t' fun σ => by
    have h₁ : (graph (Spec.map β) σ).appTop =
        ε.inv.appTop ≫ (Spec.map (CommRingCat.ofHom (graphHom B σ).toRingHom)).appTop := by
      rw [← hgr, Scheme.Hom.comp_appTop]
    have h₂ := h σ
    rw [h₁] at h₂
    have h₃ := congrArg (fun φ => φ (ε.inv.appTop t))
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (graphHom B σ).toRingHom))
    exact h₃.symm.trans ((congrArg (Scheme.ΓSpecIso B).hom h₂).trans (map_zero _))
  have h₁ : ε.inv.appTop t = 0 := by
    have h₂ := congrArg (Scheme.ΓSpecIso (.of (B ⊗[k] K))).inv ht'
    rw [map_zero] at h₂
    refine Eq.trans ?_ h₂
    exact (congrArg (fun φ => φ (ε.inv.appTop t))
      (Scheme.ΓSpecIso (.of (B ⊗[k] K))).hom_inv_id).symm
  have h₂ := congrArg ε.hom.appTop h₁
  rw [map_zero] at h₂
  refine Eq.trans ?_ h₂
  have h₃ : ε.inv.appTop ≫ ε.hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
    rfl
  exact (congrArg (fun φ => φ t) h₃).symm

/-- Two morphisms on `V ×_k Spec K` which coincide on a surjective subscheme containing the graphs
of the elements of the Galois group are equal. -/
theorem eq_of_forall_graph [IsGalois k K] {V Y : Scheme.{u}} (s : V ⟶ Spec (.of K))
    (a b : pullback (s ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ Y)
    (h : ∀ σ : K ≃ₐ[k] K, graph s σ ≫ a = graph s σ ≫ b) (hs : Surjective (equalizer.ι a b)) :
    a = b := by
  let 𝒰 := V.affineCover
  refine (Scheme.Pullback.openCoverOfLeft 𝒰 (s ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (Spec.map (CommRingCat.ofHom (algebraMap k K)))).hom_ext _ _ fun j => ?_
  let q : pullback ((𝒰.f j ≫ s) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶
      pullback (s ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    pullback.map _ _ _ _ (𝒰.f j) (𝟙 _) (𝟙 _) (by simp) (by simp)
  change q ≫ a = q ≫ b
  let i := pullback.snd (equalizer.ι a b) q
  have hi : i ≫ q ≫ a = i ≫ q ≫ b := by
    have h₀ : pullback.fst (equalizer.ι a b) q ≫ equalizer.ι a b = i ≫ q := pullback.condition
    have h₁ (c : _ ⟶ Y) :
        i ≫ q ≫ c = pullback.fst (equalizer.ι a b) q ≫ equalizer.ι a b ≫ c :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c) h₀.symm).trans (Category.assoc _ _ _))
    exact (h₁ a).trans ((congrArg _ (equalizer.condition a b)).trans (h₁ b).symm)
  have hsi : Surjective i := inferInstance
  have hci : IsClosedImmersion i := .of_isPreimmersion i (by
    rw [hsi.surj.range_eq]
    exact isClosed_univ)
  have hq (σ : K ≃ₐ[k] K) : graph (𝒰.f j ≫ s) σ ≫ q = 𝒰.f j ≫ graph s σ := by
    apply pullback.hom_ext
    · simp [graph, q]
    · simp [graph, q]
  have hV (x : V.affineCover.I₀) : IsAffine (V.affineCover.X x) := inferInstance
  have : IsAffine (𝒰.X j) := hV j
  have : IsAffine (pullback ((𝒰.f j ≫ s) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := inferInstance
  have : IsIso i := by
    refine IsClosedImmersion.isIso_of_injective_of_isAffine
      ((injective_iff_map_eq_zero _).2 fun t ht => ?_)
    refine eq_zero_of_forall_graph (𝒰.f j ≫ s) t fun σ => ?_
    let l : 𝒰.X j ⟶ pullback (equalizer.ι a b) q :=
      pullback.lift (equalizer.lift (𝒰.f j ≫ graph s σ) (by
        rw [Category.assoc, Category.assoc, h])) (graph (𝒰.f j ≫ s) σ)
        (by rw [equalizer.lift_ι, hq])
    have hl : l ≫ i = graph (𝒰.f j ≫ s) σ := pullback.lift_snd _ _ _
    have h₁ : (l ≫ i).appTop t = 0 :=
      (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop l i) t).trans
        ((congrArg l.appTop ht).trans (map_zero _))
    exact (congrArg (fun φ : 𝒰.X j ⟶ _ => φ.appTop t) hl).symm.trans h₁
  exact (cancel_epi i).1 hi

end Geometry

section Action

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsGalois k K]

/-- The point of `Γ_k` with values in `T` defined by an element of the Galois group. -/
noncomputable def galoisPointAt (σ : Gal(K/k)) (T : Over (Spec (.of k))) :
    T ⟶ galoisGroupScheme k K := toUnit T ≫ Part09.galoisPoint k K σ

variable {k K}

omit [IsGalois k K] in
theorem comp_galoisPointAt (σ : Gal(K/k)) {T U : Over (Spec (.of k))} (h : U ⟶ T) :
    h ≫ galoisPointAt k K σ T = galoisPointAt k K σ U := by
  rw [galoisPointAt, ← Category.assoc, toUnit_unique (h ≫ toUnit T) (toUnit U), galoisPointAt]

theorem galoisLimitAction_galoisPointAt (σ : Gal(K/k)) {T : Over (Spec (.of k))}
    (x : T ⟶ specOver k K) :
    (galoisLimitAction k K).smul x (galoisPointAt k K σ T) = x ≫ specAut k K σ := by
  have hc := (nonempty_isLimit_subSpecCone k K).some
  refine hc.hom_ext fun L => ?_
  have h₀ : (galoisLimitAction k K).smul x (galoisPointAt k K σ T) ≫ (subSpecCone k K).π.app L =
      (levelAction k K L).smul (x ≫ (subSpecCone k K).π.app L)
        (galoisPointAt k K σ T ≫ limit.π (galoisConst k K) L) :=
    LimitGroup.smul_π (galoisConst k K) (nonempty_isLimit_subSpecCone k K).some (levelAction k K)
      (levelAction_comp k K) x (galoisPointAt k K σ T) L
  have h₁ : galoisPointAt k K σ T ≫ limit.π (galoisConst k K) L =
      constPoint _ ((InfiniteGalois.algEquivToLimit k K σ).val L) T := by
    exact (Category.assoc _ _ _).trans ((congrArg (toUnit T ≫ ·)
      (Part09.galoisPoint_π k K σ L)).trans (comp_constPoint _ _))
  have h₂ : (levelAction k K L).smul (x ≫ (subSpecCone k K).π.app L)
      (constPoint _ ((InfiniteGalois.algEquivToLimit k K σ).val L) T) =
      (x ≫ (subSpecCone k K).π.app L) ≫ (galoisAut k L.unop
        ((InfiniteGalois.algEquivToLimit k K σ).val L : Gal(L.unop/k))⁻¹).asIso.hom :=
    pointActionOfAut_constPoint _ _ _
  refine h₀.trans ((congrArg (fun z => (levelAction k K L).smul
    (x ≫ (subSpecCone k K).π.app L) z) h₁).trans (h₂.trans ?_))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (x ≫ ·) ?_
  ext1
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext y
  have : Normal k L.unop := IsGalois.to_normal
  change algebraMap L.unop K (((AlgEquiv.restrictNormalHom L.unop σ : Gal(L.unop/k))⁻¹⁻¹) y) =
    σ (algebraMap L.unop K y)
  rw [inv_inv]
  exact AlgEquiv.restrictNormal_commutes σ L.unop y

variable {V : Over (Spec (.of K))} (b b' : CompatAction (galoisLimitAction k K) V)

variable (k K) in
/-- The point of `Γ_k` which carries a point of `Spec K` to another one. -/
noncomputable def galoisDiv {T : Over (Spec (.of k))} (z z' : T ⟶ specOver k K) :
    T ⟶ galoisGroupScheme k K :=
  PointAction.IsPseudoTorsor.div (a := galoisLimitAction k K)
    (@isPseudoTorsor_galoisLimitAction k K _ _ _ _) z z'

theorem smul_galoisDiv {T : Over (Spec (.of k))} (z z' : T ⟶ specOver k K) :
    (galoisLimitAction k K).smul z (galoisDiv k K z z') = z' :=
  PointAction.IsPseudoTorsor.smul_div (a := galoisLimitAction k K)
    (@isPseudoTorsor_galoisLimitAction k K _ _ _ _) z z'

theorem galoisDiv_smul {T : Over (Spec (.of k))} (z : T ⟶ specOver k K)
    (c : T ⟶ galoisGroupScheme k K) :
    galoisDiv k K z ((galoisLimitAction k K).smul z c) = c :=
  (PointAction.IsPseudoTorsor.eq_div (a := galoisLimitAction k K)
    (@isPseudoTorsor_galoisLimitAction k K _ _ _ _) rfl).symm

theorem comp_galoisDiv {T U : Over (Spec (.of k))} (h : U ⟶ T) (z z' : T ⟶ specOver k K) :
    h ≫ galoisDiv k K z z' = galoisDiv k K (h ≫ z) (h ≫ z') :=
  PointAction.IsPseudoTorsor.comp_div (a := galoisLimitAction k K)
    (@isPseudoTorsor_galoisLimitAction k K _ _ _ _) h z z'

/-- The point of `V` glued to `v` over the point `x` of `Spec K` by an action of `Γ_k`. -/
noncomputable def glued {T : Over (Spec (.of k))}
    (v : T ⟶ (Over.map (specOver k K).hom).obj V) (x : T ⟶ specOver k K) :
    T ⟶ (Over.map (specOver k K).hom).obj V :=
  b.smul v (galoisDiv k K (v ≫ structureMap (specOver k K).hom V) x)

theorem comp_glued {T U : Over (Spec (.of k))} (h : U ⟶ T)
    (v : T ⟶ (Over.map (specOver k K).hom).obj V) (x : T ⟶ specOver k K) :
    h ≫ glued b v x = glued b (h ≫ v) (h ≫ x) := by
  rw [glued, b.comp_smul, comp_galoisDiv, glued, Category.assoc]

theorem glued_smul {T : Over (Spec (.of k))} (v : T ⟶ (Over.map (specOver k K).hom).obj V)
    (c : T ⟶ galoisGroupScheme k K) :
    glued b v ((galoisLimitAction k K).smul (v ≫ structureMap (specOver k K).hom V) c) =
      b.smul v c := by
  rw [glued, galoisDiv_smul]

theorem glued_specAut (σ : Gal(K/k)) {T : Over (Spec (.of k))}
    (v : T ⟶ (Over.map (specOver k K).hom).obj V) (x : T ⟶ specOver k K) :
    glued b v (x ≫ specAut k K σ) = b.smul (glued b v x) (galoisPointAt k K σ T) := by
  let δ := galoisDiv k K (v ≫ structureMap (specOver k K).hom V) x
  have hx : (galoisLimitAction k K).smul (v ≫ structureMap (specOver k K).hom V) δ = x :=
    smul_galoisDiv _ _
  have h₁ : x ≫ specAut k K σ = (galoisLimitAction k K).smul
      (v ≫ structureMap (specOver k K).hom V) (δ * galoisPointAt k K σ T) := by
    rw [(galoisLimitAction k K).smul_mul, hx, galoisLimitAction_galoisPointAt]
  rw [h₁, glued_smul, b.smul_mul]
  rfl

/-- 3ULFIl_2Wis-20447 (5:40:47) [prop] Let `K/k` be a Galois extension, finite or not, with group
`Γ`. An action of the group scheme `Γ_k` on a `K`-scheme `X'`, compatible with its action on
`Spec K`, is determined by the action on `X'` of the elements of `Γ`. The other assertion, that
`Γ ⟶ Γ_k` is schematically dominant, is `prop_20447`. -/
@[buffalo "3ULFIl_2Wis-20447"]
theorem Part09.prop_20447_scheme
    (h : ∀ σ : Gal(K/k), b.smul (𝟙 _) (galoisPointAt k K σ _) =
      b'.smul (𝟙 _) (galoisPointAt k K σ _)) : b = b' := by
  let ω := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have h' (σ : Gal(K/k)) {T : Over (Spec (.of k))} (v : T ⟶ (Over.map (specOver k K).hom).obj V) :
      b.smul v (galoisPointAt k K σ T) = b'.smul v (galoisPointAt k K σ T) := by
    have e (c : CompatAction (galoisLimitAction k K) V) :
        v ≫ c.smul (𝟙 _) (galoisPointAt k K σ _) = c.smul v (galoisPointAt k K σ T) :=
      (c.comp_smul v _ _).trans
        (congrArg₂ (fun x y => c.smul x y) (Category.comp_id v) (comp_galoisPointAt σ v))
    exact (e b).symm.trans ((congrArg (v ≫ ·) (h σ)).trans (e b'))
  let W : Over (Spec (.of k)) := Over.mk (pullback.fst (V.hom ≫ ω) ω ≫ V.hom ≫ ω)
  let v₀ : W ⟶ (Over.map (specOver k K).hom).obj V := Over.homMk (pullback.fst _ _) rfl
  let x₀ : W ⟶ specOver k K := Over.homMk (pullback.snd _ _) pullback.condition.symm
  let β := (glued b v₀ x₀).left
  let β' := (glued b' v₀ x₀).left
  have hE {T : Scheme.{u}} (t : T ⟶ W.left) (σ : Gal(K/k)) (ht : t ≫ β = t ≫ β') :
      (t ≫ galoisBaseChangeMap k K _ _ σ) ≫ β = (t ≫ galoisBaseChangeMap k K _ _ σ) ≫ β' := by
    let To : Over (Spec (.of k)) := Over.mk (t ≫ W.hom)
    let t₀ : To ⟶ W := Over.homMk t rfl
    let g₀ : W ⟶ W := Over.homMk (galoisBaseChangeMap k K _ _ σ) (by
      change _ ≫ pullback.fst _ _ ≫ _ = pullback.fst _ _ ≫ _
      rw [← Category.assoc, galoisBaseChangeMap_fst])
    have hv : g₀ ≫ v₀ = v₀ := Over.OverMorphism.ext (galoisBaseChangeMap_fst k K _ _ σ)
    have hx : g₀ ≫ x₀ = x₀ ≫ specAut k K σ :=
      Over.OverMorphism.ext (galoisBaseChangeMap_snd k K _ _ σ)
    have h₁ (c : CompatAction (galoisLimitAction k K) V) : (t₀ ≫ g₀) ≫ glued c v₀ x₀ =
        c.smul (t₀ ≫ glued c v₀ x₀) (galoisPointAt k K σ _) := by
      rw [Category.assoc, comp_glued, hv, hx, glued_specAut, c.comp_smul, comp_galoisPointAt]
    have h₂ : t₀ ≫ glued b v₀ x₀ = t₀ ≫ glued b' v₀ x₀ := Over.OverMorphism.ext ht
    have h₃ : (t₀ ≫ g₀) ≫ glued b v₀ x₀ = (t₀ ≫ g₀) ≫ glued b' v₀ x₀ := by
      rw [h₁, h₁, h₂, h']
    exact congrArg Over.Hom.left h₃
  have h1 : graph V.hom (1 : Gal(K/k)) ≫ β = graph V.hom (1 : Gal(K/k)) ≫ β' := by
    let t₁ : (Over.map (specOver k K).hom).obj V ⟶ W :=
      Over.homMk (graph V.hom (1 : Gal(K/k))) (by
        change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
        rw [pullback.lift_fst_assoc]
        exact Category.id_comp (V.hom ≫ ω))
    have hv : t₁ ≫ v₀ = 𝟙 _ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    have hx : t₁ ≫ x₀ = structureMap (specOver k K).hom V := by
      refine Over.OverMorphism.ext ((pullback.lift_snd _ _ _).trans ?_)
      rw [specAut_one]
      exact Category.comp_id _
    have h₁ (c : CompatAction (galoisLimitAction k K) V) : t₁ ≫ glued c v₀ x₀ = 𝟙 _ := by
      rw [comp_glued, hv, hx]
      have h₂ := glued_smul c (𝟙 _) 1
      rwa [(galoisLimitAction k K).smul_one, c.smul_one, Category.id_comp] at h₂
    exact congrArg Over.Hom.left ((h₁ b).trans (h₁ b').symm)
  have hgr (σ : Gal(K/k)) : graph V.hom σ =
      graph V.hom (1 : Gal(K/k)) ≫ galoisBaseChangeMap k K _ _ σ := by
    apply pullback.hom_ext
    · rw [Category.assoc, galoisBaseChangeMap_fst, graph, graph, pullback.lift_fst,
        pullback.lift_fst]
    · rw [Category.assoc, galoisBaseChangeMap_snd, graph, graph, pullback.lift_snd,
        pullback.lift_snd_assoc, specAut_one]
      exact congrArg (· ≫ _) (Category.comp_id _).symm
  have hsurj : Surjective (equalizer.ι β β') := by
    refine surjective_of_isImmersion_of_stable _ ?_ ?_
    · rintro σ _ ⟨z, rfl⟩
      let l := equalizer.lift _ (hE (equalizer.ι β β') σ (equalizer.condition β β'))
      have hl : l ≫ equalizer.ι β β' = equalizer.ι β β' ≫ galoisBaseChangeMap k K _ _ σ :=
        equalizer.lift_ι _ _
      exact ⟨l z, congrArg (fun φ : equalizer β β' ⟶ _ => φ z) hl⟩
    · intro x
      refine ⟨graph V.hom (1 : Gal(K/k)) x, ⟨equalizer.lift _ h1 x, ?_⟩, ?_⟩
      · exact congrArg (fun φ : V.left ⟶ _ => φ x) (equalizer.lift_ι _ h1)
      · exact congrArg (fun φ : V.left ⟶ _ => φ x) (pullback.lift_fst _ _ _)
  have hββ' : β = β' := eq_of_forall_graph V.hom β β'
    (fun σ => by rw [hgr]; exact hE _ σ h1) hsurj
  have key {T : Over (Spec (.of k))} (v : T ⟶ (Over.map (specOver k K).hom).obj V)
      (c : T ⟶ galoisGroupScheme k K) : b.smul v c = b'.smul v c := by
    let x := (galoisLimitAction k K).smul (v ≫ structureMap (specOver k K).hom V) c
    let t : T ⟶ W := Over.homMk (pullback.lift v.left x.left ((Over.w v).trans (Over.w x).symm)) (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
      rw [pullback.lift_fst_assoc]
      exact Over.w v)
    have hv : t ≫ v₀ = v := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    have hx : t ≫ x₀ = x := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
    have h₀ : glued b v₀ x₀ = glued b' v₀ x₀ := Over.OverMorphism.ext hββ'
    have h₁ := congrArg (t ≫ ·) h₀
    simp only [comp_glued, hv, hx] at h₁
    rwa [glued_smul, glued_smul] at h₁
  refine CompatAction.ext ?_
  funext T v c
  exact key v c

end Action

end Buffalo.AG
