/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart03d
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 3: ind-étale algebras and profinite Galois sets

Let `Ω` be a separable closure of `k` and `π = Gal(Ω/k)`. The affine pro-étale `k`-schemes
correspond to the compact totally disconnected spaces with a continuous action of `π`. This file
treats the algebras; the schemes and the group schemes are in `GroupesPart03zw`, which concludes
entry `3ULFIl_2Wis-17948` of `docs/buffalo-groupes/index.tex` (session of 11 July 1973).

## Main definitions

* `GPts k Ω A`: the points of `Spec A` with values in `Ω`, with the topology of pointwise
  convergence and the action of `π`.
* `eqvFun k Ω P`: the `k`-algebra of the locally constant functions `P → Ω` which commute with the
  action of `π`.

## Main results

* `evalPts_bijective`: an ind-étale algebra `A` is the algebra of the equivariant locally constant
  functions on `GPts k Ω A`.
* `pointEval_bijective`: every compact totally disconnected space with a continuous action of `π` is
  the space of points of an ind-étale algebra.
* `exists_algHom_of_equivariant`: equivariant continuous maps come from morphisms of algebras.

## Implementation notes

The points of `P` are separated by the functions `x ↦ ∑ g, 1_{gU}(x) g(ℓ)`, for `ℓ` in a finite
Galois extension: this is the linear independence of the elements of a Galois group.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open TensorProduct Topology Pointwise

universe u

section Points

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (A : Type u) [CommRing A] [Algebra k A]

/-- The points of `Spec A` with values in `Ω`, with the topology of pointwise convergence. -/
def GPts : Type u := A →ₐ[k] Ω

variable {k Ω A}

/-- The value of a function at a point. -/
def GPts.val (φ : GPts k Ω A) (a : A) : Ω := (show A →ₐ[k] Ω from φ) a

theorem GPts.ext {φ ψ : GPts k Ω A} (h : ∀ a, φ.val a = ψ.val a) : φ = ψ := AlgHom.ext h

/-- The topology of pointwise convergence. -/
instance : TopologicalSpace (GPts k Ω A) :=
  .generateFrom {U | ∃ (a : A) (c : Ω), U = {φ | φ.val a = c}}

theorem GPts.isLocallyConstant (a : A) : IsLocallyConstant fun φ : GPts k Ω A ↦ φ.val a := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  exact fun c ↦ .basic _ ⟨a, c, rfl⟩

instance : TotallySeparatedSpace (GPts k Ω A) := by
  constructor
  intro φ _ ψ _ h
  obtain ⟨a, ha⟩ : ∃ a, φ.val a ≠ ψ.val a := by
    by_contra! hc
    exact h (GPts.ext hc)
  have hU := (GPts.isLocallyConstant (k := k) (Ω := Ω) a).isClopen_fiber (φ.val a)
  exact ⟨_, _, hU.isOpen, hU.compl.isOpen, rfl, ha.symm, (Set.union_compl_self _).ge,
    disjoint_compl_right⟩

instance : MulAction Gal(Ω/k) (GPts k Ω A) where
  smul σ φ := σ.toAlgHom.comp φ
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem GPts.smul_val (σ : Gal(Ω/k)) (φ : GPts k Ω A) (a : A) : (σ • φ).val a = σ (φ.val a) := rfl

instance [Algebra.IsIntegral k Ω] : ContinuousSMul Gal(Ω/k) (GPts k Ω A) where
  continuous_smul := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨a, c, rfl⟩
    refine isOpen_iff_mem_nhds.2 fun ⟨σ, φ⟩ h ↦ ?_
    have h1 : IsOpen {τ : Gal(Ω/k) | τ (φ.val a) = c} :=
      (isLocallyConstant_apply k Ω (φ.val a)).isOpen_fiber c
    have h2 : IsOpen {ψ : GPts k Ω A | ψ.val a = φ.val a} :=
      (GPts.isLocallyConstant a).isOpen_fiber _
    refine Filter.mem_of_superset ((h1.prod h2).mem_nhds ⟨h, rfl⟩) ?_
    rintro ⟨τ, ψ⟩ ⟨hτ, hψ⟩
    change τ (ψ.val a) = c
    rw [show ψ.val a = φ.val a from hψ]
    exact hτ

/-- The points of `Spec A` with values in `Ω` are the rational points of `Spec (Ω ⊗ A)`. -/
noncomputable def ptsMap (φ : Pts Ω (Ω ⊗[k] A)) : GPts k Ω A :=
  ((show Ω ⊗[k] A →ₐ[Ω] Ω from φ).restrictScalars k).comp Algebra.TensorProduct.includeRight

theorem ptsMap_val (φ : Pts Ω (Ω ⊗[k] A)) (a : A) : (ptsMap φ).val a = φ.val (1 ⊗ₜ a) := rfl

theorem continuous_ptsMap : Continuous (ptsMap (k := k) (Ω := Ω) (A := A)) :=
  continuous_generateFrom_iff.2 (by
    rintro _ ⟨a, c, rfl⟩
    exact (Pts.isLocallyConstant (1 ⊗ₜ a)).isOpen_fiber c)

theorem ptsMap_surjective : Function.Surjective (ptsMap (k := k) (Ω := Ω) (A := A)) := fun φ ↦ by
  let φ' : A →ₐ[k] Ω := φ
  refine ⟨Algebra.TensorProduct.lift (Algebra.ofId Ω Ω) φ' fun x y ↦ Commute.all _ _,
    GPts.ext fun a ↦ ?_⟩
  change Algebra.TensorProduct.lift (Algebra.ofId Ω Ω) φ' (fun x y ↦ Commute.all _ _)
    (1 ⊗ₜ a) = φ' a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- The points of an ind-étale algebra form a compact space. -/
theorem GPts.compactSpace (h : IsIndEtale k A) : CompactSpace (GPts k Ω A) := by
  have := Pts.compactSpace ((isIndEtale_baseChange_iff Ω).mpr h)
  exact ptsMap_surjective.compactSpace continuous_ptsMap

end Points

section Equivariant

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]

section Def

variable (P : Type u) [TopologicalSpace P] [MulAction Gal(Ω/k) P]

/-- The algebra of the equivariant locally constant functions `P → Ω`. -/
def eqvFun : Subalgebra k (LocallyConstant P Ω) where
  carrier := {f | ∀ (σ : Gal(Ω/k)) p, f (σ • p) = σ (f p)}
  mul_mem' {f g} hf hg σ p := by
    change f (σ • p) * g (σ • p) = σ (f p * g p)
    rw [hf, hg, map_mul]
  add_mem' {f g} hf hg σ p := by
    change f (σ • p) + g (σ • p) = σ (f p + g p)
    rw [hf, hg, map_add]
  algebraMap_mem' c σ _ := (σ.commutes c).symm

variable {k Ω P}

theorem eqvFun_apply_smul (f : eqvFun k Ω P) (σ : Gal(Ω/k)) (p : P) :
    f.val (σ • p) = σ (f.val p) := f.property σ p

/-- The point of `eqvFun k Ω P` defined by a point of `P`. -/
noncomputable def pointEval (p : P) : GPts k Ω (eqvFun k Ω P) :=
  ((LocallyConstant.evalₐ Ω p).restrictScalars k).comp (eqvFun k Ω P).val

theorem pointEval_val (p : P) (f : eqvFun k Ω P) : (pointEval p).val f = f.val p := rfl

theorem pointEval_smul (σ : Gal(Ω/k)) (p : P) :
    (pointEval (σ • p) : GPts k Ω (eqvFun k Ω P)) = σ • pointEval p :=
  GPts.ext fun f ↦ eqvFun_apply_smul f σ p

theorem continuous_pointEval : Continuous (pointEval : P → GPts k Ω (eqvFun k Ω P)) :=
  continuous_generateFrom_iff.2 (by
    rintro _ ⟨f, c, rfl⟩
    exact f.val.isLocallyConstant.isOpen_fiber c)

end Def

variable [IsSepClosure k Ω]

/-- The algebra of equivariant functions on a compact space is ind-étale. -/
theorem isIndEtale_eqvFun (P : Type u) [TopologicalSpace P] [CompactSpace P]
    [MulAction Gal(Ω/k) P] : IsIndEtale k (eqvFun k Ω P) := by
  classical
  have hsep : Algebra.IsSeparable k Ω := IsSepClosure.separable
  rw [isIndEtale_iff_separable]
  intro f
  have hfin : (Set.range f.val).Finite := f.val.range_finite
  let T : Finset (Polynomial k) := hfin.toFinset.image fun c ↦ minpoly k c
  have hi : ∀ c : Ω, IsIntegral k c := fun c ↦ Algebra.IsIntegral.isIntegral c
  have h1 : (∏ p ∈ T, p).Separable := by
    refine Polynomial.separable_prod' (fun p hp q hq hpq ↦ ?_) fun p hp ↦ ?_
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hq
      refine (minpoly.irreducible (hi c)).coprime_iff_not_dvd.mpr fun hd ↦ hpq ?_
      exact Polynomial.eq_of_monic_of_associated (minpoly.monic (hi c)) (minpoly.monic (hi d))
        ((minpoly.irreducible (hi c)).associated_of_dvd (minpoly.irreducible (hi d)) hd)
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
      exact Algebra.IsSeparable.isSeparable k c
  have h2 : Polynomial.aeval f (∏ p ∈ T, p) = 0 := by
    refine Subtype.ext (LocallyConstant.ext fun p ↦ ?_)
    have h3 : (Polynomial.aeval f (∏ p ∈ T, p)).val p =
        Polynomial.aeval (f.val p) (∏ p ∈ T, p) :=
      (Polynomial.aeval_algHom_apply (show eqvFun k Ω P →ₐ[k] Ω from pointEval p) f _).symm
    rw [h3, map_prod]
    refine Finset.prod_eq_zero (i := minpoly k (f.val p)) (Finset.mem_image_of_mem _ ?_)
      (minpoly.aeval _ _)
    rw [Set.Finite.mem_toFinset]
    exact ⟨p, rfl⟩
  exact ⟨(isAlgebraic_iff_isIntegral (K := k)).mp ⟨_, h1.ne_zero, h2⟩,
    h1.of_dvd (minpoly.dvd k f h2)⟩

section Algebra

variable (A : Type u) [CommRing A] [Algebra k A]

/-- An element of `A`, as an equivariant function on the space of points. -/
def evalPts : A →ₐ[k] eqvFun k Ω (GPts k Ω A) where
  toFun a := ⟨⟨fun φ ↦ φ.val a, GPts.isLocallyConstant a⟩, fun _ _ ↦ rfl⟩
  map_one' := Subtype.ext (LocallyConstant.ext fun φ ↦ map_one (show A →ₐ[k] Ω from φ))
  map_zero' := Subtype.ext (LocallyConstant.ext fun φ ↦ map_zero (show A →ₐ[k] Ω from φ))
  map_mul' a b := Subtype.ext (LocallyConstant.ext fun φ ↦ map_mul (show A →ₐ[k] Ω from φ) a b)
  map_add' a b := Subtype.ext (LocallyConstant.ext fun φ ↦ map_add (show A →ₐ[k] Ω from φ) a b)
  commutes' c := Subtype.ext (LocallyConstant.ext fun φ ↦ (show A →ₐ[k] Ω from φ).commutes c)

omit [IsSepClosure k Ω] in
theorem evalPts_apply (a : A) (φ : GPts k Ω A) : (evalPts k Ω A a).val φ = φ.val a := rfl

/-- **An ind-étale algebra is the algebra of the equivariant locally constant functions on its
space of points.** -/
theorem evalPts_bijective (h : IsIndEtale k A) : Function.Bijective (evalPts k Ω A) := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed k
  have hsep : Algebra.IsSeparable k Ω := IsSepClosure.separable
  have : IsGalois k Ω := IsSepClosure.isGalois
  have h' : IsIndEtale Ω (Ω ⊗[k] A) := (isIndEtale_baseChange_iff Ω).mpr h
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have h1 : (1 : Ω) ⊗ₜ[k] a ≠ 0 := fun h0 ↦ hne (by
      have := Algebra.TensorProduct.includeRight_injective (R := k) (A := Ω) (B := A)
        (algebraMap k Ω).injective
      exact this (h0.trans (map_zero _).symm))
    obtain ⟨φ, hφ⟩ := exists_point_ne_zero h' h1
    exact hφ (DFunLike.congr_fun (congrArg Subtype.val ha) (ptsMap φ))
  · intro f
    let F : LocallyConstant (Pts Ω (Ω ⊗[k] A)) Ω := f.val.comap ⟨ptsMap, continuous_ptsMap⟩
    obtain ⟨z, hz⟩ := (gelfand_bijective h').2 F
    have hz' : ∀ φ : Pts Ω (Ω ⊗[k] A), φ.val z = f.val (ptsMap φ) := fun φ ↦
      DFunLike.congr_fun hz φ
    -- `z` is invariant
    have hinv : ∀ σ : Gal(Ω/k),
        Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A) z = z := by
      intro σ
      by_contra hne
      obtain ⟨φ, hφ⟩ := exists_point_ne_zero h' (sub_ne_zero.mpr hne)
      refine hφ ?_
      rw [map_sub, sub_eq_zero]
      obtain ⟨ψ, hψ⟩ := ptsMap_surjective (σ⁻¹ • ptsMap φ)
      have h1 : ∀ w, φ (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A) w) = σ (ψ.val w) := by
        intro w
        induction w using TensorProduct.inductionOn with
        | tmul c a =>
          have h2 : ∀ (χ : Ω ⊗[k] A →ₐ[Ω] Ω) (c : Ω) (a : A), χ (c ⊗ₜ a) = c * χ (1 ⊗ₜ a) := by
            intro χ c a
            rw [← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          have h3 : (ptsMap ψ).val a = σ⁻¹ ((ptsMap φ).val a) := by rw [hψ]; rfl
          rw [Algebra.TensorProduct.map_tmul, h2]
          have h4 : ψ.val (c ⊗ₜ a) = c * (ptsMap ψ).val a := h2 _ c a
          rw [h4, h3, map_mul, ← AlgEquiv.mul_apply, mul_inv_cancel]
          rfl
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy, ← map_add]
          exact congrArg σ (map_add (show Ω ⊗[k] A →ₐ[Ω] Ω from ψ) x y).symm
      rw [h1, hz', hψ, eqvFun_apply_smul, ← AlgEquiv.mul_apply, mul_inv_cancel]
      exact (hz' φ).symm
    -- hence it belongs to `A`
    obtain ⟨a, rfl⟩ : ∃ a : A, 1 ⊗ₜ a = z := by
      let b := Module.Free.chooseBasis k A
      let B := b.baseChange Ω
      have hB : ∀ (σ : Gal(Ω/k)) w i, B.repr (Algebra.TensorProduct.map σ.toAlgHom
          (AlgHom.id k A) w) i = σ (B.repr w i) := by
        intro σ w i
        induction w using TensorProduct.inductionOn with
        | tmul c a =>
          rw [Algebra.TensorProduct.map_tmul, Module.Basis.baseChange_repr_tmul,
            Module.Basis.baseChange_repr_tmul, map_smul]
          rfl
        | add x y hx hy =>
          rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy, map_add]
      have hc : ∀ i, ∃ c : k, algebraMap k Ω c = B.repr z i := by
        intro i
        refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) _).2 fun σ ↦ ?_
        rw [← hB, hinv]
      choose c hc using hc
      refine ⟨∑ i ∈ (B.repr z).support, c i • b i, ?_⟩
      rw [TensorProduct.tmul_sum]
      conv_rhs => rw [← B.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hc, TensorProduct.tmul_smul, Module.Basis.baseChange_apply, algebraMap_smul]
    refine ⟨a, Subtype.ext (LocallyConstant.ext fun φ ↦ ?_)⟩
    obtain ⟨φ, rfl⟩ := ptsMap_surjective φ
    exact hz' φ

end Algebra

section Space

variable {k Ω}
variable {P : Type u} [TopologicalSpace P] [CompactSpace P] [MulAction Gal(Ω/k) P]
  [ContinuousSMul Gal(Ω/k) P]

omit [IsSepClosure k Ω] in
/-- An open and closed subset of `P` is stable under the elements of `π` which are trivial on some
finite Galois extension. -/
theorem exists_stable_clopen [IsGalois k Ω] {U : Set P} (hU : IsClopen U) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ Normal k L ∧
      ∀ σ ∈ L.fixingSubgroup, ∀ x, σ • x ∈ U ↔ x ∈ U := by
  have h1 : ∀ᶠ σ : Gal(Ω/k) in 𝓝 1, ∀ x ∈ U, σ • x ∈ U := by
    refine hU.isClosed.isCompact.eventually_forall_of_forall_eventually fun x hx ↦ ?_
    have : Filter.Tendsto (fun z : Gal(Ω/k) × P ↦ z.1 • z.2) (𝓝 (1, x)) (𝓝 x) := by
      simpa using (continuous_smul (M := Gal(Ω/k)) (X := P)).tendsto (1, x)
    exact this (hU.isOpen.mem_nhds hx)
  obtain ⟨L, hL, hL', h2⟩ := (krullTopology_mem_nhds_one_iff_of_normal k Ω _).1 h1
  refine ⟨L, hL, hL', fun σ hσ x ↦ ⟨fun h ↦ ?_, h2 hσ x⟩⟩
  have := h2 (inv_mem hσ) _ h
  rwa [inv_smul_smul] at this

/-- The equivariant locally constant functions separate the points. -/
theorem exists_eqvFun_ne [T2Space P] [TotallyDisconnectedSpace P] {p q : P} (h : p ≠ q) :
    ∃ f : eqvFun k Ω P, f.val p ≠ f.val q := by
  classical
  have : IsGalois k Ω := IsSepClosure.isGalois
  obtain ⟨U, hU, hp, hq⟩ := exists_isClopen_of_totally_separated h
  obtain ⟨L, _, _, hL⟩ := exists_stable_clopen (k := k) (Ω := Ω) hU
  let r : Gal(Ω/k) →* Gal(L/k) := AlgEquiv.restrictNormalHom L
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective Ω
  have hrL : ∀ (σ : Gal(Ω/k)) (ℓ : L), (r σ ℓ : Ω) = σ ℓ := fun σ ℓ ↦
    AlgEquiv.restrictNormal_commutes σ L ℓ
  choose s hs using hr
  -- membership in `gU` depends only on the restriction of `g`
  have hmem : ∀ (σ τ : Gal(Ω/k)) (x : P), r σ = r τ → (σ⁻¹ • x ∈ U ↔ τ⁻¹ • x ∈ U) := by
    intro σ τ x hστ
    have h1 : σ⁻¹ * τ ∈ L.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro ℓ hℓ
      have h2 : r (σ⁻¹ * τ) = 1 := by rw [map_mul, map_inv, hστ, inv_mul_cancel]
      rw [← hrL _ ⟨ℓ, hℓ⟩, h2]
      rfl
    rw [← hL _ h1 (τ⁻¹ • x), smul_smul, mul_assoc, mul_inv_cancel, mul_one]
  let c (g : Gal(L/k)) (x : P) : Ω := if (s g)⁻¹ • x ∈ U then 1 else 0
  have hc : ∀ g, IsLocallyConstant (c g) := fun g ↦
    isLocallyConstant_ite (hU.preimage (continuous_const_smul (s g)⁻¹)) (1 : Ω) 0
  let F (ℓ : L) : LocallyConstant P Ω := ∑ g, (⟨c g, hc g⟩ : LocallyConstant P Ω) *
    LocallyConstant.const P (g ℓ : Ω)
  have hF : ∀ ℓ x, F ℓ x = ∑ g, c g x * (g ℓ : Ω) := fun ℓ x ↦ by
    change LocallyConstant.evalₐ Ω x (F ℓ) = _
    rw [map_sum]
    rfl
  have hF' : ∀ ℓ, F ℓ ∈ eqvFun k Ω P := fun ℓ σ x ↦ by
    rw [hF, hF, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (r σ)⁻¹) _ _ fun g ↦ ?_
    rw [map_mul]
    congr 1
    · have h1 : (s g)⁻¹ • σ • x ∈ U ↔ (s ((r σ)⁻¹ * g))⁻¹ • x ∈ U := by
        rw [smul_smul, show (s g)⁻¹ * σ = (σ⁻¹ * s g)⁻¹ by rw [mul_inv_rev, inv_inv]]
        exact hmem _ _ x (by rw [map_mul, map_inv, hs, hs])
      change (if (s g)⁻¹ • σ • x ∈ U then (1 : Ω) else 0) =
        σ (if (s ((r σ)⁻¹ * g))⁻¹ • x ∈ U then 1 else 0)
      by_cases h2 : (s g)⁻¹ • σ • x ∈ U
      · rw [ite_eq_left h2, ite_eq_left (h1.1 h2), map_one]
      · rw [ite_eq_right h2, ite_eq_right fun h ↦ h2 (h1.2 h), map_zero]
    · rw [← hrL, Equiv.coe_mulLeft, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply (r σ),
        mul_inv_cancel]
      rfl
  -- linear independence of the characters
  let χ (g : Gal(L/k)) : L →* Ω := (L.val : L →* Ω).comp (g : L →* L)
  have hχ : Function.Injective χ := fun g g' hg ↦ AlgEquiv.ext fun ℓ ↦
    Subtype.ext (DFunLike.congr_fun hg ℓ)
  have hli := (linearIndependent_monoidHom L Ω).comp χ hχ
  by_contra! hcon
  have h1 : ∑ g, (c g p - c g q) • (χ g : L → Ω) = 0 := by
    funext ℓ
    have h2 := hcon ⟨F ℓ, hF' ℓ⟩
    change F ℓ p = F ℓ q at h2
    rw [hF, hF, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
    rw [Finset.sum_apply, Pi.zero_apply, ← h2]
    exact Finset.sum_congr rfl fun g _ ↦ sub_mul _ _ _
  have h2 := Fintype.linearIndependent_iff.1 hli _ h1 1
  have h3 : ∀ x : P, (s 1)⁻¹ • x ∈ U ↔ x ∈ U := fun x ↦ by
    rw [hmem (s 1) 1 x (by rw [hs, map_one]), inv_one, one_smul]
  have h4 : c 1 p - c 1 q = 1 := by
    change (if _ then (1 : Ω) else 0) - (if _ then (1 : Ω) else 0) = 1
    rw [ite_eq_left ((h3 p).2 hp), ite_eq_right fun h ↦ hq ((h3 q).1 h), sub_zero]
  exact one_ne_zero (h4.symm.trans h2)

/-- **A compact totally disconnected space with a continuous action of `π` is the space of points of
the algebra of its equivariant locally constant functions.** -/
theorem pointEval_bijective [T2Space P] [TotallyDisconnectedSpace P] :
    Function.Bijective (pointEval : P → GPts k Ω (eqvFun k Ω P)) := by
  classical
  have : IsGalois k Ω := IsSepClosure.isGalois
  have h0 := isIndEtale_eqvFun k Ω P
  have := GPts.compactSpace (Ω := Ω) h0
  constructor
  · intro p q hpq
    by_contra hne
    obtain ⟨f, hf⟩ := exists_eqvFun_ne (k := k) (Ω := Ω) hne
    exact hf (congrArg (fun φ : GPts k Ω (eqvFun k Ω P) ↦ φ.val f) hpq)
  · intro φ
    by_contra hφ
    -- the complement of the image is a neighbourhood of `φ`
    have h1 : IsClosed (Set.range (pointEval : P → GPts k Ω (eqvFun k Ω P))) :=
      (isCompact_range continuous_pointEval).isClosed
    obtain ⟨V, hV, hφV, hVQ⟩ := exists_isClopen_mem_of_isOpen h1.isOpen_compl hφ
    -- its saturation is open and closed
    obtain ⟨L, _, _, hL⟩ := exists_stable_clopen (k := k) (Ω := Ω) hV
    let W : Set (GPts k Ω (eqvFun k Ω P)) := ⋃ σ : Gal(Ω/k), {x | σ • x ∈ V}
    let r : Gal(Ω/k) →* Gal(L/k) := AlgEquiv.restrictNormalHom L
    have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective Ω
    choose s hs using hr
    have hW' : W = ⋃ g : Gal(L/k), {x | s g • x ∈ V} := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun σ x hx ↦ Set.mem_iUnion.2 ⟨r σ, ?_⟩)
        (Set.iUnion_subset fun g ↦ Set.subset_iUnion_of_subset (s g) le_rfl)
      have h2 : s (r σ) * σ⁻¹ ∈ L.fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro ℓ hℓ
        have h3 : r (s (r σ) * σ⁻¹) = 1 := by rw [map_mul, map_inv, hs, mul_inv_cancel]
        have h4 := AlgEquiv.restrictNormal_commutes (s (r σ) * σ⁻¹) L ⟨ℓ, hℓ⟩
        exact h4.symm.trans (congrArg (fun g : Gal(L/k) ↦ ((g ⟨ℓ, hℓ⟩ : L) : Ω)) h3)
      have h3 := (hL _ h2 (σ • x)).2 hx
      rwa [smul_smul, inv_mul_cancel_right] at h3
    have hW : IsClopen W := by
      rw [hW']
      exact isClopen_iUnion_of_finite fun g ↦ hV.preimage (continuous_const_smul (s g))
    have hWs : ∀ (σ : Gal(Ω/k)) x, σ • x ∈ W ↔ x ∈ W := by
      have h2 : ∀ (σ : Gal(Ω/k)) x, x ∈ W → σ • x ∈ W := fun σ x hx ↦ by
        obtain ⟨τ, hτ⟩ := Set.mem_iUnion.1 hx
        refine Set.mem_iUnion.2 ⟨τ * σ⁻¹, ?_⟩
        change (τ * σ⁻¹) • σ • x ∈ V
        rwa [smul_smul, inv_mul_cancel_right]
      refine fun σ x ↦ ⟨fun h ↦ ?_, h2 σ x⟩
      have := h2 σ⁻¹ _ h
      rwa [inv_smul_smul] at this
    -- its characteristic function comes from the algebra
    let e : eqvFun k Ω (GPts k Ω (eqvFun k Ω P)) :=
      ⟨⟨_, isLocallyConstant_ite hW (1 : Ω) 0⟩, fun σ x ↦ by
        change (if σ • x ∈ W then (1 : Ω) else 0) = σ (if x ∈ W then 1 else 0)
        by_cases hx : x ∈ W
        · rw [ite_eq_left hx, ite_eq_left ((hWs σ x).2 hx), map_one]
        · rw [ite_eq_right hx, ite_eq_right fun h ↦ hx ((hWs σ x).1 h), map_zero]⟩
    obtain ⟨f, hf⟩ := (evalPts_bijective k Ω _ h0).2 e
    have hf' : ∀ x : GPts k Ω (eqvFun k Ω P), x.val f = if x ∈ W then 1 else 0 := fun x ↦
      DFunLike.congr_fun (congrArg Subtype.val hf) x
    have h2 : f = 0 := by
      refine Subtype.ext (LocallyConstant.ext fun p ↦ ?_)
      rw [← pointEval_val, hf', ite_eq_right]
      · rfl
      · intro hp
        obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 hp
        exact hVQ hσ ⟨σ • p, pointEval_smul σ p⟩
    have h3 := hf' φ
    rw [h2, ite_eq_left (Set.mem_iUnion.2 ⟨1, by rwa [Set.mem_ofPred_eq, one_smul]⟩)] at h3
    exact zero_ne_one ((map_zero (show eqvFun k Ω P →ₐ[k] Ω from φ)).symm.trans h3)

variable (P) in
/-- The homeomorphism of `pointEval_bijective`. -/
noncomputable def pointEvalHomeo [T2Space P] [TotallyDisconnectedSpace P] :
    P ≃ₜ GPts k Ω (eqvFun k Ω P) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ pointEval_bijective)
    continuous_pointEval

end Space

/-- Equivariant continuous maps between spaces of points come from morphisms of algebras. -/
theorem exists_algHom_of_equivariant {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (hA : IsIndEtale k A) (m : GPts k Ω A → GPts k Ω B) (hm : Continuous m)
    (hm' : ∀ (σ : Gal(Ω/k)) φ, m (σ • φ) = σ • m φ) :
    ∃ f : B →ₐ[k] A, ∀ φ b, (m φ).val b = φ.val (f b) := by
  let e : A ≃ₐ[k] eqvFun k Ω (GPts k Ω A) := AlgEquiv.ofBijective _ (evalPts_bijective k Ω A hA)
  let c : eqvFun k Ω (GPts k Ω B) →ₐ[k] eqvFun k Ω (GPts k Ω A) :=
    (((LocallyConstant.comapₐ Ω ⟨m, hm⟩).restrictScalars k).comp (eqvFun k Ω _).val).codRestrict _
      fun f σ φ ↦ by
        change f.val (m (σ • φ)) = σ (f.val (m φ))
        rw [hm', eqvFun_apply_smul]
  refine ⟨e.symm.toAlgHom.comp (c.comp (evalPts k Ω B)), fun φ b ↦ ?_⟩
  have h1 : e (e.symm (c (evalPts k Ω B b))) = c (evalPts k Ω B b) := e.apply_symm_apply _
  exact (DFunLike.congr_fun (congrArg Subtype.val h1) φ).symm

end Equivariant

end Buffalo.Groupes.Part03
