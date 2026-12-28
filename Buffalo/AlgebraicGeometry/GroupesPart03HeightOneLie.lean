/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart03Enveloping
public import Buffalo.AlgebraicGeometry.GroupesPart03HeightOne
public import Buffalo.AlgebraicGeometry.GroupesPart03Simple
public import Mathlib.AlgebraicGeometry.Group.Affine
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 03: groups of height one and restricted Lie algebras

Let `k` be a field of characteristic `p`. The finite group schemes of height one over `k` are
equivalent to the restricted Lie algebras of finite dimension over `k`, by `G ↦ Lie(G)`.

## Main definitions

* `RestrictedLieCat`: the category of the restricted Lie algebras of finite dimension.
* `HeightOneAlg`: the opposite of the category of the commutative Hopf algebras of finite dimension
  and of height one.
* `HeightOneGrp`: the category of the finite group schemes of height one.
* `lieFunctor`: the functor `Spec A ↦ Lie(Spec A)`.

## Main results

* `envEquiv`: for `G` of height one, the distribution algebra of `G` is the restricted enveloping
  algebra of `Lie(G)`.
* `heightOne_dualEnv`, `lieEquiv`: the dual of `u(L)` is the algebra of a group of height one, whose
  Lie algebra is `L`.
* `heightOneEquiv`: the equivalence of categories.

## Implementation notes

The theorem of Poincaré, Birkhoff and Witt for `u(L)` is not used, but only the inequality
`dim u(L) ≤ p ^ dim L`: the group `G` dual to `u(L)` has order `p ^ dim Lie(G)`, and `Lie(G)`
contains `L`, whence `Lie(G) = L`.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open TensorProduct Coalgebra WithConv TauCeti Part02 CategoryTheory Opposite

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

section LieMap

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [Bialgebra k A] [CommRing B]
  [Bialgebra k B]

/-- The morphism of distribution algebras defined by a morphism of groups. -/
noncomputable def distMap (f : B →ₐc[k] A) :
    WithConv (A →ₗ[k] k) →ₐ[k] WithConv (B →ₗ[k] k) :=
  f.toCoalgHom.convPrecomp

theorem distMap_apply (f : B →ₐc[k] A) (u : WithConv (A →ₗ[k] k)) (b : B) :
    (distMap f u).ofConv b = u.ofConv (f b) := rfl

theorem distMap_mem (f : B →ₐc[k] A) {u : WithConv (A →ₗ[k] k)} (hu : u ∈ lieDist (k := k) A k) :
    distMap f u ∈ lieDist (k := k) B k := fun a b ↦ by
  rw [distMap_apply, distMap_apply, distMap_apply, map_mul, hu (f a) (f b),
    CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]

/-- The morphism of Lie algebras defined by a morphism of groups. -/
noncomputable def lieMap (f : B →ₐc[k] A) : lieDist (k := k) A k →ₗ⁅k⁆ lieDist (k := k) B k where
  toFun u := ⟨distMap f u.val, distMap_mem f u.property⟩
  map_add' u v := Subtype.ext (map_add (distMap f) u.val v.val)
  map_smul' c u := Subtype.ext (map_smul (distMap f) c u.val)
  map_lie' {u v} := Subtype.ext ((distMap f).toLieHom.map_lie u.val v.val)

theorem lieMap_coe (f : B →ₐc[k] A) (u : lieDist (k := k) A k) :
    (lieMap f u).val = distMap f u.val := rfl

end LieMap

section Dist

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [Module.Finite k A]
  [CommRing B] [HopfAlgebra k B] [Module.Finite k B]

omit hp [CharP k p] in
/-- An element of the Lie algebra is a primitive element of the distribution algebra. -/
theorem comul_lieDist {u : ConvolutionDual k A} (hu : u ∈ lieDist (k := k) A k) :
    comul (R := k) u = u ⊗ₜ 1 + 1 ⊗ₜ u := by
  apply (ConvolutionDual.dualDistribEquiv k A).injective
  refine TensorProduct.ext' fun a b ↦ ?_
  rw [ConvolutionDual.dualDistribEquiv_comul_apply, map_add, LinearMap.add_apply,
    ConvolutionDual.dualDistribEquiv_tmul_apply, ConvolutionDual.dualDistribEquiv_tmul_apply,
    hu a b]
  change (counit a : k) * u.ofConv b + (counit b : k) * u.ofConv a =
    u.ofConv a * (counit b : k) + (counit a : k) * u.ofConv b
  ring

variable (k p A) in
/-- The morphism from the restricted enveloping algebra of `Lie(G)` to the distribution algebra. -/
noncomputable def envHom :
    (lieDistRestricted (k := k) A p k).Env →ₐc[k] ConvolutionDual k A :=
  (lieDistRestricted (k := k) A p k).liftBialg (lieDist (k := k) A k).incl (fun _ ↦ rfl)
    (fun u ↦ IsPointDerivation.apply_one u.property) fun u ↦ comul_lieDist u.property

theorem envHom_ofLie (u : lieDist (k := k) A k) :
    envHom k p A (RestrictedLie.ofLie _ u) = u.val :=
  RestrictedLie.liftBialg_ofLie _ _ _ _ _ u

variable (k A) in
omit hp [CharP k p] in
theorem finite_lieDist : Module.Finite k (lieDist (k := k) A k) :=
  have : Module.Finite k (WithConv (A →ₗ[k] k)) := ConvolutionDual.instFinite k A
  Module.Finite.of_injective (lieDist (k := k) A k).toSubmodule.subtype Subtype.val_injective

theorem envHom_bijective (h : IsHeightOne k p A) : Function.Bijective (envHom k p A) := by
  have hs : Function.Surjective (envHom k p A) := by
    have h1 : (envHom k p A :
        (lieDistRestricted (k := k) A p k).Env →ₐ[k] ConvolutionDual k A).range = ⊤ := by
      rw [eq_top_iff]
      refine le_trans (HeightOne.adjoin_lieDist_eq_top k h).ge (Algebra.adjoin_le fun u hu ↦ ?_)
      exact ⟨RestrictedLie.ofLie _ ⟨u, hu⟩, envHom_ofLie _⟩
    exact AlgHom.range_eq_top _ |>.1 h1
  let f : (lieDistRestricted (k := k) A p k).Env →ₗ[k] ConvolutionDual k A :=
    (envHom k p A : (lieDistRestricted (k := k) A p k).Env →ₐ[k] ConvolutionDual k A).toLinearMap
  have h1 : Module.finrank k (ConvolutionDual k A) = Module.finrank k A := by
    rw [(WithConv.linearEquiv k (Module.Dual k A)).finrank_eq, Subspace.dual_finrank_eq]
  have h2 : Module.finrank k (lieDistRestricted (k := k) A p k).Env =
      Module.finrank k (ConvolutionDual k A) := by
    refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_surjective (f := f) hs)
    rw [h1, HeightOne.finrank_eq k h]
    exact RestrictedLie.finrank_env_le _
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) h2).2 hs, hs⟩

/-- The distribution algebra of a finite group of height one is the restricted enveloping algebra
of its Lie algebra. -/
noncomputable def envEquiv (h : IsHeightOne k p A) :
    (lieDistRestricted (k := k) A p k).Env ≃ₐc[k] ConvolutionDual k A :=
  .ofBijective (envHom k p A) (envHom_bijective h)

theorem envEquiv_ofLie (h : IsHeightOne k p A) (u : lieDist (k := k) A k) :
    envEquiv h (RestrictedLie.ofLie _ u) = u.val := envHom_ofLie u

omit [Module.Finite k B] in
/-- A morphism from a group of height one is determined by the morphism of Lie algebras. -/
theorem lieMap_injective (h : IsHeightOne k p A) {f g : B →ₐc[k] A}
    (hfg : ∀ u, lieMap f u = lieMap g u) : f = g := by
  have h1 : distMap f = distMap g := by
    refine AlgHom.ext_of_adjoin_eq_top (HeightOne.adjoin_lieDist_eq_top k h) fun u hu ↦ ?_
    exact congrArg Subtype.val (hfg ⟨u, hu⟩)
  refine BialgHom.ext fun b ↦ ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  rw [map_sub, sub_eq_zero]
  exact LinearMap.congr_fun (congrArg WithConv.ofConv (AlgHom.congr_fun h1 (toConv φ))) b

/-- The morphism of restricted enveloping algebras defined by a morphism of restricted Lie
algebras. -/
noncomputable def RestrictedLie.envMap {L M : Type u} [LieRing L] [LieAlgebra k L] [LieRing M]
    [LieAlgebra k M] (r : RestrictedLie k p L) (s : RestrictedLie k p M) (φ : L →ₗ⁅k⁆ M)
    (hφ : ∀ x, φ (r.pmap x) = s.pmap (φ x)) : r.Env →ₐc[k] s.Env :=
  r.liftBialg (s.ofLie.comp φ) (fun x ↦ by
      rw [LieHom.comp_apply, hφ, ofLie_pmap, LieHom.comp_apply])
    (fun x ↦ s.counit_ofLie (φ x)) fun x ↦ s.comul_ofLie (φ x)

theorem RestrictedLie.envMap_ofLie {L M : Type u} [LieRing L] [LieAlgebra k L] [LieRing M]
    [LieAlgebra k M] (r : RestrictedLie k p L) (s : RestrictedLie k p M) (φ : L →ₗ⁅k⁆ M)
    (hφ : ∀ x, φ (r.pmap x) = s.pmap (φ x)) (x : L) :
    r.envMap s φ hφ (r.ofLie x) = s.ofLie (φ x) :=
  r.liftBialg_ofLie _ _ _ _ x

/-- For `G` of height one, every morphism of restricted Lie algebras `Lie(G) → Lie(H)` comes from
a morphism `G → H`. -/
theorem lieMap_surjective (h : IsHeightOne k p A)
    (φ : lieDist (k := k) A k →ₗ⁅k⁆ lieDist (k := k) B k)
    (hφ : ∀ u, φ ((lieDistRestricted (k := k) A p k).pmap u) =
      (lieDistRestricted (k := k) B p k).pmap (φ u)) :
    ∃ f : B →ₐc[k] A, lieMap f = φ := by
  let ψ : ConvolutionDual k A →ₐc[k] ConvolutionDual k B :=
    ((envHom k p B).comp (RestrictedLie.envMap _ _ φ hφ)).comp
      ((envEquiv h).symm : ConvolutionDual k A →ₐc[k] _)
  have hψ (u : lieDist (k := k) A k) : ψ u.val = (φ u).val := by
    have h1 : (envEquiv h).symm u.val = RestrictedLie.ofLie _ u := by
      rw [← envEquiv_ofLie h u]
      exact (envEquiv h).symm_apply_apply _
    change envHom k p B (RestrictedLie.envMap _ _ φ hφ ((envEquiv h).symm u.val)) = _
    rw [h1, RestrictedLie.envMap_ofLie, envHom_ofLie]
  let f : B →ₐc[k] A := (((ConvolutionDual.evalBialgEquiv k A).symm :
    ConvolutionDual k (ConvolutionDual k A) →ₐc[k] A).comp (ConvolutionDual.map k ψ)).comp
      (ConvolutionDual.evalBialgEquiv k B : B →ₐc[k] _)
  refine ⟨f, LieHom.ext fun u ↦ Subtype.ext (WithConv.ofConv_injective (LinearMap.ext fun b ↦ ?_))⟩
  rw [lieMap_coe, distMap_apply]
  change u.val.ofConv ((ConvolutionDual.evalBialgEquiv k A).symm
    (ConvolutionDual.map k ψ (ConvolutionDual.evalBialgEquiv k B b))) = _
  rw [ConvolutionDual.evalBialgEquiv_symm_apply_apply, ConvolutionDual.map_apply_apply,
    ConvolutionDual.evalBialgEquiv_apply_apply, hψ]

end Dist

section Dual

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {L : Type u} [LieRing L] [LieAlgebra k L] [Module.Finite k L] (r : RestrictedLie k p L)

/-- The algebra of the group of height one with Lie algebra `L`: the dual of `u(L)`. -/
abbrev DualEnv : Type u := ConvolutionDual k r.Env

/-- The evaluation at an element of `u(L)`. -/
noncomputable def evalEnv : r.Env ≃ₐc[k] WithConv (DualEnv r →ₗ[k] k) :=
  ConvolutionDual.evalBialgEquiv k r.Env

theorem evalEnv_apply (a : r.Env) (c : DualEnv r) : (evalEnv r a).ofConv c = c.ofConv a :=
  ConvolutionDual.evalBialgEquiv_apply_apply k r.Env a c

theorem evalEnv_mem (x : L) : evalEnv r (r.ofLie x) ∈ lieDist (k := k) (DualEnv r) k := by
  intro c d
  rw [evalEnv_apply, evalEnv_apply, evalEnv_apply, LinearMap.convMul_apply, r.comul_ofLie,
    map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
    LinearMap.mul'_apply, ConvolutionDual.counit_apply, ConvolutionDual.counit_apply]
  change _ = c.ofConv 1 * _ + d.ofConv 1 * _
  ring

omit [CharP k p] in
/-- The elements `1` and `a x`, for `a` in `u(L)` and `x` in `L`, span `u(L)`. -/
theorem env_induction {M : Submodule k r.Env} (h1 : 1 ∈ M) (h : ∀ a x, a * r.ofLie x ∈ M)
    (a : r.Env) : a ∈ M := by
  have h2 : a ∈ (⊤ : Submodule k r.Env) := trivial
  rw [← r.span_monomials_finBasis] at h2
  refine Submodule.span_le.2 ?_ h2
  rintro _ ⟨c, rfl⟩
  change r.word _ _ ∈ M
  generalize RestrictedLie.orderedWord _ _ = w
  rcases List.eq_nil_or_concat' w with rfl | ⟨w, i, rfl⟩
  · exact h1
  · rw [RestrictedLie.word, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    exact h _ _

/-- The group defined by the dual of `u(L)` is of height one. -/
theorem heightOne_dualEnv : IsHeightOne k p (DualEnv r) := fun c ↦ by
  let M : Submodule k r.Env := LinearMap.ker
    ((c ^ p).ofConv - (algebraMap k (DualEnv r) (counit c ^ p)).ofConv)
  suffices h : ∀ a, a ∈ M from
    WithConv.ofConv_injective (LinearMap.ext fun a ↦ sub_eq_zero.1 (h a))
  refine env_induction r ?_ fun a x ↦ ?_
  · change (c ^ p).ofConv 1 - (algebraMap k (DualEnv r) (counit c ^ p)).ofConv 1 = 0
    have h1 (d : DualEnv r) : d.ofConv 1 = Bialgebra.counitAlgHom k (DualEnv r) d :=
      (ConvolutionDual.counit_apply k _ d).symm
    rw [h1, h1, map_pow, AlgHom.commutes, sub_eq_zero]
    rfl
  · change (c ^ p).ofConv _ - (algebraMap k (DualEnv r) (counit c ^ p)).ofConv _ = 0
    have h1 : (c ^ p).ofConv (a * r.ofLie x) = 0 := by
      have h2 := rightOp_pow (evalEnv_mem r x) c (p - 1)
      have h3 : ((p : ℕ) : DualEnv r) = 0 := by
        rw [← map_natCast (algebraMap k (DualEnv r)), CharP.cast_eq_zero, map_zero]
      rw [Nat.sub_add_cancel hp.out.one_le, h3, zero_mul, zero_mul] at h2
      rw [← evalEnv_apply, map_mul, conv_eq_rightOp, h2, map_zero]
    have h2 : (algebraMap k (DualEnv r) (counit c ^ p)).ofConv (a * r.ofLie x) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, WithConv.ofConv_smul, LinearMap.smul_apply,
        LinearMap.convOne_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Bialgebra.counit_mul, r.counit_ofLie, mul_zero, smul_zero]
    rw [h1, h2, sub_zero]

/-- The morphism from `L` to the Lie algebra of the group defined by the dual of `u(L)`. -/
noncomputable def lieDualHom : L →ₗ⁅k⁆ lieDist (k := k) (DualEnv r) k where
  toFun x := ⟨evalEnv r (r.ofLie x), evalEnv_mem r x⟩
  map_add' x y := Subtype.ext (by
    change evalEnv r (r.ofLie (x + y)) = evalEnv r (r.ofLie x) + evalEnv r (r.ofLie y)
    rw [map_add, map_add])
  map_smul' c x := Subtype.ext (by
    change evalEnv r (r.ofLie (c • x)) = c • evalEnv r (r.ofLie x)
    rw [map_smul, map_smul])
  map_lie' {x y} := Subtype.ext (by
    change evalEnv r (r.ofLie ⁅x, y⁆) = ⁅evalEnv r (r.ofLie x), evalEnv r (r.ofLie y)⁆
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul,
      LieRing.of_associative_ring_bracket])

theorem lieDualHom_pmap (x : L) : lieDualHom r (r.pmap x) =
    (lieDistRestricted (k := k) (DualEnv r) p k).pmap (lieDualHom r x) :=
  Subtype.ext (by
    change evalEnv r (r.ofLie (r.pmap x)) = evalEnv r (r.ofLie x) ^ p
    rw [r.ofLie_pmap, map_pow])

theorem lieDualHom_bijective : Function.Bijective (lieDualHom r) := by
  have hi : Function.Injective (lieDualHom r) := fun x y hxy ↦
    r.ofLie_injective ((evalEnv r).injective (congrArg Subtype.val hxy))
  have := finite_lieDist k (DualEnv r)
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := (lieDualHom r).toLinearMap) hi
  have h2 : Module.finrank k (DualEnv r) = Module.finrank k r.Env := by
    rw [(WithConv.linearEquiv k (Module.Dual k r.Env)).finrank_eq, Subspace.dual_finrank_eq]
  have h3 := r.finrank_env_le
  rw [← h2, HeightOne.finrank_eq k (heightOne_dualEnv r),
    Nat.pow_le_pow_iff_right hp.out.one_lt] at h3
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (lieDualHom r).toLinearMap) (le_antisymm h1 h3)).1 hi⟩

/-- The Lie algebra of the group of height one defined by the dual of `u(L)` is `L`. -/
noncomputable def lieEquiv : L ≃ₗ⁅k⁆ lieDist (k := k) (DualEnv r) k :=
  .ofBijective (lieDualHom r) (lieDualHom_bijective r)

end Dual

section Category

variable (k : Type u) [Field k] (p : ℕ)

/-- The restricted Lie algebras of finite dimension over `k`. -/
structure RestrictedLieCat where
  /-- The underlying type. -/
  X : Type u
  [lieRing : LieRing X]
  [lieAlgebra : LieAlgebra k X]
  [finite : Module.Finite k X]
  /-- The `p`-th power. -/
  str : RestrictedLie k p X

namespace RestrictedLieCat

attribute [instance] lieRing lieAlgebra finite

variable {k p}

/-- The morphisms of restricted Lie algebras. -/
@[ext]
structure Hom (L M : RestrictedLieCat k p) where
  /-- The underlying morphism of Lie algebras. -/
  hom : L.X →ₗ⁅k⁆ M.X
  map_pmap : ∀ x, hom (L.str.pmap x) = M.str.pmap (hom x)

noncomputable instance : Category (RestrictedLieCat k p) where
  Hom := Hom
  id L := ⟨LieHom.id, fun _ ↦ rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun x ↦ by
    rw [LieHom.comp_apply, f.map_pmap, g.map_pmap, LieHom.comp_apply]⟩

/-- A bijective morphism of restricted Lie algebras is an isomorphism. -/
noncomputable def isoOfBijective {L M : RestrictedLieCat k p} (f : L ⟶ M)
    (hf : Function.Bijective (Hom.hom f)) : L ≅ M where
  hom := f
  inv := ⟨(LieEquiv.ofBijective (Hom.hom f) hf).symm.toLieHom, fun x ↦ by
    obtain ⟨y, rfl⟩ := hf.2 x
    have h1 (z : L.X) : (LieEquiv.ofBijective (Hom.hom f) hf).symm (Hom.hom f z) = z :=
      (LieEquiv.ofBijective (Hom.hom f) hf).symm_apply_apply z
    change (LieEquiv.ofBijective (Hom.hom f) hf).symm _ = L.str.pmap
      ((LieEquiv.ofBijective (Hom.hom f) hf).symm _)
    rw [← Hom.map_pmap, h1, h1]⟩
  hom_inv_id := Hom.ext (LieHom.ext fun z ↦
    (LieEquiv.ofBijective (Hom.hom f) hf).symm_apply_apply z)
  inv_hom_id := Hom.ext (LieHom.ext fun z ↦
    (LieEquiv.ofBijective (Hom.hom f) hf).apply_symm_apply z)

end RestrictedLieCat

/-- The commutative Hopf algebras of finite dimension and of height one, as a property of the
objects of the opposite category. -/
def isHeightOneAlg : ObjectProperty (CommHopfAlgCat.{u} k)ᵒᵖ := fun A ↦
  Module.Finite k A.unop ∧ IsHeightOne k p A.unop

/-- The finite groups of height one over `k`, as the opposite of a category of Hopf algebras. -/
abbrev HeightOneAlg : Type (u + 1) := (isHeightOneAlg k p).FullSubcategory

/-- The finite group schemes of height one over `k`: those isomorphic to `Spec A`, for `A` a Hopf
algebra of finite dimension such that `a ^ p = ε(a) ^ p` for all `a`. -/
def isHeightOneGrp : ObjectProperty (Grp (Over (AlgebraicGeometry.Spec (.of k)))) :=
  (isHeightOneAlg k p).map (AlgebraicGeometry.hopfSpec (.of k))

/-- The category of the finite group schemes of height one over `k`. -/
abbrev HeightOneGrp : Type (u + 1) := (isHeightOneGrp k p).FullSubcategory

variable [hp : Fact p.Prime] [CharP k p]

/-- The functor `G ↦ Lie(G)` on the finite groups of height one. -/
noncomputable def lieFunctor : HeightOneAlg k p ⥤ RestrictedLieCat k p where
  obj A :=
    have : Module.Finite k A.obj.unop := A.property.1
    have := finite_lieDist k A.obj.unop
    ⟨lieDist (k := k) A.obj.unop k, lieDistRestricted A.obj.unop p k⟩
  map f := ⟨lieMap f.hom.unop.hom, fun u ↦ Subtype.ext (map_pow (distMap _) u.val p)⟩
  map_id _ := RestrictedLieCat.Hom.ext (LieHom.ext fun _ ↦ rfl)
  map_comp _ _ := RestrictedLieCat.Hom.ext (LieHom.ext fun _ ↦ rfl)

instance : (lieFunctor k p).Faithful where
  map_injective {A B f g} hfg := by
    have : Module.Finite k A.obj.unop := A.property.1
    have : Module.Finite k B.obj.unop := B.property.1
    have h1 : f.hom.unop.hom = g.hom.unop.hom := lieMap_injective A.property.2 fun u ↦
      LieHom.congr_fun (congrArg RestrictedLieCat.Hom.hom hfg) u
    exact ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (CommHopfAlgCat.hom_ext h1))

instance : (lieFunctor k p).Full where
  map_surjective {A B} φ := by
    have : Module.Finite k A.obj.unop := A.property.1
    have : Module.Finite k B.obj.unop := B.property.1
    obtain ⟨f, hf⟩ := lieMap_surjective A.property.2 φ.hom φ.map_pmap
    exact ⟨ObjectProperty.homMk (CommHopfAlgCat.ofHom f).op, RestrictedLieCat.Hom.ext hf⟩

instance : (lieFunctor k p).EssSurj where
  mem_essImage L := by
    let A : HeightOneAlg k p := ⟨op (CommHopfAlgCat.of k (DualEnv L.str)),
      ConvolutionDual.instFinite k L.str.Env, heightOne_dualEnv L.str⟩
    let f : L ⟶ (lieFunctor k p).obj A := ⟨lieDualHom L.str, lieDualHom_pmap L.str⟩
    exact ⟨A, ⟨(RestrictedLieCat.isoOfBijective f (lieDualHom_bijective L.str)).symm⟩⟩

/-- 3ULFIl_2Wis-19256 (5:20:56) [thm] Over a field `k` of characteristic `p`, the functor
`G ↦ Lie(G)` is an equivalence from the finite groups of height one, seen through their Hopf
algebras, to the restricted Lie algebras of finite dimension. -/
@[buffalo "3ULFIl_2Wis-19256"]
instance lieFunctor_isEquivalence : (lieFunctor k p).IsEquivalence where

/-- The functor `Spec` from the Hopf algebras of height one to the group schemes of height one. -/
noncomputable def heightOneSpec : HeightOneAlg k p ⥤ HeightOneGrp k p :=
  (isHeightOneGrp k p).lift ((isHeightOneAlg k p).ι ⋙ AlgebraicGeometry.hopfSpec (.of k))
    fun A ↦ ObjectProperty.prop_map_obj _ _ A.property

instance : (heightOneSpec k p).IsEquivalence where
  faithful :=
    have : (AlgebraicGeometry.hopfSpec (.of k)).Faithful := AlgebraicGeometry.hopfSpec.instFaithful
    have : ((isHeightOneAlg k p).ι ⋙ AlgebraicGeometry.hopfSpec (.of k)).Faithful :=
      Functor.Faithful.comp _ _
    Functor.Faithful.of_comp_iso ((isHeightOneGrp k p).liftCompιIso _ _)
  full :=
    have : (AlgebraicGeometry.hopfSpec (.of k)).Full := AlgebraicGeometry.hopfSpec.instFull
    have : ((isHeightOneAlg k p).ι ⋙ AlgebraicGeometry.hopfSpec (.of k)).Full :=
      Functor.Full.comp _ _
    Functor.Full.of_comp_faithful_iso ((isHeightOneGrp k p).liftCompιIso _ _)
  essSurj := ⟨fun G ↦ by
    obtain ⟨A, hA, ⟨e⟩⟩ := (ObjectProperty.prop_map_iff _ _ _).1 G.property
    exact ⟨⟨A, hA⟩, ⟨(isHeightOneGrp k p).isoMk e⟩⟩⟩

/-- 3ULFIl_2Wis-19256 (5:20:56) [thm] **Finite groups of height one.** Over a field `k` of
characteristic `p`, the category of the finite group schemes of height one is equivalent to the
category of the restricted Lie algebras of finite dimension, by `Spec A ↦ Lie(Spec A)`. -/
@[buffalo "3ULFIl_2Wis-19256"]
noncomputable def heightOneEquiv : HeightOneGrp k p ≌ RestrictedLieCat k p :=
  (heightOneSpec k p).asEquivalence.symm.trans (lieFunctor k p).asEquivalence

end Category

end Buffalo.Groupes.Part03
