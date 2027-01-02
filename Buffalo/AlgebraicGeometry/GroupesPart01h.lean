/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart01c
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.DualNumber
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 01: the automorphisms of the additive group

Entry `_lTf_L0yvrU-2510` of `docs/buffalo-groupes/index.tex` (session of 28 June 1973).

An endomorphism of `𝔾_a` over `R` is an additive polynomial `P ∈ R[X]` (`IsAdditivePoly`), the
composition being the substitution. In characteristic `p` the polynomials `X + ε X^{p^n}` are
automorphisms over the dual numbers.

## Main results

* `AutGa`: the group functor `Aut(𝔾_a)`, as pairs of mutually inverse additive polynomials.
* `autGa_not_representable`: over a field of characteristic `p > 0`, no scheme represents it.

## Implementation notes

If a scheme `X` represented the functor, the points `X + ε X^{p^n}` over `k[ε]` would all lie in one
affine open subset of `X`, since they have the same reduction. They would then glue to a point over
the product ring `∏_n k[ε]`, that is, to one polynomial whose components have unbounded degrees.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section

namespace Buffalo.Groupes.Part01

open Polynomial CategoryTheory AlgebraicGeometry TrivSqZeroExt DualNumber

universe u

/-- Additivity is preserved by extension of scalars. -/
theorem IsAdditivePoly.map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {f : R[X]}
    (h : IsAdditivePoly R f) : IsAdditivePoly S (f.map φ) := by
  have h1 := congrArg (Polynomial.map (mapRingHom φ)) h
  rw [IsAdditivePoly]
  have h2 : (mapRingHom φ).comp C = (C : S →+* S[X]).comp φ := by ext x : 1; simp
  simp only [taylor_apply, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_map, map_C,
    map_X, h2, coe_mapRingHom] at h1 ⊢
  exact h1

/-- _lTf_L0yvrU-2510 (0:41:50) [cex] The automorphisms of the additive group over `R`: the additive
polynomials which have an additive inverse for the substitution. -/
@[buffalo "_lTf_L0yvrU-2510", ext]
structure AutGa (R : Type*) [CommRing R] where
  /-- the automorphism -/
  hom : R[X]
  /-- its inverse -/
  inv : R[X]
  hom_add : IsAdditivePoly R hom
  inv_add : IsAdditivePoly R inv
  hom_inv : hom.comp inv = X
  inv_hom : inv.comp hom = X

/-- Extension of scalars in `Aut(𝔾_a)`. -/
noncomputable def AutGa.map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P : AutGa R) :
    AutGa S where
  hom := P.hom.map φ
  inv := P.inv.map φ
  hom_add := P.hom_add.map φ
  inv_add := P.inv_add.map φ
  hom_inv := by rw [← Polynomial.map_comp, P.hom_inv, map_X]
  inv_hom := by rw [← Polynomial.map_comp, P.inv_hom, map_X]

section Cex

variable (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-- The square-zero perturbation `X + c X^{p^n}` of the identity. -/
theorem isAdditivePoly_perturbation {R : Type*} [CommRing R] [CharP R p] (c : R) (n : ℕ) :
    IsAdditivePoly R (X + C c * X ^ p ^ n) := by
  rw [isAdditivePoly_iff R p]
  intro m hm
  rw [coeff_add, coeff_X, coeff_C_mul, coeff_X_pow] at hm
  by_cases h1 : m = p ^ n
  · exact ⟨n, h1⟩
  · by_cases h2 : m = 1
    · exact ⟨0, by rw [pow_zero, h2]⟩
    · simp [h1, h2] at hm

theorem perturbation_comp {R : Type*} [CommRing R] (c : R) (hc : c * c = 0) (m : ℕ) :
    (X + C c * X ^ m : R[X]).comp (X + C (-c) * X ^ m) = X := by
  have hs : (C c * C c : R[X]) = 0 := by rw [← C_mul, hc, C_0]
  obtain ⟨q, hq⟩ : (C (-c) * X ^ m : R[X]) ∣ (X + C (-c) * X ^ m) ^ m - X ^ m := by
    have := sub_dvd_pow_sub_pow (X + C (-c) * X ^ m : R[X]) X m
    rwa [add_sub_cancel_left] at this
  have h1 : (X + C (-c) * X ^ m : R[X]) ^ m = X ^ m + C (-c) * X ^ m * q := by
    linear_combination hq
  rw [add_comp, mul_comp, C_comp, X_comp, pow_comp, X_comp, h1, C_neg]
  linear_combination (-(X ^ m * q)) * hs

/-- The automorphism `X + ε X^{p^n}` over the dual numbers. -/
noncomputable def perturbation (n : ℕ) : AutGa k[ε] :=
  have : CharP k[ε] p := charP_of_injective_algebraMap (algebraMap k k[ε]).injective p
  have hε : (ε : k[ε]) * ε = 0 := eps_mul_eps
  { hom := X + C ε * X ^ p ^ n
    inv := X + C (-ε) * X ^ p ^ n
    hom_add := isAdditivePoly_perturbation p _ n
    inv_add := isAdditivePoly_perturbation p _ n
    hom_inv := perturbation_comp ε hε _
    inv_hom := by
      have := perturbation_comp (-ε : k[ε]) (by rw [neg_mul_neg, hε]) (p ^ n)
      rwa [neg_neg] at this }

/-- The reduction `ε ↦ 0`. -/
noncomputable abbrev red : k[ε] →+* k := (fstHom k k k).toRingHom

theorem perturbation_red (n : ℕ) :
    (perturbation k p n).map (red k) = (perturbation k p 0).map (red k) := by
  ext1 <;> simp [AutGa.map, perturbation]

variable {k} in
/-- Points of a scheme with the same reduction modulo `ε` lie in a common affine open subset, hence
come from a point over the product. -/
theorem exists_glue {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : ℕ → (Spec (.of k[ε]) ⟶ X))
    (hx : ∀ n, x n ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k k[ε])))
    (hred : ∀ n, Spec.map (CommRingCat.ofHom (red k)) ≫ x n =
      Spec.map (CommRingCat.ofHom (red k)) ≫ x 0) :
    ∃ y : Spec (.of (ℕ → k[ε])) ⟶ X,
      y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (ℕ → k[ε]))) ∧
      ∀ n, Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ℕ ↦ k[ε]) n)) ≫ y = x n := by
  let c : Spec (.of k[ε]) := IsLocalRing.closedPoint k[ε]
  let r : Spec (.of k) ⟶ Spec (.of k[ε]) := Spec.map (CommRingCat.ofHom (red k))
  have hloc : IsLocalHom (red k) := ⟨fun a ha ↦ isUnit_iff_isUnit_fst.mpr ha⟩
  let c₀ : Spec (.of k) := IsLocalRing.closedPoint k
  have hc : r c₀ = c := IsLocalRing.comap_closedPoint (red k)
  have hx0 : ∀ n, x n c = x 0 c := fun n ↦ by
    rw [← hc]
    exact congr($(hred n) c₀)
  obtain ⟨_, ⟨U, hU, rfl⟩, hcU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (x 0 c)) isOpen_univ
  have hU' : IsAffineOpen U := hU
  have hio : IsOpenImmersion hU'.fromSpec := hU'.isOpenImmersion_fromSpec
  have hr : ∀ n, Set.range (x n) ⊆ Set.range hU'.fromSpec := fun n ↦ by
    rw [hU'.range_fromSpec]
    have h1 : x n ⁻¹ᵁ U = ⊤ := (IsLocalRing.closedPoint_mem_iff (R := k[ε]) (x n ⁻¹ᵁ U)).mp (by
      change x n c ∈ U
      rw [hx0 n]
      exact hcU)
    rintro _ ⟨z, rfl⟩
    exact (h1.ge (TopologicalSpace.Opens.mem_top z) : z ∈ x n ⁻¹ᵁ U)
  let ψ : ∀ n, Γ(X, U) ⟶ .of k[ε] := fun n ↦
    Spec.preimage (IsOpenImmersion.lift hU'.fromSpec (x n) (hr n))
  have hψ : ∀ n, Spec.map (ψ n) ≫ hU'.fromSpec = x n := fun n ↦ by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  let Φ : Γ(X, U) ⟶ .of (ℕ → k[ε]) := CommRingCat.ofHom (RingHom.pi fun n ↦ (ψ n).hom)
  have hΦ : ∀ n, Φ ≫ CommRingCat.ofHom (Pi.evalRingHom (fun _ : ℕ ↦ k[ε]) n) = ψ n := fun n ↦ rfl
  have hy : ∀ n, Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ℕ ↦ k[ε]) n)) ≫
      Spec.map Φ ≫ hU'.fromSpec = x n := fun n ↦ by
    rw [← Category.assoc, ← Spec.map_comp, hΦ, hψ]
  refine ⟨Spec.map Φ ≫ hU'.fromSpec, ?_, hy⟩
  let θ := Spec.preimage ((Spec.map Φ ≫ hU'.fromSpec) ≫ f)
  have hθ : θ = CommRingCat.ofHom (algebraMap k (ℕ → k[ε])) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a ↦ funext fun n ↦ ?_)
    have h1 : θ ≫ CommRingCat.ofHom (Pi.evalRingHom (fun _ : ℕ ↦ k[ε]) n) =
        CommRingCat.ofHom (algebraMap k k[ε]) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, ← hx n, ← Category.assoc, hy]
    exact congr($h1 a)
  rw [← hθ, Spec.map_preimage]

include p hp in
/-- _lTf_L0yvrU-2510 (0:41:50) [cex] **In characteristic `p > 0`, the functor `Aut(𝔾_a)` is not
representable**, even by a scheme: there is no `k`-scheme `f : X → Spec k` with bijections
`X(R) ≃ Aut(𝔾_a)(R)`, natural in the `k`-algebra `R`. (That it is a filtered inductive limit of
schemes is not formalised.) -/
@[buffalo "_lTf_L0yvrU-2510"]
theorem autGa_not_representable {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (e : ∀ (R : Type u) [CommRing R] [Algebra k R],
      {x : Spec (.of R) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))} ≃ AutGa R)
    (he : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
      (x : {x : Spec (.of R) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))})
      (y : {x : Spec (.of S) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k S))}),
      y.val = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x.val → e S y = (e R x).map φ.toRingHom) :
    False := by
  let x := fun n ↦ (e k[ε]).symm (perturbation k p n)
  have hw : ∀ {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
      (x : {x : Spec (.of R) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))}),
      (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x.val) ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap k S)) := fun φ x ↦ by
    rw [Category.assoc, x.property, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact φ.comp_algebraMap
  have hred : ∀ n, Spec.map (CommRingCat.ofHom (red k)) ≫ (x n).val =
      Spec.map (CommRingCat.ofHom (red k)) ≫ (x 0).val := fun n ↦ by
    have h1 := he k[ε] k (fstHom k k k) (x n) ⟨_, hw _ (x n)⟩ rfl
    have h2 := he k[ε] k (fstHom k k k) (x 0) ⟨_, hw _ (x 0)⟩ rfl
    have h3 : (e k) ⟨_, hw (fstHom k k k) (x n)⟩ = (e k) ⟨_, hw (fstHom k k k) (x 0)⟩ := by
      rw [h1, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact perturbation_red k p n
    exact congrArg Subtype.val ((e k).injective h3)
  obtain ⟨y, hy, hyn⟩ := exists_glue f (fun n ↦ (x n).val) (fun n ↦ (x n).property) hred
  let P := e (ℕ → k[ε]) ⟨y, hy⟩
  let n := P.hom.natDegree
  have h1 := he (ℕ → k[ε]) k[ε] (Pi.evalAlgHom k (fun _ : ℕ ↦ k[ε]) n) ⟨y, hy⟩ (x n) (hyn n).symm
  rw [Equiv.apply_symm_apply] at h1
  have h2 : (perturbation k p n).hom.natDegree ≤ n := by
    rw [h1]
    exact natDegree_map_le
  have h3 : (perturbation k p n).hom.coeff (p ^ n) ≠ 0 := by
    change (Polynomial.X + C (ε : k[ε]) * Polynomial.X ^ p ^ n).coeff (p ^ n) ≠ 0
    rw [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
    intro h0
    rw [ite_eq_left rfl] at h0
    have h4 := congrArg snd h0
    split_ifs at h4 <;> simp at h4
  exact absurd ((le_natDegree_of_ne_zero h3).trans h2) (Nat.lt_pow_self hp.out.one_lt).not_ge

end Cex

end Buffalo.Groupes.Part01
