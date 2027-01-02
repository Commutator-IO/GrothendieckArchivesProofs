/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart01b
public import Buffalo.AlgebraicGeometry.GroupesPart01c
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 01 (t): determinants, `PGL_n` and quotients

Entries `_lTf_L0yvrU-6070`, `_lTf_L0yvrU-6328`, `_lTf_L0yvrU-7164`, `_lTf_L0yvrU-7227` and
`_lTf_L0yvrU-8015` of `docs/buffalo-groupes/index.tex`.

## Main results

* `gmToMu_surjective`, `isClosedImmersion_mu`: `μ_n` is a closed subscheme of `𝔾_m`.
* `projDet`: the determinant of an endomorphism of a finitely generated projective module, with
  `isUnit_iff_projDet`; `aut_represented`: `Aut(N)` is represented by `E[Δ⁻¹]` if `E` represents
  `End(N)`.
* `exists_conj_cover`, `exists_conj_SL`: an automorphism of the matrix algebra is locally inner, for
  the Zariski topology with `GL_n`, for the flat topology with `SL_n`.
* `exists_frobenius_lift`: the Frobenius `GL_n → GL_n` is locally surjective for the flat topology.

## Implementation notes

`PGL_n` is taken to be the functor of automorphisms of the matrix algebra, `R ↦ Aut_R(M_n(R))`. A
quotient `G → G/H` of group functors is expressed by its two characteristic properties: its kernel
is `H`, and every point of the target lifts after a covering (a Zariski covering, or a faithfully
flat extension of finite presentation).

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section

namespace Buffalo.Groupes.Part01

open Polynomial TensorProduct

universe u

/-! ## Extraction of roots -/

/-- A finite free algebra of positive rank is faithfully flat: the case of `R[t]/(f)`, `f` monic of
positive degree. -/
theorem faithfullyFlat_adjoinRoot {R : Type u} [CommRing R] {f : R[X]} (hf : f.Monic)
    (h : f.natDegree ≠ 0) : Module.FaithfullyFlat R (AdjoinRoot f) := by
  have : NeZero (AdjoinRoot.powerBasis' hf).dim := ⟨h⟩
  exact .of_linearEquiv R (Fin (AdjoinRoot.powerBasis' hf).dim →₀ R)
    (AdjoinRoot.powerBasis' hf).basis.repr

/-- Finitely many elements of a ring have `n`-th roots in a finite free faithfully flat
extension. -/
theorem exists_roots (n : ℕ) (hn : n ≠ 0) (R : Type u) [CommRing R] (s : Finset R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Module.Finite R S ∧ Module.Free R S ∧
      Module.FaithfullyFlat R S ∧ ∀ a ∈ s, ∃ b : S, b ^ n = algebraMap R S a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      by simp⟩
  | insert a s _ ih =>
    obtain ⟨S, _, _, h1, h2, h3, h4⟩ := ih
    let f : S[X] := X ^ n - C (algebraMap R S a)
    have hf : f.Monic := monic_X_pow_sub_C _ hn
    let T := AdjoinRoot f
    have : IsScalarTower R S T := inferInstance
    have : Module.Free S T := .of_basis (AdjoinRoot.powerBasis' hf).basis
    have : Module.Finite S T := (AdjoinRoot.powerBasis' hf).finite
    have : Module.FaithfullyFlat S T := by
      rcases subsingleton_or_nontrivial S with h | h
      · have : Subsingleton T := Module.subsingleton S T
        exact .of_linearEquiv S S (LinearEquiv.ofSubsingleton T S)
      · exact faithfullyFlat_adjoinRoot hf (by rwa [natDegree_X_pow_sub_C])
    refine ⟨T, inferInstance, inferInstance, .trans S T, .trans (S := S), .trans R S T, ?_⟩
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · refine ⟨AdjoinRoot.root f, ?_⟩
      have := AdjoinRoot.eval₂_root f
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
      exact this.trans (IsScalarTower.algebraMap_apply R S T c).symm
    · obtain ⟨b, hb⟩ := h4 c hc
      exact ⟨algebraMap S T b, by rw [← map_pow, hb, ← IsScalarTower.algebraMap_apply]⟩

section Mu

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The morphism of algebras `k[t, t⁻¹] → k[t]/(tⁿ - 1)`, `t ↦ x`. -/
noncomputable def gmToMu (hn : n ≠ 0) : LaurentPolynomial k →ₐ[k] AdjoinRoot (X ^ n - C 1 : k[X]) :=
  (laurentHomEquiv k _).symm (Units.ofPowEqOne (AdjoinRoot.root _) n (by
    have := AdjoinRoot.eval₂_root (X ^ n - C 1 : k[X])
    simpa [sub_eq_zero] using this) hn)

theorem gmToMu_T (hn : n ≠ 0) : gmToMu k n hn (LaurentPolynomial.T 1) = AdjoinRoot.root _ := by
  change ((laurentHomEquiv k _) (gmToMu k n hn) : AdjoinRoot (X ^ n - C 1 : k[X])) = _
  rw [gmToMu, Equiv.apply_symm_apply]
  rfl

/-- _lTf_L0yvrU-6328 (1:45:28) [prop] `μ_n` is a closed subspace of `𝔾_m`: its algebra is a quotient
of `k[t, t⁻¹]`. -/
@[buffalo "_lTf_L0yvrU-6328"]
theorem gmToMu_surjective (hn : n ≠ 0) : Function.Surjective (gmToMu k n hn) := by
  intro y
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  refine ⟨Polynomial.toLaurentAlg p, ?_⟩
  have : (gmToMu k n hn).comp Polynomial.toLaurentAlg = AdjoinRoot.mkₐ _ := by
    refine Polynomial.algHom_ext ?_
    rw [AlgHom.comp_apply, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X, gmToMu_T]
    rfl
  exact DFunLike.congr_fun this p

open CategoryTheory AlgebraicGeometry in
/-- _lTf_L0yvrU-6328 (1:45:28) [prop] The morphism `μ_n → 𝔾_m` is a closed immersion. -/
@[buffalo "_lTf_L0yvrU-6328"]
theorem isClosedImmersion_mu (hn : n ≠ 0) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (gmToMu k n hn).toRingHom)) :=
  .spec_of_surjective _ (gmToMu_surjective k n hn)

end Mu

section Det

variable {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]

/-- `det(1 + i (f - 1) p)` for a retract `P` of `Aⁿ`. -/
noncomputable def retractDet {n : ℕ} (i : P →ₗ[A] (Fin n → A)) (p : (Fin n → A) →ₗ[A] P)
    (f : Module.End A P) : A :=
  LinearMap.det (1 + i ∘ₗ (f - 1) ∘ₗ p)

theorem retractDet_eq {n m : ℕ} (i : P →ₗ[A] (Fin n → A)) (p : (Fin n → A) →ₗ[A] P)
    (j : P →ₗ[A] (Fin m → A)) (q : (Fin m → A) →ₗ[A] P) (hp : p ∘ₗ i = .id) (hq : q ∘ₗ j = .id)
    (f : Module.End A P) : retractDet i p f = retractDet j q f := by
  have h1 : i ∘ₗ (f - 1) ∘ₗ p = (i ∘ₗ q) ∘ₗ (j ∘ₗ (f - 1) ∘ₗ p) := by
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ j, hq, LinearMap.id_comp]
  have h2 : j ∘ₗ (f - 1) ∘ₗ q = (j ∘ₗ (f - 1) ∘ₗ p) ∘ₗ (i ∘ₗ q) := by
    simp only [LinearMap.comp_assoc]
    rw [← LinearMap.comp_assoc _ i, hp, LinearMap.id_comp]
  rw [retractDet, retractDet, h1, h2, ← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix',
    map_add, map_add, LinearMap.toMatrix'_one, LinearMap.toMatrix'_one,
    LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, Matrix.det_one_add_mul_comm]

theorem retractDet_mul {n : ℕ} (i : P →ₗ[A] (Fin n → A)) (p : (Fin n → A) →ₗ[A] P)
    (hp : p ∘ₗ i = .id) (f g : Module.End A P) :
    retractDet i p (f * g) = retractDet i p f * retractDet i p g := by
  rw [retractDet, retractDet, retractDet, ← map_mul]
  congr 1
  have h (x : P) : p (i x) = x := LinearMap.congr_fun hp x
  ext x
  simp [h]
  ring

theorem isUnit_iff_retractDet {n : ℕ} (i : P →ₗ[A] (Fin n → A)) (p : (Fin n → A) →ₗ[A] P)
    (hp : p ∘ₗ i = .id) (f : Module.End A P) : IsUnit f ↔ IsUnit (retractDet i p f) := by
  have h (x : P) : p (i x) = x := LinearMap.congr_fun hp x
  constructor
  · intro hf
    have h1 : retractDet i p 1 = 1 := by simp [retractDet]
    obtain ⟨u, rfl⟩ := hf
    refine IsUnit.of_mul_eq_one (retractDet i p (u⁻¹ : (Module.End A P)ˣ)) ?_
    rw [← retractDet_mul i p hp, Units.mul_inv, h1]
  · intro hf
    obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).2 hf
    have h1 : (u : Module.End A (Fin n → A)) ∘ₗ i = i ∘ₗ f := by
      rw [hu]; ext x; simp [h]
    have h2 : p ∘ₗ (u : Module.End A (Fin n → A)) = f ∘ₗ p := by
      rw [hu]; ext x; simp [h]
    refine isUnit_iff_exists.2 ⟨p ∘ₗ (u⁻¹ : (Module.End A (Fin n → A))ˣ).val ∘ₗ i, ?_, ?_⟩
    · ext x
      have := LinearMap.congr_fun h2 ((u⁻¹ : (Module.End A (Fin n → A))ˣ).val (i x))
      simp only [LinearMap.comp_apply] at this
      rw [mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply, ← this,
        ← mul_apply_eq_comp, Units.mul_inv]
      exact h x
    · ext x
      have := LinearMap.congr_fun h1 x
      simp only [LinearMap.comp_apply] at this
      rw [mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply, ← this,
        ← mul_apply_eq_comp, Units.inv_mul]
      exact h x

theorem exists_retract (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] : ∃ (n : ℕ) (i : P →ₗ[A] (Fin n → A))
      (p : (Fin n → A) →ₗ[A] P), p ∘ₗ i = .id := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A P
  obtain ⟨i, hi⟩ := Module.projective_lifting_property p .id hp
  exact ⟨n, i, p, hi⟩

/-- The determinant of an endomorphism `f` of a finitely generated projective module `P`: the
determinant of `f ⊕ 1` on a free module `P ⊕ Q`. -/
noncomputable def projDet [Module.Finite A P] [Module.Projective A P] (f : Module.End A P) : A :=
  retractDet (exists_retract A P).choose_spec.choose
    (exists_retract A P).choose_spec.choose_spec.choose f

variable [Module.Finite A P] [Module.Projective A P]

/-- The determinant does not depend on the chosen complement. -/
theorem projDet_eq {n : ℕ} (i : P →ₗ[A] (Fin n → A)) (p : (Fin n → A) →ₗ[A] P)
    (hp : p ∘ₗ i = .id) (f : Module.End A P) : projDet f = retractDet i p f :=
  retractDet_eq _ _ _ _ (exists_retract A P).choose_spec.choose_spec.choose_spec hp f

theorem projDet_mul (f g : Module.End A P) : projDet (f * g) = projDet f * projDet g :=
  retractDet_mul _ _ (exists_retract A P).choose_spec.choose_spec.choose_spec f g

/-- For free modules this is the usual determinant. -/
theorem projDet_free [Module.Free A P] (f : Module.End A P) : projDet f = LinearMap.det f := by
  nontriviality A
  let e := (Module.finBasis A P).equivFun
  rw [projDet_eq e.toLinearMap e.symm.toLinearMap (by ext; simp), ← LinearMap.det_conj f e,
    retractDet]
  congr 1
  ext x
  simp

/-- _lTf_L0yvrU-6070 (1:41:10) [prop] An endomorphism of a finitely generated projective module is
invertible if and only if its determinant is. -/
@[buffalo "_lTf_L0yvrU-6070"]
theorem isUnit_iff_projDet (f : Module.End A P) : IsUnit f ↔ IsUnit (projDet f) :=
  isUnit_iff_retractDet _ _ (exists_retract A P).choose_spec.choose_spec.choose_spec f

end Det

section Aut

variable {k : Type u} [CommRing k] {N : Type u} [AddCommGroup N] [Module k N]
  {E : Type u} [CommRing E] [Algebra k E] {B : Type u} [CommRing B] [Algebra k B]

/-- The base change along `φ : E → B` of an endomorphism of `E ⊗ N`. -/
noncomputable def push (φ : E →ₐ[k] B) (u : Module.End E (E ⊗[k] N)) : Module.End B (B ⊗[k] N) :=
  LinearMap.liftBaseChange B ((φ.toLinearMap.rTensor N) ∘ₗ (u.restrictScalars k) ∘ₗ
    TensorProduct.mk k E N 1)

theorem rTensor_smul (φ : E →ₐ[k] B) (a : E) (z : E ⊗[k] N) :
    φ.toLinearMap.rTensor N (a • z) = φ a • φ.toLinearMap.rTensor N z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem push_apply (φ : E →ₐ[k] B) (u : Module.End E (E ⊗[k] N)) (z : E ⊗[k] N) :
    push φ u (φ.toLinearMap.rTensor N z) = φ.toLinearMap.rTensor N (u z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have h : x ⊗ₜ[k] y = x • ((1 : E) ⊗ₜ[k] y) := by simp [TensorProduct.smul_tmul']
    rw [h, map_smul u, rTensor_smul, rTensor_smul, map_smul (push φ u)]
    congr 1
    simp [push]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (B) in
/-- Coordinates on `B ⊗ N` deduced from `N → kⁿ`. -/
noncomputable def bcI {n : ℕ} (i : N →ₗ[k] (Fin n → k)) : B ⊗[k] N →ₗ[B] (Fin n → B) :=
  (TensorProduct.piScalarRight k B B (Fin n)).toLinearMap ∘ₗ i.baseChange B

variable (B) in
/-- The projection `Bⁿ → B ⊗ N` deduced from `kⁿ → N`. -/
noncomputable def bcP {n : ℕ} (p : (Fin n → k) →ₗ[k] N) : (Fin n → B) →ₗ[B] B ⊗[k] N :=
  p.baseChange B ∘ₗ (TensorProduct.piScalarRight k B B (Fin n)).symm.toLinearMap

theorem bcP_comp_bcI {n : ℕ} {i : N →ₗ[k] (Fin n → k)} {p : (Fin n → k) →ₗ[k] N}
    (hp : p ∘ₗ i = .id) : bcP B p ∘ₗ bcI B i = .id := by
  have : bcP B p ∘ₗ bcI B i = p.baseChange B ∘ₗ i.baseChange B :=
    LinearMap.ext fun x ↦ congrArg (p.baseChange B) (LinearEquiv.symm_apply_apply _ _)
  rw [this, ← LinearMap.baseChange_comp, hp, LinearMap.baseChange_id]

theorem bcI_rTensor (φ : E →ₐ[k] B) {n : ℕ} (i : N →ₗ[k] (Fin n → k)) (z : E ⊗[k] N) :
    bcI B i (φ.toLinearMap.rTensor N z) = φ ∘ bcI E i z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => ext a; simp [bcI]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]; ext a; simp

theorem bcP_comp (φ : E →ₐ[k] B) {n : ℕ} (p : (Fin n → k) →ₗ[k] N) (v : Fin n → E) :
    bcP B p (φ ∘ v) = φ.toLinearMap.rTensor N (bcP E p v) := by
  obtain ⟨z, rfl⟩ := (TensorProduct.piScalarRight k E E (Fin n)).surjective v
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have : φ ∘ TensorProduct.piScalarRight k E E (Fin n) (x ⊗ₜ y) =
        TensorProduct.piScalarRight k B B (Fin n) (φ x ⊗ₜ y) := by ext a; simp
    simp only [bcP, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this,
      LinearEquiv.symm_apply_apply]
    simp
  | add x y hx hy =>
    have : φ ∘ TensorProduct.piScalarRight k E E (Fin n) (x + y) =
        φ ∘ TensorProduct.piScalarRight k E E (Fin n) x +
          φ ∘ TensorProduct.piScalarRight k E E (Fin n) y := by ext a; simp
    rw [this, map_add, hx, hy, map_add, map_add, map_add]

variable [Module.Finite k N] [Module.Projective k N]

/-- The determinant commutes with base change. -/
theorem projDet_push (φ : E →ₐ[k] B) (u : Module.End E (E ⊗[k] N)) :
    projDet (push φ u) = φ (projDet u) := by
  obtain ⟨n, i, p, hp⟩ := exists_retract k N
  rw [projDet_eq _ _ (bcP_comp_bcI (B := B) hp), projDet_eq _ _ (bcP_comp_bcI (B := E) hp),
    retractDet, retractDet, ← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix',
    AlgHom.map_det]
  congr 1
  ext a b
  change _ = φ (LinearMap.toMatrix' _ a b)
  have h : (Pi.single b 1 : Fin n → B) = φ ∘ Pi.single b 1 := by
    ext c
    rcases eq_or_ne c b with rfl | h <;> simp [*]
  simp only [LinearMap.toMatrix'_apply,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self, map_sub,
    Pi.add_apply, Pi.sub_apply, map_add]
  rw [h, bcP_comp, push_apply, bcI_rTensor, bcI_rTensor]
  simp only [Function.comp_apply]

/-- _lTf_L0yvrU-6070 (1:41:10) [prop] If `E` represents `End(N)`, with universal endomorphism `u`,
then `E[Δ⁻¹]`, `Δ = det u`, represents `Aut(N)`: the morphisms `ψ : E[Δ⁻¹] → B` correspond
bijectively to the invertible endomorphisms of `B ⊗ N`. -/
@[buffalo "_lTf_L0yvrU-6070"]
theorem aut_represented (u : Module.End E (E ⊗[k] N))
    (hu : ∀ (B : Type u) [CommRing B] [Algebra k B],
      Function.Bijective fun φ : E →ₐ[k] B ↦ push φ u) (B : Type u) [CommRing B] [Algebra k B] :
    ∃ e : (Localization.Away (projDet u) →ₐ[k] B) ≃ (Module.End B (B ⊗[k] N))ˣ,
      ∀ ψ, (e ψ : Module.End B (B ⊗[k] N)) =
        push (ψ.comp (IsScalarTower.toAlgHom k E (Localization.Away (projDet u)))) u := by
  let ι := IsScalarTower.toAlgHom k E (Localization.Away (projDet u))
  have hunit (ψ : Localization.Away (projDet u) →ₐ[k] B) : IsUnit (push (ψ.comp ι) u) := by
    rw [isUnit_iff_projDet, projDet_push]
    exact (IsLocalization.Away.algebraMap_isUnit (projDet u)).map ψ
  let f (ψ : Localization.Away (projDet u) →ₐ[k] B) : (Module.End B (B ⊗[k] N))ˣ := (hunit ψ).unit
  refine ⟨Equiv.ofBijective f ⟨fun ψ ψ' h ↦ ?_, fun g ↦ ?_⟩, fun ψ ↦ rfl⟩
  · have h1 : ψ.comp ι = ψ'.comp ι := (hu B).1 (congrArg Units.val h)
    exact IsLocalization.algHom_ext (Submonoid.powers (projDet u)) h1
  · obtain ⟨φ, hφ⟩ := (hu B).2 g
    have h1 : IsUnit (φ (projDet u)) := by
      rw [← projDet_push, ← isUnit_iff_projDet]
      exact (show push φ u = g from hφ) ▸ g.isUnit
    let ψ := IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away (projDet u))
      (projDet u) (f := φ) h1
    have h2 : ψ.comp ι = φ := AlgHom.ext fun x ↦ IsLocalization.Away.lift_eq _ h1 x
    exact ⟨ψ, Units.ext (by change push (ψ.comp ι) u = g; rw [h2]; exact hφ)⟩

end Aut

section PGL

variable {n : Type} [Fintype n] [DecidableEq n] {R : Type u} [CommRing R]

variable (n R) in
/-- The points of `PGL_n`: the automorphisms of the algebra of matrices. -/
abbrev PGLpt : Type u := Matrix n n R ≃ₐ[R] Matrix n n R

variable (n R) in
/-- The homomorphism `GL_n → PGL_n`: `g` acts by conjugation. -/
def conjGL : Matrix.GeneralLinearGroup n R →* PGLpt n R where
  toFun g := AlgEquiv.ofLinearEquiv
    { toFun X := g.val * X * (g⁻¹ : (Matrix n n R)ˣ).val
      invFun X := (g⁻¹ : (Matrix n n R)ˣ).val * X * g.val
      map_add' X Y := by rw [mul_add, add_mul]
      map_smul' a X := by simp
      left_inv X := by simp [mul_assoc]
      right_inv X := by simp [mul_assoc] } (by simp) (fun X Y ↦ by simp [mul_assoc])
  map_one' := by ext1 X; simp
  map_mul' g h := by ext1 X; simp [mul_assoc]

theorem conjGL_apply (g : Matrix.GeneralLinearGroup n R) (X : Matrix n n R) :
    conjGL n R g X = g.val * X * (g⁻¹ : (Matrix n n R)ˣ).val := rfl

theorem conjGL_eq_iff (g : Matrix.GeneralLinearGroup n R) (φ : PGLpt n R) :
    conjGL n R g = φ ↔ ∀ X, φ X * g.val = g.val * X := by
  refine ⟨?_, fun h ↦ AlgEquiv.ext fun X ↦ ?_⟩
  · rintro rfl X
    simp [conjGL_apply, mul_assoc]
  · rw [conjGL_apply, ← h X, mul_assoc, Units.mul_inv, mul_one]

/-- _lTf_L0yvrU-7164 (1:59:24) [prop] The kernel of `GL_n → PGL_n` is the center of `GL_n`, i.e.
`𝔾_m`. -/
@[buffalo "_lTf_L0yvrU-7164"]
theorem ker_conjGL : (conjGL n R).ker = Subgroup.center (Matrix.GeneralLinearGroup n R) := by
  ext g
  rw [MonoidHom.mem_ker, conjGL_eq_iff]
  constructor
  · intro h
    rw [Subgroup.mem_center_iff]
    exact fun x ↦ Units.ext (h x.val)
  · intro h X
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
    obtain ⟨c, rfl⟩ := h
    exact ((Matrix.scalar_commute (c : R) (fun _ ↦ .all _ _) X).eq).symm

/-- The matrix `∑ i, φ(E_{i j}) E_{l j} E_{j i}` intertwines `X` and `φ X`. -/
def twine (φ : PGLpt n R) (l j : n) : Matrix n n R :=
  ∑ i, φ (Matrix.single i j 1) * Matrix.single l i 1

theorem twine_mul (φ : PGLpt n R) (l j : n) (X : Matrix n n R) :
    φ X * twine φ l j = twine φ l j * X := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY => rw [map_add, add_mul, mul_add, hX, hY]
  | h_std_basis a b c =>
    have h : Matrix.single a b c = c • (Matrix.single a b 1 : Matrix n n R) := by simp
    rw [h, map_smul, smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [twine, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single b, Finset.sum_eq_single a]
    · rw [← mul_assoc, ← map_mul, mul_assoc]
      simp
    · intro i _ hi
      rw [mul_assoc, Matrix.single_mul_single_of_ne _ _ _ _ hi, mul_zero]
    · simp
    · intro i _ hi
      rw [← mul_assoc, ← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ hi.symm, map_zero,
        zero_mul]
    · simp

theorem twine_single (φ : PGLpt n R) (l j b : n) :
    twine φ l j * Matrix.single j b 1 = φ (Matrix.single j j 1) * Matrix.single l b 1 := by
  rw [twine, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [mul_assoc]; simp
  · intro i _ hi
    rw [mul_assoc, Matrix.single_mul_single_of_ne _ _ _ _ hi, mul_zero]
  · simp

/-- The determinants of the intertwining matrices generate the unit ideal. -/
theorem span_det_twine [Nonempty n] (φ : PGLpt n R) (j : n) :
    Ideal.span (Set.range fun l ↦ (twine φ l j).det) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let π := Ideal.Quotient.mk m
  -- some column of `φ(E_{j j})` is non-zero modulo `m`
  obtain ⟨a, l, hal⟩ : ∃ a l, π (φ (Matrix.single j j 1) a l) ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : π.mapMatrix (φ (Matrix.single j j 1)) = 0 := by ext a l; exact h a l
    have h1 (i : n) : π.mapMatrix (φ (Matrix.single i i 1)) = 0 := by
      have : (Matrix.single i i 1 : Matrix n n R) =
          Matrix.single i j 1 * Matrix.single j j 1 * Matrix.single j i 1 := by simp
      rw [this, map_mul, map_mul, map_mul, map_mul, h0, mul_zero, zero_mul]
    have h2 : π.mapMatrix (φ 1) = 0 := by
      have : (1 : Matrix n n R) = ∑ i, Matrix.single i i 1 := by
        rw [Matrix.sum_single_eq_diagonal]; simp
      rw [this, map_sum, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ h1 i
    rw [map_one, map_one] at h2
    exact one_ne_zero h2
  have hdet : (π.mapMatrix (twine φ l j)).det = 0 := by
    rw [← RingHom.map_det]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨l, rfl⟩))
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hv
  have h1 := congrArg (fun M ↦ (π.mapMatrix M).mulVec v) (twine_mul φ l j (Matrix.single j b 1))
  simp only [map_mul, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero] at h1
  rw [Matrix.mulVec_mulVec, ← map_mul, twine_single, map_mul] at h1
  have h2 : (π.mapMatrix (Matrix.single l b 1 : Matrix n n R)) = Matrix.single l b 1 := by
    ext c d
    simp [Matrix.single_apply, apply_ite π]
  have h3 := congrFun h1 a
  rw [h2, ← Matrix.mulVec_mulVec, Matrix.single_mulVec_eq, one_mul,
    Matrix.mulVec_smul, Matrix.mulVec_single_one] at h3
  exact mul_ne_zero hb hal h3.symm

variable {S : Type u} [CommRing S] [Algebra R S]

/-- `g ∈ GL_n(S)` induces, by conjugation, the automorphism deduced from `φ` by the extension of
scalars `R → S` (it is determined by its values on the matrices with coefficients in `R`). -/
def Lifts (φ : PGLpt n R) (g : Matrix.GeneralLinearGroup n S) : Prop :=
  ∀ X : Matrix n n R, conjGL n S g ((algebraMap R S).mapMatrix X) =
    (algebraMap R S).mapMatrix (φ X)

theorem lifts_of_det (φ : PGLpt n R) (l j : n)
    (h : IsUnit (algebraMap R S (twine φ l j).det)) :
    ∃ g : Matrix.GeneralLinearGroup n S, Lifts φ g := by
  rw [RingHom.map_det] at h
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).2 h).unit, fun X ↦ ?_⟩
  rw [conjGL_apply, IsUnit.unit_spec, ← map_mul, ← twine_mul, map_mul, mul_assoc,
    IsUnit.mul_val_inv, mul_one]

/-- _lTf_L0yvrU-7164 (1:59:24) [prop] `GL_n → PGL_n` is surjective for the Zariski topology: for
every point `φ` of `PGL_n` over `R` there are elements `d` generating the unit ideal of `R` such
that `φ` comes from `GL_n` over every `R`-algebra in which some `d l` is invertible, for instance
`R[1 / d l]`. With `ker_conjGL`, `PGL_n` is the quotient of `GL_n` by its center. -/
@[buffalo "_lTf_L0yvrU-7164"]
theorem exists_conj_cover [Nonempty n] (φ : PGLpt n R) : ∃ d : n → R,
    Ideal.span (Set.range d) = ⊤ ∧ ∀ (l : n) (S : Type u) [CommRing S] [Algebra R S],
      IsUnit (algebraMap R S (d l)) → ∃ g : Matrix.GeneralLinearGroup n S, Lifts φ g :=
  let ⟨j⟩ := ‹Nonempty n›
  ⟨fun l ↦ (twine φ l j).det, span_det_twine φ j, fun l _ _ _ h ↦ lifts_of_det φ l j h⟩

/-- _lTf_L0yvrU-7164 (1:59:24) [prop] `SL_n → PGL_n` is surjective for the flat topology: if `φ`
comes from `GL_n` over `R`, it comes from `SL_n` over a finite free faithfully flat extension of
`R`, obtained by extracting an `n`-th root of the determinant. With `ker_conjSL`, `PGL_n` is
the quotient of `SL_n` by `μ_n`. -/
@[buffalo "_lTf_L0yvrU-7164"]
theorem exists_conj_SL [Nonempty n] (φ : PGLpt n R) (g : Matrix.GeneralLinearGroup n R)
    (hg : conjGL n R g = φ) : ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S),
      Module.Finite R S ∧ Module.Free R S ∧ Module.FaithfullyFlat R S ∧
        ∃ h : Matrix.SpecialLinearGroup n S, Lifts φ (h : Matrix.GeneralLinearGroup n S) := by
  obtain ⟨S, _, _, h1, h2, h3, h4⟩ :=
    exists_roots (Fintype.card n) Fintype.card_ne_zero R {(g⁻¹).det.val}
  obtain ⟨c, hc⟩ := h4 _ (Finset.mem_singleton_self _)
  have hdet : (c • (algebraMap R S).mapMatrix g.val).det = 1 := by
    rw [Matrix.det_smul, hc, ← RingHom.map_det, ← map_mul]
    have : (g⁻¹).det.val * g.val.det = 1 := by
      have := congrArg Units.val (map_mul Matrix.GeneralLinearGroup.det g⁻¹ g)
      rw [inv_mul_cancel, map_one] at this
      exact this.symm
    rw [this, map_one]
  let h : Matrix.SpecialLinearGroup n S := ⟨c • (algebraMap R S).mapMatrix g.val, hdet⟩
  refine ⟨S, inferInstance, inferInstance, h1, h2, h3, h, fun X ↦ ?_⟩
  have h5 : (algebraMap R S).mapMatrix (φ X) * h.val = h.val * (algebraMap R S).mapMatrix X := by
    change _ * (c • _) = (c • _) * _
    rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, (conjGL_eq_iff g φ).1 hg X]
  have h6 := (h : Matrix.GeneralLinearGroup n S).mul_inv
  rw [conjGL_apply]
  change h.val * _ * _ = _
  rw [← h5, mul_assoc]
  exact (congrArg _ h6).trans (mul_one _)

variable (n R) in
/-- The homomorphism `SL_n → PGL_n`. -/
def conjSL : Matrix.SpecialLinearGroup n R →* PGLpt n R :=
  (conjGL n R).comp Matrix.SpecialLinearGroup.toGL

/-- _lTf_L0yvrU-7164 (1:59:24) and _lTf_L0yvrU-7227 (2:00:27) [prop] The kernel of `SL_n → PGL_n`
is `μ_n`, the group of scalar matrices of `n`-th power `1`. -/
@[buffalo "_lTf_L0yvrU-7164", buffalo "_lTf_L0yvrU-7227"]
theorem mem_ker_conjSL (g : Matrix.SpecialLinearGroup n R) : g ∈ (conjSL n R).ker ↔
    ∃ c ∈ rootsOfUnity (Fintype.card n) R, Matrix.SpecialLinearGroup.toGL g =
      Matrix.GeneralLinearGroup.scalar n c := by
  have h1 : g ∈ (conjSL n R).ker ↔ Matrix.SpecialLinearGroup.toGL g ∈ (conjGL n R).ker := Iff.rfl
  rw [h1, ker_conjGL, Matrix.GeneralLinearGroup.center_eq_range_scalar]
  have h2 : Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL g) = 1 :=
    Units.ext g.property
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (scalar_det_eq_one_iff n c).1 (hc ▸ h2), hc.symm⟩
  · rintro ⟨c, -, hc⟩
    exact ⟨c, hc.symm⟩

/-- _lTf_L0yvrU-7227 (2:00:27) [cex] In characteristic `p` the homomorphism `SL_p → PGL_p` is not an
isomorphism, not even a monomorphism: over `k[ε]` its kernel contains `(1 + ε) I_p ≠ 1`. -/
@[buffalo "_lTf_L0yvrU-7227"]
theorem conjSL_not_injective (k : Type u) [CommRing k] [Nontrivial k] (p : ℕ) [CharP k p]
    (hp : p ≠ 0) :
    ¬ Function.Injective (conjSL (Fin p) (DualNumber k)) := by
  intro hinj
  obtain ⟨h1, h2, h3⟩ := SL_p_scalar_nontrivial k p hp
  let z := Matrix.GeneralLinearGroup.scalar (Fin p) (onePlusEps k)
  let g : Matrix.SpecialLinearGroup (Fin p) (DualNumber k) := ⟨z.val, congrArg Units.val h1⟩
  have hg : Matrix.SpecialLinearGroup.toGL g = z := Units.ext rfl
  have h4 : g ∈ (conjSL (Fin p) (DualNumber k)).ker := by
    change Matrix.SpecialLinearGroup.toGL g ∈ (conjGL (Fin p) (DualNumber k)).ker
    rw [hg, ker_conjGL]
    exact h3
  have h5 : g = 1 := hinj ((MonoidHom.mem_ker.1 h4).trans (map_one _).symm)
  exact h2 (hg.symm.trans (by rw [h5, map_one]))

end PGL

section Frobenius

/-- _lTf_L0yvrU-8015 (2:13:35) [prop] The Frobenius `F : GL_n → GL_n`, `(a_{ij}) ↦ (a_{ij}^p)`, is
an epimorphism for the flat topology: every `g ∈ GL_n(R)` is the image under `F` of an element of
`GL_n(S)`, with `S` a finite free faithfully flat extension of `R`. Hence `GL_n` is the quotient
of `GL_n` by the kernel of `F`. -/
@[buffalo "_lTf_L0yvrU-8015"]
theorem exists_frobenius_lift {n : Type} [Fintype n] [DecidableEq n] (R : Type u) [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (g : Matrix.GeneralLinearGroup n R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Module.Finite R S ∧ Module.Free R S ∧
      Module.FaithfullyFlat R S ∧ ∃ (_ : ExpChar S p) (h : Matrix.GeneralLinearGroup n S),
        frobGL n S p h = Matrix.GeneralLinearGroup.map (algebraMap R S) g := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨S, _, _, h1, h2, h3, h4⟩ :=
    exists_roots p hp R (Finset.univ.image fun x : n × n ↦ g.val x.1 x.2)
  choose b hb using fun x : n × n ↦ h4 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have : CharP S p := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R S) p
  let B : Matrix n n S := Matrix.of fun i j ↦ b (i, j)
  have hB : (frobenius S p).mapMatrix B = (algebraMap R S).mapMatrix g.val := by
    ext i j
    exact hb (i, j)
  have hu : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have : B.det ^ p = algebraMap R S g.val.det := by
      rw [← frobenius_def, RingHom.map_det, hB, RingHom.map_det]
    refine (isUnit_pow_iff hp).1 (this ▸ ?_)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).map _
  exact ⟨S, inferInstance, inferInstance, h1, h2, h3, inferInstance, hu.unit, Units.ext hB⟩

end Frobenius

end Buffalo.Groupes.Part01
