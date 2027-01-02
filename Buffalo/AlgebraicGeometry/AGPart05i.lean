/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart05b
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.FiniteType
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 05: the automorphism group of a projective module

For `M` finitely generated and projective over `A`, the functor `B ↦ Aut_B(B ⊗_A M)` on the
`A`-algebras is representable by an `A`-algebra of finite type; it is locally `GL_n` if `M` is
locally free of rank `n`.

## References

* the Buffalo lectures on algebraic geometry (1973), 13 June 1973, video `thSz9ZHDK9o`, 10:20:47
  (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open TensorProduct

universe u

namespace Buffalo.AG.Part05

noncomputable section

section AutScheme

variable {A : Type u} [CommRing A] {m : ℕ}

/-- The generic matrices `X` (`b = true`) and `Y` (`b = false`). -/
def genMatrix (A : Type u) [CommRing A] (m : ℕ) (b : Bool) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Bool × Fin m × Fin m) A) :=
  Matrix.of fun i j => MvPolynomial.X (b, i, j)

/-- For an idempotent matrix `e`, the relations `e X = X = X e`, `e Y = Y = Y e` and
`X Y = e = Y X`. -/
def autRel (e : Matrix (Fin m) (Fin m) A) :
    Bool → Fin 3 → Matrix (Fin m) (Fin m) (MvPolynomial (Bool × Fin m × Fin m) A) := fun b =>
  ![e.map MvPolynomial.C * genMatrix A m b - genMatrix A m b,
    genMatrix A m b * e.map MvPolynomial.C - genMatrix A m b,
    genMatrix A m b * genMatrix A m (!b) - e.map MvPolynomial.C]

/-- The set of the entries of the relations. -/
def autRelSet (e : Matrix (Fin m) (Fin m) A) : Set (MvPolynomial (Bool × Fin m × Fin m) A) :=
  Set.range fun t : Bool × Fin 3 × Fin m × Fin m => autRel e t.1 t.2.1 t.2.2.1 t.2.2.2

/-- The algebra of the group of automorphisms of the image of `e`. -/
abbrev AutAlgebra (e : Matrix (Fin m) (Fin m) A) : Type u :=
  MvPolynomial (Bool × Fin m × Fin m) A ⧸ Ideal.span (autRelSet e)

variable (B : Type u) [CommRing B] [Algebra A B]

/-- The pairs of matrices `X`, `Y` with values in `B` that satisfy the relations. -/
structure AutPair (e : Matrix (Fin m) (Fin m) A) where
  /-- The two matrices. -/
  mat : Bool → Matrix (Fin m) (Fin m) B
  /-- `e X = X`. -/
  left : ∀ b, e.map (algebraMap A B) * mat b = mat b
  /-- `X e = X`. -/
  right : ∀ b, mat b * e.map (algebraMap A B) = mat b
  /-- `X Y = e`. -/
  mul : ∀ b, mat b * mat (!b) = e.map (algebraMap A B)

variable {B}

theorem AutPair.ext {e : Matrix (Fin m) (Fin m) A} {P Q : AutPair B e} (h : P.mat = Q.mat) :
    P = Q := by
  cases P
  cases Q
  congr

/-- The values of the relations on two matrices with coefficients in `B`. -/
def autVal (e : Matrix (Fin m) (Fin m) A) (F : Bool → Matrix (Fin m) (Fin m) B) (b : Bool) :
    Fin 3 → Matrix (Fin m) (Fin m) B :=
  ![e.map (algebraMap A B) * F b - F b, F b * e.map (algebraMap A B) - F b,
    F b * F (!b) - e.map (algebraMap A B)]

theorem map_autRel (e : Matrix (Fin m) (Fin m) A) (f : Bool × Fin m × Fin m → B) (b : Bool)
    (t : Fin 3) : (autRel e b t).map (MvPolynomial.aeval (R := A) f) =
      autVal e (fun b => Matrix.of fun i j => f (b, i, j)) b t := by
  have h1 : (e.map MvPolynomial.C).map (MvPolynomial.aeval (R := A) f) =
      e.map (algebraMap A B) := by
    ext i j
    exact MvPolynomial.aeval_C f _
  have h2 : ∀ b, (genMatrix A m b).map (MvPolynomial.aeval (R := A) f) =
      Matrix.of fun i j => f (b, i, j) := fun b => by
    ext i j
    exact MvPolynomial.aeval_X f _
  have hs : ∀ M N : Matrix (Fin m) (Fin m) (MvPolynomial (Bool × Fin m × Fin m) A),
      (M - N).map (MvPolynomial.aeval (R := A) f) =
        M.map (MvPolynomial.aeval (R := A) f) - N.map (MvPolynomial.aeval (R := A) f) :=
    fun M N => Matrix.ext fun i j => map_sub (MvPolynomial.aeval (R := A) f) _ _
  have hm : ∀ M N : Matrix (Fin m) (Fin m) (MvPolynomial (Bool × Fin m × Fin m) A),
      (M * N).map (MvPolynomial.aeval (R := A) f) =
        M.map (MvPolynomial.aeval (R := A) f) * N.map (MvPolynomial.aeval (R := A) f) :=
    fun M N => Matrix.map_mul
  fin_cases t
  · change (e.map MvPolynomial.C * genMatrix A m b - genMatrix A m b).map _ = _
    rw [hs, hm, h1, h2]
    rfl
  · change (genMatrix A m b * e.map MvPolynomial.C - genMatrix A m b).map _ = _
    rw [hs, hm, h1, h2]
    rfl
  · change (genMatrix A m b * genMatrix A m (!b) - e.map MvPolynomial.C).map _ = _
    rw [hs, hm, h1, h2, h2]
    rfl

/-- The homomorphisms from `AutAlgebra e` to `B` are the pairs of matrices. -/
def autPairEquiv (e : Matrix (Fin m) (Fin m) A) : (AutAlgebra e →ₐ[A] B) ≃ AutPair B e where
  toFun φ :=
    let f : Bool × Fin m × Fin m → B := fun t => φ (Ideal.Quotient.mk _ (MvPolynomial.X t))
    have hf : MvPolynomial.aeval f = φ.comp (Ideal.Quotient.mkₐ A _) :=
      MvPolynomial.algHom_ext fun t => MvPolynomial.aeval_X f t
    have h : ∀ b t, (autRel e b t).map (MvPolynomial.aeval (R := A) f) = 0 := fun b t => by
      ext i j
      rw [hf]
      change φ (Ideal.Quotient.mk _ (autRel e b t i j)) = 0
      have hm : autRel e b t i j ∈ Ideal.span (autRelSet e) :=
        Ideal.subset_span ⟨(b, t, i, j), rfl⟩
      exact (congrArg φ (Ideal.Quotient.eq_zero_iff_mem.2 hm)).trans (map_zero φ)
    { mat := fun b => Matrix.of fun i j => f (b, i, j)
      left := fun b => sub_eq_zero.1 ((map_autRel e f b 0).symm.trans (h b 0))
      right := fun b => sub_eq_zero.1 ((map_autRel e f b 1).symm.trans (h b 1))
      mul := fun b => sub_eq_zero.1 ((map_autRel e f b 2).symm.trans (h b 2)) }
  invFun P := Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval fun t : Bool × Fin m × Fin m => P.mat t.1 t.2.1 t.2.2) (by
      suffices h : Ideal.span (autRelSet e) ≤ RingHom.ker (RingHomClass.toRingHom
        (MvPolynomial.aeval (R := A)
          fun t : Bool × Fin m × Fin m => P.mat t.1 t.2.1 t.2.2)) from fun a ha => h ha
      rw [Ideal.span_le]
      rintro _ ⟨⟨b, t, i, j⟩, rfl⟩
      have h1 := map_autRel e (fun t : Bool × Fin m × Fin m => P.mat t.1 t.2.1 t.2.2) b t
      have h2 : autVal e P.mat b t = 0 := by
        fin_cases t
        · exact sub_eq_zero.2 (P.left b)
        · exact sub_eq_zero.2 (P.right b)
        · exact sub_eq_zero.2 (P.mul b)
      exact congrFun (congrFun (h1.trans h2) i) j)
  left_inv φ := by
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun t => ?_)
    exact MvPolynomial.aeval_X _ t
  right_inv P := AutPair.ext (funext fun b => Matrix.ext fun i j =>
    MvPolynomial.aeval_X (R := A) (fun t : Bool × Fin m × Fin m => P.mat t.1 t.2.1 t.2.2)
      (b, i, j))

variable {N : Type*} [AddCommGroup N] [Module B N]

/-- If `N` is the image of the idempotent `e`, `π σ = 1` and `σ π = e`, the pairs of matrices are
the automorphisms of `N`. -/
def autPairToAut (e : Matrix (Fin m) (Fin m) A) (σ : N →ₗ[B] Fin m → B) (π : (Fin m → B) →ₗ[B] N)
    (h1 : ∀ x, π (σ x) = x) (h2 : ∀ v, σ (π v) = (e.map (algebraMap A B)).mulVec v) :
    AutPair B e ≃ (N ≃ₗ[B] N) :=
  have hinv : ∀ (P : AutPair B e) (b : Bool) (x : N),
      π ((P.mat b).mulVec (σ (π ((P.mat (!b)).mulVec (σ x))))) = x := fun P b x => by
    rw [h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, P.right, P.mul, ← h2, h1, h1]
  have hσ : ∀ x, (e.map (algebraMap A B)).mulVec (σ x) = σ x := fun x => by rw [← h2, h1]
  have hπ : ∀ v, π ((e.map (algebraMap A B)).mulVec v) = π v := fun v => by rw [← h2, h1]
  { toFun := fun P => LinearEquiv.ofLinearMap (π ∘ₗ Matrix.toLin' (P.mat true) ∘ₗ σ)
      (π ∘ₗ Matrix.toLin' (P.mat false) ∘ₗ σ)
      (LinearMap.ext fun x => hinv P true x) (LinearMap.ext fun x => hinv P false x)
    invFun := fun u =>
      { mat := fun b => LinearMap.toMatrix' (σ ∘ₗ (cond b u u.symm : N ≃ₗ[B] N).toLinearMap ∘ₗ π)
        left := fun b => by
          apply Matrix.mulVecLin_injective
          rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
          exact LinearMap.ext fun v => hσ _
        right := fun b => by
          apply Matrix.mulVecLin_injective
          rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
          exact LinearMap.ext fun v =>
            congrArg (fun z => σ ((cond b u u.symm : N ≃ₗ[B] N) z)) (hπ v)
        mul := fun b => by
          apply Matrix.mulVecLin_injective
          rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix', LinearMap.mulVecLin_toMatrix']
          refine LinearMap.ext fun v => Eq.trans ?_ (h2 v)
          change σ ((cond b u u.symm : N ≃ₗ[B] N)
            (π (σ ((cond (!b) u u.symm : N ≃ₗ[B] N) (π v))))) = σ (π v)
          rw [h1]
          cases b
          · exact congrArg σ (u.symm_apply_apply _)
          · exact congrArg σ (u.apply_symm_apply _) }
    left_inv := fun P => AutPair.ext (funext fun b => by
      apply Matrix.mulVecLin_injective
      rw [LinearMap.mulVecLin_toMatrix']
      refine LinearMap.ext fun v => ?_
      have key : ∀ b, σ (π ((P.mat b).mulVec (σ (π v)))) = (P.mat b).mulVec v := fun b => by
        rw [h2, h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, P.left, P.right]
      cases b
      · exact key false
      · exact key true)
    right_inv := fun u => LinearEquiv.ext fun x => by
      change π ((LinearMap.toMatrix' (σ ∘ₗ u.toLinearMap ∘ₗ π)).mulVec (σ x)) = u x
      rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
      change π (σ (u (π (σ x)))) = u x
      rw [h1, h1] }

variable (M : Type u) [AddCommGroup M] [Module A M]

/-- thSz9ZHDK9o-37247 (10:20:47) [prop] For `M` finitely generated and projective over `A`
(`S = Spec A`; for instance `M` locally free of rank `n`), the functor `B ↦ Aut_B(B ⊗_A M)` on the
`A`-algebras is representable by an `A`-algebra `C` of finite type: there are bijections
`Hom_A(C, B) ≃ Aut_B(B ⊗_A M)`, compatible with the homomorphisms `B → B'`. The structure of group
scheme on `Spec C` is the one defined by the groups `Aut_B(B ⊗_A M)`. The local isomorphism with
`GL_n` is `prop_37247_locally`. -/
@[buffalo "thSz9ZHDK9o-37247"]
theorem prop_37247_representable [Module.Finite A M] [Module.Projective A M] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (_ : Algebra.FiniteType A C)
      (Φ : ∀ (B : Type u) [CommRing B] [Algebra A B],
        (C →ₐ[A] B) ≃ ((B ⊗[A] M) ≃ₗ[B] (B ⊗[A] M))),
      ∀ (B B' : Type u) [CommRing B] [Algebra A B] [CommRing B'] [Algebra A B'] (h : B →ₐ[A] B')
        (φ : C →ₐ[A] B) (x : M),
        Φ B' (h.comp φ) (1 ⊗ₜ x) = h.toLinearMap.rTensor M (Φ B φ (1 ⊗ₜ x)) := by
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' A M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let e : Matrix (Fin m) (Fin m) A := LinearMap.toMatrix' (s ∘ₗ p)
  let ε : ∀ (B : Type u) [CommRing B] [Algebra A B], (B ⊗[A] (Fin m → A)) ≃ₗ[B] (Fin m → B) :=
    fun B _ _ => TensorProduct.piScalarRight A B B (Fin m)
  have hε : ∀ (B : Type u) [CommRing B] [Algebra A B] (b : B) (v : Fin m → A),
      ε B (b ⊗ₜ v) = fun i => v i • b := by
    intro B _ _ b v
    refine (TensorProduct.piScalarRight_apply A B B (Fin m) _).trans ?_
    exact TensorProduct.piScalarRightHom_tmul A B B (Fin m) b v
  let σ : ∀ (B : Type u) [CommRing B] [Algebra A B], (B ⊗[A] M) →ₗ[B] (Fin m → B) :=
    fun B _ _ => (ε B).toLinearMap ∘ₗ s.baseChange B
  let π : ∀ (B : Type u) [CommRing B] [Algebra A B], (Fin m → B) →ₗ[B] (B ⊗[A] M) :=
    fun B _ _ => p.baseChange B ∘ₗ (ε B).symm.toLinearMap
  have h1 : ∀ (B : Type u) [CommRing B] [Algebra A B] x, π B (σ B x) = x := by
    intro B _ _ x
    change p.baseChange B ((ε B).symm ((ε B) (s.baseChange B x))) = x
    rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hs,
      LinearMap.baseChange_id, LinearMap.id_apply]
  have hσ : ∀ (B : Type u) [CommRing B] [Algebra A B] (b : B) (x : M),
      σ B (b ⊗ₜ x) = fun i => s x i • b := fun B _ _ b x => hε B b (s x)
  have hπ : ∀ (B : Type u) [CommRing B] [Algebra A B] (i : Fin m),
      π B (Pi.single i 1) = 1 ⊗ₜ p (Pi.single i 1) := by
    intro B _ _ i
    have h3 : (ε B).symm (Pi.single i 1) = 1 ⊗ₜ Pi.single i 1 := by
      rw [LinearEquiv.symm_apply_eq, hε]
      ext j
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same, Pi.single_eq_same, one_smul]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, zero_smul]
    exact congrArg (p.baseChange B) h3
  have h2 : ∀ (B : Type u) [CommRing B] [Algebra A B] v,
      σ B (π B v) = (e.map (algebraMap A B)).mulVec v := by
    intro B _ _ v
    have h3 : σ B ∘ₗ π B = Matrix.toLin' (e.map (algebraMap A B)) := by
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      change σ B (π B (Pi.single i 1)) =
        Matrix.toLin' (e.map (algebraMap A B)) (Pi.single i 1)
      rw [hπ, hσ, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      ext j
      change s (p (Pi.single i 1)) j • (1 : B) = algebraMap A B (e j i)
      have he : e j i = s (p (Pi.single i 1)) j := LinearMap.toMatrix'_apply _ _ _
      rw [he, Algebra.algebraMap_eq_smul_one]
    exact LinearMap.congr_fun h3 v
  refine ⟨AutAlgebra e, inferInstance, inferInstance, inferInstance,
    fun B _ _ => (autPairEquiv e).trans (autPairToAut e (σ B) (π B) (h1 B) (h2 B)), ?_⟩
  intro B B' _ _ _ _ h φ x
  have h3 : ∀ v : Fin m → B, h.toLinearMap.rTensor M (π B v) = π B' fun i => h (v i) := by
    intro v
    have hv' : (fun i => h (v i)) = ∑ i, h (v i) • (Pi.single i 1 : Fin m → B') :=
      pi_eq_sum_univ' _
    rw [hv', map_sum]
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : π B (v i • Pi.single i 1) = v i ⊗ₜ p (Pi.single i 1) := by
      rw [map_smul, hπ, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have e2 : π B' (h (v i) • Pi.single i 1) = h (v i) ⊗ₜ p (Pi.single i 1) := by
      rw [map_smul, hπ, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (congrArg (h.toLinearMap.rTensor M) e1).trans e2.symm
  refine Eq.trans ?_ (h3 _).symm
  change π B' (((autPairEquiv e (h.comp φ)).mat true).mulVec (σ B' (1 ⊗ₜ x))) = _
  refine congrArg (π B') (funext fun i => ?_)
  change _ = h (((autPairEquiv e φ).mat true).mulVec (σ B (1 ⊗ₜ x)) i)
  rw [hσ, hσ]
  let g : Fin m → B := fun j => ((autPairEquiv e φ).mat true) i j * (s x j • (1 : B))
  let g' : Fin m → B' := fun j => ((autPairEquiv e (h.comp φ)).mat true) i j * (s x j • (1 : B'))
  have e4 : h (Finset.univ.sum g) = Finset.univ.sum fun j => h (g j) := map_sum h g Finset.univ
  suffices e5 : Finset.univ.sum g' = Finset.univ.sum fun j => h (g j) from e5.trans e4.symm
  refine Finset.sum_congr rfl fun j _ => ?_
  have e3 : h (s x j • (1 : B)) = s x j • (1 : B') :=
    (map_smul h _ _).trans (congrArg (fun z : B' => s x j • z) (map_one h))
  exact ((map_mul h _ _).trans
    (congrArg (fun z : B' => h (((autPairEquiv e φ).mat true) i j) * z) e3)).symm

/-- thSz9ZHDK9o-37247 (10:20:47) [prop] (locally `GL_n`) Where `M` is free of rank `n`, i.e. if
`M_f` has a basis with `n` elements over `A_f`, the group `Aut_B(B ⊗_A M)` is isomorphic to
`GL_n(B)`, for every algebra `B` over `A_f`; the isomorphism is given by the matrix of an
automorphism in the basis of `B ⊗_A M` deduced from that of `M_f`. -/
@[buffalo "thSz9ZHDK9o-37247"]
theorem prop_37247_locally (n : ℕ) (f : A)
    (b : Module.Basis (Fin n) (Localization.Away f) (Localization.Away f ⊗[A] M)) (B : Type u)
    [CommRing B] [Algebra A B] [Algebra (Localization.Away f) B]
    [IsScalarTower A (Localization.Away f) B] :
    ∃ (b' : Module.Basis (Fin n) B (B ⊗[A] M))
      (Ψ : ((B ⊗[A] M) ≃ₗ[B] (B ⊗[A] M)) ≃* Matrix.GeneralLinearGroup (Fin n) B),
      (∀ i, b' i = AlgebraTensorModule.cancelBaseChange A (Localization.Away f) B B M
        (1 ⊗ₜ b i)) ∧
      ∀ u, (Ψ u).val = LinearMap.toMatrix b' b' u.toLinearMap := by
  let b' : Module.Basis (Fin n) B (B ⊗[A] M) :=
    (b.baseChange B).map (AlgebraTensorModule.cancelBaseChange A (Localization.Away f) B B M)
  let t := LinearMap.toMatrixAlgEquiv b'
  refine ⟨b', (LinearMap.GeneralLinearGroup.generalLinearEquiv B _).symm.trans
    (Units.mapEquiv t.toMulEquiv), fun i => ?_, fun _ => rfl⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]

end AutScheme

end

end Buffalo.AG.Part05
