/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02q
public import Mathlib.Algebra.QuadraticAlgebra.AlgHom
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 02 (y): the dual of a non-commutative finite group

Entry `_lTf_L0yvrU-31792` of `docs/buffalo-groupes/index.tex`.

For `G = Spec A` finite and locally free over `k`, with dual algebra `H = A^∨`, the functor `D(G)`
of the characters of `G` is represented by the spectrum of `H^ab`, the quotient of `H` by the
relations `ab = ba`. We give a group `G` for which `H^ab` is not locally free, for example over `ℤ`.

It is the group of the triples `(c, s, z)`, with `c² = c`, `s² = s` and `z² = 1`, with the product
`(c, s, z)(c', s', z') = (c + c' - 2cc', s + s' - 2ss', (-1)^{s c'} z z')`, where `(-1)^{s c'}`
stands for `1 - 2 s c'`: a central extension of `(ℤ/2)²` by `μ₂`. Where `2` is invertible it is a
form of the dihedral group of order `8` and has `4` characters; modulo `2` it is commutative and has
`8`. So the rank of `H^ab` jumps, and `H^ab` has `2`-torsion: the commutator, in `H`, of two points
of `G` is twice a linear form whose class in `H^ab` is not zero, since evaluation at `z` is a
character of `G` modulo `2`.

## Main results

* `abDualPointsEquiv`: `D(G) = Spec H^ab`.
* `HeisAlg`: the Hopf algebra of the group, free of rank `8` (`finrank_heisAlg`), not commutative as
  a group (`heisAlg_not_commutative`).
* `not_flat_abDual`, `not_projective_abDual`: `H^ab` is not flat over `k` if `2` is neither
  invertible nor a zero divisor in `k`.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public noncomputable section

namespace Buffalo.Groupes.Part02

open TensorProduct LinearMap WithConv

universe u v

/-- The algebra `k[c, s, z]/(c² - c, s² - s, z² - 1)`, algebra of the group of the triples
`(c, s, z)`. -/
def HeisAlg (k : Type u) [CommRing k] : Type u :=
  QuadraticAlgebra k 0 1 ⊗[k] (QuadraticAlgebra k 0 1 ⊗[k] QuadraticAlgebra k 1 0)

namespace HeisAlg

variable (k : Type u) [CommRing k]

instance : CommRing (HeisAlg k) := inferInstanceAs (CommRing (_ ⊗[k] (_ ⊗[k] _)))
instance : Algebra k (HeisAlg k) := inferInstanceAs (Algebra k (_ ⊗[k] (_ ⊗[k] _)))
instance : Module.Free k (HeisAlg k) := inferInstanceAs (Module.Free k (_ ⊗[k] (_ ⊗[k] _)))
instance : Module.Finite k (HeisAlg k) := inferInstanceAs (Module.Finite k (_ ⊗[k] (_ ⊗[k] _)))

/-- The coordinate `c`, with values `0` and `1`. -/
def c : HeisAlg k := (.omega : QuadraticAlgebra k 0 1) ⊗ₜ 1

/-- The coordinate `s`, with values `0` and `1`. -/
def s : HeisAlg k := (1 : QuadraticAlgebra k 0 1) ⊗ₜ ((.omega : QuadraticAlgebra k 0 1) ⊗ₜ 1)

/-- The coordinate `z`, a square root of `1`. -/
def z : HeisAlg k := (1 : QuadraticAlgebra k 0 1) ⊗ₜ
  ((1 : QuadraticAlgebra k 0 1) ⊗ₜ (.omega : QuadraticAlgebra k 1 0))

theorem c_mul_c : c k * c k = c k := by
  refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_
  rw [QuadraticAlgebra.omega_mul_omega_eq_add, zero_smul, one_smul, zero_add, mul_one]
  rfl

theorem s_mul_s : s k * s k = s k := by
  refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, QuadraticAlgebra.omega_mul_omega_eq_add, zero_smul,
    one_smul, zero_add, mul_one, mul_one]
  rfl

theorem z_mul_z : z k * z k = 1 := by
  refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, QuadraticAlgebra.omega_mul_omega_eq_add, zero_smul,
    one_smul, add_zero, mul_one]
  rfl

variable {k} {B : Type v} [CommRing B] [Algebra k B]

/-- The points of the scheme: a homomorphism is given by the values of `c`, `s`, `z`. -/
def lift (c' s' z' : B) (hc : c' * c' = c') (hs : s' * s' = s') (hz : z' * z' = 1) :
    HeisAlg k →ₐ[k] B :=
  Algebra.TensorProduct.productMap (QuadraticAlgebra.lift ⟨c', by simp [hc]⟩)
    (Algebra.TensorProduct.productMap (QuadraticAlgebra.lift ⟨s', by simp [hs]⟩)
      (QuadraticAlgebra.lift ⟨z', by simp [hz]⟩))

section
variable (c' s' z' : B) (hc : c' * c' = c') (hs : s' * s' = s') (hz : z' * z' = 1)

@[simp] theorem lift_c : lift (k := k) c' s' z' hc hs hz (c k) = c' :=
  (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans (by simp)
@[simp] theorem lift_s : lift (k := k) c' s' z' hc hs hz (s k) = s' :=
  (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
    (by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])
@[simp] theorem lift_z : lift (k := k) c' s' z' hc hs hz (z k) = z' :=
  (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
    (by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])
end

theorem hom_ext {f g : HeisAlg k →ₐ[k] B} (hc : f (c k) = g (c k)) (hs : f (s k) = g (s k))
    (hz : f (z k) = g (z k)) : f = g := by
  refine Algebra.TensorProduct.ext (QuadraticAlgebra.algHom_ext hc)
    (Algebra.TensorProduct.ext (QuadraticAlgebra.algHom_ext hs) (QuadraticAlgebra.algHom_ext hz))

/-- The product of two points: `(c, s, z)(c', s', z') = (c + c', s + s', (-1)^{s c'} z z')`. -/
def mulPt (P Q : HeisAlg k →ₐ[k] B) : HeisAlg k →ₐ[k] B :=
  lift (P (c k) + Q (c k) - 2 * P (c k) * Q (c k)) (P (s k) + Q (s k) - 2 * P (s k) * Q (s k))
    (P (z k) * Q (z k) * (1 - 2 * P (s k) * Q (c k)))
    (by
      have h₁ : P (c k) * P (c k) = P (c k) := by rw [← map_mul, c_mul_c]
      have h₂ : Q (c k) * Q (c k) = Q (c k) := by rw [← map_mul, c_mul_c]
      grobner)
    (by
      have h₁ : P (s k) * P (s k) = P (s k) := by rw [← map_mul, s_mul_s]
      have h₂ : Q (s k) * Q (s k) = Q (s k) := by rw [← map_mul, s_mul_s]
      grobner)
    (by
      have h₁ : P (z k) * P (z k) = 1 := by rw [← map_mul, z_mul_z, map_one]
      have h₂ : Q (z k) * Q (z k) = 1 := by rw [← map_mul, z_mul_z, map_one]
      have h₃ : P (s k) * P (s k) = P (s k) := by rw [← map_mul, s_mul_s]
      have h₄ : Q (c k) * Q (c k) = Q (c k) := by rw [← map_mul, c_mul_c]
      grobner)

theorem mulPt_assoc (P Q T : HeisAlg k →ₐ[k] B) :
    mulPt (mulPt P Q) T = mulPt P (mulPt Q T) := by
  have h₁ : P (s k) * P (s k) = P (s k) := by rw [← map_mul, s_mul_s]
  have h₂ : T (c k) * T (c k) = T (c k) := by rw [← map_mul, c_mul_c]
  refine hom_ext ?_ ?_ ?_
  · simp only [mulPt, lift_c]; ring
  · simp only [mulPt, lift_s]; ring
  · simp only [mulPt, lift_c, lift_s, lift_z]
    grobner

/-- The neutral point `(0, 0, 1)`. -/
def onePt : HeisAlg k →ₐ[k] B := lift 0 0 1 (by simp) (by simp) (by simp)

theorem onePt_mulPt (P : HeisAlg k →ₐ[k] B) : mulPt onePt P = P := by
  refine hom_ext ?_ ?_ ?_ <;> simp [mulPt, onePt]

theorem mulPt_onePt (P : HeisAlg k →ₐ[k] B) : mulPt P onePt = P := by
  refine hom_ext ?_ ?_ ?_ <;> simp [mulPt, onePt]

/-- The inverse of a point. -/
def invPt (P : HeisAlg k →ₐ[k] B) : HeisAlg k →ₐ[k] B :=
  lift (P (c k)) (P (s k)) (P (z k) * (1 - 2 * P (s k) * P (c k)))
    (by rw [← map_mul, c_mul_c]) (by rw [← map_mul, s_mul_s])
    (by
      have h₁ : P (z k) * P (z k) = 1 := by rw [← map_mul, z_mul_z, map_one]
      have h₃ : P (s k) * P (s k) = P (s k) := by rw [← map_mul, s_mul_s]
      have h₄ : P (c k) * P (c k) = P (c k) := by rw [← map_mul, c_mul_c]
      grobner)

theorem invPt_mulPt (P : HeisAlg k →ₐ[k] B) : mulPt (invPt P) P = onePt := by
  have h₁ : P (z k) * P (z k) = 1 := by rw [← map_mul, z_mul_z, map_one]
  have h₃ : P (s k) * P (s k) = P (s k) := by rw [← map_mul, s_mul_s]
  have h₄ : P (c k) * P (c k) = P (c k) := by rw [← map_mul, c_mul_c]
  refine hom_ext ?_ ?_ ?_ <;> simp only [mulPt, onePt, invPt, lift_c, lift_s, lift_z] <;> grobner

theorem mulPt_invPt (P : HeisAlg k →ₐ[k] B) : mulPt P (invPt P) = onePt := by
  have h₁ : P (z k) * P (z k) = 1 := by rw [← map_mul, z_mul_z, map_one]
  have h₃ : P (s k) * P (s k) = P (s k) := by rw [← map_mul, s_mul_s]
  have h₄ : P (c k) * P (c k) = P (c k) := by rw [← map_mul, c_mul_c]
  refine hom_ext ?_ ?_ ?_ <;> simp only [mulPt, onePt, invPt, lift_c, lift_s, lift_z] <;> grobner

theorem comp_mulPt {B' : Type*} [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B')
    (P Q : HeisAlg k →ₐ[k] B) : f.comp (mulPt P Q) = mulPt (f.comp P) (f.comp Q) := by
  refine hom_ext ?_ ?_ ?_ <;> simp [mulPt, map_ofNat]

theorem comp_onePt {B' : Type*} [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B') :
    f.comp (onePt : HeisAlg k →ₐ[k] B) = onePt := by
  refine hom_ext ?_ ?_ ?_ <;> simp [onePt]

variable (k) in
/-- The comultiplication: the product of the two projections. -/
def Δ : HeisAlg k →ₐ[k] HeisAlg k ⊗[k] HeisAlg k :=
  mulPt Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight

theorem lift_comp_Δ (P Q : HeisAlg k →ₐ[k] B) :
    (Algebra.TensorProduct.lift P Q fun _ _ => Commute.all _ _).comp (Δ k) = mulPt P Q := by
  rw [Δ, comp_mulPt, Algebra.TensorProduct.lift_comp_includeLeft]
  congr 1
  ext x
  simp

theorem map_eq {B₁ B₂ : Type*} [CommRing B₁] [Algebra k B₁] [CommRing B₂] [Algebra k B₂]
    (P : HeisAlg k →ₐ[k] B₁) (Q : HeisAlg k →ₐ[k] B₂) :
    (Algebra.TensorProduct.map P Q).comp (Δ k) =
      mulPt (Algebra.TensorProduct.includeLeft.comp P)
        (Algebra.TensorProduct.includeRight.comp Q) := by
  rw [Δ, comp_mulPt]
  congr 1 <;> · ext x; simp

/-- The bialgebra structure of `HeisAlg k`. -/
instance : Bialgebra k (HeisAlg k) :=
  Bialgebra.ofAlgHom (Δ k) onePt
    (by
      rw [map_eq, map_eq, comp_mulPt]
      conv_lhs => rw [Δ]
      conv_rhs => rw [Δ]
      rw [comp_mulPt, comp_mulPt, comp_mulPt, mulPt_assoc]
      congr 1)
    (by
      rw [map_eq, comp_onePt, onePt_mulPt]
      ext x; simp)
    (by
      rw [map_eq, comp_onePt, mulPt_onePt]
      ext x; simp)

/-- The group `Spec (HeisAlg k)`: the antipode is the inverse. -/
instance : HopfAlgebra k (HeisAlg k) :=
  HopfAlgebra.ofAlgHom (invPt (.id k _))
    ((lift_comp_Δ _ _).trans ((invPt_mulPt _).trans (comp_onePt _).symm))
    ((lift_comp_Δ _ _).trans ((mulPt_invPt _).trans (comp_onePt _).symm))

theorem comul_eq_Δ (x : HeisAlg k) : Coalgebra.comul (R := k) x = Δ k x := rfl

/-- The comultiplication on the coordinate `z`. -/
theorem comul_z : Coalgebra.comul (R := k) (z k) =
    z k ⊗ₜ[k] z k - (2 : k) • ((z k * s k) ⊗ₜ[k] (z k * c k)) := by
  have h : Δ k (z k) = (z k ⊗ₜ[k] (1 : HeisAlg k)) * ((1 : HeisAlg k) ⊗ₜ[k] z k) *
      (1 - 2 * (s k ⊗ₜ[k] (1 : HeisAlg k)) * ((1 : HeisAlg k) ⊗ₜ[k] c k)) := by
    rw [Δ, mulPt, lift_z]
    rfl
  rw [comul_eq_Δ, h, mul_assoc 2, mul_sub, mul_one, mul_left_comm _ (2 : HeisAlg k ⊗[k] HeisAlg k),
    Algebra.smul_def, map_ofNat]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem counit_z : Coalgebra.counit (R := k) (z k) = 1 := by
  change (onePt : HeisAlg k →ₐ[k] k) (z k) = 1
  simp [onePt]

variable (k) in
/-- The point `(0, 1, 1)` of the group. -/
def ptS : HeisAlg k →ₐ[k] k := lift 0 1 1 (by simp) (by simp) (by simp)

variable (k) in
/-- The point `(1, 0, 1)` of the group. -/
def ptC : HeisAlg k →ₐ[k] k := lift 1 0 1 (by simp) (by simp) (by simp)

variable (k) in
/-- The restriction of the functions to the subscheme `c = s = 1`. -/
def fibre : HeisAlg k →ₐ[k] QuadraticAlgebra k 1 0 :=
  lift 1 1 .omega (by simp) (by simp) (by simp [QuadraticAlgebra.omega_mul_omega_eq_add])

variable (k) in
/-- The linear form `f ↦ f₁`, for `f = f₀ + f₁ z` on the subscheme `c = s = 1`. -/
def torsionForm : Module.Dual k (HeisAlg k) :=
  (QuadraticAlgebra.imₗ (1 : k) 0) ∘ₗ (fibre k).toLinearMap

/-- The points `ptS` and `ptC` do not commute. -/
theorem mulPt_ptS_ptC (x : HeisAlg k) :
    mulPt (ptS k) (ptC k) x - mulPt (ptC k) (ptS k) x = -(2 * torsionForm k x) := by
  have key : ∀ (e : k) (he : e * e = 1), lift (k := k) (1 : k) 1 e (by simp) (by simp) he =
      (QuadraticAlgebra.lift (R := k) (a := 1) (b := 0) ⟨e, by simp [he]⟩).comp (fibre k) := by
    intro e he
    refine hom_ext ?_ ?_ ?_ <;> simp [fibre, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have h₁ : mulPt (ptS k) (ptC k) = lift (k := k) (1 : k) 1 (-1) (by simp) (by simp) (by simp) := by
    refine hom_ext ?_ ?_ ?_ <;> simp [mulPt, ptS, ptC]
    norm_num
  have h₂ : mulPt (ptC k) (ptS k) = lift (k := k) (1 : k) 1 1 (by simp) (by simp) (by simp) := by
    refine hom_ext ?_ ?_ ?_ <;> simp [mulPt, ptS, ptC]
  have h₃ : ∀ (e : k) (he : e * e = 1) (y : QuadraticAlgebra k 1 0),
      QuadraticAlgebra.lift (R := k) (a := 1) (b := 0) ⟨e, by simp [he]⟩ y =
        y.re + y.im * e := by
    intro e he y
    simp
  have h₄ : torsionForm k x = (fibre k x).im := rfl
  rw [h₁, h₂, key _ (by simp), key _ (by simp), AlgHom.comp_apply, AlgHom.comp_apply,
    h₃ _ (by simp), h₃ _ (by simp), h₄]
  ring

end HeisAlg

open HeisAlg TauCeti

variable (k : Type u) [CommRing k]

/-- The value at `z` modulo `2`, a character of the group modulo `2`. -/
def evZ : ConvolutionDual k (HeisAlg k) →ₐ[k] k ⧸ Ideal.span {(2 : k)} :=
  AlgHom.ofLinearMap ((Ideal.Quotient.mkₐ k (Ideal.span {(2 : k)})).toLinearMap ∘ₗ evAt (z k))
    (by
      change Ideal.Quotient.mk _ (evAt (z k) 1) = 1
      have : evAt (z k) (1 : ConvolutionDual k (HeisAlg k)) = 1 := by
        change algebraMap k k (Coalgebra.counit (R := k) (z k)) = 1
        rw [counit_z, map_one]
      rw [this, map_one])
    (fun u v => by
      change Ideal.Quotient.mk _ (evAt (z k) (u * v)) =
        Ideal.Quotient.mk _ (evAt (z k) u) * Ideal.Quotient.mk _ (evAt (z k) v)
      rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-(u.ofConv (z k * s k) * v.ofConv (z k * c k)), ?_⟩
      change LinearMap.mul' k k (TensorProduct.map u.ofConv v.ofConv
        (Coalgebra.comul (R := k) (z k))) - u.ofConv (z k) * v.ofConv (z k) = _
      rw [comul_z, map_sub, map_smul, map_sub, map_smul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply, smul_eq_mul]
      ring)

/-- The commutator of the two points is `-2` times the form `torsionForm`. -/
theorem commutator_eq : (toConv (ptS k).toLinearMap * toConv (ptC k).toLinearMap -
      toConv (ptC k).toLinearMap * toConv (ptS k).toLinearMap : ConvolutionDual k (HeisAlg k)) =
    -((2 : k) • toConv (torsionForm k)) := by
  have h : ∀ P Q : HeisAlg k →ₐ[k] k, (toConv P.toLinearMap * toConv Q.toLinearMap :
      ConvolutionDual k (HeisAlg k)) = toConv (mulPt P Q).toLinearMap := by
    intro P Q
    refine WithConv.ext (LinearMap.ext fun x => ?_)
    refine Eq.trans ?_ (congrArg (fun f => f x) (lift_comp_Δ P Q))
    change LinearMap.mul' k k (TensorProduct.map P.toLinearMap Q.toLinearMap (Δ k x)) =
      Algebra.TensorProduct.lift P Q (fun _ _ => Commute.all _ _) (Δ k x)
    generalize Δ k x = y
    induction y using TensorProduct.inductionOn with
    | tmul a b => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  rw [h, h]
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  exact mulPt_ptS_ptC x

/-- The algebra `H^ab`. -/
abbrev AbDual (A : Type u) [CommRing A] [Bialgebra k A] [Module.Finite k A]
    [Module.Projective k A] : Type u :=
  RingQuot (fun x y : ConvolutionDual k A => ∃ a b, x = a * b ∧ y = b * a)

/-- _lTf_L0yvrU-31792 (8:49:52) [prop] For `G = Spec A` finite and locally free over `k`, not
supposed commutative, `D(G)` is represented by the spectrum of `H^ab`, for `H = A^∨`: the
characters of `G` over a `k`-algebra `R`, that is, the group-like elements of `R ⊗ A`, are the
homomorphisms `H^ab → R`. -/
@[buffalo "_lTf_L0yvrU-31792"]
def abDualPointsEquiv (A : Type u) [CommRing A] [Bialgebra k A] [Module.Finite k A]
    [Module.Projective k A] (R : Type u) [CommRing R] [Algebra k R] :
    GroupLike R (R ⊗[k] A) ≃ (AbDual k A →ₐ[k] R) :=
  (dualPointsEquiv R).trans (abelianizationEquiv (ConvolutionDual k A) R)

/-- The class of `torsionForm` in `H^ab` is killed by `2`. -/
theorem two_smul_torsion : (2 : k) • (RingQuot.mkAlgHom k
    (fun x y : ConvolutionDual k (HeisAlg k) => ∃ a b, x = a * b ∧ y = b * a)
      (toConv (torsionForm k))) = 0 := by
  rw [← map_smul, ← neg_eq_zero, ← map_neg, ← commutator_eq, map_sub, sub_eq_zero]
  exact RingQuot.mkAlgHom_rel k ⟨_, _, rfl, rfl⟩

/-- The class of `torsionForm` in `H^ab` is not zero if `2` is not invertible. -/
theorem torsion_ne_zero (h2 : ¬ IsUnit (2 : k)) : RingQuot.mkAlgHom k
    (fun x y : ConvolutionDual k (HeisAlg k) => ∃ a b, x = a * b ∧ y = b * a)
      (toConv (torsionForm k)) ≠ 0 := by
  intro h
  have h₁ := congrArg (RingQuot.liftAlgHom k ⟨evZ k, fun x y ⟨a, b, hx, hy⟩ => by
    rw [hx, hy, map_mul, map_mul, mul_comm]⟩) h
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, map_zero] at h₁
  have h₂ : evZ k (toConv (torsionForm k)) = Ideal.Quotient.mk _ (torsionForm k (z k)) := rfl
  have h₃ : torsionForm k (z k) = 1 := by
    change (fibre k (z k)).im = 1
    simp [fibre]
  rw [h₂, h₃, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h₁
  exact h2 (isUnit_of_dvd_one h₁)

/-- _lTf_L0yvrU-31792 (8:49:52) [prop] The algebra `H^ab` **is not necessarily locally free**: if
`2` is neither a zero divisor nor invertible in `k` (for instance `k = ℤ`), the group
`G = Spec (HeisAlg k)`, finite and free of rank `8`, has a dual algebra `H` such that `H^ab` is not
even flat over `k`. -/
@[buffalo "_lTf_L0yvrU-31792"]
theorem not_flat_abDual (h2 : ¬ IsUnit (2 : k)) (h2' : (2 : k) ∈ nonZeroDivisors k) :
    ¬ Module.Flat k (AbDual k (HeisAlg k)) := by
  intro hflat
  refine torsion_ne_zero k h2 ?_
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors h2' (M := AbDual k (HeisAlg k))
  refine h ?_
  change (2 : k) • _ = (2 : k) • _
  rw [two_smul_torsion, smul_zero]

/-- In particular `H^ab` is not locally free over `k`. -/
theorem not_projective_abDual (h2 : ¬ IsUnit (2 : k)) (h2' : (2 : k) ∈ nonZeroDivisors k) :
    ¬ Module.Projective k (AbDual k (HeisAlg k)) := fun _ =>
  not_flat_abDual k h2 h2' Module.Flat.of_projective

/-- The hypotheses hold for `k = ℤ`. -/
example : ¬ IsUnit (2 : ℤ) ∧ (2 : ℤ) ∈ nonZeroDivisors ℤ := ⟨by decide, by simp⟩

/-- The group `Spec (HeisAlg k)` is of rank `8`. -/
theorem finrank_heisAlg [Nontrivial k] : Module.finrank k (HeisAlg k) = 8 := by
  change Module.finrank k (_ ⊗[k] (_ ⊗[k] _)) = 8
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct,
    QuadraticAlgebra.finrank_eq_two, QuadraticAlgebra.finrank_eq_two]

/-- The group `Spec (HeisAlg k)` is not commutative if `2 ≠ 0` in `k`: two of its points over `k` do
not commute. -/
theorem heisAlg_not_commutative (h2 : (2 : k) ≠ 0) :
    toConv (ptS k) * toConv (ptC k) ≠ toConv (ptC k) * toConv (ptS k) := by
  have h : ∀ P Q : HeisAlg k →ₐ[k] k, (toConv P * toConv Q).ofConv = mulPt P Q := by
    intro P Q
    refine Eq.trans ?_ (lift_comp_Δ P Q)
    ext x
    rw [AlgHom.convMul_apply]
    rfl
  intro h'
  have h₁ := mulPt_ptS_ptC (z k)
  rw [← h, ← h, h', sub_self] at h₁
  have h₃ : torsionForm k (z k) = 1 := by
    change (fibre k (z k)).im = 1
    simp [fibre]
  rw [h₃, mul_one, zero_eq_neg] at h₁
  exact h2 h₁

end Buffalo.Groupes.Part02
