/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.NumberTheory.Folder140_4OpenUnits
public import Mathlib.NumberTheory.Padics.AddChar
import Grothendieck.Attr

/-!
# Folder 140-4, pages 198 and 199: loops act by quasi-unipotent elements

A profinite group `M` contains a loop subgroup `L ≃ Ẑ`; its normaliser acts on `L` by a cyclotomic
character with values in `Ẑ^*`, and page 198 supposes that the image of this character is open. Then
every homomorphism `u` from `M` to `G(K)`, `G` an affine group scheme of finite type over a field
`K`, is quasi-unipotent on `L`: (21) `L` has an open subgroup `L'` such that `u(L')` consists of
unipotent elements; (22) a power of `u(ℓ)`, `ℓ` a generator of `L`, is unipotent. The page refers
to « standard » arguments; the proof here is ours. As on the page, `K` is any field
(« de car. 0 » is struck out there), and `u` is not supposed continuous.

`G` is a closed subgroup of some `GL_n`, and an element of `G(K)` is unipotent when it is so in
`GL_n(K)`: the theorems are stated for `GL_n`.

## Main results

* `scaling`: the subgroup of `Ẑ^*` by which the elements of `M` act on `L`, the image of the
  cyclotomic character;
* `exists_unipotent`: (21), and `quasiUnipotent_generator`: (22), when this subgroup is open;
* `exists_of_nontrivial_fails`: condition (19), that every open subgroup of the normaliser of `L`
  acts non-trivially on `L`, which page 198 deduces from the hypothesis and from which it deduces
  (21), does not suffice for (21).

## References

* A. Grothendieck, cote 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 197–199,
  facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4QuasiUnipotent

open Folder140_3 (ZHat)
open Folder140_3.ZHat Matrix

/-! ## Commutative algebras of finite dimension -/

section Algebra

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B] [FiniteDimensional K B]

/-- In a commutative algebra of finite dimension over `K`, an element killed by all the
homomorphisms to an algebraic closure of `K` is nilpotent. -/
lemma isNilpotent_of_forall_algHom {b : B}
    (h : ∀ ψ : B →ₐ[K] AlgebraicClosure K, ψ b = 0) : IsNilpotent b := by
  have : IsArtinianRing B := IsArtinianRing.of_finite K B
  rw [nilpotent_iff_mem_prime]
  intro P hP
  have : P.IsMaximal := inferInstance
  let _ : Field (B ⧸ P) := Ideal.Quotient.field P
  let ψ : B ⧸ P →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have h1 : ψ (Ideal.Quotient.mk P b) = 0 := h (ψ.comp (Ideal.Quotient.mkₐ K P))
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff ψ ψ.toRingHom.injective).1 h1)

lemma bijective_of_injective (c : B →ₐ[K] B) (hc : Function.Injective c) : Function.Bijective c :=
  ⟨hc, LinearMap.surjective_of_injective (f := c.toLinearMap) hc⟩

variable (K B) in
/-- A number `N ≥ 1` such that the `N`-th power of every automorphism of `B` over `K` fixes the
homomorphisms from `B` to an algebraic closure of `K`. -/
lemma exists_pow_fixes : ∃ N : ℕ, 0 < N ∧ ∀ (c : B ≃ₐ[K] B) (ψ : B →ₐ[K] AlgebraicClosure K)
    (b : B), ψ ((c ^ N) b) = ψ b := by
  have : Finite (Equiv.Perm (B →ₐ[K] AlgebraicClosure K)) := inferInstance
  refine ⟨Nat.card (Equiv.Perm (B →ₐ[K] AlgebraicClosure K)), Nat.card_pos, fun c ψ b => ?_⟩
  set N := Nat.card (Equiv.Perm (B →ₐ[K] AlgebraicClosure K))
  let s : Equiv.Perm (B →ₐ[K] AlgebraicClosure K) := c.arrowCongr AlgEquiv.refl
  have h1 : ∀ (k : ℕ) (b : B), (s ^ k) ψ ((c ^ k) b) = ψ b := by
    intro k
    induction k with
    | zero => exact fun b => rfl
    | succ k ih =>
      intro b
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, AlgEquiv.mul_apply]
      change (s ^ k) ψ (c.symm (c ((c ^ k) b))) = _
      rw [AlgEquiv.symm_apply_apply, ih]
  have h2 := h1 N b
  rwa [show s ^ N = 1 from pow_card_eq_one', Equiv.Perm.one_apply] at h2

end Algebra

/-! ## The theorem of page 199 -/

section Main

variable {M : Type*} [Group M] (e : Multiplicative ZHat →* M)

/-- The units `a` of `Ẑ` such that some element of `M` acts on the loop subgroup `L`, the image of
`e`, by `x ↦ ax`: the image in `Ẑ^*` of the cyclotomic character of the normaliser of `L`. -/
def scaling : Subgroup ZHatˣ where
  carrier := {a | ∃ y : M, ∀ x : ZHat, y * e (.ofAdd x) * y⁻¹ = e (.ofAdd (a * x))}
  one_mem' := ⟨1, fun x => by rw [one_mul, inv_one, mul_one, Units.val_one, one_mul]⟩
  mul_mem' := by
    rintro a b ⟨y, hy⟩ ⟨z, hz⟩
    refine ⟨y * z, fun x => ?_⟩
    rw [Units.val_mul, mul_assoc (a : ZHat), ← hy, ← hz]
    group
  inv_mem' := by
    rintro a ⟨y, hy⟩
    refine ⟨y⁻¹, fun x => ?_⟩
    have h := hy ((a⁻¹ : ZHatˣ) * x)
    rw [Units.mul_inv_cancel_left] at h
    rw [← h]
    group

variable {e} {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Page 199, (21): if the image of the cyclotomic character is open in `Ẑ^*`, then for every
homomorphism `u` from `M` to `GL_n(K)`, the loop subgroup `L ≃ Ẑ` has an open subgroup `mL`,
`m ≥ 1`, whose image by `u` consists of unipotent matrices. -/
@[montpellier "140-4, 199"]
theorem exists_unipotent (hH : IsOpen (scaling e : Set ZHatˣ)) (u : M →* GL n K) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : ZHat, IsNilpotent ((u (e (.ofAdd (m * x)))).val - 1) := by
  let g : ZHat → Matrix n n K := fun x => (u (e (.ofAdd x))).val
  have g_add : ∀ x y, g (x + y) = g x * g y := fun x y => by
    simp only [g, ofAdd_add, map_mul, Units.val_mul]
  have g_zero : g 0 = 1 := by simp only [g, ofAdd_zero, map_one, Units.val_one]
  let B := Algebra.adjoin K (Set.range g)
  have hB : IsMulCommutative B := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
    change g x * g y = g y * g x
    rw [← g_add, ← g_add, add_comm])
  let _ : CommRing B := { (inferInstance : Ring B) with mul_comm := hB.is_comm.comm }
  have : FiniteDimensional K B := inferInstance
  let γ : ZHat → B := fun x => ⟨g x, Algebra.subset_adjoin ⟨x, rfl⟩⟩
  have γ_add : ∀ x y, γ (x + y) = γ x * γ y := fun x y => Subtype.ext (g_add x y)
  have γ_zero : γ 0 = 1 := Subtype.ext g_zero
  obtain ⟨N, hN, hfix⟩ := exists_pow_fixes K B
  obtain ⟨h, ⟨y, hy⟩, m, hm, z, hz⟩ := exists_pow_sub_one_mul_eq (scaling e) hH hN
  -- the conjugation by `u y` acts on `B`
  let C : Matrix n n K →ₐ[K] Matrix n n K :=
    (MulSemiringAction.toAlgEquiv K (Matrix n n K) (ConjAct.toConjAct (u y))).toAlgHom
  have hC : ∀ x, C (g x) = g (h * x) := fun x => by
    change (u y).val * g x * ((u y)⁻¹ : GL n K).val = _
    simp only [g, ← hy, map_mul, map_inv, Units.val_mul]
  have hCB : ∀ b : B, C b.val ∈ B := by
    have h1 : B ≤ B.comap C := Algebra.adjoin_le (by
      rintro _ ⟨x, rfl⟩
      change C (g x) ∈ B
      rw [hC]
      exact Algebra.subset_adjoin ⟨_, rfl⟩)
    exact fun b => h1 b.property
  let c₀ : B →ₐ[K] B := (C.comp B.val).codRestrict B hCB
  have hc₀ : Function.Injective c₀ := fun a b hab => Subtype.ext
    ((MulSemiringAction.toAlgEquiv K (Matrix n n K)
      (ConjAct.toConjAct (u y))).injective (congrArg Subtype.val hab))
  let c : B ≃ₐ[K] B := AlgEquiv.ofBijective c₀ (bijective_of_injective c₀ hc₀)
  have hc : ∀ x, c (γ x) = γ (h * x) := fun x => Subtype.ext (hC x)
  have hck : ∀ (k : ℕ) x, (c ^ k) (γ x) = γ ((h : ZHat) ^ k * x) := by
    intro k
    induction k with
    | zero => exact fun x => by rw [pow_zero, pow_zero, one_mul, AlgEquiv.one_apply]
    | succ k ih =>
      intro x
      rw [pow_succ', AlgEquiv.mul_apply, ih, hc, pow_succ', mul_assoc]
  refine ⟨m, hm, fun x => ?_⟩
  have h1 : IsNilpotent (γ (m * x) - 1) := by
    refine isNilpotent_of_forall_algHom (K := K) fun ψ => ?_
    have h2 := hfix c ψ (γ (z * x))
    rw [hck] at h2
    have h3 : (h : ZHat) ^ N * (z * x) = m * x + z * x := by
      rw [← hz]
      ring
    have h4 : ψ (γ (z * x)) ≠ 0 := fun h0 => by
      have h5 := congrArg ψ (γ_add (z * x) (-(z * x)))
      rw [add_neg_cancel, γ_zero, map_one, map_mul, h0, zero_mul] at h5
      exact one_ne_zero h5
    rw [h3, γ_add, map_mul] at h2
    rw [map_sub, map_one, sub_eq_zero]
    exact mul_right_cancel₀ h4 (h2.trans (one_mul _).symm)
  have h2 := h1.map B.val
  exact h2

/-- Page 199, (22): with the same hypothesis, `u(ℓ)` is quasi-unipotent, `ℓ` the generator of the
loop subgroup: a power `u(ℓ)^m`, `m ≥ 1`, is unipotent. -/
@[montpellier "140-4, 199"]
theorem quasiUnipotent_generator (hH : IsOpen (scaling e : Set ZHatˣ)) (u : M →* GL n K) :
    ∃ m : ℕ, 0 < m ∧ IsNilpotent ((u (e (.ofAdd 1)) ^ m).val - 1) := by
  obtain ⟨m, hm, h⟩ := exists_unipotent hH u
  refine ⟨m, hm, ?_⟩
  have h1 := h 1
  rwa [mul_one, ← nsmul_one, ofAdd_nsmul, map_pow, map_pow] at h1

end Main

/-! ## Condition (19) does not suffice -/

section Example

/-- The closed subgroup of `Ẑ^*` of the units with component `1` at the prime `3`. -/
def H₃ : Subgroup ZHatˣ := (Units.map (toPadic 3 : ZHat →* ℤ_[3])).ker

lemma toPadic_H₃ (a : H₃) : toPadic 3 (a.val : ZHat) = 1 := congrArg Units.val a.property

/-- The action of `H₃` on `Ẑ` by multiplication. -/
def act : H₃ →* MulAut (Multiplicative ZHat) where
  toFun a := AddEquiv.toMultiplicative
    { Units.mulLeft a.val with map_add' := fun x y => mul_add (a.val : ZHat) x y }
  map_one' := MulEquiv.ext fun x => one_mul x.toAdd
  map_mul' a b := MulEquiv.ext fun x => mul_assoc (a.val : ZHat) b.val x.toAdd

lemma act_apply (a : H₃) (x : ZHat) : act a (.ofAdd x) = .ofAdd ((a.val : ZHat) * x) := rfl

lemma tendsto_three : Filter.Tendsto ((3 : ℤ_[3]) ^ ·) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
    have h : ‖((3 : ℕ) : ℤ_[3])‖ < 1 := PadicInt.norm_natCast_lt_one_iff.2 dvd_rfl
    exact_mod_cast h)

/-- The character `x ↦ 4^x` of `Ẑ`, through `ℤ₃`, with values in `ℚ₃^*`. -/
def theta : Multiplicative ZHat →* ℚ_[3]ˣ := MonoidHom.toHomUnits
  { toFun := fun x => (PadicInt.addChar_of_value_at_one 3 tendsto_three
      (toPadic 3 x.toAdd) : ℤ_[3])
    map_one' := by rw [toAdd_one, map_zero, AddChar.map_zero_eq_one, PadicInt.coe_one]
    map_mul' := fun x y => by
      rw [toAdd_mul, map_add, AddChar.map_add_eq_mul, PadicInt.coe_mul] }

lemma theta_act (a : H₃) (x : Multiplicative ZHat) : theta (act a x) = theta x := by
  apply Units.ext
  change ((PadicInt.addChar_of_value_at_one 3 tendsto_three
      (toPadic 3 ((a.val : ZHat) * x.toAdd)) : ℤ_[3]) : ℚ_[3]) = _
  rw [map_mul, toPadic_H₃, one_mul]
  rfl

lemma theta_one : ((theta (.ofAdd 1) : ℚ_[3]ˣ) : ℚ_[3]) = 4 := by
  change ((PadicInt.addChar_of_value_at_one 3 tendsto_three
      (toPadic 3 (1 : ZHat)) : ℤ_[3]) : ℚ_[3]) = 4
  rw [map_one, PadicInt.addChar_of_value_at_one_def]
  have h3 : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := by exact_mod_cast PadicInt.coe_natCast (p := 3) 3
  rw [PadicInt.coe_add, PadicInt.coe_one, h3]
  norm_num

/-- An element of `H₃` of infinite order. -/
lemma exists_infinite_order : ∃ a : H₃, ∀ k : ℕ, 0 < k → ((a.val : ZHat) ^ k) ≠ 1 := by
  have h2 : IsUnit ((3 : ℕ) : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    decide
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
  let w : ∀ p : Nat.Primes, ℤ_[p]ˣ := Pi.mulSingle p₂ h2.unit
  have hw2 : w p₂ = h2.unit := Pi.mulSingle_eq_same p₂ _
  have hw3 : w p₃ = 1 := Pi.mulSingle_eq_of_ne
    (fun h => absurd (congrArg Subtype.val h) (by decide : (3 : ℕ) ≠ 2)) _
  let a : ZHatˣ := Units.mapEquiv (equivPadic.symm : _ ≃* ZHat) (MulEquiv.piUnits.symm w)
  have ha : ∀ p : Nat.Primes, toPadic p (a : ZHat) = w p := fun p => by
    rw [← equivPadic_apply]
    change equivPadic (equivPadic.symm fun p => (w p : ℤ_[p])) p = _
    rw [RingEquiv.apply_symm_apply]
  refine ⟨⟨a, Units.ext ?_⟩, fun k hk h => ?_⟩
  · exact (ha p₃).trans (congrArg Units.val hw3)
  · have h3 := congrArg (toPadic p₂) h
    rw [map_pow, ha, map_one, hw2, IsUnit.unit_spec] at h3
    have h4 : (3 : ℕ) ^ k = 1 := by exact_mod_cast h3
    exact (Nat.one_lt_pow hk.ne' (by norm_num)).ne' h4

/-- Page 198 deduces from the hypothesis that the image of the cyclotomic character is open the
condition (19), that every open subgroup of the normaliser of `L` acts non-trivially on `L`, and
states that « ceci » implies (21). Condition (19) alone does not: in the semidirect product `M` of
`Ẑ` by the subgroup of the units of `Ẑ` with component `1` at the prime `3`, the subgroup `L = Ẑ` is
normal, every subgroup of finite index of `M` acts non-trivially on `L`, and `M` has a
homomorphism to `GL₁(ℚ₃)` for which no power of the image of the generator of `L` is unipotent.
The hypothesis of page 198 gives (21), by `exists_unipotent`. The example is ours. -/
@[montpellier "140-4, 198"]
theorem exists_of_nontrivial_fails : ∃ (M : Type) (_ : Group M) (e : Multiplicative ZHat →* M)
    (u : M →* GL (Fin 1) ℚ_[3]), Function.Injective e ∧ e.range.Normal ∧
      (∀ D : Subgroup M, D.FiniteIndex → ∃ d ∈ D, ∃ x, d * e x * d⁻¹ ≠ e x) ∧
      ∀ m : ℕ, 0 < m → ¬ IsNilpotent ((u (e (.ofAdd 1)) ^ m).val - 1) := by
  let sc : ℚ_[3]ˣ →* GL (Fin 1) ℚ_[3] := Units.map (Matrix.scalar (Fin 1) : ℚ_[3] →+* _)
  refine ⟨Multiplicative ZHat ⋊[act] H₃, inferInstance, SemidirectProduct.inl,
    sc.comp (SemidirectProduct.lift theta 1 fun a => ?_), SemidirectProduct.inl_injective, ?_, ?_,
    fun m hm hn => ?_⟩
  · refine MonoidHom.ext fun x => ?_
    change theta (act a x) = 1 * theta x * 1⁻¹
    rw [theta_act, one_mul, inv_one, mul_one]
  · rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  · intro D hD
    obtain ⟨a, ha⟩ := exists_infinite_order
    obtain ⟨k, hk, -, hkD⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hD.index_ne_zero
      (SemidirectProduct.inr a : Multiplicative ZHat ⋊[act] H₃)
    refine ⟨_, hkD, .ofAdd 1, fun h => ha k hk ?_⟩
    rw [← map_pow, ← map_inv, ← SemidirectProduct.inl_aut, act_apply, mul_one] at h
    exact Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h)
  · rw [MonoidHom.comp_apply, SemidirectProduct.lift_inl, ← map_pow] at hn
    obtain ⟨k, hk⟩ := hn
    have h1 : (sc (theta (.ofAdd 1) ^ m)).val - 1 =
        Matrix.scalar (Fin 1) ((4 : ℚ_[3]) ^ m - 1) := by
      rw [RingHom.map_sub, RingHom.map_one, ← theta_one, ← Units.val_pow_eq_pow_val]
      rfl
    rw [h1, ← map_pow] at hk
    have h2 := congrFun (congrFun hk 0) 0
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.zero_apply] at h2
    have h3 := eq_zero_of_pow_eq_zero h2
    have h4 : ((4 ^ m : ℕ) : ℚ_[3]) = (1 : ℕ) := by
      push_cast
      exact sub_eq_zero.1 h3
    exact (Nat.one_lt_pow hm.ne' (by norm_num)).ne' (Nat.cast_injective h4)

end Example

end Grothendieck.Folder140_4QuasiUnipotent
