/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02q
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 02 (t): the Cartier dual of `α_{p^m}`

Entry `_lTf_L0yvrU-32249` of `docs/buffalo-groupes/index.tex`.

`k` is a field of characteristic `p > 0`. The algebra `A = k[t]/(t^{p^m})` of `α_{p^m}` is a
bialgebra for `t ↦ t ⊗ 1 + 1 ⊗ t`. Its dual has the basis `γ_i` of divided powers, dual to `t^i`,
with `γ_i γ_j = (i+j choose i) γ_{i+j}`.

## Main results

* `AlphaAlg.dual_pow`: in the dual, `s ^ p = 0` as soon as `s(1) = 0`.
* `alpha_p_selfDual`: `α_p` is isomorphic to its dual.
* `alpha_not_selfDual`: for `m ≥ 2`, `α_{p^m}` is not isomorphic to its dual, even as a scheme.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

open TensorProduct WithConv Polynomial TauCeti

universe u

variable (k : Type u) [Field k] (p m : ℕ)

/-- _lTf_L0yvrU-32249 (8:57:29) [ex] The algebra `k[t]/(t^{p^m})` of `α_{p^m}`. -/
@[buffalo "_lTf_L0yvrU-32249"]
def AlphaAlg : Type u := AdjoinRoot (X ^ p ^ m : k[X])

namespace AlphaAlg

noncomputable instance : CommRing (AlphaAlg k p m) :=
  inferInstanceAs (CommRing (AdjoinRoot (X ^ p ^ m : k[X])))

noncomputable instance : Algebra k (AlphaAlg k p m) :=
  inferInstanceAs (Algebra k (AdjoinRoot (X ^ p ^ m : k[X])))

/-- The class of `t`. -/
noncomputable def gen : AlphaAlg k p m := AdjoinRoot.root (X ^ p ^ m : k[X])

theorem gen_pow : gen k p m ^ p ^ m = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ p ^ m : k[X])
  rwa [eval₂_X_pow] at h

/-- The basis `1, t, …, t^{p^m - 1}`. -/
noncomputable def powBasis : Module.Basis (Fin (p ^ m)) k (AlphaAlg k p m) :=
  (AdjoinRoot.powerBasis' (monic_X_pow (R := k) (p ^ m))).basis.reindex
    (finCongr (natDegree_X_pow (p ^ m)))

theorem powBasis_apply (i : Fin (p ^ m)) : powBasis k p m i = gen k p m ^ (i : ℕ) := by
  have h := Module.Basis.reindex_apply (AdjoinRoot.powerBasis' (monic_X_pow (R := k) (p ^ m))).basis
    (finCongr (natDegree_X_pow (p ^ m))) i
  exact h.trans ((AdjoinRoot.powerBasis' (monic_X_pow (R := k) (p ^ m))).basis_eq_pow _)

instance : Module.Finite k (AlphaAlg k p m) := .of_basis (powBasis k p m)

variable {k p m}

/-- An algebra map from `k[t]/(t^{p^m})` is an element `x` with `x^{p^m} = 0`. -/
noncomputable def lift {B : Type*} [CommRing B] [Algebra k B] (x : B) (hx : x ^ p ^ m = 0) :
    AlphaAlg k p m →ₐ[k] B :=
  AdjoinRoot.liftAlgHom (X ^ p ^ m : k[X]) (Algebra.ofId k B) x (by rw [eval₂_X_pow, hx])

theorem lift_gen {B : Type*} [CommRing B] [Algebra k B] (x : B) (hx : x ^ p ^ m = 0) :
    lift x hx (gen k p m) = x :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem hom_ext {B : Type*} [CommRing B] [Algebra k B] {f g : AlphaAlg k p m →ₐ[k] B}
    (h : f (gen k p m) = g (gen k p m)) : f = g :=
  AdjoinRoot.algHom_ext h

theorem gen_pow_of_le {n : ℕ} (h : p ^ m ≤ n) : gen k p m ^ n = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, gen_pow, zero_mul]

variable [hp : Fact p.Prime] [CharP k p]

theorem add_pow_eq {B : Type*} [CommRing B] [Algebra k B] (x y : B) (n : ℕ) :
    (x + y) ^ p ^ n = x ^ p ^ n + y ^ p ^ n := by
  rcases subsingleton_or_nontrivial B with h | h
  · exact Subsingleton.elim _ _
  · have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
    exact add_pow_char_pow x y p n

/-- The coproduct `t ↦ t ⊗ 1 + 1 ⊗ t`. -/
noncomputable def comulHom : AlphaAlg k p m →ₐ[k] AlphaAlg k p m ⊗[k] AlphaAlg k p m :=
  lift (gen k p m ⊗ₜ 1 + 1 ⊗ₜ gen k p m) (by
    rw [add_pow_eq (k := k), Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      gen_pow, zero_tmul, tmul_zero, add_zero])

theorem comulHom_gen : comulHom (gen k p m) = gen k p m ⊗ₜ 1 + 1 ⊗ₜ gen k p m := lift_gen _ _

/-- The counit `t ↦ 0`. -/
noncomputable def counitHom : AlphaAlg k p m →ₐ[k] k :=
  lift 0 (zero_pow (pow_ne_zero _ hp.out.ne_zero))

omit [CharP k p] in
theorem counitHom_gen : counitHom (gen k p m) = 0 := lift_gen _ _

noncomputable instance : Bialgebra k (AlphaAlg k p m) :=
  Bialgebra.ofAlgHom comulHom counitHom
    (hom_ext (by
      change Algebra.TensorProduct.assoc k k k (AlphaAlg k p m) (AlphaAlg k p m) (AlphaAlg k p m)
        (Algebra.TensorProduct.map comulHom (.id k (AlphaAlg k p m)) (comulHom (gen k p m))) =
          Algebra.TensorProduct.map (.id k (AlphaAlg k p m)) comulHom (comulHom (gen k p m))
      simp [comulHom_gen, Algebra.TensorProduct.one_def, add_tmul, tmul_add, add_assoc]))
    (hom_ext (by
      simp [comulHom_gen, counitHom_gen]))
    (hom_ext (by
      simp [comulHom_gen, counitHom_gen]))

theorem comul_gen : Coalgebra.comul (R := k) (gen k p m) = gen k p m ⊗ₜ 1 + 1 ⊗ₜ gen k p m :=
  comulHom_gen

theorem counit_gen_pow (n : ℕ) :
    Coalgebra.counit (R := k) (gen k p m ^ n) = if n = 0 then 1 else 0 := by
  change counitHom (gen k p m ^ n) = _
  rw [map_pow, counitHom_gen, zero_pow_eq]

theorem comul_gen_pow (n : ℕ) : Coalgebra.comul (R := k) (gen k p m ^ n) =
    ∑ c ∈ Finset.HasAntidiagonal.antidiagonal n,
      n.choose c.1 • ((gen k p m ^ c.1) ⊗ₜ[k] (gen k p m ^ c.2)) := by
  rw [Bialgebra.comul_pow, comul_gen, (Commute.all _ _).add_pow']
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [Algebra.TensorProduct.tmul_pow]

instance : Coalgebra.IsCocomm k (AlphaAlg k p m) where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm k (AlphaAlg k p m) (AlphaAlg k p m)).toAlgHom.comp
        comulHom = comulHom := hom_ext (by
      change Algebra.TensorProduct.comm k _ _ (comulHom (gen k p m)) = _
      rw [comulHom_gen, map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
        add_comm])
    exact congrArg AlgHom.toLinearMap h

/-! ### The dual -/

omit hp [CharP k p] in
theorem dual_ext {s t : ConvolutionDual k (AlphaAlg k p m)}
    (h : ∀ n < p ^ m, s.ofConv (gen k p m ^ n) = t.ofConv (gen k p m ^ n)) : s = t :=
  WithConv.ext ((powBasis k p m).ext fun i ↦ by rw [powBasis_apply]; exact h i i.isLt)

theorem mul_gen_pow (s t : ConvolutionDual k (AlphaAlg k p m)) (n : ℕ) :
    (s * t).ofConv (gen k p m ^ n) = ∑ c ∈ Finset.HasAntidiagonal.antidiagonal n,
      n.choose c.1 • (s.ofConv (gen k p m ^ c.1) * t.ofConv (gen k p m ^ c.2)) := by
  change LinearMap.mul' k k (TensorProduct.map s.ofConv t.ofConv
    (Coalgebra.comul (R := k) (gen k p m ^ n))) = _
  rw [comul_gen_pow, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_nsmul, map_nsmul, TensorProduct.map_tmul, LinearMap.mul'_apply]

theorem one_gen_pow (n : ℕ) : (1 : ConvolutionDual k (AlphaAlg k p m)).ofConv (gen k p m ^ n) =
    if n = 0 then 1 else 0 :=
  counit_gen_pow n

variable (k p m) in
/-- The divided power `γ_i`, dual to `t^i` (zero for `i ≥ p^m`). -/
noncomputable def divPow (i : ℕ) : ConvolutionDual k (AlphaAlg k p m) :=
  toConv ((powBasis k p m).constr k fun j ↦ if (j : ℕ) = i then 1 else 0)

omit hp [CharP k p] in
theorem divPow_gen_pow (i : ℕ) {n : ℕ} (hn : n < p ^ m) :
    (divPow k p m i).ofConv (gen k p m ^ n) = if n = i then 1 else 0 := by
  have h := (powBasis k p m).constr_basis k (fun j ↦ if (j : ℕ) = i then (1 : k) else 0) ⟨n, hn⟩
  rwa [powBasis_apply] at h

theorem divPow_zero : divPow k p m 0 = 1 :=
  dual_ext fun n hn ↦ by rw [divPow_gen_pow _ hn, one_gen_pow]

theorem divPow_mul (i j : ℕ) :
    divPow k p m i * divPow k p m j = (i + j).choose i • divPow k p m (i + j) := by
  refine dual_ext fun n hn ↦ ?_
  have h1 : ∀ c ∈ Finset.HasAntidiagonal.antidiagonal n, (divPow k p m i).ofConv (gen k p m ^ c.1) *
      (divPow k p m j).ofConv (gen k p m ^ c.2) = if c = (i, j) then 1 else 0 := fun c hc ↦ by
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hc
    rw [divPow_gen_pow _ (by omega), divPow_gen_pow _ (by omega)]
    by_cases h3 : c.1 = i <;> by_cases h4 : c.2 = j <;> simp [h3, h4, Prod.ext_iff]
  rw [mul_gen_pow, Finset.sum_congr rfl fun c hc ↦ by rw [h1 c hc]]
  change _ = (i + j).choose i • (divPow k p m (i + j)).ofConv (gen k p m ^ n)
  rw [divPow_gen_pow _ hn]
  by_cases h : n = i + j
  · subst h
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro c _ hc
      simp [hc]
    · intro hc
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr
        (rfl : (i, j).1 + (i, j).2 = i + j)) hc
  · rw [ite_eq_right h, smul_zero]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have h5 : c ≠ (i, j) := by
      rintro rfl
      exact h (Finset.HasAntidiagonal.mem_antidiagonal.mp hc).symm
    simp [h5]

theorem eq_sum_divPow (s : ConvolutionDual k (AlphaAlg k p m)) :
    s = ∑ i ∈ Finset.range (p ^ m), s.ofConv (gen k p m ^ i) • divPow k p m i := by
  refine dual_ext fun n hn ↦ ?_
  have h1 : ∀ (F : Finset ℕ) (f : ℕ → ConvolutionDual k (AlphaAlg k p m)) (a : AlphaAlg k p m),
      (∑ i ∈ F, f i).ofConv a = ∑ i ∈ F, (f i).ofConv a := fun F f a ↦ by
    induction F using Finset.induction_on with
    | empty => rfl
    | insert i F hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
  rw [h1, Finset.sum_eq_single n]
  · change _ = s.ofConv (gen k p m ^ n) * (divPow k p m n).ofConv (gen k p m ^ n)
    rw [divPow_gen_pow _ hn, ite_eq_left rfl, mul_one]
  · intro i _ hi
    change s.ofConv (gen k p m ^ i) * (divPow k p m i).ofConv (gen k p m ^ n) = 0
    rw [divPow_gen_pow _ hn, ite_eq_right hi.symm, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hn) h

theorem divPow_pow (i n : ℕ) :
    ∃ c : ℕ, divPow k p m i ^ (n + 1) = c • divPow k p m (i * (n + 1)) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (i * (n + 1) + i).choose (i * (n + 1)), ?_⟩
    rw [pow_succ, hc, smul_mul_assoc, divPow_mul, smul_smul]
    rfl

omit [CharP k p] hp in
theorem dvd_choose_mul (hp0 : p ≠ 0) (i : ℕ) (hi : i ≠ 0) : p ∣ (i * p).choose i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero hi hp0)
  have h := Nat.add_one_mul_choose_eq n j
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one] at hn
  rw [← hn] at h
  refine ⟨n.choose j, Nat.eq_of_mul_eq_mul_right (Nat.succ_pos j) ?_⟩
  rw [Nat.succ_eq_add_one, ← h]
  ring

omit hp in
theorem nsmul_eq_zero_of_dvd {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ} (h : p ∣ n)
    (x : M) :
    n • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul k, (CharP.cast_eq_zero_iff k p n).mpr h, zero_smul]

theorem divPow_pow_char (i : ℕ) (hi : i ≠ 0) : divPow k p m i ^ p = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 + 1 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  obtain ⟨c, hc⟩ := divPow_pow (k := k) (p := p) (m := m) i n
  have h1 : divPow k p m i ^ p = divPow k p m i ^ (n + 1) * divPow k p m i := by
    rw [← pow_succ]
    exact congrArg _ hn
  have h2 : i * (n + 1) + i = i * p := by rw [hn]; ring
  have h3 : p ∣ (i * (n + 1) + i).choose (i * (n + 1)) := by
    rw [Nat.choose_symm_add, h2]
    exact dvd_choose_mul hp.out.ne_zero i hi
  rw [h1, hc, smul_mul_assoc, divPow_mul, nsmul_eq_zero_of_dvd (k := k) h3, smul_zero]

/-- In the dual of `α_{p^m}`, `s^p = 0` for every `s` with `s(1) = 0`. -/
theorem dual_pow (s : ConvolutionDual k (AlphaAlg k p m)) (hs : s.ofConv 1 = 0) : s ^ p = 0 := by
  rcases subsingleton_or_nontrivial (ConvolutionDual k (AlphaAlg k p m)) with h | h
  · exact Subsingleton.elim _ _
  have : CharP (ConvolutionDual k (AlphaAlg k p m)) p :=
    charP_of_injective_algebraMap (algebraMap k (ConvolutionDual k (AlphaAlg k p m))).injective p
  rw [eq_sum_divPow s, sum_pow_char p]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i = 0
  · rw [hi, pow_zero, hs, zero_smul, zero_pow hp.out.ne_zero]
  · rw [_root_.smul_pow, divPow_pow_char i hi, smul_zero]

end AlphaAlg

open AlphaAlg

variable [hp : Fact p.Prime] [CharP k p]

/-- _lTf_L0yvrU-32249 (8:57:29) [ex] **For `m ≥ 2`, `α_{p^m}` is not isomorphic to its Cartier
dual**, even as a scheme: the algebras `k[t]/(t^{p^m})` and its dual are not isomorphic, because
the `p`-th power of every nilpotent element of the dual is zero. -/
@[buffalo "_lTf_L0yvrU-32249"]
theorem alpha_not_selfDual (hm : 2 ≤ m) :
    IsEmpty (AlphaAlg k p m ≃ₐ[k] ConvolutionDual k (AlphaAlg k p m)) := by
  refine ⟨fun e ↦ ?_⟩
  let s := e (gen k p m)
  have h1 : s ^ p ^ m = 0 := by rw [← map_pow, gen_pow, map_zero]
  have h2 : s.ofConv 1 = 0 := by
    rw [← ConvolutionDual.counit_apply]
    have h3 := congrArg (Bialgebra.counitAlgHom k (ConvolutionDual k (AlphaAlg k p m))) h1
    rw [map_pow, map_zero] at h3
    exact eq_zero_of_pow_eq_zero h3
  have h4 : gen k p m ^ p = 0 := by
    apply e.injective
    rw [map_pow, map_zero]
    exact dual_pow s h2
  have h5 : p < p ^ m := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ m := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
  have h6 := (powBasis k p m).ne_zero ⟨p, h5⟩
  rw [powBasis_apply] at h6
  exact h6 h4

theorem gamma_one_pow (j : ℕ) : divPow k p 1 1 ^ j = j.factorial • divPow k p 1 j := by
  induction j with
  | zero => rw [pow_zero, Nat.factorial_zero, one_smul, divPow_zero]
  | succ j ih =>
    rw [pow_succ, ih, smul_mul_assoc, divPow_mul, smul_smul, Nat.choose_succ_self_right,
      Nat.factorial_succ, mul_comm]

omit [CharP k p] in
theorem gamma_one_one : (divPow k p 1 1).ofConv 1 = 0 := by
  have h1 : 0 < p ^ 1 := pow_pos hp.out.pos 1
  have := divPow_gen_pow (k := k) (p := p) (m := 1) 1 (n := 0) h1
  rwa [pow_zero, ite_eq_right zero_ne_one] at this

theorem gamma_one_pow_eq_zero : divPow k p 1 1 ^ p ^ 1 = 0 := by
  rw [pow_one]
  exact dual_pow _ (gamma_one_one k p)

/-- The map `t ↦ γ_1` from the algebra of `α_p` to its dual. -/
noncomputable def alphaSelfDualHom : AlphaAlg k p 1 →ₐc[k] ConvolutionDual k (AlphaAlg k p 1) :=
  .ofAlgHom (lift (divPow k p 1 1) (gamma_one_pow_eq_zero k p))
    (hom_ext (by
      change Coalgebra.counit (R := k) (lift (divPow k p 1 1) (gamma_one_pow_eq_zero k p)
        (gen k p 1)) =
        counitHom (gen k p 1)
      rw [lift_gen, ConvolutionDual.counit_apply, gamma_one_one, counitHom_gen]))
    (hom_ext (by
      change Algebra.TensorProduct.map (lift (divPow k p 1 1) (gamma_one_pow_eq_zero k p))
        (lift (divPow k p 1 1) (gamma_one_pow_eq_zero k p)) (comulHom (gen k p 1)) =
          Coalgebra.comul (R := k) (lift (divPow k p 1 1) (gamma_one_pow_eq_zero k p) (gen k p 1))
      rw [comulHom_gen, lift_gen, map_add, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, lift_gen, map_one]
      apply (ConvolutionDual.dualDistribEquiv k (AlphaAlg k p 1)).injective
      refine ((powBasis k p 1).tensorProduct (powBasis k p 1)).ext fun ⟨a, b⟩ ↦ ?_
      rw [Module.Basis.tensorProduct_apply, powBasis_apply, powBasis_apply, map_add,
        LinearMap.add_apply, ConvolutionDual.dualDistribEquiv_tmul_apply,
        ConvolutionDual.dualDistribEquiv_tmul_apply, ConvolutionDual.dualDistribEquiv_comul_apply,
        one_gen_pow, one_gen_pow, divPow_gen_pow _ a.isLt, divPow_gen_pow _ b.isLt, ← pow_add]
      have h2 : (divPow k p 1 1).ofConv (gen k p 1 ^ ((a : ℕ) + b)) =
          if (a : ℕ) + b = 1 then 1 else 0 := by
        by_cases h3 : (a : ℕ) + b < p ^ 1
        · exact divPow_gen_pow _ h3
        · rw [gen_pow_of_le (not_lt.mp h3), map_zero, ite_eq_right (by omega)]
      rw [h2]
      by_cases ha : (a : ℕ) = 0
      · by_cases hb : (b : ℕ) = 1 <;> simp [ha, hb]
      · by_cases hb : (b : ℕ) = 0
        · by_cases ha1 : (a : ℕ) = 1 <;> simp [ha1, hb, ha]
        · have : ¬ (a : ℕ) + b = 1 := by omega
          simp [ha, hb, this]))

theorem alphaSelfDualHom_gen : alphaSelfDualHom k p (gen k p 1) = divPow k p 1 1 :=
  lift_gen (p := p) (m := 1) _ (gamma_one_pow_eq_zero k p)

/-- _lTf_L0yvrU-32249 (8:57:29) [ex] **In characteristic `p`, `α_p` is isomorphic to its Cartier
dual**, by `t ↦ γ_1`. -/
@[buffalo "_lTf_L0yvrU-32249"]
noncomputable def alpha_p_selfDual :
    AlphaAlg k p 1 ≃ₐc[k] ConvolutionDual k (AlphaAlg k p 1) :=
  BialgEquiv.ofBijective (alphaSelfDualHom k p) (by
    have hs : Function.Surjective (alphaSelfDualHom k p) := fun s ↦ by
      refine ⟨∑ i ∈ Finset.range (p ^ 1),
        (s.ofConv (gen k p 1 ^ i) * ((i.factorial : ℕ) : k)⁻¹) • gen k p 1 ^ i, ?_⟩
      conv_rhs => rw [eq_sum_divPow s]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h1 : ((i.factorial : ℕ) : k) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff k p, hp.out.dvd_factorial, not_le]
        simpa using hi
      rw [map_smul, map_pow (alphaSelfDualHom k p), alphaSelfDualHom_gen, gamma_one_pow,
        ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_assoc, inv_mul_cancel₀ h1, mul_one]
    have hd : Module.finrank k (AlphaAlg k p 1) =
        Module.finrank k (ConvolutionDual k (AlphaAlg k p 1)) := by
      rw [(WithConv.linearEquiv k (Module.Dual k (AlphaAlg k p 1))).finrank_eq,
        Subspace.dual_finrank_eq]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (alphaSelfDualHom k p).toCoalgHom.toLinearMap) hd).mpr hs, hs⟩)

end Buffalo.Groupes.Part02
