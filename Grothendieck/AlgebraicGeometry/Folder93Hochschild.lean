/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder93Connections

/-!
# Folder 93: Hochschild's formula and the `p`-linearity of the `p`-curvature in `D`

## What page 208 says (read on the transcription, 20 December 2026)

Page 207 introduces, when `p · 1_S = 0` and `X/S` has locally a `p`-basis, the subsheaf
`P^{cip}_{X/S} ⊂ P^{ci}_{X/S}` of modules with connection compatible with `p`-th powers, cut out by
an arrow `K` to `f_*(Ω^{1 ⊗ p}_{X/S})`, named in the margin « tenseur de `p`-courbure = défaut de
comp. aux puissances `p`-ièmes ». Page 208 opens with a **question**: for a module `E` with a
connection of zero curvature on `X/S` in characteristic `p > 0`, can one define a `p`-curvature
tensor `K ∈ Γ(X, End(E) ⊗ (Ω¹_{X/S})^{⊗ p})`? The page then gives the exact sequence (3.2) and the
rank-one map `K₀(ω) = ω^{⊗ p} - F^*(C̃ω)` on closed forms, « additive but not linear ».

The answer (Katz, *Nilpotent connections*, 5.2) is yes: `ψ(D) = (∇_D)ᵖ - ∇_{Dᵖ}` is additive and
`p`-linear in `D` (`ψ(f D) = fᵖ ψ(D)`), and `A`-linear in the section, so it is a section of
`End(E) ⊗ F^*Ω¹_{X'/S}` (which is `(Ω¹)^{⊗ p}` only in relative dimension `1`). The key input for
`p`-linearity is Hochschild's formula `(f D)ᵖ = fᵖ Dᵖ + (f D)^{p-1}(f) D`. None of this is stated on
the page, which only asks the question: everything below is the edition's complement, and no
result is attributed to the page.

## Main results

Over a commutative ring `A` of characteristic `p`, with `f ∈ A` and a derivation `D` of `A`:

* `pow_eq_sum`, `coef`: in any ring `R` with a ring map `S : A → R` and `N` with
  `[N, S c] = S (D c)`, `(S f · N)ⁿ = ∑ₖ S(aₙₖ) Nᵏ`, the `aₙₖ ∈ A` given by a recursion
  depending only on `f` and `D`;
* `coef_mid`: `a_{p,k} = 0` for `2 ≤ k < p`. The proof runs in a model, the coefficient
  sequences `ℕ → A` of `A[X]` with `N = D + d/dX` and `μ = X ·`: there `[N, μ] = 1` makes the
  powers of `N` independent over `A` (`model_indep`), and `[(f N)ᵖ, μ] = S((f D)^{p-1} f)`
  (`sum_pow_mul_pow`) forces the middle coefficients to vanish;
* `hochschild`: **Hochschild's formula** `(S f · N)ᵖ = S(fᵖ) Nᵖ + S((f D)^{p-1} f) N` in any such
  ring; `iterate_smul_derivation`, `pDerivation_smul`: the case of derivations,
  `(f D)ᵖ = fᵖ Dᵖ + ((f D)^{p-1} f) D`, as functions and as derivations.

For a connection `∇ : D ↦ ∇_D` on an `A`-module `M` (`Conn`: additive and `A`-linear in `D`, each
`∇_D` a connection along `D`; no integrability assumed), with `ψ(D) = (∇_D)ᵖ - ∇_{Dᵖ}` (`psi`):

* `psi_smul_apply`: `ψ(D)` is `A`-linear (from `pCurv_smul`);
* `psi_smul`: **`ψ(f D) = fᵖ ψ(D)`** (Katz, 5.2), in general;
* `psi_add_of_commute`: `ψ(D + D') = ψ(D) + ψ(D')` when `[D, D'] = 0` and `[∇_D, ∇_{D'}] = 0`;
* `psi_add_smul`, `psi_add_of_rank_one`: `ψ(f D + g D) = ψ(f D) + ψ(g D)`; hence `ψ` is additive,
  so `p`-linear, when every derivation of `A` is a multiple of one `∂` (one variable).

## Not formalised

Additivity `ψ(D + D') = ψ(D) + ψ(D')` for non-commuting derivations in several variables is not
in this file. It needs Jacobson's formula `(x + y)ᵖ = xᵖ + yᵖ + ∑ sᵢ(x, y)`, the `sᵢ` Lie
polynomials, applied both in `End(A)` and in `End(M)`, and an integrable connection (`∇` a Lie
morphism), so that `∇` carries `∑ sᵢ(D, D')` to `∑ sᵢ(∇_D, ∇_{D'})`; this is done in
`Folder93Jacobson.lean` (`jacobson` in any ring with `p = 0`, `psi_add`, and `psi_pLinear`: `ψ` is
`p`-linear in `D` for an integrable connection). Not formalised: the sheaf version, the
identification of the tensor with a section of `End(E) ⊗ F^*Ω¹_{X'/S}`, and the rank-one map `K₀`
of page 208 (Cartier operator).

## References

* A. Grothendieck, Folder 93, pages 207–208
* N. Katz, « Nilpotent connections and the monodromy theorem », Publ. IHÉS 39 (1970), 5.2–5.3
* G. Hochschild, « Simple algebras with purely inseparable splitting fields of exponent 1 »,
  Trans. AMS 79 (1955)
-/

@[expose] public section

namespace Grothendieck.Folder93.Hochschild

open Finset Grothendieck.Folder93.Connection

open Grothendieck.Folder93.PCurvature (pDerivation pDerivation_apply sum_pow_mul_pow
  eq_zero_of_mul_natCast natCast_end)

variable {A : Type*} [CommRing A] (f : A) (D : Derivation ℤ A A)

/-- The coefficients of `(f D)ⁿ = ∑ₖ aₙₖ Dᵏ`: `a₀₀ = 1` and
`aₙ₊₁,ₖ = f D(aₙₖ) + f aₙ,ₖ₋₁`. -/
def coef : ℕ → ℕ → A
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => f * D (coef n 0)
  | n + 1, k + 1 => f * D (coef n (k + 1)) + f * coef n k

theorem coef_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → coef f D n k = 0
  | 0, k, h => by simp [coef, Nat.pos_iff_ne_zero.mp h]
  | n + 1, k + 1, h => by
    simp [coef, coef_eq_zero_of_lt (n := n) (k := k + 1) (by omega),
      coef_eq_zero_of_lt (n := n) (k := k) (by omega)]

theorem coef_self : ∀ n : ℕ, coef f D n n = f ^ n
  | 0 => by simp [coef]
  | n + 1 => by
    simp [coef, coef_eq_zero_of_lt f D (Nat.lt_succ_self n), coef_self n, pow_succ']

theorem coef_succ_zero : ∀ n : ℕ, coef f D (n + 1) 0 = 0
  | 0 => by simp [coef]
  | n + 1 => by rw [coef.eq_2, coef_succ_zero n, map_zero, mul_zero]

theorem coef_succ_one : ∀ n : ℕ, coef f D (n + 1) 1 = (fun c => f * D c)^[n] f
  | 0 => by simp [coef]
  | n + 1 => by
    rw [Function.iterate_succ_apply', ← coef_succ_one n, coef.eq_3, coef_succ_zero, mul_zero,
      add_zero]

section Expansion

variable {R : Type*} [Ring R] (S : A →+* R) (N : R)
  (hN : ∀ c, N * S c = S c * N + S (D c))
include hN

/-- **Expansion of `(f ∇)ⁿ`.** If `[N, S c] = S (D c)`, then `(S f · N)ⁿ = ∑ₖ S(aₙₖ) Nᵏ`. -/
theorem pow_eq_sum (n : ℕ) :
    (S f * N) ^ n = ∑ k ∈ range (n + 1), S (coef f D n k) * N ^ k := by
  induction n with
  | zero => simp [coef]
  | succ n ih =>
    have h0 : coef f D n (n + 1) = 0 := coef_eq_zero_of_lt f D (Nat.lt_succ_self n)
    have hterm : ∀ k, S f * N * (S (coef f D n k) * N ^ k) =
        S (f * coef f D n k) * N ^ (k + 1) + S (f * D (coef f D n k)) * N ^ k := by
      intro k
      rw [pow_succ', mul_assoc, ← mul_assoc N, hN, map_mul, map_mul]
      simp only [add_mul, mul_add, mul_assoc]
    rw [pow_succ', ih, mul_sum, sum_congr rfl fun k _ => hterm k, sum_add_distrib,
      sum_range_succ' (fun k => S (coef f D (n + 1) k) * N ^ k)]
    simp only [coef, map_add, add_mul, sum_add_distrib]
    rw [sum_range_succ (fun k => S (f * D (coef f D n (k + 1))) * N ^ (k + 1)),
      sum_range_succ' (fun k => S (f * D (coef f D n k)) * N ^ k), h0]
    simp only [map_zero, mul_zero, zero_mul, add_zero, pow_zero]
    abel

end Expansion

section Commutator

variable {R : Type*} [Ring R]

/-- If `T μ = μ T + Z`, then `Tⁿ⁺¹ μ = μ Tⁿ⁺¹ + ∑ᵢ Tⁱ Z Tⁿ⁻ⁱ`. -/
theorem pow_mul_eq_add_sum (T μ Z : R) (h : T * μ = μ * T + Z) (n : ℕ) :
    T ^ (n + 1) * μ = μ * T ^ (n + 1) + ∑ i ∈ range (n + 1), T ^ i * Z * T ^ (n - i) := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [pow_succ' T (n + 1), mul_assoc, ih, mul_add, ← mul_assoc, h, sum_range_succ' _ (n + 1),
      mul_sum, add_mul]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_add_right, pow_succ', mul_assoc]
    abel

/-- If `N μ = μ N + 1`, then `Nᵏ⁺¹ μ = μ Nᵏ⁺¹ + (k+1) Nᵏ`. -/
theorem pow_succ_mul (N μ : R) (h : N * μ = μ * N + 1) (k : ℕ) :
    N ^ (k + 1) * μ = μ * N ^ (k + 1) + (k + 1) • N ^ k := by
  have := pow_mul_eq_add_sum N μ 1 h k
  rw [this]
  congr 1
  simp only [mul_one, ← pow_add]
  rw [sum_congr rfl fun i hi => by rw [Nat.add_sub_cancel' (by simp at hi; omega)], sum_const,
    card_range]

/-- The commutator with `μ` of `∑ₖ S(bₖ) Nᵏ`, when `N μ = μ N + 1` and `μ` commutes with `S`. -/
theorem sum_mul_eq (S : A →+* R) (N μ : R) (h : N * μ = μ * N + 1)
    (hμ : ∀ c, S c * μ = μ * S c) (b : ℕ → A) (n : ℕ) :
    (∑ k ∈ range (n + 1), S (b k) * N ^ k) * μ =
      μ * (∑ k ∈ range (n + 1), S (b k) * N ^ k) +
        ∑ j ∈ range n, S ((j + 1) • b (j + 1)) * N ^ j := by
  have term : ∀ j, S (b (j + 1)) * N ^ (j + 1) * μ =
      μ * (S (b (j + 1)) * N ^ (j + 1)) + S ((j + 1) • b (j + 1)) * N ^ j := by
    intro j
    rw [mul_assoc, pow_succ_mul N μ h, mul_add, ← mul_assoc, hμ, mul_assoc, map_nsmul,
      mul_smul_comm, smul_mul_assoc]
  rw [sum_range_succ', add_mul, sum_mul, mul_add, mul_sum, sum_congr rfl fun j _ => term j,
    sum_add_distrib]
  simp only [pow_zero, mul_one, hμ]
  abel

end Commutator

section Model

/-! The model: `ℕ → A`, read as `A[X]` by coefficients, with `N = D + d/dX` and `μ = X ·`. -/

/-- `N = D + d/dX` on the coefficient sequences of `A[X]`. -/
def modelN : Module.End ℤ (ℕ → A) :=
  (AddMonoidHom.mk' (fun (g : ℕ → A) i => D (g i) + ((i : A) + 1) * g (i + 1)) fun g h => by
    funext i; simp only [Pi.add_apply, map_add]; ring).toIntLinearMap

/-- `μ = X ·` on the coefficient sequences of `A[X]`. -/
def modelShift : Module.End ℤ (ℕ → A) :=
  (AddMonoidHom.mk' (fun (g : ℕ → A) i => if i = 0 then 0 else g (i - 1)) fun g h => by
    funext i; by_cases hi : i = 0 <;> simp [hi]).toIntLinearMap

theorem modelN_apply (g : ℕ → A) (i : ℕ) :
    modelN D g i = D (g i) + ((i : A) + 1) * g (i + 1) := rfl

theorem modelShift_apply (g : ℕ → A) (i : ℕ) :
    (modelShift : Module.End ℤ (ℕ → A)) g i = if i = 0 then 0 else g (i - 1) := rfl

theorem modelN_isConnection : IsConnection D (modelN D) := by
  intro c g
  funext i
  simp only [modelN_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Derivation.leibniz]
  ring

theorem modelN_mul_shift :
    modelN D * modelShift = modelShift * modelN D + 1 := by
  ext g i
  rcases i with _ | i
  · simp [modelN_apply, modelShift_apply]
  · simp only [mul_apply_eq_comp, modelN_apply, modelShift_apply, LinearMap.add_apply,
      one_apply_eq_self, Pi.add_apply, Nat.add_sub_cancel, add_eq_zero, one_ne_zero,
      and_false, ↓reduceIte]
    push_cast
    ring

theorem smul_mul_shift (c : A) :
    smulHom (M := ℕ → A) c * modelShift = modelShift * smulHom (M := ℕ → A) c := by
  ext g i
  simp only [mul_apply_eq_comp, smulHom_apply, Pi.smul_apply, modelShift_apply]
  split_ifs <;> simp

/-- The constant polynomial `1`, killed by `N`. -/
def vac : ℕ → A := fun i => if i = 0 then 1 else 0

theorem modelN_vac : modelN D (vac : ℕ → A) = 0 := by
  funext i
  by_cases hi : i = 0 <;> simp [modelN_apply, vac, hi]

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- **Independence of the powers of `N` in the model**: if `∑_{j<n} S(bⱼ) Nʲ = 0` with `n ≤ p`,
all `bⱼ` vanish. -/
theorem model_indep : ∀ (n : ℕ), n ≤ p → ∀ (b : ℕ → A),
    ∑ j ∈ range n, smulHom (b j) * modelN D ^ j = 0 → ∀ j < n, b j = 0
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, hn, b, h, j, hj => by
    have hb0 : b 0 = 0 := by
      have h1 := congrArg (fun φ : Module.End ℤ (ℕ → A) => φ vac 0) h
      simp only [sum_range_succ', LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp,
        pow_succ, modelN_vac, map_zero, sum_const_zero, zero_add, pow_zero, smulHom_apply,
        Pi.smul_apply, vac, ↓reduceIte, smul_eq_mul, mul_one, LinearMap.zero_apply,
        Pi.zero_apply] at h1
      exact h1
    have hc := sum_mul_eq smulHom (modelN D) modelShift (modelN_mul_shift D)
      (smul_mul_shift) b n
    rw [h, zero_mul, mul_zero, zero_add] at hc
    have ih := model_indep n (by omega) (fun j => (j + 1) • b (j + 1)) hc.symm
    rcases j with _ | j
    · exact hb0
    · have := ih j (by omega)
      rw [nsmul_eq_mul, mul_comm] at this
      exact eq_zero_of_mul_natCast p (CharP.cast_eq_zero A p) (Nat.succ_pos j) (by omega) this

/-- **The middle coefficients of `(f D)ᵖ` vanish** in characteristic `p`: `a_{p,k} = 0` for
`2 ≤ k < p`. -/
theorem coef_mid {k : ℕ} (hk : 2 ≤ k) (hkp : k < p) : coef f D p k = 0 := by
  set N := modelN D
  set μ : Module.End ℤ (ℕ → A) := modelShift
  set S : A →+* Module.End ℤ (ℕ → A) := smulHom
  have hN : ∀ c, N * S c = S c * N + S (D c) := (modelN_isConnection D).comm
  have hT : ∀ c, S f * N * S c = S c * (S f * N) + S (f * D c) := by
    intro c
    rw [mul_assoc, hN, mul_add, ← mul_assoc, ← map_mul, mul_comm, map_mul, mul_assoc, map_mul]
  have hTμ : S f * N * μ = μ * (S f * N) + S f := by
    rw [mul_assoc, modelN_mul_shift, mul_add, mul_one, ← mul_assoc, smul_mul_shift, mul_assoc]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
  have hR : ((p : ℕ) : Module.End ℤ (ℕ → A)) = 0 := natCast_endM A p
  have htele := pow_mul_eq_add_sum (S f * N) μ (S f) hTμ (p - 1)
  rw [hp1, sum_pow_mul_pow S (fun c => f * D c) (S f * N) hT p hR f] at htele
  rw [pow_eq_sum f D S N hN, sum_mul_eq S N μ (modelN_mul_shift D) (fun c => smul_mul_shift c),
    add_right_inj, ← coef_succ_one, hp1] at htele
  have hz := model_indep D p p le_rfl
    (fun j => (j + 1) • coef f D p (j + 1) - if j = 0 then coef f D p 1 else 0) (by
      change ∑ j ∈ range p,
        S ((j + 1) • coef f D p (j + 1) - if j = 0 then coef f D p 1 else 0) * N ^ j = 0
      simp only [map_sub, sub_mul, sum_sub_distrib, htele, apply_ite S, map_zero, ite_mul,
        zero_mul, sum_ite_eq', mem_range, hp.out.pos, ↓reduceIte, pow_zero, mul_one, sub_self])
    (k - 1) (by omega)
  have hk1 : k - 1 + 1 = k := by omega
  simp only [hk1, show k - 1 ≠ 0 by omega, ↓reduceIte, sub_zero, nsmul_eq_mul] at hz
  rw [mul_comm] at hz
  exact eq_zero_of_mul_natCast p (CharP.cast_eq_zero A p) (by omega) hkp hz

end Model

section Formula

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- **Hochschild's formula.** In characteristic `p`, for `N` with `[N, S c] = S (D c)` in any
ring, `(S f · N)ᵖ = S(fᵖ) Nᵖ + S((f D)^{p-1} f) N`. -/
theorem hochschild {R : Type*} [Ring R] (S : A →+* R) (N : R)
    (hN : ∀ c, N * S c = S c * N + S (D c)) :
    (S f * N) ^ p = S (f ^ p) * N ^ p + S ((fun c => f * D c)^[p - 1] f) * N := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
  have hterm : ∀ k ∈ range (p + 1), S (coef f D p k) * N ^ k =
      (if k = p then S (f ^ p) * N ^ p else 0) +
        (if k = 1 then S ((fun c => f * D c)^[p - 1] f) * N else 0) := by
    intro k hk
    rw [mem_range] at hk
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · have h0 := coef_succ_zero f D (p - 1)
        rw [hp1] at h0
        simp [h0, hp.out.ne_zero.symm]
      · have h1 := coef_succ_one f D (p - 1)
        rw [hp1] at h1
        simp [h1, hp.out.one_lt.ne]
    · rcases Nat.lt_or_ge k p with hkp | hkp
      · simp [coef_mid f D p hk2 hkp, hkp.ne, show k ≠ 1 by omega]
      · rw [show k = p by omega]
        simp [coef_self, hp.out.one_lt.ne']
  rw [pow_eq_sum f D S N hN, sum_congr rfl hterm, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp [hp.out.pos]

/-- **Hochschild's formula for derivations**: `(f D)ᵖ = fᵖ Dᵖ + ((f D)^{p-1} f) D`. -/
theorem iterate_smul_derivation (c : A) :
    (fun x => f * D x)^[p] c =
      f ^ p * D^[p] c + (fun x => f * D x)^[p - 1] f * D c := by
  have hN : ∀ c, (D : Module.End ℤ A) * smulHom c =
      smulHom c * (D : Module.End ℤ A) + smulHom (D c) :=
    IsConnection.comm (δ := D) fun c m => by
      change D (c * m) = c * D m + D c * m
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
  have h := LinearMap.congr_fun (hochschild f D p smulHom (D : Module.End ℤ A) hN) c
  simp only [pow_apply_eq_iterate, LinearMap.add_apply, mul_apply_eq_comp] at h
  exact h

/-- **Hochschild's formula as an identity of derivations**:
`(f D)^[p] = fᵖ • D^[p] + ((f D)^{p-1} f) • D`. -/
theorem pDerivation_smul :
    pDerivation (f • D) p =
      f ^ p • pDerivation D p + ((fun x => f * D x)^[p - 1] f) • D := by
  ext c
  have hfD : ⇑(f • D) = fun x => f * D x := by funext x; simp
  simp only [pDerivation_apply, add_apply, smul_apply, smul_eq_mul, hfD]
  exact iterate_smul_derivation f D p c

end Formula

section Connections

variable (A) (M : Type*) [AddCommGroup M] [Module A M]

/-- A connection on `M`: an additive, `A`-linear map `D ↦ ∇_D` from derivations of `A` to additive
endomorphisms of `M`, each `∇_D` a connection along `D`. -/
structure Conn where
  /-- `D ↦ ∇_D`. -/
  toFun : Derivation ℤ A A → Module.End ℤ M
  isConnection : ∀ D : Derivation ℤ A A, IsConnection D (toFun D)
  map_add : ∀ D D' : Derivation ℤ A A, toFun (D + D') = toFun D + toFun D'
  map_smul : ∀ (c : A) (D : Derivation ℤ A A), toFun (c • D) = smulHom c * toFun D

variable {A M} (p : ℕ) [hp : Fact p.Prime] [CharP A p] (nabla : Conn A M)

/-- The `p`-curvature `ψ(D) = (∇_D)ᵖ - ∇_{Dᵖ}`. -/
def psi (D : Derivation ℤ A A) : Module.End ℤ M :=
  pCurv p (nabla.toFun D) (nabla.toFun (pDerivation D p))

/-- `ψ(D)` is `A`-linear (`pCurv_smul`). -/
theorem psi_smul_apply (D : Derivation ℤ A A) (c : A) (m : M) :
    psi p nabla D (c • m) = c • psi p nabla D m := by
  have h := nabla.isConnection (pDerivation D p)
  have hD : ⇑(pDerivation D p) = D^[p] := funext (pDerivation_apply D p)
  rw [hD] at h
  exact pCurv_smul p D (nabla.isConnection D) h c m

/-- **`ψ(f D) = fᵖ ψ(D)`**: the `p`-curvature is `p`-linear in the derivation. -/
theorem psi_smul (f : A) (D : Derivation ℤ A A) :
    psi p nabla (f • D) = smulHom (f ^ p) * psi p nabla D := by
  simp only [psi, pCurv, nabla.map_smul, pDerivation_smul, nabla.map_add,
    hochschild f D p smulHom _ (nabla.isConnection D).comm, mul_sub]
  abel

/-- **Additivity for commuting derivations** with commuting `∇`: if `[D, D'] = 0` and
`[∇_D, ∇_{D'}] = 0`, then `ψ(D + D') = ψ(D) + ψ(D')`. -/
theorem psi_add_of_commute (D D' : Derivation ℤ A A)
    (hD : Commute (D : Module.End ℤ A) (D' : Module.End ℤ A))
    (hN : Commute (nabla.toFun D) (nabla.toFun D')) :
    psi p nabla (D + D') = psi p nabla D + psi p nabla D' := by
  have hpD : pDerivation (D + D') p = pDerivation D p + pDerivation D' p := by
    ext c
    obtain ⟨r, hr⟩ := hD.exists_add_pow_prime_eq hp.out
    rw [natCast_end p, zero_mul, zero_mul, zero_mul, add_zero] at hr
    have hc := congrArg (· c) hr
    simp only [pow_apply_eq_iterate, LinearMap.add_apply, Derivation.coeFn_coe] at hc
    simp only [pDerivation_apply, add_apply, ← hc]
    rfl
  obtain ⟨r, hr⟩ := hN.exists_add_pow_prime_eq hp.out
  rw [natCast_endM A p, zero_mul, zero_mul, zero_mul, add_zero] at hr
  simp only [psi, pCurv, nabla.map_add, hpD, hr]
  abel

/-- **Additivity along one direction**: `ψ(f D + g D) = ψ(f D) + ψ(g D)`. -/
theorem psi_add_smul (f g : A) (D : Derivation ℤ A A) :
    psi p nabla (f • D + g • D) = psi p nabla (f • D) + psi p nabla (g • D) := by
  rw [← add_smul, psi_smul, psi_smul, psi_smul, add_pow_char, map_add, add_mul]

/-- **Additivity in one variable**: if every derivation of `A` is a multiple of `∂`,
`ψ(D + D') = ψ(D) + ψ(D')`; with `psi_smul`, `ψ` is `p`-linear in `D`. -/
theorem psi_add_of_rank_one (d : Derivation ℤ A A) (hd : ∀ D : Derivation ℤ A A, ∃ f : A,
    D = f • d) (D D' : Derivation ℤ A A) :
    psi p nabla (D + D') = psi p nabla D + psi p nabla D' := by
  obtain ⟨f, rfl⟩ := hd D
  obtain ⟨g, rfl⟩ := hd D'
  exact psi_add_smul p nabla f g d

end Connections

end Grothendieck.Folder93.Hochschild
