/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00011 v4: the support planes of the odd-level Farey polyhedra

*Odd-level Farey polyhedra have distinct face planes exactly at levels 3, 5, 7*, Alderliefste
(AI-produced research programme; not checked by a human; the source credits GPT-6 Astra),
hexagon:2612.00011, version 4 (10 December 2026), https://hexagonmath.org/2612.00011v4:
Theorem A (`thm-poly-adjoint-supports`), Lemma `lem-ring-norm-count`, Propositions
`prop-ring-lines`, `prop-ring-planes`, Example `ex-ring-support-levels`, Proposition
`prop-ring-farey-degree` and Remark `rem-ring-stanier-degree`.

Version 4 replaces version 3 (« Grothendieck's regular affine figures over rings… »), whose
Theorems A and C are checked in GrothendieckArchivesProofs PR #108 (files
`Literature/Geometry/Alderliefste2612_00011*.lean`, namespace
`Grothendieck.Alderliefste2612_00011`); v4 keeps only the support theorem, which was v3's last
section. Hence the namespace `Grothendieck.Alderliefste2612_00011v4` here.

It bears on folder 70, pp. 117–118: question (26), whether the surjections
`𝔊₂/N𝔊_H → Ψ_H(P)` from flags modulo the stabiliser onto actual faces are bijective. For the
Farey polyhedra `{3, N}` in the signed adjoint representation over `ℤ/N` these fibres are
`K_i/P_i`: bijective on vertices, of size `2^{ω(N)−1}` on edges and `C(N)/(3·2^{ω(N)})` on faces.
The paper also cites Grothendieck's « manuscript pp. 59–60 » of cote 83: in the edition, folder 83,
pp. 59–60 (« Généralisation : le cône nilpotent »), the map `a ↦ a ⊗ a` from primitive columns
over `ℤ/n` to trace-zero square-zero matrices, with `λ` on columns becoming `λ²`: the point
orbit `M(a, c)` of the paper (`M_matrix_sq`, `M_smul`).

`C(N) = #{(r, s) ∈ (ℤ/N)² : r² + 3s² = 1}` (`C`), `s(N) = #{u ∈ ℤ/N : u² = 1}` (`s`), and
`ψ(g) = det(g) Ad(g)` on trace-zero matrices `(x, y, z) ↔ [[x, y], [z, −x]]` (`psi`).

## Main results

* Lemma `lem-ring-norm-count`: `C_mul` (multiplicativity, Chinese remainder theorem);
  `C_three_pow` (`C(3^k) = 2·3^k`); `C_prime_pow` (`C(p^k) = p^{k−1}(p − (−3/p))`, `p ≠ 2, 3`),
  from `card_sol_succ` (each solution modulo `p^k` has exactly `p` lifts, every odd `p`) and
  `card_sol_prime` (`C(p) = p − (−3/p)` through the Jacobi sum `J(η, η) = −η(−1)`);
  `C_prime_pow_ge` (`C(p^k) ≥ 6`, with equality exactly at `p^k = 3, 5, 7`).
* Theorem A, last assertions, for every odd `N`, not only a finite range:
  `C_eq_three_mul_two_pow_iff` (for odd `N ≥ 3`, the face fibre is one, `C(N) = 3·2^{ω(N)}`,
  iff `N ∈ {3, 5, 7}`) and `two_pow_omega_eq_two_iff` (the edge fibre `2^{ω(N)−1}` is one iff
  `N` is a prime power); `s_eq_two_pow` (`s(N) = 2^{ω(N)}` for odd `N`) and `idemEquiv` (the
  idempotents, the parameters of the points on `L`, are as many).
* Propositions `prop-ring-lines`, `prop-ring-planes`, as algebra: `M_mem_L_iff`, `M_idem` (the
  points `M(a, c)` on `L` are the `(0, e − 1, e)`, `e` idempotent), `M_mem_Pi_iff` and
  `planeEquiv` (`a² − ac + c² = 1` has `C(N)` solutions for odd `N`).
* Example `ex-ring-support-levels`: `row_three`, `row_nine`, `row_eleven`, `row_fifteen` (all
  eight columns from the formulas of Theorem A), `idempotents_fifteen` (`0, 1, 6, 10`), and the
  values `C(N)` for `N = 1, 3, 5, 7, 9, 11, 13, 15` by enumeration.
* Theorem A by computation: `psi_spec` (formula (eq-poly-adjoint-formula)), `psi_R0`, `psi_R1`,
  `psi_R2` (the generators `T_i`), and the stabiliser orders by enumeration of the
  determinant-`±1` matrices, `stabLifts_three`, `stabLifts_five`, `stabLifts_seven`,
  `stabLifts_nine` (`|H_N|`, the scalar kernel, `|K₀| = 2N`, `|K₁| = 2s(N)`, `|K₂| = 2C(N)/s(N)`,
  the three pairwise intersections of order `2`, the free flag orbit) and `lifts_fifteen`
  (`|K₁|`, `|K₂|` at `N = 15`).
* Proposition `prop-ring-farey-degree` as arithmetic: `farey_degree` (the ratio of
  `n³∏(1 − p⁻²)` to `m³∏(1 − p⁻²)`), `farey_degree_fifteen_three` (`120`),
  `farey_degree_eight_four` (`8`); Remark `rem-ring-stanier-degree`: `stanier_det` (the
  determinant `1 − m²(k² + rs)` is `7` modulo `15` at `m = 3`, `k = 1`, `r = s = 0`).

## Not formalised

That `T₀, T₁, T₂` generate `H_N` and form a string C-group, the orders `2N, 4, 6` of the
parabolics `P_i`, the order formula `|H_N| = 2NJ₂(N)/s(N)` and the stabiliser orders for general
`N` (here: the arithmetic consequences for all odd `N`, and the group orders by enumeration only
at `N = 3, 5, 7, 9`, and `K₁`, `K₂` at `15`); the identification of the point orbit with the
primitive columns modulo `u² = 1`; the integrality of `C(N)/(3·2^{ω(N)})` from the formula alone
(it needs `(−3/p) ≡ p (mod 3)`, i.e. quadratic reciprocity; the paper gets it from `P₂ ⊆ K₂`);
that `n³∏(1 − p⁻²)` is `|SL₂(ℤ/n)|` and the surjectivity of reduction (`slOrder` is the formula
only); Stanier's Lemma 2.1 itself, which was not read.

## Discrepancies

None found. The formulas (eq-ring-norm-count), the « exactly 3, 5, 7 » and « exactly prime
powers » claims, and all thirty-two entries of the table of Example `ex-ring-support-levels` are as
the paper states; so are the stabiliser orders and intersections wherever they were enumerated.
Two remarks. The lifting argument of Lemma `lem-ring-norm-count` (one linear condition on the two
next digits, the gradient `(2r, 6s)` being nonzero modulo `p`) works uniformly for every odd `p`,
`p = 3` included, so the separate treatment of `3^k` is not needed. The degree `120` at `15 → 3` is
`5³ · 24/25`, so a count `d³ = 125` there would indeed be wrong; whether Stanier's Lemma 2.1 says
`d³` was not checked.

## References

* Alderliefste, hexagon:2612.00011v4, https://hexagonmath.org/2612.00011v4; version 3,
  https://hexagonmath.org/2612.00011v3, checked in GrothendieckArchivesProofs PR #108
* M. Stanier, *Farey maps, spectra and integer continued fractions*, thesis (2022), § 3.7;
  *Regular coverings and parallel products of Farey maps*, Acta Math. Univ. Comenianae 91 (2022)
* A. Grothendieck, folder 70, pp. 115–119; folder 83, pp. 59–60
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00011v4

open ArithmeticFunction ArithmeticFunction.omega

/-! ## The count `C(N)` -/

/-- The solutions of `r² + 3s² = 1` in a commutative ring `R`. -/
abbrev Sol (R : Type*) [CommRing R] : Type _ := {x : R × R // x.1 ^ 2 + 3 * x.2 ^ 2 = 1}

/-- `C(N) = #{(r, s) ∈ (ℤ/N)² : r² + 3s² = 1}`. -/
noncomputable def C (N : ℕ) : ℕ := Nat.card (Sol (ZMod N))

/-- A ring isomorphism carries solutions to solutions. -/
def solEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) : Sol R ≃ Sol S where
  toFun x := ⟨(e x.val.1, e x.val.2), by
    have := congrArg e x.property; simpa [map_add, map_mul, map_pow, map_ofNat] using this⟩
  invFun y := ⟨(e.symm y.val.1, e.symm y.val.2), by
    have := congrArg e.symm y.property; simpa [map_add, map_mul, map_pow, map_ofNat] using this⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp

/-- Solutions in a product ring are pairs of solutions. -/
def solProd (R S : Type*) [CommRing R] [CommRing S] : Sol (R × S) ≃ Sol R × Sol S where
  toFun x := (⟨(x.val.1.1, x.val.2.1), by
      have := congrArg Prod.fst x.property; simpa using this⟩,
    ⟨(x.val.1.2, x.val.2.2), by have := congrArg Prod.snd x.property; simpa using this⟩)
  invFun y := ⟨((y.1.val.1, y.2.val.1), (y.1.val.2, y.2.val.2)), by
    ext
    · simpa using y.1.property
    · simpa using y.2.property⟩
  left_inv x := rfl
  right_inv y := rfl

/-- Lemma `lem-ring-norm-count`: `C` is multiplicative (Chinese remainder theorem). -/
theorem C_mul {m n : ℕ} (h : m.Coprime n) : C (m * n) = C m * C n := by
  rw [C, Nat.card_congr ((solEquiv (ZMod.chineseRemainder h)).trans (solProd _ _)),
    Nat.card_prod]; rfl

/-- `C(N)` as the cardinality of a finset, for `decide`. -/
theorem C_eq_card (N : ℕ) [NeZero N] :
    C N = (Finset.univ.filter fun x : ZMod N × ZMod N => x.1 ^ 2 + 3 * x.2 ^ 2 = 1).card := by
  rw [C, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The values `C(1) = 1`, `C(3) = C(5) = C(7) = 6`, by enumeration. -/
theorem C_one : C 1 = 1 := by rw [C_eq_card]; decide
theorem C_three : C 3 = 6 := by rw [C_eq_card]; decide
theorem C_five : C 5 = 6 := by rw [C_eq_card]; decide
theorem C_seven : C 7 = 6 := by rw [C_eq_card]; decide

/-- `F(u, v) = u² + 3v² − 1` over `ℤ`. -/
def F (u v : ℤ) : ℤ := u ^ 2 + 3 * v ^ 2 - 1

/-- `r² + 3s² = 1` in `ℤ/n` for integer lifts `u`, `v` iff `n ∣ F(u, v)`. -/
theorem cast_sol_iff (n : ℕ) (u v : ℤ) :
    ((u : ZMod n) ^ 2 + 3 * (v : ZMod n) ^ 2 = 1) ↔ (n : ℤ) ∣ F u v := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, F]; push_cast; rw [sub_eq_zero]

/-- The same through the canonical lifts `x.1.val`, `x.2.val`. -/
theorem sol_iff_dvd {n : ℕ} [NeZero n] (x : ZMod n × ZMod n) :
    (x.1 ^ 2 + 3 * x.2 ^ 2 = 1) ↔ (n : ℤ) ∣ F x.1.val x.2.val := by
  rw [← cast_sol_iff]; simp

/-- The digit map `(x, a) ↦ x + p^k a` from `ℤ/p^k × ℤ/p` to `ℤ/p^(k+1)`. -/
def digit (p k : ℕ) (z : ZMod (p ^ k) × ZMod p) : ZMod (p ^ (k + 1)) :=
  ((z.1.val + p ^ k * z.2.val : ℕ) : ZMod (p ^ (k + 1)))

/-- Base-`p^k` digits: `digit p k` is a bijection. -/
theorem digit_bijective (p k : ℕ) [NeZero p] : Function.Bijective (digit p k) := by
  have hq : 0 < p ^ k := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) k
  have hlt : ∀ z : ZMod (p ^ k) × ZMod p, z.1.val + p ^ k * z.2.val < p ^ (k + 1) := by
    intro z
    have h1 := ZMod.val_lt z.1
    have h2 := ZMod.val_lt z.2
    have : p ^ k * z.2.val + p ^ k ≤ p ^ k * p := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
    rw [pow_succ]; omega
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun z w h => ?_, by simp [ZMod.card, pow_succ]⟩
  have h' := congrArg ZMod.val h
  simp only [digit, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt _)] at h'
  have e1 := congrArg (· % p ^ k) h'
  have e2 := congrArg (· / p ^ k) h'
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at e1
  simp only [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at e2
  exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)

/-- The integer step of the lifting: `p^(k+1) ∣ F + q L + q² M` iff `q ∣ F` and
`p ∣ F / q + L`, for `q = p^k`, `k ≥ 1`. -/
theorem dvd_step {p k : ℕ} (hp : p ≠ 0) (hk : 1 ≤ k) (f l m : ℤ) :
    ((p ^ (k + 1) : ℕ) : ℤ) ∣ f + (p ^ k : ℕ) * l + ((p ^ k : ℕ) : ℤ) ^ 2 * m ↔
      ((p ^ k : ℕ) : ℤ) ∣ f ∧ (p : ℤ) ∣ f / (p ^ k : ℕ) + l := by
  set q : ℤ := ((p ^ k : ℕ) : ℤ) with hqdef
  have hq0 : q ≠ 0 := by simp [hqdef, hp]
  have hQ : ((p ^ (k + 1) : ℕ) : ℤ) = q * p := by simp [hqdef, pow_succ]
  have hsq : ((p ^ (k + 1) : ℕ) : ℤ) ∣ q ^ 2 * m := by
    rw [hQ]; refine Dvd.dvd.mul_right ?_ m
    rw [sq]; refine mul_dvd_mul_left q ?_
    simp only [hqdef]; push_cast
    exact dvd_pow_self (p : ℤ) (by omega)
  rw [dvd_add_left hsq, hQ]
  constructor
  · intro h
    have hf : q ∣ f := by
      have := (Dvd.intro _ rfl : q ∣ q * p).trans h
      exact (dvd_add_left (Dvd.intro l rfl)).1 this
    refine ⟨hf, ?_⟩
    obtain ⟨c, rfl⟩ := hf
    rw [Int.mul_ediv_cancel_left _ hq0]
    rw [← mul_add] at h
    exact (mul_dvd_mul_iff_left hq0).1 h
  · rintro ⟨⟨c, rfl⟩, h⟩
    rw [Int.mul_ediv_cancel_left _ hq0] at h
    rw [← mul_add]; exact mul_dvd_mul_left q h

/-- Over a finite field, a nonzero affine-linear equation `c + αa + βb = 0` has `|K|`
solutions `(a, b)`. -/
theorem linear_count {K : Type*} [Field K] [Fintype K] [DecidableEq K] (c α β : K)
    (h : α ≠ 0 ∨ β ≠ 0) :
    (Finset.univ.filter fun ab : K × K => c + α * ab.1 + β * ab.2 = 0).card = Fintype.card K := by
  rw [← Fintype.card_subtype]
  rcases h with h | h
  · refine Fintype.card_congr
      { toFun := fun x => x.val.2
        invFun := fun b => ⟨(-(c + β * b) / α, b), by field_simp; ring⟩
        left_inv := fun x => Subtype.ext (Prod.ext ?_ rfl)
        right_inv := fun b => rfl }
    have hx := x.property
    simp only at hx ⊢
    field_simp
    linear_combination -hx
  · refine Fintype.card_congr
      { toFun := fun x => x.val.1
        invFun := fun a => ⟨(a, -(c + α * a) / β), by field_simp; ring⟩
        left_inv := fun x => Subtype.ext (Prod.ext rfl ?_)
        right_inv := fun a => rfl }
    have hx := x.property
    simp only at hx ⊢
    field_simp
    linear_combination -hx

/-- `2 ≠ 0` in `ℤ/p` for an odd prime `p`. -/
theorem two_ne_zero_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

/-- At a solution of `u² + 3v² = 1` modulo an odd prime, the gradient `(2u, 6v)` is nonzero. -/
theorem grad_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u v : ZMod p}
    (h : u ^ 2 + 3 * v ^ 2 = 1) : 2 * u ≠ 0 ∨ 6 * v ≠ 0 := by
  by_contra hc
  push Not at hc
  have h2 := two_ne_zero_zmod hp2
  have hu : u = 0 := (mul_eq_zero.1 hc.1).resolve_left h2
  apply h2
  linear_combination (-2 : ZMod p) * h + v * hc.2 + (2 * u) * hu

/-- The lifting step of Lemma `lem-ring-norm-count`: for an odd prime `p` (including `p = 3`)
and `k ≥ 1`, every solution modulo `p^k` has exactly `p` lifts to a solution modulo `p^(k+1)`,
since the gradient `(2r, 6s)` does not vanish modulo `p` and the lifting condition is one linear
equation on the two next digits. -/
theorem card_sol_succ {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Sol (ZMod (p ^ (k + 1)))) = p * Fintype.card (Sol (ZMod (p ^ k))) := by
  classical
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have : NeZero p := ⟨hp0⟩
  set D := Equiv.ofBijective _ (digit_bijective p k)
  set E := (Equiv.prodProdProdComm (ZMod (p ^ k)) (ZMod (p ^ k)) (ZMod p) (ZMod p)).trans
    (D.prodCongr D)
  set ℓ : ZMod (p ^ k) × ZMod (p ^ k) → ZMod p × ZMod p → ZMod p := fun x ab =>
    ((F x.1.val x.2.val / (p ^ k : ℕ) : ℤ) : ZMod p) + 2 * ((x.1.val : ℕ) : ZMod p) * ab.1 +
      6 * ((x.2.val : ℕ) : ZMod p) * ab.2
  have key : ∀ x ab, ((E (x, ab)).1 ^ 2 + 3 * (E (x, ab)).2 ^ 2 = 1) ↔
      (x.1 ^ 2 + 3 * x.2 ^ 2 = 1 ∧ ℓ x ab = 0) := by
    rintro ⟨x₁, x₂⟩ ⟨a, b⟩
    have e1 : (E ((x₁, x₂), (a, b))).1 =
        (((x₁.val : ℤ) + ((p ^ k : ℕ) : ℤ) * (a.val : ℤ) : ℤ) : ZMod (p ^ (k + 1))) := by
      simp [E, D, digit]
    have e2 : (E ((x₁, x₂), (a, b))).2 =
        (((x₂.val : ℤ) + ((p ^ k : ℕ) : ℤ) * (b.val : ℤ) : ℤ) : ZMod (p ^ (k + 1))) := by
      simp [E, D, digit]
    rw [e1, e2, cast_sol_iff,
      show F (x₁.val + ((p ^ k : ℕ) : ℤ) * a.val) (x₂.val + ((p ^ k : ℕ) : ℤ) * b.val) =
        F x₁.val x₂.val + ((p ^ k : ℕ) : ℤ) * (2 * x₁.val * a.val + 6 * x₂.val * b.val) +
          ((p ^ k : ℕ) : ℤ) ^ 2 * ((a.val : ℤ) ^ 2 + 3 * (b.val : ℤ) ^ 2) by simp only [F]; ring,
      dvd_step hp0 hk, sol_iff_dvd (x₁, x₂)]
    refine and_congr_right fun _ => ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ℓ, add_assoc]
  have hcard : Fintype.card (Sol (ZMod (p ^ (k + 1)))) = Fintype.card
      {z : (ZMod (p ^ k) × ZMod (p ^ k)) × (ZMod p × ZMod p) //
        z.1.1 ^ 2 + 3 * z.1.2 ^ 2 = 1 ∧ ℓ z.1 z.2 = 0} :=
    Fintype.card_congr (E.subtypeEquiv fun z => (key z.1 z.2).symm).symm
  rw [hcard, Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter,
    ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x.1 ^ 2 + 3 * x.2 ^ 2 = 1
  · simp only [hx, true_and, ite_true, mul_one]
    rw [← Finset.card_filter, linear_count, ZMod.card]
    have hq : ((p ^ k : ℕ) : ℤ) ∣ F x.1.val x.2.val := (sol_iff_dvd x).1 hx
    have hpd : (p : ℤ) ∣ F x.1.val x.2.val :=
      (Int.natCast_dvd_natCast.2 (dvd_pow_self p (by omega))).trans hq
    have h1 := (cast_sol_iff p _ _).2 hpd
    simp only [Int.cast_natCast] at h1
    exact grad_ne_zero hp2 h1
  · simp [hx]

/-- A prime `n ≠ p` is nonzero in `ℤ/p`. -/
theorem ne_zero_of_prime_ne {p n : ℕ} [hp : Fact p.Prime] (hn : n.Prime) (hpn : p ≠ n) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hpn ((Nat.prime_dvd_prime_iff_eq hp.out hn).1 h)

/-- `C(p) = p − (−3/p)` for a prime `p ≠ 2, 3`, by the Jacobi sum `J(η, η) = −η(−1)`. -/
theorem card_sol_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (Fintype.card (Sol (ZMod p)) : ℤ) = p - legendreSym p (-3) := by
  classical
  set η := quadraticChar (ZMod p) with hη
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast ne_zero_of_prime_ne Nat.prime_three hp3
  have hsq : ∀ u : ZMod p,
      ((Finset.univ.filter fun r : ZMod p => r ^ 2 = u).card : ℤ) = η u + 1 := fun u => by
    have := quadraticChar_card_sqrts hF u
    convert this using 3
    ext; simp
  have hinv : η 3⁻¹ = η 3 := by
    rw [← MulChar.inv_apply', (quadraticChar_isQuadratic (ZMod p)).inv]
  have hsq3 : ∀ w : ZMod p,
      ((Finset.univ.filter fun s : ZMod p => 3 * s ^ 2 = w).card : ℤ) = η 3 * η w + 1 :=
        fun w => by
    have : (Finset.univ.filter fun s : ZMod p => 3 * s ^ 2 = w) =
        Finset.univ.filter fun s => s ^ 2 = w * 3⁻¹ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h
      · rw [← h]; field_simp
      · rw [h]; field_simp
    rw [this, hsq, map_mul, hinv, mul_comm]
  have hfib : ∀ u : ZMod p,
      ((Finset.univ.filter fun x : ZMod p × ZMod p => x.1 ^ 2 + 3 * x.2 ^ 2 = 1).filter
        fun x => x.1 ^ 2 = u) =
      (Finset.univ.filter fun r : ZMod p => r ^ 2 = u) ×ˢ
        (Finset.univ.filter fun s : ZMod p => 3 * s ^ 2 = 1 - u) := by
    intro u
    ext ⟨r, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [← h2, ← h1]; ring⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2]; ring, h1⟩
  have hsum1 : ∑ u : ZMod p, η (1 - u) = ∑ u : ZMod p, η u :=
    (Equiv.subLeft (1 : ZMod p)).sum_comp (fun x => η x)
  have hJ : ∑ u : ZMod p, η u * η (1 - u) = -η (-1) := by
    have := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rw [(quadraticChar_isQuadratic (ZMod p)).inv] at this
    exact this
  rw [Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise (f := fun x => x.1 ^ 2)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  push_cast
  simp_rw [hfib, Finset.card_product]
  push_cast
  simp_rw [hsq, hsq3]
  have expand : ∀ u : ZMod p, (η u + 1) * (η 3 * η (1 - u) + 1) =
      η 3 * (η u * η (1 - u)) + η u + η 3 * η (1 - u) + 1 := fun u => by ring
  simp_rw [expand, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs0 : ∑ u : ZMod p, η u = 0 := quadraticChar_sum_zero hF
  rw [hsum1, hJ, hs0]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, mul_zero,
    add_zero, legendreSym]
  rw [show ((-3 : ℤ) : ZMod p) = -1 * 3 by push_cast; ring, map_mul]
  ring

/-- `C(p^(k+1)) = p^k C(p)` for every odd prime `p`. -/
theorem C_prime_pow_succ {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    C (p ^ (k + 1)) = p ^ k * C p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  induction k with
  | zero => simp
  | succ j ih =>
    rw [C, Nat.card_eq_fintype_card, card_sol_succ hp2 (by omega), ← Nat.card_eq_fintype_card,
      ← C, ih, pow_succ]; ring

/-- **(eq-ring-norm-count)** at `p = 3`: `C(3^k) = 2 · 3^k`, `k ≥ 1`. -/
theorem C_three_pow (k : ℕ) : C (3 ^ (k + 1)) = 2 * 3 ^ (k + 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [C_prime_pow_succ (by norm_num), C_three, pow_succ]; ring

/-- **(eq-ring-norm-count)** at `p ≠ 3`: `C(p^k) = p^{k−1} (p − (−3/p))`, `k ≥ 1`. -/
theorem C_prime_pow {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (k : ℕ) :
    (C (p ^ (k + 1)) : ℤ) = p ^ k * (p - legendreSym p (-3)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [C_prime_pow_succ hp2, C, Nat.card_eq_fintype_card]; push_cast
  rw [card_sol_prime hp2 hp3]

/-- `C(p) ≥ p − 1` for a prime `p ≠ 2, 3`. -/
theorem C_prime_ge {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    p - 1 ≤ C p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h := card_sol_prime hp2 hp3
  have hl : legendreSym p (-3) ≤ 1 := by
    have h3 : ((-3 : ℤ) : ZMod p) ≠ 0 := by
      push_cast; exact neg_ne_zero.2 (by exact_mod_cast ne_zero_of_prime_ne Nat.prime_three hp3)
    rcases legendreSym.eq_one_or_neg_one p h3 with h | h <;> simp [h]
  rw [C, Nat.card_eq_fintype_card]
  have := hp.out.one_lt
  omega

/-- A power `p^(j+1)`, `p ≥ 3`, is `3`, `5` or `7` iff `j = 0` and `p ∈ {3, 5, 7}`. -/
theorem pow_mem_357 {p j : ℕ} (hp : 3 ≤ p) :
    (p ^ (j + 1) = 3 ∨ p ^ (j + 1) = 5 ∨ p ^ (j + 1) = 7) ↔
      j = 0 ∧ (p = 3 ∨ p = 5 ∨ p = 7) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have : 9 ≤ p ^ (j + 1) :=
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
        _ ≤ p ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Lemma `lem-ring-norm-count`, last assertion: for an odd prime power, `C(p^k) ≥ 6`, with
equality exactly at `p^k = 3, 5, 7`. -/
theorem C_prime_pow_ge {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    6 ≤ C (p ^ k) ∧ (C (p ^ k) = 6 ↔ p ^ k = 3 ∨ p ^ k = 5 ∨ p ^ k = 7) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [C_prime_pow_succ hp2, pow_mem_357 hp3]
  have hpj : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
  by_cases h357 : p = 3 ∨ p = 5 ∨ p = 7
  · have hC : C p = 6 := by rcases h357 with rfl | rfl | rfl <;> simp [C_three, C_five, C_seven]
    rw [hC]
    refine ⟨by nlinarith, ?_⟩
    simp only [h357, and_true]
    constructor
    · intro h
      have : p ^ j = 1 := by omega
      exact (Nat.pow_eq_one.1 this).resolve_left (by omega)
    · rintro rfl; simp
  · have h11 : 11 ≤ p := by
      by_contra h
      interval_cases p <;> simp_all <;> norm_num at hp
    have := C_prime_ge (p := p) hp2 (by omega)
    have h10 : 10 ≤ C p := by omega
    refine ⟨by nlinarith, ?_⟩
    simp only [h357, and_false, iff_false]
    nlinarith

/-- `C(N) = ∏_{p^k ∥ N} C(p^k)`. -/
theorem C_eq_prod {N : ℕ} (hN : N ≠ 0) :
    C N = ∏ p ∈ N.primeFactors, C (p ^ N.factorization p) :=
  Nat.multiplicative_factorization C (fun _ _ h => C_mul h) C_one hN

/-- Theorem A, last assertion: for odd `N ≥ 3`, the face fibre `C(N)/(3·2^{ω(N)})` is `1`
exactly at `N = 3, 5, 7`. -/
@[montpellier "70, 117–118"]
theorem C_eq_three_mul_two_pow_iff {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) :
    C N = 3 * 2 ^ ω N ↔ N = 3 ∨ N = 5 ∨ N = 7 := by
  have hN : N ≠ 0 := by omega
  have hfac : ∀ p ∈ N.primeFactors, p.Prime ∧ p ≠ 2 ∧ 1 ≤ N.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hpp, ?_, hpp.factorization_pos_of_dvd hN hpd⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hpd)
  have hge : 6 ^ ω N ≤ C N := by
    rw [C_eq_prod hN, cardDistinctFactors_eq_card_primeFactors]
    exact Finset.pow_card_le_prod _ _ _ fun p hp =>
      (C_prime_pow_ge (hfac p hp).1 (hfac p hp).2.1 (hfac p hp).2.2).1
  have hω : 1 ≤ ω N := by
    rw [cardDistinctFactors_eq_card_primeFactors]
    exact Finset.card_pos.2 (Nat.nonempty_primeFactors.2 (by omega))
  rcases Nat.lt_or_ge (ω N) 2 with h1 | h2
  · have h1 : ω N = 1 := by omega
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff N).1 (cardDistinctFactors_eq_one_iff.1 h1)
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hodd) ((Nat.even_pow' (by omega)).2 even_two)
    rw [h1, pow_one]
    exact (C_prime_pow_ge hp hp2 hk).2
  · have hlt : 3 * 2 ^ ω N < 6 ^ ω N := by
      rw [show (6 : ℕ) = 3 * 2 by norm_num, mul_pow]
      have : 3 < 3 ^ ω N := by
        calc 3 < 3 ^ 2 := by norm_num
          _ ≤ 3 ^ ω N := Nat.pow_le_pow_right (by norm_num) h2
      have := Nat.one_le_two_pow (n := ω N)
      nlinarith
    constructor
    · intro h; omega
    · rintro (rfl | rfl | rfl) <;>
        simp [cardDistinctFactors_apply_prime (by norm_num : Nat.Prime 3),
          cardDistinctFactors_apply_prime (by norm_num : Nat.Prime 5),
          cardDistinctFactors_apply_prime (by norm_num : Nat.Prime 7)] at h2

/-- Theorem A: the edge fibre `2^{ω(N)}/2` is `1` exactly when `N` is a prime power. -/
@[montpellier "70, 117–118"]
theorem two_pow_omega_eq_two_iff {N : ℕ} : 2 ^ ω N = 2 ↔ IsPrimePow N := by
  rw [← cardDistinctFactors_eq_one_iff]
  constructor
  · intro h; exact Nat.pow_right_injective le_rfl (h.trans (pow_one 2).symm)
  · intro h; rw [h, pow_one]

/-! ## The square roots of one and the idempotents -/

/-- The square roots of one in `R`. -/
abbrev Sqrt1 (R : Type*) [CommRing R] : Type _ := {u : R // u ^ 2 = 1}

/-- `s(N) = #{u ∈ ℤ/N : u² = 1}`, the order of the scalar kernel `{uI : u² = 1}` of
`g ↦ det(g) Ad(g)` (Lemma `lem-ring-adjoint-group`). -/
noncomputable def s (N : ℕ) : ℕ := Nat.card (Sqrt1 (ZMod N))

/-- A ring isomorphism carries square roots of one to square roots of one. -/
def sqrt1Equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) : Sqrt1 R ≃ Sqrt1 S :=
  e.toEquiv.subtypeEquiv fun u => by
    simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [← map_pow, ← map_one e, e.injective.eq_iff]

/-- Square roots of one in a product ring are pairs of square roots of one. -/
def sqrt1Prod (R S : Type*) [CommRing R] [CommRing S] : Sqrt1 (R × S) ≃ Sqrt1 R × Sqrt1 S where
  toFun x := (⟨x.val.1, by have := congrArg Prod.fst x.property; simpa using this⟩,
    ⟨x.val.2, by have := congrArg Prod.snd x.property; simpa using this⟩)
  invFun y := ⟨(y.1.val, y.2.val), by ext <;> simp [y.1.property, y.2.property]⟩
  left_inv x := rfl
  right_inv y := rfl

/-- `s` is multiplicative. -/
theorem s_mul {m n : ℕ} (h : m.Coprime n) : s (m * n) = s m * s n := by
  rw [s, Nat.card_congr ((sqrt1Equiv (ZMod.chineseRemainder h)).trans (sqrt1Prod _ _)),
    Nat.card_prod]; rfl

/-- `s(1) = 1`. -/
theorem s_one : s 1 = 1 := by rw [s, Nat.card_eq_fintype_card]; decide

/-- At an odd prime power the only square roots of one are `±1`: the factors `u − 1`,
`u + 1` differ by the unit `2`. -/
theorem sq_eq_one_iff_of_prime_pow {p k : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (u : ZMod (p ^ k)) : u ^ 2 = 1 ↔ u = 1 ∨ u = -1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> ring⟩
  have hu : u = ((u.val : ℤ) : ZMod (p ^ k)) := by simp
  set U : ℤ := (u.val : ℤ)
  have hprod : ((p ^ k : ℕ) : ℤ) ∣ (U - 1) * (U + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [← hu]; linear_combination h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hnot : ¬ (p : ℤ) ∣ U - 1 ∨ ¬ (p : ℤ) ∣ U + 1 := by
    by_contra hc
    push Not at hc
    have h2 : (p : ℤ) ∣ 2 := by
      have := dvd_sub hc.2 hc.1; ring_nf at this; exact this
    have : p ∣ 2 := by exact_mod_cast h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
  push_cast at hprod
  rcases hnot with h1 | h1
  · have hc : IsCoprime ((p : ℤ) ^ k) (U - 1) :=
      ((hpz.irreducible.coprime_iff_not_dvd).2 h1).pow_left
    have := hc.dvd_of_dvd_mul_left hprod
    right
    rw [hu, eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast this)
  · have hc : IsCoprime ((p : ℤ) ^ k) (U + 1) :=
      ((hpz.irreducible.coprime_iff_not_dvd).2 h1).pow_left
    have := hc.dvd_of_dvd_mul_right hprod
    left
    rw [hu, ← sub_eq_zero]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast this)

/-- `s(p^k) = 2` for an odd prime `p` and `k ≥ 1`. -/
theorem s_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) : s (p ^ k) = 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have h2 : (2 : ZMod (p ^ k)) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod (p ^ k)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      ((dvd_pow_self p (by omega)).trans this))
  have hne : (1 : ZMod (p ^ k)) ≠ -1 := by
    intro h; apply h2; linear_combination h
  rw [s, Nat.card_eq_fintype_card, Fintype.card_subtype,
    show (Finset.univ.filter fun u : ZMod (p ^ k) => u ^ 2 = 1) = {1, -1} by
      ext u; simp [sq_eq_one_iff_of_prime_pow hp2 u], Finset.card_pair hne]

/-- `s(N) = 2^{ω(N)}`: the scalar kernel of Lemma `lem-ring-adjoint-group`. -/
theorem s_eq_two_pow {N : ℕ} (hodd : Odd N) : s N = 2 ^ ω N := by
  have hN : N ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.2 hodd) Even.zero
  rw [Nat.multiplicative_factorization s (fun _ _ h => s_mul h) s_one hN, Finsupp.prod,
    Nat.support_factorization, cardDistinctFactors_eq_card_primeFactors, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  refine s_prime_pow hpp ?_ (hpp.factorization_pos_of_dvd hN hpd)
  rintro rfl
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hpd)

/-- For `N` odd, `e ↦ 2e − 1` is a bijection from the idempotents of `ℤ/N` onto its square
roots of one. -/
def idemEquiv {N : ℕ} (hodd : Odd N) : {e : ZMod N // e ^ 2 = e} ≃ Sqrt1 (ZMod N) :=
  have hc : Nat.Coprime 2 N := (Nat.coprime_two_left).2 hodd
  have h2 : (2 : ZMod N) * (2 : ZMod N)⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hc
  { toFun := fun e => ⟨2 * e.val - 1, by linear_combination (4 : ZMod N) * e.property⟩
    invFun := fun u => ⟨(u.val + 1) * (2 : ZMod N)⁻¹, by
      linear_combination (2 : ZMod N)⁻¹ ^ 2 * u.property + (u.val + 1) * (2 : ZMod N)⁻¹ * h2⟩
    left_inv := fun e => Subtype.ext (by linear_combination e.val * h2)
    right_inv := fun u => Subtype.ext (by linear_combination (u.val + 1) * h2) }

/-- Example `ex-ring-support-levels`: the idempotents modulo `15` are `0, 1, 6, 10`, the
parameters of the four points on `L` at level fifteen. -/
theorem idempotents_fifteen :
    (Finset.univ.filter fun e : ZMod 15 => e ^ 2 = e) = {0, 1, 6, 10} := by decide

/-- The point `M(a, c) = (ac, −a², c²)` of the column `(a, c)`, in the coordinates
`(x, y, z) ↔ [[x, y], [z, −x]]`: the matrix `v vᵀ J`. -/
def M {R : Type*} [CommRing R] (a c : R) : R × R × R := (a * c, -a ^ 2, c ^ 2)

/-- Proposition `prop-ring-lines`: a point `M(a, c)` on `L = {(0, u − 1, u)}` has an
idempotent parameter `u`. -/
theorem M_mem_L_iff {R : Type*} [CommRing R] (a c u : R) (h : M a c = (0, u - 1, u)) :
    u ^ 2 = u := by
  simp only [M, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [← h3]; linear_combination c ^ 2 * h3 - c ^ 2 * h2 - a * c * h1

/-- Conversely, every idempotent `e` gives the point `M(1 − e, e) = (0, e − 1, e)` on `L`. -/
theorem M_idem {R : Type*} [CommRing R] (e : R) (he : e ^ 2 = e) :
    M (1 - e) e = (0, e - 1, e) := by
  simp only [M, Prod.mk.injEq]
  exact ⟨by linear_combination -he, by linear_combination -he, he⟩

/-- Proposition `prop-ring-planes`: `M(a, c)` lies on `Π = {z − x − y = 1}` iff
`a² − ac + c² = 1`. -/
theorem M_mem_Pi_iff {R : Type*} [CommRing R] (a c : R) :
    (M a c).2.2 - (M a c).1 - (M a c).2.1 = 1 ↔ a ^ 2 - a * c + c ^ 2 = 1 := by
  simp only [M]; constructor <;> intro h <;> linear_combination h

/-- Proposition `prop-ring-planes`: for odd `N`, `r = a − c/2`, `s = c/2` identifies the
solutions of `a² − ac + c² = 1` with those of `r² + 3s² = 1`; so the plane `Π` carries
`C(N)` columns, `C(N)/s(N)` points. -/
def planeEquiv {N : ℕ} (hodd : Odd N) :
    {x : ZMod N × ZMod N // x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2 = 1} ≃ Sol (ZMod N) :=
  have hc : Nat.Coprime 2 N := (Nat.coprime_two_left).2 hodd
  have h2 : (2 : ZMod N) * (2 : ZMod N)⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hc
  { toFun := fun x => ⟨(x.val.1 - x.val.2 * (2 : ZMod N)⁻¹, x.val.2 * (2 : ZMod N)⁻¹), by
      linear_combination x.property +
        (x.val.2 ^ 2 * (2 : ZMod N)⁻¹ * 2 + x.val.2 ^ 2 - x.val.1 * x.val.2) * h2⟩
    invFun := fun y => ⟨(y.val.1 + y.val.2, 2 * y.val.2), by linear_combination y.property⟩
    left_inv := fun x => Subtype.ext (Prod.ext (by dsimp only; ring)
      (by dsimp only; linear_combination x.val.2 * h2))
    right_inv := fun y => Subtype.ext (Prod.ext
      (by dsimp only; linear_combination (-y.val.2) * h2)
      (by dsimp only; linear_combination y.val.2 * h2)) }

/-- More values by enumeration: `C(9) = 18`, `C(11) = C(13) = 12`, `C(15) = 36`. -/
theorem C_nine : C 9 = 18 := by rw [C_eq_card]; decide
theorem C_eleven : C 11 = 12 := by rw [C_eq_card]; decide
theorem C_thirteen : C 13 = 12 := by rw [C_eq_card]; decide
theorem C_fifteen : C 15 = 36 := by rw [C_eq_card]; decide

/-- `J₂(N) = N² ∏_{p ∣ N} (1 − p⁻²)`. -/
noncomputable def J2 (N : ℕ) : ℚ := N ^ 2 * ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℚ) ^ 2)

/-- The row of the table of Example `ex-ring-support-levels` at level `N`: `|H_N|`, `V`, `E`,
`F`, the numbers of supporting lines and planes, the edge and face fibres. -/
noncomputable def row (N : ℕ) : List ℚ :=
  let S : ℚ := 2 ^ ω N
  [2 * N * J2 N / S, J2 N / S, N * J2 N / (2 * S), N * J2 N / (3 * S), N * J2 N / S ^ 2,
    N * J2 N / C N, S / 2, C N / (3 * S)]

/-- Prime factors of the levels of the table. -/
theorem pf3 : Nat.primeFactors 3 = {3} := Nat.Prime.primeFactors (by norm_num)
theorem pf5 : Nat.primeFactors 5 = {5} := Nat.Prime.primeFactors (by norm_num)
theorem pf11 : Nat.primeFactors 11 = {11} := Nat.Prime.primeFactors (by norm_num)
theorem pf9 : Nat.primeFactors 9 = {3} := by
  rw [show 9 = 3 ^ 2 by rfl, Nat.primeFactors_prime_pow (by norm_num) (by norm_num)]
theorem pf15 : Nat.primeFactors 15 = {3, 5} := by
  rw [show 15 = 3 * 5 by rfl, Nat.primeFactors_mul (by norm_num) (by norm_num), pf3, pf5]; rfl

/-- Example `ex-ring-support-levels`, the row `N = 3`. -/
@[montpellier "70, 117–118"]
theorem row_three : row 3 = [24, 4, 6, 4, 6, 4, 1, 1] := by
  simp [row, J2, cardDistinctFactors_eq_card_primeFactors, pf3, C_three]; norm_num

/-- The row `N = 9`. -/
@[montpellier "70, 117–118"]
theorem row_nine : row 9 = [648, 36, 162, 108, 162, 36, 1, 3] := by
  simp [row, J2, cardDistinctFactors_eq_card_primeFactors, pf9, C_nine]; norm_num

/-- The row `N = 11`. -/
@[montpellier "70, 117–118"]
theorem row_eleven : row 11 = [1320, 60, 330, 220, 330, 110, 1, 2] := by
  simp [row, J2, cardDistinctFactors_eq_card_primeFactors, pf11, C_eleven]; norm_num

/-- The row `N = 15` (Stanier's Example 3.7.4 counts `48, 360, 240`). -/
@[montpellier "70, 117–118"]
theorem row_fifteen : row 15 = [1440, 48, 360, 240, 180, 80, 2, 3] := by
  simp [row, J2, cardDistinctFactors_eq_card_primeFactors, pf15, C_fifteen]; norm_num

/-- `n³ ∏_{p ∣ n} (1 − p⁻²)`, the order of `SL₂(ℤ/n)` by the paper's primitive-column
count (not proved here). -/
noncomputable def slOrder (n : ℕ) : ℚ := n ^ 3 * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ) ^ 2)

/-- Proposition `prop-ring-farey-degree`, as arithmetic: for `m ∣ n`,
`|SL₂(ℤ/n)| / |SL₂(ℤ/m)| = (n/m)³ ∏_{p ∣ n, p ∤ m} (1 − p⁻²)`. -/
theorem farey_degree {m n : ℕ} (hmn : m ∣ n) (hn : n ≠ 0) :
    slOrder n / slOrder m =
      ((n : ℚ) / m) ^ 3 * ∏ p ∈ n.primeFactors \ m.primeFactors, (1 - 1 / (p : ℚ) ^ 2) := by
  have hm : m ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd hmn)
  have hsub : m.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hmn hn
  have hne : ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℚ) ^ 2) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
    have h2 : (2 : ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : 1 / (p : ℚ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  rw [slOrder, slOrder, ← Finset.prod_sdiff hsub]
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  field_simp

/-- Prime factors of `8` and `4`. -/
theorem pf8 : Nat.primeFactors 8 = {2} := by
  rw [show 8 = 2 ^ 3 by rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
theorem pf4 : Nat.primeFactors 4 = {2} := by
  rw [show 4 = 2 ^ 2 by rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]

/-- The degrees `120` at `15 → 3` and `8` at `8 → 4`. -/
theorem farey_degree_fifteen_three : slOrder 15 / slOrder 3 = 120 := by
  simp [slOrder, pf15, pf3]; norm_num
theorem farey_degree_eight_four : slOrder 8 / slOrder 4 = 8 := by
  simp [slOrder, pf8, pf4]; norm_num

/-- Remark `rem-ring-stanier-degree`: `1 − m²(k² + rs)` at `n = 15`, `m = 3`, `k = 1`,
`r = s = 0` is `7` modulo `15`. -/
theorem stanier_det : (1 - 3 ^ 2 * (1 ^ 2 + 0 * 0) : ZMod 15) = 7 := by decide

/-! ## The signed adjoint representation and the support stabilisers -/

/-- `ψ(g) = det(g) Ad(g)` for `g = [[a, b], [c, d]]`, in the coordinates `(x, y, z)`: the matrix
(eq-poly-adjoint-formula) applied to `v`. -/
def psi {R : Type*} [CommRing R] (g : R × R × R × R) (v : R × R × R) : R × R × R :=
  ((g.1 * g.2.2.2 + g.2.1 * g.2.2.1) * v.1 - g.1 * g.2.2.1 * v.2.1 + g.2.1 * g.2.2.2 * v.2.2,
    -2 * g.1 * g.2.1 * v.1 + g.1 ^ 2 * v.2.1 - g.2.1 ^ 2 * v.2.2,
    2 * g.2.2.1 * g.2.2.2 * v.1 - g.2.2.1 ^ 2 * v.2.1 + g.2.2.2 ^ 2 * v.2.2)

/-- Formula (eq-poly-adjoint-formula): `g M adj(g)` has coordinates `ψ(g)(x, y, z)`. When
`det g = δ = ±1`, `g⁻¹ = δ adj(g)`, so `det(g) g M g⁻¹ = δ² g M adj(g) = g M adj(g)`. -/
theorem psi_spec {R : Type*} [CommRing R] (a b c d x y z : R) :
    !![a, b; c, d] * !![x, y; z, -x] * !![d, -b; -c, a] =
      !![(psi (a, b, c, d) (x, y, z)).1, (psi (a, b, c, d) (x, y, z)).2.1;
        (psi (a, b, c, d) (x, y, z)).2.2, -(psi (a, b, c, d) (x, y, z)).1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, psi] <;> ring

/-- `T₀ = ψ(R₀)`: `(x, y, z) ↦ (x, −z, −y)`. -/
theorem psi_R0 {R : Type*} [CommRing R] (x y z : R) : psi (0, 1, 1, 0) (x, y, z) = (x, -z, -y) := by
  simp only [psi]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- `T₁ = ψ(R₁)`: `(x, y, z) ↦ (z − x, 2x + y − z, z)`. -/
theorem psi_R1 {R : Type*} [CommRing R] (x y z : R) :
    psi (-1, 1, 0, 1) (x, y, z) = (z - x, 2 * x + y - z, z) := by
  simp only [psi]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- `T₂ = ψ(R₂)`: `(x, y, z) ↦ (−x, y, z)`. -/
theorem psi_R2 {R : Type*} [CommRing R] (x y z : R) : psi (-1, 0, 0, 1) (x, y, z) = (-x, y, z) := by
  simp only [psi]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- Folder 83, pp. 59–60: the matrix `M(a, c) = v vᵀ J` of a column `v = (a, c)` has trace zero
and square zero: the point orbit lies in the nilpotent cone. -/
@[montpellier "83, 59–60"]
theorem M_matrix_sq {R : Type*} [CommRing R] (a c : R) :
    !![a * c, -a ^ 2; c ^ 2, -(a * c)] * !![a * c, -a ^ 2; c ^ 2, -(a * c)] = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Folder 83, p. 60: the scalar `u` on columns becomes `u²` on the points, so `M(ua, uc) =
M(a, c)` when `u² = 1`. -/
@[montpellier "83, 59–60"]
theorem M_smul {R : Type*} [CommRing R] (u a c : R) :
    M (u * a) (u * c) = (u ^ 2 * (a * c), u ^ 2 * -a ^ 2, u ^ 2 * c ^ 2) := by
  simp only [M]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- `ℓ(x, y, z) = z − x − y`, so that `Π = {ℓ = 1}`. -/
def ell {R : Type*} [CommRing R] (v : R × R × R) : R := v.2.2 - v.1 - v.2.1

/-- `ψ(g)` is the identity (on the three basis vectors). -/
def IsKer {R : Type*} [CommRing R] (g : R × R × R × R) : Prop :=
  psi g (1, 0, 0) = (1, 0, 0) ∧ psi g (0, 1, 0) = (0, 1, 0) ∧ psi g (0, 0, 1) = (0, 0, 1)

/-- `ψ(g)` fixes `v₀ = (0, −1, 0)`: `ψ(g) ∈ K₀`. -/
def IsK0 {R : Type*} [CommRing R] (g : R × R × R × R) : Prop := psi g (0, -1, 0) = (0, -1, 0)

/-- `ψ(g)` maps the point `(0, −1, 0)` into `L` and the direction `(0, 1, 1)` into `A·(0, 1, 1)`:
`ψ(g)(L) ⊆ L` (`isK1_iff`), hence `ψ(g) ∈ K₁` (`ψ(g)` is injective and `L` is finite). -/
def IsK1 {R : Type*} [CommRing R] (g : R × R × R × R) : Prop :=
  (psi g (0, -1, 0)).1 = 0 ∧ (psi g (0, -1, 0)).2.2 - (psi g (0, -1, 0)).2.1 = 1 ∧
    (psi g (0, 1, 1)).1 = 0 ∧ (psi g (0, 1, 1)).2.2 = (psi g (0, 1, 1)).2.1

/-- `ψ(g)` fixes the covector `ℓ` (on the three basis vectors): `ψ(g) ∈ K₂` (`isK2_iff`). -/
def IsK2 {R : Type*} [CommRing R] (g : R × R × R × R) : Prop :=
  ell (psi g (1, 0, 0)) = -1 ∧ ell (psi g (0, 1, 0)) = -1 ∧ ell (psi g (0, 0, 1)) = 1

theorem isKer_iff {R : Type*} [CommRing R] (g : R × R × R × R) :
    IsKer g ↔ ∀ v, psi g v = v := by
  unfold IsKer
  refine ⟨fun ⟨h1, h2, h3⟩ ⟨x, y, z⟩ => ?_, fun h => ⟨h _, h _, h _⟩⟩
  simp only [psi, Prod.mk.injEq] at h1 h2 h3 ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination x * h1.1 + y * h2.1 + z * h3.1
  · linear_combination x * h1.2.1 + y * h2.2.1 + z * h3.2.1
  · linear_combination x * h1.2.2 + y * h2.2.2 + z * h3.2.2

theorem isK1_iff {R : Type*} [CommRing R] (g : R × R × R × R) :
    IsK1 g ↔ ∀ u : R, (psi g (0, u - 1, u)).1 = 0 ∧
      (psi g (0, u - 1, u)).2.2 - (psi g (0, u - 1, u)).2.1 = 1 := by
  unfold IsK1
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ u
    simp only [psi] at h1 h2 h3 h4 ⊢
    exact ⟨by linear_combination h1 + u * h3, by linear_combination h2 + u * h4⟩
  · intro h
    obtain ⟨h1, h2⟩ := h 0
    obtain ⟨h3, h4⟩ := h 1
    simp only [psi] at h1 h2 h3 h4 ⊢
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3 - h1,
      by linear_combination h4 - h2⟩

theorem isK2_iff {R : Type*} [CommRing R] (g : R × R × R × R) :
    IsK2 g ↔ ∀ v, ell (psi g v) = ell v := by
  unfold IsK2
  refine ⟨fun ⟨h1, h2, h3⟩ v => ?_, fun h => ⟨?_, ?_, ?_⟩⟩
  · simp only [ell, psi] at h1 h2 h3 ⊢
    linear_combination v.1 * h1 + v.2.1 * h2 + v.2.2 * h3
  · simpa [ell] using h (1, 0, 0)
  · simpa [ell] using h (0, 1, 0)
  · simpa [ell] using h (0, 0, 1)

instance {N : ℕ} : DecidablePred (IsKer (R := ZMod N)) := fun _ => by unfold IsKer; infer_instance
instance {N : ℕ} : DecidablePred (IsK0 (R := ZMod N)) := fun _ => by unfold IsK0; infer_instance
instance {N : ℕ} : DecidablePred (IsK1 (R := ZMod N)) := fun _ => by unfold IsK1; infer_instance
instance {N : ℕ} : DecidablePred (IsK2 (R := ZMod N)) := fun _ => by unfold IsK2; infer_instance

/-- The number of `g = (a, b, c, d) ∈ (ℤ/N)⁴` with `ad − bc = ±1` and `P g`: the lifts to the
determinant-`±1` subgroup of `GL₂(ℤ/N)` of the elements of `H_N` with property `P`. -/
def lifts (N : ℕ) [NeZero N] (P : ZMod N × ZMod N × ZMod N × ZMod N → Prop)
    [DecidablePred P] : ℕ :=
  (Finset.univ.filter fun g : ZMod N × ZMod N × ZMod N × ZMod N =>
    (g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 ∨ g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = -1) ∧ P g).card

/-- The lift counts of the determinant-`±1` group, of `ker ψ`, of `K₀`, `K₁`, `K₂`, of
`K₀ ∩ K₁`, `K₀ ∩ K₂`, `K₁ ∩ K₂` and of the flag stabiliser `K₀ ∩ K₁ ∩ K₂`. Each is
`s(N)` times the order of the corresponding subgroup of `H_N`. -/
def stabLifts (N : ℕ) [NeZero N] : List ℕ :=
  [lifts N fun _ => True, lifts N IsKer, lifts N IsK0, lifts N IsK1, lifts N IsK2,
    lifts N fun g => IsK0 g ∧ IsK1 g, lifts N fun g => IsK0 g ∧ IsK2 g,
    lifts N fun g => IsK1 g ∧ IsK2 g, lifts N fun g => IsK0 g ∧ IsK1 g ∧ IsK2 g]

/-- Theorem A at `N = 3`: `s = 2`, `|H| = 24`, `|K₀| = 6`, `|K₁| = 4`, `|K₂| = 6`, pairwise
intersections of order `2`, free flag orbit. -/
@[montpellier "70, 117–118"]
theorem stabLifts_three : stabLifts 3 = [48, 2, 12, 8, 12, 4, 4, 4, 2] := by decide +kernel

/-- Theorem A at `N = 5`: `|H| = 120`, `|K₀| = 10`, `|K₁| = 4`, `|K₂| = 6`. -/
@[montpellier "70, 117–118"]
theorem stabLifts_five : stabLifts 5 = [240, 2, 20, 8, 12, 4, 4, 4, 2] := by decide +kernel

/-- Theorem A at `N = 7`: `|H| = 336`, `|K₀| = 14`, `|K₁| = 4`, `|K₂| = 6`. -/
@[montpellier "70, 117–118"]
theorem stabLifts_seven : stabLifts 7 = [672, 2, 28, 8, 12, 4, 4, 4, 2] := by decide +kernel

/-- Theorem A at `N = 9`: `|H| = 648`, `|K₀| = 18`, `|K₁| = 4`, `|K₂| = 18 = 2C(9)/s(9)`: the
face fibre `|K₂|/|P₂|` is `3` though the scalar kernel has order `2`. -/
@[montpellier "70, 117–118"]
theorem stabLifts_nine : stabLifts 9 = [1296, 2, 36, 8, 36, 4, 4, 4, 2] := by decide +kernel

/-- Theorem A at `N = 15`, the two composite-level assertions: `|K₁| = 2s(15) = 8` and
`|K₂| = 2C(15)/s(15) = 18`, with `s(15) = 4` lifts each (`s_eq_two_pow`). -/
@[montpellier "70, 117–118"]
theorem lifts_fifteen : lifts 15 IsK1 = 32 ∧ lifts 15 IsK2 = 72 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Grothendieck.Alderliefste2612_00011v4
