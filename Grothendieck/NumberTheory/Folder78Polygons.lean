/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78
import Grothendieck.Attr

/-!
# Folder 78, pages 7–100: regular polygons, statement by statement

Folder 78 of the Montpellier fonds (« Polygones réguliers et polynômes cyclotomiques »,
transcription `transcripts/78/batch-*.fr.tex`, modernised reading `transcripts/78/78.modern.tex`)
studies regular polygons in an affine plane over any field, then any ring. This file takes the
statements of pages 7 to 100 that the register `docs/registers/polygones-cyclotomie/` of the
edition lists as within reach, in the order of the pages, and gives each a verdict. It builds on
`Grothendieck.NumberTheory.Folder78` (the map `u_α (x, y) = (1 − y + α x, x)`, its vertices
`s_n = u_α^n (0, 0)` and the closure criterion `u_α^n = id ⇔ F_n(α) = 0` of p. 112).

Page numbers are those of the archive (our transcription), not scan numbers.

## Main results

* p. 7: `four_consecutive` (`ζ^{i+3} − ζ^i = (1 + ζ + ζ⁻¹)(ζ^{i+2} − ζ^{i+1})`, any field),
  and `page7_neg_one` against the classification `(𝒯/{±1}) ∖ {1̄}`: the class of `−1` is not
  that of `1` and gives only two points.
* p. 9: `det_add`, `mul_trace_sub`, `trace_mul_trace_sub` (the 2 × 2 identities of the loose
  sheet).
* p. 27: `page27_fails` (the test « `3 ≤ d ≤ [n/3]` » misses `n = 6`: `α = −1` over `ℚ` gives
  data (13) with `u⁶ = id` and `u³ s₀ = s₀`); corrected by `faithful_of_prime_or_four` and
  `exists_not_faithful`: the faithfulness condition (15) is automatic exactly when `n` is prime
  or `n = 4`.
* p. 33, Prop. 6 a): `prop6a_fails` (for `S = ℤ`, `r = 1` gives a polygon, `S` is infinite);
  corrected by `transitive_int_iff` (`r = ±1`) and `transitive_zmod_iff` (`(r, n) = 1`);
  Prop. 6 b): `prop6b`.
* p. 43, his « vérifier ! »: the page excepts `α = ±2`, where it finds `Aff(S, Z)`.
  `page43_check` is evidence for `α = 2` (for the parabola `5`-gon over `𝔽₅`, `s_m ↦ s_{2m}`,
  in `Aff(S, Z)` and not in `D₅`, is affine); `page43_strip` answers `α = −2`: for the hexagon
  over `𝔽₃` the stabiliser is larger than `Aff(S, Z)` (a shear along the two lines).
* p. 85, « on vérifie aisément »: `imp_side_incidence` (a vertex of the improper polygon on the
  line of a side is one of its two ends: the realisation is faithful).
* p. 66: `page66_fails` (`1` and the `φ_{a,i}`, `i ≥ 1`, do not span the invariants: `xy` is
  invariant and not in their span).
* p. 82, (iii): `four_vertices` (`s_{n+3} − s_n = (1 + α)(s_{n+2} − s_{n+1})`, every `n ∈ ℤ`,
  any commutative ring).
* p. 83, (22): `σ0_sq_iff` (`σ₀² = id ⇔ αβ = 0 ∧ β(β + 2) = 0`); pp. 82 and 84, the
  Proposition (i)–(v): `prop82`.
* pp. 86–87: `fixed_σ0_iff` ((27)), `fixed_σ0_char_two` (no fixed point for `p = 2`,
  `α = 0`; `σ₀` is the translation by `e₁`, `σ0_char_two`), `fixed_σ1_iff` ((28)),
  `fixed_u_iff`, `fixed_σ0_σ1_iff_fixed_u` ((29): fixed points of `G`, `G⁺` and `u` agree),
  `existsUnique_centre_iff` (a centre exists, unique, iff `α ≠ 2`), `linPart_trace` ((30)).
* pp. 94–95, case III: `orderOf_u_two` (`α = 2` has order `p` in characteristic `p` odd),
  `orderOf_u_two_char_two` (order `4` for `p = 2`), `u_two_zpow_eq_one_iff_charZero`
  (infinite order in characteristic `0`).
* p. 97, margin: `page97_fails` (« `α ≠ 0, 1` » does not make the circumscribed conic unique:
  `α = −1`, the triangle, lies on the circle `f₀ = 0` as well as on `f_{−1} = 0`).
* p. 100: `parabola` (`f₂ = (x − y)² − (x + y)`), `parabola_u` (`u(v, w) = (v + 1, 1 + 2v + w)`
  and `u(v, v²) = (v + 1, (v + 1)²)`); the reading's vertices `(m, m²)`: `parabola_vertex`.

## Not formalised here

The definitions of regular polygon, of geometric realisation and their categories (pp. 2–5,
10–21, 28–33, 50–61, 74–80, 101–107) are not set up: the propositions about them are in the
register as *partial* or *not formalised*, with what is missing.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 7, 9, 27, 33, 43, 82–87, 94–100.
-/

@[expose] public section

namespace Grothendieck.Folder78Polygons

open Polynomial Polynomial.Chebyshev Grothendieck.Folder78

/-! ## Page 7: the real examples `P_ζ` -/

section Page7

/-- **Page 7.** Four consecutive vertices of `P_ζ` satisfy
`ζ^{i+3} − ζ^i = (1 + (ζ + ζ⁻¹)) (ζ^{i+2} − ζ^{i+1})`. The page works in `ℂ`; the identity
holds in any field. -/
@[montpellier "78, 7"]
theorem four_consecutive {K : Type*} [Field K] {ζ : K} (hζ : ζ ≠ 0) (i : ℤ) :
    ζ ^ (i + 3) - ζ ^ i = (1 + (ζ + ζ⁻¹)) * (ζ ^ (i + 2) - ζ ^ (i + 1)) := by
  simp only [zpow_add₀ hζ, zpow_one]
  have h3 : ζ ^ (3 : ℤ) = ζ ^ 3 := zpow_ofNat ζ 3
  have h2 : ζ ^ (2 : ℤ) = ζ ^ 2 := zpow_ofNat ζ 2
  rw [h3, h2]
  field_simp
  ring

/-- **Page 7, refuted as written.** The page puts the isomorphism classes of real regular
polygons in bijection with `(𝒯/{±1}) ∖ {1̄}`, `𝒯` the roots of unity. The class of `−1` is in
that set (it is not the class of `1`: `−1 ≠ 1` and `−1 ≠ 1⁻¹`), but its powers give only the
two points `1, −1`, which carry no polygon (a polygon has at least three vertices). The classes
of `1` and of `−1` must both be removed. -/
@[montpellier "78, 7"]
theorem page7_neg_one :
    (-1 : ℂ) ^ 2 = 1 ∧ (-1 : ℂ) ≠ 1 ∧ (-1 : ℂ) ≠ (1 : ℂ)⁻¹ ∧
      ∀ i : ℤ, (-1 : ℂ) ^ i = 1 ∨ (-1 : ℂ) ^ i = -1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun i => ?_⟩
  rcases Int.even_or_odd i with h | h
  · exact Or.inl h.neg_one_zpow
  · exact Or.inr h.neg_one_zpow

end Page7

/-! ## Page 9: the loose sheet of `2 × 2` identities -/

section Page9

variable {R : Type*} [CommRing R]

/-- **Page 9.** `u (Tr v · id − v) = (Tr v) u − u v`. -/
@[montpellier "78, 9"]
theorem mul_trace_sub (u v : Matrix (Fin 2) (Fin 2) R) :
    u * (v.trace • (1 : Matrix (Fin 2) (Fin 2) R) - v) = v.trace • u - u * v := by
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]

/-- **Page 9.** `Tr (u v̌) = Tr u Tr v − Tr (u v)`, with `v̌ = Tr v · id − v`. -/
@[montpellier "78, 9"]
theorem trace_mul_trace_sub (u v : Matrix (Fin 2) (Fin 2) R) :
    (u * (v.trace • (1 : Matrix (Fin 2) (Fin 2) R) - v)).trace =
      u.trace * v.trace - (u * v).trace := by
  rw [mul_trace_sub, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

/-- **Page 9.** `det (u + v) = det u + det v + (Tr u Tr v − Tr (u v))` for `2 × 2` matrices. -/
@[montpellier "78, 9"]
theorem det_add (u v : Matrix (Fin 2) (Fin 2) R) :
    (u + v).det = u.det + v.det + (u.trace * v.trace - (u * v).trace) := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.add_apply]
  ring

end Page9

/-! ## Page 27: when is the faithfulness condition (15) automatic? -/

section Page27

/-- The three base vertices `s₀ = (0, 0)`, `s₁ = (1, 0)`, `s₂ = (1 + α, 1)` are affinely
independent: the determinant of `(s₁ − s₀, s₂ − s₀)` is `1`. -/
theorem s_two {k : Type*} [CommRing k] (α : k) : s α 2 = (1 + α, 1) := by
  rw [vertex]
  ext <;> simp [F_one, F_two, F_three, add_comm]

/-- **Page 27, refuted as written.** The page says that (15) need only be tested for
`3 ≤ d ≤ [n/3]`, hence is automatic for `3 ≤ n ≤ 8`. For `n = 6` the range is empty, but
`α = −1` over `ℚ` gives data satisfying (13) — `σ₁ s₀ = s₀` and `s₀, s₁, s₂` not aligned —
with `u⁶ = id` and `u³ s₀ = s₀`: a triangle traversed twice, a non-faithful representation of
`D₆`. -/
@[montpellier "78, 27"]
theorem page27_fails :
    u (-1 : ℚ) ^ (6 : ℤ) = 1 ∧ (u (-1 : ℚ) ^ (3 : ℤ)) (0, 0) = (0, 0) ∧
      σ₁ ((0 : ℚ), (0 : ℚ)) = (0, 0) ∧
      ((s (-1 : ℚ) 1).1 - (s (-1) 0).1) * ((s (-1) 2).2 - (s (-1) 0).2) -
        ((s (-1 : ℚ) 1).2 - (s (-1) 0).2) * ((s (-1) 2).1 - (s (-1) 0).1) ≠ 0 ∧
      ¬ ∃ d : ℕ, 3 ≤ d ∧ d ≤ 6 / 3 := by
  have h3 : u (-1 : ℚ) ^ (3 : ℤ) = 1 := by
    rw [zpow_eq_one_iff, F_three]; norm_num
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · rw [show (6 : ℤ) = 3 * 2 by norm_num, zpow_mul, h3, one_zpow]
  · rw [h3]; rfl
  · rw [s_zero, s_one, s_two]; norm_num
  · rintro ⟨d, h1, h2⟩; omega

/-- **Page 27, corrected (first half).** If `n` is prime or `n = 4`, condition (15) is
automatic: over any nontrivial commutative ring, for every `α` and every divisor `d < n` of
`n`, `u_α^d s₀ ≠ s₀`. -/
theorem faithful_of_prime_or_four {k : Type*} [CommRing k] [Nontrivial k] (α : k) {n : ℕ}
    (hn : n.Prime ∨ n = 4) {d : ℕ} (hd : d ∣ n) (hdn : d < n) :
    (u α ^ (d : ℤ)) (0, 0) ≠ (0, 0) := by
  have hd12 : d = 1 ∨ d = 2 := by
    rcases hn with hp | rfl
    · rcases (Nat.dvd_prime hp).1 hd with h | h
      · exact Or.inl h
      · omega
    · have : d ∈ Nat.divisors 4 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
      rw [show Nat.divisors 4 = {1, 2, 4} by decide] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega
  have : (u α ^ (d : ℤ)) (0, 0) = s α d := rfl
  rw [this, Ne, vertex_eq_iff]
  rcases hd12 with rfl | rfl
  · simp [F_one]
  · simp [F_two]

/-- `F_d(ζ + ζ⁻¹) = 0` for `ζ` a primitive `d`-th root of unity in a field, `d ≥ 3`. -/
theorem F_eval_primitive {K : Type*} [Field K] {ζ : K} {d : ℕ} (hζ : IsPrimitiveRoot ζ d)
    (hd : 3 ≤ d) : (F K d).eval (ζ + ζ⁻¹) = 0 := by
  have h0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have h2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
  have hinv : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ h0
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' d
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hc := F_even_closed ζ ζ⁻¹ hinv m'
    have hd' : (d : ℤ) = 2 * (m' : ℤ) + 2 := by rw [hm]; push_cast; ring
    rw [hd']
    have hz : ζ ^ (2 * m' + 2) = 1 := by
      rw [show 2 * m' + 2 = d by omega]; exact hζ.pow_eq_one
    rw [hz, sub_self] at hc
    have hne : (ζ ^ 2 - 1) * ζ ^ m' ≠ 0 := mul_ne_zero (sub_ne_zero.2 h2) (pow_ne_zero _ h0)
    rw [mul_assoc] at hc
    exact (mul_eq_zero.1 hc).resolve_right hne
  · have hc := F_odd_closed ζ ζ⁻¹ hinv m
    have hd' : (d : ℤ) = 2 * (m : ℤ) + 1 := by rw [hm]; push_cast; ring
    rw [hd']
    have hz : ζ ^ (2 * m + 1) = 1 := by rw [← hm]; exact hζ.pow_eq_one
    rw [hz, sub_self] at hc
    have hne : (ζ - 1) * ζ ^ m ≠ 0 := mul_ne_zero (sub_ne_zero.2 h1) (pow_ne_zero _ h0)
    rw [mul_assoc] at hc
    exact (mul_eq_zero.1 hc).resolve_right hne

/-- **Page 27, corrected (second half).** If `n` has a divisor `3 ≤ d < n`, condition (15) is
not automatic: over `ℂ`, `α = ζ + ζ⁻¹` with `ζ` a primitive `d`-th root of unity gives
`u_α^n = id` and `u_α^d s₀ = s₀`. Together with `faithful_of_prime_or_four`: (15) is automatic
exactly for `n` prime or `n = 4`. -/
theorem exists_not_faithful {n d : ℕ} (hd3 : 3 ≤ d) (hdn : d ∣ n) :
    ∃ α : ℂ, u α ^ (n : ℤ) = 1 ∧ (u α ^ (d : ℤ)) (0, 0) = (0, 0) := by
  have hζ := Complex.isPrimitiveRoot_exp d (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hF := F_eval_primitive hζ hd3
  have hd1 : u (ζ + ζ⁻¹) ^ (d : ℤ) = 1 := (zpow_eq_one_iff _ _).2 hF
  refine ⟨ζ + ζ⁻¹, ?_, by rw [hd1]; rfl⟩
  obtain ⟨c, rfl⟩ := hdn
  rw [Nat.cast_mul, zpow_mul, hd1, one_zpow]

end Page27

/-! ## Page 33: Proposition 6, the « étoilage » -/

section Page33

/-- **Prop. 6 a) (p. 33), refuted as written.** The page says that `(S, Ψ_r(ω))` is a
polygon (`u^r` transitive on `S`) only if `S` is finite and `(r, n) = 1`. For the infinite
polygon `S = ℤ`, `u = (· + 1)`, and `r = 1` (or `r = −1`), `u^r` is transitive. -/
@[montpellier "78, 33"]
theorem prop6a_fails : Infinite ℤ ∧ ∀ x y : ℤ, ∃ j : ℤ, y = x + j * 1 :=
  ⟨inferInstance, fun x y => ⟨y - x, by ring⟩⟩

/-- **Prop. 6 a), corrected, infinite case.** On `ℤ`, `x ↦ x + r` generates a transitive
action iff `r = ±1`. -/
theorem transitive_int_iff (r : ℤ) : (∀ x y : ℤ, ∃ j : ℤ, y = x + j * r) ↔ r = 1 ∨ r = -1 := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h 0 1
    exact Int.eq_one_or_neg_one_of_mul_eq_one' (by linarith : j * r = 1) |>.elim
      (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  · rintro (rfl | rfl) x y
    · exact ⟨y - x, by ring⟩
    · exact ⟨x - y, by ring⟩

/-- **Prop. 6 a), corrected, finite case.** On `ℤ/n`, `x ↦ x + r` generates a transitive
action iff `r` is prime to `n`. -/
theorem transitive_zmod_iff (n : ℕ) (r : ℤ) :
    (∀ x y : ZMod n, ∃ j : ℤ, y = x + j * r) ↔ IsCoprime (n : ℤ) r := by
  rw [← ZMod.isUnit_intCast_iff_isCoprime]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h 0 1
    exact isUnit_iff_exists_inv.2 ⟨(j : ZMod n), by rw [mul_comm, hj, zero_add]⟩
  · intro h x y
    obtain ⟨v, hv⟩ := h
    refine ⟨(((y - x) * ↑(v⁻¹) : ZMod n).cast : ℤ), ?_⟩
    rw [ZMod.intCast_zmod_cast, ← hv, mul_assoc, Units.inv_mul, mul_one]
    ring

/-- **Prop. 6 b) (p. 33).** For `n` finite, `Ψ_r(ω) = Ψ_{r'}(ω)` iff `r' ≡ ± r (n)`: with
`u = (· + 1)` on `ℤ/n`, `{u^r, u^{−r}} = {u^{r'}, u^{−r'}}` iff `r' = r` or `r' = −r` in
`ℤ/n`. -/
@[montpellier "78, 33"]
theorem prop6b (n : ℕ) (r r' : ZMod n) :
    ({Equiv.addRight r, Equiv.addRight (-r)} : Set (Equiv.Perm (ZMod n))) =
        {Equiv.addRight r', Equiv.addRight (-r')} ↔ r' = r ∨ r' = -r := by
  have inj : ∀ a b : ZMod n, Equiv.addRight a = Equiv.addRight b ↔ a = b := fun a b =>
    ⟨fun h => by simpa using congrArg (fun e : Equiv.Perm (ZMod n) => e 0) h, fun h => h ▸ rfl⟩
  constructor
  · intro h
    have : Equiv.addRight r' ∈ ({Equiv.addRight r, Equiv.addRight (-r)} :
        Set (Equiv.Perm (ZMod n))) := by rw [h]; exact Set.mem_insert _ _
    simpa [inj] using this
  · rintro (rfl | rfl)
    · rfl
    · rw [neg_neg, Set.pair_comm]

end Page33

/-! ## Pages 81–85: the universal coordinates, `(α, β)` -/

section Universal

variable {k : Type*} [CommRing k]

/-- **Page 82, (iii).** In the proper case, four consecutive vertices satisfy
`s_{n+3} − s_n = (1 + α)(s_{n+2} − s_{n+1})`, for every `n ∈ ℤ`, over any commutative ring. -/
@[montpellier "78, 82"]
theorem four_vertices (α : k) (n : ℤ) :
    s α (n + 3) - s α n = (1 + α) • (s α (n + 2) - s α (n + 1)) := by
  have step : ∀ m, s α (m + 1) = u α (s α m) := fun m => zpow_succ_apply _ _ _
  rw [show n + 3 = n + 2 + 1 by ring, step, show n + 2 = n + 1 + 1 by ring, step, step]
  generalize s α n = q
  refine Prod.ext ?_ ?_ <;>
    simp only [u_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring

/-- `σ₀ (x, y) = (1 − x + α y, (1 + β) y)`, page 83, (18). -/
def σ0 (α β : k) (q : k × k) : k × k := (1 - q.1 + α * q.2, (1 + β) * q.2)

/-- `σ₁ (x, y) = (y, x)`, page 83, (21). -/
def σ1 (q : k × k) : k × k := (q.2, q.1)

/-- **Page 83, (22).** `σ₀² = id ⇔ αβ = 0 ∧ β(β + 2) = 0`. -/
@[montpellier "78, 83"]
theorem σ0_sq_iff (α β : k) :
    (∀ q, σ0 α β (σ0 α β q) = q) ↔ α * β = 0 ∧ β * (β + 2) = 0 := by
  have key : ∀ q : k × k, σ0 α β (σ0 α β q) = (q.1 + α * β * q.2, (1 + β) ^ 2 * q.2) :=
    fun q => by simp only [σ0, Prod.mk.injEq]; constructor <;> ring
  simp only [key]
  constructor
  · intro h
    have h1 := h (0, 1)
    simp only [Prod.mk.injEq] at h1
    exact ⟨by linear_combination h1.1, by linear_combination h1.2⟩
  · rintro ⟨h1, h2⟩ q
    refine Prod.ext ?_ ?_
    · simp [h1]
    · linear_combination q.2 * h2

/-- The vertices from `s_{−1}`: `t m = (σ₀ σ₁)^m (0, 1) = s_{m−1}`. -/
def t (α β : k) (m : ℕ) : k × k := (fun q => σ0 α β (σ1 q))^[m] (0, 1)

/-- **Pages 82 and 84, Proposition.** Under (22), over a field, the following are equivalent:
(i) `β = 0`; (ii) `s₂ − s_{−1} = (1 + α)(s₁ − s₀)`; (ii′) `s₂ − s_{−1} ∥ s₁ − s₀`;
(iii) `s_{n+3} − s_n = (1 + α)(s_{n+2} − s_{n+1})` for all `n ≥ −1` (all `n ∈ ℤ` when
`β = 0`: `four_vertices`); (iv) `det σ₀ᵥ = −1`; (iv′) `det uᵥ = 1`; (iv″) `Tr σ₀ᵥ = 0`;
(v) not the improper case `2 ≠ 0`, `α = 0`, `β = −2`. -/
@[montpellier "78, 82–84"]
theorem prop82 {K : Type*} [Field K] (α β : K) (h22 : α * β = 0 ∧ β * (β + 2) = 0) :
    (β = 0 ↔ t α β 3 - t α β 0 = (1 + α) • (t α β 2 - t α β 1)) ∧
      (β = 0 ↔ ∃ c : K, t α β 3 - t α β 0 = c • (t α β 2 - t α β 1)) ∧
      (β = 0 ↔ ∀ m : ℕ, t α β (m + 3) - t α β m = (1 + α) • (t α β (m + 2) - t α β (m + 1))) ∧
      (β = 0 ↔ (!![-1, α; 0, 1 + β] : Matrix (Fin 2) (Fin 2) K).det = -1) ∧
      (β = 0 ↔ (!![-1, α; 0, 1 + β] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K).det = 1) ∧
      (β = 0 ↔ (!![-1, α; 0, 1 + β] : Matrix (Fin 2) (Fin 2) K).trace = 0) ∧
      (β = 0 ↔ ¬ ((2 : K) ≠ 0 ∧ α = 0 ∧ β = -2)) := by
  have t0 : t α β 0 = (0, 1) := rfl
  have t1 : t α β 1 = (0, 0) := by simp [t, σ0, σ1]
  have t2 : t α β 2 = (1, 0) := by simp [t, σ0, σ1]
  have t3 : t α β 3 = (1 + α, 1 + β) := by simp [t, σ0, σ1]
  have tsucc : ∀ m, t α β (m + 1) = σ0 α β (σ1 (t α β m)) := fun m => by
    simp only [t]; rw [Function.iterate_succ_apply']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t0, t1, t2, t3]
    constructor
    · rintro rfl; ext <;> simp
    · intro h; simpa using congrArg Prod.snd h
  · rw [t0, t1, t2, t3]
    constructor
    · rintro rfl; exact ⟨1 + α, by ext <;> simp⟩
    · rintro ⟨c, h⟩; simpa using congrArg Prod.snd h
  · constructor
    · rintro rfl m
      rw [show m + 3 = m + 2 + 1 from rfl, tsucc (m + 2), show m + 2 = m + 1 + 1 from rfl,
        tsucc (m + 1), tsucc m]
      generalize t α 0 m = q
      refine Prod.ext ?_ ?_ <;>
        simp only [σ0, σ1, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
    · intro h
      have h0 := h 0
      simp only [zero_add] at h0
      have := congrArg Prod.snd h0
      rw [t0, t1, t2, t3] at this
      simpa using this
  · rw [Matrix.det_fin_two_of]
    constructor
    · rintro rfl; ring
    · intro h; linear_combination -h
  · rw [Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
    constructor
    · rintro rfl; ring
    · intro h; linear_combination h
  · rw [Matrix.trace_fin_two_of]
    constructor
    · rintro rfl; ring
    · intro h; linear_combination h
  · obtain ⟨h1, h2⟩ := h22
    constructor
    · rintro rfl ⟨h2ne, -, hb⟩
      exact h2ne (by linear_combination hb)
    · intro hv
      by_contra hβ
      have hb : β + 2 = 0 := (mul_eq_zero.1 h2).resolve_left hβ
      have ha : α = 0 := (mul_eq_zero.1 h1).resolve_right hβ
      refine hv ⟨fun h => hβ ?_, ha, by linear_combination hb⟩
      linear_combination hb - h

/-- **Page 85, « on vérifie aisément ».** The improper realisation is faithful: its vertices are
`(m, −m)` and `(m + 1, −m)`, its sides lie on the lines `y = −m` (through `s_{2m}`, `s_{2m+1}`)
and `x = m + 1` (through `s_{2m+1}`, `s_{2m+2}`), and a vertex on one of these lines is one of the
two ends of that side. Over any commutative ring, so in characteristic `p` for the `2p`-gon and
in characteristic `0` for the `∞`-gon. -/
@[montpellier "78, 85"]
theorem imp_side_incidence (m n : ℤ) :
    let w := fun n : ℤ => ((ui : Equiv.Perm (k × k)) ^ n) (0, 0)
    ((w n).2 = -(m : k) → w n = w (2 * m) ∨ w n = w (2 * m + 1)) ∧
      ((w n).1 = (m : k) + 1 → w n = w (2 * m + 1) ∨ w n = w (2 * (m + 1))) := by
  intro w
  simp only [w]
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [(imp_vertex j).1, (imp_vertex m).1, (imp_vertex m).2, (imp_vertex (m + 1)).1]
    refine ⟨fun h => Or.inl ?_, fun h => Or.inr ?_⟩
    · rw [neg_inj.1 h]
    · have hj : (j : k) = ((m + 1 : ℤ) : k) := by push_cast; exact h
      rw [hj]
  · rw [(imp_vertex j).2, (imp_vertex m).1, (imp_vertex m).2, (imp_vertex (m + 1)).1]
    refine ⟨fun h => Or.inr ?_, fun h => Or.inl ?_⟩
    · rw [neg_inj.1 h]
    · rw [add_right_cancel h]

end Universal

/-! ## Pages 86–87: fixed points and the centre -/

section FixedPoints

variable {k : Type*} [CommRing k]

/-- **Page 86, (27).** In the proper case `β = 0`, the fixed points of `σ₀` are the solutions
of `2x − αy − 1 = 0`. -/
@[montpellier "78, 86"]
theorem fixed_σ0_iff (α : k) (q : k × k) : σ0 α 0 q = q ↔ 2 * q.1 - α * q.2 - 1 = 0 := by
  simp only [σ0, add_zero, one_mul, Prod.ext_iff, and_true]
  constructor <;> intro h <;> linear_combination -h

/-- **Page 86.** For `p = 2` and `α = 0` (the square in characteristic `2`), `σ₀` has no fixed
point: it is the translation by `e₁`. -/
@[montpellier "78, 86"]
theorem σ0_char_two [CharP k 2] (q : k × k) : σ0 (0 : k) 0 q = (q.1 + 1, q.2) := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  simp only [σ0, zero_mul, add_zero, one_mul, Prod.mk.injEq, and_true]
  linear_combination (-q.1) * h2

/-- **Page 86.** For `p = 2`, `α = 0`, `σ₀` has no fixed point. -/
@[montpellier "78, 86"]
theorem fixed_σ0_char_two [CharP k 2] [Nontrivial k] (q : k × k) : σ0 (0 : k) 0 q ≠ q := by
  rw [σ0_char_two]
  intro h
  have := congrArg Prod.fst h
  simp at this

omit [CommRing k] in
/-- **Page 86, (28).** The fixed points of `σ₁` are the line `x = y`. -/
@[montpellier "78, 86"]
theorem fixed_σ1_iff (q : k × k) : σ1 q = q ↔ q.1 = q.2 := by
  simp only [σ1, Prod.ext_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩

/-- The fixed points of `u_α`: `x = y` and `(2 − α) x = 1`. -/
theorem fixed_u_iff (α : k) (q : k × k) : u α q = q ↔ q.1 = q.2 ∧ (2 - α) * q.1 = 1 := by
  rw [u_apply, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by rw [← h2] at h1; linear_combination -h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← h1]; linear_combination -h2, h1⟩

/-- **Page 87, (29).** The fixed points of `G = ⟨σ₀, σ₁⟩` are those of `u = σ₀σ₁`. -/
@[montpellier "78, 87"]
theorem fixed_σ0_σ1_iff_fixed_u (α : k) (q : k × k) :
    (σ0 α 0 q = q ∧ σ1 q = q) ↔ u α q = q := by
  rw [fixed_σ0_iff, fixed_σ1_iff, fixed_u_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by rw [← h2] at h1; linear_combination h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← h1]; linear_combination h2, h1⟩

/-- **Page 87, (29).** Over a field, the centre `x₀ = y₀ = 1/(2 − α)` exists, and is unique,
iff `α ≠ 2`. -/
@[montpellier "78, 87"]
theorem existsUnique_centre_iff {K : Type*} [Field K] (α : K) :
    (∃! q : K × K, u α q = q) ↔ α ≠ 2 := by
  simp only [fixed_u_iff]
  constructor
  · rintro ⟨q, ⟨-, h⟩, -⟩ rfl
    simp at h
  · intro hα
    have h2 : (2 : K) - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
    refine ⟨((2 - α)⁻¹, (2 - α)⁻¹), ⟨rfl, mul_inv_cancel₀ h2⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hxy, hx⟩
    simp only at hxy hx
    subst hxy
    have : x = (2 - α)⁻¹ := by field_simp; linear_combination hx
    rw [this]

/-- **Page 87, (30).** The linear part of `u_α` has trace `α` (its determinant `1` is
`Folder78.linPart_det`). -/
@[montpellier "78, 87"]
theorem linPart_trace (α : k) : (!![α, -1; 1, 0] : Matrix (Fin 2) (Fin 2) k).trace = α := by
  simp [Matrix.trace_fin_two]

end FixedPoints

/-! ## Pages 94–95, case III: `α = 2` -/

section CaseThree

variable {k : Type*} [CommRing k]

/-- `F_n(2) = n` for `n` odd. -/
theorem F_odd_eval_two (m : ℤ) : (F k (2 * m + 1)).eval 2 = 2 * m + 1 := by
  rw [F_odd k (2 * m + 1) m rfl, eval_add, S_eval_two, S_eval_two]
  push_cast; ring

/-- `F_n(2) = n/2` for `n` even. -/
theorem F_even_eval_two (m : ℤ) : (F k (2 * m)).eval 2 = m := by
  rw [F_even k (2 * m) m rfl, S_eval_two]
  push_cast; ring

/-- In characteristic `p` odd, `F_n(2) = 0 ⇔ p ∣ n`. -/
theorem F_eval_two_eq_zero_iff [Nontrivial k] (p : ℕ) [CharP k p] (hp : p.Prime)
    (hp2 : p ≠ 2) (n : ℤ) : (F k n).eval 2 = 0 ↔ (p : ℤ) ∣ n := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [F_even_eval_two, CharP.intCast_eq_zero_iff k p]
    have hcop : IsCoprime (p : ℤ) 2 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have := (Nat.coprime_primes hp Nat.prime_two).2 hp2
      exact_mod_cast this
    exact ⟨fun h => Dvd.dvd.mul_left h 2, fun h => hcop.dvd_of_dvd_mul_left h⟩
  · rw [F_odd_eval_two]
    have := CharP.intCast_eq_zero_iff k p (2 * m + 1)
    push_cast at this
    exact this

/-- **Pages 94–95, case III.** In characteristic `p` odd, `u_2` has order `p`: the `p`-gon
without centre of page 95. -/
@[montpellier "78, 95"]
theorem orderOf_u_two [Nontrivial k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) :
    orderOf (u (2 : k)) = p := by
  apply orderOf_eq_prime
  · rw [← zpow_natCast, zpow_eq_one_iff, F_eval_two_eq_zero_iff p hp.out hp2]
  · intro h
    have h1 : u (2 : k) ^ (1 : ℤ) = 1 := by rw [zpow_one]; exact h
    rw [zpow_eq_one_iff, F_eval_two_eq_zero_iff p hp.out hp2] at h1
    have := Int.le_of_dvd one_pos h1
    have := hp.out.two_le
    omega

/-- **Page 95.** For `p = 2`, `α = 2 = 0` is the square, of order `4`. -/
@[montpellier "78, 95"]
theorem orderOf_u_two_char_two [Nontrivial k] [CharP k 2] : orderOf (u (2 : k)) = 4 := by
  have h : (2 : k) = -2 := by
    have : (2 : k) = 0 := CharP.cast_eq_zero k 2
    rw [this, neg_zero]
  rw [h, strip_orderOf 2]

/-- **Page 95.** In characteristic `0`, `u_2` has infinite order. -/
@[montpellier "78, 95"]
theorem u_two_zpow_eq_one_iff_charZero [CharZero k] (n : ℤ) : u (2 : k) ^ n = 1 ↔ n = 0 := by
  rw [zpow_eq_one_iff]
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [F_even_eval_two]; norm_cast; omega
  · rw [F_odd_eval_two]
    constructor
    · intro h; exfalso
      have : ((2 * m + 1 : ℤ) : k) = 0 := by push_cast; exact h
      have := Int.cast_eq_zero.1 this
      omega
    · intro h; omega

end CaseThree

/-! ## Pages 96–100: the conic -/

section Conic

/-- **Page 97, margin, refuted as written.** The margin says that for `α ≠ 0, 1`
(« `n ≥ 5` ») the canonical conic `f_α = 0` is the only circumscribed conic. For `α = −1`
(the triangle; `α ≠ 0, 1`) over `ℚ`, every vertex lies on `f_{−1} = 0` and also on the circle
`f₀ = x² − x + y² − y = 0`, and `f₀` is not a multiple of `f_{−1}`. -/
@[montpellier "78, 97"]
theorem page97_fails :
    (-1 : ℚ) ≠ 0 ∧ (-1 : ℚ) ≠ 1 ∧ (∀ n, fα (-1 : ℚ) (s (-1) n) = 0) ∧
      (∀ n, fα (0 : ℚ) (s (-1) n) = 0) ∧ ∀ c : ℚ, ¬ ∀ q : ℚ × ℚ, fα 0 q = c * fα (-1) q := by
  have h3 : u (-1 : ℚ) ^ (3 : ℤ) = 1 := by
    rw [zpow_eq_one_iff, F_three]; norm_num
  refine ⟨by norm_num, by norm_num, (conic_invariant _).2, fun n => ?_, fun c h => ?_⟩
  · have hs : s (-1 : ℚ) n = s (-1) (n % 3) := by
      simp only [s]; rw [zpow_eq_zpow_emod n h3]
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rw [hs]
    rcases hr with h | h | h <;> rw [h]
    · rw [s_zero]; simp [fα]
    · rw [s_one]; simp [fα]
    · rw [s_two]; simp [fα]
  · have a := h (1, 1)
    have b := h (2, 0)
    norm_num [fα] at a b
    linarith

/-- **Page 100.** In the coordinates `v = x − y`, `w = x + y`, `f₂ = v² − w`. -/
@[montpellier "78, 100"]
theorem parabola {k : Type*} [CommRing k] (q : k × k) :
    fα (2 : k) q = (q.1 - q.2) ^ 2 - (q.1 + q.2) := by
  simp only [fα]; ring

/-- **Page 100.** In the coordinates `(v, w)`, `u(v, w) = (v + 1, 1 + 2v + w)`, so
`u(v, v²) = (v + 1, (v + 1)²)`: on the parabola, `u` is the translation `v ↦ v + 1`. -/
@[montpellier "78, 100"]
theorem parabola_u {k : Type*} [CommRing k] (q : k × k) :
    (u (2 : k) q).1 - (u 2 q).2 = (q.1 - q.2) + 1 ∧
      (u (2 : k) q).1 + (u 2 q).2 = 1 + 2 * (q.1 - q.2) + (q.1 + q.2) ∧
      (q.1 + q.2 = (q.1 - q.2) ^ 2 →
        (u (2 : k) q).1 + (u 2 q).2 = ((u (2 : k) q).1 - (u 2 q).2) ^ 2) := by
  simp only [u_apply]
  refine ⟨by ring, by ring, fun h => ?_⟩
  linear_combination h

/-- The reading's conclusion from page 100: the vertices of `u_2` are the points `v = m`,
`w = m²`. -/
theorem parabola_vertex {k : Type*} [CommRing k] (m : ℤ) :
    (s (2 : k) m).1 - (s 2 m).2 = m ∧ (s (2 : k) m).1 + (s 2 m).2 = (m : k) ^ 2 := by
  have step : ∀ n, s (2 : k) (n + 1) = u 2 (s 2 n) := fun n => zpow_succ_apply _ _ _
  induction m using Int.induction_on with
  | zero => simp [s_zero]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [step]
    obtain ⟨a, b, c⟩ := parabola_u (s (2 : k) n)
    refine ⟨by rw [a, h1]; push_cast; ring, by rw [b, h1, h2]; push_cast; ring⟩
  | pred n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : s (2 : k) (-(n : ℤ)) = u 2 (s 2 (-(n : ℤ) - 1)) := by
      rw [← step, sub_add_cancel]
    obtain ⟨a, b, -⟩ := parabola_u (s (2 : k) (-(n : ℤ) - 1))
    rw [e] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [a] at h1; push_cast at h1 ⊢; linear_combination h1
    · rw [b] at h2; rw [a] at h1; push_cast at h1 h2 ⊢; linear_combination h2 - 2 * h1

end Conic

/-! ## Page 43: the stabiliser of the vertex set, his « vérifier ! » -/

section Page43

/-- **Page 43, the case `α = 2`.** The page finds that the stabiliser in `Aff(E)` of the set `S`
of vertices is `Aut(E, S, ω)` except for `α = 2` or `α = −2`, where it is `Aff(S, Z)`, and writes
« vérifier ! » in the margin. For the parabola `5`-gon (`α = 2` over `𝔽₅`) the linear map
`g (x, y) = (3x + y, x + 3y)` sends `s_m` to `s_{2m}`, so it preserves `S`; it is in `Aff(S, Z)`
(`m ↦ 2m`) but is neither a rotation `u^j` nor a reflection `σ₁ u^j`: evidence for the
exception. -/
@[montpellier "78, 43"]
theorem page43_check :
    (∀ m : ℤ, ((3 * (s (2 : ZMod 5) m).1 + (s 2 m).2, (s (2 : ZMod 5) m).1 + 3 * (s 2 m).2) :
        ZMod 5 × ZMod 5) = s 2 (2 * m)) ∧
      ∀ j : ℤ, (∃ q : ZMod 5 × ZMod 5, (3 * q.1 + q.2, q.1 + 3 * q.2) ≠ (u (2 : ZMod 5) ^ j) q) ∧
        ∃ q : ZMod 5 × ZMod 5, (3 * q.1 + q.2, q.1 + 3 * q.2) ≠
          ((σ₁ : Equiv.Perm (ZMod 5 × ZMod 5)) * u (2 : ZMod 5) ^ j) q := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  have det : ∀ p q : ZMod 5 × ZMod 5, p.1 - p.2 = q.1 - q.2 → p.1 + p.2 = q.1 + q.2 → p = q :=
    fun p q h1 h2 => Prod.ext (by linear_combination 3 * (h1 + h2) + (q.1 - p.1) * h5)
      (by linear_combination 3 * (h2 - h1) + (q.2 - p.2) * h5)
  refine ⟨fun m => ?_, fun j => ?_⟩
  · obtain ⟨a1, a2⟩ := parabola_vertex (k := ZMod 5) m
    obtain ⟨b1, b2⟩ := parabola_vertex (k := ZMod 5) (2 * m)
    apply det
    · simp only
      push_cast at b1
      linear_combination 2 * a1 - b1
    · simp only
      push_cast at b2
      linear_combination 4 * a2 - b2
  · -- an element of `⟨u, σ₁⟩` fixing `s₀ = (0, 0)` is `1` or `σ₁`
    have key : (u (2 : ZMod 5) ^ j) (0, 0) = (0, 0) → u (2 : ZMod 5) ^ j = 1 := fun h => by
      have h' : s (2 : ZMod 5) j = (0, 0) := h
      rw [vertex_eq_iff] at h'
      exact (zpow_eq_one_iff _ _).2 h'
    refine ⟨?_, ?_⟩
    · by_contra hne
      push Not at hne
      have h0 := hne (0, 0)
      have hu := key (by rw [← h0]; decide)
      have h1 := hne (1, 0)
      rw [hu] at h1
      revert h1; decide
    · by_contra hne
      push Not at hne
      have h0 := hne (0, 0)
      have hσ : (u (2 : ZMod 5) ^ j) (0, 0) = (0, 0) := by
        have : σ₁ ((u (2 : ZMod 5) ^ j) (0, 0)) = (0, 0) := by
          rw [← Equiv.Perm.mul_apply, ← h0]; decide
        have := congrArg σ₁ this
        simpa [σ₁] using this
      have hu := key hσ
      have h1 := hne (1, 0)
      rw [hu, mul_one] at h1
      revert h1; decide

/-- **Page 43, the case `α = −2`, his « vérifier ! » answered.** For `α = −2` the page says
the stabiliser of `S`, as a group of permutations of `S`, is `Aff(S, Z)`. Over `𝔽₃` (the hexagon
in characteristic `3`, `s_{2m} = (−m, m)`, `s_{2m+1} = (1 + m, −m)`: the six points of the lines
`x + y = 0` and `x + y = 1`) the shear `g (x, y) = (2x + y, −x)`, which fixes the first line
pointwise and translates the second along itself, sends `s_n` to `s_n` for `n` even and to
`s_{n+2}` for `n` odd: it preserves `S`. It is `s_n ↦ s_{an+c}` for no integers `a`, `c`, so it
is not in `Aff(S, Z)`: the stabiliser is larger. -/
@[montpellier "78, 43"]
theorem page43_strip :
    (∀ n : ℤ, ∃ m : ℤ, ((2 * (s (-2 : ZMod 3) n).1 + (s (-2 : ZMod 3) n).2,
        -(s (-2 : ZMod 3) n).1) : ZMod 3 × ZMod 3) = s (-2) m) ∧
      ¬ ∃ a c : ℤ, ∀ n : ℤ, ((2 * (s (-2 : ZMod 3) n).1 + (s (-2 : ZMod 3) n).2,
        -(s (-2 : ZMod 3) n).1) : ZMod 3 × ZMod 3) = s (-2) (a * n + c) := by
  have hg : ∀ m : ℤ,
      ((2 * (s (-2 : ZMod 3) (2 * m)).1 + (s (-2 : ZMod 3) (2 * m)).2,
        -(s (-2 : ZMod 3) (2 * m)).1) : ZMod 3 × ZMod 3) = s (-2) (2 * m) ∧
      ((2 * (s (-2 : ZMod 3) (2 * m + 1)).1 + (s (-2 : ZMod 3) (2 * m + 1)).2,
        -(s (-2 : ZMod 3) (2 * m + 1)).1) : ZMod 3 × ZMod 3) = s (-2) (2 * (m + 1) + 1) := by
    intro m
    rw [(strip_vertex m).1, (strip_vertex m).2, (strip_vertex (m + 1)).2]
    constructor <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> push_cast <;> ring
  refine ⟨fun n => ?_, fun ⟨a, c, h⟩ => ?_⟩
  · obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · exact ⟨_, (hg m).1⟩
    · exact ⟨_, (hg m).2⟩
  have e0 := h (2 * 0)
  have e1 := h (2 * 1)
  have e2 := h (2 * 0 + 1)
  rw [(hg 0).1, strip_vertex_eq_iff (k := ZMod 3) 3] at e0
  rw [(hg 1).1, strip_vertex_eq_iff (k := ZMod 3) 3] at e1
  rw [(hg 0).2, strip_vertex_eq_iff (k := ZMod 3) 3] at e2
  push_cast at e0 e1 e2
  omega

end Page43

/-! ## Page 66: the basis of invariant polynomials -/

section Page66

variable {K : Type*} [Field K]

/-- The page's `φ_{a,i} = x^a y^{a+in} + y^a x^{a+in}`. -/
noncomputable def phi (n a i : ℕ) : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (a + i * n) +
    MvPolynomial.X 1 ^ a * MvPolynomial.X 0 ^ (a + i * n)

/-- **Page 66, refuted as written.** The page gives as a basis of the polynomials invariant
under `D = Aut(Π_{ζ,n})` (`u (x, y) = (ζ x, ζ⁻¹ y)` and the swap) the constant `1` and the
`φ_{a,i}`, `a ∈ ℕ`, `i ∈ ℕ*`. The invariant `xy` is not in their span: no `φ_{a,i}` has the
monomial `xy`. The reading's basis adds the `(xy)^a`; the ring of invariants `k[xy, xⁿ + yⁿ]`
that the page draws next is not affected. -/
@[montpellier "78, 66"]
theorem page66_fails {n : ℕ} (hn : 1 ≤ n) {ζ : K} (hζ : ζ ≠ 0) :
    MvPolynomial.aeval (![ζ • MvPolynomial.X 0, ζ⁻¹ • MvPolynomial.X 1] :
        Fin 2 → MvPolynomial (Fin 2) K)
        (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) =
        MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) =
        MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ∉
        Submodule.span K (insert 1 {q | ∃ a i : ℕ, 1 ≤ i ∧ q = phi n a i}) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_mul_smul_comm, mul_inv_cancel₀ hζ, one_smul]
  · simp only [map_mul, MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · set m : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have hm : ∀ a b : ℕ, Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = m → a = 1 ∧ b = 1 :=
      fun a b h => ⟨by simpa [m] using DFunLike.congr_fun h 0,
        by simpa [m] using DFunLike.congr_fun h 1⟩
    have hmon : ∀ a b : ℕ, (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b :
        MvPolynomial (Fin 2) K) = MvPolynomial.monomial
          (Finsupp.single 0 a + Finsupp.single 1 b) 1 := fun a b => by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
    have hcoeff : ∀ a b : ℕ, ¬ (a = 1 ∧ b = 1) →
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K).coeff m = 0 :=
      fun a b hab => by
        rw [hmon, MvPolynomial.coeff_monomial]
        split_ifs with h
        · exact absurd (hm a b h.symm) hab
        · rfl
    intro hmem
    have hle : Submodule.span K (insert 1 {q | ∃ a i : ℕ, 1 ≤ i ∧ q = phi n a i}) ≤
        LinearMap.ker (MvPolynomial.lcoeff K m) := by
      rw [Submodule.span_le]
      rintro q (rfl | ⟨a, i, hi, rfl⟩)
      · simpa using hcoeff 0 0 (by simp)
      · have hin : 1 ≤ i * n := Nat.mul_pos (by omega) (by omega)
        simp only [SetLike.mem_coe, LinearMap.mem_ker, phi, map_add,
          MvPolynomial.lcoeff_apply]
        rw [mul_comm (MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) K),
          hcoeff a (a + i * n) (by omega),
          hcoeff (a + i * n) a (by omega), add_zero]
    have := hle hmem
    simp only [LinearMap.mem_ker, MvPolynomial.lcoeff_apply] at this
    have h1 := hmon 1 1
    simp only [pow_one] at h1
    rw [h1, MvPolynomial.coeff_monomial] at this
    split_ifs at this with h
    · exact one_ne_zero this
    · exact h rfl

end Page66

end Grothendieck.Folder78Polygons
