/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder140_2Legendre
import Grothendieck.Attr

/-!
# `U_{0,3}` and the curves rigidified at level 2 (folder 140-2, pages 554–555 and 560–562)

The corollaire of page 554 is an isomorphism `φ : U_{0,3} ≃ M_{1,1}[2]′` over `ℤ[1/2]`, compatible
with `𝔖₃` by (40), page 555: `φ(u.x) = (σ₁uσ₁⁻¹) φ(x)`, `σ₁` the transposition of `0` and `∞`.

**Here it is on the complex points, as a bijection of sets.** The curves are the tori `ℂ/𝔓`; a
rigidification is a numbering of the three points of order `2` by `0`, `1`, `∞` (`Rig`), and two
rigidified curves are identified when they are isomorphic, the automorphism `-1` being without
effect on the points of order `2`: this is the prime of `M_{1,1}[2]′`. Neither the schemes over
`ℤ[1/2]`, nor the families, nor the structure of variety over `ℂ` are treated.

As on pages 548–554, the four points of the projective line `(ℂ/𝔓)/±1` are the zero of the curve,
`s₁`, and the points of order `2`, `s₂`, `s₃`, `s₄`; the point of `U_{0,3}` is the image of `s₄`
when `s₁`, `s₂`, `s₃` are sent to `0`, `1`, `∞`. With `℘` as the coordinate, it is
`(e₀ - e₁)/(e_∞ - e₁)` (`Rig.toU`).

* `φ`, `φ_smul`: the corollaire, and (40).
* `Rig.legendre_equation`: the torus is the curve `y² = X (X - 1) (X - λ)`, up to a factor.
* `Rig.j_eq`: `j` of the torus is `256 (λ² - λ + 1)³/(λ² (λ - 1)²)`.
* `homothetic_iff`: (53), page 560: two tori are isomorphic if and only if the parameters are in
  the same orbit of `𝔖₃`; `quotEquiv`: `j` identifies `U_{0,3}/𝔖₃` with the affine line.

The proof uses folder 62: the lattice is determined by `g₂` and `g₃` (page 92), these take all the
values with `g₂³ ≠ 27g₃²` (page 91), and the `e_i` are the roots of `4z³ - g₂z - g₃` (page 90).

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 548–555, 560–562, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Legendre

open Complex PeriodPair Folder62Classical Folder62Jacobi Folder62JacobiComplements
open Folder62Inversion Folder62Modular
open Equiv (Perm)

/-! ### The rigidified curves -/

theorem half_iff {L : PeriodPair} {a z : ℂ} (h : IsHalf L a) (hz : z ∉ L.lattice) :
    ℘[L] z = ℘[L] a ↔ z - a ∈ L.lattice :=
  Folder62JacobiComplements.IsHalf.weierstrassP_eq_iff h hz

/-- A complex point of `M_{1,1}[2]′`: a complex torus `ℂ/𝔓`, `𝔓` the lattice of the pair `L`, and
a numbering `w` of its three points of order `2` by `0`, `1`, `∞` (written `0`, `1`, `2`). By (27),
page 548, such a numbering is an isomorphism of `𝔽₂²` with the group of the points `x`, `2x = 0`. -/
structure Rig where
  /-- The pair of periods. -/
  L : PeriodPair
  /-- Representatives of the points of order `2`. -/
  w : Fin 3 → ℂ
  /-- They are of order `2`. -/
  half : ∀ i, IsHalf L (w i)
  /-- They are distinct in `ℂ/𝔓`. -/
  ne : ∀ i j, i ≠ j → w i - w j ∉ L.lattice

namespace Rig

/-- The values of `℘` at the points of order `2`. -/
def e (m : Rig) (i : Fin 3) : ℂ := ℘[m.L] (m.w i)

theorem e_injective (m : Rig) : Function.Injective m.e := by
  intro i j hij
  by_contra h
  exact m.ne i j h ((half_iff (m.half j) (m.half i).notMem).1 hij)

theorem e_sum (m : Rig) : m.e 0 + m.e 1 + m.e 2 = 0 ∧
    m.L.g₂ = -4 * (m.e 0 * m.e 1 + m.e 1 * m.e 2 + m.e 2 * m.e 0) ∧
      m.L.g₃ = 4 * m.e 0 * m.e 1 * m.e 2 := by
  have T : IsTriple m.L (m.w 0) (m.w 1) (-(m.w 0 + m.w 1)) :=
    { ha := m.half 0
      hb := m.half 1
      hc := ⟨fun h => m.ne 0 1 (by decide) (by
          have h1 := sub_mem (neg_mem h) (m.half 1).two_mem
          rwa [neg_neg, show m.w 0 + m.w 1 - 2 * m.w 1 = m.w 0 - m.w 1 by ring] at h1), by
        have h1 := neg_mem (add_mem (m.half 0).two_mem (m.half 1).two_mem)
        rwa [show -(2 * m.w 0 + 2 * m.w 1) = 2 * -(m.w 0 + m.w 1) by ring] at h1⟩
      sum := by ring }
  have h1 := p61_e_root m.L (m.half 2).two_mem (by simpa using (m.half 2).notMem)
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℂ), T.p90_cubic, mul_eq_zero, mul_eq_zero,
    mul_eq_zero, or_iff_right (by norm_num : (4 : ℂ) ≠ 0), sub_eq_zero, sub_eq_zero] at h1
  have h2 := (h1.resolve_left (not_or.2 ⟨fun h => absurd (m.e_injective (a₁ := 2) (a₂ := 0) h)
    (by decide), fun h => absurd (m.e_injective (a₁ := 2) (a₂ := 1) h) (by decide)⟩))
  have h3 := T.e_sum
  rw [← sub_eq_zero.1 h2] at h3
  exact h3

/-- Two rigidified curves are isomorphic if a multiplication by `a ≠ 0` carries the lattice on the
lattice and the numbered points on the numbered points. -/
instance setoid : Setoid Rig where
  r m m' := ∃ a : ℂ, a ≠ 0 ∧ IsScaled a m.L m'.L ∧ ∀ i, a * m.w i - m'.w i ∈ m'.L.lattice
  iseqv :=
    { refl := fun m => ⟨1, one_ne_zero, fun x => by rw [one_mul], fun i => by simp⟩
      symm := by
        rintro m m' ⟨a, ha, hs, hw⟩
        have hs' : IsScaled a⁻¹ m'.L m.L := fun x => by
          rw [← hs (a⁻¹ * x), mul_inv_cancel_left₀ ha]
        refine ⟨a⁻¹, inv_ne_zero ha, hs', fun i => ?_⟩
        have h := neg_mem ((hs' _).2 (hw i))
        rwa [mul_sub, inv_mul_cancel_left₀ ha, neg_sub] at h
      trans := by
        rintro m m' m'' ⟨a, ha, hs, hw⟩ ⟨b, hb, hs', hw'⟩
        refine ⟨b * a, mul_ne_zero hb ha, fun x => by rw [mul_assoc, hs', hs], fun i => ?_⟩
        have h := add_mem ((hs' _).2 (hw i)) (hw' i)
        rwa [show b * (a * m.w i - m'.w i) + (b * m'.w i - m''.w i) =
          b * a * m.w i - m''.w i by ring] at h }

/-- The operation of `𝔖₃` on the numberings. -/
def perm (v : Perm (Fin 3)) (m : Rig) : Rig where
  L := m.L
  w := m.w ∘ ⇑v⁻¹
  half _ := m.half _
  ne _ _ h := m.ne _ _ fun h' => h (v⁻¹.injective h')

/-- The point of `U_{0,3}` of a rigidified curve. -/
def toU (m : Rig) : U03 := ⟨param m.e, param_ne m.e_injective⟩

/-- `ax ≡ x'` modulo the periods gives `℘'(x') = a⁻² ℘(x)`. -/
theorem e_eq_of_scaled {m m' : Rig} {a : ℂ} (ha : a ≠ 0) (hs : IsScaled a m.L m'.L) (i : Fin 3) :
    a * m.w i - m'.w i ∈ m'.L.lattice ↔ m'.e i = a⁻¹ ^ 2 * m.e i := by
  have h1 : a * m.w i ∉ m'.L.lattice := fun h => (m.half i).notMem ((hs _).1 h)
  rw [← half_iff (m'.half i) h1, weierstrassP_scale ha hs (m.half i).notMem]
  exact eq_comm

/-- Two rigidified curves are isomorphic if and only if they have the same parameter. -/
theorem toU_eq_iff (m m' : Rig) : m.toU = m'.toU ↔ m ≈ m' := by
  constructor
  · intro h
    have h' : param m.e = param m'.e := congrArg Subtype.val h
    obtain ⟨s1, s2, s3⟩ := m.e_sum
    obtain ⟨t1, t2, t3⟩ := m'.e_sum
    have d1 : m.e 2 - m.e 1 ≠ 0 := sub_ne_zero.2 (m.e_injective.ne (by decide))
    have d2 : m'.e 2 - m'.e 1 ≠ 0 := sub_ne_zero.2 (m'.e_injective.ne (by decide))
    rw [param, param, div_eq_div_iff d1 d2] at h'
    set c := (m'.e 2 - m'.e 1) / (m.e 2 - m.e 1) with hc
    have hc0 : c ≠ 0 := div_ne_zero d2 d1
    have k2 : m'.e 2 - m'.e 1 = c * (m.e 2 - m.e 1) := (div_mul_cancel₀ _ d1).symm
    have k0 : m'.e 0 - m'.e 1 = c * (m.e 0 - m.e 1) := mul_right_cancel₀ d1 (by
      linear_combination -h' + (m.e 0 - m.e 1) * k2)
    have q1 : m'.e 1 = c * m.e 1 := by linear_combination (t1 - c * s1 - k0 - k2) / 3
    have q0 : m'.e 0 = c * m.e 0 := by linear_combination k0 + q1
    have q2 : m'.e 2 = c * m.e 2 := by linear_combination k2 + q1
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) two_pos
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hc0 (by rw [← hb, zero_pow two_ne_zero])
    have ha := inv_ne_zero hb0
    obtain ⟨N, n1, n2⟩ := exists_homothety m.L ha
    obtain ⟨g2, g3, -⟩ := p91_homogeneous ha n1 n2
    have hN : N.lattice = m'.L.lattice := by
      refine lattice_eq_of_g₂_g₃ ?_ ?_
      · rw [g2, inv_inv, t2, q0, q1, q2, s2, ← hb]; ring
      · rw [g3, inv_inv, t3, q0, q1, q2, s3, ← hb]; ring
    have hs : IsScaled b⁻¹ m.L m'.L := fun x => by
      rw [← hN, PeriodPair.mem_lattice, PeriodPair.mem_lattice, n1, n2]
      refine exists_congr fun m => exists_congr fun n =>
        ⟨fun e => mul_left_cancel₀ ha ?_, fun e => ?_⟩
      · linear_combination e
      · linear_combination b⁻¹ * e
    refine ⟨b⁻¹, ha, hs, fun i => (e_eq_of_scaled ha hs i).2 ?_⟩
    rw [inv_inv, hb]
    fin_cases i
    exacts [q0, q1, q2]
  · rintro ⟨a, ha, hs, hw⟩
    refine Subtype.ext ?_
    have h := fun i => (e_eq_of_scaled ha hs i).1 (hw i)
    change param m.e = param m'.e
    rw [param, param, h, h, h, ← mul_sub, ← mul_sub,
      mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero ha))]

/-- Every lattice has a numbering, with `ω₁/2`, `ω₂/2` and `-(ω₁ + ω₂)/2`. -/
def ofPair (L : PeriodPair) : Rig where
  L := L
  w := ![hω₁ L, hω₂ L, hω₃ L]
  half i := by
    fin_cases i
    exacts [(triple L).ha, (triple L).hb, (triple L).hc]
  ne i j h := by
    have T := triple L
    have hh : ∀ i, IsHalf L (![hω₁ L, hω₂ L, hω₃ L] i) := fun i => by
      fin_cases i
      exacts [T.ha, T.hb, T.hc]
    have hinj : Function.Injective fun i => ℘[L] (![hω₁ L, hω₂ L, hω₃ L] i) :=
      injective_three (Ne.symm (sub_ne_zero.1 T.e_ne)) (Ne.symm (sub_ne_zero.1 T.swap.e_ne))
        (Ne.symm (sub_ne_zero.1 T.rot.e_ne))
    exact fun hm => h (hinj ((half_iff (hh j) (hh i).notMem).2 hm))

/-- Every point of `U_{0,3}` is the parameter of a rigidified curve. -/
theorem toU_surjective : Function.Surjective toU := by
  rintro ⟨x, h0, h1⟩
  obtain ⟨e, he, hx, hs⟩ := exists_param h0 h1
  have h3 : e 2 = -e 0 - e 1 := by linear_combination hs
  have hD : (-4 * (e 0 * e 1 + e 1 * e 2 + e 2 * e 0)) ^ 3 - 27 * (4 * e 0 * e 1 * e 2) ^ 2 ≠
      0 := by
    have h4 : (-4 * (e 0 * e 1 + e 1 * e 2 + e 2 * e 0)) ^ 3 - 27 * (4 * e 0 * e 1 * e 2) ^ 2 =
        16 * ((e 0 - e 1) * (e 1 - e 2) * (e 2 - e 0)) ^ 2 := by rw [h3]; ring
    rw [h4]
    have d1 := sub_ne_zero.2 (he.ne (a₁ := 0) (a₂ := 1) (by decide))
    have d2 := sub_ne_zero.2 (he.ne (a₁ := 1) (a₂ := 2) (by decide))
    have d3 := sub_ne_zero.2 (he.ne (a₁ := 2) (a₂ := 0) (by decide))
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero d1 d2) d3))
  obtain ⟨L, -, g2, g3⟩ := p91_exists_g₂_g₃ hD
  have hr : ∀ z, (z - e₁ L) * (z - e₂ L) * (z - e₃ L) = (z - e 0) * (z - e 1) * (z - e 2) :=
    fun z => by
      have h := (triple L).p90_cubic z
      rw [g2, g3] at h
      simp only [e₁, e₂, e₃]
      linear_combination -h / 4 + z ^ 2 * hs
  obtain ⟨M, -, m1, m2⟩ := exists_reorder L (he.ne (a₁ := 0) (a₂ := 1) (by decide))
    (by rw [hr]; ring) (by rw [hr]; ring)
  have m3 : e₃ M = e 2 := by
    have h := (triple M).e_sum.1
    change e₁ M + e₂ M + e₃ M = 0 at h
    linear_combination h - hs - m1 - m2
  refine ⟨ofPair M, Subtype.ext ?_⟩
  refine Eq.trans ?_ hx
  refine congrArg param (funext fun i => ?_)
  fin_cases i
  exacts [m1, m2, m3]

/-- (40): the numbering changed by `σ₁uσ₁⁻¹` has the parameter `u.x`. -/
theorem toU_perm (m : Rig) (u : Perm (Fin 3)) :
    (m.perm (σ₁ * u * σ₁⁻¹)).toU = u • m.toU :=
  Subtype.ext (param_perm m.e_injective u)

/-- `j` of the torus, `1728 g₂³/(g₂³ - 27g₃²)`, is `j(λ)`. -/
theorem j_eq (m : Rig) : 1728 * J m.L = jL m.toU := by
  obtain ⟨s1, s2, s3⟩ := m.e_sum
  have hD := disc_ne_zero m.L
  have d1 : m.e 2 - m.e 1 ≠ 0 := sub_ne_zero.2 (m.e_injective.ne (by decide))
  have h2 : m.e 2 = -m.e 0 - m.e 1 := by linear_combination s1
  obtain ⟨k0, k1⟩ := m.toU.property
  have hd : (m.toU : ℂ) ^ 2 * (m.toU - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 k0) (pow_ne_zero 2 (sub_ne_zero.2 k1))
  have hx : (m.toU : ℂ) * (m.e 2 - m.e 1) = m.e 0 - m.e 1 := div_mul_cancel₀ _ d1
  set x := (m.toU : ℂ)
  set d := m.e 2 - m.e 1 with hd'
  have r1 : m.e 1 = -(1 + x) * d / 3 := by
    linear_combination (s1 + hx + hd') / 3
  have r0 : m.e 0 = x * d + -(1 + x) * d / 3 := by linear_combination r1 - hx
  have r2 : m.e 2 = d + -(1 + x) * d / 3 := by linear_combination r1 - hd'
  rw [J, jL, ← mul_div_assoc, div_eq_div_iff hD hd, s2, s3, r0, r1, r2]
  ring

/-- The torus `ℂ/𝔓` is the curve of Legendre `y² = X (X - 1) (X - λ)` with `λ` its parameter, for
`X = (℘ - e₁)/(e_∞ - e₁)`. -/
theorem legendre_equation (m : Rig) {z : ℂ} (hz : z ∉ m.L.lattice) :
    let d := m.e 2 - m.e 1
    let X := (℘[m.L] z - m.e 1) / d
    ℘'[m.L] z ^ 2 = 4 * d ^ 3 * (X * (X - 1) * (X - m.toU)) := by
  obtain ⟨s1, s2, s3⟩ := m.e_sum
  have d1 : m.e 2 - m.e 1 ≠ 0 := sub_ne_zero.2 (m.e_injective.ne (by decide))
  intro d X
  have h1 : X * d = ℘[m.L] z - m.e 1 := div_mul_cancel₀ _ d1
  have h2 : (m.toU : ℂ) * d = m.e 0 - m.e 1 := div_mul_cancel₀ _ d1
  have h3 : 4 * d ^ 3 * (X * (X - 1) * (X - m.toU)) =
      4 * ((X * d) * (X * d - d) * (X * d - m.toU * d)) := by ring
  rw [h3, h1, h2, m.L.derivWeierstrassP_sq z hz, s2, s3]
  linear_combination 4 * ℘[m.L] z ^ 2 * s1

end Rig

/-! ### The corollary of pages 554–555 -/

/-- The set of the complex points of `M_{1,1}[2]′`. -/
abbrev M112 : Type := Quotient Rig.setoid

theorem perm_congr (v : Perm (Fin 3)) {m m' : Rig} (h : m ≈ m') : m.perm v ≈ m'.perm v :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2 _⟩

/-- `𝔖₃` operates on `M_{1,1}[2]′` by the numberings. -/
instance : MulAction (Perm (Fin 3)) M112 where
  smul v := Quotient.map (Rig.perm v) fun _ _ => perm_congr v
  one_smul q := by
    induction q using Quotient.inductionOn with | h m => ?_
    exact congrArg (Quotient.mk _) rfl
  mul_smul u v q := by
    induction q using Quotient.inductionOn with | h m => ?_
    refine congrArg (Quotient.mk _) ?_
    simp only [Rig.perm, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_assoc]

theorem smul_mk (v : Perm (Fin 3)) (m : Rig) :
    v • (Quotient.mk _ m : M112) = Quotient.mk _ (m.perm v) := rfl

/-- **Page 554**, corollaire, on the complex points: the canonical bijection
`φ : U_{0,3} ≃ M_{1,1}[2]′`. -/
@[montpellier "140-2, 554"]
def φ : U03 ≃ M112 :=
  (Equiv.ofBijective (Quotient.lift Rig.toU fun m m' h => (Rig.toU_eq_iff m m').2 h)
    ⟨fun a b => by
      induction a using Quotient.inductionOn with | h m => ?_
      induction b using Quotient.inductionOn with | h m' => ?_
      exact fun h => Quotient.sound ((Rig.toU_eq_iff m m').1 h),
    fun x => (Rig.toU_surjective x).imp' (Quotient.mk _) fun _ h => h⟩).symm

theorem φ_symm_mk (m : Rig) : φ.symm (Quotient.mk _ m) = m.toU := rfl

/-- **Page 555**, (40), on the complex points: `φ(u.x) = (σ₁uσ₁⁻¹) φ(x)`, with `σ₁` the
transposition of `0` and `∞`. -/
@[montpellier "140-2, 555"]
theorem φ_smul (u : Perm (Fin 3)) (x : U03) : φ (u • x) = (σ₁ * u * σ₁⁻¹) • φ x := by
  obtain ⟨m, rfl⟩ := Rig.toU_surjective x
  rw [← Rig.toU_perm, ← φ_symm_mk, ← φ_symm_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    smul_mk]

/-- **Page 560**, (53), on the complex points: two tori are isomorphic if and only if the
parameters of their numberings are in the same orbit of `𝔖₃`. -/
@[montpellier "140-2, 560"]
theorem homothetic_iff (m m' : Rig) :
    (∃ t : ℂ, t ≠ 0 ∧ IsScaled t m.L m'.L) ↔ ∃ u : Perm (Fin 3), u • m.toU = m'.toU := by
  rw [← j_eq_iff, ← m.j_eq, ← m'.j_eq, ← p92_J_eq_homothetic]
  exact (mul_right_inj' (by norm_num : (1728 : ℂ) ≠ 0)).symm

/-- **Page 562**, on the complex points: `j` identifies the quotient `U_{0,3}/𝔖₃` with the affine
line. -/
@[montpellier "140-2, 562"]
def quotEquiv : MulAction.orbitRel.Quotient (Perm (Fin 3)) U03 ≃ ℂ :=
  Equiv.ofBijective (Quotient.lift (fun x : U03 => jL x) fun x y h => by
      obtain ⟨u, hu⟩ := h
      exact ((j_eq_iff y x).2 ⟨u, hu⟩).symm)
    ⟨fun a b => by
      induction a using Quotient.inductionOn with | h x => ?_
      induction b using Quotient.inductionOn with | h y => ?_
      exact fun h => Quotient.sound ((j_eq_iff y x).1 (Eq.symm h)),
    fun c => by
      obtain ⟨τ, hτ, h⟩ := p91_J_surjective (c / 1728)
      refine ⟨Quotient.mk _ (Rig.ofPair (tauPair τ hτ.ne')).toU, ?_⟩
      change jL (Rig.toU _) = c
      rw [← Rig.j_eq]
      change 1728 * J (tauPair τ hτ.ne') = c
      rw [h, mul_div_cancel₀ _ (by norm_num)]⟩

theorem quotEquiv_mk (x : U03) : quotEquiv (Quotient.mk _ x) = jL x := rfl

end Grothendieck.Folder140_2Legendre
