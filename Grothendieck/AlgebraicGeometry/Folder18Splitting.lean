/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder18
public import Grothendieck.AlgebraicGeometry.Folder18Taylor
public import Grothendieck.AlgebraicGeometry.Folder62Classical
public import Grothendieck.AlgebraicGeometry.Folder62Rational
public import Grothendieck.AlgebraicGeometry.Folder62Zeta
import Grothendieck.Attr

/-!
# Folder 18, page 12, the note in the margin: the splitting `h` with complex multiplication

Question c) of page 12 is about « le splitting transcendant (via H. de Hodge) de De Rham » of an
elliptic curve over `ℚ̄`, a number `h ∈ ℂ/ℚ̄`, and the margin says « si `C` a de la multiplication
complexe, on a tjrs `h ∈ ℚ̄` ». This is proved here.

The curve is `y² = 4x³ - g₂x - g₃`, that is `ℂ/L` with `x = ℘(z)`. Its de Rham cohomology over `ℚ̄`
has the basis `dx/y = dz`, `x dx/y = ℘(z) dz`, and the first vector spans the holomorphic part.
Since `ζ' = -℘`, the period of `℘ dz` along `l ∈ L` is `-η(l)`. The antiholomorphic part of the
Hodge decomposition is spanned by the class `℘ dz + h dz` whose periods are proportional to those
of `dz̄`: this is `IsHodgeSplitting`, `η(l) = h l + c l̄` on `L`. Another choice of the second
vector of the basis over `ℚ̄` changes `h` by an element of `ℚ̄`.

## Main results

* `existsUnique_isHodgeSplitting`: `h` exists and is unique;
* `isAlgebraic_of_isHodgeSplitting`: with `g₂`, `g₃` algebraic and complex multiplication, `h` is
  algebraic.

## The proof

If `α L ⊆ L`, the function `f(z) = α ζ(αz) - αᾱ ζ(z) - κz`, `κ = h(α² - αᾱ)`, is elliptic and
odd, so `f = ℘' P(℘)/Q(℘)`. The Laurent series at `0` of all the functions here have algebraic
coefficients; a linear map from `ℂ` to `ℚ̄` applied to the coefficients of `Q`, `κQ`, `P` gives
another relation of the same form, with coefficients in `ℚ̄`; and this forces `κ ∈ ℚ̄`.

* A. Grothendieck, folder 18, p. 12; transcription `transcripts/18/batch-01.fr.tex`
-/

@[expose] public section

namespace Grothendieck.Folder18

open Complex Filter Folder62Classical Folder62Rational
open scoped Topology ComplexConjugate

variable {L : PeriodPair}

/-! ### The Hodge splitting -/

/-- `h` is the splitting of the de Rham cohomology of `ℂ/L` given by the Hodge decomposition, in
the basis `dz`, `℘(z) dz`: the class `℘ dz + h dz` is a multiple of the class of `dz̄`, that is
`η(l) = h l + c l̄` for the periods `l`, where `ζ(z + l) = ζ(z) + η(l)`. -/
@[montpellier "18, 12"]
def IsHodgeSplitting (L : PeriodPair) (h : ℂ) : Prop :=
  ∃ c : ℂ, ∀ l ∈ L.lattice, Folder62Zeta.quasiPeriod L l = h * l + c * conj l

theorem ω₁_ne_zero' (L : PeriodPair) : L.ω₁ ≠ 0 :=
  fun h => L.ω₁_div_two_notMem_lattice (by simp [h])

theorem det_ne_zero (L : PeriodPair) : L.ω₁ * conj L.ω₂ - L.ω₂ * conj L.ω₁ ≠ 0 := by
  intro h0
  have hr : conj (L.ω₂ * conj L.ω₁) = L.ω₂ * conj L.ω₁ := by
    rw [map_mul, conj_conj]; linear_combination h0
  obtain ⟨r, hr⟩ := conj_eq_iff_real.1 hr
  have h1 := LinearIndependent.pair_iff.1 L.indep (-r) (normSq L.ω₁) (by
    simp only [real_smul, normSq_eq_conj_mul_self]
    push_cast
    linear_combination L.ω₁ * hr)
  exact ω₁_ne_zero' L (normSq_eq_zero.1 h1.2)

/-- Two additive functions on the lattice which agree on `ω₁`, `ω₂` are equal. -/
theorem quasiPeriod_eq {h c : ℂ}
    (h₁ : Folder62Zeta.quasiPeriod L L.ω₁ = h * L.ω₁ + c * conj L.ω₁)
    (h₂ : Folder62Zeta.quasiPeriod L L.ω₂ = h * L.ω₂ + c * conj L.ω₂) {l : ℂ}
    (hl : l ∈ L.lattice) : Folder62Zeta.quasiPeriod L l = h * l + c * conj l := by
  let q : L.lattice →+ ℂ := AddMonoidHom.mk' (fun l => Folder62Zeta.quasiPeriod L l) fun a b =>
    Folder62Zeta.quasiPeriod_add L a.property b.property
  let s : L.lattice →+ ℂ := AddMonoidHom.mk' (fun l => h * l + c * conj (l : ℂ)) fun a b => by
    simp only [Submodule.coe_add, map_add]; ring
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hl
  have e : (⟨_, hl⟩ : L.lattice) =
      m • (⟨_, L.ω₁_mem_lattice⟩ : L.lattice) + n • (⟨_, L.ω₂_mem_lattice⟩ : L.lattice) :=
    Subtype.ext (by simp)
  have h3 : q ⟨_, hl⟩ = s ⟨_, hl⟩ := by
    rw [e, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    exact congrArg₂ (fun x y => m • x + n • y) h₁ h₂
  exact h3

/-- The splitting exists and is unique. -/
theorem existsUnique_isHodgeSplitting (L : PeriodPair) : ∃! h, IsHodgeSplitting L h := by
  have hd := det_ne_zero L
  set η₁ := Folder62Zeta.quasiPeriod L L.ω₁
  set η₂ := Folder62Zeta.quasiPeriod L L.ω₂
  refine ⟨(η₁ * conj L.ω₂ - η₂ * conj L.ω₁) / (L.ω₁ * conj L.ω₂ - L.ω₂ * conj L.ω₁),
    ⟨(L.ω₁ * η₂ - L.ω₂ * η₁) / (L.ω₁ * conj L.ω₂ - L.ω₂ * conj L.ω₁), fun l hl =>
      quasiPeriod_eq ?_ ?_ hl⟩, ?_⟩
  · change η₁ = _
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
    ring
  · change η₂ = _
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
    ring
  · rintro h ⟨c, hc⟩
    have h1 : η₁ = _ := hc _ L.ω₁_mem_lattice
    have h2 : η₂ = _ := hc _ L.ω₂_mem_lattice
    rw [eq_div_iff hd, h1, h2]
    ring

/-! ### A linear function is not elliptic -/

/-- If `z t(z)` is near `0` equal to an elliptic function, `t` being elliptic, then `t = 0`. -/
theorem eqOff_zero_of_id_mul {t g : ℂ → ℂ} (ht : IsEllipticFn L t) (hg : IsEllipticFn L g)
    (h : ∀ᶠ z in 𝓝[≠] 0, z * t z = g z) : EqOff t 0 := by
  let G : ℂ → ℂ := fun z => z * t z - g z
  have hG : Meromorphic G := fun z => ((MeromorphicAt.id z).mul (ht.1 z)).sub (hg.1 z)
  have h0 : EqOff G 0 := by
    by_contra hne
    refine order_ne_top hG hne 0 (meromorphicOrderAt_eq_top_iff.2 ?_)
    filter_upwards [h] with z hz using sub_eq_zero.2 hz
  intro z
  have ht' : Tendsto (fun u : ℂ => u + L.ω₁) (𝓝[≠] z) (𝓝[≠] (z + L.ω₁)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_add_const L.ω₁).tendsto z).mono_left
      nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with u hu h using hu (add_right_cancel h)⟩
  filter_upwards [h0 z, ht'.eventually (h0 (z + L.ω₁))] with w h1 h2
  have h3 : w * t w - g w = 0 := h1
  have h4 : (w + L.ω₁) * t (w + L.ω₁) - g (w + L.ω₁) = 0 := h2
  rw [ht.2.1 w, hg.2.1 w] at h4
  have h5 : L.ω₁ * t w = 0 := by linear_combination h4 - h3
  exact (mul_eq_zero.1 h5).resolve_left (ω₁_ne_zero' L)

/-! ### The main lemma -/

/-- `z^{2D} ℘(z)ʲ`, written without a pole. -/
noncomputable def wpPow (L : PeriodPair) (D j : ℕ) (z : ℂ) : ℂ :=
  (1 + z ^ 2 * L.weierstrassPExcept 0 z) ^ j * (z ^ 2) ^ (D - j)

theorem wpPow_eq {D j : ℕ} (hj : j ≤ D) {z : ℂ} (hz : z ≠ 0) :
    wpPow L D j z = z ^ (2 * D) * L.weierstrassP z ^ j := by
  have h : 1 + z ^ 2 * L.weierstrassPExcept 0 z = z ^ 2 * L.weierstrassP z := by
    rw [← weierstrassP_sub_inv_sq L z]; field_simp; ring
  rw [wpPow, h, mul_pow, pow_mul, ← Nat.add_sub_cancel' hj]
  simp only [Nat.add_sub_cancel_left]
  rw [pow_add]
  ring

theorem algTaylor_wpPow (h₂ : L.g₂ ∈ QBar) (h₃ : L.g₃ ∈ QBar) (D j : ℕ) :
    AlgTaylor (wpPow L D j) :=
  (((AlgTaylor.const (one_mem QBar)).add ((AlgTaylor.id.pow 2).mul
    (algTaylor_weierstrassPExcept h₂ h₃))).pow j).mul ((AlgTaylor.id.pow 2).pow (D - j))

/-- The three families of functions of the relation. -/
noncomputable def fam (L : PeriodPair) (a N : ℂ) (D : ℕ) :
    Fin (D + 1) ⊕ Fin (D + 1) ⊕ Fin (D + 1) → ℂ → ℂ :=
  Sum.elim (fun j z => ((1 + -N) + (a * (z * Folder62Zeta.zetaExcept L (a * z)) +
      -N * (z * Folder62Zeta.zetaExcept L z))) * (z ^ 2 * wpPow L D j z))
    (Sum.elim (fun j z => -1 * (z ^ 4 * wpPow L D j z))
      fun j z => (2 + -1 * (z ^ 3 * deriv (L.weierstrassPExcept 0) z)) * wpPow L D j z)

theorem algTaylor_fam (h₂ : L.g₂ ∈ QBar) (h₃ : L.g₃ ∈ QBar) {a N : ℂ} (ha : a ∈ QBar)
    (hN : N ∈ QBar) (D : ℕ) (i) : AlgTaylor (fam L a N D i) := by
  have hw := algTaylor_wpPow h₂ h₃ D
  have hz := algTaylor_zetaExcept h₂ h₃
  have hp := algTaylor_weierstrassPExcept h₂ h₃
  have c1 := AlgTaylor.const (neg_mem (one_mem QBar))
  have cN := AlgTaylor.const (neg_mem hN)
  rcases i with j | j | j
  · exact ((AlgTaylor.const (add_mem (one_mem QBar) (neg_mem hN))).add
      (((AlgTaylor.const ha).mul (AlgTaylor.id.mul (hz.comp_mul ha))).add
        (cN.mul (AlgTaylor.id.mul hz)))).mul ((AlgTaylor.id.pow 2).mul (hw j))
  · exact c1.mul ((AlgTaylor.id.pow 4).mul (hw j))
  · exact ((AlgTaylor.const (by exact_mod_cast natCast_mem_QBar 2)).add
      (c1.mul ((AlgTaylor.id.pow 3).mul hp.deriv))).mul (hw j)

theorem derivWeierstrassP_eq_near :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.derivWeierstrassP z = deriv (L.weierstrassPExcept 0) z - 2 / z ^ 3 := by
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz
  rw [L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hz]
  have := L.derivWeierstrassPExcept_def ⟨0, zero_mem _⟩ z
  simp only [sub_zero] at this
  rw [this]
  ring

/-- Near `0`, a relation between the functions of `fam` is a relation between `℘`, `℘'` and `ζ`. -/
theorem sum_fam {a N : ℂ} (ha : a ≠ 0) (D : ℕ) (x y w : ℕ → ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    ∑ i, (Sum.elim (fun j : Fin (D + 1) => x j) (Sum.elim (fun j : Fin (D + 1) => y j)
      fun j : Fin (D + 1) => w j)) i * fam L a N D i z =
    z ^ (2 * D + 3) * ((a * Folder62Zeta.weierstrassZeta L (a * z) -
        N * Folder62Zeta.weierstrassZeta L z) *
          ∑ j : Fin (D + 1), x j * L.weierstrassP z ^ (j : ℕ) -
      z * ∑ j : Fin (D + 1), y j * L.weierstrassP z ^ (j : ℕ) -
      L.derivWeierstrassP z * ∑ j : Fin (D + 1), w j * L.weierstrassP z ^ (j : ℕ)) := by
  filter_upwards [self_mem_nhdsWithin, derivWeierstrassP_eq_near (L := L)] with z hz hd
  have hz : z ≠ 0 := hz
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, fam]
  have e : ∀ j : Fin (D + 1), wpPow L D j z = z ^ (2 * D) * L.weierstrassP z ^ (j : ℕ) :=
    fun j => wpPow_eq (Nat.lt_succ_iff.1 j.isLt) hz
  simp only [e]
  rw [hd, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Folder62Zeta.weierstrassZeta]
  field_simp
  ring

/-- **The main lemma.** If `a ζ(az) - N ζ(z) - κ z` is, near `0`, an odd elliptic function, with
`g₂`, `g₃`, `a`, `N` algebraic, then `κ` is algebraic. -/
theorem mem_QBar_of_elliptic (h₂ : L.g₂ ∈ QBar) (h₃ : L.g₃ ∈ QBar) {a N κ : ℂ} (ha0 : a ≠ 0)
    (ha : a ∈ QBar) (hN : N ∈ QBar) {f : ℂ → ℂ} (hf : IsEllipticFn L f) (hodd : Function.Odd f)
    (h : ∀ᶠ z in 𝓝[≠] 0, f z = a * Folder62Zeta.weierstrassZeta L (a * z) -
      N * Folder62Zeta.weierstrassZeta L z - κ * z) : κ ∈ QBar := by
  obtain ⟨R, hR, -⟩ := p78_odd hf hodd
  set P := R.num
  set Q := R.denom
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap QBar ℂ)
    (LinearMap.ker_eq_bot.2 (algebraMap QBar ℂ).injective)
  have hφ1 : φ 1 = 1 := by
    have := LinearMap.congr_fun hφ 1
    simpa using this
  let D := max P.natDegree Q.natDegree
  have hev : ∀ (S : Polynomial ℂ), S.natDegree ≤ D → ∀ x : ℂ,
      S.eval x = ∑ j : Fin (D + 1), S.coeff j * x ^ (j : ℕ) := fun S hS x => by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.2 hS), Finset.sum_range]
  let c := Sum.elim (fun j : Fin (D + 1) => Q.coeff j)
    (Sum.elim (fun j : Fin (D + 1) => κ * Q.coeff j) fun j : Fin (D + 1) => P.coeff j)
  have hrel : ∀ᶠ z in 𝓝 0, ∑ i, c i * fam L a N D i z = 0 := by
    have hA : AnalyticAt ℂ (fun z => ∑ i, c i * fam L a N D i z) 0 :=
      Finset.analyticAt_fun_sum _ fun i _ =>
        analyticAt_const.mul (algTaylor_fam h₂ h₃ ha hN D i).1
    refine hA.frequently_zero_iff_eventually_zero.1 (Eventually.frequently ?_)
    filter_upwards [sum_fam (L := L) (N := N) ha0 D (fun j => Q.coeff j) (fun j => κ * Q.coeff j)
      fun j => P.coeff j, h, hR 0,
      eventually_ne_zero (isElliptic_poly L Q).1 (poly_ne_zero R.denom_ne_zero) 0]
      with z h1 h2 h3 h4
    rw [h1]
    simp only [mul_assoc κ, ← Finset.mul_sum]
    rw [← hev Q (le_max_right _ _), ← hev P (le_max_left _ _)]
    rw [ratFn_eq] at h3
    have h5 : f z * Q.eval (L.weierstrassP z) =
        L.derivWeierstrassP z * P.eval (L.weierstrassP z) := by
      rw [h3, mul_assoc, div_mul_cancel₀ _ h4]
    rw [mul_eq_zero]
    right
    linear_combination h5 - Q.eval (L.weierstrassP z) * h2
  have hdes := AlgTaylor.descent (algTaylor_fam h₂ h₃ ha hN D) hrel φ
  let x : ℕ → ℂ := fun j => φ (Q.coeff j)
  let y : ℕ → ℂ := fun j => φ (κ * Q.coeff j)
  let w : ℕ → ℂ := fun j => φ (P.coeff j)
  let poly : (ℕ → ℂ) → Polynomial ℂ := fun u =>
    ∑ j ∈ Finset.range (D + 1), Polynomial.C (u j) * Polynomial.X ^ j
  have hpoly : ∀ u v, (poly u).eval v = ∑ j : Fin (D + 1), u j * v ^ (j : ℕ) := fun u v => by
    simp only [poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_range]
  let T := Polynomial.C κ * poly x - poly y
  have hT : T = 0 := by
    refine poly_eq_zero (L := L) (eqOff_zero_of_id_mul (L := L)
      (g := fun z => L.derivWeierstrassP z * (poly w).eval (L.weierstrassP z) -
        f z * (poly x).eval (L.weierstrassP z)) (isElliptic_poly L T)
      (isElliptic_sub (p60_closed L (isElliptic_wp' L) (isElliptic_poly L (poly w))).2.1
        (p60_closed L hf (isElliptic_poly L (poly x))).2.1) ?_)
    filter_upwards [sum_fam (L := L) (N := N) ha0 D x y w, h, nhdsWithin_le_nhds hdes,
      self_mem_nhdsWithin] with z h1 h2 h3 h4
    have h5 : ∑ i, (Sum.elim (fun j : Fin (D + 1) => x j) (Sum.elim (fun j : Fin (D + 1) => y j)
        fun j : Fin (D + 1) => w j)) i * fam L a N D i z = 0 := by
      rw [← h3]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases i with j | j | j <;> rfl
    rw [h1, ← hpoly, ← hpoly, ← hpoly] at h5
    have h6 := (mul_eq_zero.1 h5).resolve_left (pow_ne_zero _ h4)
    simp only [T, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination h6 + (poly x).eval (L.weierstrassP z) * h2
  have hco : ∀ u, (poly u).coeff Q.natDegree = u Q.natDegree := fun u => by
    simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_iff.2 (le_max_right _ _)))]
  have h1 := congrArg (fun S : Polynomial ℂ => S.coeff Q.natDegree) hT
  simp only [T, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hco, Polynomial.coeff_zero] at h1
  have hm : Q.coeff Q.natDegree = 1 := R.monic_denom
  simp only [x, y, hm, hφ1, mul_one] at h1
  have h2 : κ = φ κ := by simpa [sub_eq_zero] using h1
  rw [h2]
  exact (φ κ).property

/-! ### Complex multiplication -/

theorem isAlgebraic_of_quadratic {a : ℂ} {b c : ℤ} (h : a ^ 2 + b * a + c = 0) : a ∈ QBar := by
  refine mem_algebraicClosure_iff.2
    ⟨.X ^ 2 + .C (b : ℚ) * .X + .C (c : ℚ), fun h0 => ?_, by simpa using h⟩
  have := congrArg (fun q : Polynomial ℚ => q.coeff 2) h0
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
  norm_num at this

theorem conj_mem_QBar {a : ℂ} (h : a ∈ QBar) : conj a ∈ QBar := by
  obtain ⟨p, hp, h0⟩ := mem_algebraicClosure_iff.1 h
  refine mem_algebraicClosure_iff.2 ⟨p, hp, ?_⟩
  have := Polynomial.aeval_algHom_apply
    ((conjAe.restrictScalars ℚ : ℂ ≃ₐ[ℚ] ℂ) : ℂ →ₐ[ℚ] ℂ) a p
  rw [h0, map_zero] at this
  exact this

theorem meromorphic_weierstrassZeta (L : PeriodPair) :
    Meromorphic (Folder62Zeta.weierstrassZeta L) := by
  intro z
  by_cases hz : z ∈ L.lattice
  · have h0 : MeromorphicAt (Folder62Zeta.weierstrassZeta L) 0 := by
      have h1 : AnalyticAt ℂ (Folder62Zeta.zetaExcept L) 0 :=
        (Folder62Zeta.differentiableOn_zetaExcept L).analyticAt
          (L.compl_lattice_sdiff_singleton_mem_nhds 0)
      exact ((MeromorphicAt.const 1 0).div (MeromorphicAt.id 0)).add h1.meromorphicAt
    have h1 : MeromorphicAt (fun w => Folder62Zeta.weierstrassZeta L (w - z)) z :=
      MeromorphicAt.comp_analyticAt (f := Folder62Zeta.weierstrassZeta L) (g := fun w => w - z)
        (by simpa using h0) (by fun_prop)
    refine (h1.add (MeromorphicAt.const (Folder62Zeta.quasiPeriod L z) z)).congr ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds z),
      self_mem_nhdsWithin] with w hw hw'
    have h2 : w - z ∉ L.lattice := fun h => hw ⟨by simpa using add_mem h hz, hw'⟩
    have := Folder62Zeta.weierstrassZeta_add L hz h2
    rw [sub_add_cancel] at this
    exact this.symm
  · exact ((Folder62Zeta.differentiableOn_weierstrassZeta L).analyticAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).meromorphicAt

/-- **Page 12, the note in the margin** (« si `C` a de la multiplication complexe, on a tjrs
`h ∈ ℚ̄` »): for a lattice with algebraic invariants and complex multiplication, the splitting `h`
given by the Hodge decomposition is algebraic. -/
@[montpellier "18, 12"]
theorem isAlgebraic_of_isHodgeSplitting (h₂ : IsAlgebraic ℚ L.g₂) (h₃ : IsAlgebraic ℚ L.g₃)
    (hL : HasCM L) {h : ℂ} (hh : IsHodgeSplitting L h) : IsAlgebraic ℚ h := by
  classical
  obtain ⟨a, haZ, haL⟩ := hL
  obtain ⟨c, hc⟩ := hh
  have hω := ω₁_ne_zero' L
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.1 (haL _ L.ω₁_mem_lattice)
  obtain ⟨r, s, hrs⟩ := PeriodPair.mem_lattice.1 (haL _ L.ω₂_mem_lattice)
  have ha0 : a ≠ 0 := by rintro rfl; exact haZ ⟨0, by simp⟩
  have hreal : conj a ≠ a := by
    intro hr
    obtain ⟨t, rfl⟩ := conj_eq_iff_real.1 hr
    have h1 := LinearIndependent.pair_iff.1 L.indep (p - t) q (by
      simp only [real_smul]; push_cast; linear_combination hpq)
    exact haZ ⟨p, by exact_mod_cast sub_eq_zero.1 h1.1⟩
  have ha : a ∈ QBar := by
    refine isAlgebraic_of_quadratic (b := -(p + s)) (c := p * s - q * r)
      (mul_right_cancel₀ hω ?_)
    push_cast
    linear_combination (s - a) * hpq - q * hrs
  set N := a * conj a with hNdef
  have hN : N ∈ QBar := mul_mem ha (conj_mem_QBar ha)
  have hne : a ^ 2 - N ≠ 0 := by
    rw [hNdef, show a ^ 2 - a * conj a = a * (a - conj a) by ring]
    exact mul_ne_zero ha0 (sub_ne_zero.2 hreal.symm)
  set κ := h * (a ^ 2 - N) with hκ
  let g : ℂ → ℂ := fun z => a * Folder62Zeta.weierstrassZeta L (a * z) -
    N * Folder62Zeta.weierstrassZeta L z - κ * z
  let f : ℂ → ℂ := fun z => if a * z ∈ L.lattice then 0 else g z
  have hfg : EqOff f g := by
    intro z
    have ht : Tendsto (fun w => a * w) (𝓝[≠] z) (𝓝 (a * z)) :=
      ((continuous_const_mul a).tendsto z).mono_left nhdsWithin_le_nhds
    filter_upwards [ht (L.compl_lattice_sdiff_singleton_mem_nhds (a * z)), self_mem_nhdsWithin]
      with w hw hw'
    exact ite_eq_right fun h => hw ⟨h, fun e => hw' (mul_left_cancel₀ ha0 e)⟩
  have hgm : Meromorphic g := fun z => by
    have h1 : MeromorphicAt (fun w => Folder62Zeta.weierstrassZeta L (a * w)) z :=
      MeromorphicAt.comp_analyticAt (f := Folder62Zeta.weierstrassZeta L) (g := fun w => a * w)
        (meromorphic_weierstrassZeta L _) (by fun_prop)
    exact (((MeromorphicAt.const a z).mul h1).sub
      ((MeromorphicAt.const N z).mul (meromorphic_weierstrassZeta L z))).sub
      ((MeromorphicAt.const κ z).mul (MeromorphicAt.id z))
  have hper : ∀ l ∈ L.lattice, f.Periodic l := by
    intro l hl z
    have hal := haL l hl
    have hiff : a * (z + l) ∈ L.lattice ↔ a * z ∈ L.lattice := by
      rw [mul_add]
      exact ⟨fun h => by simpa using sub_mem h hal, fun h => add_mem h hal⟩
    by_cases hz : a * z ∈ L.lattice
    · simp only [f, hiff, hz, ite_true]
    · simp only [f, hiff, hz, ite_false, g]
      have hz' : z ∉ L.lattice := fun h => hz (haL z h)
      rw [mul_add, Folder62Zeta.weierstrassZeta_add L hal hz,
        Folder62Zeta.weierstrassZeta_add L hl hz', hc _ hal, hc _ hl, map_mul, hκ, hNdef]
      ring
  have hf : IsEllipticFn L f :=
    ⟨fun z => (hgm z).congr (hfg z).symm, hper _ L.ω₁_mem_lattice, hper _ L.ω₂_mem_lattice⟩
  have hodd : Function.Odd f := by
    intro z
    have hiff : a * -z ∈ L.lattice ↔ a * z ∈ L.lattice := by rw [mul_neg, neg_mem_iff]
    by_cases hz : a * z ∈ L.lattice
    · simp only [f, hiff, hz, ite_true, neg_zero]
    · simp only [f, hiff, hz, ite_false, g]
      rw [mul_neg, Folder62Zeta.weierstrassZeta_neg, Folder62Zeta.weierstrassZeta_neg]
      ring
  have key : κ ∈ QBar := mem_QBar_of_elliptic (mem_algebraicClosure_iff.2 h₂)
    (mem_algebraicClosure_iff.2 h₃) ha0 ha hN hf hodd (hfg 0)
  have h1 : h = κ / (a ^ 2 - N) := by rw [hκ]; field_simp
  rw [h1]
  exact mem_algebraicClosure_iff.1 (div_mem key (sub_mem (pow_mem ha 2) hN))

end Grothendieck.Folder18
