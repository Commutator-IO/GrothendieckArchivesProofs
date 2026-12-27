/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder62Classical
public import Grothendieck.AlgebraicGeometry.Folder62Elliptic
public import Grothendieck.AlgebraicGeometry.Folder62Jacobi
public import Grothendieck.AlgebraicGeometry.Folder62JacobiComplements
import Grothendieck.Attr

/-!
# Folder 62, pages 60, 74, 75, 77 and 78: elliptic functions as rational functions of `℘`, `℘'`

An elliptic function for a lattice is `Folder62Classical.IsEllipticFn`: meromorphic on `ℂ` with the
two periods. Its values at isolated points are arbitrary, so equalities are off isolated points
(`EqOff`). The page's `𝔓` is `L.lattice`. A function has no pole at `z` when its order at `z` is
`≥ 0`. A rational function of `℘` is `ratFn L R`, with `R : RatFunc ℂ`.

## Main results

* `p75_even_polynomial`: c) p. 75, the even elliptic functions with poles in the periods are the
  polynomials in `℘`; the pole at `0` has order `2 deg P`.
* `p75_even_rational`: d) pp. 75, 77, the even elliptic functions are the rational functions of `℘`.
* `p77_decomposition`: f) p. 77, `f = R₁(℘) + ℘'R₂(℘)` in one and only one way.
* `p77_poles_iff`, `p77_double_pole`: g) p. 77.
* `p78_odd`: p. 78, the odd elliptic functions are the `℘'R(℘)`.
* `EllipticField L`: the field `E` of elliptic functions; `p77_invariants`, `p77_degree_two`: e)
  p. 77, `ℂ(℘)` is the field of the even functions, and `E` has degree `2` over it.
* `p60_theorem_V`: two elliptic functions with the same periods are algebraically dependent;
  `p74_finite`: `E` is of finite degree over `ℂ(f)`, `f` not constant.

Page 76, cancelled by the author, is not used.

## References

* A. Grothendieck, folder 62, pp. 60, 74, 75, 77, 78; transcriptions
  `transcripts/62/batch-03.fr.tex`, `transcripts/62/batch-04.fr.tex`; modernised reading
  `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62Rational

open Complex PeriodPair Filter Polynomial Folder62Classical Folder62Elliptic Folder62Jacobi
open scoped Real Topology

variable {L : PeriodPair}

/-! ### Equality off isolated points -/

/-- Equality of functions off isolated points: near each point, off this point. For meromorphic
functions this is equality as meromorphic functions. -/
def EqOff (f g : ℂ → ℂ) : Prop := ∀ z, f =ᶠ[𝓝[≠] z] g

theorem EqOff.symm {f g : ℂ → ℂ} (h : EqOff f g) : EqOff g f := fun z => (h z).symm

theorem EqOff.trans {f g h : ℂ → ℂ} (h₁ : EqOff f g) (h₂ : EqOff g h) : EqOff f h :=
  fun z => (h₁ z).trans (h₂ z)

theorem EqOff.neg {f g : ℂ → ℂ} (h : EqOff f g) : EqOff (fun z => f (-z)) fun z => g (-z) := by
  intro z
  have : Tendsto (fun u : ℂ => -u) (𝓝[≠] z) (𝓝[≠] (-z)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto z).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with u hu h using hu (neg_injective h)⟩
  exact this.eventually (h (-z))

/-- A function equal off isolated points to `0` at one point is so everywhere. -/
theorem order_ne_top {f : ℂ → ℂ} (hf : Meromorphic f) (h0 : ¬ EqOff f 0) (z : ℂ) :
    meromorphicOrderAt f z ≠ ⊤ := by
  obtain ⟨w, hw⟩ := not_forall.1 h0
  exact (MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem (f := f) (U := Set.univ)
    (fun z _ => hf z) isConnected_univ).1
      ⟨w, Set.mem_univ w, fun h => hw (meromorphicOrderAt_eq_top_iff.1 h)⟩ z (Set.mem_univ z)

theorem eventually_ne_zero {f : ℂ → ℂ} (hf : Meromorphic f) (h0 : ¬ EqOff f 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf z)).1 (order_ne_top hf h0 z)

theorem eqOff_zero_of_mul {f g : ℂ → ℂ} (hf : Meromorphic f) (h0 : ¬ EqOff f 0)
    (h : EqOff (fun z => f z * g z) 0) : EqOff g 0 := by
  intro z
  filter_upwards [h z, eventually_ne_zero hf h0 z] with w h1 h2
  exact (mul_eq_zero.1 h1).resolve_left h2

/-- An elliptic function with no pole is constant (off isolated points). -/
theorem const_of_order_nonneg {f : ℂ → ℂ} (hf : IsEllipticFn L f)
    (h : ∀ z, 0 ≤ meromorphicOrderAt f z) : ∃ C, EqOff f fun _ => C := by
  obtain ⟨C, hC⟩ := p60_same_principal_parts (g := fun _ => 0) hf
    ⟨fun z => MeromorphicAt.const 0 z, fun _ => rfl, fun _ => rfl⟩ fun z => by
      obtain ⟨g, hg, h⟩ := (hf.1 z).meromorphicOrderAt_nonneg_iff.1 (h z)
      exact ⟨g, hg, h.mono fun w hw => by simpa using hw⟩
  exact ⟨C, fun z => (hC z).mono fun w hw => by simpa using hw⟩

/-! ### Polynomials in `℘` -/

/-- The elliptic functions for `L`, as an algebra of functions. -/
def ellipticAlgebra (L : PeriodPair) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | IsEllipticFn L f}
  mul_mem' hf hg := (p60_closed L hf hg).2.1
  add_mem' hf hg := (p60_closed L hf hg).1
  algebraMap_mem' c := ⟨fun z => MeromorphicAt.const c z, fun _ => rfl, fun _ => rfl⟩

theorem isElliptic_wp (L : PeriodPair) : IsEllipticFn L ℘[L] :=
  ⟨L.meromorphic_weierstrassP, fun z => L.weierstrassP_add_coe z ⟨_, L.ω₁_mem_lattice⟩,
    fun z => L.weierstrassP_add_coe z ⟨_, L.ω₂_mem_lattice⟩⟩

theorem isElliptic_wp' (L : PeriodPair) : IsEllipticFn L ℘'[L] :=
  ⟨L.meromorphic_derivWeierstrassP,
    fun z => L.derivWeierstrassP_add_coe z ⟨_, L.ω₁_mem_lattice⟩,
    fun z => L.derivWeierstrassP_add_coe z ⟨_, L.ω₂_mem_lattice⟩⟩

theorem isElliptic_const (L : PeriodPair) (c : ℂ) : IsEllipticFn L fun _ => c :=
  ⟨fun z => MeromorphicAt.const c z, fun _ => rfl, fun _ => rfl⟩

theorem isElliptic_neg {f : ℂ → ℂ} (hf : IsEllipticFn L f) : IsEllipticFn L fun z => f (-z) :=
  ⟨fun z => (hf.1 (-z)).comp_analyticAt (g := fun w => -w) (by fun_prop),
    fun z => by
      change f (-(z + L.ω₁)) = f (-z)
      rw [neg_add, ← sub_eq_add_neg]; exact hf.2.1.sub_eq _,
    fun z => by
      change f (-(z + L.ω₂)) = f (-z)
      rw [neg_add, ← sub_eq_add_neg]; exact hf.2.2.sub_eq _⟩

theorem isElliptic_poly (L : PeriodPair) (P : ℂ[X]) :
    IsEllipticFn L fun z => P.eval (℘[L] z) := by
  have h : (aeval ℘[L] P : ℂ → ℂ) ∈ ellipticAlgebra L :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (isElliptic_wp L : ℘[L] ∈ ellipticAlgebra L))
      (aeval_mem_adjoin_singleton ℂ ℘[L])
  have e : (aeval ℘[L] P : ℂ → ℂ) = fun z => P.eval (℘[L] z) := funext fun z => by
    rw [aeval_fn_apply, coe_aeval_eq_eval]
  rwa [e] at h

/-- `P(℘)` has at the periods a pole of order `2 deg P`. -/
theorem order_poly {P : ℂ[X]} (hP : P ≠ 0) {l : ℂ} (hl : l ∈ L.lattice) :
    meromorphicOrderAt (fun z => P.eval (℘[L] z)) l =
      ((-(2 * P.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  induction hn : P.natDegree generalizing P with
  | zero =>
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hn
    have hc : c ≠ 0 := fun h => hP (by rw [h, C_0])
    classical
    simp only [eval_C]
    rw [meromorphicOrderAt_const, ite_eq_right hc]
    simp
  | succ n ih =>
    have hd : P.divX.natDegree = n := by rw [natDegree_divX_eq_natDegree_tsub_one, hn]; rfl
    have hd0 : P.divX ≠ 0 := by
      intro h
      have := divX_mul_X_add P
      rw [h, zero_mul, zero_add] at this
      rw [← this, natDegree_C] at hn
      omega
    have h1 := ih hd0 hd
    have h2 : meromorphicOrderAt (fun z => ℘[L] z * P.divX.eval (℘[L] z)) l =
        ((-(2 * (n + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
      refine (meromorphicOrderAt_mul (L.meromorphic_weierstrassP l)
        ((isElliptic_poly L P.divX).1 l)).trans ?_
      rw [h1, L.order_weierstrassP l hl, show (-2 : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) from rfl,
        ← WithTop.coe_add]
      congr 1
      push_cast
      ring
    have e : (fun z => P.eval (℘[L] z)) =
        (fun z => ℘[L] z * P.divX.eval (℘[L] z)) + fun _ => P.coeff 0 := by
      funext z
      conv_lhs => rw [← divX_mul_X_add P]
      simp only [eval_add, eval_mul, eval_X, eval_C, Pi.add_apply]
      ring
    rw [e, meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ l) ?_, h2]
    rw [h2]
    refine lt_of_lt_of_le ?_ (analyticAt_const (v := P.coeff 0)).meromorphicOrderAt_nonneg
    exact_mod_cast (by omega : (-(2 * (n + 1 : ℕ) : ℤ) : ℤ) < 0)

/-- `℘` is transcendental over `ℂ`. -/
theorem poly_eq_zero {P : ℂ[X]} (h : EqOff (fun z => P.eval (℘[L] z)) 0) : P = 0 := by
  by_contra hP
  have h1 := order_poly (L := L) hP (zero_mem L.lattice)
  rw [meromorphicOrderAt_eq_top_iff.2 (h 0)] at h1
  exact WithTop.top_ne_coe h1

theorem poly_ne_zero {P : ℂ[X]} (hP : P ≠ 0) : ¬ EqOff (fun z => P.eval (℘[L] z)) 0 :=
  fun h => hP (poly_eq_zero h)

theorem analyticAt_poly (P : ℂ[X]) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ (fun z => P.eval (℘[L] z)) z :=
  AnalyticAt.aeval_polynomial (L.analyticOnNhd_weierstrassP z hz) P

theorem poly_order_nonneg (P : ℂ[X]) {z : ℂ} (hz : z ∉ L.lattice) :
    0 ≤ meromorphicOrderAt (fun z => P.eval (℘[L] z)) z :=
  (analyticAt_poly P hz).meromorphicOrderAt_nonneg

theorem poly_even (P : ℂ[X]) : Function.Even fun z => P.eval (℘[L] z) := fun z => by
  simp only [L.weierstrassP_neg]

/-- If `f = zⁿr` off `0` with `r` analytic, the order of `f` at `0` is at least `n`. -/
theorem le_order {f r : ℂ → ℂ} {n : ℤ} (hr : AnalyticAt ℂ r 0)
    (h : f =ᶠ[𝓝[≠] 0] fun z => z ^ n * r z) : (n : WithTop ℤ) ≤ meromorphicOrderAt f 0 := by
  have h1 : meromorphicOrderAt (fun z : ℂ => z ^ n) 0 = (n : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff (by fun_prop)).2
      ⟨fun _ => 1, analyticAt_const, one_ne_zero, .of_forall fun z => by simp⟩
  have h2 := meromorphicOrderAt_mul (f := fun z : ℂ => z ^ n) (by fun_prop) hr.meromorphicAt
  rw [meromorphicOrderAt_congr h]
  refine le_of_le_of_eq ?_ h2.symm
  rw [h1]
  exact le_add_of_nonneg_right hr.meromorphicOrderAt_nonneg

theorem even_poly_aux (m : ℕ) : ∀ f : ℂ → ℂ, IsEllipticFn L f → Function.Even f →
    (∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt f z) →
    ((-(m : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f 0 →
    ∃ P : ℂ[X], EqOff f fun z => P.eval (℘[L] z) := by
  induction m with
  | zero =>
    intro f hf _ h1 h0
    obtain ⟨C, hC⟩ := const_of_order_nonneg hf fun z => by
      by_cases hz : z ∈ L.lattice
      · rw [order_homologous hf (w := 0) (by simpa using hz)]
        simpa using h0
      · exact h1 z hz
    exact ⟨Polynomial.C C, by simpa using hC⟩
  | succ m ih =>
    intro f hf he h1 h0
    by_cases hm : ((-(m : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f 0
    · exact ih f hf he h1 hm
    -- the order of `f` at `0` is `−(m + 1)`
    have ho : meromorphicOrderAt f 0 = ((-((m : ℤ) + 1) : ℤ) : WithTop ℤ) := by
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 hm))
      rw [← hn] at hm h0 ⊢
      have a1 : ¬ -(m : ℤ) ≤ n := fun h => hm (by exact_mod_cast h)
      have a2 : -((m + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast h0
      congr 1
      push_cast at a2
      omega
    obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff (hf.1 0)).1 ho
    -- it is even
    have hev : Even (m + 1) := by
      have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (-z) = (-z - 0) ^ (-((m : ℤ) + 1)) • g (-z) := by
        have : Tendsto (fun u : ℂ => -u) (𝓝[≠] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have := (continuous_neg (G := ℂ)).tendsto 0
            rw [neg_zero] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u hu h using hu (neg_eq_zero.1 h)
        exact this.eventually hfg
      by_contra ho
      have ho' : Odd (-((m : ℤ) + 1)) := by
        have h : Odd ((m : ℤ) + 1) := by exact_mod_cast Nat.not_even_iff_odd.1 ho
        exact h.neg
      have h3 : (fun z => -g (-z)) =ᶠ[𝓝[≠] 0] g := by
        filter_upwards [hfg, h2, self_mem_nhdsWithin] with z a1 a2 hz
        have hz' : z ≠ 0 := hz
        rw [he z, a1, sub_zero, sub_zero, ho'.neg_zpow, smul_eq_mul, smul_eq_mul] at a2
        have := mul_left_cancel₀ (zpow_ne_zero _ hz')
          (a2.trans (neg_mul_comm (z ^ (-((m : ℤ) + 1))) (g (-z))))
        exact this.symm
      have hgn : ContinuousAt (fun z => -g (-z)) 0 := by
        have : ContinuousAt g (-0) := by rw [neg_zero]; exact hg.continuousAt
        exact (this.comp continuousAt_neg).neg
      have h4 := eq_of_eventuallyEq_nhdsNE hgn hg.continuousAt h3
      rw [neg_zero] at h4
      exact hg0 (CharZero.neg_eq_self_iff.1 h4)
    obtain ⟨k, hk⟩ := hev
    -- subtract the right multiple of `℘ᵏ`
    have hX := order_poly (L := L) (P := X ^ k) (pow_ne_zero _ X_ne_zero) (zero_mem L.lattice)
    rw [natDegree_X_pow, show -(2 * (k : ℤ)) = -((m : ℤ) + 1) by omega] at hX
    obtain ⟨h, hh, hh0, hfh⟩ :=
      (meromorphicOrderAt_eq_int_iff ((isElliptic_poly L (X ^ k)).1 0)).1 hX
    set c := g 0 / h 0 with hc
    have hq : AnalyticAt ℂ (fun z => g z - c * h z) 0 := hg.sub (analyticAt_const.mul hh)
    have hell : IsEllipticFn L fun z => f z - (C c * X ^ k : ℂ[X]).eval (℘[L] z) := by
      have h1 := (p60_closed L hf (isElliptic_poly L (-(C c * X ^ k)))).1
      have e : (f + fun z => (-(C c * X ^ k) : ℂ[X]).eval (℘[L] z)) =
          fun z => f z - (C c * X ^ k : ℂ[X]).eval (℘[L] z) := funext fun z => by
        simp only [Pi.add_apply, eval_neg, sub_eq_add_neg]
      rwa [e] at h1
    obtain ⟨P, hP⟩ := ih _ hell (fun z => by simp only [he z, L.weierstrassP_neg])
      (fun z hz => by
        have h2 := poly_order_nonneg (L := L) (-(C c * X ^ k)) hz
        have h3 := (le_min (h1 z hz) h2).trans
          (meromorphicOrderAt_add (hf.1 z) ((isElliptic_poly L (-(C c * X ^ k))).1 z))
        have e : (f + fun z => (-(C c * X ^ k) : ℂ[X]).eval (℘[L] z)) =
            fun z => f z - (C c * X ^ k : ℂ[X]).eval (℘[L] z) := funext fun z => by
          simp only [Pi.add_apply, eval_neg, sub_eq_add_neg]
        rwa [e] at h3)
      (by
        refine le_order (hq.dslope 0) ?_
        filter_upwards [hfg, hfh, self_mem_nhdsWithin] with z a1 a2 hz
        have hz' : z ≠ 0 := hz
        have h2 := sub_smul_dslope (fun z => g z - c * h z) 0 z
        rw [smul_eq_mul, sub_zero, hc, div_mul_cancel₀ _ hh0, sub_self, sub_zero, ← hc] at h2
        have a3 : (C c * X ^ k : ℂ[X]).eval (℘[L] z) = c * (X ^ k : ℂ[X]).eval (℘[L] z) := by
          rw [eval_mul, eval_C]
        rw [a3, a2, a1, sub_zero, smul_eq_mul, smul_eq_mul,
          show z ^ (-(m : ℤ)) = z ^ (-((m : ℤ) + 1)) * z by
            rw [← zpow_add_one₀ hz']; congr 1; ring, mul_assoc, h2]
        ring)
    refine ⟨P + C c * X ^ k, fun z => ?_⟩
    filter_upwards [hP z] with w hw
    rw [eval_add, ← hw]
    ring

/-- **Page 75, c)**: an even elliptic function whose poles are all periods is a polynomial in `℘`,
and conversely; the polynomial is unique, and the order of the pole at `0` is twice its degree. -/
@[montpellier "62, 75"]
theorem p75_even_polynomial {f : ℂ → ℂ} (hf : IsEllipticFn L f) (he : Function.Even f) :
    ((∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt f z) ↔
      ∃ P : ℂ[X], EqOff f fun z => P.eval (℘[L] z)) ∧
    (∀ P Q : ℂ[X], EqOff f (fun z => P.eval (℘[L] z)) → EqOff f (fun z => Q.eval (℘[L] z)) →
      P = Q) ∧
    ∀ P : ℂ[X], P ≠ 0 → EqOff f (fun z => P.eval (℘[L] z)) →
      meromorphicOrderAt f 0 = ((-(2 * P.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  refine ⟨⟨fun h => ?_, ?_⟩, fun P Q h1 h2 => ?_, fun P hP h => ?_⟩
  · by_cases ht : meromorphicOrderAt f 0 = ⊤
    · exact even_poly_aux 0 f hf he h (by rw [ht]; exact le_top)
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ht
      refine even_poly_aux n.natAbs f hf he h ?_
      rw [← hn]
      exact_mod_cast (by omega : -(n.natAbs : ℤ) ≤ n)
  · rintro ⟨P, hP⟩ z hz
    rw [meromorphicOrderAt_congr (hP z)]
    exact poly_order_nonneg P hz
  · refine sub_eq_zero.1 (poly_eq_zero (L := L) fun z => ?_)
    filter_upwards [h1 z, h2 z] with w a1 a2
    rw [eval_sub, ← a1, ← a2, sub_self]
    rfl
  · rw [meromorphicOrderAt_congr (h 0)]
    exact order_poly hP (zero_mem _)

/-! ### Rational functions of `℘` -/

/-- The value of the rational function `R` at `℘z`. -/
noncomputable def ratFn (L : PeriodPair) (R : RatFunc ℂ) (z : ℂ) : ℂ :=
  R.eval (RingHom.id ℂ) (℘[L] z)

theorem ratFn_eq (R : RatFunc ℂ) (z : ℂ) :
    ratFn L R z = R.num.eval (℘[L] z) / R.denom.eval (℘[L] z) := by
  rw [ratFn, RatFunc.eval, eval₂_id, eval₂_id]

theorem ratFn_div (P : ℂ[X]) {Q : ℂ[X]} (hQ : Q ≠ 0) :
    EqOff (ratFn L (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q))
      fun z => P.eval (℘[L] z) / Q.eval (℘[L] z) := by
  set R := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q with hR
  have hi : ∀ {A : ℂ[X]}, A ≠ 0 → algebraMap ℂ[X] (RatFunc ℂ) A ≠ 0 := fun h =>
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).2 h
  have h1 : R.num * Q = P * R.denom := by
    refine RatFunc.algebraMap_injective ℂ ?_
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (hi R.denom_ne_zero) (hi hQ)).1 (R.num_div_denom.trans hR)
  intro z
  filter_upwards [eventually_ne_zero (isElliptic_poly L Q).1 (poly_ne_zero hQ) z,
    eventually_ne_zero (isElliptic_poly L R.denom).1 (poly_ne_zero R.denom_ne_zero) z]
    with w a1 a2
  rw [ratFn_eq, div_eq_div_iff a2 a1, ← eval_mul, ← eval_mul, h1]

theorem ratFn_poly (P : ℂ[X]) (z : ℂ) :
    ratFn L (algebraMap ℂ[X] (RatFunc ℂ) P) z = P.eval (℘[L] z) := by
  rw [ratFn_eq, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, eval_one, div_one]

theorem isElliptic_ratFn (L : PeriodPair) (R : RatFunc ℂ) : IsEllipticFn L (ratFn L R) := by
  have h := (p60_closed L (isElliptic_poly L R.num) (isElliptic_poly L R.denom)).2.2.1
  rwa [show ((fun z => R.num.eval (℘[L] z)) / fun z => R.denom.eval (℘[L] z)) = ratFn L R from
    funext fun z => (ratFn_eq R z).symm] at h

theorem ratFn_even (R : RatFunc ℂ) : Function.Even (ratFn L R) := fun z => by
  simp only [ratFn, L.weierstrassP_neg]

theorem ratFn_injective {R S : RatFunc ℂ} (h : EqOff (ratFn L R) (ratFn L S)) : R = S := by
  have h1 : R.num * S.denom = S.num * R.denom := by
    refine sub_eq_zero.1 (poly_eq_zero (L := L) fun z => ?_)
    filter_upwards [h z,
      eventually_ne_zero (isElliptic_poly L S.denom).1 (poly_ne_zero S.denom_ne_zero) z,
      eventually_ne_zero (isElliptic_poly L R.denom).1 (poly_ne_zero R.denom_ne_zero) z]
      with w a a1 a2
    rw [ratFn_eq, ratFn_eq, div_eq_div_iff a2 a1] at a
    rw [eval_sub, eval_mul, eval_mul, a, sub_self]
    rfl
  have hi : ∀ {A : ℂ[X]}, A ≠ 0 → algebraMap ℂ[X] (RatFunc ℂ) A ≠ 0 := fun h =>
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).2 h
  rw [← R.num_div_denom, ← S.num_div_denom,
    div_eq_div_iff (hi R.denom_ne_zero) (hi S.denom_ne_zero), ← map_mul, ← map_mul, h1]

/-- **Pages 75 and 77, d)**: an even elliptic function is, in one and only one way, a rational
function of `℘`; conversely the rational functions of `℘` are even elliptic functions
(`isElliptic_ratFn`, `ratFn_even`). As on the page, `f Π(℘ − ℘(bⱼ))`, the product over the poles
off the periods, is a polynomial in `℘`. -/
@[montpellier "62, 75", montpellier "62, 77"]
theorem p75_even_rational {f : ℂ → ℂ} (hf : IsEllipticFn L f) (he : Function.Even f) :
    ∃! R : RatFunc ℂ, EqOff f (ratFn L R) := by
  classical
  refine existsUnique_of_exists_of_unique ?_ fun R S h1 h2 => ratFn_injective (h1.symm.trans h2)
  by_cases h0 : EqOff f 0
  · refine ⟨0, h0.trans fun z => .of_forall fun w => ?_⟩
    rw [ratFn, RatFunc.eval_zero]
    rfl
  obtain ⟨n, m, a, b, hs, -, -⟩ := exists_zeroPoleSystem hf ⟨0, order_ne_top hf.1 h0 0⟩
  let F : Fin m → ℂ[X] := fun j => if b j ∈ L.lattice then 1 else X - C (℘[L] (b j))
  let Q : ℂ[X] := ∏ j, F j
  have hF : ∀ j, F j ≠ 0 := fun j => by
    simp only [F]
    split_ifs
    exacts [one_ne_zero, X_sub_C_ne_zero _]
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hF j
  -- at `z` off the periods, `Q(℘)` vanishes at least as many times as `z` is a pole of `f`
  have hord : ∀ z ∉ L.lattice, ∀ s : Finset (Fin m),
      (((s.filter fun j => z - b j ∈ L.lattice).card : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (fun w => (∏ j ∈ s, F j).eval (℘[L] w)) z := by
    intro z hz s
    induction s using Finset.induction_on with
    | empty => simpa using poly_order_nonneg (L := L) 1 hz
    | insert j s hj ih =>
      have e : (fun w => (∏ j ∈ insert j s, F j).eval (℘[L] w)) =
          (fun w => (F j).eval (℘[L] w)) * fun w => (∏ j ∈ s, F j).eval (℘[L] w) :=
        funext fun w => by rw [Finset.prod_insert hj, eval_mul]; rfl
      rw [e, meromorphicOrderAt_mul ((isElliptic_poly L _).1 z) ((isElliptic_poly L _).1 z),
        Finset.filter_insert]
      split_ifs with hzj
      · rw [Finset.card_insert_of_notMem fun h => hj (Finset.mem_filter.1 h).1, Nat.cast_add,
          add_comm, WithTop.coe_add]
        refine add_le_add ?_ ih
        have hbj : b j ∉ L.lattice := fun h => hz (by simpa using add_mem hzj h)
        have hA : AnalyticAt ℂ (fun w => (F j).eval (℘[L] w)) z := analyticAt_poly _ hz
        have hzero : (F j).eval (℘[L] z) = 0 := by
          have : ℘[L] z = ℘[L] (b j) := by
            have := L.weierstrassP_add_coe (b j) ⟨_, hzj⟩
            simpa using this
          simp only [F, ite_eq_right hbj, eval_sub, eval_X, eval_C, this, sub_self]
        rw [hA.meromorphicOrderAt_eq]
        have h1 : (1 : ℕ∞) ≤ analyticOrderAt (fun w => (F j).eval (℘[L] w)) z :=
          Order.one_le_iff_ne_zero.2 (hA.analyticOrderAt_ne_zero.2 hzero)
        cases hoo : analyticOrderAt (fun w => (F j).eval (℘[L] w)) z with
        | top => exact le_top
        | coe N =>
          rw [hoo] at h1
          have : 1 ≤ N := by exact_mod_cast h1
          change ((1 : ℤ) : WithTop ℤ) ≤ ((N : ℤ) : WithTop ℤ)
          exact_mod_cast this
      · exact ih.trans (le_add_of_nonneg_left (poly_order_nonneg _ hz))
  have hg := (p60_closed L hf (isElliptic_poly L Q)).2.1
  obtain ⟨P, hP⟩ := (p75_even_polynomial hg (fun z => by
    simp only [Pi.mul_apply, he z, L.weierstrassP_neg])).1.1 fun z hz => by
      rw [meromorphicOrderAt_mul (hf.1 z) ((isElliptic_poly L Q).1 z), hs z]
      refine le_trans ?_ (add_le_add le_rfl (hord z hz Finset.univ))
      rw [← WithTop.coe_add, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype (fun j => z - b j ∈ L.lattice)]
      exact WithTop.coe_le_coe.2 (by omega)
  refine ⟨algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q, fun z => ?_⟩
  filter_upwards [hP z, ratFn_div (L := L) P hQ z,
    eventually_ne_zero (isElliptic_poly L Q).1 (poly_ne_zero hQ) z] with w a1 a2 a3
  rw [a2, ← a1, Pi.mul_apply, mul_div_cancel_right₀ _ a3]

/-! ### `R₁(℘) + ℘'R₂(℘)` -/

theorem isElliptic_sub {f g : ℂ → ℂ} (hf : IsEllipticFn L f) (hg : IsEllipticFn L g) :
    IsEllipticFn L (f - g) :=
  (ellipticAlgebra L).sub_mem (x := f) (y := g) hf hg

theorem wp'_ne_zero (L : PeriodPair) : ¬ EqOff ℘'[L] 0 := by
  intro h
  refine not_eqOn_derivWeierstrassP_zero L fun z hz => ?_
  exact eq_of_eventuallyEq_nhdsNE (L.analyticOnNhd_derivWeierstrassP z hz).continuousAt
    continuousAt_const (h z)

/-- The even and odd parts of `a + ℘'b`, `a` and `b` even. -/
theorem parts {f a b : ℂ → ℂ} (ha : Function.Even a) (hb : Function.Even b)
    (h : EqOff f fun z => a z + ℘'[L] z * b z) :
    EqOff (fun z => (f z + f (-z)) / 2) a ∧
      EqOff (fun z => (f z - f (-z)) / 2) fun z => ℘'[L] z * b z := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  all_goals
    filter_upwards [h z, h.neg z] with w h1 h2
    rw [h1, h2, ha w, hb w, L.derivWeierstrassP_neg]
    ring

theorem div_mul_wp' (o : ℂ → ℂ) : EqOff o fun z => ℘'[L] z * (o / ℘'[L]) z := by
  intro z
  filter_upwards [eventually_ne_zero L.meromorphic_derivWeierstrassP (wp'_ne_zero L) z] with w hw
  rw [Pi.div_apply, mul_div_cancel₀ _ hw]

/-- **Page 77, f)**, (3): every elliptic function is in one and only one way `R₁(℘) + ℘'R₂(℘)`,
with `R₁`, `R₂` rational functions. The equality is off isolated points. -/
@[montpellier "62, 77"]
theorem p77_decomposition {f : ℂ → ℂ} (hf : IsEllipticFn L f) :
    ∃! R : RatFunc ℂ × RatFunc ℂ, EqOff f fun z => ratFn L R.1 z + ℘'[L] z * ratFn L R.2 z := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · have h2 := isElliptic_const L 2
    have he := (p60_closed L (p60_closed L hf (isElliptic_neg hf)).1 h2).2.2.1
    have ho := (p60_closed L (isElliptic_sub hf (isElliptic_neg hf)) h2).2.2.1
    have hq := (p60_closed L ho (isElliptic_wp' L)).2.2.1
    obtain ⟨R₁, h1, -⟩ := p75_even_rational he fun z => by
      simp only [Pi.div_apply, Pi.add_apply, neg_neg, add_comm]
    obtain ⟨R₂, h2, -⟩ := p75_even_rational hq fun z => by
      simp only [Pi.div_apply, Pi.sub_apply, neg_neg, L.derivWeierstrassP_neg]
      rw [div_neg, ← neg_div, ← neg_div, neg_sub]
    refine ⟨(R₁, R₂), fun z => ?_⟩
    filter_upwards [h1 z, h2 z, div_mul_wp' (L := L) ((f - fun z => f (-z)) / fun _ => 2) z]
      with w a1 a2 a3
    rw [← a1, ← a2, ← a3]
    simp only [Pi.div_apply, Pi.add_apply, Pi.sub_apply]
    ring
  · rintro ⟨R₁, R₂⟩ ⟨S₁, S₂⟩ h1 h2
    obtain ⟨a1, a2⟩ := parts (ratFn_even R₁) (ratFn_even R₂) h1
    obtain ⟨b1, b2⟩ := parts (ratFn_even S₁) (ratFn_even S₂) h2
    refine Prod.ext (ratFn_injective (a1.symm.trans b1)) (ratFn_injective (L := L) fun z => ?_)
    filter_upwards [a2 z, b2 z,
      eventually_ne_zero L.meromorphic_derivWeierstrassP (wp'_ne_zero L) z] with w c1 c2 c3
    exact mul_left_cancel₀ c3 (c1.symm.trans c2)

theorem order_wp' {l : ℂ} (hl : l ∈ L.lattice) :
    meromorphicOrderAt ℘'[L] l = ((-3 : ℤ) : WithTop ℤ) := by
  have h : meromorphicOrderAt ℘[L] l = ((-2 : ℤ) : WithTop ℤ) := L.order_weierstrassP l hl
  rw [← L.deriv_weierstrassP, meromorphicOrderAt_deriv_eq_sub_one (by norm_num) h]
  norm_num

/-- An odd elliptic function without pole at a half-period vanishes there. -/
theorem one_le_order_of_odd {o : ℂ → ℂ} (ho : IsEllipticFn L o) (hodd : Function.Odd o) {z : ℂ}
    (hz : 2 * z ∈ L.lattice) (h : 0 ≤ meromorphicOrderAt o z) : 1 ≤ meromorphicOrderAt o z := by
  have hne : meromorphicOrderAt o z ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hlim⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero (ho.1 z) h0
    have ht : Tendsto (fun w : ℂ => 2 * z - w) (𝓝[≠] z) (𝓝[≠] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : ContinuousAt (fun w : ℂ => 2 * z - w) z := by fun_prop
        have h2 := h1.tendsto
        rw [show 2 * z - z = z by ring] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw h
        have h' : 2 * z - w = z := h
        have h2 : w = z := by linear_combination -h'
        exact hw h2
    have e : (o ∘ fun w => 2 * z - w) = fun w => -o w := funext fun w => by
      have := periodic_of_mem_lattice L ho.2.1 ho.2.2 hz (-w)
      rw [Function.comp_apply, sub_eq_neg_add, this, hodd w]
    have h1 := hlim.comp ht
    rw [e] at h1
    exact hc (CharZero.eq_neg_self_iff.1 (tendsto_nhds_unique h1 hlim.neg))
  cases hoo : meromorphicOrderAt o z with
  | top => exact le_top
  | coe n =>
    rw [hoo] at h hne
    have h1 : 0 ≤ n := by exact_mod_cast h
    have h2 : n ≠ 0 := by exact_mod_cast hne
    exact_mod_cast (by omega : 1 ≤ n)

/-- If `o` is odd with all its poles in the periods, so has `o/℘'`: the zeros of `℘'` are the
half-periods, and are simple. -/
theorem div_wp'_order_nonneg {o : ℂ → ℂ} (ho : IsEllipticFn L o) (hodd : Function.Odd o)
    (h : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt o z) :
    ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt (o / ℘'[L]) z := by
  intro z hz
  have hq := (p60_closed L ho (isElliptic_wp' L)).2.2.1
  have hmul : meromorphicOrderAt o z =
      meromorphicOrderAt ℘'[L] z + meromorphicOrderAt (o / ℘'[L]) z :=
    (meromorphicOrderAt_congr (div_mul_wp' (L := L) o z)).trans
      (meromorphicOrderAt_mul (L.meromorphic_derivWeierstrassP z) (hq.1 z))
  have hA := L.analyticOnNhd_derivWeierstrassP z hz
  by_cases h0 : ℘'[L] z = 0
  · obtain ⟨p1, p2, -⟩ := Folder62JacobiComplements.p78_zeros L
    have T := triple L
    have hw : ∃ w, z - w ∈ L.lattice ∧ w + w ∈ L.lattice ∧ ℘'[L] w = 0 ∧ deriv ℘'[L] w ≠ 0 := by
      rcases (p1 z hz).1 h0 with h | h | h
      exacts [⟨_, h, T.ha.add_self_mem, (p2 _ (by simp)).2⟩,
        ⟨_, h, T.hb.add_self_mem, (p2 _ (by simp)).2⟩,
        ⟨_, h, T.hc.add_self_mem, (p2 _ (by simp)).2⟩]
    obtain ⟨w, hzw, hww, w0, w1⟩ := hw
    have hwL : w ∉ L.lattice := fun h => hz (by simpa using add_mem hzw h)
    have o1 : meromorphicOrderAt ℘'[L] z = 1 := by
      have hAw := L.analyticOnNhd_derivWeierstrassP w hwL
      rw [order_homologous (isElliptic_wp' L) hzw, hAw.meromorphicOrderAt_eq,
        hAw.analyticOrderAt_eq_one_of_zero_deriv_ne_zero w0 w1]
      rfl
    have h2z : 2 * z ∈ L.lattice := by
      have := add_mem (add_mem hzw hzw) hww
      rwa [show z - w + (z - w) + (w + w) = 2 * z by ring] at this
    have h1 := one_le_order_of_odd ho hodd h2z (h z hz)
    rw [hmul, o1] at h1
    cases hoo : meromorphicOrderAt (o / ℘'[L]) z with
    | top => exact le_top
    | coe n =>
      rw [hoo] at h1
      have h3 : 1 ≤ 1 + n := by exact_mod_cast h1
      exact_mod_cast (by omega : 0 ≤ n)
  · have o0 : meromorphicOrderAt ℘'[L] z = 0 := by
      rw [hA.meromorphicOrderAt_eq, hA.analyticOrderAt_eq_zero.2 h0]
      rfl
    have h1 := h z hz
    rwa [hmul, o0, zero_add] at h1

/-- **Page 77, g)**: the poles of `f = R₁(℘) + ℘'R₂(℘)` are all periods if and only if `R₁` and
`R₂` are polynomials. -/
@[montpellier "62, 77"]
theorem p77_poles_iff {f : ℂ → ℂ} (hf : IsEllipticFn L f) {R₁ R₂ : RatFunc ℂ}
    (h : EqOff f fun z => ratFn L R₁ z + ℘'[L] z * ratFn L R₂ z) :
    (∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt f z) ↔
      ∃ P₁ P₂ : ℂ[X], R₁ = algebraMap ℂ[X] (RatFunc ℂ) P₁ ∧
        R₂ = algebraMap ℂ[X] (RatFunc ℂ) P₂ := by
  constructor
  · intro hp
    have h2 := isElliptic_const L (1 / 2)
    have hfn := isElliptic_neg hf
    have hpn : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt (fun z => f (-z)) z := by
      intro z hz
      obtain ⟨g, hg, hfg⟩ := (hf.1 (-z)).meromorphicOrderAt_nonneg_iff.1
        (hp (-z) fun h => hz (by simpa using neg_mem h))
      refine (hfn.1 z).meromorphicOrderAt_nonneg_iff.2
        ⟨fun w => g (-w), hg.comp (f := fun w => -w) (by fun_prop), ?_⟩
      have : Tendsto (fun u : ℂ => -u) (𝓝[≠] z) (𝓝[≠] (-z)) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto z).mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with u hu h using hu (neg_injective h)⟩
      exact this.eventually hfg
    obtain ⟨a1, a2⟩ := parts (ratFn_even R₁) (ratFn_even R₂) h
    set e : ℂ → ℂ := fun z => (f z + f (-z)) / 2 with he
    set o : ℂ → ℂ := fun z => (f z - f (-z)) / 2 with ho
    have heE : IsEllipticFn L e :=
      (p60_closed L (p60_closed L hf hfn).1 (isElliptic_const L 2)).2.2.1
    have hoE : IsEllipticFn L o :=
      (p60_closed L (isElliptic_sub hf hfn) (isElliptic_const L 2)).2.2.1
    have hoo : Function.Odd o := fun z => by simp only [ho, neg_neg]; ring
    have key : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt e z ∧ 0 ≤ meromorphicOrderAt o z := by
      intro z hz
      obtain ⟨g₁, hg₁, h₁⟩ := (hf.1 z).meromorphicOrderAt_nonneg_iff.1 (hp z hz)
      obtain ⟨g₂, hg₂, h₂⟩ := (hfn.1 z).meromorphicOrderAt_nonneg_iff.1 (hpn z hz)
      refine ⟨(heE.1 z).meromorphicOrderAt_nonneg_iff.2 ⟨fun w => (g₁ w + g₂ w) / 2,
        by fun_prop, ?_⟩, (hoE.1 z).meromorphicOrderAt_nonneg_iff.2
        ⟨fun w => (g₁ w - g₂ w) / 2, by fun_prop, ?_⟩⟩
      all_goals
        filter_upwards [h₁, h₂] with w b1 b2
        simp only [he, ho, b1, b2]
    obtain ⟨P₁, hP₁⟩ := (p75_even_polynomial heE fun z => by
      simp only [he, neg_neg, add_comm]).1.1 fun z hz => (key z hz).1
    obtain ⟨P₂, hP₂⟩ := (p75_even_polynomial (p60_closed L hoE (isElliptic_wp' L)).2.2.1 fun z => by
      rw [Pi.div_apply, hoo z, L.derivWeierstrassP_neg, neg_div_neg_eq, Pi.div_apply]).1.1
        (div_wp'_order_nonneg hoE hoo fun z hz => (key z hz).2)
    refine ⟨P₁, P₂, ratFn_injective (a1.symm.trans (hP₁.trans fun z =>
      .of_forall fun w => (ratFn_poly P₁ w).symm)), ratFn_injective (L := L) fun z => ?_⟩
    filter_upwards [a2 z, hP₂ z, div_mul_wp' (L := L) o z,
      eventually_ne_zero L.meromorphic_derivWeierstrassP (wp'_ne_zero L) z] with w c1 c2 c3 c4
    rw [ratFn_poly, ← c2]
    exact mul_left_cancel₀ c4 (c1.symm.trans c3)
  · rintro ⟨P₁, P₂, rfl, rfl⟩ z hz
    rw [meromorphicOrderAt_congr (h z)]
    simp only [ratFn_poly]
    exact ((analyticAt_poly P₁ hz).add ((L.analyticOnNhd_derivWeierstrassP z hz).mul
      (analyticAt_poly P₂ hz))).meromorphicOrderAt_nonneg

/-- **Page 77, g)**, end: if the poles of a non constant elliptic function `f` are all periods, `0`
is a pole at least double. -/
@[montpellier "62, 77"]
theorem p77_double_pole {f : ℂ → ℂ} (hf : IsEllipticFn L f) (hne : ¬ ∃ C, EqOff f fun _ => C)
    (hp : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt f z) :
    meromorphicOrderAt f 0 ≤ ((-2 : ℤ) : WithTop ℤ) := by
  obtain ⟨⟨R₁, R₂⟩, h, -⟩ := p77_decomposition hf
  obtain ⟨P₁, P₂, h1, h2⟩ := (p77_poles_iff hf h).1 hp
  dsimp only at h1 h2 h
  subst h1 h2
  simp only [ratFn_poly] at h
  have hm : MeromorphicAt (fun z => ℘'[L] z * P₂.eval (℘[L] z)) 0 :=
    (L.meromorphic_derivWeierstrassP 0).mul ((isElliptic_poly L P₂).1 0)
  rw [meromorphicOrderAt_congr (h 0)]
  by_cases hP₂ : P₂ = 0
  · simp only [hP₂, eval_zero, mul_zero, add_zero] at h ⊢
    have hd : P₁.natDegree ≠ 0 := by
      intro hd
      obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hd
      exact hne ⟨c, by simpa using h⟩
    rw [order_poly (fun h => hd (by rw [h, natDegree_zero])) (zero_mem _)]
    exact_mod_cast (by omega : -(2 * P₁.natDegree : ℤ) ≤ -2)
  have o2 : meromorphicOrderAt (fun z => ℘'[L] z * P₂.eval (℘[L] z)) 0 =
      ((-3 - 2 * P₂.natDegree : ℤ) : WithTop ℤ) := by
    refine (meromorphicOrderAt_mul (L.meromorphic_derivWeierstrassP 0)
      ((isElliptic_poly L P₂).1 0)).trans ?_
    rw [order_wp' (zero_mem _), order_poly hP₂ (zero_mem _), ← WithTop.coe_add]
    congr 1
  by_cases hP₁ : P₁ = 0
  · simp only [hP₁, eval_zero, zero_add]
    rw [o2]
    exact_mod_cast (by omega : (-3 - 2 * P₂.natDegree : ℤ) ≤ -2)
  have o1 := order_poly (L := L) hP₁ (zero_mem _)
  rcases lt_or_ge (2 * P₁.natDegree) (3 + 2 * P₂.natDegree) with hlt | hge
  · refine (meromorphicOrderAt_add_eq_right_of_lt ((isElliptic_poly L P₁).1 0) ?_).trans_le ?_
    · rw [o1, o2]
      exact_mod_cast (by omega : (-3 - 2 * P₂.natDegree : ℤ) < -(2 * P₁.natDegree : ℤ))
    · rw [o2]
      exact_mod_cast (by omega : (-3 - 2 * P₂.natDegree : ℤ) ≤ -2)
  · refine (meromorphicOrderAt_add_eq_left_of_lt hm ?_).trans_le ?_
    · rw [o1, o2]
      exact_mod_cast (by omega : -(2 * P₁.natDegree : ℤ) < (-3 - 2 * P₂.natDegree : ℤ))
    · rw [o1]
      exact_mod_cast (by omega : -(2 * P₁.natDegree : ℤ) ≤ -2)

/-- **Page 78**: an odd elliptic function is, in one and only one way, `℘'R(℘)` with `R` a rational
function, and `R` is a polynomial if and only if the poles are all periods. -/
@[montpellier "62, 78"]
theorem p78_odd {f : ℂ → ℂ} (hf : IsEllipticFn L f) (hodd : Function.Odd f) :
    ∃ R : RatFunc ℂ, EqOff f (fun z => ℘'[L] z * ratFn L R z) ∧
      (∀ S : RatFunc ℂ, EqOff f (fun z => ℘'[L] z * ratFn L S z) → S = R) ∧
      ((∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt f z) ↔
        ∃ P : ℂ[X], R = algebraMap ℂ[X] (RatFunc ℂ) P) := by
  have h0 : ∀ z, ratFn L 0 z = 0 := fun z => RatFunc.eval_zero _ _
  obtain ⟨R, hR, -⟩ := p75_even_rational (p60_closed L hf (isElliptic_wp' L)).2.2.1 fun z => by
    rw [Pi.div_apply, hodd z, L.derivWeierstrassP_neg, neg_div_neg_eq, Pi.div_apply]
  have h : EqOff f fun z => ℘'[L] z * ratFn L R z := fun z => by
    filter_upwards [hR z, div_mul_wp' (L := L) f z] with w a1 a2
    rw [← a1, ← a2]
  have h' : EqOff f fun z => ratFn L 0 z + ℘'[L] z * ratFn L R z := by
    simpa only [h0, zero_add] using h
  refine ⟨R, h, fun S hS => ?_, (p77_poles_iff hf h').trans ⟨?_, ?_⟩⟩
  · obtain ⟨_, -, hu⟩ := p77_decomposition hf
    have hS' : EqOff f fun z => ratFn L 0 z + ℘'[L] z * ratFn L S z := by
      simpa only [h0, zero_add] using hS
    exact congrArg Prod.snd ((hu (0, S) hS').trans (hu (0, R) h').symm)
  · rintro ⟨-, P, -, hP⟩
    exact ⟨P, hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨0, P, (map_zero _).symm, hP⟩

/-! ### The field of elliptic functions -/

/-- The elliptic functions equal to `0` off isolated points. -/
def nullIdeal (L : PeriodPair) : Ideal (ellipticAlgebra L) where
  carrier := {f | EqOff (f : ℂ → ℂ) 0}
  zero_mem' := fun _ => .rfl
  add_mem' {f g} hf hg z := by
    filter_upwards [hf z, hg z] with w h1 h2
    change (f : ℂ → ℂ) w + (g : ℂ → ℂ) w = 0
    rw [h1, h2]
    exact add_zero 0
  smul_mem' c f hf z := by
    filter_upwards [hf z] with w h1
    change (c : ℂ → ℂ) w * (f : ℂ → ℂ) w = 0
    rw [h1]
    exact mul_zero _

instance (L : PeriodPair) : (nullIdeal L).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J f hJ hf hfJ => ?_⟩
  · obtain ⟨w, hw⟩ := (h 0).exists
    exact one_ne_zero hw
  · have hi := (p60_closed L (isElliptic_const L 1) f.property).2.2.1
    have h1 : 1 - f * ⟨_, hi⟩ ∈ nullIdeal L := by
      intro z
      filter_upwards [eventually_ne_zero f.property.1 hf z] with w hw
      change 1 - (f : ℂ → ℂ) w * (1 / (f : ℂ → ℂ) w) = 0
      rw [mul_one_div_cancel hw, sub_self]
    have h2 := J.add_mem (hJ h1) (J.mul_mem_right ⟨_, hi⟩ hfJ)
    rwa [sub_add_cancel] at h2

/-- The field `E` of elliptic functions for `L`: two of them are identified if they are equal off
isolated points, that is as meromorphic functions. -/
def EllipticField (L : PeriodPair) : Type := ellipticAlgebra L ⧸ nullIdeal L

noncomputable instance (L : PeriodPair) : Field (EllipticField L) :=
  fast_instance% Ideal.Quotient.field (nullIdeal L)

noncomputable instance (L : PeriodPair) : Algebra ℂ (EllipticField L) :=
  inferInstanceAs (Algebra ℂ (ellipticAlgebra L ⧸ nullIdeal L))

/-- The class of an elliptic function in the field of elliptic functions, as a homomorphism. -/
noncomputable def toFieldHom (L : PeriodPair) : ellipticAlgebra L →ₐ[ℂ] EllipticField L :=
  Ideal.Quotient.mkₐ ℂ (nullIdeal L)

/-- The class of an elliptic function in the field of elliptic functions. -/
noncomputable def toField {f : ℂ → ℂ} (hf : IsEllipticFn L f) : EllipticField L :=
  toFieldHom L ⟨f, hf⟩

theorem toField_eq {f g : ℂ → ℂ} (hf : IsEllipticFn L f) (hg : IsEllipticFn L g) :
    toField hf = toField hg ↔ EqOff f g := by
  refine (Ideal.Quotient.eq (I := nullIdeal L)).trans ⟨fun h z => ?_, fun h z => ?_⟩
  · filter_upwards [h z] with w hw
    exact sub_eq_zero.1 hw
  · filter_upwards [h z] with w hw
    exact sub_eq_zero.2 hw

theorem toField_surjective (x : EllipticField L) :
    ∃ (f : ℂ → ℂ) (hf : IsEllipticFn L f), toField hf = x := by
  obtain ⟨⟨f, hf⟩, h⟩ := Ideal.Quotient.mkₐ_surjective ℂ (nullIdeal L) x
  exact ⟨f, hf, h⟩

theorem toField_mul {f g : ℂ → ℂ} (hf : IsEllipticFn L f) (hg : IsEllipticFn L g) :
    toField hf * toField hg = toField (p60_closed L hf hg).2.1 := rfl

theorem toField_add {f g : ℂ → ℂ} (hf : IsEllipticFn L f) (hg : IsEllipticFn L g) :
    toField hf + toField hg = toField (p60_closed L hf hg).1 := rfl

theorem toField_const (c : ℂ) :
    toField (isElliptic_const L c) = algebraMap ℂ (EllipticField L) c := rfl

/-- `℘` in the field of elliptic functions. -/
noncomputable def wpE (L : PeriodPair) : EllipticField L := toField (isElliptic_wp L)

/-- `℘'` in the field of elliptic functions. -/
noncomputable def wpE' (L : PeriodPair) : EllipticField L := toField (isElliptic_wp' L)

theorem aeval_wpE (P : ℂ[X]) : aeval (wpE L) P = toField (isElliptic_poly L P) := by
  have h := aeval_algHom_apply (toFieldHom L)
    (⟨℘[L], isElliptic_wp L⟩ : ellipticAlgebra L) P
  refine h.trans (congrArg (toFieldHom L) (Subtype.ext ?_))
  have h2 := aeval_algHom_apply (ellipticAlgebra L).val (⟨℘[L], isElliptic_wp L⟩) P
  refine h2.symm.trans (funext fun z => ?_)
  exact (aeval_fn_apply P ℘[L] z).trans (by rw [coe_aeval_eq_eval])

open IntermediateField in
theorem mem_adjoin_wpE {f : ℂ → ℂ} (hf : IsEllipticFn L f) :
    toField hf ∈ ℂ⟮wpE L⟯ ↔ ∃ R : RatFunc ℂ, EqOff f (ratFn L R) := by
  have hdiv : ∀ {P Q : ℂ[X]}, Q ≠ 0 → (toField hf = aeval (wpE L) P / aeval (wpE L) Q ↔
      EqOff f fun z => P.eval (℘[L] z) / Q.eval (℘[L] z)) := by
    intro P Q hQ
    have hQ' : aeval (wpE L) Q ≠ 0 := by
      rw [aeval_wpE]
      exact fun h => poly_ne_zero hQ ((toField_eq _ (isElliptic_const L 0)).1 h)
    rw [eq_div_iff hQ', aeval_wpE, aeval_wpE, toField_mul, toField_eq]
    refine ⟨fun h z => ?_, fun h z => ?_⟩
    all_goals
      filter_upwards [h z, eventually_ne_zero (isElliptic_poly L Q).1 (poly_ne_zero hQ) z]
        with w h1 h2
    · exact (eq_div_iff h2).2 h1
    · exact (eq_div_iff h2).1 h1
  rw [mem_adjoin_simple_iff]
  constructor
  · rintro ⟨P, Q, h⟩
    by_cases hQ : Q = 0
    · rw [hQ, map_zero, div_zero] at h
      refine ⟨0, ((toField_eq hf (isElliptic_const L 0)).1 h).trans fun z => .of_forall fun w => ?_⟩
      exact (RatFunc.eval_zero _ _).symm
    · exact ⟨_, ((hdiv hQ).1 h).trans (ratFn_div P hQ).symm⟩
  · rintro ⟨R, hR⟩
    refine ⟨R.num, R.denom, (hdiv R.denom_ne_zero).2 (hR.trans fun z => .of_forall fun w => ?_)⟩
    exact ratFn_eq R w

/-- **Page 77, e)**: in the field `E` of elliptic functions, `ℂ(℘)` is the set of the `f` with
`f(−z) = f(z)`; the page calls it the field of the invariants of `f ↦ f̌`. -/
@[montpellier "62, 77"]
theorem p77_invariants {f : ℂ → ℂ} (hf : IsEllipticFn L f) :
    toField hf ∈ IntermediateField.adjoin ℂ {wpE L} ↔
      toField (isElliptic_neg hf) = toField hf := by
  rw [mem_adjoin_wpE, toField_eq]
  constructor
  · rintro ⟨R, hR⟩ z
    filter_upwards [hR z, hR.neg z] with w h1 h2
    rw [h1, h2, ratFn_even R w]
  · intro h
    obtain ⟨⟨R₁, R₂⟩, hR, -⟩ := p77_decomposition hf
    refine ⟨R₁, fun z => ?_⟩
    filter_upwards [h z, (parts (ratFn_even R₁) (ratFn_even R₂) hR).1 z] with w h1 h2
    rw [← h2, h1]
    ring

open IntermediateField in
/-- `℘'` is not a rational function of `℘`, being odd. -/
theorem wpE'_notMem (L : PeriodPair) : wpE' L ∉ ℂ⟮wpE L⟯ := by
  intro h
  have h1 := (toField_eq _ _).1 ((p77_invariants (isElliptic_wp' L)).1 h)
  refine wp'_ne_zero L fun z => ?_
  filter_upwards [h1 z] with w hw
  rw [L.derivWeierstrassP_neg] at hw
  exact CharZero.neg_eq_self_iff.1 hw

open IntermediateField in
/-- **Page 77, e)**: the field of elliptic functions has degree `2` over `ℂ(℘)`. By
`p77_decomposition`, `1`, `℘'` is a basis. -/
@[montpellier "62, 77"]
theorem p77_degree_two (L : PeriodPair) : Module.finrank ℂ⟮wpE L⟯ (EllipticField L) = 2 := by
  have hli : LinearIndependent ℂ⟮wpE L⟯ ![1, wpE' L] := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h' : (s : EllipticField L) + t * wpE' L = 0 := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
      exact h
    have ht : t = 0 := by
      by_contra ht
      have ht' : (t : EllipticField L) ≠ 0 := fun h => ht (Subtype.ext h)
      refine wpE'_notMem L ?_
      rw [show wpE' L = ((-s / t : ℂ⟮wpE L⟯) : EllipticField L) by
        push_cast
        rw [eq_div_iff ht']
        linear_combination h']
      exact (-s / t : ℂ⟮wpE L⟯).property
    subst ht
    refine ⟨Subtype.ext ?_, rfl⟩
    simpa using h'
  have hsp : ⊤ ≤ Submodule.span ℂ⟮wpE L⟯ (Set.range ![1, wpE' L]) := by
    intro x _
    obtain ⟨f, hf, rfl⟩ := toField_surjective x
    obtain ⟨⟨R₁, R₂⟩, hR, -⟩ := p77_decomposition hf
    have m1 := (mem_adjoin_wpE (isElliptic_ratFn L R₁)).2 ⟨R₁, fun _ => .rfl⟩
    have m2 := (mem_adjoin_wpE (isElliptic_ratFn L R₂)).2 ⟨R₂, fun _ => .rfl⟩
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      ← Set.insert_eq, Submodule.mem_span_pair]
    refine ⟨⟨_, m1⟩, ⟨_, m2⟩, ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    change toField _ + toField _ * wpE' L = toField hf
    rw [wpE', toField_mul, toField_add]
    refine (toField_eq _ _).2 fun z => ?_
    filter_upwards [hR z] with w hw
    rw [hw]
    simp only [Pi.add_apply, Pi.mul_apply, mul_comm]
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

/-! ### Algebraic relations -/

open IntermediateField in
theorem trdeg_le_one (L : PeriodPair) : Algebra.trdeg ℂ (EllipticField L) ≤ 1 := by
  have : Module.Finite ℂ⟮wpE L⟯ (EllipticField L) :=
    Module.finite_of_finrank_pos (by rw [p77_degree_two]; norm_num)
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ {wpE L}) (EllipticField L) :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ {wpE L}).trans (by simp)

/-- **Page 60, Théorème V** (also p. 74): « entre deux fonctions elliptiques » with the same
periods there is an algebraic relation: `P(f, g) = 0` with `P` a non zero polynomial in two
variables over `ℂ`. The equality is off isolated points. -/
@[montpellier "62, 60", montpellier "62, 74"]
theorem p60_theorem_V {f g : ℂ → ℂ} (hf : IsEllipticFn L f) (hg : IsEllipticFn L g) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      EqOff (fun z => MvPolynomial.eval ![f z, g z] P) fun _ => 0 := by
  have h : ¬ AlgebraicIndependent ℂ ![toField hf, toField hg] := by
    intro h
    have h1 := h.cardinalMk_le_trdeg.trans (trdeg_le_one L)
    rw [Cardinal.mk_fin] at h1
    exact absurd h1 (by norm_num)
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨P, h0, hP⟩ := h
  refine ⟨P, hP, ?_⟩
  let F : Fin 2 → ellipticAlgebra L := ![⟨f, hf⟩, ⟨g, hg⟩]
  have e1 : (fun i => toFieldHom L (F i)) = ![toField hf, toField hg] := by
    funext i
    fin_cases i <;> rfl
  have e2 : ∀ z, ((MvPolynomial.aeval F P : ellipticAlgebra L) : ℂ → ℂ) z =
      MvPolynomial.eval ![f z, g z] P := by
    intro z
    have h1 := MvPolynomial.comp_aeval_apply (f := F)
      ((Pi.evalAlgHom ℂ (fun _ : ℂ => ℂ) z).comp (ellipticAlgebra L).val) P
    refine h1.trans ?_
    have h2 : (fun i => ((Pi.evalAlgHom ℂ (fun _ : ℂ => ℂ) z).comp (ellipticAlgebra L).val)
        (F i)) = ![f z, g z] := by
      funext i
      fin_cases i <;> rfl
    rw [h2]
    exact DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval _) P
  rw [← e1, ← MvPolynomial.comp_aeval_apply] at h0
  have h2 := (toField_eq (MvPolynomial.aeval F P).property (isElliptic_const L 0)).1 h0
  exact fun z => (h2 z).mono fun w hw => (e2 w).symm.trans hw

open IntermediateField in
/-- **Page 74**: `E` is of finite degree over `ℂ(f)` for every non constant elliptic function
`f`. -/
@[montpellier "62, 74"]
theorem p74_finite {f : ℂ → ℂ} (hf : IsEllipticFn L f) (hne : ¬ ∃ C, EqOff f fun _ => C) :
    FiniteDimensional ℂ⟮toField hf⟯ (EllipticField L) := by
  have htr : Transcendental ℂ (toField hf) := by
    intro h
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ (toField hf)
      (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible h.isIntegral))
    exact hne ⟨c, (toField_eq hf (isElliptic_const L c)).1 hc.symm⟩
  have hB := (algebraicIndependent_unique_type_iff (ι := Unit) (x := fun _ => toField hf)).2 htr
    |>.isTranscendenceBasis_of_trdeg_le_of_finite ((trdeg_le_one L).trans (by simp))
  have h1 := hB.isAlgebraic
  rw [Set.range_const] at h1
  have : Algebra.IsAlgebraic ℂ⟮toField hf⟯ (EllipticField L) :=
    IntermediateField.isAlgebraic_adjoin_iff_top.2 h1
  have : Module.Finite ℂ⟮wpE L⟯ (EllipticField L) :=
    Module.finite_of_finrank_pos (by rw [p77_degree_two]; norm_num)
  have : Algebra.EssFiniteType ℂ (EllipticField L) := .comp ℂ ℂ⟮wpE L⟯ _
  have : Algebra.EssFiniteType ℂ⟮toField hf⟯ (EllipticField L) := .of_comp ℂ _ _
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end Grothendieck.Folder62Rational
