/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_2EquivariantZeros
public import Grothendieck.Topology.Folder140_2Logarithm
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Grothendieck.Attr

/-!
# Homeomorphisms of finite order of the plane which fix two points (folder 140-2, pp. 144–146)

The « Lemme fondamental » of page 141 is on a finite group `Γ` of homeomorphisms of a disc. Pages
144 to 146 reduce its part c), that `Γ` has only one fixed point when its elements respect the
orientation, to a « Lemme » (pages 145–146): a homeomorphism `u` of finite order of `ℂ`, which
commutes with `z ↦ z + 1` and leaves the origin fixed, is the identity. The page does not prove the
lemma. We prove what the page needs:

* `eq_id_of_two_fixed`: an orientation preserving homeomorphism of finite order of `ℂ`
  with two fixed points is the identity;
* `lemme_p146`, in `Folder140_2Strip`: the lemma, for a `u` which preserves the end `Im z → +∞`.

The proof is ours. It is the argument of M. H. A. Newman, *A theorem on periodic transformations of
spaces*, Quart. J. Math. 2 (1931): a mean of the powers of `u` is a map `h` of degree `1` with
`h ∘ u = h`, which is the identity on the fixed points; if `u` of prime order `p` moves `c`, then
`h - c` can be deformed so as to have finitely many zeros, on which `u` operates freely, and its
degree is a multiple of `p`.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 144–146, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Newman

open Complex Set Filter Topology
open scoped Real

/-! ### The degree of a homeomorphism of the plane -/

variable {a b : ℂ} {f : ℂ → ℂ} {n : ℤ}

theorem hasOrd_sub (a b : ℂ) : HasOrd (cocompact ℂ) a (fun w => w - b) 1 := by
  simpa using hasOrd_prod (a := a) (fun _ => 1) {b}

theorem HasOrd.base (h : HasOrd (cocompact ℂ) a f n) (b : ℂ) : HasOrd (cocompact ℂ) b f n := by
  obtain ⟨l, hl⟩ := h
  have h1 := ((hasOrd_sub b a).zpow n).mul (circles_cocompact b)
    (hasOrd_exp (hl.mono fun w hw => hw.1))
  rw [one_mul, add_zero] at h1
  exact h1.congr (hl.mono fun w hw => hw.2.symm)

/-- A constant does not change the order at infinity of a map which tends to infinity. -/
theorem HasOrd.sub_const (h : HasOrd (cocompact ℂ) a f n)
    (hf : Tendsto f (cocompact ℂ) (cocompact ℂ)) (hc : ∀ᶠ w in cocompact ℂ, ContinuousAt f w)
    (c : ℂ) : HasOrd (cocompact ℂ) a (fun w => f w - c) n := by
  have h1 := HasOrd.comp (f := fun w => w - c) (hasOrd_sub 0 c) (g := f) (n := n)
    (by simpa using h) hf hc
  rwa [mul_one] at h1

/-- The homeomorphism `g` of `ℂ` respects the orientation: at infinity `g(w) = w exp(l(w))`, that
is, `g` turns once around `0` when `w` does. -/
def Direct (g : ℂ → ℂ) : Prop := HasOrd (cocompact ℂ) 0 g 1

/-- The homeomorphism `g` of `ℂ` reverses the orientation. -/
def Indirect (g : ℂ → ℂ) : Prop := HasOrd (cocompact ℂ) 0 g (-1)

theorem Direct.not_indirect {g : ℂ → ℂ} (h : Direct g) (h' : Indirect g) : False :=
  absurd (HasOrd.unique (circles_cocompact 0) h h') (by decide)

theorem hasOrd_comp {f g : ℂ → ℂ} {m n : ℤ} (hf : HasOrd (cocompact ℂ) 0 f m)
    (hg : HasOrd (cocompact ℂ) 0 g n) (hc : Continuous g)
    (ht : Tendsto g (cocompact ℂ) (cocompact ℂ)) :
    HasOrd (cocompact ℂ) 0 (f ∘ g) (n * m) :=
  hf.comp (by simpa using hg) ht (.of_forall fun _ => hc.continuousAt)

theorem direct_id : Direct id := 
  hasOrd_id.congr (.of_forall fun w => sub_zero w)

theorem tendsto_homeo (g : ℂ ≃ₜ ℂ) : Tendsto g (cocompact ℂ) (cocompact ℂ) :=
  g.isClosedEmbedding.tendsto_cocompact

variable (g : ℂ ≃ₜ ℂ)

/-- The order at infinity of a homeomorphism is also its order at each point. -/
theorem exists_local (a : ℂ) {n : ℤ} (h : HasOrd (cocompact ℂ) 0 g n) :
    ∃ l : ℂ → ℂ, ContinuousOn l {a}ᶜ ∧ ∀ w ≠ a, g w - g a = (w - a) ^ n * exp (l w) := by
  obtain ⟨m, l, hl, hl'⟩ := exists_compl (f := fun w => g w - g a) a (by fun_prop) fun w hw =>
    sub_ne_zero.2 (g.injective.ne hw)
  have h1 : HasOrd (cocompact ℂ) a (fun w => g w - g a) m :=
    ⟨l, (circles_cocompact a).ne.mono fun w hw =>
      ⟨hl.continuousAt (isOpen_ne.mem_nhds hw), hl' w hw⟩⟩
  have h2 := (h.base a).sub_const (tendsto_homeo g)
    (.of_forall fun _ => g.continuous.continuousAt) (g a)
  rw [h1.unique (circles_cocompact a) h2] at hl'
  exact ⟨l, hl, hl'⟩

theorem hasOrd_local (a : ℂ) {n : ℤ} (h : HasOrd (cocompact ℂ) 0 g n) :
    HasOrd (𝓝[≠] a) a (fun w => g w - g a) n := by
  obtain ⟨l, hl, hl'⟩ := exists_local g a h
  exact ⟨l, (circles_nhdsNE a).ne.mono fun w hw =>
    ⟨hl.continuousAt (isOpen_ne.mem_nhds hw), hl' w hw⟩⟩

theorem exists_direct {g : ℂ ≃ₜ ℂ} (h : Direct g) (a : ℂ) :
    ∃ l : ℂ → ℂ, ContinuousOn l {a}ᶜ ∧ ∀ w ≠ a, g w - g a = (w - a) * exp (l w) := by
  simpa using exists_local g a h

/-- Each homeomorphism of `ℂ` respects or reverses the orientation. -/
theorem direct_or_indirect : Direct g ∨ Indirect g := by
  have key : ∀ g : ℂ ≃ₜ ℂ, ∃ n, HasOrd (cocompact ℂ) 0 g n := fun g => by
    obtain ⟨m, l, hl, hl'⟩ := exists_compl (f := fun w => g w - g 0) 0 (by fun_prop) fun w hw =>
      sub_ne_zero.2 (g.injective.ne hw)
    have h1 : HasOrd (cocompact ℂ) 0 (fun w => g w - g 0) m :=
      ⟨l, (circles_cocompact 0).ne.mono fun w hw =>
        ⟨hl.continuousAt (isOpen_ne.mem_nhds hw), hl' w hw⟩⟩
    have h2 := h1.sub_const (((Homeomorph.subRight (g 0)).isClosedEmbedding.tendsto_cocompact).comp
      (tendsto_homeo g)) (.of_forall fun _ => by fun_prop) (-g 0)
    exact ⟨m, by simpa using h2⟩
  obtain ⟨m, hm⟩ := key g
  obtain ⟨n, hn⟩ := key g.symm
  have h1 := hasOrd_comp hn hm g.continuous (tendsto_homeo g)
  have h2 : ⇑g.symm ∘ ⇑g = id := funext g.symm_apply_apply
  rw [h2] at h1
  have h3 := direct_id.unique (circles_cocompact 0) h1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h3.symm with rfl | rfl
  · exact Or.inl hm
  · exact Or.inr hm

variable {g}

theorem Direct.comp {g k : ℂ ≃ₜ ℂ} (hg : Direct g) (hk : Direct k) : Direct (g ∘ k) :=
  hasOrd_comp hg hk k.continuous (tendsto_homeo k)

theorem Indirect.comp {g k : ℂ ≃ₜ ℂ} (hg : Indirect g) (hk : Indirect k) : Direct (g ∘ k) :=
  hasOrd_comp hg hk k.continuous (tendsto_homeo k)

theorem Indirect.comp_direct {g k : ℂ ≃ₜ ℂ} (hg : Indirect g) (hk : Direct k) :
    Indirect (g ∘ k) :=
  hasOrd_comp hg hk k.continuous (tendsto_homeo k)

theorem Direct.comp_indirect {g k : ℂ ≃ₜ ℂ} (hg : Direct g) (hk : Indirect k) :
    Indirect (g ∘ k) :=
  hasOrd_comp hg hk k.continuous (tendsto_homeo k)

theorem exists_iterate (g : ℂ ≃ₜ ℂ) (q : ℕ) :
    ∃ G : ℂ ≃ₜ ℂ, ⇑G = g^[q] ∧ (Direct g → Direct G) := by
  induction q with
  | zero => exact ⟨Homeomorph.refl ℂ, rfl, fun _ => direct_id⟩
  | succ q ih =>
    obtain ⟨G, hG, hG'⟩ := ih
    exact ⟨g.trans G, by rw [Function.iterate_succ, ← hG]; rfl, fun h => (hG' h).comp h⟩

/-! ### Invariant functions on a finite set with a free operation -/

theorem dvd_sum_of_free {p : ℕ} (hp : p.Prime) {σ : ℂ → ℂ} (Z : Finset ℂ)
    (hσ : ∀ z ∈ Z, σ z ∈ Z) (hσp : ∀ z ∈ Z, σ^[p] z = z) (hf : ∀ z ∈ Z, σ z ≠ z) (F : ℂ → ℤ)
    (hF : ∀ z ∈ Z, F (σ z) = F z) : (p : ℤ) ∣ ∑ z ∈ Z, F z := by
  classical
  rw [Finset.sum_comp (fun m : ℤ => m) F]
  refine Finset.dvd_sum fun m _ => ?_
  have h1 : p ∣ (Z.filter fun z => F z = m).card := by
    let Y := Z.filter fun z => F z = m
    have hY : ∀ z ∈ Y, σ z ∈ Y := fun z hz => by
      have h2 := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hσ z h2.1, (hF z h2.1).trans h2.2⟩
    let τ (y : Y) : Y := ⟨σ y, hY y y.property⟩
    have h2 : ∀ (k : ℕ) (y : Y), (τ^[k] y : ℂ) = σ^[k] y := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih => exact fun y => by rw [Function.iterate_succ_apply, ih]; rfl
    have := Fact.mk hp
    have h3 : τ^[p ^ 1] = id := funext fun y => Subtype.ext (by
      rw [pow_one, h2, hσp y (Finset.mem_filter.1 y.property).1, id])
    have h4 := Equiv.Perm.card_fixedPoints_modEq h3
    have h5 : IsEmpty (Function.fixedPoints τ) := ⟨fun y =>
      hf y.val (Finset.mem_filter.1 y.val.property).1 (congrArg Subtype.val y.property)⟩
    rw [Fintype.card_coe, Fintype.card_eq_zero (α := Function.fixedPoints τ)] at h4
    exact (Nat.modEq_zero_iff_dvd).1 h4
  rw [nsmul_eq_mul]
  exact (Int.natCast_dvd_natCast.2 h1).mul_right m

/-! ### The mean of the powers -/

section Mean

variable {p : ℕ} {l : ℂ → ℂ}

/-- The sum of `l` on the first `k` points of an orbit. -/
def orbSum (g : ℂ → ℂ) (l : ℂ → ℂ) (k : ℕ) (w : ℂ) : ℂ := ∑ j ∈ Finset.range k, l (g^[j] w)

theorem orbSum_add (g l : ℂ → ℂ) (i j : ℕ) (w : ℂ) :
    orbSum g l (i + j) w = orbSum g l i w + orbSum g l j (g^[i] w) := by
  simp only [orbSum, Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [← Function.iterate_add_apply, add_comm k i]

theorem iterate_ne {g : ℂ ≃ₜ ℂ} (ha : g a = a) (k : ℕ) {w : ℂ} (hw : w ≠ a) : g^[k] w ≠ a :=
  fun h => hw (g.injective.iterate k (h.trans (Function.iterate_fixed ha k).symm))

theorem iterate_eq {g : ℂ ≃ₜ ℂ} (ha : g a = a) (hl : ∀ w ≠ a, g w - a = (w - a) * exp (l w))
    (k : ℕ) {w : ℂ} (hw : w ≠ a) : g^[k] w - a = (w - a) * exp (orbSum g l k w) := by
  induction k with
  | zero => simp [orbSum]
  | succ k ih =>
    rw [Function.iterate_succ_apply', hl _ (iterate_ne ha k hw), ih, orbSum, orbSum,
      Finset.sum_range_succ, exp_add, mul_assoc]

theorem continuousOn_orbSum {g : ℂ ≃ₜ ℂ} (ha : g a = a) (hl : ContinuousOn l {a}ᶜ) (k : ℕ) :
    ContinuousOn (orbSum g l k) {a}ᶜ :=
  continuousOn_finsetSum _ fun j _ => hl.comp (g.continuous.iterate j).continuousOn
    fun _ hw => iterate_ne ha j hw

/-- The mean of the powers of `g` around the fixed point `a`. -/
def mean (g : ℂ → ℂ) (l : ℂ → ℂ) (a : ℂ) (p : ℕ) (w : ℂ) : ℂ :=
  (w - a) * exp ((p : ℂ)⁻¹ * ∑ k ∈ Finset.range p, orbSum g l k w)

theorem norm_mean {g : ℂ ≃ₜ ℂ} (hp : 0 < p) (ha : g a = a)
    (hl : ∀ w ≠ a, g w - a = (w - a) * exp (l w)) {w : ℂ} (hw : w ≠ a) :
    ‖mean g l a p w‖ ^ p = ∏ k ∈ Finset.range p, ‖g^[k] w - a‖ := by
  have h1 : (mean g l a p w) ^ p = ∏ k ∈ Finset.range p, (g^[k] w - a) := by
    rw [Finset.prod_congr rfl fun k _ => iterate_eq ha hl k hw, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, ← exp_sum, mean, mul_pow, ← exp_natCast_mul,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hp.ne')]
  rw [← norm_pow, h1, norm_prod]

theorem continuous_mean {g : ℂ ≃ₜ ℂ} (hp : 0 < p) (ha : g a = a) (hc : ContinuousOn l {a}ᶜ)
    (hl : ∀ w ≠ a, g w - a = (w - a) * exp (l w)) : Continuous (mean g l a p) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w = a
  · subst hw
    have h0 : mean g l w p w = 0 := by simp [mean]
    rw [ContinuousAt, h0, Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ v in 𝓝 w, ∀ k ∈ Finset.range p, ‖g^[k] v - w‖ < ε / 2 := by
      refine (Finset.eventually_all _).2 fun k _ => ?_
      have h2 : Continuous fun v => ‖g^[k] v - w‖ :=
        ((g.continuous.iterate k).sub continuous_const).norm
      refine h2.continuousAt.eventually_lt continuousAt_const ?_
      rw [Function.iterate_fixed ha, sub_self, norm_zero]
      exact half_pos hε
    filter_upwards [h1] with v hv
    rw [dist_zero_right]
    by_cases hvw : v = w
    · rw [hvw, h0, norm_zero]
      exact hε
    · refine lt_of_le_of_lt (le_of_pow_le_pow_left₀ hp.ne' (half_pos hε).le ?_)
        (half_lt_self hε)
      rw [norm_mean hp ha hl hvw]
      calc _ ≤ ∏ _k ∈ Finset.range p, ε / 2 :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => (hv k hk).le
        _ = (ε / 2) ^ p := by rw [Finset.prod_const, Finset.card_range]
  · have h1 : ContinuousOn (mean g l a p) {a}ᶜ := by
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.cexp ?_)
      exact continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
        continuousOn_orbSum ha hc k)
    exact h1.continuousAt (isOpen_ne.mem_nhds hw)

theorem tendsto_mean {g : ℂ ≃ₜ ℂ} (hp : 0 < p) (ha : g a = a)
    (hl : ∀ w ≠ a, g w - a = (w - a) * exp (l w)) :
    Tendsto (mean g l a p) (cocompact ℂ) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded,
    Metric.cobounded_eq_cocompact, tendsto_atTop]
  intro M
  have h1 : ∀ᶠ v in cocompact ℂ, ∀ k ∈ Finset.range p, max M 0 ≤ ‖g^[k] v - a‖ := by
    refine (Finset.eventually_all _).2 fun k _ => ?_
    obtain ⟨G, hG, -⟩ := exists_iterate g k
    have h2 : Tendsto (fun v => G v - a) (cocompact ℂ) (cocompact ℂ) :=
      (Homeomorph.subRight a).isClosedEmbedding.tendsto_cocompact.comp (tendsto_homeo G)
    rw [← hG]
    exact (tendsto_norm_cocompact_atTop.comp h2).eventually_ge_atTop _
  filter_upwards [h1, (circles_cocompact a).ne] with v hv hva
  refine (le_max_left M 0).trans (le_of_pow_le_pow_left₀ hp.ne' (norm_nonneg _) ?_)
  rw [norm_mean hp ha hl hva]
  calc max M 0 ^ p = ∏ _k ∈ Finset.range p, max M 0 := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => le_max_right _ _) hv

theorem mean_apply {g : ℂ ≃ₜ ℂ} (hp : 0 < p) (ha : g a = a)
    (hl : ∀ w ≠ a, g w - a = (w - a) * exp (l w)) (h0 : ∀ w ≠ a, orbSum g l p w = 0) (w : ℂ) :
    mean g l a p (g w) = mean g l a p w := by
  by_cases hw : w = a
  · rw [hw, ha]
  have h1 : ∀ k, orbSum g l k (g w) = orbSum g l (k + 1) w - l w := fun k => by
    rw [add_comm, orbSum_add]
    simp [orbSum]
  have h2 : ∑ k ∈ Finset.range p, orbSum g l (k + 1) w = ∑ k ∈ Finset.range p, orbSum g l k w := by
    have h3 := Finset.sum_range_succ (fun k => orbSum g l k w) p
    rw [Finset.sum_range_succ', h0 w hw] at h3
    simpa [orbSum] using h3
  rw [mean, mean, hl w hw, mul_assoc, ← exp_add]
  congr 2
  simp only [h1, Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  field_simp
  ring

theorem mean_fixed {g : ℂ ≃ₜ ℂ} (hp : 0 < p) (h0 : ∀ w ≠ a, orbSum g l p w = 0) {w : ℂ}
    (hw : g w = w) : mean g l a p w = w - a := by
  by_cases hwa : w = a
  · simp [mean, hwa]
  have h1 : ∀ k, orbSum g l k w = k * l w := fun k => by
    simp [orbSum, Function.iterate_fixed hw]
  have h2 : l w = 0 := by
    have h3 := (h1 p).symm.trans (h0 w hwa)
    exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hp.ne')
  simp [mean, h1, h2]

end Mean

/-! ### The theorem -/

/-- The case of prime order. -/
theorem eq_id_of_prime {g : ℂ ≃ₜ ℂ} {p : ℕ} (hp : p.Prime) (hg : ∀ z, g^[p] z = z)
    (hd : Direct g) (ha : g a = a) {l : ℂ → ℂ} (hc : ContinuousOn l {a}ᶜ)
    (hl : ∀ w ≠ a, g w - a = (w - a) * exp (l w)) (h0 : ∀ w ≠ a, orbSum g l p w = 0) (c : ℂ) :
    g c = c := by
  by_contra hgc
  have hp0 := hp.pos
  have hprime : ∀ z k, 0 < k → k < p → g^[k] z = z → g z = z := fun z k hk hk' h => by
    have h1 := Function.IsPeriodicPt.gcd (f := g) (m := k) (n := p) h (hg z)
    rwa [((Nat.coprime_of_lt_prime hk.ne' hk' hp).symm).gcd_eq_one] at h1
  have hh := continuous_mean hp0 ha hc hl
  have ht := tendsto_mean hp0 ha hl
  let f (w : ℂ) : ℂ := mean g l a p w - (c - a)
  have hf : Continuous f := hh.sub continuous_const
  have hK : IsCompact {z ∈ (univ : Set ℂ) | f z = 0} := by
    have h1 := (ht.eventually (circles_cocompact (c - a)).ne)
    obtain ⟨K, hK, h2⟩ := mem_cocompact.1 h1
    refine hK.of_isClosed_subset ?_ fun z hz => by_contra fun h3 => h2 h3 (sub_eq_zero.1 hz.2)
    simpa using isClosed_eq hf continuous_const
  obtain ⟨f', k1, k2, k3, k4, k5⟩ := exists_finite_zeros (ζ := 1) hp0 hg (one_pow p) one_ne_zero
    hf (fun z => by rw [one_mul]; simp only [f]; rw [mean_apply hp0 ha hl h0]) isClosed_univ
    (fun _ _ => mem_univ _) hK fun z _ hz k hk hk' h => by
      have h1 := hprime z k hk hk' h
      have h2 : z - a - (c - a) = 0 := by rw [← mean_fixed hp0 h0 h1]; exact hz
      rw [sub_sub_sub_cancel_right, sub_eq_zero] at h2
      exact hgc (h2 ▸ h1)
  simp only [one_mul] at k2
  -- the orders at the zeros
  let Z := k3.toFinset
  have hZ : ∀ z, z ∈ Z ↔ f' z = 0 := fun z => by simp [Z]
  have h1 : ∀ z, ∃ n, HasOrd (𝓝[≠] z) z f' n := fun z => exists_hasOrd_nhdsNE (by
    have h2 : ∀ᶠ w in 𝓝[≠] z, w ∉ (Z : Set ℂ) \ {z} := by
      refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      exact (Z.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [h2, (circles_nhdsNE z).ne] with w hw hw'
    exact ⟨k1.continuousAt, fun h3 => hw ⟨(hZ w).2 h3, hw'⟩⟩)
  choose n hn using h1
  have hng : ∀ z, n (g z) = n z := fun z => by
    have h2 := (hn (g z)).comp (hasOrd_local g z hd) (by
      refine tendsto_nhdsWithin_iff.2 ⟨g.continuous.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
      exact (circles_nhdsNE z).ne.mono fun w hw => g.injective.ne hw)
      (.of_forall fun _ => g.continuous.continuousAt)
    simp only [k2, one_mul] at h2
    exact h2.unique (circles_nhdsNE z) (hn z)
  -- the order at infinity
  obtain ⟨m, hm, hm'⟩ := exists_prod isOpen_univ convex_univ n Z f' (subset_univ _)
    k1.continuousOn (fun w hw h2 => hw.2 ((hZ w).2 h2)) fun z _ => hn z
  have hZc : ∀ᶠ w in cocompact ℂ, w ∈ univ \ (Z : Set ℂ) := by
    filter_upwards [Z.finite_toSet.isCompact.compl_mem_cocompact] with w hw
    exact ⟨mem_univ _, hw⟩
  have h2 : HasOrd (cocompact ℂ) a f' (∑ z ∈ Z, n z) := by
    have h3 := (hasOrd_prod (a := a) n Z).mul (circles_cocompact a) (hasOrd_exp (l := m)
      (hZc.mono fun w hw => hm.continuousAt
        ((isOpen_univ.sdiff Z.finite_toSet.isClosed).mem_nhds hw)))
    rw [add_zero] at h3
    exact h3.congr (hZc.mono fun w hw => (hm' w hw).symm)
  have h3 : HasOrd (cocompact ℂ) a (mean g l a p) 1 := by
    refine ⟨fun w => (p : ℂ)⁻¹ * ∑ k ∈ Finset.range p, orbSum g l k w,
      (circles_cocompact a).ne.mono fun w hw => ⟨?_, by rw [zpow_one]; rfl⟩⟩
    exact (continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
      continuousOn_orbSum ha hc k)).continuousAt (isOpen_ne.mem_nhds hw)
  have h4 := (h3.sub_const ht (.of_forall fun _ => hh.continuousAt) (c - a)).congr
    (k5.mono fun w hw => hw.symm)
  have h5 := h2.unique (circles_cocompact a) h4
  have h6 : (p : ℤ) ∣ 1 := h5 ▸ dvd_sum_of_free hp Z
    (fun z hz => (hZ _).2 (by rw [k2]; exact (hZ z).1 hz)) (fun z _ => hg z)
    (fun z hz => k4 z (mem_univ _) ((hZ z).1 hz) 1 one_pos hp.one_lt) n fun z _ => hng z
  exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h6)

/-- A direct homeomorphism `g` of finite order which fixes `a`, with `g(w) - a = (w - a) exp(l(w))`
and `l` of sum zero on the orbits, is the identity. -/
theorem eq_id_of_orbSum {m : ℕ} (hm : 0 < m) : ∀ {g : ℂ ≃ₜ ℂ}, (∀ z, g^[m] z = z) → Direct g →
    g a = a → ∀ {l : ℂ → ℂ}, ContinuousOn l {a}ᶜ → (∀ w ≠ a, g w - a = (w - a) * exp (l w)) →
    (∀ w ≠ a, orbSum g l m w = 0) → ∀ c, g c = c := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g hg hd ha l hc hl h0
    rcases Nat.lt_or_ge 1 m with h1 | h1
    swap
    · obtain rfl : m = 1 := le_antisymm h1 hm
      exact hg
    obtain ⟨q, hq⟩ := Nat.minFac_dvd m
    have hp := Nat.minFac_prime h1.ne'
    set p := m.minFac
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hq; omega
    have hqm : q < m := by
      rw [hq]
      exact lt_mul_of_one_lt_left hq0 hp.one_lt
    obtain ⟨G, hG, hGd⟩ := exists_iterate g q
    have hGk : ∀ (k : ℕ) (w : ℂ), G^[k] w = g^[q * k] w := fun k w => by
      rw [hG, Function.iterate_mul]
    have hsum : ∀ (k : ℕ) (w : ℂ), orbSum G (orbSum g l q) k w = orbSum g l (q * k) w := fun k => by
      induction k with
      | zero => simp [orbSum]
      | succ k ih' =>
        intro w
        rw [orbSum_add, mul_add, mul_one, orbSum_add g l, ← ih', ← hGk]
        simp [orbSum]
    have h2 : ∀ w, g^[q] w = w := fun w => by
      rw [← hG]
      refine eq_id_of_prime hp (fun z => by rw [hGk, mul_comm, ← hq, hg]) (hGd hd)
        (by rw [hG, Function.iterate_fixed ha]) (continuousOn_orbSum ha hc q)
        (fun v hv => by rw [hG, iterate_eq ha hl q hv]) (fun v hv => ?_) w
      rw [hsum, mul_comm, ← hq, h0 v hv]
    refine ih q hqm hq0 h2 hd ha hc hl fun w hw => ?_
    have h3 := (hsum p w).trans (by rw [mul_comm, ← hq, h0 w hw])
    have h4 : ∀ k, G^[k] w = w := fun k => Function.iterate_fixed (by rw [hG, h2]) k
    simp only [orbSum, h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hp.pos.ne')

/-- **Pages 144–146**, c): an orientation preserving homeomorphism of finite order of `ℂ` with two
fixed points is the identity. The page reduces this to the « Lemme » of pages 145–146, which it does
not prove; the proof here is ours. -/
@[montpellier "140-2, 144"]
theorem eq_id_of_two_fixed {g : ℂ ≃ₜ ℂ} {m : ℕ} (hm : 0 < m) (hg : ∀ z, g^[m] z = z)
    (hd : Direct g) {a x : ℂ} (hax : x ≠ a) (ha : g a = a) (hx : g x = x) (w : ℂ) : g w = w := by
  obtain ⟨l, hc, hl⟩ := exists_direct hd a
  rw [ha] at hl
  have h1 : exp (l x) = 1 := by
    have h2 := hl x hax
    rw [hx] at h2
    exact (mul_eq_left₀ (sub_ne_zero.2 hax)).1 h2.symm
  let l' (w : ℂ) : ℂ := l w - l x
  have hc' : ContinuousOn l' {a}ᶜ := hc.sub continuousOn_const
  have hl' : ∀ w ≠ a, g w - a = (w - a) * exp (l' w) := fun w hw => by
    rw [exp_sub, h1, div_one, hl w hw]
  refine eq_id_of_orbSum hm hg hd ha hc' hl' (fun v hv => ?_) w
  have h2 : IsPreconnected ({a}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) a).isPreconnected
  rw [const_of_exp h2 (continuousOn_orbSum ha hc' m) (c := 1) (fun z hz => ?_) hv hax]
  · simp [orbSum, Function.iterate_fixed hx, l']
  · have h3 := iterate_eq ha hl' m hz
    rw [hg] at h3
    exact (mul_eq_left₀ (sub_ne_zero.2 hz)).1 h3.symm

end Grothendieck.Folder140_2Newman
