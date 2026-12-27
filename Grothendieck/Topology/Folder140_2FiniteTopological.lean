/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_2FiniteLinear
public import Grothendieck.Topology.Folder140_2FixedPoint
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Topology.Algebra.ConstMulAction
import Grothendieck.Attr

/-!
# The « Lemme fondamental » for homeomorphisms (folder 140-2, pages 140–146)

The « Lemme fondamental » of pages 140–141 is on a finite group `Γ` which operates faithfully by
homeomorphisms on an open disc `D`, `Γ°` being the subgroup of the operations which respect the
orientation, `Γ° ≠ 1`. `Folder140_2FiniteDisc` and `Folder140_2FinitePlane` have it for operations
by holomorphic or antiholomorphic maps. Here the operations are any homeomorphisms:

* `lemme_fondamental_top`: `Γ` has exactly one fixed point, `Γ°` is cyclic, and `Γ` is dihedral if
  `Γ ≠ Γ°`.

The page has more: a homeomorphism of `D` on `ℂ` which transforms `Γ°` into a group of rotations,
and the other operations into the `z ↦ ζz̄`. This part (the theorem of B. de Kerékjártó) is not
proved here.

The proof is ours. Pages 144 to 147 go by induction on the order of `Γ`, with a conformal structure
on the quotient surface, and leave a lemma without proof (pages 145–146). Here each operation of
`Γ° ∖ 1` has exactly one fixed point (`existsUnique_fixed`); by a count of orbits, `common_fixed`,
the fixed point is the same for all; then the number of turns around this point is an injective
character of `Γ°`, `isCyclic_of_fixed`.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 140–147, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Newman

open Complex Set Filter Topology MulAction
open scoped Real ComplexConjugate

/-! ### A count of orbits -/

/-- If each element other than `1` of a finite group `Γ ≠ 1` has exactly one fixed point, then `Γ`
has exactly one fixed point. -/
theorem common_fixed {Γ X : Type*} [Group Γ] [Finite Γ] [Nontrivial Γ] [MulAction Γ X]
    (h : ∀ g : Γ, g ≠ 1 → ∃! x : X, g • x = x) : ∃! x : X, ∀ g : Γ, g • x = x := by
  classical
  obtain ⟨g₁, hg₁⟩ := exists_ne (1 : Γ)
  have huniq : ∀ x y : X, (∀ g : Γ, g • x = x) → (∀ g : Γ, g • y = y) → x = y :=
    fun x y hx hy => (h g₁ hg₁).unique (hx g₁) (hy g₁)
  have := Fintype.ofFinite Γ
  -- the points with a stabiliser other than `1`
  let Y : SubMulAction Γ X := {
    carrier := {x | ∃ g : Γ, g ≠ 1 ∧ g • x = x}
    smul_mem' := by
      rintro c x ⟨g, hg, hx⟩
      refine ⟨c * g * c⁻¹, fun h1 => hg ?_, ?_⟩
      · rwa [mul_inv_eq_one, mul_eq_left] at h1
      · rw [mul_smul, inv_smul_smul, mul_smul, hx] }
  have h' := h
  have hYf : Finite Y := by
    choose x hx _ using h
    refine Finite.of_surjective (fun g : {g : Γ // g ≠ 1} => (⟨x g g.property, g, g.property,
      hx g g.property⟩ : Y)) ?_
    rintro ⟨y, g, hg, hy⟩
    exact ⟨⟨g, hg⟩, Subtype.ext ((h' g hg).unique (hx g hg) hy)⟩
  have := Fintype.ofFinite Y
  let Ω := Quotient (orbitRel Γ Y)
  have : Fintype Ω := Fintype.ofFinite Ω
  -- Burnside's count
  have h1 : Fintype.card Y + (Fintype.card Γ - 1) = Fintype.card Ω * Fintype.card Γ := by
    rw [← sum_card_fixedBy_eq_card_orbits_mul_card_group Γ Y,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Γ))]
    congr 1
    · exact Fintype.card_congr
        ⟨fun y => ⟨y, one_smul _ _⟩, fun y => y, fun _ => rfl, fun _ => rfl⟩
    · rw [Finset.sum_congr rfl fun g hg => ?_, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul, mul_one]
      have hg' := Finset.ne_of_mem_erase hg
      obtain ⟨x, hx, hx'⟩ := h g hg'
      refine Fintype.card_eq_one_iff.2 ⟨⟨⟨x, g, hg', hx⟩, Subtype.ext hx⟩, fun y => ?_⟩
      exact Subtype.ext (Subtype.ext (hx' _ (congrArg Subtype.val y.property)))
  have h2 : 2 * Fintype.card Y ≤ Fintype.card Ω * Fintype.card Γ := by
    rw [Fintype.card_congr (selfEquivSigmaOrbits Γ Y), Fintype.card_sigma, Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul Finset.univ _ (Fintype.card Γ) fun ω _ => ?_).trans_eq
      (by rw [Finset.card_univ, smul_eq_mul])
    rw [← card_orbit_mul_card_stabilizer_eq_card_group Γ ω.out, mul_comm]
    refine Nat.mul_le_mul_left _ (Fintype.one_lt_card_iff.2 ?_)
    obtain ⟨g, hg, hx⟩ := ω.out.property
    exact ⟨⟨g, Subtype.ext hx⟩, 1, fun h3 => hg (congrArg Subtype.val h3)⟩
  have h3 : 1 < Fintype.card Γ := Fintype.one_lt_card
  have h4 : 0 < Fintype.card Ω := by
    obtain ⟨x, hx, -⟩ := h g₁ hg₁
    exact Fintype.card_pos_iff.2 ⟨Quotient.mk _ ⟨x, g₁, hg₁, hx⟩⟩
  have h5 : Fintype.card Ω = 1 := by
    by_contra h6
    have h7 : 2 * Fintype.card Γ ≤ Fintype.card Ω * Fintype.card Γ :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h6 : Fintype.card Y = 1 := by rw [h5] at h1; omega
  obtain ⟨y, hy⟩ := Fintype.card_eq_one_iff.1 h6
  have h7 : ∀ g : Γ, g • (y : X) = y := fun g => congrArg Subtype.val (hy (g • y))
  exact ⟨y, h7, fun x hx => huniq _ _ hx h7⟩

/-! ### The turns around a fixed point -/

section Turns

variable {Γ : Type*} [Group Γ] [Finite Γ] {G : Γ → ℂ ≃ₜ ℂ} {a : ℂ}

omit [Finite Γ] in
theorem apply_one (hG : ∀ γ δ w, G (γ * δ) w = G γ (G δ w)) (w : ℂ) : G 1 w = w :=
  (G 1).injective (by rw [← hG, one_mul])

omit [Finite Γ] in
theorem iterate_apply (hG : ∀ γ δ w, G (γ * δ) w = G γ (G δ w)) (γ : Γ) (k : ℕ) (w : ℂ) :
    (G γ)^[k] w = G (γ ^ k) w := by
  induction k with
  | zero => rw [pow_zero, apply_one hG]; rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', hG]

omit [Finite Γ] in
theorem iterate_card (hG : ∀ γ δ w, G (γ * δ) w = G γ (G δ w)) (γ : Γ) (w : ℂ) :
    (G γ)^[Nat.card Γ] w = w := by
  rw [iterate_apply hG, pow_card_eq_one', apply_one hG]

/-- A finite group of orientation preserving homeomorphisms of `ℂ` with a common fixed point is
cyclic. -/
theorem isCyclic_of_fixed (hG : ∀ γ δ w, G (γ * δ) w = G γ (G δ w))
    (hf : ∀ γ, (∀ w, G γ w = w) → γ = 1) (hd : ∀ γ, Direct (G γ)) (ha : ∀ γ, G γ a = a) :
    IsCyclic Γ := by
  have := Fintype.ofFinite Γ
  have hN : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc : IsPreconnected ({a}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) a).isPreconnected
  have hna : ∀ γ, ∀ w ≠ a, G γ w ≠ a := fun γ w hw h => hw ((G γ).injective (h.trans (ha γ).symm))
  have h1 := fun γ => exists_direct (hd γ) a
  choose l hl hl' using h1
  simp only [ha] at hl'
  let s (w : ℂ) : ℂ := (Fintype.card Γ : ℂ)⁻¹ * ∑ g, l g w
  have hs : ContinuousOn s {a}ᶜ :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun g _ => hl g)
  -- the cocycle
  let c (g γ : Γ) (w : ℂ) : ℂ := l g (G γ w) - l (g * γ) w + l γ w
  have hcc : ∀ g γ, ∀ v ≠ a, ∀ w ≠ a, c g γ v = c g γ w := fun g γ v hv w hw => by
    have hcg : ContinuousOn (c g γ) {a}ᶜ := (((hl g).comp (G γ).continuous.continuousOn
      fun z hz => hna γ z hz).sub (hl _)).add (hl γ)
    refine const_of_exp hc (c := 1) hcg (fun z hz => ?_) hv hw
    change exp (l g (G γ z) - l (g * γ) z + l γ z) = 1
    have h2 := hl' (g * γ) z hz
    rw [hG, hl' g _ (hna γ z hz), hl' γ z hz, mul_assoc] at h2
    have h3 := mul_left_cancel₀ (sub_ne_zero.2 hz) h2
    rw [exp_add, exp_sub, div_mul_eq_mul_div, div_eq_one_iff_eq (exp_ne_zero _), ← h3, mul_comm]
  let κ (γ : Γ) (w : ℂ) : ℂ := l γ w + s (G γ w) - s w
  have hκ : ∀ γ w, κ γ w = (Fintype.card Γ : ℂ)⁻¹ * ∑ g, c g γ w := fun γ w => by
    have h2 : ∑ g, l (g * γ) w = ∑ g, l g w := 
      Equiv.sum_comp (Equiv.mulRight γ) fun g => l g w
    simp only [κ, s, c, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hκc : ∀ γ, ∀ v ≠ a, ∀ w ≠ a, κ γ v = κ γ w := fun γ v hv w hw => by
    rw [hκ, hκ, Finset.sum_congr rfl fun g _ => hcc g γ v hv w hw]
  -- the character
  have hb : a + 1 ≠ a := by simp
  let χ (γ : Γ) : ℂ := exp (κ γ (a + 1))
  let h (w : ℂ) : ℂ := (w - a) * exp (s w)
  have hh : ∀ w ≠ a, h w ≠ 0 := fun w hw => mul_ne_zero (sub_ne_zero.2 hw) (exp_ne_zero _)
  have hχ : ∀ γ, ∀ w ≠ a, h (G γ w) = χ γ * h w := fun γ w hw => by
    simp only [χ, h]
    rw [hκc γ _ hb w hw, hl' γ w hw]
    simp only [κ]
    rw [exp_sub, exp_add]
    field_simp [exp_ne_zero]
  let X : Γ →* ℂ := {
    toFun := χ
    map_one' := by
      have h2 := hχ 1 _ hb
      rw [apply_one hG] at h2
      exact (mul_eq_right₀ (hh _ hb)).1 h2.symm
    map_mul' γ δ := by
      have h2 := hχ (γ * δ) _ hb
      rw [hG, hχ γ _ (hna δ _ hb), hχ δ _ hb, ← mul_assoc] at h2
      exact (mul_right_cancel₀ (hh _ hb) h2).symm }
  refine isCyclic_of_injective_ringHom X ((injective_iff_map_eq_one X).2 fun γ hγ => hf γ ?_)
  -- the kernel
  have h3 : ∀ w ≠ a, G γ w - a = (w - a) * exp (s w - s (G γ w)) := fun w hw => by
    have h4 : exp (κ γ w) = 1 := by rw [← hκc γ _ hb w hw]; exact hγ
    rw [hl' γ w hw]
    congr 1
    rw [show l γ w = κ γ w + (s w - s (G γ w)) by simp only [κ]; ring, exp_add, h4, one_mul]
  refine eq_id_of_orbSum (Nat.card_pos (α := Γ)) (iterate_card hG γ) (hd γ) (ha γ)
    (hs.sub (hs.comp (G γ).continuous.continuousOn fun z hz => hna γ z hz)) h3 fun w _ => ?_
  have h4 := Finset.sum_range_sub (fun k => s ((G γ)^[k] w)) (Nat.card Γ)
  rw [iterate_card hG] at h4
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id, sub_self] at h4
  rw [orbSum, ← neg_eq_zero, ← Finset.sum_neg_distrib, ← h4]
  exact Finset.sum_congr rfl fun k _ => neg_sub _ _

end Turns

/-- An orientation reversing homeomorphism of finite order of `ℂ` with a fixed point is of
order `2`. -/
theorem Indirect.apply_apply {g : ℂ ≃ₜ ℂ} (h : Indirect g) {m : ℕ} (hm : 0 < m)
    (hg : ∀ z, g^[m] z = z) {a : ℂ} (ha : g a = a) (z : ℂ) : g (g z) = z := by
  obtain ⟨μ₀, hμ₀, hμ₀'⟩ := exists_local g a h
  rw [ha] at hμ₀'
  have hna : ∀ w ≠ a, g w ≠ a := fun w hw h1 => hw (g.injective (h1.trans ha.symm))
  -- `g w - a` is `conj (w - a)` times an exponential
  let μ (w : ℂ) : ℂ := μ₀ w - 2 * (Real.log ‖w - a‖ : ℝ)
  have hμ : ContinuousOn μ {a}ᶜ := by
    refine hμ₀.sub (continuousOn_const.mul (continuous_ofReal.comp_continuousOn ?_))
    exact ContinuousOn.log (by fun_prop) fun w hw => norm_ne_zero_iff.2 (sub_ne_zero.2 hw)
  have hμ' : ∀ w ≠ a, g w - a = conj (w - a) * exp (μ w) := fun w hw => by
    have h1 := sub_ne_zero.2 hw
    have h2 : exp (2 * (Real.log ‖w - a‖ : ℝ)) = conj (w - a) * (w - a) := by
      rw [two_mul, exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 h1), conj_mul']
      ring
    rw [hμ₀' w hw, exp_sub, h2, zpow_neg_one]
    have h3 : conj (w - a) ≠ 0 := (map_ne_zero _).2 h1
    field_simp
  let G : ℂ ≃ₜ ℂ := g.trans g
  have hG : ∀ w, G w = g (g w) := fun _ => rfl
  have hGk : ∀ (k : ℕ) (w : ℂ), G^[k] w = g^[2 * k] w := fun k w => by
    rw [Function.iterate_mul]; rfl
  let l (w : ℂ) : ℂ := conj (μ w) + μ (g w)
  have hl : ContinuousOn l {a}ᶜ :=
    (continuous_conj.comp_continuousOn hμ).add (hμ.comp g.continuous.continuousOn hna)
  have hl' : ∀ w ≠ a, G w - a = (w - a) * exp (l w) := fun w hw => by
    rw [hG, hμ' _ (hna w hw), hμ' w hw, map_mul, conj_conj, ← exp_conj, exp_add, mul_assoc]
  have hGa : G a = a := by rw [hG, ha, ha]
  have hGm : ∀ w, G^[m] w = w := fun w => by
    rw [hGk, mul_comm, Function.iterate_mul, Function.iterate_fixed (hg w)]
  -- the sum of `l` on an orbit is a constant, equal to its conjugate
  have h1 : ∀ w ≠ a, exp (orbSum G l m w) = 1 := fun w hw => by
    have h2 := iterate_eq hGa hl' m hw
    rw [hGm] at h2
    exact (mul_eq_left₀ (sub_ne_zero.2 hw)).1 h2.symm
  refine eq_id_of_orbSum hm hGm (h.comp h) hGa hl hl' (fun w hw => ?_) z
  have hc : IsPreconnected ({a}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) a).isPreconnected
  have h2 : orbSum G l m (g w) = orbSum G l m w :=
    const_of_exp hc (continuousOn_orbSum hGa hl m) h1 (hna w hw) hw
  have h3 : orbSum G l m (g w) = conj (orbSum G l m w) := by
    let M (w : ℂ) : ℂ := ∑ k ∈ Finset.range m, μ (G^[k] w)
    have h4 : ∀ w, orbSum G l m w = conj (M w) + M (g w) := fun w => by
      simp only [orbSum, l, M, Finset.sum_add_distrib, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hGk, hGk, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply' (⇑g)]
    have h5 : M (g (g w)) = M w := by
      have h6 := Finset.sum_range_succ (fun k => μ (G^[k] w)) m
      rw [Finset.sum_range_succ', hGm] at h6
      exact add_right_cancel h6
    rw [h4, h4, h5, map_add, conj_conj, add_comm]
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 w hw)
  have h4 : orbSum G l m w = conj (orbSum G l m w) := h2.symm.trans h3
  rw [hn] at h4 ⊢
  have h5 : (n : ℂ) * (2 * π * I) = -(n * (2 * π * I)) := by
    simpa [Complex.conj_ofNat] using h4
  exact self_eq_neg.1 h5

/-! ### The lemma -/

section Lemme

variable {D : Type*} [TopologicalSpace D] (φ : D ≃ₜ ℂ)

/-- The homeomorphism of `ℂ` given by a homeomorphism of `D`. -/
def tr (k : D ≃ₜ D) : ℂ ≃ₜ ℂ := (φ.symm.trans k).trans φ

/-- The homeomorphisms of `D ≃ ℂ` which respect the orientation. -/
def IsDir (f : D → D) : Prop := ∃ k : D ≃ₜ D, ⇑k = f ∧ Direct (tr φ k)

/-- The homeomorphisms of `D ≃ ℂ` which reverse the orientation. -/
def IsInd (f : D → D) : Prop := ∃ k : D ≃ₜ D, ⇑k = f ∧ Indirect (tr φ k)

theorem tr_comp (k k' : D ≃ₜ D) : ⇑(tr φ k) ∘ ⇑(tr φ k') = tr φ (k'.trans k) := by
  ext w
  simp [tr]

theorem parity_top : Folder140_2FiniteDisc.Parity (IsDir φ) (IsInd φ) where
  id := ⟨Homeomorph.refl D, rfl, by
    rw [show ⇑(tr φ (Homeomorph.refl D)) = id by ext w; simp [tr]]
    exact direct_id⟩
  hol_hol := by
    rintro _ _ ⟨k, rfl, hk⟩ ⟨k', rfl, hk'⟩
    exact ⟨k'.trans k, rfl, tr_comp φ k k' ▸ hk.comp hk'⟩
  anti_anti := by
    rintro _ _ ⟨k, rfl, hk⟩ ⟨k', rfl, hk'⟩
    exact ⟨k'.trans k, rfl, tr_comp φ k k' ▸ hk.comp hk'⟩
  anti_hol := by
    rintro _ _ ⟨k, rfl, hk⟩ ⟨k', rfl, hk'⟩
    exact ⟨k'.trans k, rfl, tr_comp φ k k' ▸ hk.comp_direct hk'⟩

theorem not_isDir_of_isInd {f : D → D} (h : IsInd φ f) (h' : IsDir φ f) : False := by
  obtain ⟨k, rfl, hk⟩ := h
  obtain ⟨k', h1, hk'⟩ := h'
  rw [show k' = k from DFunLike.coe_injective h1] at hk'
  exact hk'.not_indirect hk

/-- Each homeomorphism of `D` respects or reverses the orientation. -/
theorem isDir_or_isInd (k : D ≃ₜ D) : IsDir φ k ∨ IsInd φ k :=
  (direct_or_indirect (tr φ k)).imp (fun h => ⟨k, rfl, h⟩) fun h => ⟨k, rfl, h⟩

/-- The orientation preserving homeomorphisms of `D` do not depend on the homeomorphism of `D`
on `ℂ`. -/
theorem isDir_congr (φ ψ : D ≃ₜ ℂ) {f : D → D} (h : IsDir φ f) : IsDir ψ f := by
  obtain ⟨k, rfl, hk⟩ := h
  refine ⟨k, rfl, ?_⟩
  let c : ℂ ≃ₜ ℂ := φ.symm.trans ψ
  let m : ℂ ≃ₜ ℂ := (tr φ k).trans c
  have h1 : ⇑(tr ψ k) = m ∘ c.symm := by
    ext w
    simp [tr, m, c]
  have h2 : ⇑m = c ∘ tr φ k := rfl
  have h3 : ⇑(Homeomorph.refl ℂ) = c ∘ c.symm := by
    ext w
    simp
  have h4 : Direct (Homeomorph.refl ℂ) := direct_id
  rw [h3] at h4
  rw [h1]
  rcases direct_or_indirect c with hc | hc <;>
    rcases direct_or_indirect c.symm with hc' | hc'
  · exact Direct.comp (h2 ▸ hc.comp hk) hc'
  · exact (h4.not_indirect (hc.comp_indirect hc')).elim
  · exact (h4.not_indirect (hc.comp_direct hc')).elim
  · exact Indirect.comp (h2 ▸ hc.comp_direct hk) hc'

variable {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ D] [ContinuousConstSMul Γ D]
  [FaithfulSMul Γ D]

/-- **Pages 140–141**, « Lemme fondamental », for homeomorphisms: let `Γ` be a finite group which
operates faithfully by homeomorphisms on a space `D` homeomorphic to `ℂ`, one of the operations
other than `1` respecting the orientation, and let `Γ₀` be the subgroup of the operations which
respect the orientation. a) `Γ` has exactly one fixed point; b) `Γ₀` is cyclic, and `Γ` is dihedral
if `Γ ≠ Γ₀`. The page has also a homeomorphism of `D` on `ℂ` which makes the operations linear,
which is not proved here. -/
@[montpellier "140-2, 140"]
theorem lemme_fondamental_top (h1 : ∃ g : Γ, g ≠ 1 ∧ IsDir φ (g • ·)) :
    (∃! x : D, ∀ g : Γ, g • x = x) ∧ ∃ Γ₀ : Subgroup Γ, (∀ g, g ∈ Γ₀ ↔ IsDir φ (g • ·)) ∧
      IsCyclic Γ₀ ∧ (Γ₀ ≠ ⊤ → Nonempty (Γ ≃* DihedralGroup (Nat.card Γ₀))) := by
  have P := parity_top φ
  have hc : ∀ a b : Γ, ((a * b) • · : D → D) = (a • ·) ∘ (b • ·) := fun a b =>
    funext fun x => mul_smul a b x
  have hor : ∀ g : Γ, IsDir φ (g • ·) ∨ IsInd φ (g • ·) := fun g =>
    isDir_or_isInd φ (Homeomorph.smul g)
  let G (g : Γ) : ℂ ≃ₜ ℂ := tr φ (Homeomorph.smul g)
  have hGφ : ∀ g x, G g (φ x) = φ (g • x) := fun g x => by simp [G, tr]
  have hG : ∀ γ δ w, G (γ * δ) w = G γ (G δ w) := fun γ δ w => by simp [G, tr, mul_smul]
  have hGd : ∀ g, IsDir φ (g • ·) → Direct (G g) := fun g ⟨k, hk, hk'⟩ => by
    rwa [show k = Homeomorph.smul g from DFunLike.coe_injective hk] at hk'
  have hGi : ∀ g, IsInd φ (g • ·) → Indirect (G g) := fun g ⟨k, hk, hk'⟩ => by
    rwa [show k = Homeomorph.smul g from DFunLike.coe_injective hk] at hk'
  have hf : ∀ g, (∀ w, G g w = w) → g = 1 := fun g hg =>
    eq_of_smul_eq_smul (α := D) fun x => by
      rw [one_smul]
      exact φ.injective ((hGφ g x).symm.trans (hg _))
  let Γ₀ : Subgroup Γ := {
    carrier := {g | IsDir φ (g • ·)}
    one_mem' := by
      change IsDir φ ((1 : Γ) • ·)
      rw [show ((1 : Γ) • · : D → D) = id from funext fun x => one_smul Γ x]
      exact P.id
    mul_mem' := fun {a b} ha hb => by
      change IsDir φ ((a * b) • ·)
      rw [hc]
      exact P.hol_hol _ _ ha hb
    inv_mem' := fun {a} ha => (Folder140_2FiniteDisc.inv_of_parity P a).1 ha }
  have hmem : ∀ g, g ∈ Γ₀ ↔ IsDir φ (g • ·) := fun g => Iff.rfl
  have hInd : ∀ g ∉ Γ₀, IsInd φ (g • ·) := fun g hg => (hor g).resolve_left hg
  have hnt : Nontrivial Γ₀ := by
    obtain ⟨g, hg, hg'⟩ := h1
    exact ⟨⟨⟨g, hg'⟩, 1, fun h => hg (congrArg Subtype.val h)⟩⟩
  -- the fixed point of `Γ₀`
  obtain ⟨x, hx, hx'⟩ := common_fixed (Γ := Γ₀) (X := D) fun g hg => by
    have hg1 : (g : Γ) ≠ 1 := fun h => hg (Subtype.ext h)
    obtain ⟨w, hw, hw'⟩ := existsUnique_fixed (Nat.card_pos (α := Γ)) (iterate_card hG g)
      (hGd g g.property) (by
        by_contra! h
        exact hg1 (hf _ h))
    refine ⟨φ.symm w, φ.injective ?_, fun y hy => ?_⟩
    · change φ ((g : Γ) • φ.symm w) = _
      rw [← hGφ, φ.apply_symm_apply, hw]
    · rw [← hw' (φ y) ((hGφ g y).trans (congrArg φ hy)), φ.symm_apply_apply]
  have hfix : ∀ g : Γ, g • x = x := fun g => by
    by_cases hg : g ∈ Γ₀
    · exact hx ⟨g, hg⟩
    refine hx' (g • x) fun k => ?_
    have h2 : g⁻¹ * k * g ∈ Γ₀ := by
      change IsDir φ ((g⁻¹ * k * g) • ·)
      rw [hc, hc]
      exact P.anti_anti _ _ (P.anti_hol _ _
        ((Folder140_2FiniteDisc.inv_of_parity P g).2 (hInd g hg)) k.property) (hInd g hg)
    have h3 : (g⁻¹ * k * g) • x = x := hx ⟨_, h2⟩
    change (k : Γ) • g • x = g • x
    rwa [mul_assoc, mul_smul, inv_smul_eq_iff, mul_smul] at h3
  have hcyc : IsCyclic Γ₀ := isCyclic_of_fixed (G := fun g : Γ₀ => G g) (a := φ x)
    (fun γ δ => hG γ δ) (fun γ h => Subtype.ext (hf γ h)) (fun γ => hGd γ γ.property)
    fun γ => (hGφ γ x).trans (congrArg φ (hfix γ))
  refine ⟨⟨x, hfix, fun y hy => hx' y fun g => hy g⟩, Γ₀, hmem, hcyc, fun htop => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r ∉ Γ₀ := by
    by_contra! h
    exact htop (eq_top_iff.2 fun g _ => h g)
  have h2 : ∀ g ∉ Γ₀, g * g = 1 := fun g hg => hf _ fun w => by
    rw [hG]
    exact (hGi g (hInd g hg)).apply_apply (Nat.card_pos (α := Γ)) (iterate_card hG g)
      ((hGφ g x).trans (congrArg φ (hfix g))) w
  refine (Folder140_2FiniteDisc.nonempty_dihedral Γ₀ hr (h2 r hr) (fun a ha => ?_)
    fun g hg => ?_).map MulEquiv.symm
  · have h3 := h2 (r * a) fun h => hr (by simpa using mul_mem h (inv_mem ha))
    have h4 : r⁻¹ = r := inv_eq_of_mul_eq_one_left (h2 r hr)
    calc a * r = r⁻¹ * (r * a * (r * a)) * a⁻¹ := by group
      _ = r * a⁻¹ := by rw [h3, h4, mul_one]
  · change IsDir φ ((r * g) • ·)
    rw [hc]
    exact P.anti_anti _ _ (hInd r hr) (hInd g hg)

end Lemme

end Grothendieck.Folder140_2Newman
