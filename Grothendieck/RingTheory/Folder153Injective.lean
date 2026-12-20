/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RingTheory.Folder153
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic

/-!
# Folder 153: when is `K₀ ⊗_{k₀} Int(k₀) → K₀[T]` injective?

Page 3 of folder 153 (reading `transcripts/153/153.modern.tex`) takes rings `k₀ ⊂ K₀`,
`Ω = Int(k₀) = {F ∈ K₀[T] | F(k₀) ⊂ k₀}`, and writes `F(X + Y)` and `F(XY)` in `Ω ⊗ Ω`, with
« OK si `Ω` est un `k₀`-module libre » in the margin. `Folder153.lean` shows that the
co-operations exist and are unique once `Ω` is free and `K₀ ⊗_{k₀} Ω → K₀[T]`,
`a ⊗ F ↦ aF` (`omegaBaseChange`), is injective; that map is injective for `K₀` flat over `k₀`
with `K₀ ⊗_{k₀} K₀ = K₀`, and the question whether `K₀ ⊗_{k₀} K₀ = K₀` suffices without
flatness was left open there. This file answers that question of page 3; the answer is the
edition's complement, not a statement of the page, so nothing here carries a page attribution.

## The answer

* **Without a hypothesis on `Ω`: no.** For `k₀ = ℤ ⊂ K₀ = ℚ × 𝔽₂` (diagonal), `ℤ → K₀` is
  injective and an epimorphism of rings (`K₀ ⊗_ℤ K₀ = K₀`), but it is not flat, and
  `K₀ ⊗_ℤ Ω → K₀[T]` is not injective: with `ω = (1, 0) · (T² - T) ∈ Ω`, the tensor
  `(0, 1) ⊗ ω` is sent to `0` and is not `0`, as the additive map
  `Ω → 𝔽₂`, `F ↦ (F(2) - F(0)) / 2 mod 2` (on the `ℚ`-component; it is an integer because
  `F(2) ≡ F(0) mod 2` on the `𝔽₂`-component) detects it.
* **With `Ω` free, over a Dedekind domain with finite residue rings (e.g. `ℤ`, rings of integers):
  yes.** The torsion of `K₀` is seen by `Ω`: if `s • a = 0` with `k₀ ⧸ (s)` finite, then
  `a · ∏_c (T - c)` (over representatives `c` of `k₀ ⧸ (s)`) lies in `Ω` and is killed by `s`,
  so it is `0` when `Ω` is torsion-free, and `a = 0` since the product is monic. So `K₀` is
  torsion-free, hence flat over the Dedekind domain `k₀`, and `omegaBaseChange_injective_of_flat`
  applies. In particular the counterexample above has `Ω` with torsion (`(0, 1)(T² - T)`),
  and it cannot be repaired over `ℤ`.

## Main results

* `eq_zero_of_smul_eq_zero`: if `k₀ ⧸ (s)` is finite and `s` acts injectively on `Ω`, it acts
  injectively on `K₀` (any `k₀`-algebra `K₀`).
* `omegaBaseChange_injective_of_hasFiniteQuotients`: `k₀` Dedekind with finite quotients,
  `Ω` torsion-free (e.g. free) and `K₀ ⊗_{k₀} K₀ = K₀` ⟹ `K₀ ⊗_{k₀} Ω → K₀[T]` injective;
  `omegaBaseChange_injective_int` is the case `k₀ = ℤ`, `Ω` free.
* `Counterexample.mul'_injective`, `Counterexample.algebraMap_injective`,
  `Counterexample.not_omegaBaseChange_injective`: the pair `ℤ ⊂ ℚ × ZMod 2`;
  `Counterexample.not_isTorsionFree`: its `Ω` has `ℤ`-torsion.

## Not formalised

The question with `Ω` free over a general `k₀` stays open. Two further cases are settled on paper
but not formalised here. (1) If `K₀` lies in the total ring of fractions of `k₀` (every finite
subset of `K₀` has a common denominator `s ∈ k₀` that is a nonzerodivisor on `K₀`) and `Ω` is
free, the map is injective, with no epimorphism hypothesis: clear the denominators of a relation
`∑ aⱼ eⱼ = 0` in a basis `(eⱼ)` of `Ω` (the proof of `omegaBaseChange_injective`). (2) If `k₀`
contains, for every `d`, elements `c₀, …, c_d` with invertible differences (e.g. an infinite
field), Lagrange interpolation gives `Ω = k₀[T]` and the map is an isomorphism. A counterexample
with `Ω` free would need `k₀` of neither kind, with `K₀ ⊗ K₀ = K₀`, `K₀` not flat, and its
torsion invisible to the monic polynomials of the argument above.

## References

* A. Grothendieck, Folder 153, manuscript p. 3 (reading `transcripts/153/153.modern.tex`)
* Stacks Project, tag 0AUW (flat = torsion-free over a Dedekind domain)
-/

@[expose] public section

namespace Grothendieck.Folder153

open Polynomial TensorProduct

section Torsion

variable {k₀ K₀ : Type*} [CommRing k₀] [CommRing K₀] [Algebra k₀ K₀]

/-- If `k₀ ⧸ I` is finite, a monic `P = ∏ (T - c)` over representatives `c` of `k₀ ⧸ I` takes
all its values on `k₀` in `I`. -/
theorem exists_monic_forall_eval_mem (I : Ideal k₀) [Finite (k₀ ⧸ I)] :
    ∃ P : k₀[X], P.Monic ∧ ∀ x : k₀, P.eval x ∈ I := by
  classical
  have := Fintype.ofFinite (k₀ ⧸ I)
  set r := Function.surjInv (Ideal.Quotient.mk_surjective (I := I))
  refine ⟨∏ q : k₀ ⧸ I, (X - C (r q)), monic_prod_of_monic _ _ fun q _ => monic_X_sub_C _,
    fun x => ?_⟩
  rw [eval_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (Ideal.Quotient.mk I x))]
  refine Ideal.mul_mem_right _ _ ?_
  rw [eval_sub, eval_X, eval_C, ← Ideal.Quotient.eq]
  exact (Function.surjInv_eq _ _).symm

/-- **The torsion of `K₀` is seen by `Ω`.** If `k₀ ⧸ (s)` is finite and `s` acts injectively on
`Ω = Int(k₀)`, then `s • a = 0` forces `a = 0` in `K₀`: the polynomial `a · P`, with `P` monic
taking values in `(s)` on `k₀`, lies in `Ω` and is killed by `s`. -/
theorem eq_zero_of_smul_eq_zero {s : k₀} [Finite (k₀ ⧸ Ideal.span {s})]
    (hs : IsSMulRegular (Omega k₀ K₀) s) {a : K₀} (ha : s • a = 0) : a = 0 := by
  obtain ⟨P, hP, hPI⟩ := exists_monic_forall_eval_mem (Ideal.span {s})
  set F : K₀[X] := C a * P.map (algebraMap k₀ K₀) with hFdef
  have hF : F ∈ Omega k₀ K₀ := by
    refine mem_Omega.mpr fun x => ⟨0, ?_⟩
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (hPI x)
    rw [Algebra.smul_def] at ha
    rw [map_zero, hFdef, eval_mul, eval_C, eval_map, eval₂_hom, ← hy, map_mul]
    linear_combination (-algebraMap k₀ K₀ y) * ha
  have h0 : s • (⟨F, hF⟩ : Omega k₀ K₀) = s • 0 := by
    rw [smul_zero]
    apply Subtype.ext
    rw [SetLike.val_smul, ZeroMemClass.coe_zero]
    change s • F = 0
    rw [hFdef, ← smul_mul_assoc, smul_C, ha, C_0, zero_mul]
  have hF0 : F = 0 := congrArg Subtype.val (hs h0)
  exact C_eq_zero.mp ((hP.map _).mul_left_eq_zero_iff.mp hF0)

/-- **Answer to the question of page 3 over a Dedekind domain with finite quotients.** If `k₀`
is a Dedekind domain whose quotients by nonzero ideals are finite, `Ω = Int(k₀)` is torsion-free
(e.g. free) and `K₀ ⊗_{k₀} K₀ = K₀`, then `K₀ ⊗_{k₀} Ω → K₀[T]` is injective: `K₀` is
torsion-free by `eq_zero_of_smul_eq_zero`, hence flat. -/
theorem omegaBaseChange_injective_of_hasFiniteQuotients [IsDedekindDomain k₀]
    [Ring.HasFiniteQuotients k₀] [Module.IsTorsionFree k₀ (Omega k₀ K₀)]
    (hmul : Function.Injective (LinearMap.mul' k₀ K₀)) :
    Function.Injective (omegaBaseChange k₀ K₀) := by
  have : Module.Flat k₀ K₀ := by
    rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
    rintro a ⟨⟨s, hs⟩, h⟩
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have : Finite (k₀ ⧸ Ideal.span {s}) :=
      Ring.HasFiniteQuotients.finiteQuotient (by simpa using hs0)
    exact (Submodule.mem_bot k₀).mpr
      (eq_zero_of_smul_eq_zero (Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero hs0)) h)
  exact omegaBaseChange_injective_of_flat hmul

/-- **The case `k₀ = ℤ`.** For any ring `K₀` with `K₀ ⊗_ℤ K₀ = K₀` and `Int(ℤ) ⊂ K₀[T]` free
over `ℤ`, `K₀ ⊗_ℤ Ω → K₀[T]` is injective. -/
theorem omegaBaseChange_injective_int {K₀ : Type*} [CommRing K₀] [Module.Free ℤ (Omega ℤ K₀)]
    (hmul : Function.Injective (LinearMap.mul' ℤ K₀)) :
    Function.Injective (omegaBaseChange ℤ K₀) :=
  omegaBaseChange_injective_of_hasFiniteQuotients hmul

end Torsion

/-! ### The counterexample `ℤ ⊂ ℚ × 𝔽₂` -/

namespace Counterexample

local notation "𝕂" => ℚ × ZMod 2

theorem tmul_fst_snd (q : ℚ) (r : ZMod 2) : ((q, 0) : 𝕂) ⊗ₜ[ℤ] ((0, r) : 𝕂) = 0 := by
  have h1 : ((q, 0) : 𝕂) = (2 : ℤ) • ((q / 2, 0) : 𝕂) := by
    ext
    · rw [Prod.smul_fst, zsmul_eq_mul]; push_cast; ring
    · simp
  have h2 : (2 : ℤ) • ((0, r) : 𝕂) = 0 := by
    ext
    · simp
    · fin_cases r <;> rfl
  rw [h1, smul_tmul, h2, tmul_zero]

theorem tmul_snd_fst (r : ZMod 2) (q : ℚ) : ((0, r) : 𝕂) ⊗ₜ[ℤ] ((q, 0) : 𝕂) = 0 := by
  have h1 : ((q, 0) : 𝕂) = (2 : ℤ) • ((q / 2, 0) : 𝕂) := by
    ext
    · rw [Prod.smul_fst, zsmul_eq_mul]; push_cast; ring
    · simp
  have h2 : (2 : ℤ) • ((0, r) : 𝕂) = 0 := by
    ext
    · simp
    · fin_cases r <;> rfl
  rw [h1, ← smul_tmul, h2, zero_tmul]

theorem tmul_inv (d : ℕ) (hd : d ≠ 0) (y : ℚ) :
    (((d : ℚ)⁻¹, 0) : 𝕂) ⊗ₜ[ℤ] ((y, 0) : 𝕂) = ((1, 0) : 𝕂) ⊗ₜ ((y / d, 0) : 𝕂) := by
  have h : ((y, 0) : 𝕂) = (d : ℤ) • ((y / d, 0) : 𝕂) := by
    ext
    · rw [Prod.smul_fst, zsmul_eq_mul]; push_cast; field_simp
    · simp
  rw [h, ← smul_tmul]
  congr 1
  ext
  · rw [Prod.smul_fst, zsmul_eq_mul]; push_cast; field_simp
  · simp

theorem tmul_fst_fst (q q' : ℚ) :
    ((q, 0) : 𝕂) ⊗ₜ[ℤ] ((q', 0) : 𝕂) = ((1, 0) : 𝕂) ⊗ₜ ((q * q', 0) : 𝕂) := by
  have h : ((q, 0) : 𝕂) = (q.num : ℤ) • (((q.den : ℚ)⁻¹, 0) : 𝕂) := by
    ext
    · rw [Prod.smul_fst, zsmul_eq_mul, ← div_eq_mul_inv, Rat.num_div_den]
    · simp
  have h2 : (q.num : ℤ) • ((q', 0) : 𝕂) = ((q.num * q', 0) : 𝕂) := by
    ext
    · simp [zsmul_eq_mul]
    · simp
  rw [h, smul_tmul, h2, tmul_inv q.den q.den_ne_zero]
  congr 3
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, Rat.num_div_den]

theorem tmul_snd_snd (r r' : ZMod 2) :
    ((0, r) : 𝕂) ⊗ₜ[ℤ] ((0, r') : 𝕂) = ((0, 1) : 𝕂) ⊗ₜ ((0, r * r') : 𝕂) := by
  fin_cases r
  · change ((0, 0) : 𝕂) ⊗ₜ[ℤ] ((0, r') : 𝕂) = ((0, 1) : 𝕂) ⊗ₜ ((0, 0 * r') : 𝕂)
    rw [zero_mul, Prod.mk_zero_zero, zero_tmul, tmul_zero]
  · change ((0, 1) : 𝕂) ⊗ₜ[ℤ] ((0, r') : 𝕂) = ((0, 1) : 𝕂) ⊗ₜ ((0, 1 * r') : 𝕂)
    rw [one_mul]

/-- `a ⊗ b = 1 ⊗ ab` in `𝕂 ⊗_ℤ 𝕂`. -/
theorem tmul_eq_one_tmul (a b : 𝕂) : a ⊗ₜ[ℤ] b = 1 ⊗ₜ (a * b) := by
  obtain ⟨q, r⟩ := a
  obtain ⟨q', r'⟩ := b
  have hab : ((q, r) : 𝕂) * (q', r') = (q * q', 0) + (0, r * r') := by ext <;> simp
  have h1 : (1 : 𝕂) = (1, 0) + (0, 1) := by ext <;> simp
  have ha : ((q, r) : 𝕂) = (q, 0) + (0, r) := by ext <;> simp
  have hb : ((q', r') : 𝕂) = (q', 0) + (0, r') := by ext <;> simp
  rw [hab, h1, ha, hb]
  simp only [add_tmul, tmul_add]
  rw [tmul_fst_fst q q', tmul_fst_snd q r', tmul_snd_fst r q', tmul_snd_snd r r',
    tmul_fst_snd 1 (r * r'), tmul_snd_fst 1 (q * q')]

/-- **`ℤ → ℚ × 𝔽₂` is an epimorphism of rings**: `𝕂 ⊗_ℤ 𝕂 → 𝕂` is injective. -/
theorem mul'_injective : Function.Injective (LinearMap.mul' ℤ 𝕂) := by
  have h : ∀ t : 𝕂 ⊗[ℤ] 𝕂, t = 1 ⊗ₜ LinearMap.mul' ℤ 𝕂 t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b => rw [LinearMap.mul'_apply, ← tmul_eq_one_tmul]
    | add t t' ht ht' => rw [map_add, tmul_add, ← ht, ← ht']
  intro t t' htt
  exact (h t).trans ((congrArg _ htt).trans (h t').symm)

/-- `ℤ → ℚ × 𝔽₂` is injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap ℤ 𝕂) := by
  intro m n h
  have := congrArg Prod.fst h
  simpa using this

/-- `ω = (1, 0) · (T² - T)`. -/
noncomputable def omegaEx : 𝕂[X] := C ((1, 0) : 𝕂) * (X ^ 2 - X)

theorem omegaEx_mem : omegaEx ∈ Omega ℤ 𝕂 := by
  refine mem_Omega.mpr fun x => ⟨x ^ 2 - x, ?_⟩
  ext
  · simp [omegaEx]
  · simp [omegaEx]

/-- `(F(2) - F(0)) / 2` on the `ℚ`-component. -/
noncomputable def halfDiff (F : 𝕂[X]) : ℚ :=
  ((F.eval 2).1 - (F.eval 0).1) / 2

theorem halfDiff_add (F G : 𝕂[X]) : halfDiff (F + G) = halfDiff F + halfDiff G := by
  simp only [halfDiff, eval_add, Prod.fst_add]
  ring

/-- On `Ω`, `(F(2) - F(0)) / 2` is an integer: `F(2) ≡ F(0) mod 2` since both reduce to the
value of the `𝔽₂`-component at `0`. -/
theorem exists_halfDiff_eq {F : 𝕂[X]} (hF : F ∈ Omega ℤ 𝕂) : ∃ n : ℤ, halfDiff F = n := by
  obtain ⟨m₂, h₂⟩ := mem_Omega.mp hF 2
  obtain ⟨m₀, h₀⟩ := mem_Omega.mp hF 0
  rw [map_ofNat] at h₂
  rw [map_zero] at h₀
  have key : ∀ p : 𝕂, (F.eval p).2 = (F.map (RingHom.snd ℚ (ZMod 2))).eval p.2 := fun p => by
    rw [eval_map]
    exact (eval₂_hom (RingHom.snd ℚ (ZMod 2)) p).symm
  have h20 : (2 : 𝕂).2 = (0 : 𝕂).2 := by
    change (2 : ZMod 2) = 0
    rfl
  have hm : ((m₂ - m₀ : ℤ) : ZMod 2) = 0 := by
    have a := congrArg Prod.snd h₂
    have b := congrArg Prod.snd h₀
    simp only [eq_intCast, Prod.snd_intCast] at a b
    rw [Int.cast_sub, a, b, key, key, h20, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hm
  refine ⟨k, ?_⟩
  have a := congrArg Prod.fst h₂
  have b := congrArg Prod.fst h₀
  simp only [eq_intCast, Prod.fst_intCast] at a b
  have hk' : ((m₂ : ℚ) - m₀) = 2 * k := by exact_mod_cast hk
  rw [halfDiff, ← a, ← b, hk']
  ring

/-- The additive map `Ω → 𝔽₂`, `F ↦ (F(2) - F(0)) / 2 mod 2`. -/
noncomputable def lam : Omega ℤ 𝕂 →+ ZMod 2 where
  toFun F := ((⌊halfDiff (F : 𝕂[X])⌋ : ℤ) : ZMod 2)
  map_zero' := by simp [halfDiff]
  map_add' F G := by
    obtain ⟨m, hm⟩ := exists_halfDiff_eq F.prop
    obtain ⟨n, hn⟩ := exists_halfDiff_eq G.prop
    rw [AddMemClass.coe_add, halfDiff_add, hm, hn, ← Int.cast_add, Int.floor_intCast,
      Int.floor_intCast, Int.floor_intCast, Int.cast_add]

/-- The `ℤ`-bilinear pairing `𝕂 × Ω → 𝔽₂`, `(u, F) ↦ u₂ · lam F`. -/
noncomputable def pairing : 𝕂 →ₗ[ℤ] Omega ℤ 𝕂 →ₗ[ℤ] ZMod 2 :=
  LinearMap.mk₂ ℤ (fun u F => u.2 * lam F)
    (fun u u' F => by rw [Prod.snd_add, add_mul])
    (fun c u F => by rw [Prod.smul_snd, smul_mul_assoc])
    (fun u F F' => by rw [map_add, mul_add])
    (fun c u F => by rw [map_zsmul, mul_smul_comm])

/-- **`K₀ ⊗_{k₀} K₀ = K₀` does not suffice.** For `ℤ ⊂ ℚ × 𝔽₂`, `K₀ ⊗_ℤ Ω → K₀[T]` is not
injective: `(0, 1) ⊗ ω` is sent to `0`, and the pairing sends it to `1`. -/
theorem not_omegaBaseChange_injective : ¬ Function.Injective (omegaBaseChange ℤ 𝕂) := by
  intro h
  set t : 𝕂 ⊗[ℤ] Omega ℤ 𝕂 := ((0, 1) : 𝕂) ⊗ₜ ⟨omegaEx, omegaEx_mem⟩ with htdef
  have ht : omegaBaseChange ℤ 𝕂 t = 0 := by
    rw [htdef, omegaBaseChange_tmul]
    unfold omegaEx
    rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, Prod.mk_mul_mk, zero_mul, mul_zero,
      Prod.mk_zero_zero, C_0, zero_mul]
  have h0 : t = 0 := h (ht.trans (map_zero _).symm)
  have hv : halfDiff omegaEx = 1 := by
    unfold halfDiff omegaEx
    norm_num
  have h1 : TensorProduct.lift pairing t = 1 := by
    rw [htdef, lift.tmul]
    change (1 : ZMod 2) * ((⌊halfDiff omegaEx⌋ : ℤ) : ZMod 2) = 1
    rw [hv, Int.floor_one, Int.cast_one, one_mul]
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- Consequently `Ω` has `ℤ`-torsion here (e.g. `(0, 1)(T² - T)`), so it is not free. -/
theorem not_isTorsionFree : ¬ Module.IsTorsionFree ℤ (Omega ℤ 𝕂) := fun _ =>
  not_omegaBaseChange_injective (omegaBaseChange_injective_of_hasFiniteQuotients mul'_injective)

end Counterexample

end Grothendieck.Folder153
