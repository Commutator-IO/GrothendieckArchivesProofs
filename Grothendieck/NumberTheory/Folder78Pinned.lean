/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Psi
import Grothendieck.Attr

/-!
# Folder 78, pages 13–16, 24, 52: pinned regular polygons from group data

The « Cours Polygones réguliers » of folder 78 (transcriptions `transcripts/78/batch-01.fr.tex`
to `batch-03.fr.tex`). Everything rests on `isRegular`: for affinities `A`, `U` of an affine
plane `E` with `AUA⁻¹ = U⁻¹`, a point `s₀` with `A s₀ = s₀` and `s₀, Us₀, U²s₀` not aligned,
and `U` of finite order `n`, the points `s_j = Uʲ s₀`, `j ∈ ℤ/n` (`vtx`), with `ω = {u, u⁻¹}`,
`u : j ↦ j + 1`, form a regular `n`-gon (`Folder78Flags.IsRegular`), `n ≥ 3`, and the affinities
inducing its automorphisms are the `Uᶜ` and `UᶜA` (`eq_of_induces`). Page numbers are those of
the archive (our transcription).

## Main results

* `page14` (pp. 13–14, (6)–(9)): the data `(Γ, ω, S)` subject to (6)–(9) give a regular
  polygon with vertex set `S`, whose group is `Γ`.
* `prop2`, `prop2_converse` (p. 16, Prop 2): pinned regular `n`-gons ↔ pairs `(φ, s₀)`,
  `φ : D_n → Aff(E)` faithful, `σ s₀ = s₀`, `s₀, us₀, u²s₀` not aligned; unimodular iff `u` is.
* `cor2` (p. 24, Cor 2): without faithfulness, `(φ', s₀)` is a pinned `n'`-gon, `n' ∣ n` the
  order of `u` in `Aff(E)`, `n' ≥ 3`.
* `triangle_isRegular`, `parallelogram_isRegular` (p. 52): without a metric, every triangle
  (`α = −1`) and every parallelogram (`α = 0`) is a regular polygon; `IsRegular.map`.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 13–16, 22–24, 52.
-/

@[expose] public section

namespace Grothendieck.Folder78Pinned

open Equiv Folder78Flags Folder78Realisations

variable {k V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-! ## The polygon of a pair `(A, U)` -/

section Core

variable {A U : P ≃ᵃ[k] P} {s₀ : P}

theorem aff_mul_apply (g h : P ≃ᵃ[k] P) (x : P) : (g * h) x = g (h x) :=
  Folder78Programme.aff_mul_apply g h x

theorem frame_of' {a b c : P} (h : ¬ Collinear k {a, b, c}) :
    LinearIndependent k ![b -ᵥ a, c -ᵥ a] :=
  linearIndependent_of_affineIndependent (affineIndependent_iff_not_collinear_set.2 h)

theorem frame_of_not_collinear (hnc : ¬ Collinear k {s₀, U s₀, U (U s₀)}) :
    LinearIndependent k ![U s₀ -ᵥ s₀, U (U s₀) -ᵥ s₀] :=
  linearIndependent_of_affineIndependent (affineIndependent_iff_not_collinear_set.2 hnc)

/-- An affinity commuting with `U` and fixing `s₀` is the identity (`s₀, Us₀, U²s₀` span `E`;
Prop 4 (a), p. 22). -/
theorem eq_one_of_commute (hV : Module.finrank k V = 2)
    (hnc : ¬ Collinear k {s₀, U s₀, U (U s₀)})
    {f : P ≃ᵃ[k] P} (hf : f * U = U * f) (h0 : f s₀ = s₀) : f = 1 := by
  have hc : ∀ x, f (U x) = U (f x) := fun x => by
    rw [← aff_mul_apply, hf, aff_mul_apply]
  rw [AffineEquiv.one_def]
  exact eq_refl_of_frame hV (frame_of_not_collinear hnc) h0 (by rw [hc, h0])
    (by rw [hc, hc, h0])

variable (U s₀) in
/-- The vertices `s_k = Uᵏ s₀`, `k ∈ ℤ/n`. -/
def vtx (n : ℕ) (j : ZMod n) : P := (U ^ j.val) s₀

variable {n : ℕ} [NeZero n]

theorem pow_val_mul (hn : orderOf U = n) (a b : ZMod n) :
    U ^ a.val * U ^ b.val = U ^ (a + b).val := by
  have : (a.val + b.val) % n = (a.val + b.val) % orderOf U := by rw [hn]
  rw [ZMod.val_add, this, pow_mod_orderOf, pow_add]

theorem pow_val_apply_vtx (hn : orderOf U = n) (a b : ZMod n) :
    (U ^ a.val) (vtx U s₀ n b) = vtx U s₀ n (a + b) := by
  rw [vtx, vtx, ← aff_mul_apply, pow_val_mul hn]

theorem apply_vtx (hn : orderOf U = n) (h1 : (1 : ZMod n).val = 1) (b : ZMod n) :
    U (vtx U s₀ n b) = vtx U s₀ n (b + 1) := by
  rw [add_comm, ← pow_val_apply_vtx hn, h1, pow_one]

theorem mul_pow_eq (hA : A * U * A⁻¹ = U⁻¹) (m : ℕ) : A * U ^ m = U⁻¹ ^ m * A := by
  have : A * U ^ m * A⁻¹ = (A * U * A⁻¹) ^ m := (conj_pow).symm
  rw [hA] at this
  rw [← this, inv_mul_cancel_right]

theorem A_vtx (hn : orderOf U = n) (hA : A * U * A⁻¹ = U⁻¹) (hAs : A s₀ = s₀) (b : ZMod n) :
    A (vtx U s₀ n b) = vtx U s₀ n (-b) := by
  have e : U ^ (-b).val = U⁻¹ ^ b.val := by
    rw [inv_pow, eq_inv_iff_mul_eq_one, pow_val_mul hn, neg_add_cancel, ZMod.val_zero, pow_zero]
  rw [vtx, vtx, ← aff_mul_apply, mul_pow_eq hA, aff_mul_apply, hAs, e]

theorem vtx_eq_iff (hV : Module.finrank k V = 2) (hnc : ¬ Collinear k {s₀, U s₀, U (U s₀)})
    (hn : orderOf U = n) (a : ZMod n) : vtx U s₀ n a = s₀ ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, vtx, ZMod.val_zero, pow_zero]; rfl⟩
  have h1 : U ^ a.val = 1 :=
    eq_one_of_commute hV hnc ((Commute.refl U).pow_left a.val).eq h
  rw [← orderOf_dvd_iff_pow_eq_one, hn] at h1
  rw [← ZMod.val_eq_zero]
  exact Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt a)

theorem three_le (hnc : ¬ Collinear k {s₀, U s₀, U (U s₀)}) (hn : orderOf U = n) : 3 ≤ n := by
  have h0 : n ≠ 0 := NeZero.ne n
  have hU : U ^ n = 1 := hn ▸ pow_orderOf_eq_one U
  by_contra h
  rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
  · have e : U s₀ = s₀ := by rw [← pow_one U, hU]; rfl
    apply hnc
    rw [e, e, Set.pair_eq_singleton, Set.pair_eq_singleton]
    exact collinear_singleton k s₀
  · have e : U (U s₀) = s₀ := by rw [← aff_mul_apply, ← pow_two, hU]; rfl
    apply hnc
    rw [e, Set.insert_comm, Set.pair_eq_singleton]
    exact collinear_pair k _ _

omit [NeZero n] in
theorem addRight_pow_apply (m : ℕ) (x : ZMod n) :
    ((Equiv.addRight (1 : ZMod n)) ^ m) x = x + m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, ih, Equiv.coe_addRight]; push_cast; ring

omit [NeZero n] in
theorem one_ne_zero' (h3 : 3 ≤ n) : (1 : ZMod n) ≠ 0 := fun h => by
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  rw [h, ZMod.val_zero] at h1
  exact zero_ne_one h1

theorem isCircular_addRight (h3 : 3 ≤ n) : IsCircular (Equiv.addRight (1 : ZMod n)) :=
  ⟨⟨0, by simpa using one_ne_zero' h3, fun y _ =>
    ⟨y.val, by rw [zpow_natCast, addRight_pow_apply, zero_add, ZMod.natCast_zmod_val]⟩⟩,
    fun x => by simpa using one_ne_zero' h3⟩

/-- The automorphisms of the combinatorial `n`-gon `(ℤ/n, k ↦ k + 1)`: the rotations
`k ↦ k + c` and the reflections `k ↦ c − k`. -/
theorem autSub_cases (h3 : 3 ≤ n) {g : Perm (ZMod n)}
    (hg : g * Equiv.addRight 1 * g⁻¹ ∈ omega (Equiv.addRight (1 : ZMod n))) :
    g = Equiv.addRight (g 0) ∨ g = (Equiv.neg (ZMod n)).trans (Equiv.addRight (g 0)) := by
  set u := Equiv.addRight (1 : ZMod n)
  set c := g 0
  have hcirc := isCircular_addRight h3
  rcases mem_omega.1 hg with h | h
  · obtain ⟨a, -, ha⟩ := prop1 hcirc (s := 0) (s' := c) (mem_omega.2 (Or.inl rfl))
      (mem_omega.2 (Or.inl rfl))
    refine Or.inl ?_
    rw [ha g ⟨mem_omega.2 (Or.inl h), rfl, h⟩, ha (Equiv.addRight c)
      ⟨mem_omega.2 (Or.inl ?_), by simp, ?_⟩] <;>
    · ext x
      simp only [neg_addRight, Perm.coe_mul, coe_addRight, comp_add_right,
        Function.comp_apply]
      ring
  · obtain ⟨a, -, ha⟩ := prop1 hcirc (s := 0) (s' := c) (mem_omega.2 (Or.inl rfl))
      (mem_omega.2 (Or.inr rfl))
    set r : Perm (ZMod n) := (Equiv.neg (ZMod n)).trans (Equiv.addRight c)
    have hr : r * u * r⁻¹ = u⁻¹ := by
      ext x
      simp only [Perm.inv_def, symm_trans, addRight_symm, neg_symm, Perm.coe_mul, coe_trans,
        coe_addRight, Equiv.neg_apply, Function.comp_apply, neg_add_rev, neg_neg, r, u]
      ring
    exact Or.inr (by rw [ha g ⟨mem_omega.2 (Or.inr h), rfl, h⟩,
      ha r ⟨mem_omega.2 (Or.inr hr), by simp [r], hr⟩])

theorem cases_apply (h3 : 3 ≤ n) {g : Perm (ZMod n)}
    (hg : g * Equiv.addRight 1 * g⁻¹ ∈ omega (Equiv.addRight (1 : ZMod n))) :
    (∀ j, g j = j + g 0) ∨ ∀ j, g j = -j + g 0 := by
  rcases autSub_cases h3 hg with h | h
  · refine Or.inl fun j => ?_
    conv_lhs => rw [h]
    rfl
  · refine Or.inr fun j => ?_
    conv_lhs => rw [h]
    rfl

omit [NeZero n] in
theorem vtx_zero : vtx U s₀ n 0 = s₀ := by rw [vtx, ZMod.val_zero, pow_zero]; rfl

/-- Two affinities agreeing on the vertices are equal. -/
theorem eq_of_vtx (hV : Module.finrank k V = 2) (hnc : ¬ Collinear k {s₀, U s₀, U (U s₀)})
    (hn : orderOf U = n) (h3 : 3 ≤ n) {a b : P ≃ᵃ[k] P}
    (h : ∀ j, a (vtx U s₀ n j) = b (vtx U s₀ n j)) : a = b := by
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  have hv1 : vtx U s₀ n 1 = U s₀ := by rw [vtx, h1, pow_one]
  have hv2 : vtx U s₀ n (1 + 1) = U (U s₀) := by rw [← apply_vtx hn h1, hv1]
  have : b⁻¹ * a = AffineEquiv.refl k P := by
    refine eq_refl_of_frame hV (frame_of_not_collinear hnc) ?_ ?_ ?_ <;>
      rw [aff_mul_apply, AffineEquiv.inv_def, AffineEquiv.symm_apply_eq]
    · rw [← vtx_zero (U := U) (s₀ := s₀) (n := n), h]
    · rw [← hv1, h]
    · rw [← hv2, h]
  exact (inv_mul_eq_one.1 (this.trans AffineEquiv.one_def.symm)).symm

/-- **Pages 13–16.** The polygon defined by an involution `A` and an affinity `U` of the plane
`E` with `AUA⁻¹ = U⁻¹`, `A s₀ = s₀`, `s₀, Us₀, U²s₀` not aligned and `U` of finite order `n`:
the vertices `s_k = Uᵏ s₀`, `k ∈ ℤ/n`, with `ω = {u, u⁻¹}`, `u : k ↦ k + 1`, form a regular
`n`-gon, `n ≥ 3`, on which `U` induces `u` and `A` the reflection `k ↦ −k`. -/
theorem isRegular (hV : Module.finrank k V = 2) (hA : A * U * A⁻¹ = U⁻¹) (hAs : A s₀ = s₀)
    (hnc : ¬ Collinear k {s₀, U s₀, U (U s₀)}) (hn : orderOf U = n) :
    IsRegular k (vtx U s₀ n) (Equiv.addRight 1) ∧ 3 ≤ n ∧
      (∀ j, U (vtx U s₀ n j) = vtx U s₀ n (j + 1)) ∧
        ∀ j, A (vtx U s₀ n j) = vtx U s₀ n (-j) := by
  have h3 := three_le hnc hn
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  have h20 : (2 : ZMod n) ≠ 0 := fun h => by
    have : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd two_pos this) (by omega)
  have hU := apply_vtx (s₀ := s₀) hn h1
  have hAv := A_vtx (s₀ := s₀) hn hA hAs
  set u := Equiv.addRight (1 : ZMod n)
  -- injectivity
  have hinj : Function.Injective (vtx U s₀ n) := fun a b hab => by
    have key : (U ^ (a - b).val) (vtx U s₀ n b) = vtx U s₀ n b := by
      rw [pow_val_apply_vtx hn, sub_add_cancel, hab]
    have : vtx U s₀ n (a - b) = s₀ := by
      simp only [vtx] at key ⊢
      rw [← aff_mul_apply, ((Commute.refl U).pow_pow _ _).eq, aff_mul_apply] at key
      exact (U ^ b.val).injective key
    rw [vtx_eq_iff hV hnc hn, sub_eq_zero] at this
    exact this
  refine ⟨⟨hV, hinj, isCircular_addRight h3, ?_, fun g hg => ?_⟩, h3, hU, hAv⟩
  · intro h
    have huu : u * u = 1 := by nth_rewrite 1 [← h]; exact inv_mul_cancel u
    have : (u * u) 0 = 0 := by rw [huu, Perm.one_apply]
    simp only [u, Perm.mul_apply, Equiv.coe_addRight, zero_add] at this
    exact h20 (by linear_combination this)
  · rcases cases_apply h3 hg with e | e
    · refine ⟨U ^ (g 0).val, fun j => ?_, fun b hb => eq_of_vtx hV hnc hn h3 fun j => ?_⟩
      · rw [pow_val_apply_vtx hn, e j, add_comm]
      · rw [hb, pow_val_apply_vtx hn, e j, add_comm]
    · refine ⟨U ^ (g 0).val * A, fun j => ?_, fun b hb => eq_of_vtx hV hnc hn h3 fun j => ?_⟩
      · rw [aff_mul_apply, hAv, pow_val_apply_vtx hn, e j, add_comm]
      · rw [hb, aff_mul_apply, hAv, pow_val_apply_vtx hn, e j, add_comm]

/-- The affinities inducing automorphisms of this polygon are the `Uᶜ` and the `UᶜA`. -/
theorem eq_of_induces (hV : Module.finrank k V = 2) (hA : A * U * A⁻¹ = U⁻¹) (hAs : A s₀ = s₀)
    (hnc : ¬ Collinear k {s₀, U s₀, U (U s₀)}) (hn : orderOf U = n) {a : P ≃ᵃ[k] P}
    {g : Perm (ZMod n)}
    (hg : g * Equiv.addRight 1 * g⁻¹ ∈ omega (Equiv.addRight (1 : ZMod n)))
    (ha : ∀ j, a (vtx U s₀ n j) = vtx U s₀ n (g j)) :
    a = U ^ (g 0).val ∨ a = U ^ (g 0).val * A := by
  have h3 := three_le hnc hn
  rcases cases_apply h3 hg with e | e
  · refine Or.inl (eq_of_vtx hV hnc hn h3 fun j => ?_)
    rw [ha, pow_val_apply_vtx hn, e j, add_comm]
  · refine Or.inr (eq_of_vtx hV hnc hn h3 fun j => ?_)
    rw [ha, aff_mul_apply, A_vtx hn hA hAs, pow_val_apply_vtx hn, e j, add_comm]

theorem zpow_eq_pow_val (hn : orderOf U = n) (j : ℤ) : U ^ j = U ^ (j : ZMod n).val := by
  have e : ((n : ℕ) : ℤ) = (orderOf U : ℤ) := by rw [hn]
  rw [← zpow_natCast, ZMod.val_intCast, e, zpow_mod_orderOf]

omit [NeZero n] in
theorem mem_autSub_rot (c : ZMod n) :
    Equiv.addRight c * Equiv.addRight 1 * (Equiv.addRight c)⁻¹ ∈
      omega (Equiv.addRight (1 : ZMod n)) := by
  refine mem_omega.2 (Or.inl ?_)
  ext x
  simp only [Perm.inv_def, addRight_symm, Perm.coe_mul, coe_addRight, Function.comp_apply]
  ring

omit [NeZero n] in
theorem mem_autSub_ref (c : ZMod n) :
    (Equiv.neg (ZMod n)).trans (Equiv.addRight c) * Equiv.addRight 1 *
        ((Equiv.neg (ZMod n)).trans (Equiv.addRight c))⁻¹ ∈
      omega (Equiv.addRight (1 : ZMod n)) := by
  refine mem_omega.2 (Or.inr ?_)
  ext x
  simp only [Perm.inv_def, symm_trans, addRight_symm, neg_symm, Perm.coe_mul, coe_trans,
    coe_addRight, Equiv.neg_apply, Function.comp_apply, neg_add_rev, neg_neg]
  ring

/-- If `s₀, Us₀, U²s₀` are aligned, the whole orbit `{Uʲ s₀}` is (`U` of finite order). -/
theorem collinear_range (hc : Collinear k {s₀, U s₀, U (U s₀)}) (hn : orderOf U = n) :
    Collinear k (Set.range fun j : ℤ => (U ^ j) s₀) := by
  by_cases h : s₀ = U s₀
  · have hm : ∀ m : ℕ, (U ^ m) s₀ = s₀ := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', aff_mul_apply, ih, ← h]
    refine (collinear_singleton k s₀).subset ?_
    rintro _ ⟨j, rfl⟩
    beta_reduce
    rw [zpow_eq_pow_val hn, hm]
    rfl
  · have h2 : U (U s₀) ∈ line[k, s₀, U s₀] :=
      hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h
    have hle : (line[k, s₀, U s₀]).map U.toAffineMap ≤ line[k, s₀, U s₀] := by
      rw [AffineSubspace.map_span, Set.image_pair, affineSpan_le, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨right_mem_affineSpan_pair k _ _, h2⟩
    have hL : ∀ x ∈ line[k, s₀, U s₀], U x ∈ line[k, s₀, U s₀] := fun x hx =>
      hle (AffineSubspace.mem_map.2 ⟨x, hx, rfl⟩)
    have hm : ∀ m : ℕ, (U ^ m) s₀ ∈ line[k, s₀, U s₀] := fun m => by
      induction m with
      | zero => exact left_mem_affineSpan_pair k _ _
      | succ m ih => rw [pow_succ', aff_mul_apply]; exact hL _ ih
    refine Folder78Programme.collinear_of_subset_line (a := s₀) (b := U s₀) ?_
    rintro _ ⟨j, rfl⟩
    beta_reduce
    rw [zpow_eq_pow_val hn]
    exact hm _

end Core

/-! ## The data `(Γ, ω, S)` and conditions (6)–(9) (pp. 13–14) -/

section Conditions

variable {n : ℕ} [NeZero n] {u σ : P ≃ᵃ[k] P} {s₀ : P}

/-- **Pages 13–14, (6)–(9).** The data a) `Γ ⊂ Aff(E)`, b) `ω = {u, u⁻¹} ⊂ Γ`, c) an orbit
`S ∈ Γ\E` recover a regular polygon when (6) `Γ⁰ = ⟨u⟩` has index `2` in `Γ`, split by a
`σ ∈ Γ` with `σ² = 1` inverting `u`, (7) `Γ⁰` is finite (of order `n`), (8) `S = Γ⁰ s₀` is a
torsor under `Γ⁰` and (9) `S` is not contained in a line: then for a suitable `s₀ ∈ S` the
vertices `s_j = uʲ s₀`, `j ∈ ℤ/n`, with `ω`, form a regular `n`-gon whose vertex set is `S`,
and `Γ` is exactly its group of automorphisms (`affGroup`). In the plane, (8) is a consequence
of (7) and (9) (an element of `Γ⁰` fixing `s₀` fixes `S`, which spans `E`). -/
@[montpellier "78, 14"]
theorem page14 (hV : Module.finrank k V = 2) (Γ : Subgroup (P ≃ᵃ[k] P)) (huΓ : u ∈ Γ)
    (hσΓ : σ ∈ Γ) (h6 : ∀ g ∈ Γ, g ∈ Subgroup.zpowers u ∨ σ * g ∈ Subgroup.zpowers u)
    (hσσ : σ * σ = 1) (hσu : σ * u * σ⁻¹ = u⁻¹) (h7 : orderOf u = n)
    (_h8 : ∀ j : ℤ, (u ^ j) s₀ = s₀ → u ^ j = 1)
    (h9 : ¬ Collinear k (Set.range fun j : ℤ => (u ^ j) s₀))
    (hc : ∀ g ∈ Γ, ∀ j : ℤ, ∃ m : ℤ, g ((u ^ j) s₀) = (u ^ m) s₀) :
    IsRegular k (vtx u s₀ n) (Equiv.addRight 1) ∧
      Set.range (vtx u s₀ n) = Set.range (fun j : ℤ => (u ^ j) s₀) ∧
      Γ = Folder78Psi.affGroup k (vtx u s₀ n) (Equiv.addRight 1) := by
  obtain ⟨m, hm⟩ := hc σ hσΓ 0
  have hm' : σ s₀ = (u ^ m) s₀ := by simpa using hm
  set A := u ^ (-m) * σ with hAdef
  have hA : A * u * A⁻¹ = u⁻¹ := by
    rw [hAdef, show u ^ (-m) * σ * u * (u ^ (-m) * σ)⁻¹ = u ^ (-m) * (σ * u * σ⁻¹) * u ^ m by
      group, hσu]
    group
  have hAs : A s₀ = s₀ := by
    rw [hAdef, aff_mul_apply, hm', ← aff_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
    rfl
  have hnc : ¬ Collinear k {s₀, u s₀, u (u s₀)} := fun h => h9 (collinear_range h h7)
  obtain ⟨hP, -, -, hAv⟩ := isRegular hV hA hAs hnc h7
  have hAΓ : A ∈ Γ := Γ.mul_mem (Γ.zpow_mem huΓ _) hσΓ
  refine ⟨hP, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, by beta_reduce; rw [zpow_natCast]; rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(j : ZMod n), by rw [vtx, ← zpow_eq_pow_val h7]⟩
  · ext a
    constructor
    · intro ha
      have key : ∃ c : ℤ, a = u ^ c ∨ a = u ^ c * A := by
        rcases h6 a ha with h | h
        · obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.1 h
          exact ⟨c, Or.inl hc.symm⟩
        · obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.1 h
          have e1 : a = σ⁻¹ * u ^ c := by rw [hc]; group
          have e2 : σ⁻¹ = u ^ m * A := by
            rw [inv_eq_of_mul_eq_one_right hσσ, hAdef]
            group
          refine ⟨m + -c, Or.inr ?_⟩
          rw [e1, e2, mul_assoc, Folder78Psi.conj_zpow_of_inv hA c, ← mul_assoc, ← zpow_add]
      obtain ⟨c, rfl | rfl⟩ := key
      · refine ⟨Equiv.addRight (c : ZMod n), mem_autSub_rot _, fun j => ?_⟩
        rw [zpow_eq_pow_val h7, pow_val_apply_vtx h7, coe_addRight, add_comm]
      · refine ⟨(Equiv.neg (ZMod n)).trans (Equiv.addRight (c : ZMod n)), mem_autSub_ref _,
          fun j => ?_⟩
        rw [aff_mul_apply, hAv, zpow_eq_pow_val h7, pow_val_apply_vtx h7]
        simp only [trans_apply, Equiv.neg_apply, coe_addRight]
        rw [add_comm]
    · rintro ⟨g, hg, hag⟩
      rcases eq_of_induces hV hA hAs hnc h7 hg hag with rfl | rfl
      · exact Γ.pow_mem huΓ _
      · exact Γ.mul_mem (Γ.pow_mem huΓ _) hAΓ

end Conditions

/-! ## Pinned regular polygons and representations of `D_n` (pp. 16, 24) -/

section Dihedral

open DihedralGroup

variable {n : ℕ} {s₀ : P} (ψ : DihedralGroup n →* (P ≃ᵃ[k] P))

theorem conj_ψ : ψ (sr 0) * ψ (r 1) * (ψ (sr 0))⁻¹ = (ψ (r 1))⁻¹ := by
  rw [← map_mul, ← map_inv, ← map_mul, ← map_inv, sr_mul_r, inv_sr, sr_mul_sr, inv_r, zero_add,
    zero_sub]

/-- **Page 16, Prop 2** (from the pair to the polygon). For `φ : D_n → Aff(E)` faithful and
`s₀ ∈ E` with `σ s₀ = s₀` and `s₀, us₀, u²s₀` not aligned (`σ = sr 0`, `u = r 1`), the vertices
`s_j = uʲ s₀`, `j ∈ ℤ/n`, form a regular `n`-gon (so `n ≥ 3`), pinned at `s₀`, on which `u` and
`σ` act as `j ↦ j + 1` and `j ↦ −j`; it is unimodular iff `u` is. -/
@[montpellier "78, 16"]
theorem prop2 [NeZero n] (hV : Module.finrank k V = 2) (hψ : Function.Injective ψ)
    (hs : ψ (sr 0) s₀ = s₀) (hnc : ¬ Collinear k {s₀, ψ (r 1) s₀, ψ (r 1) (ψ (r 1) s₀)}) :
    IsRegular k (vtx (ψ (r 1)) s₀ n) (Equiv.addRight 1) ∧ 3 ≤ n ∧
      vtx (ψ (r 1)) s₀ n 0 = s₀ ∧
      (∀ j, ψ (r 1) (vtx (ψ (r 1)) s₀ n j) = vtx (ψ (r 1)) s₀ n (j + 1)) ∧
      (∀ j, ψ (sr 0) (vtx (ψ (r 1)) s₀ n j) = vtx (ψ (r 1)) s₀ n (-j)) ∧
      (IsUnimodular k (vtx (ψ (r 1)) s₀ n) (Equiv.addRight 1) ↔
        LinearMap.det ((ψ (r 1)).linear : V →ₗ[k] V) = 1) := by
  have hn : orderOf (ψ (r 1)) = n := by rw [orderOf_injective ψ hψ, orderOf_r_one]
  obtain ⟨hP, h3, hU, hA⟩ := isRegular hV (conj_ψ ψ) hs hnc hn
  refine ⟨hP, h3, vtx_zero, hU, hA, fun h => h _ hU, fun h a ha => ?_⟩
  rw [eq_of_vtx hV hnc hn h3 (a := a) (b := ψ (r 1)) fun j => by rw [ha, hU]; rfl]
  exact h

/-- **Page 16, Prop 2** (from the polygon to the pair). A regular `n`-gon pinned at a vertex `s`
gives a faithful `φ : D_n → Aff(E)` with `σ s = s`, `u` extending the rotation of the polygon
(so `s, us, u²s` not aligned), and the polygon is unimodular iff `u` is. -/
@[montpellier "78, 16"]
theorem prop2_converse {S : Type*} [Finite S] {φ : S → P} {u : Perm S} (hP : IsRegular k φ u)
    (s : S) : ∃ ψ : DihedralGroup (Nat.card S) →* (P ≃ᵃ[k] P), Function.Injective ψ ∧
      ψ (sr 0) (φ s) = φ s ∧ (∀ t, ψ (r 1) (φ t) = φ (u t)) ∧
      ¬ Collinear k {φ s, ψ (r 1) (φ s), ψ (r 1) (ψ (r 1) (φ s))} ∧
      (IsUnimodular k φ u ↔ LinearMap.det ((ψ (r 1)).linear : V →ₗ[k] V) = 1) := by
  obtain ⟨σ, hσs, hσu, hσσ⟩ := exists_reflection hP.circular s
  set e := Folder78Psi.autEquiv hP.circular hP.two hσs hσu hσσ
  set f := Folder78Psi.affEquiv hP
  set ψ : DihedralGroup (Nat.card S) →* (P ≃ᵃ[k] P) :=
    (Folder78Psi.affGroup k φ u).subtype.comp (f.symm.toMonoidHom.comp e.toMonoidHom)
  have hval : ∀ x : DihedralGroup (Nat.card S), ∀ t, ψ x (φ t) = φ ((e x).val t) := fun x t => by
    have := Folder78Psi.toAut_spec hP.injective (f.symm (e x)) t
    rwa [show Folder78Psi.toAut hP.injective (f.symm (e x)) = e x from f.apply_symm_apply _]
      at this
  have hr : ∀ t, ψ (r 1) (φ t) = φ (u t) := fun t => by
    rw [hval, show (r 1 : DihedralGroup (Nat.card S)) = r ((1 : ℤ) : ZMod _) by simp,
      Folder78Psi.autEquiv_r, zpow_one]
  have hσ : ψ (sr 0) (φ s) = φ s := by
    rw [hval, show (sr 0 : DihedralGroup (Nat.card S)) = sr ((0 : ℤ) : ZMod _) by simp,
      Folder78Psi.autEquiv_sr, zpow_zero, mul_one, hσs]
  refine ⟨ψ, Subtype.val_injective.comp (f.symm.injective.comp e.injective), hσ, hr, ?_, ?_⟩
  · rw [hr, hr]
    exact hP.not_collinear s
  · refine ⟨fun h => h _ hr, fun h a ha => ?_⟩
    obtain ⟨b, -, hb⟩ := hP.extends_unique u (mem_omega.2 (Or.inl (by group)))
    rw [hb a ha, ← hb (ψ (r 1)) hr]
    exact h

/-- **Page 24, Cor 2** (with Prop 4 (b), (c), p. 22). For `φ : D_n → Aff(E)`, not necessarily
faithful, and `s₀` with `σ s₀ = s₀` and `s₀, us₀, u²s₀` not aligned, the order `n'` of `u` in
`Aff(E)` divides `n`, `n' ≥ 3`, and `(φ', s₀)` defines a pinned regular `n'`-gon: the
vertices `s_j = uʲ s₀`, `j ∈ ℤ/n'`, on which `u` and `σ` act as `j ↦ j + 1`, `j ↦ −j`. -/
@[montpellier "78, 24"]
theorem cor2 [NeZero n] (hV : Module.finrank k V = 2) (hs : ψ (sr 0) s₀ = s₀)
    (hnc : ¬ Collinear k {s₀, ψ (r 1) s₀, ψ (r 1) (ψ (r 1) s₀)}) :
    orderOf (ψ (r 1)) ∣ n ∧ 3 ≤ orderOf (ψ (r 1)) ∧
      IsRegular k (vtx (ψ (r 1)) s₀ (orderOf (ψ (r 1)))) (Equiv.addRight 1) ∧
      (∀ j, ψ (r 1) (vtx (ψ (r 1)) s₀ _ j) = vtx (ψ (r 1)) s₀ (orderOf (ψ (r 1))) (j + 1)) ∧
      ∀ j, ψ (sr 0) (vtx (ψ (r 1)) s₀ _ j) = vtx (ψ (r 1)) s₀ (orderOf (ψ (r 1))) (-j) := by
  have hd : orderOf (ψ (r 1)) ∣ n :=
    orderOf_dvd_of_pow_eq_one (by rw [← map_pow, r_one_pow_n, map_one])
  have : NeZero (orderOf (ψ (r 1))) :=
    ⟨(Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne n))).ne'⟩
  obtain ⟨hP, h3, hU, hA⟩ := isRegular hV (conj_ψ ψ) hs hnc rfl
  exact ⟨hd, h3, hP, hU, hA⟩

end Dihedral

/-! ## Triangles and parallelograms (p. 52) -/

section Model

/-- A regular polygon is carried to a regular polygon by an affine isomorphism. -/
theorem IsRegular.map {S V' P' : Type*} [AddCommGroup V'] [Module k V'] [AddTorsor V' P']
    {φ : S → P} {u : Perm S} (hP : IsRegular k φ u) (e : P ≃ᵃ[k] P') :
    IsRegular k (e ∘ φ) u := by
  refine ⟨e.linear.finrank_eq ▸ hP.plane, e.injective.comp hP.injective, hP.circular, hP.two,
    fun g hg => ?_⟩
  obtain ⟨a, ha, huniq⟩ := hP.extends_unique g hg
  refine ⟨(e.symm.trans a).trans e, fun s => ?_, fun b hb => ?_⟩
  · simp only [Function.comp_apply, AffineEquiv.trans_apply, AffineEquiv.symm_apply_apply, ha]
  · have : (e.trans b).trans e.symm = a := huniq _ fun s => by
      simp only [AffineEquiv.trans_apply]
      rw [← Function.comp_apply (f := e) (g := φ), hb, Function.comp_apply,
        AffineEquiv.symm_apply_apply]
    ext x
    rw [← this]
    simp only [AffineEquiv.trans_apply, AffineEquiv.apply_symm_apply]

theorem h22 : (-1 : k) * 0 = 0 ∧ (0 : k) * (0 + 2) = 0 := ⟨by ring, by ring⟩

theorem h22' : (0 : k) * 0 = 0 ∧ (0 : k) * (0 + 2) = 0 := ⟨by ring, by ring⟩

variable (k) in
/-- `u = σ₀σ₁ : (x, y) ↦ (1 − y + αx, x)` on `k²` (type `(α, 0)`). -/
noncomputable def Umod (α : k) (h : α * 0 = 0 ∧ (0 : k) * (0 + 2) = 0) : (k × k) ≃ᵃ[k] (k × k) :=
  σ0Equiv α 0 h * σ1Equiv

theorem Umod_apply (α : k) (h : α * 0 = 0 ∧ (0 : k) * (0 + 2) = 0) (q : k × k) :
    Umod k α h q = (1 - q.2 + α * q.1, q.1) := by
  rw [Umod, aff_mul_apply, σ0Equiv_apply, σ1Equiv_apply]
  simp only [Folder78Polygons.σ0, Folder78Polygons.σ1, add_zero, one_mul]

theorem conj_Umod (α : k) (h : α * 0 = 0 ∧ (0 : k) * (0 + 2) = 0) :
    σ1Equiv * Umod k α h * σ1Equiv⁻¹ = (Umod k α h)⁻¹ := by
  obtain ⟨hr, -⟩ := universal α 0 h
  rw [Umod, hr.inv_u]
  group

theorem not_collinear_model (x : k) :
    ¬ Collinear k {((0 : k), (0 : k)), ((1 : k), (0 : k)), (x, (1 : k))} := by
  rw [collinear_iff_of_mem (p₀ := ((0 : k), (0 : k))) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨r1, h1⟩ := hv ((1 : k), (0 : k)) (by simp)
  obtain ⟨r2, h2⟩ := hv (x, (1 : k)) (by simp)
  have e1 : (1 : k) = r1 * v.1 := by simpa using congrArg Prod.fst h1
  have e2 : (0 : k) = r1 * v.2 := by simpa using congrArg Prod.snd h1
  have e3 : (1 : k) = r2 * v.2 := by simpa using congrArg Prod.snd h2
  have hr1 : r1 ≠ 0 := fun h => by rw [h, zero_mul] at e1; exact one_ne_zero e1
  have hv2 : v.2 = 0 := (mul_eq_zero.1 e2.symm).resolve_left hr1
  rw [hv2, mul_zero] at e3
  exact one_ne_zero e3

theorem finrank_k2 : Module.finrank k (k × k) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

/-- **Page 52.** Every triangle `a, b, c` (not aligned) of an affine plane is a regular polygon
(of type `α = −1`). -/
@[montpellier "78, 52"]
theorem triangle_isRegular (hV : Module.finrank k V = 2) {a b c : P}
    (h : ¬ Collinear k {a, b, c}) :
    ∃ φ : ZMod 3 → P, IsRegular k φ (Equiv.addRight 1) ∧ φ 0 = a ∧ φ 1 = b ∧ φ 2 = c := by
  set U := Umod k (-1) h22
  have hU : ∀ q, U q = (1 - q.2 - q.1, q.1) := fun q => by
    rw [Umod_apply]
    refine Prod.ext ?_ rfl
    simp only
    ring
  have hn : orderOf U = 3 := by
    refine orderOf_eq_prime (AffineEquiv.ext fun q => ?_) fun h1 => ?_
    · rw [pow_succ, pow_succ, pow_one, aff_mul_apply, aff_mul_apply, hU, hU, hU,
        AffineEquiv.one_def, AffineEquiv.refl_apply]
      ext <;> simp only <;> ring
    · have := congrArg (fun f : (k × k) ≃ᵃ[k] (k × k) => (f (0, 0)).1) h1
      simp only [hU, AffineEquiv.one_def, AffineEquiv.refl_apply] at this
      norm_num at this
  have hnc : ¬ Collinear k {((0 : k), (0 : k)), U (0, 0), U (U (0, 0))} := by
    rw [hU, hU]
    simpa using not_collinear_model (0 : k)
  obtain ⟨hP, -, -, -⟩ := isRegular finrank_k2 (conj_Umod (-1) h22) rfl hnc hn
  set e := frameEquiv hV (frame_of' h)
  obtain ⟨e0, e1, e2⟩ := frameEquiv_frame hV (frame_of' h)
  refine ⟨e.symm ∘ vtx U ((0 : k), (0 : k)) 3, IsRegular.map hP e.symm, ?_, ?_, ?_⟩ <;>
    simp only [Function.comp_apply, AffineEquiv.symm_apply_eq]
  · rw [e0]; rfl
  · rw [e1, vtx, show (1 : ZMod 3).val = 1 from rfl, pow_one, hU]; norm_num
  · rw [e2, vtx, show (2 : ZMod 3).val = 2 from rfl, pow_two, aff_mul_apply, hU, hU]; norm_num

/-- **Page 52.** Every parallelogram `a, b, (b − a) + d, d` (`a, b, d` not aligned) of an affine
plane is a regular polygon (of type `α = 0`). -/
@[montpellier "78, 52"]
theorem parallelogram_isRegular (hV : Module.finrank k V = 2) {a b d : P}
    (h : ¬ Collinear k {a, b, d}) :
    ∃ φ : ZMod 4 → P, IsRegular k φ (Equiv.addRight 1) ∧ φ 0 = a ∧ φ 1 = b ∧
      φ 2 = (b -ᵥ a) +ᵥ d ∧ φ 3 = d := by
  set U := Umod k 0 h22'
  have hU : ∀ q, U q = (1 - q.2, q.1) := fun q => by
    rw [Umod_apply]
    refine Prod.ext ?_ rfl
    simp only
    ring
  have hn : orderOf U = 4 := by
    refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun h1 => ?_) (AffineEquiv.ext fun q => ?_)
    · have := congrArg (fun f : (k × k) ≃ᵃ[k] (k × k) => (f (0, 0)).2) h1
      simp only [pow_one, pow_two, aff_mul_apply, hU, AffineEquiv.one_def,
        AffineEquiv.refl_apply] at this
      norm_num at this
    · rw [show 2 ^ (1 + 1) = 1 + 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_succ, pow_one,
        aff_mul_apply, aff_mul_apply, aff_mul_apply, hU, hU, hU, hU, AffineEquiv.one_def,
        AffineEquiv.refl_apply]
      ext <;> simp only <;> ring
  have hnc : ¬ Collinear k {((0 : k), (0 : k)), U (0, 0), U (U (0, 0))} := by
    rw [hU, hU]
    simpa using not_collinear_model (1 : k)
  obtain ⟨hP, -, -, -⟩ := isRegular finrank_k2 (conj_Umod 0 h22') rfl hnc hn
  set e := frameEquiv hV (frame_of' h)
  obtain ⟨e0, e1, e2⟩ := frameEquiv_frame hV (frame_of' h)
  have ec : e ((b -ᵥ a) +ᵥ d) = (1, 1) := by
    rw [AffineEquiv.map_vadd, show e.linear (b -ᵥ a) = e b -ᵥ e a from
      e.toAffineMap.linear_apply_vsub b a, e0, e1, e2]
    ext <;> simp
  refine ⟨e.symm ∘ vtx U ((0 : k), (0 : k)) 4, IsRegular.map hP e.symm, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Function.comp_apply, AffineEquiv.symm_apply_eq]
  · rw [e0]; rfl
  · rw [e1, vtx, show (1 : ZMod 4).val = 1 from rfl, pow_one, hU]; norm_num
  · rw [ec, vtx, show (2 : ZMod 4).val = 2 from rfl, pow_two, aff_mul_apply, hU, hU]; norm_num
  · rw [e2, vtx, show (3 : ZMod 4).val = 3 from rfl, pow_succ, pow_two, aff_mul_apply,
      aff_mul_apply, hU, hU, hU]
    norm_num

/-! ## The square in characteristic `2` (p. 3, p. 86) -/

/-- **Page 3.** Unimodularity is not equivalent to « `σ_a` is an (affine) reflection » for the
square over `𝔽₂`. The square `(0,0), (1,0), (1,1), (0,1)` of `𝔽₂²` is a regular polygon and is
unimodular, since every determinant is `1` in `𝔽₂`. Yet every affinity extending the symmetry in
the side `{s₀, s₁}` (`s₀ ↔ s₁`, `s₃ ↔ s₂`) has no fixed point, so it is not a reflection
(`Folder78Programme.IsReflection`). This is the case `p = 2`, `α = 0` of (iv''') on p. 86. -/
@[montpellier "78, 3"]
theorem page3_char_two :
    ∃ φ : ZMod 4 → ZMod 2 × ZMod 2, IsRegular (ZMod 2) φ (Equiv.addRight 1) ∧
      IsUnimodular (ZMod 2) φ (Equiv.addRight 1) ∧
      ∀ σa : (ZMod 2 × ZMod 2) ≃ᵃ[ZMod 2] (ZMod 2 × ZMod 2), σa (φ 0) = φ 1 → σa (φ 1) = φ 0 →
        σa (φ 2) = φ 3 → σa (φ 3) = φ 2 →
        (∀ x, σa x ≠ x) ∧ ¬ Folder78Programme.IsReflection σa := by
  have hV : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hnc : ¬ Collinear (ZMod 2) ({(0, 0), (1, 0), (0, 1)} : Set (ZMod 2 × ZMod 2)) := by
    rw [collinear_iff_of_mem (p₀ := ((0, 0) : ZMod 2 × ZMod 2)) (Set.mem_insert _ _)]
    rintro ⟨v, hv⟩
    obtain ⟨r1, h1⟩ := hv (1, 0) (by simp)
    obtain ⟨r2, h2⟩ := hv (0, 1) (by simp)
    revert h1 h2 r1 r2 v
    decide
  obtain ⟨φ, hP, h0, h1, h2, h3⟩ := parallelogram_isRegular hV hnc
  refine ⟨φ, hP, fun a _ => ?_, fun σa e0 e1 e2 e3 => ?_⟩
  · have hu := LinearEquiv.isUnit_det' a.linear
    generalize LinearMap.det (a.linear : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] _) = d at hu ⊢
    fin_cases d
    · exact absurd hu not_isUnit_zero
    · rfl
  · have hfix : ∀ x, σa x ≠ x := by
      intro x
      have hx : x = φ 0 ∨ x = φ 1 ∨ x = φ 2 ∨ x = φ 3 := by
        rw [h0, h1, h2, h3]
        revert x
        decide
      rcases hx with rfl | rfl | rfl | rfl
      · rw [e0, h0, h1]; decide
      · rw [e1, h0, h1]; decide
      · rw [e2, h2, h3]; decide
      · rw [e3, h2, h3]; decide
    refine ⟨hfix, fun ⟨p, v, _, hp⟩ => hfix p ((hp p).2 ⟨0, by rw [zero_smul, zero_vadd]⟩)⟩

end Model

end Grothendieck.Folder78Pinned
