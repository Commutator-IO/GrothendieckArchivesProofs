/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder148FourPoints
public import TauCeti.Data.List.CommonPrefix
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import Grothendieck.Attr

/-!
# Folder 140-3, page 94: `Autext_lac(Π_{0,4})`

Page 94 lists the forms under which one group has been met so far. Two of them are
`𝒯′_{0,4} ≃ Autext_lac(Π_{0,4})′`, 2), the exterior automorphisms of `Π_{0,4}` that respect the
structure « à lacets », fix the class of one of the four loops and permute the three others, and
`GL(2, ℤ)/{±1}`, 10), which is on page 95, where it is written `GL(2, ℤ)′ ≃ GP(1, ℤ)`, and is also
the group `𝒯_{1,1}/{±1}` of 8).

This file proves the isomorphism of these two groups, and that all the exterior automorphisms « à
lacets » of `Π_{0,4}` come from `Aut(Π_{1,1})`. The Teichmüller group `𝒯′_{0,4}` is not formalised.
As in `Folder148FourPoints`, the automorphisms may reverse the orientation.

The theorem on `Π_{0,4}` is close to that of Artin (1925) on the automorphisms of a free group
given by braids: an automorphism of the free group on `l₀, l₁, l₂` that permutes the conjugacy
classes of the generators and fixes `l₀l₁l₂` is a product of the moves
`(l₀, l₁) ↦ (l₀l₁l₀⁻¹, l₀)`, `(l₁, l₂) ↦ (l₁l₂l₁⁻¹, l₁)` and of their inverses. We prove it by the
usual reduction of the lengths; the two moves come from the automorphisms `y ↦ xy` and `x ↦ xy⁻¹` of
`Π_{1,1}`. We have found this argument on no page.

## Main results

* `exists_shorter`: the reduction of the lengths;
* `mem_range_act`: every automorphism of `Π_{0,4}` « à lacets » comes from `Aut(Π_{1,1})`;
* `autLac4`, `t04Equiv`: `T04 ≃* Autext_lac(Π_{0,4})`;
* `stab`, `stabEquiv`: the subgroup that fixes the class of a loop, isomorphic to `PGL(2, ℤ)`.

## References

* A. Grothendieck, cote 140-3, pp. 94, 95; `docs/review/folder-140-inventory.md`
* E. Artin, *Theorie der Zöpfe*, Abh. Math. Sem. Univ. Hamburg 4 (1925), 47–72
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_3FourPoints

open Equiv Folder140_2 Folder140_2AffinePlane Folder140_4PuncturedTorus Folder148FourPoints
open FreeGroup (norm)
open Folder140_1GammaTwo
open Folder140_2DiscreteLac (F autMk autMk_of)
open scoped MatrixGroups

/-! ## The common beginning of two elements -/

/-- The length of the common beginning of two elements of the free group. -/
def canc (g h : F3) : ℕ := g.toWord.commonPrefixLength h.toWord

lemma norm_canc (g h : F3) : norm (g⁻¹ * h) + 2 * canc g h = norm g + norm h :=
  FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength g h

lemma canc_comm (g h : F3) : canc g h = canc h g := List.commonPrefixLength_comm _ _

lemma canc_ultra (g h k : F3) : min (canc g h) (canc h k) ≤ canc g k :=
  List.min_commonPrefixLength_le _ _ _

/-! ## The conjugates of the generators -/

/-- `v` is the reduced word `A x A⁻¹`, `x` the generator `t`. -/
def Red (v A : F3) (t : Fin 3) : Prop := v = A * .of t * A⁻¹ ∧ norm v = 2 * norm A + 1

/-- Every conjugate of a generator has a reduced form. -/
lemma exists_red (g : F3) (t : Fin 3) : ∃ A, Red (g * .of t * g⁻¹) A t := by
  induction hn : norm g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    subst hn
    have hx : norm (FreeGroup.of t) = 1 := FreeGroup.norm_of t
    have hx' : norm (FreeGroup.of t)⁻¹ = 1 := FreeGroup.norm_inv_eq.trans hx
    have hg : norm g⁻¹ = norm g := FreeGroup.norm_inv_eq
    by_cases h1 : norm (g * .of t) < norm g
    · have h := ih _ h1 _ rfl
      rwa [show g * .of t * .of t * (g * .of t)⁻¹ = g * .of t * g⁻¹ by group] at h
    by_cases h2 : norm (g * (FreeGroup.of t)⁻¹) < norm g
    · have h := ih _ h2 _ rfl
      rwa [show g * (FreeGroup.of t)⁻¹ * .of t * (g * (FreeGroup.of t)⁻¹)⁻¹ = g * .of t * g⁻¹ by
        group] at h
    refine ⟨g, rfl, ?_⟩
    have e1 := norm_canc g⁻¹ (.of t)
    have e2 := norm_canc g⁻¹ (.of t)⁻¹
    have e3 := norm_canc (g * .of t)⁻¹ (.of t)⁻¹
    have e4 := norm_canc (g * .of t)⁻¹ g⁻¹
    have e5 := canc_ultra g⁻¹ (g * .of t)⁻¹ (.of t)⁻¹
    rw [canc_comm g⁻¹] at e5
    rw [inv_inv] at e1 e2 e3 e4
    rw [mul_inv_cancel_right] at e3
    have e6 : norm (g * .of t)⁻¹ = norm (g * .of t) := FreeGroup.norm_inv_eq
    omega

lemma Red.canc_left {v A t} (h : Red v A t) : norm A ≤ canc v A := by
  have h1 := norm_canc v A
  rw [show v⁻¹ * A = A * (FreeGroup.of t)⁻¹ by rw [h.1]; group] at h1
  have h2 := FreeGroup.norm_mul_le A (FreeGroup.of t)⁻¹
  rw [FreeGroup.norm_inv_eq, FreeGroup.norm_of] at h2
  have := h.2
  omega

lemma Red.canc_inv {v A t} (h : Red v A t) : norm A ≤ canc v⁻¹ A := by
  have h1 := norm_canc v⁻¹ A
  rw [show v⁻¹⁻¹ * A = A * FreeGroup.of t by rw [h.1]; group, FreeGroup.norm_inv_eq] at h1
  have h2 := FreeGroup.norm_mul_le A (FreeGroup.of t)
  rw [FreeGroup.norm_of] at h2
  have := h.2
  omega

/-- The conjugate of `v` by `w` is shorter when `w` begins as `v` up to the generator. -/
lemma Red.shorter {v A t} (h : Red v A t) {w : F3} {b : ℕ} (hw : norm w = 2 * b + 1)
    (hb : b < norm A) (hc : b < canc w v ∨ b < canc w v⁻¹) : norm (w⁻¹ * v * w) < norm v := by
  have h1 : b < canc w A := by
    rcases hc with hc | hc
    · have := canc_ultra w v A
      have := h.canc_left
      omega
    · have := canc_ultra w v⁻¹ A
      have := h.canc_inv
      omega
  have h2 := norm_canc w A
  have h3 : w⁻¹ * v * w = w⁻¹ * A * .of t * (w⁻¹ * A)⁻¹ := by rw [h.1]; group
  have h4 := FreeGroup.norm_mul_le (w⁻¹ * A * .of t) (w⁻¹ * A)⁻¹
  have h5 := FreeGroup.norm_mul_le (w⁻¹ * A) (.of t)
  rw [FreeGroup.norm_of] at h5
  rw [FreeGroup.norm_inv_eq] at h4
  have := h.2
  rw [h3]
  omega

/-- If neither of two conjugates of generators shortens the other, their product cancels at most
the conjugating elements. -/
lemma canc_le {v A s w B t} (h : Red v A s) (h' : Red w B t)
    (h1 : norm w ≤ norm (v * w * v⁻¹)) (h2 : norm v ≤ norm (w⁻¹ * v * w)) :
    canc v⁻¹ w ≤ norm A ∧ canc v⁻¹ w ≤ norm B := by
  have hv : norm v⁻¹ = 2 * norm A + 1 := FreeGroup.norm_inv_eq.trans h.2
  rcases lt_trichotomy (norm A) (norm B) with hl | he | hl
  · have : canc v⁻¹ w ≤ norm A := by
      by_contra! hc
      have h3 := h'.shorter hv hl (.inl hc)
      rw [inv_inv] at h3
      omega
    omega
  · suffices canc v⁻¹ w ≤ norm A by omega
    by_contra! hc
    have a1 := h.canc_inv
    have a2 := h'.canc_left
    have a3 := canc_ultra A v⁻¹ w
    have a4 := canc_ultra A w B
    rw [canc_comm A] at a3
    have a5 := norm_canc A B
    have hAB : A = B := by
      have : norm (A⁻¹ * B) = 0 := by omega
      exact inv_mul_eq_one.1 (FreeGroup.norm_eq_zero.1 this)
    subst hAB
    have b1 := norm_canc v⁻¹ (A * (FreeGroup.of s)⁻¹)
    rw [show v⁻¹⁻¹ * (A * (FreeGroup.of s)⁻¹) = A by rw [h.1]; group] at b1
    have b2 := norm_canc w (A * .of t)
    rw [show w⁻¹ * (A * .of t) = A by rw [h'.1]; group] at b2
    have b3 := canc_ultra (A * (FreeGroup.of s)⁻¹) v⁻¹ w
    have b4 := canc_ultra (A * (FreeGroup.of s)⁻¹) w (A * .of t)
    rw [canc_comm _ v⁻¹] at b3
    have b5 := norm_canc (A * (FreeGroup.of s)⁻¹) (A * .of t)
    have b6 := FreeGroup.norm_mul_le A (FreeGroup.of s)⁻¹
    have b7 := FreeGroup.norm_mul_le A (FreeGroup.of t)
    rw [FreeGroup.norm_inv_eq, FreeGroup.norm_of] at b6
    rw [FreeGroup.norm_of] at b7
    have := h'.2
    have b8 : norm ((A * (FreeGroup.of s)⁻¹)⁻¹ * (A * .of t)) = 0 := by omega
    rw [FreeGroup.norm_eq_zero, inv_mul_eq_one, mul_right_inj] at b8
    have b9 : ∀ s t : Fin 3, (FreeGroup.of s)⁻¹ ≠ .of t := by decide
    exact b9 s t b8
  · have : canc v⁻¹ w ≤ norm B := by
      by_contra! hc
      rw [canc_comm] at hc
      have h3 := h.shorter h'.2 hl (.inr hc)
      omega
    omega

/-- The reduction of the lengths: three conjugates of generators with product `l₀l₁l₂` are
`l₀`, `l₁`, `l₂`, or one of the four moves shortens one of them. -/
theorem exists_shorter {v : Fin 3 → F3} (h : ∀ i, ∃ g t, v i = g * .of t * g⁻¹)
    (hp : v 0 * v 1 * v 2 = u0 * u1 * u2) :
    (∀ i, v i = .of i) ∨ norm (v 0 * v 1 * (v 0)⁻¹) < norm (v 1) ∨
      norm ((v 1)⁻¹ * v 0 * v 1) < norm (v 0) ∨ norm (v 1 * v 2 * (v 1)⁻¹) < norm (v 2) ∨
      norm ((v 2)⁻¹ * v 1 * v 2) < norm (v 1) := by
  have h' : ∀ i, ∃ A t, Red (v i) A t := fun i => by
    obtain ⟨g, t, hg⟩ := h i
    obtain ⟨A, hA⟩ := exists_red g t
    exact ⟨A, t, hg ▸ hA⟩
  choose A t hA using h'
  by_contra! hc
  obtain ⟨hne, c1, c2, c3, c4⟩ := hc
  obtain ⟨d1, d2⟩ := canc_le (hA 0) (hA 1) c1 c2
  obtain ⟨d3, d4⟩ := canc_le (hA 1) (hA 2) c3 c4
  have e1 := norm_canc (v 0)⁻¹ (v 1)
  have e2 := norm_canc (v 1)⁻¹ (v 2)
  have n0 := (hA 0).2
  have n1 := (hA 1).2
  have n2 := (hA 2).2
  -- the beginning of `(v₀v₁)⁻¹` is that of `v₁⁻¹`
  have e3 := norm_canc (v 1)⁻¹ (v 0 * v 1)⁻¹
  have e4 := canc_ultra (v 1)⁻¹ (v 0 * v 1)⁻¹ (v 2)
  have e5 := norm_canc (v 0 * v 1)⁻¹ (v 2)
  have e6 : norm (v 0 * v 1 * v 2) = 3 := by rw [hp]; decide
  rw [show (v 1)⁻¹⁻¹ * (v 0 * v 1)⁻¹ = (v 0)⁻¹ by group, FreeGroup.norm_inv_eq,
    FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq] at e3
  rw [inv_inv, FreeGroup.norm_inv_eq] at e1 e2 e5
  rw [e6] at e5
  have hA0 : ∀ i, norm (A i) = 0 := by
    have : norm (A 0) = 0 ∧ norm (A 1) = 0 ∧ norm (A 2) = 0 := by omega
    intro i
    fin_cases i
    exacts [this.1, this.2.1, this.2.2]
  have hv : ∀ i, v i = .of (t i) := fun i => by
    rw [(hA i).1, FreeGroup.norm_eq_zero.1 (hA0 i), one_mul, inv_one, mul_one]
  obtain ⟨i, hi⟩ := hne
  rw [hv, hv, hv] at hp
  have key : ∀ a b c : Fin 3, FreeGroup.of a * .of b * .of c = u0 * u1 * u2 →
      a = 0 ∧ b = 1 ∧ c = 2 := by decide
  obtain ⟨t0, t1, t2⟩ := key _ _ _ hp
  refine hi ?_
  rw [hv]
  fin_cases i
  exacts [congrArg _ t0, congrArg _ t1, congrArg _ t2]

/-! ## The two moves -/

/-- The automorphism `y ↦ xy` of `Π_{1,1}`. -/
def mX : MulAut F := autMk gx (gx * gy) gx (gx⁻¹ * gy) (by decide) (by decide) (by decide)
  (by decide)

/-- The automorphism `x ↦ xy⁻¹` of `Π_{1,1}`. -/
def mY : MulAut F := autMk (gx * gy⁻¹) gy (gx * gy) gy (by decide) (by decide) (by decide)
  (by decide)

/-- The first move, `(l₀, l₁) ↦ (l₀l₁l₀⁻¹, l₀)`. -/
lemma act_mX : act mX u0 = u0 * u1 * u0⁻¹ ∧ act mX u1 = u0 ∧ act mX u2 = u2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact incl_injective ((incl_act _ _).trans (aut_ext (by decide) (by decide)))

/-- The second move, `(l₁, l₂) ↦ (l₁l₂l₁⁻¹, l₁)`. -/
lemma act_mY : act mY u0 = u0 ∧ act mY u1 = u1 * u2 * u1⁻¹ ∧ act mY u2 = u1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact incl_injective ((incl_act _ _).trans (aut_ext (by decide) (by decide)))

/-! ## The automorphisms « à lacets » -/

/-- An automorphism of `Π_{0,4}` that sends the generators to conjugates of generators and fixes
`l₀l₁l₂` comes from `Aut(Π_{1,1})`. -/
theorem mem_range_of_fix (ψ : MulAut F3) (h : ∀ i, ∃ g t, ψ (.of i) = g * .of t * g⁻¹)
    (hp : ψ (u0 * u1 * u2) = u0 * u1 * u2) : ψ ∈ act.range := by
  induction hn : norm (ψ u0) + norm (ψ u1) + norm (ψ u2) using Nat.strong_induction_on
    generalizing ψ with
  | _ n ih =>
    subst hn
    have hconj : ∀ a b : F3, (∃ g t, ψ b = g * .of t * g⁻¹) →
        ∃ g t, ψ (a * b * a⁻¹) = g * .of t * g⁻¹ := by
      rintro a b ⟨g, t, hg⟩
      exact ⟨ψ a * g, t, by rw [map_mul, map_mul, map_inv, hg]; group⟩
    -- a move that shortens
    have key : ∀ m : MulAut F3, m ∈ act.range → (∀ i, ∃ g t, ψ (m (.of i)) = g * .of t * g⁻¹) →
        m (u0 * u1 * u2) = u0 * u1 * u2 →
        norm (ψ (m u0)) + norm (ψ (m u1)) + norm (ψ (m u2)) <
          norm (ψ u0) + norm (ψ u1) + norm (ψ u2) → ψ ∈ act.range := by
      intro m hm h1 h2 h3
      have h4 := ih _ h3 (ψ * m) h1 (by rw [MulAut.mul_apply, h2, hp]) rfl
      have h5 := mul_mem h4 (inv_mem hm)
      rwa [mul_inv_cancel_right] at h5
    obtain ⟨x0, x1, x2⟩ := act_mX
    obtain ⟨y0, y1, y2⟩ := act_mY
    have hX : act mX ∈ act.range := ⟨_, rfl⟩
    have hY : act mY ∈ act.range := ⟨_, rfl⟩
    have x0' : (act mX)⁻¹ u0 = u1 := by rw [← x1, MulAut.inv_apply_self]
    have x1' : (act mX)⁻¹ u1 = u1⁻¹ * u0 * u1 := by
      apply (act mX).injective
      rw [MulAut.apply_inv_self, map_mul, map_mul, map_inv, x0, x1]
      group
    have x2' : (act mX)⁻¹ u2 = u2 := by
      conv_lhs => rw [← x2]
      exact MulAut.inv_apply_self ..
    have y0' : (act mY)⁻¹ u0 = u0 := by
      conv_lhs => rw [← y0]
      exact MulAut.inv_apply_self ..
    have y1' : (act mY)⁻¹ u1 = u2 := by rw [← y2, MulAut.inv_apply_self]
    have y2' : (act mY)⁻¹ u2 = u2⁻¹ * u1 * u2 := by
      apply (act mY).injective
      rw [MulAut.apply_inv_self, map_mul, map_mul, map_inv, y1, y2]
      group
    have hc' : ∀ a b : F3, (∃ g t, ψ b = g * .of t * g⁻¹) →
        ∃ g t, ψ (a⁻¹ * b * a) = g * .of t * g⁻¹ := fun a b hb => by
      have := hconj a⁻¹ b hb
      rwa [inv_inv] at this
    rcases exists_shorter (v := fun i => ψ (.of i)) h (by rw [← map_mul, ← map_mul]; exact hp)
      with h1 | h1 | h1 | h1 | h1
    · rw [f3_ext (ψ := 1) h1]
      exact one_mem _
    · refine key _ hX (fun i => ?_) (by rw [map_mul, map_mul, x0, x1, x2]; group) ?_
      · fin_cases i
        · exact x0 ▸ hconj u0 u1 (h 1)
        · exact x1 ▸ h 0
        · exact x2 ▸ h 2
      · change norm (ψ u0 * ψ u1 * (ψ u0)⁻¹) < norm (ψ u1) at h1
        rw [x0, x1, x2, map_mul, map_mul, map_inv]
        omega
    · refine key _ (inv_mem hX) (fun i => ?_) (by rw [map_mul, map_mul, x0', x1', x2']; group) ?_
      · fin_cases i
        · exact x0' ▸ h 1
        · exact x1' ▸ hc' u1 u0 (h 0)
        · exact x2' ▸ h 2
      · change norm ((ψ u1)⁻¹ * ψ u0 * ψ u1) < norm (ψ u0) at h1
        rw [x0', x1', x2', map_mul, map_mul, map_inv]
        omega
    · refine key _ hY (fun i => ?_) (by rw [map_mul, map_mul, y0, y1, y2]; group) ?_
      · fin_cases i
        · exact y0 ▸ h 0
        · exact y1 ▸ hconj u1 u2 (h 2)
        · exact y2 ▸ h 1
      · change norm (ψ u1 * ψ u2 * (ψ u1)⁻¹) < norm (ψ u2) at h1
        rw [y0, y1, y2, map_mul, map_mul, map_inv]
        omega
    · refine key _ (inv_mem hY) (fun i => ?_) (by rw [map_mul, map_mul, y0', y1', y2']; group) ?_
      · fin_cases i
        · exact y0' ▸ h 0
        · exact y1' ▸ h 2
        · exact y2' ▸ hc' u2 u1 (h 1)
      · change norm ((ψ u2)⁻¹ * ψ u1 * ψ u2) < norm (ψ u1) at h1
        rw [y0', y1', y2', map_mul, map_mul, map_inv]
        omega

/-- Every automorphism of `Π_{0,4}` that permutes the conjugacy classes of the four loops, up to a
common inversion, comes from an automorphism of `Π_{1,1}`. -/
theorem mem_range_act {ψ : MulAut F3} {p} (h : IsLac ψ p) : ψ ∈ act.range := by
  obtain ⟨q, hq⟩ := toPerm_surjective p
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
  have h1 : IsLac (act φ) p := by
    have := isLac_act φ
    rwa [show lacHom φ = p from hq] at this
  have h2 : IsLac (ψ * (act φ)⁻¹) 1 := by
    have := h.mul h1.inv
    rwa [mul_inv_cancel] at this
  obtain ⟨g, hg⟩ := h2 3
  have h3 : IsLac (MulAut.conj g⁻¹ * (ψ * (act φ)⁻¹)) 1 := by
    have := (isLac_conj g⁻¹).mul h2
    rwa [mul_one] at this
  have h4 : MulAut.conj g⁻¹ * (ψ * (act φ)⁻¹) ∈ act.range := by
    refine mem_range_of_fix _ (fun i => ?_) ?_
    · obtain ⟨a, ha⟩ := h3 i.castSucc
      refine ⟨a, i, ?_⟩
      have h5 : ∀ i : Fin 3, lf i.castSucc = .of i := by decide
      rw [h5] at ha
      rw [ha]
      change a * lf i.castSucc ^ (1 : ℤ) * a⁻¹ = _
      rw [h5, zpow_one]
    · have h5 : (MulAut.conj g⁻¹ * (ψ * (act φ)⁻¹)) (lf 3) = lf 3 := by
        rw [MulAut.mul_apply, hg]
        change g⁻¹ * (g * lf 3 ^ (1 : ℤ) * g⁻¹) * g⁻¹⁻¹ = _
        rw [zpow_one]
        group
      have h6 := congrArg Inv.inv h5
      rw [← map_inv, show (lf 3)⁻¹ = u0 * u1 * u2 from inv_inv _] at h6
      exact h6
  have h6 : MulAut.conj g⁻¹ ∈ act.range := ⟨_, act_incl g⁻¹⟩
  have h5 := mul_mem (mul_mem (inv_mem h6) h4)
    (show act φ ∈ act.range from ⟨φ, rfl⟩)
  rwa [inv_mul_cancel_left, inv_mul_cancel_right] at h5

/-- `Aut_lac(Π_{0,4})`: the automorphisms that permute the conjugacy classes of the four loops, up
to a common inversion. -/
def autLac4 : Subgroup (MulAut F3) where
  carrier := {ψ | ∃ p, IsLac ψ p}
  one_mem' := ⟨1, .one⟩
  mul_mem' := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p * q, hp.mul hq⟩
  inv_mem' := fun ⟨p, hp⟩ => ⟨p⁻¹, hp.inv⟩

theorem range_act : act.range = autLac4 := by
  apply le_antisymm
  · rintro _ ⟨φ, rfl⟩
    exact exists_isLac φ
  · rintro ψ ⟨p, hp⟩
    exact mem_range_act hp

/-- `Autext_lac(Π_{0,4})`, as a subgroup of `Autext(Π_{0,4})`. -/
def autextLac4 : Subgroup (MulAut F3 ⧸ (MulAut.conj (G := F3)).range) :=
  autLac4.map (QuotientGroup.mk' _)

theorem range_out : out.range = autextLac4 := by
  rw [autextLac4, ← range_act]
  apply le_antisymm
  · rintro _ ⟨q, rfl⟩
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨act φ, ⟨φ, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact ⟨QuotientGroup.mk φ, rfl⟩

/-- `Aut(Π_{1,1})/Π_{0,4}` is the group `Autext_lac(Π_{0,4})`. -/
def t04Equiv : T04 ≃* autextLac4 :=
  (MonoidHom.ofInjective out_injective).trans (MulEquiv.subgroupCongr range_out)

theorem t04Equiv_mk (φ : MulAut F) :
    (t04Equiv (QuotientGroup.mk φ) : MulAut F3 ⧸ (MulAut.conj (G := F3)).range) =
      QuotientGroup.mk (act φ) := rfl

/-! ## The subgroup that fixes a loop -/

/-- `Autext_lac(Π_{0,4})′`, page 94: the exterior automorphisms « à lacets » that send the class of
the loop `lᵢ` to itself, or to that of its inverse if they reverse the orientation. -/
@[montpellier "140-3, 94"]
def stab (i : Fin 4) : Subgroup (MulAut F3 ⧸ (MulAut.conj (G := F3)).range) where
  carrier := {a | ∃ ψ p, IsLac ψ p ∧ p.1 i = i ∧ QuotientGroup.mk ψ = a}
  one_mem' := ⟨1, 1, .one, rfl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨ψ, p, h1, h2, rfl⟩ ⟨ψ', p', h1', h2', rfl⟩
    exact ⟨ψ * ψ', p * p', h1.mul h1', (congrArg p.1 h2').trans h2, rfl⟩
  inv_mem' := by
    rintro _ ⟨ψ, p, h1, h2, rfl⟩
    exact ⟨ψ⁻¹, p⁻¹, h1.inv, p.1.symm_apply_eq.2 h2.symm, rfl⟩

/-- The elements of `T04` that fix the class of `lᵢ`. -/
def stabT (i : Fin 4) : Subgroup T04 where
  carrier := {q | (toPerm q).1 i = i}
  one_mem' := by change (toPerm 1).1 i = i; rw [map_one]; rfl
  mul_mem' := fun {a b} ha hb => by
    change (toPerm (a * b)).1 i = i
    rw [map_mul]
    exact (congrArg (toPerm a).1 hb).trans ha
  inv_mem' := fun {a} ha => by
    change (toPerm a⁻¹).1 i = i
    rw [map_inv]
    exact (toPerm a).1.symm_apply_eq.2 (show _ = _ from ha).symm

lemma map_stabT (i : Fin 4) : (stabT i).map out = stab i := by
  apply le_antisymm
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨act φ, lacHom φ, isLac_act φ, hq, rfl⟩
  · rintro _ ⟨ψ, p, h1, h2, rfl⟩
    obtain ⟨φ, rfl⟩ := mem_range_act h1
    refine ⟨QuotientGroup.mk φ, ?_, rfl⟩
    change (lacHom φ).1 i = i
    rwa [lacHom_eq h1]

lemma ker_toThree_free {σ : Perm (Fin 4)} (h : toThree σ = 1) {i : Fin 4} (hi : σ i = i) :
    σ = 1 := by
  rcases (inV_iff σ).1 ((mem_ker_toThree σ).1 h) with rfl | rfl | rfl | rfl
  · rfl
  all_goals exact absurd hi (by revert i; decide)

lemma ker_toThree_trans (i j : Fin 4) : ∃ σ : Perm (Fin 4), toThree σ = 1 ∧ σ i = j := by
  have h : ∀ i j : Fin 4, (1 : Perm (Fin 4)) i = j ∨ (swap 0 1 * swap 2 3 : Perm (Fin 4)) i = j ∨
      (swap 0 2 * swap 1 3 : Perm (Fin 4)) i = j ∨
      (swap 0 3 * swap 1 2 : Perm (Fin 4)) i = j := by decide
  have h1 := fun σ => (mem_ker_toThree σ).trans (inV_iff σ)
  rcases h i j with h | h | h | h
  · exact ⟨_, map_one _, h⟩
  · exact ⟨_, (h1 _).2 (.inr (.inl rfl)), h⟩
  · exact ⟨_, (h1 _).2 (.inr (.inr (.inl rfl))), h⟩
  · exact ⟨_, (h1 _).2 (.inr (.inr (.inr rfl))), h⟩

/-- `T04 → PGL(2, ℤ)` is bijective on the subgroup that fixes a loop. -/
theorem toPGL_stab_bijective (i : Fin 4) : Function.Bijective (toPGL.comp (stabT i).subtype) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro q hq
    have h1 : toPGL q = 1 := hq
    have h2 := congrArg Prod.fst (square q)
    rw [h1, map_one] at h2
    exact Subtype.ext (eq_one_of_toPerm h1 (ker_toThree_free h2.symm q.property))
  · intro u
    obtain ⟨q, rfl⟩ := toPGL_surjective u
    obtain ⟨σ, h1, h2⟩ := ker_toThree_trans ((toPerm q).1 i) i
    obtain ⟨v, h3, h4⟩ := exists_of_ker_toThree h1
    refine ⟨⟨v * q, ?_⟩, ?_⟩
    · change (toPerm (v * q)).1 i = i
      rw [map_mul, h4]
      exact h2
    · change toPGL (v * q) = _
      rw [map_mul, h3, one_mul]

/-- Pages 94 and 95: `Autext_lac(Π_{0,4})′`, the group of the exterior automorphisms « à lacets »
that fix the class of a loop, is isomorphic to `PGL(2, ℤ) = GL(2, ℤ)/{±1}`. -/
@[montpellier "140-3, 94", montpellier "140-3, 95"]
def stabEquiv (i : Fin 4) : stab i ≃* PGL(2, ℤ) :=
  ((MulEquiv.subgroupCongr (map_stabT i)).symm.trans
    ((stabT i).equivMapOfInjective out out_injective).symm).trans
    (MulEquiv.ofBijective _ (toPGL_stab_bijective i))

/-- The definition of `stabEquiv`: it sends the class of the action of `φ` on `Π_{0,4}` to the class
of the matrix of `φ`. -/
theorem stabEquiv_out (i : Fin 4) (q : stabT i) (h : out q ∈ stab i) :
    stabEquiv i ⟨out q, h⟩ = toPGL q := by
  have h1 : ((stabT i).equivMapOfInjective out out_injective).symm
      ⟨out q, map_stabT i ▸ h⟩ = q :=
    (MulEquiv.symm_apply_eq _).2 rfl
  exact congrArg (fun a : stabT i => toPGL a) h1

end Grothendieck.Folder140_3FourPoints
