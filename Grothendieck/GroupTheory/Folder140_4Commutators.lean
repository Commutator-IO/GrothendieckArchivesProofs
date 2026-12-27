/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_4PuncturedTorus
import Grothendieck.Attr

/-!
# Folder 140-4, page 240: the kernel of `Π_{1,1} → ℤ²`

Page 240 identifies `Π_{1,1}` with the mixed fundamental group of `ℝ² ∖ ℤ²` with the action of `ℤ²`,
(42), and writes the exact sequence (43), `1 → π₁(ℝ² ∖ ℤ²) → Π_{1,1} → ℤ² → 1`, in which `ℤ²` is the
abelianised group of `Π_{1,1}`. The group `Π_{1,1}` is here the free group on `x`, `y`, as in
`Folder140_4PuncturedTorus`, with `l₀′ = [x, y]⁻¹`.

This file proves the algebraic part: the kernel of `Π_{1,1} → ℤ²` is the commutator subgroup, and it
is a free group, on the elements `x^m y^n l₀′ y⁻ⁿ x⁻ᵐ`, one for each point `(m, n)` of `ℤ²`. This is
the group which stands for `π₁(ℝ² ∖ ℤ²)`: the space `ℝ² ∖ ℤ²`, its fundamental group and the mixed
fundamental group are not formalised, and the basis is not on the page.

The proof of the freeness is ours: `Π_{1,1}` acts on `ℤ² × N`, `N` the free group on `ℤ²`, and the
element `x^m y^n l₀′ y⁻ⁿ x⁻ᵐ` acts on `{0} × N` as the multiplication by the generator `(m, n)`.

## Main results

* `deg_surjective`, `ker_deg`: the sequence (43), with the commutator subgroup as its kernel;
* `loop`, `range_loops`, `loops_injective`: the conjugates of `l₀′` and the freeness;
* `kerDegEquiv`: `FreeGroup (ℤ × ℤ) ≃* Ker(Π_{1,1} → ℤ²)`.

The page was read on the Montpellier facsimile; page numbers are ours (the archivists').

## References

* A. Grothendieck, cote 140-4, p. 240; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_4Commutators

open Folder140_4PuncturedTorus

/-- `Π_{1,1}`, the free group on `x`, `y`. -/
local notation "F" => FreeGroup Bool

/-- The free group on the points of `ℤ²`. -/
abbrev N : Type := FreeGroup (ℤ × ℤ)

/-- The conjugate `x^m y^n l₀′ y⁻ⁿ x⁻ᵐ` of `l₀′`. -/
def loop (p : ℤ × ℤ) : F := gx ^ p.1 * gy ^ p.2 * ell * (gx ^ p.1 * gy ^ p.2)⁻¹

/-- The homomorphism from the free group on `ℤ²` which sends `p` to `loop p`. -/
def loops : N →* F := FreeGroup.lift loop

lemma loops_of (p : ℤ × ℤ) : loops (FreeGroup.of p) = loop p := FreeGroup.lift_apply_of

/-! ## The freeness -/

/-- The step `(n, g) ↦ (n + 1, c_{m,n} g)`. -/
def step (m : ℤ) : Equiv.Perm (ℤ × N) where
  toFun q := (q.1 + 1, FreeGroup.of (m, q.1) * q.2)
  invFun q := (q.1 - 1, (FreeGroup.of (m, q.1 - 1))⁻¹ * q.2)
  left_inv q := by simp
  right_inv q := by simp

lemma step_zpow_fst (m n : ℤ) (q : ℤ × N) : ((step m ^ n) q).1 = q.1 + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    change ((step m ^ (k : ℤ)) q).1 + 1 = _
    rw [ih]
    ring
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    change ((step m ^ (-k : ℤ)) q).1 - 1 = _
    rw [ih]
    ring

/-- The product of the generators `(m, 0)`, …, `(m, n - 1)`, and its extension to `n < 0`. -/
def tau (m n : ℤ) : N := ((step m ^ n) (0, 1)).2

lemma tau_zero (m : ℤ) : tau m 0 = 1 := rfl

lemma tau_succ (m n : ℤ) : tau m (n + 1) = FreeGroup.of (m, n) * tau m n := by
  have h : (step m ^ (n + 1)) (0, 1) = step m ((step m ^ n) (0, 1)) := by
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  unfold tau
  rw [h]
  change FreeGroup.of (m, ((step m ^ n) (0, 1)).1) * _ = _
  rw [step_zpow_fst, zero_add]

/-- The action of `x` on `ℤ² × N`. -/
def permX : Equiv.Perm ((ℤ × ℤ) × N) where
  toFun q := ((q.1.1 + 1, q.1.2), tau (-q.1.1 - 1) (-q.1.2) * q.2)
  invFun q := ((q.1.1 - 1, q.1.2), (tau (-q.1.1) (-q.1.2))⁻¹ * q.2)
  left_inv q := by
    have h : -(q.1.1 + 1) = -q.1.1 - 1 := by ring
    simp [h]
  right_inv q := by simp

/-- The action of `y` on `ℤ² × N`. -/
def permY : Equiv.Perm ((ℤ × ℤ) × N) where
  toFun q := ((q.1.1, q.1.2 + 1), q.2)
  invFun q := ((q.1.1, q.1.2 - 1), q.2)
  left_inv q := by simp
  right_inv q := by simp

/-- The action of `Π_{1,1}` on `ℤ² × N`. -/
def act : F →* Equiv.Perm ((ℤ × ℤ) × N) := FreeGroup.lift fun b => cond b permY permX

lemma act_gx : act gx = permX := FreeGroup.lift_apply_of

lemma act_gy : act gy = permY := FreeGroup.lift_apply_of

lemma permY_zpow (n : ℤ) (a b : ℤ) (g : N) : (permY ^ n) ((a, b), g) = ((a, b + n), g) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
    change ((a, b + k + 1), g) = _
    rw [add_assoc, add_comm (k : ℤ)]
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
    change ((a, b + -k - 1), g) = _
    rw [show b + -(k : ℤ) - 1 = b + (-1 + -k) by ring]

lemma permX_zpow (n : ℤ) (a : ℤ) (g : N) : (permX ^ n) ((a, 0), g) = ((a + n, 0), g) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
    change ((a + k + 1, 0), tau _ 0 * g) = _
    rw [tau_zero, one_mul, add_assoc, add_comm (k : ℤ)]
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
    change ((a + -k - 1, 0), (tau _ 0)⁻¹ * g) = _
    rw [tau_zero, inv_one, one_mul, show a + -(k : ℤ) - 1 = a + (-1 + -k) by ring]

lemma act_ell (m n : ℤ) (g : N) : act ell ((-m, -n), g) = ((-m, -n), FreeGroup.of (m, n) * g) := by
  have h : ell = gy * gx * gy⁻¹ * gx⁻¹ := by simp [ell, mul_assoc]
  rw [h]
  simp only [map_mul, map_inv, act_gx, act_gy, Equiv.Perm.mul_apply]
  change ((-m - 1 + 1, -n - 1 + 1),
    tau (-(-m - 1) - 1) (-(-n - 1)) * ((tau (- -m) (- -n))⁻¹ * g)) = _
  rw [show -(-m - 1) - 1 = m by ring, show -(-n - 1) = n + 1 by ring, neg_neg, neg_neg, tau_succ,
    sub_add_cancel, sub_add_cancel]
  simp [mul_assoc]

lemma act_loop (p : ℤ × ℤ) (g : N) : act (loop p) ((0, 0), g) = ((0, 0), FreeGroup.of p * g) := by
  obtain ⟨m, n⟩ := p
  simp only [loop, map_mul, map_zpow, act_gx, act_gy, mul_inv_rev, Equiv.Perm.mul_apply,
    ← zpow_neg]
  rw [permX_zpow (-m) 0 g, permY_zpow (-n) (0 + -m) 0 g, zero_add, zero_add, act_ell,
    permY_zpow n (-m) (-n), neg_add_cancel, permX_zpow, neg_add_cancel]

lemma act_loops (w g : N) : act (loops w) ((0, 0), g) = ((0, 0), w * g) := by
  induction w using FreeGroup.induction_on generalizing g with
  | one => simp
  | of p => rw [loops_of, act_loop]
  | inv_of p _ =>
    rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, loops_of, act_loop, mul_inv_cancel_left]
  | mul u v hu hv => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hv, hu, mul_assoc]

/-- The conjugates `x^m y^n l₀′ y⁻ⁿ x⁻ᵐ` of `l₀′` satisfy no relation. -/
theorem loops_injective : Function.Injective loops := by
  rw [injective_iff_map_eq_one]
  intro w hw
  have h := act_loops w 1
  rw [hw, map_one, mul_one] at h
  exact (congrArg Prod.snd h).symm

/-! ## The generation -/

/-- `x^m y^n x y⁻ⁿ x⁻ᵐ⁻¹` is a product of conjugates of `l₀′`. -/
lemma turn_mem (m n : ℤ) :
    gx ^ m * gy ^ n * gx * (gy ^ n)⁻¹ * (gx ^ (m + 1))⁻¹ ∈ loops.range := by
  have key : ∀ k : ℤ, gx ^ m * gy ^ (k + 1) * gx * (gy ^ (k + 1))⁻¹ * (gx ^ (m + 1))⁻¹ =
      loop (m, k) * (gx ^ m * gy ^ k * gx * (gy ^ k)⁻¹ * (gx ^ (m + 1))⁻¹) := fun k => by
    simp only [loop, ell, zpow_add, zpow_one]
    group
  have hl : ∀ k, loop (m, k) ∈ loops.range := fun k => ⟨_, loops_of _⟩
  induction n using Int.induction_on with
  | zero =>
    convert one_mem loops.range using 1
    simp [zpow_add]
  | succ k ih => rw [key]; exact mul_mem (hl _) ih
  | pred k ih =>
    have h := key (-k - 1)
    rw [sub_add_cancel] at h
    rw [h] at ih
    exact (Subgroup.mul_mem_cancel_left _ (hl _)).1 ih

lemma exists_normal_form (w : F) : ∃ m n : ℤ, w * (gx ^ m * gy ^ n)⁻¹ ∈ loops.range := by
  have hx : ∀ (w : F) (m n : ℤ), w * (gx ^ m * gy ^ n)⁻¹ ∈ loops.range →
      w * gx * (gx ^ (m + 1) * gy ^ n)⁻¹ ∈ loops.range := fun w m n h => by
    convert mul_mem h (turn_mem m n) using 1
    group
  have hx' : ∀ (w : F) (m n : ℤ), w * (gx ^ m * gy ^ n)⁻¹ ∈ loops.range →
      w * gx⁻¹ * (gx ^ (m - 1) * gy ^ n)⁻¹ ∈ loops.range := fun w m n h => by
    have h1 := turn_mem (m - 1) n
    rw [sub_add_cancel] at h1
    convert mul_mem h (inv_mem h1) using 1
    group
  have key : ∀ (w u : F) (m n : ℤ), u * (gx ^ m * gy ^ n)⁻¹ ∈ loops.range →
      ∃ m' n' : ℤ, u * w * (gx ^ m' * gy ^ n')⁻¹ ∈ loops.range := fun w => by
    induction w using FreeGroup.induction_on with
    | one => exact fun u m n h => ⟨m, n, by rwa [mul_one]⟩
    | of b =>
      intro u m n h
      cases b
      · exact ⟨m + 1, n, hx u m n h⟩
      · refine ⟨m, n + 1, ?_⟩
        convert h using 1
        change u * gy * _ = _
        group
    | inv_of b _ =>
      intro u m n h
      cases b
      · exact ⟨m - 1, n, hx' u m n h⟩
      · refine ⟨m, n - 1, ?_⟩
        convert h using 1
        change u * gy⁻¹ * _ = _
        group
    | mul v w hv hw =>
      intro u m n h
      obtain ⟨m', n', h'⟩ := hv u m n h
      rw [← mul_assoc]
      exact hw (u * v) m' n' h'
  have h := key w 1 0 0 (by simp)
  rwa [one_mul] at h

/-! ## The exact sequence (43) -/

lemma deg_loop (p : ℤ × ℤ) : deg (loop p) = 1 := by
  rw [loop, deg_conj]
  simp only [ell, map_inv, map_mul]
  rw [mul_comm (deg gx), mul_inv_cancel_right, mul_inv_cancel, inv_one]

lemma deg_normal (m n : ℤ) : (deg (gx ^ m * gy ^ n)).toAdd = ![m, n] := by
  rw [map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow, toAdd_zpow, deg_gx, deg_gy]
  ext i
  fin_cases i <;> simp

/-- (43), page 240: `Π_{1,1} → ℤ²` is surjective. -/
@[montpellier "140-4, 240"]
theorem deg_surjective : Function.Surjective deg := fun v => by
  refine ⟨gx ^ v.toAdd 0 * gy ^ v.toAdd 1, Multiplicative.toAdd.injective ?_⟩
  rw [deg_normal]
  ext i
  fin_cases i <;> rfl

/-- The kernel of `Π_{1,1} → ℤ²` is generated by the conjugates `x^m y^n l₀′ y⁻ⁿ x⁻ᵐ`. -/
theorem range_loops : loops.range = deg.ker := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    have h : deg.comp loops = 1 := FreeGroup.ext_hom _ _ fun p => by
      rw [MonoidHom.comp_apply, loops_of, deg_loop, MonoidHom.one_apply]
    exact DFunLike.congr_fun h w
  · intro w hw
    obtain ⟨m, n, h⟩ := exists_normal_form w
    obtain ⟨u, hu⟩ := h
    have h1 : deg (loops u) = 1 := DFunLike.congr_fun (show deg.comp loops = 1 from
      FreeGroup.ext_hom _ _ fun p => by
        rw [MonoidHom.comp_apply, loops_of, deg_loop, MonoidHom.one_apply]) u
    rw [hu, map_mul, MonoidHom.mem_ker.1 hw, one_mul, map_inv, inv_eq_one] at h1
    have h2 := deg_normal m n
    rw [h1, toAdd_one] at h2
    have hm : m = 0 := (congrFun h2 0).symm
    have hn : n = 0 := (congrFun h2 1).symm
    rw [hm, hn, zpow_zero, zpow_zero, mul_one, inv_one, mul_one] at hu
    exact ⟨u, hu⟩

/-- (43), page 240: `ℤ²` is the abelianised group of `Π_{1,1}`; the kernel of `Π_{1,1} → ℤ²` is the
commutator subgroup. -/
@[montpellier "140-4, 240"]
theorem ker_deg : deg.ker = commutator F := by
  apply le_antisymm
  · rw [← range_loops]
    rintro _ ⟨w, rfl⟩
    have h : (Group.Abelianization.of (G := F)).comp loops = 1 := FreeGroup.ext_hom _ _ fun p => by
      rw [MonoidHom.comp_apply, loops_of, MonoidHom.one_apply]
      simp only [loop, ell, map_mul, map_inv]
      rw [mul_inv_cancel_comm, mul_comm (Group.Abelianization.of gx), mul_inv_cancel_right,
        mul_inv_cancel, inv_one]
    rw [← Group.Abelianization.ker_of]
    exact DFunLike.congr_fun h w
  · exact Group.Abelianization.commutator_le_ker _

/-- The kernel of `Π_{1,1} → ℤ²`, which stands for `π₁(ℝ² ∖ ℤ²)` in (43), page 240, is a free group,
on the conjugates `x^m y^n l₀′ y⁻ⁿ x⁻ᵐ` of `l₀′`. -/
noncomputable def kerDegEquiv : N ≃* deg.ker :=
  (MonoidHom.ofInjective loops_injective).trans (MulEquiv.subgroupCongr range_loops)

theorem kerDegEquiv_of (p : ℤ × ℤ) : (kerDegEquiv (FreeGroup.of p) : F) = loop p := loops_of p

end Grothendieck.Folder140_4Commutators
