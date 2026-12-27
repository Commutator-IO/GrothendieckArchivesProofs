/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_2DiscreteLac
public import Grothendieck.GroupTheory.Folder140_4Covering
public import Mathlib.GroupTheory.FreeGroup.Center
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Grothendieck.Attr

/-!
# Folder 140-4, pages 238 and 239: `GL(2, ℤ)~` and the automorphisms of `Π_{1,1}`

Page 238 of folder 140-4 identifies the extended Teichmüller group `S𝒯_{1,1}` of the torus with one
puncture with `GL(2, ℤ)~` (Théorème), and writes `𝒯_{1,1} ≃ Autext_lac(Π_{1,1})` (39). Page 239 has
the presentation `Π_{1,1} = ⟨x, y, l₀′ ∣ [x, y]l₀′ = 1⟩` (40), the free group on `x` and `y`; the
isomorphism of `S𝒯_{1,1}` with the normaliser of `L = ⟨l₀′⟩` in `Aut_lac(Π_{1,1})` (41); and it asks
for the action of `ρ̃`, `σ̃`, `τ̃′` on `x` and `y`, the first two fixing `l₀′` and the third
inverting it.

The Teichmüller groups, and hence the Théorème itself, are not formalised. What is proved is the
statement about discrete groups that remains when they are removed: `GL(2, ℤ)~`, defined by the
lifts to `ℝ` as on page 230, is the group of the automorphisms of `Π_{1,1}` that normalise `L`, and
`GL(2, ℤ)` is the group of the exterior automorphisms.

## Main results

* `rA`, `sA`, `tA`, `action_generators`: the action of `ρ̃`, `σ̃`, `τ̃′` on `x` and `y`. The
  formulas are ours; `rA_ell`, `sA_ell`, `tA_ell` are the condition of the page on `l₀′`;
* `induces_action`: `g ∈ GL(2, ℤ)~` acts on `(Π_{1,1})_ab = ℤ²` by its matrix;
* `action_injective`: the action is faithful;
* `normLEquiv`: `GL(2, ℤ)~ ≃ {φ ∈ Aut(Π_{1,1}) ∣ φ(L) = L}`;
* `autextLacEquiv`: `Autext_lac(Π_{1,1}) ≃ GL(2, ℤ)`, and `autextLacEquiv_toExt`, its
  compatibility with `normLEquiv`.

## Method

The page gives no proof of the algebraic statement. The one here embeds `Π_{1,1}` in `SL(2, ℤ)` by
`x ↦ (2, 1; 1, 1)`, `y ↦ (2, −1; −1, 1)` (`rep_injective`, by ping-pong). If `φ` fixes `l₀′`, the
traces `a`, `b`, `c` of the images of `φ(x)`, `φ(y)`, `φ(xy)` satisfy `a² + b² + c² = abc`, and the
descent of Markov reduces `φ`, by products of `ρ̃` and `σ̃`, to the traces `±3, ±3, ±3`, where `φ`
is a power of `ρ̃`.

## Not formalised

The Teichmüller groups `𝒯_{1,1}`, `S𝒯_{1,1}`, their isomorphisms with `GL(2, ℤ)`, `GL(2, ℤ)~` and
with the groups of automorphisms; and that every automorphism of `Π_{1,1}` is in `Aut_lac`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-4, pp. 238, 239; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4PuncturedTorus

open Folder140_4Covering Folder140_1Modular Folder140_1GammaTwo Folder140_2DiscreteLac ModularGroup
open Matrix (SpecialLinearGroup)
open scoped MatrixGroups Pointwise

/-! ## The group `Π_{1,1}` and the action of the generators -/

/-- The generator `x` of `Π_{1,1} = ⟨x, y, l₀′ ∣ [x, y]l₀′ = 1⟩`, free on `x`, `y`. -/
def gx : F := .of false

/-- The generator `y` of `Π_{1,1}`. -/
def gy : F := .of true

/-- `l₀′ = [x, y]⁻¹`, (40) of page 239. -/
@[montpellier "140-4, 239"]
def ell : F := (gx * gy * gx⁻¹ * gy⁻¹)⁻¹

lemma aut_ext {φ ψ : MulAut F} (h1 : φ gx = ψ gx) (h2 : φ gy = ψ gy) : φ = ψ := by
  have h : φ.toMonoidHom = ψ.toMonoidHom := by
    ext b
    cases b
    · exact h1
    · exact h2
  exact MulEquiv.ext fun w => DFunLike.congr_fun h w

/-- The action of `ρ̃`: `x ↦ y⁻¹`, `y ↦ yx`. -/
def rA : MulAut F := autMk gy⁻¹ (gy * gx) (gx * gy) gx⁻¹ (by simp [gx, gy]) (by simp [gx, gy])
  (by simp [gx, gy]) (by simp [gx, gy])

/-- The action of `σ̃`: `x ↦ xyx⁻¹`, `y ↦ x⁻¹`. -/
def sA : MulAut F := autMk (gx * gy * gx⁻¹) gx⁻¹ gy⁻¹ (gy * gx * gy⁻¹)
  (by simp [gx, gy, mul_assoc]) (by simp [gx, gy]) (by simp [gx, gy])
  (by simp [gx, gy, mul_assoc])

/-- The action of `τ̃′`: `x ↔ y`. -/
def tA : MulAut F := autMk gy gx gy gx (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy])
  (by simp [gx, gy])

@[simp] lemma rA_gx : rA gx = gy⁻¹ := (autMk_of ..).1
@[simp] lemma rA_gy : rA gy = gy * gx := (autMk_of ..).2
@[simp] lemma sA_gx : sA gx = gx * gy * gx⁻¹ := (autMk_of ..).1
@[simp] lemma sA_gy : sA gy = gx⁻¹ := (autMk_of ..).2
@[simp] lemma tA_gx : tA gx = gy := (autMk_of ..).1
@[simp] lemma tA_gy : tA gy = gx := (autMk_of ..).2

lemma rA_ell : rA ell = ell := by
  simp only [ell, map_inv, map_mul, rA_gx, rA_gy]
  group

lemma sA_ell : sA ell = ell := by
  simp only [ell, map_inv, map_mul, sA_gx, sA_gy]
  group

lemma tA_ell : tA ell = ell⁻¹ := by
  simp only [ell, map_inv, map_mul, tA_gx, tA_gy]
  group

lemma tA_sq : tA ^ 2 = 1 := by
  rw [sq]
  exact aut_ext (by simp) (by simp)

lemma rA_sA : rA ^ 3 * sA ^ 2 = 1 := by
  rw [show rA ^ 3 * sA ^ 2 = rA * (rA * (rA * (sA * sA))) by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
  refine aut_ext ?_ ?_
  · simp only [MulAut.mul_apply, map_inv, map_mul, rA_gx, rA_gy, sA_gx, sA_gy, MulAut.one_apply]
    group
  · simp only [MulAut.mul_apply, map_inv, map_mul, rA_gx, rA_gy, sA_gx, sA_gy, MulAut.one_apply]
    group

lemma tA_rA : tA * rA * tA⁻¹ = rA⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine aut_ext ?_ ?_
  · simp only [MulAut.mul_apply, map_inv, rA_gx, tA_gx, tA_gy]
    group
  · simp only [MulAut.mul_apply, map_mul, rA_gx, rA_gy, tA_gx, tA_gy]
    group

lemma tA_sA : tA * sA * tA⁻¹ = sA⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine aut_ext ?_ ?_
  · simp only [MulAut.mul_apply, map_inv, map_mul, sA_gx, sA_gy, tA_gx, tA_gy]
    group
  · simp only [MulAut.mul_apply, map_inv, sA_gy, tA_gx, tA_gy]
    group

/-- The action on `Π_{1,1}` of the group presented by (28), page 234. -/
def act28 : PresentedGroup rels28 →* MulAut F := hom28 rA sA tA tA_sq rA_sA tA_rA tA_sA

/-- The action of `GL(2, ℤ)~` on `Π_{1,1}` that page 239 asks for. The formulas for `ρ̃`, `σ̃`,
`τ̃′` are ours. -/
def action : GLt →* MulAut F := act28.comp glPresentation28.symm.toMonoidHom

lemma action_apply (p : PresentedGroup rels28) : action (glPresentation28 p) = act28 p := by
  change act28 (glPresentation28.symm (glPresentation28 p)) = _
  rw [MulEquiv.symm_apply_apply]

/-- The action of the generators. -/
theorem action_generators : action rT = rA ∧ action sT = sA ∧ action tT = tA := by
  obtain ⟨h0, h1, h2⟩ := glPresentation28_apply
  rw [← h0, ← h1, ← h2, action_apply, action_apply, action_apply]
  exact ⟨hom28_0 .., hom28_1 .., hom28_2 ..⟩

/-! ## The action on the abelianised group -/

/-- The class of an element of `Π_{1,1}` in `ℤ²`. -/
def deg : F →* Multiplicative (Fin 2 → ℤ) :=
  FreeGroup.lift fun b => .ofAdd (cond b ![0, 1] ![1, 0])

lemma deg_gx : (deg gx).toAdd = ![1, 0] := congrArg _ FreeGroup.lift_apply_of

lemma deg_gy : (deg gy).toAdd = ![0, 1] := congrArg _ FreeGroup.lift_apply_of

/-- The automorphism `φ` induces the matrix `u` on `ℤ²`. -/
def Induces (φ : MulAut F) (u : GL (Fin 2) ℤ) : Prop :=
  ∀ w, (deg (φ w)).toAdd = u.val.mulVec (deg w).toAdd

lemma Induces.mul {φ ψ : MulAut F} {u v : GL (Fin 2) ℤ} (h : Induces φ u) (h' : Induces ψ v) :
    Induces (φ * ψ) (u * v) := fun w => by
  rw [MulAut.mul_apply, h, h', Matrix.mulVec_mulVec, Units.val_mul]

lemma Induces.inv {φ : MulAut F} {u : GL (Fin 2) ℤ} (h : Induces φ u) :
    Induces φ⁻¹ u⁻¹ := fun w => by
  have h1 := h (φ⁻¹ w)
  rw [MulAut.apply_inv_self] at h1
  rw [h1, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

lemma induces_one : Induces 1 1 := fun w => by
  rw [MulAut.one_apply, Units.val_one, Matrix.one_mulVec]

lemma induces_of {φ : MulAut F} {u : GL (Fin 2) ℤ}
    (h1 : (deg (φ gx)).toAdd = u.val.mulVec ![1, 0])
    (h2 : (deg (φ gy)).toAdd = u.val.mulVec ![0, 1]) : Induces φ u := by
  let f : F →* Multiplicative (Fin 2 → ℤ) := deg.comp φ.toMonoidHom
  let g : F →* Multiplicative (Fin 2 → ℤ) :=
    (AddMonoidHom.toMultiplicative (Matrix.mulVecLin u.val).toAddMonoidHom).comp deg
  have h : f = g := by
    ext1 b
    cases b
    · exact Multiplicative.toAdd.injective (h1.trans (by rw [← deg_gx]; rfl))
    · exact Multiplicative.toAdd.injective (h2.trans (by rw [← deg_gy]; rfl))
  exact fun w => congrArg Multiplicative.toAdd (DFunLike.congr_fun h w)

lemma Induces.unique {φ : MulAut F} {u v : GL (Fin 2) ℤ} (h : Induces φ u) (h' : Induces φ v) :
    u = v := by
  have h1 := (h gx).symm.trans (h' gx)
  have h2 := (h gy).symm.trans (h' gy)
  rw [deg_gx] at h1
  rw [deg_gy] at h2
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases j
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 i

lemma deg_conj (a w : F) : deg (a * w * a⁻¹) = deg w := by
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

lemma induces_conj (a : F) : Induces (MulAut.conj a) 1 := fun w => by
  rw [MulAut.conj_apply, deg_conj, Units.val_one, Matrix.one_mulVec]

/-- The action of an element of `GL(2, ℤ)~` on `Π_{1,1}` induces its matrix on the abelianised
group `ℤ²`. -/
theorem induces_action (g : GLt) : Induces (action g) (proj g) := by
  let H : Subgroup (MulAut F × GL (Fin 2) ℤ) :=
    { carrier := {p | Induces p.1 p.2}
      one_mem' := induces_one
      mul_mem' := fun h h' => Induces.mul h h'
      inv_mem' := fun h => Induces.inv h }
  have h : (act28.prod (proj.comp glPresentation28.toMonoidHom)).range ≤ H := by
    rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, Subgroup.map_le_iff_le_comap,
      Subgroup.closure_le]
    obtain ⟨h0, h1, h2⟩ := glPresentation28_apply
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change Induces (act28 (PresentedGroup.of 0)) (proj (glPresentation28 (PresentedGroup.of 0)))
      rw [h0, act28, hom28_0]
      refine induces_of ?_ ?_
      · rw [rA_gx, map_inv, toAdd_inv, deg_gy]
        decide
      · rw [rA_gy, map_mul, toAdd_mul, deg_gx, deg_gy]
        decide
    · change Induces (act28 (PresentedGroup.of 1)) (proj (glPresentation28 (PresentedGroup.of 1)))
      rw [h1, act28, hom28_1]
      refine induces_of ?_ ?_
      · rw [sA_gx, deg_conj, deg_gy]
        decide
      · rw [sA_gy, map_inv, toAdd_inv, deg_gx]
        decide
    · change Induces (act28 (PresentedGroup.of 2)) (proj (glPresentation28 (PresentedGroup.of 2)))
      rw [h2, act28, hom28_2]
      refine induces_of ?_ ?_
      · rw [tA_gx, deg_gy]
        decide
      · rw [tA_gy, deg_gx]
        decide
  have h1 := h ⟨glPresentation28.symm g, rfl⟩
  change Induces (action g) (proj (glPresentation28 (glPresentation28.symm g))) at h1
  rwa [MulEquiv.apply_symm_apply] at h1

/-! ## Injectivity -/

lemma torsion_free {w : F} (h : IsOfFinOrder w) : w = 1 := by
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact pow_left_injective hn.ne' (h1.trans (one_pow n).symm)

lemma ell_ne_one : ell ≠ 1 := by decide

lemma ell_zpow_injective : Function.Injective fun k : ℤ => ell ^ k :=
  injective_zpow_iff_not_isOfFinOrder.2 fun h => ell_ne_one (torsion_free h)

/-- `ω₀′ = ω₀²` acts by the conjugation by `l₀′⁻¹`. -/
lemma action_w0_sq : action (w0 ^ 2) = MulAut.conj ell⁻¹ := by
  rw [← relations_20.2, map_pow, map_pow, action_generators.2.1,
    show (sA ^ 2) ^ 2 = sA * (sA * (sA * sA)) by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
  refine aut_ext ?_ ?_
  · rw [MulAut.conj_apply]
    simp only [MulAut.mul_apply, map_inv, map_mul, sA_gx, sA_gy, ell]
    group
  · rw [MulAut.conj_apply]
    simp only [MulAut.mul_apply, map_inv, map_mul, sA_gx, sA_gy, ell]
    group

lemma conj_injective : Function.Injective (MulAut.conj (G := F)) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  have h : a ∈ Subgroup.center F := Subgroup.mem_center_iff.2 fun w => by
    have h1 := DFunLike.congr_fun ha w
    rw [MulAut.conj_apply, MulAut.one_apply] at h1
    exact (mul_inv_eq_iff_eq_mul.1 h1).symm
  rwa [FreeGroup.center_eq_bot_of_nontrivial, Subgroup.mem_bot] at h

/-- The action of `GL(2, ℤ)~` on `Π_{1,1}` is faithful. -/
theorem action_injective : Function.Injective action := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h1 : proj g = 1 := (hg ▸ induces_action g).unique induces_one
  have h2 : g ∈ proj.ker := h1
  rw [ker_proj] at h2
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 h2
  rw [map_zpow, action_w0_sq, ← map_zpow] at hg
  have h3 := conj_injective (hg.trans (map_one _).symm)
  rw [inv_zpow', ← zpow_zero ell] at h3
  have h4 : -k = 0 := ell_zpow_injective h3
  rw [show k = 0 by omega, zpow_zero]

/-! ## `Π_{1,1}` in `SL(2, ℤ)` -/

/-- The matrix of `x`. -/
def A0 : SL(2, ℤ) := ⟨!![2, 1; 1, 1], by decide⟩

/-- The matrix of `y`. -/
def B0 : SL(2, ℤ) := ⟨!![2, -1; -1, 1], by decide⟩

/-- `x ↦ (2, 1; 1, 1)`, `y ↦ (2, −1; −1, 1)`: a representation of `Π_{1,1}` in `SL(2, ℤ)`. -/
def rep : F →* SL(2, ℤ) := FreeGroup.lift fun b => cond b B0 A0

lemma rep_gx : rep gx = A0 := FreeGroup.lift_apply_of

lemma rep_gy : rep gy = B0 := FreeGroup.lift_apply_of

lemma A0_mul (g : SL(2, ℤ)) :
    (A0 * g) 0 0 = 2 * g 0 0 + g 1 0 ∧ (A0 * g) 1 0 = g 0 0 + g 1 0 := by
  constructor
  · rw [mul_entry]; change 2 * _ + 1 * _ = _; ring
  · rw [mul_entry]; change 1 * _ + 1 * _ = _; ring

lemma A0_inv_mul (g : SL(2, ℤ)) :
    (A0⁻¹ * g) 0 0 = g 0 0 - g 1 0 ∧ (A0⁻¹ * g) 1 0 = -g 0 0 + 2 * g 1 0 := by
  have := A0_mul (A0⁻¹ * g)
  rw [mul_inv_cancel_left] at this
  omega

lemma B0_mul (g : SL(2, ℤ)) :
    (B0 * g) 0 0 = 2 * g 0 0 - g 1 0 ∧ (B0 * g) 1 0 = -g 0 0 + g 1 0 := by
  constructor
  · rw [mul_entry]; change 2 * _ + -1 * _ = _; ring
  · rw [mul_entry]; change -1 * _ + 1 * _ = _; ring

lemma B0_inv_mul (g : SL(2, ℤ)) :
    (B0⁻¹ * g) 0 0 = g 0 0 + g 1 0 ∧ (B0⁻¹ * g) 1 0 = g 0 0 + 2 * g 1 0 := by
  have := B0_mul (B0⁻¹ * g)
  rw [mul_inv_cancel_left] at this
  omega

/-- The representation is faithful: ping-pong on the four half-open arcs of the line between
`−1`, `0`, `1`, `∞`. -/
theorem rep_injective : Function.Injective rep := by
  let X : Bool → Set SL(2, ℤ) := fun b =>
    cond b {g | g 0 0 * g 1 0 < -(g 1 0 * g 1 0) ∨ g 1 0 = 0}
      {g | g 1 0 * g 1 0 ≤ g 0 0 * g 1 0 ∧ g 1 0 ≠ 0}
  let Y : Bool → Set SL(2, ℤ) := fun b =>
    cond b {g | 0 ≤ g 0 0 * g 1 0 ∧ g 0 0 * g 1 0 < g 1 0 * g 1 0}
      {g | -(g 1 0 * g 1 0) ≤ g 0 0 * g 1 0 ∧ g 0 0 * g 1 0 < 0}
  have sgn : ∀ p q : ℤ, p * q < -(q * q) → 0 < p * p + p * q := by
    intro p q h
    have h1 : 0 < q * q := by
      rcases eq_or_ne q 0 with rfl | h1
      · simp at h
      · exact mul_self_pos.2 h1
    have h2 : 0 < (q * q) * (p * p + p * q) := by nlinarith
    exact (mul_pos_iff_of_pos_left h1).1 h2
  have sgn' : ∀ p q : ℤ, q * q < p * q → 0 < p * p - p * q := by
    intro p q h
    have h1 : 0 < q * q := by
      rcases eq_or_ne q 0 with rfl | h1
      · simp at h
      · exact mul_self_pos.2 h1
    have h2 : 0 < (q * q) * (p * p - p * q) := by nlinarith
    exact (mul_pos_iff_of_pos_left h1).1 h2
  refine FreeGroup.injective_lift_of_ping_pong (α := SL(2, ℤ)) _ X Y ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_ | _)
    · exact ⟨A0, by change _ ∧ _; decide⟩
    · exact ⟨1, by change _ ∨ _; decide⟩
  · have h : Disjoint (X false) (X true) := by
      rw [Set.disjoint_left]
      rintro g ⟨h1, h1'⟩ (h2 | h2)
      · nlinarith [mul_self_nonneg (g 1 0)]
      · exact h1' h2
    rintro (_ | _) (_ | _) hij
    · exact absurd rfl hij
    · exact h
    · exact h.symm
    · exact absurd rfl hij
  · have h : Disjoint (Y false) (Y true) := by
      rw [Set.disjoint_left]
      rintro g ⟨h1, h1'⟩ ⟨h2, h2'⟩
      linarith
    rintro (_ | _) (_ | _) hij
    · exact absurd rfl hij
    · exact h
    · exact h.symm
    · exact absurd rfl hij
  · rintro (_ | _) (_ | _) <;> rw [Set.disjoint_left]
    · rintro g ⟨h1, h1'⟩ ⟨h2, h2'⟩
      nlinarith [mul_self_nonneg (g 1 0)]
    · rintro g ⟨h1, h1'⟩ ⟨h2, h2'⟩
      linarith
    · rintro g (h1 | h1) ⟨h2, h2'⟩
      · linarith
      · rw [h1] at h2'
        simp at h2'
    · rintro g (h1 | h1) ⟨h2, h2'⟩
      · nlinarith [mul_self_nonneg (g 1 0)]
      · rw [h1] at h2'
        simp at h2'
  · rintro (_ | _) _ ⟨g, hg, rfl⟩
    · change ¬ (-(g 1 0 * g 1 0) ≤ g 0 0 * g 1 0 ∧ g 0 0 * g 1 0 < 0) at hg
      change (A0 * g) 1 0 * (A0 * g) 1 0 ≤ (A0 * g) 0 0 * (A0 * g) 1 0 ∧ (A0 * g) 1 0 ≠ 0
      rw [(A0_mul g).1, (A0_mul g).2]
      have h0 := col_ne_zero g
      generalize g 0 0 = p at *
      generalize g 1 0 = q at *
      rcases lt_or_ge (p * q) (-(q * q)) with h | h
      · have h1 := sgn p q h
        refine ⟨by nlinarith, fun h2 => ?_⟩
        rw [← mul_add, h2, mul_zero] at h1
        exact lt_irrefl _ h1
      · have h1 : 0 ≤ p * q := not_lt.1 fun h2 => hg ⟨h, h2⟩
        refine ⟨by nlinarith [mul_self_nonneg p], fun h2 => ?_⟩
        have h3 : p * p + q * q = 0 := by
          have : (p + q) * (p + q) = 0 := by rw [h2, mul_zero]
          nlinarith [mul_self_nonneg p, mul_self_nonneg q]
        rcases h0 with h0 | h0
        · nlinarith [mul_self_pos.2 h0, mul_self_nonneg q]
        · nlinarith [mul_self_pos.2 h0, mul_self_nonneg p]
    · change ¬ (0 ≤ g 0 0 * g 1 0 ∧ g 0 0 * g 1 0 < g 1 0 * g 1 0) at hg
      change (B0 * g) 0 0 * (B0 * g) 1 0 < -((B0 * g) 1 0 * (B0 * g) 1 0) ∨ (B0 * g) 1 0 = 0
      rw [(B0_mul g).1, (B0_mul g).2]
      have h0 := col_ne_zero g
      generalize g 0 0 = p at *
      generalize g 1 0 = q at *
      by_cases h2 : -p + q = 0
      · exact .inr h2
      · left
        have h3 : 0 < p * p - p * q := by
          rcases lt_or_ge (p * q) 0 with h | h
          · nlinarith [mul_self_nonneg p]
          · have h1 : q * q ≤ p * q := not_lt.1 fun h2 => hg ⟨h, h2⟩
            rcases h1.lt_or_eq with h1 | h1
            · exact sgn' p q h1
            · have h4 : q * (-p + q) = 0 := by linear_combination h1
              have h5 := (mul_eq_zero.1 h4).resolve_right h2
              rw [h5] at h0 ⊢
              have := mul_self_pos.2 (h0.resolve_right fun h => h rfl)
              linarith
        nlinarith
  · rintro (_ | _) _ ⟨g, hg, rfl⟩
    · change ¬ (g 1 0 * g 1 0 ≤ g 0 0 * g 1 0 ∧ g 1 0 ≠ 0) at hg
      change -((A0⁻¹ * g) 1 0 * (A0⁻¹ * g) 1 0) ≤ (A0⁻¹ * g) 0 0 * (A0⁻¹ * g) 1 0 ∧
        (A0⁻¹ * g) 0 0 * (A0⁻¹ * g) 1 0 < 0
      rw [(A0_inv_mul g).1, (A0_inv_mul g).2]
      have h0 := col_ne_zero g
      generalize g 0 0 = p at *
      generalize g 1 0 = q at *
      by_cases h : q = 0
      · rw [h] at h0 ⊢
        have := mul_self_pos.2 (h0.resolve_right fun h => h rfl)
        constructor <;> nlinarith
      · have h1 : p * q < q * q := not_le.1 fun h2 => hg ⟨h2, h⟩
        constructor <;> nlinarith [mul_self_nonneg (p - q), mul_self_nonneg (p - 2 * q)]
    · change ¬ (g 0 0 * g 1 0 < -(g 1 0 * g 1 0) ∨ g 1 0 = 0) at hg
      push Not at hg
      change 0 ≤ (B0⁻¹ * g) 0 0 * (B0⁻¹ * g) 1 0 ∧
        (B0⁻¹ * g) 0 0 * (B0⁻¹ * g) 1 0 < (B0⁻¹ * g) 1 0 * (B0⁻¹ * g) 1 0
      rw [(B0_inv_mul g).1, (B0_inv_mul g).2]
      obtain ⟨h1, h2⟩ := hg
      have h3 := mul_self_pos.2 h2
      constructor <;> nlinarith [mul_self_nonneg (g 0 0 + g 1 0)]

lemma neg_one_ne (u : F) : rep u ≠ -1 := by
  intro h
  have h1 : u ^ 2 = 1 := rep_injective (by rw [map_pow, h, neg_one_sq, map_one])
  have h2 : u = 1 := torsion_free (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h1⟩)
  rw [h2, map_one] at h
  exact absurd h (by decide)

lemma tr_rep_ne_zero (u : F) : tr (rep u) ≠ 0 := by
  intro h
  refine neg_one_ne (u ^ 2) ?_
  rw [map_pow, sq]
  have hd := det_entry (rep u)
  rw [tr] at h
  have h1 : rep u 1 1 = -rep u 0 0 := by linarith
  rw [h1] at hd
  ext i j
  fin_cases i <;> fin_cases j
  · change (rep u * rep u) 0 0 = -1
    rw [mul_entry]
    linear_combination -hd
  · change (rep u * rep u) 0 1 = 0
    rw [mul_entry, h1]
    ring
  · change (rep u * rep u) 1 0 = 0
    rw [mul_entry, h1]
    ring
  · change (rep u * rep u) 1 1 = -1
    rw [mul_entry, h1]
    linear_combination -hd

/-! ## The equation of Markov -/

lemma tr_comm (A B : SL(2, ℤ)) : tr (A * B * A⁻¹ * B⁻¹) =
    tr A ^ 2 + tr B ^ 2 + tr (A * B) ^ 2 - tr A * tr B * tr (A * B) - 2 := by
  obtain ⟨a1, a2, a3, a4⟩ := inv_entry A
  obtain ⟨b1, b2, b3, b4⟩ := inv_entry B
  have hA := det_entry A
  have hB := det_entry B
  simp only [tr, mul_entry, a1, a2, a3, a4, b1, b2, b3, b4]
  linear_combination (A 0 0 + A 1 1) ^ 2 * hB + (B 0 0 + B 1 1) ^ 2 * hA
    - 2 * ((B 0 0 * B 1 1 - B 0 1 * B 1 0) * hA + hB)

lemma tr_mul_inv (A B : SL(2, ℤ)) : tr (B * A⁻¹) = tr A * tr B - tr (A * B) := by
  obtain ⟨a1, a2, a3, a4⟩ := inv_entry A
  simp only [tr, mul_entry, a1, a2, a3, a4]
  ring

lemma tr_mul_comm (A B : SL(2, ℤ)) : tr (B * A) = tr (A * B) := by
  simp only [tr, mul_entry]
  ring

lemma tr_mul_mul (A B : SL(2, ℤ)) : tr (A * (B * A)) = tr A * tr (A * B) - tr B := by
  have hA := det_entry A
  simp only [tr, mul_entry]
  linear_combination (-(B 0 0 + B 1 1)) * hA

lemma markov_sorted {x y z : ℤ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : x * x + y * y + z * z = x * y * z) : x * y - z < z ∨ (x = 3 ∧ y = 3 ∧ z = 3) := by
  by_contra! hc
  obtain ⟨h1, h2⟩ := hc
  have h3 : 0 ≤ (z - y) * (x * y - z - y) :=
    mul_nonneg (by linarith) (by linarith)
  have h4 : x * (y * y) ≤ 2 * (y * y) + x * x := by nlinarith
  have h5 : x * x ≤ y * y := mul_self_le_mul_self hx.le hxy
  have hy : 0 < y * y := mul_self_pos.2 (by linarith)
  have h6 : x ≤ 3 := by
    by_contra! h6
    nlinarith
  obtain rfl | rfl | rfl : x = 1 ∨ x = 2 ∨ x = 3 := by omega
  · nlinarith [mul_self_nonneg (y - z)]
  · nlinarith [mul_self_nonneg (y - z)]
  · have h7 : y ≤ 3 := by nlinarith
    obtain rfl : y = 3 := le_antisymm h7 hxy
    have h8 : (z - 3) * (z - 6) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h8 with h9 | h9
    · exact h2 rfl rfl (by linarith)
    · linarith

lemma markov_pos {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x * x + y * y + z * z = x * y * z) :
    x * y - z < z ∨ x * z - y < y ∨ y * z - x < x ∨ (x = 3 ∧ y = 3 ∧ z = 3) := by
  have key := @markov_sorted
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  · rcases key hx h1 h2 h with h | h
    · exact .inl h
    · exact .inr (.inr (.inr h))
  · rcases key hx h1 h2 h with h | h
    · exact .inl h
    · exact .inr (.inr (.inr h))
  · rcases key hx h3 h2 (by linear_combination h) with h | ⟨a, b, c⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr ⟨a, c, b⟩))
  · rcases key hz h3 h1 (by linear_combination h) with h | ⟨a, b, c⟩
    · exact .inr (.inl (by linarith [mul_comm z x]))
    · exact .inr (.inr (.inr ⟨b, c, a⟩))
  · rcases key hy h1 h3 (by linear_combination h) with h | ⟨a, b, c⟩
    · exact .inl (by linarith [mul_comm y x])
    · exact .inr (.inr (.inr ⟨b, a, c⟩))
  · rcases key hy h2 h3 (by linear_combination h) with h | ⟨a, b, c⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨c, a, b⟩))
  · rcases key hz h2 h1 (by linear_combination h) with h | ⟨a, b, c⟩
    · exact .inr (.inr (.inl (by linarith [mul_comm z y])))
    · exact .inr (.inr (.inr ⟨c, b, a⟩))
  · rcases key hz h2 h1 (by linear_combination h) with h | ⟨a, b, c⟩
    · exact .inr (.inr (.inl (by linarith [mul_comm z y])))
    · exact .inr (.inr (.inr ⟨c, b, a⟩))

lemma abs_other {a b c : ℤ} (hc : c ≠ 0) (h : a * a + b * b + c * c = a * b * c) :
    |a * b - c| = |a| * |b| - |c| := by
  have h1 : 0 ≤ c * (a * b - c) := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  have h2 : |c| * |a * b - c| = |c| * (|a| * |b| - |c|) := by
    have e : |c| * (|a| * |b| - |c|) = |c * (a * b)| - c * c := by
      rw [mul_sub, abs_mul_abs_self, abs_mul, abs_mul]
    rw [← abs_mul, abs_of_nonneg h1, e,
      abs_of_nonneg (a := c * (a * b)) (by nlinarith [mul_self_nonneg c])]
    ring
  exact mul_left_cancel₀ (abs_pos.2 hc).ne' h2

/-- The descent of Markov: a solution without zero is made smaller by one of the three
involutions, or it is `(±3, ±3, ±3)`. -/
lemma markov {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * a + b * b + c * c = a * b * c) :
    |a * b - c| < |c| ∨ |a * c - b| < |b| ∨ |b * c - a| < |a| ∨
      (|a| = 3 ∧ |b| = 3 ∧ |c| = 3) := by
  have h0 : 0 ≤ a * b * c := by
    rw [← h]
    nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
  have h1 : |a| * |a| + |b| * |b| + |c| * |c| = |a| * |b| * |c| := by
    rw [abs_mul_abs_self, abs_mul_abs_self, abs_mul_abs_self, ← abs_mul, ← abs_mul,
      abs_of_nonneg h0, h]
  rw [abs_other hc h, abs_other hb (a := a) (b := c) (by linear_combination h),
    abs_other ha (a := b) (b := c) (by linear_combination h)]
  exact markov_pos (abs_pos.2 ha) (abs_pos.2 hb) (abs_pos.2 hc) h1

/-! ## The smallest solution -/

lemma upp_entry (m : ℤ) : upp (.ofAdd m) 0 0 = 1 ∧ upp (.ofAdd m) 0 1 = m ∧
    upp (.ofAdd m) 1 0 = 0 ∧ upp (.ofAdd m) 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩

lemma ext_entry {A B : SL(2, ℤ)} (h1 : A 0 0 = B 0 0) (h2 : A 0 1 = B 0 1) (h3 : A 1 0 = B 1 0)
    (h4 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Two matrices of traces `3, 3, 3` with the commutator of `A0`, `B0` are conjugate to them by a
translation. -/
lemma conj_of_traces {A B : SL(2, ℤ)} (h : A * B * A⁻¹ * B⁻¹ = A0 * B0 * A0⁻¹ * B0⁻¹)
    (ha : tr A = 3) (hb : tr B = 3) (hc : tr (A * B) = 3) :
    ∃ m : ℤ, A = upp (.ofAdd m) * A0 * (upp (.ofAdd m))⁻¹ ∧
      B = upp (.ofAdd m) * B0 * (upp (.ofAdd m))⁻¹ := by
  have h' : A * B = (A0 * B0 * A0⁻¹ * B0⁻¹) * (B * A) := by rw [← h]; group
  have k1 : (A0 * B0 * A0⁻¹ * B0⁻¹) 0 0 = -1 := by decide
  have k2 : (A0 * B0 * A0⁻¹ * B0⁻¹) 0 1 = -6 := by decide
  have k3 : (A0 * B0 * A0⁻¹ * B0⁻¹) 1 0 = 0 := by decide
  have k4 : (A0 * B0 * A0⁻¹ * B0⁻¹) 1 1 = -1 := by decide
  have e1 := congrArg (fun M : SL(2, ℤ) => M 0 0) h'
  have e3 := congrArg (fun M : SL(2, ℤ) => M 1 0) h'
  have e4 := congrArg (fun M : SL(2, ℤ) => M 1 1) h'
  simp only [mul_entry (A0 * B0 * A0⁻¹ * B0⁻¹), k1, k2, k3, k4] at e1 e3 e4
  simp only [mul_entry] at e1 e3 e4
  have dA := det_entry A
  have dB := det_entry B
  simp only [tr, mul_entry] at ha hb hc
  have main : A 1 0 = 1 ∧ B 1 0 = -1 ∧ B 0 0 = 4 - A 0 0 := by
    have ha' : A 1 1 = 3 - A 0 0 := by linarith
    have hb' : B 1 1 = 3 - B 0 0 := by linarith
    rw [ha'] at dA e3 e4 hc
    rw [hb'] at dB e1 e3 e4 hc
    generalize A 0 0 = a at *
    generalize A 0 1 = b at *
    generalize A 1 0 = c at *
    generalize B 0 0 = a' at *
    generalize B 0 1 = b' at *
    generalize B 1 0 = c' at *
    have f1 : c' * a + (3 - a') * c = -1 := by linarith
    have f2 : c * a' + (3 - a) * c' = 1 := by linarith
    have f3 : c' = -c := by linarith
    rw [f3] at f1 dB e4
    have f4 : c * (a + a' - 3) = 1 := by linear_combination -f1
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 f4 with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact ⟨g1, by rw [f3, g1], by linarith⟩
    · exfalso
      rw [g1] at dA dB e4
      have g3 : a' = 2 - a := by linarith
      rw [g3] at dB e4
      have : (6 : ℤ) = 0 := by linear_combination e4 - dA - dB
      exact absurd this (by decide)
  obtain ⟨m1, m2, m3⟩ := main
  refine ⟨A 0 0 - 2, ?_, ?_⟩
  · obtain ⟨u1, u2, u3, u4⟩ := upp_entry (A 0 0 - 2)
    obtain ⟨i1, i2, i3, i4⟩ := inv_entry (upp (.ofAdd (A 0 0 - 2)))
    have a1 : A0 0 0 = 2 := rfl
    have a2 : A0 0 1 = 1 := rfl
    have a3 : A0 1 0 = 1 := rfl
    have a4 : A0 1 1 = 1 := rfl
    have hd : A 1 1 = 3 - A 0 0 := by linarith
    have hbb : A 0 1 = A 0 0 * (3 - A 0 0) - 1 := by
      rw [m1, hd] at dA
      linarith
    apply ext_entry <;>
      simp only [mul_entry, u1, u2, u3, u4, i1, i2, i3, i4, a1, a2, a3, a4, m1, hd, hbb] <;> ring
  · obtain ⟨u1, u2, u3, u4⟩ := upp_entry (A 0 0 - 2)
    obtain ⟨i1, i2, i3, i4⟩ := inv_entry (upp (.ofAdd (A 0 0 - 2)))
    have a1 : B0 0 0 = 2 := rfl
    have a2 : B0 0 1 = -1 := rfl
    have a3 : B0 1 0 = -1 := rfl
    have a4 : B0 1 1 = 1 := rfl
    have hd : B 1 1 = A 0 0 - 1 := by linarith
    have hbb : B 0 1 = 1 - (4 - A 0 0) * (A 0 0 - 1) := by
      rw [m2, hd, m3] at dB
      linarith
    apply ext_entry <;>
      simp only [mul_entry, u1, u2, u3, u4, i1, i2, i3, i4, a1, a2, a3, a4, m2, m3, hd, hbb] <;>
      ring

/-- `ρ̃` acts, in the representation, by the conjugation by `(1, −1; 0, 1)`. -/
lemma rep_rA_zpow (m : ℤ) (w : F) :
    rep ((rA ^ (-m)) w) = upp (.ofAdd m) * rep w * (upp (.ofAdd m))⁻¹ := by
  have h1 : ∀ w, rep (rA w) = upp (.ofAdd (-1)) * rep w * (upp (.ofAdd (-1)))⁻¹ := by
    let f : F →* SL(2, ℤ) := rep.comp rA.toMonoidHom
    let g : F →* SL(2, ℤ) := (MulAut.conj (upp (.ofAdd (-1)))).toMonoidHom.comp rep
    have h : f = g := by
      ext1 b
      cases b
      · change rep (rA gx) = _ * rep gx * _
        rw [rA_gx, map_inv, rep_gx, rep_gy]
        decide
      · change rep (rA gy) = _ * rep gy * _
        rw [rA_gy, map_mul, rep_gx, rep_gy]
        decide
    exact fun w => DFunLike.congr_fun h w
  let P : ℤ → Prop := fun k => ∀ w, rep ((rA ^ k) w) =
    upp (.ofAdd (-k)) * rep w * (upp (.ofAdd (-k)))⁻¹
  have hadd : ∀ k l, P k → P l → P (k + l) := by
    intro k l hk hl w
    rw [zpow_add, MulAut.mul_apply, hk, hl, neg_add, ofAdd_add, map_mul, mul_inv_rev]
    group
  have hP1 : P 1 := fun w => by rw [zpow_one, h1]
  have hPn : P (-1) := by
    intro w
    have h2 := h1 (rA⁻¹ w)
    rw [MulAut.apply_inv_self] at h2
    rw [zpow_neg_one, h2, neg_neg, ofAdd_neg, map_inv]
    group
  have hP0 : P 0 := fun w => by
    rw [zpow_zero, MulAut.one_apply, neg_zero, ofAdd_zero, map_one, one_mul, inv_one, mul_one]
  have hP : ∀ k, P k := by
    intro k
    induction k using Int.induction_on with
    | zero => exact hP0
    | succ n ih => exact hadd _ _ ih hP1
    | pred n ih => exact hadd _ _ ih hPn
  have := hP (-m) w
  rwa [neg_neg] at this

/-! ## The automorphisms that fix `l₀′` -/

lemma abs_three {a : ℤ} (h : |a| = 3) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ a = e * 3 := by
  rcases (abs_eq (by norm_num)).1 h with h | h
  · exact ⟨1, .inl rfl, h⟩
  · exact ⟨-1, .inr rfl, h⟩

lemma rep_comm {φ : MulAut F} (h : φ ell = ell) :
    rep (φ gx) * rep (φ gy) * (rep (φ gx))⁻¹ * (rep (φ gy))⁻¹ = A0 * B0 * A0⁻¹ * B0⁻¹ := by
  have h1 := congrArg (fun w => (rep w)⁻¹) h
  simpa only [ell, map_inv, map_mul, inv_inv, rep_gx, rep_gy] using h1

lemma sign_cases (M : SL(2, ℤ)) (h : |tr M| = 3) : ∃ N : SL(2, ℤ), tr N = 3 ∧ (M = N ∨ M = -N) := by
  rcases (abs_eq (by norm_num)).1 h with h | h
  · exact ⟨M, h, .inl rfl⟩
  · exact ⟨-M, by rw [tr_neg, h, neg_neg], .inr (neg_neg M).symm⟩

/-- An automorphism that fixes `l₀′` and has traces `±3, ±3, ±3` is a power of `ρ̃`. -/
lemma mem_range_of_three {φ : MulAut F} (h : φ ell = ell) (ha : |tr (rep (φ gx))| = 3)
    (hb : |tr (rep (φ gy))| = 3) (hc : |tr (rep (φ gx) * rep (φ gy))| = 3) :
    ∃ k : ℤ, φ = rA ^ k := by
  have hcomm := rep_comm h
  have hK : tr (A0 * B0 * A0⁻¹ * B0⁻¹) = -2 := by decide
  have hm := tr_comm (rep (φ gx)) (rep (φ gy))
  rw [hcomm, hK] at hm
  obtain ⟨A, hA3, hA⟩ := sign_cases _ ha
  obtain ⟨B, hB3, hB⟩ := sign_cases _ hb
  have hAB : A * B * A⁻¹ * B⁻¹ = A0 * B0 * A0⁻¹ * B0⁻¹ := by
    rw [← hcomm]
    have n1 : ∀ M : SL(2, ℤ), (-M)⁻¹ = -M⁻¹ := fun M => by
      rw [inv_eq_iff_mul_eq_one, neg_mul_neg, mul_inv_cancel]
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rw [hA, hB] <;>
      simp only [n1, neg_mul, mul_neg, neg_neg]
  have hm' := tr_comm A B
  rw [hAB, hK, hA3, hB3] at hm'
  have hc' : |tr (A * B)| = 3 := by
    rw [← hc]
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rw [hA, hB] <;>
      simp only [neg_mul, mul_neg, neg_neg, tr_neg, abs_neg]
  have hC3 : tr (A * B) = 3 := by
    rcases (abs_eq (by norm_num)).1 hc' with h | h
    · exact h
    · rw [h] at hm'
      norm_num at hm'
  obtain ⟨m, h1, h2⟩ := conj_of_traces hAB hA3 hB3 hC3
  have key : ∀ (w u : F) (M : SL(2, ℤ)), (rep u = M ∨ rep u = -M) →
      M = upp (.ofAdd m) * rep w * (upp (.ofAdd m))⁻¹ → u = (rA ^ (-m)) w := by
    intro w u M h3 h4
    rw [← rep_rA_zpow] at h4
    rcases h3 with h3 | h3
    · exact rep_injective (h3.trans h4)
    · refine absurd ?_ (neg_one_ne (u * ((rA ^ (-m)) w)⁻¹))
      rw [map_mul, map_inv, h3, h4, neg_mul, mul_inv_cancel]
  refine ⟨-m, aut_ext ?_ ?_⟩
  · exact key gx _ A hA (by rw [rep_gx]; exact h1)
  · exact key gy _ B hB (by rw [rep_gy]; exact h2)

/-- The automorphisms of `Π_{1,1}` given by the products of `ρ̃` and `σ̃`. -/
def genA : Subgroup (MulAut F) := Subgroup.closure {rA, sA}

lemma rA_mem : rA ∈ genA := Subgroup.subset_closure (.inl rfl)

lemma sA_mem : sA ∈ genA := Subgroup.subset_closure (.inr rfl)

lemma genA_ell {ψ : MulAut F} (h : ψ ∈ genA) : ψ ell = ell := by
  have h1 : genA ≤ MulAction.stabilizer (MulAut F) ell := by
    rw [genA, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact rA_ell
    · exact sA_ell
  exact h1 h

lemma mul_app (φ ψ : MulAut F) (w : F) : (φ * ψ) w = φ (ψ w) := rfl

lemma moves : (rA * sA) gx = gx * gy ∧ (rA * sA) gy = gy ∧ (sA * rA) gx = gx ∧
    (sA * rA) gy = gy * gx⁻¹ := by
  simp only [MulAut.mul_apply, map_inv, map_mul, rA_gx, rA_gy, sA_gx, sA_gy]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> group

lemma moves_inv : (sA * rA)⁻¹ gx = gx ∧ (sA * rA)⁻¹ gy = gy * gx := by
  obtain ⟨-, -, h1, h2⟩ := moves
  refine ⟨(sA * rA).injective ?_, (sA * rA).injective ?_⟩
  · rw [MulAut.apply_inv_self, h1]
  · rw [MulAut.apply_inv_self, map_mul, h1, h2, inv_mul_cancel_right]

/-- An automorphism of `Π_{1,1}` that fixes `l₀′` is a product of `ρ̃^{±1}` and `σ̃^{±1}`. -/
theorem mem_genA (n : ℕ) : ∀ φ : MulAut F, φ ell = ell →
    (tr (rep (φ gx))).natAbs + (tr (rep (φ gy))).natAbs +
      (tr (rep (φ gx) * rep (φ gy))).natAbs ≤ n → φ ∈ genA := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro φ h hn
    have hm := tr_comm (rep (φ gx)) (rep (φ gy))
    rw [rep_comm h, show tr (A0 * B0 * A0⁻¹ * B0⁻¹) = -2 by decide] at hm
    have step : ∀ ψ ∈ genA, (tr (rep ((φ * ψ) gx))).natAbs + (tr (rep ((φ * ψ) gy))).natAbs +
        (tr (rep ((φ * ψ) gx) * rep ((φ * ψ) gy))).natAbs <
        (tr (rep (φ gx))).natAbs + (tr (rep (φ gy))).natAbs +
          (tr (rep (φ gx) * rep (φ gy))).natAbs → φ ∈ genA := by
      intro ψ hψ hlt
      have h1 : (φ * ψ) ell = ell := by rw [MulAut.mul_apply, genA_ell hψ, h]
      have h2 := ih _ (hlt.trans_le hn) (φ * ψ) h1 le_rfl
      have h3 := mul_mem h2 (inv_mem hψ)
      rwa [mul_inv_cancel_right] at h3
    have hz : tr (rep (φ gx) * rep (φ gy)) ≠ 0 := by
      rw [← map_mul]
      exact tr_rep_ne_zero _
    have hsr : sA * rA ∈ genA := mul_mem sA_mem rA_mem
    obtain ⟨m1, m2, m3, m4⟩ := moves
    obtain ⟨m5, m6⟩ := moves_inv
    rcases markov (tr_rep_ne_zero (φ gx)) (tr_rep_ne_zero (φ gy)) hz (by linear_combination -hm)
      with h1 | h1 | h1 | ⟨h1, h2, h3⟩
    · refine step _ hsr ?_
      rw [mul_app φ, mul_app φ, m3, m4, map_mul φ, map_inv φ, map_mul rep,
        map_inv rep, tr_mul_inv, ← mul_assoc, tr_conj]
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h1
      omega
    · refine step _ (inv_mem hsr) ?_
      rw [mul_app φ, mul_app φ, m5, m6, map_mul φ, map_mul rep, tr_mul_comm,
        tr_mul_mul]
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h1
      omega
    · refine step _ (mul_mem rA_mem sA_mem) ?_
      rw [mul_app φ, mul_app φ, m1, m2, map_mul φ, map_mul rep,
        tr_mul_comm (rep (φ gy)) (rep (φ gx) * rep (φ gy)), tr_mul_mul,
        tr_mul_comm (rep (φ gx)) (rep (φ gy))]
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h1
      omega
    · obtain ⟨k, rfl⟩ := mem_range_of_three h h1 h2 h3
      exact zpow_mem rA_mem k

lemma genA_le : genA ≤ action.range := by
  rw [genA, Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact ⟨rT, action_generators.1⟩
  · exact ⟨sT, action_generators.2.1⟩

/-! ## The normaliser of `L`, and the exterior automorphisms -/

/-- The loop subgroup `L = ⟨l₀′⟩` of `Π_{1,1}`, page 239. -/
@[montpellier "140-4, 239"]
def L : Subgroup F := Subgroup.zpowers ell

/-- The automorphisms `φ` of `Π_{1,1}` with `φ(L) = L`: the right-hand side of (41), page 239.
The page writes `Norm_{Aut_lac(Π_{1,1})}(L)`; as `Π_{1,1}` has trivial centre, this is the condition
`φ(L) = L`, which implies `φ ∈ Aut_lac`. -/
@[montpellier "140-4, 239"]
def normL : Subgroup (MulAut F) where
  carrier := {φ | L.map φ.toMonoidHom = L}
  one_mem' := L.map_id
  mul_mem' {φ ψ} hφ hψ := by
    change L.map ((φ.toMonoidHom).comp ψ.toMonoidHom) = L
    rw [← Subgroup.map_map, hψ, hφ]
  inv_mem' {φ} hφ := by
    change L.map (φ⁻¹).toMonoidHom = L
    conv_lhs => rw [← hφ]
    rw [Subgroup.map_map, show (φ⁻¹).toMonoidHom.comp φ.toMonoidHom = MonoidHom.id F from
      MonoidHom.ext fun w => MulAut.inv_apply_self _ φ w, Subgroup.map_id]

lemma mem_normL {φ : MulAut F} : φ ∈ normL ↔ φ ell = ell ∨ φ ell = ell⁻¹ := by
  have h0 : φ ∈ normL ↔ Subgroup.zpowers (φ ell) = Subgroup.zpowers ell := by
    change (Subgroup.zpowers ell).map φ.toMonoidHom = Subgroup.zpowers ell ↔ _
    rw [MonoidHom.map_zpowers]
    rfl
  rw [h0]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (h ▸ Subgroup.mem_zpowers (φ ell))
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (h.symm ▸ Subgroup.mem_zpowers ell)
    have h1 : k * m = 1 := ell_zpow_injective (by
      change ell ^ (k * m) = ell ^ (1 : ℤ)
      rw [zpow_mul, hk, hm, zpow_one])
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 h1 with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact .inl (by rw [← hk, h2, zpow_one])
    · exact .inr (by rw [← hk, h2, zpow_neg_one])
  · rintro (h | h)
    · rw [h]
    · rw [h, Subgroup.zpowers_inv]

lemma range_action : action.range = normL := by
  apply le_antisymm
  · rw [action, MonoidHom.range_comp, MonoidHom.range_eq_top.2 glPresentation28.symm.surjective,
      ← PresentedGroup.closure_range_of, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine mem_normL.2 ?_
    fin_cases i
    · exact .inl ((congrArg (fun φ : MulAut F => φ ell) (hom28_0 ..)).trans rA_ell)
    · exact .inl ((congrArg (fun φ : MulAut F => φ ell) (hom28_1 ..)).trans sA_ell)
    · exact .inr ((congrArg (fun φ : MulAut F => φ ell) (hom28_2 ..)).trans tA_ell)
  · intro φ hφ
    rcases mem_normL.1 hφ with h | h
    · exact genA_le (mem_genA _ φ h le_rfl)
    · have h1 : (φ * tA) ell = ell := by rw [MulAut.mul_apply, tA_ell, map_inv, h, inv_inv]
      have h2 := mul_mem (genA_le (mem_genA _ _ h1 le_rfl))
        (inv_mem (⟨tT, action_generators.2.2⟩ : tA ∈ action.range))
      rwa [mul_inv_cancel_right] at h2

/-- The algebraic content of (41), page 239, with the Théorème of page 238: `GL(2, ℤ)~` acts
faithfully on `Π_{1,1}` and is the group of the automorphisms `φ` with `φ(L) = L`. The page has the
extended Teichmüller group `S𝒯_{1,1}` in place of `GL(2, ℤ)~`; it does not enter here. -/
@[montpellier "140-4, 238, 239"]
def normLEquiv : GLt ≃* normL :=
  (MonoidHom.ofInjective action_injective).trans (MulEquiv.subgroupCongr range_action)

lemma normLEquiv_apply (g : GLt) : (normLEquiv g : MulAut F) = action g := rfl

lemma conj_mul_inv (φ : MulAut F) (a : F) :
    (MulAut.conj a * φ)⁻¹ = MulAut.conj (φ⁻¹ a⁻¹) * φ⁻¹ := by
  rw [inv_eq_iff_mul_eq_one]
  ext1 w
  change a * φ (φ⁻¹ a⁻¹ * φ⁻¹ w * (φ⁻¹ a⁻¹)⁻¹) * a⁻¹ = w
  simp only [map_mul, map_inv, MulAut.apply_inv_self]
  group

/-- `Aut_lac(Π_{1,1})`: the automorphisms that send the loop subgroup `L` to one of its
conjugates. The pages use the notation without defining it; this definition is ours. -/
@[montpellier "140-4, 238"]
def autLac : Subgroup (MulAut F) where
  carrier := {φ | ∃ a : F, MulAut.conj a * φ ∈ normL}
  one_mem' := ⟨1, by rw [map_one, one_mul]; exact one_mem _⟩
  mul_mem' {φ ψ} := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * φ b, ?_⟩
    have h := mul_mem ha hb
    have h1 : φ * MulAut.conj b = MulAut.conj (φ b) * φ := by
      ext1 w
      simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
    rwa [show MulAut.conj a * φ * (MulAut.conj b * ψ) = MulAut.conj (a * φ b) * (φ * ψ) by
      rw [map_mul, mul_assoc, ← mul_assoc φ, h1]
      simp only [mul_assoc]] at h
  inv_mem' {φ} := by
    rintro ⟨a, ha⟩
    exact ⟨φ⁻¹ a⁻¹, conj_mul_inv φ a ▸ inv_mem ha⟩

/-- `φ` is in `Aut_lac` when `φ(L)` is a conjugate of `L`. -/
lemma mem_autLac {φ : MulAut F} :
    φ ∈ autLac ↔ ∃ a : F, L.map φ.toMonoidHom = L.map (MulAut.conj a).toMonoidHom := by
  have h : ∀ a : F, MulAut.conj a * φ ∈ normL ↔
      L.map φ.toMonoidHom = L.map (MulAut.conj a⁻¹).toMonoidHom := by
    intro a
    change L.map ((MulAut.conj a).toMonoidHom.comp φ.toMonoidHom) = L ↔ _
    have h1 : ((MulAut.conj a⁻¹).toMonoidHom.comp (MulAut.conj a).toMonoidHom) =
        MonoidHom.id F := MonoidHom.ext fun w => by simp [mul_assoc]
    have h2 : ((MulAut.conj a).toMonoidHom.comp (MulAut.conj a⁻¹).toMonoidHom) =
        MonoidHom.id F := MonoidHom.ext fun w => by simp [mul_assoc]
    rw [← Subgroup.map_map]
    constructor
    · intro h
      conv_rhs => rw [← h]
      rw [Subgroup.map_map, h1, Subgroup.map_id]
    · intro h
      rw [h, Subgroup.map_map, h2, Subgroup.map_id]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a⁻¹, (h a).1 ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a⁻¹, (h a⁻¹).2 (by rwa [inv_inv])⟩

lemma normL_le : normL ≤ autLac := fun φ h => ⟨1, by rwa [map_one, one_mul]⟩

/-- The inner automorphisms, in `Aut_lac(Π_{1,1})`. -/
def inn : Subgroup autLac := (MulAut.conj (G := F)).range.subgroupOf autLac

instance : inn.Normal := by
  have : (MulAut.conj (G := F)).range.Normal := ⟨by
    rintro _ ⟨a, rfl⟩ φ
    exact ⟨φ a, by
      ext1 w
      simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self]⟩⟩
  exact Subgroup.normal_subgroupOf

/-- `GL(2, ℤ)~ → Autext_lac(Π_{1,1})`. -/
def toExt : GLt →* autLac ⧸ inn :=
  (QuotientGroup.mk' inn).comp ((Subgroup.inclusion normL_le).comp normLEquiv.toMonoidHom)

lemma toExt_surjective : Function.Surjective toExt := by
  intro q
  obtain ⟨⟨φ, a, ha⟩, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g, hg⟩ := normLEquiv.surjective ⟨_, ha⟩
  refine ⟨g, QuotientGroup.eq.2 ?_⟩
  change (action g)⁻¹ * φ ∈ (MulAut.conj (G := F)).range
  rw [← normLEquiv_apply, hg]
  exact ⟨φ⁻¹ a⁻¹, by rw [conj_mul_inv, inv_mul_cancel_right]⟩

lemma ker_toExt : toExt.ker = proj.ker := by
  ext g
  have h0 : g ∈ toExt.ker ↔ action g ∈ (MulAut.conj (G := F)).range := by
    rw [MonoidHom.mem_ker]
    exact QuotientGroup.eq_one_iff _
  rw [h0]
  constructor
  · rintro ⟨a, ha⟩
    exact (ha ▸ induces_action g).unique (induces_conj a)
  · intro h
    rw [ker_proj] at h
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
    rw [map_zpow, action_w0_sq]
    exact zpow_mem (show MulAut.conj ell⁻¹ ∈ (MulAut.conj (G := F)).range from ⟨_, rfl⟩) k

/-- The algebraic content of (39), page 238, with `𝒯_{1,1} ≃ GL(2, ℤ)`:
`Autext_lac(Π_{1,1}) ≃ GL(2, ℤ)`, compatibly with `normLEquiv`. -/
@[montpellier "140-4, 238"]
def autextLacEquiv : autLac ⧸ inn ≃* GL (Fin 2) ℤ :=
  ((QuotientGroup.quotientKerEquivOfSurjective toExt toExt_surjective).symm.trans
    (QuotientGroup.quotientMulEquivOfEq ker_toExt)).trans
    (QuotientGroup.quotientKerEquivOfSurjective proj proj_surjective)

/-- The class of the action of `g ∈ GL(2, ℤ)~` corresponds to the matrix of `g`. -/
theorem autextLacEquiv_toExt (g : GLt) : autextLacEquiv (toExt g) = proj g := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective toExt toExt_surjective).symm (toExt g) =
      QuotientGroup.mk g := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [autextLacEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, h]
  rfl

end Grothendieck.Folder140_4PuncturedTorus
