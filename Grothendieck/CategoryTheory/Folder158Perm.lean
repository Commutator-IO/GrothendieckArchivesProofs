/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder158Inventory
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.Units.Opposite
import Grothendieck.Attr

/-!
# Folder 158, pp. 55–56: 5° for `Ep(E)`, and `Mon(E)`

Issue #414, step 1. `Grothendieck/CategoryTheory/Folder158Inventory.lean` proves 1°–4° and 6°
of p. 55 for the monoid `Ep(E)` of surjective endomorphisms of an infinite set `E`, and 1°, 6°
for the monoid `Mon(E)` of injective ones. This file adds 5° for `Ep(E)` and, for `Mon(E)`,
what p. 56 says: « `M°` satisfait aux propriétés `1°` à `6°` ».

## Main results

* `perm_eq_mul_involutions`: every permutation of a set is a product of two involutions.
* `ep_fifth` (p. 55–56, 5°): the `σ ∈ Aut(E)` with `fσ = f` for some `f ∈ Ep(E)` generate
  `Aut(E)`.
* `monOp_*` (p. 56): `Mon(E)°` satisfies 1°–6°: `monOp_mul_right_cancel`,
  `monOp_not_cofiltrant` (1°), `monOp_pseudoCofiltrant`, `monOp_minimal_inl`,
  `monOp_eq_one_of_mul`, `monOp_minimal_iff_card` (2°: the minimal `w` are those with
  `card (E − w(E)) = card E`), `monOp_minimal_iff_mul_perm` (3°), `monOp_exists_minimal_absorbed`
  (4°), `mon_fifth` (5°), `monOp_groupeEnveloppantTrivial` (6°); and `monOp_pow_injective`
  (condition c) of p. 33 for `Mon(E)`).

## Implementation notes

5° is proved through involutions. An involution `α` of an infinite `E` has `card E` orbits, so
`f = (E → E/α ≃ E)` is a surjection with `fα = f`; and every permutation `τ` is `βα` with `α, β`
involutions (on the orbit of a chosen `r`, `α(τⁿr) = τ⁻ⁿr`, `β = τα`). For `Mon(E)`, the
`σ` with `σf = f` for an injective `f` are those fixing `card E` points; an involution is the
product of two such, acting on two halves of its orbits.

## References

* A. Grothendieck, Folder 158, pp. 55–56 (reading `transcripts/158/158.modern.tex`, §6).
-/

@[expose] public section

namespace Grothendieck.Folder158

universe u

open Cardinal MulOpposite

variable {E : Type u}

/-! ## Orbits of a permutation -/

section Orbits

variable (τ : Equiv.Perm E)

/-- The orbits of `⟨τ⟩`. -/
abbrev Orb := Quotient (MulAction.orbitRel (Subgroup.zpowers τ) E)

/-- The orbit of `x`. -/
def orb (x : E) : Orb τ := Quotient.mk _ x

/-- The chosen point of the orbit of `x`. -/
noncomputable def rep (x : E) : E := (orb τ x).out

variable {τ}

theorem zpow_apply_add (a b : ℤ) (y : E) : (τ ^ a) ((τ ^ b) y) = (τ ^ (a + b)) y := by
  rw [zpow_add, Equiv.Perm.mul_apply]

theorem orb_zpow (k : ℤ) (x : E) : orb τ ((τ ^ k) x) = orb τ x :=
  Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨τ ^ k, Subgroup.zpow_mem_zpowers τ k⟩, rfl⟩)

theorem orb_rep (x : E) : orb τ (rep τ x) = orb τ x := Quotient.out_eq _

theorem rep_eq_of_orb {x y : E} (h : orb τ x = orb τ y) : rep τ x = rep τ y := by
  rw [rep, rep, h]

theorem exists_zpow_rep (x : E) : ∃ n : ℤ, x = (τ ^ n) (rep τ x) := by
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel
    (Subgroup.zpowers τ) E) x)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 g.property
  have hg' : (τ ^ k) x = rep τ x := by
    rw [hk]
    exact hg
  refine ⟨-k, ?_⟩
  rw [← hg', zpow_apply_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]

/-- `τⁿr ↦ τ⁻ⁿr`, `r` the chosen point of the orbit: a reflection of each orbit. -/
noncomputable def reflF (τ : Equiv.Perm E) (x : E) : E :=
  (τ ^ (-(exists_zpow_rep (τ := τ) x).choose)) (rep τ x)

theorem reflF_eq {x : E} {n : ℤ} (hx : x = (τ ^ n) (rep τ x)) :
    reflF τ x = (τ ^ (-n)) (rep τ x) := by
  have hm := (exists_zpow_rep (τ := τ) x).choose_spec
  set m := (exists_zpow_rep (τ := τ) x).choose
  have := congrArg (τ ^ (-m - n)) (hm.symm.trans hx)
  rw [zpow_apply_add, zpow_apply_add, show -m - n + m = -n by ring,
    show -m - n + n = -m by ring] at this
  exact this.symm

theorem rep_zpow (k : ℤ) (x : E) : rep τ ((τ ^ k) x) = rep τ x :=
  rep_eq_of_orb (orb_zpow k x)

theorem rep_rep (x : E) : rep τ (rep τ x) = rep τ x := rep_eq_of_orb (orb_rep x)

theorem reflF_involutive : Function.Involutive (reflF τ) := fun x => by
  obtain ⟨n, hn⟩ := exists_zpow_rep (τ := τ) x
  have h1 := reflF_eq hn
  have hr : rep τ (reflF τ x) = rep τ x := by rw [h1, rep_zpow, rep_rep]
  have h2 : reflF τ x = (τ ^ (-n)) (rep τ (reflF τ x)) := by rw [hr, h1]
  rw [reflF_eq h2, hr, neg_neg, ← hn]

theorem comp_reflF_involutive : Function.Involutive (τ ∘ reflF τ) := fun x => by
  obtain ⟨n, hn⟩ := exists_zpow_rep (τ := τ) x
  have h1 : (τ ∘ reflF τ) x = (τ ^ (1 + -n)) (rep τ x) := by
    rw [Function.comp_apply, reflF_eq hn, ← zpow_apply_add, zpow_one]
  have hr : rep τ ((τ ∘ reflF τ) x) = rep τ x := by rw [h1, rep_zpow, rep_rep]
  have h2 : (τ ∘ reflF τ) x = (τ ^ (1 + -n)) (rep τ ((τ ∘ reflF τ) x)) := by rw [hr, h1]
  rw [Function.comp_apply (f := τ), reflF_eq h2, hr]
  have h3 : τ ((τ ^ (-(1 + -n))) (rep τ x)) = (τ ^ (1 + -(1 + -n))) (rep τ x) := by
    rw [← zpow_apply_add, zpow_one]
  rw [h3, show (1 : ℤ) + -(1 + -n) = n by ring, ← hn]

/-- **Every permutation is a product of two involutions**: `τ = βα`, `α² = β² = 1`. -/
theorem perm_eq_mul_involutions (τ : Equiv.Perm E) :
    ∃ α β : Equiv.Perm E, α * α = 1 ∧ β * β = 1 ∧ τ = β * α := by
  refine ⟨(reflF_involutive (τ := τ)).toPerm _, (comp_reflF_involutive (τ := τ)).toPerm _, ?_,
    ?_, ?_⟩ <;> ext x
  · exact reflF_involutive x
  · exact comp_reflF_involutive x
  · change τ x = τ (reflF τ (reflF τ x))
    rw [reflF_involutive x]

end Orbits

/-! ## The orbits of an involution of an infinite set -/

section Involution

variable {α : Equiv.Perm E} (hα : α * α = 1)
include hα

theorem invol_apply (x : E) : α (α x) = x := by
  rw [← Equiv.Perm.mul_apply, hα, Equiv.Perm.one_apply]

theorem invol_zpow (n : ℤ) (x : E) : (α ^ n) x = x ∨ (α ^ n) x = α x := by
  have h2 : α ^ (2 : ℤ) = 1 := by rw [zpow_two, hα]
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · left
    rw [zpow_mul, h2, one_zpow, Equiv.Perm.one_apply]
  · right
    rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]

/-- An involution of an infinite set has as many orbits as there are points. -/
theorem nonempty_orb_equiv [Infinite E] : Nonempty (Orb α ≃ E) := by
  classical
  let ι : E → Orb α × ULift Bool := fun x => (orb α x, ⟨decide (x = rep α x)⟩)
  have hι : Function.Injective ι := by
    intro x y hxy
    simp only [ι, Prod.mk.injEq, ULift.up.injEq] at hxy
    have hr : rep α x = rep α y := rep_eq_of_orb hxy.1
    obtain ⟨n, hn⟩ := exists_zpow_rep (τ := α) x
    obtain ⟨m, hm⟩ := exists_zpow_rep (τ := α) y
    have hd := hxy.2
    rw [decide_eq_decide] at hd
    by_cases hx : x = rep α x
    · have hy : y = rep α y := hd.1 hx
      rw [hx, hy, hr]
    · have hy : y ≠ rep α y := fun h => hx (hd.2 h)
      have hx' : x = α (rep α x) := (invol_zpow hα n _).resolve_left (fun h => hx (hn.trans h))
        |> fun h => hn.trans h
      have hy' : y = α (rep α y) := (invol_zpow hα m _).resolve_left (fun h => hy (hm.trans h))
        |> fun h => hm.trans h
      rw [hx', hy', hr]
  have hinf : Infinite (Orb α) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have := Finite.of_injective ι hι
    exact not_finite E
  refine Cardinal.eq.1 (le_antisymm ?_ ?_)
  · exact mk_le_of_surjective (f := orb α) fun q => ⟨q.out, Quotient.out_eq q⟩
  · calc #E ≤ #(Orb α × ULift Bool) := mk_le_of_injective hι
      _ = #(Orb α) := by
        rw [mk_prod, lift_id, lift_id]
        exact mul_eq_left (aleph0_le_mk _) ((lt_aleph0_of_finite _).le.trans (aleph0_le_mk _))
          (mk_ne_zero _)

end Involution

/-! ## 5° for `Ep(E)` (pp. 55–56) -/

/-- `M*₀` (p. 55, 5°): the `σ ∈ M* = Aut(E)` such that `fσ = f` for some `f ∈ Ep(E)`. -/
def epFixers (E : Type u) : Set (Equiv.Perm E) :=
  {σ | ∃ f : Ep E, f * Ep.mk σ σ.surjective = f}

theorem invol_mem_epFixers [Infinite E] {α : Equiv.Perm E} (hα : α * α = 1) :
    α ∈ epFixers E := by
  obtain ⟨g⟩ := nonempty_orb_equiv hα
  refine ⟨Ep.mk (fun x => g (orb α x)) fun y => ⟨(g.symm y).out, ?_⟩, ep_ext fun x => ?_⟩
  · change g (Quotient.mk _ (g.symm y).out) = y
    rw [Quotient.out_eq, Equiv.apply_symm_apply]
  · change g (orb α (α x)) = g (orb α x)
    rw [← orb_zpow (τ := α) 1 x, zpow_one]

/-- **5°** (pp. 55–56): for `E` infinite, `M*₀` generates the group `M* = Aut(E)`. -/
@[montpellier "158, 55–56"]
theorem ep_fifth [Infinite E] : Subgroup.closure (epFixers E) = ⊤ := by
  refine eq_top_iff.2 fun τ _ => ?_
  obtain ⟨α, β, hα, hβ, rfl⟩ := perm_eq_mul_involutions τ
  exact Subgroup.mul_mem _ (Subgroup.subset_closure (invol_mem_epFixers hβ))
    (Subgroup.subset_closure (invol_mem_epFixers hα))

/-! ## `Mon(E)°` satisfies 1°–6° (p. 56) -/

section MonOp

/-- The monoid `M° = Mon(E)°`: `u ·° v = v u`. -/
abbrev MonOp (E : Type u) := (MonE E)ᵐᵒᵖ

theorem monFun_injective' (u : MonE E) : Function.Injective (monFun u) := monFun_injective u

/-- **1°** for `M°` (p. 56): `u f = v f ⇒ u = v` in `M°`, i.e. `fu = fv ⇒ u = v` in `Mon(E)`. -/
@[montpellier "158, 56"]
theorem monOp_mul_right_cancel {u v f : MonOp E} (h : u * f = v * f) : u = v :=
  unop_injective (mon_mul_left_cancel (op_injective h))

/-- **1°** for `M°`: « donc non cofiltrant », as soon as `E` has two elements. -/
@[montpellier "158, 56"]
theorem monOp_not_cofiltrant [Nontrivial E] : ¬ Cofiltrant (MonOp E) := by
  classical
  rintro ⟨-, h⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  let σ : MonE E := MonE.mk (Equiv.swap a b) (Equiv.swap a b).injective
  obtain ⟨w, hw⟩ := h (op σ) 1
  have := congrArg (fun g : MonOp E => monFun (unop g) a)
    (monOp_mul_right_cancel (hw.trans (one_mul w).symm))
  change Equiv.swap a b a = a at this
  rw [Equiv.swap_apply_left] at this
  exact hab this.symm

/-- **2°** for `M°`: `u ·° w = w` or `u ·° u = u` only for `u = 1`. -/
@[montpellier "158, 56"]
theorem monOp_eq_one_of_mul {u w : MonOp E} (h : u * w = w ∨ u * u = u) : u = 1 := by
  rcases h with h | h
  · exact monOp_mul_right_cancel (h.trans (one_mul w).symm)
  · exact monOp_mul_right_cancel (h.trans (one_mul u).symm)

/-- `e⁻¹ ∘ inl` for `e : E ≃ E ⊕ E`, the shape of the minimal elements of `M°`. -/
def MonE.inl (e : E ≃ E ⊕ E) : MonE E :=
  MonE.mk (fun x => e.symm (Sum.inl x)) fun _ _ h => Sum.inl_injective (e.symm.injective h)

/-- Every `u ∈ Mon(E)` divides `e⁻¹ ∘ inl` on the right: `t u = e⁻¹ ∘ inl`. -/
theorem MonE.exists_mul_eq_inl (e : E ≃ E ⊕ E) (u : MonE E) :
    ∃ t : MonE E, t * u = MonE.inl e := by
  classical
  let t : E → E := fun z =>
    if h : z ∈ Set.range (monFun u) then e.symm (Sum.inl h.choose) else e.symm (Sum.inr z)
  have hu := monFun_injective u
  have ht : Function.Injective t := by
    intro z z' h
    simp only [t] at h
    split_ifs at h with h1 h2 h2
    · have := Sum.inl_injective (e.symm.injective h)
      rw [← h1.choose_spec, ← h2.choose_spec, this]
    · exact (Sum.inl_ne_inr (e.symm.injective h)).elim
    · exact (Sum.inr_ne_inl (e.symm.injective h)).elim
    · exact Sum.inr_injective (e.symm.injective h)
  refine ⟨MonE.mk t ht, mon_ext fun x => ?_⟩
  change t (monFun u x) = e.symm (Sum.inl x)
  have hx : monFun u x ∈ Set.range (monFun u) := ⟨x, rfl⟩
  simp only [t, hx, ↓reduceDIte]
  rw [hu hx.choose_spec]

/-- **2°** for `M°` (p. 56): `e⁻¹ ∘ inl` is minimal in `M°`, for any `e : E ≃ E ⊕ E`. -/
@[montpellier "158, 56"]
theorem monOp_minimal_inl (e : E ≃ E ⊕ E) : Minimal (op (MonE.inl e)) := fun u => by
  obtain ⟨t, ht⟩ := MonE.exists_mul_eq_inl e (unop u)
  exact ⟨op t, unop_injective ht⟩

/-- **2°** for `M°` (p. 56): for `E` infinite, `M°` is pseudo-cofiltrant. -/
@[montpellier "158, 56"]
theorem monOp_pseudoCofiltrant [Infinite E] : PseudoCofiltrant (MonOp E) := fun u v => by
  obtain ⟨e⟩ := nonempty_equiv_sum_self (E := E)
  obtain ⟨s, hs⟩ := monOp_minimal_inl e u
  obtain ⟨t, ht⟩ := monOp_minimal_inl e v
  exact ⟨s, t, hs.trans ht.symm⟩

/-- The complement of the image of a minimal element of `M°` has the cardinal of `E`. -/
theorem monOp_card_compl_of_minimal [Infinite E] {w : MonE E} (hw : Minimal (op w)) :
    #((Set.range (monFun w))ᶜ : Set E) = #E := by
  obtain ⟨e⟩ := nonempty_equiv_sum_self (E := E)
  obtain ⟨t, ht⟩ := hw (op (MonE.inl e))
  have hwt : ∀ x, monFun (unop t) (e.symm (Sum.inl x)) = monFun w x := fun x =>
    congrArg (fun g : MonOp E => monFun (unop g) x) ht
  refine le_antisymm (mk_subtype_le _) (mk_le_of_injective
    (f := fun k => ⟨monFun (unop t) (e.symm (Sum.inr k)), ?_⟩) ?_)
  · rintro ⟨x, hx⟩
    rw [← hwt] at hx
    exact Sum.inl_ne_inr (e.symm.injective (monFun_injective _ hx))
  · intro k k' h
    exact Sum.inr_injective (e.symm.injective (monFun_injective _ (congrArg Subtype.val h)))

/-- An injection whose image has a complement of the cardinal of `E` is `e⁻¹ ∘ inl` for some
`e : E ≃ E ⊕ E`. -/
theorem monE_exists_equiv_of_card_compl {w : MonE E} (h : #((Set.range (monFun w))ᶜ : Set E) = #E) :
    ∃ e : E ≃ E ⊕ E, w = MonE.inl e := by
  classical
  have g : ↥((Set.range (monFun w))ᶜ) ≃ E := Classical.choice (Cardinal.eq.1 h)
  refine ⟨(Equiv.Set.sumCompl (Set.range (monFun w))).symm.trans
    (Equiv.sumCongr (Equiv.ofInjective _ (monFun_injective w)).symm g), mon_ext fun x => ?_⟩
  change monFun w x = (Equiv.Set.sumCompl (Set.range (monFun w)))
    (Equiv.sumCongr (Equiv.ofInjective _ (monFun_injective w)) g.symm (Sum.inl x))
  simp

/-- **2°** for `M°` (p. 56): `w` is minimal iff `card (E − w(E)) = card E`. -/
@[montpellier "158, 56"]
theorem monOp_minimal_iff_card [Infinite E] (w : MonE E) :
    Minimal (op w) ↔ #((Set.range (monFun w))ᶜ : Set E) = #E := by
  refine ⟨monOp_card_compl_of_minimal, fun h => ?_⟩
  obtain ⟨e, rfl⟩ := monE_exists_equiv_of_card_compl h
  exact monOp_minimal_inl e

/-- `M*`: the invertible elements of `Mon(E)` are the bijections. -/
theorem mon_isUnit_iff (u : MonE E) : IsUnit u ↔ Function.Bijective (monFun u) := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨monFun_injective _, fun y => ⟨monFun (↑v⁻¹ : MonE E) y, ?_⟩⟩
    exact congrArg (fun g : MonE E => monFun g y) v.mul_inv
  · intro hb
    let σ := Equiv.ofBijective _ hb
    refine ⟨⟨u, MonE.mk σ.symm σ.symm.injective, mon_ext fun x => ?_, mon_ext fun x => ?_⟩, rfl⟩
    · exact σ.apply_symm_apply x
    · exact σ.symm_apply_apply x

/-- **3°** for `M°` (p. 56): if `w₀` is minimal, the minimal elements of `M°` are the
`w₀ ·° σ = σ w₀`, `σ ∈ M*`. -/
@[montpellier "158, 56"]
theorem monOp_minimal_iff_mul_perm [Infinite E] {w₀ : MonE E} (h₀ : Minimal (op w₀))
    (w : MonE E) : Minimal (op w) ↔ ∃ σ : MonOp E, IsUnit σ ∧ op w = op w₀ * σ := by
  refine ⟨fun hw => ?_, fun ⟨σ, _, hσ⟩ => hσ ▸ h₀.mul σ⟩
  obtain ⟨e₀, rfl⟩ := monE_exists_equiv_of_card_compl ((monOp_minimal_iff_card w₀).1 h₀)
  obtain ⟨e, rfl⟩ := monE_exists_equiv_of_card_compl ((monOp_minimal_iff_card _).1 hw)
  let σ := e₀.trans e.symm
  refine ⟨op (MonE.mk σ σ.injective), isUnit_op.2 ((mon_isUnit_iff _).2 σ.bijective),
    unop_injective (mon_ext fun z => ?_)⟩
  change e.symm (Sum.inl z) = e.symm (e₀ (e₀.symm (Sum.inl z)))
  rw [Equiv.apply_symm_apply]

/-- **4°** for `M°` (p. 56): there are `w` minimal and `f` with `f ·° w = f`, i.e. `w f = f`;
hence `w̄ = 1` in the group completion. -/
@[montpellier "158, 56"]
theorem monOp_exists_minimal_absorbed [Infinite E] :
    ∃ w f : MonOp E, Minimal w ∧ f * w = f ∧
      ∀ (G : Type*) [Group G] (ρ : MonOp E →* G), ρ w = 1 := by
  obtain ⟨e⟩ := nonempty_equiv_sum_self (E := E)
  let e₃ : E ≃ E ⊕ (E ⊕ E) := e.trans (Equiv.sumCongr (Equiv.refl E) e)
  let W : E ⊕ (E ⊕ E) → E ⊕ (E ⊕ E) := Sum.elim Sum.inl fun x => Sum.inr (Sum.inl (e.symm x))
  have hW : Function.Injective W :=
    Sum.inl_injective.sumElim (Sum.inr_injective.comp (Sum.inl_injective.comp e.symm.injective))
      fun _ _ h => Sum.inl_ne_inr h
  let w : MonE E := MonE.mk (fun z => e₃.symm (W (e₃ z)))
    (e₃.symm.injective.comp (hW.comp e₃.injective))
  let f : MonE E := MonE.mk (fun a => e₃.symm (Sum.inl a))
    (e₃.symm.injective.comp Sum.inl_injective)
  have hwf : w * f = f := mon_ext fun a => by
    change e₃.symm (W (e₃ (e₃.symm (Sum.inl a)))) = e₃.symm (Sum.inl a)
    rw [Equiv.apply_symm_apply]
    rfl
  have hmin : Minimal (op w) := by
    refine (monOp_minimal_iff_card w).2 (le_antisymm (mk_subtype_le _) (mk_le_of_injective
      (f := fun c => ⟨e₃.symm (Sum.inr (Sum.inr c)), ?_⟩) ?_))
    · rintro ⟨z, hz⟩
      have := e₃.symm.injective hz
      change W (e₃ z) = _ at this
      cases h : e₃ z with
      | inl a => rw [h] at this; exact Sum.inl_ne_inr this
      | inr x =>
        rw [h] at this
        exact Sum.inl_ne_inr (Sum.inr_injective this)
    · intro c c' h
      exact Sum.inr_injective (Sum.inr_injective (e₃.symm.injective (congrArg Subtype.val h)))
  refine ⟨op w, op f, hmin, unop_injective hwf, fun G _ ρ => ?_⟩
  have := congrArg ρ (show op f * op w = op f from unop_injective hwf)
  rwa [map_mul, _root_.mul_eq_left] at this

/-- `σ ↦ σ` on `M°` reflects every morphism to a group into one from `Mon(E)`. -/
theorem monOp_groupeEnveloppantTrivial [Infinite E] : GroupeEnveloppantTrivial (MonOp E) := by
  intro G _ ρ
  let ρ' : MonE E →* Gᵐᵒᵖ :=
    { toFun := fun m => op (ρ (op m))
      map_one' := by rw [op_one, map_one, op_one]
      map_mul' := fun a b => by rw [op_mul, map_mul, op_mul] }
  have h := mon_groupeEnveloppantTrivial _ ρ'
  ext u
  have := DFunLike.congr_fun h (unop u)
  simp only [ρ', MonoidHom.coe_mk, OneHom.coe_mk, op_unop, MonoidHom.one_apply] at this
  rw [MonoidHom.one_apply, ← unop_op (ρ u), this, unop_one]

/-- **Condition c) for `Mon(E)°`** (p. 33): the powers of a minimal `φ` are distinct, since
`φ^r = φ^s`, `r < s`, would make `φ` invertible, hence `M°` a group. -/
@[montpellier "158, 33"]
theorem monOp_pow_injective [Infinite E] {φ : MonOp E} (hφ : Minimal φ) {r s : ℕ}
    (h : φ ^ r = φ ^ s) : r = s := by
  obtain ⟨e⟩ := nonempty_equiv_sum_self (E := E)
  have key : ∀ {r s : ℕ}, r < s → φ ^ r ≠ φ ^ s := fun {r s} hrs hrs' => by
    have h1 : φ ^ (s - r) * φ ^ r = 1 * φ ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hrs.le, one_mul, hrs']
    have hu : IsUnit φ := IsUnit.of_pow_eq_one (monOp_mul_right_cancel h1) (by omega)
    have hb := (mon_isUnit_iff _).1 (isUnit_op.1 (isUnit_of_minimal_isUnit hφ hu
      (op (MonE.inl e))))
    obtain ⟨x, hx⟩ := hb.2 (e.symm (Sum.inr (Classical.arbitrary E)))
    exact Sum.inl_ne_inr (e.symm.injective hx)
  rcases lt_trichotomy r s with h' | h' | h'
  · exact absurd h (key h')
  · exact h'
  · exact absurd h.symm (key h')

/-- The dual of `M*₀` (p. 56): the `σ ∈ Aut(E)` such that `σ f = f` for some `f ∈ Mon(E)`, i.e.
`f ·° σ = f` in `M°`. -/
def monFixers (E : Type u) : Set (Equiv.Perm E) :=
  {σ | ∃ f : MonE E, MonE.mk σ σ.injective * f = f}

theorem invol_mem_closure_monFixers [Infinite E] {α : Equiv.Perm E} (hα : α * α = 1) :
    α ∈ Subgroup.closure (monFixers E) := by
  classical
  obtain ⟨g⟩ := nonempty_orb_equiv hα
  have : Infinite (Orb α) := Infinite.of_injective g.symm g.symm.injective
  obtain ⟨ε⟩ := nonempty_equiv_sum_self (E := Orb α)
  have horb : ∀ x, orb α (α x) = orb α x := fun x => by
    rw [← orb_zpow (τ := α) 1 x, zpow_one]
  -- `half P` acts as `α` on the orbits where `P` holds, as the identity elsewhere.
  have hP : ∀ (P : E → Prop), (∀ x, P (α x) ↔ P x) → Function.Involutive
      (fun x => if P x then α x else x) := fun P hP x => by
    by_cases hc : P x
    · have : P (α x) := (hP x).2 hc
      simp only [hc, this, ↓reduceIte, invol_apply hα]
    · simp only [hc, ↓reduceIte]
  let L : E → Prop := fun x => (ε (orb α x)).isLeft = true
  have hL : ∀ x, L (α x) ↔ L x := fun x => by simp only [L, horb]
  have hnL : ∀ x, ¬ L (α x) ↔ ¬ L x := fun x => not_congr (hL x)
  let h₁ := (hP L hL).toPerm _
  let h₂ := (hP (fun x => ¬ L x) hnL).toPerm _
  have hmem : ∀ (P : E → Prop) (hPα : ∀ x, P (α x) ↔ P x) (f : E → E),
      Function.Injective f → (∀ y, ¬ P (f y)) → (hP P hPα).toPerm _ ∈ monFixers E :=
    fun P hPα f hf hfP => ⟨MonE.mk f hf, mon_ext fun y => by
      change (if P (f y) then α (f y) else f y) = f y
      simp only [hfP y, ↓reduceIte]⟩
  have hout : ∀ q : Orb α, orb α q.out = q := fun q => Quotient.out_eq q
  have m₁ : h₁ ∈ monFixers E :=
    hmem L hL (fun y => (ε.symm (Sum.inr (g.symm y))).out)
      (fun y y' h => g.symm.injective (Sum.inr_injective (ε.symm.injective
        (Quotient.out_inj.1 h))))
      fun y => by simp [L, hout]
  have m₂ : h₂ ∈ monFixers E :=
    hmem (fun x => ¬ L x) hnL (fun y => (ε.symm (Sum.inl (g.symm y))).out)
      (fun y y' h => g.symm.injective (Sum.inl_injective (ε.symm.injective
        (Quotient.out_inj.1 h))))
      fun y => by simp [L, hout]
  have hprod : α = h₁ * h₂ := by
    ext x
    rw [Equiv.Perm.mul_apply]
    by_cases hc : L x
    · simp [h₁, h₂, hc]
    · have : ¬ L (α x) := (hnL x).2 hc
      simp [h₁, h₂, hc, this]
  rw [hprod]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure m₁) (Subgroup.subset_closure m₂)

/-- **5°** for `M°` (p. 56): for `E` infinite, the `σ ∈ Aut(E)` with `σ f = f` for some
`f ∈ Mon(E)` generate `Aut(E)`. -/
@[montpellier "158, 56"]
theorem mon_fifth [Infinite E] : Subgroup.closure (monFixers E) = ⊤ := by
  refine eq_top_iff.2 fun τ _ => ?_
  obtain ⟨α, β, hα, hβ, rfl⟩ := perm_eq_mul_involutions τ
  exact Subgroup.mul_mem _ (invol_mem_closure_monFixers hβ) (invol_mem_closure_monFixers hα)

end MonOp

end Grothendieck.Folder158
