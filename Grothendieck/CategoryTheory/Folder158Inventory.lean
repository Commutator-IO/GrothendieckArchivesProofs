/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder158
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Data.Fintype.Lattice
import Grothendieck.Attr

/-!
# Folder 158 (*Autour des Dérivateurs*): the remaining statements that need only Mathlib

Issue #414, step 1. Folder 158 (85 pages, c. 1990–91) is transcribed in the edition
(`transcripts/158/batch-01.fr.tex` to `batch-05.fr.tex`) and read in
`transcripts/158/158.modern.tex`. `Grothendieck/CategoryTheory/Folder158.lean` already holds
Proposition 1 of p. 44, the monoid corollary of pp. 21–41 and the finite-category statement of
pp. 50–53. This file adds the statements of the folder that need nothing beyond Mathlib's
monoids, groups, cardinals and categories.

Despite the folder's title, no page of it uses derivators, Kan extensions or localisation of
categories: its subject is « 0-connexe ⇒ 1-connexe ⇒ cofiltrant » for small categories, and
what it needs beyond Mathlib is the fundamental group of a category and fundamental localisers
(`Loc(6)`, `Loc(8)`, `W₂`, `W_∞`), which it invokes by number without stating. No statement of
the folder needs Der 1–4.

## Inventory

The inventory of the folder's statements — page in our numbering, statement, and what is done
in Lean or what is missing from Mathlib — is `docs/review/folder-158-inventory.md`.

## Main results

* `delta`: the degree `M₀ → ℤ` of pp. 22–23, a monoid morphism to `Multiplicative ℤ`;
  `delta_eq_one` (p. 37).
* `deltaFree` (p. 17): `Δ([0, n])` is free on the `[i, i+1]`.
* `isUnit_of_minimal_isUnit` (pp. 33, 35): a minimal invertible element makes `M` a group.
* `cond01_of_minimal`, `cond2_iff`, `cancel_mod_minimal`, `trivial_mod_of_filtering` (p. 36).
* `HypABC.exists_fM_eq_Hx`, `HypABC.Hx_eq_image`, `HypABC.Hx_bijective`: Proposition 1, 1°–3°
  of pp. 50–51, the sets `H_x = ⋂ fM`.
* `Ep E`, the surjective endomorphisms of `E`, and its properties 1°–4° and 6° of pp. 55–56:
  `ep_mul_right_cancel`, `ep_not_cofiltrant`, `ep_pseudoCofiltrant`, `ep_minimal_iff_card`,
  `ep_minimal_iff_mul_perm`, `ep_isUnit_iff`, `ep_exists_minimal_absorbed`,
  `ep_groupeEnveloppantTrivial`; `ep_finiteness_needed` (finiteness is needed in Proposition 1
  of p. 44) and `ep_pow_injective` (condition c) of p. 33 for `Ep(E)`).
* `MonE E`, the injective endomorphisms (p. 56): `mon_mul_left_cancel`,
  `mon_groupeEnveloppantTrivial`.
* `factor_of_eqvGen` (pp. 76–78, the covering lemma on `E(x)/R(x)`), `eqvGen_of_eq` and
  `not_eq_counterexample` (p. 83).

## Implementation notes

`Minimal`, `PseudoCofiltrant`, `Cofiltrant` and `GroupeEnveloppantTrivial` are those of
`Folder158.lean`. Products in `Ep E` are compositions, `u * f = u ∘ f`, as `uf` on the page.

The page proves 6° from 5° (the `σ` with `fσ = f` generate `Aut(E)`), which is not done here.
The proof of 6° here is shorter: with `E ≃ E × E`, `w₀ = pr₁`, and `ǧ = g × id` for any `g`,
`pr₂ ∘ ǧ = pr₂` kills `ǧ` and `w₀ ǧ = g w₀` then kills `g`. For `Mon(E)` the same argument runs
with `E ≃ E ⊕ E`.

`Δ(E)` is taken for `E = [0, n]` = `Fin (n + 1)`, as on the page (« `E = [1, n]` »), and the
basis is his, `gᵢ = [i, i+1]`; the inverse sends `[x, y]` to `(g₀ ⋯ g_{x−1})⁻¹ g₀ ⋯ g_{y−1}`.
The realisation `[x, y] = x⁻¹y` in the free group `L(E)` is not formalised.

The covering lemma of pp. 76–78 is stated on `E(x) = Hom(x, ξ) ⊕ Hom(x, ξ')` with the relation
`(*)` of p. 74; that `E(x)/R(x)` is `Hom_{X'}(x, e)` (p. 74) is not formalised.

## References

* A. Grothendieck, Folder 158, pp. 1–85 (reading `transcripts/158/158.modern.tex`).
-/

@[expose] public section

namespace Grothendieck.Folder158

universe u

open Cardinal

section Degree

variable {M : Type u} [Monoid M]

/-- The relation of a product (p. 23): from `φ^p ψ f = φ^q ψ` and `φ^p' ψ g = φ^q' ψ`,
`φ^(p'+p) ψ fg = φ^(q+q') ψ`. -/
theorem degree_mul_rel {φ ψ f g : M} {p q p' q' : ℕ} (hf : φ ^ p * ψ * f = φ ^ q * ψ)
    (hg : φ ^ p' * ψ * g = φ ^ q' * ψ) : φ ^ (p' + p) * ψ * (f * g) = φ ^ (q + q') * ψ :=
  calc φ ^ (p' + p) * ψ * (f * g) = φ ^ p' * (φ ^ p * ψ * f) * g := by
        simp only [pow_add, mul_assoc]
    _ = φ ^ q * (φ ^ p' * ψ * g) := by
        rw [hf, ← mul_assoc, (Commute.pow_pow_self φ p' q).eq]
        simp only [mul_assoc]
    _ = φ ^ (q + q') * ψ := by rw [hg, ← mul_assoc, ← pow_add]

/-- **`M₀`** (p. 22): the `f ∈ M` with `φ^p ψ f = φ^q ψ` for some `p, q` — the endomorphisms
of the least object `e = aψ` of `X = Y/F`, `F = M/R_φ`. -/
@[montpellier "158, 22"]
def M0 (φ ψ : M) : Submonoid M where
  carrier := {f | ∃ p q : ℕ, φ ^ p * ψ * f = φ ^ q * ψ}
  one_mem' := ⟨0, 0, by rw [mul_one]⟩
  mul_mem' := by
    rintro f g ⟨p, q, hf⟩ ⟨p', q', hg⟩
    exact ⟨_, _, degree_mul_rel hf hg⟩

/-- Under condition **(B)** (p. 22), the pair `(p, q)` of `φ^p ψ f = φ^q ψ` is determined up to
translation: `q − p` does not depend on it. -/
@[montpellier "158, 22"]
theorem degree_unique {φ ψ f : M} (hB : ∀ r s : ℕ, φ ^ r * ψ = φ ^ s * ψ → r = s)
    {p q p' q' : ℕ} (h : φ ^ p * ψ * f = φ ^ q * ψ) (h' : φ ^ p' * ψ * f = φ ^ q' * ψ) :
    (q : ℤ) - p = q' - p' := by
  have : φ ^ (p' + q) * ψ = φ ^ (p + q') * ψ := by
    calc φ ^ (p' + q) * ψ = φ ^ p' * (φ ^ p * ψ * f) := by
          rw [h, pow_add, mul_assoc]
      _ = φ ^ p * (φ ^ p' * ψ * f) := by
          simp only [← mul_assoc, ← pow_add, add_comm p p']
      _ = φ ^ (p + q') * ψ := by rw [h', pow_add, mul_assoc]
  have := hB _ _ this
  omega

/-- The integer `q − p` attached to `f ∈ M₀` by a choice of `(p, q)`. -/
noncomputable def degM0 {φ ψ : M} (f : M0 φ ψ) : ℤ :=
  (f.property.choose_spec.choose : ℤ) - f.property.choose

theorem degM0_eq {φ ψ : M} (hB : ∀ r s : ℕ, φ ^ r * ψ = φ ^ s * ψ → r = s) (f : M0 φ ψ)
    {p q : ℕ} (h : φ ^ p * ψ * f = φ ^ q * ψ) : degM0 f = (q : ℤ) - p :=
  degree_unique hB f.property.choose_spec.choose_spec h

/-- **The degree** `δ : M₀ → ℤ` (pp. 22–23), `δ(f) = q − p`, under condition (B); a morphism
from `(M₀, ·)` to the additive group `ℤ` (« multiplicative » on p. 23, with the additive law),
written here with values in `Multiplicative ℤ`. -/
@[montpellier "158, 22–23"]
noncomputable def delta {φ ψ : M} (hB : ∀ r s : ℕ, φ ^ r * ψ = φ ^ s * ψ → r = s) :
    M0 φ ψ →* Multiplicative ℤ where
  toFun f := Multiplicative.ofAdd (degM0 f)
  map_one' := by
    rw [degM0_eq hB 1 (p := 0) (q := 0) (by simp)]
    rfl
  map_mul' f g := by
    obtain ⟨p, q, hf⟩ := f.property
    obtain ⟨p', q', hg⟩ := g.property
    rw [degM0_eq hB _ (degree_mul_rel hf hg), degM0_eq hB _ hf, degM0_eq hB _ hg,
      ← ofAdd_add]
    congr 1
    push_cast
    ring

/-- `δ(f) = 1` when `ψ f = φ ψ` (p. 37: such an `f` shows `δ ≠ 0`, condition (C)). -/
@[montpellier "158, 37"]
theorem delta_eq_one {φ ψ : M} (hB : ∀ r s : ℕ, φ ^ r * ψ = φ ^ s * ψ → r = s) {f : M}
    (hf : ψ * f = φ * ψ) :
    ∃ h : f ∈ M0 φ ψ, delta hB ⟨f, h⟩ = Multiplicative.ofAdd 1 := by
  have e : φ ^ 0 * ψ * f = φ ^ 1 * ψ := by rw [pow_zero, one_mul, pow_one, hf]
  exact ⟨⟨0, 1, e⟩, by
    change Multiplicative.ofAdd (degM0 _) = _
    rw [degM0_eq hB _ e]
    rfl⟩

end Degree

section Minimal

variable {M : Type u} [Monoid M]

/-- **An invertible element is not minimal** unless `M` is a group (pp. 33 and 35): if a minimal
`ψ` is invertible, every element of `M` is invertible. The page argues in a right-simplifiable
monoid (`p · p = 1 · p ⇒ p = 1`); the simplification is not needed: every `u` has a right
inverse `v` (`u (u' ψ⁻¹) = 1`), and an element with a right inverse that itself has a right
inverse is invertible. -/
@[montpellier "158, 33, 35"]
theorem isUnit_of_minimal_isUnit {ψ : M} (hψ : Minimal ψ) (hu : IsUnit ψ) (u : M) :
    IsUnit u := by
  have hr : ∀ x : M, ∃ y, x * y = 1 := fun x => by
    obtain ⟨t, ht⟩ := hψ x
    exact ⟨t * ↑hu.unit⁻¹, by rw [← mul_assoc, ht, IsUnit.mul_val_inv]⟩
  obtain ⟨v, hv⟩ := hr u
  obtain ⟨w, hw⟩ := hr v
  have : u = w := by rw [← mul_one u, ← hw, ← mul_assoc, hv, one_mul]
  exact ⟨⟨u, v, hv, this ▸ hw⟩, rfl⟩

/-- **The N.B. of p. 36, first half**: if `ψ` is minimal, conditions (0) (`M` pseudo-cofiltrant)
and (1) (`∀ u, ∃ u'`, `φ^p u u' = φ^q ψ`) hold. -/
@[montpellier "158, 36"]
theorem cond01_of_minimal {ψ : M} (φ : M) (hψ : Minimal ψ) :
    PseudoCofiltrant M ∧ ∀ u : M, ∃ u' : M, ∃ p q : ℕ, φ ^ p * (u * u') = φ ^ q * ψ := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · obtain ⟨s, hs⟩ := hψ u
    obtain ⟨t, ht⟩ := hψ v
    exact ⟨s, t, hs.trans ht.symm⟩
  · obtain ⟨s, hs⟩ := hψ u
    exact ⟨s, 0, 0, by rw [hs]⟩

/-- **The N.B. of p. 36, second half**: if `ψ` is minimal, condition (2) — some
`φ^α ψ λ = φ^β` — holds iff some power `φ^β` is minimal. -/
@[montpellier "158, 36"]
theorem cond2_iff {ψ : M} (φ : M) (hψ : Minimal ψ) :
    (∃ l : M, ∃ α β : ℕ, φ ^ α * ψ * l = φ ^ β) ↔ ∃ β : ℕ, Minimal (φ ^ β) := by
  constructor
  · rintro ⟨l, α, β, h⟩
    refine ⟨β, ?_⟩
    obtain ⟨j, hj⟩ := (hψ.mul l).left_mul (φ ^ α)
    rw [← h, mul_assoc, hj]
    exact (hψ.mul l).mul j
  · rintro ⟨β, hβ⟩
    obtain ⟨l, hl⟩ := hβ ψ
    exact ⟨l, 0, β, by rw [pow_zero, one_mul, hl]⟩

/-- **The N.B. of p. 36, on `M̄ = M/R₀`**, `u R₀ v ⇔ uψ = vψ`, `ψ` minimal: `M̄` is
right-simplifiable, `ū f̄ = v̄ f̄ ⇒ ū = v̄`. -/
@[montpellier "158, 36"]
theorem cancel_mod_minimal {ψ : M} (hψ : Minimal ψ) {u v f : M}
    (h : u * f * ψ = v * f * ψ) : u * ψ = v * ψ := by
  obtain ⟨t, ht⟩ := hψ (f * ψ)
  rw [← ht, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, h]

/-- **The N.B. of p. 36**: « `X` n'est filtrant que s'il est réduit à 1 » — if any two elements
of `M̄` are equalised further on, `M̄` is a point (`uψ = vψ` for all `u, v`). -/
@[montpellier "158, 36"]
theorem trivial_mod_of_filtering {ψ : M} (hψ : Minimal ψ)
    (h : ∀ u v : M, ∃ w : M, u * w * ψ = v * w * ψ) (u v : M) : u * ψ = v * ψ := by
  obtain ⟨w, hw⟩ := h u v
  exact cancel_mod_minimal hψ hw

end Minimal

/-! ## The sets `H_x` (pp. 50–51) -/

section Hx

open CategoryTheory

variable {X : Type*} [Category X] (e : X)

/-- `fM` for `f ∈ F(x) = Hom(e, x)`, `M = Hom(e, e)` acting on the right (`fu = u ≫ f`). -/
def fM {x : X} (f : e ⟶ x) : Set (e ⟶ x) := Set.range fun u : e ⟶ e => u ≫ f

/-- `H_x = ⋂_{f ∈ F(x)} fM` (p. 50, in the margin). -/
@[montpellier "158, 50"]
def Hx (x : X) : Set (e ⟶ x) := {l | ∀ f : e ⟶ x, ∃ u : e ⟶ e, l = u ≫ f}

variable {e}

/-- The hypotheses a), b), c) of Proposition 1 (p. 50): every cospan is completed to a
commutative square (the part of pseudo-cofilteringness used), `e` is a least object, and the
`F(x)` are finite (the case of c) that the page names). -/
structure HypABC (e : X) : Prop where
  square : ∀ {x y z : X} (f : x ⟶ z) (g : y ⟶ z), ∃ (c : X) (u : c ⟶ x) (v : c ⟶ y),
    u ≫ f = v ≫ g
  least : ∀ x : X, Nonempty (e ⟶ x)
  finite : ∀ x : X, Finite (e ⟶ x)

variable (h : HypABC e)
include h

theorem HypABC.meet {x : X} (f g : e ⟶ x) : ∃ u v : e ⟶ e, u ≫ f = v ≫ g := by
  obtain ⟨c, u, v, huv⟩ := h.square f g
  obtain ⟨t⟩ := h.least c
  exact ⟨t ≫ u, t ≫ v, by rw [Category.assoc, Category.assoc, huv]⟩

/-- The `fM` of least cardinal is smallest under the `fM` it contains. -/
theorem HypABC.exists_min (x : X) :
    ∃ f₀ : e ⟶ x, ∀ w : e ⟶ e, fM e (w ≫ f₀) = fM e f₀ := by
  have := h.finite x
  have := h.least x
  obtain ⟨f₀, hf₀⟩ := Finite.exists_min fun f : e ⟶ x => (fM e f).ncard
  refine ⟨f₀, fun w => Set.eq_of_subset_of_ncard_le ?_ (hf₀ _) (Set.toFinite _)⟩
  rintro _ ⟨u, rfl⟩
  exact ⟨u ≫ w, Category.assoc _ _ _⟩

/-- **Proposition 1, 1°** (p. 50): among the `fM`, `f ∈ F(x)`, there is a smallest one, and it
is `H_x`. (`f₀` may moreover be taken with `fM (w f₀) = fM f₀` for all `w ∈ M`.) -/
@[montpellier "158, 50"]
theorem HypABC.exists_fM_eq_Hx (x : X) :
    ∃ f₀ : e ⟶ x, fM e f₀ = Hx e x ∧ (∀ f : e ⟶ x, fM e f₀ ⊆ fM e f) ∧
      ∀ w : e ⟶ e, fM e (w ≫ f₀) = fM e f₀ := by
  obtain ⟨f₀, hf₀⟩ := h.exists_min x
  have hsub : fM e f₀ ⊆ Hx e x := by
    rintro _ ⟨u, rfl⟩ g
    obtain ⟨a, b, hab⟩ := h.meet f₀ g
    obtain ⟨w, hw⟩ : u ≫ f₀ ∈ fM e (a ≫ f₀) := (hf₀ a).symm ▸ ⟨u, rfl⟩
    dsimp only at hw ⊢
    exact ⟨w ≫ b, by rw [← hw, hab, Category.assoc]⟩
  have heq : fM e f₀ = Hx e x :=
    hsub.antisymm fun l hl => (hl f₀).imp fun u hu => hu.symm
  exact ⟨f₀, heq, fun f => heq ▸ fun l hl => (hl f).imp fun u hu => hu.symm, hf₀⟩

/-- **Proposition 1, 2°** (p. 50): for `f : x → y`, `H_y = f · H_x`; hence
`card H_y ≤ card H_x` when `Hom(x, y)` is non-empty. -/
@[montpellier "158, 50"]
theorem HypABC.Hx_eq_image {x y : X} (f : x ⟶ y) :
    Hx e y = (· ≫ f) '' Hx e x ∧ (Hx e y).ncard ≤ (Hx e x).ncard := by
  obtain ⟨f₀, hx, -, hf₀⟩ := h.exists_fM_eq_Hx x
  obtain ⟨g₀, hy, -⟩ := h.exists_fM_eq_Hx y
  have himg : (· ≫ f) '' Hx e x = fM e (f₀ ≫ f) := by
    rw [← hx]
    ext l
    simp only [fM, Set.mem_image, Set.mem_range, exists_exists_eq_and, Category.assoc]
  have key : Hx e y = (· ≫ f) '' Hx e x := by
    rw [himg]
    refine Set.Subset.antisymm (fun l hl => (hl _).imp fun u hu => hu.symm) ?_
    rw [← hy]
    rintro _ ⟨u, rfl⟩
    obtain ⟨a, b, hab⟩ := h.meet (f₀ ≫ f) g₀
    -- `f₀ ∈ fM f₀ = fM (a f₀)`
    obtain ⟨w, hw⟩ : f₀ ∈ fM e (a ≫ f₀) := (hf₀ a).symm ▸ ⟨𝟙 e, Category.id_comp _⟩
    dsimp only at hw ⊢
    refine ⟨u ≫ w ≫ b, ?_⟩
    rw [← hw]
    simp only [Category.assoc] at hab ⊢
    rw [hab]
  refine ⟨key, ?_⟩
  rw [key]
  have := h.finite x
  exact Set.ncard_image_le (Set.toFinite _)

/-- **Proposition 1, 3°** (p. 51): if moreover `e` is also a largest object, `λ ↦ fλ` is a
bijection `H_x ≃ H_y` for every `f : x → y`. -/
@[montpellier "158, 51"]
theorem HypABC.Hx_bijective (hmax : ∀ x : X, Nonempty (x ⟶ e)) {x y : X} (f : x ⟶ y) :
    Function.Bijective (fun l : Hx e x => (⟨l.val ≫ f,
      (h.Hx_eq_image f).1 ▸ ⟨l.val, l.property, rfl⟩⟩ : Hx e y)) := by
  have := h.finite x
  have := h.finite y
  refine Function.Surjective.bijective_of_nat_card_le ?_ ?_
  · rintro ⟨l, hl⟩
    rw [(h.Hx_eq_image f).1] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    exact ⟨⟨l', hl'⟩, rfl⟩
  · obtain ⟨g₁⟩ := hmax y
    obtain ⟨g₂⟩ := h.least x
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact (h.Hx_eq_image (g₁ ≫ g₂)).2

end Hx

/-! ## The monoid `Ep(E)` of surjective endomorphisms (pp. 55–56) -/

section Ep

variable (E : Type u)

/-- **`Ep(E)`** (p. 55): the monoid of surjective endomorphisms of `E`, with `u f = u ∘ f`. -/
@[montpellier "158, 55"]
def Ep : Submonoid (Function.End E) where
  carrier := {f | Function.Surjective (f : E → E)}
  one_mem' := Function.surjective_id
  mul_mem' hf hg := Function.Surjective.comp hf hg

variable {E}

/-- The underlying map of an element of `Ep(E)`. -/
def epFun (u : Ep E) : E → E := (u : Function.End E)

theorem epFun_surjective (u : Ep E) : Function.Surjective (epFun u) := u.property

@[simp]
theorem epFun_mul (u v : Ep E) (x : E) : epFun (u * v) x = epFun u (epFun v x) := rfl

@[simp]
theorem epFun_one (x : E) : epFun (1 : Ep E) x = x := rfl

theorem ep_ext {u v : Ep E} (h : ∀ x, epFun u x = epFun v x) : u = v :=
  Subtype.ext (funext h)

/-- The element of `Ep(E)` given by a surjective map. -/
def Ep.mk (f : E → E) (hf : Function.Surjective f) : Ep E := ⟨f, hf⟩

@[simp]
theorem epFun_mk (f : E → E) (hf : Function.Surjective f) (x : E) :
    epFun (Ep.mk f hf) x = f x := rfl

/-- **1°** (p. 55): `uf = vf ⇒ u = v`. -/
@[montpellier "158, 55"]
theorem ep_mul_right_cancel {u v f : Ep E} (h : u * f = v * f) : u = v :=
  ep_ext fun x => by
    obtain ⟨y, rfl⟩ := epFun_surjective f x
    exact congrArg (fun g : Ep E => epFun g y) h

/-- **1°, the margin** (p. 55): « donc `M` non cofiltrant », as soon as `E` has two elements. -/
@[montpellier "158, 55"]
theorem ep_not_cofiltrant [Nontrivial E] : ¬ Cofiltrant (Ep E) := by
  classical
  rintro ⟨-, h⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  let σ : Ep E := Ep.mk (Equiv.swap a b) (Equiv.swap a b).surjective
  obtain ⟨w, hw⟩ := h σ 1
  have := congrArg (fun g : Ep E => epFun g a)
    (ep_mul_right_cancel (hw.trans (one_mul w).symm))
  simp only [σ, epFun_mk, Equiv.swap_apply_left, epFun_one] at this
  exact hab this.symm

/-- **2°** (p. 55): « on n'a pas `uw = w` », nor `u² = u`, unless `u = 1`. -/
@[montpellier "158, 55"]
theorem ep_eq_one_of_mul {u w : Ep E} (h : u * w = w ∨ u * u = u) : u = 1 := by
  rcases h with h | h
  · exact ep_mul_right_cancel (h.trans (one_mul w).symm)
  · exact ep_mul_right_cancel (h.trans (one_mul u).symm)

/-- `pr₁ ∘ e` for `e : E ≃ E × E`, the shape of the minimal elements of `Ep(E)`. -/
def Ep.fst (e : E ≃ E × E) : Ep E :=
  Ep.mk (fun z => (e z).1) fun y => ⟨e.symm (y, y), by simp⟩

/-- Every `u ∈ Ep(E)` divides `pr₁ ∘ e` on the left: `u t = pr₁ ∘ e`. -/
theorem Ep.exists_mul_eq_fst (e : E ≃ E × E) (u : Ep E) : ∃ t : Ep E, u * t = Ep.fst e := by
  classical
  let c := Function.surjInv (epFun_surjective u)
  let t : E → E := fun z => if epFun u (e z).2 = (e z).1 then (e z).2 else c (e z).1
  have ht : Function.Surjective t := fun k => ⟨e.symm (epFun u k, k), by simp [t]⟩
  refine ⟨Ep.mk t ht, ep_ext fun z => ?_⟩
  simp only [epFun_mul, epFun_mk, Ep.fst, t]
  split_ifs with hz
  · exact hz
  · exact Function.surjInv_eq (epFun_surjective u) _

/-- **2°** (p. 55): `pr₁ ∘ e` is minimal in `Ep(E)`, for any `e : E ≃ E × E`. -/
@[montpellier "158, 55"]
theorem ep_minimal_fst (e : E ≃ E × E) : Minimal (Ep.fst e) :=
  Ep.exists_mul_eq_fst e

/-- An infinite `E` is in bijection with `E × E`. -/
theorem nonempty_equiv_prod_self [Infinite E] : Nonempty (E ≃ E × E) := by
  refine Cardinal.eq.1 ?_
  rw [mk_prod, lift_id, mul_eq_self (aleph0_le_mk E)]

/-- **2°** (p. 55): for `E` infinite, `Ep(E)` is pseudo-cofiltrant. -/
@[montpellier "158, 55"]
theorem ep_pseudoCofiltrant [Infinite E] : PseudoCofiltrant (Ep E) := fun u v => by
  obtain ⟨e⟩ := nonempty_equiv_prod_self (E := E)
  obtain ⟨s, hs⟩ := ep_minimal_fst e u
  obtain ⟨t, ht⟩ := ep_minimal_fst e v
  exact ⟨s, t, hs.trans ht.symm⟩

/-- The fibres of a minimal element of `Ep(E)` all have the cardinal of `E`. -/
theorem ep_card_fiber_of_minimal [Infinite E] {w : Ep E} (hw : Minimal w) (y : E) :
    #{z // epFun w z = y} = #E := by
  obtain ⟨e⟩ := nonempty_equiv_prod_self (E := E)
  obtain ⟨t, ht⟩ := hw (Ep.fst e)
  have hwt : ∀ x, (e (epFun t x)).1 = epFun w x := fun x =>
    congrArg (fun g : Ep E => epFun g x) ht
  refine le_antisymm (mk_subtype_le _) (mk_le_of_surjective (f := fun z => (e (epFun t z)).2) ?_)
  intro k
  obtain ⟨x, hx⟩ := epFun_surjective t (e.symm (y, k))
  refine ⟨⟨x, ?_⟩, ?_⟩
  · rw [← hwt, hx, Equiv.apply_symm_apply]
  · simp only [hx, Equiv.apply_symm_apply]

/-- A surjection whose fibres all have the cardinal of `E` is `pr₁ ∘ e` for some
`e : E ≃ E × E`. -/
theorem ep_exists_equiv_of_card_fiber {w : Ep E} (h : ∀ y, #{z // epFun w z = y} = #E) :
    ∃ e : E ≃ E × E, w = Ep.fst e := by
  have g : ∀ y, {z // epFun w z = y} ≃ E := fun y => Classical.choice (Cardinal.eq.1 (h y))
  refine ⟨(Equiv.sigmaFiberEquiv (epFun w)).symm.trans
    ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaEquivProd E E)), ep_ext fun z => ?_⟩
  rfl

/-- **2°, the bracket** (p. 55): `w` is minimal iff `card w⁻¹(x) = card E` for every `x`. -/
@[montpellier "158, 55"]
theorem ep_minimal_iff_card [Infinite E] (w : Ep E) :
    Minimal w ↔ ∀ y, #{z // epFun w z = y} = #E := by
  refine ⟨ep_card_fiber_of_minimal, fun h => ?_⟩
  obtain ⟨e, rfl⟩ := ep_exists_equiv_of_card_fiber h
  exact ep_minimal_fst e

/-- **`M* = Aut(E)`** (p. 55, 3°): the invertible elements of `Ep(E)` are the bijections. -/
@[montpellier "158, 55"]
theorem ep_isUnit_iff (u : Ep E) : IsUnit u ↔ Function.Bijective (epFun u) := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun x y hxy => ?_, epFun_surjective _⟩
    have h := fun z => congrArg (fun g : Ep E => epFun g z) v.inv_mul
    simp only [epFun_mul, epFun_one] at h
    rw [← h x, ← h y, hxy]
  · intro hb
    let σ := Equiv.ofBijective _ hb
    refine ⟨⟨u, Ep.mk σ.symm σ.symm.surjective, ep_ext fun x => ?_, ep_ext fun x => ?_⟩, rfl⟩
    · exact σ.apply_symm_apply x
    · exact σ.symm_apply_apply x

/-- **3°** (p. 55): if `w₀` is minimal, the minimal elements are the `w₀ σ`, `σ ∈ M*`. -/
@[montpellier "158, 55"]
theorem ep_minimal_iff_mul_perm [Infinite E] {w₀ : Ep E} (h₀ : Minimal w₀) (w : Ep E) :
    Minimal w ↔ ∃ σ : Ep E, IsUnit σ ∧ w = w₀ * σ := by
  refine ⟨fun hw => ?_, fun ⟨σ, _, hσ⟩ => hσ ▸ h₀.mul σ⟩
  obtain ⟨e₀, rfl⟩ := ep_exists_equiv_of_card_fiber ((ep_minimal_iff_card w₀).1 h₀)
  obtain ⟨e, rfl⟩ := ep_exists_equiv_of_card_fiber ((ep_minimal_iff_card w).1 hw)
  let σ := e.trans e₀.symm
  refine ⟨Ep.mk σ σ.surjective, (ep_isUnit_iff _).2 σ.bijective, ep_ext fun z => ?_⟩
  simp only [epFun_mul]
  simp [σ, Ep.fst, epFun, Ep.mk]

/-- **4°** (p. 55): there are `w` minimal and `f` with `f w = f`; hence the image `w̄` of `w`
in the group completion is `1`. -/
@[montpellier "158, 55"]
theorem ep_exists_minimal_absorbed [Infinite E] :
    ∃ w f : Ep E, Minimal w ∧ f * w = f ∧ ∀ (G : Type*) [Group G] (ρ : Ep E →* G), ρ w = 1 := by
  obtain ⟨e⟩ := nonempty_equiv_prod_self (E := E)
  let e' : E ≃ E × E := e.trans ((Equiv.prodCongr (Equiv.refl E) e).trans
    ((Equiv.prodAssoc E E E).symm.trans (Equiv.prodCongr e.symm (Equiv.refl E))))
  have hfw : Ep.fst e * Ep.fst e' = Ep.fst e := ep_ext fun z => by
    simp only [epFun_mul]
    simp [e', Ep.fst, epFun, Ep.mk]
  refine ⟨Ep.fst e', Ep.fst e, ep_minimal_fst e', hfw, fun G _ ρ => ?_⟩
  have := congrArg ρ hfw
  rwa [map_mul, _root_.mul_eq_left] at this

/-- **6°** (p. 56): for `E` infinite, the group completion of `Ep(E)` is trivial. The page
derives it from 5°; the proof here is different (see the implementation notes). -/
@[montpellier "158, 56"]
theorem ep_groupeEnveloppantTrivial [Infinite E] : GroupeEnveloppantTrivial (Ep E) := by
  intro G _ ρ
  obtain ⟨e⟩ := nonempty_equiv_prod_self (E := E)
  ext g
  -- `ǧ = g × id`, `f₂ = pr₂`.
  let gc : Ep E := Ep.mk (fun z => e.symm (epFun g (e z).1, (e z).2)) fun z => by
    obtain ⟨y, hy⟩ := epFun_surjective g (e z).1
    exact ⟨e.symm (y, (e z).2), by simp [hy]⟩
  let f₂ : Ep E := Ep.mk (fun z => (e z).2) fun k => ⟨e.symm (k, k), by simp⟩
  have h₁ : f₂ * gc = f₂ := ep_ext fun z => by
    simp only [epFun_mul]
    simp [f₂, gc, epFun, Ep.mk]
  have h₂ : Ep.fst e * gc = g * Ep.fst e := ep_ext fun z => by
    simp only [epFun_mul]
    simp [gc, Ep.fst, epFun, Ep.mk]
  have hgc : ρ gc = 1 := by
    have := congrArg ρ h₁
    rwa [map_mul, _root_.mul_eq_left] at this
  have := congrArg ρ h₂
  rw [map_mul, map_mul, hgc, mul_one, eq_comm, _root_.mul_eq_right] at this
  rw [this, MonoidHom.one_apply]

/-- **Finiteness is needed in Proposition 1** (p. 44; the reading's §6): for `E` infinite,
`Ep(E)` is pseudo-cofiltrant with trivial group completion (2°, 6°) and is not cofiltrant
(1°). -/
@[montpellier "158, 55–56"]
theorem ep_finiteness_needed [Infinite E] :
    PseudoCofiltrant (Ep E) ∧ GroupeEnveloppantTrivial (Ep E) ∧ ¬ Cofiltrant (Ep E) :=
  ⟨ep_pseudoCofiltrant, ep_groupeEnveloppantTrivial, ep_not_cofiltrant⟩

/-- **Condition c) for `Ep(E)`** (p. 33): the powers of a minimal `φ` are distinct, since
`φ^r = φ^s`, `r < s`, would make `φ` invertible, hence `Ep(E)` a group. -/
@[montpellier "158, 33"]
theorem ep_pow_injective [Infinite E] {φ : Ep E} (hφ : Minimal φ) {r s : ℕ}
    (h : φ ^ r = φ ^ s) : r = s := by
  obtain ⟨e⟩ := nonempty_equiv_prod_self (E := E)
  have key : ∀ {r s : ℕ}, r < s → φ ^ r ≠ φ ^ s := fun {r s} hrs hrs' => by
    have h1 : φ ^ (s - r) * φ ^ r = 1 * φ ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hrs.le, one_mul, hrs']
    have hu : IsUnit φ := IsUnit.of_pow_eq_one (ep_mul_right_cancel h1) (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne E
    have hinj := ((ep_isUnit_iff _).1 (isUnit_of_minimal_isUnit hφ hu (Ep.fst e))).1
    have h2 := hinj (a₁ := e.symm (a, a)) (a₂ := e.symm (a, b)) (by simp [Ep.fst, epFun, Ep.mk])
    rw [e.symm.injective.eq_iff, Prod.mk.injEq] at h2
    exact hab h2.2
  rcases lt_trichotomy r s with h' | h' | h'
  · exact absurd h (key h')
  · exact h'
  · exact absurd h.symm (key h')

end Ep

/-! ## The monoid `Mon(E)` of injective endomorphisms (p. 56) -/

section MonE

variable (E : Type u)

/-- **`Mon(E)`** (p. 56): the monoid of injective endomorphisms of `E`, with `u f = u ∘ f`. -/
@[montpellier "158, 56"]
def MonE : Submonoid (Function.End E) where
  carrier := {f | Function.Injective (f : E → E)}
  one_mem' := Function.injective_id
  mul_mem' hf hg := Function.Injective.comp hf hg

variable {E}

/-- The underlying map of an element of `Mon(E)`. -/
def monFun (u : MonE E) : E → E := (u : Function.End E)

theorem monFun_injective (u : MonE E) : Function.Injective (monFun u) := u.property

@[simp]
theorem monFun_mul (u v : MonE E) (x : E) : monFun (u * v) x = monFun u (monFun v x) := rfl

theorem mon_ext {u v : MonE E} (h : ∀ x, monFun u x = monFun v x) : u = v :=
  Subtype.ext (funext h)

/-- The element of `Mon(E)` given by an injective map. -/
def MonE.mk (f : E → E) (hf : Function.Injective f) : MonE E := ⟨f, hf⟩

/-- **1°, dual** (p. 56): `fu = fv ⇒ u = v` in `Mon(E)`. -/
@[montpellier "158, 56"]
theorem mon_mul_left_cancel {u v f : MonE E} (h : f * u = f * v) : u = v :=
  mon_ext fun x => monFun_injective f (congrArg (fun g : MonE E => monFun g x) h)

/-- An infinite `E` is in bijection with `E ⊕ E`. -/
theorem nonempty_equiv_sum_self [Infinite E] : Nonempty (E ≃ E ⊕ E) := by
  refine Cardinal.eq.1 ?_
  rw [mk_sum, lift_id, add_eq_self (aleph0_le_mk E)]

/-- **6°, dual** (p. 56): for `E` infinite, the group completion of `Mon(E)` is trivial. With
`E ≃ E ⊕ E` and `ǧ = g ⊔ id`: `ǧ ∘ inr = inr` kills `ǧ`, and `ǧ ∘ inl = inl ∘ g` then kills
`g`. -/
@[montpellier "158, 56"]
theorem mon_groupeEnveloppantTrivial [Infinite E] : GroupeEnveloppantTrivial (MonE E) := by
  intro G _ ρ
  obtain ⟨e⟩ := nonempty_equiv_sum_self (E := E)
  ext g
  let gc : MonE E := MonE.mk (fun z => e.symm (Sum.map (monFun g) id (e z))) fun a b h => by
    simpa using (Sum.map_injective.2 ⟨monFun_injective g, Function.injective_id⟩)
      (e.symm.injective h)
  let i₁ : MonE E := MonE.mk (fun k => e.symm (Sum.inl k)) fun a b h => by simpa using h
  let i₂ : MonE E := MonE.mk (fun k => e.symm (Sum.inr k)) fun a b h => by simpa using h
  have h₁ : gc * i₂ = i₂ := mon_ext fun z => by
    change e.symm (Sum.map (monFun g) id (e (e.symm (Sum.inr z)))) = e.symm (Sum.inr z)
    rw [Equiv.apply_symm_apply]
    rfl
  have h₂ : gc * i₁ = i₁ * g := mon_ext fun z => by
    change e.symm (Sum.map (monFun g) id (e (e.symm (Sum.inl z))))
      = e.symm (Sum.inl (monFun g z))
    rw [Equiv.apply_symm_apply]
    rfl
  have hgc : ρ gc = 1 := by
    have := congrArg ρ h₁
    rwa [map_mul, _root_.mul_eq_right] at this
  have := congrArg ρ h₂
  rw [map_mul, map_mul, hgc, one_mul, eq_comm, _root_.mul_eq_left] at this
  rw [this, MonoidHom.one_apply]

end MonE

/-! ## The covering lemma (pp. 74–78) and the congruence of p. 83 -/

section Covering

open CategoryTheory

variable {X : Type*} [Category X] {a b ξ ξ' x : X}

/-- **The relation `(*)`** (p. 74) on `E(x) = Hom(x, ξ) ⊔ Hom(x, ξ')`, for the square
`λ : a → ξ`, `λ' : a → ξ'`, `μ : b → ξ`, `μ' : b → ξ'`: `λv ∼ λ'v` for `v : x → a` and
`μw ∼ μ'w` for `w : x → b`. `R(x)` is the equivalence relation it generates. -/
@[montpellier "158, 74"]
def relStar (l : a ⟶ ξ) (l' : a ⟶ ξ') (m : b ⟶ ξ) (m' : b ⟶ ξ') :
    (x ⟶ ξ) ⊕ (x ⟶ ξ') → (x ⟶ ξ) ⊕ (x ⟶ ξ') → Prop
  | Sum.inl f, Sum.inr g =>
      (∃ v : x ⟶ a, f = v ≫ l ∧ g = v ≫ l') ∨ ∃ w : x ⟶ b, f = w ≫ m ∧ g = w ≫ m'
  | _, _ => False

variable (l : a ⟶ ξ) (l' : a ⟶ ξ') (m : b ⟶ ξ) (m' : b ⟶ ξ')

/-- **The covering lemma, the inclusion proved on p. 78**: if `u : x → ξ` and `u' : x → ξ'` are
congruent modulo `R(x)`, then `u` factors through `(a, λ)` or through `(b, μ)` — the first link
of a chain from `u` to `u'` is one of the relations `(*)`. -/
@[montpellier "158, 76–78"]
theorem factor_of_eqvGen {u : x ⟶ ξ} {u' : x ⟶ ξ'}
    (h : Relation.EqvGen (relStar l l' m m') (Sum.inl u) (Sum.inr u')) :
    (∃ v : x ⟶ a, u = v ≫ l) ∨ ∃ w : x ⟶ b, u = w ≫ m := by
  by_contra hF
  simp only [not_or, not_exists] at hF
  have key : ∀ s t, relStar l l' m m' s t → (s = Sum.inl u ↔ t = Sum.inl u) := by
    rintro (f | f) (g | g) hst
    · exact hst.elim
    · refine ⟨fun hs => ?_, fun ht => (Sum.inr_ne_inl ht).elim⟩
      rcases hst with ⟨v, rfl, -⟩ | ⟨w, rfl, -⟩
      · exact (hF.1 v (Sum.inl_injective hs).symm).elim
      · exact (hF.2 w (Sum.inl_injective hs).symm).elim
    · exact hst.elim
    · exact hst.elim
  have := (eqvGen_iff (Q := fun s => s = Sum.inl u) key h).1 rfl
  exact Sum.inr_ne_inl this

/-- **The covering lemma, the other inclusion** (p. 76): `v ≫ λ` is congruent to `v ≫ λ'`. -/
@[montpellier "158, 76"]
theorem eqvGen_of_factor_l (v : x ⟶ a) :
    Relation.EqvGen (relStar l l' m m') (Sum.inl (v ≫ l)) (Sum.inr (v ≫ l')) :=
  .rel _ _ (Or.inl ⟨v, rfl, rfl⟩)

/-- **The covering lemma, the other inclusion** (p. 76): `w ≫ μ` is congruent to `w ≫ μ'`. -/
@[montpellier "158, 76"]
theorem eqvGen_of_factor_m (w : x ⟶ b) :
    Relation.EqvGen (relStar l l' m m') (Sum.inl (w ≫ m)) (Sum.inr (w ≫ m')) :=
  .rel _ _ (Or.inr ⟨w, rfl, rfl⟩)

/-- **P. 83**: from `λ'v = μ'w` one concludes `λv ∼ μw` modulo `R(x)`. -/
@[montpellier "158, 83"]
theorem eqvGen_of_eq {v : x ⟶ a} {w : x ⟶ b} (h : v ≫ l' = w ≫ m') :
    Relation.EqvGen (relStar l l' m m') (Sum.inl (v ≫ l)) (Sum.inl (w ≫ m)) :=
  .trans _ _ _ (eqvGen_of_factor_l l l' m m' v)
    (h ▸ .symm _ _ (eqvGen_of_factor_m l l' m m' w))

/-- **P. 83**: « mais nullement `λv = μw` ». In the category of types, with
`x = a = b = ξ = ξ' = Bool`, `λ = id`, `μ = not`, `λ' = μ'` constant at `false`, and `v = w`
constant at `true`: `λ'v = μ'w` and `λv ≠ μw`. -/
@[montpellier "158, 83"]
theorem not_eq_counterexample :
    ∃ (l l' m m' v w : Bool → Bool), l' ∘ v = m' ∘ w ∧ l ∘ v ≠ m ∘ w :=
  ⟨id, fun _ => false, not, fun _ => false, fun _ => true, fun _ => true, rfl,
    fun h => by simpa using congrFun h true⟩

end Covering

/-! ## The group `Δ(E)` (p. 17) -/

section Delta

/-- The relations of `Δ(E)` (p. 17): `[x,x] = 1`, `[x,y][y,x] = 1`, `[x,y][y,z] = [x,z]`. -/
def deltaRels (E : Type*) : Set (FreeGroup (E × E)) :=
  {r | (∃ x, r = .of (x, x)) ∨ (∃ x y, r = .of (x, y) * .of (y, x)) ∨
    ∃ x y z, r = .of (x, y) * .of (y, z) * (.of (x, z))⁻¹}

/-- **`Δ(E)`** (p. 17): the group generated by symbols `[x,y]`, `(x,y) ∈ E²`, subject to
`[x,x] = 1`, `[x,y][y,x] = 1`, `[x,y][y,z] = [x,z]`. -/
@[montpellier "158, 17"]
abbrev Delta (E : Type*) := PresentedGroup (deltaRels E)

variable {E : Type*}

/-- The generator `[x,y]` of `Δ(E)`. -/
def br (x y : E) : Delta E := PresentedGroup.of (x, y)

theorem br_self (x : E) : br x x = 1 :=
  PresentedGroup.one_of_mem (Or.inl ⟨x, rfl⟩)

theorem br_mul_br_swap (x y : E) : br x y * br y x = 1 := by
  have := PresentedGroup.one_of_mem (rels := deltaRels E) (Or.inr (Or.inl ⟨x, y, rfl⟩))
  rwa [map_mul] at this

theorem br_mul_br (x y z : E) : br x y * br y z = br x z := by
  have := PresentedGroup.one_of_mem (rels := deltaRels E) (Or.inr (Or.inr ⟨x, y, z, rfl⟩))
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at this
  exact this

variable {n : ℕ}

/-- `g₀ g₁ ⋯ g_{k−1}` in the free group on `g₀, …, g_{n−1}`. -/
def prodG : ℕ → FreeGroup (Fin n)
  | 0 => 1
  | k + 1 => prodG k * if h : k < n then .of ⟨k, h⟩ else 1

/-- `[x,y] ↦ (g₀ ⋯ g_{x−1})⁻¹ (g₀ ⋯ g_{y−1})`, i.e. `g_x ⋯ g_{y−1}` for `x < y`. -/
def deltaToFree : Delta (Fin (n + 1)) →* FreeGroup (Fin n) :=
  PresentedGroup.toGroup (f := fun p => (prodG p.1.val)⁻¹ * prodG p.2.val) <| by
    rintro r (⟨x, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, z, rfl⟩) <;> simp [mul_assoc]

/-- `gᵢ ↦ [i, i+1]`. -/
def freeToDelta : FreeGroup (Fin n) →* Delta (Fin (n + 1)) :=
  FreeGroup.lift fun i => br i.castSucc i.succ

theorem freeToDelta_prodG {k : ℕ} (hk : k ≤ n) :
    freeToDelta (prodG k) = br (0 : Fin (n + 1)) ⟨k, by omega⟩ := by
  induction k with
  | zero => simpa [prodG] using (br_self (0 : Fin (n + 1))).symm
  | succ k ih =>
    have hkn : k < n := by omega
    rw [prodG, map_mul, ih (by omega)]
    simp only [hkn, ↓reduceDIte, freeToDelta, FreeGroup.lift_apply_of]
    exact br_mul_br _ _ _

/-- **`Δ(E)` is free** (p. 17): for `E = [0, n]` (`n + 1` points), the `gᵢ = [i, i+1]`,
`0 ≤ i < n`, form a free basis of `Δ(E)`, which is thus free of rank `n`, the cardinal of `E`
minus one. -/
@[montpellier "158, 17"]
noncomputable def deltaFree : FreeGroup (Fin n) ≃* Delta (Fin (n + 1)) :=
  MonoidHom.toMulEquiv freeToDelta deltaToFree
    (FreeGroup.ext_hom _ _ fun i => by
      simp [freeToDelta, deltaToFree, br, prodG, Fin.val_succ, i.isLt])
    (PresentedGroup.ext fun p => by
      obtain ⟨x, y⟩ := p
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, deltaToFree,
        PresentedGroup.toGroup.of, map_mul, map_inv]
      rw [freeToDelta_prodG (by omega), freeToDelta_prodG (by omega), ← mul_one (br _ _)⁻¹,
        ← br_mul_br_swap (0 : Fin (n + 1)) x, ← mul_assoc, inv_mul_cancel, one_mul]
      exact br_mul_br _ _ _)

@[simp]
theorem deltaFree_of (i : Fin n) : deltaFree (FreeGroup.of i) = br i.castSucc i.succ :=
  show freeToDelta (FreeGroup.of i) = _ from FreeGroup.lift_apply_of

end Delta

end Grothendieck.Folder158
