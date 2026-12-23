/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
import Grothendieck.Attr

/-!
# Folder 74: ternary relations, loops, quadratic maps (pages 5–16, 35–39, 128)

The algebraic pages of folder 74 (« Complexes cubiques »), in their order.

## Main results

* (p. 5) three maps `u₁, u₂, u₃ : G → G'` between groups with `uᵢ 1 = 1` and
  `xyz = 1 ⇒ u₁(x) u₂(y) u₃(z) = 1` are one and the same group homomorphism (`page5`), as the
  page proves.
* (p. 10) the identities `σ₂σ₁ = id`, … do not follow from the conditions a)–c) of the page
  alone: the relation `x + z = y` on `ℤ/3` satisfies a)–c) with `σ₁ = id`, `σ₂ = -id`
  (`page10_needs_page8`; with `Γ` itself and the maps `σᵢ` defined by c),
  `page10_needs_page8_sigma`). On the page they come from the hypothesis `u₁u₂u₃ = id` admitted on
  p. 8.
* (p. 12) with `Γ = {(x, y, z) | z = σ(x.y)}` and `σ² = id`, the conditions b), c) make `e` a
  two-sided unit and `σ x` a two-sided inverse of `x` (`page12`).
* (p. 13) for `Γ = {xyz = 1}` in a group and a point `(a, b, c)` of `Γ`: `g₁g₂g₃ = id`,
  `f₃f₂f₁(x) = b x⁻¹ b`, the symmetry `(x, y, z) ↦ (a x⁻¹ a, a⁻¹ z⁻¹, y⁻¹ a⁻¹)` preserves `Γ`,
  and `σ = (·)⁻¹` reverses products (`page13`).
* (p. 16, a page struck through in his hand, outside the count) loops of order 2 and 3 are
  commutative groups, as the struck computations find (`loop_three_assoc`); a loop of order 5
  that is not associative (`loop_five_not_assoc`).
* (pp. 33–35) a map `λ : V → Z` with `λ(0) = 0` whose second difference
  `λ(x+u+v) − λ(x+u) − λ(x+v) + λ(x)` does not depend on `x` has bi-additive
  `μ(u, v) = λ(u+v) − λ(u) − λ(v)` (`page35_biadditive`), and two such maps with the same `μ`
  differ by an additive map (`page35_torsor`).
* (p. 38) if `2x = 0` on `V`, then `μ(x, x) = −2λ(x)` (`page38`).
* (p. 39) on `𝔽₂²`, `q(x) = 0` for `x = 0` and `1` otherwise is the quadratic form
  `x₁² + x₁x₂ + x₂²`, with polar form `x₁y₂ + x₂y₁` (`page39`).
* (p. 128) on `V = 𝔽₂^I`, `u(x) = x + δη(x)` (`η` the sum of the coordinates, `δ` the diagonal)
  is injective if and only if `card I` is even (`page128_injective_iff`): with
  `card I = 1 + 2^ν`, exactly when `ν = 0`, as the page says (« Si `ν = 0`, `u` est injectif »;
  the facsimile and the second transcription read `ν = 0`, our transcription `ν ≠ 0`).

## Not formalised

The categories `𝒞`, `𝒞'` of pp. 1–6 and the full faithfulness of `φ` (p. 6): the
homomorphism lemma of p. 5 is the step that proves it. The boxed identities of pp. 14–15 in a
loop. The universal module `𝔷_V` and the canonical extension of pp. 37–39.

## References

* A. Grothendieck, folder 74, pp. 5–16, 33–39, 128; modernised reading
  `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74Loops

/-! ## Page 5: the homomorphism lemma -/

/-- **Page 5.** Three maps `u₁, u₂, u₃ : G → G'` with `uᵢ(1) = 1` such that `xyz = 1` implies
`u₁(x) u₂(y) u₃(z) = 1` are equal to one and the same group homomorphism. -/
@[montpellier "74, 5"]
theorem page5 {G G' : Type*} [Group G] [Group G'] (u₁ u₂ u₃ : G → G') (h₁ : u₁ 1 = 1)
    (h₂ : u₂ 1 = 1) (h₃ : u₃ 1 = 1) (h : ∀ x y z, x * y * z = 1 → u₁ x * u₂ y * u₃ z = 1) :
    ∃ f : G →* G', ⇑f = u₁ ∧ ⇑f = u₂ ∧ ⇑f = u₃ := by
  -- `x = 1`: `u₃ y⁻¹ = (u₂ y)⁻¹`; `y = 1`: `u₃ x⁻¹ = (u₁ x)⁻¹`; `z = 1`: `u₂ x⁻¹ = (u₁ x)⁻¹`.
  have a : ∀ y, u₃ y⁻¹ = (u₂ y)⁻¹ := fun y => by
    have := h 1 y y⁻¹ (by group); rw [h₁, one_mul] at this
    exact eq_inv_of_mul_eq_one_right this
  have b : ∀ x, u₃ x⁻¹ = (u₁ x)⁻¹ := fun x => by
    have := h x 1 x⁻¹ (by group); rw [h₂, mul_one] at this
    exact eq_inv_of_mul_eq_one_right this
  have c : ∀ x, u₂ x⁻¹ = (u₁ x)⁻¹ := fun x => by
    have := h x x⁻¹ 1 (by group); rw [h₃, mul_one] at this
    exact eq_inv_of_mul_eq_one_right this
  have e12 : u₁ = u₂ := funext fun x => by
    have := (b x).symm.trans (a x); exact inv_injective this
  have e23 : u₂ = u₃ := funext fun y => by
    have := a y⁻¹; rw [inv_inv, c, inv_inv] at this
    rw [this]; exact (congrFun e12 y).symm
  have c' : ∀ z, u₁ z⁻¹ = (u₁ z)⁻¹ := fun z => by rw [e12, c, e12]
  have hmul : ∀ x y, u₁ (x * y) = u₁ x * u₁ y := fun x y => by
    have := h x y (x * y)⁻¹ (by group)
    rw [← e23, ← e12, c'] at this
    exact (mul_inv_eq_one.mp this).symm
  exact ⟨⟨⟨u₁, h₁⟩, hmul⟩, rfl, e12, e12.trans e23⟩

/-! ## Page 10: what conditions a)–c) give alone -/

/-- **Page 10, the identities `σ₂σ₁ = id`, … need the hypothesis of page 8.** The relation
`Γ = {(x, y, z) | x + z = y}` on `ℤ/3` satisfies a) (any two coordinates determine the third)
and b) (`(0, 0, 0) ∈ Γ`); its maps `σ₁` (`(0, x, σ₁ x) ∈ Γ`) and `σ₂` (`(σ₂ x, 0, x) ∈ Γ`)
are `id` and `-id`, so `σ₂ σ₁ ≠ id`. -/
@[montpellier "74, 10"]
theorem page10_needs_page8 :
    (∀ x y : ZMod 3, ∃! z, x + z = y) ∧ (∀ x y : ZMod 3, ∃! z, z + y = x) ∧
      (∀ x y : ZMod 3, ∃! z, x + y = z) ∧ (0 : ZMod 3) + 0 = 0 ∧ (∀ x : ZMod 3, 0 + x = x) ∧
      (∀ x : ZMod 3, -x + x = 0) ∧ ∃ x : ZMod 3, -x ≠ x := by
  unfold ExistsUnique; decide

/-- **Page 10, with `σ₁, σ₂, σ₃` defined by c).** There are a ternary relation `Γ` on `ℤ/3` and a
point `e` satisfying a) (any two coordinates determine the third) and b) (`(e, e, e) ∈ Γ`), with
maps `σ₁, σ₂, σ₃` as c) defines them (`(e, x, σ₁ x)`, `(σ₂ x, e, x)`, `(x, σ₃ x, e) ∈ Γ`), such
that every `σ₁, σ₂` defined by c) have `σ₂ ∘ σ₁ ≠ id`: the identities written on the page do not
follow from a)–c). Here `Γ = {(x, y, z) | x + z = y}` and `e = 0`, so `σ₁ = id`, `σ₂ = -id`. -/
@[montpellier "74, 10"]
theorem page10_needs_page8_sigma : ∃ (Γ : ZMod 3 → ZMod 3 → ZMod 3 → Prop) (e : ZMod 3),
    (∀ x y, (∃! z, Γ x y z) ∧ (∃! z, Γ z x y) ∧ ∃! z, Γ x z y) ∧ Γ e e e ∧
      (∃ σ₁ σ₂ σ₃ : ZMod 3 → ZMod 3,
        (∀ x, Γ e x (σ₁ x)) ∧ (∀ x, Γ (σ₂ x) e x) ∧ ∀ x, Γ x (σ₃ x) e) ∧
      ∀ σ₁ σ₂ : ZMod 3 → ZMod 3, (∀ x, Γ e x (σ₁ x)) → (∀ x, Γ (σ₂ x) e x) → σ₂ ∘ σ₁ ≠ id := by
  refine ⟨fun x y z => x + z = y, 0, ?_, rfl, ⟨id, Neg.neg, id, ?_⟩, ?_⟩
  · unfold ExistsUnique; decide
  · decide
  · intro σ₁ σ₂ h₁ h₂ h
    have a : σ₁ 1 = 1 := by simpa using h₁ 1
    have b : σ₂ 1 + 1 = 0 := h₂ 1
    have c : σ₂ (σ₁ 1) = 1 := congrFun h 1
    rw [a] at c
    rw [c] at b
    exact absurd b (by decide)

/-! ## Page 12: the loop -/

/-- **Page 12.** A pointed set `(G, e)` with a law `x.y` and an involution `σ`, and
`Γ = {(x, y, z) | z = σ(x.y)}`. If `(e, e, e) ∈ Γ` (b) and `(e, x, σx)`, `(σx, e, x)`,
`(x, σx, e)` lie in `Γ` for all `x` (c), then `σ e = e`, `e` is a two-sided unit and `σ x` is
a two-sided inverse of `x`. -/
@[montpellier "74, 12"]
theorem page12 {G : Type*} (mul : G → G → G) (σ : G → G) (e : G) (hσ : ∀ x, σ (σ x) = x)
    (hb : σ (mul e e) = e) (hc₁ : ∀ x, σ (mul e x) = σ x) (hc₂ : ∀ x, σ (mul (σ x) e) = x)
    (hc₃ : ∀ x, σ (mul x (σ x)) = e) :
    σ e = e ∧ (∀ x, mul e x = x) ∧ (∀ x, mul x e = x) ∧ (∀ x, mul x (σ x) = e) ∧
      ∀ x, mul (σ x) x = e := by
  have inj : Function.Injective σ := Function.LeftInverse.injective hσ
  have l : ∀ x, mul e x = x := fun x => inj (hc₁ x)
  have r : ∀ x, mul x e = x := fun x => by
    have := hc₂ (σ x); rw [hσ] at this; exact inj this
  have se : σ e = e := by have := hb; rwa [l] at this
  have i : ∀ x, mul x (σ x) = e := fun x => inj ((hc₃ x).trans se.symm)
  exact ⟨se, l, r, i, fun x => by have := i (σ x); rwa [hσ] at this⟩

/-! ## Page 13: the group case -/

/-- **Page 13.** In a group, with `Γ = {xyz = 1}` and `(a, b, c) ∈ Γ`, the maps
`f₁(x) = x⁻¹a⁻¹`, `f₂(x) = x⁻¹b⁻¹`, `f₃(x) = x⁻¹c⁻¹`: `g₁g₂g₃ = (f₃f₂f₁)² = id` (with
`g₁ = f₃f₂`, `g₂ = f₁f₃`, `g₃ = f₂f₁`); `f₃f₂f₁(x) = b x⁻¹ b`; the map
`(x, y, z) ↦ (a x⁻¹ a, a⁻¹ z⁻¹, y⁻¹ a⁻¹)` sends `Γ` into `Γ`; and `σ = (·)⁻¹` satisfies the box
`σ(xy) = σ(y) σ(x)`. -/
@[montpellier "74, 13"]
theorem page13 {G : Type*} [Group G] (a b c : G) (habc : a * b * c = 1) :
    let f₁ : G → G := fun x => x⁻¹ * a⁻¹
    let f₂ : G → G := fun x => x⁻¹ * b⁻¹
    let f₃ : G → G := fun x => x⁻¹ * c⁻¹
    (∀ x, f₃ (f₂ (f₁ (f₃ (f₂ (f₁ x))))) = x) ∧ (∀ x, f₃ (f₂ (f₁ x)) = b * x⁻¹ * b) ∧
      (∀ x y z, x * y * z = 1 → a * x⁻¹ * a * (a⁻¹ * z⁻¹) * (y⁻¹ * a⁻¹) = 1) ∧
      ∀ x y : G, (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  intro f₁ f₂ f₃
  obtain rfl : c = (a * b)⁻¹ := eq_inv_of_mul_eq_one_right habc
  refine ⟨fun x => ?_, fun x => ?_, fun x y z h => ?_, fun x y => mul_inv_rev x y⟩
  · simp only [f₁, f₂, f₃]; group
  · simp only [f₁, f₂, f₃]; group
  · obtain rfl : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right h
    group

/-! ## Page 16: small loops -/

/-- A loop structure on `Fin n` with unit `e`: `e` is a two-sided unit and every row and every
column of the table `m` is a bijection. -/
def IsLoop {n : ℕ} (m : Fin n → Fin n → Fin n) (e : Fin n) : Prop :=
  (∀ x, m e x = x ∧ m x e = x) ∧ (∀ a, Function.Bijective (m a)) ∧
    ∀ a, Function.Bijective fun x => m x a

instance {n : ℕ} (m : Fin n → Fin n → Fin n) (e : Fin n) : Decidable (IsLoop m e) := by
  unfold IsLoop; infer_instance

/-- The law is associative. -/
def Assoc {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop := ∀ x y z, m (m x y) z = m x (m y z)

instance {n : ℕ} (m : Fin n → Fin n → Fin n) : Decidable (Assoc m) := by
  unfold Assoc; infer_instance

/-- The table of a law on `Fin 3` with unit `0`. -/
def tbl3 (p q r s : Fin 3) : Fin 3 → Fin 3 → Fin 3 := ![ ![0, 1, 2], ![1, p, q], ![2, r, s]]

theorem tbl3_key : ∀ p q r s : Fin 3, IsLoop (tbl3 p q r s) 0 →
    Assoc (tbl3 p q r s) ∧ ∀ x y, tbl3 p q r s x y = tbl3 p q r s y x := by
  decide +kernel

/-- The struck computations of page 16 (`e a`, `e a b`): a loop of order `2` or `3` is a
commutative group; every loop law on `Fin 2` or `Fin 3` is associative and commutative. -/
theorem loop_three_assoc :
    (∀ m : Fin 2 → Fin 2 → Fin 2, IsLoop m 0 → Assoc m ∧ ∀ x y, m x y = m y x) ∧
      ∀ m : Fin 3 → Fin 3 → Fin 3, IsLoop m 0 → Assoc m ∧ ∀ x y, m x y = m y x := by
  refine ⟨by decide +kernel, fun m h => ?_⟩
  have e : m = tbl3 (m 1 1) (m 1 2) (m 2 1) (m 2 2) := by
    funext x y
    fin_cases x <;> fin_cases y <;> simp [tbl3, (h.1 _).1, (h.1 _).2]
  rw [e] at h ⊢
  exact tbl3_key _ _ _ _ h

/-- A loop law of order `5`. -/
def loop5 : Fin 5 → Fin 5 → Fin 5 :=
  ![ ![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![2, 4, 0, 1, 3], ![3, 2, 4, 0, 1], ![4, 3, 1, 2, 0]]

/-- `loop5` is a loop of order `5` that is not associative (`(1·1)·2 ≠ 1·(1·2)`): the
associativity found for orders `2` and `3` on page 16 does not persist. -/
theorem loop_five_not_assoc : IsLoop loop5 0 ∧ ¬ Assoc loop5 := by
  decide +kernel

/-! ## Pages 33–35: second differences -/

section Differences

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]

/-- **Page 35.** If `λ(0) = 0` and the second difference `λ(x+u+v) − λ(x+u) − λ(x+v) + λ(x)`
does not depend on `x` (the relation `(*)` of p. 33, as rewritten on p. 35), then it equals
`μ(u, v) = λ(u+v) − λ(u) − λ(v)`, and `μ` is symmetric and bi-additive. -/
@[montpellier "74, 35"]
theorem page35_biadditive (l : V → Z) (h0 : l 0 = 0)
    (h : ∀ x y u v, l (x + u + v) - l (x + u) - l (x + v) + l x =
      l (y + u + v) - l (y + u) - l (y + v) + l y) :
    (∀ x u v, l (x + u + v) - l (x + u) - l (x + v) + l x = l (u + v) - l u - l v) ∧
      (∀ u v, l (u + v) - l u - l v = l (v + u) - l v - l u) ∧
      ∀ u u' v, l (u + u' + v) - l (u + u') - l v =
        (l (u + v) - l u - l v) + (l (u' + v) - l u' - l v) := by
  have h1 : ∀ x u v, l (x + u + v) - l (x + u) - l (x + v) + l x = l (u + v) - l u - l v :=
    fun x u v => by simpa [h0] using h x 0 u v
  refine ⟨h1, fun u v => by rw [add_comm v u]; abel, fun u u' v => ?_⟩
  rw [← h1 u' u v, show u + u' + v = u' + u + v by abel, add_comm u u']
  abel

/-- **Page 35.** A map `f` with `f(0) = 0` and vanishing second difference is additive. -/
@[montpellier "74, 35"]
theorem page35_hom (f : V → Z) (h0 : f 0 = 0)
    (h : ∀ x u v, f (x + u + v) - f (x + u) - f (x + v) + f x = 0) (u v : V) :
    f (u + v) = f u + f v := by
  have := h 0 u v
  simp only [zero_add, h0, add_zero] at this
  rw [← sub_eq_zero, ← this]; abel

/-- **Page 35.** Two maps with the same `μ` differ by an additive map: the solutions form a
torsor under the additive maps. -/
@[montpellier "74, 35"]
theorem page35_torsor (l l' : V → Z)
    (h : ∀ u v, l (u + v) - l u - l v = l' (u + v) - l' u - l' v) (u v : V) :
    (l' - l) (u + v) = (l' - l) u + (l' - l) v := by
  simp only [Pi.sub_apply]
  have e := h u v
  rw [← sub_eq_zero] at e ⊢
  rw [show l' (u + v) - l (u + v) - (l' u - l u + (l' v - l v)) =
    -(l (u + v) - l u - l v - (l' (u + v) - l' u - l' v)) by abel, e, neg_zero]

/-- **Page 38.** If `2x = 0` in `V` and `λ(0) = 0`, then `μ(x, x) = λ(2x) − 2λ(x) = −2λ(x)`. -/
@[montpellier "74, 38"]
theorem page38 (l : V → Z) (h0 : l 0 = 0) (h2 : ∀ x : V, x + x = 0) (x : V) :
    l (x + x) - l x - l x = -(2 • l x) := by
  rw [h2, h0]; abel

end Differences

/-! ## Page 39: the canonical quadratic form of `𝔽₂²` -/

/-- `q(x) = 0` if `x = 0`, `1` otherwise, on `𝔽₂²`. -/
def q39 (x : ZMod 2 × ZMod 2) : ZMod 2 := if x = 0 then 0 else 1

/-- **Page 39.** On a plane over `𝔽₂`, the function equal to `0` at `0` and `1` elsewhere is
the quadratic form `x₁² + x₁x₂ + x₂²`: it is homogeneous of degree 2 and its polar form
`(x, y) ↦ q(x + y) − q(x) − q(y)` is the bilinear form `x₁y₂ + x₂y₁`. -/
@[montpellier "74, 39"]
theorem page39 :
    (∀ x, q39 x = x.1 ^ 2 + x.1 * x.2 + x.2 ^ 2) ∧
      (∀ x y, q39 (x + y) - q39 x - q39 y = x.1 * y.2 + x.2 * y.1) ∧
      ∀ (a : ZMod 2) x, q39 (a • x) = a ^ 2 * q39 x := by
  decide

/-! ## Page 128: the map `u(x) = x + δη(x)` -/

/-- `u(x) = x + δη(x)` on `𝔽₂^I`: `η` is the sum of the coordinates, `δ` the diagonal. -/
def u128 (I : Type*) [Fintype I] (x : I → ZMod 2) : I → ZMod 2 := fun i => x i + ∑ j, x j

/-- `η(u(x)) = (1 + card I) η(x)`. -/
theorem sum_u128 (I : Type*) [Fintype I] (x : I → ZMod 2) :
    ∑ i, u128 I x i = ((Fintype.card I : ZMod 2) + 1) * ∑ i, x i := by
  simp only [u128, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Page 128.** `u` is injective if and only if `card I` is even; for `card I = 1 + 2^ν`, if and
only if `ν = 0`. -/
@[montpellier "74, 128"]
theorem page128_injective_iff (I : Type*) [Fintype I] :
    Function.Injective (u128 I) ↔ Even (Fintype.card I) := by
  refine ⟨fun hu => ?_, fun he x y hxy => ?_⟩
  · by_contra ho
    rw [Nat.not_even_iff_odd] at ho
    have hne : Nonempty I := Fintype.card_pos_iff.mp ho.pos
    have h1 : (Fintype.card I : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr ho
    have : u128 I (fun _ => 1) = u128 I 0 := by
      funext i
      simp only [u128, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1, Pi.zero_apply,
        mul_one]
      decide
    obtain ⟨i⟩ := hne
    exact one_ne_zero (congrFun (hu this) i)
  · have h0 : (Fintype.card I : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr he
    have hs : ∑ i, x i = ∑ i, y i := by
      have := congrArg (fun z => ∑ i, z i) hxy
      simpa only [sum_u128, h0, zero_add, one_mul] using this
    funext i
    have := congrFun hxy i
    simp only [u128, hs] at this
    exact add_right_cancel this

end Grothendieck.Folder74Loops
