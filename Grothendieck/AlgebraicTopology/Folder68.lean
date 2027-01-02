/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Alternating.Curry
import Grothendieck.Attr

/-!
# Folder 68: theories of orientation characterised by their Stokes maps (pages 49, 51)

The finding `68-orientation-stokes-axioms` (`src/content/findings.ts`) states the theorem of
page 49 of the reading (`transcripts/68/68.modern.tex`, section VI): on the groupoid of
finite-dimensional real vector spaces, a *theory of orientation* is a functor `Ω` to
two-element sets with `Ω(0) ≃ {±1}` and, for every hyperplane `W ⊂ V` and closed half-space
`V′` bounded by `W`, a Stokes bijection `St_{V′} : Ω(V) → Ω(W)`, natural in `(V, V′)`, with
`St_{V″} = τ ∘ St_{V′}` for the opposite half-space `V″`; every morphism of theories is an
isomorphism, two theories are related by exactly one isomorphism, and the action of
`GL(n, ℝ)` on `Ω(ℝⁿ)` is `sg ∘ det`.

All of the claim is proved here.

What the formalisation found: the bijectivity of the Stokes maps is used as an axiom, as the
reading says (the cardinality argument of page 49 would not give it). Theorem a) and the
uniqueness in b) use neither the axiom on opposite half-spaces nor the naturality of `St`, only
the bijectivity of `St`, the compatibilities of a morphism and `Ω(0) ≃ {±1}`; the axiom on
opposite half-spaces is used only for existence, through the action of `diag(1, …, 1, −1)`.

## Main results

* `Hom.bijective`, `Hom.isIso`: Theorem a) — every morphism is an isomorphism, its inverse
  being a morphism (page 49; induction on the dimension through the Stokes maps).
* `Hom.ext_app`: uniqueness in b) (page 49).
* `canonical`, `exists_unique_hom`: b) — between two theories there is exactly one morphism.
* `Theory.fixes_iff_det_pos`, `Theory.map_eq_iff_det_pos`, `Theory.map_ne_iff_det_neg`:
  page 51 — `g ∈ GL(n, ℝ)` fixes `Ω(ℝⁿ)` iff `det g > 0` and acts by `τ` iff `det g < 0`;
  `Theory.fixes_iff_det_pos'` on any `V`.
* `PreTheory.card`: the « Cor. » of axiom 1) of page 49 — for the axioms as first written
  (`PreTheory`, `Theory` without `card`), `card Ω(V) = 2` follows from `Ω(0) ≃ {±1}` and the
  bijectivity of the Stokes maps, by induction on the dimension; so `PreTheory.toTheory`.
* `page49_lemma1`: Lemme 1 of p. 49, a map between two-element sets.
* `page49_lemma2`: Lemme 2 of p. 49, `φ : P × Q → R` factors through a bijection
  `P ∧ Q ≃ R` iff `φ(x, ·)` is bijective and `φ(x', ·) = a_R ∘ φ(x, ·)`.
* `page49_axiomes_equivalents`: the « Axiomes équivalents » of p. 49 — for Stokes maps between
  sets of cardinal 2, axioms 1), 2) hold iff `(H, ω) ↦ St_H ω` factors through a bijection
  `Dem_{W,V} ∧ Ω(V) ≃ Ω(W)`; `Dem_{W,V}` has two elements, `H` and `-H` (`card_Dem`).
* `page49_axiomes_equivalents_natural`: the bijections `Dem_{W,V} ∧ Ω(V) ≃ Ω(W)` are natural
  in `(V, W)` (`wedgeMap`, from `St_natural`).
* `exists_theory`: Th. c), « Existence d'une théorie de l'orientation ? », a question on the
  page — the usual orientations form a theory (`Model.theory`), so the statements above are
  not vacuous. `Ω(V)` is Mathlib's `Orientation ℝ V (Fin (finrank ℝ V))`, `GL` acts by
  transport, and `St_H [n, b] = [b]` for `n` pointing out of `H` and `b` a basis of `W`
  (« outward normal first »); the axioms are checked on bases, through
  `det_{(n, b)} (n', b') = (f n' / f n) det_b b'` (`Model.det_cons`).

## Implementation notes

The groupoid is that of finite-dimensional real vector spaces in `Type` and their linear
isomorphisms; `Theory` carries `Ω`, its action `map` (functorial), `card`
(`Nat.card (Ω V) = 2`), `zero : Ω(ℝ⁰) ≃ ℤˣ`, and `St W H` for `IsHalfSpace W H` (a nonzero
linear form `f` with `ker f = W` and `H = {f ≥ 0}`; the opposite half-space is `-H`). The
naturality of `St` is stated for every isomorphism `e : V ≃ V₂` carrying `(W, H)` to
`(W₂, H₂)`, with the restriction `e.ofSubmodules`. The axiom `St_{-H} = τ ∘ St_H` is stated
as `St_{-H} ω ≠ St_H ω`, which on a two-element set is the same. A morphism (`Hom`) is a
natural transformation compatible with `zero` and `St`.

The step « de proche en proche » of page 51 is supplied by mathlib's induction principle for
invertible matrices (`Matrix.diagonal_transvection_induction_of_det_ne_zero`): a transvection
is the square of a transvection and a positive diagonal matrix is a square, so they act
trivially on a two-element set; `diag(1, …, 1, −1)` acts by `τ` by the axiom on opposite
half-spaces (`Theory.not_fixes_reflect`), and the other `diag(…, −1, …)` are its conjugates by
permutations. The existence in b) follows the reduction of page 51: reference elements
`r_n ∈ Ω(ℝⁿ)` with `s_{n+1}(r_{n+1}) = r_n` for the half-space `ℝⁿ × ℝ₊`, the bijection
`ψ_n` with `r_n ↦ r′_n`, which commutes with `GL(n, ℝ)` because both actions are `sg ∘ det`,
transported to every `V` by a chart (`phi_eq`: independent of the chart).

## Not formalised

The reformulation of p. 51 in terms of `(Ω_n)`, `ε_n : GL(n, ℝ) → ℤ/2` and `ω_n ≃ ω_{n−1}`.

## References

* A. Grothendieck, folder 68, pp. 49, 51 (finding `68-orientation-stokes-axioms`); modernised
  reading `transcripts/68/68.modern.tex`, section VI
-/

@[expose] public section



open Module Pointwise

namespace Grothendieck.Folder68

/-! ## Two-element sets -/

section TwoElements

variable {P Q : Type*}

theorem two_elem (hP : Nat.card P = 2) {a b c : P} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' c).1 hP
  exact (hy a ha).trans (hy b hb).symm

open scoped Classical in
/-- The other element of a two-element set: `τ_P x`. -/
noncomputable def other (x : P) : P := if h : ∃ y, y ≠ x then h.choose else x

theorem other_ne (hP : Nat.card P = 2) (x : P) : other x ≠ x := by
  have h : ∃ y, y ≠ x := ((Nat.card_eq_two_iff' x).1 hP).exists
  rw [other, dite_eq_left h]
  exact h.choose_spec

theorem eq_other (hP : Nat.card P = 2) {x y : P} (h : y ≠ x) : y = other x :=
  two_elem hP h (other_ne hP x)

/-- Two injective maps into a two-element set that agree at one point agree. -/
theorem eq_of_inj_of_eq (hQ : Nat.card Q = 2) {f g : P → Q} (hf : Function.Injective f)
    (hg : Function.Injective g) {x₀ : P} (h : f x₀ = g x₀) : f = g := by
  funext y
  by_cases hy : y = x₀
  · rw [hy, h]
  · exact two_elem hQ (fun e => hy (hf (e.trans h.symm))) (fun e => hy (hg e))

/-- A bijection of a two-element set fixes every point or none. -/
theorem fix_all_or_none (hP : Nat.card P = 2) {σ : P → P} (hσ : Function.Injective σ) :
    (∀ x, σ x = x) ∨ ∀ x, σ x ≠ x := by
  by_contra! h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  have hxy : x ≠ y := fun e => hx (e ▸ hy)
  exact hx (two_elem hP (fun e => hxy (hσ (e.trans hy.symm))) hxy)

theorem eq_or_other (hP : Nat.card P = 2) (x y : P) : y = x ∨ y = other x := by
  by_cases h : y = x
  · exact Or.inl h
  · exact Or.inr (eq_other hP h)

theorem injective_iff_ne (hP : Nat.card P = 2) (φ : P → Q) (x : P) :
    Function.Injective φ ↔ φ (other x) ≠ φ x := by
  refine ⟨fun h e => other_ne hP x (h e), fun h a b hab => ?_⟩
  by_contra hne
  rcases eq_or_other hP x a with ha | ha <;> rcases eq_or_other hP x b with hb | hb <;>
    rw [ha, hb] at hab hne
  · exact hne rfl
  · exact h hab.symm
  · exact h hab
  · exact hne rfl

/-- **Page 49, Lemme 1.** For `P`, `Q` of cardinal 2, `x ∈ P`, `x' = a_P x` the other element,
and `φ : P → Q`, the following are equivalent: a) `φ` bijective, b) injective, c) surjective,
d) non-constant, e) `φ` commutes with `ℤ/2` (the involutions `a_P`, `a_Q`), f)
`φ(x') = a_Q φ(x)`. -/
@[montpellier "68, 49"]
theorem page49_lemma1 (hP : Nat.card P = 2) (hQ : Nat.card Q = 2) (φ : P → Q) (x : P) :
    (Function.Bijective φ ↔ Function.Injective φ) ∧
    (Function.Injective φ ↔ Function.Surjective φ) ∧
    (Function.Injective φ ↔ ∃ y z, φ y ≠ φ z) ∧
    (Function.Injective φ ↔ ∀ y, φ (other y) = other (φ y)) ∧
    (Function.Injective φ ↔ φ (other x) = other (φ x)) := by
  have : Finite P := Nat.finite_of_card_ne_zero (by omega)
  have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨e⟩ := Finite.card_eq.1 (hP.trans hQ.symm)
  have hs := Finite.injective_iff_surjective_of_equiv (f := φ) e
  have hf : Function.Injective φ ↔ φ (other x) = other (φ x) :=
    (injective_iff_ne hP φ x).trans ⟨fun h => eq_other hQ h, fun h e => other_ne hQ (φ x) (h ▸ e)⟩
  refine ⟨⟨fun h => h.1, fun h => ⟨h, hs.1 h⟩⟩, hs,
    ⟨fun h => ⟨other x, x, (injective_iff_ne hP φ x).1 h⟩, fun ⟨y, z, h⟩ => ?_⟩,
    ⟨fun h y => eq_other hQ ((injective_iff_ne hP φ y).1 h), fun h => hf.2 (h x)⟩, hf⟩
  rw [injective_iff_ne hP φ y]
  intro e
  rcases eq_or_other hP y z with hz | hz
  · exact h (hz ▸ rfl)
  · exact h (by rw [hz, e])

theorem other_other (hP : Nat.card P = 2) (x : P) : other (other x) = x :=
  two_elem hP (other_ne hP _) (other_ne hP x).symm

variable {R : Type*}

/-- The relation `(u, v) ∼ (a u, a v)` on `P × Q`, whose quotient is `P ∧ Q`. -/
def wedgeRel (p q : P × Q) : Prop := q.1 = other p.1 ∧ q.2 = other p.2

/-- **Page 49, Lemme 2.** For `P`, `Q`, `R` of cardinal 2, `φ : P × Q → R` and `x ∈ P`,
`x' = a x`: a) `φ` factors through a bijection `P ∧ Q → R`, `P ∧ Q` the quotient of `P × Q` by
`(u, v) ∼ (a u, a v)`, iff b) `φ_x = φ(x, ·)` is bijective and `φ_{x'} = a_R ∘ φ_x`. -/
@[montpellier "68, 49"]
theorem page49_lemma2 (hP : Nat.card P = 2) (hQ : Nat.card Q = 2) (hR : Nat.card R = 2)
    (φ : P × Q → R) (x : P) :
    (∃ ψ : Quot (wedgeRel (P := P) (Q := Q)) → R, Function.Bijective ψ ∧
        ∀ p, φ p = ψ (Quot.mk _ p)) ↔
      Function.Bijective (fun y => φ (x, y)) ∧ ∀ y, φ (other x, y) = other (φ (x, y)) := by
  have hsw : ∀ v : Q, Quot.mk (wedgeRel (P := P) (Q := Q)) (other x, v) =
      Quot.mk _ (x, other v) := fun v =>
    (Quot.sound (show wedgeRel (x, other v) (other x, v) from ⟨rfl, (other_other hQ v).symm⟩)).symm
  have : Nonempty Q := (Nat.card_pos_iff.1 (by omega)).1
  have y₀ : Q := Classical.arbitrary Q
  have hnorm : ∀ p : P × Q, ∃ w, Quot.mk (wedgeRel (P := P) (Q := Q)) p = Quot.mk _ (x, w) :=
    fun p => by
      rcases eq_or_other hP x p.1 with h | h
      · exact ⟨p.2, by rw [← h]⟩
      · exact ⟨other p.2, by rw [← hsw, ← h]⟩
  constructor
  · rintro ⟨ψ, hψ, hφ⟩
    have hsurj : Function.Surjective fun y => φ (x, y) := fun z => by
      obtain ⟨q, rfl⟩ := hψ.2 z
      induction q using Quot.ind with
      | mk p =>
        obtain ⟨w, hw⟩ := hnorm p
        exact ⟨w, by simp only [hφ, hw]⟩
    have hinj := (page49_lemma1 hQ hR (fun y => φ (x, y)) y₀).2.1.2 hsurj
    have he := (page49_lemma1 hQ hR (fun y => φ (x, y)) y₀).2.2.2.1.1 hinj
    refine ⟨⟨hinj, hsurj⟩, fun y => ?_⟩
    rw [hφ, hsw, ← hφ]
    exact he y
  · rintro ⟨hb, hx'⟩
    have he := (page49_lemma1 hQ hR (fun y => φ (x, y)) y₀).2.2.2.1.1 hb.1
    have hinv : ∀ u v, φ (other u, other v) = φ (u, v) := fun u v => by
      rcases eq_or_other hP x u with rfl | rfl
      · rw [hx', he v, other_other hR]
      · rw [other_other hP, hx']
        exact he v
    refine ⟨Quot.lift φ fun p q h => ?_, ⟨fun q₁ q₂ h => ?_, fun z => ?_⟩, fun p => rfl⟩
    · obtain ⟨u, v⟩ := p
      obtain ⟨u', v'⟩ := q
      obtain ⟨h1, h2⟩ := h
      change u' = other u at h1
      change v' = other v at h2
      rw [h1, h2, hinv]
    · induction q₁ using Quot.ind with
      | mk p₁ =>
        induction q₂ using Quot.ind with
        | mk p₂ =>
          obtain ⟨w₁, hw₁⟩ := hnorm p₁
          obtain ⟨w₂, hw₂⟩ := hnorm p₂
          rw [hw₁, hw₂] at h ⊢
          rw [hb.1 h]
    · obtain ⟨y, hy⟩ := hb.2 z
      exact ⟨Quot.mk _ (x, y), hy⟩

end TwoElements


/-! ## The axioms (page 49) -/

/-- `H` is a closed half-space of `V` bounded by the hyperplane `W`: there is a nonzero
linear form `f` with kernel `W` and `H = {f ≥ 0}`. The opposite half-space is `-H`. -/
def IsHalfSpace {V : Type*} [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V) (H : Set V) :
    Prop :=
  ∃ f : V →ₗ[ℝ] ℝ, LinearMap.ker f = W ∧ f ≠ 0 ∧ H = {v | 0 ≤ f v}

theorem IsHalfSpace.neg {V : Type*} [AddCommGroup V] [Module ℝ V] {W : Submodule ℝ V}
    {H : Set V} (h : IsHalfSpace W H) : IsHalfSpace W (-H) := by
  obtain ⟨f, hk, hf, rfl⟩ := h
  refine ⟨-f, by rw [LinearMap.ker_neg, hk], neg_ne_zero.2 hf, ?_⟩
  ext v
  simp

/-- Two closed half-spaces bounded by the same hyperplane are equal or opposite. -/
theorem IsHalfSpace.eq_or_neg {V : Type*} [AddCommGroup V] [Module ℝ V] {W : Submodule ℝ V}
    {H H' : Set V} (h : IsHalfSpace W H) (h' : IsHalfSpace W H') : H' = H ∨ H' = -H := by
  obtain ⟨f, hk, hf, rfl⟩ := h
  obtain ⟨g, hk', -, rfl⟩ := h'
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hc
    exact hf (LinearMap.ext fun v => not_not.1 fun h => hc ⟨v, h⟩)
  have hg : ∀ u, g u = (g v / f v) * f u := fun u => by
    have hu : u - (f u / f v) • v ∈ LinearMap.ker g := by
      rw [hk', ← hk, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv,
        sub_self]
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hu
    rw [hu]
    field_simp
  have hgv : g v ≠ 0 := fun h0 => by
    have hvk : v ∈ LinearMap.ker g := h0
    rw [hk', ← hk, LinearMap.mem_ker] at hvk
    exact hv hvk
  obtain ⟨c, hc0, hg⟩ : ∃ c : ℝ, c ≠ 0 ∧ ∀ u, g u = c * f u :=
    ⟨g v / f v, div_ne_zero hgv hv, hg⟩
  rcases hc0.lt_or_gt with hc | hc
  · refine Or.inr (Set.ext fun u => ?_)
    simp only [Set.mem_neg, Set.mem_ofPred_eq, hg, map_neg]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · refine Or.inl (Set.ext fun u => ?_)
    simp only [Set.mem_ofPred_eq, hg]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith

theorem IsHalfSpace.neg_ne {V : Type*} [AddCommGroup V] [Module ℝ V] {W : Submodule ℝ V}
    {H : Set V} (h : IsHalfSpace W H) : -H ≠ H := by
  obtain ⟨f, -, hf, rfl⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hc
    exact hf (LinearMap.ext fun v => not_not.1 fun h => hc ⟨v, h⟩)
  intro he
  rcases hv.lt_or_gt with hlt | hlt
  · have h1 : -v ∈ {u | 0 ≤ f u} := by
      change 0 ≤ f (-v)
      rw [map_neg]
      linarith
    rw [← he, Set.mem_neg, neg_neg] at h1
    exact absurd h1 (not_le.2 hlt)
  · have h1 : v ∈ {u | 0 ≤ f u} := hlt.le
    rw [← he, Set.mem_neg] at h1
    change 0 ≤ f (-v) at h1
    rw [map_neg] at h1
    linarith

variable (W) in
/-- `Dem_{W,V}`: the closed half-spaces of `V` bounded by the hyperplane `W` (p. 49). -/
@[montpellier "68, 49"]
abbrev Dem {V : Type*} [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V) : Type _ :=
  {H : Set V // IsHalfSpace W H}

theorem card_Dem {V : Type*} [AddCommGroup V] [Module ℝ V] {W : Submodule ℝ V} {H₀ : Set V}
    (h₀ : IsHalfSpace W H₀) : Nat.card (Dem W) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨H₀, h₀⟩, ⟨-H₀, h₀.neg⟩, fun h => h₀.neg_ne (congrArg Subtype.val h).symm, ?_⟩
  ext ⟨H, hH⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases h₀.eq_or_neg hH with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Page 49, Axiomes équivalents.** For a hyperplane `W` of `V` and Stokes maps
`St_H : Ω(V) → Ω(W)`, `H ∈ Dem_{W,V}`, between sets of cardinal 2: the axioms 1) `St_H`
bijective and 2) `St_{-H} = a ∘ St_H` hold iff `(H, ω) ↦ St_H ω` factors through a bijection
`Dem_{W,V} ∧ Ω(V) ≃ Ω(W)`. With `card Ω(V) = 2` (`PreTheory.card`), the two sets of axioms
are equivalent. The functoriality in `(V, W)`: `page49_axiomes_equivalents_natural`. -/
@[montpellier "68, 49"]
theorem page49_axiomes_equivalents {V : Type*} [AddCommGroup V] [Module ℝ V]
    {W : Submodule ℝ V} {H₀ : Set V} (h₀ : IsHalfSpace W H₀) {ΩV ΩW : Type*}
    (hV : Nat.card ΩV = 2) (hW : Nat.card ΩW = 2)
    (St : ∀ H : Set V, IsHalfSpace W H → ΩV → ΩW) :
    ((∀ H hH, Function.Bijective (St H hH)) ∧
        ∀ H hH (hH' : IsHalfSpace W (-H)) ω, St (-H) hH' ω ≠ St H hH ω) ↔
      ∃ ψ : Quot (wedgeRel (P := Dem W) (Q := ΩV)) → ΩW, Function.Bijective ψ ∧
        ∀ (H : Dem W) ω, St H H.prop ω = ψ (Quot.mk _ (H, ω)) := by
  have hD := card_Dem h₀
  have key : ∀ H₁ H₂ (h₁ : IsHalfSpace W H₁) (h₂ : IsHalfSpace W H₂), H₁ = H₂ →
      St H₁ h₁ = St H₂ h₂ := by
    rintro _ _ _ _ rfl
    rfl
  let x : Dem W := ⟨H₀, h₀⟩
  have hx : other x = ⟨-H₀, h₀.neg⟩ :=
    (eq_other hD fun h => h₀.neg_ne (congrArg Subtype.val h)).symm
  have hx' : St ((other x : Dem W) : Set V) (other x).prop = St (-H₀) h₀.neg :=
    key _ _ _ _ (by rw [hx])
  have h2 := page49_lemma2 hD hV hW (fun p => St p.1 p.1.prop p.2) x
  have hR : (∃ ψ : Quot (wedgeRel (P := Dem W) (Q := ΩV)) → ΩW, Function.Bijective ψ ∧
        ∀ (H : Dem W) ω, St H H.prop ω = ψ (Quot.mk _ (H, ω))) ↔
      ∃ ψ : Quot (wedgeRel (P := Dem W) (Q := ΩV)) → ΩW, Function.Bijective ψ ∧
        ∀ p : Dem W × ΩV, St p.1 p.1.prop p.2 = ψ (Quot.mk _ p) :=
    exists_congr fun ψ => and_congr_right fun _ =>
      ⟨fun h p => h p.1 p.2, fun h H ω => h (H, ω)⟩
  rw [hR, h2]
  change _ ↔ Function.Bijective (St H₀ h₀) ∧
    ∀ y, St ((other x : Dem W) : Set V) (other x).prop y = other (St H₀ h₀ y)
  rw [hx']
  have hinv : Function.Bijective (other : ΩW → ΩW) :=
    Function.Involutive.bijective (other_other hW)
  constructor
  · rintro ⟨hb, hn⟩
    exact ⟨hb H₀ h₀, fun y => eq_other hW (hn H₀ h₀ h₀.neg y)⟩
  · rintro ⟨hb, he⟩
    have hneg : St (-H₀) h₀.neg = other ∘ St H₀ h₀ := funext he
    refine ⟨fun H hH => ?_, fun H hH hH' ω => ?_⟩
    · rcases h₀.eq_or_neg hH with rfl | rfl
      · exact hb
      · rw [key _ _ hH h₀.neg rfl, hneg]
        exact hinv.comp hb
    · rcases h₀.eq_or_neg hH with rfl | rfl
      · rw [key _ _ hH' h₀.neg rfl, key _ _ hH h₀ rfl, he]
        exact other_ne hW _
      · rw [key _ _ hH' h₀ (neg_neg H₀), key _ _ hH h₀.neg rfl, he]
        exact (other_ne hW _).symm

/-- A *theory of orientation* (page 49): a functor `Ω` from the groupoid of finite-dimensional
real vector spaces (in `Type`) and their linear isomorphisms to two-element sets (a), an
identification `Ω(0) ≃ {±1}` (b), and for every hyperplane `W ⊂ V` and closed half-space `H`
bounded by `W` a Stokes map `St_H : Ω(V) → Ω(W)` (c), natural in `(V, H)`, subject to the two
axioms: `St_H` is bijective, and `St_{-H} = τ ∘ St_H`, which on a two-element set says
`St_{-H} ω ≠ St_H ω`. -/
@[montpellier "68, 49"]
structure Theory where
  /-- The two-element set `Ω(V)`. -/
  Ω : (V : Type) → [AddCommGroup V] → [Module ℝ V] → [FiniteDimensional ℝ V] → Type
  /-- The action of linear isomorphisms. -/
  map : ∀ {V V₂ : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂], (V ≃ₗ[ℝ] V₂) → Ω V → Ω V₂
  map_refl : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (ω : Ω V),
    map (LinearEquiv.refl ℝ V) ω = ω
  map_trans : ∀ {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
    [AddCommGroup V₃] [Module ℝ V₃] [FiniteDimensional ℝ V₃]
    (e₁ : V₁ ≃ₗ[ℝ] V₂) (e₂ : V₂ ≃ₗ[ℝ] V₃) (ω : Ω V₁), map (e₁.trans e₂) ω = map e₂ (map e₁ ω)
  card : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V], Nat.card (Ω V) = 2
  /-- `Ω(0) ≃ {±1}`. -/
  zero : Ω (Fin 0 → ℝ) ≃ ℤˣ
  /-- The Stokes map of a half-space. -/
  St : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (H : Set V), IsHalfSpace W H → Ω V → Ω W
  St_natural : ∀ {V V₂ : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂] (e : V ≃ₗ[ℝ] V₂)
    (W : Submodule ℝ V) (W₂ : Submodule ℝ V₂) (H : Set V) (H₂ : Set V₂)
    (hH : IsHalfSpace W H) (hH₂ : IsHalfSpace W₂ H₂) (hW : W.map (e : V →ₗ[ℝ] V₂) = W₂)
    (_ : e '' H = H₂) (ω : Ω V),
    St W₂ H₂ hH₂ (map e ω) = map (e.ofSubmodules W W₂ hW) (St W H hH ω)
  St_bijective : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (H : Set V) (hH : IsHalfSpace W H), Function.Bijective (St W H hH)
  St_neg : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (H : Set V) (hH : IsHalfSpace W H) (hH' : IsHalfSpace W (-H))
    (ω : Ω V), St W (-H) hH' ω ≠ St W H hH ω

/-- A morphism of theories: a natural transformation compatible with b) and c). -/
@[montpellier "68, 49"]
structure Hom (T T' : Theory) where
  app : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V], T.Ω V → T'.Ω V
  natural : ∀ {V V₂ : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂] (e : V ≃ₗ[ℝ] V₂) (ω : T.Ω V),
    app V₂ (T.map e ω) = T'.map e (app V ω)
  zero : ∀ ω, T'.zero (app _ ω) = T.zero ω
  stokes : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (H : Set V) (hH : IsHalfSpace W H) (ω : T.Ω V),
    T'.St W H hH (app V ω) = app W (T.St W H hH ω)

namespace Theory

variable (T : Theory)
variable {V V₂ V₃ : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
  [AddCommGroup V₃] [Module ℝ V₃] [FiniteDimensional ℝ V₃]

@[simp] theorem map_symm_map (e : V ≃ₗ[ℝ] V₂) (ω : T.Ω V) : T.map e.symm (T.map e ω) = ω := by
  rw [← T.map_trans, LinearEquiv.self_trans_symm, T.map_refl]

@[simp] theorem map_map_symm (e : V ≃ₗ[ℝ] V₂) (ω : T.Ω V₂) : T.map e (T.map e.symm ω) = ω := by
  rw [← T.map_trans, LinearEquiv.symm_trans_self, T.map_refl]

theorem map_injective (e : V ≃ₗ[ℝ] V₂) : Function.Injective (T.map e) := fun a b h => by
  rw [← T.map_symm_map e a, h, T.map_symm_map]

theorem nonempty (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    Nonempty (T.Ω V) :=
  (Nat.card_pos_iff.1 (by simp [T.card V])).1

/-- `e` acts trivially on `Ω(V)`. -/
def Fixes (e : V ≃ₗ[ℝ] V) : Prop := ∀ ω : T.Ω V, T.map e ω = ω

theorem fixes_or (e : V ≃ₗ[ℝ] V) : T.Fixes e ∨ ∀ ω, T.map e ω ≠ ω :=
  fix_all_or_none (T.card V) (T.map_injective e)

theorem not_fixes_iff (e : V ≃ₗ[ℝ] V) : ¬ T.Fixes e ↔ ∀ ω, T.map e ω ≠ ω := by
  refine ⟨fun h => (T.fixes_or e).resolve_left h, fun h hf => ?_⟩
  obtain ⟨ω⟩ := T.nonempty V
  exact h ω (hf ω)

theorem fixes_refl : T.Fixes (LinearEquiv.refl ℝ V) := T.map_refl

theorem fixes_trans_iff (e₁ e₂ : V ≃ₗ[ℝ] V) :
    T.Fixes (e₁.trans e₂) ↔ (T.Fixes e₁ ↔ T.Fixes e₂) := by
  have hc := T.card V
  have nf := fun e => (T.not_fixes_iff (V := V) e).2
  rcases T.fixes_or e₁ with h₁ | h₁ <;> rcases T.fixes_or e₂ with h₂ | h₂
  · exact iff_of_true (fun ω => by rw [T.map_trans, h₁, h₂]) (iff_of_true h₁ h₂)
  · exact iff_of_false (nf _ fun ω => by rw [T.map_trans, h₁]; exact h₂ ω)
      (fun h => nf _ h₂ (h.1 h₁))
  · exact iff_of_false (nf _ fun ω => by rw [T.map_trans, h₂]; exact h₁ ω)
      (fun h => nf _ h₁ (h.2 h₂))
  · refine iff_of_true (fun ω => ?_) (iff_of_false (nf _ h₁) (nf _ h₂))
    rw [T.map_trans]
    exact two_elem hc (h₂ _) (h₁ ω).symm


theorem fixes_sq (e : V ≃ₗ[ℝ] V) : T.Fixes (e.trans e) :=
  (T.fixes_trans_iff e e).2 Iff.rfl

theorem fixes_conj_iff (q : V ≃ₗ[ℝ] V₂) (e : V₂ ≃ₗ[ℝ] V₂) :
    T.Fixes (q.trans (e.trans q.symm)) ↔ T.Fixes e := by
  constructor
  · intro h ω
    have := h (T.map q.symm ω)
    rw [T.map_trans, T.map_trans, T.map_map_symm] at this
    exact T.map_injective q.symm this
  · intro h ω
    rw [T.map_trans, T.map_trans, h, T.map_symm_map]

end Theory

/-! ## The standard half-space of `ℝ^{m+1}` -/

/-- `ℝⁿ`. -/
abbrev E (n : ℕ) := Fin n → ℝ

/-- The last coordinate. -/
def lastForm (m : ℕ) : E (m + 1) →ₗ[ℝ] ℝ := LinearMap.proj (Fin.last m)

/-- The hyperplane `ℝ^m × 0`. -/
def Wstd (m : ℕ) : Submodule ℝ (E (m + 1)) := LinearMap.ker (lastForm m)

/-- The half-space `ℝ^m × ℝ₊` (the margin of page 51). -/
def Hstd (m : ℕ) : Set (E (m + 1)) := {v | 0 ≤ v (Fin.last m)}

theorem lastForm_ne_zero (m : ℕ) : lastForm m ≠ 0 := fun h => by
  have := LinearMap.congr_fun h (Pi.single (Fin.last m) 1)
  simp [lastForm] at this

theorem isHalfSpace_std (m : ℕ) : IsHalfSpace (Wstd m) (Hstd m) :=
  ⟨lastForm m, rfl, lastForm_ne_zero m, rfl⟩

theorem mem_Wstd {m : ℕ} {v : E (m + 1)} : v ∈ Wstd m ↔ v (Fin.last m) = 0 := Iff.rfl

/-- `ℝ^m × 0 ≃ ℝ^m`. -/
def jStd (m : ℕ) : Wstd m ≃ₗ[ℝ] E m where
  toFun w := fun i => (w : E (m + 1)) i.castSucc
  invFun u := ⟨(Fin.snoc u (0 : ℝ) : E (m + 1)), by simp [mem_Wstd]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := by
    refine Subtype.ext (funext fun j => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      exact (mem_Wstd.1 w.property).symm
    · simp
  right_inv u := by
    funext i
    simp

namespace Theory

variable (T : Theory)

/-- The Stokes bijection `s_{m+1} : ω_{m+1} → ω_m` of page 51. -/
noncomputable def sStd (m : ℕ) : T.Ω (E (m + 1)) → T.Ω (E m) :=
  fun ω => T.map (jStd m) (T.St (Wstd m) (Hstd m) (isHalfSpace_std m) ω)

theorem sStd_injective (m : ℕ) : Function.Injective (T.sStd m) :=
  (T.map_injective _).comp (T.St_bijective _ _ _).1

theorem sStd_surjective (m : ℕ) : Function.Surjective (T.sStd m) := fun x => by
  obtain ⟨ω, hω⟩ := (T.St_bijective (Wstd m) (Hstd m) (isHalfSpace_std m)).2
    (T.map (jStd m).symm x)
  exact ⟨ω, by simp [sStd, hω]⟩

/-- The reflection `diag(1, …, 1, −1)` acts nontrivially: this is where the axiom
`St_{-H} = τ ∘ St_H` enters. -/
theorem not_fixes_reflect (m : ℕ) (e : E (m + 1) ≃ₗ[ℝ] E (m + 1))
    (he : ∀ v, e v = Function.update v (Fin.last m) (-(v (Fin.last m)))) : ¬ T.Fixes e := by
  have hee : ∀ v, e (e v) = v := fun v => by
    funext j
    rw [he, he]
    by_cases hj : j = Fin.last m
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have hfix : ∀ w ∈ Wstd m, e w = w := fun w hw => by
    rw [he, mem_Wstd.1 hw, neg_zero, ← mem_Wstd.1 hw, Function.update_eq_self]
  have hW : (Wstd m).map (e : E (m + 1) →ₗ[ℝ] E (m + 1)) = Wstd m := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [LinearEquiv.coe_toLinearMap, hfix w hw]
      exact hw
    · intro hv
      exact ⟨v, hv, hfix v hv⟩
  have hH : e '' Hstd m = -Hstd m := by
    ext v
    simp only [Set.mem_image, Set.mem_neg, Hstd, Set.mem_ofPred_eq, Pi.neg_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [he] using hw
    · intro hv
      exact ⟨e v, by simpa [he] using hv, hee v⟩
  have hrefl : e.ofSubmodules (Wstd m) (Wstd m) hW = LinearEquiv.refl ℝ _ := by
    ext w
    simp [hfix w w.property]
  intro hf
  obtain ⟨ω⟩ := T.nonempty (E (m + 1))
  have h1 := T.St_natural e (Wstd m) (Wstd m) (Hstd m) (-Hstd m) (isHalfSpace_std m)
    (isHalfSpace_std m).neg hW hH ω
  rw [hf ω, hrefl, T.map_refl] at h1
  exact T.St_neg _ _ _ _ ω h1

end Theory


/-! ## The action of `GL(n, ℝ)` is `sg ∘ det` (page 51) -/

theorem exists_equiv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : M.det ≠ 0) :
    ∃ e : E n ≃ₗ[ℝ] E n, (e : E n →ₗ[ℝ] E n) = Matrix.toLin' M :=
  ⟨(Matrix.toLin' M).equivOfDetNeZero (by rwa [Matrix.det_mulVecLin]),
    LinearEquiv.coe_ofIsUnitDet _⟩

theorem iff_mul_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : ((0 < b ↔ 0 < a) ↔ 0 < a * b) := by
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · simp [not_lt.2 ha.le, not_lt.2 hb.le, mul_pos_of_neg_of_neg ha hb]
  · simp [not_lt.2 ha.le, hb, (mul_neg_of_neg_of_pos ha hb).not_gt]
  · simp [not_lt.2 hb.le, ha, (mul_neg_of_pos_of_neg ha hb).not_gt]
  · simp [ha, hb, mul_pos ha hb]

namespace Theory

variable (T : Theory)

/-- Every isomorphism of matrix `M` acts trivially on `Ω(ℝⁿ)` iff `det M > 0`. -/
def Good (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ e : E n ≃ₗ[ℝ] E n, (e : E n →ₗ[ℝ] E n) = Matrix.toLin' M → (T.Fixes e ↔ 0 < M.det)

variable {n : ℕ}

theorem good_mul {A B : Matrix (Fin n) (Fin n) ℝ} (hA0 : A.det ≠ 0) (hB0 : B.det ≠ 0)
    (hA : T.Good n A) (hB : T.Good n B) : T.Good n (A * B) := by
  intro e he
  obtain ⟨eA, heA⟩ := exists_equiv A hA0
  obtain ⟨eB, heB⟩ := exists_equiv B hB0
  have : e = eB.trans eA := LinearEquiv.toLinearMap_injective (by
    rw [he, LinearEquiv.coe_trans, heA, heB, Matrix.mulVecLin_mul])
  rw [this, T.fixes_trans_iff, hA eA heA, hB eB heB, Matrix.det_mul]
  exact iff_mul_pos hA0 hB0

theorem good_sq {A : Matrix (Fin n) (Fin n) ℝ} (hA0 : A.det ≠ 0) : T.Good n (A * A) := by
  intro e he
  obtain ⟨eA, heA⟩ := exists_equiv A hA0
  have : e = eA.trans eA := LinearEquiv.toLinearMap_injective (by
    rw [he, LinearEquiv.coe_trans, heA, Matrix.mulVecLin_mul])
  rw [this, Matrix.det_mul]
  exact iff_of_true (T.fixes_sq eA) (mul_self_pos.2 hA0)

theorem good_one : T.Good n 1 := by
  intro e he
  have : e = LinearEquiv.refl ℝ _ := LinearEquiv.toLinearMap_injective (by
    rw [he, Matrix.mulVecLin_one]; rfl)
  rw [this, Matrix.det_one]
  exact iff_of_true T.fixes_refl one_pos

theorem good_transvection (t : Matrix.TransvectionStruct (Fin n) ℝ) : T.Good n t.toMatrix := by
  have h : t.toMatrix = Matrix.transvection t.i t.j (t.c / 2) *
      Matrix.transvection t.i t.j (t.c / 2) := by
    rw [Matrix.transvection_mul_transvection_same t.i t.j t.hij, add_halves]; rfl
  rw [h]
  exact T.good_sq (by rw [Matrix.det_transvection_of_ne t.i t.j t.hij]; exact one_ne_zero)

theorem det_diag_ne {D : Fin n → ℝ} (h : ∀ i, D i ≠ 0) : (Matrix.diagonal D).det ≠ 0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => h i

theorem update_ne {i : Fin n} {c : ℝ} (hc : c ≠ 0) (j : Fin n) :
    Function.update (1 : Fin n → ℝ) i c j ≠ 0 := by
  by_cases hj : j = i
  · subst hj; simpa using hc
  · simp [Function.update_of_ne hj]

theorem good_reflect (i : Fin n) : T.Good n (Matrix.diagonal (Function.update 1 i (-1))) := by
  intro e he
  have hdet : (Matrix.diagonal (Function.update (1 : Fin n → ℝ) i (-1))).det = -1 := by
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp
  rw [hdet]
  refine iff_of_false ?_ (by norm_num)
  have hev : ∀ w : E n, ∀ j, e w j = Function.update (1 : Fin n → ℝ) i (-1) j * w j := by
    intro w j
    have := LinearMap.congr_fun he w
    simp only [LinearEquiv.coe_toLinearMap] at this
    rw [this, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  let σ := Equiv.swap i (Fin.last m)
  let q := LinearEquiv.funCongrLeft ℝ ℝ σ
  rw [← T.fixes_conj_iff q e]
  apply T.not_fixes_reflect m
  intro v
  funext j
  simp only [LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_symm, q,
    LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, hev, σ, Equiv.symm_swap]
  by_cases hj : j = Fin.last m
  · subst hj
    simp
  · rw [Function.update_of_ne hj, Equiv.swap_apply_self, Function.update_of_ne, Pi.one_apply,
      one_mul]
    intro h
    exact hj ((Equiv.swap_apply_eq_iff).1 h |>.trans (Equiv.swap_apply_left _ _))


theorem good_single (i : Fin n) {c : ℝ} (hc : c ≠ 0) :
    T.Good n (Matrix.diagonal (Function.update 1 i c)) := by
  have hpos : ∀ {d : ℝ}, 0 < d → T.Good n (Matrix.diagonal (Function.update 1 i d)) := by
    intro d hd
    have hsq : Matrix.diagonal (Function.update (1 : Fin n → ℝ) i d) =
        Matrix.diagonal (Function.update 1 i (Real.sqrt d)) *
          Matrix.diagonal (Function.update 1 i (Real.sqrt d)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp [Real.mul_self_sqrt hd.le]
      · simp [Function.update_of_ne hj]
    rw [hsq]
    exact T.good_sq (det_diag_ne (update_ne (Real.sqrt_pos.2 hd).ne'))
  rcases hc.lt_or_gt with hc | hc
  · have h : Matrix.diagonal (Function.update (1 : Fin n → ℝ) i c) =
        Matrix.diagonal (Function.update 1 i (-c)) *
          Matrix.diagonal (Function.update 1 i (-1)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    rw [h]
    exact T.good_mul (det_diag_ne (update_ne (neg_ne_zero.2 hc.ne)))
      (det_diag_ne (update_ne (by norm_num))) (hpos (neg_pos.2 hc)) (T.good_reflect i)
  · exact hpos hc

theorem good_diag {D : Fin n → ℝ} (hD : ∀ i, D i ≠ 0) : T.Good n (Matrix.diagonal D) := by
  classical
  have key : ∀ s : Finset (Fin n),
      T.Good n (Matrix.diagonal fun j => if j ∈ s then D j else 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using T.good_one
    | insert i s hi ih =>
      have h : (Matrix.diagonal fun j => if j ∈ insert i s then D j else 1) =
          (Matrix.diagonal fun j => if j ∈ s then D j else 1) *
            Matrix.diagonal (Function.update 1 i (D i)) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      rw [h]
      have hne : ∀ j, (if j ∈ s then D j else 1) ≠ 0 := fun j => by
        split_ifs <;> simp [hD]
      exact T.good_mul (det_diag_ne hne) (det_diag_ne (update_ne (hD i))) ih
        (T.good_single i (hD i))
  simpa using key Finset.univ

theorem good_of_det_ne {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) : T.Good n M :=
  Matrix.diagonal_transvection_induction_of_det_ne_zero (T.Good n) M hM
    (fun D hD => T.good_diag fun i h => hD (by
      rw [Matrix.det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) h))
    T.good_transvection (fun _ _ hA hB => T.good_mul hA hB)

/-- **Page 51.** `g ∈ GL(n, ℝ)` acts trivially on `Ω(ℝⁿ)` iff `det g > 0`. -/
@[montpellier "68, 51"]
theorem fixes_iff_det_pos (g : E n ≃ₗ[ℝ] E n) :
    T.Fixes g ↔ 0 < LinearMap.det (g : E n →ₗ[ℝ] E n) := by
  have h0 : LinearMap.det (g : E n →ₗ[ℝ] E n) ≠ 0 := g.isUnit_det'.ne_zero
  rw [← LinearMap.det_toMatrix'] at h0 ⊢
  exact T.good_of_det_ne h0 g (LinearMap.mulVecLin_toMatrix' _).symm

/-- **Page 51, the action is `sg ∘ det`**: for every `ω ∈ Ω(ℝⁿ)`, `g ω = ω` if `det g > 0` and
`g ω = τ ω` (that is, `g ω ≠ ω`) if `det g < 0`. -/
@[montpellier "68, 51"]
theorem map_eq_iff_det_pos (g : E n ≃ₗ[ℝ] E n) (ω : T.Ω (E n)) :
    T.map g ω = ω ↔ 0 < LinearMap.det (g : E n →ₗ[ℝ] E n) := by
  rw [← T.fixes_iff_det_pos]
  exact ⟨fun h => (T.fixes_or g).resolve_right fun hf => hf ω h, fun h => h ω⟩

@[montpellier "68, 51"]
theorem map_ne_iff_det_neg (g : E n ≃ₗ[ℝ] E n) (ω : T.Ω (E n)) :
    T.map g ω ≠ ω ↔ LinearMap.det (g : E n →ₗ[ℝ] E n) < 0 := by
  have h0 : LinearMap.det (g : E n →ₗ[ℝ] E n) ≠ 0 := g.isUnit_det'.ne_zero
  rw [Ne, T.map_eq_iff_det_pos, not_lt]
  exact h0.le_iff_lt

/-- The same on any finite-dimensional `V`: an automorphism acts trivially on `Ω(V)` iff its
determinant is positive. -/
@[montpellier "68, 51"]
theorem fixes_iff_det_pos' {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : V ≃ₗ[ℝ] V) : T.Fixes g ↔ 0 < LinearMap.det (g : V →ₗ[ℝ] V) := by
  let c : V ≃ₗ[ℝ] E (finrank ℝ V) := (Module.finBasis ℝ V).equivFun
  rw [← T.fixes_conj_iff c.symm g, T.fixes_iff_det_pos, ← LinearMap.det_conj (g : V →ₗ[ℝ] V) c]
  rfl

/-- The reference elements `r_n ∈ ω_n`: `r_0 = 1` and `s_{n+1}(r_{n+1}) = r_n`. -/
noncomputable def ref : (n : ℕ) → T.Ω (E n)
  | 0 => T.zero.symm 1
  | m + 1 => Function.surjInv (T.sStd_surjective m) (ref m)

theorem ref_zero : T.ref 0 = T.zero.symm 1 := rfl

theorem sStd_ref (m : ℕ) : T.sStd m (T.ref (m + 1)) = T.ref m :=
  Function.surjInv_eq _ _

end Theory

/-! ## Hyperplanes and adapted charts -/

theorem exists_halfSpace (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} (h : finrank ℝ V = m + 1) :
    ∃ (W : Submodule ℝ V) (H : Set V), IsHalfSpace W H ∧ finrank ℝ W = m := by
  let c : V ≃ₗ[ℝ] E (m + 1) := LinearEquiv.ofFinrankEq V (E (m + 1)) (by simp [h])
  let f : V →ₗ[ℝ] ℝ := lastForm m ∘ₗ (c : V →ₗ[ℝ] E (m + 1))
  have hf : f ≠ 0 := fun hf => lastForm_ne_zero m (LinearMap.ext fun v => by
    have := LinearMap.congr_fun hf (c.symm v)
    simpa [f] using this)
  refine ⟨LinearMap.ker f, {v | 0 ≤ f v}, ⟨f, rfl, hf, rfl⟩, ?_⟩
  have := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  omega

/-- Every half-space is carried to the standard one `ℝ^m × ℝ₊` by some isomorphism. -/
theorem exists_adapted {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {W : Submodule ℝ V} {H : Set V} (hH : IsHalfSpace W H) :
    ∃ m, ∃ c : V ≃ₗ[ℝ] E (m + 1),
      W.map (c : V →ₗ[ℝ] E (m + 1)) = Wstd m ∧ c '' H = Hstd m := by
  obtain ⟨f, rfl, hf, rfl⟩ := hH
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  set m := finrank ℝ (LinearMap.ker f)
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := DFunLike.ne_iff.1 hf
  set v₀ := (f v)⁻¹ • v
  have hv₀ : f v₀ = 1 := by simp [v₀, hv]
  let jW : LinearMap.ker f ≃ₗ[ℝ] E m := LinearEquiv.ofFinrankEq _ _ (by simp [m])
  let init : E (m + 1) →ₗ[ℝ] E m := LinearMap.pi fun i => LinearMap.proj i.castSucc
  let d : E (m + 1) →ₗ[ℝ] V := (LinearMap.ker f).subtype ∘ₗ (jW.symm : E m →ₗ[ℝ] _) ∘ₗ init +
    LinearMap.toSpanSingleton ℝ V v₀ ∘ₗ lastForm m
  have hfd : ∀ u, f (d u) = u (Fin.last m) := fun u => by
    have h1 : f ((jW.symm (init u) : LinearMap.ker f) : V) = 0 := (jW.symm (init u)).property
    simp [d, lastForm, h1, hv₀]
  have hinj : Function.Injective d := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hl : u (Fin.last m) = 0 := by rw [← hfd u, hu, map_zero]
    have h2 : init u = 0 := by
      have : ((jW.symm (init u) : LinearMap.ker f) : V) = 0 := by
        simpa [d, lastForm, hl] using hu
      have : jW.symm (init u) = 0 := Subtype.ext this
      simpa using congrArg jW this
    exact funext fun j => Fin.lastCases hl (fun i => congrFun h2 i) j
  have hbij : Function.Bijective d :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [← hdim])).1 hinj⟩
  let c : V ≃ₗ[ℝ] E (m + 1) := (LinearEquiv.ofBijective d hbij).symm
  have hdc : ∀ x, d (c x) = x := fun x => (LinearEquiv.ofBijective d hbij).apply_symm_apply x
  have key : ∀ x, c x (Fin.last m) = f x := fun x => by rw [← hfd (c x), hdc]
  refine ⟨m, c, ?_, ?_⟩
  · ext u
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearMap.mem_ker, mem_Wstd]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [key, hx]
    · intro hu
      exact ⟨c.symm u, by rw [← key, c.apply_symm_apply, hu], c.apply_symm_apply u⟩
  · ext u
    simp only [Set.mem_image, Hstd, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [key]; exact hx
    · intro hu
      exact ⟨c.symm u, by show 0 ≤ f _; rw [← key, c.apply_symm_apply]; exact hu,
        c.apply_symm_apply u⟩

/-! ## Theorem of page 49, a) and uniqueness in b) -/

namespace Hom

variable {T T' : Theory}

/-- Theorem a), first half: the components of a morphism are injective (induction on the
dimension through the Stokes maps). -/
theorem injective (φ : Hom T T') : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V], finrank ℝ V = n → Function.Injective (φ.app V) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ h a b hab
    let c : V ≃ₗ[ℝ] E 0 := LinearEquiv.ofFinrankEq V (E 0) (by simp [h])
    have := congrArg (fun x => T'.zero (T'.map c x)) hab
    simp only [← φ.natural, φ.zero] at this
    exact T.map_injective c (T.zero.injective this)
  | succ m ih =>
    intro V _ _ _ h a b hab
    obtain ⟨W, H, hH, hW⟩ := exists_halfSpace V h
    have := congrArg (T'.St W H hH) hab
    rw [φ.stokes, φ.stokes] at this
    exact (T.St_bijective W H hH).1 (ih W hW this)

/-- **Theorem a)** (page 49): every component of a morphism of theories is bijective. -/
@[montpellier "68, 49"]
theorem bijective (φ : Hom T T') (V : Type) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] : Function.Bijective (φ.app V) := by
  have : Finite (T'.Ω V) := Nat.finite_of_card_ne_zero (by rw [T'.card]; norm_num)
  exact (φ.injective _ V rfl).bijective_of_nat_card_le (by rw [T.card, T'.card])

/-- **Uniqueness in b)** (page 49): two morphisms of theories are equal. -/
@[montpellier "68, 49"]
theorem ext_app (φ ψ : Hom T T') : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V], finrank ℝ V = n → φ.app V = ψ.app V := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ h
    funext a
    let c : V ≃ₗ[ℝ] E 0 := LinearEquiv.ofFinrankEq V (E 0) (by simp [h])
    apply T'.map_injective c
    apply T'.zero.injective
    rw [← φ.natural, ← ψ.natural, φ.zero, ψ.zero]
  | succ m ih =>
    intro V _ _ _ h
    funext a
    obtain ⟨W, H, hH, hW⟩ := exists_halfSpace V h
    apply (T'.St_bijective W H hH).1
    rw [φ.stokes, ψ.stokes, ih W hW]

/-- The identity morphism. -/
def id (T : Theory) : Hom T T where
  app _ _ _ _ ω := ω
  natural _ _ := rfl
  zero _ := rfl
  stokes _ _ _ _ := rfl

/-- Composition of morphisms. -/
def comp {T'' : Theory} (ψ : Hom T' T'') (φ : Hom T T') : Hom T T'' where
  app V _ _ _ ω := ψ.app V (φ.app V ω)
  natural e ω := by rw [φ.natural, ψ.natural]
  zero ω := by rw [ψ.zero, φ.zero]
  stokes W H hH ω := by rw [ψ.stokes, φ.stokes]

end Hom

/-! ## Existence in b): the comparison of two theories -/

section Construction

variable (T T' : Theory)

open scoped Classical in
/-- `ψ_n : ω_n → ω'_n`, the bijection with `r_n ↦ r'_n`. -/
noncomputable def psi (n : ℕ) (ω : T.Ω (E n)) : T'.Ω (E n) :=
  if ω = T.ref n then T'.ref n else other (T'.ref n)

variable {T T'}

theorem psi_ref (n : ℕ) : psi T T' n (T.ref n) = T'.ref n := by simp [psi]

theorem psi_injective (n : ℕ) : Function.Injective (psi T T' n) := by
  intro a b h
  by_contra hab
  by_cases ha : a = T.ref n
  · have hb : b ≠ T.ref n := fun hb => hab (ha.trans hb.symm)
    simp only [psi, ha, hb, ite_true, ite_false] at h
    exact other_ne (T'.card _) _ h.symm
  · by_cases hb : b = T.ref n
    · simp only [psi, ha, hb, ite_true, ite_false] at h
      exact other_ne (T'.card _) _ h
    · exact hab (two_elem (T.card _) ha hb)

theorem psi_map {n : ℕ} (g : E n ≃ₗ[ℝ] E n) (ω : T.Ω (E n)) :
    psi T T' n (T.map g ω) = T'.map g (psi T T' n ω) := by
  rcases T.fixes_or g with h | h
  · have h' : T'.Fixes g := (T'.fixes_iff_det_pos g).2 ((T.fixes_iff_det_pos g).1 h)
    rw [h, h']
  · have h' : ∀ x, T'.map g x ≠ x := (T'.not_fixes_iff g).1 fun hf =>
      (T.not_fixes_iff g).2 h ((T.fixes_iff_det_pos g).2 ((T'.fixes_iff_det_pos g).1 hf))
    exact two_elem (T'.card _) (fun e => h ω (psi_injective n e)) (h' _)

theorem psi_stokes (m : ℕ) (ω : T.Ω (E (m + 1))) :
    T'.sStd m (psi T T' (m + 1) ω) = psi T T' m (T.sStd m ω) :=
  congrFun (eq_of_inj_of_eq (T'.card _) ((T'.sStd_injective m).comp (psi_injective _))
    ((psi_injective _).comp (T.sStd_injective m)) (x₀ := T.ref (m + 1))
    (by simp only [Function.comp, psi_ref, Theory.sStd_ref])) ω

theorem psi_zero (ω : T.Ω (E 0)) : T'.zero (psi T T' 0 ω) = T.zero ω :=
  congrFun (eq_of_inj_of_eq (Q := ℤˣ) (by rw [Nat.card_eq_fintype_card]; rfl)
    (T'.zero.injective.comp (psi_injective _)) T.zero.injective (x₀ := T.ref 0)
    (by
      change T'.zero (psi T T' 0 (T.ref 0)) = T.zero (T.ref 0)
      rw [psi_ref, Theory.ref_zero, Theory.ref_zero]
      simp)) ω

variable (T T')

/-- A chosen chart `V ≃ ℝ^{dim V}`. -/
noncomputable def chart (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    V ≃ₗ[ℝ] E (finrank ℝ V) :=
  (Module.finBasis ℝ V).equivFun

/-- The component on `V` of the comparison morphism. -/
noncomputable def phi (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : T.Ω V) : T'.Ω V :=
  T'.map (chart V).symm (psi T T' _ (T.map (chart V) ω))

variable {T T'}

/-- `phi` does not depend on the chart, because `ψ_n` commutes with `GL(n, ℝ)`. -/
theorem phi_eq {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
    (c : V ≃ₗ[ℝ] E n) (ω : T.Ω V) : phi T T' V ω = T'.map c.symm (psi T T' n (T.map c ω)) := by
  have h : finrank ℝ V = n := by simpa using c.finrank_eq
  subst h
  set g := c.symm.trans (chart V)
  have hb : chart V = c.trans g := by ext x; simp [g]
  rw [phi, hb, T.map_trans, psi_map, ← T'.map_trans]
  congr 1
  ext x
  simp [g]

variable (T T')

/-- **Existence in b)**: the comparison morphism. -/
@[montpellier "68, 49"]
noncomputable def canonical : Hom T T' where
  app V _ _ _ := phi T T' V
  natural {V V₂} _ _ _ _ _ _ e ω := by
    have h1 : e.trans (e.symm.trans (chart V)) = chart V := by ext; simp
    have h2 : (e.symm.trans (chart V)).symm = (chart V).symm.trans e := by ext; simp
    rw [phi_eq (e.symm.trans (chart V)), ← T.map_trans, h1, h2, T'.map_trans, phi]
  zero ω := by
    rw [phi_eq (LinearEquiv.refl ℝ (E 0)), T.map_refl, LinearEquiv.refl_symm, T'.map_refl,
      psi_zero]
  stokes {V} _ _ _ W H hH ω := by
    obtain ⟨m, c, hWc, hHc⟩ := exists_adapted hH
    have hWc' : (Wstd m).map (c.symm : E (m + 1) →ₗ[ℝ] V) = W := by
      rw [← hWc, ← Submodule.map_comp]
      ext x
      simp
    have hHc' : c.symm '' Hstd m = H := by
      rw [← hHc, ← Set.image_comp]
      simp
    let cW := c.ofSubmodules W (Wstd m) hWc
    rw [phi_eq c, T'.St_natural c.symm (Wstd m) W (Hstd m) H (isHalfSpace_std m) hH hWc' hHc',
      phi_eq (cW.trans (jStd m))]
    have h1 : ∀ y, T'.St (Wstd m) (Hstd m) (isHalfSpace_std m) y =
        T'.map (jStd m).symm (T'.sStd m y) := fun y => by simp [Theory.sStd]
    have h2 : T.sStd m (T.map c ω) = T.map (cW.trans (jStd m)) (T.St W H hH ω) := by
      rw [Theory.sStd, T.St_natural c W (Wstd m) H (Hstd m) hH (isHalfSpace_std m) hWc hHc,
        T.map_trans]
    have h3 : (jStd m).symm.trans (c.symm.ofSubmodules (Wstd m) W hWc') =
        (cW.trans (jStd m)).symm := by
      ext w
      rfl
    rw [h1, psi_stokes, h2, ← T'.map_trans, h3]

end Construction

/-! ## The theorem of page 49 -/

/-- **Theorem b)** (page 49): between two theories of orientation there is exactly one
morphism, and its components are bijective. -/
@[montpellier "68, 49"]
theorem exists_unique_hom (T T' : Theory) :
    ∃ φ : Hom T T', (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Function.Bijective (φ.app V)) ∧
      ∀ ψ : Hom T T', ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
        ψ.app V = φ.app V :=
  ⟨canonical T T', fun V _ _ _ => (canonical T T').bijective V,
    fun ψ V _ _ _ => ψ.ext_app _ _ V rfl⟩

/-- **Theorem a)** (page 49), categorically: every morphism of theories is an isomorphism; its
inverse is a morphism of theories. -/
@[montpellier "68, 49"]
theorem Hom.isIso {T T' : Theory} (φ : Hom T T') :
    ∃ ψ : Hom T' T, (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (ω : T.Ω V), ψ.app V (φ.app V ω) = ω) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (ω : T'.Ω V),
        φ.app V (ψ.app V ω) = ω :=
  ⟨canonical T' T,
    fun V _ _ _ ω => congrFun (((canonical T' T).comp φ).ext_app (Hom.id T) _ V rfl) ω,
    fun V _ _ _ ω => congrFun ((φ.comp (canonical T' T)).ext_app (Hom.id T') _ V rfl) ω⟩

/-! ## The « Cor. » of page 49: `card Ω(V) = 2` from the other axioms -/

/-- The data a)–c) and the axioms 1), 2) of page 49 as first written: `Theory` without its
field `card`, which the « Cor. » of axiom 1) derives (`PreTheory.card`). -/
@[montpellier "68, 49"]
structure PreTheory where
  /-- The set `Ω(V)`. -/
  Ω : (V : Type) → [AddCommGroup V] → [Module ℝ V] → [FiniteDimensional ℝ V] → Type
  /-- The action of linear isomorphisms. -/
  map : ∀ {V V₂ : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂], (V ≃ₗ[ℝ] V₂) → Ω V → Ω V₂
  map_refl : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (ω : Ω V),
    map (LinearEquiv.refl ℝ V) ω = ω
  map_trans : ∀ {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
    [AddCommGroup V₃] [Module ℝ V₃] [FiniteDimensional ℝ V₃]
    (e₁ : V₁ ≃ₗ[ℝ] V₂) (e₂ : V₂ ≃ₗ[ℝ] V₃) (ω : Ω V₁), map (e₁.trans e₂) ω = map e₂ (map e₁ ω)
  /-- `Ω(0) ≃ {±1}`. -/
  zero : Ω (Fin 0 → ℝ) ≃ ℤˣ
  /-- The Stokes map of a half-space. -/
  St : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (H : Set V), IsHalfSpace W H → Ω V → Ω W
  St_natural : ∀ {V V₂ : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂] (e : V ≃ₗ[ℝ] V₂)
    (W : Submodule ℝ V) (W₂ : Submodule ℝ V₂) (H : Set V) (H₂ : Set V₂)
    (hH : IsHalfSpace W H) (hH₂ : IsHalfSpace W₂ H₂) (hW : W.map (e : V →ₗ[ℝ] V₂) = W₂)
    (_ : e '' H = H₂) (ω : Ω V),
    St W₂ H₂ hH₂ (map e ω) = map (e.ofSubmodules W W₂ hW) (St W H hH ω)
  St_bijective : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (H : Set V) (hH : IsHalfSpace W H), Function.Bijective (St W H hH)
  St_neg : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (H : Set V) (hH : IsHalfSpace W H) (hH' : IsHalfSpace W (-H))
    (ω : Ω V), St W (-H) hH' ω ≠ St W H hH ω

namespace PreTheory

variable (T : PreTheory)

theorem map_bijective {V V₂ : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂] (e : V ≃ₗ[ℝ] V₂) :
    Function.Bijective (T.map e) :=
  Function.bijective_iff_has_inverse.2 ⟨T.map e.symm,
    fun ω => by rw [← T.map_trans, LinearEquiv.self_trans_symm, T.map_refl],
    fun ω => by rw [← T.map_trans, LinearEquiv.symm_trans_self, T.map_refl]⟩

theorem card_of_finrank (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V], finrank ℝ V = n → Nat.card (T.Ω V) = 2 := by
  induction n with
  | zero =>
    intro V _ _ _ hV
    have e : V ≃ₗ[ℝ] (Fin 0 → ℝ) := LinearEquiv.ofFinrankEq V (Fin 0 → ℝ) (by
      rw [hV, Module.finrank_fin_fun])
    rw [Nat.card_congr (Equiv.ofBijective _ (T.map_bijective e)), Nat.card_congr T.zero,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  | succ n ih =>
    intro V _ _ _ hV
    let b := Module.finBasisOfFinrankEq ℝ V hV
    let f : V →ₗ[ℝ] ℝ := b.coord 0
    have hf1 : ∀ r : ℝ, f (r • b 0) = r := fun r => by
      simp only [f, map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    have hf : f ≠ 0 := fun h => one_ne_zero ((hf1 1).symm.trans (by rw [h, LinearMap.zero_apply]))
    have hH : IsHalfSpace (LinearMap.ker f) {v | 0 ≤ f v} := ⟨f, rfl, hf, rfl⟩
    have hW : finrank ℝ (LinearMap.ker f) = n := by
      have hr : LinearMap.range f = ⊤ :=
        LinearMap.range_eq_top.2 fun r => ⟨r • b 0, hf1 r⟩
      have := LinearMap.finrank_range_add_finrank_ker f
      rw [hr, finrank_top, Module.finrank_self, hV] at this
      omega
    rw [Nat.card_congr (Equiv.ofBijective _ (T.St_bijective _ _ hH))]
    exact ih _ hW

/-- **Page 49, « Cor. »** of axiom 1): `card Ω(V) = 2` for every `V`, from `Ω(0) ≃ {±1}` and
the bijectivity of the Stokes maps, by induction on the dimension. -/
@[montpellier "68, 49"]
theorem card (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    Nat.card (T.Ω V) = 2 :=
  T.card_of_finrank _ V rfl

/-- A `PreTheory` is a `Theory`: the axioms of page 49 and the « Axiomes équivalents », whose
1) is `card Ω(V) = 2`, give the same notion. -/
def toTheory : Theory where
  Ω := T.Ω
  map := T.map
  map_refl := T.map_refl
  map_trans := T.map_trans
  card := T.card
  zero := T.zero
  St := T.St
  St_natural := T.St_natural
  St_bijective := T.St_bijective
  St_neg := T.St_neg

end PreTheory

/-! ## A model: the usual orientations (page 49, Th. c)) -/

namespace Model

variable {V V₂ : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]

/-- `Ω(V)`: the usual orientations of `V`, rays of nonzero alternating forms of top degree. -/
abbrev Om (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] : Type :=
  Orientation ℝ V (Fin (finrank ℝ V))

/-- The action of a linear isomorphism on orientations. -/
noncomputable def mapO (e : V ≃ₗ[ℝ] V₂) (ω : Om V) : Om V₂ :=
  Orientation.reindex ℝ V₂ (finCongr e.finrank_eq) (Orientation.map _ e ω)

theorem mapO_orientation (e : V ≃ₗ[ℝ] V₂) (b : Basis (Fin (finrank ℝ V)) ℝ V) :
    mapO e b.orientation = ((b.map e).reindex (finCongr e.finrank_eq)).orientation := by
  rw [mapO, Basis.orientation_reindex, Basis.orientation_map]

theorem mapO_neg (e : V ≃ₗ[ℝ] V₂) (ω : Om V) : mapO e (-ω) = -mapO e ω := by
  rw [mapO, mapO, Orientation.map_neg, Orientation.reindex_neg]

theorem eq_or_neg (ω : Om V) :
    ω = (Module.finBasis ℝ V).orientation ∨ ω = -(Module.finBasis ℝ V).orientation :=
  (Module.finBasis ℝ V).orientation_eq_or_eq_neg ω

/-- A property of orientations stable under `-` holds if it holds for one basis. -/
theorem induction {P : Om V → Prop} (b : Basis (Fin (finrank ℝ V)) ℝ V)
    (h₁ : P b.orientation) (h₂ : ∀ ω, P ω → P (-ω)) (ω : Om V) : P ω := by
  rcases b.orientation_eq_or_eq_neg ω with rfl | rfl
  · exact h₁
  · exact h₂ _ h₁

theorem mapO_refl (ω : Om V) : mapO (LinearEquiv.refl ℝ V) ω = ω := by
  refine induction (P := fun ω => mapO (LinearEquiv.refl ℝ V) ω = ω) (Module.finBasis ℝ V) ?_
    (fun ω h => by rw [mapO_neg, h]) ω
  rw [mapO_orientation]
  congr 1
  exact Basis.eq_of_apply_eq fun i => by simp [Basis.map_apply]

theorem mapO_trans {V₃ : Type} [AddCommGroup V₃] [Module ℝ V₃] [FiniteDimensional ℝ V₃]
    (e₁ : V ≃ₗ[ℝ] V₂) (e₂ : V₂ ≃ₗ[ℝ] V₃) (ω : Om V) :
    mapO (e₁.trans e₂) ω = mapO e₂ (mapO e₁ ω) := by
  refine induction (P := fun ω => mapO (e₁.trans e₂) ω = mapO e₂ (mapO e₁ ω))
    (Module.finBasis ℝ V) ?_ (fun ω h => by rw [mapO_neg, mapO_neg, mapO_neg, h]) ω
  rw [mapO_orientation, mapO_orientation, mapO_orientation]
  congr 1
  exact Basis.eq_of_apply_eq fun i => by simp [Basis.reindex_apply, Basis.map_apply]

theorem card_Om (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    Nat.card (Om V) = 2 :=
  Nat.card_eq_two_iff.2 ⟨_, _, Module.Ray.ne_neg_self (Module.finBasis ℝ V).orientation,
    Set.eq_univ_of_forall fun ω => (eq_or_neg ω).elim (fun h => Or.inl h) fun h => Or.inr h⟩

open scoped Classical in
/-- `Ω(0) ≃ {±1}`. -/
noncomputable def zeroO : Om (Fin 0 → ℝ) ≃ ℤˣ where
  toFun ω := if ω = (Module.finBasis ℝ (Fin 0 → ℝ)).orientation then 1 else -1
  invFun u := if u = 1 then (Module.finBasis ℝ (Fin 0 → ℝ)).orientation
    else -(Module.finBasis ℝ (Fin 0 → ℝ)).orientation
  left_inv ω := by
    have hne := Module.Ray.ne_neg_self (Module.finBasis ℝ (Fin 0 → ℝ)).orientation
    rcases eq_or_neg ω with h | h <;> dsimp only <;> split_ifs <;> simp_all
  right_inv u := by
    have hne := Module.Ray.ne_neg_self (Module.finBasis ℝ (Fin 0 → ℝ)).orientation
    have h1 : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or u with h | h <;> dsimp only <;> split_ifs <;> simp_all

/-! ### Stokes maps: the outward vector first -/

omit [FiniteDimensional ℝ V] in
theorem cons_hli {W : Submodule ℝ V} {f : V →ₗ[ℝ] ℝ} (hk : LinearMap.ker f = W) {v : V}
    (hv : f v ≠ 0) : ∀ c : ℝ, ∀ x ∈ W, c • v + x = 0 → c = 0 := fun c x hx h => by
  rw [← hk, LinearMap.mem_ker] at hx
  have := congrArg f h
  rw [map_add, map_smul, hx, map_zero, add_zero, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_right hv

omit [FiniteDimensional ℝ V] in
theorem cons_hsp {W : Submodule ℝ V} {f : V →ₗ[ℝ] ℝ} (hk : LinearMap.ker f = W) {v : V}
    (hv : f v ≠ 0) : ∀ z : V, ∃ c : ℝ, z + c • v ∈ W := fun z =>
  ⟨-(f z / f v), by
    rw [← hk, LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hv,
      add_neg_cancel]⟩

/-- The basis `(v, b)` of `V`, for `b` a basis of the hyperplane `W = ker f` and `f v ≠ 0`. -/
noncomputable def cons {W : Submodule ℝ V} {f : V →ₗ[ℝ] ℝ} (hk : LinearMap.ker f = W) {v : V}
    (hv : f v ≠ 0) {k : ℕ} (b : Basis (Fin k) ℝ W) : Basis (Fin (k + 1)) ℝ V :=
  Basis.mkFinCons v b (cons_hli hk hv) (cons_hsp hk hv)

omit [FiniteDimensional ℝ V] in
theorem coe_cons {W : Submodule ℝ V} {f : V →ₗ[ℝ] ℝ} (hk : LinearMap.ker f = W) {v : V}
    (hv : f v ≠ 0) {k : ℕ} (b : Basis (Fin k) ℝ W) :
    (cons hk hv b : Fin (k + 1) → V) = Fin.cons v ((↑) ∘ b) :=
  Basis.coe_mkFinCons _ _ _ _

omit [FiniteDimensional ℝ V] in
theorem cons_congr {W : Submodule ℝ V} {f f' : V →ₗ[ℝ] ℝ} (hk : LinearMap.ker f = W)
    (hk' : LinearMap.ker f' = W) {v : V} (hv : f v ≠ 0) (hv' : f' v ≠ 0) {k : ℕ}
    (b : Basis (Fin k) ℝ W) : cons hk hv b = cons hk' hv' b :=
  Basis.eq_of_apply_eq fun i => by rw [coe_cons, coe_cons]

theorem finrank_eq {W : Submodule ℝ V} {f : V →ₗ[ℝ] ℝ} (hk : LinearMap.ker f = W) {v : V}
    (hv : f v ≠ 0) : finrank ℝ W + 1 = finrank ℝ V :=
  ((finrank_eq_card_basis (cons hk hv (Module.finBasis ℝ W))).trans (Fintype.card_fin _)).symm

/-- `det_{(v, b)} (v', b') = (f v' / f v) det_b b'`. -/
theorem det_cons {W : Submodule ℝ V} {f : V →ₗ[ℝ] ℝ} (hk : LinearMap.ker f = W) {v v' : V}
    (hv : f v ≠ 0) (hv' : f v' ≠ 0) {k : ℕ} (b b' : Basis (Fin k) ℝ W) :
    (cons hk hv b).det (cons hk hv' b') = f v' / f v * b.det b' := by
  have hw : v' - (f v' / f v) • v ∈ W := by
    rw [← hk, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
  have hv'eq : v' = (f v' / f v) • v + (v' - (f v' / f v) • v) := by abel
  have hk' : finrank ℝ W = k := (finrank_eq_card_basis b).trans (Fintype.card_fin k)
  set Q := cons hk hv b
  rw [coe_cons]
  change Q.det.curryLeft v' ((↑) ∘ b') = _
  have hc : Q.det.curryLeft v' = Q.det.curryLeft ((f v' / f v) • v + (v' - (f v' / f v) • v)) :=
    congrArg _ hv'eq
  rw [hc, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  have h0 : Q.det.curryLeft (v' - (f v' / f v) • v) ((↑) ∘ b') = 0 := by
    change Q.det (Matrix.vecCons (v' - (f v' / f v) • v) ((↑) ∘ b')) = 0
    refine AlternatingMap.map_linearDependent _ _ fun hli => ?_
    have e : (Matrix.vecCons (v' - (f v' / f v) • v) ((↑) ∘ b') : Fin (k + 1) → V) =
        W.subtype ∘ Fin.cons ⟨_, hw⟩ b' := funext fun i => by
      refine Fin.cases rfl (fun j => rfl) i
    rw [e] at hli
    have := (hli.of_comp W.subtype).fintype_card_le_finrank
    rw [Fintype.card_fin, hk'] at this
    omega
  have h1 : Q.det.curryLeft v ((↑) ∘ b') = b.det b' := by
    have hφ := (Q.det.curryLeft v).compLinearMap W.subtype |>.eq_smul_basis_det b
    have hb : ((Q.det.curryLeft v).compLinearMap W.subtype) b = 1 := by
      rw [AlternatingMap.compLinearMap_apply]
      change Q.det (Fin.cons v ((↑) ∘ b)) = 1
      rw [← coe_cons hk hv b]
      exact Q.det_self
    have := congrArg (fun φ : W [⋀^Fin k]→ₗ[ℝ] ℝ => φ b') hφ
    simp only [hb, one_smul] at this
    exact this
  rw [h0, h1, add_zero]

variable {W : Submodule ℝ V} {H : Set V}

/-- The form chosen for a half-space. -/
noncomputable def form (hH : IsHalfSpace W H) : V →ₗ[ℝ] ℝ := hH.choose

omit [FiniteDimensional ℝ V] in
theorem form_ker (hH : IsHalfSpace W H) : LinearMap.ker (form hH) = W := hH.choose_spec.1

omit [FiniteDimensional ℝ V] in
theorem mem_iff (hH : IsHalfSpace W H) (v : V) : v ∈ H ↔ 0 ≤ form hH v :=
  Set.ext_iff.1 hH.choose_spec.2.2 v

omit [FiniteDimensional ℝ V] in
theorem form_ne (hH : IsHalfSpace W H) {v : V} (hv : v ∉ H) : form hH v ≠ 0 :=
  (not_le.1 fun h => hv ((mem_iff hH v).2 h)).ne

omit [FiniteDimensional ℝ V] in
theorem exists_out (hH : IsHalfSpace W H) : ∃ v, v ∉ H := by
  obtain ⟨x, hx⟩ : ∃ x, form hH x ≠ 0 := by
    by_contra h
    exact hH.choose_spec.2.1 (LinearMap.ext fun x => not_not.1 fun hx => h ⟨x, hx⟩)
  rcases hx.lt_or_gt with h | h
  · exact ⟨x, fun hm => not_le.2 h ((mem_iff hH x).1 hm)⟩
  · refine ⟨-x, fun hm => ?_⟩
    rw [mem_iff hH, map_neg, neg_nonneg] at hm
    exact not_le.2 h hm

/-- The outward vector chosen for a half-space. -/
noncomputable def out (hH : IsHalfSpace W H) : V := (exists_out hH).choose

omit [FiniteDimensional ℝ V] in
theorem out_notMem (hH : IsHalfSpace W H) : out hH ∉ H := (exists_out hH).choose_spec

/-- The reference basis `(n, b_W)` of `V`, `n` the outward vector. -/
noncomputable def refBasis (hH : IsHalfSpace W H) : Basis (Fin (finrank ℝ V)) ℝ V :=
  (cons (form_ker hH) (form_ne hH (out_notMem hH)) (Module.finBasis ℝ W)).reindex
    (finCongr (finrank_eq (form_ker hH) (form_ne hH (out_notMem hH))))

open scoped Classical in
/-- The Stokes map, « outward normal first »: `St_H [n, b] = [b]` for `n` pointing out of `H`
and `b` a basis of `W`. -/
noncomputable def St (hH : IsHalfSpace W H) (ω : Om V) : Om W :=
  if ω = (refBasis hH).orientation then (Module.finBasis ℝ W).orientation
  else -(Module.finBasis ℝ W).orientation

theorem St_neg_arg (hH : IsHalfSpace W H) (ω : Om V) : St hH (-ω) = -St hH ω := by
  have hne := Module.Ray.ne_neg_self (refBasis hH).orientation
  rcases (refBasis hH).orientation_eq_or_eq_neg ω with rfl | rfl
  · simp only [St]
    split_ifs <;> simp_all
  · simp only [St, neg_neg]
    split_ifs <;> simp_all

/-- `St_H [v', b'] = [b']` for every outward `v'` and every basis `b'` of `W`. -/
theorem St_cons (hH : IsHalfSpace W H) {v' : V} (hv' : v' ∉ H) {k : ℕ} (b' : Basis (Fin k) ℝ W)
    (hk : k = finrank ℝ W) (h : k + 1 = finrank ℝ V) :
    St hH ((cons (form_ker hH) (form_ne hH hv') b').reindex (finCongr h)).orientation =
      (b'.reindex (finCongr hk)).orientation := by
  subst hk
  have hr : b'.reindex (finCongr rfl) = b' :=
    Basis.eq_of_apply_eq fun i => by simp
  rw [hr]
  have hv := form_ne hH (out_notMem hH)
  have key : ((cons (form_ker hH) (form_ne hH hv') b').reindex (finCongr h)).orientation =
      (refBasis hH).orientation ↔ b'.orientation = (Module.finBasis ℝ W).orientation := by
    rw [refBasis, Basis.orientation_reindex, Basis.orientation_reindex,
      (Orientation.reindex ℝ V _).injective.eq_iff, Basis.orientation_eq_iff_det_pos,
      Basis.orientation_eq_iff_det_pos, det_cons]
    have hpos : 0 < form hH (out hH) / form hH v' :=
      div_pos_of_neg_of_neg (not_le.1 fun h => out_notMem hH ((mem_iff hH _).2 h))
        (not_le.1 fun h => hv' ((mem_iff hH _).2 h))
    exact mul_pos_iff_of_pos_left hpos
  rw [St]
  split_ifs with hc
  · exact (key.1 hc).symm
  · exact ((Module.finBasis ℝ W).orientation_ne_iff_eq_neg _).1 (mt key.2 hc) |>.symm

theorem St_ref (hH : IsHalfSpace W H) :
    St hH (refBasis hH).orientation = (Module.finBasis ℝ W).orientation := by
  simp [St]

theorem St_bijective (hH : IsHalfSpace W H) : Function.Bijective (St hH) := by
  have hne := Module.Ray.ne_neg_self (Module.finBasis ℝ W).orientation
  have hm : St hH (-(refBasis hH).orientation) = -(Module.finBasis ℝ W).orientation := by
    rw [St_neg_arg, St_ref]
  refine ⟨fun ω₁ ω₂ h => ?_, fun x => ?_⟩
  · rcases (refBasis hH).orientation_eq_or_eq_neg ω₁ with rfl | rfl <;>
      rcases (refBasis hH).orientation_eq_or_eq_neg ω₂ with rfl | rfl
    · rfl
    · rw [St_ref, hm] at h
      exact absurd h hne
    · rw [St_ref, hm] at h
      exact absurd h.symm hne
    · rfl
  · rcases eq_or_neg x with rfl | rfl
    · exact ⟨_, St_ref hH⟩
    · exact ⟨_, hm⟩

theorem St_neg (hH : IsHalfSpace W H) (hH' : IsHalfSpace W (-H)) (ω : Om V) :
    St hH' ω ≠ St hH ω := by
  have hne := Module.Ray.ne_neg_self (Module.finBasis ℝ W).orientation
  have hv := out_notMem hH
  have hv' : -out hH ∉ -H := by
    rw [Set.mem_neg, neg_neg]
    exact hv
  have hf := form_ne hH hv
  have hf' := form_ne hH' hv'
  have hfn : form hH (-out hH) ≠ 0 := by rwa [map_neg, neg_ne_zero]
  have e1 := St_cons hH' hv' (Module.finBasis ℝ W) rfl (finrank_eq (form_ker hH) hf)
  have hr : (Module.finBasis ℝ W).reindex (finCongr rfl) = Module.finBasis ℝ W :=
    Basis.eq_of_apply_eq fun i => by simp
  rw [hr] at e1
  have hop : (refBasis hH).orientation = -((cons (form_ker hH') hf' (Module.finBasis ℝ W)).reindex
      (finCongr (finrank_eq (form_ker hH) hf))).orientation := by
    rw [← Basis.orientation_ne_iff_eq_neg, refBasis, Basis.orientation_reindex,
      Basis.orientation_reindex, Ne, (Orientation.reindex ℝ V _).injective.eq_iff,
      cons_congr (form_ker hH') (form_ker hH) hf' hfn, Basis.orientation_eq_iff_det_pos,
      det_cons, Basis.det_self, mul_one, map_neg, neg_div, div_self hf]
    norm_num
  have h1 : St hH' (refBasis hH).orientation = -(Module.finBasis ℝ W).orientation := by
    rw [hop, St_neg_arg, e1]
  refine induction (P := fun ω => St hH' ω ≠ St hH ω) (refBasis hH) ?_ (fun ω h => ?_) ω
  · rw [h1, St_ref]
    exact hne.symm
  · rw [St_neg_arg, St_neg_arg]
    exact fun h' => h (neg_injective h')

theorem St_natural (e : V ≃ₗ[ℝ] V₂) (W₂ : Submodule ℝ V₂) {H₂ : Set V₂}
    (hH : IsHalfSpace W H) (hH₂ : IsHalfSpace W₂ H₂) (hW : W.map (e : V →ₗ[ℝ] V₂) = W₂)
    (hHe : e '' H = H₂) (ω : Om V) :
    St hH₂ (mapO e ω) = mapO (e.ofSubmodules W W₂ hW) (St hH ω) := by
  refine induction (P := fun ω => St hH₂ (mapO e ω) = mapO (e.ofSubmodules W W₂ hW) (St hH ω))
    (refBasis hH) ?_ (fun ω h => by rw [mapO_neg, St_neg_arg, St_neg_arg, mapO_neg, h]) ω
  have hv := out_notMem hH
  have hv₂ : e (out hH) ∉ H₂ := fun hm => by
    rw [← hHe] at hm
    obtain ⟨y, hy, hyv⟩ := hm
    rw [e.injective hyv] at hy
    exact hv hy
  have hW₂ : finrank ℝ W = finrank ℝ W₂ := (e.ofSubmodules W W₂ hW).finrank_eq
  have hb : ((refBasis hH).map e).reindex (finCongr e.finrank_eq) =
      (cons (form_ker hH₂) (form_ne hH₂ hv₂) ((Module.finBasis ℝ W).map
        (e.ofSubmodules W W₂ hW))).reindex
        (finCongr ((finrank_eq (form_ker hH) (form_ne hH hv)).trans e.finrank_eq)) := by
    refine Basis.eq_of_apply_eq fun i => ?_
    simp only [refBasis, Basis.reindex_apply, Basis.map_apply, finCongr_symm, finCongr_apply,
      coe_cons]
    refine Fin.cases ?_ (fun j => ?_) (Fin.cast _ i)
    · rfl
    · simp [Fin.cons_succ, LinearEquiv.ofSubmodules_apply]
  rw [mapO_orientation, hb, St_cons hH₂ hv₂ _ hW₂, St_ref, mapO_orientation]

end Model

/-- The usual orientations, with Stokes maps « outward normal first », form a theory of
orientation. -/
noncomputable def Model.theory : Theory where
  Ω := fun V => Model.Om V
  map := fun e ω => Model.mapO e ω
  map_refl := fun ω => Model.mapO_refl ω
  map_trans := fun e₁ e₂ ω => Model.mapO_trans e₁ e₂ ω
  card := fun V => Model.card_Om V
  zero := Model.zeroO
  St := fun _ _ hH ω => Model.St hH ω
  St_natural := fun e _ W₂ _ _ hH hH₂ hW hHe ω => Model.St_natural e W₂ hH hH₂ hW hHe ω
  St_bijective := fun _ _ hH => Model.St_bijective hH
  St_neg := fun _ _ hH hH' ω => Model.St_neg hH hH' ω

/-- **Page 49, Th. c)**, « Existence d'une théorie de l'orientation ? » (with a question mark on
the page): a theory of orientation exists, the usual orientations (`Model.theory`). -/
@[montpellier "68, 49"]
theorem exists_theory : Nonempty Theory := ⟨Model.theory⟩

/-! ## The functoriality of the « Axiomes équivalents » (page 49) -/

section Functoriality

variable {V V₂ : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V₂] in
theorem IsHalfSpace.image (e : V ≃ₗ[ℝ] V₂) {W : Submodule ℝ V} {H : Set V}
    (h : IsHalfSpace W H) : IsHalfSpace (W.map (e : V →ₗ[ℝ] V₂)) (e '' H) := by
  obtain ⟨f, hk, hf, rfl⟩ := h
  refine ⟨f ∘ₗ (e.symm : V₂ →ₗ[ℝ] V), ?_, fun h0 => hf (LinearMap.ext fun v => ?_), ?_⟩
  · rw [LinearMap.ker_comp, hk, Submodule.map_equiv_eq_comap_symm]
  · have := LinearMap.congr_fun h0 (e v)
    simpa using this
  · ext w
    simp only [LinearEquiv.image_eq_preimage_symm, Set.mem_preimage, Set.mem_ofPred_eq,
      LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V₂] in
theorem image_neg (e : V ≃ₗ[ℝ] V₂) (H : Set V) : e '' (-H) = -(e '' H) := by
  ext w
  simp only [LinearEquiv.image_eq_preimage_symm, Set.mem_preimage, Set.mem_neg, map_neg]

/-- The action of `e : V ≃ V₂` on half-spaces: `Dem_{W,V} → Dem_{e W, V₂}`. -/
def demMap (e : V ≃ₗ[ℝ] V₂) {W : Submodule ℝ V} (H : Dem W) :
    Dem (W.map (e : V →ₗ[ℝ] V₂)) :=
  ⟨e '' (H : Set V), H.prop.image e⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V₂] in
theorem demMap_injective (e : V ≃ₗ[ℝ] V₂) {W : Submodule ℝ V} :
    Function.Injective (demMap e (W := W)) := fun _ _ h =>
  Subtype.ext ((Set.image_injective.2 e.injective) (congrArg Subtype.val h))

/-- Two-element sets: an injection commutes with `other`. -/
theorem map_other {P Q : Type*} (hP : Nat.card P = 2) (hQ : Nat.card Q = 2) {φ : P → Q}
    (hφ : Function.Injective φ) (x : P) : φ (other x) = other (φ x) :=
  (page49_lemma1 hP hQ φ x).2.2.2.1.1 hφ x

variable (T : Theory)

/-- The map `Dem_{W,V} ∧ Ω(V) → Dem_{e W, V₂} ∧ Ω(V₂)` induced by `e : V ≃ V₂`. -/
noncomputable def wedgeMap (e : V ≃ₗ[ℝ] V₂) (W : Submodule ℝ V) :
    Quot (wedgeRel (P := Dem W) (Q := T.Ω V)) →
      Quot (wedgeRel (P := Dem (W.map (e : V →ₗ[ℝ] V₂))) (Q := T.Ω V₂)) :=
  Quot.map (Prod.map (demMap e) (T.map e)) fun p q h => by
    obtain ⟨h1, h2⟩ := h
    have hD := card_Dem p.1.prop
    have hD₂ := card_Dem (demMap e p.1).prop
    refine ⟨?_, ?_⟩
    · change demMap e q.1 = other (demMap e p.1)
      rw [h1]
      exact map_other hD hD₂ (demMap_injective e) p.1
    · change T.map e q.2 = other (T.map e p.2)
      rw [h2]
      exact map_other (T.card V) (T.card V₂) (T.map_injective e) p.2

/-- **Page 49, Axiomes équivalents, 2), « fonctorielle en `(V, W)` ».** The bijections
`ψ : Dem_{W,V} ∧ Ω(V) ≃ Ω(W)` through which the Stokes maps factor (`page49_axiomes_equivalents`)
are natural: for `e : V ≃ V₂`, `ψ_{eW} ∘ (e ∧ Ω(e)) = Ω(e|_W) ∘ ψ_W`. -/
@[montpellier "68, 49"]
theorem page49_axiomes_equivalents_natural (e : V ≃ₗ[ℝ] V₂) (W : Submodule ℝ V)
    (ψ : Quot (wedgeRel (P := Dem W) (Q := T.Ω V)) → T.Ω W)
    (hψ : ∀ (H : Dem W) ω, T.St W H H.prop ω = ψ (Quot.mk _ (H, ω)))
    (ψ₂ : Quot (wedgeRel (P := Dem (W.map (e : V →ₗ[ℝ] V₂))) (Q := T.Ω V₂)) →
      T.Ω (W.map (e : V →ₗ[ℝ] V₂)))
    (hψ₂ : ∀ (H : Dem (W.map (e : V →ₗ[ℝ] V₂))) ω,
      T.St (W.map (e : V →ₗ[ℝ] V₂)) H H.prop ω = ψ₂ (Quot.mk _ (H, ω)))
    (q : Quot (wedgeRel (P := Dem W) (Q := T.Ω V))) :
    ψ₂ (wedgeMap T e W q) = T.map (e.ofSubmodules W (W.map (e : V →ₗ[ℝ] V₂)) rfl) (ψ q) := by
  induction q using Quot.ind with
  | mk p =>
    obtain ⟨H, ω⟩ := p
    change ψ₂ (Quot.mk _ (demMap e H, T.map e ω)) = _
    rw [← hψ₂, ← hψ]
    exact T.St_natural e W _ H (e '' (H : Set V)) H.prop (H.prop.image e) rfl rfl ω

end Functoriality

end Grothendieck.Folder68
