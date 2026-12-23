/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder16
public import Mathlib.RingTheory.GradedAlgebra.Basic
import Grothendieck.Attr

/-!
# Folder 16, pages 24–26: Hodge algebras of order 2 from the data `(W̃, Q̃, α, ξ)`

Issue #353, A4. Page 24 describes a Hodge algebra of order 2 as
`H = k ⊕ V ⊕ (kξ + W) ⊕ V̌ ⊕ kξ²` with three data `φ, ψ, Q` (`DonneesHodge` in
`Folder16.lean`). Page 26 trades them for the data
« a) `V` … c) un vectoriel `W̃`, avec une forme bil. sym. `Q̃`, et une application linéaire
`Λ²V → W̃` … d) un élément `ξ` de `W̃`, tel que `Q(ξ, ξ) = 1` », in which the polarisation `ξ`
is a parameter and `H² = W̃`. The issue states A4 in this second parametrisation, which is the one
formalised here (`DonneesHodgeTilde`, `AlgHodgeTilde`): `xy = α(x∧y)`,
`xu = ux = (t ↦ Q̃(α(t∧x), u))`, `xf = -fx = f(x)ε`, `uu' = Q̃(u,u')ε`, `ε = ξ²`.

## Main results

* `DonneesHodgeTilde.equivPage24`, `DonneesHodgeTilde.equivPage24_mul`: the two
  parametrisations give the same algebra. With `W = ξ^⊥`, `φ = Q̃(α(·), ξ)`, `ψ = α - φξ`,
  `Q = Q̃|_W` (`reformulation` of `Folder16.lean`), `u ↦ (Q̃(ξ,u), u - Q̃(ξ,u)ξ)` is a
  multiplicative isomorphism `W̃ ≅ kξ ⊕ W` on `H²`, sending `ξ` to `ξ`.
* `DonneesHodgeTilde.one_mul`, `mul_one`, `mulₗ`, `mul_comm_of_pair`, `mul_anticomm_of_impair`,
  `mul_self_of_impair`: a unital bilinear graded-commutative law, whatever the data.
* `DonneesHodgeTilde.assoc_iff_chiAlterne`, `DonneesHodgeTilde.chi_eq`: associative iff
  `χ(x,y,z,t) = Q̃(α(x∧y), α(z∧t))` is alternating, and `((xy)z)t = χ(x,y,z,t)ε`.
* `DonneesHodgeTilde.lefschetz_iff`, `DonneesHodgeTilde.poincare_iff`: multiplication by `ξ` is
  Lefschetz iff `ω(x,y) = Q̃(α(x∧y), ξ)` is non-degenerate (`V` finite-dimensional), and all the
  pairings `H^a × H^{4-a} → H⁴` are non-degenerate iff `Q̃` is.
* `reciproque`: the converse structure theorem. A graded-commutative `k`-algebra in degrees
  `0–4` with `H⁰ = k`, `H⁴ = kε`, `H¹` finite-dimensional, `x² = 0` on `H¹`, `H¹ × H³ → H⁴`
  non-degenerate on both sides and `ξ ∈ H²` with `ξ² = ε` is isomorphic, as an algebra, to the
  algebra of the data `(H², Q̃, α, ξ)` with `Q̃(u,u')ε = uu'`, `α(x∧y) = xy`; its `χ` is then
  alternating (`reciproque_chiAlterne`).

## Where the Lean differs from the page and from the issue

* Page 26 gives `χ` as a datum (`χ : Λ⁴V → k`) and asks `α` to be compatible with it; here `χ`
  is defined from `(Q̃, α)` and « `χ` alternating » is the condition (equivalent to
  associativity, which the page does not say).
* The issue's « perfect » pairings are « non dégénérées » on the page (both sides); this is what
  `Poincare` asks. For `H¹ × H³` they are the same (`V` finite-dimensional, `H³ = V̌`); for
  `H² × H²` the same when `W̃` is finite-dimensional, which `poincare_iff` does not need.
* The converse needs neither `H²` finite-dimensional (asked in the issue) nor associativity of
  `H` to be stated (`A` is a ring, so it is associative). The page's sentence « La connaissance de
  `V, W, φ, ψ, Q` permet de reconstituer `H*` à isom. canonique près » (p. 24) is what the
  converse makes precise; its hypotheses (graded-commutativity, `x² = 0`, the pairing) are the
  issue's.

## Not formalised

* `Λ²V` and `Λ⁴V` themselves: `α` is an alternating bilinear map `V × V → W̃` and `χ` a
  quadrilinear form vanishing on repeated arguments, which is the same data.
* The case `(xy)(zt) = 0` of page 26 and the example of page 28 (`Folder16Graduation.lean` and
  `Folder16HodgeExample.lean`).

## References

* A. Grothendieck, Folder 16, pp. 24–26 (transcription `transcripts/16/batch-02.fr.tex`,
  reading `transcripts/16/16.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder16

/-- **Page 26, the data (c) and (d).** A symmetric bilinear form `Q̃` on `W̃`, an alternating
`α : Λ²V → W̃` and `ξ ∈ W̃` with `Q̃(ξ, ξ) = 1`. -/
@[montpellier "16, 26"]
structure DonneesHodgeTilde (k V U : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup U] [Module k U] where
  /-- the symmetric form `Q̃` on `W̃` -/
  Q : LinearMap.BilinForm k U
  /-- `α : Λ²V → W̃` -/
  α : V →ₗ[k] V →ₗ[k] U
  /-- the polarisation `ξ ∈ W̃` -/
  ξ : U
  Q_symm : ∀ u u', Q u u' = Q u' u
  α_alt : ∀ x, α x x = 0
  Q_ξ : Q ξ ξ = 1

/-- The graded space `H⁰ ⊕ H¹ ⊕ H² ⊕ H³ ⊕ H⁴ = k ⊕ V ⊕ W̃ ⊕ V̌ ⊕ kε` of page 26 (`ε = ξ²`). -/
abbrev AlgHodgeTilde (k V U : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup U] [Module k U] :=
  k × V × U × Module.Dual k V × k

variable {k V U : Type*}

namespace AlgHodgeTilde

variable [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

/-- `H⁰ = k`. -/
def deg₀ (c : k) : AlgHodgeTilde k V U := (c, 0, 0, 0, 0)
/-- `H¹ = V`. -/
def deg₁ (x : V) : AlgHodgeTilde k V U := (0, x, 0, 0, 0)
/-- `H² = W̃`. -/
def deg₂ (u : U) : AlgHodgeTilde k V U := (0, 0, u, 0, 0)
/-- `H³ = V̌`. -/
def deg₃ (f : Module.Dual k V) : AlgHodgeTilde k V U := (0, 0, 0, f, 0)
/-- `H⁴ = kε`. -/
def deg₄ (c : k) : AlgHodgeTilde k V U := (0, 0, 0, 0, c)

end AlgHodgeTilde

open AlgHodgeTilde

section Anneau

variable [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

namespace DonneesHodgeTilde

variable (D : DonneesHodgeTilde k V U)

theorem α_anti (x y : V) : D.α y x = -D.α x y := by
  have := D.α_alt (x + y)
  simp only [map_add, LinearMap.add_apply, D.α_alt, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left this

/-- `x · u = (t ↦ Q̃(α(t∧x), u))`, the product `H¹ × H² → H³`. -/
def act (x : V) (u : U) : Module.Dual k V := (D.Q.flip u).comp (D.α.flip x)

@[simp]
theorem act_apply (x : V) (u : U) (t : V) : D.act x u t = D.Q (D.α t x) u := by
  simp [act]

@[simp]
theorem act_zero (x : V) : D.act x 0 = 0 := by ext; simp

@[simp]
theorem zero_act (u : U) : D.act 0 u = 0 := by ext; simp

/-- The multiplication of the issue (A4), i.e. that of page 24 written with `H² = W̃`. -/
def mul (a b : AlgHodgeTilde k V U) : AlgHodgeTilde k V U :=
  (a.1 * b.1,
   a.1 • b.2.1 + b.1 • a.2.1,
   a.1 • b.2.2.1 + b.1 • a.2.2.1 + D.α a.2.1 b.2.1,
   a.1 • b.2.2.2.1 + b.1 • a.2.2.2.1 + D.act a.2.1 b.2.2.1 + D.act b.2.1 a.2.2.1,
   a.1 * b.2.2.2.2 + b.1 * a.2.2.2.2 + D.Q a.2.2.1 b.2.2.1 + b.2.2.2.1 a.2.1 - a.2.2.2.1 b.2.1)

/-- The products of the issue: `xy = α(x∧y)`, `xu = ux = (t ↦ Q̃(α(t∧x), u))`,
`xf = -fx = f(x)ε`, `uu' = Q̃(u,u')ε`, and `ξ² = ε`. -/
theorem produits (x y : V) (u u' : U) (f : Module.Dual k V) :
    D.mul (deg₁ x) (deg₁ y) = deg₂ (D.α x y) ∧
      D.mul (deg₁ x) (deg₂ u) = deg₃ (D.act x u) ∧
      D.mul (deg₂ u) (deg₁ x) = deg₃ (D.act x u) ∧
      D.mul (deg₁ x) (deg₃ f) = deg₄ (f x) ∧
      D.mul (deg₃ f) (deg₁ x) = deg₄ (-f x) ∧
      D.mul (deg₂ u) (deg₂ u') = deg₄ (D.Q u u') ∧
      D.mul (deg₂ D.ξ) (deg₂ D.ξ) = deg₄ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [mul, deg₁, deg₂, deg₃, deg₄, D.Q_ξ]

theorem mul_deg₀ (c : k) (a : AlgHodgeTilde k V U) : D.mul (deg₀ c) a = c • a := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  ext <;> simp [mul, deg₀]

theorem mul_deg₀_right (c : k) (a : AlgHodgeTilde k V U) : D.mul a (deg₀ c) = c • a := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  ext <;> simp [mul, deg₀]
  ring

/-- **Page 24, « admettant `1` comme unité ».** -/
@[montpellier "16, 24"]
theorem one_mul (a : AlgHodgeTilde k V U) : D.mul (deg₀ 1) a = a := by
  rw [mul_deg₀, one_smul]

@[montpellier "16, 24"]
theorem mul_one (a : AlgHodgeTilde k V U) : D.mul a (deg₀ 1) = a := by
  rw [mul_deg₀_right, one_smul]

/-- The multiplication is `k`-bilinear. -/
def mulₗ : AlgHodgeTilde k V U →ₗ[k] AlgHodgeTilde k V U →ₗ[k] AlgHodgeTilde k V U :=
  LinearMap.mk₂ k D.mul
    (fun a a' b => by
      obtain ⟨a0, a1, a2, a3, a4⟩ := a
      obtain ⟨a0', a1', a2', a3', a4'⟩ := a'
      obtain ⟨b0, b1, b2, b3, b4⟩ := b
      simp only [mul, Prod.mk_add_mk, Prod.mk.injEq]
      refine ⟨by ring, by module, by simp; module, ?_, by simp; ring⟩
      ext t; simp; ring)
    (fun r a b => by
      obtain ⟨a0, a1, a2, a3, a4⟩ := a
      obtain ⟨b0, b1, b2, b3, b4⟩ := b
      simp only [mul, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul]
      refine ⟨by ring, by module, by simp; module, ?_, by simp; ring⟩
      ext t; simp; ring)
    (fun a b b' => by
      obtain ⟨a0, a1, a2, a3, a4⟩ := a
      obtain ⟨b0, b1, b2, b3, b4⟩ := b
      obtain ⟨b0', b1', b2', b3', b4'⟩ := b'
      simp only [mul, Prod.mk_add_mk, Prod.mk.injEq]
      refine ⟨by ring, by module, by simp; module, ?_, by simp; ring⟩
      ext t; simp; ring)
    (fun r a b => by
      obtain ⟨a0, a1, a2, a3, a4⟩ := a
      obtain ⟨b0, b1, b2, b3, b4⟩ := b
      simp only [mul, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul]
      refine ⟨by ring, by module, by simp; module, ?_, by simp; ring⟩
      ext t; simp; ring)

@[simp]
theorem mulₗ_apply (a b : AlgHodgeTilde k V U) : D.mulₗ a b = D.mul a b := rfl

theorem zero_mul' (a : AlgHodgeTilde k V U) : D.mul 0 a = 0 := D.mulₗ.map_zero₂ a

theorem mul_zero' (a : AlgHodgeTilde k V U) : D.mul a 0 = 0 := map_zero (D.mulₗ a)

theorem add_mul' (a a' b : AlgHodgeTilde k V U) : D.mul (a + a') b = D.mul a b + D.mul a' b :=
  D.mulₗ.map_add₂ a a' b

theorem mul_add' (a b b' : AlgHodgeTilde k V U) : D.mul a (b + b') = D.mul a b + D.mul a b' :=
  map_add (D.mulₗ a) b b'

/-- Even elements: in `H⁰ ⊕ H² ⊕ H⁴`. -/
def Pair (a : AlgHodgeTilde k V U) : Prop := a.2.1 = 0 ∧ a.2.2.2.1 = 0

/-- Odd elements: in `H¹ ⊕ H³`. -/
def Impair (a : AlgHodgeTilde k V U) : Prop := a.1 = 0 ∧ a.2.2.1 = 0 ∧ a.2.2.2.2 = 0

/-- **Page 24, « loi de composition anticommutative » (1): even elements are central.** -/
@[montpellier "16, 24"]
theorem mul_comm_of_pair {a : AlgHodgeTilde k V U} (ha : Pair a) (b : AlgHodgeTilde k V U) :
    D.mul a b = D.mul b a := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  obtain ⟨b0, b1, b2, b3, b4⟩ := b
  obtain ⟨(rfl : a1 = 0), (rfl : a3 = 0)⟩ := ha
  simp only [mul, Prod.mk.injEq]
  refine ⟨by ring, by abel, by simp; abel, ?_, ?_⟩
  · ext t; simp
  · simp [D.Q_symm a2 b2]; ring

/-- **Page 24, anticommutativity (2): odd elements anticommute.** -/
@[montpellier "16, 24"]
theorem mul_anticomm_of_impair {a b : AlgHodgeTilde k V U} (ha : Impair a) (hb : Impair b) :
    D.mul a b = -D.mul b a := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  obtain ⟨b0, b1, b2, b3, b4⟩ := b
  obtain ⟨(rfl : a0 = 0), (rfl : a2 = 0), (rfl : a4 = 0)⟩ := ha
  obtain ⟨(rfl : b0 = 0), (rfl : b2 = 0), (rfl : b4 = 0)⟩ := hb
  simp only [mul, Prod.neg_mk, Prod.mk.injEq]
  refine ⟨by ring, by simp, by simp [D.α_anti a1 b1], ?_, by simp⟩
  ext t; simp

/-- **Page 24, anticommutativity (3): odd elements square to zero.** -/
@[montpellier "16, 24"]
theorem mul_self_of_impair {a : AlgHodgeTilde k V U} (ha : Impair a) : D.mul a a = 0 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  obtain ⟨(rfl : a0 = 0), (rfl : a2 = 0), (rfl : a4 = 0)⟩ := ha
  simp [mul, D.α_alt]

/-- `χ(x,y,z,t) = Q̃(α(x∧y), α(z∧t))` (page 26). -/
def chi (x y z t : V) : k := D.Q (D.α x y) (D.α z t)

/-- `χ` is alternating: it vanishes whenever two of its four arguments coincide. -/
def ChiAlterne : Prop :=
  ∀ x y z t : V, D.chi x x z t = 0 ∧ D.chi x y y t = 0 ∧ D.chi x y z z = 0 ∧
    D.chi x y x t = 0 ∧ D.chi x y z x = 0 ∧ D.chi x y z y = 0

/-- The data of page 24 with `φ = 0`, `ψ = α`, `Q = Q̃`: its quadrilinear identity and its `χ`
are those of `D` (used to reuse `DonneesHodge.identite_iff_chi`). -/
def versDonnees : DonneesHodge k V U where
  φ := 0
  ψ := D.α
  Q := D.Q
  φ_alt _ := rfl
  ψ_alt := D.α_alt
  Q_symm := D.Q_symm

theorem versDonnees_chi (x y z t : V) : D.versDonnees.chi x y z t = D.chi x y z t := by
  simp [DonneesHodge.chi, versDonnees, chi]

/-- **Page 26, `x y z t = χ(x,y,z,t) ε`**, the product taken from the left, whether or not the
law is associative. -/
@[montpellier "16, 26"]
theorem chi_eq (x y z t : V) :
    D.mul (D.mul (D.mul (deg₁ x) (deg₁ y)) (deg₁ z)) (deg₁ t) = deg₄ (D.chi x y z t) := by
  simpa [mul, deg₁, deg₄, chi, D.α_anti t z] using D.Q_symm (D.α t z) (D.α x y)

/-- **Pages 24–26, associativity ⇔ `χ` alternating.** -/
@[montpellier "16, 24–26"]
theorem assoc_iff_chiAlterne :
    (∀ a b c : AlgHodgeTilde k V U, D.mul (D.mul a b) c = D.mul a (D.mul b c)) ↔
      D.ChiAlterne := by
  have key : (∀ a b c : AlgHodgeTilde k V U, D.mul (D.mul a b) c = D.mul a (D.mul b c)) ↔
      D.versDonnees.IdentiteQuadrilineaire := by
    simp only [DonneesHodge.IdentiteQuadrilineaire, versDonnees, LinearMap.zero_apply,
      mul_zero, zero_add]
    constructor
    · intro H x y z t
      have := congrArg (fun p => p.2.2.2.1 t) (H (deg₁ x) (deg₁ y) (deg₁ z))
      simp [mul, deg₁] at this
      linear_combination this + D.Q_symm (D.α x y) (D.α t z)
    · intro h a b c
      obtain ⟨a0, a1, a2, a3, a4⟩ := a
      obtain ⟨b0, b1, b2, b3, b4⟩ := b
      obtain ⟨c0, c1, c2, c3, c4⟩ := c
      have hQa : ∀ (x y : V) (u : U), D.Q (D.α y x) u = -D.Q (D.α x y) u := fun x y u => by
        rw [D.α_anti, map_neg, LinearMap.neg_apply]
      have hQa' : ∀ (x y : V) (u : U), D.Q u (D.α y x) = -D.Q u (D.α x y) := fun x y u => by
        rw [D.α_anti, map_neg]
      simp only [mul, Prod.mk.injEq]
      refine ⟨by ring, by module, by simp; module, ?_, ?_⟩
      · ext t
        simp
        linear_combination h a1 b1 c1 t + D.Q_symm (D.α t c1) (D.α a1 b1)
      · simp
        linear_combination -D.Q_symm (D.α c1 b1) a2 - hQa a1 c1 b2 - hQa' b1 c1 a2
  rw [key, DonneesHodge.identite_iff_chi]
  simp only [versDonnees_chi]
  constructor
  · intro h x y z t
    have H := (DonneesHodge.identite_iff_chi D.versDonnees).2 (fun x y t => by
      rw [versDonnees_chi]; exact h x y t)
    have := DonneesHodge.chi_alt D.versDonnees H x y z t
    simpa only [versDonnees_chi] using this
  · exact fun h x y t => (h x y y t).2.1

end DonneesHodgeTilde

end Anneau

section Corps

variable [Field k] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

namespace DonneesHodgeTilde

variable (D : DonneesHodgeTilde k V U)

/-- `ω(x,y) = Q̃(α(x∧y), ξ)` (page 26, « `φ(x,y) = Q(α(x∧y), ξ)` »). -/
def ω : LinearMap.BilinForm k V := D.α.compr₂ (D.Q.flip D.ξ)

@[simp]
theorem ω_apply (x y : V) : D.ω x y = D.Q (D.α x y) D.ξ := by simp [ω]

/-- Multiplication by `ξ` is a Lefschetz operator (`n = 2`): `ξ² : H⁰ → H⁴` and
`ξ : H¹ → H³` are bijective (`ξ⁰ : H² → H²` is the identity). -/
def Lefschetz : Prop :=
  Function.Bijective (fun c : k => (D.mul (D.mul (deg₂ D.ξ) (deg₂ D.ξ)) (deg₀ c)).2.2.2.2) ∧
    Function.Bijective (fun x : V => (D.mul (deg₂ D.ξ) (deg₁ x)).2.2.2.1)

/-- The pairings `H⁰ × H⁴`, `H¹ × H³`, `H² × H² → H⁴` are non-degenerate on both sides. -/
def Poincare : Prop :=
  (∀ c : k, (∀ d : k, (D.mul (deg₀ c) (deg₄ d)).2.2.2.2 = 0) → c = 0) ∧
    (∀ d : k, (∀ c : k, (D.mul (deg₀ c) (deg₄ d)).2.2.2.2 = 0) → d = 0) ∧
    (∀ x : V, (∀ f : Module.Dual k V, (D.mul (deg₁ x) (deg₃ f)).2.2.2.2 = 0) → x = 0) ∧
    (∀ f : Module.Dual k V, (∀ x : V, (D.mul (deg₁ x) (deg₃ f)).2.2.2.2 = 0) → f = 0) ∧
    (∀ u : U, (∀ u' : U, (D.mul (deg₂ u) (deg₂ u')).2.2.2.2 = 0) → u = 0)

/-- **Page 26, « conditions de non-dégénérescence »: Lefschetz.** Multiplication by `ξ` is
Lefschetz iff `ω(x,y) = Q̃(α(x∧y), ξ)` is non-degenerate (`V` finite-dimensional). -/
@[montpellier "16, 26"]
theorem lefschetz_iff [FiniteDimensional k V] : D.Lefschetz ↔ D.ω.Nondegenerate := by
  have e1 : (fun c : k => (D.mul (D.mul (deg₂ D.ξ) (deg₂ D.ξ)) (deg₀ c)).2.2.2.2) = id := by
    funext c; simp [mul, deg₂, deg₀, D.Q_ξ]
  have e2 : (fun x : V => (D.mul (deg₂ D.ξ) (deg₁ x)).2.2.2.1) = ⇑(LinearMap.flip D.ω) := by
    funext x; ext t; simp [mul, deg₂, deg₁]
  rw [Lefschetz, e1, e2]
  have hinj : Function.Injective (LinearMap.flip D.ω) ↔ D.ω.SeparatingRight := by
    rw [← LinearMap.flip_separatingLeft, LinearMap.separatingLeft_iff_ker_eq_bot,
      LinearMap.ker_eq_bot]
  have hbij : Function.Bijective (LinearMap.flip D.ω) ↔ Function.Injective (LinearMap.flip D.ω) :=
    ⟨fun h => h.1, fun h => ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).1 h⟩⟩
  have hLR : D.ω.SeparatingRight → D.ω.SeparatingLeft :=
    fun h x hx => h x fun y => by
      have := hx y
      rw [ω_apply, D.α_anti, map_neg, LinearMap.neg_apply, neg_eq_zero] at this
      rw [ω_apply, this]
  rw [hbij, hinj]
  exact ⟨fun h => ⟨hLR h.2, h.2⟩, fun h => ⟨Function.bijective_id, h.2⟩⟩

/-- **Page 26, « conditions de non-dégénérescence »: Poincaré.** All the pairings
`H^a × H^{4-a} → H⁴` are non-degenerate iff `Q̃` is. No finiteness. -/
@[montpellier "16, 26"]
theorem poincare_iff : D.Poincare ↔ D.Q.Nondegenerate := by
  rw [nondegenerate_iff_of_symm _ D.Q_symm]
  have p0 : ∀ c d : k, (D.mul (deg₀ c) (deg₄ d)).2.2.2.2 = c * d := fun c d => by
    simp [mul, deg₀, deg₄]
  have p1 : ∀ (x : V) (f : Module.Dual k V), (D.mul (deg₁ x) (deg₃ f)).2.2.2.2 = f x :=
    fun x f => by simp [mul, deg₁, deg₃]
  have p2 : ∀ u u' : U, (D.mul (deg₂ u) (deg₂ u')).2.2.2.2 = D.Q u u' := fun u u' => by
    simp [mul, deg₂]
  simp only [Poincare, p0, p1, p2]
  have a0 : ∀ c : k, (∀ d : k, c * d = 0) → c = 0 := fun c h => by simpa using h 1
  have a0' : ∀ d : k, (∀ c : k, c * d = 0) → d = 0 := fun d h => by simpa using h 1
  have a1 : ∀ x : V, (∀ f : Module.Dual k V, f x = 0) → x = 0 :=
    fun x => (Module.forall_dual_apply_eq_zero_iff k x).1
  have a1' : ∀ f : Module.Dual k V, (∀ x : V, f x = 0) → f = 0 := fun f h => LinearMap.ext h
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨a0, a0', a1, a1', h⟩⟩

/-- The splitting `W̃ ≅ kξ ⊕ ξ^⊥`, `u ↦ (Q̃(ξ,u), u - Q̃(ξ,u)ξ)`. -/
def scinde : U ≃ₗ[k] k × LinearMap.ker (D.Q D.ξ) where
  toFun u := (D.Q D.ξ u, ⟨u - D.Q D.ξ u • D.ξ, by simp [D.Q_ξ]⟩)
  invFun p := p.1 • D.ξ + (p.2 : U)
  map_add' u v := Prod.ext (by simp) (Subtype.ext (by simp [add_smul]; abel))
  map_smul' c u := by ext <;> simp [smul_sub, smul_smul]
  left_inv u := by simp
  right_inv p := by
    obtain ⟨c, w, hw⟩ := p
    have hw' : D.Q D.ξ w = 0 := hw
    ext <;> simp [D.Q_ξ, hw']

/-- The isomorphism of graded spaces `k ⊕ V ⊕ W̃ ⊕ V̌ ⊕ kε ≅ k ⊕ V ⊕ (kξ ⊕ W) ⊕ V̌ ⊕ kξ²`
between the algebras of pages 26 and 24. -/
def equivPage24 : AlgHodgeTilde k V U ≃ₗ[k] AlgHodge k V (LinearMap.ker (D.Q D.ξ)) :=
  (LinearEquiv.refl k k).prodCongr ((LinearEquiv.refl k V).prodCongr
    (D.scinde.prodCongr (LinearEquiv.refl k _)))

/-- **Pages 24–26: the two parametrisations give the same algebra.** `equivPage24` is
multiplicative for the products of page 26 (`D.mul`) and of page 24 for the data
`reformulation` (`W = ξ^⊥`, `φ = Q̃(α(·), ξ)`, `ψ = α - φξ`, `Q = Q̃|_W`), and sends `ξ` to `ξ`. -/
@[montpellier "16, 24–26"]
theorem equivPage24_mul (a b : AlgHodgeTilde k V U) :
    D.equivPage24 (D.mul a b) =
      (reformulation D.Q D.Q_symm D.α D.α_alt D.ξ D.Q_ξ).mul (D.equivPage24 a)
        (D.equivPage24 b) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  obtain ⟨b0, b1, b2, b3, b4⟩ := b
  have hs : ∀ u v : U, D.Q u v = D.Q v u := D.Q_symm
  simp only [equivPage24, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, mul,
    DonneesHodge.mul]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · ext
    · simp [scinde, reformulation, hs D.ξ]
    · simp [scinde, reformulation, hs D.ξ, smul_sub, smul_smul]
      module
  · ext t
    simp [scinde, reformulation, DonneesHodge.act, hs D.ξ, D.Q_ξ]
  · simp [scinde, reformulation, hs D.ξ, D.Q_ξ]
    ring

@[montpellier "16, 24–26"]
theorem equivPage24_xi : D.equivPage24 (deg₂ D.ξ) = xi := by
  simp [equivPage24, deg₂, xi, deg2, scinde, D.Q_ξ]

end DonneesHodgeTilde

end Corps

section Reciproque

/-! ### The converse: every such graded algebra comes from data `(W̃, Q̃, α, ξ)` -/

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The hypotheses of the converse (issue A4): `A = ⊕ 𝒜ᵢ` graded-commutative, zero above
degree `4`, `𝒜⁰ = k`, `𝒜⁴ = kε` with `ε ≠ 0`, `x² = 0` on `𝒜¹`, `𝒜¹ × 𝒜³ → 𝒜⁴` non-degenerate on
both sides, and `ξ ∈ 𝒜²` with `ξ² = ε`. -/
structure AlgebreHodgeOrdre2 (𝒜 : ℕ → Submodule k A) (ε ξ : A) : Prop where
  degre0 : ∀ a ∈ 𝒜 0, ∃ c : k, a = algebraMap k A c
  eps_mem : ε ∈ 𝒜 4
  eps_ne : ε ≠ 0
  degre4 : ∀ a ∈ 𝒜 4, ∃ c : k, a = c • ε
  nul : ∀ i, 4 < i → ∀ a ∈ 𝒜 i, a = 0
  comm : ∀ i j : ℕ, ∀ a b : A, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b = (-1 : k) ^ (i * j) • (b * a)
  carre : ∀ x ∈ 𝒜 1, x * x = 0
  parfait₁ : ∀ x ∈ 𝒜 1, (∀ y ∈ 𝒜 3, x * y = 0) → x = 0
  parfait₃ : ∀ y ∈ 𝒜 3, (∀ x ∈ 𝒜 1, x * y = 0) → y = 0
  xi_mem : ξ ∈ 𝒜 2
  xi_sq : ξ * ξ = ε

namespace AlgebreHodgeOrdre2

section Sans

variable {𝒜 : ℕ → Submodule k A} {ε ξ : A} (h : AlgebreHodgeOrdre2 𝒜 ε ξ)
include h

/-- A linear form with `f₄ ε = 1`: on `𝒜⁴ = kε` it is the coordinate. -/
noncomputable def f₄ : Module.Dual k A :=
  Classical.choose (Module.Projective.exists_dual_eq_one k h.eps_ne)

theorem f₄_eps : h.f₄ ε = 1 :=
  Classical.choose_spec (Module.Projective.exists_dual_eq_one k h.eps_ne)

theorem eq_f₄_smul {a : A} (ha : a ∈ 𝒜 4) : a = h.f₄ a • ε := by
  obtain ⟨c, rfl⟩ := h.degre4 a ha
  simp [h.f₄_eps]

theorem one_ne_zero' : (1 : A) ≠ 0 := by
  intro h1
  exact h.eps_ne (by rw [← one_mul ε, h1, zero_mul])

/-- A linear form with `f₀ 1 = 1`: on `𝒜⁰ = k` it is the coordinate. -/
noncomputable def f₀ : Module.Dual k A :=
  Classical.choose (Module.Projective.exists_dual_eq_one k h.one_ne_zero')

theorem f₀_one : h.f₀ 1 = 1 :=
  Classical.choose_spec (Module.Projective.exists_dual_eq_one k h.one_ne_zero')

theorem f₀_algebraMap (c : k) : h.f₀ (algebraMap k A c) = c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h.f₀_one, smul_eq_mul, _root_.mul_one]

theorem eq_algebraMap_f₀ {a : A} (ha : a ∈ 𝒜 0) : a = algebraMap k A (h.f₀ a) := by
  obtain ⟨c, rfl⟩ := h.degre0 a ha
  rw [h.f₀_algebraMap]

/-- `𝒜³ → V̌`, `y ↦ (x ↦ coefficient of xy on ε)`. -/
noncomputable def e3 : 𝒜 3 →ₗ[k] Module.Dual k (𝒜 1) :=
  LinearMap.mk₂ k (fun (y : 𝒜 3) (x : 𝒜 1) => h.f₄ ((x : A) * y))
    (fun y y' x => by simp [mul_add])
    (fun c y x => by simp)
    (fun y x x' => by simp [add_mul])
    (fun c y x => by simp)

@[simp]
theorem e3_apply (y : 𝒜 3) (x : 𝒜 1) : h.e3 y x = h.f₄ ((x : A) * y) := rfl

end Sans

section Graduee

variable {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜]

theorem mul_mem' {i j m : ℕ} {a b : A} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j) (hm : i + j = m) :
    a * b ∈ 𝒜 m :=
  hm ▸ SetLike.mul_mem_graded ha hb

variable (𝒜) in
/-- The component of degree `i`, as a linear map `A → 𝒜ⁱ`. -/
def pr (i : ℕ) : A →ₗ[k] 𝒜 i :=
  (DirectSum.component k ℕ (fun i => 𝒜 i) i) ∘ₗ (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem pr_apply (i : ℕ) (a : A) : pr 𝒜 i a = DirectSum.decompose 𝒜 a i := rfl

theorem coe_pr_of_mem {i : ℕ} {a : A} (ha : a ∈ 𝒜 i) : (pr 𝒜 i a : A) = a := by
  rw [pr_apply, DirectSum.decompose_of_mem_same 𝒜 ha]

@[simp]
theorem pr_coe {i : ℕ} (x : 𝒜 i) : pr 𝒜 i x = x := Subtype.ext (coe_pr_of_mem x.property)

theorem pr_of_mem_ne {i j : ℕ} {a : A} (ha : a ∈ 𝒜 i) (hij : i ≠ j) : pr 𝒜 j a = 0 :=
  Subtype.ext (by rw [pr_apply, DirectSum.decompose_of_mem_ne 𝒜 ha hij]; rfl)

variable {ε ξ : A} (h : AlgebreHodgeOrdre2 𝒜 ε ξ)
include h

theorem mul_eq_zero_of_lt {i j : ℕ} {a b : A} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j) (hij : 4 < i + j) :
    a * b = 0 :=
  h.nul _ hij _ (SetLike.mul_mem_graded ha hb)

theorem e3_injective : Function.Injective h.e3 := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  refine Subtype.ext (h.parfait₃ _ y.property fun x hx => ?_)
  have h1 := LinearMap.congr_fun hy ⟨x, hx⟩
  rw [e3_apply, LinearMap.zero_apply] at h1
  rw [h.eq_f₄_smul (mul_mem' hx y.property rfl), h1, zero_smul]

theorem e3_bijective [FiniteDimensional k (𝒜 1)] : Function.Bijective h.e3 := by
  refine ⟨h.e3_injective, ?_⟩
  have : FiniteDimensional k (𝒜 3) := Module.Finite.of_injective h.e3 h.e3_injective
  let P : 𝒜 1 →ₗ[k] Module.Dual k (𝒜 3) := h.e3.flip
  have hP : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine Subtype.ext (h.parfait₁ _ x.property fun y hy => ?_)
    have h1 := LinearMap.congr_fun hx ⟨y, hy⟩
    simp only [P, LinearMap.flip_apply, e3_apply, LinearMap.zero_apply] at h1
    rw [h.eq_f₄_smul (mul_mem' x.property hy rfl), h1, zero_smul]
  have le1 := LinearMap.finrank_le_finrank_of_injective h.e3_injective
  have le2 := LinearMap.finrank_le_finrank_of_injective hP
  rw [Subspace.dual_finrank_eq] at le1 le2
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]; omega)).1 h.e3_injective

/-- **The Hodge data of `A`**: `W̃ = 𝒜²`, `Q̃(u,u')ε = uu'`, `α(x∧y) = xy`, `ξ`. -/
noncomputable def donnees : DonneesHodgeTilde k (𝒜 1) (𝒜 2) where
  Q := LinearMap.mk₂ k (fun u u' : 𝒜 2 => h.f₄ ((u : A) * u'))
    (fun u u' v => by simp [add_mul]) (fun c u v => by simp)
    (fun u v v' => by simp [mul_add]) (fun c u v => by simp)
  α := LinearMap.mk₂ k
    (fun x y : 𝒜 1 => (⟨(x : A) * y, mul_mem' x.property y.property rfl⟩ : 𝒜 2))
    (fun x x' y => Subtype.ext (by simp [add_mul])) (fun c x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (by simp [mul_add])) (fun c x y => Subtype.ext (by simp))
  ξ := ⟨ξ, h.xi_mem⟩
  Q_symm u u' := by
    simp only [LinearMap.mk₂_apply]
    rw [h.comm 2 2 _ _ u.property u'.property]
    norm_num
  α_alt x := Subtype.ext (by simp [h.carre _ x.property])
  Q_ξ := by simp [h.xi_sq, h.f₄_eps]

@[simp]
theorem donnees_Q (u u' : 𝒜 2) : h.donnees.Q u u' = h.f₄ ((u : A) * u') := rfl

@[simp]
theorem coe_donnees_α (x y : 𝒜 1) : (h.donnees.α x y : A) = x * y := rfl

/-- The coordinates `A → k ⊕ 𝒜¹ ⊕ 𝒜² ⊕ (𝒜¹)ˇ ⊕ k`. -/
noncomputable def coord : A →ₗ[k] AlgHodgeTilde k (𝒜 1) (𝒜 2) :=
  (h.f₀ ∘ₗ (𝒜 0).subtype ∘ₗ pr 𝒜 0).prod ((pr 𝒜 1).prod ((pr 𝒜 2).prod
    ((h.e3 ∘ₗ pr 𝒜 3).prod (h.f₄ ∘ₗ (𝒜 4).subtype ∘ₗ pr 𝒜 4))))

theorem coord_apply (a : A) : h.coord a =
    (h.f₀ (pr 𝒜 0 a), pr 𝒜 1 a, pr 𝒜 2 a, h.e3 (pr 𝒜 3 a), h.f₄ (pr 𝒜 4 a)) := rfl

theorem coord_algebraMap (c : k) : h.coord (algebraMap k A c) = deg₀ c := by
  have hc := SetLike.algebraMap_mem_graded 𝒜 c
  rw [coord_apply, coe_pr_of_mem hc, h.f₀_algebraMap, pr_of_mem_ne hc (by decide : 0 ≠ 1),
    pr_of_mem_ne hc (by decide : 0 ≠ 2), pr_of_mem_ne hc (by decide : 0 ≠ 3),
    pr_of_mem_ne hc (by decide : 0 ≠ 4)]
  simp [deg₀]

theorem coord_deg1 (x : 𝒜 1) : h.coord x = deg₁ x := by
  have hx := x.property
  rw [coord_apply, pr_of_mem_ne hx (by decide : 1 ≠ 0), pr_coe,
    pr_of_mem_ne hx (by decide : 1 ≠ 2), pr_of_mem_ne hx (by decide : 1 ≠ 3),
    pr_of_mem_ne hx (by decide : 1 ≠ 4)]
  simp [deg₁]

theorem coord_deg2 (u : 𝒜 2) : h.coord u = deg₂ u := by
  have hu := u.property
  rw [coord_apply, pr_of_mem_ne hu (by decide : 2 ≠ 0), pr_of_mem_ne hu (by decide : 2 ≠ 1),
    pr_coe, pr_of_mem_ne hu (by decide : 2 ≠ 3), pr_of_mem_ne hu (by decide : 2 ≠ 4)]
  simp [deg₂]

theorem coord_deg3 (y : 𝒜 3) : h.coord y = deg₃ (h.e3 y) := by
  have hy := y.property
  rw [coord_apply, pr_of_mem_ne hy (by decide : 3 ≠ 0), pr_of_mem_ne hy (by decide : 3 ≠ 1),
    pr_of_mem_ne hy (by decide : 3 ≠ 2), pr_coe, pr_of_mem_ne hy (by decide : 3 ≠ 4)]
  simp [deg₃]

theorem coord_eps : h.coord ε = deg₄ 1 := by
  have he := h.eps_mem
  rw [coord_apply, pr_of_mem_ne he (by decide : 4 ≠ 0), pr_of_mem_ne he (by decide : 4 ≠ 1),
    pr_of_mem_ne he (by decide : 4 ≠ 2), pr_of_mem_ne he (by decide : 4 ≠ 3),
    coe_pr_of_mem he, h.f₄_eps]
  simp [deg₄]

theorem coord_deg4 (c : k) : h.coord (c • ε) = deg₄ c := by
  rw [map_smul, coord_eps]
  simp [deg₄]

theorem coord_injective : Function.Injective h.coord := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  rw [coord_apply] at ha
  simp only [Prod.mk_eq_zero] at ha
  obtain ⟨h0, h1, h2, h3, h4⟩ := ha
  have hpr : ∀ i, pr 𝒜 i a = 0 := by
    intro i
    rcases Nat.lt_or_ge 4 i with hi | hi
    · exact Subtype.ext (h.nul i hi _ (pr 𝒜 i a).property)
    interval_cases i
    · refine Subtype.ext ?_
      rw [h.eq_algebraMap_f₀ (pr 𝒜 0 a).property, h0, map_zero]; rfl
    · exact h1
    · exact h2
    · exact h.e3_injective (by rw [h3, map_zero])
    · refine Subtype.ext ?_
      rw [h.eq_f₄_smul (pr 𝒜 4 a).property, h4, zero_smul]; rfl
  have hd : DirectSum.decompose 𝒜 a = 0 := DFinsupp.ext fun i => hpr i
  rw [← (DirectSum.decompose 𝒜).injective.eq_iff, hd, DirectSum.decompose_zero]

theorem coord_surjective [FiniteDimensional k (𝒜 1)] : Function.Surjective h.coord := by
  rintro ⟨c, x, u, f, d⟩
  obtain ⟨y, rfl⟩ := h.e3_bijective.2 f
  refine ⟨algebraMap k A c + x + u + y + d • ε, ?_⟩
  simp only [map_add, coord_algebraMap, coord_deg1, coord_deg2, coord_deg3, coord_deg4]
  simp [deg₀, deg₁, deg₂, deg₃, deg₄]

/-- The products of homogeneous elements of degrees `1` to `4`. -/
theorem coord_mul_hom {a b : A}
    (ha : (∃ x : 𝒜 1, a = x) ∨ (∃ u : 𝒜 2, a = u) ∨ (∃ y : 𝒜 3, a = y) ∨ ∃ c : k, a = c • ε)
    (hb : (∃ x : 𝒜 1, b = x) ∨ (∃ u : 𝒜 2, b = u) ∨ (∃ y : 𝒜 3, b = y) ∨ ∃ c : k, b = c • ε) :
    h.coord (a * b) = h.donnees.mul (h.coord a) (h.coord b) := by
  have hε : ∀ c : k, c • ε ∈ 𝒜 4 := fun c => Submodule.smul_mem _ c h.eps_mem
  have z : ∀ {i j : ℕ} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → 4 < i + j →
      h.coord (a * b) = 0 := fun ha hb hij => by rw [h.mul_eq_zero_of_lt ha hb hij, map_zero]
  have act_eq : ∀ (x : 𝒜 1) (u : 𝒜 2), h.e3 ⟨x * u, mul_mem' x.property u.property rfl⟩ =
      h.donnees.act x u := by
    intro x u; ext t; simp [mul_assoc]
  rcases ha with ⟨x, rfl⟩ | ⟨u, rfl⟩ | ⟨y, rfl⟩ | ⟨c, rfl⟩ <;>
  rcases hb with ⟨x', rfl⟩ | ⟨u', rfl⟩ | ⟨y', rfl⟩ | ⟨c', rfl⟩
  · rw [coord_deg1, coord_deg1, ← h.coe_donnees_α, coord_deg2]
    simp [DonneesHodgeTilde.mul, deg₁, deg₂]
  · rw [coord_deg1, coord_deg2]
    refine (h.coord_deg3 ⟨(x : A) * u', mul_mem' x.property u'.property rfl⟩).trans ?_
    rw [act_eq]
    simp [DonneesHodgeTilde.mul, deg₁, deg₂, deg₃]
  · rw [coord_deg1, coord_deg3, h.eq_f₄_smul (mul_mem' x.property y'.property rfl), coord_deg4]
    simp [DonneesHodgeTilde.mul, deg₁, deg₃, deg₄]
  · rw [coord_deg1, coord_deg4, z x.property (hε c') (by norm_num)]
    ext <;> simp [DonneesHodgeTilde.mul, deg₁, deg₄]
  · rw [coord_deg2, coord_deg1, h.comm 2 1 _ _ u.property x'.property]
    norm_num
    refine (h.coord_deg3 ⟨(x' : A) * u, mul_mem' x'.property u.property rfl⟩).trans ?_
    rw [act_eq]
    simp [DonneesHodgeTilde.mul, deg₁, deg₂, deg₃]
  · rw [coord_deg2, coord_deg2, h.eq_f₄_smul (mul_mem' u.property u'.property rfl), coord_deg4]
    simp [DonneesHodgeTilde.mul, deg₂, deg₄]
  · rw [coord_deg2, coord_deg3, z u.property y'.property (by norm_num)]
    ext <;> simp [DonneesHodgeTilde.mul, deg₂, deg₃]
  · rw [coord_deg2, coord_deg4, z u.property (hε c') (by norm_num)]
    ext <;> simp [DonneesHodgeTilde.mul, deg₂, deg₄]
  · rw [coord_deg3, coord_deg1, h.comm 3 1 _ _ y.property x'.property,
      h.eq_f₄_smul (mul_mem' x'.property y.property rfl)]
    norm_num
    rw [coord_eps]
    simp [DonneesHodgeTilde.mul, deg₁, deg₃, deg₄]
  · rw [coord_deg3, coord_deg2, z y.property u'.property (by norm_num)]
    ext <;> simp [DonneesHodgeTilde.mul, deg₂, deg₃]
  · rw [coord_deg3, coord_deg3, z y.property y'.property (by norm_num)]
    ext <;> simp [DonneesHodgeTilde.mul, deg₃]
  · rw [coord_deg3, coord_deg4, z y.property (hε c') (by norm_num)]
    ext <;> simp [DonneesHodgeTilde.mul, deg₃, deg₄]
  · rw [coord_deg4, coord_deg1, z (hε c) x'.property (by norm_num)]
    ext <;> simp [DonneesHodgeTilde.mul, deg₁, deg₄]
  · rw [coord_deg4, coord_deg2, z (hε c) u'.property (by norm_num)]
    ext <;> simp [DonneesHodgeTilde.mul, deg₂, deg₄]
  · rw [coord_deg4, coord_deg3, z (hε c) y'.property (by norm_num)]
    ext <;> simp [DonneesHodgeTilde.mul, deg₃, deg₄]
  · rw [coord_deg4, coord_deg4, z (hε c) (hε c') (by norm_num)]
    ext <;> simp [DonneesHodgeTilde.mul, deg₄]

omit [GradedAlgebra 𝒜] in
/-- Every homogeneous element is `algebraMap c`, or in `𝒜¹`, `𝒜²`, `𝒜³`, or `cε`. -/
theorem cas_homogene {i : ℕ} {a : A} (ha : a ∈ 𝒜 i) :
    (∃ c : k, a = algebraMap k A c) ∨ (∃ x : 𝒜 1, a = x) ∨ (∃ u : 𝒜 2, a = u) ∨
      (∃ y : 𝒜 3, a = y) ∨ ∃ c : k, a = c • ε := by
  rcases Nat.lt_or_ge 4 i with hi | hi
  · exact Or.inl ⟨0, by rw [h.nul i hi a ha, map_zero]⟩
  interval_cases i
  · exact Or.inl (h.degre0 a ha)
  · exact Or.inr (Or.inl ⟨⟨a, ha⟩, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨a, ha⟩, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨a, ha⟩, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h.degre4 a ha))))

theorem coord_mul (a b : A) : h.coord (a * b) = h.donnees.mul (h.coord a) (h.coord b) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 generalizing b with
  | zero => rw [zero_mul, map_zero, DonneesHodgeTilde.zero_mul']
  | add a a' iha iha' =>
    rw [add_mul, map_add, iha, iha', map_add, DonneesHodgeTilde.add_mul']
  | homogeneous a =>
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [mul_zero, map_zero, DonneesHodgeTilde.mul_zero']
    | add b b' ihb ihb' =>
      rw [mul_add, map_add, ihb, ihb', map_add, DonneesHodgeTilde.mul_add']
    | homogeneous b =>
      rcases h.cas_homogene a.property with ⟨c, hc⟩ | ha
      · rw [hc, ← Algebra.smul_def, map_smul, coord_algebraMap, DonneesHodgeTilde.mul_deg₀]
      rcases h.cas_homogene b.property with ⟨c, hc⟩ | hb
      · rw [hc, ← Algebra.commutes, ← Algebra.smul_def, map_smul, coord_algebraMap,
          DonneesHodgeTilde.mul_deg₀_right]
      exact h.coord_mul_hom ha hb

end Graduee

end AlgebreHodgeOrdre2

/-- **Page 24, « La connaissance de `V, W, φ, ψ, Q` permet de reconstituer `H*` », the converse
of the issue (A4).** A graded-commutative `k`-algebra `A = ⊕ 𝒜ⁱ` zero above degree `4`, with
`𝒜⁰ = k`, `𝒜⁴ = kε` (`ε ≠ 0`), `𝒜¹` finite-dimensional, `x² = 0` on `𝒜¹`, `𝒜¹ × 𝒜³ → 𝒜⁴`
non-degenerate on both sides and `ξ ∈ 𝒜²` with `ξ² = ε`, comes from Hodge data: there are data
`(W̃ = 𝒜², Q̃, α, ξ)` and a linear isomorphism `A ≅ k ⊕ 𝒜¹ ⊕ 𝒜² ⊕ (𝒜¹)ˇ ⊕ kε`, multiplicative
for the product of the data, respecting the degrees and sending `ξ` to `ξ`, `ε` to `ε`. -/
@[montpellier "16, 24"]
theorem reciproque {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] [FiniteDimensional k (𝒜 1)]
    {ε ξ : A} (h : AlgebreHodgeOrdre2 𝒜 ε ξ) :
    ∃ (D : DonneesHodgeTilde k (𝒜 1) (𝒜 2)) (e : A ≃ₗ[k] AlgHodgeTilde k (𝒜 1) (𝒜 2)),
      (D.ξ : A) = ξ ∧ (∀ a b, e (a * b) = D.mul (e a) (e b)) ∧
      (∀ c, e (algebraMap k A c) = deg₀ c) ∧ (∀ x : 𝒜 1, e x = deg₁ x) ∧
      (∀ u : 𝒜 2, e u = deg₂ u) ∧ (∀ y : 𝒜 3, ∃ f, e y = deg₃ f) ∧ e ε = deg₄ 1 ∧
      ∀ x y : 𝒜 1, (D.α x y : A) = x * y := by
  refine ⟨h.donnees, LinearEquiv.ofBijective h.coord ⟨h.coord_injective, h.coord_surjective⟩,
    rfl, h.coord_mul, h.coord_algebraMap, h.coord_deg1, h.coord_deg2,
    fun y => ⟨_, h.coord_deg3 y⟩, h.coord_eps, fun _ _ => rfl⟩

/-- In the converse, `χ` is alternating: the law of the data is associative, being that of `A`. -/
theorem reciproque_chiAlterne {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜]
    [FiniteDimensional k (𝒜 1)] {ε ξ : A} (h : AlgebreHodgeOrdre2 𝒜 ε ξ) :
    h.donnees.ChiAlterne := by
  rw [← DonneesHodgeTilde.assoc_iff_chiAlterne]
  intro p q r
  obtain ⟨a, rfl⟩ := h.coord_surjective p
  obtain ⟨b, rfl⟩ := h.coord_surjective q
  obtain ⟨c, rfl⟩ := h.coord_surjective r
  rw [← h.coord_mul, ← h.coord_mul, ← h.coord_mul, ← h.coord_mul, _root_.mul_assoc]

end Reciproque

end Grothendieck.Folder16
