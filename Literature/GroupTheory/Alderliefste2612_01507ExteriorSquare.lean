/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.FinCases

/-!
# Alderliefste, hexagon:2612.01507: no lifts of the modular action to the exterior square

*Modular and octahedral lifts on Grothendieck's first Fermat boundary module have maximal central
dimensions nine and seven*, Alderliefste (AI-produced research programme; not checked by a human),
hexagon:2612.01507, version 1 (https://hexagonmath.org/2612.01507v1). It bears on § 51 of *La Longue
Marche à travers la théorie de Galois*.

Let `k = 𝔽₂` and let `V = k⁶/k(1, …, 1)`, with the classes `b₁, …, b₆` permuted by
`ρ = (1 3 6)(2 4 5)` and `σ = (1 3)(2 4)(5 6)`. `V` is written here in the basis
`b₁, b₃, b₄, b₅, b₆`, so that `b₂` is the sum of the five, and `Λ²V` by its ten coordinates in the
corresponding basis.

## Main results

* `not_exists_quadratic`: there is no map `q : V → Λ²V` with `q(v + w) = q(v) + q(w) + v ∧ w`
  compatible with `ρ` and `σ` and with their action on `Λ²V`.
* `not_exists_lifts`: **the first assertion of Theorem 4.1**, for abstract groups. In a central
  extension of `V` by `Λ²V` whose commutator is `v ∧ w`, `ρ` and `σ` do not both lift to
  automorphisms, even separately.

## What is not checked

* The statement for group schemes over `k`, and after extension to a `k`-algebra: only the groups of
  points over `𝔽₂` are treated.
* That the quotient of `Λ²V` by the class `Ω` of dimension nine admits such lifts, the bound seven
  of Theorem 4.2, and the other theorems of the paper.
-/

@[expose] public section

namespace Literature.Alderliefste2612_01507

open scoped commutatorElement

/-- The space `V`, in the basis `b₁, b₃, b₄, b₅, b₆`. -/
abbrev V : Type := Fin 5 → ZMod 2

/-- The exterior square of `V`, in the basis of the `x ∧ y` for `x` before `y` in the basis of
`V`. -/
abbrev W : Type := Fin 10 → ZMod 2

/-- The first index of a basis vector of `W`. -/
def fst : Fin 10 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]

/-- The second index of a basis vector of `W`. -/
def snd : Fin 10 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]

/-- The exterior product. -/
def wedge (v w : V) : W := fun p => v (fst p) * w (snd p) + v (snd p) * w (fst p)

/-- The basis vectors of `V`. -/
def b (i : Fin 5) : V := fun j => if j = i then 1 else 0

/-- The sixth class `b₂`. -/
def b₂ : V := fun _ => 1

/-- The linear map with the given values on the basis. -/
def lin (f : Fin 5 → V) (v : V) : V := fun j =>
  v 0 * f 0 j + v 1 * f 1 j + v 2 * f 2 j + v 3 * f 3 j + v 4 * f 4 j

/-- The action of `ρ`: `b₁ → b₃ → b₆ → b₁` and `b₂ → b₄ → b₅ → b₂`. -/
def rho : V → V := lin ![b 1, b 4, b 3, b₂, b 0]

/-- The action of `σ`, which exchanges `b₁` and `b₃`, `b₂` and `b₄`, `b₅` and `b₆`. -/
def sig : V → V := lin ![b 1, b 0, b₂, b 4, b 3]

lemma rho_b₂ : rho b₂ = b 2 := by decide

lemma sig_b₂ : sig b₂ = b 2 := by decide

lemma rho_add (v w : V) : rho (v + w) = rho v + rho w := by
  ext j
  simp only [rho, lin, Pi.add_apply]
  ring

lemma sig_add (v w : V) : sig (v + w) = sig v + sig w := by
  ext j
  simp only [sig, lin, Pi.add_apply]
  ring

lemma wedge_self (v : V) : wedge v v = 0 := by
  ext p
  simp only [wedge, Pi.zero_apply]
  rw [mul_comm]
  exact CharTwo.add_self_eq_zero _

/-- The basis vectors of `W`. -/
def e (p : Fin 10) : W := wedge (b (fst p)) (b (snd p))

lemma eq_sum (X : W) : X = ∑ p, X p • e p := by
  have h : ∀ p j, e p j = if j = p then 1 else 0 := by decide
  ext j
  simp [Finset.sum_apply, h]

/-- The permutation of the basis of `W` given by `σ ρ`. -/
def tau : Fin 10 → Fin 10 := ![2, 3, 1, 0, 9, 7, 5, 8, 6, 4]

section Core

variable {q : V → W} {Dr Ds : W →ₗ[ZMod 2] W}

/-- The part of the proof on the fixed vectors: a vector of `Λ²V` fixed by `σ ρ` is fixed by
`(ρ σ)²`. -/
lemma fixed (hr : ∀ v w, Dr (wedge v w) = wedge (rho v) (rho w))
    (hs : ∀ v w, Ds (wedge v w) = wedge (sig v) (sig w)) {X : W} (hX : Ds (Dr X) = X) :
    Dr (Ds (Dr (Ds X))) = X := by
  have h1 : ∀ p, Ds (Dr (e p)) = e (tau p) := by
    intro p
    rw [e, hr, hs]
    revert p
    decide
  have h2 : ∀ p, X (tau p) = X p := by
    intro p
    have h3 : Ds (Dr X) = ∑ i, X i • e (tau i) := by
      conv_lhs => rw [eq_sum X]
      simp only [map_sum, map_smul, h1]
    have h4 : ∀ i j, e (tau i) (tau j) = if j = i then 1 else 0 := by decide
    conv_lhs => rw [← hX, h3]
    simp [Finset.sum_apply, h4]
  -- the three orbits
  let o₁ : W := e 0 + e 1 + e 2 + e 3
  let o₂ : W := e 5 + e 6 + e 7 + e 8
  let o₃ : W := e 4 + e 9
  have hX' : X = X 0 • o₁ + X 5 • o₂ + X 4 • o₃ := by
    have a0 : X 2 = X 0 := h2 0
    have a1 : X 1 = X 2 := h2 2
    have a2 : X 3 = X 1 := h2 1
    have a3 : X 7 = X 5 := h2 5
    have a4 : X 8 = X 7 := h2 7
    have a5 : X 6 = X 8 := h2 8
    have a6 : X 9 = X 4 := h2 4
    have k : ∀ j, X j = ![X 0, X 0, X 0, X 0, X 4, X 5, X 5, X 5, X 5, X 4] j := by
      intro j
      fin_cases j
      exacts [rfl, a1.trans a0, a0, a2.trans (a1.trans a0), rfl, rfl, a5.trans (a4.trans a3), a3,
        a4.trans a3, a6]
    generalize X 0 = x at k ⊢
    generalize X 5 = y at k ⊢
    generalize X 4 = z at k ⊢
    ext j
    rw [k j]
    clear k
    revert x y z j
    decide
  have h5 (v w : V) : Dr (Ds (Dr (Ds (wedge v w)))) =
      wedge (rho (sig (rho (sig v)))) (rho (sig (rho (sig w)))) := by rw [hs, hr, hs, hr]
  have g₁ : Dr (Ds (Dr (Ds o₁))) = o₁ := by
    simp only [o₁, e, map_add, h5]
    decide
  have g₂ : Dr (Ds (Dr (Ds o₂))) = o₂ := by
    simp only [o₂, e, map_add, h5]
    decide
  have g₃ : Dr (Ds (Dr (Ds o₃))) = o₃ := by
    simp only [o₃, e, map_add, h5]
    decide
  rw [hX']
  simp only [map_add, map_smul, g₁, g₂, g₃]

/-- **The quadratic obstruction.** No map `q : V → Λ²V` with polarization `v ∧ w` is compatible
with `ρ` and `σ`. -/
theorem not_exists_quadratic (hq : ∀ v w, q (v + w) = q v + q w + wedge v w)
    (hr : ∀ v w, Dr (wedge v w) = wedge (rho v) (rho w))
    (hs : ∀ v w, Ds (wedge v w) = wedge (sig v) (sig w))
    (hqr : ∀ v, Dr (q v) = q (rho v)) (hqs : ∀ v, Ds (q v) = q (sig v)) : False := by
  have h1 : q b₂ = q (b 0) := by
    have h := fixed hr hs (X := q (b 0)) (by
      rw [hqr, hqs, show sig (rho (b 0)) = b 0 by decide])
    rw [hqs, hqr, hqs, hqr, show rho (sig (rho (sig (b 0)))) = b₂ by decide] at h
    exact h
  have h2 : q (b 2) = q (b 1) := by
    have h := congrArg Dr h1
    rwa [hqr, hqr, rho_b₂, show rho (b 0) = b 1 by decide] at h
  have h3 : q (b 3) = q (b 4) := by
    have h := congrArg Dr h2
    rwa [hqr, hqr, show rho (b 2) = b 3 by decide, show rho (b 1) = b 4 by decide] at h
  have h4 : b₂ = b 0 + b 1 + b 2 + b 3 + b 4 := by decide
  rw [h4, hq, hq, hq, hq, h2, h3] at h1
  have h5 (x y z t₁ t₂ t₃ t₄ : W)
      (h : x + y + t₁ + y + t₂ + z + t₃ + z + t₄ = x) : t₁ + t₂ + t₃ + t₄ = 0 := by
    have key : ∀ x y z t₁ t₂ t₃ t₄ : ZMod 2,
        x + y + t₁ + y + t₂ + z + t₃ + z + t₄ = x → t₁ + t₂ + t₃ + t₄ = 0 := by decide
    exact funext fun j => key _ _ _ _ _ _ _ (congrFun h j)
  exact absurd (h5 _ _ _ _ _ _ _ h1) (by decide)

end Core

section Group

variable {G : Type*} [Group G]

/-- A central extension of `V` by `Λ²V`, both written additively, whose commutator is `v ∧ w`. -/
structure IsExteriorExtension (π : G →* Multiplicative V) (ι : Multiplicative W →* G) : Prop where
  surjective : Function.Surjective π
  injective : Function.Injective ι
  exact : ι.range = π.ker
  central : ∀ w g, Commute (ι w) g
  /-- the commutator is the exterior product -/
  commutator : ∀ g h : G, ⁅g, h⁆ =
    ι (Multiplicative.ofAdd (wedge (Multiplicative.toAdd (π g)) (Multiplicative.toAdd (π h))))

variable {π : G →* Multiplicative V} {ι : Multiplicative W →* G}

/-- An automorphism of the extension that lifts an additive map `A` of `V` acts linearly on `Λ²V`,
and its action is that of `Λ²A`. -/
lemma IsExteriorExtension.exists_linear (H : IsExteriorExtension π ι) {A : V → V} (hA : A 0 = 0)
    {α : G →* G} (hα : ∀ g, π (α g) = Multiplicative.ofAdd (A (Multiplicative.toAdd (π g)))) :
    ∃ D : W →ₗ[ZMod 2] W, (∀ w, ι (Multiplicative.ofAdd (D w)) = α (ι (Multiplicative.ofAdd w))) ∧
      ∀ v w, D (wedge v w) = wedge (A v) (A w) := by
  have h1 (w : W) : ∃ w' : W, ι (Multiplicative.ofAdd w') = α (ι (Multiplicative.ofAdd w)) := by
    have h2 : π (ι (Multiplicative.ofAdd w)) = 1 :=
      MonoidHom.mem_ker.1 (H.exact ▸ ⟨_, rfl⟩)
    have h3 : α (ι (Multiplicative.ofAdd w)) ∈ ι.range := by
      rw [H.exact, MonoidHom.mem_ker, hα, h2]
      exact congrArg Multiplicative.ofAdd hA
    obtain ⟨w', hw'⟩ := h3
    exact ⟨Multiplicative.toAdd w', hw'⟩
  choose D hD using h1
  have inj {x y : W} (h : ι (Multiplicative.ofAdd x) = ι (Multiplicative.ofAdd y)) : x = y :=
    Multiplicative.ofAdd.injective (H.injective h)
  let D' : W →+ W := AddMonoidHom.mk' D fun x y => inj (by
    rw [hD, ofAdd_add, ofAdd_add, map_mul, map_mul, map_mul, hD, hD])
  refine ⟨D'.toZModLinearMap 2, hD, fun v w => inj ?_⟩
  obtain ⟨g, hg⟩ := H.surjective (Multiplicative.ofAdd v)
  obtain ⟨h, hh⟩ := H.surjective (Multiplicative.ofAdd w)
  refine (hD _).trans ?_
  have h3 := H.commutator g h
  have h4 := H.commutator (α g) (α h)
  rw [hg, hh, toAdd_ofAdd, toAdd_ofAdd] at h3
  rw [hα, hα, hg, hh, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd] at h4
  rw [← h3, map_commutatorElement, h4]

/-- The square map of the extension. -/
lemma IsExteriorExtension.exists_square (H : IsExteriorExtension π ι) :
    ∃ q : V → W, (∀ g, ι (Multiplicative.ofAdd (q (Multiplicative.toAdd (π g)))) = g ^ 2) ∧
      ∀ v w, q (v + w) = q v + q w + wedge v w := by
  have two (w : W) : w + w = 0 := funext fun j => CharTwo.add_self_eq_zero (w j)
  have h1 (g : G) : ∃ w : W, ι (Multiplicative.ofAdd w) = g ^ 2 := by
    have h3 : g ^ 2 ∈ ι.range := by
      rw [H.exact, MonoidHom.mem_ker, map_pow, sq]
      exact congrArg Multiplicative.ofAdd (funext fun j => CharTwo.add_self_eq_zero _)
    obtain ⟨w', hw'⟩ := h3
    exact ⟨Multiplicative.toAdd w', hw'⟩
  choose Q hQ using h1
  choose s hs using fun v : V => H.surjective (Multiplicative.ofAdd v)
  have inj {x y : W} (h : ι (Multiplicative.ofAdd x) = ι (Multiplicative.ofAdd y)) : x = y :=
    Multiplicative.ofAdd.injective (H.injective h)
  have sq_ι (x : Multiplicative W) : ι x * ι x = 1 := by
    rw [← map_mul]
    exact (congrArg ι (congrArg Multiplicative.ofAdd (two (Multiplicative.toAdd x)))).trans
      (map_one ι)
  have hq (g : G) : ι (Multiplicative.ofAdd (Q (s (Multiplicative.toAdd (π g))))) = g ^ 2 := by
    rw [hQ]
    have h2 : g⁻¹ * s (Multiplicative.toAdd (π g)) ∈ ι.range := by
      rw [H.exact, MonoidHom.mem_ker, map_mul, hs, ofAdd_toAdd, map_inv, inv_mul_cancel]
    obtain ⟨x, hx⟩ := h2
    rw [← mul_inv_cancel_left g (s (Multiplicative.toAdd (π g))), ← hx,
      (H.central x g).symm.mul_pow, sq (ι x), sq_ι, mul_one]
  refine ⟨fun v => Q (s v), hq, fun v w => inj ?_⟩
  have h2 : ι (Multiplicative.ofAdd (Q (s (v + w)))) = (s v * s w) ^ 2 := by
    rw [← hq (s v * s w), map_mul, hs, hs]
    rfl
  have h3 := H.commutator (s v) (s w)
  rw [hs, hs, toAdd_ofAdd, toAdd_ofAdd] at h3
  set c := ι (Multiplicative.ofAdd (wedge v w)) with hc
  have h4 : s w * s v = c * (s v * s w) := by
    have h5 : c * (s w * s v) = s v * s w := by
      rw [← h3, commutatorElement_def]
      group
    rw [← h5, ← mul_assoc c c, sq_ι, one_mul]
  rw [h2, ofAdd_add, ofAdd_add, map_mul, map_mul, hQ, hQ, ← hc]
  have h6 : c * s v = s v * c := H.central _ _
  have h7 (x : G) : c * x = x * c := H.central _ _
  calc (s v * s w) ^ 2 = s v * (s w * s v) * s w := by simp only [sq, mul_assoc]
    _ = s v * (c * (s v * s w)) * s w := by rw [h4]
    _ = s v ^ 2 * s w ^ 2 * c := by
      rw [h7]
      simp only [sq, mul_assoc, h7]

/-- **Theorem 4.1, first assertion, for abstract groups.** In a central extension of `V` by `Λ²V`
with commutator `v ∧ w`, there are no endomorphisms `α` and `β` that lift `ρ` and `σ`. -/
theorem not_exists_lifts (H : IsExteriorExtension π ι) :
    ¬ ∃ α β : G →* G,
      (∀ g, π (α g) = Multiplicative.ofAdd (rho (Multiplicative.toAdd (π g)))) ∧
        ∀ g, π (β g) = Multiplicative.ofAdd (sig (Multiplicative.toAdd (π g))) := by
  rintro ⟨α, β, hα, hβ⟩
  obtain ⟨q, hq, hq'⟩ := H.exists_square
  obtain ⟨Dr, hr, hr'⟩ := H.exists_linear (by decide) hα
  obtain ⟨Ds, hs, hs'⟩ := H.exists_linear (by decide) hβ
  have key {A : V → V} {γ : G →* G} {D : W →ₗ[ZMod 2] W}
      (hγ : ∀ g, π (γ g) = Multiplicative.ofAdd (A (Multiplicative.toAdd (π g))))
      (hD : ∀ w, ι (Multiplicative.ofAdd (D w)) = γ (ι (Multiplicative.ofAdd w))) (v : V) :
      D (q v) = q (A v) := by
    obtain ⟨g, hg⟩ := H.surjective (Multiplicative.ofAdd v)
    refine Multiplicative.ofAdd.injective (H.injective ?_)
    have h1 := hq g
    have h2 := hq (γ g)
    rw [hg, toAdd_ofAdd] at h1
    rw [hγ, hg, toAdd_ofAdd, toAdd_ofAdd] at h2
    rw [hD, h1, h2, map_pow]
  exact not_exists_quadratic hq' hr' hs' (key hα hr) (key hβ hs)

end Group

end Literature.Alderliefste2612_01507
