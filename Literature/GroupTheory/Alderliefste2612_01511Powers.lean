/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# Alderliefste, hexagon:2612.01511: powers with exponents in a topological ring

Tools for `Alderliefste2612_01511ClassTwo`, the check of Theorem 2 of *The integral Galois pieces of
Grothendieck's signed modular filtration have the ranks of the Deligne–Ihara Lie algebra*
(AI-produced research programme; not checked by a human), hexagon:2612.01511, version 1.

The paper computes with powers `g ^ a` of the elements of a profinite group, `a ∈ Ẑ`. `Powers A G`
is the datum of such powers for a topological ring `A` in which `ℤ` is dense and a topological group
`G`. For `A = Ẑ` and a profinite group it exists (`Alderliefste2612_01511Profinite`); it exists also
for `A = ℤ` and a discrete group. An identity that is closed in the exponents holds as soon as it
holds for integers (`Powers.ind`); the rules of calculation follow. Nothing here is specific to the
paper.
-/

@[expose] public section

namespace Literature.Alderliefste2612_01511

variable (A : Type*) [CommRing A] [TopologicalSpace A]
  (G : Type*) [Group G] [TopologicalSpace G]

/-- Powers with exponents in `A`: a continuous extension to `A`, in which `ℤ` is dense, of the maps
`n ↦ g ^ n`. -/
structure Powers where
  /-- `ℤ` is dense in `A` -/
  dense : DenseRange (Int.cast : ℤ → A)
  /-- the power `g ^ a` -/
  pow : G → A → G
  /-- `a ↦ g ^ a` is continuous -/
  continuous_pow : ∀ g, Continuous (pow g)
  /-- on integers it is the usual power -/
  pow_intCast : ∀ g (n : ℤ), pow g n = g ^ n

namespace Powers

variable {A G} (P : Powers A G)

include P in
/-- A closed condition on `a ∈ A` holds if it holds for the integers. -/
lemma ind {p : A → Prop} (hp : IsClosed {a | p a}) (h : ∀ n : ℤ, p n) (a : A) : p a := by
  have h1 : closure (Set.range (Int.cast : ℤ → A)) ⊆ {a | p a} :=
    closure_minimal (by rintro _ ⟨n, rfl⟩; exact h n) hp
  exact h1 (P.dense a)

lemma pow_zero (g : G) : P.pow g 0 = 1 := by simpa using P.pow_intCast g 0

lemma pow_one (g : G) : P.pow g 1 = g := by simpa using P.pow_intCast g 1

lemma pow_two (g : G) : P.pow g 2 = g * g := by simpa [sq] using P.pow_intCast g 2

/-- A continuous homomorphism respects the powers. -/
lemma map_pow {H : Type*} [Group H] [TopologicalSpace H] [T2Space H] (Q : Powers A H)
    (u : G →* H) (hu : Continuous u) (g : G) (a : A) : u (P.pow g a) = Q.pow (u g) a :=
  P.ind (p := fun a => u (P.pow g a) = Q.pow (u g) a)
    (isClosed_eq (hu.comp (P.continuous_pow g)) (Q.continuous_pow _))
    (fun n => by rw [P.pow_intCast, Q.pow_intCast, map_zpow]) a

variable [IsTopologicalRing A] [T2Space G]

variable [IsTopologicalGroup G]

lemma pow_add (g : G) (a b : A) : P.pow g (a + b) = P.pow g a * P.pow g b := by
  refine P.ind (p := fun a => P.pow g (a + b) = P.pow g a * P.pow g b) (isClosed_eq
    ((P.continuous_pow g).comp (continuous_id.add continuous_const))
    ((P.continuous_pow g).mul continuous_const)) (fun n => ?_) a
  refine P.ind (p := fun b => P.pow g (n + b) = P.pow g n * P.pow g b) (isClosed_eq
    ((P.continuous_pow g).comp (continuous_const.add continuous_id))
    (continuous_const.mul (P.continuous_pow g))) (fun m => ?_) b
  rw [← Int.cast_add, P.pow_intCast, P.pow_intCast, P.pow_intCast, zpow_add]

lemma pow_neg (g : G) (a : A) : P.pow g (-a) = (P.pow g a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← P.pow_add, neg_add_cancel, P.pow_zero])

lemma pow_sub (g : G) (a b : A) : P.pow g (a - b) = P.pow g a * (P.pow g b)⁻¹ := by
  rw [sub_eq_add_neg, P.pow_add, P.pow_neg]

lemma commute_pow_pow (g : G) (a b : A) : Commute (P.pow g a) (P.pow g b) := by
  rw [Commute, SemiconjBy, ← P.pow_add, ← P.pow_add, add_comm]

omit [IsTopologicalRing A] in
/-- Conjugation respects the powers. -/
lemma conj_pow (h g : G) (a : A) : h * P.pow g a * h⁻¹ = P.pow (h * g * h⁻¹) a :=
  P.map_pow P (MulAut.conj h).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const) g a

omit [IsTopologicalRing A] in
lemma mul_pow_eq {h g g' : G} (hc : h * g = g' * h) (a : A) :
    h * P.pow g a = P.pow g' a * h := by
  rw [← mul_inv_eq_iff_eq_mul, P.conj_pow, hc, mul_inv_cancel_right]

omit [IsTopologicalRing A] in
lemma commute_pow_right {h g : G} (hc : Commute h g) (a : A) : Commute h (P.pow g a) :=
  P.mul_pow_eq hc a

omit [IsTopologicalRing A] in
lemma commute_pow {h g : G} (hc : Commute h g) (a b : A) : Commute (P.pow h a) (P.pow g b) :=
  P.commute_pow_right (P.commute_pow_right hc.symm a).symm b

omit [IsTopologicalRing A] in
lemma mul_pow {g h : G} (hc : Commute g h) (a : A) :
    P.pow (g * h) a = P.pow g a * P.pow h a :=
  P.ind (p := fun a => P.pow (g * h) a = P.pow g a * P.pow h a)
    (isClosed_eq (P.continuous_pow _) ((P.continuous_pow g).mul (P.continuous_pow h)))
    (fun n => by rw [P.pow_intCast, P.pow_intCast, P.pow_intCast, hc.mul_zpow]) a

lemma pow_mul (g : G) (a b : A) : P.pow g (a * b) = P.pow (P.pow g a) b := by
  refine P.ind (p := fun b => P.pow g (a * b) = P.pow (P.pow g a) b) (isClosed_eq
    ((P.continuous_pow g).comp (continuous_const.mul continuous_id)) (P.continuous_pow _))
    (fun n => ?_) b
  refine P.ind (p := fun a => P.pow g (a * n) = P.pow (P.pow g a) n) (isClosed_eq
    ((P.continuous_pow g).comp (continuous_id.mul continuous_const)) ?_) (fun m => ?_) a
  · simp only [P.pow_intCast]
    exact (P.continuous_pow g).zpow n
  · rw [← Int.cast_mul, P.pow_intCast, P.pow_intCast, P.pow_intCast, zpow_mul]

lemma inv_pow (g : G) (a : A) : P.pow g⁻¹ a = (P.pow g a)⁻¹ := by
  have h1 := P.pow_mul g (-1) a
  rwa [P.pow_neg, P.pow_one, neg_one_mul, P.pow_neg, eq_comm] at h1

lemma one_pow (a : A) : P.pow 1 a = 1 := by
  have h1 := P.pow_mul 1 0 a
  rwa [P.pow_zero, zero_mul, P.pow_zero, eq_comm] at h1

/-- An element of order two has the same powers of exponents `a` and `a + 2 b`. -/
lemma pow_two_mul {g : G} (hg : g * g = 1) (a : A) : P.pow g (2 * a) = 1 := by
  rw [P.pow_mul, P.pow_two, hg, P.one_pow]

end Powers

end Literature.Alderliefste2612_01511
