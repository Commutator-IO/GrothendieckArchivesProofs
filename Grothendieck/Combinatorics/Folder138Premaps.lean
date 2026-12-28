/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Grothendieck.Attr

/-!
# Folder 138, pages 97, 98 and 105: pre-maps and `𝒞₀`-pinned maps

An oriented map is a set of darts with a permutation `s`, whose cycles are the vertices, and an
involution `a`, whose cycles are the edges; the faces are the cycles of `s * a`. The page attaches
to it its *pre-map*: the three sets of vertices, edges, faces, with their degrees.

* P. 97: the functor « pre-map » is conservative: `bijective_of_premap`.
* P. 98: the condition on the degrees: `sum_degrees`.
* Pp. 97, 98: the functor is not faithful on isomorphisms, and the category of `𝒞₀`-pinned oriented
  maps is not rigid: `p98_rigid_fails` (a map with one vertex, two edges and one face on the torus).
* P. 98: the number of classes of `𝒞₀`-pinned maps is not the number of maps multiplied by the order
  of the group of the pre-map: `p98_count_fails`, for the star with three branches, for which the
  count is `2`, as p. 103 says, and not `6`. One has to divide by the order of the image of the
  automorphisms of the map.
* P. 105: the two maps (I), (II) with one face and degrees `3, 2, 1`: `tree_I`, `tree_II`. Up to
  isomorphism there are three, (I), its mirror image and (II): `tree_classification`,
  `tree_distinct`.

The coverings in families and the schemes `M_{C₀}` of pp. 99 to 102 are not treated.

## References

* A. Grothendieck, folder 138, transcriptions `transcripts/138/batch-05.fr.tex`,
  `batch-06.fr.tex`. The facsimile was read for pp. 97, 98, 103, 105.
-/

@[expose] public section

namespace Grothendieck.Folder138.Premap

open Equiv

section Conservative

variable {α β : Type*}

/-- A map compatible with two permutations sends the cycle of `x` onto the cycle of its image. -/
theorem image_cycle {s : Perm α} {s' : Perm β} {f : α → β} (h : ∀ x, f (s x) = s' (f x)) (x : α) :
    f '' {y | s.SameCycle x y} = {y | s'.SameCycle (f x) y} := by
  have hz : ∀ (k : ℤ) y, f ((s ^ k) y) = (s' ^ k) (f y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, ih, h]
    | pred k ih =>
      intro y
      rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, ih]
      congr 1
      apply s'.injective
      rw [← h, ← Perm.mul_apply, ← Perm.mul_apply, mul_inv_cancel, mul_inv_cancel]; rfl
  ext y
  constructor
  · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, (hz k x).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(s ^ k) x, ⟨k, rfl⟩, hz k x⟩

/-- P. 97: the functor « pre-map » is conservative. It is enough to look at the vertices: a morphism
of maps which is a bijection on the vertices and preserves their degrees, supposed finite as on the
page, is a bijection on the darts, so an isomorphism. -/
@[montpellier "138, 97"]
theorem bijective_of_premap {s : Perm α} {s' : Perm β} {f : α → β}
    (h : ∀ x, f (s x) = s' (f x)) (hinj : ∀ x y, s'.SameCycle (f x) (f y) → s.SameCycle x y)
    (hsurj : ∀ y, ∃ x, s'.SameCycle (f x) y) (hfin : ∀ x, {y | s.SameCycle x y}.Finite)
    (hdeg : ∀ x, {y | s'.SameCycle (f x) y}.ncard = {y | s.SameCycle x y}.ncard) :
    Function.Bijective f := by
  constructor
  · intro x y hxy
    have h1 : s.SameCycle x y := hinj x y (by rw [hxy])
    have h2 : Set.InjOn f {y | s.SameCycle x y} :=
      Set.injOn_of_ncard_image_eq (by rw [image_cycle h, hdeg]) (hfin x)
    exact h2 (Perm.SameCycle.refl s x) h1 hxy
  · intro y
    obtain ⟨x, hx⟩ := hsurj y
    have : y ∈ f '' {y | s.SameCycle x y} := by rw [image_cycle h]; exact hx
    obtain ⟨z, -, rfl⟩ := this
    exact ⟨z, rfl⟩

/-- P. 98: the sum of the degrees of the vertices is the number of darts; the same holds for the
edges and for the faces, so the three sums are equal. Here `v` sends a dart to its vertex. -/
@[montpellier "138, 98"]
theorem sum_degrees {S : Type*} [Fintype α] [Fintype S] [DecidableEq S] (v : α → S) :
    ∑ x : S, (Finset.univ.filter fun d => v d = x).card = Fintype.card α :=
  (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm

end Conservative

section Rigid

/-- Pp. 97, 98: the category of `𝒞₀`-pinned oriented maps is not rigid, and « pre-map » is not
faithful on isomorphisms: there is a connected oriented map, with four darts, one vertex, two edges
and one face, and an automorphism `t ≠ 1` which fixes the vertex, each edge and the face. -/
@[montpellier "138, 98"]
theorem p98_rigid_fails :
    ∃ s a t : Perm (Fin 4), a * a = 1 ∧ (∀ x y, s.SameCycle x y) ∧ t * s = s * t ∧ t * a = a * t ∧
      t ≠ 1 ∧ (∀ x, s.SameCycle x (t x)) ∧ (∀ x, a.SameCycle x (t x)) ∧
      ∀ x, (s * a).SameCycle x (t x) := by
  refine ⟨finRotate 4, finRotate 4 ^ 2, finRotate 4 ^ 2, ?_⟩
  decide +kernel

end Rigid

section Count

/-- P. 97: a map with darts in `D`, `𝒞₀`-pinned by a pre-map with sets `S`, `A`, `F`: the vertices,
edges and faces are identified with `S`, `A`, `F`. -/
@[montpellier "138, 97"]
structure Pinned (D S A F : Type*) where
  /-- The rotation around the vertices. -/
  s : Perm D
  /-- The involution of the edges. -/
  a : Perm D
  a_mul_self : a * a = 1
  /-- The vertex of a dart. -/
  v : D → S
  /-- The edge of a dart. -/
  e : D → A
  /-- The face of a dart. -/
  f : D → F
  v_surj : Function.Surjective v
  e_surj : Function.Surjective e
  f_surj : Function.Surjective f
  v_eq : ∀ x y, v x = v y ↔ s.SameCycle x y
  e_eq : ∀ x y, e x = e y ↔ a.SameCycle x y
  f_eq : ∀ x y, f x = f y ↔ (s * a).SameCycle x y

variable {D S A F : Type*}

/-- P. 97: the isomorphisms of `𝒞₀`-pinned maps are the isomorphisms of maps compatible with the
identifications. -/
@[montpellier "138, 97"]
instance Pinned.setoid : Setoid (Pinned D S A F) where
  r M N := ∃ t : Perm D, t * M.s = N.s * t ∧ t * M.a = N.a * t ∧ (∀ x, N.v (t x) = M.v x) ∧
    (∀ x, N.e (t x) = M.e x) ∧ ∀ x, N.f (t x) = M.f x
  iseqv :=
    { refl := fun M => ⟨1, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      symm := by
        rintro M N ⟨t, h1, h2, h3, h4, h5⟩
        refine ⟨t⁻¹, ?_, ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
        · rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, mul_inv_cancel_right]
        · rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h2, mul_inv_cancel_right]
        · rw [← h3, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        · rw [← h4, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        · rw [← h5, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      trans := by
        rintro M N P ⟨t, h1, h2, h3, h4, h5⟩ ⟨t', h1', h2', h3', h4', h5'⟩
        refine ⟨t' * t, ?_, ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
        · rw [mul_assoc, h1, ← mul_assoc, h1', mul_assoc]
        · rw [mul_assoc, h2, ← mul_assoc, h2', mul_assoc]
        · rw [Perm.mul_apply, h3', h3]
        · rw [Perm.mul_apply, h4', h4]
        · rw [Perm.mul_apply, h5', h5] }

/-- For the pre-map with one vertex, one face and as many edges as darts, a `𝒞₀`-pinned map is a
cyclic permutation of the set of edges. -/
noncomputable def starEquiv [Finite D] :
    Quotient (Pinned.setoid (D := D) (S := Unit) (A := D) (F := Unit)) ≃
      {c : Perm D // Nonempty D ∧ ∀ x y, c.SameCycle x y} := by
  have hbij : ∀ M : Pinned D Unit D Unit, Function.Bijective M.e := fun M =>
    (Finite.surjective_iff_bijective).mp M.e_surj
  have ha : ∀ M : Pinned D Unit D Unit, M.a = 1 := fun M => by
    ext x
    refine (hbij M).injective ?_
    exact (M.e_eq _ _).mpr ⟨-1, by simp⟩
  let E : Pinned D Unit D Unit → Perm D := fun M => Equiv.ofBijective M.e (hbij M)
  refine Equiv.ofBijective (Quotient.lift (fun M => ⟨E M * M.s * (E M)⁻¹,
    ⟨(M.v_surj ()).choose⟩, fun x y => ?_⟩) ?_) ⟨?_, ?_⟩
  · rw [Perm.sameCycle_conj]
    exact (M.v_eq _ _).mp rfl
  · rintro M N ⟨t, h1, -, -, h4, -⟩
    apply Subtype.ext
    have hE : E N * t = E M := by ext x; exact h4 x
    change E M * M.s * (E M)⁻¹ = E N * N.s * (E N)⁻¹
    rw [← hE, mul_assoc (E N), h1]
    group
  · rintro ⟨M⟩ ⟨N⟩ h
    apply Quotient.sound
    have h' : E M * M.s * (E M)⁻¹ = E N * N.s * (E N)⁻¹ := congrArg Subtype.val h
    refine ⟨(E N)⁻¹ * E M, ?_, ?_, fun _ => rfl, fun x => ?_, fun _ => rfl⟩
    · have : E M * M.s = E N * N.s * (E N)⁻¹ * E M := by rw [← h', inv_mul_cancel_right]
      rw [mul_assoc, this]
      group
    · rw [ha M, ha N, mul_one, one_mul]
    · exact (E N).apply_symm_apply (M.e x)
  · rintro ⟨c, ⟨d⟩, hc⟩
    let M : Pinned D Unit D Unit := ⟨c, 1, one_mul 1, fun _ => (), id, fun _ => (),
      fun _ => ⟨d, rfl⟩, Function.surjective_id, fun _ => ⟨d, rfl⟩,
      fun x y => iff_of_true rfl (hc x y), fun x y => Perm.sameCycle_one.symm,
      fun x y => iff_of_true rfl (by rw [mul_one]; exact hc x y)⟩
    refine ⟨Quotient.mk _ M, Subtype.ext ?_⟩
    have hE : E M = 1 := by ext x; rfl
    change E M * c * (E M)⁻¹ = c
    rw [hE, one_mul, inv_one, mul_one]

/-- P. 98: the formula « number of classes of maps of the given type, times the order of the group
of the pre-map » fails for the star with three branches: there is one map of this type
(`star_unique`), the group of the pre-map is the group of permutations of the three edges, of order
`6`, and there are `2` classes of `𝒞₀`-pinned maps. On p. 103, (3*), the page itself finds `2`. -/
@[montpellier "138, 98"]
theorem p98_count_fails :
    Nat.card (Quotient (Pinned.setoid (D := Fin 3) (S := Unit) (A := Fin 3) (F := Unit))) = 2 ∧
      Nat.card (Perm (Fin 3)) = 6 := by
  constructor
  · rw [Nat.card_congr starEquiv]
    have : ∀ c : Perm (Fin 3), (Nonempty (Fin 3) ∧ ∀ x y, c.SameCycle x y) ↔
        c = finRotate 3 ∨ c = (finRotate 3)⁻¹ := by
      intro c
      rw [and_iff_right ⟨0⟩]
      revert c
      decide +kernel
    rw [Nat.card_congr (Equiv.subtypeEquivRight this), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    decide +kernel
  · rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl

/-- P. 98: the star with three branches is, up to isomorphism, the only oriented map with one vertex
and three edges, each with one dart. -/
@[montpellier "138, 98"]
theorem star_unique (s s' : Perm (Fin 3)) (hs : ∀ x y, s.SameCycle x y)
    (hs' : ∀ x y, s'.SameCycle x y) : ∃ t : Perm (Fin 3), t * s = s' * t := by
  revert s s'
  decide +kernel

end Count

section Trees

/-- The rotation around the vertices of the two maps of p. 105: the darts `r₁, …, r₆` are
`0, …, 5`. -/
@[montpellier "138, 105"]
def treeS : Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 3 4

/-- The involution of the map (I) of p. 105. -/
@[montpellier "138, 105"]
def treeI : Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 2 5

/-- The involution of the map (II) of p. 105. -/
@[montpellier "138, 105"]
def treeII : Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 4 5

/-- The involution of the mirror image of (I), with the same rotation. -/
def treeI' : Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 1 5

/-- P. 105: the tables of (I): the values of `ρ_s`, `σ` and of `ρ_f = ρ_s⁻¹σ`, which is a cycle of
length `6`. -/
@[montpellier "138, 105"]
theorem tree_I :
    (treeS 0 = 1 ∧ treeS 1 = 2 ∧ treeS 2 = 0 ∧ treeS 3 = 4 ∧ treeS 4 = 3 ∧ treeS 5 = 5) ∧
    (treeI 0 = 3 ∧ treeI 1 = 1 ∧ treeI 2 = 5 ∧ treeI 4 = 4) ∧
    ((treeS⁻¹ * treeI) 0 = 4 ∧ (treeS⁻¹ * treeI) 4 = 3 ∧ (treeS⁻¹ * treeI) 3 = 2 ∧
      (treeS⁻¹ * treeI) 2 = 5 ∧ (treeS⁻¹ * treeI) 5 = 1 ∧ (treeS⁻¹ * treeI) 1 = 0) := by
  decide

/-- P. 105: the tables of (II), with the same `ρ_s`. -/
@[montpellier "138, 105"]
theorem tree_II :
    (treeII 0 = 3 ∧ treeII 1 = 1 ∧ treeII 2 = 2 ∧ treeII 4 = 5) ∧
    ((treeS⁻¹ * treeII) 0 = 4 ∧ (treeS⁻¹ * treeII) 4 = 5 ∧ (treeS⁻¹ * treeII) 5 = 3 ∧
      (treeS⁻¹ * treeII) 3 = 2 ∧ (treeS⁻¹ * treeII) 2 = 1 ∧ (treeS⁻¹ * treeII) 1 = 0) := by
  decide

/-- P. 105: every map with one face, vertices of degrees `3, 2, 1` and two edges with two darts is
isomorphic to (I), to its mirror image, or to (II). The rotation is fixed, which one can always
assume, and the isomorphism commutes with it. The page draws (I) and (II). -/
@[montpellier "138, 105"]
theorem tree_classification (a : Perm (Fin 6)) (h1 : a * a = 1)
    (h2 : (Finset.univ.filter fun x => a x = x).card = 2)
    (h3 : ∀ x, ∃ k : Fin 6, ((treeS⁻¹ * a) ^ (k : ℕ)) 0 = x) :
    ∃ (i : Fin 3) (j : Fin 2),
      let t := treeS ^ (4 * i.val) * (Equiv.swap 3 4) ^ j.val
      t * treeS = treeS * t ∧
        (t * a = treeI * t ∨ t * a = treeI' * t ∨ t * a = treeII * t) := by
  revert a
  decide +kernel

/-- P. 105: (I), its mirror image and (II) are pairwise not isomorphic; the inverse rotation with
the involution of (I) is isomorphic to `treeI'`, and (II) is isomorphic to its mirror image. So
there are three maps, as many as the degree of the equation in `c` of `Folder138Belyi`. -/
@[montpellier "138, 105"]
theorem tree_distinct :
    (∀ t : Perm (Fin 6), t * treeS = treeS * t →
      t * treeI ≠ treeI' * t ∧ t * treeI ≠ treeII * t ∧ t * treeI' ≠ treeII * t) ∧
    (∃ t : Perm (Fin 6), t * treeS⁻¹ = treeS * t ∧ t * treeI = treeI' * t) ∧
    ∃ t : Perm (Fin 6), t * treeS⁻¹ = treeS * t ∧ t * treeII = treeII * t := by
  refine ⟨by decide +kernel, ⟨Equiv.swap 1 2, by decide, by decide⟩,
    ⟨Equiv.swap 1 2, by decide, by decide⟩⟩

end Trees

end Grothendieck.Folder138.Premap
