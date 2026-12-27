/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 132, pages 1 to 3: the 2-fibre product of three groups

Page 1 compares, for `f : X → S` and `g : Y → S`, the fundamental groupoid of `X ×_S Y` with the
2-fibre product of the fundamental groupoids. In the connected case this is the 2-fibre product
`P` of `Cat G → Cat Σ ← Cat H`, for two group homomorphisms `f : G → Σ` and `g : H → Σ`; here
`Cat G` is the groupoid with one object and group `G`. This file has the description of `P`, which
is algebraic. The comparison with topological spaces is not treated.

## Main results

* `P f g`: the 2-fibre product, with the `CategoricalPullback` of Mathlib; `homEquiv`: a morphism
  `σ → σ'` is a pair `(γ, η)` with `g(η) σ = σ' f(γ)`;
* `isoClassesEquiv`: the classes of isomorphism of `P` are the double cosets `H \ Σ / G`;
* `autEquiv`: the group of the automorphisms of `σ` is the stabiliser of `σ` in `G × H`;
* `ker_stabSnd`, `range_stabSnd`, `orbit_eq_iff`: page 3, for `σ = 1`, the exact sequence
  `1 → Ker f → π₁(P) → H → Σ/G → π₀(P) → 1`;
* `fibreIsoClassesEquiv`, `fibreAutEquiv`: page 3, the category `Φ`, with the classes `Σ/G` and the
  groups `Ker f`.
-/

@[expose] public section

namespace Grothendieck.Folder132

open CategoryTheory Limits

variable {G H S : Type*} [Group G] [Group H] [Group S] (f : G →* S) (g : H →* S)

/-- P. 1: the 2-fibre product of `Cat G → Cat Σ ← Cat H`. -/
@[montpellier "132, 1"]
abbrev P : Type _ := CategoricalPullback f.toFunctor g.toFunctor

namespace P

variable {f g}

/-- The element of `Σ` that corresponds to an object of `P`. -/
def val (x : P f g) : S := x.iso.hom

variable (f g) in
/-- The object of `P` that corresponds to an element of `Σ`. -/
def of (s : S) : P f g where
  fst := SingleObj.star G
  snd := SingleObj.star H
  iso := ⟨s, s⁻¹, inv_mul_cancel s, mul_inv_cancel s⟩

/-- P. 1: the objects of `P` are the elements of `Σ`. -/
@[montpellier "132, 1"]
def objEquiv : P f g ≃ S where
  toFun := val
  invFun := of f g
  left_inv x := by
    obtain ⟨a, b, i⟩ := x
    have h : (of f g (val ⟨a, b, i⟩)).iso = i := Iso.ext rfl
    exact congrArg (CategoricalPullback.mk a b) h
  right_inv _ := rfl

/-- P. 1: the morphisms `σ → σ'` are the pairs `(γ, η) ∈ G × H` with `g(η) σ = σ' f(γ)`. -/
@[montpellier "132, 1"]
def homEquiv (x y : P f g) : (x ⟶ y) ≃ {a : G × H // g a.2 * x.val = y.val * f a.1} where
  toFun a := ⟨(a.fst, a.snd), a.w.symm⟩
  invFun a := ⟨a.val.1, a.val.2, a.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The composition of the morphisms is the product of the pairs. -/
theorem homEquiv_comp {x y z : P f g} (a : x ⟶ y) (b : y ⟶ z) :
    (homEquiv x z (a ≫ b)).val = (homEquiv y z b).val * (homEquiv x y a).val := rfl

/-- Two objects of `P` are isomorphic if and only if they have the same double coset. -/
theorem nonempty_iso_iff (x y : P f g) :
    Nonempty (x ≅ y) ↔ ∃ (η : H) (γ : G), y.val = g η * x.val * f γ := by
  constructor
  · rintro ⟨i⟩
    obtain ⟨⟨γ, η⟩, h⟩ := homEquiv x y i.hom
    exact ⟨η, γ⁻¹, by rw [h, map_inv, mul_inv_cancel_right]⟩
  · rintro ⟨η, γ, h⟩
    have h1 : g η * x.val = y.val * f γ⁻¹ := by rw [h, map_inv, mul_inv_cancel_right]
    have h2 : g η⁻¹ * y.val = x.val * f γ := by rw [h, map_inv]; group
    refine ⟨⟨(homEquiv x y).symm ⟨(γ⁻¹, η), h1⟩, (homEquiv y x).symm ⟨(γ, η⁻¹), h2⟩, ?_, ?_⟩⟩
    · exact CategoricalPullback.hom_ext (mul_inv_cancel γ) (inv_mul_cancel η)
    · exact CategoricalPullback.hom_ext (inv_mul_cancel γ) (mul_inv_cancel η)

variable (f g) in
/-- Pp. 1 and 2: the classes of isomorphism of `P` are the double cosets `H \ Σ / G`. -/
@[montpellier "132, 1"]
def isoClassesEquiv : Quotient (isIsomorphicSetoid (P f g)) ≃
    DoubleCoset.Quotient (g.range : Set S) (f.range : Set S) :=
  Quotient.congr objEquiv fun x y => by
    refine (nonempty_iso_iff x y).trans (Iff.trans ?_ DoubleCoset.rel_iff.symm)
    constructor
    · rintro ⟨η, γ, h⟩
      exact ⟨_, ⟨η, rfl⟩, _, ⟨γ, rfl⟩, h⟩
    · rintro ⟨_, ⟨η, rfl⟩, _, ⟨γ, rfl⟩, h⟩
      exact ⟨η, γ, h⟩

variable (f g) in
/-- P. 1: the stabiliser of `σ ∈ Σ` in `G × H`, which acts by `(γ, η) · σ = g(η) σ f(γ)⁻¹`. -/
@[montpellier "132, 1"]
def stab (s : S) : Subgroup (G × H) where
  carrier := {a | g a.2 * s * (f a.1)⁻¹ = s}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change g (a.2 * b.2) * s * (f (a.1 * b.1))⁻¹ = s
    calc _ = g a.2 * (g b.2 * s * (f b.1)⁻¹) * (f a.1)⁻¹ := by
          rw [map_mul, map_mul]
          group
      _ = s := by rw [show g b.2 * s * (f b.1)⁻¹ = s from hb, show g a.2 * s * _ = s from ha]
  inv_mem' {a} ha := by
    change g a.2⁻¹ * s * (f a.1⁻¹)⁻¹ = s
    have h : g a.2 * s * (f a.1)⁻¹ = s := ha
    rw [map_inv, map_inv, inv_inv]
    nth_rw 1 [← h]
    group

theorem mem_stab {s : S} {a : G × H} : a ∈ stab f g s ↔ g a.2 * s = s * f a.1 :=
  mul_inv_eq_iff_eq_mul

/-- P. 1: the group of the automorphisms of the object `σ` of `P` is the stabiliser of `σ`. -/
@[montpellier "132, 1"]
def autEquiv (x : P f g) : Aut x ≃* stab f g x.val where
  toFun a := ⟨(homEquiv x x a.asIso.hom).val,
    mem_stab.2 (homEquiv x x a.asIso.hom).property⟩
  invFun a := ⟨
    { hom := (homEquiv x x).symm ⟨a.val, mem_stab.1 a.property⟩
      inv := (homEquiv x x).symm ⟨a.val⁻¹, mem_stab.1 (inv_mem a.property)⟩
      hom_inv_id := CategoricalPullback.hom_ext (inv_mul_cancel a.val.1) (inv_mul_cancel a.val.2)
      inv_hom_id :=
        CategoricalPullback.hom_ext (mul_inv_cancel a.val.1) (mul_inv_cancel a.val.2) }⟩
  left_inv _ := Aut.ext (Iso.ext rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-! ### The exact sequence of page 3 -/

/-- P. 3: for `σ = 1`, the group `π₁(P)` is the fibre product `{(γ, η) | f(γ) = g(η)}`. -/
@[montpellier "132, 3"]
theorem mem_stab_one {a : G × H} : a ∈ stab f g 1 ↔ f a.1 = g a.2 := by
  rw [mem_stab, mul_one, one_mul, eq_comm]

variable (f g) in
/-- The projection of `π₁(P)` to `H`. -/
def stabSnd : stab f g 1 →* H := (MonoidHom.snd G H).comp (stab f g 1).subtype

variable (f g) in
/-- P. 3: the kernel of `π₁(P) → H` is `Ker f`. -/
@[montpellier "132, 3"]
def ker_stabSnd : f.ker ≃* (stabSnd f g).ker where
  toFun a := ⟨⟨(a.val, 1), mem_stab_one.2 (a.property.trans (map_one g).symm)⟩, rfl⟩
  invFun a := ⟨a.val.val.1, by
    have h1 : f a.val.val.1 = g a.val.val.2 := mem_stab_one.1 a.val.property
    have h2 : a.val.val.2 = 1 := a.property
    rw [MonoidHom.mem_ker, h1, h2, map_one]⟩
  left_inv _ := rfl
  right_inv a := Subtype.ext (Subtype.ext (Prod.ext rfl (Eq.symm a.property)))
  map_mul' _ _ := Subtype.ext (Subtype.ext (Prod.ext rfl (one_mul 1).symm))

variable (f g) in
/-- P. 3: the image of `π₁(P) → H` is the inverse image of `Im f`: with `ker_stabSnd`, `π₁(P)` is an
extension of this group by `Ker f`. These are the elements of `H` that fix the class of `1` in
`Σ/G`. -/
@[montpellier "132, 3"]
theorem range_stabSnd : (stabSnd f g).range = f.range.comap g := by
  ext η
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.val.1, mem_stab_one.1 a.property⟩
  · rintro ⟨γ, h⟩
    exact ⟨⟨(γ, η), mem_stab_one.2 h⟩, rfl⟩

/-- P. 3: two elements of `Σ/G` have the same image in `π₀(P)` if and only if they are in the same
orbit of `H`. Every class of `π₀(P)` is an image, since the objects of `P` are the elements of
`Σ`. -/
@[montpellier "132, 3"]
theorem orbit_eq_iff (s t : S) : Nonempty (of f g s ≅ of f g t) ↔
    ∃ η : H, (t : S ⧸ f.range) = (g η * s : S) := by
  rw [nonempty_iso_iff]
  refine exists_congr fun η => ?_
  rw [eq_comm, QuotientGroup.eq]
  constructor
  · rintro ⟨γ, h⟩
    exact ⟨γ, eq_inv_mul_iff_mul_eq.2 h.symm⟩
  · rintro ⟨γ, h⟩
    exact ⟨γ, (eq_inv_mul_iff_mul_eq.1 h).symm⟩

/-! ### The category `Φ` -/

variable (f) in
/-- P. 3: the category `Φ` of the elements of `Σ`, in which a morphism `σ → σ'` is an element `γ` of
`G` with `σ = σ' f(γ)`: the case where `H` is trivial. -/
@[montpellier "132, 3"]
abbrev Fibre : Type _ := P f (1 : Unit →* S)

/-- P. 3: the morphisms of `Φ`. -/
@[montpellier "132, 3"]
def fibreHomEquiv (x y : Fibre f) : (x ⟶ y) ≃ {γ : G // x.val = y.val * f γ} where
  toFun a := ⟨a.fst, (one_mul x.val).symm.trans (homEquiv x y a).property⟩
  invFun a := (homEquiv x y).symm ⟨(a.val, ()), (one_mul x.val).trans a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (f) in
/-- P. 3: the classes of isomorphism of `Φ` are the elements of `Σ/G`. -/
@[montpellier "132, 3"]
def fibreIsoClassesEquiv : Quotient (isIsomorphicSetoid (Fibre f)) ≃ S ⧸ f.range :=
  Quotient.congr objEquiv fun x y => by
    refine (nonempty_iso_iff x y).trans (Iff.trans ?_ QuotientGroup.leftRel_apply.symm)
    constructor
    · rintro ⟨_, γ, h⟩
      refine ⟨γ, eq_inv_mul_iff_mul_eq.2 (Eq.trans ?_ h.symm)⟩
      exact congrArg (· * f γ) (one_mul x.val).symm
    · rintro ⟨γ, h⟩
      exact ⟨(), γ, ((eq_inv_mul_iff_mul_eq.1 h).symm).trans
        (congrArg (· * f γ) (one_mul x.val).symm)⟩

/-- P. 3: the groups of automorphisms of `Φ` are all isomorphic to `Ker f`. -/
@[montpellier "132, 3"]
def fibreAutEquiv (x : Fibre f) : Aut x ≃* f.ker :=
  (autEquiv x).trans
    { toFun := fun a => ⟨a.val.1, by
        have h : 1 * x.val = x.val * f a.val.1 := mem_stab.1 a.property
        rwa [one_mul, left_eq_mul] at h⟩
      invFun := fun a => ⟨(a.val, ()), mem_stab.2 (by
        rw [show f a.val = 1 from a.property, mul_one]
        exact one_mul x.val)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

end P

end Grothendieck.Folder132
