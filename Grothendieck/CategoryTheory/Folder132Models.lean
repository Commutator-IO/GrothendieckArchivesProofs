/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 132, page 5: functors from groupoids of loops

Page 5 considers functors `φ : D → C`, where `D` is a disjoint sum of copies of `Cat ℤ`, the
groupoid with one object and group `ℤ`, and `C` a connected groupoid. These are the objects of a
`2`-category: a `1`-arrow is a triple `(u, v, α)` with `α : φ' u ≃ v φ`, a `2`-arrow a pair `(λ, μ)`
of arrows `u₁ → u₂` and `v₁ → v₂` that makes a square commute. For `C = Cat G`, `φ` is a family
`(l_i)` of elements of `G`, and the page describes with groups the category of the `1`-arrows
between two such objects. The page is read on the facsimile.

We treat the functors `u`, `v` that come from a bijection `I ≃ I'` and an isomorphism `G ≃ G'`, as
on the page. **That every object, and every `1`-arrow compatible with the orientations, is
equivalent to one of these is not treated**, nor is the meaning of the word « spécial » on the page.

## Main results

* `Square`: the `1`-arrows and the `2`-arrows, a category;
* `Circles`, `loops`: the groupoid `⊔ Cat ℤ` and the functor of a family `(l_i)`;
* `isoEquiv`: the isomorphisms `α` are the families `α(i) ∈ G'` with
  `v(l_i) = α(i) l'_{u(i)} α(i)⁻¹`;
* `homEquiv`: the `2`-arrows are the pairs `(λ, μ)` of `ℤ^I × G'` with `v₂ = int(μ) v₁` and
  `α₂(i)⁻¹ μ α₁(i) = l'_{u(i)}^{λ_i}`, if `u₁ = u₂ = u`; `isEmpty_hom`: there is none otherwise.
-/

@[expose] public section

noncomputable section

namespace Grothendieck.Folder132

open CategoryTheory

/-! ### The arrows -/

section General

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {D : Type u₁} {C : Type u₂} {D' : Type u₃} {C' : Type u₄} [Category.{v₁} D]
  [Category.{v₂} C] [Category.{v₃} D'] [Category.{v₄} C']

/-- P. 5: a `1`-arrow from `φ` to `φ'`, a square of functors commutative up to an isomorphism. The
page takes groupoids, and equivalences for `u` and `v`. -/
@[montpellier "132, 5"]
structure Square (φ : D ⥤ C) (φ' : D' ⥤ C') where
  /-- the functor `u` -/
  u : D ⥤ D'
  /-- the functor `v` -/
  v : C ⥤ C'
  /-- the isomorphism `α` -/
  α : u ⋙ φ' ≅ φ ⋙ v

variable {φ : D ⥤ C} {φ' : D' ⥤ C'}

/-- P. 5: a `2`-arrow, a pair `(λ, μ)` compatible with `α₁` and `α₂`. -/
@[montpellier "132, 5", ext]
structure Square.Hom (m n : Square φ φ') where
  /-- the arrow `λ` -/
  l : m.u ⟶ n.u
  /-- the arrow `μ` -/
  μ : m.v ⟶ n.v
  comm : Functor.whiskerRight l φ' ≫ n.α.hom = m.α.hom ≫ Functor.whiskerLeft φ μ

/-- P. 5: the category of the `1`-arrows from `φ` to `φ'`. -/
@[montpellier "132, 5"]
instance : Category (Square φ φ') where
  Hom := Square.Hom
  id m := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.l ≫ g.l, f.μ ≫ g.μ, by
    rw [Functor.whiskerRight_comp, Category.assoc, g.comm, ← Category.assoc, f.comm,
      Category.assoc, Functor.whiskerLeft_comp]⟩
  id_comp f := Square.Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Square.Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Square.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

end General

/-! ### The models -/

/-- P. 5: the groupoid `⊔ Cat ℤ`, the sum over `I`. -/
@[montpellier "132, 5"]
structure Circles (I : Type*) where
  /-- the index -/
  pt : I

namespace Circles

variable {I : Type*}

/-- There are arrows only from an object to itself, and they are the integers. -/
instance : Groupoid (Circles I) where
  Hom i j := {_n : ℤ // i = j}
  id _ := ⟨0, rfl⟩
  comp f g := ⟨g.val + f.val, f.property.trans g.property⟩
  inv f := ⟨-f.val, f.property.symm⟩
  id_comp _ := Subtype.ext (add_zero _)
  comp_id _ := Subtype.ext (zero_add _)
  assoc _ _ _ := Subtype.ext (add_assoc _ _ _).symm
  inv_comp _ := Subtype.ext (add_neg_cancel _)
  comp_inv _ := Subtype.ext (neg_add_cancel _)

/-- The integer of an arrow. -/
def deg {i j : Circles I} (f : i ⟶ j) : ℤ := Subtype.val f

theorem eq_of_hom {i j : Circles I} (f : i ⟶ j) : i = j := Subtype.property f

theorem hom_ext {i j : Circles I} {f g : i ⟶ j} (h : deg f = deg g) : f = g := Subtype.ext h

theorem deg_comp {i j k : Circles I} (f : i ⟶ j) (g : j ⟶ k) : deg (f ≫ g) = deg g + deg f := rfl

/-- The arrow of an integer. -/
def ofInt (i : Circles I) (n : ℤ) : i ⟶ i := ⟨n, rfl⟩

/-- P. 5: the functor of a map `u : I → I'`. -/
@[montpellier "132, 5"]
def map {I' : Type*} (u : I → I') : Circles I ⥤ Circles I' where
  obj i := ⟨u i.pt⟩
  map f := ⟨deg f, congrArg (fun i => mk (u i.pt)) (eq_of_hom f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Circles

open Circles

variable {I I' : Type*} {G G' : Type*} [Group G] [Group G']

/-- P. 5: the functor `φ : ⊔ Cat ℤ → Cat G` that a family `(l_i)` of elements of `G` defines. -/
@[montpellier "132, 5"]
def loops (l : I → G) : Circles I ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {i _} f := (l i.pt ^ deg f : G)
  map_id i := zpow_zero (l i.pt)
  map_comp {i j k} f g := by
    obtain rfl := eq_of_hom f
    exact zpow_add (l i.pt) (deg g) (deg f)

/-- P. 5: all the functors are of this form. -/
@[montpellier "132, 5"]
theorem exists_loops (φ : Circles I ⥤ SingleObj G) : ∃! l : I → G, loops l = φ := by
  let h (i : Circles I) : Multiplicative ℤ →* G :=
    { toFun n := φ.map (ofInt i n.toAdd)
      map_one' := φ.map_id i
      map_mul' a b := φ.map_comp (ofInt i b.toAdd) (ofInt i a.toAdd) }
  refine ⟨fun i => φ.map (ofInt ⟨i⟩ 1),
    CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_, ?_⟩
  · obtain rfl := eq_of_hom f
    have h1 : (φ.map (ofInt i 1) : G) ^ deg f = φ.map f :=
      (MonoidHom.apply_mint _ (h i) (Multiplicative.ofAdd (deg f))).symm
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact h1
  · rintro l rfl
    exact funext fun i => (zpow_one (l i)).symm

variable {l : I → G} {l' : I' → G'}

/-- P. 5: the isomorphisms `α` between `φ' u` and `v φ` are the families `α(i)` of `G'` with
`v(l_i) = α(i) l'_{u(i)} α(i)⁻¹`. -/
@[montpellier "132, 5"]
def isoEquiv (u : I → I') (v : G →* G') :
    (Circles.map u ⋙ loops l' ≅ loops l ⋙ v.toFunctor) ≃
      {α : I → G' // ∀ i, v (l i) = α i * l' (u i) * (α i)⁻¹} where
  toFun e := ⟨fun i => e.hom.app ⟨i⟩, fun i => by
    have h : (e.hom.app ⟨i⟩ : G') * (l' (u i) ^ (1 : ℤ)) =
        v (l i ^ (1 : ℤ)) * (e.hom.app ⟨i⟩ : G') := e.hom.naturality (ofInt ⟨i⟩ 1)
    rw [zpow_one, zpow_one] at h
    exact eq_mul_inv_of_mul_eq h.symm⟩
  invFun α := NatIso.ofComponents (fun i => asIso (α.val i.pt : SingleObj.star G' ⟶ _))
    fun {i j} f => by
      obtain rfl := eq_of_hom f
      have h : α.val i.pt * (l' (u i.pt) ^ deg f) = v (l i.pt ^ deg f) * α.val i.pt := by
        rw [map_zpow, α.property, conj_zpow, inv_mul_cancel_right]
      exact h
  left_inv _ := Iso.ext (NatTrans.ext (funext fun _ => rfl))
  right_inv _ := rfl

variable (l l') in
/-- P. 5: the data that define a `1`-arrow between two families `(l_i)` and `(l'_i)`. -/
@[montpellier "132, 5"]
structure Datum where
  /-- the bijection `u` -/
  u : I ≃ I'
  /-- the isomorphism `v` -/
  v : G ≃* G'
  /-- the family `α` -/
  α : I → G'
  rel : ∀ i, v (l i) = α i * l' (u i) * (α i)⁻¹

namespace Datum

/-- P. 5: the `1`-arrow of the data `(u, v, α)`. -/
@[montpellier "132, 5"]
def toSquare (m : Datum l l') : Square (loops l) (loops l') where
  u := Circles.map m.u
  v := m.v.toMonoidHom.toFunctor
  α := (isoEquiv m.u m.v.toMonoidHom).symm ⟨m.α, m.rel⟩

/-- P. 5: if `u₁ ≠ u₂`, there is no `2`-arrow. -/
@[montpellier "132, 5"]
theorem isEmpty_hom {m n : Datum l l'} (h : m.u ≠ n.u) : IsEmpty (m.toSquare ⟶ n.toSquare) :=
  ⟨fun f => h (Equiv.ext fun i => congrArg Circles.pt (eq_of_hom (f.l.app ⟨i⟩)))⟩

/-- **P. 5.** If `u₁ = u₂ = u`, the `2`-arrows from `(u, v₁, α₁)` to `(u, v₂, α₂)` are the pairs
`(λ, μ)` of `ℤ^I × G'` with `v₂ = int(μ) v₁` and `α₂(i)⁻¹ μ α₁(i) = l'_{u(i)}^{λ_i}`. -/
@[montpellier "132, 5"]
def homEquiv (m n : Datum l l') (hu : m.u = n.u) : (m.toSquare ⟶ n.toSquare) ≃
    {x : (I → ℤ) × G' // (∀ g, n.v g = x.2 * m.v g * x.2⁻¹) ∧
      ∀ i, (n.α i)⁻¹ * x.2 * m.α i = l' (m.u i) ^ x.1 i} where
  toFun f := ⟨(fun i => deg (f.l.app ⟨i⟩), f.μ.app (SingleObj.star G)), fun g => by
      have h : (f.μ.app (SingleObj.star G) : G') * m.v g =
        n.v g * (f.μ.app (SingleObj.star G) : G') := f.μ.naturality (g : SingleObj.star G ⟶ _)
      exact eq_mul_inv_of_mul_eq h.symm,
    fun i => by
      have h : n.α i * l' (m.u i) ^ deg (f.l.app ⟨i⟩) =
          (f.μ.app (SingleObj.star G) : G') * m.α i := by
        have h1 := NatTrans.congr_app f.comm ⟨i⟩
        change (n.α i * l' (m.u i) ^ deg (f.l.app ⟨i⟩) : G') = _ at h1
        exact h1
      rw [mul_assoc]
      exact inv_mul_eq_of_eq_mul h.symm⟩
  invFun x :=
    { l :=
        { app := fun i => ⟨x.val.1 i.pt, congrArg (fun u : I ≃ I' => (⟨u i.pt⟩ : Circles I')) hu⟩
          naturality := fun i j f => by
            obtain rfl := eq_of_hom f
            exact hom_ext (add_comm _ _) }
      μ :=
        { app := fun _ => x.val.2
          naturality := fun _ _ g => by
            have h : x.val.2 * m.v g = n.v g * x.val.2 := by
              rw [x.property.1, inv_mul_cancel_right]
            exact h }
      comm := NatTrans.ext (funext fun i => by
        have h : n.α i.pt * l' (m.u i.pt) ^ x.val.1 i.pt = x.val.2 * m.α i.pt := by
          rw [← x.property.2]
          group
        exact h) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The composition of the `2`-arrows is `(λ, μ), (λ', μ') ↦ (λ' + λ, μ' μ)`. -/
theorem homEquiv_comp (m n k : Datum l l') (hu : m.u = n.u) (hu' : n.u = k.u)
    (f : m.toSquare ⟶ n.toSquare) (g : n.toSquare ⟶ k.toSquare) :
    (homEquiv m k (hu.trans hu') (f ≫ g)).val =
      ((homEquiv n k hu' g).val.1 + (homEquiv m n hu f).val.1,
        (homEquiv n k hu' g).val.2 * (homEquiv m n hu f).val.2) := rfl

end Datum

end Grothendieck.Folder132
