/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 146, pages 88 to 90: the `π`-fibrations of groupoids

Let `π` be an abelian group. Page 88 calls a functor `f : C' → C` of groupoids a `π`-fibration
(resp. a strict one) if it is essentially surjective (resp. surjective) on the objects, surjective
on the arrows, and if its fibres, which are connected, have the structure of `π`-groupoids: the
fundamental group is commutative and an isomorphism of it with `π` is given. Our `PiFibration` is
the strict case: `f` is surjective on the objects and on the arrows; two objects of the same fibre
are joined by an arrow over the identity; there is a homomorphism (2) from `π` to the automorphisms
of the identity functor of `C'`, which for every `x` is a bijection of `π` onto the automorphisms of
`x` over the identity. The pages are read on the facsimile. In (3) the page writes `C` and `C'` for
`C'` and `C`.

## Main results

* `PiFibration.exact`: the exact sequence `1 → π → Aut x → Aut (f x) → 1` of page 88;
* `PiFibration.map_eq_iff`: the arrows with the same image are a torsor under `π`;
* `PiFibration.bijective_isoClasses`: (3), `f` is bijective on the classes of objects;
* `PiFibration.ofFull`: the converse, (1) and (2) with `f` full and surjective on the objects are
  enough;
* `PiFibration.comm`: `π` is commutative, which page 88 supposes and which follows from the action
  (ours); the page notes in the margin that the extension is central;
* `PiFibration.induced`: pages 89 and 90, (8), (10) and (11): for maps `E → Ob C'`, `E₀ → Ob C`
  compatible with a surjection `E → E₀`, the induced groupoids form a `π`-fibration;
* `isEquivalence_inducedFunctor`: the margin of page 90, the horizontal arrows of (11) are
  equivalences if `E` meets every class of objects.

The example of the fundamental groupoids of a torsor, (4) and (5), and the action of `μ` are in
`Folder146FundamentalGroupoid`; see also `Folder146OperatorGroupoid`.
-/

@[expose] public section

namespace Grothendieck.Folder146

open CategoryTheory

universe v v' u u' w

variable {C' : Type u'} {C : Type u} [Groupoid.{v'} C'] [Groupoid.{v} C] {π : Type w} [Group π]

/-- P. 88: a `π`-fibration (strict) of groupoids. -/
@[montpellier "146, 88"]
structure PiFibration (f : C' ⥤ C) (π : Type w) [Group π] where
  /-- `f` is surjective on the objects. -/
  surj_obj : Function.Surjective f.obj
  /-- `f` is surjective on the arrows. -/
  surj_map : ∀ {a b : C} (u : a ⟶ b), ∃ (x y : C') (hx : f.obj x = a) (hy : f.obj y = b)
    (g : x ⟶ y), f.map g = eqToHom hx ≫ u ≫ eqToHom hy.symm
  /-- The fibres are connected. -/
  connected : ∀ {x y : C'} (h : f.obj x = f.obj y), ∃ g : x ⟶ y, f.map g = eqToHom h
  /-- P. 88, (2): the action of `π` on the objects of `C'`. -/
  act : π → ∀ x : C', x ⟶ x
  act_one : ∀ x, act 1 x = 𝟙 x
  act_mul : ∀ p q x, act (p * q) x = act q x ≫ act p x
  /-- The action is functorial. -/
  act_comm : ∀ p {x y : C'} (g : x ⟶ y), act p x ≫ g = g ≫ act p y
  /-- `π` acts by arrows over the identities. -/
  map_act : ∀ p x, f.map (act p x) = 𝟙 _
  /-- `π` is the group of the automorphisms of `x` in its fibre. -/
  existsUnique_act : ∀ {x : C'} (g : x ⟶ x), f.map g = 𝟙 _ → ∃! p, act p x = g

namespace PiFibration

variable {f : C' ⥤ C}

section

variable (F : PiFibration f π)
include F

theorem map_eq_id_iff {x : C'} (g : x ⟶ x) : f.map g = 𝟙 _ ↔ ∃! p, F.act p x = g := by
  refine ⟨F.existsUnique_act g, ?_⟩
  rintro ⟨p, rfl, -⟩
  exact F.map_act p x

theorem act_injective (x : C') : Function.Injective fun p => F.act p x := fun _ q h =>
  (F.existsUnique_act _ (F.map_act q x)).unique h rfl

/-- The group `π` is commutative. -/
theorem comm [Nonempty C'] (p q : π) : p * q = q * p := by
  obtain ⟨x⟩ := ‹Nonempty C'›
  apply F.act_injective x
  change F.act (p * q) x = F.act (q * p) x
  rw [F.act_mul, F.act_mul, F.act_comm]

/-- The functor `f` is full. -/
theorem map_surjective {x y : C'} (u : f.obj x ⟶ f.obj y) : ∃ g : x ⟶ y, f.map g = u := by
  obtain ⟨x', y', hx, hy, g, hg⟩ := F.surj_map u
  obtain ⟨a, ha⟩ := F.connected hx.symm
  obtain ⟨b, hb⟩ := F.connected hy
  refine ⟨a ≫ g ≫ b, ?_⟩
  rw [f.map_comp, f.map_comp, ha, hg, hb]
  simp

/-- Two arrows have the same image by `f` if and only if they differ by a unique element of `π`. -/
theorem map_eq_iff {x y : C'} (g h : x ⟶ y) : f.map g = f.map h ↔ ∃! p, F.act p x ≫ g = h := by
  have h1 (p : π) : F.act p x ≫ g = h ↔ F.act p x = h ≫ inv g := (IsIso.eq_comp_inv g).symm
  have h2 : f.map g = f.map h ↔ f.map (h ≫ inv g) = 𝟙 _ := by
    rw [f.map_comp, f.map_inv, IsIso.comp_inv_eq, Category.id_comp, eq_comm]
  rw [h2, F.map_eq_id_iff]
  exact existsUnique_congr fun p => (h1 p).symm

/-- P. 88: the exact sequence `1 → π → Aut x → Aut (f x) → 1`: the map `π → Aut x` is injective, its
image is the kernel of `Aut x → Aut (f x)`, and the latter is surjective. -/
@[montpellier "146, 88"]
theorem exact (x : C') : (Function.Injective fun p => F.act p x) ∧
    (∀ g : x ⟶ x, f.map g = 𝟙 _ ↔ ∃ p, F.act p x = g) ∧
    Function.Surjective fun g : x ⟶ x => f.map g := by
  refine ⟨F.act_injective x, fun g => ⟨fun h => (F.existsUnique_act g h).exists, ?_⟩,
    F.map_surjective⟩
  rintro ⟨p, rfl⟩
  exact F.map_act p x

/-- P. 88, (3): `f` induces a bijection on the classes of objects: two objects of `C'` are joined
by an arrow if and only if their images are, and `f` is surjective on the objects. -/
@[montpellier "146, 88"]
theorem bijective_isoClasses :
    (∀ x y : C', Nonempty (x ⟶ y) ↔ Nonempty (f.obj x ⟶ f.obj y)) ∧
      Function.Surjective f.obj :=
  ⟨fun _ _ => ⟨fun ⟨g⟩ => ⟨f.map g⟩, fun ⟨u⟩ => ⟨(F.map_surjective u).choose⟩⟩, F.surj_obj⟩

end

/-- A functor that is full and surjective on the objects, with the action (2) of `π`, is a
`π`-fibration. -/
def ofFull [f.Full] (hf : Function.Surjective f.obj) (act : π → ∀ x : C', x ⟶ x)
    (act_one : ∀ x, act 1 x = 𝟙 x) (act_mul : ∀ p q x, act (p * q) x = act q x ≫ act p x)
    (act_comm : ∀ p {x y : C'} (g : x ⟶ y), act p x ≫ g = g ≫ act p y)
    (map_act : ∀ p x, f.map (act p x) = 𝟙 _)
    (h : ∀ {x : C'} (g : x ⟶ x), f.map g = 𝟙 _ → ∃! p, act p x = g) : PiFibration f π where
  surj_obj := hf
  surj_map {a b} u := by
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hf b
    exact ⟨x, y, rfl, rfl, f.preimage u, by simp⟩
  connected h := ⟨f.preimage (eqToHom h), f.map_preimage _⟩
  act := act
  act_one := act_one
  act_mul := act_mul
  act_comm := act_comm
  map_act := map_act
  existsUnique_act := h

end PiFibration

section Induced

theorem eqToHom_conj {a a' b b' : C} (h : a = a') (h' : b = b') (u : a' ⟶ b') :
    eqToHom h.symm ≫ (eqToHom h ≫ u ≫ eqToHom h'.symm) ≫ eqToHom h' = u := by
  subst h h'
  simp

variable {E E₀ : Type*} (i : E → C') (i₀ : E₀ → C) (r : E → E₀) (f : C' ⥤ C)

/-- P. 90, (11): the functor between the groupoids (8) and (10) induced on `E` and `E₀`. -/
@[montpellier "146, 90"]
def inducedMap (h : ∀ e, f.obj (i e) = i₀ (r e)) :
    InducedCategory C' i ⥤ InducedCategory C i₀ where
  obj e := r e
  map {a b} g := InducedCategory.homMk (eqToHom (h a).symm ≫ f.map g.hom ≫ eqToHom (h b))
  map_id a := by
    apply InducedCategory.hom_ext
    simp
  map_comp g g' := by
    apply InducedCategory.hom_ext
    simp

variable {i i₀ r f}

/-- P. 90, (11): the induced functor is a `π`-fibration, if `E → E₀` is surjective, as it is on the
page, where `E₀` is a quotient of `E`. -/
@[montpellier "146, 90"]
def PiFibration.induced (F : PiFibration f π) (h : ∀ e, f.obj (i e) = i₀ (r e))
    (hr : Function.Surjective r) : PiFibration (inducedMap i i₀ r f h) π :=
  haveI : (inducedMap i i₀ r f h).Full := ⟨fun {a b} u => by
    obtain ⟨g, hg⟩ := F.map_surjective (eqToHom (h a) ≫ u.hom ≫ eqToHom (h b).symm)
    refine ⟨InducedCategory.homMk g, InducedCategory.hom_ext ?_⟩
    change eqToHom _ ≫ f.map g ≫ eqToHom _ = u.hom
    rw [hg]
    exact eqToHom_conj (h a) (h b) u.hom⟩
  .ofFull hr (fun p e => InducedCategory.homMk (F.act p (i e)))
    (fun e => InducedCategory.hom_ext (F.act_one _))
    (fun p q e => InducedCategory.hom_ext (F.act_mul p q _))
    (fun p _ _ g => InducedCategory.hom_ext (F.act_comm p g.hom))
    (fun p e => InducedCategory.hom_ext (by
      change eqToHom _ ≫ f.map (F.act p (i e)) ≫ eqToHom _ = 𝟙 _
      rw [F.map_act]
      simp))
    (fun {e} g hg => by
      have h1 : (inducedMap i i₀ r f h).map g = 𝟙 _ ↔ f.map g.hom = 𝟙 _ := by
        rw [InducedCategory.hom_ext_iff]
        change eqToHom _ ≫ f.map g.hom ≫ eqToHom _ = 𝟙 _ ↔ _
        rw [← IsIso.eq_inv_comp, ← IsIso.eq_comp_inv]
        simp
      refine (existsUnique_congr ?_).1 (F.existsUnique_act g.hom (h1.1 hg))
      exact fun p => InducedCategory.hom_ext_iff.symm)

/-- P. 90, margin: `C' → Π₁(P)` and `C → Π₁(T)` are equivalences, if `E` meets every class of
objects. The statement is for any groupoid and any map `i` to its objects. -/
@[montpellier "146, 90"]
theorem isEquivalence_inducedFunctor (hi : ∀ x : C', ∃ e, Nonempty (i e ⟶ x)) :
    (inducedFunctor i).IsEquivalence where
  essSurj := ⟨fun x => by
    obtain ⟨e, ⟨g⟩⟩ := hi x
    exact ⟨e, ⟨asIso g⟩⟩⟩

end Induced

end Grothendieck.Folder146
