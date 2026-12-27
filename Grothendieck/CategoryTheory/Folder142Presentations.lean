/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 142, pages 113 to 119: the groupoid of a map, by generators and relations

A map, or more generally a triangulated map of type `{0, 1, ∞}`, has a set `𝓡` of flags with three
involutions `τ₀`, `τ₁`, `τ_∞`. On each side of a triangle the pages mark two points, each near one
end; the vertices `R^{ij}_r` are these points, the arcs `λ^i_r` turn around the vertices of the
triangle `r`, and the arcs `a^i_r` follow its sides. Page 115 says that these generators, with the
relations (7), (10) and (12), present the fundamental groupoid of the surface whose vertices have
been blown up. Page 119 then keeps the points on one type of sides only, and finds a presentation
without any relation other than the redundancies: a free groupoid.

What is proved here is the algebraic part: the groupoids given by the two presentations are
equivalent, by the functor that sends the new generators `Λ` to the products (13). That the first
one is the fundamental groupoid of the surface is not proved.

## Conventions and readings

The four pages that carry the formulas used here (114, 115, 116 and 119) were read on the facsimile.

* A product is read from right to left, as (13) and (18) require. In Lean the composition `≫` is
  read from left to right, so that every product is written in the reverse order.
* In (9) the end of `a^i_r` is legible as `R^{i+1,i+2}_r`, and the first exponent of the origin,
  `i+2`, is written over another one: as written, the arc goes from `R^{i+2,i+1}_r` to
  `R^{i+1,i+2}_r`. It is taken here in the other direction, from `R^{i+1,i+2}_r` to
  `R^{i+2,i+1}_r`, as (18) says for `i = ∞`, as (12) and (16) require, and as the text of page 114
  (the contour in the sense of the orientation of `r`) and the first figure of page 105 show.
* The relation (12) is said to be a loop at `R^{1∞}_r`. Read as above, the product is a loop at
  `R^{01}_r`. The relation does not depend on this point of the triangle.
* The condition `(τ₀ τ_∞)² = 1`, given up on page 116, is not used.
* For the equivalence, `τ₀` and `τ₁` are supposed to have no fixed flag. The pages do not say it;
  it holds when no side is on a boundary. If `τ₁ r = r`, then `Λ⁰_r = 1` by (13), while (19) says
  only that its square is `1`.

## Main results

* `PresentedGroupoid`, `PresentedGroupoid.lift`, `PresentedGroupoid.natIso`: groupoids given by
  generators and relations;
* `Flags`, `Flags.Full`: the first presentation, (6) to (12);
* `Flags.Full.Lam0` and the five others: the arrows (13), with the relations (14);
* `Flags.Two`: the presentation (17), (18), (19);
* `Flags.Two.isEquivalence_toFull`: the equivalence of the two.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace Grothendieck.Folder142

/-! ### Groupoids given by generators and relations -/

section Presentation

variable {V : Type u} [Quiver.{v} V]

/-- The groupoid with the vertices and the generators of a quiver `V`, and with the relations `r`
between arrows of the free groupoid on `V`. -/
abbrev PresentedGroupoid (r : HomRel (Quiver.FreeGroupoid V)) := CategoryTheory.Quotient r

namespace PresentedGroupoid

variable (r : HomRel (Quiver.FreeGroupoid V))

/-- A vertex of the quiver, as an object of the presented groupoid. -/
def ob (v : V) : PresentedGroupoid r := (Quotient.functor r).obj ((Quiver.FreeGroupoid.of V).obj v)

/-- A generator, as an arrow of the presented groupoid. -/
def gen {a b : V} (f : a ⟶ b) : ob r a ⟶ ob r b :=
  (Quotient.functor r).map ((Quiver.FreeGroupoid.of V).map f)

variable {D : Type w} [Groupoid.{v} D]

/-- The value of a map of quivers on a generator, for the functor it gives on the free groupoid. -/
theorem free_lift_map (φ : V ⥤q D) {a b : V} (f : a ⟶ b) :
    (Quiver.FreeGroupoid.lift φ).map ((Quiver.FreeGroupoid.of V).map f) = φ.map f := by
  have h := Quiver.FreeGroupoid.lift_spec φ
  have := Prefunctor.congr_hom h f
  exact this

/-- The functor on the presented groupoid given by the images of the generators. -/
def lift (φ : V ⥤q D)
    (H : ∀ x y (f g : x ⟶ y), r f g →
      (Quiver.FreeGroupoid.lift φ).map f = (Quiver.FreeGroupoid.lift φ).map g) :
    PresentedGroupoid r ⥤ D :=
  CategoryTheory.Quotient.lift r (Quiver.FreeGroupoid.lift φ) H

variable {r}

@[simp]
theorem lift_obj (φ : V ⥤q D) (H) (a : V) : (lift r φ H).obj (ob r a) = φ.obj a := rfl

@[simp]
theorem lift_gen (φ : V ⥤q D) (H) {a b : V} (f : a ⟶ b) :
    (lift r φ H).map (gen r f) = φ.map f :=
  free_lift_map φ f

/-- A property of the arrows of a presented groupoid which is stable under composition and inverse
holds as soon as it holds for the generators. -/
theorem hom_induction {motive : ∀ {x y : PresentedGroupoid r}, (x ⟶ y) → Prop}
    (of_gen : ∀ {a b : V} (f : a ⟶ b), motive (gen r f))
    (inv_gen : ∀ {a b : V} (f : a ⟶ b), motive (inv (gen r f)))
    (id : ∀ a : V, motive (𝟙 (ob r a)))
    (comp : ∀ {x y z : PresentedGroupoid r} (f : x ⟶ y) (g : y ⟶ z),
      motive f → motive g → motive (f ≫ g))
    {x y : PresentedGroupoid r} (f : x ⟶ y) : motive f := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨f, rfl⟩ := (Quotient.functor r).map_surjective f
  induction f using Quiver.FreeGroupoid.hom_rec with
  | of_map f => exact of_gen f
  | inv_of_map f => simpa only [Functor.map_inv] using! inv_gen f
  | id a => simpa only [Functor.map_id] using! id a
  | comp f g hf hg => simpa only [Functor.map_comp] using! comp _ _ hf hg

/-- Two functors on a presented groupoid are isomorphic as soon as there are isomorphisms between
the images of the vertices, compatible with the generators. -/
def natIso {F G : PresentedGroupoid r ⥤ D} (e : ∀ a : V, F.obj (ob r a) ≅ G.obj (ob r a))
    (h : ∀ {a b : V} (f : a ⟶ b), F.map (gen r f) ≫ (e b).hom = (e a).hom ≫ G.map (gen r f)) :
    F ≅ G :=
  NatIso.ofComponents (fun x => e x.as.as) (by
    intro x y f
    induction f using hom_induction with
    | of_gen f => exact h f
    | inv_gen f =>
      simp only [Functor.map_inv, IsIso.inv_comp_eq]
      rw [← Category.assoc, IsIso.eq_comp_inv]
      exact (h f).symm
    | id a => simp
    | comp f g hf hg => rw [F.map_comp, G.map_comp, Category.assoc, hg, reassoc_of% hf])

/-- Two functors from a presented groupoid to a group are equal as soon as they are equal on the
generators. -/
theorem functor_ext {X : Type v} [Group X] {F G : PresentedGroupoid r ⥤ SingleObj X}
    (h : ∀ {a b : V} (f : a ⟶ b), F.map (gen r f) = G.map (gen r f)) : F = G := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  induction f using hom_induction with
  | of_gen f => exact h f
  | inv_gen f =>
    have := h f
    simp only [Functor.map_inv, SingleObj.inv_as_inv]
    exact congrArg (fun x : X => x⁻¹) this
  | id a => exact (F.map_id _).trans (G.map_id _).symm
  | comp f g hf hg => rw [F.map_comp, G.map_comp, hf, hg]

end PresentedGroupoid

end Presentation

/-! ### A generator for each element of a pair -/

section Pairs

variable {R : Type u} {D : Type w} [Groupoid.{v} D] {t : R → R} {b : R → D}

/-- A family of arrows `L_r : b r ⟶ b (t r)`, for an involution `t`, with the relations of
redundancy `L_{t r} L_r = 1` of (14). The end of the arrow is given as an element `s` with
`s = t r`, which avoids a transport along `t (t r) = r`. -/
structure PairArrows (t : R → R) (b : R → D) where
  /-- the arrow from `b r` to `b (t r)` -/
  arr : ∀ r s, s = t r → (b r ⟶ b s)
  /-- the relation of redundancy -/
  comp : ∀ r s (h : s = t r) (h' : r = t s), arr r s h ≫ arr s r h' = 𝟙 _

open scoped Classical in
/-- The arrow from `b r` to `b s`, when `s` is `r` or `t r`. -/
noncomputable def PairArrows.to (L : PairArrows t b) (r s : R) (h : s = r ∨ s = t r) : b r ⟶ b s :=
  if e : s = r then eqToHom (by rw [e]) else L.arr r s (h.resolve_left e)

theorem PairArrows.to_self (L : PairArrows t b) (r : R) (h) : L.to r r h = 𝟙 _ := by
  simp [PairArrows.to]

theorem PairArrows.to_of_eq (L : PairArrows t b) (ht : ∀ r, t r ≠ r) (r s : R) (h : s = t r) :
    L.to r s (Or.inr h) = L.arr r s h := by
  have : s ≠ r := h ▸ ht r
  simp [PairArrows.to, this]

/-- Two arrows of `PairArrows.to` with the same end. -/
theorem PairArrows.to_comp_inv (L : PairArrows t b) (hi : Function.Involutive t)
    (ht : ∀ r, t r ≠ r) (r s x : R) (h : s = t r) (hr hs) :
    L.to r x hr ≫ inv (L.to s x hs) = L.arr r s h := by
  have hrs : r = t s := by rw [h, hi]
  rcases hr with rfl | hr
  · rw [L.to_self, L.to_of_eq ht s x hrs, Category.id_comp, IsIso.inv_eq_of_hom_inv_id]
    exact L.comp _ _ _ _
  · obtain rfl : x = s := hr.trans h.symm
    rw [L.to_self, L.to_of_eq ht r x h, IsIso.inv_id, Category.comp_id]

theorem functor_map_comp_inv {C : Type*} [Category* C] [IsGroupoid C] {a c d : C}
    (F : C ⥤ D) (f : a ⟶ c) (g : d ⟶ c)
    {f' : F.obj a ⟶ F.obj c} {g' : F.obj d ⟶ F.obj c} (hf : F.map f = f') (hg : F.map g = g') :
    F.map (f ≫ inv g) = f' ≫ inv g' := by
  rw [Functor.map_comp, Functor.map_inv, hf]
  subst hg
  rfl

theorem functor_map_inv_of_eq {C : Type*} [Category* C] [IsGroupoid C] {a c : C}
    (F : C ⥤ D) (f : a ⟶ c)
    {f' : F.obj a ⟶ F.obj c} (hf : F.map f = f') : F.map (inv f) = inv f' := by
  subst hf
  exact Functor.map_inv _ _

end Pairs


/-! ### The flags of a map and the vertices -/

/-- The flags `r` of a triangulated map of type `{0, 1, ∞}`, with the three involutions `τ₀`, `τ₁`,
`τ_∞`: `τ_i r` is the flag adjacent to `r` along the side opposite to the vertex of type `i`. -/
@[montpellier "142, 113"]
structure Flags (R : Type u) where
  /-- the involution `τ₀` -/
  t0 : R → R
  /-- the involution `τ₁` -/
  t1 : R → R
  /-- the involution `τ_∞` -/
  ti : R → R
  t0_inv : Function.Involutive t0
  t1_inv : Function.Involutive t1
  ti_inv : Function.Involutive ti

/-- The quotient of the set of flags by an involution `t`: the sides of a given type. -/
abbrev Side {R : Type u} (t : R → R) : Type u := Quot fun r s => s = t r

/-- The side of a flag. -/
abbrev side {R : Type u} (t : R → R) (r : R) : Side t := Quot.mk _ r

theorem side_eq {R : Type u} {t : R → R} {r s : R} (h : s = t r) : side t s = side t r :=
  (Quot.sound (r := fun r s => s = t r) h).symm

theorem side_eq_iff {R : Type u} {t : R → R} (ht : Function.Involutive t) {r s : R} :
    side t s = side t r ↔ s = r ∨ s = t r := by
  constructor
  · intro h
    have := Quot.eqvGen_exact h
    induction this with
    | rel x y h' => exact Or.inr (by rw [h', ht])
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih (Quot.eqvGen_sound ‹_›) with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, ht])
    | trans x y z _ _ h1 h2 =>
      rcases h1 (Quot.eqvGen_sound ‹_›) with h1 | h1 <;>
        rcases h2 (Quot.eqvGen_sound ‹_›) with h2 | h2 <;> subst h1 <;> subst h2 <;> simp [ht _]
  · rintro (rfl | h)
    · rfl
    · exact side_eq h

/-- A flag chosen on each side. -/
noncomputable def rep {R : Type u} {t : R → R} (q : Side t) : R := Quot.out q

theorem side_rep {R : Type u} {t : R → R} (q : Side t) : side t (rep q) = q := Quot.out_eq q

theorem rep_or {R : Type u} {t : R → R} (ht : Function.Involutive t) (r : R) :
    rep (side t r) = r ∨ rep (side t r) = t r :=
  (side_eq_iff ht).1 (side_rep _)

/-- The arrows `Λ` of (13): when each flag `r` has an arrow `l_r : b r ⟶ m q` to a vertex that
depends only on the side `q` of `r`, the arrow `Λ_r = (l_{t r})⁻¹ l_r`. The relation of redundancy
(14) is proved here. -/
noncomputable def PairArrows.ofSpokes {R : Type u} {D : Type w} [Groupoid.{v} D] {t : R → R}
    {b : R → D} {m : Side t → D} (l : ∀ r q, side t r = q → (b r ⟶ m q)) : PairArrows t b where
  arr r s h := l r (side t s) (side_eq h).symm ≫ inv (l s (side t s) rfl)
  comp r s h h' := by
    have key : ∀ q q' (h₁ : side t r = q) (h₂ : side t s = q) (h₃ : side t s = q')
        (h₄ : side t r = q'), (l r q h₁ ≫ inv (l s q h₂)) ≫ l s q' h₃ ≫ inv (l r q' h₄) = 𝟙 _ := by
      rintro q q' rfl h₂ h₃ rfl
      simp
    exact key _ _ _ _ _ _

theorem PairArrows.ofSpokes_arr {R : Type u} {D : Type w} [Groupoid.{v} D] {t : R → R}
    {b : R → D} {m : Side t → D} (l : ∀ r q, side t r = q → (b r ⟶ m q)) (r s : R) (h : s = t r)
    (q : Side t) (hr : side t r = q) (hs : side t s = q) :
    (PairArrows.ofSpokes l).arr r s h = l r q hr ≫ inv (l s q hs) := by
  subst hs
  rfl

theorem PairArrows.ofSpokes_to {R : Type u} {D : Type w} [Groupoid.{v} D] {t : R → R}
    {b : R → D} {m : Side t → D} (l : ∀ r q, side t r = q → (b r ⟶ m q)) (r x : R) (h)
    (q : Side t) (hr : side t r = q) (hx : side t x = q) :
    (PairArrows.ofSpokes l).to r x h ≫ l x q hx = l r q hr := by
  by_cases e : x = r
  · subst e
    rw [PairArrows.to_self, Category.id_comp]
  · rw [PairArrows.to, dite_eq_right e, PairArrows.ofSpokes_arr l r x _ q hr hx]
    simp

namespace Flags

open PresentedGroupoid

variable {R : Type u} (M : Flags R)

/-! ### The first presentation: all the vertices and all the arcs -/

/-- The vertices `R^{ij}_r` of (6), with the identifications (7): `R^{ij}_r` depends only on the
side of `r` that joins the vertices of type `i` and `j`. -/
@[montpellier "142, 114"]
inductive Vertex : Type u
  | r01 (q : Side M.ti)
  | r10 (q : Side M.ti)
  | r1i (q : Side M.t0)
  | ri1 (q : Side M.t0)
  | ri0 (q : Side M.t1)
  | r0i (q : Side M.t1)

/-- The arcs `λ^i_r` of (8) and `a^i_r` of (9). By (10), `a^i_r` depends only on the side of `r`
opposite to the vertex of type `i`. -/
@[montpellier "142, 114"]
inductive Arc : M.Vertex → M.Vertex → Type u
  | l0 (r : R) : Arc (.r01 (side _ r)) (.r0i (side _ r))
  | l1 (r : R) : Arc (.r1i (side _ r)) (.r10 (side _ r))
  | li (r : R) : Arc (.ri0 (side _ r)) (.ri1 (side _ r))
  | a0 (q : Side M.t0) : Arc (.r1i q) (.ri1 q)
  | a1 (q : Side M.t1) : Arc (.ri0 q) (.r0i q)
  | ai (q : Side M.ti) : Arc (.r01 q) (.r10 q)

instance : Quiver M.Vertex := ⟨M.Arc⟩

section
open Quiver.FreeGroupoid

/-- The relation (12), one for each flag. -/
@[montpellier "142, 115"]
inductive Rel : HomRel (Quiver.FreeGroupoid M.Vertex)
  | tri (r : R) : Rel ((of _).map (Arc.ai (side _ r) : Vertex.r01 _ ⟶ Vertex.r10 _) ≫
      inv ((of _).map (Arc.l1 r : Vertex.r1i _ ⟶ Vertex.r10 _)) ≫
      (of _).map (Arc.a0 (side _ r) : Vertex.r1i _ ⟶ Vertex.ri1 _) ≫
      inv ((of _).map (Arc.li r : Vertex.ri0 _ ⟶ Vertex.ri1 _)) ≫
      (of _).map (Arc.a1 (side _ r) : Vertex.ri0 _ ⟶ Vertex.r0i _) ≫
      inv ((of _).map (Arc.l0 r : Vertex.r01 _ ⟶ Vertex.r0i _))) (𝟙 _)

end

/-- The groupoid with the generators (6), (8), (9) and the relations (7), (10), (12). -/
@[montpellier "142, 115"]
abbrev Full := PresentedGroupoid M.Rel

namespace Full

variable {M}

/-- The arc `λ⁰_r`, whose end is written with any name `q` of the side. -/
def l0 (r : R) (q : Side M.t1) (h : side _ r = q) :
    ob M.Rel (.r01 (side _ r)) ⟶ ob M.Rel (.r0i q) :=
  h ▸ gen M.Rel (Arc.l0 r : Vertex.r01 _ ⟶ Vertex.r0i _)

/-- The arc `λ¹_r`, whose origin is written with any name `q` of the side. -/
def l1 (r : R) (q : Side M.t0) (h : side _ r = q) :
    ob M.Rel (.r1i q) ⟶ ob M.Rel (.r10 (side _ r)) :=
  h ▸ gen M.Rel (Arc.l1 r : Vertex.r1i _ ⟶ Vertex.r10 _)

/-- The arc `λ^∞_r`, whose origin is written with any name `q` of the side. -/
def li (r : R) (q : Side M.t1) (h : side _ r = q) :
    ob M.Rel (.ri0 q) ⟶ ob M.Rel (.ri1 (side _ r)) :=
  h ▸ gen M.Rel (Arc.li r : Vertex.ri0 _ ⟶ Vertex.ri1 _)

/-- The arc `a⁰_r`. -/
def a0 (q : Side M.t0) : ob M.Rel (.r1i q) ⟶ ob M.Rel (.ri1 q) :=
  gen M.Rel (Arc.a0 q : Vertex.r1i _ ⟶ Vertex.ri1 _)

/-- The arc `a¹_r`. -/
def a1 (q : Side M.t1) : ob M.Rel (.ri0 q) ⟶ ob M.Rel (.r0i q) :=
  gen M.Rel (Arc.a1 q : Vertex.ri0 _ ⟶ Vertex.r0i _)

/-- The arc `a^∞_r`. -/
def ai (q : Side M.ti) : ob M.Rel (.r01 q) ⟶ ob M.Rel (.r10 q) :=
  gen M.Rel (Arc.ai q : Vertex.r01 _ ⟶ Vertex.r10 _)

/-- The relation (12), as a loop at `R^{01}_r`. -/
theorem tri (r : R) :
    ai (M := M) (side _ r) ≫ inv (l1 r _ rfl) ≫ a0 (side _ r) ≫ inv (li r _ rfl) ≫
      a1 (side _ r) ≫ inv (l0 r _ rfl) = 𝟙 _ := by
  have := CategoryTheory.Quotient.sound M.Rel (Rel.tri r)
  simpa only [Functor.map_comp, Functor.map_inv, Functor.map_id] using! this

/-- The relation (12), solved for `λ^∞_r`. -/
theorem li_eq (r : R) (q : Side M.t1) (h : side _ r = q) :
    li r q h = a1 q ≫ inv (l0 r q h) ≫ ai (side _ r) ≫ inv (l1 r _ rfl) ≫ a0 (side _ r) := by
  subst h
  have h := tri (M := M) r
  simp only [← Category.assoc, IsIso.comp_inv_eq, Category.id_comp] at h
  simp only [Category.assoc] at h
  rw [← h]
  simp

/-- The relation (12), with two other flags on the sides of `r` of type `1` and `0`. -/
theorem li_aux (r x y : R) (hx : side _ x = side M.t1 r) (hy : side _ y = side M.t0 r) :
    (inv (l0 r _ rfl ≫ inv (l0 x _ hx)) ≫ ai (M := M) (side _ r) ≫ inv (l1 r _ rfl) ≫
      l1 y _ hy) ≫ inv (l1 y _ hy) ≫ a0 (side _ r) =
      (l0 x _ hx ≫ inv (a1 (side _ r))) ≫ li r _ rfl := by
  rw [li_eq]
  simp

/-! The arrows (13). The first is `Λ⁰_r = (λ⁰_{τ₁ r})⁻¹ λ⁰_r`, and the relation of redundancy (14)
is the second field of `PairArrows`. -/

variable (M) in
/-- `Λ⁰_r : R^{01}_r ⟶ R^{01}_{τ₁ r}`. -/
@[montpellier "142, 116"]
noncomputable def Lam0 : PairArrows M.t1 (fun r => ob M.Rel (.r01 (side _ r))) := .ofSpokes l0

variable (M) in
/-- `Λ¹_r : R^{1∞}_r ⟶ R^{1∞}_{τ_∞ r}`. -/
@[montpellier "142, 116"]
noncomputable def Lam1 : PairArrows M.ti (fun r => ob M.Rel (.r1i (side _ r))) :=
  .ofSpokes (m := fun q => ob M.Rel (.r10 q)) fun r _ h => l1 r _ rfl ≫ eqToHom (by rw [h])

variable (M) in
/-- `Λ^∞_r : R^{∞0}_r ⟶ R^{∞0}_{τ₀ r}`. -/
@[montpellier "142, 116"]
noncomputable def Lami : PairArrows M.t0 (fun r => ob M.Rel (.ri0 (side _ r))) :=
  .ofSpokes (m := fun q => ob M.Rel (.ri1 q)) fun r _ h => li r _ rfl ≫ eqToHom (by rw [h])

variable (M) in
/-- `Λ'⁰_r : R^{0∞}_r ⟶ R^{0∞}_{τ_∞ r}`. -/
@[montpellier "142, 116"]
noncomputable def Lam0' : PairArrows M.ti (fun r => ob M.Rel (.r0i (side _ r))) :=
  .ofSpokes (m := fun q => ob M.Rel (.r01 q)) fun r _ h =>
    inv (l0 r _ rfl) ≫ eqToHom (by rw [h])

variable (M) in
/-- `Λ'¹_r : R^{10}_r ⟶ R^{10}_{τ₀ r}`. -/
@[montpellier "142, 116"]
noncomputable def Lam1' : PairArrows M.t0 (fun r => ob M.Rel (.r10 (side _ r))) :=
  .ofSpokes fun r q h => inv (l1 r q h)

variable (M) in
/-- `Λ'^∞_r : R^{∞1}_r ⟶ R^{∞1}_{τ₁ r}`. -/
@[montpellier "142, 116"]
noncomputable def Lami' : PairArrows M.t1 (fun r => ob M.Rel (.ri1 (side _ r))) :=
  .ofSpokes fun r q h => inv (li r q h)

variable {D : Type w} [Groupoid.{u} D]

/-- The functor on `Full` given by the images of the generators, if they satisfy (12). -/
def desc (φ : M.Vertex ⥤q D)
    (H : ∀ r : R, φ.map (Arc.ai (side _ r) : Vertex.r01 _ ⟶ Vertex.r10 _) ≫
      inv (φ.map (Arc.l1 r : Vertex.r1i _ ⟶ Vertex.r10 _)) ≫
      φ.map (Arc.a0 (side _ r) : Vertex.r1i _ ⟶ Vertex.ri1 _) ≫
      inv (φ.map (Arc.li r : Vertex.ri0 _ ⟶ Vertex.ri1 _)) ≫
      φ.map (Arc.a1 (side _ r) : Vertex.ri0 _ ⟶ Vertex.r0i _) ≫
      inv (φ.map (Arc.l0 r : Vertex.r01 _ ⟶ Vertex.r0i _)) = 𝟙 _) : M.Full ⥤ D :=
  lift M.Rel φ (by
    rintro _ _ _ _ ⟨r⟩
    simp only [Functor.map_comp, Functor.map_inv, free_lift_map]
    exact H r)

theorem desc_gen (φ : M.Vertex ⥤q D) (H) {a b : M.Vertex} (f : a ⟶ b) :
    (desc φ H).map (gen M.Rel f) = φ.map f :=
  free_lift_map φ f

end Full

/-! ### The free presentation on the vertices `R^{01}_r` and `R^{10}_r` -/

/-- The vertices (17): the `R^{ij}_r` with `{i, j} = {0, 1}`. -/
inductive Vertex₁ : Type u
  | r01 (q : Side M.ti)
  | r10 (q : Side M.ti)

/-- The arrows (18): `a^∞_r`, `Λ⁰_r` and `Λ'¹_r`. -/
inductive Arc₁ : M.Vertex₁ → M.Vertex₁ → Type u
  | ai (q : Side M.ti) : Arc₁ (.r01 q) (.r10 q)
  | L0 (r s : R) (h : s = M.t1 r) : Arc₁ (.r01 (side _ r)) (.r01 (side _ s))
  | L1 (r s : R) (h : s = M.t0 r) : Arc₁ (.r10 (side _ r)) (.r10 (side _ s))

instance : Quiver M.Vertex₁ := ⟨M.Arc₁⟩

section
open Quiver.FreeGroupoid

/-- The relations of redundancy (19). -/
inductive Rel₁ : HomRel (Quiver.FreeGroupoid M.Vertex₁)
  | L0 (r s : R) (h : s = M.t1 r) (h' : r = M.t1 s) :
      Rel₁ ((of _).map (Arc₁.L0 r s h : Vertex₁.r01 _ ⟶ Vertex₁.r01 _) ≫
        (of _).map (Arc₁.L0 s r h' : Vertex₁.r01 _ ⟶ Vertex₁.r01 _)) (𝟙 _)
  | L1 (r s : R) (h : s = M.t0 r) (h' : r = M.t0 s) :
      Rel₁ ((of _).map (Arc₁.L1 r s h : Vertex₁.r10 _ ⟶ Vertex₁.r10 _) ≫
        (of _).map (Arc₁.L1 s r h' : Vertex₁.r10 _ ⟶ Vertex₁.r10 _)) (𝟙 _)

end

/-- The groupoid with the vertices (17), the arrows (18) and the relations (19). -/
@[montpellier "142, 119"]
abbrev Two := PresentedGroupoid M.Rel₁

namespace Two

variable {M}

/-- The arrow `a^∞_r`. -/
def ai (q : Side M.ti) : ob M.Rel₁ (.r01 q) ⟶ ob M.Rel₁ (.r10 q) :=
  gen M.Rel₁ (Arc₁.ai q : Vertex₁.r01 _ ⟶ Vertex₁.r10 _)

variable (M) in
/-- The arrows `Λ⁰_r`. -/
def L0 : PairArrows M.t1 (fun r => ob M.Rel₁ (.r01 (side _ r))) where
  arr r s h := gen M.Rel₁ (Arc₁.L0 r s h : Vertex₁.r01 _ ⟶ Vertex₁.r01 _)
  comp r s h h' := by
    have := CategoryTheory.Quotient.sound M.Rel₁ (Rel₁.L0 r s h h')
    simpa only [Functor.map_comp, Functor.map_id] using! this

variable (M) in
/-- The arrows `Λ'¹_r`. -/
def L1 : PairArrows M.t0 (fun r => ob M.Rel₁ (.r10 (side _ r))) where
  arr r s h := gen M.Rel₁ (Arc₁.L1 r s h : Vertex₁.r10 _ ⟶ Vertex₁.r10 _)
  comp r s h h' := by
    have := CategoryTheory.Quotient.sound M.Rel₁ (Rel₁.L1 r s h h')
    simpa only [Functor.map_comp, Functor.map_id] using! this

variable {D : Type w} [Groupoid.{u} D]

/-- The map of quivers given by the images of the arrows (18). -/
def pre (x y : Side M.ti → D) (a : ∀ q, x q ⟶ y q)
    (A : PairArrows M.t1 fun r => x (side _ r)) (B : PairArrows M.t0 fun r => y (side _ r)) :
    M.Vertex₁ ⥤q D where
  obj
    | .r01 q => x q
    | .r10 q => y q
  map
    | .ai q => a q
    | .L0 r s h => A.arr r s h
    | .L1 r s h => B.arr r s h

/-- The functor on `Two` given by the images of the arrows (18), if they satisfy (19). -/
def desc (x y : Side M.ti → D) (a : ∀ q, x q ⟶ y q)
    (A : PairArrows M.t1 fun r => x (side _ r)) (B : PairArrows M.t0 fun r => y (side _ r)) :
    M.Two ⥤ D :=
  lift M.Rel₁ (pre x y a A B) (by
    rintro _ _ _ _ (⟨r, s, h, h'⟩ | ⟨r, s, h, h'⟩)
    · simp only [Functor.map_comp, free_lift_map]
      exact A.comp r s h h'
    · simp only [Functor.map_comp, free_lift_map]
      exact B.comp r s h h')

theorem desc_gen (x y : Side M.ti → D) (a) (A) (B) {i j : M.Vertex₁} (f : i ⟶ j) :
    (desc x y a A B).map (gen M.Rel₁ f) = (pre x y a A B).map f :=
  free_lift_map _ f

/-- The generators (18) in the first groupoid: the functor from the second presentation to the first
one. The arrows `Λ` go to those of (13). -/
noncomputable def toFull : M.Two ⥤ M.Full :=
  desc (fun q => ob M.Rel (.r01 q)) (fun q => ob M.Rel (.r10 q)) Full.ai
    (Full.Lam0 M) (Full.Lam1' M)

variable (h0 : ∀ r, M.t0 r ≠ r) (h1 : ∀ r, M.t1 r ≠ r)

/-- The map of quivers in the other direction: the vertices on a side of type `0` or `1` go to a
vertex kept, by the choice of a flag on this side, and `λ^∞_r` is given by (12). -/
noncomputable def back : M.Vertex ⥤q M.Two where
  obj
    | .r01 q => ob M.Rel₁ (.r01 q)
    | .r10 q => ob M.Rel₁ (.r10 q)
    | .r1i q => ob M.Rel₁ (.r10 (side _ (rep q)))
    | .ri1 q => ob M.Rel₁ (.r10 (side _ (rep q)))
    | .r0i q => ob M.Rel₁ (.r01 (side _ (rep q)))
    | .ri0 q => ob M.Rel₁ (.r01 (side _ (rep q)))
  map
    | .l0 r => (L0 M).to r _ (rep_or M.t1_inv r)
    | .l1 r => inv ((L1 M).to r _ (rep_or M.t0_inv r))
    | .li r => inv ((L0 M).to r _ (rep_or M.t1_inv r)) ≫ ai (side _ r) ≫
        (L1 M).to r _ (rep_or M.t0_inv r)
    | .a0 q => 𝟙 _
    | .a1 q => 𝟙 _
    | .ai q => ai q

/-- The functor from the first presentation to the second one. -/
noncomputable def ofFull : M.Full ⥤ M.Two :=
  Full.desc back (by intro r; simp [back])

theorem ofFull_l0 (r : R) (q : Side M.t1) (h : side _ r = q) :
    ofFull.map (Full.l0 r q h) = (L0 M).to r (rep q) (h ▸ rep_or M.t1_inv r) := by
  subst h
  exact Full.desc_gen _ _ _

theorem ofFull_l1 (r : R) (q : Side M.t0) (h : side _ r = q) :
    ofFull.map (inv (Full.l1 r q h)) = (L1 M).to r (rep q) (h ▸ rep_or M.t0_inv r) := by
  subst h
  refine (functor_map_inv_of_eq ofFull _ (Full.desc_gen _ _ _)).trans ?_
  exact IsIso.inv_inv (f := (L1 M).to r _ (rep_or M.t0_inv r))

/-- `Λ⁰_r` in the first groupoid, by (13). -/
theorem toFull_L0 (r s : R) (h : s = M.t1 r) :
    toFull.map ((L0 M).arr r s h) =
      Full.l0 r (side _ s) (side_eq h).symm ≫ inv (Full.l0 s (side _ s) rfl) :=
  desc_gen _ _ _ _ _ _

/-- `Λ'¹_r` in the first groupoid, by (13). -/
theorem toFull_L1 (r s : R) (h : s = M.t0 r) :
    toFull.map ((L1 M).arr r s h) =
      inv (Full.l1 r (side _ s) (side_eq h).symm) ≫ inv (inv (Full.l1 s (side _ s) rfl)) :=
  desc_gen _ _ _ _ _ _

theorem toFull_ai (q : Side M.ti) : toFull.map (ai q) = Full.ai q :=
  desc_gen _ _ _ _ _ _

include h0 h1 in
/-- One of the two composites is isomorphic to the identity. -/
theorem nonempty_unit : Nonempty (toFull ⋙ ofFull ≅ 𝟭 M.Two) := by
  refine ⟨natIso (V := M.Vertex₁)
    (fun a => match a with | .r01 q => Iso.refl _ | .r10 q => Iso.refl _) ?_⟩
  rintro _ _ (q | ⟨r, s, h⟩ | ⟨r, s, h⟩)
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (congrArg ofFull.map (toFull_ai q)).trans ?_
    exact Full.desc_gen _ _ _
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (congrArg ofFull.map (toFull_L0 r s h)).trans ?_
    refine (functor_map_comp_inv ofFull _ _ (ofFull_l0 _ _ _) (ofFull_l0 _ _ _)).trans ?_
    exact (L0 M).to_comp_inv M.t1_inv h1 r s _ h _ _
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (congrArg ofFull.map (toFull_L1 r s h)).trans ?_
    refine (functor_map_comp_inv ofFull _ _ (ofFull_l1 _ _ _) (ofFull_l1 _ _ _)).trans ?_
    exact (L1 M).to_comp_inv M.t0_inv h0 r s _ h _ _

theorem toFull_L0_to (r x : R) (h) (q : Side M.t1) (hr : side _ r = q) (hx : side _ x = q) :
    toFull.map ((L0 M).to r x h) =
      (Full.l0 r q hr ≫ inv (Full.l0 x q hx) : ob M.Rel (.r01 _) ⟶ ob M.Rel (.r01 _)) := by
  by_cases e : x = r
  · subst e
    rw [PairArrows.to_self]
    exact (toFull.map_id _).trans
      (by simp : 𝟙 (ob M.Rel _) = Full.l0 x q hx ≫ inv (Full.l0 x q hx))
  · rw [PairArrows.to, dite_eq_right e, toFull_L0]
    subst hx
    rfl

theorem toFull_L1_to (r x : R) (h) (q : Side M.t0) (hr : side _ r = q) (hx : side _ x = q) :
    toFull.map ((L1 M).to r x h) =
      (inv (Full.l1 r q hr) ≫ Full.l1 x q hx : ob M.Rel (.r10 _) ⟶ ob M.Rel (.r10 _)) := by
  by_cases e : x = r
  · subst e
    rw [PairArrows.to_self]
    exact (toFull.map_id _).trans
      (by simp : 𝟙 (ob M.Rel _) = inv (Full.l1 x q hx) ≫ Full.l1 x q hx)
  · rw [PairArrows.to, dite_eq_right e, toFull_L1]
    subst hx
    exact congrArg (_ ≫ ·) IsIso.inv_inv

/-- `λ⁰` for the flag chosen on a side. -/
noncomputable def isoL0 (q : Side M.t1) :
    ob M.Rel (.r01 (side M.ti (rep q))) ≅ ob M.Rel (.r0i q) :=
  asIso (Full.l0 (rep q) q (side_rep q))

/-- `λ¹` for the flag chosen on a side. -/
noncomputable def isoL1 (q : Side M.t0) :
    ob M.Rel (.r1i q) ≅ ob M.Rel (.r10 (side M.ti (rep q))) :=
  asIso (Full.l1 (rep q) q (side_rep q))

/-- The arrows from the vertices kept to the vertices eliminated. -/
noncomputable def counitApp : ∀ a : M.Vertex,
    (ofFull ⋙ toFull).obj (ob M.Rel a) ≅ (𝟭 M.Full).obj (ob M.Rel a)
  | .r01 q => Iso.refl (ob M.Rel (.r01 q))
  | .r10 q => Iso.refl (ob M.Rel (.r10 q))
  | .r1i q => (isoL1 q).symm
  | .ri1 q => (isoL1 q).symm ≪≫ asIso (Full.a0 q)
  | .r0i q => isoL0 q
  | .ri0 q => isoL0 q ≪≫ (asIso (Full.a1 q)).symm

theorem ofFull_gen {a b : M.Vertex} (f : a ⟶ b) : ofFull.map (gen M.Rel f) = back.map f :=
  Full.desc_gen _ _ _

/-- The other composite is isomorphic to the identity. -/
theorem nonempty_counit : Nonempty (ofFull ⋙ toFull ≅ 𝟭 M.Full) := by
  refine ⟨natIso (V := M.Vertex) counitApp ?_⟩
  intro a b f
  refine (eq_whisker (congrArg toFull.map (ofFull_gen f)) _).trans ?_
  obtain (r | r | r | q | q | q) := f
  · refine (eq_whisker (toFull_L0_to _ _ (rep_or M.t1_inv r) _ rfl (side_rep _)) _).trans ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (isoL0 _).inv_hom_id).trans (Category.comp_id _)
  · refine (Category.comp_id _).trans ?_
    refine (functor_map_inv_of_eq toFull _
      (toFull_L1_to _ _ (rep_or M.t0_inv r) _ rfl (side_rep _))).trans ?_
    exact (by simp : inv (inv (Full.l1 r _ rfl) ≫ Full.l1 _ _ (side_rep _)) =
      inv (Full.l1 _ _ (side_rep _)) ≫ Full.l1 r _ rfl)
  · refine (eq_whisker ((toFull.map_comp _ _).trans (congrArg₂ (· ≫ ·)
      (functor_map_inv_of_eq toFull _
        (toFull_L0_to _ _ (rep_or M.t1_inv r) _ rfl (side_rep _)))
      ((toFull.map_comp _ _).trans (congrArg₂ (· ≫ ·) (toFull_ai _)
        (toFull_L1_to _ _ (rep_or M.t0_inv r) _ rfl (side_rep _)))))) _).trans ?_
    exact Full.li_aux r _ _ (side_rep _) (side_rep _)
  · refine (eq_whisker (toFull.map_id _) _).trans ?_
    exact Category.id_comp _
  · refine (eq_whisker (toFull.map_id _) _).trans ?_
    refine (Category.id_comp _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)).symm
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact toFull_ai q

include h0 h1 in
/-- **142, page 119.** The groupoid presented by the vertices (17), the arrows (18) and the
relations of redundancy (19) is equivalent to the first one. -/
@[montpellier "142, 119"]
theorem isEquivalence_toFull : (toFull (M := M)).IsEquivalence := by
  obtain ⟨e⟩ := nonempty_unit h0 h1
  obtain ⟨e'⟩ := nonempty_counit (M := M)
  exact (CategoryTheory.Equivalence.mk toFull ofFull e.symm e').isEquivalence_functor

end Two

end Flags

end Grothendieck.Folder142
