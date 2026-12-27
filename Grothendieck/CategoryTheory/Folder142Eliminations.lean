/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder142Presentations
import Grothendieck.Attr

/-!
# Folder 142, pages 117 and 120: the other presentations of the groupoid of a map

This file continues `Folder142Presentations`, whose conventions it keeps. From the presentation of
page 115 with all the arcs, page 117 eliminates the vertices on the sides of type `1` and the arcs
`a¹_r` that join them. Page 120 goes from the presentation of page 119 to a last one, where only the
vertices `R^{01}_r` are left. Both groupoids are proved equivalent to the ones they come from. As in
the first file, only the groupoids given by generators and relations are compared; that they are the
fundamental groupoid of a surface is not proved.

## Readings

The two pages were read on the facsimile.

* In (16) a first exponent, on the second factor, is struck out twice, over the parenthesis and
  under the brace. The relation is read `Λ'^∞_{τ₁ r} β¹_{τ₁ r} Λ⁰_r (β¹_r)⁻¹ = 1`, with
  `β¹_r = a⁰_r (λ¹_r)⁻¹ a^∞_r`. Its factors then compose, to a loop at `R^{∞1}_r`. The
  exponent of the first `a` in `β¹_r` is written over another and looks like `∞`; the ends require
  `a⁰_r`.
* In (15) the arrows kept near the vertices of type `∞` are the `Λ'^∞_r`, with a prime, as in (16).
* In (21) the factor `Λ'¹_r` seems to carry an exponent `-1`, in a formula written over another. The
  product goes from `R^{01}_r` to `R^{01}_{τ₀ r}`, as the page says, with `Λ'¹_r` itself, or with
  the inverse of `Λ'¹_{τ₀ r}`, which is the same arrow by (19). This is the reading taken here.

## Main results

* `Flags.Four`, `Flags.Four.isEquivalence_toFull`: page 117, the presentation (14), (15), (16);
* `Flags.Four.hex_symm`: the relation (16) for `τ₁ r` follows from the relation for `r`;
* `Flags.One`, `Flags.One.isEquivalence_toTwo`: page 120, the presentation (20), (21), (22).
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace Grothendieck.Folder142.Flags

open PresentedGroupoid

variable {R : Type u} (M : Flags R)

/-! ### One vertex near each vertex of type `0`, on each side of type `∞` -/

/-- The vertices (20): the `R^{01}_r`, one for each side of type `∞`. -/
@[montpellier "142, 120"]
inductive Vertex₂ : Type u
  | r01 (q : Side M.ti)

/-- The arrows (21): `A^{01}_r` and `Λ⁰_r`. -/
@[montpellier "142, 120"]
inductive Arc₂ : M.Vertex₂ → M.Vertex₂ → Type u
  | A (r s : R) (h : s = M.t0 r) : Arc₂ (.r01 (side _ r)) (.r01 (side _ s))
  | L0 (r s : R) (h : s = M.t1 r) : Arc₂ (.r01 (side _ r)) (.r01 (side _ s))

instance : Quiver M.Vertex₂ := ⟨M.Arc₂⟩

section
open Quiver.FreeGroupoid

/-- The relations of redundancy (22). -/
@[montpellier "142, 120"]
inductive Rel₂ : HomRel (Quiver.FreeGroupoid M.Vertex₂)
  | A (r s : R) (h : s = M.t0 r) (h' : r = M.t0 s) :
      Rel₂ ((of _).map (Arc₂.A r s h : Vertex₂.r01 _ ⟶ Vertex₂.r01 _) ≫
        (of _).map (Arc₂.A s r h' : Vertex₂.r01 _ ⟶ Vertex₂.r01 _)) (𝟙 _)
  | L0 (r s : R) (h : s = M.t1 r) (h' : r = M.t1 s) :
      Rel₂ ((of _).map (Arc₂.L0 r s h : Vertex₂.r01 _ ⟶ Vertex₂.r01 _) ≫
        (of _).map (Arc₂.L0 s r h' : Vertex₂.r01 _ ⟶ Vertex₂.r01 _)) (𝟙 _)

end

/-- The groupoid with the vertices (20), the arrows (21) and the relations (22). -/
@[montpellier "142, 120"]
abbrev One := PresentedGroupoid M.Rel₂

namespace One

variable {M}

variable (M) in
/-- The arrows `A^{01}_r`. -/
def A : PairArrows M.t0 (fun r => ob M.Rel₂ (.r01 (side _ r))) where
  arr r s h := gen M.Rel₂ (Arc₂.A r s h : Vertex₂.r01 _ ⟶ Vertex₂.r01 _)
  comp r s h h' := by
    have := CategoryTheory.Quotient.sound M.Rel₂ (Rel₂.A r s h h')
    simpa only [Functor.map_comp, Functor.map_id] using! this

variable (M) in
/-- The arrows `Λ⁰_r`. -/
def L0 : PairArrows M.t1 (fun r => ob M.Rel₂ (.r01 (side _ r))) where
  arr r s h := gen M.Rel₂ (Arc₂.L0 r s h : Vertex₂.r01 _ ⟶ Vertex₂.r01 _)
  comp r s h h' := by
    have := CategoryTheory.Quotient.sound M.Rel₂ (Rel₂.L0 r s h h')
    simpa only [Functor.map_comp, Functor.map_id] using! this

variable {D : Type w} [Groupoid.{u} D]

/-- The map of quivers given by the images of the arrows (21). -/
def pre (x : Side M.ti → D) (A : PairArrows M.t0 fun r => x (side _ r))
    (B : PairArrows M.t1 fun r => x (side _ r)) : M.Vertex₂ ⥤q D where
  obj
    | .r01 q => x q
  map
    | .A r s h => A.arr r s h
    | .L0 r s h => B.arr r s h

/-- The functor on `One` given by the images of the arrows (21), if they satisfy (22). -/
def desc (x : Side M.ti → D) (A : PairArrows M.t0 fun r => x (side _ r))
    (B : PairArrows M.t1 fun r => x (side _ r)) : M.One ⥤ D :=
  lift M.Rel₂ (pre x A B) (by
    rintro _ _ _ _ (⟨r, s, h, h'⟩ | ⟨r, s, h, h'⟩)
    · simp only [Functor.map_comp, free_lift_map]
      exact A.comp r s h h'
    · simp only [Functor.map_comp, free_lift_map]
      exact B.comp r s h h')

theorem desc_gen (x : Side M.ti → D) (A) (B) {i j : M.Vertex₂} (f : i ⟶ j) :
    (desc x A B).map (gen M.Rel₂ f) = (pre x A B).map f :=
  free_lift_map _ f

variable (M) in
/-- The arrows (21) in the preceding groupoid: `A^{01}_r` goes along `a^∞_r`, turns around the
vertex of type `1` by `Λ'¹_r`, and comes back along `a^∞_{τ₀ r}`. -/
@[montpellier "142, 120"]
noncomputable def pathA : PairArrows M.t0 (fun r => ob M.Rel₁ (.r01 (side M.ti r))) where
  arr r s h := Two.ai (side _ r) ≫ (Two.L1 M).arr r s h ≫ inv (Two.ai (side _ s))
  comp r s h h' := by
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [reassoc_of% (Two.L1 M).comp r s h h', IsIso.hom_inv_id]

/-- The generators (21) in the preceding groupoid. -/
noncomputable def toTwo : M.One ⥤ M.Two :=
  desc (fun q => ob M.Rel₁ (.r01 q)) (pathA M) (Two.L0 M)

/-- The functor in the other direction, for which `a^∞_r` becomes an identity. -/
noncomputable def ofTwo : M.Two ⥤ M.One :=
  Two.desc (fun q => ob M.Rel₂ (.r01 q)) (fun q => ob M.Rel₂ (.r01 q)) (fun _ => 𝟙 _) (L0 M) (A M)

theorem toTwo_gen {i j : M.Vertex₂} (f : i ⟶ j) :
    toTwo.map (gen M.Rel₂ f) = (pre (fun q => ob M.Rel₁ (.r01 q)) (pathA M) (Two.L0 M)).map f :=
  desc_gen _ _ _ _

theorem ofTwo_gen {i j : M.Vertex₁} (f : i ⟶ j) :
    ofTwo.map (gen M.Rel₁ f) = (Two.pre (fun q => ob M.Rel₂ (.r01 q))
      (fun q => ob M.Rel₂ (.r01 q)) (fun _ => 𝟙 _) (L0 M) (A M)).map f :=
  Two.desc_gen _ _ _ _ _ _

theorem ofTwo_pathA (r s : R) (h : s = M.t0 r) :
    ofTwo.map ((pathA M).arr r s h) = (A M).arr r s h := by
  refine (ofTwo.map_comp _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (ofTwo_gen _)
    (functor_map_comp_inv ofTwo _ _ (ofTwo_gen _) (ofTwo_gen _))).trans ?_
  exact (by simp : 𝟙 _ ≫ (A M).arr r s h ≫ inv (𝟙 _) = (A M).arr r s h)

/-- One of the two composites is isomorphic to the identity. -/
theorem nonempty_unit : Nonempty (toTwo ⋙ ofTwo ≅ 𝟭 M.One) := by
  refine ⟨natIso (V := M.Vertex₂) (fun a => match a with | .r01 q => Iso.refl _) ?_⟩
  rintro _ _ (⟨r, s, h⟩ | ⟨r, s, h⟩)
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (congrArg ofTwo.map (toTwo_gen _)).trans (ofTwo_pathA r s h)
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (congrArg ofTwo.map (toTwo_gen (Arc₂.L0 r s h : Vertex₂.r01 _ ⟶ Vertex₂.r01 _))).trans
      (ofTwo_gen (Arc₁.L0 r s h : Vertex₁.r01 _ ⟶ Vertex₁.r01 _))

/-- The arrow `a^∞_r`, as an isomorphism. -/
noncomputable def isoAi (q : Side M.ti) : ob M.Rel₁ (.r01 q) ≅ ob M.Rel₁ (.r10 q) :=
  asIso (Two.ai q)

/-- The isomorphisms from the image to a vertex: the vertex `R^{10}_r` is joined to `R^{01}_r`. -/
noncomputable def counitApp : ∀ a : M.Vertex₁,
    (ofTwo ⋙ toTwo).obj (ob M.Rel₁ a) ≅ (𝟭 M.Two).obj (ob M.Rel₁ a)
  | .r01 q => Iso.refl (ob M.Rel₁ (.r01 q))
  | .r10 q => isoAi q

/-- The other composite is isomorphic to the identity. -/
theorem nonempty_counit : Nonempty (ofTwo ⋙ toTwo ≅ 𝟭 M.Two) := by
  refine ⟨natIso (V := M.Vertex₁) counitApp ?_⟩
  intro a b f
  refine (eq_whisker (congrArg toTwo.map (ofTwo_gen f)) _).trans ?_
  obtain (q | ⟨r, s, h⟩ | ⟨r, s, h⟩) := f
  · exact eq_whisker (toTwo.map_id _) _
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact toTwo_gen _
  · refine (eq_whisker (toTwo_gen _) _).trans ?_
    exact (by simp : (Two.ai (side _ r) ≫ (Two.L1 M).arr r s h ≫ inv (Two.ai (side _ s))) ≫
      Two.ai (side _ s) = Two.ai (side _ r) ≫ (Two.L1 M).arr r s h)

/-- **142, page 120.** The groupoid presented by the vertices (20), the arrows (21) and the
relations of redundancy (22) is equivalent to the preceding one. -/
@[montpellier "142, 120"]
theorem isEquivalence_toTwo : (toTwo (M := M)).IsEquivalence := by
  obtain ⟨e⟩ := nonempty_unit (M := M)
  obtain ⟨e'⟩ := nonempty_counit (M := M)
  exact (CategoryTheory.Equivalence.mk toTwo ofTwo e.symm e').isEquivalence_functor

end One

/-! ### The vertices on the sides of type `0` and `∞` -/

/-- The vertices kept on page 117: the `R^{ij}_r` with `i` or `j` equal to `1`. -/
@[montpellier "142, 117"]
inductive Vertex₀ : Type u
  | r01 (q : Side M.ti)
  | r10 (q : Side M.ti)
  | r1i (q : Side M.t0)
  | ri1 (q : Side M.t0)

/-- The arrows (15): `λ¹_r`, `Λ⁰_r`, `Λ'^∞_r`, `a⁰_r` and `a^∞_r`. -/
@[montpellier "142, 117"]
inductive Arc₀ : M.Vertex₀ → M.Vertex₀ → Type u
  | l1 (r : R) : Arc₀ (.r1i (side _ r)) (.r10 (side _ r))
  | L0 (r s : R) (h : s = M.t1 r) : Arc₀ (.r01 (side _ r)) (.r01 (side _ s))
  | Li (r s : R) (h : s = M.t1 r) : Arc₀ (.ri1 (side _ r)) (.ri1 (side _ s))
  | a0 (q : Side M.t0) : Arc₀ (.r1i q) (.ri1 q)
  | ai (q : Side M.ti) : Arc₀ (.r01 q) (.r10 q)

instance : Quiver M.Vertex₀ := ⟨M.Arc₀⟩

section
open Quiver.FreeGroupoid

/-- The path `β¹_r = a⁰_r (λ¹_r)⁻¹ a^∞_r`, in the free groupoid. -/
noncomputable def freeBeta (r : R) :
    (of M.Vertex₀).obj (.r01 (side _ r)) ⟶ (of M.Vertex₀).obj (.ri1 (side _ r)) :=
  (of _).map (Arc₀.ai (side _ r) : Vertex₀.r01 _ ⟶ Vertex₀.r10 _) ≫
    inv ((of _).map (Arc₀.l1 r : Vertex₀.r1i _ ⟶ Vertex₀.r10 _)) ≫
      (of _).map (Arc₀.a0 (side _ r) : Vertex₀.r1i _ ⟶ Vertex₀.ri1 _)

/-- The relations of redundancy (14) for `i = 0` and `i = ∞`, and the relation (16). -/
@[montpellier "142, 117"]
inductive Rel₀ : HomRel (Quiver.FreeGroupoid M.Vertex₀)
  | L0 (r s : R) (h : s = M.t1 r) (h' : r = M.t1 s) :
      Rel₀ ((of _).map (Arc₀.L0 r s h : Vertex₀.r01 _ ⟶ Vertex₀.r01 _) ≫
        (of _).map (Arc₀.L0 s r h' : Vertex₀.r01 _ ⟶ Vertex₀.r01 _)) (𝟙 _)
  | Li (r s : R) (h : s = M.t1 r) (h' : r = M.t1 s) :
      Rel₀ ((of _).map (Arc₀.Li r s h : Vertex₀.ri1 _ ⟶ Vertex₀.ri1 _) ≫
        (of _).map (Arc₀.Li s r h' : Vertex₀.ri1 _ ⟶ Vertex₀.ri1 _)) (𝟙 _)
  | hex (r s : R) (h : s = M.t1 r) (h' : r = M.t1 s) :
      Rel₀ (inv (M.freeBeta r) ≫
        (of _).map (Arc₀.L0 r s h : Vertex₀.r01 _ ⟶ Vertex₀.r01 _) ≫ M.freeBeta s ≫
          (of _).map (Arc₀.Li s r h' : Vertex₀.ri1 _ ⟶ Vertex₀.ri1 _)) (𝟙 _)

end

/-- The groupoid with the vertices of page 117, the arrows (15), and the relations (14) for `i = 0`
and `i = ∞`, and (16). -/
@[montpellier "142, 117"]
abbrev Four := PresentedGroupoid M.Rel₀

namespace Four

variable {M}

/-- The arrow `λ¹_r`. -/
def l1 (r : R) : ob M.Rel₀ (.r1i (side _ r)) ⟶ ob M.Rel₀ (.r10 (side _ r)) :=
  gen M.Rel₀ (Arc₀.l1 r : Vertex₀.r1i _ ⟶ Vertex₀.r10 _)

/-- The arrow `a⁰_r`. -/
def a0 (q : Side M.t0) : ob M.Rel₀ (.r1i q) ⟶ ob M.Rel₀ (.ri1 q) :=
  gen M.Rel₀ (Arc₀.a0 q : Vertex₀.r1i _ ⟶ Vertex₀.ri1 _)

/-- The arrow `a^∞_r`. -/
def ai (q : Side M.ti) : ob M.Rel₀ (.r01 q) ⟶ ob M.Rel₀ (.r10 q) :=
  gen M.Rel₀ (Arc₀.ai q : Vertex₀.r01 _ ⟶ Vertex₀.r10 _)

/-- The arrow `β¹_r = a⁰_r (λ¹_r)⁻¹ a^∞_r`. -/
@[montpellier "142, 117"]
noncomputable def beta (r : R) :
    ob M.Rel₀ (.r01 (side _ r)) ⟶ ob M.Rel₀ (.ri1 (side _ r)) :=
  ai (side _ r) ≫ inv (l1 r) ≫ a0 (side _ r)

variable (M) in
/-- The arrows `Λ⁰_r`. -/
def L0 : PairArrows M.t1 (fun r => ob M.Rel₀ (.r01 (side _ r))) where
  arr r s h := gen M.Rel₀ (Arc₀.L0 r s h : Vertex₀.r01 _ ⟶ Vertex₀.r01 _)
  comp r s h h' := by
    have := CategoryTheory.Quotient.sound M.Rel₀ (Rel₀.L0 r s h h')
    simpa only [Functor.map_comp, Functor.map_id] using! this

variable (M) in
/-- The arrows `Λ'^∞_r`. -/
def Li : PairArrows M.t1 (fun r => ob M.Rel₀ (.ri1 (side _ r))) where
  arr r s h := gen M.Rel₀ (Arc₀.Li r s h : Vertex₀.ri1 _ ⟶ Vertex₀.ri1 _)
  comp r s h h' := by
    have := CategoryTheory.Quotient.sound M.Rel₀ (Rel₀.Li r s h h')
    simpa only [Functor.map_comp, Functor.map_id] using! this

/-- The relation (16), as a loop at `R^{∞1}_r`. -/
@[montpellier "142, 117"]
theorem hex (r s : R) (h : s = M.t1 r) (h' : r = M.t1 s) :
    inv (beta r) ≫ (L0 M).arr r s h ≫ beta s ≫ (Li M).arr s r h' = 𝟙 _ := by
  have := CategoryTheory.Quotient.sound M.Rel₀ (Rel₀.hex r s h h')
  simp only [Functor.map_comp, Functor.map_inv, freeBeta] at this
  exact this

/-- **142, page 117, in the margin.** In any groupoid, with the relations of redundancy, the
relation (16) for `r` gives the relation (16) for `τ₁ r`. -/
@[montpellier "142, 117"]
theorem hex_symm {D : Type w} [Groupoid.{v} D] {t : R → R} {b c : R → D} (A : PairArrows t b)
    (B : PairArrows t c) (β : ∀ r, b r ⟶ c r) (r s : R) (h : s = t r) (h' : r = t s)
    (H : inv (β r) ≫ A.arr r s h ≫ β s ≫ B.arr s r h' = 𝟙 _) :
    inv (β s) ≫ A.arr s r h' ≫ β r ≫ B.arr r s h = 𝟙 _ := by
  have hA := A.comp r s h h'
  have hB := B.comp s r h' h
  have e : A.arr s r h' = inv (A.arr r s h) := (IsIso.inv_eq_of_hom_inv_id hA).symm
  have e' : B.arr r s h = inv (B.arr s r h') := (IsIso.inv_eq_of_hom_inv_id hB).symm
  have hB' : B.arr s r h' = inv (β s) ≫ inv (A.arr r s h) ≫ β r := by
    simp only [IsIso.inv_comp_eq, Category.comp_id] at H
    simp [← H]
  rw [e, e', hB']
  simp

variable {D : Type w} [Groupoid.{u} D]

/-- The functor on `Four` given by the images of the generators, if they satisfy (14) and (16). -/
def desc (φ : M.Vertex₀ ⥤q D)
    (H0 : ∀ r s h h', φ.map (Arc₀.L0 r s h : Vertex₀.r01 _ ⟶ Vertex₀.r01 _) ≫
      φ.map (Arc₀.L0 s r h' : Vertex₀.r01 _ ⟶ Vertex₀.r01 _) = 𝟙 _)
    (Hi : ∀ r s h h', φ.map (Arc₀.Li r s h : Vertex₀.ri1 _ ⟶ Vertex₀.ri1 _) ≫
      φ.map (Arc₀.Li s r h' : Vertex₀.ri1 _ ⟶ Vertex₀.ri1 _) = 𝟙 _)
    (β : ∀ r, φ.obj (.r01 (side _ r)) ⟶ φ.obj (.ri1 (side _ r)))
    (hβ : ∀ r, β r = φ.map (Arc₀.ai (side _ r) : Vertex₀.r01 _ ⟶ Vertex₀.r10 _) ≫
      inv (φ.map (Arc₀.l1 r : Vertex₀.r1i _ ⟶ Vertex₀.r10 _)) ≫
        φ.map (Arc₀.a0 (side _ r) : Vertex₀.r1i _ ⟶ Vertex₀.ri1 _))
    (H : ∀ r s h h', inv (β r) ≫ φ.map (Arc₀.L0 r s h : Vertex₀.r01 _ ⟶ Vertex₀.r01 _) ≫ β s ≫
      φ.map (Arc₀.Li s r h' : Vertex₀.ri1 _ ⟶ Vertex₀.ri1 _) = 𝟙 _) : M.Four ⥤ D :=
  lift M.Rel₀ φ (by
    have key : ∀ r, (Quiver.FreeGroupoid.lift φ).map (M.freeBeta r) = β r := by
      intro r
      simp only [freeBeta, Functor.map_comp, Functor.map_inv, free_lift_map]
      exact (hβ r).symm
    rintro _ _ _ _ (⟨r, s, h, h'⟩ | ⟨r, s, h, h'⟩ | ⟨r, s, h, h'⟩)
    · simp only [Functor.map_comp, free_lift_map]
      exact H0 r s h h'
    · simp only [Functor.map_comp, free_lift_map]
      exact Hi r s h h'
    · simp only [Functor.map_comp, Functor.map_inv, free_lift_map, key]
      exact H r s h h')

/-- The images of the generators (15) in the first groupoid. -/
noncomputable def preFull : M.Vertex₀ ⥤q M.Full where
  obj
    | .r01 q => ob M.Rel (.r01 q)
    | .r10 q => ob M.Rel (.r10 q)
    | .r1i q => ob M.Rel (.r1i q)
    | .ri1 q => ob M.Rel (.ri1 q)
  map
    | .l1 r => Full.l1 r _ rfl
    | .L0 r s h => (Full.Lam0 M).arr r s h
    | .Li r s h => (Full.Lami' M).arr r s h
    | .a0 q => Full.a0 q
    | .ai q => Full.ai q

/-- The relation (12) in terms of `β¹_r = a⁰_r (λ¹_r)⁻¹ a^∞_r`. -/
theorem full_beta (r : R) (q : Side M.t1) (h : side _ r = q) :
    (Full.ai (side _ r) ≫ inv (Full.l1 r _ rfl) ≫ Full.a0 (side _ r) :
      ob M.Rel (.r01 _) ⟶ ob M.Rel (.ri1 _)) =
      Full.l0 r q h ≫ inv (Full.a1 q) ≫ Full.li r q h := by
  rw [Full.li_eq]
  simp

theorem full_hex (r s : R) (h : s = M.t1 r) (h' : r = M.t1 s) :
    inv (Full.ai (side _ r) ≫ inv (Full.l1 r _ rfl) ≫ Full.a0 (side _ r) :
      ob M.Rel (.r01 _) ⟶ ob M.Rel (.ri1 _)) ≫ (Full.Lam0 M).arr r s h ≫
      (Full.ai (side _ s) ≫ inv (Full.l1 s _ rfl) ≫ Full.a0 (side _ s) :
        ob M.Rel (.r01 _) ⟶ ob M.Rel (.ri1 _)) ≫ (Full.Lami' M).arr s r h' = 𝟙 _ := by
  have e : side M.t1 s = side M.t1 r := side_eq h
  rw [IsIso.inv_comp_eq, Category.comp_id, full_beta r _ rfl, full_beta s _ e, Full.Lam0,
    Full.Lami',
    PairArrows.ofSpokes_arr _ r s h _ rfl e, PairArrows.ofSpokes_arr _ s r h' _ e rfl]
  simp

/-- The functor from the presentation of page 117 to the first one. The arrows `Λ` go to those
of (13). -/
noncomputable def toFull : M.Four ⥤ M.Full :=
  desc preFull (fun r s h h' => (Full.Lam0 M).comp r s h h')
    (fun r s h h' => (Full.Lami' M).comp r s h h')
    (fun r => (Full.ai (side _ r) ≫ inv (Full.l1 r _ rfl) ≫ Full.a0 (side _ r) :
      ob M.Rel (.r01 _) ⟶ ob M.Rel (.ri1 _))) (fun _ => rfl) full_hex

theorem toFull_gen {i j : M.Vertex₀} (f : i ⟶ j) : toFull.map (gen M.Rel₀ f) = preFull.map f :=
  free_lift_map _ f

/-- The images of the generators of the first presentation. The vertices eliminated go to a vertex
kept, by the choice of a flag on each side of type `1`; `a¹_r` goes to the inverse of `β¹`. -/
noncomputable def back : M.Vertex ⥤q M.Four where
  obj
    | .r01 q => ob M.Rel₀ (.r01 q)
    | .r10 q => ob M.Rel₀ (.r10 q)
    | .r1i q => ob M.Rel₀ (.r1i q)
    | .ri1 q => ob M.Rel₀ (.ri1 q)
    | .r0i q => ob M.Rel₀ (.r01 (side _ (rep q)))
    | .ri0 q => ob M.Rel₀ (.ri1 (side _ (rep q)))
  map
    | .l0 r => (L0 M).to r _ (rep_or M.t1_inv r)
    | .l1 r => l1 r
    | .li r => inv ((Li M).to r _ (rep_or M.t1_inv r))
    | .a0 q => a0 q
    | .a1 q => inv (beta (rep q))
    | .ai q => ai q

/-- The relation (16) for the arrow from a flag to the flag chosen on its side. -/
theorem hex_to (r x : R) (h) :
    beta r ≫ (Li M).to r x h ≫ inv (beta x) ≫ inv ((L0 M).to r x h) = 𝟙 _ := by
  by_cases e : x = r
  · subst e
    simp [PairArrows.to_self]
  · rw [PairArrows.to, dite_eq_right e, PairArrows.to, dite_eq_right e]
    have h1 := h.resolve_left e
    have H := hex r x h1 (by rw [h1, M.t1_inv])
    have hB := (Li M).comp r x h1 (by rw [h1, M.t1_inv])
    have : (Li M).arr r x h1 = inv (beta r) ≫ (L0 M).arr r x h1 ≫ beta x := by
      rw [← cancel_mono ((Li M).arr x r (by rw [h1, M.t1_inv])), hB, ← H]
      simp
    rw [this]
    simp

/-- The functor from the first presentation to the one of page 117. -/
noncomputable def ofFull : M.Full ⥤ M.Four :=
  Full.desc back (by
    intro r
    refine Eq.trans ?_ (hex_to r _ (rep_or M.t1_inv r))
    exact (by simp [beta] : ai (side _ r) ≫ inv (l1 r) ≫ a0 (side _ r) ≫
      inv (inv ((Li M).to r _ (rep_or M.t1_inv r))) ≫ inv (beta (rep (side _ r))) ≫
        inv ((L0 M).to r _ (rep_or M.t1_inv r)) = beta r ≫ (Li M).to r _ (rep_or M.t1_inv r) ≫
          inv (beta (rep (side _ r))) ≫ inv ((L0 M).to r _ (rep_or M.t1_inv r))))

theorem ofFull_gen {a b : M.Vertex} (f : a ⟶ b) : ofFull.map (gen M.Rel f) = back.map f :=
  Full.desc_gen _ _ _

theorem ofFull_l0 (r : R) (q : Side M.t1) (h : side _ r = q) :
    ofFull.map (Full.l0 r q h) = (L0 M).to r (rep q) (h ▸ rep_or M.t1_inv r) := by
  subst h
  exact ofFull_gen (Arc.l0 r : Vertex.r01 _ ⟶ Vertex.r0i _)

theorem ofFull_li (r : R) (q : Side M.t1) (h : side _ r = q) :
    ofFull.map (inv (Full.li r q h)) = (Li M).to r (rep q) (h ▸ rep_or M.t1_inv r) := by
  subst h
  refine (functor_map_inv_of_eq ofFull _
    (ofFull_gen (Arc.li r : Vertex.ri0 _ ⟶ Vertex.ri1 _))).trans ?_
  exact IsIso.inv_inv (f := (Li M).to r _ (rep_or M.t1_inv r))

/-- One of the two composites is isomorphic to the identity. -/
theorem nonempty_unit (h1 : ∀ r, M.t1 r ≠ r) : Nonempty (toFull ⋙ ofFull ≅ 𝟭 M.Four) := by
  refine ⟨natIso (V := M.Vertex₀) (fun a => match a with
    | .r01 q => Iso.refl _
    | .r10 q => Iso.refl _
    | .r1i q => Iso.refl _
    | .ri1 q => Iso.refl _) ?_⟩
  rintro _ _ (r | ⟨r, s, h⟩ | ⟨r, s, h⟩ | q | q) <;>
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  · refine (congrArg ofFull.map (toFull_gen (M := M)
      (Arc₀.l1 r : Vertex₀.r1i _ ⟶ Vertex₀.r10 _))).trans ?_
    exact ofFull_gen (Arc.l1 r : Vertex.r1i _ ⟶ Vertex.r10 _)
  · refine (congrArg ofFull.map (toFull_gen (M := M)
      (Arc₀.L0 r s h : Vertex₀.r01 _ ⟶ Vertex₀.r01 _))).trans ?_
    refine (functor_map_comp_inv ofFull _ _ (ofFull_l0 _ _ _) (ofFull_l0 _ _ _)).trans ?_
    exact (L0 M).to_comp_inv M.t1_inv h1 r s _ h _ _
  · refine (congrArg ofFull.map (toFull_gen (M := M)
      (Arc₀.Li r s h : Vertex₀.ri1 _ ⟶ Vertex₀.ri1 _))).trans ?_
    refine (functor_map_comp_inv ofFull _ _ (ofFull_li _ _ _) (ofFull_li _ _ _)).trans ?_
    exact (Li M).to_comp_inv M.t1_inv h1 r s _ h _ _
  · refine (congrArg ofFull.map (toFull_gen (M := M)
      (Arc₀.a0 q : Vertex₀.r1i _ ⟶ Vertex₀.ri1 _))).trans ?_
    exact ofFull_gen (Arc.a0 q : Vertex.r1i _ ⟶ Vertex.ri1 _)
  · refine (congrArg ofFull.map (toFull_gen (M := M)
      (Arc₀.ai q : Vertex₀.r01 _ ⟶ Vertex₀.r10 _))).trans ?_
    exact ofFull_gen (Arc.ai q : Vertex.r01 _ ⟶ Vertex.r10 _)

theorem toFull_L0_to (r x : R) (h) (q : Side M.t1) (hr : side _ r = q) (hx : side _ x = q) :
    toFull.map ((L0 M).to r x h) =
      (Full.l0 r q hr ≫ inv (Full.l0 x q hx) : ob M.Rel (.r01 _) ⟶ ob M.Rel (.r01 _)) := by
  by_cases e : x = r
  · subst e
    rw [PairArrows.to_self]
    exact (toFull.map_id _).trans
      (by simp : 𝟙 (ob M.Rel _) = Full.l0 x q hx ≫ inv (Full.l0 x q hx))
  · rw [PairArrows.to, dite_eq_right e]
    refine (toFull_gen (Arc₀.L0 r x (h.resolve_left e) : Vertex₀.r01 _ ⟶ Vertex₀.r01 _)).trans ?_
    exact PairArrows.ofSpokes_arr Full.l0 r x (h.resolve_left e) q hr hx

theorem toFull_Li_to (r x : R) (h) (q : Side M.t1) (hr : side _ r = q) (hx : side _ x = q) :
    toFull.map ((Li M).to r x h) =
      (inv (Full.li r q hr) ≫ Full.li x q hx : ob M.Rel (.ri1 _) ⟶ ob M.Rel (.ri1 _)) := by
  by_cases e : x = r
  · subst e
    rw [PairArrows.to_self]
    exact (toFull.map_id _).trans
      (by simp : 𝟙 (ob M.Rel _) = inv (Full.li x q hx) ≫ Full.li x q hx)
  · rw [PairArrows.to, dite_eq_right e]
    refine (toFull_gen (Arc₀.Li r x (h.resolve_left e) : Vertex₀.ri1 _ ⟶ Vertex₀.ri1 _)).trans ?_
    refine (PairArrows.ofSpokes_arr (fun r q h => inv (Full.li r q h)) r x (h.resolve_left e) q hr
      hx).trans ?_
    exact congrArg (inv (Full.li r q hr) ≫ ·) IsIso.inv_inv

theorem toFull_beta (r : R) (q : Side M.t1) (h : side _ r = q) :
    toFull.map (beta r) = (Full.l0 r q h ≫ inv (Full.a1 q) ≫ Full.li r q h :
      ob M.Rel (.r01 _) ⟶ ob M.Rel (.ri1 _)) := by
  refine Eq.trans ?_ (full_beta r q h)
  refine (toFull.map_comp _ _).trans (congrArg₂ (· ≫ ·)
    (toFull_gen (Arc₀.ai (side _ r) : Vertex₀.r01 _ ⟶ Vertex₀.r10 _)) ?_)
  refine (toFull.map_comp _ _).trans (congrArg₂ (· ≫ ·) ?_
    (toFull_gen (Arc₀.a0 (side _ r) : Vertex₀.r1i _ ⟶ Vertex₀.ri1 _)))
  exact functor_map_inv_of_eq toFull _
    (toFull_gen (Arc₀.l1 r : Vertex₀.r1i _ ⟶ Vertex₀.r10 _))

/-- `λ^∞` for the flag chosen on a side of type `1`. -/
noncomputable def isoLi (q : Side M.t1) :
    ob M.Rel (.ri0 q) ≅ ob M.Rel (.ri1 (side M.t0 (rep q))) :=
  asIso (Full.li (rep q) q (side_rep q))

/-- The isomorphisms from the image of a vertex to this vertex. -/
noncomputable def counitApp : ∀ a : M.Vertex,
    (ofFull ⋙ toFull).obj (ob M.Rel a) ≅ (𝟭 M.Full).obj (ob M.Rel a)
  | .r01 q => Iso.refl (ob M.Rel (.r01 q))
  | .r10 q => Iso.refl (ob M.Rel (.r10 q))
  | .r1i q => Iso.refl (ob M.Rel (.r1i q))
  | .ri1 q => Iso.refl (ob M.Rel (.ri1 q))
  | .r0i q => Two.isoL0 q
  | .ri0 q => (isoLi q).symm

/-- The other composite is isomorphic to the identity. -/
theorem nonempty_counit : Nonempty (ofFull ⋙ toFull ≅ 𝟭 M.Full) := by
  refine ⟨natIso (V := M.Vertex) counitApp ?_⟩
  intro a b f
  refine (eq_whisker (congrArg toFull.map (ofFull_gen f)) _).trans ?_
  obtain (r | r | r | q | q | q) := f
  · refine (eq_whisker (toFull_L0_to _ _ (rep_or M.t1_inv r) _ rfl (side_rep _)) _).trans ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (Two.isoL0 _).inv_hom_id).trans (Category.comp_id _)
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact toFull_gen (Arc₀.l1 r : Vertex₀.r1i _ ⟶ Vertex₀.r10 _)
  · refine (Category.comp_id _).trans ?_
    refine (functor_map_inv_of_eq toFull _
      (toFull_Li_to _ _ (rep_or M.t1_inv r) _ rfl (side_rep _))).trans ?_
    exact (by simp : inv (inv (Full.li r _ rfl) ≫ Full.li _ _ (side_rep _)) =
      inv (Full.li _ _ (side_rep _)) ≫ Full.li r _ rfl)
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact toFull_gen (Arc₀.a0 q : Vertex₀.r1i _ ⟶ Vertex₀.ri1 _)
  · refine (eq_whisker (functor_map_inv_of_eq toFull _
      (toFull_beta _ q (side_rep q))) _).trans ?_
    exact (by simp : inv (Full.l0 (rep q) q (side_rep q) ≫ inv (Full.a1 q) ≫
      Full.li (rep q) q (side_rep q)) ≫ Full.l0 (rep q) q (side_rep q) =
        inv (Full.li (rep q) q (side_rep q)) ≫ Full.a1 q)
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact toFull_gen (Arc₀.ai q : Vertex₀.r01 _ ⟶ Vertex₀.r10 _)

/-- **142, page 117.** The groupoid with the vertices `R^{ij}_r` for which `i` or `j` is `1`, the
arrows (15), the relations (14) for `i = 0` and `i = ∞`, and the relation (16), is equivalent to the
first one. That `τ₁` has no fixed flag is supposed here. -/
@[montpellier "142, 117"]
theorem isEquivalence_toFull (h1 : ∀ r, M.t1 r ≠ r) : (toFull (M := M)).IsEquivalence := by
  obtain ⟨e⟩ := nonempty_unit h1
  obtain ⟨e'⟩ := nonempty_counit (M := M)
  exact (CategoryTheory.Equivalence.mk toFull ofFull e.symm e').isEquivalence_functor

end Four

end Grothendieck.Folder142.Flags
