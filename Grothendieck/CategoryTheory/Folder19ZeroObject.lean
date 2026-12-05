/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder19
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Yoneda
import Grothendieck.Attr

/-!
# Folder 19, page 79: the constant functor at a zero object

Issue #98, section 3. `Folder19.lean` proves that the chain of adjoints of pages 79–80 can go
on forever in both directions (`chain_adj`, `chain_not_fullyFaithful`) by a construction on
`ℤ ⊕ ℤ`. The lower half of page 79 (not struck; machine reading of 4–5 December 2026, « nul »
flagged) gives the page's own construction:

> OK. On prend `C` une catégorie ayant un objet nul `e`, mais telle que le foncteur constant
> `C → C` défini par `f(x) = e` ne soit pas pl. fidèle, i.e. `C` non une catégorie discrète,
> donc `C` contient au moins `x ≠ e`.
> [Ex. minimal : deux objets `e`, `a`, trois flèches en plus des flèches identiques `u`, `v`,
> `vu = w`, […] `[uv = id_e, uw = u, wv = v]`, […] il faut dire ce qu'est `w²` : on peut
> prendre `w² = id_a` ou `w² = w` au choix.]

(`u : a → e`, `v : e → a`, composition written in the usual order.) This is the page's answer
to its own question: an endofunctor `f`, not fully faithful, isomorphic to its adjoint.

## Main results

* `constAdj`: for a zero object `e` of `C`, the constant functor `f` of value `e` is left
  adjoint to itself, hence both left and right adjoint to itself.
* `const_full`, `const_faithful_iff`: `f` is always full, and it is faithful (so fully
  faithful) iff every object of `C` is a zero object. « `C` contient au moins `x ≠ e` » is
  thus to be read « `C` has an object that is not a zero object ». The page's gloss « `C` non
  une catégorie discrète » is necessary but not sufficient: a category with a zero object and
  two objects, both zero objects (so isomorphic), is not discrete, yet `f` is an equivalence.
* `zeroChain_adj`, `zeroChain_not_fullyFaithful`: for a small `C`, restriction along `f` on
  presheaves, `f^*`, is left and right adjoint to itself, so the constant sequence `f^*`
  indexed by `ℤ` is a chain of adjoints infinite in both directions; if `C` has an object that
  is not a zero object, no term is faithful, hence none fully faithful.
* `comp_idem`, `eq_id_of_sq_eq_id`: with `w = v ∘ u` and `u ∘ v = id_e`, `w` is idempotent;
  so `w² = id_a` forces `w = id_a`. `isZero_of_sq_eq_id`: then `a ≅ e` is a zero object.
  **The page's option `w² = id_a` is therefore not available**: it collapses the example to
  a category with no non-zero object, where `f` is an equivalence. Only `w² = w` gives the
  minimal example.
* `Ex`, `ex_isZero_e`, `ex_not_isZero_a`, `ex_w_sq`, `ex_w_ne_id`, `ex_chain`: the minimal
  example with `w² = w`, built as a category with two objects and three non-identity arrows;
  `e` is a zero object, `a` is not, and the chain of presheaf functors on it is infinite in
  both directions with no term fully faithful.

## Implementation notes

What stays a hypothesis in the general statements: that `e` is a zero object (`IsZero e`,
initial and final), and, for the chain, that `C` is small and has an object that is not a zero
object. The minimal example discharges both. The page's leaf order (80 → 79 → 81, finding
`19-p79-continues-p80-question`) is not used: the statements are the same in either order.

## References

* A. Grothendieck, folder 19, p. 79 (`transcripts/19/batch-04.fr.tex`); findings
  `19-adjoint-chains-length-n` and `19-p79-continues-p80-question`
* Issue #98
-/

@[expose] public section

namespace Grothendieck.Folder19.ObjetNul

open CategoryTheory Limits

section General

universe v u

variable {C : Type u} [Category.{v} C] {e : C}

/-- The constant functor `C → C` of value `e`, `f(x) = e`. -/
abbrev constAt (e : C) : C ⥤ C := (Functor.const C).obj e

/-- **Page 79.** For a zero object `e`, the constant functor of value `e` is left adjoint to
itself (hence also right adjoint to itself). Unit and counit are the zero maps `x → e`,
`e → y`. -/
@[montpellier "19, 79"]
noncomputable def constAdj (he : IsZero e) : constAt e ⊣ constAt e :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun x => he.from_ x, naturality := fun _ _ _ => he.eq_of_tgt _ _ }
      counit := { app := fun y => he.to_ y, naturality := fun _ _ _ => he.eq_of_src _ _ }
      left_triangle := by ext; exact he.eq_of_src _ _
      right_triangle := by ext; exact he.eq_of_src _ _ }

/-- The constant functor at a zero object is full. -/
@[montpellier "19, 79"]
theorem const_full (he : IsZero e) : (constAt e).Full :=
  ⟨fun {x _} _ => ⟨he.from_ x ≫ he.to_ _, he.eq_of_src _ _⟩⟩

/-- An object `x` with `𝟙 x = x → e → x` is a zero object when `e` is. -/
theorem isZero_of_id_eq (he : IsZero e) {x : C} (h : 𝟙 x = he.from_ x ≫ he.to_ x) :
    IsZero x :=
  he.of_iso ⟨he.from_ x, he.to_ x, h.symm, he.eq_of_src _ _⟩

/-- **Page 79.** The constant functor at a zero object `e` is faithful (equivalently, by
`const_full`, fully faithful) iff every object of `C` is a zero object. So it fails to be
fully faithful exactly when `C` has an object that is not a zero object. -/
@[montpellier "19, 79"]
theorem const_faithful_iff (he : IsZero e) : (constAt e).Faithful ↔ ∀ x : C, IsZero x := by
  refine ⟨fun _ x => isZero_of_id_eq he ((constAt e).map_injective (he.eq_of_src _ _)),
    fun h => ⟨fun {x _} _ _ _ => (h x).eq_of_src _ _⟩⟩

end General

section Prefaisceaux

variable {C : Type} [SmallCategory C] {e : C}

/-- The `k`-th functor of the chain on presheaves: restriction along the constant functor at
`e`, the same for every `k`. -/
abbrev zeroChain (e : C) (_ : ℤ) : (Cᵒᵖ ⥤ Type) ⥤ (Cᵒᵖ ⥤ Type) := pre (constAt e)

/-- **Infinite in both directions** (pages 79–80): `zeroChain e k ⊣ zeroChain e (k + 1)` for
every `k ∈ ℤ`; `f^*` is left and right adjoint to itself. Hypothesis: `e` is a zero object. -/
@[montpellier "19, 79–80"]
theorem zeroChain_adj (he : IsZero e) (k : ℤ) :
    Nonempty (zeroChain e k ⊣ zeroChain e (k + 1)) :=
  ⟨preAdj (constAdj he)⟩

/-- If `C` has an object `x` that is not a zero object, restriction along the constant functor
at the zero object `e` is not faithful: `yoneda` of `𝟙 x` and of `x → e → x` restrict to the
same map, every map `e → x` being the zero map. -/
@[montpellier "19, 79–80"]
theorem zeroChain_not_faithful (he : IsZero e) {x : C} (hx : ¬ IsZero x) (k : ℤ) :
    ¬ (zeroChain e k).Faithful := by
  intro _
  refine hx (isZero_of_id_eq he (yoneda.map_injective ((zeroChain e k).map_injective ?_)))
  ext c h; exact he.eq_of_src _ _

/-- **Pages 79–80.** With a zero object `e` and an object that is not a zero object, the chain
`… ⊣ f^* ⊣ f^* ⊣ …` on presheaves is infinite in both directions, and no term is fully
faithful. -/
@[montpellier "19, 79–80"]
theorem zeroChain_not_fullyFaithful (he : IsZero e) {x : C} (hx : ¬ IsZero x) (k : ℤ) :
    ¬ ((zeroChain e k).Full ∧ (zeroChain e k).Faithful) :=
  fun h => zeroChain_not_faithful he hx k h.2

end Prefaisceaux

section Idempotent

universe v u

variable {C : Type u} [Category.{v} C] {e a : C} (u : a ⟶ e) (v : e ⟶ a)

/-- **Page 79, the minimal example.** With `u ∘ v = id_e`, `w = v ∘ u` is idempotent:
`w² = v (u v) u = v u = w`. (In Lean's order, `w = u ≫ v` and `u ∘ v = v ≫ u`.) -/
@[montpellier "19, 79"]
theorem comp_idem (huv : v ≫ u = 𝟙 e) : (u ≫ v) ≫ (u ≫ v) = u ≫ v := by
  simp [reassoc_of% huv]

/-- **Page 79.** Hence the page's option `w² = id_a` forces `w = id_a`. -/
@[montpellier "19, 79"]
theorem eq_id_of_sq_eq_id (huv : v ≫ u = 𝟙 e) (h : (u ≫ v) ≫ (u ≫ v) = 𝟙 a) :
    u ≫ v = 𝟙 a :=
  (comp_idem u v huv).symm.trans h

/-- **Page 79.** Under `w² = id_a`, `u` and `v` are inverse isomorphisms, so `a` is a zero
object when `e` is: the option `w² = id_a` leaves no object other than zero objects, and the
constant functor is then an equivalence. -/
@[montpellier "19, 79"]
theorem isZero_of_sq_eq_id (he : IsZero e) (huv : v ≫ u = 𝟙 e)
    (h : (u ≫ v) ≫ (u ≫ v) = 𝟙 a) : IsZero a :=
  he.of_iso ⟨u, v, eq_id_of_sq_eq_id u v huv h, huv⟩

end Idempotent

section ExempleMinimal

/-- The two objects `e`, `a` of the minimal example. -/
inductive Ex : Type
  | e
  | a

namespace Ex

/-- Arrows of the minimal example: `a → a` has two elements, `true = id_a` and `false = w`;
every other hom-set is a point (`u : a → e`, `v : e → a`, `id_e`). -/
def Hom : Ex → Ex → Type
  | .a, .a => Bool
  | .a, .e => Unit
  | .e, .a => Unit
  | .e, .e => Unit

/-- Identities. -/
def id' : ∀ x : Ex, Hom x x
  | .a => true
  | .e => ()

/-- Composition: `w` absorbs everything, `v ∘ u = w`, and `u ∘ v = id_e`. -/
def comp' : ∀ {x y z : Ex}, Hom x y → Hom y z → Hom x z
  | .a, .a, .a, f, g => f && g
  | .a, .e, .a, _, _ => false
  | .a, .a, .e, _, _ => ()
  | .a, .e, .e, _, _ => ()
  | .e, .a, .a, _, _ => ()
  | .e, .e, .a, _, _ => ()
  | .e, .a, .e, _, _ => ()
  | .e, .e, .e, _, _ => ()

instance : SmallCategory Ex where
  Hom := Hom
  id := id'
  comp := comp'
  id_comp {x y} f := by cases x <;> cases y <;> cases f <;> rfl
  comp_id {x y} f := by cases x <;> cases y <;> cases f <;> rfl
  assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;> cases f <;> cases g <;> cases h <;> rfl

/-- `u : a → e`. -/
def u : (a : Ex) ⟶ e := ()

/-- `v : e → a`. -/
def v : (e : Ex) ⟶ a := ()

/-- `e` is a zero object of the minimal example. -/
@[montpellier "19, 79"]
theorem ex_isZero_e : IsZero (e : Ex) :=
  ⟨fun y => by cases y <;> exact ⟨inferInstanceAs (Unique Unit)⟩,
    fun y => by cases y <;> exact ⟨inferInstanceAs (Unique Unit)⟩⟩

/-- `a` is not a zero object: `id_a ≠ w`. -/
@[montpellier "19, 79"]
theorem ex_not_isZero_a : ¬ IsZero (a : Ex) := fun h =>
  Bool.false_ne_true (h.eq_of_src (show (a : Ex) ⟶ a from false) (𝟙 a))

/-- The relations of the page: `u ∘ v = id_e`, `u ∘ w = u`, `w ∘ v = v`, and `w² = w`. -/
@[montpellier "19, 79"]
theorem ex_relations : v ≫ u = 𝟙 e ∧ (u ≫ v) ≫ u = u ∧ v ≫ (u ≫ v) = v ∧
    (u ≫ v) ≫ (u ≫ v) = u ≫ v :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `w ≠ id_a`: the three arrows `u`, `v`, `w` are new. -/
@[montpellier "19, 79"]
theorem ex_w_ne_id : u ≫ v ≠ 𝟙 a := Bool.false_ne_true

/-- **Page 79, minimal example.** On presheaves on the minimal example, restriction along the
constant functor at `e` gives a chain of adjoints infinite in both directions, none fully
faithful. Nothing stays a hypothesis. -/
@[montpellier "19, 79–80"]
theorem ex_chain (k : ℤ) : Nonempty (zeroChain e k ⊣ zeroChain e (k + 1)) ∧
    ¬ ((zeroChain e k).Full ∧ (zeroChain e k).Faithful) :=
  ⟨zeroChain_adj ex_isZero_e k, zeroChain_not_fullyFaithful ex_isZero_e ex_not_isZero_a k⟩

end Ex

end ExempleMinimal

end Grothendieck.Folder19.ObjetNul
