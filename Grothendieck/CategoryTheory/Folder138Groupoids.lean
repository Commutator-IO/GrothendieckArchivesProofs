/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 138, pages 57 to 61: functors between groupoids and automorphisms of a groupoid

Pages 57 and 58 describe the functors `f : C → C'` from a groupoid `C` to a category `C'` with a
given map `f₀` on the objects. In every connected component `C(i)` a base point `aᵢ` is chosen, and
isomorphisms `u_x : aᵢ → x`; a functor is then the same thing as the isomorphisms `f(u_x)` and the
homomorphisms `φᵢ : Aut(aᵢ) → Aut(f₀(aᵢ))` that it induces.

## Main definitions

* `FunctorOver f₀`: the functors with object map `f₀`;
* `BasePoints C ι`: a choice of base points `aᵢ` and of isomorphisms `u_x`, for `x ≠ aᵢ`;
* `ObjAut C`: the group of automorphisms of `C` that fix the objects (`Aut⁰(C)` on page 59).

## Main results

* `nonempty_functorOver_iff`: Proposition a);
* `BasePoints.functorOverEquiv`: Proposition b). The page takes the product of the
  `Isom(f₀(a_{i(x)}), f₀(x))` over all objects `x`; the factor of `x = aᵢ` is superfluous, since
  `f(u_{aᵢ})` is `φᵢ(u_{aᵢ})`, and the product here is over the `x` that are not base points, as in
  the last formula of page 61;
* `BasePoints.faithful_iff`, `BasePoints.full_and_faithful_iff`, `BasePoints.isEquivalence_iff`,
  `BasePoints.isIso_iff`: Proposition c) and what follows it on page 58;
* `BasePoints.isIso_iff_of_groupoid`, `BasePoints.isEquivalence_iff_of_groupoid`,
  `BasePoints.exists_isIso_iff`, `exists_isIso_of_perm`: page 60;
* `ObjAut.vertex_surjective`, `ObjAut.familyEquiv`: pages 59 and 61, for `C` connected, the
  sequence `1 → Aut⁰(C, a) → Aut⁰(C) → Aut(π_a) → 1` and `Aut⁰(C, a) ≃ ∏_{x ≠ a} π_x`.
-/

@[expose] public section

open CategoryTheory

namespace Grothendieck.Folder138

variable {C C' : Type*} [Groupoid C]

/-- P. 57: the functors `C → C'` with given object map `f₀`. -/
@[montpellier "138, 57", ext]
structure FunctorOver [Category* C'] (f₀ : C → C') where
  /-- The action on the arrows. -/
  map : ∀ {x y : C}, (x ⟶ y) → (f₀ x ⟶ f₀ y)
  /-- Identities are preserved. -/
  map_id : ∀ x, map (𝟙 x) = 𝟙 (f₀ x)
  /-- Compositions are preserved. -/
  map_comp : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z), map (f ≫ g) = map f ≫ map g

namespace FunctorOver

variable [Category* C'] {f₀ : C → C'}

/-- The underlying functor. -/
@[simps]
def toFunctor (F : FunctorOver f₀) : C ⥤ C' where
  obj := f₀
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

/-- Every functor is over its object map. -/
@[simps]
def ofFunctor (F : C ⥤ C') : FunctorOver F.obj where
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

theorem toFunctor_ofFunctor (F : C ⥤ C') : (ofFunctor F).toFunctor = F := rfl

end FunctorOver

/-- P. 57: base points `aᵢ` of the connected components `C(i)` of a groupoid `C`, `i ∈ ι`, and an
isomorphism `u_x : aᵢ → x` for every object `x ≠ aᵢ` of `C(i)`; `p x` is the index of the component
of `x`. -/
@[montpellier "138, 57"]
structure BasePoints (C ι : Type*) [Groupoid C] where
  /-- The index of the component of an object. -/
  p : C → ι
  /-- Two objects linked by an arrow are in the same component. -/
  p_eq : ∀ {x y : C}, (x ⟶ y) → p x = p y
  /-- The base points. -/
  a : ι → C
  /-- The base point `aᵢ` is in the component `i`. -/
  p_a : ∀ i, p (a i) = i
  /-- The isomorphisms from the base points. -/
  u : ∀ x, x ≠ a (p x) → (a (p x) ⟶ x)

/-- The relation « being in the same connected component » in a groupoid. -/
def componentSetoid (C : Type*) [Groupoid C] : Setoid C where
  r x y := Nonempty (x ⟶ y)
  iseqv :=
    { refl := fun x => ⟨𝟙 x⟩
      symm := fun ⟨f⟩ => ⟨inv f⟩
      trans := fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩ }

variable (C) in
/-- Base points exist, the components being indexed by their set `π₀(C)`. -/
theorem nonempty_basePoints : Nonempty (BasePoints C (Quotient (componentSetoid C))) :=
  ⟨{ p := Quotient.mk _
     p_eq := fun f => Quotient.sound ⟨f⟩
     a := Quotient.out
     p_a := Quotient.out_eq
     u := fun x _ => (Quotient.exact (Quotient.out_eq (Quotient.mk (componentSetoid C) x))).some }⟩

/-- An endomorphism in a groupoid as an automorphism. -/
noncomputable def autOf {x : C} (f : x ⟶ x) : Aut x := .of (asIso f)

theorem autOf_comp {x : C} (f g : x ⟶ x) : autOf (f ≫ g) = autOf g * autOf f :=
  Aut.ext (Iso.ext rfl)

theorem autOf_id (x : C) : autOf (𝟙 x) = 1 := Aut.ext (Iso.ext rfl)

theorem autOf_hom {x : C} (g : Aut x) : autOf g.asIso.hom = g := Aut.ext (Iso.ext rfl)

namespace BasePoints

variable {ι : Type*} (B : BasePoints C ι)

open Classical in
/-- The isomorphism `aᵢ → x` for every object `x` of the component `i`; the identity for
`x = aᵢ`. -/
noncomputable def path {i : ι} (x : C) (hx : B.p x = i) : B.a i ⟶ x :=
  if h : x = B.a i then eqToHom h.symm
  else eqToHom (by rw [hx]) ≫ B.u x (by rwa [hx])

theorem path_a (i : ι) : B.path (B.a i) (B.p_a i) = 𝟙 _ := by
  rw [path, dite_eq_left rfl, eqToHom_refl]

theorem path_of_ne (x : C) (hx : x ≠ B.a (B.p x)) : B.path x rfl = B.u x hx := by
  rw [path, dite_eq_right hx, eqToHom_refl, Category.id_comp]

/-- Two objects of the same component are linked by an arrow. -/
theorem nonempty_hom {x y : C} (h : B.p x = B.p y) : Nonempty (x ⟶ y) :=
  ⟨inv (B.path x h) ≫ B.path y rfl⟩

variable [Category* C'] {f₀ : C → C'}

section Build

variable (φ : ∀ i, Aut (B.a i) →* Aut (f₀ (B.a i)))
  (l : ∀ x : {x // x ≠ B.a (B.p x)}, f₀ (B.a (B.p x)) ≅ f₀ x)

open Classical in
/-- The isomorphism `f₀(aᵢ) ≅ f₀(x)` for every `x` of the component `i`, from the data for
`x ≠ aᵢ`. -/
noncomputable def pathImage {i : ι} (x : C) (hx : B.p x = i) : f₀ (B.a i) ≅ f₀ x :=
  if h : x = B.a i then eqToIso (by rw [h])
  else eqToIso (by rw [hx]) ≪≫ l ⟨x, by rwa [hx]⟩

theorem pathImage_a (i : ι) : B.pathImage l (B.a i) (B.p_a i) = Iso.refl _ := by
  rw [pathImage, dite_eq_left rfl, eqToIso_refl]

theorem pathImage_of_ne (x : C) (hx : x ≠ B.a (B.p x)) :
    B.pathImage l x rfl = l ⟨x, hx⟩ := by
  rw [pathImage, dite_eq_right hx, eqToIso_refl, Iso.refl_trans]

/-- The image of an arrow of the component `i`. -/
noncomputable def mapAux (i : ι) {x y : C} (hx : B.p x = i) (hy : B.p y = i) (f : x ⟶ y) :
    f₀ x ⟶ f₀ y :=
  (B.pathImage l x hx).inv ≫ (φ i (autOf (B.path x hx ≫ f ≫ inv (B.path y hy)))).asIso.hom ≫
    (B.pathImage l y hy).hom

theorem mapAux_id (i : ι) {x : C} (hx : B.p x = i) : B.mapAux φ l i hx hx (𝟙 x) = 𝟙 _ := by
  rw [mapAux, Category.id_comp, IsIso.hom_inv_id, autOf_id, map_one]
  simp

theorem mapAux_comp (i : ι) {x y z : C} (hx : B.p x = i) (hy : B.p y = i) (hz : B.p z = i)
    (f : x ⟶ y) (g : y ⟶ z) :
    B.mapAux φ l i hx hz (f ≫ g) = B.mapAux φ l i hx hy f ≫ B.mapAux φ l i hy hz g := by
  have h : B.path x hx ≫ (f ≫ g) ≫ inv (B.path z hz) =
      (B.path x hx ≫ f ≫ inv (B.path y hy)) ≫ B.path y hy ≫ g ≫ inv (B.path z hz) := by simp
  rw [mapAux, h, autOf_comp, map_mul]
  simp [mapAux]

theorem mapAux_congr {i j : ι} (h : i = j) {x y : C} (hx : B.p x = i) (hy : B.p y = i)
    (f : x ⟶ y) : B.mapAux φ l i hx hy f = B.mapAux φ l j (hx.trans h) (hy.trans h) f := by
  subst h
  rfl

/-- The functor defined by homomorphisms `φᵢ` and isomorphisms `l_x`. -/
noncomputable def build : FunctorOver f₀ where
  map {x y} f := B.mapAux φ l (B.p x) rfl (B.p_eq f).symm f
  map_id x := B.mapAux_id φ l _ rfl
  map_comp {x y z} f g := by
    rw [B.mapAux_comp φ l _ rfl (B.p_eq f).symm _ f g,
      B.mapAux_congr φ l (B.p_eq f).symm rfl (B.p_eq g).symm g]

theorem build_map {i : ι} {x y : C} (hx : B.p x = i) (hy : B.p y = i) (f : x ⟶ y) :
    (B.build φ l).map f = B.mapAux φ l i hx hy f :=
  B.mapAux_congr φ l hx rfl _ f

end Build

/-- P. 57, Proposition b): a functor with object map `f₀` is the same thing as a family of
homomorphisms `φᵢ : Aut(aᵢ) → Aut(f₀(aᵢ))` and a family of isomorphisms `f₀(aᵢ) → f₀(x)`, for the
`x` that are not base points; to `f` correspond its restrictions to the `Aut(aᵢ)` and the
`f(u_x)`. -/
@[montpellier "138, 57–58"]
noncomputable def functorOverEquiv (f₀ : C → C') : FunctorOver f₀ ≃
    (∀ i, Aut (B.a i) →* Aut (f₀ (B.a i))) ×
      (∀ x : {x // x ≠ B.a (B.p x)}, f₀ (B.a (B.p x)) ≅ f₀ x) where
  toFun F := (fun i => F.toFunctor.mapAut (B.a i),
    fun x => F.toFunctor.mapIso (asIso (B.u x x.property)))
  invFun d := B.build d.1 d.2
  left_inv F := by
    have h : ∀ {i : ι} (x : C) (hx : B.p x = i),
        B.pathImage (fun x => F.toFunctor.mapIso (asIso (B.u x x.property))) x hx =
          F.toFunctor.mapIso (asIso (B.path x hx)) := by
      rintro _ x rfl
      by_cases hx : x = B.a (B.p x)
      · refine Iso.ext ?_
        rw [pathImage, dite_eq_left hx, eqToIso.hom]
        change _ = F.toFunctor.map (B.path x rfl)
        rw [path, dite_eq_left hx]
        exact (eqToHom_map F.toFunctor _).symm
      · rw [B.pathImage_of_ne _ x hx, B.path_of_ne x hx]
    ext x y f
    change B.mapAux (fun i => F.toFunctor.mapAut (B.a i))
      (fun x => F.toFunctor.mapIso (asIso (B.u x x.property))) _ rfl (B.p_eq f).symm f = F.map f
    unfold mapAux
    rw [h x rfl, h y (B.p_eq f).symm]
    change F.toFunctor.map (inv _) ≫ F.toFunctor.map (_ ≫ _ ≫ _) ≫ F.toFunctor.map _ =
      F.toFunctor.map f
    simp only [← Functor.map_comp, Category.assoc, asIso_hom, IsIso.inv_hom_id,
      Category.comp_id, IsIso.inv_hom_id_assoc]
  right_inv d := by
    refine Prod.ext (funext fun i => MonoidHom.ext fun g => Aut.ext (Iso.ext ?_))
      (funext fun x => Iso.ext ?_)
    · change (B.build d.1 d.2).map g.asIso.hom = _
      have h : B.path (B.a i) (B.p_a i) ≫ g.asIso.hom ≫ inv (B.path (B.a i) (B.p_a i)) =
          g.asIso.hom := by simp only [path_a, IsIso.inv_id, Category.comp_id, Category.id_comp]
      rw [B.build_map d.1 d.2 (B.p_a i) (B.p_a i), mapAux, pathImage_a, h, autOf_hom]
      exact (Category.id_comp _).trans (Category.comp_id _)
    · change (B.build d.1 d.2).map (B.u x x.property) = _
      have h : B.path (B.a _) (B.p_a _) ≫ B.u x x.property ≫ inv (B.path x.val rfl) = 𝟙 _ := by
        simp only [path_a, B.path_of_ne x x.property, IsIso.hom_inv_id, Category.comp_id]
      rw [B.build_map d.1 d.2 (B.p_a _) rfl, mapAux, pathImage_a, h, autOf_id, map_one,
        B.pathImage_of_ne d.2 x x.property]
      exact (Category.id_comp _).trans (Category.id_comp _)

/-! ### Proposition c) and page 58 -/

section Criteria

variable (F : C ⥤ C')

/-- An arrow as a composite of the chosen paths and of an automorphism of the base point. -/
theorem path_comp_autOf {i : ι} {x y : C} (hx : B.p x = i) (hy : B.p y = i) (f : x ⟶ y) :
    inv (B.path x hx) ≫ (B.path x hx ≫ f ≫ inv (B.path y hy)) ≫ B.path y hy = f := by
  simp

/-- P. 58, Proposition c): a functor is faithful if and only if the homomorphisms
`φᵢ : Aut(aᵢ) → Aut(f(aᵢ))` are injective. -/
@[montpellier "138, 58"]
theorem faithful_iff :
    F.Faithful ↔ ∀ i, Function.Injective (F.mapAut (B.a i)) := by
  constructor
  · intro _ i g g' h
    exact Aut.ext (Iso.ext (F.map_injective (congrArg (fun k => k.asIso.hom) h)))
  · intro h
    refine ⟨fun {x y} f f' hf => ?_⟩
    have h1 : autOf (B.path x rfl ≫ f ≫ inv (B.path y (B.p_eq f).symm)) =
        autOf (B.path x rfl ≫ f' ≫ inv (B.path y (B.p_eq f).symm)) := by
      refine h _ (Aut.ext (Iso.ext ?_))
      change F.map (_ ≫ f ≫ _) = F.map (_ ≫ f' ≫ _)
      simp only [Functor.map_comp, hf]
    have h2 := congrArg (fun k => k.asIso.hom) h1
    change B.path x rfl ≫ f ≫ inv _ = B.path x rfl ≫ f' ≫ inv _ at h2
    exact (cancel_mono _).1 ((cancel_epi _).1 h2)

/-- P. 58: a functor is fully faithful if and only if 1° there is no arrow between the images of two
distinct base points, 2° every arrow between the images of two objects of the same component is an
isomorphism, 3° the `φᵢ` are bijective. -/
@[montpellier "138, 58"]
theorem full_and_faithful_iff :
    F.Full ∧ F.Faithful ↔
      (∀ i j, i ≠ j → IsEmpty (F.obj (B.a i) ⟶ F.obj (B.a j))) ∧
        (∀ x y, B.p x = B.p y → ∀ h : F.obj x ⟶ F.obj y, IsIso h) ∧
          ∀ i, Function.Bijective (F.mapAut (B.a i)) := by
  constructor
  · rintro ⟨hfull, hfaith⟩
    refine ⟨fun i j hij => ⟨fun h => hij ?_⟩, fun x y _ h => ?_, fun i =>
      ⟨(B.faithful_iff F).1 hfaith i, fun k => ?_⟩⟩
    · rw [← B.p_a i, B.p_eq (F.preimage h), B.p_a]
    · rw [← F.map_preimage h]
      infer_instance
    · exact ⟨autOf (F.preimage k.asIso.hom), Aut.ext (Iso.ext (F.map_preimage _))⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun {x y} h => ?_⟩, (B.faithful_iff F).2 fun i => (h3 i).1⟩
    have hxy : B.p x = B.p y := by
      by_contra hne
      exact (h1 _ _ hne).false (F.map (B.path x rfl) ≫ h ≫ F.map (inv (B.path y rfl)))
    let k := F.map (B.path x hxy) ≫ h ≫ F.map (inv (B.path y rfl))
    have hk : IsIso k := h2 _ _ rfl k
    obtain ⟨g, hg⟩ := (h3 _).2 (.of (asIso k))
    have hg : F.map g.asIso.hom = k := congrArg (fun k => k.asIso.hom) hg
    refine ⟨inv (B.path x hxy) ≫ g.asIso.hom ≫ B.path y rfl, ?_⟩
    rw [F.map_comp, F.map_comp, hg]
    simp [k]

/-- P. 58: a functor is an equivalence if and only if it is fully faithful and 4° every object of
`C'` is isomorphic to one of the `f(aᵢ)`. -/
@[montpellier "138, 58"]
theorem isEquivalence_iff :
    F.IsEquivalence ↔ (F.Full ∧ F.Faithful) ∧ ∀ x', ∃ i, Nonempty (F.obj (B.a i) ≅ x') := by
  constructor
  · intro _
    refine ⟨⟨inferInstance, inferInstance⟩, fun x' => ?_⟩
    exact ⟨B.p (F.objPreimage x'),
      ⟨F.mapIso (asIso (B.path _ rfl)) ≪≫ F.objObjPreimageIso x'⟩⟩
  · rintro ⟨⟨_, _⟩, h⟩
    have : F.EssSurj := ⟨fun x' => ⟨_, (h x').choose_spec⟩⟩
    exact { }

/-- P. 58: a functor is an isomorphism of categories if and only if 1°, 2°, 3° hold and 4'° the
object map is bijective. -/
@[montpellier "138, 58"]
theorem isIso_iff :
    F.IsIso ↔
      ((∀ i j, i ≠ j → IsEmpty (F.obj (B.a i) ⟶ F.obj (B.a j))) ∧
        (∀ x y, B.p x = B.p y → ∀ h : F.obj x ⟶ F.obj y, IsIso h) ∧
          ∀ i, Function.Bijective (F.mapAut (B.a i))) ∧ Function.Bijective F.obj := by
  rw [← B.full_and_faithful_iff]
  exact ⟨fun h => ⟨⟨h.full, h.faithful⟩, h.bijective_obj⟩,
    fun h => { faithful := h.1.2, full := h.1.1, bijective_obj := h.2 }⟩

end Criteria

/-! ### Page 60: functors between groupoids -/

section Groupoids

variable {D : Type*} [Groupoid D] (F : C ⥤ D)

/-- A functor between groupoids is fully faithful if and only if it is injective on the sets of
connected components and the `φᵢ` are bijective. -/
theorem full_and_faithful_iff_of_groupoid :
    F.Full ∧ F.Faithful ↔ (∀ x y, Nonempty (F.obj x ⟶ F.obj y) → Nonempty (x ⟶ y)) ∧
      ∀ i, Function.Bijective (F.mapAut (B.a i)) := by
  rw [B.full_and_faithful_iff]
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨fun x y hxy => B.nonempty_hom ?_, h3⟩
    obtain ⟨h⟩ := hxy
    by_contra hne
    exact (h1 _ _ hne).false (F.map (B.path x rfl) ≫ h ≫ F.map (inv (B.path y rfl)))
  · rintro ⟨h1, h3⟩
    refine ⟨fun i j hij => ⟨fun h => hij ?_⟩, fun _ _ _ _ => inferInstance, h3⟩
    rw [← B.p_a i, B.p_eq (h1 _ _ ⟨h⟩).some, B.p_a]

/-- P. 60, *NB*: a functor between groupoids is an equivalence if and only if a) it induces a
bijection on the sets of connected components and c) the `φᵢ` are bijective. -/
@[montpellier "138, 60"]
theorem isEquivalence_iff_of_groupoid :
    F.IsEquivalence ↔
      ((∀ x y, Nonempty (F.obj x ⟶ F.obj y) → Nonempty (x ⟶ y)) ∧
        ∀ x', ∃ x, Nonempty (F.obj x ⟶ x')) ∧
          ∀ i, Function.Bijective (F.mapAut (B.a i)) := by
  rw [B.isEquivalence_iff, B.full_and_faithful_iff_of_groupoid, and_right_comm]
  refine and_congr_left fun _ => and_congr_right fun _ => forall_congr' fun x' => ?_
  constructor
  · rintro ⟨i, ⟨h⟩⟩
    exact ⟨_, ⟨h.hom⟩⟩
  · rintro ⟨x, ⟨h⟩⟩
    exact ⟨B.p x, ⟨asIso (F.map (B.path x rfl) ≫ h)⟩⟩

/-- P. 60, first corollary: a functor between groupoids is an isomorphism if and only if a) it
induces a bijection on the sets of connected components, b) it is bijective on the objects, c) the
`φᵢ` are bijective. (Surjectivity in a) follows from b).) -/
@[montpellier "138, 60"]
theorem isIso_iff_of_groupoid :
    F.IsIso ↔
      ((∀ x y, Nonempty (F.obj x ⟶ F.obj y) → Nonempty (x ⟶ y)) ∧
        ∀ x', ∃ x, Nonempty (F.obj x ⟶ x')) ∧
          Function.Bijective F.obj ∧ ∀ i, Function.Bijective (F.mapAut (B.a i)) := by
  rw [B.isIso_iff, ← B.full_and_faithful_iff, B.full_and_faithful_iff_of_groupoid]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, fun x' => ?_⟩, h3, h2⟩
    obtain ⟨x, rfl⟩ := h3.2 x'
    exact ⟨x, ⟨𝟙 _⟩⟩
  · rintro ⟨⟨h1, -⟩, h3, h2⟩
    exact ⟨⟨h1, h2⟩, h3⟩

/-- P. 60, second corollary: a map `f₀` between the sets of objects of two groupoids comes from an
isomorphism if and only if a) it is bijective, b) it transforms the relation of being in the same
connected component into the similar relation, c) for every `i`, `Aut(f₀(aᵢ))` is isomorphic to
`Aut(aᵢ)`. -/
@[montpellier "138, 60"]
theorem exists_isIso_iff (f₀ : C → D) :
    (∃ F : FunctorOver f₀, F.toFunctor.IsIso) ↔
      Function.Bijective f₀ ∧ (∀ x y, Nonempty (x ⟶ y) ↔ Nonempty (f₀ x ⟶ f₀ y)) ∧
        ∀ i, Nonempty (Aut (B.a i) ≃* Aut (f₀ (B.a i))) := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := (B.isIso_iff_of_groupoid F.toFunctor).1 hF
    exact ⟨h2, fun x y => ⟨fun ⟨f⟩ => ⟨F.map f⟩, h1 x y⟩,
      fun i => ⟨MulEquiv.ofBijective _ (h3 i)⟩⟩
  · rintro ⟨h1, h2, h3⟩
    let d : (∀ i, Aut (B.a i) →* Aut (f₀ (B.a i))) ×
        (∀ x : {x // x ≠ B.a (B.p x)}, f₀ (B.a (B.p x)) ≅ f₀ x) :=
      (fun i => (h3 i).some.toMonoidHom, fun x => asIso ((h2 _ _).1 ⟨B.u x x.property⟩).some)
    refine ⟨(B.functorOverEquiv f₀).symm d, (B.isIso_iff_of_groupoid _).2
      ⟨⟨fun x y => (h2 x y).2, fun x' => ?_⟩, h1, fun i => ?_⟩⟩
    · obtain ⟨x, rfl⟩ := h1.2 x'
      exact ⟨x, ⟨𝟙 _⟩⟩
    · have h4 : ∀ g, ((B.functorOverEquiv f₀).symm d).toFunctor.mapAut (B.a i) g =
          (h3 i).some g :=
        DFunLike.congr_fun (congrFun (congrArg Prod.fst
          ((B.functorOverEquiv f₀).apply_symm_apply d)) i)
      exact (funext h4 : _ = ⇑(h3 i).some) ▸ (h3 i).some.bijective

end Groupoids

end BasePoints

/-- P. 57, Proposition a): there is a functor with object map `f₀` if and only if `f₀` sends two
isomorphic objects to isomorphic objects. -/
@[montpellier "138, 57"]
theorem nonempty_functorOver_iff [Category* C'] (f₀ : C → C') :
    Nonempty (FunctorOver f₀) ↔ ∀ x y : C, Nonempty (x ⟶ y) → Nonempty (f₀ x ≅ f₀ y) := by
  constructor
  · rintro ⟨F⟩ x y ⟨f⟩
    exact ⟨F.toFunctor.mapIso (asIso f)⟩
  · intro h
    obtain ⟨B⟩ := nonempty_basePoints C
    exact ⟨(B.functorOverEquiv f₀).symm
      (fun _ => 1, fun x => (h _ _ ⟨B.u x x.property⟩).some)⟩

/-- P. 60: for `C` connected, `Aut(C) → 𝔖_{C₀}` is surjective: every permutation of the objects
comes from an automorphism. The page does not repeat the hypothesis that `C` is connected, without
which only the permutations respecting the components and the groups `Aut(x)` are obtained. -/
@[montpellier "138, 60"]
theorem exists_isIso_of_perm (hC : ∀ x y : C, Nonempty (x ⟶ y)) (σ : Equiv.Perm C) :
    ∃ F : FunctorOver σ, F.toFunctor.IsIso := by
  obtain ⟨B⟩ := nonempty_basePoints C
  exact (B.exists_isIso_iff σ).2 ⟨σ.bijective, fun x y => iff_of_true (hC _ _) (hC _ _),
    fun i => ⟨(asIso (hC _ _).some).conjAut⟩⟩

/-! ### Pages 59 and 61: automorphisms fixing the objects -/

variable (C) in
/-- P. 59: the group `Aut⁰(C)` of the automorphisms of the groupoid `C` that induce the identity on
the objects. -/
@[montpellier "138, 59", ext]
structure ObjAut where
  /-- The action on the arrows. -/
  map : ∀ {x y : C}, (x ⟶ y) → (x ⟶ y)
  /-- The inverse action. -/
  invMap : ∀ {x y : C}, (x ⟶ y) → (x ⟶ y)
  /-- `invMap` is a left inverse. -/
  invMap_map : ∀ {x y : C} (f : x ⟶ y), invMap (map f) = f
  /-- `invMap` is a right inverse. -/
  map_invMap : ∀ {x y : C} (f : x ⟶ y), map (invMap f) = f
  /-- Compositions are preserved. -/
  map_comp : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z), map (f ≫ g) = map f ≫ map g

namespace ObjAut

/-- Two automorphisms with the same action on the arrows are equal. -/
theorem ext_map {θ ψ : ObjAut C} (h : ∀ {x y : C} (f : x ⟶ y), θ.map f = ψ.map f) : θ = ψ := by
  refine ObjAut.ext ?_ ?_
  · funext x y f
    exact h f
  · funext x y f
    rw [← ψ.invMap_map (θ.invMap f), ← h, θ.map_invMap]

instance : Mul (ObjAut C) where
  mul θ ψ :=
    { map := fun f => θ.map (ψ.map f)
      invMap := fun f => ψ.invMap (θ.invMap f)
      invMap_map := fun f => by rw [θ.invMap_map, ψ.invMap_map]
      map_invMap := fun f => by rw [ψ.map_invMap, θ.map_invMap]
      map_comp := fun f g => by rw [ψ.map_comp, θ.map_comp] }

instance : One (ObjAut C) where
  one := ⟨fun f => f, fun f => f, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

instance : Inv (ObjAut C) where
  inv θ :=
    { map := θ.invMap
      invMap := θ.map
      invMap_map := θ.map_invMap
      map_invMap := θ.invMap_map
      map_comp := fun f g => by
        rw [← θ.invMap_map (θ.invMap f ≫ θ.invMap g), θ.map_comp, θ.map_invMap, θ.map_invMap] }

/-- The composition of automorphisms. -/
instance : Group (ObjAut C) where
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel θ := ext_map fun f => θ.invMap_map f

@[simp] theorem mul_map (θ ψ : ObjAut C) {x y : C} (f : x ⟶ y) :
    (θ * ψ).map f = θ.map (ψ.map f) := rfl

@[simp] theorem one_map {x y : C} (f : x ⟶ y) : (1 : ObjAut C).map f = f := rfl

@[simp] theorem map_id (θ : ObjAut C) (x : C) : θ.map (𝟙 x) = 𝟙 x := by
  have h := θ.map_comp (𝟙 x) (𝟙 x)
  rw [Category.comp_id] at h
  exact (cancel_epi (θ.map (𝟙 x))).1 (h.symm.trans (Category.comp_id _).symm)

theorem map_inv (θ : ObjAut C) {x y : C} (f : x ⟶ y) : θ.map (inv f) = inv (θ.map f) := by
  refine IsIso.eq_inv_of_hom_inv_id ?_
  rw [← θ.map_comp, IsIso.hom_inv_id, map_id]

/-- The underlying functor, which is an isomorphism of categories. -/
@[simps]
def toFunctor (θ : ObjAut C) : C ⥤ C where
  obj x := x
  map := θ.map
  map_id := θ.map_id
  map_comp := θ.map_comp

instance (θ : ObjAut C) : θ.toFunctor.IsIso where
  faithful := ⟨fun {_ _} f g h => by rw [← θ.invMap_map f, ← θ.invMap_map g]; exact congrArg _ h⟩
  full := ⟨fun f => ⟨θ.invMap f, θ.map_invMap f⟩⟩
  bijective_obj := Function.bijective_id

/-- The action on the group of automorphisms of an object, with the composition of the page:
`g g'` is `g'` followed by `g`. -/
def vertex (a : C) : ObjAut C →* MulAut (End a) where
  toFun θ :=
    { toFun := fun g => .of (θ.map g.asHom)
      invFun := fun g => .of (θ.invMap g.asHom)
      left_inv := fun _ => End.ext (θ.invMap_map _)
      right_inv := fun _ => End.ext (θ.map_invMap _)
      map_mul' := fun _ _ => End.ext (θ.map_comp _ _) }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The automorphism `f ↦ g_y ∘ f ∘ g_x⁻¹` defined by a family of elements `g_x ∈ Aut(x)`. -/
@[simps]
noncomputable def ofFamily (g : ∀ x : C, End x) : ObjAut C where
  map {x y} f := inv (g x).asHom ≫ f ≫ (g y).asHom
  invMap {x y} f := (g x).asHom ≫ f ≫ inv (g y).asHom
  invMap_map f := by simp
  map_invMap f := by simp
  map_comp f g := by simp

variable {a : C}

open Classical in
/-- P. 59: for `C` connected, `Aut⁰(C) → Aut(π_a)` is surjective. -/
@[montpellier "138, 59"]
theorem vertex_surjective (ha : ∀ x, Nonempty (a ⟶ x)) :
    Function.Surjective (vertex (C := C) a) := by
  intro φ
  let u : ∀ x, a ⟶ x := fun x => if h : a = x then eqToHom h else (ha x).some
  have hu : u a = 𝟙 a := (dite_eq_left rfl).trans (eqToHom_refl _ _)
  let ψ : MulAut (End a) → ∀ {x y : C}, (x ⟶ y) → (x ⟶ y) := fun φ x y f =>
    inv (u x) ≫ (φ (.of (u x ≫ f ≫ inv (u y)))).asHom ≫ u y
  have hψ : ∀ φ : MulAut (End a), ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z),
      ψ φ (f ≫ g) = ψ φ f ≫ ψ φ g := by
    intro φ x y z f g
    have h : (.of (u x ≫ (f ≫ g) ≫ inv (u z)) : End a) =
        .of (u y ≫ g ≫ inv (u z)) * .of (u x ≫ f ≫ inv (u y)) := End.ext (by simp)
    simp only [ψ]
    rw [h, map_mul]
    simp
  have hinv : ∀ φ φ' : MulAut (End a), (∀ g, φ (φ' g) = g) → ∀ {x y : C} (f : x ⟶ y),
      ψ φ (ψ φ' f) = f := by
    intro φ φ' h x y f
    have h1 : (.of (u x ≫ ψ φ' f ≫ inv (u y)) : End a) = φ' (.of (u x ≫ f ≫ inv (u y))) :=
      End.ext (by simp [ψ])
    change inv (u x) ≫ (φ (.of (u x ≫ ψ φ' f ≫ inv (u y)))).asHom ≫ u y = f
    rw [h1, h]
    simp
  refine ⟨⟨ψ φ, ψ φ⁻¹, hinv φ⁻¹ φ φ.symm_apply_apply, hinv φ φ⁻¹ φ.apply_symm_apply, hψ φ⟩,
    MulEquiv.ext fun g => End.ext ?_⟩
  change ψ φ g.asHom = _
  simp only [ψ, hu, IsIso.inv_id, Category.comp_id, Category.id_comp]

/-- P. 59: the group `Aut⁰(C, a)` of the automorphisms of `C` that induce the identity on the
objects and on `Aut(a)`. -/
@[montpellier "138, 59"]
def fixing (a : C) : Subgroup (ObjAut C) := (vertex a).ker

theorem mem_fixing {θ : ObjAut C} : θ ∈ fixing a ↔ ∀ g : a ⟶ a, θ.map g = g := by
  constructor
  · intro h g
    exact congrArg End.asHom (DFunLike.congr_fun (MonoidHom.mem_ker.1 h) (.of g))
  · intro h
    exact MonoidHom.mem_ker.2 (MulEquiv.ext fun g => End.ext (h g.asHom))

open Classical in
/-- A family indexed by the objects `x ≠ a`, completed by `1` at `a`. -/
noncomputable def extend (g : ∀ x : {x : C // x ≠ a}, End x.val) (x : C) : End x :=
  if h : x = a then 1 else g ⟨x, h⟩

theorem extend_self (g : ∀ x : {x : C // x ≠ a}, End x.val) : extend g a = 1 := dite_eq_left rfl

theorem extend_of_ne (g : ∀ x : {x : C // x ≠ a}, End x.val) (x : {x : C // x ≠ a}) :
    extend g x = g x := dite_eq_right x.property

theorem extend_mul (g h : ∀ x : {x : C // x ≠ a}, End x.val) (x : C) :
    extend (g * h) x = extend g x * extend h x := by
  by_cases hx : x = a
  · subst hx
    rw [extend_self, extend_self, extend_self, one_mul]
  · have h1 := fun k => extend_of_ne (a := a) k ⟨x, hx⟩
    rw [h1, h1, h1, Pi.mul_apply]

/-- The homomorphism from the product of the `Aut(x)`, `x ≠ a`, to `Aut⁰(C, a)`. -/
noncomputable def familyHom (a : C) : (∀ x : {x : C // x ≠ a}, End x.val) →* fixing a where
  toFun g := ⟨ofFamily (extend g), mem_fixing.2 fun f => by simp [extend_self]⟩
  map_one' := by
    refine Subtype.ext (ext_map fun {x y} f => ?_)
    have h : ∀ x, extend (1 : ∀ x : {x : C // x ≠ a}, End x.val) x = 1 := fun x => by
      have := extend_mul (a := a) 1 1 x
      rw [one_mul] at this
      exact left_eq_mul.1 this
    simp [h]
  map_mul' g h := by
    refine Subtype.ext (ext_map fun {x y} f => ?_)
    simp [extend_mul]

/-- P. 61: for `C` connected, `Aut⁰(C, a)` is isomorphic to the product of the groups
`π_x = Aut(x)` over the objects `x ≠ a`. -/
@[montpellier "138, 61"]
theorem familyHom_bijective (ha : ∀ x, Nonempty (a ⟶ x)) : Function.Bijective (familyHom a) := by
  constructor
  · intro g h hgh
    funext x
    have h1 : (ofFamily (extend g)).map (ha x).some = (ofFamily (extend h)).map (ha x).some :=
      congrArg (fun θ : fixing a => θ.val.map (ha x).some) hgh
    simp only [ofFamily_map, extend_self, End.one_asHom, IsIso.inv_id, Category.id_comp,
      extend_of_ne] at h1
    exact End.ext ((cancel_epi _).1 h1)
  · rintro ⟨θ, hθ⟩
    let g : ∀ x : {x : C // x ≠ a}, End x.val := fun x =>
      .of (inv (ha x).some ≫ θ.map (ha x).some)
    have hg : ∀ x (v : a ⟶ x), θ.map v = v ≫ (extend g x).asHom := by
      intro x v
      by_cases hx : x = a
      · subst hx
        rw [extend_self, mem_fixing.1 hθ, End.one_asHom, Category.comp_id]
      · have h1 : v = (v ≫ inv (ha x).some) ≫ (ha x).some := by simp
        rw [extend_of_ne g ⟨x, hx⟩]
        conv_lhs => rw [h1, θ.map_comp, mem_fixing.1 hθ]
        simp [g]
    refine ⟨g, Subtype.ext (ext_map fun {x y} f => ?_)⟩
    have h2 := hg y ((ha x).some ≫ f)
    rw [θ.map_comp, hg x, Category.assoc, Category.assoc] at h2
    have h3 := (cancel_epi _).1 h2
    change inv (extend g x).asHom ≫ f ≫ (extend g y).asHom = θ.map f
    rw [← h3, IsIso.inv_hom_id_assoc]

/-- P. 61: the isomorphism `∏_{x ≠ a} π_x ≃ Aut⁰(C, a)`, for `C` connected. -/
@[montpellier "138, 61"]
noncomputable def familyEquiv (ha : ∀ x, Nonempty (a ⟶ x)) :
    (∀ x : {x : C // x ≠ a}, End x.val) ≃* fixing a :=
  MulEquiv.ofBijective _ (familyHom_bijective ha)

end ObjAut

end Grothendieck.Folder138
