/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder138Groupoids
import Grothendieck.Attr

/-!
# Folder 142, pages 90 to 92: lifting an automorphism of a groupoid to a covering

Let `P : D → C` be a covering of groupoids with `D` connected, `x₀'` an object of `D` and `x₀` its
image, and let `Θ` be an automorphism of `C` that fixes the objects. The lemma of these pages
decides when `Θ` lifts to `D`, and to a full subgroupoid of `D`.

On the page the lemma starts from a functor `C' → C` of connected groupoids that is injective on the
`π₁` and identifies `C'` with a full subgroupoid of a covering `C̃` of `C`. We start from the
covering; that a functor injective on the `π₁` factors through one is not proved here. A covering is
a functor that is one for the underlying quivers, in the sense of Mathlib: it is bijective on the
arrows with a given source, and on those with a given target.

The page asks that the subgroup `Π₀'` of `Π₀ = π₁(C, x₀)`, image of `π₁(D, x₀')`, be *stable* by
`Θ`. For the lift to be an automorphism this has to be read as `Θ(Π₀') = Π₀'`; with
`Θ(Π₀') ⊆ Π₀'` one gets a functor `D → D` over `Θ`, see `exists_lift_iff`. The two conditions are
the same when `Π₀'` is of finite index, as in the application of page 93, where the covering is
finite. This precision is ours.

## Main results

* `lift_unique`: a lift of `Θ` is determined by the image of one object;
* `exists_isIso_lift_iff`: `Θ` lifts to an automorphism of `D` that fixes `x₀'` if and only if
  `Θ(Π₀') = Π₀'`;
* `exists_isIso_lift_full_iff`: the same for a full subgroupoid;
* `liftEquiv`, `isIso_iff_bijective`: without the condition on `x₀'`, the lifts of `Θ` correspond to
  the maps `Θ̃₀` of the fibre `E₀` of `x₀` to itself with `Θ̃₀(g · x') = Θ(g) · Θ̃₀(x')` (formula
  (46)), and the automorphisms to the bijective ones.
-/

@[expose] public section

open CategoryTheory Grothendieck.Folder138

namespace Grothendieck.Folder142

variable {C D : Type*} [Groupoid C] [Groupoid D]

/-! ### Equality of arrows up to equality of their ends -/

theorem heq_comp {x y z x' y' z' : C} {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'}
    (hx : x = x') (hy : y = y') (hz : z = z') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hx hy hz
  rw [eq_of_heq hf, eq_of_heq hg]

theorem heq_inv {x y x' y' : C} {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x = x') (hy : y = y')
    (hf : HEq f f') : HEq (inv f) (inv f') := by
  subst hx hy
  rw [eq_of_heq hf]

theorem heq_map (Θ : ObjAut C) {x y x' y' : C} {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (hf : HEq f f') : HEq (Θ.map f) (Θ.map f') := by
  subst hx hy
  rw [eq_of_heq hf]

theorem heq_id {x x' : C} (hx : x = x') : HEq (𝟙 x) (𝟙 x') := by
  subst hx
  rfl

theorem heq_functor_map (P : D ⥤ C) {x y x' y' : D} {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (hf : HEq f f') : HEq (P.map f) (P.map f') := by
  subst hx hy
  rw [eq_of_heq hf]

/-! ### Coverings -/

/-- P. 91: the functor `P` is a covering (« vrai revêtement »): for every object `d` of `D`, the
arrows of `D` with source `d` correspond to the arrows of `C` with source `P(d)`, and similarly for
the arrows with target `d`. -/
@[montpellier "142, 91"]
def IsCovering (P : D ⥤ C) : Prop := P.toPrefunctor.IsCovering

/-- P. 91: the functor `F : D → D` lifts the automorphism `Θ` of `C`. -/
@[montpellier "142, 91"]
def IsLift (P : D ⥤ C) (Θ : ObjAut C) (F : D ⥤ D) : Prop := F ⋙ P = P ⋙ Θ.toFunctor

namespace IsLift

variable {P : D ⥤ C} {Θ Θ' : ObjAut C} {F F' : D ⥤ D}

theorem obj (h : IsLift P Θ F) (d : D) : P.obj (F.obj d) = P.obj d := Functor.congr_obj h d

theorem map (h : IsLift P Θ F) {d d' : D} (φ : d ⟶ d') :
    HEq (P.map (F.map φ)) (Θ.map (P.map φ)) := by
  have h1 := Functor.hcongr_hom h φ
  exact h1

theorem of_map (h0 : ∀ d, P.obj (F.obj d) = P.obj d)
    (h1 : ∀ {d d' : D} (φ : d ⟶ d'), HEq (P.map (F.map φ)) (Θ.map (P.map φ))) : IsLift P Θ F :=
  Functor.hext h0 fun _ _ φ => h1 φ

theorem comp (h : IsLift P Θ F) (h' : IsLift P Θ' F') : IsLift P (Θ' * Θ) (F ⋙ F') :=
  of_map (fun d => (h'.obj _).trans (h.obj d)) fun φ =>
    (h'.map (F.map φ)).trans (heq_map Θ' (h.obj _) (h.obj _) (h.map φ))

theorem id : IsLift P 1 (𝟭 D) := rfl

end IsLift

section Covering

variable {P : D ⥤ C} (hP : IsCovering P) (Θ : ObjAut C)

include hP

/-- An arrow of `C` with source `P(d)` has a lift with source `d`. -/
theorem IsCovering.exists_lift {d : D} {x y : C} (hx : P.obj d = x) (f : x ⟶ y) :
    ∃ (d' : D) (φ : d ⟶ d'), P.obj d' = y ∧ HEq (P.map φ) f := by
  subst hx
  obtain ⟨⟨d', φ⟩, h⟩ := (hP.star_bijective d).2 ⟨y, f⟩
  obtain ⟨h1, h2⟩ := Sigma.ext_iff.1 h
  exact ⟨d', φ, h1, h2⟩

/-- The lift is unique. -/
theorem IsCovering.lift_ext {d e d' e' : D} (hd : d = d') {φ : d ⟶ e} {φ' : d' ⟶ e'}
    (he : P.obj e = P.obj e') (h : HEq (P.map φ) (P.map φ')) : e = e' ∧ HEq φ φ' := by
  subst hd
  have h1 : (⟨e, φ⟩ : Quiver.Star d) = ⟨e', φ'⟩ := (hP.star_bijective d).1 (Sigma.ext he h)
  exact Sigma.ext_iff.1 h1

theorem IsCovering.map_injective {d e : D} {φ φ' : d ⟶ e} (h : HEq (P.map φ) (P.map φ')) :
    φ = φ' := eq_of_heq (hP.lift_ext rfl rfl h).2

/-- P. 92: a lift of `Θ` is determined by the image of one object, for `D` connected. -/
@[montpellier "142, 92"]
theorem lift_unique {Θ : ObjAut C} {F F' : D ⥤ D} (hF : IsLift P Θ F) (hF' : IsLift P Θ F')
    {e : D} (he : ∀ d, Nonempty (e ⟶ d)) (h : F.obj e = F'.obj e) : F = F' := by
  have h0 : ∀ {a d : D} (_ : F.obj a = F'.obj a) (φ : a ⟶ d),
      F.obj d = F'.obj d ∧ HEq (F.map φ) (F'.map φ) := fun ha φ =>
    hP.lift_ext ha ((hF.obj _).trans (hF'.obj _).symm) ((hF.map φ).trans (hF'.map φ).symm)
  have h1 : ∀ d, F.obj d = F'.obj d := fun d => (h0 h (he d).some).1
  exact Functor.hext h1 fun a _ φ => (h0 (h1 a) φ).2

/-- The existence of lifts: `Θ` has a lift that sends `e` to `e'`, an object over the same object of
`C`, if and only if `Θ` sends the image of `π₁(D, e)` into the image of `π₁(D, e')`. -/
theorem exists_lift_iff {e e' : D} (he : ∀ d, Nonempty (e ⟶ d)) (hee : P.obj e' = P.obj e) :
    (∃ F, IsLift P Θ F ∧ F.obj e = e') ↔
      ∀ γ : e ⟶ e, ∃ γ' : e' ⟶ e', HEq (P.map γ') (Θ.map (P.map γ)) := by
  constructor
  · rintro ⟨F, hF, rfl⟩ γ
    exact ⟨F.map γ, hF.map γ⟩
  · intro H
    let v : ∀ d, e ⟶ d := fun d => (he d).some
    choose b w hb hw using fun d => hP.exists_lift hee (Θ.map (P.map (v d)))
    -- the lift of `Θ(f)` for every arrow `f`
    have key : ∀ {d d' : D} (φ : d ⟶ d'), ∃ ψ : b d ⟶ b d', HEq (P.map ψ) (Θ.map (P.map φ)) := by
      intro d d' φ
      obtain ⟨γ', hγ'⟩ := H (v d ≫ φ ≫ inv (v d'))
      refine ⟨inv (w d) ≫ γ' ≫ w d', ?_⟩
      have h1 : Θ.map (P.map φ) = inv (Θ.map (P.map (v d))) ≫
          Θ.map (P.map (v d ≫ φ ≫ inv (v d'))) ≫ Θ.map (P.map (v d')) := by
        simp only [Functor.map_comp, ObjAut.map_comp, Functor.map_inv, ObjAut.map_inv,
          Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.inv_hom_id_assoc]
      rw [h1, P.map_comp, P.map_comp, P.map_inv]
      exact heq_comp (hb d) hee (hb d') (heq_inv hee (hb d) (hw d))
        (heq_comp hee hee (hb d') hγ' (hw d'))
    choose m hm using @key
    let F : D ⥤ D :=
      { obj := b
        map := m
        map_id := fun d => hP.map_injective <| by
          refine (hm (𝟙 d)).trans ?_
          rw [P.map_id, P.map_id, ObjAut.map_id]
          exact heq_id (hb d).symm
        map_comp := fun {x y z} φ ψ => hP.map_injective <| by
          refine (hm (φ ≫ ψ)).trans ?_
          rw [P.map_comp, P.map_comp, ObjAut.map_comp]
          exact (heq_comp (hb x) (hb y) (hb z) (hm φ) (hm ψ)).symm }
    refine ⟨F, IsLift.of_map hb hm, ?_⟩
    -- the image of `e`: compare `w e` with the lift of the loop `v e`
    obtain ⟨γ', hγ'⟩ := H (v e)
    exact (hP.lift_ext rfl ((hb e).trans hee.symm) ((hw e).trans hγ'.symm)).1

/-- A functor that lifts `Θ` and has an inverse on both sides lifting `Θ⁻¹` is an isomorphism. -/
theorem isIso_of_lifts {F G : D ⥤ D} (hF : IsLift P Θ F) (hG : IsLift P Θ⁻¹ G) {e e' : D}
    (he : ∀ d, Nonempty (e ⟶ d)) (h1 : F.obj e = e') (h2 : G.obj e' = e) : F.IsIso := by
  have he' : ∀ d, Nonempty (e' ⟶ d) := fun d => ⟨inv (he e').some ≫ (he d).some⟩
  have hFG : F ⋙ G = 𝟭 D := by
    refine lift_unique hP (Θ := 1) ?_ IsLift.id he ((congrArg G.obj h1).trans h2)
    rw [← inv_mul_cancel Θ]
    exact hF.comp hG
  have hGF : G ⋙ F = 𝟭 D := by
    refine lift_unique hP (Θ := 1) ?_ IsLift.id he' ((congrArg F.obj h2).trans h1)
    rw [← mul_inv_cancel Θ]
    exact hG.comp hF
  exact (IsoCat.mk F G hFG.symm hGF).isIso_functor

end Covering

theorem IsLift.exists_inverse {P : D ⥤ C} {Θ : ObjAut C} {F : D ⥤ D} (h : IsLift P Θ F)
    [F.IsIso] : ∃ G : D ⥤ D, F ⋙ G = 𝟭 D ∧ G ⋙ F = 𝟭 D ∧ IsLift P Θ⁻¹ G := by
  let e := F.asIsomorphism
  have h1 : F ⋙ e.inverse = 𝟭 D := e.unit_eq.symm
  have h2 : e.inverse ⋙ F = 𝟭 D := e.counit_eq
  refine ⟨e.inverse, h1, h2, ?_⟩
  have h3 : Θ.toFunctor ⋙ Θ⁻¹.toFunctor = 𝟭 C :=
    Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Θ.invMap_map f)
  have h4 : P = (e.inverse ⋙ P) ⋙ Θ.toFunctor := by
    have : IsLift P Θ F := h
    rw [Functor.assoc, ← this, ← Functor.assoc, h2, Functor.id_comp]
  calc e.inverse ⋙ P = (e.inverse ⋙ P) ⋙ Θ.toFunctor ⋙ Θ⁻¹.toFunctor := by
        rw [h3, Functor.comp_id]
    _ = P ⋙ Θ⁻¹.toFunctor := by rw [← Functor.assoc, ← h4]

/-- P. 91: the subgroup `Π₀'` of `Π₀ = π₁(C, P(e))`, image of `π₁(D, e)`. -/
@[montpellier "142, 91"]
def image (P : D ⥤ C) (e : D) : Subgroup (End (P.obj e)) := (P.mapEnd (X := e)).range

theorem map_image_le_iff {P : D ⥤ C} {Θ : ObjAut C} {e : D} :
    (image P e).map (ObjAut.vertex (P.obj e) Θ).toMonoidHom ≤ image P e ↔
      ∀ γ : e ⟶ e, ∃ γ' : e ⟶ e, HEq (P.map γ') (Θ.map (P.map γ)) := by
  constructor
  · intro h γ
    obtain ⟨γ', hγ'⟩ := h ⟨_, ⟨.of γ, rfl⟩, rfl⟩
    exact ⟨γ'.asHom, heq_of_eq (congrArg End.asHom hγ')⟩
  · rintro h _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    obtain ⟨γ', hγ'⟩ := h γ.asHom
    exact ⟨.of γ', End.ext (eq_of_heq hγ')⟩

theorem map_image_eq_iff {P : D ⥤ C} {Θ : ObjAut C} {e : D} :
    (image P e).map (ObjAut.vertex (P.obj e) Θ).toMonoidHom = image P e ↔
      (image P e).map (ObjAut.vertex (P.obj e) Θ).toMonoidHom ≤ image P e ∧
        (image P e).map (ObjAut.vertex (P.obj e) Θ⁻¹).toMonoidHom ≤ image P e := by
  have h : ∀ g, ObjAut.vertex (P.obj e) Θ (ObjAut.vertex (P.obj e) Θ⁻¹ g) = g := fun g => by
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  have h' : ∀ g, ObjAut.vertex (P.obj e) Θ⁻¹ (ObjAut.vertex (P.obj e) Θ g) = g := fun g => by
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  constructor
  · intro h1
    refine ⟨h1.le, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨k, hk, rfl⟩ := h1.ge hg
    change ObjAut.vertex _ Θ⁻¹ (ObjAut.vertex _ Θ k) ∈ _
    rwa [h']
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 fun g hg => ⟨_, h2 ⟨g, hg, rfl⟩, h g⟩

/-- Pp. 90–92, *Lemme*: for a covering `P : D → C` with `D` connected, an automorphism `Θ` of `C`
that fixes the objects lifts to an automorphism of `D` that fixes `x₀'` if and only if the subgroup
`Π₀'` of `π₁(C, x₀)`, image of `π₁(D, x₀')`, is stable by `Θ`. The lift is unique by
`lift_unique`. -/
@[montpellier "142, 90–92"]
theorem exists_isIso_lift_iff {P : D ⥤ C} (hP : IsCovering P) (Θ : ObjAut C) {e : D}
    (he : ∀ d, Nonempty (e ⟶ d)) :
    (∃ F, IsLift P Θ F ∧ F.IsIso ∧ F.obj e = e) ↔
      (image P e).map (ObjAut.vertex (P.obj e) Θ).toMonoidHom = image P e := by
  rw [map_image_eq_iff, map_image_le_iff, map_image_le_iff, ← exists_lift_iff hP Θ he rfl,
    ← exists_lift_iff hP Θ⁻¹ he rfl]
  constructor
  · rintro ⟨F, hF, hiso, hFe⟩
    obtain ⟨G, hFG, -, hG⟩ := hF.exists_inverse
    refine ⟨⟨F, hF, hFe⟩, G, hG, ?_⟩
    have h := Functor.congr_obj hFG e
    rwa [Functor.comp_obj, hFe] at h
  · rintro ⟨⟨F, hF, hFe⟩, G, hG, hGe⟩
    exact ⟨F, hF, isIso_of_lifts hP Θ hF hG he hFe hGe, hFe⟩

/-! ### Full subgroupoids of a covering -/

section Full

variable (S : ObjectProperty D)

/-- The full subcategory of a groupoid on a set of objects is a groupoid. -/
instance : Groupoid S.FullSubcategory where
  inv f := ObjectProperty.homMk (Groupoid.inv f.hom)
  inv_comp f := ObjectProperty.hom_ext _ (Groupoid.inv_comp f.hom)
  comp_inv f := ObjectProperty.hom_ext _ (Groupoid.comp_inv f.hom)

/-- A lift to a full subgroupoid agrees with a lift to the covering that has the same value at one
object. -/
theorem lift_full_obj {P : D ⥤ C} (hP : IsCovering P) {Θ : ObjAut C} {F : D ⥤ D}
    {F' : S.FullSubcategory ⥤ S.FullSubcategory} (hF : IsLift P Θ F) (hF' : IsLift (S.ι ⋙ P) Θ F')
    {e : S.FullSubcategory} (he : ∀ d, Nonempty (e.obj ⟶ d)) (h : F.obj e.obj = (F'.obj e).obj)
    (d : S.FullSubcategory) : F.obj d.obj = (F'.obj d).obj := by
  obtain ⟨v⟩ := he d.obj
  let v' : e ⟶ d := ObjectProperty.homMk v
  exact (hP.lift_ext (φ := F.map v) (φ' := (F'.map v').hom) h
    ((hF.obj _).trans (hF'.obj d).symm) ((hF.map v).trans (hF'.map v').symm)).1

/-- P. 92: let `D' ⊆ D` be the full subgroupoid on a set `S` of objects containing `x₀'`. Then `Θ`
lifts to an automorphism of `D'` that fixes `x₀'` if and only if it lifts to an automorphism `Θ̃` of
the covering `D` that fixes `x₀'` (which means that `Π₀'` is stable, by `exists_isIso_lift_iff`) and
`S` is stable by `Θ̃`. -/
@[montpellier "142, 92"]
theorem exists_isIso_lift_full_iff {P : D ⥤ C} (hP : IsCovering P) (Θ : ObjAut C)
    (e : S.FullSubcategory) (he : ∀ d, Nonempty (e.obj ⟶ d)) :
    (∃ F' : S.FullSubcategory ⥤ S.FullSubcategory,
        IsLift (S.ι ⋙ P) Θ F' ∧ F'.IsIso ∧ F'.obj e = e) ↔
      ∃ F, IsLift P Θ F ∧ F.IsIso ∧ F.obj e.obj = e.obj ∧ ∀ d, S (F.obj d) ↔ S d := by
  constructor
  · rintro ⟨F', hF', hiso, hFe⟩
    obtain ⟨G', hFG', -, hG'⟩ := hF'.exists_inverse
    have hGe : G'.obj e = e := by
      have h := Functor.congr_obj hFG' e
      rwa [Functor.comp_obj, hFe] at h
    have lift : ∀ (Θ : ObjAut C) (F' : S.FullSubcategory ⥤ S.FullSubcategory),
        IsLift (S.ι ⋙ P) Θ F' → F'.obj e = e → ∃ F, IsLift P Θ F ∧ F.obj e.obj = e.obj := by
      intro Θ F' hF' hFe
      refine (exists_lift_iff hP Θ he rfl).2 fun γ => ?_
      let γ' : e ⟶ e := ObjectProperty.homMk γ
      have h1 := hF'.map γ'
      have h2 := heq_functor_map (S.ι ⋙ P) hFe hFe
        (f := F'.map γ') (f' := eqToHom hFe.symm ≫ F'.map γ' ≫ eqToHom hFe) (by simp)
      exact ⟨(eqToHom hFe.symm ≫ F'.map γ' ≫ eqToHom hFe).hom, h2.symm.trans h1⟩
    obtain ⟨F, hF, hF1⟩ := lift Θ F' hF' hFe
    obtain ⟨G, hG, hG1⟩ := lift Θ⁻¹ G' hG' hGe
    have hFS := lift_full_obj S hP hF hF' he (hF1.trans (congrArg _ hFe).symm)
    have hGS := lift_full_obj S hP hG hG' he (hG1.trans (congrArg _ hGe).symm)
    have hFG : F ⋙ G = 𝟭 D := by
      refine lift_unique hP (Θ := 1) ?_ IsLift.id he ((congrArg G.obj hF1).trans hG1)
      rw [← inv_mul_cancel Θ]
      exact hF.comp hG
    refine ⟨F, hF, isIso_of_lifts hP Θ hF hG he hF1 hG1, hF1, fun d => ⟨fun hd => ?_, fun hd => ?_⟩⟩
    · have h := hGS ⟨F.obj d, hd⟩
      have h1 : G.obj (F.obj d) = d := Functor.congr_obj hFG d
      rw [← h1]
      exact h ▸ (G'.obj ⟨F.obj d, hd⟩).property
    · exact hFS ⟨d, hd⟩ ▸ (F'.obj ⟨d, hd⟩).property
  · rintro ⟨F, hF, hiso, hFe, hS⟩
    let F' : S.FullSubcategory ⥤ S.FullSubcategory :=
      S.lift (S.ι ⋙ F) fun d => (hS d.obj).2 d.property
    refine ⟨F', IsLift.of_map (fun d => hF.obj d.obj) (fun φ => hF.map φ.hom), ?_,
      ObjectProperty.FullSubcategory.ext hFe⟩
    have hbij := hiso.bijective_obj
    exact
      { faithful := inferInstanceAs (S.lift (S.ι ⋙ F) _).Faithful
        full := inferInstanceAs (S.lift (S.ι ⋙ F) _).Full
        bijective_obj := by
          constructor
          · intro d d' h
            exact ObjectProperty.FullSubcategory.ext
              (hbij.1 (congrArg ObjectProperty.FullSubcategory.obj h))
          · intro d
            obtain ⟨a, ha⟩ := hbij.2 d.obj
            exact ⟨⟨a, (hS a).1 (ha ▸ d.property)⟩, ObjectProperty.FullSubcategory.ext ha⟩ }

end Full

/-! ### The action on a fibre -/

section Fibre

/-- P. 92: the fibre `E₀` of the covering at the object `x` of `C`. -/
@[montpellier "142, 92"]
def Fibre (P : D ⥤ C) (x : C) : Type _ := {d : D // P.obj d = x}

variable {P : D ⥤ C} (hP : IsCovering P) {x : C}

/-- The end of the arrow with source `e` that lifts `g`. -/
noncomputable def endpoint (g : End x) (e : Fibre P x) : Fibre P x :=
  ⟨(hP.exists_lift e.property g.asHom).choose,
    (hP.exists_lift e.property g.asHom).choose_spec.choose_spec.1⟩

theorem endpoint_eq_iff (g : End x) (e e' : Fibre P x) :
    endpoint hP g e = e' ↔ ∃ φ : e.val ⟶ e'.val, HEq (P.map φ) g.asHom := by
  obtain ⟨h1, h2⟩ := (hP.exists_lift e.property g.asHom).choose_spec.choose_spec
  constructor
  · rintro rfl
    exact ⟨_, h2⟩
  · rintro ⟨φ, hφ⟩
    exact Subtype.ext (hP.lift_ext rfl (h1.trans e'.property.symm) (h2.trans hφ.symm)).1

/-- P. 92: the fibre `E₀` is a `Π₀`-set: `g` sends `e` to the end of the arrow with source `e` that
lifts `g`. -/
@[montpellier "142, 92"]
noncomputable abbrev fibreAction : MulAction (End x) (Fibre P x) where
  smul g e := endpoint hP g e
  one_smul e := (endpoint_eq_iff hP 1 e e).2 ⟨𝟙 _, by
    rw [P.map_id]
    exact heq_id e.property⟩
  mul_smul g h e := by
    obtain ⟨φ, hφ⟩ := (endpoint_eq_iff hP h e _).1 rfl
    obtain ⟨ψ, hψ⟩ := (endpoint_eq_iff hP g (endpoint hP h e) _).1 rfl
    refine (endpoint_eq_iff hP (g * h) e _).2 ⟨φ ≫ ψ, ?_⟩
    rw [P.map_comp]
    exact heq_comp e.property (endpoint hP h e).property
      (endpoint hP g (endpoint hP h e)).property hφ hψ

/-- P. 92: for `D` connected, `E₀` is a homogeneous `Π₀`-set. -/
@[montpellier "142, 92"]
theorem exists_endpoint_eq (hD : ∀ d d' : D, Nonempty (d ⟶ d')) (e e' : Fibre P x) :
    ∃ g : End x, endpoint hP g e = e' := by
  obtain ⟨φ⟩ := hD e.val e'.val
  refine ⟨.of (eqToHom e.property.symm ≫ P.map φ ≫ eqToHom e'.property),
    (endpoint_eq_iff hP _ e e').2 ⟨φ, ?_⟩⟩
  simp

/-- P. 92, (46): the maps `Θ̃₀ : E₀ → E₀` such that `Θ̃₀(g · x') = Θ(g) · Θ̃₀(x')`. -/
@[montpellier "142, 92"]
def IsCompatible (Θ : ObjAut C) (t : Fibre P x → Fibre P x) : Prop :=
  ∀ g e, t (endpoint hP g e) = endpoint hP (ObjAut.vertex x Θ g) (t e)

/-- The map induced on the fibre by a lift of `Θ`. -/
def IsLift.onFibre {Θ : ObjAut C} {F : D ⥤ D} (hF : IsLift P Θ F) (e : Fibre P x) : Fibre P x :=
  ⟨F.obj e.val, (hF.obj _).trans e.property⟩

theorem IsLift.isCompatible {Θ : ObjAut C} {F : D ⥤ D} (hF : IsLift P Θ F) :
    IsCompatible hP Θ (hF.onFibre (x := x)) := by
  intro g e
  obtain ⟨φ, hφ⟩ := (endpoint_eq_iff hP g e _).1 rfl
  exact ((endpoint_eq_iff hP _ _ _).2 ⟨F.map φ, (hF.map φ).trans
    (heq_map Θ e.property (endpoint hP g e).property hφ : HEq _ (Θ.map g.asHom))⟩).symm

/-- A compatible map is determined by the image of one element. -/
theorem IsCompatible.ext (hD : ∀ d d' : D, Nonempty (d ⟶ d')) {Θ : ObjAut C}
    {t t' : Fibre P x → Fibre P x} (ht : IsCompatible hP Θ t) (ht' : IsCompatible hP Θ t')
    {e : Fibre P x} (h : t e = t' e) : t = t' := by
  funext e'
  obtain ⟨g, rfl⟩ := exists_endpoint_eq hP hD e e'
  rw [ht, ht', h]

/-- P. 92: for `D` connected and `E₀` non-empty, the functors `D → D` that lift `Θ` correspond
exactly to the maps `Θ̃₀ : E₀ → E₀` that satisfy (46). -/
@[montpellier "142, 92"]
noncomputable def liftEquiv (hD : ∀ d d' : D, Nonempty (d ⟶ d')) (Θ : ObjAut C) (e : Fibre P x) :
    {F : D ⥤ D // IsLift P Θ F} ≃ {t : Fibre P x → Fibre P x // IsCompatible hP Θ t} :=
  Equiv.ofBijective (fun F => ⟨F.property.onFibre, F.property.isCompatible hP⟩) <| by
    constructor
    · intro F F' h
      refine Subtype.ext (lift_unique hP F.property F'.property (hD e.val) ?_)
      exact congrArg (fun t => (t.val e).val) h
    · rintro ⟨t, ht⟩
      have h1 : ∃ F, IsLift P Θ F ∧ F.obj e.val = (t e).val := by
        refine (exists_lift_iff hP Θ (hD e.val) ((t e).property.trans e.property.symm)).2
          fun γ => ?_
        let g : End x := .of (eqToHom e.property.symm ≫ P.map γ ≫ eqToHom e.property)
        have hg : HEq (P.map γ) g.asHom := by simp [g]
        have h2 : endpoint hP g e = e := (endpoint_eq_iff hP g e e).2 ⟨γ, hg⟩
        have h3 := ht g e
        rw [h2] at h3
        obtain ⟨γ', hγ'⟩ := (endpoint_eq_iff hP _ _ _).1 h3.symm
        exact ⟨γ', hγ'.trans (heq_map Θ e.property e.property hg).symm⟩
      obtain ⟨F, hF, hFe⟩ := h1
      exact ⟨⟨F, hF⟩, Subtype.ext ((hF.isCompatible hP).ext hP hD ht (Subtype.ext hFe))⟩

theorem liftEquiv_apply (hD : ∀ d d' : D, Nonempty (d ⟶ d')) (Θ : ObjAut C) (e : Fibre P x)
    (F : {F : D ⥤ D // IsLift P Θ F}) (e' : Fibre P x) :
    ((liftEquiv hP hD Θ e F).val e').val = F.val.obj e'.val := rfl

include hP in
/-- P. 92: in `liftEquiv`, the automorphisms of `D` correspond to the bijective maps `Θ̃₀`. -/
@[montpellier "142, 92"]
theorem isIso_iff_bijective (hD : ∀ d d' : D, Nonempty (d ⟶ d')) (Θ : ObjAut C) (e : Fibre P x)
    {F : D ⥤ D} (hF : IsLift P Θ F) :
    F.IsIso ↔ Function.Bijective (hF.onFibre (x := x)) := by
  constructor
  · intro h
    constructor
    · intro a b hab
      exact Subtype.ext (h.bijective_obj.1 (congrArg Subtype.val hab))
    · intro b
      obtain ⟨a, ha⟩ := h.bijective_obj.2 b.val
      exact ⟨⟨a, (hF.obj a).symm.trans ((congrArg P.obj ha).trans b.property)⟩, Subtype.ext ha⟩
  · intro h
    let t := Equiv.ofBijective _ h
    have ht : IsCompatible hP Θ⁻¹ t.symm := by
      intro g a
      rw [Equiv.symm_apply_eq]
      have h1 : t _ = _ := hF.isCompatible hP (ObjAut.vertex x Θ⁻¹ g) (t.symm a)
      rw [h1]
      change _ = endpoint hP _ (t (t.symm a))
      rw [Equiv.apply_symm_apply, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        MulAut.one_apply]
    obtain ⟨⟨G, hG⟩, hGt⟩ := (liftEquiv hP hD Θ⁻¹ e).surjective ⟨t.symm, ht⟩
    have h2 : ∀ a : Fibre P x, G.obj a.val = (t.symm a).val := fun a =>
      congrArg (fun s => (s.val a).val) hGt
    refine isIso_of_lifts hP Θ hF hG (hD e.val) (e' := (t e).val) rfl ?_
    rw [h2, Equiv.symm_apply_apply]

end Fibre

end Grothendieck.Folder142
