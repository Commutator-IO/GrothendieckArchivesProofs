/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.FlatQuotientSpace
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# The action of a group on the quotient by an invariant relation

Let `G` be a group object and `R` a flat equivalence relation on `G`, stable under left
translations: if `x` and `y` are equivalent then so are `g x` and `g y`. Then `G` acts on the left
on the quotient `G/R` of the fppf sheaf `G`, in such a way that the projection commutes with
translations. The case of a subgroup `H`, with `x` equivalent to `x h`, gives the action of `G`
on `G/H`, the points of which are the left cosets `x H`.

The action is stated on points: for every scheme `T` of the site, the group `G(T)` acts on
`(G/R)(T)`, compatibly with base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe v u w

namespace Buffalo.FlatQuotient

/-! ## Maps from the target of a locally surjective map -/

section Descent

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {P F F' : Cᵒᵖ ⥤ Type w}

/-- Two maps from the target of a locally surjective map to a sheaf are equal as soon as they
agree on the source. -/
theorem hom_ext_of_isLocallySurjective (hF' : Presheaf.IsSheaf J F') (π : P ⟶ F)
    (hπ : Presheaf.IsLocallySurjective J π) {a b : F ⟶ F'} (h : π ≫ a = π ≫ b) : a = b := by
  ext T x
  refine (((isSheaf_iff_isSheaf_of_type J F').1 hF').isSeparated _
    (Presheaf.imageSieve_mem J π x)).ext ?_
  rintro V f ⟨y, hy⟩
  have h₁ := ConcreteCategory.congr_hom (a.naturality f.op) x
  have h₂ := ConcreteCategory.congr_hom (b.naturality f.op) x
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) y
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h₁ h₂ h₃
  exact h₁.symm.trans ((congrArg _ hy.symm).trans (h₃.trans ((congrArg _ hy).trans h₂)))

/-- A map to a sheaf which takes equal values on the elements with the same image by a locally
surjective map factors through that map. -/
theorem exists_desc (hF' : Presheaf.IsSheaf J F') (π : P ⟶ F)
    (hπ : Presheaf.IsLocallySurjective J π) (φ : P ⟶ F')
    (h : ∀ (T : C) (x y : P.obj (op T)), π.app _ x = π.app _ y → φ.app _ x = φ.app _ y) :
    ∃ ψ : F ⟶ F', π ≫ ψ = φ := by
  have hs := (isSheaf_iff_isSheaf_of_type J F').1 hF'
  have key (T : C) (x : F.obj (op T)) : ∃! z : F'.obj (op T), ∀ (V : C) (f : V ⟶ T)
      (y : P.obj (op V)), π.app _ y = F.map f.op x → F'.map f.op z = φ.app _ y := by
    let fam : Presieve.FamilyOfElements F' (Presheaf.imageSieve π x).arrows :=
      fun V f hf ↦ φ.app _ hf.choose
    have hfam : fam.Compatible := by
      intro V₁ V₂ W g₁ g₂ f₁ f₂ h₁ h₂ hg
      have e₁ := h₁.choose_spec
      have e₂ := h₂.choose_spec
      change F'.map g₁.op (φ.app _ h₁.choose) = F'.map g₂.op (φ.app _ h₂.choose)
      have n₁ := ConcreteCategory.congr_hom (φ.naturality g₁.op) h₁.choose
      have n₂ := ConcreteCategory.congr_hom (φ.naturality g₂.op) h₂.choose
      have m₁ := ConcreteCategory.congr_hom (π.naturality g₁.op) h₁.choose
      have m₂ := ConcreteCategory.congr_hom (π.naturality g₂.op) h₂.choose
      simp only [ConcreteCategory.comp_apply] at n₁ n₂ m₁ m₂
      rw [← n₁, ← n₂]
      refine h _ _ _ ?_
      rw [m₁, m₂, e₁, e₂, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, hg]
    have hex := hs _ (Presheaf.imageSieve_mem J π x) fam hfam
    obtain ⟨z, hz, hz'⟩ := hex
    refine ⟨z, fun V f y hy ↦ ?_, fun z' hz₁ ↦ hz' _ fun V f hf ↦ ?_⟩
    · have hf : Presheaf.imageSieve π x f := ⟨y, hy⟩
      rw [hz f hf]
      exact h _ _ _ (hf.choose_spec.trans hy.symm)
    · exact hz₁ V f _ hf.choose_spec
  choose z hz hz' using key
  refine ⟨{ app := fun T ↦ TypeCat.ofHom (z T.unop), naturality := ?_ }, ?_⟩
  · intro T T' f
    ext x
    change z T'.unop (F.map f x) = F'.map f (z T.unop x)
    refine (hz' _ _ _ fun V g y hy ↦ ?_).symm
    rw [← ConcreteCategory.comp_apply, ← F'.map_comp]
    refine hz T.unop x V (g ≫ f.unop) y ?_
    rw [hy, ← ConcreteCategory.comp_apply, ← F.map_comp]
    rfl
  · ext T y
    have := hz T.unop (π.app _ y) T.unop (𝟙 _) y (by simp)
    simpa using this

end Descent

/-! ## Groups given by their points -/

/-- A group structure on the points of an object `G` of a category, compatible with base
change. -/
class PointGroup {C : Type u} [Category.{v} C] (G : C) where
  /-- The group of the points of `G` with values in `T`. -/
  grp (T : C) : Group (T ⟶ G)
  comp_mul {T T' : C} (f : T' ⟶ T) (x y : T ⟶ G) : f ≫ (x * y) = (f ≫ x) * (f ≫ y)

attribute [reducible, instance] PointGroup.grp

namespace PointGroup

variable {C : Type u} [Category.{v} C] {G : C} [PointGroup G]

/-- Base change along `f`, as a homomorphism of groups. -/
def pre {T T' : C} (f : T' ⟶ T) : (T ⟶ G) →* (T' ⟶ G) :=
  MonoidHom.mk' (f ≫ ·) (comp_mul f)

theorem comp_one {T T' : C} (f : T' ⟶ T) : f ≫ (1 : T ⟶ G) = 1 := map_one (pre f)

theorem comp_inv {T T' : C} (f : T' ⟶ T) (x : T ⟶ G) : f ≫ x⁻¹ = (f ≫ x)⁻¹ := map_inv (pre f) x

end PointGroup

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  [HasSheafify (BigFppfOver.topology B S hS) (Type u)] {R G : BigFppfOver B S hS} {t s : R ⟶ G}
  [PointGroup G]

variable (t s) in
/-- The relation `(t, s)` on `G` is stable under left translations. -/
def IsInvariant : Prop :=
  ∀ (T : BigFppfOver B S hS) (r : T ⟶ R) (g : T ⟶ G),
    ∃ r' : T ⟶ R, r' ≫ t = g * (r ≫ t) ∧ r' ≫ s = g * (r ≫ s)

omit [PointGroup G] in
theorem quotientMap_eq_iff (h : IsFlatRelation t s) {T : BigFppfOver B S hS} (x y : T ⟶ G) :
    (quotientMap t s).app (op T) x = (quotientMap t s).app (op T) y ↔
      ∃ r : T ⟶ R, r ≫ t = x ∧ r ≫ s = y := by
  have hq := (isPullback_quotientMap h).flip
  constructor
  · intro hxy
    have hw : yoneda.map x ≫ quotientMap t s = yoneda.map y ≫ quotientMap t s := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      exact hxy
    refine ⟨yoneda.preimage (hq.lift _ _ hw), yoneda.map_injective ?_, yoneda.map_injective ?_⟩
    · rw [Functor.map_comp, yoneda.map_preimage, hq.lift_fst]
    · rw [Functor.map_comp, yoneda.map_preimage, hq.lift_snd]
  · rintro ⟨r, rfl, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hq.w (op T)) r

/-- The value on a point `g` of `G` and a point `z` of `F` of a map `G × F ⟶ F`. -/
abbrev act {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (a : FunctorToTypes.prod (yoneda.obj G) F ⟶ F) {T : BigFppfOver B S hS} (g : T ⟶ G)
    (z : F.obj (op T)) : F.obj (op T) :=
  a.app (op T) (@Prod.mk (T ⟶ G) (F.obj (op T)) g z)

omit [HasSheafify (BigFppfOver.topology B S hS) (Type u)] [PointGroup G] in
theorem map_act {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (a : FunctorToTypes.prod (yoneda.obj G) F ⟶ F) {T V : BigFppfOver B S hS} (f : V ⟶ T)
    (g : T ⟶ G) (z : F.obj (op T)) : F.map f.op (act a g z) = act a (f ≫ g) (F.map f.op z) :=
  (ConcreteCategory.congr_hom (a.naturality f.op)
    (@Prod.mk (T ⟶ G) (F.obj (op T)) g z)).symm

/-- **The action on the quotient.** A group acts on its quotient by a relation stable under left
translations, and the projection commutes with translations. -/
theorem exists_action (h : IsFlatRelation t s) (hinv : IsInvariant t s) :
    ∃ a : FunctorToTypes.prod (yoneda.obj G) (quotientSpace t s) ⟶ quotientSpace t s,
      ∀ (T : BigFppfOver B S hS) (g x : T ⟶ G),
        act a g ((quotientMap t s).app (op T) x) = (quotientMap t s).app (op T) (g * x) := by
  let q := quotientMap t s
  let π : FunctorToTypes.prod (yoneda.obj G) (yoneda.obj G) ⟶
      FunctorToTypes.prod (yoneda.obj G) (quotientSpace t s) :=
    { app := fun T ↦ TypeCat.ofHom fun p ↦ (p.1, q.app T p.2)
      naturality := fun T T' f ↦ by
        ext p
        · rfl
        · exact ConcreteCategory.congr_hom (q.naturality f) p.2 }
  let φ : FunctorToTypes.prod (yoneda.obj G) (yoneda.obj G) ⟶ quotientSpace t s :=
    { app := fun T ↦ TypeCat.ofHom fun p ↦
        q.app T ((show T.unop ⟶ G from p.1) * (show T.unop ⟶ G from p.2))
      naturality := fun T T' f ↦ by
        ext p
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (q.naturality f)
          ((show T.unop ⟶ G from p.1) * (show T.unop ⟶ G from p.2)))
        exact congrArg (q.app T') (PointGroup.comp_mul f.unop _ _).symm }
  have hq : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) q :=
    isLocallySurjective_toQuotientSheaf _
  have hπ : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) π := by
    refine ⟨fun {T} x ↦ ?_⟩
    refine GrothendieckTopology.superset_covering _ ?_
      (Presheaf.imageSieve_mem (BigFppfOver.topology B S hS) q x.2)
    rintro V f ⟨y, hy⟩
    exact ⟨((yoneda.obj G).map f.op x.1, y), Prod.ext rfl hy⟩
  obtain ⟨a, ha⟩ := exists_desc (quotientSheaf (rel t s)).property π hπ φ (by
    rintro T ⟨g, x⟩ ⟨g', y⟩ hxy
    obtain ⟨rfl, hxy⟩ := Prod.mk.inj hxy
    obtain ⟨r, rfl, rfl⟩ := (quotientMap_eq_iff h _ _).1 hxy
    obtain ⟨r', h₁, h₂⟩ := hinv T r g
    exact (quotientMap_eq_iff h _ _).2 ⟨r', h₁, h₂⟩)
  exact ⟨a, fun T g x ↦ ConcreteCategory.congr_hom (NatTrans.congr_app ha (op T))
    (@Prod.mk (T ⟶ G) (T ⟶ G) g x)⟩

omit [PointGroup G] in
/-- A point of the quotient comes locally from a point of `G`; two sections of a sheaf over `T`
which agree on a covering are equal. -/
theorem quotient_induction {F' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF' : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F') {T : BigFppfOver B S hS}
    (z : (quotientSpace t s).obj (op T)) {u v : F'.obj (op T)}
    (h : ∀ (V : BigFppfOver B S hS) (f : V ⟶ T) (x : V ⟶ G),
      (quotientMap t s).app (op V) x = (quotientSpace t s).map f.op z →
        F'.map f.op u = F'.map f.op v) : u = v := by
  have hq := isLocallySurjective_toQuotientSheaf (rel t s)
  refine (((isSheaf_iff_isSheaf_of_type _ F').1 hF').isSeparated _
    (Presheaf.imageSieve_mem _ (quotientMap t s) z)).ext ?_
  rintro V f ⟨x, hx⟩
  exact h V f x hx

/-- The maps of `exists_action` are actions of the groups `G(T)`. -/
theorem action_mul {a : FunctorToTypes.prod (yoneda.obj G) (quotientSpace t s) ⟶ quotientSpace t s}
    (ha : ∀ (T : BigFppfOver B S hS) (g x : T ⟶ G),
      act a g ((quotientMap t s).app (op T) x) = (quotientMap t s).app (op T) (g * x))
    {T : BigFppfOver B S hS} (g g' : T ⟶ G) (z : (quotientSpace t s).obj (op T)) :
    act a g (act a g' z) = act a (g * g') z := by
  refine quotient_induction (quotientSheaf (rel t s)).property z fun V f x hx ↦ ?_
  rw [map_act, map_act, map_act, ← hx, ha, ha, ha, PointGroup.comp_mul, mul_assoc]

theorem action_one {a : FunctorToTypes.prod (yoneda.obj G) (quotientSpace t s) ⟶ quotientSpace t s}
    (ha : ∀ (T : BigFppfOver B S hS) (g x : T ⟶ G),
      act a g ((quotientMap t s).app (op T) x) = (quotientMap t s).app (op T) (g * x))
    {T : BigFppfOver B S hS} (z : (quotientSpace t s).obj (op T)) :
    act a (1 : T ⟶ G) z = z := by
  refine quotient_induction (quotientSheaf (rel t s)).property z fun V f x hx ↦ ?_
  rw [map_act, ← hx, ha, PointGroup.comp_one, one_mul]

end Buffalo.FlatQuotient
