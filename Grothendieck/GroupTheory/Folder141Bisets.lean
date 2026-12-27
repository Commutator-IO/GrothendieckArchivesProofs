/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 141, page 11: functors out of `Ens(π)` commuting with colimits

Page 11 of folder 141 considers, for a group `π` and a category `C`, the functors `F : Ens(π) ⥤ C`
commuting with colimits, and attaches to `F` the object `F(π_s)` of `C`, with the right operation
of `π`; conversely a right `π`-object `X` of `C` gives `F_X : E ↦ X ×_π E`, with `Hom_C(X ×_π E, Y)
≃ Hom_π(E, Hom_C(X, Y))`. The page has `C ≃ Ens(π′)` in view; here `C` is any category with small
colimits, whose sets of morphisms are in the universe of `π`.

## Main results

* `evalReg`: the right `π`-object `F(π_s)`; `tens`: the functor `F_X`; `tensAdj`: the adjunction;
* `evalTens`: `X ×_π π_s = X`; `isoTens`: `F ≅ F_{F(π_s)}` when `F` commutes with colimits;
* `evalCocont_isEquivalence`: `F ↦ F(π_s)` is an equivalence of categories from the functors
  commuting with colimits to the right `π`-objects of `C`;
* `tensSigma`: `X ×_π ∐ᵢ Eᵢ = ∐ᵢ X ×_π Eᵢ`; `tensQuotient`: `X ×_π (π/H) = X/H`.

The proofs, through the presentation of a `π`-set as a colimit of copies of `π_s` (`regIsColimit`),
are ours: the page gives none. The case `C = Ens(π′)` of page 12 and the bitorsors are in
`Folder141Bitorsors`.

## References

* A. Grothendieck, cote 141, pp. 11, 12, read on the facsimile;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

open CategoryTheory Limits MulOpposite

universe u w

namespace Grothendieck.Folder141

section General

variable {G : Type u} [Group G] {C : Type w} [Category.{u} C]

/-- An element of `π`, seen in the `π`-set `π_s`, that is `π` acting on itself by left
translations. -/
abbrev reg (g : G) : (Action.leftRegular G).V := g

lemma act_one (E : Action (Type u) G) (e : E.V) : E.ρ 1 e = e := by
  rw [map_one]
  rfl

lemma act_mul (E : Action (Type u) G) (a b : G) (e : E.V) : E.ρ (a * b) e = E.ρ a (E.ρ b e) := by
  rw [map_mul]
  rfl

lemma hom_act {E E' : Action (Type u) G} (f : E ⟶ E') (g : G) (e : E.V) :
    f.hom (E.ρ g e) = E'.ρ g (f.hom e) :=
  congrArg (fun k => k e) (f.comm g)

/-- Right translation by `g` on `π_s`. -/
def rmul (g : G) : Action.leftRegular G ⟶ Action.leftRegular G where
  hom := ↾fun h : G => reg (h * g)
  comm a := by
    ext h
    exact mul_assoc a h g

lemma rmul_apply (g h : G) : (rmul g).hom (reg h) = reg (h * g) := rfl

/-- The map `π_s ⟶ E`, `g ↦ ge`, attached to an element `e` of a `π`-set `E`. -/
def orb (E : Action (Type u) G) (e : E.V) : Action.leftRegular G ⟶ E where
  hom := ↾fun g : G => E.ρ g e
  comm a := by
    ext h
    exact act_mul E a h e

lemma orb_apply (E : Action (Type u) G) (e : E.V) (g : G) : (orb E e).hom (reg g) = E.ρ g e :=
  rfl

lemma orb_one (E : Action (Type u) G) (e : E.V) : (orb E e).hom (reg 1) = e :=
  act_one E e

lemma hom_reg {E : Action (Type u) G} (f : Action.leftRegular G ⟶ E) (g : G) :
    f.hom (reg g) = E.ρ g (f.hom (reg 1)) := by
  rw [← hom_act]
  exact congrArg f.hom (mul_one g).symm

lemma hom_ext_one {E : Action (Type u) G} {f f' : Action.leftRegular G ⟶ E}
    (h : f.hom (reg 1) = f'.hom (reg 1)) : f = f' := by
  ext g
  exact (hom_reg f g).trans ((congrArg _ h).trans (hom_reg f' g).symm)

/-- The right `π`-object `F(π_s)` attached to a functor `F : Ens(π) ⥤ C`: `π` acts through its
right translations on `π_s`. -/
@[montpellier "141, 11"]
def evalReg (F : Action (Type u) G ⥤ C) : Action C Gᵐᵒᵖ where
  V := F.obj (Action.leftRegular G)
  ρ :=
    { toFun g := .of (F.map (rmul g.unop))
      map_one' := by
        ext
        change F.map (rmul 1) = 𝟙 _
        rw [← F.map_id]
        congr 1
        exact hom_ext_one (mul_one (1 : G))
      map_mul' a b := by
        ext
        change F.map (rmul (b.unop * a.unop)) = F.map (rmul b.unop) ≫ F.map (rmul a.unop)
        rw [← F.map_comp]
        congr 1
        exact hom_ext_one (mul_assoc (1 : G) _ _).symm }

/-- The left `π`-set `Hom_C(X, Y)` of a right `π`-object `X`: `(g · f)(x) = f(xg)`. -/
@[montpellier "141, 11"]
def homRight (X : Action C Gᵐᵒᵖ) : C ⥤ Action (Type u) G where
  obj Y :=
    { V := X.V ⟶ Y
      ρ :=
        { toFun g := .of (↾fun f => (X.ρ (op g)).asHom ≫ f)
          map_one' := by
            ext f
            change (X.ρ 1).asHom ≫ f = f
            rw [map_one]
            exact Category.id_comp f
          map_mul' a b := by
            ext f
            change (X.ρ (op b * op a)).asHom ≫ f = (X.ρ (op a)).asHom ≫ (X.ρ (op b)).asHom ≫ f
            rw [map_mul]
            exact Category.assoc _ _ _ } }
  map k :=
    { hom := ↾fun f => f ≫ k
      comm g := by
        ext f
        exact Category.assoc _ _ _ }
  map_id Y := by
    ext f
    exact Category.comp_id _
  map_comp k l := by
    ext f
    exact (Category.assoc _ _ _).symm

/-- The elements of a `π`-set, as the objects of a category: a map `e ⟶ e'` is a `g` with `ge =
e'`. -/
structure El (E : Action (Type u) G) where
  /-- the element -/
  pt : E.V

instance (E : Action (Type u) G) : Category (El E) where
  Hom a b := {g : G // E.ρ g a.pt = b.pt}
  id a := ⟨1, by rw [map_one]; rfl⟩
  comp {a b c} g h := ⟨h.val * g.val, by
    rw [map_mul]
    exact (congrArg _ g.property).trans h.property⟩
  id_comp g := Subtype.ext (mul_one _)
  comp_id g := Subtype.ext (one_mul _)
  assoc g h k := Subtype.ext (mul_assoc _ _ _).symm

/-- The map `e ⟶ ge` of `El E`. -/
def El.arr {E : Action (Type u) G} (e : E.V) (g : G) : (⟨e⟩ : El E) ⟶ ⟨E.ρ g e⟩ :=
  ⟨g, rfl⟩

/-- The diagram on the elements of `E` with the constant value `X`, whose colimit is `X ×_π E`: `g
: e ⟶ ge` acts by `x ↦ xg⁻¹`. -/
def diag (X : Action C Gᵐᵒᵖ) (E : Action (Type u) G) : El E ⥤ C where
  obj _ := X.V
  map g := (X.ρ (op g.val⁻¹)).asHom
  map_id a := by
    change (X.ρ (op (1 : G)⁻¹)).asHom = 𝟙 _
    rw [inv_one, op_one, map_one]
    rfl
  map_comp g h := by
    change (X.ρ (op (h.val * g.val)⁻¹)).asHom = _
    rw [mul_inv_rev, op_mul, map_mul]
    rfl

lemma act_inv (X : Action C Gᵐᵒᵖ) (g : G) :
    (X.ρ (op g)).asHom ≫ (X.ρ (op g⁻¹)).asHom = 𝟙 _ := by
  rw [← End.mul_asHom, ← map_mul, ← op_mul, mul_inv_cancel, op_one, map_one]
  rfl

lemma inv_act (X : Action C Gᵐᵒᵖ) (g : G) :
    (X.ρ (op g⁻¹)).asHom ≫ (X.ρ (op g)).asHom = 𝟙 _ := by
  simpa using act_inv X g⁻¹

/-- The map `X ⟶ Y` attached to `e` by a map of `π`-sets `E ⟶ Hom_C(X, Y)`. -/
def ev {X : Action C Gᵐᵒᵖ} {E : Action (Type u) G} {Y : C} (f : E ⟶ (homRight X).obj Y)
    (e : E.V) : X.V ⟶ Y :=
  f.hom e

lemma ev_act {X : Action C Gᵐᵒᵖ} {E : Action (Type u) G} {Y : C}
    (f : E ⟶ (homRight X).obj Y) (g : G) (e : E.V) :
    ev f (E.ρ g e) = (X.ρ (op g)).asHom ≫ ev f e :=
  hom_act f g e

lemma ev_inv {X : Action C Gᵐᵒᵖ} {E : Action (Type u) G} {Y : C}
    (f : E ⟶ (homRight X).obj Y) (g : G) {e e' : E.V} (h : E.ρ g e = e') :
    (X.ρ (op g⁻¹)).asHom ≫ ev f e' = ev f e := by
  subst h
  rw [ev_act, ← Category.assoc, inv_act, Category.id_comp]

/-- A map of `π`-sets `E ⟶ Hom_C(X, Y)` is a cocone on the diagram of `X ×_π E`. -/
def coconeOf (X : Action C Gᵐᵒᵖ) (E : Action (Type u) G) {Y : C}
    (f : E ⟶ (homRight X).obj Y) : Cocone (diag X E) where
  pt := Y
  ι :=
    { app e := ev f e.pt
      naturality _ _ g := (ev_inv f g.val g.property).trans (Category.comp_id _).symm }

/-- A cocone on the diagram of `X ×_π E`, evaluated at an element. -/
def cev {X : Action C Gᵐᵒᵖ} {E : Action (Type u) G} (t : Cocone (diag X E)) (e : E.V) :
    X.V ⟶ t.pt :=
  t.ι.app ⟨e⟩

lemma cev_act {X : Action C Gᵐᵒᵖ} {E : Action (Type u) G} (t : Cocone (diag X E)) (g : G)
    (e : E.V) : cev t (E.ρ g e) = (X.ρ (op g)).asHom ≫ cev t e := by
  have h : (X.ρ (op g⁻¹)).asHom ≫ cev t (E.ρ g e) = cev t e := t.w (El.arr e g)
  rw [← h, ← Category.assoc, act_inv, Category.id_comp]

/-- The universal property of `X ×_π E`, for any colimit `t` of the diagram. -/
def colimHomEquiv (X : Action C Gᵐᵒᵖ) (E : Action (Type u) G) {t : Cocone (diag X E)}
    (ht : IsColimit t) (Y : C) : (t.pt ⟶ Y) ≃ (E ⟶ (homRight X).obj Y) where
  toFun k :=
    { hom := ↾fun e => cev t e ≫ k
      comm g := by
        ext e
        exact (congrArg (· ≫ k) (cev_act t g e)).trans (Category.assoc _ _ _) }
  invFun f := ht.desc (coconeOf X E f)
  left_inv k := ht.hom_ext fun e => ht.fac _ _
  right_inv f := by
    ext e
    exact ht.fac (coconeOf X E f) ⟨e⟩

variable [HasColimitsOfSize.{u, u} C]

/-- The adjunction formula in the form used to define the functor `E ↦ X ×_π E`. -/
noncomputable def tensHomEquiv (X : Action C Gᵐᵒᵖ) (E : Action (Type u) G) (Y : C) :
    (colimit (diag X E) ⟶ Y) ≃ (E ⟶ (homRight X).obj Y) :=
  colimHomEquiv X E (colimit.isColimit (diag X E)) Y

lemma tensHomEquiv_comp (X : Action C Gᵐᵒᵖ) (E : Action (Type u) G) (Y Y' : C) (k : Y ⟶ Y')
    (h : colimit (diag X E) ⟶ Y) :
    tensHomEquiv X E Y' (h ≫ k) = tensHomEquiv X E Y h ≫ (homRight X).map k := by
  ext e
  exact (Category.assoc _ _ _).symm

/-- `F_X : E ↦ X ×_π E`. -/
@[montpellier "141, 11"]
noncomputable def tens (X : Action C Gᵐᵒᵖ) : Action (Type u) G ⥤ C :=
  Adjunction.leftAdjointOfEquiv (tensHomEquiv X) (tensHomEquiv_comp X)

/-- `Hom_C(X ×_π E, Y) ≃ Hom_π(E, Hom_C(X, Y))`: `F_X` is left adjoint to `Hom_C(X, ·)`. -/
@[montpellier "141, 11"]
noncomputable def tensAdj (X : Action C Gᵐᵒᵖ) : tens X ⊣ homRight X :=
  Adjunction.adjunctionOfEquivLeft (tensHomEquiv X) (tensHomEquiv_comp X)

/-- `F_X` commutes with colimits. -/
@[montpellier "141, 11"]
instance tens_preserves (X : Action C Gᵐᵒᵖ) : PreservesColimitsOfSize.{u, u} (tens X) :=
  (tensAdj X).leftAdjoint_preservesColimits

omit [HasColimitsOfSize.{u, u} C] in
lemma orb_inv (E : Action (Type u) G) (g : G) {e e' : E.V} (h : E.ρ g e = e') :
    rmul g⁻¹ ≫ orb E e' = orb E e := by
  subst h
  apply hom_ext_one
  change E.ρ (1 * g⁻¹) (E.ρ g e) = E.ρ 1 e
  rw [← act_mul]
  simp

omit [HasColimitsOfSize.{u, u} C] in
/-- Each `π`-set `E` is the colimit of copies of `π_s`. -/
def regCocone (E : Action (Type u) G) : Cocone (diag (evalReg (𝟭 (Action (Type u) G))) E) where
  pt := E
  ι :=
    { app e := orb E e.pt
      naturality _ _ g := (orb_inv E g.val g.property).trans (Category.comp_id _).symm }

/-- The cocone of `regCocone` is a colimit. -/
def regIsColimit (E : Action (Type u) G) : IsColimit (regCocone E) where
  desc s :=
    { hom := ↾fun e => (cev s e).hom (reg 1)
      comm g := by
        ext e
        have h := congrArg (fun k => k.hom (reg 1)) (cev_act s g e)
        change (cev s (E.ρ g e)).hom (reg 1) = (cev s e).hom (reg (1 * g)) at h
        rw [one_mul] at h
        exact h.trans (hom_reg (cev s e) g) }
  fac s e := hom_ext_one (congrArg (fun x => (cev s x).hom (reg 1)) (act_one E e.pt))
  uniq s m hm := by
    ext e
    exact (congrArg m.hom (orb_one E e).symm).trans
      (congrArg (fun k => k.hom (reg 1)) (hm ⟨e⟩))

/-- The image of the cocone of `regCocone` by a functor. -/
def mapRegCocone (F : Action (Type u) G ⥤ C) (E : Action (Type u) G) :
    Cocone (diag (evalReg F) E) :=
  F.mapCocone (regCocone E)

/-- A functor commuting with colimits keeps it a colimit. -/
noncomputable def mapRegIsColimit (F : Action (Type u) G ⥤ C)
    [PreservesColimitsOfSize.{u, u} F] (E : Action (Type u) G) :
    IsColimit (mapRegCocone F E) :=
  isColimitOfPreserves F (regIsColimit E)

lemma orb_comp {E E' : Action (Type u) G} (e : E.V) (f : E ⟶ E') :
    orb E e ≫ f = orb E' (f.hom e) :=
  hom_ext_one ((congrArg f.hom (act_one E e)).trans (act_one E' _).symm)

/-- `Hom_C(F(E), Y) ≃ Hom_π(E, Hom_C(F(π_s), Y))` for `F` commuting with colimits. -/
noncomputable def mapHomEquiv (F : Action (Type u) G ⥤ C) [PreservesColimitsOfSize.{u, u} F]
    (E : Action (Type u) G) (Y : C) : (F.obj E ⟶ Y) ≃ (E ⟶ (homRight (evalReg F)).obj Y) :=
  colimHomEquiv (evalReg F) E (mapRegIsColimit F E) Y

/-- `F` is left adjoint to `Hom_C(F(π_s), ·)` when it commutes with colimits. -/
@[montpellier "141, 11"]
noncomputable def adjOfPreserves (F : Action (Type u) G ⥤ C) [PreservesColimitsOfSize.{u, u} F] :
    F ⊣ homRight (evalReg F) :=
  Adjunction.mkOfHomEquiv
    { homEquiv E Y := mapHomEquiv F E Y
      homEquiv_naturality_left_symm {E E' Y} f g := by
        rw [Equiv.symm_apply_eq]
        obtain ⟨k, rfl⟩ := (mapHomEquiv F E' Y).surjective g
        rw [Equiv.symm_apply_apply]
        ext e
        change F.map (orb E' (f.hom e)) ≫ k = F.map (orb E e) ≫ F.map f ≫ k
        rw [← orb_comp, F.map_comp, Category.assoc]
      homEquiv_naturality_right f g := by
        ext e
        exact (Category.assoc _ _ _).symm }

/-- **Page 11.** A functor `F : Ens(π) ⥤ C` commuting with colimits is `E ↦ F(π_s) ×_π E`. -/
@[montpellier "141, 11"]
noncomputable def isoTens (F : Action (Type u) G ⥤ C) [PreservesColimitsOfSize.{u, u} F] :
    F ≅ tens (evalReg F) :=
  (adjOfPreserves F).leftAdjointUniq (tensAdj (evalReg F))

/-- The map `X ⟶ X ×_π E`, `x ↦ (x, e)`. -/
noncomputable def inc (X : Action C Gᵐᵒᵖ) (E : Action (Type u) G) (e : E.V) :
    X.V ⟶ (tens X).obj E :=
  cev (colimit.cocone (diag X E)) e

/-- `(x, ge) = (xg, e)`. -/
lemma inc_act (X : Action C Gᵐᵒᵖ) (E : Action (Type u) G) (g : G) (e : E.V) :
    inc X E (E.ρ g e) = (X.ρ (op g)).asHom ≫ inc X E e :=
  cev_act _ g e

lemma inc_symm (X : Action C Gᵐᵒᵖ) (E : Action (Type u) G) {Y : C}
    (f : E ⟶ (homRight X).obj Y) (e : E.V) :
    inc X E e ≫ (tensHomEquiv X E Y).symm f = ev f e :=
  congrArg (fun k => k.hom e) ((tensHomEquiv X E Y).apply_symm_apply f)

lemma inc_map (X : Action C Gᵐᵒᵖ) {E E' : Action (Type u) G} (f : E ⟶ E') (e : E.V) :
    inc X E e ≫ (tens X).map f = inc X E' (f.hom e) :=
  (inc_symm X E _ e).trans (Category.comp_id _)

lemma tens_hom_ext (X : Action C Gᵐᵒᵖ) (E : Action (Type u) G) {Y : C}
    {k k' : (tens X).obj E ⟶ Y} (h : ∀ e, inc X E e ≫ k = inc X E e ≫ k') : k = k' :=
  colimit.hom_ext fun e => h e.pt

/-- The map `X ×_π π_s ⟶ X`, `(x, g) ↦ xg`. -/
noncomputable def regMul (X : Action C Gᵐᵒᵖ) : (tens X).obj (Action.leftRegular G) ⟶ X.V :=
  (tensHomEquiv X (Action.leftRegular G) X.V).symm (orb ((homRight X).obj X.V) (𝟙 X.V))

lemma inc_regMul (X : Action C Gᵐᵒᵖ) (g : G) :
    inc X (Action.leftRegular G) (reg g) ≫ regMul X = (X.ρ (op g)).asHom :=
  (inc_symm X _ _ _).trans (Category.comp_id _)

lemma act_inc_one (X : Action C Gᵐᵒᵖ) (g : G) :
    (X.ρ (op g)).asHom ≫ inc X (Action.leftRegular G) (reg 1) =
      inc X (Action.leftRegular G) (reg g) := by
  rw [← inc_act]
  exact congrArg (inc X (Action.leftRegular G)) (mul_one g)

/-- `X ×_π π_s = X` in `C`. -/
noncomputable def regIso (X : Action C Gᵐᵒᵖ) : X.V ≅ (tens X).obj (Action.leftRegular G) where
  hom := inc X (Action.leftRegular G) (reg 1)
  inv := regMul X
  hom_inv_id := by
    rw [inc_regMul, op_one, map_one]
    rfl
  inv_hom_id := by
    apply tens_hom_ext X
    intro g
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ inc X _ (reg 1)) (inc_regMul X g)).trans
      ((act_inc_one X g).trans (Category.comp_id _).symm)

/-- `X ×_π π_s = X`, as right `π`-objects. -/
@[montpellier "141, 11"]
noncomputable def evalTens (X : Action C Gᵐᵒᵖ) : X ≅ evalReg (tens X) :=
  Action.mkIso (regIso X) fun g => by
    change (X.ρ (op g.unop)).asHom ≫ inc X (Action.leftRegular G) (reg 1) =
      inc X (Action.leftRegular G) (reg 1) ≫ (tens X).map (rmul g.unop)
    rw [inc_map, act_inc_one]
    exact congrArg (inc X (Action.leftRegular G)) (one_mul g.unop).symm

omit [HasColimitsOfSize.{u, u} C] in
/-- `F ↦ F(π_s)`, as a functor in `F`. -/
@[montpellier "141, 11"]
def evalFunctor (G : Type u) [Group G] (C : Type w) [Category.{u} C] :
    (Action (Type u) G ⥤ C) ⥤ Action C Gᵐᵒᵖ where
  obj F := evalReg F
  map η :=
    { hom := η.app (Action.leftRegular G)
      comm g := η.naturality (rmul g.unop) }

omit [HasColimitsOfSize.{u, u} C] in
/-- Natural transformations out of a functor `F` commuting with colimits are the maps of right
`π`-objects out of `F(π_s)`. -/
@[montpellier "141, 11"]
theorem evalFunctor_bijective (F F' : Action (Type u) G ⥤ C)
    [PreservesColimitsOfSize.{u, u} F] :
    Function.Bijective fun η : F ⟶ F' => (evalFunctor G C).map η := by
  constructor
  · intro η η' h
    have h0 : η.app (Action.leftRegular G) = η'.app (Action.leftRegular G) :=
      congrArg Action.Hom.hom h
    ext E
    refine (mapRegIsColimit F E).hom_ext fun e => ?_
    change F.map (orb E e.pt) ≫ η.app E = F.map (orb E e.pt) ≫ η'.app E
    rw [η.naturality, η'.naturality, h0]
  · intro h
    obtain ⟨u, hu⟩ : ∃ u : F.obj (Action.leftRegular G) ⟶ F'.obj (Action.leftRegular G),
      u = h.hom := ⟨h.hom, rfl⟩
    have hh (g : G) : F.map (rmul g) ≫ u = u ≫ F'.map (rmul g) := by
      rw [hu]
      exact h.comm (op g)
    have key (E : Action (Type u) G) : ∃ k : F.obj E ⟶ F'.obj E,
        ∀ e : E.V, F.map (orb E e) ≫ k = u ≫ F'.map (orb E e) := by
      let t : Cocone (diag (evalReg F) E) :=
        { pt := F'.obj E
          ι :=
            { app e := u ≫ F'.map (orb E e.pt)
              naturality a b g := by
                refine Eq.trans ?_ (Category.comp_id _).symm
                change F.map (rmul g.val⁻¹) ≫ u ≫ F'.map (orb E b.pt) =
                  u ≫ F'.map (orb E a.pt)
                rw [← Category.assoc, hh, Category.assoc, ← F'.map_comp,
                  orb_inv E g.val g.property] } }
      exact ⟨(mapRegIsColimit F E).desc t, fun e => (mapRegIsColimit F E).fac t ⟨e⟩⟩
    choose k hk using key
    refine ⟨{ app := k, naturality := fun E E' f => ?_ }, ?_⟩
    · refine (mapRegIsColimit F E).hom_ext fun e => ?_
      change F.map (orb E e.pt) ≫ F.map f ≫ k E' = F.map (orb E e.pt) ≫ k E ≫ F'.map f
      rw [← Category.assoc, ← F.map_comp, orb_comp, hk, ← Category.assoc, hk, Category.assoc,
        ← F'.map_comp, orb_comp]
    · ext
      have h1 : orb (Action.leftRegular G) (reg 1) = 𝟙 _ := hom_ext_one (mul_one (1 : G))
      have h2 := hk (Action.leftRegular G) (reg 1)
      rw [h1, F.map_id, F'.map_id, Category.id_comp, Category.comp_id] at h2
      exact h2.trans hu

/-- The functors `Ens(π) ⥤ C` commuting with colimits. -/
def IsCocontinuous (G : Type u) [Group G] (C : Type w) [Category.{u} C] :
    ObjectProperty (Action (Type u) G ⥤ C) :=
  fun F => PreservesColimitsOfSize.{u, u} F

/-- `F ↦ F(π_s)` on the functors commuting with colimits. -/
@[montpellier "141, 11"]
def evalCocont (G : Type u) [Group G] (C : Type w) [Category.{u} C] :
    (IsCocontinuous G C).FullSubcategory ⥤ Action C Gᵐᵒᵖ :=
  (IsCocontinuous G C).ι ⋙ evalFunctor G C

/-- **Page 11.** For `C` with colimits, `F ↦ F(π_s)` is an equivalence from the category of
functors `Ens(π) ⥤ C` commuting with colimits to the category of right `π`-objects of `C`; by
`evalTens`, a quasi-inverse sends `X` to `F_X : E ↦ X ×_π E`. -/
@[montpellier "141, 11", montpellier "141, 12"]
instance evalCocont_isEquivalence : (evalCocont G C).IsEquivalence where
  faithful :=
    { map_injective {F F'} a b h := by
        have : PreservesColimitsOfSize.{u, u} F.obj := F.property
        exact ObjectProperty.hom_ext _ ((evalFunctor_bijective F.obj F'.obj).1 h) }
  full :=
    { map_surjective {F F'} h := by
        have : PreservesColimitsOfSize.{u, u} F.obj := F.property
        obtain ⟨η, hη⟩ := (evalFunctor_bijective F.obj F'.obj).2 h
        exact ⟨ObjectProperty.homMk η, hη⟩ }
  essSurj :=
    { mem_essImage X := ⟨⟨tens X, tens_preserves X⟩, ⟨(evalTens X).symm⟩⟩ }

/-- `X ×_π ∐ᵢ Eᵢ = ∐ᵢ X ×_π Eᵢ`. -/
@[montpellier "141, 11"]
noncomputable def tensSigma (X : Action C Gᵐᵒᵖ) {ι : Type u} (E : ι → Action (Type u) G) :
    (tens X).obj (∐ E) ≅ ∐ fun i => (tens X).obj (E i) :=
  PreservesCoproduct.iso (tens X) E

/-- The class of `g` in the `π`-set `π/H`. -/
def cl (H : Subgroup G) (g : G) : (Action.ofMulAction G (G ⧸ H)).V := (g : G ⧸ H)

lemma act_inc_cl (X : Action C Gᵐᵒᵖ) (H : Subgroup G) (g : G) :
    (X.ρ (op g)).asHom ≫ inc X (Action.ofMulAction G (G ⧸ H)) (cl H 1) =
      inc X (Action.ofMulAction G (G ⧸ H)) (cl H g) := by
  rw [← inc_act]
  exact congrArg (fun a => inc X (Action.ofMulAction G (G ⧸ H)) (cl H a)) (mul_one g)

lemma cl_mem (H : Subgroup G) {h : G} (hh : h ∈ H) : cl H h = cl H 1 := by
  refine QuotientGroup.eq.2 ?_
  simpa using hh

omit [HasColimitsOfSize.{u, u} C] in
/-- The map of `π`-sets `π/H ⟶ Hom_C(X, Y)`, `gH ↦ (x ↦ f(xg))`, attached to a map `f` with `f(xh)
= f(x)` for `h ∈ H`. -/
def clLift (X : Action C Gᵐᵒᵖ) (H : Subgroup G) {Y : C} (f : X.V ⟶ Y)
    (hf : ∀ h ∈ H, (X.ρ (op h)).asHom ≫ f = f) :
    Action.ofMulAction G (G ⧸ H) ⟶ (homRight X).obj Y where
  hom := ↾fun a : G ⧸ H => (Quotient.liftOn' a (fun g => (X.ρ (op g)).asHom ≫ f)
    (fun a b hab => by
      have h := hf _ (QuotientGroup.leftRel_apply.1 hab)
      have e : op b = op (a⁻¹ * b) * op a := by rw [← op_mul]; simp
      change _ = (X.ρ (op b)).asHom ≫ f
      rw [e, map_mul, End.mul_asHom, Category.assoc, h]) : X.V ⟶ Y)
  comm g := by
    ext a
    induction a using QuotientGroup.induction_on with
    | H a =>
      change (X.ρ (op (g * a))).asHom ≫ f = (X.ρ (op g)).asHom ≫ (X.ρ (op a)).asHom ≫ f
      rw [op_mul, map_mul, End.mul_asHom, Category.assoc]

/-- `X ×_π (π/H) = X/H`: maps out of it are the maps `f` out of `X` with `f(xh) = f(x)` for `h ∈
H`. -/
@[montpellier "141, 11"]
noncomputable def tensQuotient (X : Action C Gᵐᵒᵖ) (H : Subgroup G) (Y : C) :
    ((tens X).obj (Action.ofMulAction G (G ⧸ H)) ⟶ Y) ≃
      {f : X.V ⟶ Y // ∀ h ∈ H, (X.ρ (op h)).asHom ≫ f = f} where
  toFun k := ⟨inc X (Action.ofMulAction G (G ⧸ H)) (cl H 1) ≫ k, fun h hh => by
    rw [← Category.assoc, act_inc_cl, cl_mem H hh]⟩
  invFun f := (tensHomEquiv X _ Y).symm (clLift X H f.val f.property)
  left_inv k := by
    apply tens_hom_ext X
    intro a
    refine (inc_symm X _ _ _).trans ?_
    induction a using QuotientGroup.induction_on with
    | H a =>
      change (X.ρ (op a)).asHom ≫ inc X _ (cl H 1) ≫ k = inc X _ (cl H a) ≫ k
      rw [← Category.assoc, act_inc_cl]
  right_inv f := by
    apply Subtype.ext
    refine (inc_symm X _ _ _).trans ?_
    change (X.ρ (op 1)).asHom ≫ f.val = f.val
    rw [op_one, map_one]
    exact Category.id_comp _

end General

end Grothendieck.Folder141
