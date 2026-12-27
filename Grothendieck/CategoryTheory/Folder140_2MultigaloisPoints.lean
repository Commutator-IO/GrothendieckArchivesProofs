/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder140_2Multigalois
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.SingleObj
import Grothendieck.Attr

/-!
# Multigaloisian topoi: families of groups, induced topoi, fibre functors (folder 140-2, pp. 5–8)

A category is multigaloisian, page 5, if it is equivalent to `Ĉ`, the presheaves of sets on a
groupoid `C` (small, here). We prove:

* `prop_1_1`: the equivalence of the conditions b) and b') of page 5: it is the same thing to be
  equivalent to a product of categories `Ens(G_i)` for a family of groups `G_i`. The condition a),
  a topos all of whose objects are locally constant, is not treated: the page says it is « moins
  sûr » that a) implies b);
* `prop_1_3`: page 5, in the margin, a): `ℰ/S` is multigaloisian if `ℰ` is;
* `prop_1_4`, `prop_1_4_b`: page 6: the category of the points of `ℰ` is a groupoid `C`, and
  `ℰ → Ĉ` is an equivalence;
* `fibre_representable`, `isEquivalence_toFibre`: page 8, prop. 1.7: each fibre functor of `Ĉ` is
  representable, by a representable presheaf, so it is the evaluation at an object of `C`. A fibre
  functor is a functor to the category of sets which commutes with the finite projective limits and
  with the inductive limits;
* `prop_1_7`: page 8: `C` is equivalent to the full subcategory of `Ĉ` formed of the 1-connected
  objects.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 5–8, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Multigalois

open CategoryTheory Limits Opposite

universe u v w t

/-- **Page 5**, definition: a category is multigaloisian if it is equivalent to the category of the
presheaves of sets on a small groupoid. -/
@[montpellier "140-2, 5"]
def IsMultigaloisian (E : Type v) [Category.{w} E] : Prop :=
  ∃ (C : Type u) (_ : Groupoid.{u} C), Nonempty (E ≌ (Cᵒᵖ ⥤ Type u))

/-! ### Families of groups, page 5 -/

section Families

variable {I : Type u}

/-- The functors on a sum of categories are the families of functors. -/
def sigmaFunctor (D : I → Type t) [∀ i, Category.{u} (D i)] :
    ((Σ i, D i) ⥤ Type u) ⥤ ∀ i, D i ⥤ Type u :=
  Functor.pi' fun i => (Functor.whiskeringLeft _ _ _).obj (Sigma.incl i)

theorem isEquivalence_sigmaFunctor (D : I → Type t) [∀ i, Category.{u} (D i)] :
    (sigmaFunctor D).IsEquivalence where
  faithful := ⟨fun {F G} α β h => by
    ext ⟨i, x⟩ y
    exact congrArg (fun k : ∀ i, Sigma.incl i ⋙ F ⟶ Sigma.incl i ⋙ G => (k i).app x y) h⟩
  full := ⟨fun α => ⟨Sigma.natTrans α, rfl⟩⟩
  essSurj := ⟨fun G => ⟨Sigma.desc G, ⟨{
    hom i := (Sigma.inclDesc G i).hom
    inv i := (Sigma.inclDesc G i).inv
    hom_inv_id := funext fun i => (Sigma.inclDesc G i).hom_inv_id
    inv_hom_id := funext fun i => (Sigma.inclDesc G i).inv_hom_id }⟩⟩⟩

/-- The product of the categories of `G_i`-sets is the category of the functors on the sum of the
groups `G_i`, seen as categories with one object. -/
def familyEquiv (G : I → Type u) [∀ i, Group (G i)] :
    ((Σ i, SingleObj (G i)) ⥤ Type u) ≌ ∀ i, Action (Type u) (G i) :=
  have := isEquivalence_sigmaFunctor fun i => SingleObj (G i)
  (sigmaFunctor fun i => SingleObj (G i)).asEquivalence.trans
    (Equivalence.pi fun i => (Action.functorCategoryEquivalence (Type u) (G i)).symm)

/-- The sum of the categories with one object of the groups `G_i` is a groupoid. -/
instance (G : I → Type u) [∀ i, Group (G i)] : Groupoid.{u} (Σ i, SingleObj (G i)) where
  inv := fun {X Y} f => match X, Y, f with
    | _, _, .mk g => .mk (Groupoid.inv g)
  inv_comp := by
    rintro _ _ ⟨g⟩
    exact congrArg Sigma.SigmaHom.mk (Groupoid.inv_comp g)
  comp_inv := by
    rintro _ _ ⟨g⟩
    exact congrArg Sigma.SigmaHom.mk (Groupoid.comp_inv g)

/-- A groupoid is equivalent to the sum of the groups of automorphisms of representatives of its
classes of isomorphism. -/
theorem exists_family (C : Type u) [Groupoid.{u} C] :
    ∃ (I : Type u) (G : I → Type u) (_ : ∀ i, Group (G i)),
      Nonempty ((Σ i, SingleObj (G i)) ≌ C) := by
  let r : Setoid C := {
    r a b := Nonempty (a ⟶ b)
    iseqv := ⟨fun a => ⟨𝟙 a⟩, fun ⟨f⟩ => ⟨Groupoid.inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩ }
  let c (i : Quotient r) : C := i.out
  let J : (Σ i : Quotient r, SingleObj (End (c i))) ⥤ C :=
    Sigma.desc fun i => SingleObj.functor (MonoidHom.id (End (c i)))
  have h1 : J.IsEquivalence := {
    faithful := ⟨by
      rintro ⟨i, x⟩ ⟨_, y⟩ ⟨f⟩ ⟨g⟩ h
      have h' : f = g := congrArg (End.of (X := c i)) h
      rw [h']⟩
    full := ⟨by
      rintro ⟨i, x⟩ ⟨j, y⟩ f
      have hij : i = j := by
        rw [← Quotient.out_eq i, ← Quotient.out_eq j]
        exact Quotient.sound ⟨f⟩
      subst hij
      exact ⟨.mk (End.of f), rfl⟩⟩
    essSurj := ⟨fun a => by
      obtain ⟨f⟩ : Nonempty (c (Quotient.mk r a) ⟶ a) :=
        Quotient.exact (Quotient.out_eq (Quotient.mk r a))
      exact ⟨⟨Quotient.mk r a, SingleObj.star _⟩,
        ⟨(Groupoid.isoEquivHom (c (Quotient.mk r a)) a).symm f⟩⟩⟩ }
  exact ⟨Quotient r, fun i => End (c i), fun _ => inferInstance, ⟨J.asEquivalence⟩⟩

/-- **Page 5**, prop. 1.1, b) ⇔ b'): a category is equivalent to a category `Ĉ`, `C` a groupoid, if
and only if it is equivalent to a product of categories `Ens(G_i)`, for a family of groups. -/
@[montpellier "140-2, 5"]
theorem prop_1_1 (E : Type v) [Category.{w} E] :
    IsMultigaloisian.{u} E ↔ ∃ (I : Type u) (G : I → Type u) (_ : ∀ i, Group (G i)),
      Nonempty (E ≌ ∀ i, Action (Type u) (G i)) := by
  constructor
  · rintro ⟨C, _, ⟨Ψ⟩⟩
    obtain ⟨I, G, hG, ⟨Φ⟩⟩ := exists_family C
    exact ⟨I, G, hG, ⟨Ψ.trans ((((Groupoid.invEquivalence C).symm.trans Φ.symm).congrLeft).trans
      (familyEquiv G))⟩⟩
  · rintro ⟨I, G, hG, ⟨Ψ⟩⟩
    exact ⟨Σ i, SingleObj (G i), inferInstance,
      ⟨(Ψ.trans (familyEquiv G).symm).trans (Groupoid.invEquivalence _).congrLeft⟩⟩

end Families

/-! ### Induced topoi, page 5 -/

variable {C : Type u} [Groupoid.{u} C]

/-- **Page 5**, prop. 1.3 a), in the margin: if `ℰ` is multigaloisian, so is `ℰ/S`. Here for
`ℰ = Ĉ`. -/
@[montpellier "140-2, 5"]
theorem prop_1_3 (F : Cᵒᵖ ⥤ Type u) : IsMultigaloisian.{u} (Over F) := by
  have h : ∀ {X Y : CostructuredArrow yoneda F} (f : X ⟶ Y), IsIso f := fun f => by
    have h1 : IsIso ((CostructuredArrow.proj yoneda F).map f) := inferInstance
    exact isIso_of_reflects_iso f (CostructuredArrow.proj yoneda F)
  exact ⟨CostructuredArrow yoneda F, Groupoid.ofIsIso h, ⟨overEquivPresheafCostructuredArrow F⟩⟩

/-! ### Fibre functors, pages 6 and 8 -/

section Fibre

variable (Φ : (Cᵒᵖ ⥤ Type u) ⥤ Type u)

/-- An element of `Φ(T)` comes from a representable presheaf, for a functor `Φ` which commutes with
the inductive limits. -/
theorem exists_lift_elt [PreservesColimitsOfSize.{u, u} Φ] (T : Cᵒᵖ ⥤ Type u) (z : Φ.obj T) :
    ∃ (c : C) (t : yoneda.obj c ⟶ T) (y : Φ.obj (yoneda.obj c)), Φ.map t y = z := by
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves Φ (denseAtUliftYoneda.{u} T)) z
  let α := (uliftYonedaIsoYoneda.{u} (C := C)).app j.left
  refine ⟨j.left, α.inv ≫ j.hom, Φ.map α.hom y, ?_⟩
  rw [← Functor.map_comp_apply, Iso.hom_inv_id_assoc, ← hy]
  simp

variable [PreservesFiniteLimits Φ] [PreservesColimitsOfSize.{u, u} Φ]

/-- **Page 8**, prop. 1.7: every fibre functor of the multigaloisian topos `Ĉ` is representable, by
a representable presheaf `h_c`. -/
@[montpellier "140-2, 8"]
theorem fibre_representable : ∃ c : C, Nonempty (coyoneda.obj (op (yoneda.obj c)) ≅ Φ) := by
  -- `Φ` is not empty on some `h_c`
  let o : Φ.obj (⊤_ _) :=
    ((terminalIsTerminal.isTerminalObj Φ (⊤_ (Cᵒᵖ ⥤ Type u))).from PUnit) PUnit.unit
  obtain ⟨c, -, ξ, -⟩ := exists_lift_elt Φ (⊤_ _) o
  -- the operation of `ξ` is transitive on the representable presheaves
  have h1 : ∀ (d : C) (η : Φ.obj (yoneda.obj d)), ∃ f : c ⟶ d, Φ.map (yoneda.map f) ξ = η := by
    intro d η
    obtain ⟨l, hl1, hl2⟩ := BinaryFan.IsLimit.lift' (mapIsLimitOfPreservesOfIsLimit Φ _ _
      (FunctorToTypes.binaryProductLimit (yoneda.obj c) (yoneda.obj d)))
      (↾fun _ : PUnit => ξ) (↾fun _ : PUnit => η)
    obtain ⟨b, t, ω, hω⟩ := exists_lift_elt Φ _ (l PUnit.unit)
    obtain ⟨p, hp⟩ := yoneda.map_surjective (t ≫ FunctorToTypes.prod.fst)
    obtain ⟨q, hq⟩ := yoneda.map_surjective (t ≫ FunctorToTypes.prod.snd)
    have h2 : Φ.map (yoneda.map p) ω = ξ := by
      rw [hp, Functor.map_comp_apply, hω]
      exact congrArg (fun k : PUnit ⟶ _ => k PUnit.unit) hl1
    have h3 : Φ.map (yoneda.map q) ω = η := by
      rw [hq, Functor.map_comp_apply, hω]
      exact congrArg (fun k : PUnit ⟶ _ => k PUnit.unit) hl2
    refine ⟨inv p ≫ q, ?_⟩
    rw [← h2, ← Functor.map_comp_apply, ← yoneda.map_comp, IsIso.hom_inv_id_assoc, h3]
  have h4 : ∀ T : Cᵒᵖ ⥤ Type u,
      Function.Bijective fun t : yoneda.obj c ⟶ T => Φ.map t ξ := fun T => by
    constructor
    · intro t t' ht
      obtain ⟨l, hl⟩ := Fork.IsLimit.lift' (isLimitForkMapOfIsLimit Φ _
        (equalizerIsEqualizer t t')) (↾fun _ : PUnit => ξ) (by ext; exact ht)
      obtain ⟨b, r, ω, hω⟩ := exists_lift_elt Φ _ (l PUnit.unit)
      obtain ⟨p, hp⟩ := yoneda.map_surjective (r ≫ equalizer.ι t t')
      rw [← cancel_epi (yoneda.map p), hp, Category.assoc, Category.assoc, equalizer.condition]
    · intro z
      obtain ⟨d, t, η, hη⟩ := exists_lift_elt Φ T z
      obtain ⟨f, hf⟩ := h1 d η
      exact ⟨yoneda.map f ≫ t, by
        change Φ.map (yoneda.map f ≫ t) ξ = z
        rw [Functor.map_comp_apply, hf, hη]⟩
  exact ⟨c, ⟨NatIso.ofComponents (fun T => (Equiv.ofBijective _ (h4 T)).toIso) fun f => by
    ext t
    exact Functor.map_comp_apply Φ t f ξ⟩⟩

/-- **Page 8**: every fibre functor of `Ĉ` is the evaluation at an object of `C`. -/
@[montpellier "140-2, 8"]
theorem fibre_evaluation : ∃ c : C, Nonempty (Φ ≅ (evaluation Cᵒᵖ (Type u)).obj (op c)) := by
  obtain ⟨c, ⟨α⟩⟩ := fibre_representable Φ
  exact ⟨c, ⟨α.symm.trans (curriedYonedaLemma.app (op c))⟩⟩

variable {Φ} in
/-- **Page 6**, prop. 1.4 a): the category of the points of `Ĉ` is a groupoid: every morphism
between fibre functors is an isomorphism. -/
@[montpellier "140-2, 6"]
theorem prop_1_4 {Ψ : (Cᵒᵖ ⥤ Type u) ⥤ Type u} [PreservesFiniteLimits Ψ]
    [PreservesColimitsOfSize.{u, u} Ψ] (m : Φ ⟶ Ψ) : IsIso m := by
  obtain ⟨c, ⟨α⟩⟩ := fibre_representable Φ
  obtain ⟨d, ⟨β⟩⟩ := fibre_representable Ψ
  obtain ⟨g, hg⟩ := coyoneda.map_surjective (α.hom ≫ m ≫ β.inv)
  obtain ⟨f, hf⟩ := yoneda.map_surjective g.unop
  have h1 : IsIso g := by
    rw [← g.op_unop, ← hf]
    infer_instance
  have h2 : m = α.inv ≫ coyoneda.map g ≫ β.hom := by simp [hg]
  rw [h2]
  infer_instance

end Fibre

/-- The fibre functors of the topos `Ĉ`: the functors to the category of sets which commute with the
finite projective limits and with the inductive limits. -/
def isFibre (C : Type u) [Groupoid.{u} C] : ObjectProperty ((Cᵒᵖ ⥤ Type u) ⥤ Type u) :=
  fun Φ => Nonempty (PreservesFiniteLimits Φ) ∧ Nonempty (PreservesColimitsOfSize.{u, u} Φ)

theorem isFibre_evaluation (c : Cᵒᵖ) : isFibre C ((evaluation Cᵒᵖ (Type u)).obj c) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- The evaluation, from `C°` to the category of the fibre functors of `Ĉ`. -/
def toFibre (C : Type u) [Groupoid.{u} C] : Cᵒᵖ ⥤ (isFibre C).FullSubcategory :=
  (isFibre C).lift (evaluation Cᵒᵖ (Type u)) isFibre_evaluation

/-- **Page 8**: the groupoid `C` is the groupoid of the points of `Ĉ`, opposite to the category of
the fibre functors. -/
@[montpellier "140-2, 8"]
theorem isEquivalence_toFibre : (toFibre C).IsEquivalence := by
  have h1 : (evaluation Cᵒᵖ (Type u)).Full :=
    Functor.Full.of_iso (curriedYonedaLemma (C := C))
  have h2 : (evaluation Cᵒᵖ (Type u)).Faithful :=
    Functor.Faithful.of_iso (curriedYonedaLemma (C := C))
  exact {
    faithful := inferInstanceAs ((isFibre C).lift _ _).Faithful
    full := inferInstanceAs ((isFibre C).lift _ _).Full
    essSurj := ⟨fun Φ => by
      obtain ⟨⟨h3⟩, ⟨h4⟩⟩ := Φ.property
      obtain ⟨c, ⟨α⟩⟩ := fibre_evaluation Φ.obj
      exact ⟨op c, ⟨(isFibre C).isoMk α.symm⟩⟩⟩ }

/-- **Page 6**, prop. 1.4 b): for `ℰ` multigaloisian, the canonical functor `ℰ → Hom(C°, Ens)`, `C`
the category of the points of `ℰ`, `C°` that of its fibre functors, is an equivalence of
categories. Here for `ℰ = Ĉ`. -/
@[montpellier "140-2, 6"]
theorem prop_1_4_b : (isFibre C).ι.flip.IsEquivalence := by
  have := isEquivalence_toFibre (C := C)
  have h : ((isFibre C).ι.flip ⋙
      (Functor.whiskeringLeft _ _ (Type u)).obj (toFibre C)).IsEquivalence :=
    inferInstanceAs (𝟭 (Cᵒᵖ ⥤ Type u)).IsEquivalence
  exact Functor.isEquivalence_of_comp_right _
    ((Functor.whiskeringLeft _ _ (Type u)).obj (toFibre C))

/-- The objects of `Ĉ` which are 1-connected. -/
def oneConnected (C : Type u) [Groupoid.{u} C] : ObjectProperty (Cᵒᵖ ⥤ Type u) := OneConnected

theorem oneConnected_yoneda (c : C) : oneConnected C (yoneda.obj c) :=
  ((prop_1_5 (yoneda.obj c)).out 1 5).2 (Functor.IsRepresentable.mk' (Iso.refl _))

/-- **Page 8**, prop. 1.7: the groupoid `C` is equivalent to the full subcategory `ℰ₀` of `ℰ = Ĉ`
formed of the 1-connected objects. On the page the groupoid is that of the points of `ℰ`; by
`fibre_evaluation` the points of `Ĉ` are the objects of `C`. -/
@[montpellier "140-2, 8"]
theorem prop_1_7 :
    ((oneConnected C).lift yoneda oneConnected_yoneda : C ⥤ _).IsEquivalence where
  essSurj := ⟨fun S => by
    obtain ⟨c, ⟨e⟩⟩ := ((prop_1_5 S.obj).out 1 5).1 S.property
    exact ⟨c, ⟨(oneConnected C).isoMk e.toIso⟩⟩⟩

end Grothendieck.Folder140_2Multigalois
