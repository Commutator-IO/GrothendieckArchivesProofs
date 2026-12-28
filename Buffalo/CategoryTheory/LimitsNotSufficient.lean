/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ModelsCharacterization
public import Mathlib.SetTheory.Ordinal.Family
import Grothendieck.Attr

/-!
# Buffalo, topos theory: small limits do not suffice to characterize the algebraic theories

In `models_characterization` the category `S` has small limits and small colimits. We prove that the
small colimits cannot be omitted: there is a locally small category with small limits, with
effective equivalence relations, and with a finitely presentable object `1` which detects the
effective epimorphisms, in which the coproduct `1 ⨿ 1` does not exist. Its objects are the sets
with a binary operation `x *_α y` for each ordinal `α`, such that `x *_α x = x`, and such that
`x *_α y = x` for all `α` large enough. This complements entry 4gynb9uTEE4-24044 of
`docs/buffalo-topos/index.tex`, which mentions the small limits only. The example is ours.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 6:40:44
-/

@[expose] public section

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

/-- A set with idempotent binary operations indexed by the ordinals, which are trivial for the
large ordinals. -/
structure OrdAlg : Type 1 where
  /-- The underlying set. -/
  carrier : Type
  /-- The operations. -/
  op : Ordinal.{0} → carrier → carrier → carrier
  idem : ∀ α x, op α x x = x
  bdd : ∃ β, ∀ α, β ≤ α → ∀ x y, op α x y = x

namespace OrdAlg

/-- The morphisms are the maps which commute with the operations. -/
@[ext]
structure Hom (X Y : OrdAlg) where
  /-- The underlying map. -/
  toFun : X.carrier → Y.carrier
  map_op : ∀ α x y, toFun (X.op α x y) = Y.op α (toFun x) (toFun y)

instance : Category.{0} OrdAlg where
  Hom := Hom
  id X := ⟨id, fun _ _ _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun α x y => by
    simp only [Function.comp_apply, f.map_op, g.map_op]⟩

theorem hom_ext {X Y : OrdAlg} {f g : X ⟶ Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  Hom.ext (funext h)

theorem comp_toFun {X Y Z : OrdAlg} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

/-- The algebra with one element. -/
def pt : OrdAlg := ⟨Unit, fun _ x _ => x, fun _ _ => rfl, 0, fun _ _ _ _ => rfl⟩

/-- The arrow `1 ⟶ X` defined by an element of `X`. -/
def elem {X : OrdAlg} (x : X.carrier) : pt ⟶ X := ⟨fun _ => x, fun α _ _ => (X.idem α x).symm⟩

theorem elem_comp {X Y : OrdAlg} (x : X.carrier) (f : X ⟶ Y) : elem x ≫ f = elem (f.toFun x) := rfl

theorem elem_toFun {X : OrdAlg} (f : pt ⟶ X) : elem (f.toFun ()) = f := rfl

theorem elem_injective {X : OrdAlg} {x y : X.carrier} (h : elem x = elem y) : x = y :=
  congrArg (fun f : pt ⟶ X => f.toFun ()) h

/-- The bounds of a small family of algebras are bounded. -/
theorem exists_bound {J : Type} (F : J → OrdAlg) :
    ∃ β, ∀ j α, β ≤ α → ∀ x y, (F j).op α x y = x := by
  choose β hβ using fun j => (F j).bdd
  exact ⟨⨆ j, β j, fun j α h => hβ j α ((Ordinal.le_iSup β j).trans h)⟩

/-! ## Limits -/

section Limits

variable {J : Type} [SmallCategory J] (F : J ⥤ OrdAlg)

/-- The limit of a diagram of algebras. -/
def lim : OrdAlg where
  carrier := {x : ∀ j, (F.obj j).carrier // ∀ ⦃j j'⦄ (f : j ⟶ j'), (F.map f).toFun (x j) = x j'}
  op α x y := ⟨fun j => (F.obj j).op α (x.val j) (y.val j), fun j j' f => by
    rw [(F.map f).map_op, x.property, y.property]⟩
  idem α x := Subtype.ext (funext fun j => (F.obj j).idem α _)
  bdd := by
    obtain ⟨β, hβ⟩ := exists_bound F.obj
    exact ⟨β, fun α h x y => Subtype.ext (funext fun j => hβ j α h _ _)⟩

instance : HasLimits OrdAlg where
  has_limits_of_shape _ _ := ⟨fun F => ⟨⟨
    { cone :=
        { pt := lim F
          π :=
            { app := fun j => ⟨fun x => x.val j, fun _ _ _ => rfl⟩
              naturality := fun _ _ f => hom_ext (fun x => (x.property f).symm) } }
      isLimit :=
        { lift := fun s => ⟨fun z => ⟨fun j => (s.π.app j).toFun z, fun _ _ f =>
              congrArg (fun g : s.pt ⟶ _ => g.toFun z) (s.w f)⟩, fun α x y =>
                Subtype.ext (funext fun j => (s.π.app j).map_op α x y)⟩
          fac := fun _ _ => rfl
          uniq := fun s _ hm => hom_ext (fun z => Subtype.ext (funext fun j =>
            congrArg (fun g : s.pt ⟶ _ => g.toFun z) (hm j))) } }⟩⟩⟩

end Limits

/-! ## Equivalence relations and effective epimorphisms -/

theorem hasEffectiveEquivRel : HasEffectiveEquivRel OrdAlg := by
  intro E X p q h
  have hE {a b : E.carrier} (h₁ : p.toFun a = p.toFun b) (h₂ : q.toFun a = q.toFun b) : a = b :=
    elem_injective (h.ext (elem a) (elem b) (congrArg elem h₁) (congrArg elem h₂))
  let R (x y : X.carrier) : Prop := ∃ a, p.toFun a = x ∧ q.toFun a = y
  have hR (x y) : R x y ↔ ∃ a : pt ⟶ E, a ≫ p = elem x ∧ a ≫ q = elem y := by
    constructor
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨elem a, rfl, rfl⟩
    · rintro ⟨a, h₁, h₂⟩
      exact ⟨a.toFun (), elem_injective h₁, elem_injective h₂⟩
  let r : Setoid X.carrier := ⟨R, fun x => (hR _ _).2 ((h.equiv pt).refl _),
    fun h' => (hR _ _).2 ((h.equiv pt).symm ((hR _ _).1 h')),
    fun h' h'' => (hR _ _).2 ((h.equiv pt).trans ((hR _ _).1 h') ((hR _ _).1 h''))⟩
  let Y : OrdAlg :=
    { carrier := Quotient r
      op := fun α => Quotient.map₂ (X.op α) (by
        rintro _ _ ⟨a, rfl, rfl⟩ _ _ ⟨b, rfl, rfl⟩
        exact ⟨E.op α a b, p.map_op _ _ _, q.map_op _ _ _⟩)
      idem := fun α => Quotient.ind (fun x => congrArg (Quotient.mk r) (X.idem α x))
      bdd := by
        obtain ⟨β, hβ⟩ := X.bdd
        exact ⟨β, fun α h => Quotient.ind₂ (fun x y => congrArg (Quotient.mk r) (hβ α h x y))⟩ }
  let f : X ⟶ Y := ⟨Quotient.mk r, fun _ _ _ => rfl⟩
  have hw : p ≫ f = q ≫ f := hom_ext (fun a => Quotient.sound ⟨a, rfl, rfl⟩)
  have hs (s : PullbackCone f f) (z : s.pt.carrier) : R (s.fst.toFun z) (s.snd.toFun z) :=
    Quotient.exact (congrArg (fun g : s.pt ⟶ Y => g.toFun z) s.condition)
  choose l hl hl' using hs
  refine ⟨Y, f, ⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw (fun s => ⟨l s, fun α x y => hE ?_ ?_⟩)
    (fun s => hom_ext (hl s)) (fun s => hom_ext (hl' s)) (fun s m h₁ h₂ => hom_ext (fun z =>
      hE ?_ ?_))⟩⟩
  · rw [hl, p.map_op, hl, hl, s.fst.map_op]
  · rw [hl', q.map_op, hl', hl', s.snd.map_op]
  · exact (congrArg (fun g : s.pt ⟶ X => g.toFun z) h₁).trans (hl s z).symm
  · exact (congrArg (fun g : s.pt ⟶ X => g.toFun z) h₂).trans (hl' s z).symm

/-- The image of a morphism. -/
def image {X Y : OrdAlg} (f : X ⟶ Y) : OrdAlg where
  carrier := Set.range f.toFun
  op α x y := ⟨Y.op α x.val y.val, by
    obtain ⟨_, a, rfl⟩ := x
    obtain ⟨_, b, rfl⟩ := y
    exact ⟨X.op α a b, f.map_op α a b⟩⟩
  idem α x := Subtype.ext (Y.idem α _)
  bdd := by
    obtain ⟨β, hβ⟩ := Y.bdd
    exact ⟨β, fun α h x y => Subtype.ext (hβ α h _ _)⟩

theorem effectiveEpi_iff_surjective {X Y : OrdAlg} (f : X ⟶ Y) :
    EffectiveEpi f ↔ Function.Surjective f.toFun := by
  constructor
  · intro _
    let f' : X ⟶ image f := ⟨fun x => ⟨f.toFun x, x, rfl⟩,
      fun α x y => Subtype.ext (f.map_op α x y)⟩
    let i : image f ⟶ Y := ⟨Subtype.val, fun _ _ _ => rfl⟩
    have hd {Z : OrdAlg} (g₁ g₂ : Z ⟶ X) (h : g₁ ≫ f = g₂ ≫ f) : g₁ ≫ f' = g₂ ≫ f' :=
      hom_ext (fun z => Subtype.ext (congrArg (fun g : Z ⟶ Y => g.toFun z) h))
    have h : EffectiveEpi.desc f f' hd ≫ i = 𝟙 Y := by
      rw [← cancel_epi f, ← Category.assoc, EffectiveEpi.fac, Category.comp_id]
      rfl
    intro y
    have hy : ((EffectiveEpi.desc f f' hd).toFun y).val = y :=
      congrArg (fun g : Y ⟶ Y => g.toFun y) h
    rw [← hy]
    exact ((EffectiveEpi.desc f f' hd).toFun y).property
  · intro hf
    choose l hl using hf
    have key {W : OrdAlg} (e : X ⟶ W)
        (h : ∀ {Z : OrdAlg} (g₁ g₂ : Z ⟶ X), g₁ ≫ f = g₂ ≫ f → g₁ ≫ e = g₂ ≫ e)
        {x y : X.carrier} (hxy : f.toFun x = f.toFun y) : e.toFun x = e.toFun y :=
      elem_injective (h (elem x) (elem y) (congrArg elem hxy))
    exact ⟨⟨
      { desc := fun e h => ⟨fun y => e.toFun (l y), fun α x y => by
          rw [← e.map_op]
          exact key e h (by rw [hl, f.map_op, hl, hl])⟩
        fac := fun e h => hom_ext (fun x => key e h (hl _))
        uniq := fun e h m hm => hom_ext (fun y =>
          (congrArg m.toFun (hl y)).symm.trans
            (congrArg (fun g : X ⟶ _ => g.toFun (l y)) hm)) }⟩⟩

/-! ## The object `1` is finitely presentable -/

section Filtered

variable {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ OrdAlg)

/-- The elements `x ∈ F(j)` and `y ∈ F(k)` have the same image in the colimit. -/
def Rel (p q : Σ j, (F.obj j).carrier) : Prop :=
  ∃ (l : J) (f : p.1 ⟶ l) (g : q.1 ⟶ l), (F.map f).toFun p.2 = (F.map g).toFun q.2

omit [IsFiltered J] in
theorem map_map {j k l : J} (f : j ⟶ k) (g : k ⟶ l) (x : (F.obj j).carrier) :
    (F.map g).toFun ((F.map f).toFun x) = (F.map (f ≫ g)).toFun x := by
  rw [F.map_comp]
  rfl

/-- The equivalence relation defining the colimit. -/
def relSetoid' : Setoid (Σ j, (F.obj j).carrier) where
  r := Rel F
  iseqv :=
    { refl := fun p => ⟨p.1, 𝟙 _, 𝟙 _, rfl⟩
      symm := fun ⟨l, f, g, h⟩ => ⟨l, g, f, h.symm⟩
      trans := by
        rintro p q r ⟨l, f, g, h⟩ ⟨l', f', g', h'⟩
        obtain ⟨m, a, b, hab⟩ := IsFiltered.span g f'
        refine ⟨m, f ≫ a, g' ≫ b, ?_⟩
        rw [← map_map, h, map_map, hab, ← map_map, h', map_map] }

/-- The class of an element. -/
abbrev cls {j : J} (x : (F.obj j).carrier) : Quotient (relSetoid' F) :=
  Quotient.mk (relSetoid' F) ⟨j, x⟩

theorem cls_map {j k : J} (f : j ⟶ k) (x : (F.obj j).carrier) :
    cls F ((F.map f).toFun x) = cls F x :=
  Quotient.sound ⟨k, 𝟙 k, f, by rw [F.map_id]; rfl⟩

theorem exists_cls (p q : Quotient (relSetoid' F)) :
    ∃ (j : J) (x y : (F.obj j).carrier), cls F x = p ∧ cls F y = q := by
  obtain ⟨⟨j, x⟩, rfl⟩ := Quotient.exists_rep p
  obtain ⟨⟨k, y⟩, rfl⟩ := Quotient.exists_rep q
  exact ⟨IsFiltered.max j k, _, _, cls_map F (IsFiltered.leftToMax j k) x,
    cls_map F (IsFiltered.rightToMax j k) y⟩

theorem cls_op (α : Ordinal.{0}) {j k : J} {x y : (F.obj j).carrier} {x' y' : (F.obj k).carrier}
    (hx : cls F x = cls F x') (hy : cls F y = cls F y') :
    cls F ((F.obj j).op α x y) = cls F ((F.obj k).op α x' y') := by
  obtain ⟨l, f, g, h⟩ := Quotient.exact hx
  obtain ⟨l', f', g', h'⟩ := Quotient.exact hy
  change (F.map f).toFun x = (F.map g).toFun x' at h
  change (F.map f').toFun y = (F.map g').toFun y' at h'
  obtain ⟨m, a, b, hab⟩ := IsFiltered.span f f'
  let n := IsFiltered.coeq (g ≫ a) (g' ≫ b)
  let c : m ⟶ n := IsFiltered.coeqHom (g ≫ a) (g' ≫ b)
  have hc : (g ≫ a) ≫ c = (g' ≫ b) ≫ c := IsFiltered.coeq_condition _ _
  refine Quotient.sound ⟨n, f ≫ a ≫ c, g ≫ a ≫ c, ?_⟩
  change (F.map _).toFun ((F.obj j).op α x y) = (F.map _).toFun ((F.obj k).op α x' y')
  rw [(F.map _).map_op, (F.map _).map_op]
  have h₁ : (F.map (f ≫ a ≫ c)).toFun x = (F.map (g ≫ a ≫ c)).toFun x' := by
    rw [← map_map, h, map_map]
  have h₂ : (F.map (f ≫ a ≫ c)).toFun y = (F.map (g ≫ a ≫ c)).toFun y' := by
    rw [← Category.assoc, ← Category.assoc, hab, hc, Category.assoc, Category.assoc, ← map_map, h',
      map_map]
  rw [h₁, h₂]

/-- The filtered colimit of a diagram of algebras. -/
def filteredColim : OrdAlg where
  carrier := Quotient (relSetoid' F)
  op α p q := cls F ((F.obj (exists_cls F p q).choose).op α
    (exists_cls F p q).choose_spec.choose (exists_cls F p q).choose_spec.choose_spec.choose)
  idem α p := by
    have h := (exists_cls F p p).choose_spec.choose_spec.choose_spec
    refine (cls_op F α rfl (h.2.trans h.1.symm)).trans ?_
    rw [OrdAlg.idem]
    exact h.1
  bdd := by
    obtain ⟨β, hβ⟩ := exists_bound F.obj
    refine ⟨β, fun α h p q => ?_⟩
    rw [hβ _ α h]
    exact (exists_cls F p q).choose_spec.choose_spec.choose_spec.1

/-- The canonical maps to the filtered colimit. -/
def toFilteredColim (j : J) : F.obj j ⟶ filteredColim F :=
  ⟨fun x => cls F x, fun α x y => by
    have h := (exists_cls F (cls F x) (cls F y)).choose_spec.choose_spec.choose_spec
    exact cls_op F α h.1.symm h.2.symm⟩

/-- The colimit cocone. -/
def filteredCocone : Cocone F where
  pt := filteredColim F
  ι := { app := toFilteredColim F, naturality := fun _ _ f => hom_ext (cls_map F f) }

/-- The map defined by a cocone. -/
def descFun (s : Cocone F) : Quotient (relSetoid' F) → s.pt.carrier :=
  Quotient.lift (fun p => (s.ι.app p.1).toFun p.2) (by
    rintro ⟨j, x⟩ ⟨k, y⟩ ⟨l, f, g, h⟩
    have hs {j k : J} (f : j ⟶ k) (x : (F.obj j).carrier) :
        (s.ι.app k).toFun ((F.map f).toFun x) = (s.ι.app j).toFun x :=
      congrArg (fun g : F.obj j ⟶ s.pt => g.toFun x) (s.w f)
    change (s.ι.app j).toFun x = (s.ι.app k).toFun y
    rw [← hs f, ← hs g]
    exact congrArg _ h)

theorem descFun_op (s : Cocone F) (α : Ordinal.{0}) (p q : Quotient (relSetoid' F)) :
    descFun F s ((filteredColim F).op α p q) = s.pt.op α (descFun F s p) (descFun F s q) := by
  obtain ⟨j, x, y, rfl, rfl⟩ := exists_cls F p q
  have h : (filteredColim F).op α (cls F x) (cls F y) = cls F ((F.obj j).op α x y) :=
    ((toFilteredColim F j).map_op α x y).symm
  rw [h]
  exact (s.ι.app j).map_op α x y

/-- It is a colimit cocone. -/
def filteredCoconeIsColimit : IsColimit (filteredCocone F) where
  desc s := ⟨descFun F s, descFun_op F s⟩
  fac _ _ := rfl
  uniq s _ hm := hom_ext (Quotient.ind (fun p =>
    congrArg (fun g : F.obj p.1 ⟶ s.pt => g.toFun p.2) (hm p.1)))

end Filtered

theorem pt_isFinitelyPresentable : IsFinitelyPresentable.{0} pt := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  refine ⟨fun J _ _ => ⟨fun {F} => ?_⟩⟩
  refine preservesColimit_of_preserves_colimit_cocone (filteredCoconeIsColimit F) ?_
  refine Types.FilteredColimit.isColimitOf _ _ (fun f => ?_) (fun j k f g h => ?_)
  · obtain ⟨⟨j, x⟩, hx⟩ := Quotient.exists_rep (f.toFun ())
    exact ⟨j, elem x, (congrArg (elem (X := filteredColim F)) hx).symm⟩
  · obtain ⟨l, a, b, h⟩ := Quotient.exact (congrArg (fun t : pt ⟶ filteredColim F => t.toFun ()) h)
    exact ⟨l, a, b, hom_ext (fun _ => h)⟩

/-! ## The coproduct `1 ⨿ 1` -/

/-- An algebra in which `x *_β y` is not trivial. -/
def witness (β : Ordinal.{0}) : OrdAlg := by
  classical
  exact
    { carrier := Option Bool
      op := fun α x y => if α = β ∧ x ≠ y then none else x
      idem := fun α x => ite_eq_right (fun h => h.2 rfl)
      bdd := ⟨Order.succ β, fun α h x y => ite_eq_right (fun h' =>
        ((Order.lt_succ β).trans_le h).ne h'.1.symm)⟩ }

/-- The coproduct of two copies of the object `1` does not exist. -/
theorem not_hasBinaryCoproduct : ¬ HasBinaryCoproduct pt pt := by
  intro h
  let P : OrdAlg := pt ⨿ pt
  let a : pt ⟶ P := coprod.inl
  let b : pt ⟶ P := coprod.inr
  obtain ⟨β, hβ⟩ := P.bdd
  let x : pt ⟶ witness β := elem (X := witness β) (some true)
  let y : pt ⟶ witness β := elem (X := witness β) (some false)
  let d : P ⟶ witness β := coprod.desc x y
  have hx : d.toFun (a.toFun ()) = some true :=
    congrArg (fun g : pt ⟶ witness β => g.toFun ()) (coprod.inl_desc x y)
  have hy : d.toFun (b.toFun ()) = some false :=
    congrArg (fun g : pt ⟶ witness β => g.toFun ()) (coprod.inr_desc x y)
  have h₁ := d.map_op β (a.toFun ()) (b.toFun ())
  rw [hβ β le_rfl, hx, hy] at h₁
  have h₂ : (witness β).op β (some true) (some false) = none := ite_eq_left ⟨rfl, by simp⟩
  rw [h₂] at h₁
  exact absurd h₁ (by simp)

end OrdAlg

open OrdAlg

/-- 4gynb9uTEE4-24044 (6:40:44) [thm] (complement: the hypothesis on the colimits is necessary) The
category `OrdAlg` has small limits, its equivalence relations are effective, and its object `1` is
finitely presentable and detects the effective epimorphisms, but `1 ⨿ 1` does not exist; so it is
not the category of models of a theory defined by finite products. -/
@[buffalo "4gynb9uTEE4-24044"]
theorem ordAlg_not_models : HasLimits OrdAlg ∧ HasEffectiveEquivRel OrdAlg ∧
    IsFinitelyPresentable.{0} pt ∧
    (∀ {X Y : OrdAlg} (f : X ⟶ Y), EffectiveEpi f ↔
      Function.Surjective (fun g : pt ⟶ X => g ≫ f)) ∧
    ¬ HasBinaryCoproduct pt pt ∧
    ∀ (R : Type) [SmallCategory R] [HasFiniteProducts R], IsEmpty (OrdAlg ≌ ModelCat R) := by
  refine ⟨inferInstance, hasEffectiveEquivRel, pt_isFinitelyPresentable, fun f => ?_,
    not_hasBinaryCoproduct, fun R _ _ => ⟨fun e => ?_⟩⟩
  · rw [effectiveEpi_iff_surjective]
    constructor
    · intro h g
      obtain ⟨x, hx⟩ := h (g.toFun ())
      exact ⟨elem x, congrArg elem hx⟩
    · intro h y
      obtain ⟨g, hg⟩ := h (elem y)
      exact ⟨g.toFun (), elem_injective hg⟩
  · let _ : Reflective (IsModel (R := R) : ObjectProperty (R ⥤ Type)).ι :=
      ⟨_, Adjunction.ofIsRightAdjoint _⟩
    have : HasColimits (ModelCat R) := hasColimits_of_reflective IsModel.ι
    have : HasColimits OrdAlg := Adjunction.has_colimits_of_equivalence e.functor
    exact not_hasBinaryCoproduct inferInstance

end

end Buffalo.Topos.Envelope
