/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ElementaryTopos
public import Buffalo.CategoryTheory.ToposDiaconescu
public import Buffalo.CategoryTheory.ToposPart06a
import Grothendieck.Attr

/-!
# Buffalo, topos theory: epimorphic families; opposite categories which are not accessible

* In a topos the epimorphic families are strictly epimorphic, and remain so after any change of
  base (`epimorphic_strict_universal`).
* A power `Y ^ I` is the limit of the `Y ^ S`, for `S ⊆ I` with fewer than `κ` elements. If `X`
  is `κ`-presentable in the opposite category, every morphism `Y ^ I ⟶ X` factors through some
  `Y ^ S` (`exists_factor_of_isCardinalPresentable_op`).
* So the opposite of the category of abelian groups, and the opposite of a topos whose terminal
  object is not initial, are not accessible (`not_isAccessibleCategory_op_ab`,
  `not_isAccessibleCategory_op_topos`).

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 4:37:34 and 4:45:02
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite Cardinal

namespace Buffalo.Topos.Part06

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Elementary
  Buffalo.Topos.Classify

noncomputable section

/-! ## Epimorphic families -/

/-- 4gynb9uTEE4-16654 (4:37:34) [prop] In a topos `E`, let `g j : Y j ⟶ X` be a small epimorphic
family. Then it is strictly epimorphic (in Mathlib: an effective epimorphic family), and universally
so: for every `a : Z ⟶ X`, the family of the projections `Z ×_X Y j ⟶ Z` is epimorphic and strictly
epimorphic. -/
@[buffalo "4gynb9uTEE4-16654"]
theorem epimorphic_strict_universal {E : Type u} [Category.{v} E] [HasPullbacks E]
    (hE : IsGiraudTopos E) {κ : Type v} {Y : κ → E} {X : E} (g : ∀ j, Y j ⟶ X)
    (hg : ∀ {T : E} (u w : X ⟶ T), (∀ j, g j ≫ u = g j ≫ w) → u = w) :
    EffectiveEpiFamily Y g ∧ ∀ {Z : E} (a : Z ⟶ X),
      (∀ {T : E} (u w : Z ⟶ T), (∀ j, pullback.fst a (g j) ≫ u = pullback.fst a (g j) ≫ w) →
        u = w) ∧
      EffectiveEpiFamily (fun j => pullback a (g j)) fun j => pullback.fst a (g j) := by
  have := hE.finiteLimits
  have h := isGiraudTopos_iff.1 hE
  have key : ∀ {Y : κ → E} {X : E} (g : ∀ j, Y j ⟶ X),
      (∀ {T : E} (u w : X ⟶ T), (∀ j, g j ≫ u = g j ≫ w) → u = w) → EffectiveEpiFamily Y g :=
    fun {Y X} g hg => by
      have hgl := fun {W : E} (e : ∀ j, Y j ⟶ W) (he : ∀ {Z : E} (j k : κ) (a : Z ⟶ Y j)
        (b : Z ⟶ Y k), a ≫ g j = b ≫ g k → a ≫ e j = b ≫ e k) =>
        h.glue g hg e fun j k _ a b => he j k a b
      exact ⟨⟨{
        desc := fun e he => (hgl e he).choose
        fac := fun e he => (hgl e he).choose_spec
        uniq := fun e he m hm => hg _ _ fun j => (hm j).trans ((hgl e he).choose_spec j).symm }⟩⟩
  refine ⟨key g hg, fun {Z} a => ?_⟩
  have h1 : ∀ {T : E} (u w : Z ⟶ T),
      (∀ j, pullback.fst a (g j) ≫ u = pullback.fst a (g j) ≫ w) → u = w := fun u w huw =>
    h.cover_of_jointlyEpi g hg a u w fun j P k k' hk => by
      rw [← pullback.lift_fst k k' hk, Category.assoc, Category.assoc, huw j]
  exact ⟨h1, key _ h1⟩

/-! ## Powers and partial powers -/

section Powers

variable {C : Type u} [Category.{v} C] {I : Type w} (Y : C) [HasProducts.{w} C]

/-- The powers `Y ^ S`, for the subsets `S` of `I` with fewer than `κ` elements, and the
restrictions. -/
@[simps]
def partialPow (I : Type w) (κ : Cardinal.{w}) : (HasCardinalLT.Set I κ)ᵒᵖ ⥤ C where
  obj S := ∏ᶜ fun _ : S.unop.val => Y
  map {S T} h := Pi.lift fun i => Pi.π (fun _ : S.unop.val => Y) ⟨i.val, leOfHom h.unop i.property⟩

variable {Y} in
/-- The restriction to `S` of the power `Y ^ I`. -/
def restr {c : Fan fun _ : I => Y} (S : Set I) : c.pt ⟶ ∏ᶜ fun _ : S => Y :=
  Pi.lift fun i => c.proj i.val

variable {Y} in
@[reassoc (attr := simp)]
lemma restr_π {c : Fan fun _ : I => Y} (S : Set I) (i : S) :
    restr (c := c) S ≫ Pi.π _ i = c.proj i.val := by simp [restr]

variable {Y} in
lemma comp_restr_comp_eq {c : Fan fun _ : I => Y} {S : Set I} {W X : C} (a b : W ⟶ c.pt)
    (h : ∀ i ∈ S, a ≫ c.proj i = b ≫ c.proj i) (g : (∏ᶜ fun _ : S => Y) ⟶ X) :
    a ≫ restr S ≫ g = b ≫ restr S ≫ g := by
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ g) (Pi.hom_ext _ _ fun i => by simp [h _ i.property])

variable {Y} in
/-- The cone of the restrictions. -/
@[simps]
def partialPowCone (c : Fan fun _ : I => Y) (κ : Cardinal.{w}) : Cone (partialPow Y I κ) where
  pt := c.pt
  π := { app := fun S => restr S.unop.val
         naturality := fun S T h => Pi.hom_ext _ _ fun i => by
           simp [partialPow, restr] }

variable {Y} in
/-- The power `Y ^ I` is the limit of the `Y ^ S`. -/
def partialPowConeIsLimit {c : Fan fun _ : I => Y} (hc : IsLimit c) {κ : Cardinal.{w}}
    (hκ : ℵ₀ ≤ κ) : IsLimit (partialPowCone c κ) :=
  let o : I → (HasCardinalLT.Set I κ)ᵒᵖ := fun i =>
    op ⟨({i} : Set I), hasCardinalLT_of_finite _ _ hκ⟩
  { lift := fun s => Fan.IsLimit.lift hc fun i => s.π.app (o i) ≫ Pi.π _ ⟨i, rfl⟩
    fac := fun s S => Pi.hom_ext _ _ fun i => by
      have h1 : (o i.val).unop ≤ S.unop := fun j hj => by
        rw [Set.mem_singleton_iff.1 hj]; exact i.property
      have h2 := s.w (homOfLE h1).op
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg _ (restr_π _ _)).trans ((Fan.IsLimit.fac hc _ _).trans ?_)
      refine (congrArg (· ≫ Pi.π (fun _ : ((o i.val).unop.val : Set I) => Y) ⟨i.val, rfl⟩)
        h2.symm).trans ((Category.assoc _ _ _).trans (congrArg (s.π.app S ≫ ·) ?_))
      exact limit.lift_π _ _
    uniq := fun s m hm => Fan.IsLimit.hom_ext hc _ _ fun i => by
      refine Eq.trans ?_ (Fan.IsLimit.fac hc _ _).symm
      refine Eq.trans ?_ (congrArg (· ≫ Pi.π (fun _ : ((o i).unop.val : Set I) => Y) ⟨i, rfl⟩)
        (hm (o i)))
      exact (congrArg (m ≫ ·) (restr_π (c := c) ((o i).unop.val : Set I) ⟨i, rfl⟩).symm).trans
        (Category.assoc m (restr (c := c) _) _).symm }

variable {Y} in
/-- If `X` is `κ`-presentable as an object of the opposite category, every morphism `Y ^ I ⟶ X`
factors through `Y ^ S` for a subset `S` of `I` with fewer than `κ` elements. -/
theorem exists_factor_of_isCardinalPresentable_op {c : Fan fun _ : I => Y} (hc : IsLimit c) (X : C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalPresentable (op X) κ] (f : c.pt ⟶ X) :
    ∃ (S : Set I) (_ : HasCardinalLT S κ) (g : (∏ᶜ fun _ : S => Y) ⟶ X), restr S ≫ g = f := by
  have hκ : ℵ₀ ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  have hl : IsColimit (partialPowCone c κ).op := (partialPowConeIsLimit hc hκ).op
  have : IsCardinalFiltered (HasCardinalLT.Set I κ)ᵒᵖᵒᵖ κ :=
    IsCardinalFiltered.of_equivalence κ (opOpEquivalence _).symm
  obtain ⟨S, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hl (X := op X) f.op
  exact ⟨S.unop.unop.val, S.unop.unop.property, g.unop, congrArg Quiver.Hom.unop hg⟩

lemma exists_notMem_of_hasCardinalLT {κ : Cardinal.{w}} {S : Set κ.out} (hS : HasCardinalLT S κ) :
    ∃ i, i ∉ S := by
  by_contra h
  push Not at h
  have h1 : HasCardinalLT κ.out κ :=
    hS.of_injective (fun i => ⟨i, h i⟩) fun _ _ e => congrArg Subtype.val e
  rw [hasCardinalLT_iff_cardinal_mk_lt] at h1
  simp at h1

end Powers

/-! ## The opposite of the category of abelian groups -/

/-- The group with two elements. -/
abbrev two : AddCommGrpCat.{u} := .of (ULift.{u} (ZMod 2))

/-- 4gynb9uTEE4-17102 (4:45:02) [prop] In the opposite of the category of abelian groups, the group
with two elements is not `κ`-presentable, whatever `κ`: a linear form on `𝔽₂ ^ κ` which is `1` on
the constant family `1` and `0` on the families with fewer than `κ` nonzero terms factors through no
`𝔽₂ ^ S` with `S` of cardinality `< κ`. -/
@[buffalo "4gynb9uTEE4-17102"]
theorem not_isCardinalPresentable_op_two (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    ¬ IsCardinalPresentable (op two.{u}) κ := by
  classical
  intro _
  have hκ : ℵ₀ ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  let V : Type u := κ.out → ULift.{u} (ZMod 2)
  let p : Submodule (ZMod 2) V :=
    { carrier := {z | HasCardinalLT {i // z i ≠ 0} κ}
      zero_mem' := by
        have : IsEmpty {i : κ.out // (0 : V) i ≠ 0} := ⟨fun i => i.property rfl⟩
        exact hasCardinalLT_of_finite _ _ hκ
      add_mem' := fun {a b} ha hb => by
        have h1 : HasCardinalLT ({i // a i ≠ 0} ⊕ {i // b i ≠ 0}) κ :=
          (hasCardinalLT_sum_iff _ _ _ hκ).2 ⟨ha, hb⟩
        have h2 : ∀ i : {i // (a + b) i ≠ 0}, a i.val = 0 → b i.val ≠ 0 := fun i hi hi' =>
          i.property (by rw [Pi.add_apply, hi, hi', add_zero])
        refine h1.of_injective (fun i : {i // (a + b) i ≠ 0} => if h : a i.val = 0 then
          Sum.inr ⟨i.val, h2 i h⟩ else Sum.inl ⟨i.val, h⟩) fun i j hij => ?_
        dsimp only at hij
        split_ifs at hij with h3 h4 h4
        · exact Subtype.ext (Subtype.ext_iff.1 (Sum.inr.inj hij) :)
        · exact Subtype.ext (Subtype.ext_iff.1 (Sum.inl.inj hij) :)
      smul_mem' := fun r a ha => by
        refine HasCardinalLT.of_injective ha (fun i : {i // (r • a) i ≠ 0} =>
          ⟨i.val, fun h => i.property (by rw [Pi.smul_apply, h, smul_zero])⟩) fun i j hij => ?_
        exact Subtype.ext (Subtype.ext_iff.1 hij :) }
  let o : V := fun _ => ⟨1⟩
  have ho : o ∉ p := fun h => by
    obtain ⟨i, hi⟩ := exists_notMem_of_hasCardinalLT (S := {i | o i ≠ 0}) h
    exact hi fun h => absurd (congrArg ULift.down h) (by decide)
  obtain ⟨φ, hφ, hpφ⟩ := p.exists_le_ker_of_notMem ho
  let P := AddCommGrpCat.HasLimit.productLimitCone fun _ : κ.out => two.{u}
  let f : P.cone.pt ⟶ two :=
    AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp φ.toAddMonoidHom)
  obtain ⟨S, hS, g, hg⟩ := exists_factor_of_isCardinalPresentable_op P.isLimit two κ f
  let e : V →+ V :=
    { toFun := fun z i => if i ∈ S then 0 else z i
      map_zero' := funext fun i => ite_self _
      map_add' := fun a b => funext fun i => by
        change (if i ∈ S then 0 else a i + b i) =
          (if i ∈ S then 0 else a i) + if i ∈ S then 0 else b i
        split_ifs <;> simp }
  let e' : P.cone.pt ⟶ P.cone.pt := AddCommGrpCat.ofHom e
  have h1 : e' ≫ f = 0 := by
    refine (congrArg (e' ≫ ·) hg.symm).trans ((comp_restr_comp_eq e' 0 (fun i hi => ?_) g).trans
      zero_comp)
    refine Eq.trans ?_ zero_comp.symm
    ext z
    exact congrArg ULift.down (ite_eq_left hi : (if i ∈ S then 0 else z i) = 0)
  have h2 : φ (e o) = 0 := congrArg ULift.down (ConcreteCategory.congr_hom h1 o)
  have h3 : o - e o ∈ p := by
    refine HasCardinalLT.of_injective hS (fun i : {i // (o - e o) i ≠ 0} => ⟨i.val, ?_⟩)
      fun i j hij => Subtype.ext (Subtype.ext_iff.1 hij :)
    by_contra h
    exact i.property ((congrArg (o i.val - ·) (ite_eq_right h)).trans (sub_self _))
  have h4 : φ (o - e o) = 0 := hpφ h3
  rw [map_sub, h2, sub_zero] at h4
  exact hφ h4

/-- 4gynb9uTEE4-17102 (4:45:02) [prop] The opposite of the category of abelian groups is not
accessible. -/
@[buffalo "4gynb9uTEE4-17102"]
theorem not_isAccessibleCategory_op_ab : ¬ IsAccessibleCategory.{u} AddCommGrpCat.{u}ᵒᵖ := by
  intro h
  obtain ⟨κ, hκ, hP⟩ := Functor.IsAccessible.exists_cardinal.{u} (coyoneda.obj (op (op two.{u})))
  exact not_isCardinalPresentable_op_two κ hP

/-! ## The opposite of a topos -/

section Topos

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [HasProducts.{w} E]

omit [HasFiniteLimits E] in
/-- If `E` has products, a subobject classifier `Ω` and a morphism `t : 1 ⟶ Ω` other than “true”,
then `Ω` is not `κ`-presentable in the opposite category: the characteristic morphism of a point of
`Ω ^ κ` factors through no `Ω ^ S` with `S` of cardinality `< κ`. -/
theorem not_isCardinalPresentable_op_classifier (𝒞 : Subobject.Classifier E)
    (t : ⊤_ E ⟶ 𝒞.Ω) (ht : t ≠ tr 𝒞 _) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    ¬ IsCardinalPresentable (op 𝒞.Ω) κ := by
  classical
  intro _
  let c : Fan fun _ : κ.out => 𝒞.Ω := Fan.mk (∏ᶜ fun _ => 𝒞.Ω) (Pi.π _)
  have hc : IsLimit c := productIsProduct _
  let y : ⊤_ E ⟶ c.pt := Pi.lift fun _ => tr 𝒞 _
  obtain ⟨χ, hχ⟩ := exists_pred 𝒞 y
  obtain ⟨S, hS, g, hg⟩ := exists_factor_of_isCardinalPresentable_op hc 𝒞.Ω κ χ
  obtain ⟨i, hi⟩ := exists_notMem_of_hasCardinalLT hS
  let z : ⊤_ E ⟶ c.pt := Pi.lift fun j => if j = i then t else tr 𝒞 _
  have h1 : z ≫ restr (c := c) S = y ≫ restr (c := c) S := Pi.hom_ext _ _ fun j => by
    have hj : j.val ≠ i := fun e => hi (e ▸ j.property)
    simp [z, y, c, hj]
  have h2 : Holds χ z := by
    have h3 : Holds χ y := (hχ y).2 ⟨𝟙 _, Category.id_comp _⟩
    change z ≫ χ = _
    rw [← hg, reassoc_of% h1, hg]
    exact h3
  obtain ⟨a, ha⟩ := (hχ z).1 h2
  have h4 : z = y := by rw [← ha, terminal.hom_ext a (𝟙 _), Category.id_comp]
  have h5 := congrArg (· ≫ Pi.π _ i) h4
  simp only [z, y, limit.lift_π, Fan.mk_π_app, ite_true] at h5
  exact ht h5

/-- 4gynb9uTEE4-17102 (4:45:02) [prop] The opposite of a nondegenerate topos `E`, that is one whose
terminal object is not initial, is not accessible. -/
@[buffalo "4gynb9uTEE4-17102"]
theorem not_isAccessibleCategory_op_topos {E : Type u} [Category.{v} E] [HasTerminal E]
    (hE : IsGiraudTopos E) (h0 : ¬ Nonempty (IsInitial (⊤_ E))) :
    ¬ IsAccessibleCategory.{v} Eᵒᵖ := by
  intro h
  have := hE.finiteLimits
  have : HasLimitsOfSize.{v, v} E := by
    obtain ⟨D, _, K, ⟨e⟩⟩ := isGiraudTopos_iff_exists_sheaf.1 hE
    exact Adjunction.has_limits_of_equivalence e.functor
  obtain ⟨⟨𝒞⟩⟩ := (isGiraudTopos_iff_elementary.1 hE).1.classifier
  obtain ⟨κ, hκ, hP⟩ := Functor.IsAccessible.exists_cardinal.{v} (coyoneda.obj (op (op 𝒞.Ω)))
  obtain ⟨_, ⟨_⟩⟩ := (isGiraudTopos_iff_elementary.1 hE).1.closed
  have := hE.coproducts
  obtain ⟨φ, hφ⟩ := Elementary.exists_false (𝒞 := 𝒞) (⊤_ E)
  refine not_isCardinalPresentable_op_classifier 𝒞 φ (fun h1 => ?_) κ hP
  exact h0 (hφ (𝟙 _) (by rw [Holds, h1, Category.id_comp]))

end Topos

end

end Buffalo.Topos.Part06
