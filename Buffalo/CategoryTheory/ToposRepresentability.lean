/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposGiraud
public import Buffalo.CategoryTheory.ToposPart03b
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Sites.CartesianClosed
import Grothendieck.Attr

/-!
# Buffalo, topos theory: smallness, representability and existence of adjoints in a topos

Here a topos is the category `Sheaf J (Type u)` of sheaves of sets on a small site.

## Main results

* `small_quotientObject`: the quotient objects of an object form a small set.
* `isLeftAdjoint_of_preservesColimits`: a functor out of a topos commuting with small colimits has
  a right adjoint.
* `isRepresentable_iff`: a presheaf on a topos is representable iff it sends small colimits to
  limits.
* `powerSheaf_isCoseparating`, `isRightAdjoint_of_preservesLimits`: the objects of parts
  `𝓟(G)`, `G` running over generators, are cogenerators; so a functor out of a topos commuting
  with small limits has a left adjoint.

## Implementation notes

The adjoints come from Mathlib's special adjoint functor theorem.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 8:55:52, 9:57:40, 10:32:10,
  and video `PqCQM3Pcl6Q`, 1:02:50
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite TypeCat MonoidalCategory

namespace Buffalo.Topos.Exactness

open Buffalo.Topos.Part02

noncomputable section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-! ## Quotient objects form a small set -/

variable {J} in
/-- Two epimorphisms of sheaves identifying the same sections: one factors through the other. -/
lemma exists_factor {Y Z Z' : Sheaf J (Type u)} (q : Y ⟶ Z) (q' : Y ⟶ Z') [Epi q]
    (h : ∀ (U : Cᵒᵖ) (a b : Y.obj.obj U), q.hom.app U a = q.hom.app U b →
      q'.hom.app U a = q'.hom.app U b) : ∃ d : Z ⟶ Z', q ≫ d = q' := by
  have hp := IsPullback.of_hasPullback q q
  obtain ⟨hc⟩ := ((equivRel_quotient_sheaf J _ _ q).2 hp).2 inferInstance
  have hw : pullback.fst q q ≫ q' = pullback.snd q q ≫ q' := by
    apply Sheaf.hom_ext
    ext U x
    refine h U _ _ ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun k => k.hom) hp.w) U) x
  exact ⟨hc.desc (Cofork.ofπ q' hw), hc.fac _ WalkingParallelPair.one⟩

/-- The pairs of sections identified by a quotient object. -/
def quotientRel (Y : Sheaf J (Type u)) (Q : Subobject (op Y)) :
    ∀ U : C, Set (Y.obj.obj (op U) × Y.obj.obj (op U)) := fun U =>
  {p | Q.arrow.unop.hom.app (op U) p.1 = Q.arrow.unop.hom.app (op U) p.2}

/-- URU5jgTvjhU-32152 (8:55:52) [prop] In a topos, the quotient objects of an object form a small
set. (The subobjects: `Part02.small_subobject`.) -/
@[buffalo "URU5jgTvjhU-32152"]
theorem small_quotientObject (Y : Sheaf J (Type u)) : Small.{u} (Subobject (op Y)) := by
  refine small_of_injective (f := quotientRel J Y) fun Q Q' h => ?_
  have key : ∀ Q Q' : Subobject (op Y), quotientRel J Y Q = quotientRel J Y Q' → Q' ≤ Q := by
    intro Q Q' h
    obtain ⟨d, hd⟩ := exists_factor Q.arrow.unop Q'.arrow.unop fun U a b hab => by
      have : (a, b) ∈ quotientRel J Y Q U.unop := hab
      rw [h] at this
      exact this
    exact Subobject.le_of_comm d.op (Quiver.Hom.unop_inj hd)
  exact le_antisymm (key _ _ h.symm) (key _ _ h)

instance wellPowered_op : WellPowered.{u} (Sheaf J (Type u))ᵒᵖ where
  subobject_small Y := small_quotientObject J Y.unop

/-! ## Generators and adjoints -/

/-- The sheaf associated to a representable presheaf. -/
abbrev repr (U : C) : Sheaf J (Type u) := (presheafToSheaf J (Type u)).obj (yoneda.obj U)

/-- Maps out of `repr J U` are the sections over `U`. -/
def reprEquiv (U : C) (F : Sheaf J (Type u)) : (repr J U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction J (Type u)).homEquiv _ _).trans yonedaEquiv

lemma reprEquiv_comp (U : C) {F G : Sheaf J (Type u)} (a : repr J U ⟶ F) (f : F ⟶ G) :
    reprEquiv J U G (a ≫ f) = f.hom.app (op U) (reprEquiv J U F a) := by
  rw [reprEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_right, yonedaEquiv_comp]
  rfl

/-- The sheaves associated to the representable presheaves generate the topos. -/
theorem repr_isSeparating : (ObjectProperty.ofObj (repr J)).IsSeparating := by
  intro F G f g h
  apply Sheaf.hom_ext
  ext U x
  obtain ⟨a, rfl⟩ := (reprEquiv J U.unop F).surjective x
  have := congrArg (reprEquiv J U.unop G) (h _ ⟨U.unop⟩ a)
  rwa [reprEquiv_comp, reprEquiv_comp] at this

/-- URU5jgTvjhU-37930 (10:32:10) [prop] A functor out of a topos commuting with small colimits has a
right adjoint. In particular the functors `f^*` between topoi have right adjoints `f_*`. -/
@[buffalo "URU5jgTvjhU-37930"]
theorem isLeftAdjoint_of_preservesColimits {D : Type*} [Category.{v} D] [LocallySmall.{u} D]
    (F : Sheaf J (Type u) ⥤ D) [PreservesColimitsOfSize.{u, u} F] : F.IsLeftAdjoint :=
  isLeftAdjoint_of_preservesColimits_of_isSeparating (repr_isSeparating J) F

/-- URU5jgTvjhU-35860 (9:57:40) [prop] In a topos `E`, a functor `P : Eᵒᵖ → Set` is representable
iff it sends small colimits to limits. -/
@[buffalo "URU5jgTvjhU-35860"]
theorem isRepresentable_iff (P : (Sheaf J (Type u))ᵒᵖ ⥤ Type u) :
    P.IsRepresentable ↔ Nonempty (PreservesLimitsOfSize.{u, u} P) := by
  constructor
  · intro h
    exact ⟨preservesLimits_of_natIso P.reprW⟩
  · rintro ⟨_⟩
    have : HasLimitsOfSize.{u, u} (Sheaf J (Type u))ᵒᵖ := inferInstance
    have : P.IsRightAdjoint := isRightAdjoint_of_preservesLimits_of_isCoseparating
      ((ObjectProperty.isCoseparating_op_iff _).2 (repr_isSeparating J)) P
    let adj := Adjunction.ofIsRightAdjoint P
    let Y := (P.leftAdjoint.obj PUnit.{u + 1}).unop
    let e (X : Sheaf J (Type u)) : (X ⟶ Y) ≃ P.obj (op X) :=
      (opEquiv (op Y) (op X)).symm.trans ((adj.homEquiv PUnit.{u + 1} (op X)).trans
        ⟨fun k => k PUnit.unit, fun x => ↾fun _ => x, fun _ => rfl, fun _ => rfl⟩)
    refine (Functor.RepresentableBy.isRepresentable (Y := Y)
      { homEquiv := fun {X} => e X
        homEquiv_comp := fun f g => ?_ })
    exact ConcreteCategory.congr_hom (adj.homEquiv_naturality_right g.op f.op) PUnit.unit

/-! ## Cogenerators -/

section Cogenerators

variable {E : Type*} [Category* E] [CartesianMonoidalCategory E] [MonoidalClosed E]
  (𝒞 : Subobject.Classifier E)

/-- For `b₁ : G → B`, the morphism `B → 𝓟(G)` sending `b` to `{g | b = b₁(g)}`. -/
def graphHom {G B : E} (b₁ : G ⟶ B) : B ⟶ powerObj 𝒞 G :=
  have : Mono (CartesianMonoidalCategory.lift (𝟙 G) b₁) :=
    mono_of_mono_fac (CartesianMonoidalCategory.lift_fst (𝟙 G) b₁)
  (ihom_homEquiv G 𝒞.Ω B).symm (𝒞.χ (CartesianMonoidalCategory.lift (𝟙 G) b₁))

lemma eq_of_comp_graphHom {G B : E} (b₁ b₂ : G ⟶ B)
    (h : b₁ ≫ graphHom 𝒞 b₁ = b₂ ≫ graphHom 𝒞 b₁) : b₁ = b₂ := by
  have hm : Mono (CartesianMonoidalCategory.lift (𝟙 G) b₁) :=
    mono_of_mono_fac (CartesianMonoidalCategory.lift_fst (𝟙 G) b₁)
  let c := 𝒞.χ (CartesianMonoidalCategory.lift (𝟙 G) b₁)
  have h1 : ∀ b : G ⟶ B, (ihom_homEquiv G 𝒞.Ω G) (b ≫ graphHom 𝒞 b₁) = G ◁ b ≫ c := fun b => by
    change ((ihom.adjunction G).homEquiv G 𝒞.Ω).symm (b ≫ (ihom.adjunction G).homEquiv B 𝒞.Ω c) = _
    rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    rfl
  have h2 : ∀ b : G ⟶ B, CartesianMonoidalCategory.lift (𝟙 G) (𝟙 G) ≫ G ◁ b =
      CartesianMonoidalCategory.lift (𝟙 G) b := fun b => by simp
  have h3 : CartesianMonoidalCategory.lift (𝟙 G) b₁ ≫ c =
      CartesianMonoidalCategory.lift (𝟙 G) b₂ ≫ c := by
    rw [← h2 b₁, ← h2 b₂, Category.assoc, Category.assoc, ← h1, ← h1, h]
  have hp := 𝒞.isPullback (CartesianMonoidalCategory.lift (𝟙 G) b₁)
  have h4 : CartesianMonoidalCategory.lift (𝟙 G) b₂ ≫ c = 𝒞.χ₀ G ≫ 𝒞.truth := h3.symm.trans hp.w
  have h5 := hp.lift_fst _ _ h4
  have h6 := congrArg (· ≫ CartesianMonoidalCategory.fst G B) h5
  have h7 := congrArg (· ≫ CartesianMonoidalCategory.snd G B) h5
  simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd, Category.comp_id] at h6 h7
  rw [h6, Category.id_comp] at h7
  exact h7

/-- In a cartesian closed category with a subobject classifier, the objects of parts of a
generating family are a cogenerating family. -/
theorem powerObj_isCoseparating {ι : Type*} {G : ι → E}
    (hG : (ObjectProperty.ofObj G).IsSeparating) :
    (ObjectProperty.ofObj fun i => powerObj 𝒞 (G i)).IsCoseparating := by
  intro A B f g h
  refine hG f g ?_
  rintro _ ⟨i⟩ a
  refine eq_of_comp_graphHom 𝒞 _ _ ?_
  rw [Category.assoc, Category.assoc, h _ ⟨i⟩]

end Cogenerators

/-- A functor out of a topos commuting with small limits has a left adjoint. -/
theorem isRightAdjoint_of_preservesLimits {D : Type*} [Category.{v} D] [LocallySmall.{u} D]
    (F : Sheaf J (Type u) ⥤ D) [PreservesLimitsOfSize.{u, u} F] : F.IsRightAdjoint := by
  obtain ⟨⟨𝒞⟩⟩ : HasSubobjectClassifier (Sheaf J (Type u)) := inferInstance
  have : WellPowered.{u} (Sheaf J (Type u)) := ⟨small_subobject 𝒞⟩
  let i₁ : CartesianMonoidalCategory (Sheaf J (Type u)) := inferInstance
  let i₂ : @MonoidalClosed (Sheaf J (Type u)) _ i₁.toMonoidalCategory :=
    (inferInstance : MonoidalClosed (Sheaf J (Type u)))
  exact isRightAdjoint_of_preservesLimits_of_isCoseparating
    (@powerObj_isCoseparating _ _ i₁ i₂ 𝒞 _ _ (repr_isSeparating J)) F

/-- PqCQM3Pcl6Q-3770 (1:02:50) [prop] The inverse image `f^*` of a morphism of topoi `E → F` has a
left adjoint `f_!` exactly when it commutes with small limits. (The functors `u_!`, `u^*`, `u_*`
between presheaves: `Part03.restr_adjoints`.) -/
@[buffalo "PqCQM3Pcl6Q-3770"]
theorem inv_isRightAdjoint_iff {D : Type u} [SmallCategory D] (K : GrothendieckTopology D)
    (f : Part03.TopMor (Sheaf J (Type u)) (Sheaf K (Type u))) :
    f.inv.IsRightAdjoint ↔ Nonempty (PreservesLimitsOfSize.{u, u} f.inv) := by
  constructor
  · intro h
    exact ⟨(Adjunction.ofIsRightAdjoint f.inv).rightAdjoint_preservesLimits⟩
  · rintro ⟨_⟩
    exact isRightAdjoint_of_preservesLimits K f.inv

end

end Buffalo.Topos.Exactness
