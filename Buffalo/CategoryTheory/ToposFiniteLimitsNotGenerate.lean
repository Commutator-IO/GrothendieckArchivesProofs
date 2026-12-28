/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposThreeSteps
import Grothendieck.Attr

/-!
# Buffalo, topos theory: finite limits of the base objects need not generate

Let `B : I → R` be a basic family of an algebraic theory. The subobjects of the finite products of
the `B i` generate the topos `R`. The objects deduced from the `B i` by finite limits need not
generate it: arrows which are added later in the construction, with a target which is not a product
of the `B i`, define new subobjects. The example has `I` empty: one adjoins to the topos of sets an
arrow `t` from `1` to `1 ⊔ 1`. The finite limits of the empty family are the terminal objects; the
part `V` of `1` where `t` is the first coprojection receives no arrow from `1`, and it is not
initial.

## Main results

* `exists_isBasic_not_coveredBy`: the counterexample;
* `isGiraudTopos_iff_exists_isBasic`: the topoi are the categories of constructions of the algebraic
  theories.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Step

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Classify Buffalo.Topos.TwoColim

/-- A category `R` is a topos if and only if it is the category of constructions of an algebraic
theory: there is a small basic family of objects of `R`. By definition the steps of the construction
are taken among the topoi; they exist, by `exists_adjoin_arrows`, `exists_adjoin_axioms` and
`exists_topos_twoColimit`. -/
@[buffalo "ORG14LNb5gE-3843"]
theorem isGiraudTopos_iff_exists_isBasic {R : Type (v + 1)} [Category.{v} R] :
    IsGiraudTopos R ↔ ∃ (I : Type v) (B : I → R), IsBasic B :=
  ⟨exists_isBasic, fun ⟨_, _, h⟩ => h.isGiraudTopos⟩

section Limits

variable {R : Type*} [Category* R]

/-- The finite limits of the empty family are the terminal objects. -/
lemma limitsClosure_empty {A : R}
    (hA : (ObjectProperty.ofObj (fun i : PEmpty.{v + 1} => i.elim : PEmpty → R)).limitsClosure
      lexShape A) : Nonempty (IsTerminal A) := by
  let P : ObjectProperty R := fun A => Nonempty (IsTerminal A)
  have hP : P.IsClosedUnderIsomorphisms := ⟨fun e ⟨h⟩ => ⟨h.ofIso e⟩⟩
  have h1 (b : Bool) : P.IsClosedUnderLimitsOfShape (lexShape b) :=
    ⟨fun A ⟨pr⟩ => ⟨IsTerminal.ofUniqueHom
      (fun X => pr.isLimit.lift ⟨X, { app := fun j => (pr.prop_diag_obj j).some.from X
                                      naturality := fun j j' f =>
                                        (pr.prop_diag_obj j').some.hom_ext _ _ }⟩)
      fun X m => pr.isLimit.hom_ext fun j => (pr.prop_diag_obj j).some.hom_ext _ _⟩⟩
  refine ObjectProperty.limitsClosure_le (Q := P) ?_ _ hA
  rintro _ ⟨i⟩
  exact i.elim

end Limits

section Example

variable {R R' : Type (v + 1)} [Category.{v} R] [Category.{v} R']

/-- The coprojections of `1 ⊔ 1` differ at every point. -/
lemma map_inl_ne_map_inr [HasFiniteLimits R] [HasColimitsOfSize.{0, 0} R]
    (G : InvIm R (Type v)) :
    G.obj.map (coprod.inl : ⊤_ R ⟶ (⊤_ R) ⨿ (⊤_ R)) ≠ G.obj.map coprod.inr := by
  intro h
  have := G.property.1
  have := G.property.2
  have : PreservesColimitsOfSize.{0, 0} G.obj :=
    (Adjunction.ofIsLeftAdjoint G.obj).leftAdjoint_preservesColimits
  have hT : IsTerminal (G.obj.obj (⊤_ R)) := terminalIsTerminal.isTerminalObj G.obj
  let x : G.obj.obj (⊤_ R) := hT.from PUnit.{v + 1} PUnit.unit
  have hl := mapIsColimitOfPreservesOfIsColimit G.obj _ _ (coprodIsCoprod (⊤_ R) (⊤_ R))
  let c : BinaryCofan (G.obj.obj (⊤_ R)) (G.obj.obj (⊤_ R)) :=
    BinaryCofan.mk (P := ULift.{v} Bool) (↾fun _ => ⟨true⟩) (↾fun _ => ⟨false⟩)
  have h1 : G.obj.map (coprod.inl : ⊤_ R ⟶ (⊤_ R) ⨿ (⊤_ R)) ≫ hl.desc c = ↾fun _ => ⟨true⟩ :=
    hl.fac c ⟨.left⟩
  have h2 : G.obj.map (coprod.inr : ⊤_ R ⟶ (⊤_ R) ⨿ (⊤_ R)) ≫ hl.desc c = ↾fun _ => ⟨false⟩ :=
    hl.fac c ⟨.right⟩
  have h3 := congrArg ULift.down (ConcreteCategory.congr_hom
    (h2.symm.trans ((congrArg (· ≫ hl.desc c) h).symm.trans h1)) x)
  exact Bool.false_ne_true h3

/-- If one adjoins to a topos `R` which has a point an arrow `t` from `1` to `1 ⊔ 1`, the terminal
objects do not generate. -/
theorem not_coveredBy_terminal (hR' : IsGiraudTopos R')
    [HasFiniteLimits R] [HasColimitsOfSize.{0, 0} R] (G₀ : InvIm R (Type v)) {F : R ⥤ R'}
    {u : PUnit.{v + 1} → (F.obj (⊤_ R) ⟶ F.obj ((⊤_ R) ⨿ (⊤_ R)))}
    (hF : IsStep F (fun _ => ⊤_ R) (fun _ => (⊤_ R) ⨿ (⊤_ R)) u ⊥) :
    ∃ X : R', ¬ CoveredBy (fun A => Nonempty (IsTerminal A)) X := by
  have := hR'.finiteLimits
  have := hF.isInverseImage.1
  let a : F.obj (⊤_ R) ⟶ F.obj ((⊤_ R) ⨿ (⊤_ R)) := F.map coprod.inl
  let b : F.obj (⊤_ R) ⟶ F.obj ((⊤_ R) ⨿ (⊤_ R)) := F.map coprod.inr
  have hab (G : InvIm R' (Type v)) : G.obj.map a ≠ G.obj.map b :=
    map_inl_ne_map_inr ⟨F ⋙ G.obj, isInverseImage_comp hF.isInverseImage G.property⟩
  have hu (t : ⊤_ R ⟶ (⊤_ R) ⨿ (⊤_ R)) :
      ∃ G : InvIm R' (Type v), G.obj.map (u ⟨⟩) = G.obj.map (F.map t) := by
    obtain ⟨G, e, he⟩ := hF.exists_lift point_isGiraudTopos G₀ (fun _ _ _ h => h.elim)
      fun _ => G₀.obj.map t
    exact ⟨G, (cancel_mono (e.hom.app _)).1 ((he ⟨⟩).trans (e.hom.naturality t).symm)⟩
  have hT : IsTerminal (F.obj (⊤_ R)) := terminalIsTerminal.isTerminalObj F
  refine ⟨pullback (u ⟨⟩) a, fun h => ?_⟩
  have h1 : (pullback.fst (u ⟨⟩) a) ≫ a = pullback.fst (u ⟨⟩) a ≫ b := by
    refine h _ _ fun Q ⟨hQ⟩ x => ?_
    exfalso
    obtain ⟨G, hG⟩ := hu coprod.inr
    refine hab G ?_
    let y : Q ⟶ F.obj (⊤_ R) := x ≫ pullback.fst (u ⟨⟩) a
    have hy : IsIso y := isIso_of_isTerminal hQ hT y
    have h2 : y ≫ u ⟨⟩ = y ≫ a := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ a) (hT.hom_ext _ _)
    rw [← (cancel_epi y).1 h2, hG]
  obtain ⟨G, hG⟩ := hu coprod.inl
  refine hab G ?_
  have := G.property.1
  have h2 := (IsPullback.of_hasPullback (u ⟨⟩) a).map G.obj
  have h3 := h2.lift_fst (𝟙 _) (𝟙 _) (by rw [hG])
  have h4 := congrArg (h2.lift (𝟙 _) (𝟙 _) (by rw [hG]) ≫ ·) (congrArg G.obj.map h1)
  simpa only [Functor.map_comp, reassoc_of% h3] using h4

/-- There is an algebraic theory, with the topos `R`, and a basic family `B` of `R` such that the
objects of `R` deduced from the `B i` by finite limits do not generate `R`. So in the corrected
statement `IsBasic.coveredBy_subProd` the subobjects of the finite products cannot be replaced by
the finite limits of the base objects. -/
theorem exists_isBasic_not_coveredBy :
    ∃ (R : Type (v + 1)) (_ : Category.{v} R) (B : PEmpty.{v + 1} → R), IsBasic B ∧
      ∃ X : R, ¬ CoveredBy ((ObjectProperty.ofObj B).limitsClosure lexShape) X := by
  let R₀ := (J₀ PEmpty.{v + 1})ᵒᵖ ⥤ Type v
  have hR₀ : IsGiraudTopos R₀ := presheaf_isGiraudTopos
  have := hR₀.finiteLimits
  obtain ⟨R, _, hR, F, u, hF⟩ := exists_adjoin_arrows hR₀ (H := PUnit.{v + 1}) (fun _ => ⊤_ R₀)
    fun _ => (⊤_ R₀) ⨿ (⊤_ R₀)
  obtain ⟨G₀, -⟩ := (isFree_yoneda PEmpty.{v + 1}).exists_lift point_isGiraudTopos.{v}
    fun i => i.elim
  obtain ⟨X, hX⟩ := not_coveredBy_terminal hR G₀ hF
  refine ⟨R, _, fun i => i.elim, .step (.free hR₀ (isFree_yoneda _)) hR hF fun i => i.elim, X,
    fun h => hX fun Z f g H => h f g fun Q hQ a => H (limitsClosure_empty hQ) a⟩

end Example

end Buffalo.Topos.Step
