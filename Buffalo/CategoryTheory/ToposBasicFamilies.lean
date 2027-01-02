/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposFreeProducts
public import Buffalo.CategoryTheory.ToposStepGeneration
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the base objects of an algebraic theory

A family `B : I → R` of objects of a topos is basic, for an algebraic theory, if `R` is the end of a
transfinite construction: one starts from the topos which classifies the families of objects indexed
by `I`; at each step one adjoins arrows between objects which are already constructed, or one
inverts arrows; at the limit ordinals one takes 2-colimits. The index asserts that the finite
products of the `B i` then generate `R`. This is false (see
`Buffalo.CategoryTheory.GenerationByProducts`); we prove a corrected statement, which is ours: the
subobjects of the finite products of the `B i` generate `R`.

## Main definitions

* `IsFree B`: the topos `R` classifies the families of objects, with universal family `B`;
* `IsBasic B`: the family `B` is obtained by the transfinite construction;
* `SubProd B`: the subobjects of the finite products of the `B i`.

## Main results

* `IsBasic.coveredBy_subProd`: if `B` is basic, the subobjects of the finite products of the `B i`
  generate `R`;
* `IsBasic.isIso_of_isIso_app`: for a basic family, a morphism between two inverse images is an
  isomorphism as soon as its components on the `B i` are isomorphisms.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v

open CategoryTheory Limits Opposite Bicategory

namespace Buffalo.Topos.Step

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Classify Buffalo.Topos.TwoColim
  Buffalo.Bicat

variable {I : Type v}

/-! ## The definitions -/

/-- The topos `R` classifies the families of objects indexed by `I`, without further structure, and
`B` is the universal family. -/
structure IsFree {R : Type (v + 1)} [Category.{v} R] (B : I → R) : Prop where
  exists_lift : ∀ {E : Type (v + 1)} [Category.{v} E], IsGiraudTopos E → ∀ X : I → E,
    ∃ G : InvIm R E, ∀ i, Nonempty (G.obj.obj (B i) ≅ X i)
  exists_map : ∀ {E : Type (v + 1)} [Category.{v} E], IsGiraudTopos E → ∀ (G₁ G₂ : InvIm R E)
    (a : ∀ i, G₁.obj.obj (B i) ⟶ G₂.obj.obj (B i)), ∃ b : G₁.obj ⟶ G₂.obj, ∀ i, b.app (B i) = a i
  map_ext : ∀ {E : Type (v + 1)} [Category.{v} E], IsGiraudTopos E → ∀ {G₁ G₂ : InvIm R E}
    (b b' : G₁.obj ⟶ G₂.obj), (∀ i, b.app (B i) = b'.app (B i)) → b = b'

/-- The family `B : I → R` of objects of the topos `R` is basic for an algebraic theory: `R` is
obtained from the classifying topos of the families of objects indexed by `I` by a transfinite
construction, whose steps adjoin arrows and axioms (`IsStep`), with 2-colimits, for the inverse
images, at the limit ordinals. -/
inductive IsBasic : ∀ {R : Type (v + 1)} [Category.{v} R], (I → R) → Prop
  | free {R : Type (v + 1)} [Category.{v} R] (hR : IsGiraudTopos R) {B : I → R} (hB : IsFree B) :
      IsBasic B
  | step {R R' : Type (v + 1)} [Category.{v} R] [Category.{v} R'] {B : I → R} (hB : IsBasic B)
      (hR' : IsGiraudTopos R') {F : R ⥤ R'} {H : Type v} {S T : H → R}
      {u : ∀ h, F.obj (S h) ⟶ F.obj (T h)} {Sig : MorphismProperty R} (hF : IsStep F S T u Sig)
      {B' : I → R'} (e : ∀ i, Nonempty (F.obj (B i) ≅ B' i)) : IsBasic B'
  | limit {K : Type v} [LinearOrder K] [WellFoundedLT K] [Nonempty K]
      {F : LocallyDiscrete K ⥤ᵖ Cat.{v, v + 1}} {B : ∀ k, I → F.obj ⟨k⟩}
      (hB : ∀ k, IsBasic (B k))
      (hT : ∀ {i j : K} (f : i ⟶ j), IsInverseImage _ _ (F.map f.toLoc).toFunctor)
      (hT' : ∀ {i j : K} (f : i ⟶ j) (x : I),
        Nonempty ((F.map f.toLoc).toFunctor.obj (B i x) ≅ B j x))
      {X : Type (v + 1)} [Category.{v} X] (hX : IsGiraudTopos X)
      {ξ : Pseudofunctor.Grothendieck F ⥤ X} (hξ : IsTopCocone F X ξ)
      (hU : ∀ (E : Type (v + 1)) [Category.{v} E], IsGiraudTopos E → (hξ.compose E).IsEquivalence)
      {B' : I → X} (e : ∀ k x, Nonempty ((fib F k ⋙ ξ).obj (B k x) ≅ B' x)) : IsBasic B'

lemma IsBasic.isGiraudTopos {R : Type (v + 1)} [Category.{v} R] {B : I → R} (h : IsBasic B) :
    IsGiraudTopos R := by
  cases h <;> assumption

/-! ## The subobjects of the finite products -/

/-- The subobjects of the finite products of the objects `B i`. -/
def SubProd {R : Type*} [Category* R] (B : I → R) : ObjectProperty R := fun A =>
  ∃ (n : ℕ) (x : Fin n → I) (c : Fan fun k => B (x k)) (_ : IsLimit c) (m : A ⟶ c.pt), Mono m

section SubProd

variable {R R' : Type (v + 1)} [Category.{v} R] [Category.{v} R']

lemma subProd_isSubClosed (hR : IsGiraudTopos R) (B : I → R) : IsSubClosed (SubProd B) := by
  have := hR.finiteLimits
  refine ⟨fun A A' m _ ⟨n, x, c, hc, m', _⟩ => ⟨n, x, c, hc, m ≫ m', mono_comp _ _⟩, ?_, ?_⟩
  · refine ⟨⊤_ R, ⟨0, Fin.elim0, Fan.mk (⊤_ R) fun k => k.elim0, ?_, 𝟙 _, inferInstance⟩,
      ⟨terminalIsTerminal⟩⟩
    exact Fan.IsLimit.mk _ (fun s => terminal.from _) (fun _ k => k.elim0)
      fun _ _ _ => terminalIsTerminal.hom_ext _ _
  · rintro A A' ⟨n, x, c, hc, m, _⟩ ⟨n', x', c', hc', m', _⟩
    refine ⟨BinaryFan.mk (prod.fst : A ⨯ A' ⟶ A) prod.snd, ⟨n + n', Fin.append x x',
      Fan.mk (c.pt ⨯ c'.pt) fun k => Fin.addCases
        (motive := fun k => c.pt ⨯ c'.pt ⟶ B (Fin.append x x' k))
        (fun k => prod.fst ≫ c.proj k ≫ eqToHom (by rw [Fin.append_left]))
        (fun k => prod.snd ≫ c'.proj k ≫ eqToHom (by rw [Fin.append_right])) k,
        ?_, prod.map m m', inferInstance⟩, ⟨prodIsProd A A'⟩⟩
    refine Fan.IsLimit.mk _ (fun s => prod.lift
      (Fan.IsLimit.lift hc fun k => s.proj (Fin.castAdd n' k) ≫ eqToHom (by rw [Fin.append_left]))
      (Fan.IsLimit.lift hc' fun k => s.proj (Fin.natAdd n k) ≫
        eqToHom (by rw [Fin.append_right]))) (fun s k => ?_) fun s f hf => ?_
    · induction k using Fin.addCases with
      | left k => simp
      | right k => simp
    · refine Limits.prod.hom_ext (Fan.IsLimit.hom_ext hc _ _ fun k => ?_)
        (Fan.IsLimit.hom_ext hc' _ _ fun k => ?_)
      · have := hf (Fin.castAdd n' k)
        simp [← this]
      · have := hf (Fin.natAdd n k)
        simp [← this]

/-- The inverse image of a subobject of a finite product of the `B i`. -/
lemma SubProd.map {F : R ⥤ R'} (hF : IsInverseImage R R' F) {B : I → R} {B' : I → R'}
    (e : ∀ i, Nonempty (F.obj (B i) ≅ B' i)) {A : R} (hA : SubProd B A) :
    SubProd B' (F.obj A) := by
  obtain ⟨n, x, c, hc, m, _⟩ := hA
  have := hF.1
  refine ⟨n, x, Fan.mk (F.obj c.pt) fun k => F.map (c.proj k) ≫ (e (x k)).some.hom, ?_,
    F.map m, inferInstance⟩
  have h1 := isLimitFanMkObjOfIsLimit F _ _ (hc.ofIsoLimit (Fan.ext (Iso.refl _)
    (fun k => (Category.id_comp _).symm) : c ≅ Fan.mk c.pt c.proj))
  refine Fan.IsLimit.mk _ (fun s => Fan.IsLimit.lift h1 fun k => s.proj k ≫ (e (x k)).some.inv)
    (fun s k => ?_) fun s f hf => Fan.IsLimit.hom_ext h1 _ _ fun k => ?_
  · have h2 := Fan.IsLimit.fac h1 (fun k => s.proj k ≫ (e (x k)).some.inv) k
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans (by simp))
  · refine Eq.trans ?_ (Fan.IsLimit.fac h1 (fun k => s.proj k ≫ (e (x k)).some.inv) k).symm
    rw [← hf k]
    simp [Fan.proj]

/-- An inverse image commutes with the coverings. -/
lemma CoveredBy.map {F : R ⥤ R'} [F.IsLeftAdjoint] {P : ObjectProperty R}
    {P' : ObjectProperty R'} (h : ∀ A, P A → P' (F.obj A)) {A : R} (hA : CoveredBy P A) :
    CoveredBy P' (F.obj A) := fun Z f g H => by
  let adj := Adjunction.ofIsLeftAdjoint F
  refine (adj.homEquiv _ _).injective (hA _ _ fun Q hQ a => ?_)
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, H (h Q hQ)]

end SubProd

/-! ## The first topos -/

section Free

variable {R : Type (v + 1)} [Category.{v} R] {B : I → R}

lemma IsFree.exists_iso (hB : IsFree B) {E : Type (v + 1)} [Category.{v} E]
    (hE : IsGiraudTopos E) (G₁ G₂ : InvIm R E) (a : ∀ i, G₁.obj.obj (B i) ≅ G₂.obj.obj (B i)) :
    Nonempty (G₁.obj ≅ G₂.obj) := by
  obtain ⟨b, hb⟩ := hB.exists_map hE G₁ G₂ fun i => (a i).hom
  obtain ⟨b', hb'⟩ := hB.exists_map hE G₂ G₁ fun i => (a i).inv
  exact ⟨⟨b, b', hB.map_ext hE (G₁ := G₁) (G₂ := G₁) _ _ fun i => by simp [hb, hb'],
    hB.map_ext hE (G₁ := G₂) (G₂ := G₂) _ _ fun i => by simp [hb, hb']⟩⟩

/-- The finite products of the universal family generate the classifying topos of the families of
objects. -/
theorem IsFree.coveredBy_subProd (hB : IsFree B) (hR : IsGiraudTopos R) (X : R) :
    CoveredBy (SubProd B) X := by
  have := hR.finiteLimits
  let M : J₀ I ⥤ R := J₀.extend B
  let τ := imageTopology hR M
  have hY : IsGiraudTopos (Sheaf τ (Type v)) := sheaf_isGiraudTopos _
  obtain ⟨G, hG, ⟨γ⟩⟩ := exists_extension τ hR (F := M)
    ⟨inferInstance, fun _ S hS _ g h H => hS g h H⟩
  obtain ⟨K, hK⟩ := hB.exists_lift hY fun i => (genObj τ).obj (J₀.gen i)
  let K₁ : InvIm R R := ⟨K.obj ⋙ G, isInverseImage_comp K.property hG⟩
  let J : InvIm R R := ⟨𝟭 R, ⟨inferInstance, inferInstance⟩⟩
  obtain ⟨ω⟩ := hB.exists_iso hR K₁ J fun i =>
    G.mapIso (hK i).some ≪≫ γ.app (J₀.gen i) ≪≫ J₀.extendGenIso B i
  intro Z f g h
  refine separating_of_retract hR M hG γ K.obj ω f g fun A a => h ?_ a
  refine ⟨A.unop.card, fun k => A.unop.val ⟨k⟩, Fan.mk (M.obj A) fun k => J₀.prj B A ⟨k⟩, ?_,
    𝟙 _, inferInstance⟩
  have h1 := J₀.isLimitPrj B A
  exact Fan.IsLimit.mk _ (fun s => Fan.IsLimit.lift h1 fun k => s.proj k.down)
    (fun s k => Fan.IsLimit.fac h1 _ _)
    fun s f hf => Fan.IsLimit.hom_ext h1 _ _ fun k =>
      (hf k.down).trans (Fan.IsLimit.fac h1 (fun k => s.proj k.down) k).symm

end Free

/-! ## The corrected statement -/

/-- Correction (ours) of the entry ORG14LNb5gE-7147 (1:59:07) of the index, and of one of the
implications of ORG14LNb5gE-3843 (b) (1:04:03). If the family `B : I → R` is basic for an algebraic
theory, the subobjects of the finite products of the `B i` generate the topos `R`: every object of
`R` is covered by such subobjects. The finite products themselves need not generate `R`
(`Endo.not_generated_by_powers`). -/
@[buffalo "ORG14LNb5gE-7147", buffalo "ORG14LNb5gE-3843"]
theorem IsBasic.coveredBy_subProd {R : Type (v + 1)} [Category.{v} R] {B : I → R}
    (hB : IsBasic B) (X : R) : CoveredBy (SubProd B) X := by
  induction hB with
  | free hR hB => exact hB.coveredBy_subProd hR X
  | step hB hR' hF e ih =>
    rename_i R₀ R' _ _ B₀ F H S T u Sig B'
    have := hF.isInverseImage.2
    let P := (CoveredBy (SubProd B')).limitsClosure lexShape
    refine (hF.coveredBy hB.isGiraudTopos hR' P (fun r => ObjectProperty.le_limitsClosure _ _ _
      ((ih r).map fun A hA => hA.map hF.isInverseImage e)) X).trans fun A hA => ?_
    exact limitsClosure_le_coveredBy hR' (subProd_isSubClosed hR' B') le_rfl A hA
  | limit hB hT hT' hX hξ hU e ih =>
    rename_i K _ _ _ F B₀ X' _ ξ B'
    intro Z f g h
    refine twoColimit_generates (fun k => (hB k).isGiraudTopos) hT hX hξ hU
      (S := fun k => {A : F.obj ⟨k⟩ // SubProd (B₀ k) A}) (fun k A => A.val)
      (fun k A Z f g h => ih k A f g fun Q hQ a => h ⟨Q, hQ⟩ a) f g fun s a => h ?_ a
    exact s.2.property.map (hξ.1 s.1) (e s.1)

/-! ## A second necessary condition -/

/-- If the family `B : I → R` is basic, a morphism between two inverse images out of `R` is an
isomorphism as soon as its components on the base objects `B i` are isomorphisms. -/
theorem IsBasic.isIso_of_isIso_app {R : Type (v + 1)} [Category.{v} R] {B : I → R}
    (hB : IsBasic B) {E : Type (v + 1)} [Category.{v} E] (hE : IsGiraudTopos E)
    (G₁ G₂ : InvIm R E) (b : G₁.obj ⟶ G₂.obj) (hb : ∀ i, IsIso (b.app (B i))) : IsIso b := by
  induction hB with
  | free hR hB =>
    obtain ⟨b', hb'⟩ := hB.exists_map hE G₂ G₁ fun i => inv (b.app _)
    exact ⟨b', hB.map_ext hE (G₁ := G₁) (G₂ := G₁) _ _ fun i => by simp [hb'],
      hB.map_ext hE (G₁ := G₂) (G₂ := G₂) _ _ fun i => by simp [hb']⟩
  | step hB hR' hF e ih =>
    rename_i R₀ R' _ _ B₀ F H S T u Sig B'
    let G₁' : InvIm R₀ E := ⟨F ⋙ G₁.obj, isInverseImage_comp hF.isInverseImage G₁.property⟩
    let G₂' : InvIm R₀ E := ⟨F ⋙ G₂.obj, isInverseImage_comp hF.isInverseImage G₂.property⟩
    have h1 := ih G₁' G₂' (Functor.whiskerLeft F b) fun i => by
      have h2 : b.app (F.obj (B₀ i)) = G₁.obj.map (e i).some.hom ≫ b.app (B' i) ≫
          G₂.obj.map (e i).some.inv := by
        rw [← b.naturality, ← Category.assoc, ← G₁.obj.map_comp, Iso.hom_inv_id, G₁.obj.map_id,
          Category.id_comp]
      have := hb i
      change IsIso (b.app (F.obj (B₀ i)))
      rw [h2]
      infer_instance
    obtain ⟨b', hb'⟩ := hF.exists_map hE G₂ G₁ (inv (Functor.whiskerLeft F b)) fun h => by
      have (r : R₀) : IsIso (b.app (F.obj r)) :=
        inferInstanceAs (IsIso ((Functor.whiskerLeft F b).app r))
      have h3 (r : R₀) : (inv (Functor.whiskerLeft F b)).app r = inv (b.app (F.obj r)) :=
        NatIso.isIso_inv_app _ _
      rw [h3, h3, IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, b.naturality]
    refine ⟨b', hF.map_ext hE (G₁ := G₁) (G₂ := G₁) _ _ ?_,
      hF.map_ext hE (G₁ := G₂) (G₂ := G₂) _ _ ?_⟩
    · rw [Functor.whiskerLeft_comp, hb', IsIso.hom_inv_id, Functor.whiskerLeft_id']
    · rw [Functor.whiskerLeft_comp, hb', IsIso.inv_hom_id, Functor.whiskerLeft_id']
  | limit hB hT hT' hX hξ hU e ih =>
    rename_i K _ _ _ F B₀ X _ ξ B'
    have h1 (k : K) (x : F.obj ⟨k⟩) : IsIso (b.app ((fib F k ⋙ ξ).obj x)) := by
      have h2 := ih k ⟨(fib F k ⋙ ξ) ⋙ G₁.obj, isInverseImage_comp (hξ.1 k) G₁.property⟩
        ⟨(fib F k ⋙ ξ) ⋙ G₂.obj, isInverseImage_comp (hξ.1 k) G₂.property⟩
        (Functor.whiskerLeft (fib F k ⋙ ξ) b) fun i => by
          have h2 : b.app ((fib F k ⋙ ξ).obj (B₀ k i)) = G₁.obj.map (e k i).some.hom ≫
              b.app (B' i) ≫ G₂.obj.map (e k i).some.inv := by
            rw [← b.naturality, ← Category.assoc, ← G₁.obj.map_comp, Iso.hom_inv_id,
              G₁.obj.map_id, Category.id_comp]
          have := hb i
          change IsIso (b.app ((fib F k ⋙ ξ).obj (B₀ k i)))
          rw [h2]
          infer_instance
      exact inferInstanceAs (IsIso ((Functor.whiskerLeft (fib F k ⋙ ξ) b).app x))
    have h2 : IsIso (Functor.whiskerLeft ξ b) :=
      @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun x => h1 x.base x.fiber
    have := hU E hE
    let b₀ : G₁ ⟶ G₂ := ObjectProperty.homMk b
    have h3 : IsIso ((ObjectProperty.ι _).map ((hξ.compose E).map b₀)) := h2
    have h4 : IsIso ((hξ.compose E).map b₀) := isIso_of_reflects_iso _ (ObjectProperty.ι _)
    have h5 : IsIso b₀ := isIso_of_reflects_iso _ (hξ.compose E)
    exact inferInstanceAs (IsIso ((ObjectProperty.ι _).map b₀))

end Buffalo.Topos.Step
