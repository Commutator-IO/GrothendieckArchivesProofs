/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposObjectSubtopoi
public import Buffalo.CategoryTheory.ToposPart03c
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the topos of the Sierpiński space

Let `Δ₁ = {0 → 1}`, realized as the ordered set of the subsets of a point. The topos of presheaves
on `Δ₁` classifies the subobjects of the terminal object; it is equivalent to the subtopos `Φ₀₁` of
the topos classifying the objects, and to the topos of sheaves on the Sierpiński space.

## Main results

* `subterminalClassified`: `InvIm (Δ₁^) E` is equivalent to the ordered set of the subobjects of the
  terminal object of `E`;
* `phi₀₁Equiv`: `Φ₀₁ ≌ Δ₁^`;
* `sierpinskiEquiv`, `sierpinskiHomeo`, `spectrumHomeo`: the Sierpiński space, and the spectrum of a
  discrete valuation ring.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 2:55:37–2:57:45
-/

@[expose] public section

universe v w

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

/-- The ordered set `Δ₁ = {0 → 1}`, realized as the ordered set of the subsets of a point. -/
abbrev Δ₁ : Type v := Set PUnit.{v + 1}

instance : SmallCategory Δ₁.{v} := inferInstance

instance : HasFiniteLimits Δ₁.{v} := inferInstance

section Classify

variable {E : Type w} [Category.{v} E]

section Extend

variable [HasFiniteProducts E] (x : E)

/-- The left exact functor `Δ₁ ⥤ E` attached to a subobject of the terminal object: its value on `s`
is the product of the copies of `x` indexed by the complement of `s`. -/
noncomputable def ofSubterminal : Δ₁.{v} ⥤ E where
  obj s := ∏ᶜ fun _ : (sᶜ : Set PUnit.{v + 1}) => x
  map {s t} f := Limits.Pi.lift fun p => Limits.Pi.π _ ⟨p.val, fun h => p.property (leOfHom f h)⟩
  map_id s := Limits.Pi.hom_ext _ _ fun p => by simp
  map_comp f g := Limits.Pi.hom_ext _ _ fun p => by simp

variable {x} (hx : IsSubterminalObj E x)

include hx

lemma ofSubterminal_ext {T : E} {s : Δ₁.{v}} (a b : T ⟶ (ofSubterminal x).obj s) : a = b :=
  Limits.Pi.hom_ext _ _ fun _ => hx _ _

lemma ofSubterminal_lex : PreservesFiniteLimits (ofSubterminal.{v} x) := by
  have h1 : PreservesLimit (Functor.empty.{0} Δ₁.{v}) (ofSubterminal x) := by
    refine preservesTerminal_of_iso _ ?_
    have ht : IsTerminal ((ofSubterminal.{v} x).obj (⊤_ Δ₁)) := by
      refine IsTerminal.ofUniqueHom (fun T => Limits.Pi.lift fun p => ?_)
        fun T m => ofSubterminal_ext hx _ _
      have h2 : (Set.univ : Δ₁.{v}) ≤ ⊤_ Δ₁ := leOfHom (terminal.from _)
      exact (p.property (h2 trivial)).elim
    exact ht.uniqueUpToIso terminalIsTerminal
  have h2 : PreservesLimitsOfShape WalkingCospan (ofSubterminal.{v} x) := by
    refine ⟨fun {K} => ?_⟩
    have h3 : PreservesLimit (cospan (K.map WalkingCospan.Hom.inl) (K.map WalkingCospan.Hom.inr))
        (ofSubterminal.{v} x) := by
      let f := K.map WalkingCospan.Hom.inl
      let g := K.map WalkingCospan.Hom.inr
      refine preservesLimit_of_preserves_limit_cone (pullbackIsPullback f g) ?_
      refine (isLimitMapConePullbackConeEquiv _ pullback.condition).symm ?_
      have key : ∀ {T : E} (_ : T ⟶ (ofSubterminal.{v} x).obj (K.obj .left))
          (_ : T ⟶ (ofSubterminal.{v} x).obj (K.obj .right)),
          Nonempty (T ⟶ (ofSubterminal.{v} x).obj (pullback f g)) := by
        intro T a b
        refine ⟨Limits.Pi.lift fun p => ?_⟩
        have h4 : (K.obj .left ∩ K.obj .right : Set PUnit) ≤ pullback f g :=
          leOfHom (pullback.lift (homOfLE Set.inter_subset_left) (homOfLE Set.inter_subset_right)
            (Subsingleton.elim _ _))
        have h5 : p.val ∉ (K.obj .left ∩ K.obj .right : Set PUnit) := fun h => p.property (h4 h)
        by_cases h6 : p.val ∈ (K.obj .left : Set PUnit)
        · exact b ≫ Limits.Pi.π _ ⟨p.val, fun h => h5 ⟨h6, h⟩⟩
        · exact a ≫ Limits.Pi.π _ ⟨p.val, h6⟩
      exact PullbackCone.IsLimit.mk _ (fun s => (key s.fst s.snd).some)
        (fun s => ofSubterminal_ext hx _ _) (fun s => ofSubterminal_ext hx _ _)
        fun s m _ _ => ofSubterminal_ext hx _ _
    exact preservesLimit_of_iso_diagram _ (diagramIsoCospan K).symm
  have h3 : PreservesLimitsOfShape (Discrete PEmpty.{1}) (ofSubterminal.{v} x) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

omit hx in
/-- The value on `0`. -/
noncomputable def ofSubterminalBot : (ofSubterminal.{v} x).obj ∅ ≅ x :=
  let p : ((∅ : Set PUnit.{v + 1})ᶜ : Set PUnit) := ⟨PUnit.unit, fun h => h⟩
  have : Unique ((∅ : Set PUnit.{v + 1})ᶜ : Set PUnit) :=
    ⟨⟨p⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  productUniqueIso _

end Extend

variable (E) in
/-- The value on `0` of the left exact functors out of `Δ₁`. -/
def evalBot : (ObjectProperty.FullSubcategory fun F : Δ₁.{v} ⥤ E => PreservesFiniteLimits F) ⥤
    (IsSubterminalObj E).FullSubcategory where
  obj F := ⟨F.obj.obj ∅, fun T a b => by
    have := F.property
    let i : (∅ : Δ₁.{v}) ⟶ Set.univ := homOfLE (Set.empty_subset _)
    have : Mono i := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
    have h1 : IsTerminal (Set.univ : Δ₁.{v}) :=
      IsTerminal.ofUniqueHom (fun s => homOfLE (Set.subset_univ s)) fun _ _ => Subsingleton.elim _ _
    exact (cancel_mono (F.obj.map i)).1 ((h1.isTerminalObj F.obj _).hom_ext _ _)⟩
  map α := ObjectProperty.homMk (α.hom.app ∅)

lemma Δ₁.cases (s : Δ₁.{v}) : s = ∅ ∨ s = Set.univ := by
  by_cases h : PUnit.unit ∈ s
  · exact .inr (Set.eq_univ_of_forall fun _ => h)
  · exact .inl (Set.eq_empty_of_forall_notMem fun _ => h)

lemma isTerminal_univ (F : Δ₁.{v} ⥤ E) [PreservesFiniteLimits F] :
    Nonempty (IsTerminal (F.obj Set.univ)) :=
  ⟨(IsTerminal.ofUniqueHom (fun s => homOfLE (Set.subset_univ s))
    fun _ _ => Subsingleton.elim _ _ : IsTerminal (Set.univ : Δ₁.{v})).isTerminalObj F _⟩

lemma lex_ext (F : Δ₁.{v} ⥤ E) (hF : PreservesFiniteLimits F) {T : E} {s : Δ₁.{v}}
    (a b : T ⟶ F.obj s) : a = b := by
  rcases Δ₁.cases s with rfl | rfl
  · exact ((evalBot E).obj ⟨F, hF⟩).property a b
  · exact (isTerminal_univ F).some.hom_ext a b

theorem evalBot_isEquivalence [HasFiniteProducts E] : (evalBot.{v} E).IsEquivalence where
  faithful := ⟨fun {F G} α β _ => by
    ext1
    exact NatTrans.ext (funext fun s => lex_ext G.obj G.property _ _)⟩
  full := ⟨fun {F G} β => by
    have := G.property
    have key : ∀ s : Δ₁.{v}, Nonempty (F.obj.obj s ⟶ G.obj.obj s) := fun s => by
      rcases Δ₁.cases s with rfl | rfl
      · exact ⟨β.hom⟩
      · exact ⟨(isTerminal_univ G.obj).some.from _⟩
    refine ⟨ObjectProperty.homMk
      { app := fun s => (key s).some, naturality := fun _ _ _ => lex_ext G.obj G.property _ _ }, ?_⟩
    ext1
    exact lex_ext G.obj G.property _ _⟩
  essSurj := ⟨fun x => ⟨⟨ofSubterminal x.obj, ofSubterminal_lex x.property⟩,
    ⟨ObjectProperty.isoMk _ ofSubterminalBot⟩⟩⟩

/-- ORG14LNb5gE-10537 (2:55:37) [ex] The morphisms from a topos `E` to the topos of presheaves on
`Δ₁` correspond to the monomorphisms `x → e`, by the value of the inverse image on the presheaf
represented by `0`. -/
@[buffalo "ORG14LNb5gE-10537"]
noncomputable def subterminalClassified (hE : IsGiraudTopos E) :
    InvIm (Δ₁.{v}ᵒᵖ ⥤ Type v) E ≌ (IsSubterminalObj E).FullSubcategory :=
  have := hE.finiteLimits
  have := evalBot_isEquivalence (E := E)
  (presheafClassifiesLex hE).trans (evalBot E).asEquivalence

end Classify

/-! ## Topoi classifying the same objects -/

/-- Let `R`, `R'` be topoi classifying the objects satisfying `P`, with universal objects `x`, `x'`,
and `G : R' ⥤ R` an inverse image with `G(x') ≅ x`. Then `G` is an equivalence. -/
theorem isEquivalence_of_classified {R R' : Type w} [Category.{v} R] [Category.{v} R']
    {G : R' ⥤ R} (hG : IsInverseImage R' R G) {x : R} {x' : R'} (i : G.obj x' ≅ x)
    (h : ∀ {E : Type w} [Category.{v} E], IsGiraudTopos E → ∃ (P : ObjectProperty E)
      (e : InvIm R E ≌ P.FullSubcategory) (e' : InvIm R' E ≌ P.FullSubcategory),
      Nonempty (e.functor ⋙ P.ι ≅ (IsInverseImage R E).ι ⋙ (evaluation _ _).obj x) ∧
      Nonempty (e'.functor ⋙ P.ι ≅ (IsInverseImage R' E).ι ⋙ (evaluation _ _).obj x'))
    (hR : IsGiraudTopos R) (hR' : IsGiraudTopos R') : G.IsEquivalence := by
  have key : ∀ {E : Type w} [Category.{v} E], IsGiraudTopos E →
      (InvIm.precomp (E := E) hG).IsEquivalence := by
    intro E _ hE
    obtain ⟨P, e, e', ⟨j⟩, ⟨j'⟩⟩ := h hE
    let m : (InvIm.precomp (E := E) hG ⋙ (IsInverseImage R' E).ι) ⋙ (evaluation R' E).obj x' ≅
        (IsInverseImage R E).ι ⋙ (evaluation R E).obj x :=
      NatIso.ofComponents (fun F => F.obj.mapIso i) (fun α => (α.hom.naturality i.hom).symm)
    let k : (InvIm.precomp (E := E) hG ⋙ e'.functor) ⋙ P.ι ≅ e.functor ⋙ P.ι :=
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (InvIm.precomp (E := E) hG) j' ≪≫
        (Functor.associator _ _ _).symm ≪≫ m ≪≫ j.symm
    let l : InvIm.precomp (E := E) hG ⋙ e'.functor ≅ e.functor :=
      Functor.fullyFaithfulCancelRight P.ι k
    have h1 : (InvIm.precomp (E := E) hG ⋙ e'.functor).IsEquivalence :=
      Functor.isEquivalence_of_iso l.symm
    exact Functor.isEquivalence_of_comp_right _ e'.functor
  exact isEquivalence_of_precomp hG (key hR) (key hR')

/-- ORG14LNb5gE-10537 (2:55:37) [ex], the equivalence: the subtopos `Φ₀₁` of the topos classifying
the objects is equivalent to the topos of presheaves on `Δ₁`. -/
@[buffalo "ORG14LNb5gE-10537"]
theorem phi₀₁Equiv : Nonempty (Sheaf Phi₀₁.{v} (Type v) ≌ (Δ₁.{v}ᵒᵖ ⥤ Type v)) := by
  have hR : IsGiraudTopos (Δ₁.{v}ᵒᵖ ⥤ Type v) :=
    isGiraudTopos_of_equivalence (sheafBotEquivalence (Type v)) (sheaf_isGiraudTopos _)
  have hR' : IsGiraudTopos (Sheaf Phi₀₁.{v} (Type v)) := sheaf_isGiraudTopos _
  let I : InvIm (Δ₁.{v}ᵒᵖ ⥤ Type v) (Δ₁.{v}ᵒᵖ ⥤ Type v) :=
    ⟨𝟭 _, inferInstance, inferInstance⟩
  let X := (subterminalClassified hR).functor.obj I
  let G := (mono_classified hR).inverse.obj X
  let i : G.obj.obj ((genObj Phi₀₁).obj genX) ≅ yoneda.obj (∅ : Δ₁.{v}) :=
    (ObjectProperty.ι _).mapIso ((mono_classified hR).counitIso.app X)
  have h1 : G.obj.IsEquivalence := isEquivalence_of_classified G.property i
    (fun {E} _ hE => ⟨IsSubterminalObj E, subterminalClassified hE, mono_classified hE,
      ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm⟩,
      ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩) hR hR'
  exact ⟨G.obj.asEquivalence⟩

/-! ## The Sierpiński space -/

open TopologicalSpace

/-- ORG14LNb5gE-10665 (2:57:45) [ex] The topos of presheaves on `Δ₁` is the topos of the Sierpiński
space, here the set `Δ₁` with the topology whose open subsets are the lower sets. (By
`subterminalClassified`, the morphisms from a topos `E` to it correspond to the subobjects of the
terminal object of `E`, that is the open subtopoi of `E`.) -/
@[buffalo "ORG14LNb5gE-10665"]
noncomputable def sierpinskiEquiv :
    Sheaf (Opens.grothendieckTopology (Topology.WithLowerSet Δ₁.{v})) (Type v) ≌
      (Δ₁.{v}ᵒᵖ ⥤ Type v) :=
  Part03.alexandrovSheafEquiv

/-- The set `Δ₁` with the lower sets is the Sierpiński space `Prop`. -/
noncomputable def sierpinskiHomeo : Topology.WithLowerSet Δ₁.{0} ≃ₜ Prop := by
  let e : Topology.WithLowerSet Δ₁.{0} ≃ Prop :=
    { toFun := fun s => PUnit.unit ∉ Topology.WithLowerSet.ofLowerSet s
      invFun := fun p => Topology.WithLowerSet.toLowerSet {_x | ¬ p}
      left_inv := fun s => by
        refine congrArg Topology.WithLowerSet.toLowerSet (Set.ext fun x => ?_)
        exact not_not
      right_inv := fun p => propext not_not }
  refine Homeomorph.mk e ?_ ?_
  · refine continuous_Prop.2 ?_
    change IsLowerSet {s : Δ₁.{0} | PUnit.unit ∉ s}
    exact fun s t hts hs h => hs (hts h)
  · refine continuous_def.2 fun U hU => ?_
    change IsOpen (e.symm ⁻¹' U)
    have hU' : IsLowerSet (Topology.WithLowerSet.toLowerSet ⁻¹' U : Set Δ₁.{0}) := hU
    by_cases h : e.symm False ∈ U
    · have h1 : e.symm ⁻¹' U = Set.univ := Set.eq_univ_of_forall fun p => by
        by_cases hp : p
        · exact hU' (show ({_x | ¬ p} : Set PUnit) ⊆ {_x | ¬ False} from fun _ _ h => h) h
        · rwa [Set.mem_preimage, eq_false hp]
      rw [h1]
      exact isOpen_univ
    · have h1 : e.symm ⁻¹' U = {p | p ∧ e.symm True ∈ U} := Set.ext fun p => by
        by_cases hp : p
        · simp [hp]
        · rw [Set.mem_preimage, eq_false hp]
          simp [h]
      rw [h1]
      by_cases h2 : e.symm True ∈ U
      · have h3 : IsOpen {p : Prop | p} := continuous_Prop.1 continuous_id
        simpa [h2] using h3
      · simp [h2]

open Classical in
/-- ORG14LNb5gE-10665 (2:57:45) [ex] The spectrum of a discrete valuation ring is the Sierpiński
space: the generic point is the open point. -/
@[buffalo "ORG14LNb5gE-10665"]
noncomputable def spectrumHomeo (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : PrimeSpectrum R ≃ₜ Prop := by
  have hne : IsLocalRing.maximalIdeal R ≠ ⊥ := IsDiscreteValuationRing.not_a_field R
  have hp : ∀ p : PrimeSpectrum R, p.asIdeal ≠ ⊥ → p = IsLocalRing.closedPoint R := fun p h =>
    PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (p.isPrime.isMaximal h))
  let e : PrimeSpectrum R ≃ Prop :=
    { toFun := fun p => p.asIdeal = ⊥
      invFun := fun q => if q then ⊥ else IsLocalRing.closedPoint R
      left_inv := fun p => by
        by_cases h : p.asIdeal = ⊥
        · simp only [h, ite_true]
          exact PrimeSpectrum.ext h.symm
        · simp only [h, ite_false]
          exact (hp p h).symm
      right_inv := fun q => by
        by_cases h : q
        · simp only [h, ite_true, eq_iff_iff, iff_true]
          rfl
        · simp only [h, ite_false, eq_iff_iff, iff_false]
          exact hne }
  refine Homeomorph.mk e ?_ ?_
  · refine continuous_Prop.2 ?_
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    convert (PrimeSpectrum.basicOpen x).isOpen using 1
    ext p
    refine ⟨fun h hxp => hx0 ?_, fun h => ?_⟩
    · have h1 : p.asIdeal = ⊥ := h
      rw [h1] at hxp
      exact hxp
    · by_contra h1
      refine h ?_
      rw [hp p h1]
      exact hx
  · refine continuous_def.2 fun U hU => ?_
    change IsOpen (e.symm ⁻¹' U)
    by_cases h : IsLocalRing.closedPoint R ∈ U
    · have h1 : U = Set.univ :=
        congrArg SetLike.coe ((IsLocalRing.closedPoint_mem_iff (U := ⟨U, hU⟩)).1 h)
      rw [h1, Set.preimage_univ]
      exact isOpen_univ
    · have h1 : e.symm ⁻¹' U = {p | p ∧ e.symm True ∈ U} := Set.ext fun q => by
        by_cases hq : q
        · simp [hq]
        · rw [Set.mem_preimage, eq_false hq]
          have h2 : e.symm False = IsLocalRing.closedPoint R := ite_eq_right not_false
          simp [h2, h]
      rw [h1]
      by_cases h2 : e.symm True ∈ U
      · have h3 : IsOpen {p : Prop | p} := continuous_Prop.1 continuous_id
        simpa [h2] using h3
      · simp [h2]

end Buffalo.Topos.Classify
