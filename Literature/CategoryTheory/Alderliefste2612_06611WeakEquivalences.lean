/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.CategoryTheory.Alderliefste2612_06611StrictTest
public import Literature.PursuingStacks.ExactBoundaries

/-!
# Alderliefste, hexagon:2612.06611: weak equivalences of ∞-groupoids, conjecture B

Maltsiniotis's conjecture B says that a map `f : X ⟶ Y` of models of a coherator `C` is a weak
equivalence if and only if `C/X ⥤ C/Y` is one. The paper (AI-produced research programme; not
checked by a human) announces it as Theorem 7.1. This file proves **one direction**, for
lean-pool's coherators (the paper's bounded ones, over the globular sums) and **every basic
localizer** `W`: if `f` is a weak equivalence, then `C/X ⥤ C/Y` is in `W`
(`presheafWeq_of_weakEquivalence`; `conjectureB_forward` for the smallest one).

The plan is that of the paper's Section 7. A trivial fibration induces a functor in `W`, by Theorem
A and the asphericity of `C/Z` for `Z` contractible (Lemma 7.2). A weak equivalence `f` is
compared, through a cofibrant replacement `q` of `X`, with `q ≫ f = j ≫ p`, where `j` is relative
`J`-cellular and `p` a fibration; `p` is then a trivial fibration (Lemma 7.3).

## The other direction

It is **not proved**. The paper's proof takes the homotopy fibres of `C/X ⥤ C/Y`, by Quillen's
Theorem B, which is about classifying spaces. For the smallest basic localizer one would need this
theorem and Cisinski's, that this localizer is the class of the functors which are weak equivalences
of classifying spaces; neither is available here. We only record:

* `componentsMap_bijective_of_presheafWeq`: for `W` contained in `W₀`, in particular for the
  smallest basic localizer, if `C/X ⥤ C/Y` is in `W` then `f` is bijective on components. The
  homotopy groups are not treated.
* `not_conjectureBFor_top`: the other direction is false for the class of all functors, which is a
  basic localizer in lean-pool's sense. So « for every basic localizer » is only possible in the
  direction proved here. This is a remark of ours, not a statement against conjecture B.

## Main results

* `presheafWeq_of_boundaryMaps`: Lemma 7.2.
* `exactBoundaryTest_of_sourceMaps`: Lemma 5.2 (a), from lean-pool's elementary expansions.
* `boundaryMaps_rlp_of_exactBoundaryTest`: Lemma 3.4, one direction.
* `presheafWeq_of_weakEquivalence`, `conjectureB_forward`: Lemma 7.3.

## References

* hexagon:2612.06611v1 (https://hexagonmath.org/2612.06611v1), Sections 3, 5 and 7
* D. Quillen, « Higher algebraic K-theory I », Lecture Notes in Math. 341 (1973), § 1
* D.-C. Cisinski, « Le localisateur fondamental minimal », Cahiers Top. Géom. Diff. Catég. 45 (2004)
-/

@[expose] public section

namespace Literature.Alderliefste2612_06611

open CategoryTheory CategoryTheory.Limits Opposite LeanPool.HomotopyTheoryOfCategories
open OAI.Grothendieck OAI.Grothendieck.GlobularTheory.Model
open Literature.PursuingStacks Literature.PursuingStacks.Coherators

variable {W : MorphismProperty Cat.{0, 0}} {C : GlobularTheory.{0}}

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-! ## Trivial fibrations -/

section Slices

variable {X Y : C.Model} (p : X ⟶ Y) (t : CostructuredArrow yoneda Y.presheaf)

/-- The cell diagram of `Y` given by an object of `C/Y`, as a map of models. -/
def diagramMap : freeShape C t.left.shape ⟶ Y := t.hom

/-- The fibre of `p` over a cell diagram of `Y`. -/
noncomputable abbrev fibre : C.Model := pullback p (diagramMap t)

/-- The map of free models given by an arrow of the theory. -/
def freeHom {S T : C.Obj} (g : S ⟶ T) : freeShape C S.shape ⟶ freeShape C T.shape := yoneda.map g

variable {p t}

theorem over_condition (u : CostructuredArrow (CostructuredArrow.map (S := yoneda)
    (show X.presheaf ⟶ Y.presheaf from p)) t) :
    diagramMap u.left ≫ p = freeHom u.hom.left ≫ diagramMap t :=
  (CostructuredArrow.w u.hom).symm

/-- The cell diagram of the fibre given by an object over `(S, y)`. -/
noncomputable def fibreDiagram (u : CostructuredArrow (CostructuredArrow.map (S := yoneda)
    (show X.presheaf ⟶ Y.presheaf from p)) t) : freeShape C u.left.left.shape ⟶ fibre p t :=
  pullback.lift (diagramMap u.left) (freeHom u.hom.left) (over_condition u)

theorem fibreDiagram_fst (u : CostructuredArrow (CostructuredArrow.map (S := yoneda)
    (show X.presheaf ⟶ Y.presheaf from p)) t) :
    fibreDiagram u ≫ pullback.fst p (diagramMap t) = diagramMap u.left := pullback.lift_fst _ _ _

theorem fibreDiagram_snd (u : CostructuredArrow (CostructuredArrow.map (S := yoneda)
    (show X.presheaf ⟶ Y.presheaf from p)) t) :
    fibreDiagram u ≫ pullback.snd p (diagramMap t) = freeHom u.hom.left := pullback.lift_snd _ _ _

theorem freeHom_comp_fibreDiagram (u v : CostructuredArrow (CostructuredArrow.map (S := yoneda)
    (show X.presheaf ⟶ Y.presheaf from p)) t) (g : u.left.left ⟶ v.left.left) :
    freeHom g ≫ fibreDiagram v = fibreDiagram u ↔
      freeHom g ≫ diagramMap v.left = diagramMap u.left ∧ g ≫ v.hom.left = u.hom.left := by
  have h : freeHom g ≫ freeHom v.hom.left = freeHom u.hom.left ↔ g ≫ v.hom.left = u.hom.left :=
    ⟨fun h ↦ yoneda.map_injective ((yoneda.map_comp _ _).trans h),
      fun h ↦ (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map h)⟩
  rw [← h, ← fibreDiagram_fst u, ← fibreDiagram_fst v, ← fibreDiagram_snd u, ← fibreDiagram_snd v,
    ← Category.assoc, ← Category.assoc]
  exact ⟨fun h ↦ by rw [h]; exact ⟨rfl, rfl⟩, fun h ↦ pullback.hom_ext h.1 h.2⟩

variable (p t)

/-- The fibre of `C/X ⥤ C/Y` over an object `(S, y)` is the category of elements of the model
`X ×_Y F(S)`. -/
noncomputable def sliceToFibre :
    CostructuredArrow (CostructuredArrow.map (S := yoneda)
      (show X.presheaf ⟶ Y.presheaf from p)) t ⥤ CostructuredArrow yoneda (fibre p t).presheaf where
  obj u := CostructuredArrow.mk (Y := u.left.left)
    (show yoneda.obj u.left.left ⟶ (fibre p t).presheaf from fibreDiagram u)
  map {u v} f := CostructuredArrow.homMk f.left.left ((freeHom_comp_fibreDiagram u v _).2
    ⟨CostructuredArrow.w f.left,
      congrArg (fun k ↦ CostructuredArrow.Hom.left k) (CostructuredArrow.w f)⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem sliceToFibre_isEquivalence : (sliceToFibre p t).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h ↦ by
    refine CostructuredArrow.hom_ext _ _ (CostructuredArrow.hom_ext _ _ ?_)
    exact congrArg (fun k ↦ k.left) h⟩
  full := ⟨fun {u v} f ↦ by
    have h := (freeHom_comp_fibreDiagram u v f.left).1 (CostructuredArrow.w f)
    exact ⟨CostructuredArrow.homMk (CostructuredArrow.homMk f.left h.1)
      (CostructuredArrow.hom_ext _ _ h.2), rfl⟩⟩
  essSurj := ⟨fun s ↦ by
    let x : freeShape C s.left.shape ⟶ fibre p t := s.hom
    let y : freeShape C s.left.shape ⟶ freeShape C t.left.shape := x ≫ pullback.snd p (diagramMap t)
    let z : freeShape C s.left.shape ⟶ X := x ≫ pullback.fst p (diagramMap t)
    let g : s.left ⟶ t.left := yoneda.preimage (show yoneda.obj s.left ⟶ yoneda.obj t.left from y)
    have hg : freeHom g = y := yoneda.map_preimage _
    have hz : freeHom g ≫ diagramMap t = z ≫ p := by
      rw [hg, Category.assoc, Category.assoc, pullback.condition]
    let u : CostructuredArrow (CostructuredArrow.map (S := yoneda)
        (show X.presheaf ⟶ Y.presheaf from p)) t :=
      CostructuredArrow.mk (Y := CostructuredArrow.mk (Y := s.left)
        (show yoneda.obj s.left ⟶ X.presheaf from z)) (CostructuredArrow.homMk g hz)
    have hu : fibreDiagram u = x :=
      pullback.hom_ext (fibreDiagram_fst u) ((fibreDiagram_snd u).trans hg)
    refine ⟨u, ⟨CostructuredArrow.isoMk (Iso.refl _) ?_⟩⟩
    exact (congrArg (· ≫ _) (yoneda.map_id _)).trans ((Category.id_comp _).trans hu.symm)⟩

end Slices

/-- **Lemma 7.2 of the paper**: a trivial fibration of models is a weak equivalence of presheaves,
for every basic localizer. -/
theorem presheafWeq_of_boundaryMaps (hW : IsBasicLocalizer W) (hC : C.IsCoherator) {X Y : C.Model}
    (p : X ⟶ Y) (hp : (boundaryMaps C).rlp p) :
    presheafWeq C.Obj W (show X.presheaf ⟶ Y.presheaf from p) := by
  refine mem_of_isAsphericalFunctor hW _ fun t ↦ ?_
  have := sliceToFibre_isEquivalence p t
  refine (isAspherical_iff_of_isEquivalence hW (sliceToFibre p t)).2
    (isAsphericalPresheaf_of_hasFillers hW hC _ ?_)
  exact hasFillers_of_rlp (pullback.snd p (diagramMap t))
    ((boundaryMaps C).rlp.pullback_snd _ _ hp) (freeShape_hasFillers C hC _)

/-! ## Relative cellular maps -/

/-- Every model is fibrant. -/
theorem sourceMaps_rlp_toPoint (hC : C.IsCoherator) (X : C.Model) :
    (sourceMaps C).rlp (toPoint X) := by
  refine (sourceMaps_rlp_iff _).2 fun n ↦ (hasLiftingProperty_J_iff n _).2 fun x y _ ↦ ?_
  exact ⟨X.unitCell hC n x, X.unitCell_source hC n x, Subsingleton.elim (α := PUnit) _ _⟩

/-- **Lemma 5.2 (a) of the paper**: a relative `J`-cellular map with a cofibrant source passes the
exact boundary test, hence is a weak equivalence. -/
theorem exactBoundaryTest_of_sourceMaps (hC : C.IsCoherator) {X Y : C.Model} (i : X ⟶ Y)
    (hi : (sourceMaps C).rlp.llp i) (hX : IsCofibrant X) :
    GlobularSet.ExactBoundaryTest (underlyingMap i) := by
  have := hi _ (sourceMaps_rlp_toPoint hC X)
  have sq : CommSq (𝟙 X) i (toPoint X) (toPoint Y) := ⟨rfl⟩
  intro d bd y hy
  let q := d + 1
  let := cutoff_hasColimits hC q
  let := cutoff_hasLimits hC q
  let F := cutoffFunctor hC q
  have hF : GlobularSet.ExactBoundaryTest (underlyingMap (F.map i).hom) := by
    refine exactBoundaryTest_of_cutoff_path hC q 0 (F.map i) ?_ ?_ (F.map sq.lift) ?_
      (cylinderPathData hC q 0 q.zero_le (expansionContraction_all hC q 1) (F.obj Y))
    · intro P Q p hp
      refine ((cutoffAdjunction hC q).hasLiftingProperty_iff _ _).2 (hi _ ?_)
      exact (sourceMaps_rlp_iff _).2 fun n ↦ (sourceClass_rlp_iff hC q 0 p).1 hp n n.zero_le
    · intro P Q p hp f
      obtain ⟨g, hg⟩ := hX p.hom ((boundaryMaps_rlp_iff _).2 fun n ↦
        (boundaryClass_rlp_iff hC q 0 p).1 hp n n.zero_le)
        ((cutoffAdjunction hC q).homEquiv X Q f)
      refine ⟨((cutoffAdjunction hC q).homEquiv X P).symm g,
        ((cutoffAdjunction hC q).homEquiv X Q).injective ?_⟩
      rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
      exact hg
    · rw [← F.map_comp, sq.fac_left, F.map_id]
  exact GlobularSet.exactBoundaryTest_at_of_low_square (underlyingMap i)
    (underlyingMap (F.map i).hom) (underlyingMap (cutoffUnit hC q X))
    (underlyingMap (cutoffUnit hC q Y))
    (congrArg underlyingMap ((cutoffAdjunction hC q).unit.naturality i)) hF d
    (fun k hk ↦ cutoffUnit_low_bijective hC q X k (hk.trans d.le_succ))
    (cutoffUnit_low_bijective hC q Y d d.le_succ).1
    (cutoffUnit_low_bijective hC q Y (d + 1) le_rfl).2 bd y hy

/-- **Lemma 3.4 of the paper**, one direction: a fibration that passes the exact boundary test is a
trivial fibration. -/
theorem boundaryMaps_rlp_of_exactBoundaryTest {X Y : C.Model} (p : X ⟶ Y)
    (hp : (sourceMaps C).rlp p) (h : GlobularSet.ExactBoundaryTest (underlyingMap p)) :
    (boundaryMaps C).rlp p := by
  refine (boundaryMaps_rlp_iff p).2 fun n ↦ (hasLiftingProperty_I_iff n p).2 fun b y hy ↦ ?_
  obtain ⟨x, hx, c, cs, ct⟩ := h n b y hy
  obtain ⟨z, zs, hz⟩ := (hasLiftingProperty_J_iff n p).1 ((sourceMaps_rlp_iff p).1 hp n) x c cs
  refine ⟨X.underlying.target n z, ?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg _ zs).trans hx)
    exact ((X.underlying.parallel_iff_boundary_eq n _ _).1
      (GlobularSet.Joined.parallel ⟨z, rfl, rfl⟩)).symm
  · rw [GlobularSet.Hom.target_app, hz, ct]

/-! ## Weak equivalences -/

theorem isCofibrant_initial : IsCofibrant (⊥_ C.Model) := fun P _ _ _ _ ↦
  ⟨initial.to P, initial.hom_ext _ _⟩

/-- **Lemma 7.3 of the paper: one direction of conjecture B**, for a coherator of lean-pool's
convention and every basic localizer `W`: if `f : X ⟶ Y` is a weak equivalence of models, then
`C/X ⥤ C/Y` is in `W`. -/
theorem presheafWeq_of_weakEquivalence (hW : IsBasicLocalizer W) (hC : C.IsCoherator)
    {X Y : C.Model} (f : X ⟶ Y) (hf : WeakEquivalence hC f) :
    presheafWeq C.Obj W (show X.presheaf ⟶ Y.presheaf from f) := by
  obtain ⟨P⟩ := hC.1
  let a : Arrow C.Model := Arrow.mk (initial.to X)
  let q : (cofibFactorization C).Z.obj a ⟶ X := (cofibFactorization C).p.app a
  have hq : (boundaryMaps C).rlp q := (cofibFactorization C).hp a
  have hc : IsCofibrant ((cofibFactorization C).Z.obj a) :=
    isCofibrant_initial.of_llp ((cofibFactorization C).i.app a) ((cofibFactorization C).hi a)
  obtain ⟨V, j, p, hjp, hj, hj', hp⟩ := exists_sourceFactorization (q ≫ f)
  have hq' : GlobularSet.ExactBoundaryTest (underlyingMap q) := fun n b y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := liftsBoundaries_of_rlp hq n b y hy
    exact ⟨x, hx, X.joined_refl hC n _⟩
  have hqf := ExactBoundaryTest.comp hC hq' ((weakEquivalence_iff_exactBoundaryTest hC f).1 hf)
  have hpe : GlobularSet.ExactBoundaryTest (underlyingMap p) :=
    ExactBoundaryTest.of_comp_right hC (exactBoundaryTest_of_sourceMaps hC j hj' hc)
      (by rw [hjp]; exact hqf)
  have h₁ := presheafWeq_of_boundaryMaps hW hC q hq
  have h₂ := presheafWeq_of_sourceMaps hW P j hj
  have h₃ := presheafWeq_of_boundaryMaps hW hC p (boundaryMaps_rlp_of_exactBoundaryTest p hp hpe)
  let G := presheafFunctor C ⋙ iAFunctor C.Obj
  have h₄ : W (G.map (q ≫ f)) := by
    rw [← hjp, G.map_comp]
    exact hW.comp_mem _ _ h₂ h₃
  rw [G.map_comp] at h₄
  exact hW.of_precomp _ _ h₁ h₄

/-! ## The other direction -/

/-- The class of all functors is a basic localizer. -/
theorem isBasicLocalizer_top : IsBasicLocalizer (⊤ : MorphismProperty Cat.{0, 0}) where
  containsIdentities := inferInstance
  twoOutOfThree :=
    { comp_mem := fun _ _ _ _ ↦ trivial
      of_postcomp := fun _ _ _ _ ↦ trivial
      of_precomp := fun _ _ _ _ ↦ trivial }
  retract _ _ _ _ := trivial
  aspherical_of_hasTerminal _ _ _ := trivial
  of_slices _ _ _ := trivial

/-- The other direction of conjecture B **fails for some basic localizers**: for the class of all
functors, the map from the empty model to the final one is a counterexample. This says nothing
against conjecture B, whose class is that of the weak equivalences of classifying spaces. -/
theorem not_conjectureBFor_top (hC : C.IsCoherator) : ¬ ConjectureBFor ⊤ C hC := by
  intro h
  have hf := ((h _ _ (toPoint (emptyModel (C := C)))).2 trivial).1.2 (Quot.mk _ PUnit.unit)
  obtain ⟨x, -⟩ := hf
  induction x using Quot.inductionOn with
  | h x => exact x.elim

/-- The object `(D₀, x)` of `C/X` given by a vertex. -/
noncomputable def vertexObj {X : C.Model} (x : X.underlying.Cell 0) :
    CostructuredArrow yoneda X.presheaf :=
  CostructuredArrow.mk (Y := C.globes.obj (Globe.mk 0)) (yonedaEquiv.symm x)

theorem zigzag_vertexObj {X : C.Model} (s : CostructuredArrow yoneda X.presheaf)
    (v : (freeShape C s.left.shape).underlying.Cell 0) :
    Zigzag (vertexObj ((underlyingMap (diagramMap s)).app 0 v)) s :=
  Zigzag.of_hom (CostructuredArrow.homMk (show C.globes.obj (Globe.mk 0) ⟶ s.left from v)
    (yonedaEquiv.injective (Eq.trans (congrArg (fun k ↦ s.hom.app _ k)
      (Category.id_comp (show C.globes.obj (Globe.mk 0) ⟶ s.left from v)))
        (yonedaEquiv.apply_symm_apply _).symm)))

theorem zigzag_of_joined {X : C.Model} {x y : X.underlying.Cell 0}
    (h : X.underlying.Joined 0 x y) : Zigzag (vertexObj x) (vertexObj y) := by
  obtain ⟨e, rfl, rfl⟩ := h
  let s : CostructuredArrow yoneda X.presheaf :=
    CostructuredArrow.mk (Y := C.globes.obj (Globe.mk 1)) (yonedaEquiv.symm e)
  have key : ∀ k : Globe.mk 0 ⟶ Globe.mk 1,
      Zigzag (vertexObj (X := X) (X.presheaf.map (C.globes.map k).op e)) s := fun k ↦
    Zigzag.of_hom (CostructuredArrow.homMk (C.globes.map k)
      (yonedaEquiv_symm_map (C.globes.map k).op e).symm)
  exact (key (Globe.source 0)).trans (key (Globe.target 0)).symm

/-- The component of a vertex of the cell diagram. -/
noncomputable def diagramComponent (hC : C.IsCoherator) {X : C.Model}
    (s : CostructuredArrow yoneda X.presheaf) : X.Components :=
  Quot.mk _ ((underlyingMap (diagramMap s)).app 0
    (freeShape_hasFillers C hC s.left.shape 0 PUnit.unit).choose)

theorem diagramComponent_eq (hC : C.IsCoherator) {X : C.Model}
    (s : CostructuredArrow yoneda X.presheaf)
    (v : (freeShape C s.left.shape).underlying.Cell 0) :
    diagramComponent hC s = Quot.mk _ ((underlyingMap (diagramMap s)).app 0 v) :=
  Quot.sound ((underlyingMap (diagramMap s)).map_joined
    ((freeShape_hasFillers C hC s.left.shape).joined trivial))

theorem diagramComponent_eq_of_hom (hC : C.IsCoherator) {X : C.Model}
    {s t : CostructuredArrow yoneda X.presheaf} (f : s ⟶ t) :
    diagramComponent hC s = diagramComponent hC t := by
  let v := (freeShape_hasFillers C hC s.left.shape 0 PUnit.unit).choose
  have hf : freeHom f.left ≫ diagramMap t = diagramMap s := CostructuredArrow.w f
  refine Eq.trans ?_ (diagramComponent_eq hC t ((underlyingMap (freeHom f.left)).app 0 v)).symm
  exact congrArg (fun k ↦ Quot.mk _ ((underlyingMap k).app 0 v)) hf.symm

theorem diagramComponent_eq_iff (hC : C.IsCoherator) {X : C.Model}
    (s t : CostructuredArrow yoneda X.presheaf) :
    diagramComponent hC s = diagramComponent hC t ↔ Zigzag s t := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (zigzag_vertexObj s _).symm.trans
      ((zigzag_of_joined ((X.components_eq_iff hC _ _).1 h)).trans (zigzag_vertexObj t _))
  · induction h with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := h
      · exact ih.trans (diagramComponent_eq_of_hom hC f)
      · exact ih.trans (diagramComponent_eq_of_hom hC f).symm

theorem diagramComponent_vertexObj (hC : C.IsCoherator) {X : C.Model} (x : X.underlying.Cell 0) :
    diagramComponent hC (vertexObj x) = Quot.mk _ x :=
  (diagramComponent_eq hC (vertexObj x) (𝟙 (C.globes.obj (Globe.mk 0)))).trans
    (congrArg (Quot.mk _) (yonedaEquiv.apply_symm_apply x))

/-- **The other direction of conjecture B on components**: for a basic localizer contained in `W₀`,
in particular for the smallest one, if `C/X ⥤ C/Y` is in `W` then `f` is bijective on
components. The paper's proof for the homotopy groups uses Quillen's Theorem B. -/
theorem componentsMap_bijective_of_presheafWeq (hC : C.IsCoherator) (hW : W ≤ W₀) {X Y : C.Model}
    (f : X ⟶ Y) (hf : presheafWeq C.Obj W (show X.presheaf ⟶ Y.presheaf from f)) :
    Function.Bijective (componentsMap f) := by
  have h : Function.Bijective (CostructuredArrow.map (S := yoneda)
    (show X.presheaf ⟶ Y.presheaf from f)).mapConnectedComponents := hW _ hf
  have key : ∀ x : X.underlying.Cell 0, Zigzag (vertexObj ((underlyingMap f).app 0 x))
      ((CostructuredArrow.map (S := yoneda) (show X.presheaf ⟶ Y.presheaf from f)).obj
        (vertexObj x)) := fun x ↦ by
    refine (diagramComponent_eq_iff hC _ _).1 ((diagramComponent_vertexObj hC _).trans ?_)
    refine Eq.trans ?_ (diagramComponent_eq hC
      ((CostructuredArrow.map (S := yoneda) (show X.presheaf ⟶ Y.presheaf from f)).obj
        (vertexObj x)) (𝟙 (C.globes.obj (Globe.mk 0)))).symm
    exact congrArg (fun k ↦ Quot.mk _ ((underlyingMap f).app 0 k))
      (yonedaEquiv.apply_symm_apply x).symm
  refine ⟨fun x x' hx ↦ ?_, fun y ↦ ?_⟩
  · induction x using Quot.inductionOn with
    | h x =>
      induction x' using Quot.inductionOn with
      | h x' =>
        have h₁ := (key x).symm.trans
          ((zigzag_of_joined ((Y.components_eq_iff hC _ _).1 hx)).trans (key x'))
        have h₂ : Zigzag (vertexObj x) (vertexObj x') := Quotient.exact (h.1 (Quotient.sound h₁))
        exact (diagramComponent_vertexObj hC x).symm.trans
          (((diagramComponent_eq_iff hC _ _).2 h₂).trans (diagramComponent_vertexObj hC x'))
  · induction y using Quot.inductionOn with
    | h y =>
      obtain ⟨s, hs⟩ := h.2 (Quotient.mk'' (vertexObj y))
      induction s using Quotient.inductionOn with
      | h s =>
        obtain ⟨v, -⟩ := freeShape_hasFillers C hC s.left.shape 0 PUnit.unit
        refine ⟨Quot.mk _ ((underlyingMap (diagramMap s)).app 0 v), ?_⟩
        have hs : Zigzag _ (vertexObj y) := Quotient.exact hs
        exact (diagramComponent_eq hC
          ((CostructuredArrow.map (S := yoneda) (show X.presheaf ⟶ Y.presheaf from f)).obj s)
            v).symm.trans
          (((diagramComponent_eq_iff hC _ _).2 hs).trans (diagramComponent_vertexObj hC y))

/-- **One direction of conjecture B** for lean-pool's coherators and the smallest basic
localizer. -/
theorem conjectureB_forward (C : GlobularTheory.{0}) (hC : C.IsCoherator) {X Y : C.Model}
    (f : X ⟶ Y) (hf : WeakEquivalence hC f) :
    presheafWeq C.Obj Winfty (show X.presheaf ⟶ Y.presheaf from f) :=
  presheafWeq_of_weakEquivalence isBasicLocalizer_Winfty hC f hf

end Literature.Alderliefste2612_06611
