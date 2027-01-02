/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart04e
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, parts 04 and 05: epimorphisms and sums of Zariski sheaves

Let `S` be a scheme. A sheaf `F` for the Zariski topology on schemes over `S` restricts, for every
`X` over `S`, to a sheaf on the topological space of `X`. The inclusion of the opens of `X` in the
schemes over `S` is continuous and cocontinuous, and the opens of `X` form a small category, so
restriction has a right adjoint: it preserves epimorphisms and colimits. Since sheaves on a space
can be sheafified, this proves that epimorphisms of Zariski sheaves are locally surjective,
although sheafification is not available on the large site. The consequences on families of
subsheaves, gluings and sums of Zariski sheaves follow.

## References

* the Buffalo lectures on algebraic geometry (1973), 13 June 1973, video `thSz9ZHDK9o`,
  4:46:32–7:29:41 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

universe w u

namespace Buffalo.AG.Part04

noncomputable section

variable {S : Scheme.{u}}

/-! ### Open subschemes as schemes over `S` -/

/-- An open subscheme `U` of `X`, as a scheme over `S`. -/
@[implicit_reducible]
def openObj (X : Over S) (U : X.left.Opens) : Over S := Over.mk (U.ι ≫ X.hom)

/-- The inclusion `U ⟶ X` over `S`. -/
def openIncl (X : Over S) (U : X.left.Opens) : openObj X U ⟶ X := Over.homMk U.ι

instance (X : Over S) (U : X.left.Opens) : IsOpenImmersion (openIncl X U).left :=
  inferInstanceAs (IsOpenImmersion U.ι)

instance (X : Over S) (U : X.left.Opens) : Mono (openIncl X U) := by
  have : Mono (openIncl X U).left := inferInstance
  exact Over.mono_of_mono_left _

theorem range_openIncl (X : Over S) (U : X.left.Opens) :
    Set.range (openIncl X U).left = (U : Set X.left) :=
  Scheme.Opens.range_ι U

/-- Factorization through an open immersion over `S`. -/
theorem exists_fac_over {X Z W : Over S} (j : W ⟶ X) [IsOpenImmersion j.left] (p : Z ⟶ X)
    (h : Set.range p.left ⊆ Set.range j.left) : ∃ l : Z ⟶ W, l ≫ j = p := by
  have e : IsOpenImmersion.lift j.left p.left h ≫ j.left = p.left :=
    IsOpenImmersion.lift_fac _ _ h
  refine ⟨Over.homMk (IsOpenImmersion.lift j.left p.left h) ?_, ?_⟩
  · rw [← Over.w j, ← Category.assoc, e, Over.w]
  · apply Over.OverMorphism.ext
    exact e

/-- Factorization through an open subscheme. -/
theorem exists_fac_open {X Z : Over S} (U : X.left.Opens) (p : Z ⟶ X)
    (h : ∀ z, p.left z ∈ U) : ∃ l : Z ⟶ openObj X U, l ≫ openIncl X U = p := by
  refine exists_fac_over _ p ?_
  rw [range_openIncl]
  rintro _ ⟨z, rfl⟩
  exact h z

/-- A sieve of `X` is a Zariski covering iff every point of `X` has an open neighbourhood whose
inclusion is in the sieve. -/
theorem mem_zariskiOver_iff {X : Over S} {T : Sieve X} :
    T ∈ zariskiOver S X ↔ ∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧ T (openIncl X U) := by
  constructor
  · intro hT x
    obtain ⟨𝒰, h𝒰⟩ := exists_cover_of_mem_zariskiOver hT
    obtain ⟨y, hy⟩ := 𝒰.covers x
    refine ⟨(𝒰.f (𝒰.idx x)).opensRange, ⟨y, hy⟩, ?_⟩
    have : IsOpenImmersion (coverMap X 𝒰 (𝒰.idx x)).left :=
      inferInstanceAs (IsOpenImmersion (𝒰.f (𝒰.idx x)))
    obtain ⟨l, hl⟩ := exists_fac_over (coverMap X 𝒰 (𝒰.idx x)) (openIncl X _)
      (range_openIncl X (𝒰.f (𝒰.idx x)).opensRange).subset
    rw [← hl]
    exact T.downward_closed (h𝒰 _) _
  · intro h
    choose U hxU hU using h
    let 𝒰 : X.left.OpenCover := Scheme.Cover.mkOfCovers X.left (fun x => (U x).toScheme)
      (fun x => (U x).ι) (fun x => ⟨x, ⟨x, hxU x⟩, rfl⟩) (fun _ => inferInstance)
    refine GrothendieckTopology.superset_covering _ ?_ (coverMap_mem X 𝒰)
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨x⟩
    exact hU x

/-- The inclusion of the opens of `X` in the schemes over `S`. -/
@[implicit_reducible]
def opensToOver (X : Over S) : X.left.Opens ⥤ Over S where
  obj U := openObj X U
  map {U V} i := Over.homMk (X.left.homOfLE i.le) (by simp [openObj])
  map_id U := by
    apply Over.OverMorphism.ext
    exact Scheme.homOfLE_rfl _ _
  map_comp i j := by
    apply Over.OverMorphism.ext
    exact (X.left.homOfLE_homOfLE i.le j.le).symm

theorem opensToOver_map_incl (X : Over S) {U V : X.left.Opens} (i : U ⟶ V) :
    (opensToOver X).map i ≫ openIncl X V = openIncl X U := by
  apply Over.OverMorphism.ext
  exact X.left.homOfLE_ι i.le

instance (X : Over S) {U V : X.left.Opens} (i : U ⟶ V) :
    IsOpenImmersion ((opensToOver X).map i).left :=
  inferInstanceAs (IsOpenImmersion (X.left.homOfLE i.le))

/-- The Zariski site of the opens of `X`. -/
abbrev opensTop (X : Over S) : GrothendieckTopology X.left.Opens :=
  Opens.grothendieckTopology X.left

instance opensToOver_isCocontinuous (X : Over S) :
    (opensToOver X).IsCocontinuous (opensTop X) (zariskiOver S) where
  cover_lift {U R} hR := by
    intro x hx
    obtain ⟨W, hxW, hW⟩ := mem_zariskiOver_iff.1 hR (⟨x, hx⟩ : U)
    let W' : U.toScheme.Opens := W
    have hVU : U.ι ''ᵁ W' ≤ U := by
      rintro _ ⟨y, -, rfl⟩
      exact y.property
    refine ⟨U.ι ''ᵁ W', homOfLE hVU, ?_, ⟨⟨x, hx⟩, hxW, rfl⟩⟩
    obtain ⟨l, hl⟩ := exists_fac_open (X := openObj X U) W
      ((opensToOver X).map (homOfLE hVU)) (by
        intro z
        obtain ⟨y, hy, hyz⟩ := z.property
        have h1 : (openIncl X U).left (((opensToOver X).map (homOfLE hVU)).left z) =
            (openIncl X (U.ι ''ᵁ W')).left z := by
          rw [← opensToOver_map_incl X (homOfLE hVU)]
          rfl
        have h2 : ((opensToOver X).map (homOfLE hVU)).left z = y :=
          Subtype.ext (h1.trans hyz.symm)
        rw [h2]
        exact hy)
    change R ((opensToOver X).map (homOfLE hVU))
    rw [← hl]
    exact R.downward_closed hW l

theorem opensToOver_compatiblePreserving (X : Over S) :
    CompatiblePreserving.{w} (zariskiOver S) (opensToOver X) where
  compatible F U T x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h := by
    have h12 : f₁ ≫ openIncl X Y₁ = f₂ ≫ openIncl X Y₂ := by
      rw [← opensToOver_map_incl X g₁, ← opensToOver_map_incl X g₂, ← Category.assoc, h,
        Category.assoc]
    obtain ⟨l, hl⟩ := exists_fac_open (Y₁ ⊓ Y₂) (f₁ ≫ openIncl X Y₁) (by
      intro z
      refine ⟨(f₁.left z).property, ?_⟩
      rw [h12]
      exact (f₂.left z).property)
    let i₁ : Y₁ ⊓ Y₂ ⟶ Y₁ := homOfLE inf_le_left
    let i₂ : Y₁ ⊓ Y₂ ⟶ Y₂ := homOfLE inf_le_right
    have e₁ : f₁ = l ≫ (opensToOver X).map i₁ := by
      rw [← cancel_mono (openIncl X Y₁), Category.assoc, opensToOver_map_incl, hl]
    have e₂ : f₂ = l ≫ (opensToOver X).map i₂ := by
      rw [← cancel_mono (openIncl X Y₂), Category.assoc, opensToOver_map_incl, hl, h12]
    have hc : F.obj.map ((opensToOver X).map i₁).op (x g₁ hg₁) =
        F.obj.map ((opensToOver X).map i₂).op (x g₂ hg₂) :=
      hx i₁ i₂ hg₁ hg₂ (Subsingleton.elim _ _)
    rw [e₁, e₂, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp, types_comp_apply,
      types_comp_apply, hc]

theorem opensToOver_coverPreserving (X : Over S) :
    CoverPreserving (opensTop X) (zariskiOver S) (opensToOver X) where
  cover_preserve {U R} hR := by
    rw [mem_zariskiOver_iff]
    intro x
    let x' : U := x
    obtain ⟨V, i, hi, hxV⟩ := hR x'.val x'.property
    refine ⟨((opensToOver X).map i).left.opensRange, ?_, ?_⟩
    · refine ⟨(⟨x'.val, hxV⟩ : V), ?_⟩
      apply Subtype.ext
      have := opensToOver_map_incl X i
      exact congrArg (fun k => k.left (⟨x'.val, hxV⟩ : V)) this
    · obtain ⟨l, hl⟩ := exists_fac_over ((opensToOver X).map i) (openIncl (openObj X U)
        ((opensToOver X).map i).left.opensRange) (range_openIncl _ _).subset
      have h1 : (Sieve.functorPushforward (opensToOver X) R).arrows (l ≫ (opensToOver X).map i) :=
        Sieve.downward_closed _ (R.image_mem_functorPushforward _ hi) l
      rw [hl] at h1
      exact h1

instance opensToOver_isContinuous (X : Over S) :
    (opensToOver X).IsContinuous (opensTop X) (zariskiOver S) :=
  Functor.isContinuous_of_coverPreserving (opensToOver_compatiblePreserving X)
    (opensToOver_coverPreserving X)

/-- The restriction `F_X` of a Zariski sheaf `F` to the topological space of `X`. -/
abbrev resOpens (X : Over S) : Sheaf (zariskiOver S) (Type u) ⥤ Sheaf (opensTop X) (Type u) :=
  (opensToOver X).sheafPushforwardContinuous (Type u) (opensTop X) (zariskiOver S)

instance (X : Over S) : (resOpens X).IsLeftAdjoint :=
  ((opensToOver X).sheafAdjunctionCocontinuous (Type u) (opensTop X)
    (zariskiOver S)).isLeftAdjoint

/-! ### Epimorphisms of Zariski sheaves -/

/-- The restriction of `F` along `U ⟶ X`. -/
abbrev resOpen (F : (Over S)ᵒᵖ ⥤ Type w) {X : Over S} (U : X.left.Opens) (s : F.obj (op X)) :
    F.obj (op (openObj X U)) :=
  F.map (openIncl X U).op s

theorem lifts_of_epi_resOpens {F G : Sheaf (zariskiOver S) (Type u)} (φ : F ⟶ G) (X : Over S)
    (h : Epi ((resOpens X).map φ)) (s : G.obj.obj (op X)) (x : X.left) :
    ∃ U : X.left.Opens, x ∈ U ∧ ∃ t : F.obj.obj (op (openObj X U)),
      φ.hom.app _ t = resOpen G.obj U s := by
  have h1 : Sheaf.IsLocallySurjective ((resOpens X).map φ) :=
    (Sheaf.isLocallySurjective_iff_epi _).2 h
  have h2 := Presheaf.imageSieve_mem (opensTop X) ((resOpens X).map φ).hom (U := op ⊤)
    (resOpen G.obj ⊤ s)
  obtain ⟨V, i, ⟨a, ha⟩, hxV⟩ := h2 x trivial
  refine ⟨V, hxV, a, ?_⟩
  refine ha.trans ?_
  change (G.obj.map (openIncl X ⊤).op ≫ G.obj.map ((opensToOver X).map i).op) s = _
  rw [← G.obj.map_comp, ← op_comp, opensToOver_map_incl]

theorem isLocallySurjective_of_lifts {F G : Sheaf (zariskiOver S) (Type u)} (φ : F ⟶ G)
    (h : ∀ (X : Over S) (s : G.obj.obj (op X)) (x : X.left), ∃ U : X.left.Opens, x ∈ U ∧
      ∃ t : F.obj.obj (op (openObj X U)), φ.hom.app _ t = resOpen G.obj U s) :
    Sheaf.IsLocallySurjective φ := by
  refine ⟨fun {X} s => mem_zariskiOver_iff.2 fun x => ?_⟩
  obtain ⟨U, hxU, t, ht⟩ := h X s x
  exact ⟨U, hxU, t, ht⟩

/-- thSz9ZHDK9o-17546 (4:52:26) [prop] A morphism `F ⟶ G` of Zariski sheaves on schemes over
`S` is an epimorphism iff every section `s` of `G` over `X` lifts to `F` locally on `X`. -/
@[buffalo "thSz9ZHDK9o-17546"]
theorem prop_17546_iff {F G : Sheaf (zariskiOver S) (Type u)} (φ : F ⟶ G) :
    Epi φ ↔ ∀ (X : Over S) (s : G.obj.obj (op X)) (x : X.left), ∃ U : X.left.Opens, x ∈ U ∧
      ∃ t : F.obj.obj (op (openObj X U)), φ.hom.app _ t = resOpen G.obj U s := by
  constructor
  · intro h X
    exact lifts_of_epi_resOpens φ X inferInstance
  · intro h
    have := isLocallySurjective_of_lifts φ h
    infer_instance

/-- thSz9ZHDK9o-26529 (7:22:09) [prop] A morphism `F ⟶ G` of Zariski sheaves on schemes over
`S` is an epimorphism iff its restriction `F_X ⟶ G_X` to the topological space of `X` is one for
every `X` over `S`. -/
@[buffalo "thSz9ZHDK9o-26529"]
theorem prop_26529_iff {F G : Sheaf (zariskiOver S) (Type u)} (φ : F ⟶ G) :
    Epi φ ↔ ∀ X : Over S, Epi ((resOpens X).map φ) := by
  constructor
  · intro h X
    infer_instance
  · intro h
    exact (prop_17546_iff φ).2 fun X => lifts_of_epi_resOpens φ X (h X)

/-! ### Zariski sheaves and sheaves on the spaces of the schemes over `S` -/

/-- A presheaf whose restrictions to all the spaces `X` are sheaves is separated. -/
theorem ext_of_res_isSheaf (F : (Over S)ᵒᵖ ⥤ Type w)
    (h : ∀ X : Over S, Presieve.IsSheaf (opensTop X) ((opensToOver X).op ⋙ F)) (X : Over S)
    {s t : F.obj (op X)}
    (hst : ∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧ resOpen F U s = resOpen F U t) :
    s = t := by
  obtain ⟨l, hl⟩ := exists_fac_open (X := X) ⊤ (𝟙 X) fun _ => trivial
  have hinj : resOpen F ⊤ s = resOpen F ⊤ t → s = t := by
    intro e
    have := congrArg (F.map l.op) e
    simp only [resOpen, ← types_comp_apply, ← F.map_comp, ← op_comp, hl] at this
    simpa using this
  apply hinj
  let T : Sieve (⊤ : X.left.Opens) :=
    { arrows := fun U _ => resOpen F U s = resOpen F U t
      downward_closed := by
        intro U V i hi j
        have e : ∀ r : F.obj (op X),
            resOpen F V r = F.map ((opensToOver X).map j).op (resOpen F U r) := by
          intro r
          simp only [resOpen, ← types_comp_apply, ← F.map_comp, ← op_comp, opensToOver_map_incl]
        rw [e, e, hi] }
  have hT : T ∈ opensTop X ⊤ := by
    intro x _
    obtain ⟨U, hxU, hU⟩ := hst x
    exact ⟨U, homOfLE le_top, hU, hxU⟩
  refine (h X T hT).isSeparatedFor.ext fun U i hi => ?_
  have e : ∀ r : F.obj (op X),
      F.map ((opensToOver X).map i).op (resOpen F ⊤ r) = resOpen F U r := by
    intro r
    simp only [resOpen, ← types_comp_apply, ← F.map_comp, ← op_comp, opensToOver_map_incl]
  exact (e s).trans ((show resOpen F U s = resOpen F U t from hi).trans (e t).symm)

/-- thSz9ZHDK9o-25594 (7:06:34) [prop] A presheaf `F` on schemes over `S` is a Zariski sheaf iff
for every `X` over `S` the presheaf `F_X : U ↦ F(U)` on the topological space of `X` is a
sheaf. -/
@[buffalo "thSz9ZHDK9o-25594"]
theorem prop_25594_iff (F : (Over S)ᵒᵖ ⥤ Type w) :
    Presieve.IsSheaf (zariskiOver S) F ↔
      ∀ X : Over S, Presieve.IsSheaf (opensTop X) ((opensToOver X).op ⋙ F) := by
  constructor
  · intro h X
    exact (opensToOver X).op_comp_isSheaf_of_isSheaf_type _ h
  · intro h X R hR
    refine Presieve.IsSeparatedFor.isSheafFor ?_ ?_
    · intro x t₁ t₂ ht₁ ht₂
      refine ext_of_res_isSheaf F h X fun y => ?_
      obtain ⟨U, hyU, hU⟩ := mem_zariskiOver_iff.1 hR y
      exact ⟨U, hyU, (ht₁ _ hU).trans (ht₂ _ hU).symm⟩
    · intro x hx
      let T : Sieve (⊤ : X.left.Opens) :=
        { arrows := fun U _ => R (openIncl X U)
          downward_closed := by
            intro U V i hi j
            rw [← opensToOver_map_incl X j]
            exact R.downward_closed hi _ }
      have hT : T ∈ opensTop X ⊤ := by
        intro y _
        obtain ⟨U, hyU, hU⟩ := mem_zariskiOver_iff.1 hR y
        exact ⟨U, homOfLE le_top, hU, hyU⟩
      let x' : Presieve.FamilyOfElements ((opensToOver X).op ⋙ F) T.arrows :=
        fun U _ hU => x (openIncl X U) hU
      have hx' : x'.Compatible := by
        intro U V W i j p q hp hq _
        refine hx ((opensToOver X).map i) ((opensToOver X).map j) hp hq ?_
        rw [opensToOver_map_incl, opensToOver_map_incl]
      obtain ⟨t', ht', -⟩ := h X T hT x' hx'
      obtain ⟨l, hl⟩ := exists_fac_open (X := X) ⊤ (𝟙 X) fun _ => trivial
      have hl' : openIncl X ⊤ ≫ l = 𝟙 _ := by
        rw [← cancel_mono (openIncl X ⊤), Category.assoc, hl, Category.comp_id, Category.id_comp]
      let t : F.obj (op X) := F.map l.op t'
      have ht : ∀ U (hU : R (openIncl X U)), resOpen F U t = x _ hU := by
        intro U hU
        refine Eq.trans ?_ (ht' (homOfLE le_top : U ⟶ ⊤) hU)
        change (F.map l.op ≫ F.map (openIncl X U).op) t' =
          F.map ((opensToOver X).map (homOfLE le_top : U ⟶ ⊤)).op t'
        rw [← F.map_comp, ← op_comp, ← opensToOver_map_incl X (homOfLE le_top : U ⟶ ⊤),
          Category.assoc, hl']
        exact congrArg (fun q => F.map q.op t') (Category.comp_id _)
      refine ⟨t, fun Z p hp => ext_of_res_isSheaf F h Z fun z => ?_⟩
      obtain ⟨U, hyU, hU⟩ := mem_zariskiOver_iff.1 hR (p.left z)
      refine ⟨p.left ⁻¹ᵁ U, hyU, ?_⟩
      obtain ⟨k, hk⟩ := exists_fac_open U (openIncl Z (p.left ⁻¹ᵁ U) ≫ p) fun y => y.property
      have h1 : F.map (openIncl Z (p.left ⁻¹ᵁ U)).op (F.map p.op t) =
          F.map k.op (resOpen F U t) := by
        simp only [resOpen, ← types_comp_apply, ← F.map_comp, ← op_comp, hk]
      rw [resOpen, h1, ht U hU]
      exact hx k (openIncl Z _) hU hp hk

/-- thSz9ZHDK9o-17805 (4:56:45) [prop] For a Zariski sheaf `F` on schemes over `S`, `U ↦ F(U)`
is a sheaf on the space of every `X` over `S`, and a morphism of Zariski sheaves is an epimorphism
iff it is one on every `X`. -/
@[buffalo "thSz9ZHDK9o-17805"]
theorem prop_17805 :
    (∀ (F : Sheaf (zariskiOver S) (Type u)) (X : Over S),
      Presieve.IsSheaf (opensTop X) ((opensToOver X).op ⋙ F.obj)) ∧
    ∀ {F G : Sheaf (zariskiOver S) (Type u)} (φ : F ⟶ G),
      Epi φ ↔ ∀ X : Over S, Epi ((resOpens X).map φ) :=
  ⟨fun F => (prop_25594_iff F.obj).1 ((isSheaf_iff_isSheaf_of_type _ _).1 F.property),
    prop_26529_iff⟩

/-- Sections of a Zariski sheaf which agree locally are equal. -/
theorem sheaf_ext (F : Sheaf (zariskiOver S) (Type w)) {X : Over S} {s t : F.obj.obj (op X)}
    (hst : ∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧ resOpen F.obj U s = resOpen F.obj U t) :
    s = t :=
  ext_of_res_isSheaf F.obj
    ((prop_25594_iff F.obj).1 ((isSheaf_iff_isSheaf_of_type _ _).1 F.property)) X hst

/-! ### Epimorphic families -/

/-- A family of morphisms of Zariski sheaves with the same target is jointly epimorphic. -/
def JointlyEpi {ι : Type*} {F : Sheaf (zariskiOver S) (Type u)}
    {E : ι → Sheaf (zariskiOver S) (Type u)} (φ : ∀ i, E i ⟶ F) : Prop :=
  ∀ (H : Sheaf (zariskiOver S) (Type u)) (g h : F ⟶ H), (∀ i, φ i ≫ g = φ i ≫ h) → g = h

/-- Every section of the target lifts locally to one of the members of the family. -/
def LocallyLifts {ι : Type*} {F : Sheaf (zariskiOver S) (Type u)}
    {E : ι → Sheaf (zariskiOver S) (Type u)} (φ : ∀ i, E i ⟶ F) : Prop :=
  ∀ (X : Over S) (s : F.obj.obj (op X)) (x : X.left), ∃ U : X.left.Opens, x ∈ U ∧
    ∃ (i : ι) (t : (E i).obj.obj (op (openObj X U))), (φ i).hom.app _ t = resOpen F.obj U s

/-- A family of morphisms of Zariski sheaves is jointly epimorphic iff it lifts sections
locally. -/
theorem jointlyEpi_iff_locallyLifts {ι : Type*} {F : Sheaf (zariskiOver S) (Type u)}
    {E : ι → Sheaf (zariskiOver S) (Type u)} (φ : ∀ i, E i ⟶ F) :
    JointlyEpi φ ↔ LocallyLifts φ := by
  constructor
  · intro h X s x
    let I : Subfunctor F.obj := ⨆ i, Subfunctor.range (φ i).hom
    have hF := (isSheaf_iff_isSheaf_of_type _ _).1 F.property
    let K : Sheaf (zariskiOver S) (Type u) := ⟨(I.sheafify (zariskiOver S)).toFunctor,
      (isSheaf_iff_isSheaf_of_type _ _).2 (I.sheafify_isSheaf hF)⟩
    let ι' : K ⟶ F := ⟨(I.sheafify (zariskiOver S)).ι⟩
    have hle : ∀ i, Subfunctor.range (φ i).hom ≤ I.sheafify (zariskiOver S) := fun i =>
      (le_iSup (fun i => Subfunctor.range (φ i).hom) i).trans (I.le_sheafify _)
    have hepi : Epi ι' := by
      refine ⟨fun {H} g k hgk => h H g k fun i => ?_⟩
      ext Y t
      have := congrArg (fun m => m.hom.app Y ⟨(φ i).hom.app Y t, hle i Y ⟨t, rfl⟩⟩) hgk
      exact this
    obtain ⟨U, hxU, t, ht⟩ := (prop_17546_iff ι').1 hepi X s x
    have ht' : I.sieveOfSection t.val ∈ zariskiOver S (openObj X U) := t.property
    obtain ⟨W, hxW, hW⟩ := mem_zariskiOver_iff.1 ht' (⟨x, hxU⟩ : U)
    have hW' : F.obj.map (openIncl (openObj X U) W).op t.val ∈ I.obj _ := hW
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hW'
    obtain ⟨i, r, hr⟩ := hW'
    let W' : U.toScheme.Opens := W
    obtain ⟨k, hk⟩ := exists_fac_over (openIncl X U) (openIncl X (U.ι ''ᵁ W')) (by
      rw [range_openIncl, range_openIncl]
      rintro _ ⟨y, -, rfl⟩
      exact y.property)
    obtain ⟨m, hm⟩ := exists_fac_open (X := openObj X U) W k (by
      intro z
      obtain ⟨y, hy, hyz⟩ := z.property
      have h1 : (openIncl X U).left (k.left z) = (openIncl X (U.ι ''ᵁ W')).left z := by
        rw [← hk]
        rfl
      have h2 : k.left z = y := Subtype.ext (h1.trans hyz.symm)
      rw [h2]
      exact hy)
    refine ⟨U.ι ''ᵁ W', ⟨⟨x, hxU⟩, hxW, rfl⟩, i, (E i).obj.map m.op r, ?_⟩
    rw [NatTrans.naturality_apply, hr]
    have ht2 : t.val = resOpen F.obj U s := ht
    rw [ht2]
    simp only [resOpen, ← types_comp_apply, ← F.obj.map_comp, ← op_comp]
    rw [← Category.assoc, hm, hk]
  · intro h H g k hgk
    ext X s
    refine sheaf_ext H fun x => ?_
    obtain ⟨U, hxU, i, t, ht⟩ := h X.unop s x
    refine ⟨U, hxU, ?_⟩
    have e := congrArg (fun m => m.hom.app _ t) (hgk i)
    have e' : g.hom.app _ ((φ i).hom.app _ t) = k.hom.app _ ((φ i).hom.app _ t) := e
    rw [ht] at e'
    exact (NatTrans.naturality_apply g.hom _ s).symm.trans
      (e'.trans (NatTrans.naturality_apply k.hom _ s))

/-- thSz9ZHDK9o-17483 (4:51:23) [prop] A family `(F_i)` of subsheaves of a Zariski sheaf `F` has
`F` as its supremum (the sheafification of the union, `prop_17740`) iff the family of inclusions
`F_i ⟶ F` is epimorphic in Zariski sheaves. -/
@[buffalo "thSz9ZHDK9o-17483"]
theorem prop_17483 {ι : Type*} (F : Sheaf (zariskiOver S) (Type u)) (G : ι → Subfunctor F.obj)
    (hG : ∀ i, Presieve.IsSheaf (zariskiOver S) (G i).toFunctor) :
    (⨆ i, G i).sheafify (zariskiOver S) = ⊤ ↔
      JointlyEpi (E := fun i => ⟨(G i).toFunctor, (isSheaf_iff_isSheaf_of_type _ _).2 (hG i)⟩)
        (fun i => (⟨(G i).ι⟩ : (⟨(G i).toFunctor, _⟩ : Sheaf _ _) ⟶ F)) := by
  rw [jointlyEpi_iff_locallyLifts]
  constructor
  · intro h X s x
    have hs : s ∈ ((⨆ i, G i).sheafify (zariskiOver S)).obj (op X) := by rw [h]; trivial
    obtain ⟨U, hxU, hU⟩ := mem_zariskiOver_iff.1
      (show (⨆ i, G i).sieveOfSection s ∈ zariskiOver S X from hs) x
    have hU' : F.obj.map (openIncl X U).op s ∈ (⨆ i, G i).obj _ := hU
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hU'
    obtain ⟨i, hi⟩ := hU'
    exact ⟨U, hxU, i, ⟨_, hi⟩, rfl⟩
  · intro h
    refine le_antisymm le_top fun X s _ => ?_
    change (⨆ i, G i).sieveOfSection s ∈ zariskiOver S X.unop
    refine mem_zariskiOver_iff.2 fun x => ?_
    obtain ⟨U, hxU, i, t, ht⟩ := h X.unop s x
    refine ⟨U, hxU, ?_⟩
    change F.obj.map (openIncl X.unop U).op s ∈ (⨆ i, G i).obj _
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    refine ⟨i, ?_⟩
    have ht' : t.val = resOpen F.obj U s := ht
    rw [resOpen] at ht'
    rw [← ht']
    exact t.property

/-! ### Gluing morphisms of Zariski sheaves -/

/-- Morphisms on the members of a jointly epimorphic family which agree on sections with the same
image glue in a unique way. -/
theorem exists_unique_glue {ι : Type*} {F : Sheaf (zariskiOver S) (Type u)}
    {E : ι → Sheaf (zariskiOver S) (Type u)} (φ : ∀ i, E i ⟶ F) (hφ : JointlyEpi φ)
    {H : Sheaf (zariskiOver S) (Type u)} (g : ∀ i, E i ⟶ H)
    (hg : ∀ (i j : ι) (X : Over S) (t : (E i).obj.obj (op X)) (t' : (E j).obj.obj (op X)),
      (φ i).hom.app _ t = (φ j).hom.app _ t' → (g i).hom.app _ t = (g j).hom.app _ t') :
    ∃! k : F ⟶ H, ∀ i, φ i ≫ k = g i := by
  have hl := (jointlyEpi_iff_locallyLifts φ).1 hφ
  have hH := (isSheaf_iff_isSheaf_of_type _ _).1 H.property
  have key : ∀ (X : (Over S)ᵒᵖ) (s : F.obj.obj X), ∃ b : H.obj.obj X,
      ∀ (Z : Over S) (p : Z ⟶ X.unop) (i : ι) (t : (E i).obj.obj (op Z)),
        (φ i).hom.app _ t = F.obj.map p.op s → H.obj.map p.op b = (g i).hom.app _ t := by
    intro X s
    let T : Sieve X.unop :=
      { arrows := fun Z p => ∃ (i : ι) (t : (E i).obj.obj (op Z)),
          (φ i).hom.app _ t = F.obj.map p.op s
        downward_closed := by
          rintro Z W p ⟨i, t, ht⟩ q
          refine ⟨i, (E i).obj.map q.op t, ?_⟩
          rw [NatTrans.naturality_apply, ht, op_comp, F.obj.map_comp, types_comp_apply] }
    have hT : T ∈ zariskiOver S X.unop := by
      refine mem_zariskiOver_iff.2 fun x => ?_
      obtain ⟨U, hxU, i, t, ht⟩ := hl X.unop s x
      exact ⟨U, hxU, i, t, ht⟩
    let y : Presieve.FamilyOfElements H.obj T.arrows :=
      fun Z p hp => (g hp.choose).hom.app _ hp.choose_spec.choose
    have hy : ∀ (Z : Over S) (p : Z ⟶ X.unop) (hp : T p) (i : ι) (t : (E i).obj.obj (op Z)),
        (φ i).hom.app _ t = F.obj.map p.op s → y p hp = (g i).hom.app _ t :=
      fun Z p hp i t ht => hg _ _ _ _ _ (hp.choose_spec.choose_spec.trans ht.symm)
    have hc : y.Compatible := by
      intro Z₁ Z₂ W q₁ q₂ p₁ p₂ hp₁ hp₂ hq
      obtain ⟨i₁, t₁, ht₁⟩ := id hp₁
      obtain ⟨i₂, t₂, ht₂⟩ := id hp₂
      rw [hy _ p₁ hp₁ i₁ t₁ ht₁, hy _ p₂ hp₂ i₂ t₂ ht₂, ← NatTrans.naturality_apply,
        ← NatTrans.naturality_apply]
      refine hg _ _ _ _ _ ?_
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, ht₁, ht₂, ← types_comp_apply,
        ← types_comp_apply, ← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, hq]
    obtain ⟨b, hb, -⟩ := hH T hT y hc
    refine ⟨b, fun Z p i t ht => ?_⟩
    rw [hb p ⟨i, t, ht⟩]
    exact hy _ _ _ _ _ ht
  choose b hb using key
  let k : F ⟶ H := ⟨{
    app := fun X => ↾(b X)
    naturality := by
      intro X Y q
      ext s
      refine sheaf_ext H fun x => ?_
      obtain ⟨U, hxU, i, t, ht⟩ := hl Y.unop (F.obj.map q s) x
      refine ⟨U, hxU, ?_⟩
      have e1 := hb Y (F.obj.map q s) _ (openIncl _ U) i t ht
      have e2 := hb X s _ (openIncl _ U ≫ q.unop) i t (by
        rw [ht, op_comp, F.obj.map_comp]; rfl)
      refine e1.trans (e2.symm.trans ?_)
      rw [op_comp, H.obj.map_comp]
      rfl }⟩
  refine ⟨k, fun i => ?_, fun k' hk' => ?_⟩
  · ext X t
    have := hb X ((φ i).hom.app X t) _ (𝟙 _) i t (by simp)
    rw [op_id, H.obj.map_id] at this
    exact this
  · refine hφ H _ _ fun i => ?_
    rw [hk' i]
    ext X t
    have := hb X ((φ i).hom.app X t) _ (𝟙 _) i t (by simp)
    rw [op_id, H.obj.map_id] at this
    exact this.symm

/-- thSz9ZHDK9o-22295 (6:11:35) [prop] If subsheaves `F_i` of a Zariski sheaf `F` have supremum
`F` (`prop_17483`), then `F` is the gluing of the `F_i` along the `F_i ∩ F_j`: morphisms
`F_i ⟶ H` which agree on the `F_i ∩ F_j` come from a unique morphism `F ⟶ H`. -/
@[buffalo "thSz9ZHDK9o-22295"]
theorem prop_22295_subsheaves {ι : Type*} (F : Sheaf (zariskiOver S) (Type u))
    (G : ι → Subfunctor F.obj)
    (hG : ∀ i, Presieve.IsSheaf (zariskiOver S) (G i).toFunctor)
    (hsup : (⨆ i, G i).sheafify (zariskiOver S) = ⊤) (H : Sheaf (zariskiOver S) (Type u))
    (g : ∀ i, (G i).toFunctor ⟶ H.obj)
    (hg : ∀ i j, Subfunctor.homOfLe (inf_le_left : G i ⊓ G j ≤ G i) ≫ g i =
      Subfunctor.homOfLe (inf_le_right : G i ⊓ G j ≤ G j) ≫ g j) :
    ∃! k : F.obj ⟶ H.obj, ∀ i, (G i).ι ≫ k = g i := by
  obtain ⟨k, hk, hk'⟩ := exists_unique_glue
    (E := fun i => ⟨(G i).toFunctor, (isSheaf_iff_isSheaf_of_type _ _).2 (hG i)⟩)
    (fun i => (⟨(G i).ι⟩ : (⟨(G i).toFunctor, _⟩ : Sheaf _ _) ⟶ F))
    ((prop_17483 F G hG).1 hsup) (fun i => ⟨g i⟩) (by
      rintro i j X ⟨t, ht⟩ ⟨t', ht'⟩ h
      obtain rfl : t = t' := h
      exact congrArg (fun m => m.app (op X) ⟨t, ht, ht'⟩) (hg i j))
  refine ⟨k.hom, fun i => congrArg (fun m => m.hom) (hk i), fun k₂ hk₂ => ?_⟩
  exact congrArg (fun m => m.hom) (hk' ⟨k₂⟩ fun i => by ext1; exact hk₂ i)

/-! ### Representable sheaves -/

/-- The Zariski sheaf `h_X` represented by `X`. -/
abbrev hSheaf (X : Over S) : Sheaf (zariskiOver S) (Type u) := (zariskiOver S).yoneda.obj X

/-- thSz9ZHDK9o-26981 (7:29:41) [prop] A family of `S`-schemes `f_i : X_i ⟶ Y` is epimorphic for
Zariski sheaves iff every point of `Y` has an open neighbourhood `U` over which one of the `X_i`
admits a section. -/
@[buffalo "thSz9ZHDK9o-26981"]
theorem prop_26981_iff {ι : Type*} {Y : Over S} {X : ι → Over S} (f : ∀ i, X i ⟶ Y) :
    JointlyEpi (fun i => (zariskiOver S).yoneda.map (f i)) ↔
      ∀ y : Y.left, ∃ U : Y.left.Opens, y ∈ U ∧ ∃ (i : ι) (s : openObj Y U ⟶ X i),
        s ≫ f i = openIncl Y U := by
  rw [jointlyEpi_iff_locallyLifts]
  constructor
  · intro h y
    obtain ⟨U, hyU, i, s, hs⟩ := h Y (𝟙 Y) y
    refine ⟨U, hyU, i, s, ?_⟩
    have hs' : (show openObj Y U ⟶ X i from s) ≫ f i = openIncl Y U ≫ 𝟙 Y := hs
    rw [hs', Category.comp_id]
  · intro h Z p z
    obtain ⟨U, hyU, i, s, hs⟩ := h ((show Z ⟶ Y from p).left z)
    let p' : Z ⟶ Y := p
    obtain ⟨k, hk⟩ := exists_fac_open U (openIncl Z (p'.left ⁻¹ᵁ U) ≫ p') fun y => y.property
    refine ⟨p'.left ⁻¹ᵁ U, hyU, i, (k ≫ s :), ?_⟩
    change (k ≫ s) ≫ f i = openIncl Z (p'.left ⁻¹ᵁ U) ≫ p'
    rw [Category.assoc, hs, hk]

/-- thSz9ZHDK9o-22295 (6:11:35) [prop] If a scheme `X` over `S` is covered by open sets `X_i`,
the sheaf `h_X` is the gluing of the `h_{X_i}` along the `h_{X_i ∩ X_j}`: for a Zariski sheaf `H`,
elements of the `H(X_i)` with the same images in the `H(X_i ∩ X_j)` give a unique
morphism `h_X ⟶ H`. -/
@[buffalo "thSz9ZHDK9o-22295"]
theorem prop_22295_representable {ι : Type*} (X : Over S) (U : ι → X.left.Opens)
    (hU : ∀ x : X.left, ∃ i, x ∈ U i) (H : Sheaf (zariskiOver S) (Type u))
    (g : ∀ i, hSheaf (openObj X (U i)) ⟶ H)
    (hg : ∀ i j, (zariskiOver S).yoneda.map
        ((opensToOver X).map (homOfLE inf_le_left : U i ⊓ U j ⟶ U i)) ≫ g i =
      (zariskiOver S).yoneda.map
        ((opensToOver X).map (homOfLE inf_le_right : U i ⊓ U j ⟶ U j)) ≫ g j) :
    ∃! k : hSheaf X ⟶ H, ∀ i, (zariskiOver S).yoneda.map (openIncl X (U i)) ≫ k = g i := by
  refine exists_unique_glue (fun i => (zariskiOver S).yoneda.map (openIncl X (U i))) ?_ g ?_
  · rw [prop_26981_iff]
    intro x
    obtain ⟨i, hi⟩ := hU x
    exact ⟨U i, hi, i, 𝟙 _, Category.id_comp _⟩
  · intro i j Z t t' h
    let a : Z ⟶ openObj X (U i) := t
    let b : Z ⟶ openObj X (U j) := t'
    have hab : a ≫ openIncl X (U i) = b ≫ openIncl X (U j) := h
    obtain ⟨l, hl⟩ := exists_fac_open (U i ⊓ U j) (a ≫ openIncl X (U i)) (by
      intro z
      refine ⟨(a.left z).property, ?_⟩
      rw [hab]
      exact (b.left z).property)
    have ha : a = l ≫ (opensToOver X).map (homOfLE inf_le_left : U i ⊓ U j ⟶ U i) := by
      rw [← cancel_mono (openIncl X (U i)), Category.assoc, opensToOver_map_incl, hl]
    have hb : b = l ≫ (opensToOver X).map (homOfLE inf_le_right : U i ⊓ U j ⟶ U j) := by
      rw [← cancel_mono (openIncl X (U j)), Category.assoc, opensToOver_map_incl, hl, hab]
    change (g i).hom.app _ a = (g j).hom.app _ b
    rw [ha, hb]
    exact congrArg (fun m => m.hom.app (op Z) l) (hg i j)

/-! ### Disjoint sums -/

/-- The Zariski sheaf with one section over the empty scheme and none over the others. -/
def emptySheafOver (S : Scheme.{u}) : Sheaf (zariskiOver S) (Type u) :=
  ⟨{ obj := fun X => ULift.{u} (PLift (IsEmpty X.unop.left))
     map := fun p => ↾fun h => ⟨⟨⟨fun z => h.down.down.false (p.unop.left z)⟩⟩⟩
     map_id := fun _ => by ext; subsingleton
     map_comp := fun _ _ => by ext; subsingleton }, by
    rw [isSheaf_iff_isSheaf_of_type]
    intro X R hR x _
    have hX : IsEmpty X.left := ⟨fun z => by
      obtain ⟨U, hzU, hU⟩ := mem_zariskiOver_iff.1 hR z
      exact (x _ hU).down.down.false (⟨z, hzU⟩ : U)⟩
    exact ⟨⟨⟨hX⟩⟩, fun _ _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- If `F_i ×_F F_j` is initial, sections of `F_i` and `F_j` with the same image in `F` exist only
over the empty scheme. -/
theorem isEmpty_of_isInitial {F E E' : Sheaf (zariskiOver S) (Type u)} (φ : E ⟶ F) (ψ : E' ⟶ F)
    [HasPullback φ ψ] (hI : Nonempty (IsInitial (pullback φ ψ))) {X : Over S}
    (t : E.obj.obj (op X)) (t' : E'.obj.obj (op X)) (h : φ.hom.app _ t = ψ.hom.app _ t') :
    IsEmpty X.left := by
  obtain ⟨hI⟩ := hI
  let a : hSheaf X ⟶ E := ((zariskiOver S).yonedaEquiv).symm t
  let b : hSheaf X ⟶ E' := ((zariskiOver S).yonedaEquiv).symm t'
  have hab : a ≫ φ = b ≫ ψ := by
    apply ((zariskiOver S).yonedaEquiv).injective
    have ha : (zariskiOver S).yonedaEquiv a = t := Equiv.apply_symm_apply _ _
    have hb : (zariskiOver S).yonedaEquiv b = t' := Equiv.apply_symm_apply _ _
    rw [GrothendieckTopology.yonedaEquiv_apply] at ha hb ⊢
    rw [GrothendieckTopology.yonedaEquiv_apply]
    change φ.hom.app _ (a.hom.app _ (𝟙 X)) = ψ.hom.app _ (b.hom.app _ (𝟙 X))
    rw [ha, hb, h]
  exact ((pullback.lift a b hab ≫ hI.to (emptySheafOver S)).hom.app (op X) (𝟙 X)).down.down

/-- thSz9ZHDK9o-17192 (4:46:32) [prop] A family of monomorphisms `F_i ⟶ F` of Zariski sheaves on
schemes over `S` makes `F` the sum of the `F_i` as soon as `F_i ×_F F_j` is initial for `i ≠ j` and
the family is jointly epimorphic. -/
@[buffalo "thSz9ZHDK9o-17192"]
theorem prop_17192_sheaves {ι : Type*} {F : Sheaf (zariskiOver S) (Type u)}
    {E : ι → Sheaf (zariskiOver S) (Type u)} (φ : ∀ i, E i ⟶ F) [∀ i, Mono (φ i)]
    (hdisj : ∀ i j, i ≠ j → Nonempty (IsInitial (pullback (φ i) (φ j)))) (hφ : JointlyEpi φ) :
    Nonempty (IsColimit (Cofan.mk F φ)) := by
  have hglue : ∀ (H : Sheaf (zariskiOver S) (Type u)) (g : ∀ i, E i ⟶ H),
      ∃! k : F ⟶ H, ∀ i, φ i ≫ k = g i := by
    intro H g
    refine exists_unique_glue φ hφ g fun i j X t t' h => ?_
    by_cases hij : i = j
    · subst hij
      have hm : Mono ((φ i).hom.app (op X)) := by
        have h1 : Mono ((sheafToPresheaf _ _).map (φ i)) := inferInstance
        have : Mono (φ i).hom := h1
        infer_instance
      rw [injective_of_mono _ h]
    · have := isEmpty_of_isInitial (φ i) (φ j) (hdisj i j hij) t t' h
      exact sheaf_ext H fun x => (this.false x).elim
  choose k hk hk' using hglue
  exact ⟨Cofan.IsColimit.mk _ (fun s => k s.pt s.inj) (fun s i => hk s.pt s.inj i)
    (fun s m hm => hk' s.pt s.inj m hm)⟩

/-- The stalk functor at a point `x` of `X`, on Zariski sheaves on schemes over `S`. -/
def stalkAt (X : Over S) (x : X.left) : Sheaf (zariskiOver S) (Type u) ⥤ Type u :=
  resOpens X ⋙ (TopCat.Sheaf.forget (Type u) (TopCat.of X.left) ⋙
    TopCat.Presheaf.stalkFunctor (Type u) (X := TopCat.of X.left) x)

instance (X : Over S) (x : X.left) : (stalkAt X x).IsLeftAdjoint := by
  dsimp [stalkAt]
  infer_instance

/-- The germ at `x ∈ U` of a section over `U`. -/
def germAt (X : Over S) (x : X.left) (F : Sheaf (zariskiOver S) (Type u)) (U : X.left.Opens)
    (hx : x ∈ U) (s : F.obj.obj (op (openObj X U))) : (stalkAt X x).obj F :=
  TopCat.Presheaf.germ (X := TopCat.of X.left) ((opensToOver X).op ⋙ F.obj) U x hx s

theorem stalkAt_map_germAt (X : Over S) (x : X.left) {F G : Sheaf (zariskiOver S) (Type u)}
    (φ : F ⟶ G) (U : X.left.Opens) (hx : x ∈ U) (s : F.obj.obj (op (openObj X U))) :
    (stalkAt X x).map φ (germAt X x F U hx s) = germAt X x G U hx (φ.hom.app _ s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply (X := TopCat.of X.left) U x hx
    (Functor.whiskerLeft (opensToOver X).op φ.hom) s

theorem stalkAt_map_eq {X : Over S} {F G H : Sheaf (zariskiOver S) (Type u)} (φ : F ⟶ H)
    (ψ : G ⟶ H) (x : X.left) (s : F.obj.obj (op X)) (t : G.obj.obj (op X))
    (h : φ.hom.app _ s = ψ.hom.app _ t) :
    (stalkAt X x).map φ (germAt X x F ⊤ trivial (resOpen _ ⊤ s)) =
      (stalkAt X x).map ψ (germAt X x G ⊤ trivial (resOpen _ ⊤ t)) := by
  refine (stalkAt_map_germAt X x φ ⊤ trivial _).trans
    (Eq.trans ?_ (stalkAt_map_germAt X x ψ ⊤ trivial _).symm)
  refine congrArg (germAt X x H ⊤ trivial) ?_
  exact (NatTrans.naturality_apply φ.hom (openIncl X ⊤).op s).trans
    ((congrArg _ h).trans (NatTrans.naturality_apply ψ.hom (openIncl X ⊤).op t).symm)

theorem exists_of_germAt_eq (X : Over S) (x : X.left) {F : Sheaf (zariskiOver S) (Type u)}
    (U : X.left.Opens) (hx : x ∈ U) (s t : F.obj.obj (op (openObj X U)))
    (h : germAt X x F U hx s = germAt X x F U hx t) :
    ∃ (W : X.left.Opens) (_ : x ∈ W) (i : W ⟶ U),
      F.obj.map ((opensToOver X).map i).op s = F.obj.map ((opensToOver X).map i).op t := by
  obtain ⟨W, hxW, i, j, e⟩ := TopCat.Presheaf.germ_eq (X := TopCat.of X.left)
    ((opensToOver X).op ⋙ F.obj) x hx hx s t h
  obtain rfl : i = j := Subsingleton.elim _ _
  exact ⟨W, hxW, i, e⟩

section Sum

variable {ι : Type u} {E : ι → Sheaf (zariskiOver S) (Type u)} {c : Cofan E}

/-- The stalks of a sum of Zariski sheaves are the sums of the stalks. -/
def stalkCofan (hc : IsColimit c) (X : Over S) (x : X.left) :
    IsColimit (Cofan.mk ((stalkAt X x).obj c.pt) fun i => (stalkAt X x).map (c.inj i)) :=
  isColimitCofanMkObjOfIsColimit (stalkAt X x) _ _ hc

/-- The members of a sum of Zariski sheaves are subsheaves of the sum. -/
theorem inj_injective (hc : IsColimit c) (i : ι) (X : Over S) :
    Function.Injective ((c.inj i).hom.app (op X)) := by
  intro s t h
  refine sheaf_ext (E i) fun x => ?_
  have h1 : germAt X x (E i) ⊤ trivial (resOpen _ ⊤ s) =
      germAt X x (E i) ⊤ trivial (resOpen _ ⊤ t) := by
    apply Cofan.inj_injective_of_isColimit (stalkCofan hc X x) i
    change (stalkAt X x).map (c.inj i) _ = (stalkAt X x).map (c.inj i) _
    exact stalkAt_map_eq (c.inj i) (c.inj i) x s t h
  obtain ⟨W, hxW, j, e⟩ := exists_of_germAt_eq X x _ _ _ _ h1
  refine ⟨W, hxW, ?_⟩
  simp only [resOpen, ← types_comp_apply, ← (E i).obj.map_comp, ← op_comp,
    opensToOver_map_incl] at e
  exact e

/-- The members of a sum of Zariski sheaves are disjoint: a point where sections of two of them
have the same image in the sum determines the member. -/
theorem index_unique (hc : IsColimit c) {i j : ι} {X : Over S} (x : X.left)
    (s : (E i).obj.obj (op X)) (t : (E j).obj.obj (op X))
    (h : (c.inj i).hom.app _ s = (c.inj j).hom.app _ t) : i = j := by
  have h1 : (stalkAt X x).map (c.inj i) (germAt X x (E i) ⊤ trivial (resOpen _ ⊤ s)) =
      (stalkAt X x).map (c.inj j) (germAt X x (E j) ⊤ trivial (resOpen _ ⊤ t)) :=
    stalkAt_map_eq (c.inj i) (c.inj j) x s t h
  exact Cofan.eq_of_inj_apply_eq_of_isColimit (stalkCofan hc X x) _ _ h1

theorem jointlyEpi_inj (hc : IsColimit c) : JointlyEpi (fun i => c.inj i) :=
  fun _ g h hgh => Cofan.IsColimit.hom_ext hc g h hgh

/-- thSz9ZHDK9o-18775 (5:12:55) [prop] Let `F = ∐ F_i` be a sum of Zariski sheaves on schemes over
`S`. A section `s` of `F` over `X` is the same as a decomposition of `X` into disjoint open sets
`X_i` with a section of `F_i` over each `X_i`: every `s` gives a unique such decomposition, with
`s|_{X_i}` equal to the image of the section over `X_i`, and every decomposition comes from a
unique `s`. -/
@[buffalo "thSz9ZHDK9o-18775"]
theorem prop_18775_sum (hc : IsColimit c) (X : Over S) :
    (∀ s : c.pt.obj.obj (op X), ∃ U : ι → X.left.Opens, (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      (∀ x, ∃ i, x ∈ U i) ∧ ∀ i, ∃! t : (E i).obj.obj (op (openObj X (U i))),
        (c.inj i).hom.app _ t = resOpen c.pt.obj (U i) s) ∧
    (∀ (s : c.pt.obj.obj (op X)) (U V : ι → X.left.Opens),
      (∀ x, ∃ i, x ∈ U i) → (∀ x, ∃ i, x ∈ V i) →
      (∀ i, ∃ t, (c.inj i).hom.app _ t = resOpen c.pt.obj (U i) s) →
      (∀ i, ∃ t, (c.inj i).hom.app _ t = resOpen c.pt.obj (V i) s) → U = V) ∧
    ∀ (U : ι → X.left.Opens), (Pairwise fun i j => Disjoint (U i) (U j)) →
      (∀ x, ∃ i, x ∈ U i) → ∀ t : ∀ i, (E i).obj.obj (op (openObj X (U i))),
        ∃! s : c.pt.obj.obj (op X), ∀ i, (c.inj i).hom.app _ (t i) = resOpen c.pt.obj (U i) s := by
  -- restriction of an equality along `V ⊆ U`
  have hres : ∀ (s : c.pt.obj.obj (op X)) {U V : X.left.Opens} (j : V ⟶ U) (i : ι)
      (t : (E i).obj.obj (op (openObj X U))),
      (c.inj i).hom.app _ t = resOpen c.pt.obj U s →
        (c.inj i).hom.app _ ((E i).obj.map ((opensToOver X).map j).op t) =
          resOpen c.pt.obj V s := by
    intro s U V j i t ht
    refine (NatTrans.naturality_apply (c.inj i).hom ((opensToOver X).map j).op t).trans ?_
    refine (congrArg (c.pt.obj.map ((opensToOver X).map j).op) ht).trans ?_
    change (c.pt.obj.map (openIncl X U).op ≫ c.pt.obj.map ((opensToOver X).map j).op) s = _
    rw [← c.pt.obj.map_comp, ← op_comp, opensToOver_map_incl]
  -- two members containing a point have the same index
  have hidx : ∀ (s : c.pt.obj.obj (op X)) {U V : X.left.Opens} {i j : ι} (x : X.left),
      x ∈ U → x ∈ V → (∃ t, (c.inj i).hom.app _ t = resOpen c.pt.obj U s) →
        (∃ t, (c.inj j).hom.app _ t = resOpen c.pt.obj V s) → i = j := by
    rintro s U V i j x hxU hxV ⟨t, ht⟩ ⟨t', ht'⟩
    have h1 := hres s (homOfLE inf_le_left : U ⊓ V ⟶ U) i t ht
    have h2 := hres s (homOfLE inf_le_right : U ⊓ V ⟶ V) j t' ht'
    exact index_unique hc (X := openObj X (U ⊓ V)) (⟨x, hxU, hxV⟩ : (U ⊓ V : X.left.Opens)) _ _
      (h1.trans h2.symm)
  have hcov := (jointlyEpi_iff_locallyLifts _).1 (jointlyEpi_inj hc)
  refine ⟨fun s => ?_, fun s U V hU hV hUs hVs => ?_, fun U hdis hU t => ?_⟩
  · let P : ι → Set X.left.Opens := fun i =>
      {V | ∃ t, (c.inj i).hom.app _ t = resOpen c.pt.obj V s}
    refine ⟨fun i => sSup (P i), fun i j hij => ?_, fun x => ?_, fun i => ?_⟩
    · change Disjoint (sSup (P i)) (sSup (P j))
      rw [disjoint_iff]
      refine le_antisymm (fun x hx => ?_) bot_le
      obtain ⟨V, hV, hxV⟩ := Opens.mem_sSup.1 hx.1
      obtain ⟨W, hW, hxW⟩ := Opens.mem_sSup.1 hx.2
      exact (hij (hidx s x hxV hxW hV hW)).elim
    · obtain ⟨V, hxV, i, t, ht⟩ := hcov X s x
      exact ⟨i, Opens.mem_sSup.2 ⟨V, ⟨t, ht⟩, hxV⟩⟩
    · have hsh := (prop_25594_iff (E i).obj).1
        ((isSheaf_iff_isSheaf_of_type _ _).1 (E i).property) X
      let T : Sieve (sSup (P i)) :=
        { arrows := fun V _ => V ∈ P i
          downward_closed := by
            rintro V W j ⟨t, ht⟩ k
            exact ⟨_, hres s k i t ht⟩ }
      have hT : T ∈ opensTop X (sSup (P i)) := by
        intro x hx
        obtain ⟨V, hV, hxV⟩ := Opens.mem_sSup.1 hx
        exact ⟨V, homOfLE (le_sSup hV), hV, hxV⟩
      let y : Presieve.FamilyOfElements ((opensToOver X).op ⋙ (E i).obj) T.arrows :=
        fun V _ hV => hV.choose
      have hy : ∀ V (j : V ⟶ sSup (P i)) (hV : T j),
          (c.inj i).hom.app _ (y j hV) = resOpen c.pt.obj V s := fun V j hV => hV.choose_spec
      have hyc : y.Compatible := by
        intro V₁ V₂ W g₁ g₂ f₁ f₂ h₁ h₂ _
        exact inj_injective hc i _ ((hres s g₁ i _ (hy _ f₁ h₁)).trans
          (hres s g₂ i _ (hy _ f₂ h₂)).symm)
      obtain ⟨t, ht, -⟩ := hsh T hT y hyc
      refine ⟨t, ?_, fun t' ht' => inj_injective hc i _ (ht'.trans (Eq.symm ?_))⟩
      all_goals
        refine (((prop_25594_iff c.pt.obj).1 ((isSheaf_iff_isSheaf_of_type _ _).1
          c.pt.property) X) T hT).isSeparatedFor.ext fun V j hV => ?_
        refine (NatTrans.naturality_apply (c.inj i).hom ((opensToOver X).map j).op t).symm.trans ?_
        have e : (E i).obj.map ((opensToOver X).map j).op t = y j hV := ht j hV
        refine (congrArg (fun z => (c.inj i).hom.app _ z) e).trans ((hy V j hV).trans ?_)
        change _ = (c.pt.obj.map _ ≫ c.pt.obj.map ((opensToOver X).map j).op) s
        rw [← c.pt.obj.map_comp, ← op_comp, opensToOver_map_incl]
  · funext i
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := hV x
      rwa [hidx s x hx hj (hUs i) (hVs j)]
    · intro hx
      obtain ⟨j, hj⟩ := hU x
      rwa [hidx s x hx hj (hVs i) (hUs j)]
  · let r : ∀ i, hSheaf (openObj X (U i)) ⟶ c.pt := fun i =>
      ((zariskiOver S).yonedaEquiv).symm ((c.inj i).hom.app _ (t i))
    obtain ⟨k, hk, hk'⟩ := prop_22295_representable X U hU c.pt r (by
      intro i j
      by_cases hij : i = j
      · subst hij
        rfl
      · ext Z p
        refine sheaf_ext c.pt fun z => ?_
        have hz := ((show Z.unop ⟶ openObj X (U i ⊓ U j) from p).left z).property
        have hb : U i ⊓ U j = ⊥ := disjoint_iff.1 (hdis hij)
        exact (show False from hb.le hz).elim)
    have hr : ∀ (k : hSheaf X ⟶ c.pt) (i : ι),
        (zariskiOver S).yoneda.map (openIncl X (U i)) ≫ k = r i ↔
          (c.inj i).hom.app _ (t i) = resOpen c.pt.obj (U i) ((zariskiOver S).yonedaEquiv k) := by
      intro k i
      rw [resOpen, GrothendieckTopology.yonedaEquiv_naturality, ← Equiv.symm_apply_eq]
      exact eq_comm
    refine ⟨(zariskiOver S).yonedaEquiv k, fun i => (hr k i).1 (hk i), fun s hs => ?_⟩
    have := hk' (((zariskiOver S).yonedaEquiv).symm s) fun i => (hr _ i).2 (by
      rw [Equiv.apply_symm_apply]; exact hs i)
    rw [← this, Equiv.apply_symm_apply]

end Sum

/-- thSz9ZHDK9o-18972 (5:16:12) [prop] Let the Zariski sheaf `h_X` be the sum of subsheaves
`F_i ⊂ h_X`. Then there is a decomposition of `X` into disjoint open sets `X_i` such that `F_i`
is `h_{X_i}`: a morphism `Z ⟶ X` belongs to `F_i` iff it factors through `X_i`. -/
@[buffalo "thSz9ZHDK9o-18972"]
theorem prop_18972_converse {ι : Type u} (X : Over S) (G : ι → Subfunctor (hSheaf X).obj)
    (hG : ∀ i, Presieve.IsSheaf (zariskiOver S) (G i).toFunctor)
    (hc : IsColimit (Cofan.mk (hSheaf X) fun i =>
      (⟨(G i).ι⟩ : (⟨(G i).toFunctor, (isSheaf_iff_isSheaf_of_type _ _).2 (hG i)⟩ :
        Sheaf (zariskiOver S) (Type u)) ⟶ hSheaf X))) :
    ∃ U : ι → X.left.Opens, (Pairwise fun i j => Disjoint (U i) (U j)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
      ∀ (i : ι) (Z : Over S) (p : Z ⟶ X),
        (show (hSheaf X).obj.obj (op Z) from p) ∈ (G i).obj (op Z) ↔
          ∃ l : Z ⟶ openObj X (U i), l ≫ openIncl X (U i) = p := by
  obtain ⟨U, hdis, hU, ht⟩ := (prop_18775_sum hc X).1 (𝟙 X)
  have hmem : ∀ i, (show (hSheaf X).obj.obj (op (openObj X (U i))) from openIncl X (U i)) ∈
      (G i).obj (op (openObj X (U i))) := by
    intro i
    obtain ⟨t, ht, -⟩ := ht i
    have h1 : t.val = openIncl X (U i) ≫ 𝟙 X := ht
    rw [Category.comp_id] at h1
    change openIncl X (U i) ∈ _
    rw [← h1]
    exact t.property
  refine ⟨U, hdis, hU, fun i Z p => ⟨fun hp => ?_, ?_⟩⟩
  · refine exists_fac_open (U i) p fun z => ?_
    obtain ⟨j, hj⟩ := hU (p.left z)
    obtain ⟨k, hk⟩ := exists_fac_open (U j) (openIncl Z (p.left ⁻¹ᵁ U j) ≫ p) fun y => y.property
    have h1 := (G i).map (openIncl Z (p.left ⁻¹ᵁ U j)).op hp
    have h2 := (G j).map k.op (hmem j)
    have : i = j := index_unique hc (X := openObj Z (p.left ⁻¹ᵁ U j))
      (⟨z, hj⟩ : (p.left ⁻¹ᵁ U j : Z.left.Opens)) ⟨_, h1⟩ ⟨_, h2⟩ hk.symm
    rwa [this]
  · rintro ⟨l, rfl⟩
    exact (G i).map l.op (hmem i)

end

end Buffalo.AG.Part04
