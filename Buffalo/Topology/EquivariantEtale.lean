/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.EtaleSheafTopos
public import Buffalo.CategoryTheory.ToposInduced
public import Buffalo.CategoryTheory.ToposPart03c
public import Mathlib.CategoryTheory.Monad.Monadicity
public import Mathlib.CategoryTheory.Monad.Limits
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the category `Top(X, G)` of equivariant étale spaces is a topos

For a discrete group `G` acting on a space `X`, the lectures consider the category `Top(X, G)` of
the étale spaces over `X` with a compatible action of `G` (`Part03.EquivEtale`).

## Main results

* the category structure on `EquivEtale X G`, and the functor `forgetAct` to the étale spaces;
* `freeAct`: its left adjoint, `E ↦ G × E`;
* `equivariant_isGiraudTopos`: if `G` acts by homeomorphisms, `Top(X, G)` satisfies Giraud's
  axioms;
* `forgetAct` commutes with all colimits and all limits.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 9:18:25, 10:05:07, and video
  `PqCQM3Pcl6Q`, 0:39:21, 0:45:41
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Topology

namespace Buffalo.Topos.Equivariant

open Buffalo.Topos.Part01 Buffalo.Topos.Part02 Buffalo.Topos.Part03 Buffalo.Topos.Etale
  Buffalo.Topos.Exactness

noncomputable section

variable {X : Type u} [TopologicalSpace X] {G : Type u} [Group G] [MulAction G X]

attribute [instance] EquivEtale.top EquivEtale.act

/-! ## The category -/

/-- A morphism of equivariant étale spaces: a continuous equivariant map over `X`. -/
@[ext]
structure EHom (A B : EquivEtale X G) where
  /-- The underlying map. -/
  fn : A.E → B.E
  continuous_fn : Continuous fn
  p_fn : ∀ e, B.p (fn e) = A.p e
  fn_smul : ∀ (g : G) (e : A.E), fn (g • e) = g • fn e

instance : Category (EquivEtale X G) where
  Hom A B := EHom A B
  id A := ⟨id, continuous_id, fun _ => rfl, fun _ _ => rfl⟩
  comp f g := ⟨g.fn ∘ f.fn, g.continuous_fn.comp f.continuous_fn,
    fun e => (g.p_fn _).trans (f.p_fn e),
    fun s e => (congrArg g.fn (f.fn_smul s e)).trans (g.fn_smul s _)⟩

variable {A B D : EquivEtale X G}

/-- The map underlying a morphism. -/
abbrev fn (f : A ⟶ B) : A.E → B.E := EHom.fn f

lemma continuous_fn (f : A ⟶ B) : Continuous (fn f) := EHom.continuous_fn f

lemma p_fn (f : A ⟶ B) (e : A.E) : B.p (fn f e) = A.p e := EHom.p_fn f e

lemma fn_smul (f : A ⟶ B) (g : G) (e : A.E) : fn f (g • e) = g • fn f e := EHom.fn_smul f g e

/-- A morphism, from an equivariant continuous map over `X`. -/
def homMk (f : A.E → B.E) (hf : Continuous f) (h : ∀ e, B.p (f e) = A.p e)
    (hs : ∀ (g : G) (e : A.E), f (g • e) = g • f e) : A ⟶ B := (⟨f, hf, h, hs⟩ : EHom A B)

@[simp] lemma fn_homMk (f : A.E → B.E) (hf : Continuous f) (h : ∀ e, B.p (f e) = A.p e)
    (hs : ∀ (g : G) (e : A.E), f (g • e) = g • f e) : fn (homMk f hf h hs) = f := rfl

lemma hom_ext {f g : A ⟶ B} (h : ∀ e, fn f e = fn g e) : f = g := EHom.ext (funext h)

@[simp] lemma fn_comp (f : A ⟶ B) (g : B ⟶ D) (e : A.E) : fn (f ≫ g) e = fn g (fn f e) := rfl

@[simp] lemma fn_id (e : A.E) : fn (𝟙 A) e = e := rfl

/-! ## Forgetting the action -/

/-- The functor `Top(X, G) → Top(X)` forgetting the action of `G`. -/
def forgetAct (X : Type u) [TopologicalSpace X] (G : Type u) [Group G] [MulAction G X] :
    EquivEtale X G ⥤ Et (TopCat.of X) where
  obj A := Et.mk (X := TopCat.of X) A.p A.etale
  map {A B} f := Et.homMk (X := TopCat.of X) (E := Et.mk (X := TopCat.of X) A.p A.etale)
    (E' := Et.mk (X := TopCat.of X) B.p B.etale) (fn f) (continuous_fn f) (p_fn f)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma fn_forgetAct (f : A ⟶ B) : Et.fn ((forgetAct X G).map f) = fn f := rfl

instance : (forgetAct X G).Faithful where
  map_injective {A B} _ _ h := hom_ext fun e =>
    congrArg (fun k : (forgetAct X G).obj A ⟶ (forgetAct X G).obj B => Et.fn k e) h

lemma isLocalHomeomorph_fn (f : A ⟶ B) : IsLocalHomeomorph (fn f) :=
  Et.isLocalHomeomorph_fn ((forgetAct X G).map f)

/-- A morphism of equivariant étale spaces is an isomorphism iff it is bijective. -/
lemma isIso_iff_bijective (f : A ⟶ B) : IsIso f ↔ Function.Bijective (fn f) := by
  constructor
  · intro h
    exact (Et.isIso_iff_bijective ((forgetAct X G).map f)).1 inferInstance
  · intro h
    let e := (isLocalHomeomorph_fn f).toHomeomorphOfBijective h
    have he : ∀ y, fn f (e.symm y) = y := fun y => e.apply_symm_apply y
    refine ⟨homMk e.symm e.symm.continuous (fun y => ?_) (fun g y => h.1 ?_), ?_, ?_⟩
    · rw [← p_fn f, he]
    · rw [he, fn_smul, he]
    · exact hom_ext fun x => e.symm_apply_apply x
    · exact hom_ext fun x => e.apply_symm_apply x

instance : (forgetAct X G).ReflectsIsomorphisms where
  reflects f h := (isIso_iff_bijective f).2
    ((Et.isIso_iff_bijective ((forgetAct X G).map f)).1 h)

/-! ## The free action -/

section Free

variable [ContinuousConstSMul G X]

/-- The disjoint sum of copies of `T` indexed by `G`, that is `G × T` with `G` discrete. -/
def FreeTot (G T : Type u) : Type u := Σ _ : G, T

instance (G T : Type u) [TopologicalSpace T] : TopologicalSpace (FreeTot G T) :=
  inferInstanceAs (TopologicalSpace (Σ _ : G, T))

/-- `G` acts on `G × T` by left translations of the first factor. -/
instance (T : Type u) : MulAction G (FreeTot G T) where
  smul g x := ⟨g * x.1, x.2⟩
  one_smul _ := Sigma.ext (one_mul _) HEq.rfl
  mul_smul _ _ _ := Sigma.ext (mul_assoc _ _ _) HEq.rfl

/-- `G × E`, with `G` acting on the first factor, over `X` by `(g, e) ↦ g • p e`. -/
def freeObj (G : Type u) [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (E : Et (TopCat.of X)) : EquivEtale X G where
  E := FreeTot G E.Tot
  p x := x.1 • E.proj x.2
  etale := sigma_isLocalHomeomorph (fun (g : G) (e : E.Tot) => (g • E.proj e : X)) fun g =>
    (Homeomorph.smul (α := X) g).isLocalHomeomorph.comp E.isLocalHomeomorph
  cont g := continuous_sigma fun h => continuous_sigmaMk (σ := fun _ : G => E.Tot) (i := g * h)
  equivariant _ _ := mul_smul _ _ _

/-- Equivariant maps `G × E → B` over `X` are maps `E → B` over `X`. -/
def freeEquiv (E : Et (TopCat.of X)) (B : EquivEtale X G) :
    (freeObj G E ⟶ B) ≃ (E ⟶ (forgetAct X G).obj B) where
  toFun h := Et.homMk (E' := (forgetAct X G).obj B)
    (fun e => fn h (⟨1, e⟩ : FreeTot G E.Tot))
    ((continuous_fn h).comp (continuous_sigmaMk (σ := fun _ : G => E.Tot)))
    fun e => (p_fn h _).trans (one_smul G (E.proj e : X))
  invFun k := homMk (A := freeObj G E)
    (fun x : FreeTot G E.Tot =>
      let f : E.Tot → B.E := Et.fn k
      x.1 • f x.2)
    (continuous_sigma fun g => (B.cont g).comp (Et.continuous_fn k))
    (fun x => (B.equivariant _ _).trans (congrArg (x.1 • ·) (Et.proj_fn k x.2)))
    fun _ _ => mul_smul (β := B.E) _ _ _
  left_inv h := hom_ext (A := freeObj G E) fun (x : FreeTot G E.Tot) =>
    (fn_smul h x.1 (⟨1, x.2⟩ : FreeTot G E.Tot)).symm.trans
      (congrArg (fn h) (Sigma.ext (mul_one _) HEq.rfl))
  right_inv k := Et.hom_ext fun e => one_smul (α := B.E) G (Et.fn k e)

/-- The functor `E ↦ G × E` from `Top(X)` to `Top(X, G)`. -/
def freeAct (X : Type u) [TopologicalSpace X] (G : Type u) [Group G] [MulAction G X]
    [ContinuousConstSMul G X] : Et (TopCat.of X) ⥤ EquivEtale X G :=
  Adjunction.leftAdjointOfEquiv (G := forgetAct X G) (F_obj := freeObj G) freeEquiv
    fun _ _ _ _ _ => rfl

/-- `E ↦ G × E` is left adjoint to the functor forgetting the action. -/
def freeAdj (X : Type u) [TopologicalSpace X] (G : Type u) [Group G] [MulAction G X]
    [ContinuousConstSMul G X] : freeAct X G ⊣ forgetAct X G :=
  Adjunction.adjunctionOfEquivLeft _ _

end Free

/-! ## Colimits -/

section Colimits

/-- The disjoint sum of a family of equivariant étale spaces. -/
def sigmaObj {ι : Type u} (A : ι → EquivEtale X G) : EquivEtale X G where
  E := Σ i, (A i).E
  p x := (A x.1).p x.2
  etale := sigma_isLocalHomeomorph (fun i => (A i).p) fun i => (A i).etale
  cont g := continuous_sigma fun i =>
    (continuous_sigmaMk (σ := fun i => (A i).E)).comp ((A i).cont g)
  equivariant g x := (A x.1).equivariant g x.2

/-- The inclusion of a term in the disjoint sum. -/
def sigmaι {ι : Type u} (A : ι → EquivEtale X G) (i : ι) : A i ⟶ sigmaObj A :=
  homMk (B := sigmaObj A) (Sigma.mk (β := fun i => (A i).E) i)
    (continuous_sigmaMk (σ := fun i => (A i).E)) (fun _ => rfl) fun _ _ => rfl

/-- The disjoint sum is the coproduct. -/
def sigmaColimit {ι : Type u} (A : ι → EquivEtale X G) :
    IsColimit (Cofan.mk (sigmaObj A) (sigmaι A)) :=
  Cofan.IsColimit.mk _ (fun s => homMk (A := sigmaObj A) (B := s.pt)
      (fun x : Σ i, (A i).E => fn (s.inj x.1) x.2)
      (continuous_sigma fun i => continuous_fn (s.inj i))
      (fun x => p_fn (s.inj x.1) x.2) fun g x => fn_smul (s.inj x.1) g x.2)
    (fun _ _ => rfl)
    fun s m h => hom_ext (A := sigmaObj A) (B := s.pt) (by
      rintro ⟨i, e⟩
      exact congrArg (fun k : A i ⟶ s.pt => fn k e) (h i))

variable (a b : A ⟶ B)

/-- The quotient of `B.E` by the relation generated by `a(e) ~ b(e)`. -/
abbrev QuotTot : Type u := Quot (Function.Coequalizer.Rel (fn a) (fn b))

instance : MulAction G (QuotTot a b) where
  smul g := Quot.map (g • ·) (by
    rintro _ _ ⟨e⟩
    rw [← fn_smul, ← fn_smul]
    exact .intro _)
  one_smul := by rintro ⟨x⟩; exact congrArg (Quot.mk _) (one_smul G x)
  mul_smul := by rintro g h ⟨x⟩; exact congrArg (Quot.mk _) (mul_smul g h x)

/-- The quotient of an equivariant étale space by the relation generated by `a(e) ~ b(e)`. -/
def quotObj : EquivEtale X G where
  E := QuotTot a b
  p := Quot.lift B.p (by rintro _ _ ⟨e⟩; exact (p_fn a e).trans (p_fn b e).symm)
  etale := quot_isLocalHomeomorph B.p B.etale (fn a) (fn b) (continuous_fn a) (continuous_fn b)
    (isLocalHomeomorph_fn a).isOpenMap (isLocalHomeomorph_fn b).isOpenMap
    fun e => (p_fn a e).trans (p_fn b e).symm
  cont g := continuous_quot_lift _ (continuous_quot_mk.comp (B.cont g))
  equivariant g := by rintro ⟨x⟩; exact B.equivariant g x

/-- The projection on the quotient. -/
def quotπ : B ⟶ quotObj a b :=
  homMk (B := quotObj a b) (Quot.mk (Function.Coequalizer.Rel (fn a) (fn b)))
    continuous_quot_mk (fun _ => rfl) fun _ _ => rfl

lemma quotπ_condition : a ≫ quotπ a b = b ≫ quotπ a b :=
  hom_ext (B := quotObj a b) fun e => Quot.sound (Function.Coequalizer.Rel.intro e)

/-- The quotient is the coequalizer. -/
def quotColimit : IsColimit (Cofork.ofπ (quotπ a b) (quotπ_condition a b)) :=
  Cofork.IsColimit.mk _ (fun s => homMk (A := quotObj a b) (B := s.pt)
      (Quot.lift (fn s.π) (by
        rintro _ _ ⟨e⟩
        exact congrArg (fun k : A ⟶ s.pt => fn k e) s.condition))
      (continuous_quot_lift _ (continuous_fn s.π))
      (by rintro ⟨x⟩; exact p_fn s.π x) (by rintro g ⟨x⟩; exact fn_smul s.π g x))
    (fun _ => rfl)
    fun s m h => hom_ext (A := quotObj a b) (B := s.pt) (by
      rintro ⟨x⟩
      exact congrArg (fun k : B ⟶ s.pt => fn k x) h)

instance hasCoproducts : HasCoproducts.{u} (EquivEtale X G) :=
  hasCoproducts_of_colimit_cofans _ fun A => sigmaColimit A

instance hasCoequalizers : HasCoequalizers (EquivEtale X G) :=
  have (A B : EquivEtale X G) (a b : A ⟶ B) : HasColimit (parallelPair a b) :=
    ⟨⟨_, quotColimit a b⟩⟩
  hasCoequalizers_of_hasColimit_parallelPair _

instance hasColimits : HasColimitsOfSize.{u, u} (EquivEtale X G) :=
  has_colimits_of_hasCoequalizers_and_coproducts

instance preservesCoproducts (ι : Type u) :
    PreservesColimitsOfShape (Discrete ι) (forgetAct X G) :=
  have (A : ι → EquivEtale X G) : PreservesColimit (Discrete.functor A) (forgetAct X G) :=
    preservesColimit_of_preserves_colimit_cocone (sigmaColimit A)
      ((isColimitMapCoconeCofanMkEquiv (forgetAct X G) A (sigmaι A)).symm
        (sigmaIsColimitEt fun i => (forgetAct X G).obj (A i)))
  preservesColimitsOfShape_of_discrete _

instance preservesCoequalizers :
    PreservesColimitsOfShape WalkingParallelPair (forgetAct X G) where
  preservesColimit {K} := by
    have : PreservesColimit (parallelPair (K.map WalkingParallelPairHom.left)
        (K.map WalkingParallelPairHom.right)) (forgetAct X G) :=
      preservesColimit_of_preserves_colimit_cocone (quotColimit _ _)
        ((isColimitMapCoconeCoforkEquiv (forgetAct X G) (quotπ_condition _ _)).symm
          (quotIsColimitEt _ _))
    exact preservesColimit_of_iso_diagram _ (diagramIsoParallelPair K).symm

/-- Forgetting the action of `G` commutes with small colimits. -/
instance preservesColimits_forgetAct :
    PreservesColimitsOfSize.{u, u} (forgetAct X G) :=
  preservesColimits_of_preservesCoequalizers_and_coproducts _

end Colimits

/-! ## Limits and Giraud's axioms -/

section Giraud

variable [ContinuousConstSMul G X]

/-- The equivariant étale spaces are the algebras of the monad `E ↦ G × E` on `Top(X)`. -/
@[instance_reducible]
def monadicForgetAct : MonadicRightAdjoint (forgetAct X G) :=
  have : (forgetAct X G).IsRightAdjoint := (freeAdj X G).isRightAdjoint
  have : Monad.PreservesColimitOfIsReflexivePair (forgetAct X G) := ⟨fun _ _ _ => inferInstance⟩
  Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms (freeAdj X G)

instance hasLimits_et : HasLimitsOfSize.{u, u} (Et (TopCat.of X)) :=
  ⟨fun _ _ => Adjunction.hasLimitsOfShape_of_equivalence (etaleEquivSheaf (TopCat.of X)).functor⟩

instance hasLimits : HasLimitsOfSize.{u, u} (EquivEtale X G) :=
  have := monadicForgetAct (X := X) (G := G)
  have := monadicCreatesLimits (forgetAct X G)
  hasLimits_of_hasLimits_createsLimits (forgetAct X G)

/-- URU5jgTvjhU-36307 (10:05:07) [prop] In `Sh(X, G)`, limits are computed in `Sh(X)`: forgetting
the action of `G` commutes with small limits. (With small colimits as well:
`preservesColimits_forgetAct`. For the internal `Hom` and the power objects, see
`Buffalo.Topology.EquivariantHom`.) -/
@[buffalo "URU5jgTvjhU-36307"]
instance preservesLimits_forgetAct : PreservesLimitsOfSize.{u, u} (forgetAct X G) :=
  (freeAdj X G).rightAdjoint_preservesLimits

/-- Giraud's axioms are inherited by a category `D` with a faithful conservative functor
`F : D → E` to a topos commuting with small colimits and having a left adjoint, if `D` has finite
limits and small colimits. -/
theorem isGiraudTopos_of_conservative {D : Type*} [Category.{u} D] {E : Type*} [Category.{u} E]
    [HasFiniteLimits D] [HasColimitsOfSize.{u, u} D] {F : D ⥤ E} {L : E ⥤ D} (adj : L ⊣ F)
    [F.Faithful] [F.ReflectsIsomorphisms] [PreservesColimitsOfSize.{u, u} F]
    [PreservesColimitsOfShape WalkingParallelPair F] [HasCoequalizers D]
    (hE : IsGiraudTopos E) : IsGiraudTopos D := by
  rw [isGiraudTopos_iff] at hE ⊢
  have := hE.finiteLimits
  have hcop := hE.coproducts
  have : PreservesLimitsOfShape WalkingCospan F :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  have : PreservesLimitsOfShape WalkingParallelPair F :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  have : ReflectsColimitsOfSize.{u, u} F := reflectsColimits_of_reflectsIsomorphisms
  have : ReflectsColimitsOfShape WalkingParallelPair F :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  have : ReflectsLimitsOfShape WalkingCospan F :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  have huc : ∀ {ι : Type u} {Xs : ι → D} (c : Cofan Xs), IsColimit c →
      IsColimit (Cofan.mk (F.obj c.pt) fun i => F.map (c.inj i)) := fun {ι Xs} c hc =>
    isColimitCofanMkObjOfIsColimit F _ _ hc
  refine ⟨inferInstance, ⟨fun ι => inferInstance⟩, fun {ι Xs} c hc => ?_,
    fun {ι Xs} c hc i => ?_, fun {ι Xs} c hc i j hij P a b hab => ?_,
    fun {R Y} r₁ r₂ hr => ?_, ?_⟩
  · exact IsUniversalColimit.of_mapCocone F (universal_transport
      (F := Discrete.functor Xs ⋙ F) (G := Discrete.functor fun i => F.obj (Xs i))
      (Discrete.natIso fun _ => Iso.refl _) (hE.universal_coproduct _ (huc c hc))
      (isColimitOfPreserves F hc))
  · have : Mono (F.map (c.inj i)) := hE.mono_inj _ (huc c hc) i
    exact F.mono_of_mono_map this
  · obtain ⟨hI⟩ := hE.disjoint _ (huc c hc) i j hij (F.map a) (F.map b)
      (by
        change F.map a ≫ F.map _ = F.map b ≫ F.map _
        rw [← F.map_comp, ← F.map_comp, hab])
    have : HasInitial D := inferInstance
    have h0 : IsInitial (F.obj (⊥_ D)) := initialIsInitial.isInitialObj F
    have h1 : IsIso (F.map (initial.to P)) := by
      have : F.map (initial.to P) = (h0.uniqueUpToIso hI).hom := h0.hom_ext _ _
      rw [this]
      infer_instance
    have h2 : IsIso (initial.to P) := isIso_of_reflects_iso _ F
    exact ⟨initialIsInitial.ofIso (asIso (initial.to P))⟩
  · have hr' : IsEquivRel (F.map r₁) (F.map r₂) := isEquivRel_map adj hr
    have hd := coequalizerIsCoequalizer r₁ r₂
    have hd' := isColimitCoforkMapOfIsColimit F (coequalizer.condition r₁ r₂) hd
    obtain ⟨hp, hu⟩ := hE.quotient_all hr' hd'
    refine ⟨_, ⟨hd⟩, IsPullback.of_map F (coequalizer.condition r₁ r₂) hp, ?_⟩
    exact IsUniversalColimit.of_mapCocone F
      (universal_transport (diagramIsoParallelPair _) hu (isColimitOfPreserves F hd))
  · obtain ⟨ι, K, hK⟩ := hE.generator
    refine ⟨ι, fun i => L.obj (K i), fun {A B} f g h => F.map_injective ?_⟩
    refine hK _ _ fun i a => (adj.homEquiv _ _).symm.injective ?_
    have := h i ((adj.homEquiv _ _).symm a)
    rwa [← Adjunction.homEquiv_naturality_right_symm,
      ← Adjunction.homEquiv_naturality_right_symm] at this

/-- The étale spaces over `X` form a topos. -/
theorem et_isGiraudTopos (X : TopCat.{u}) : IsGiraudTopos (Et X) :=
  isGiraudTopos_of_equivalence (etaleEquivSheaf X).symm (sheaf_isGiraudTopos _)

/-- URU5jgTvjhU-33505 (9:18:25) [prop] For a discrete group `G` acting by homeomorphisms on `X`,
the category `Sh(X, G)` of the étale spaces over `X` with a compatible action of `G` is a topos: it
satisfies Giraud's axioms. -/
@[buffalo "URU5jgTvjhU-33505"]
theorem equivariant_isGiraudTopos : IsGiraudTopos (EquivEtale X G) :=
  isGiraudTopos_of_conservative (freeAdj X G) (et_isGiraudTopos (TopCat.of X))

end Giraud

end

end Buffalo.Topos.Equivariant
