/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.LocallyConstantCoverings
import Grothendieck.Attr

/-!
# Buffalo, topos theory: subobjects of an étale space and constant sheaves

## Main results

* `subobjectEquivOpens`: the subobjects of an étale space `E` over `X` are the open subsets of `E`;
* `classifierSections`: the sections over `U` of the subobject classifier `Ω = 𝓟(e)` of `Sh(X)`
  are the open subsets of `U`;
* `subobjectOverEquiv`: the subobjects of an object of `C/X'` are the same in `C/X'` and in `C`;
* `constSheafIsoLocConst`: the sections of the constant sheaf `I_X` over `U` are the locally
  constant maps `U → I`;
* `jShriekAdj`, `jShriekIso`, `jShriek_stalk_isEmpty`: the functor `j_!` on the sheaves of sets.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

universe v₁ u₁ u

namespace Buffalo.Topos.Etale

open Buffalo.Topos Buffalo.Topos.Part01 Buffalo.Topos.Part02 Buffalo.Topos.Torsor

variable {X : TopCat.{u}}

/-! ### Subobjects of an étale space -/

section Subobjects

instance (x : X) : PreservesFiniteLimits (Equivariant.fibreEt x) := by
  have : PreservesFiniteLimits (secFunctor X) :=
    ⟨fun _ _ _ => (etaleEquivSheaf X).symm.toAdjunction.rightAdjoint_preservesLimits
      |>.preservesLimitsOfShape⟩
  have : PreservesFiniteLimits (secFunctor X ⋙ stalkAt X x) := comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (Equivariant.fibreEtIsoStalk x)

/-- A morphism of étale spaces is a monomorphism if and only if it is injective. -/
lemma mono_iff_injective_fn {E E' : Et X} (f : E ⟶ E') :
    Mono f ↔ Function.Injective (Et.fn f) := by
  refine ⟨fun hf a b hab => ?_, fun hf => ⟨fun a b hab => Et.hom_ext fun e =>
    hf (congrArg (fun k => Et.fn k e) hab)⟩⟩
  have hp : E.proj a = E.proj b :=
    (Et.proj_fn f a).symm.trans ((congrArg E'.proj hab).trans (Et.proj_fn f b))
  have h1 : Mono ((Equivariant.fibreEt (E.proj b)).map f) := by
    infer_instance
  have h2 := (mono_iff_injective _).1 h1 (a₁ := ⟨a, hp⟩) (a₂ := ⟨b, rfl⟩) (Subtype.ext hab)
  exact congrArg Subtype.val h2

/-- An open subset `W` of the étale space `E`, as an étale space over `X`. -/
def openIn (E : Et X) (W : Opens E.Tot) : Et X :=
  Et.mk (fun w : W => E.proj w.val)
    (E.isLocalHomeomorph.comp W.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)

/-- The inclusion of an open subset of `E`. -/
def openIncl (E : Et X) (W : Opens E.Tot) : openIn E W ⟶ E :=
  Et.homMk (E := openIn E W) (E' := E) (fun w => Subtype.val w) continuous_subtypeVal fun _ => rfl

instance (E : Et X) (W : Opens E.Tot) : Mono (openIncl E W) :=
  (mono_iff_injective_fn _).2 Subtype.val_injective

/-- The image of a morphism of étale spaces is open. -/
def imageOpen {E E' : Et X} (f : E ⟶ E') : Opens E'.Tot :=
  ⟨Set.range (Et.fn f), (Et.isLocalHomeomorph_fn f).isOpenMap.isOpen_range⟩

/-- A morphism `f` whose image is contained in that of a monomorphism `g` factors through `g`. -/
lemma exists_factor {E E' E'' : Et X} (f : E ⟶ E'') (g : E' ⟶ E'') [Mono g]
    (h : imageOpen f ≤ imageOpen g) : ∃ k : E ⟶ E', k ≫ g = f := by
  have hg : Topology.IsOpenEmbedding (Et.fn g) :=
    (Et.isLocalHomeomorph_fn g).isOpenEmbedding_of_injective ((mono_iff_injective_fn g).1 ‹_›)
  let e := hg.toIsEmbedding.toHomeomorph
  let k : E.Tot → E'.Tot := fun z => e.symm ⟨Et.fn f z, h ⟨z, rfl⟩⟩
  have hk (z : E.Tot) : Et.fn g (k z) = Et.fn f z := congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨Et.homMk k (e.symm.continuous.comp ((Et.continuous_fn f).subtype_mk _)) fun z => ?_,
    Et.hom_ext hk⟩
  rw [← Et.proj_fn g, hk, Et.proj_fn f]

lemma imageOpen_comp_le {E E' E'' : Et X} (k : E ⟶ E') (g : E' ⟶ E'') :
    imageOpen (k ≫ g) ≤ imageOpen g := by
  rintro _ ⟨z, rfl⟩
  exact ⟨Et.fn k z, rfl⟩

/-- The subobjects of an étale space `E` over `X` are the open subsets of `E`. -/
def subobjectEquivOpens (E : Et X) : Subobject E ≃o Opens E.Tot :=
  RelIso.ofSurjective
    { toFun S := imageOpen S.arrow
      inj' S T h := by
        obtain ⟨k, hk⟩ := exists_factor S.arrow T.arrow h.le
        obtain ⟨l, hl⟩ := exists_factor T.arrow S.arrow h.ge
        exact le_antisymm (Subobject.le_of_comm k hk) (Subobject.le_of_comm l hl)
      map_rel_iff' {S T} := by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨k, hk⟩ := exists_factor S.arrow T.arrow h
          exact Subobject.le_of_comm k hk
        · have := imageOpen_comp_le (Subobject.ofLE S T h) T.arrow
          rwa [Subobject.ofLE_arrow] at this }
    fun W => ⟨Subobject.mk (openIncl E W), by
      have h1 : imageOpen (openIncl E W) = W := by
        ext z
        exact ⟨by rintro ⟨w, rfl⟩; exact w.property, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
      refine le_antisymm ?_ ?_
      · have := imageOpen_comp_le (Subobject.underlyingIso (openIncl E W)).hom (openIncl E W)
        rw [Subobject.underlyingIso_hom_comp_eq_mk] at this
        exact this.trans h1.le
      · have := imageOpen_comp_le (Subobject.underlyingIso (openIncl E W)).inv
          (Subobject.mk (openIncl E W)).arrow
        rw [Subobject.underlyingIso_arrow] at this
        exact h1.ge.trans this⟩

/-- The sheaf represented by an open set `U` is the sheaf of sections of `U → X`. -/
def opensSheafIso (U : Opens X) : opensSheaf U ≅ (secFunctor X).obj (opEt U) :=
  have h (V : (Opens X)ᵒᵖ) (s : Sec (opEt U).obj V.unop) : V.unop ≤ U := fun x hx => by
    have h1 : Subtype.val (Sec.val s x hx : U) = x := Sec.proj_val s x hx
    rw [← h1]
    exact Subtype.property (Sec.val s x hx : U)
  have hs (V : (Opens X)ᵒᵖ) : Subsingleton (Sec (opEt U).obj V.unop) :=
    ⟨fun s t => Sec.ext fun x hx => Subtype.ext
      ((Sec.proj_val s x hx).trans (Sec.proj_val t x hx).symm)⟩
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents (fun V =>
    { hom := ↾fun i => Sec.mk (E := (opEt U).obj) (fun x => (⟨x.val, leOfHom i x.property⟩ : U))
        (continuous_subtypeVal.subtype_mk _) fun _ => rfl
      inv := ↾fun s => homOfLE (h V s)
      hom_inv_id := by ext i; exact Subsingleton.elim (α := (V.unop ⟶ U)) _ i
      inv_hom_id := by ext; exact (hs V).elim _ _ }) fun {V W} i => by
        ext; exact (hs W).elim _ _)

/-- URU5jgTvjhU-23881 (6:38:01) [prop] The sections over `U` of the subobject classifier
`Ω = 𝓟(e)` of `Sh(X)` are the open subsets of `U`: they are the subobjects of the sheaf
represented by `U`. -/
@[buffalo "URU5jgTvjhU-23881"]
def classifierSections (𝒞 : Subobject.Classifier (TopCat.Sheaf (Type u) X)) (U : Opens X) :
    𝒞.Ω.obj.obj (op U) ≃ Opens U :=
  (opensSheaf_hom U 𝒞.Ω).symm.trans <| (classifier_homEquiv 𝒞 (opensSheaf U)).trans <|
    (Subobject.mapIsoToOrderIso (opensSheafIso U)).toEquiv.trans <|
    ((Subobject.lowerEquivalence (MonoOver.congr (opEt U)
      (etaleEquivSheaf X))).toOrderIso.symm.trans (subobjectEquivOpens (opEt U))).toEquiv

/-- URU5jgTvjhU-23684 (6:34:44) [prop] The subobjects of an object `Y` of `C/X'` are the same in
`C/X'` and in `C`. -/
@[buffalo "URU5jgTvjhU-23684"]
def subobjectOverEquiv {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] {X' : C} (Y : Over X') :
    Subobject Y ≃o Subobject Y.left :=
  (Subobject.lowerEquivalence (MonoOver.slice (f := Y)
    (fun g => inferInstanceAs (Mono g.arrow.left))
    fun g =>
      have : Mono ((Over.iteratedSliceEquiv Y).inverse.obj
          ((MonoOver.forget Y.left).obj g)).hom.left :=
        inferInstanceAs (Mono g.arrow)
      Over.mono_of_mono_left _)).toOrderIso

end Subobjects

/-! ### Constant sheaves -/

section Constant

variable (I : Type u)

/-- The local predicate « locally constant » on the maps to `I`. -/
def locConstPredicate : TopCat.LocalPredicate fun _ : X => I where
  pred f := IsLocallyConstant f
  res i f h := h.comp_continuous (continuous_inclusion (leOfHom i))
  locality {U} f w := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨V, hxV, i, hV⟩ := w x
    obtain ⟨W, hW, hxW, h⟩ := (IsLocallyConstant.iff_exists_open _).1 hV ⟨x, hxV⟩
    refine ⟨Set.inclusion (leOfHom i) '' W,
      (Opens.isOpenEmbedding_of_le (leOfHom i)).isOpenMap _ hW,
      ⟨_, hxW, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy

variable (X) in
/-- The sheaf of the locally constant maps to `I`. -/
def locConstSheaf : TopCat.Sheaf (Type u) X := TopCat.subsheafToTypes (locConstPredicate I)

variable (X) in
/-- The arrow which sends `i ∈ I` to the constant maps with value `i`. -/
def constToLocConst : (Functor.const (Opens X)ᵒᵖ).obj I ⟶ (locConstSheaf X I).obj where
  app _ := ↾fun i => ⟨fun _ => i, IsLocallyConstant.const i⟩

/-- URU5jgTvjhU-26457 (7:20:57) [prop] The constant sheaf `I_X` is the sheaf of the locally constant
maps to `I`: its sections over `U` are the locally constant maps `U → I`. -/
@[buffalo "URU5jgTvjhU-26457"]
def constSheafIsoLocConst : constSheaf (X := X) I ≅ locConstSheaf X I :=
  have h1 : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (constToLocConst X I) :=
    ⟨fun {U} i j h x hx => ⟨U.unop, 𝟙 _, by
      exact congrFun (congrArg Subtype.val h) ⟨x, hx⟩, hx⟩⟩
  have h2 : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) (constToLocConst X I) :=
    ⟨fun {U} s x hx => by
      obtain ⟨W, hW, hxW, h⟩ := (IsLocallyConstant.iff_exists_open _).1 s.property ⟨x, hx⟩
      refine ⟨⟨Subtype.val '' W, U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hW⟩,
        homOfLE (by rintro _ ⟨y, -, rfl⟩; exact y.property), ⟨s.val ⟨x, hx⟩, ?_⟩, ⟨_, hxW, rfl⟩⟩
      refine Subtype.ext (funext ?_)
      rintro ⟨_, y, hy, rfl⟩
      exact (h y hy).symm⟩
  have h3 : IsIso ((presheafToSheaf (Opens.grothendieckTopology X) (Type u)).map
      (constToLocConst X I)) :=
    ((Opens.grothendieckTopology X).W_iff _).1
      (((Opens.grothendieckTopology X).W_iff_isLocallyBijective _).2 ⟨h1, h2⟩)
  asIso ((presheafToSheaf (Opens.grothendieckTopology X) (Type u)).map (constToLocConst X I)) ≪≫
    asIso ((sheafificationAdjunction (Opens.grothendieckTopology X) (Type u)).counit.app
      (locConstSheaf X I))

end Constant

/-! ### The functor `j_!` on the sheaves of sets -/

section JShriek

variable (U : Opens X)

/-- The functor `j_! : Sh(U) → Sh(X)` on the sheaves of sets, for `U` an open subset of `X`: a sheaf
on `U` is seen as an étale space over `U`, hence as an étale space over `X`. -/
def jShriek : TopCat.Sheaf (Type u) (totTop (opEt U)) ⥤ TopCat.Sheaf (Type u) X :=
  (sheafOverEquiv (opEt U)).functor ⋙ Over.forget _

/-- PqCQM3Pcl6Q-14059 (3:54:19) [prop] For the inclusion `j` of an open subset `U` of `X`, the
functor `j_!` on the sheaves of sets is left adjoint to `j^*`. -/
@[buffalo "PqCQM3Pcl6Q-14059"]
def jShriekAdj : jShriek U ⊣ TopCat.Sheaf.pullback (Type u) (projTop (opEt U)) :=
  sheafOverForgetAdj (opEt U)

/-- PqCQM3Pcl6Q-14059 (3:54:19) [prop] The inverse image `j^*` by the inclusion of an open subset
commutes with products, and with all limits. -/
@[buffalo "PqCQM3Pcl6Q-14059"]
theorem pullback_open_preservesLimits :
    PreservesLimitsOfSize.{u, u} (TopCat.Sheaf.pullback (Type u) (projTop (opEt U))) :=
  (jShriekAdj U).rightAdjoint_preservesLimits

/-- PqCQM3Pcl6Q-14059 (3:54:19) [prop] The functor `j_!` sends the sheaf of sections of an étale
space `Z` over `U` to the sheaf of sections of `Z`, seen over `X`. -/
@[buffalo "PqCQM3Pcl6Q-14059"]
def jShriekIso (Z : Et (totTop (opEt U))) :
    (jShriek U).obj ((secFunctor _).obj Z) ≅ (secFunctor X).obj (compEt (opEt U) Z) :=
  (sliceFunctor (opEt U) ⋙ Over.forget _ ⋙ secFunctor X).mapIso
    ((etaleEquivSheaf (totTop (opEt U))).unitIso.app Z).symm

/-- PqCQM3Pcl6Q-14059 (3:54:19) [prop] The stalks of `j_! F` at the points which are not in `U`
are empty. -/
@[buffalo "PqCQM3Pcl6Q-14059"]
theorem jShriek_stalk_isEmpty (F : TopCat.Sheaf (Type u) (totTop (opEt U))) {x : X} (hx : x ∉ U) :
    IsEmpty ((stalkAt X x).obj ((jShriek U).obj F)) := by
  let Z := (etaleEquivSheaf (totTop (opEt U))).inverse.obj F
  let e : (stalkAt X x).obj ((jShriek U).obj F) ≅
      (Equivariant.fibreEt x).obj (compEt (opEt U) Z) :=
    (stalkAt X x).mapIso ((jShriek U).mapIso
      ((etaleEquivSheaf (totTop (opEt U))).counitIso.app F).symm ≪≫ jShriekIso U Z) ≪≫
      (Equivariant.fibreEtIsoStalk x).app _
  refine ⟨fun z => ?_⟩
  obtain ⟨w, hw⟩ := e.hom z
  exact hx (hw ▸ Subtype.property (Z.proj w : U))

end JShriek

end Buffalo.Topos.Etale
