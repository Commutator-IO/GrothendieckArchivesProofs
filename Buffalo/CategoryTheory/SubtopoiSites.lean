/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.ToposTheoreticBridges.Subtopos
public import Buffalo.CategoryTheory.ToposPart06c
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Mathlib.Topology.Sheaves.Functors
import Grothendieck.Attr

/-!
# Buffalo, topos theory: subtopoi and localization

A subtopos of a category `E` is a strictly full subcategory whose inclusion has a left exact left
adjoint (`LeanPool.ToposTheoreticBridges.Subtopos`). We deduce from the theorems of lean-pool on the
subtopoi of `Sh(C, J)` the classification of the subtopoi of `Ĉ`, and we prove that `Sh(C, J)` has,
for every class `Σ` of arrows, a largest subtopos whose inverse image functor inverts `Σ`, through
which factor all the morphisms of topoi whose inverse image functors invert `Σ`. We also prove the
characterization by inverse images of the morphisms with values in a subtopos, and that a
continuous map induces an embedding of topoi if and only if it is inducing. Entries ORG14LNb5gE-997,
-1382, -1124, -1320 and -1059 of `docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 0:10:03–0:23:02
* [SGA 4], exposé IV, 9
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor TopologicalSpace

namespace Buffalo.Topos.Envelope

open Buffalo.Topos.Part03 Buffalo.Topos.Part06 LeanPool.ToposTheoreticBridges

noncomputable section

/-! ## Classification of the subtopoi -/

section Classification

variable {C : Type u} [SmallCategory C]

theorem isSheaf_bot (F : Cᵒᵖ ⥤ Type u) : Presheaf.IsSheaf (⊥ : GrothendieckTopology C) F := by
  rw [isSheaf_iff_isSheaf_of_type]
  exact Presieve.isSheaf_bot

/-- For the coarsest topology, all presheaves are sheaves. -/
def sheafBotEquiv : Sheaf (⊥ : GrothendieckTopology C) (Type u) ≌ (Cᵒᵖ ⥤ Type u) where
  functor := sheafToPresheaf _ _
  inverse := ObjectProperty.lift _ (𝟭 _) isSheaf_bot
  unitIso := Iso.refl _
  counitIso := Iso.refl _

theorem exists_isSheaf_iff_of_subtopos (S : Subtopos (Cᵒᵖ ⥤ Type u)) :
    ∃ J : GrothendieckTopology C, ∀ F, S.prop F ↔ Presheaf.IsSheaf J F := by
  obtain ⟨L, ⟨adj⟩, _⟩ := S.exists_leftAdjoint
  have := S.isClosedUnderIsomorphisms
  let e := sheafBotEquiv (C := C)
  let T : Subtopos (Sheaf (⊥ : GrothendieckTopology C) (Type u)) :=
    Subtopos.ofFullyFaithful (S.prop.ι ⋙ e.inverse) (e.toAdjunction.comp adj)
  refine ⟨(OrderDual.ofDual ((subtoposOrderIso ⊥).symm T)).val, fun F => ?_⟩
  have h := subtoposOrderIso_apply_prop_iff ((subtoposOrderIso ⊥).symm T) (e.inverse.obj F)
  rw [OrderIso.apply_symm_apply] at h
  refine Iff.trans ?_ h
  constructor
  · intro hF
    exact ⟨⟨F, hF⟩, ⟨Iso.refl _⟩⟩
  · rintro ⟨G, ⟨i⟩⟩
    exact S.prop.prop_of_iso (e.functor.mapIso i) G.property

variable (C) in
/-- ORG14LNb5gE-997 (0:16:37) [prop] For a small category `C`, the topologies `J` on `C` correspond
bijectively, by `J ↦ Sh(C, J)`, to the subtopoi of `Ĉ`; a finer topology has fewer sheaves. -/
@[buffalo "ORG14LNb5gE-997"]
def topologyOrderIso : (GrothendieckTopology C)ᵒᵈ ≃o Subtopos (Cᵒᵖ ⥤ Type u) :=
  have key (J J' : GrothendieckTopology C) : LeanPool.ToposTheoreticBridges.sheafSubtopos J ≤
      LeanPool.ToposTheoreticBridges.sheafSubtopos J' ↔ J' ≤ J := by
    rw [Subtopos.le_iff, le_iff_forall_isSheaf (J := ⊥) bot_le]
    simp only [sheafSubtopos_prop_iff]
    exact ⟨fun h F => h F.obj, fun h F => h ⟨F, isSheaf_bot F⟩⟩
  { toEquiv := Equiv.ofBijective
      (fun J => LeanPool.ToposTheoreticBridges.sheafSubtopos (OrderDual.ofDual J))
      ⟨fun J J' h => le_antisymm ((key _ _).1 h.le) ((key _ _).1 h.ge), fun S => by
        obtain ⟨J, hJ⟩ := exists_isSheaf_iff_of_subtopos S
        exact ⟨OrderDual.toDual J, Subtopos.ext (funext fun F => propext
          ((sheafSubtopos_prop_iff _ F).trans (hJ F).symm))⟩⟩
    map_rel_iff' := fun {J J'} => key _ _ }

theorem topologyOrderIso_prop_iff (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type u) :
    (topologyOrderIso C (OrderDual.toDual J)).prop F ↔ Presheaf.IsSheaf J F :=
  sheafSubtopos_prop_iff J F

/-- ORG14LNb5gE-1382 (0:23:02) [prop] The subtopoi of `Sh(C, J)` correspond to the topologies on `C`
finer than `J`, by `J' ↦ Sh(C, J')` (a theorem of lean-pool). The second clause of the entry, on
the theories, is the dictionary between a topos and the theory it represents. -/
@[buffalo "ORG14LNb5gE-1382"]
def finerTopologyOrderIso (J : GrothendieckTopology C) :
    (Set.Ici J)ᵒᵈ ≃o Subtopos (Sheaf J (Type u)) :=
  subtoposOrderIso J

end Classification

/-! ## Factorization through a subtopos -/

section Factor

variable {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E'] {F : Type u₃}
  [Category.{v₃} F]

/-- ORG14LNb5gE-1124 (0:18:44) [prop] A morphism `f : F → E` factors through a subtopos
`i : E' → E` if and only if its direct image takes its values in `E'`, if and only if its inverse
image factors through the localization `i^* : E ⥤ E'`, that is, inverts the arrows which `i^*`
inverts. -/
@[buffalo "ORG14LNb5gE-1124"]
theorem factors_tfae {i : TopMor E' E} (hi : IsEmbedding i) (f : TopMor F E) :
    [∃ g : TopMor F E', Nonempty (g.comp i ≅ f),
      ∀ X, i.dir.essImage (f.dir.obj X),
      (MorphismProperty.isomorphisms E').inverseImage i.inv ≤
        (MorphismProperty.isomorphisms F).inverseImage f.inv,
      ∃ h : E' ⥤ F, Nonempty (i.inv ⋙ h ≅ f.inv)].TFAE := by
  tfae_have 1 → 4 := by
    rintro ⟨g, ⟨e⟩⟩
    have e' : (g.comp i).dir ≅ f.dir := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
    exact ⟨g.inv, ⟨((g.comp i).adj.ofNatIsoRight e').leftAdjointUniq f.adj⟩⟩
  tfae_have 4 → 3 := by
    rintro ⟨h, ⟨e⟩⟩ X Y m hm
    have hm : IsIso (i.inv.map m) := hm
    exact ((NatIso.isIso_map_iff e m).1 (inferInstanceAs (IsIso (h.map (i.inv.map m)))) :)
  tfae_have 3 → 2 := by
    intro h X
    refine subtopos_eq_local hi _ (fun A B m hm => ?_)
    have : IsIso (f.inv.map m) := h _ hm
    rw [← isOrthogonal_iff_bijective, ← isOrthogonal_map_iff_of_adjunction f.adj]
    exact Subtopos.isOrthogonal_of_isIso _ _
  tfae_have 2 → 1 := by
    intro h
    obtain ⟨g, ⟨e⟩⟩ := factors_through_embedding hi f h
    exact ⟨g, ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩⟩
  tfae_finish

end Factor

/-! ## Inverting a class of arrows -/

section Invert

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  (W : MorphismProperty (Sheaf J (Type u)))

/-- The coarsest topology finer than `J` for which the arrows of `W` become isomorphisms after
sheafification. -/
def invertingTopology : GrothendieckTopology C :=
  sInf {J' | J ≤ J' ∧ ∀ ⦃A B : Sheaf J (Type u)⦄ (m : A ⟶ B), W m → J'.W m.hom}

theorem le_invertingTopology : J ≤ invertingTopology J W :=
  le_sInf fun _ h => h.1

theorem W_invertingTopology {A B : Sheaf J (Type u)} (m : A ⟶ B) (hm : W m) :
    (invertingTopology J W).W m.hom := by
  have key (J' : GrothendieckTopology C) (hJ' : J ≤ J' ∧ ∀ ⦃A B : Sheaf J (Type u)⦄ (m : A ⟶ B),
      W m → J'.W m.hom) := (GrothendieckTopology.W_iff_isLocallyBijective J' m.hom).1 (hJ'.2 m hm)
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  refine ⟨⟨fun x y h => ?_⟩, ⟨fun s => ?_⟩⟩
  · refine (GrothendieckTopology.mem_sInf _ _).2 (fun J' hJ' => ?_)
    have := (key J' hJ').1
    exact Presheaf.equalizerSieve_mem J' m.hom x y h
  · refine (GrothendieckTopology.mem_sInf _ _).2 (fun J' hJ' => ?_)
    have := (key J' hJ').2
    exact Presheaf.imageSieve_mem J' m.hom s

variable {J} {F : Type u₃} [Category.{v₃} F]

/-- The class of the `f_*(X)`. -/
def directImages (f : TopMor F (Sheaf J (Type u))) (X : Sheaf J (Type u)) : Prop :=
  ∃ Y, X = f.dir.obj Y

/-- If the inverse image functor of `f : F → Sh(C, J)` inverts `m`, the sheaves which are local for
the class of the `f_*(X)` are orthogonal to `m`. -/
theorem isOrthogonal_of_isIso_inv (f : TopMor F (Sheaf J (Type u))) {A B : Sheaf J (Type u)}
    (m : A ⟶ B) (hm : IsIso (f.inv.map m)) (G : Sheaf J (Type u))
    (hG : IsLocalFor (directImages f) G) : IsOrthogonal m G := by
  have := f.lex
  have hmono {A' B' : Sheaf J (Type u)} (n : A' ⟶ B') [Mono n] (hn : IsIso (f.inv.map n)) :
      IsOrthogonal n G :=
    hG n (Subtopos.isDenseFor_of_isIso_map_of_adjunction f.adj (fun _ h => h) n)
  -- the diagonal of the kernel pair of `m`
  have h₁ : IsIso (f.inv.map (pullback.fst m m)) :=
    ((IsPullback.of_hasPullback m m).map f.inv).isIso_fst_of_isIso
  have h₂ : IsIso (f.inv.map (pullback.diagonal m)) := by
    have : IsIso (f.inv.map (pullback.diagonal m) ≫ f.inv.map (pullback.fst m m)) := by
      rw [← f.inv.map_comp, pullback.diagonal_fst, f.inv.map_id]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (f.inv.map (pullback.fst m m))
  have hδ (h : A ⟶ G) : pullback.fst m m ≫ h = pullback.snd m m ≫ h :=
    ((isOrthogonal_iff_bijective _ _).1 (hmono (pullback.diagonal m) h₂)).1 (by simp)
  -- the image factorization of `m`
  let e := factorThruImage m
  let i := image.ι m
  have hi : e ≫ i = m := image.fac m
  have h₃ : IsIso (f.inv.map i) := by
    have h : f.inv.map e ≫ f.inv.map i = f.inv.map m := by rw [← f.inv.map_comp, hi]
    have : IsSplitEpi (f.inv.map i) := ⟨⟨⟨inv (f.inv.map m) ≫ f.inv.map e, by
      rw [Category.assoc, h, IsIso.inv_hom_id]⟩⟩⟩
    exact isIso_of_mono_of_isSplitEpi _
  let R : RegularEpi e := (IsRegularEpiCategory.regularEpiOfEpi e).regularEpi.some
  intro h
  have hR : R.left ≫ h = R.right ≫ h := by
    have w : R.left ≫ m = R.right ≫ m := by
      have w' : (R.left ≫ e) ≫ i = (R.right ≫ e) ≫ i := congrArg (fun t => t ≫ i) R.w
      rwa [Category.assoc, Category.assoc, hi] at w'
    have := congrArg (fun t => pullback.lift R.left R.right w ≫ t) (hδ h)
    simpa using this
  let g₀ : image m ⟶ G := R.isColimit.desc (Cofork.ofπ h hR)
  have hg₀ : e ≫ g₀ = h := R.isColimit.fac (Cofork.ofπ h hR) WalkingParallelPair.one
  obtain ⟨g, hg, hg'⟩ := hmono i h₃ g₀
  refine ⟨g, ?_, fun g' hg'' => hg' g' ?_⟩
  · dsimp only at hg ⊢
    rw [← hi, Category.assoc, hg, hg₀]
  · dsimp only at hg'' ⊢
    rw [← cancel_epi e, ← Category.assoc, hi, hg'', hg₀]

variable (J)

/-- If the inverse image functor of `f : F → Sh(C, J)` inverts the arrows of `W`, the `f_*(X)` are
sheaves for `invertingTopology J W`. -/
theorem isSheaf_directImage (f : TopMor F (Sheaf J (Type u)))
    (hf : W ≤ (MorphismProperty.isomorphisms F).inverseImage f.inv) (X : F) :
    Presheaf.IsSheaf (invertingTopology J W) (f.dir.obj X).obj := by
  have h : invertingTopology J W ≤ topologyOfSheaves J (directImages f) := by
    refine sInf_le ⟨le_topologyOfSheaves _, fun A B m hm => ?_⟩
    intro P hP
    have hP' := (isLocalFor_iff_isSheaf J (directImages f) ⟨P, hP.of_le (le_topologyOfSheaves _)⟩).2
      hP
    have := isOrthogonal_of_isIso_inv f m (hf m hm) _ hP'
    rw [← isOrthogonal_map_iff (fullyFaithfulSheafToPresheaf J (Type u))] at this
    exact (isOrthogonal_iff_bijective _ _).1 this
  exact ((isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_topologyOfSheaves ⟨X, rfl⟩)).of_le h

/-- The subtopos of `E = Sh(C, J)` obtained by inverting the arrows of `W`: the topos of sheaves for
`invertingTopology J W`. -/
def invertingSubtopos : TopMor (Sheaf (invertingTopology J W) (Type u)) (Sheaf J (Type u)) where
  inv := sheafToPresheaf J (Type u) ⋙ presheafToSheaf (invertingTopology J W) (Type u)
  dir := sheafInclusionOfLE (le_invertingTopology J W)
  adj := sheafInclusionOfLEAdjunction (le_invertingTopology J W)
  lex := comp_preservesFiniteLimits _ _

theorem invertingSubtopos_isEmbedding : IsEmbedding (invertingSubtopos J W) :=
  ⟨inferInstanceAs (sheafInclusionOfLE (le_invertingTopology J W)).Full,
    inferInstanceAs (sheafInclusionOfLE (le_invertingTopology J W)).Faithful⟩

/-- ORG14LNb5gE-1320 (0:22:00) [thm] Let `E = Sh(C, J)` and `W` be a class of arrows of `E`. The
subtopos `i : E[W⁻¹] → E` is such that `i^*` inverts the arrows of `W` ... -/
@[buffalo "ORG14LNb5gE-1320"]
theorem invertingSubtopos_inverts :
    W ≤ (MorphismProperty.isomorphisms _).inverseImage (invertingSubtopos J W).inv :=
  fun _ _ m hm => (GrothendieckTopology.W_iff _ _).1 (W_invertingTopology J W m hm)

/-- ... and is universal for this property: a morphism of topoi `f : F → E` factors through it if
and only if `f^*` inverts the arrows of `W`. (Every subtopos is obtained in this way, by
`Buffalo.Topos.Part06.subtopos_eq_local`.) -/
@[buffalo "ORG14LNb5gE-1320"]
theorem factors_invertingSubtopos_iff (f : TopMor F (Sheaf J (Type u))) :
    (∃ g : TopMor F (Sheaf (invertingTopology J W) (Type u)),
      Nonempty (g.comp (invertingSubtopos J W) ≅ f)) ↔
      W ≤ (MorphismProperty.isomorphisms F).inverseImage f.inv := by
  constructor
  · intro h
    exact (invertingSubtopos_inverts J W).trans
      (((factors_tfae (invertingSubtopos_isEmbedding J W) f).out 1 3).1 h)
  · intro h
    refine ((factors_tfae (invertingSubtopos_isEmbedding J W) f).out 1 2).2 (fun X => ?_)
    exact ⟨⟨_, isSheaf_directImage J W f h X⟩, ⟨Iso.refl _⟩⟩

end Invert

/-! ## Continuous maps -/

section Topology

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- If `f : X → Y` is inducing, a morphism `f_* F ⟶ f_* G` comes from a unique morphism `F ⟶ G`. -/
theorem pushforward_bijective_of_isInducing (hf : Topology.IsInducing f)
    (F G : (Opens X)ᵒᵖ ⥤ Type u) :
    Function.Bijective (fun α : F ⟶ G => whiskerLeft (Opens.map f).op α) := by
  have hs (U : Opens X) := opens_map_surjective_of_isInducing f hf U
  constructor
  · intro α β h
    ext U : 2
    obtain ⟨V, hV⟩ := hs U.unop
    have hU : U = op ((Opens.map f).obj V) := by rw [hV]
    subst hU
    exact NatTrans.congr_app h (op V)
  · intro β
    choose V hV using hs
    -- the component at `U` computed with any open set `W` such that `f⁻¹(W) = U`
    let t (U : (Opens X)ᵒᵖ) (W : Opens Y) (h : (Opens.map f).obj W = U.unop) : F.obj U ⟶ G.obj U :=
      F.map (eqToHom h).op ≫ β.app (op W) ≫ G.map (eqToHom h.symm).op
    have ht (U U' : (Opens X)ᵒᵖ) (g : U ⟶ U') (W W' : Opens Y) (h : (Opens.map f).obj W = U.unop)
        (h' : (Opens.map f).obj W' = U'.unop) (i : W' ⟶ W) :
        F.map g ≫ t U' W' h' = t U W h ≫ G.map g := by
      have n := β.naturality i.op
      dsimp at n
      simp only [t, Category.assoc, ← G.map_comp]
      rw [← F.map_comp_assoc]
      have e₁ : g ≫ (eqToHom h').op = (eqToHom h).op ≫ ((Opens.map f).map i).op :=
        Subsingleton.elim _ _
      have e₂ : (eqToHom h.symm).op ≫ g = ((Opens.map f).map i).op ≫ (eqToHom h'.symm).op :=
        Subsingleton.elim _ _
      rw [e₁, e₂, F.map_comp, G.map_comp, Category.assoc, reassoc_of% n]
    have ht' (U : (Opens X)ᵒᵖ) (W W' : Opens Y) (h : (Opens.map f).obj W = U.unop)
        (h' : (Opens.map f).obj W' = U.unop) : t U W h = t U W' h' := by
      have h₂ : (Opens.map f).obj (W ⊓ W') = U.unop := by
        exact (congrArg₂ (· ⊓ ·) h h').trans (inf_idem _)
      have a₁ := ht U U (𝟙 U) W (W ⊓ W') h h₂ (homOfLE inf_le_left)
      have a₂ := ht U U (𝟙 U) W' (W ⊓ W') h' h₂ (homOfLE inf_le_right)
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at a₁ a₂
      exact a₁.symm.trans a₂
    refine ⟨{ app := fun U => t U (V U.unop) (hV U.unop)
              naturality := fun U U' g => ?_ }, ?_⟩
    · have h₂ : (Opens.map f).obj (V U.unop ⊓ V U'.unop) = U'.unop := by
        exact (congrArg₂ (· ⊓ ·) (hV _) (hV _)).trans (inf_eq_right.2 g.unop.le)
      rw [ht' U' _ _ (hV U'.unop) h₂]
      exact ht U U' g _ _ _ _ (homOfLE inf_le_left)
    · ext W : 2
      change t (op ((Opens.map f).obj W.unop)) _ _ = β.app W
      rw [ht' _ _ W.unop _ rfl]
      simp [t]

/-- The morphism of topoi `Sh(X) → Sh(Y)` defined by a continuous map `f : X → Y`. -/
abbrev topMorOfContinuous : TopMor (Sheaf (Opens.grothendieckTopology X) (Type u))
    (Sheaf (Opens.grothendieckTopology Y) (Type u)) :=
  morphismOfSites (Opens.map f) (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

theorem isSheaf_yoneda_opens (U : Opens X) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (yoneda.obj U) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro V S hS x _
  have h : V ≤ U := fun p hp => by
    obtain ⟨W, g, hg, hW⟩ := hS p hp
    exact (x g hg).le hW
  exact ⟨homOfLE h, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The sheaf represented by an open set. -/
def opensSheaf (U : Opens X) : Sheaf (Opens.grothendieckTopology X) (Type u) :=
  ⟨yoneda.obj U, isSheaf_yoneda_opens U⟩

/-- ORG14LNb5gE-1059 (0:17:39) [prop] A continuous map `f : X → Y` induces an embedding of topoi
`Sh(X) → Sh(Y)` if and only if the topology of `X` is the inverse image of that of `Y`. (That the
subtopoi of `Sh(Y)` do not all come from subspaces is proved in `Buffalo.Topology.DenseSubtopos`.) -/
@[buffalo "ORG14LNb5gE-1059"]
theorem isEmbedding_iff_isInducing :
    IsEmbedding (topMorOfContinuous f) ↔ Topology.IsInducing f := by
  constructor
  · rintro ⟨_, _⟩
    refine ⟨le_antisymm (continuous_iff_le_induced.1 f.hom.continuous) (fun U hU => ?_)⟩
    let U : Opens X := ⟨U, hU⟩
    let V : Opens Y := sSup {V | (Opens.map f).obj V ≤ U}
    have hV : (Opens.map f).obj V ≤ U := fun x hx => by
      obtain ⟨W, hW, hx⟩ := Opens.mem_sSup.1 hx
      exact hW hx
    let α : (topMorOfContinuous f).dir.obj (opensSheaf U) ⟶
        (topMorOfContinuous f).dir.obj (opensSheaf ((Opens.map f).obj V)) :=
      ObjectProperty.homMk
        { app := fun W => ↾fun (g : (Opens.map f).obj W.unop ⟶ U) =>
            (Opens.map f).map (homOfLE (le_sSup g.le))
          naturality := fun _ _ _ => rfl }
    have h := (((topMorOfContinuous f).dir.preimage α).hom.app (op U) (𝟙 U) :
      U ⟶ (Opens.map f).obj V)
    exact ⟨V, V.isOpen, congrArg (fun W : Opens X => (W : Set X)) (le_antisymm hV h.le)⟩
  · intro hf
    have key (F G : Sheaf (Opens.grothendieckTopology X) (Type u)) :=
      pushforward_bijective_of_isInducing f hf F.obj G.obj
    exact ⟨⟨fun {F G} β => by
        obtain ⟨α, hα⟩ := (key F G).2 β.hom
        exact ⟨ObjectProperty.homMk α, ObjectProperty.hom_ext _ hα⟩⟩,
      ⟨fun {F G α β} h => ObjectProperty.hom_ext _
        ((key F G).1 (congrArg (fun t => t.hom) h))⟩⟩

end Topology

end

end Buffalo.Topos.Envelope
