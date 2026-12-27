/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.AbelianSheaves
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.Topology.Sheaves.Skyscraper
import Grothendieck.Attr

/-!
# Buffalo, topos theory: abelian sheaves and closed subspaces

## Main results

* `pushforwardFullyFaithful`: the direct image `i_*` by an inducing map is fully faithful;
* `pushforward_closed_essImage`: for a closed embedding `i : Y → X`, the essential image of `i_*` on
  the abelian sheaves consists of the sheaves whose stalks vanish off `Y`;
* `pushforward_closed_preservesColimits`: `i_*` commutes with all colimits.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite Topology

noncomputable section

universe v₁ u₁ u

namespace Buffalo.Topos.AbSheaf

variable {X Y : TopCat.{u}}

/-! ### Direct image by an inducing map -/

section Inducing

lemma comp_comm {A : Type u₁} [Category.{v₁} A] {a b c d c' d' f g : A} {r : a ⟶ b} {e₁ : b ⟶ c}
    {e₁' : a ⟶ d} {m : d ⟶ c} {p : c ⟶ c'} {q : d ⟶ d'} {m' : d' ⟶ c'} {e₂ : c' ⟶ f}
    {e₂' : d' ⟶ g} {r' : g ⟶ f} (h₁ : r ≫ e₁ = e₁' ≫ m) (h : m ≫ p = q ≫ m')
    (h₂ : e₂' ≫ r' = m' ≫ e₂) : r ≫ e₁ ≫ p ≫ e₂ = (e₁' ≫ q ≫ e₂') ≫ r' := by
  rw [reassoc_of% h₁, reassoc_of% h, Category.assoc, Category.assoc, h₂]

lemma comp_retract {A : Type u₁} [Category.{v₁} A] {a b a' b' : A} {e₁ : a ⟶ b} {p : b ⟶ b'}
    {e₂ : b' ⟶ a'} {m : b ⟶ a} {q : a ⟶ a'} (h : m ≫ q = p ≫ e₂) (h₁ : e₁ ≫ m = 𝟙 a) :
    e₁ ≫ p ≫ e₂ = q := by
  rw [← h, reassoc_of% h₁]

variable {A : Type u₁} [Category.{v₁} A] {i : Y ⟶ X} (hi : IsInducing i)
include hi

variable (A) in
/-- The direct image of sheaves by an inducing map is fully faithful. -/
def pushforwardFullyFaithful : (TopCat.Sheaf.pushforward A i).FullyFaithful where
  preimage {F G} φ := ⟨
    { app U := F.obj.map (eqToHom (congrArg op (hi.map_functorObj U.unop).symm)) ≫
        φ.hom.app (op (hi.functorObj U.unop)) ≫
        G.obj.map (eqToHom (congrArg op (hi.map_functorObj U.unop)))
      naturality U V r := by
        have hr : hi.functorObj V.unop ≤ hi.functorObj U.unop := by
          rw [hi.le_functorObj_iff, hi.map_functorObj]
          exact leOfHom r.unop
        let m : op ((Opens.map i).obj (hi.functorObj U.unop)) ⟶
          op ((Opens.map i).obj (hi.functorObj V.unop)) := ((Opens.map i).map (homOfLE hr)).op
        have h : F.obj.map m ≫ φ.hom.app _ = φ.hom.app _ ≫ G.obj.map m :=
          φ.hom.naturality (homOfLE hr).op
        have h1 : F.obj.map r ≫ F.obj.map (eqToHom (congrArg op (hi.map_functorObj V.unop).symm)) =
            F.obj.map (eqToHom (congrArg op (hi.map_functorObj U.unop).symm)) ≫ F.obj.map m := by
          rw [← Functor.map_comp, ← Functor.map_comp, Subsingleton.elim (r ≫ _) (_ ≫ m)]
        have h2 : G.obj.map (eqToHom (congrArg op (hi.map_functorObj U.unop))) ≫ G.obj.map r =
            G.obj.map m ≫ G.obj.map (eqToHom (congrArg op (hi.map_functorObj V.unop))) := by
          rw [← Functor.map_comp, ← Functor.map_comp, Subsingleton.elim (_ ≫ r) (m ≫ _)]
        exact comp_comm h1 h h2 }⟩
  map_preimage {F G} φ := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun V => ?_))
    have hV : V.unop ≤ hi.functorObj ((Opens.map i).obj V.unop) := hi.le_functorObj_iff.2 le_rfl
    refine comp_retract (φ.hom.naturality (homOfLE hV).op) ?_
    exact (F.obj.map_comp _ _).symm.trans (F.obj.map_id _)
  preimage_map {F G} φ := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ?_))
    refine comp_retract (φ.hom.naturality (eqToHom (congrArg op (hi.map_functorObj U.unop)))) ?_
    exact (F.obj.map_comp _ _).symm.trans (F.obj.map_id _)

end Inducing

/-! ### The stalks of the abelian sheaves -/

section Stalks

/-- The stalk of an abelian sheaf at `x`. -/
abbrev st (x : X) : TopCat.Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
  TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x

open scoped Classical in
/-- The stalk functor is left adjoint to the skyscraper sheaf functor. -/
def stAdj (x : X) : st x ⊣ skyscraperSheafFunctor x :=
  stalkSkyscraperSheafAdjunction x

lemma isIso_of_st {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : F ⟶ G)
    (h : ∀ x, IsIso ((st x).map φ)) : IsIso φ := by
  have (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom) := h x
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso φ

/-- For any left adjoint `L` of the direct image by `f`, the stalk of `L F` at `y` is the stalk of
`F` at `f y`. -/
def leftAdjStalk (f : Y ⟶ X)
    {L : TopCat.Sheaf AddCommGrpCat.{u} X ⥤ TopCat.Sheaf AddCommGrpCat.{u} Y}
    (h : L ⊣ TopCat.Sheaf.pushforward AddCommGrpCat.{u} f) (y : Y) : L ⋙ st y ≅ st (f y) :=
  Adjunction.leftAdjointUniq (h.comp (stAdj y)) (stAdj (f y))

/-- For any left adjoint `L` of the direct image by an inducing map `f`, the unit `F → f_* L F`
is an isomorphism on the stalks at the points of the image. -/
lemma isIso_st_unit {f : Y ⟶ X} (hf : IsInducing f)
    {L : TopCat.Sheaf AddCommGrpCat.{u} X ⥤ TopCat.Sheaf AddCommGrpCat.{u} Y}
    (h : L ⊣ TopCat.Sheaf.pushforward AddCommGrpCat.{u} f) (y : Y)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) : IsIso ((st (f y)).map (h.unit.app F)) := by
  have := (pushforwardFullyFaithful AddCommGrpCat.{u} hf).full
  have := (pushforwardFullyFaithful AddCommGrpCat.{u} hf).faithful
  have h1 : IsIso (L.map (h.unit.app F)) :=
    have : IsIso (L.map (h.unit.app F) ≫ h.counit.app (L.obj F)) := by
      rw [show L.map (h.unit.app F) ≫ h.counit.app (L.obj F) = 𝟙 _ from
        h.left_triangle_components F]
      infer_instance
    IsIso.of_isIso_comp_right _ (h.counit.app (L.obj F))
  exact (NatIso.isIso_map_iff (leftAdjStalk f h y) _).1 (inferInstanceAs (IsIso ((st y).map _)))

/-- The stalk of `f_* G` at `f y` is the stalk of `G` at `y`, for `f` an inducing map. -/
def pushforwardStalk {f : Y ⟶ X} (hf : IsInducing f) (y : Y) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙ st (f y) ≅ st y :=
  letI := (pushforwardFullyFaithful AddCommGrpCat.{u} hf).full
  letI := (pushforwardFullyFaithful AddCommGrpCat.{u} hf).faithful
  let h := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  Functor.isoWhiskerLeft _ (leftAdjStalk f h y).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso h.counit) _ ≪≫ Functor.leftUnitor _

/-- An abelian sheaf which is zero on an open neighbourhood of `x` has a zero stalk at `x`. -/
lemma isZero_st_of_subsingleton {F : TopCat.Sheaf AddCommGrpCat.{u} X} {x : X} (U : Opens X)
    (hx : x ∈ U) (h : ∀ V ≤ U, Subsingleton (F.obj.obj (op V))) : IsZero ((st x).obj F) := by
  have : Subsingleton ((st x).obj F) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.obj a
    obtain ⟨W, hW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.obj b
    have := h (V ⊓ W ⊓ U) inf_le_right
    exact TopCat.Presheaf.germ_ext F.obj (V ⊓ W ⊓ U) ⟨⟨hV, hW⟩, hx⟩
      (homOfLE (inf_le_left.trans inf_le_left)) (homOfLE (inf_le_left.trans inf_le_right))
      (Subsingleton.elim _ _)
  exact AddCommGrpCat.isZero_of_subsingleton _

lemma subsingleton_empty (F : TopCat.Sheaf AddCommGrpCat.{u} X) {U : Opens X} (hU : U = ⊥) :
    Subsingleton (F.obj.obj (op U)) := by
  subst hU
  exact AddCommGrpCat.subsingleton_of_isZero
    ((TopCat.Sheaf.isTerminalOfEmpty F).isZero)

/-- The stalks of `i_* G` vanish off the image of `i` when this image is closed. -/
lemma isZero_st_pushforward {i : Y ⟶ X} (hi : IsClosed (Set.range i))
    (G : TopCat.Sheaf AddCommGrpCat.{u} Y) {x : X} (hx : x ∉ Set.range i) :
    IsZero ((st x).obj ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj G)) := by
  refine isZero_st_of_subsingleton ⟨(Set.range i)ᶜ, hi.isOpen_compl⟩ hx fun V hV => ?_
  refine subsingleton_empty G (U := (Opens.map i).obj V) ?_
  ext y
  exact ⟨fun hy => hV hy ⟨y, rfl⟩, False.elim⟩

end Stalks

/-! ### Closed embeddings -/

section Closed

variable {i : Y ⟶ X} (hi : IsClosedEmbedding i)
include hi

/-- PqCQM3Pcl6Q-13743 (3:49:03) [prop] For a closed embedding `i : Y → X`, the functor `i_*` is
fully faithful on the abelian sheaves. -/
@[buffalo "PqCQM3Pcl6Q-13743"]
def pushforwardClosedFullyFaithful :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).FullyFaithful :=
  pushforwardFullyFaithful AddCommGrpCat.{u} hi.isInducing

/-- PqCQM3Pcl6Q-13743 (3:49:03) [prop] For a closed embedding `i : Y → X`, the essential image of
`i_*` on the abelian sheaves consists of the sheaves whose stalks vanish off `Y`. -/
@[buffalo "PqCQM3Pcl6Q-13743"]
theorem pushforward_closed_essImage (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).essImage F ↔
      ∀ x ∉ Set.range i, IsZero ((st x).obj F) := by
  constructor
  · rintro ⟨G, ⟨e⟩⟩ x hx
    exact (isZero_st_pushforward hi.isClosed_range G hx).of_iso ((st x).mapIso e).symm
  · intro h
    let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i
    have : IsIso (adj.unit.app F) := isIso_of_st _ fun x => by
      by_cases hx : x ∈ Set.range i
      · obtain ⟨y, rfl⟩ := hx
        exact isIso_st_unit hi.isInducing adj y F
      · exact (h x hx).isIso (isZero_st_pushforward hi.isClosed_range _ hx) _
    exact ⟨_, ⟨(asIso (adj.unit.app F)).symm⟩⟩

/-- PqCQM3Pcl6Q-13743 (3:49:03) [prop] For a closed embedding `i`, the functor `i_*` commutes on the
abelian sheaves with all colimits. It commutes with all limits, being a right adjoint. -/
@[buffalo "PqCQM3Pcl6Q-13743"]
theorem pushforward_closed_preservesColimits :
    PreservesColimitsOfSize.{u, u} (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i) := by
  refine ⟨fun {K} _ => ?_⟩
  have (x : X) : PreservesColimitsOfShape K
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i ⋙ st x) := by
    by_cases hx : x ∈ Set.range i
    · obtain ⟨y, rfl⟩ := hx
      exact preservesColimitsOfShape_of_natIso (pushforwardStalk hi.isInducing y).symm
    · exact Functor.preservesColimitsOfShape_of_isZero _
        ((Functor.isZero_iff _).2 fun G => isZero_st_pushforward hi.isClosed_range G hx) K
  exact preservesColimitsOfShape_of_family st _ fun F G φ hφ => isIso_of_st φ hφ

end Closed

end Buffalo.Topos.AbSheaf
