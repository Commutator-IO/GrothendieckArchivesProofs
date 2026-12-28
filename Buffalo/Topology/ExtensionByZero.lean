/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.ClosedSubspace
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Adjunction.Additive
import Grothendieck.Attr

/-!
# Buffalo, topos theory: sections with support and extension by zero

## Main results

* `supp`, `mem_supp_iff`: the subsheaf `Γ_Y F` of the sections of `F` with support in a closed
  subspace `Y`;
* `upperShriek`, `upperShriekAdj`, `upperShriekIso`: the right adjoint `i^!` of `i_*` for a closed
  embedding `i`, and the isomorphism `i_* i^! F ≃ Γ_Y F`;
* `lowerShriek`, `lowerShriekAdj`, `toPushforward_mono`, `mem_range_toPushforward_iff`: the
  extension by zero `j_!` from an open subspace, as a subsheaf of `j_*`;
* `not_iso_jShriek`: it is not the functor `j_!` of the sheaves of sets.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite Topology

noncomputable section

universe u

namespace Buffalo.Topos.AbSheaf

variable {X Y : TopCat.{u}}

/-! ### Restriction to an open subspace -/

section Open

variable (V : Opens X)

/-- The abelian sheaves on an open subspace. -/
abbrev ShOpen : Type _ := TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat X).obj V)

/-- The restriction `j^*` of the abelian sheaves to an open subspace: `(j^* F)(W) = F(W)`. -/
abbrev restr : TopCat.Sheaf AddCommGrpCat.{u} X ⥤ ShOpen V :=
  V.sheafRestrict

/-- The direct image `j_*` by the inclusion of an open subspace: `(j_* G)(U) = G(U ∩ V)`. -/
abbrev incl : ShOpen V ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{u} V.inclusion'

/-- The restriction to an open subspace is left adjoint to the direct image. -/
def restrAdj : restr V ⊣ incl V :=
  have := V.isOpenEmbedding.functor_isContinuous
  V.isOpenEmbedding.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
    (Opens.grothendieckTopology ((Opens.toTopCat X).obj V)) (Opens.grothendieckTopology X)

lemma isIso_restrAdj_counit : IsIso (restrAdj V).counit :=
  have := (pushforwardFullyFaithful AddCommGrpCat.{u} V.isOpenEmbedding.isInducing).full
  have := (pushforwardFullyFaithful AddCommGrpCat.{u} V.isOpenEmbedding.isInducing).faithful
  inferInstanceAs (IsIso (restrAdj V).counit)

/-- The unit `F → j_* j^* F` on the sections over `U` is the restriction to `U ∩ V`. -/
lemma restrAdj_unit_app (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) :
    ((restrAdj V).unit.app F).hom.app (op U) =
      F.obj.map (V.isOpenEmbedding.isOpenMap.adjunction.counit.app U).op := rfl

end Open

/-! ### Sections with support in a closed subspace -/

section Support

variable (V : Opens X)

/-- The functor `Γ_Y`, for `Y` the complement of the open subset `V` of `X`: the kernel of
`F → j_* j^* F`. -/
def supp : TopCat.Sheaf AddCommGrpCat.{u} X ⥤ TopCat.Sheaf AddCommGrpCat.{u} X where
  obj F := kernel ((restrAdj V).unit.app F)
  map {F G} φ := kernel.map _ _ φ ((incl V).map ((restr V).map φ))
    ((restrAdj V).unit.naturality φ).symm
  map_id F := by
    rw [← cancel_mono (kernel.ι _)]
    simp
  map_comp f g := by
    rw [← cancel_mono (kernel.ι _)]
    simp

/-- The inclusion `Γ_Y F → F`. -/
def suppι (F : TopCat.Sheaf AddCommGrpCat.{u} X) : (supp V).obj F ⟶ F :=
  kernel.ι ((restrAdj V).unit.app F)

instance (F : TopCat.Sheaf AddCommGrpCat.{u} X) : Mono (suppι V F) :=
  inferInstanceAs (Mono (kernel.ι _))

lemma suppι_naturality {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : F ⟶ G) :
    (supp V).map φ ≫ suppι V G = suppι V F ≫ φ :=
  kernel.lift_ι _ _ _

lemma map_eq_zero_of_le {F : TopCat.Sheaf AddCommGrpCat.{u} X} {U W W' : Opens X} (h : W ≤ W')
    (h' : W' ≤ U) {s : F.obj.obj (op U)} (hs : F.obj.map (homOfLE h').op s = 0) :
    F.obj.map (homOfLE (h.trans h')).op s = 0 := by
  rw [show (homOfLE (h.trans h')).op = (homOfLE h').op ≫ (homOfLE h).op from rfl, F.obj.map_comp,
    AddCommGrpCat.comp_apply, hs, map_zero]

lemma restrAdj_unit_eq_zero_iff {F : TopCat.Sheaf AddCommGrpCat.{u} X} {U : Opens X}
    (s : F.obj.obj (op U)) : ((restrAdj V).unit.app F).hom.app (op U) s = 0 ↔
      F.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s = 0 := by
  have h1 : V.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map V.inclusion').obj U) ≤ U ⊓ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, Subtype.property x⟩
  have h2 : U ⊓ V ≤ V.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map V.inclusion').obj U) :=
    fun x hx => ⟨⟨x, hx.2⟩, hx.1, rfl⟩
  exact ⟨fun h => map_eq_zero_of_le (F := F) h2 (h1.trans inf_le_left) h,
    fun h => map_eq_zero_of_le (F := F) h1 inf_le_left h⟩

/-- The sections of `Γ_Y F` over `U` are the sections of `F` over `U` whose restriction to `U ∖ Y`
vanishes. -/
theorem mem_supp_iff (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) :
    Function.Injective ((suppι V F).hom.app (op U)) ∧
      ∀ s : F.obj.obj (op U), s ∈ Set.range ((suppι V F).hom.app (op U)) ↔
        F.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s = 0 := by
  constructor
  · refine TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective _ _ fun x _ => ?_
    have : Mono ((st x).map (suppι V F)) := inferInstance
    exact (AddCommGrpCat.mono_iff_injective _).1 this
  · intro s
    rw [← restrAdj_unit_eq_zero_iff]
    constructor
    · rintro ⟨t, rfl⟩
      have h : suppι V F ≫ (restrAdj V).unit.app F = 0 := kernel.condition _
      exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app (op U)) h) t
    · intro hs
      exact TopCat.Sheaf.sections_exact_of_left_exact
        (S := ShortComplex.mk _ _ (kernel.condition ((restrAdj V).unit.app F)))
        (ShortComplex.exact_kernel _) (inferInstanceAs (Mono (kernel.ι _))) s hs

/-- The stalks of `Γ_Y F` vanish off `Y`. -/
lemma isZero_st_supp (F : TopCat.Sheaf AddCommGrpCat.{u} X) {x : X} (hx : x ∈ V) :
    IsZero ((st x).obj ((supp V).obj F)) := by
  refine isZero_st_of_subsingleton V hx fun W hW => ⟨fun s t => (mem_supp_iff V F W).1 ?_⟩
  have h (s : ((supp V).obj F).obj.obj (op W)) : (suppι V F).hom.app (op W) s = 0 := by
    have h1 := ((mem_supp_iff V F W).2 _).1 ⟨s, rfl⟩
    have h2 := map_eq_zero_of_le (F := F) (le_inf le_rfl hW) inf_le_left h1
    exact (ConcreteCategory.congr_hom (F.obj.map_id _) _).symm.trans h2
  rw [h, h]

end Support

/-! ### The functor `i^!` -/

section Closed

variable {i : Y ⟶ X} (hi : IsClosedEmbedding i)

/-- The complement of the image of a closed embedding. -/
def compl : Opens X :=
  ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩

lemma mem_compl_iff {x : X} : x ∈ compl hi ↔ x ∉ Set.range i := Iff.rfl

lemma isIso_unit_supp (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app
      ((supp (compl hi)).obj F)) :=
  isIso_of_st _ fun x => by
    by_cases hx : x ∈ Set.range i
    · obtain ⟨y, rfl⟩ := hx
      exact isIso_st_unit hi.isInducing _ y _
    · exact (isZero_st_supp _ F hx).isIso (isZero_st_pushforward hi.isClosed_range _ hx) _

/-- The functor `i^!` on the abelian sheaves, for a closed embedding `i : Y → X`: the sheaf
`Γ_Y F`, seen on `Y`. -/
def upperShriek : TopCat.Sheaf AddCommGrpCat.{u} X ⥤ TopCat.Sheaf AddCommGrpCat.{u} Y :=
  supp (compl hi) ⋙ TopCat.Sheaf.pullback AddCommGrpCat.{u} i

/-- PqCQM3Pcl6Q-13806 (3:50:06) [prop] The isomorphism `Γ_Y F ≃ i_* i^! F`: the sections of
`i^! F` over `U ∩ Y` are the sections of `F` over `U` with support in `Y` (`mem_supp_iff`). -/
@[buffalo "PqCQM3Pcl6Q-13806"]
def upperShriekIso : supp (compl hi) ≅
    upperShriek hi ⋙ TopCat.Sheaf.pushforward AddCommGrpCat.{u} i :=
  NatIso.ofComponents
    (fun F => @asIso _ _ _ _
      ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app
        ((supp (compl hi)).obj F)) (isIso_unit_supp hi F))
    fun φ => (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.naturality
      ((supp (compl hi)).map φ)

/-- An arrow from `i_* G` to `F` factors through `Γ_Y F`. -/
lemma pushforward_comp_unit {G : TopCat.Sheaf AddCommGrpCat.{u} Y}
    {F : TopCat.Sheaf AddCommGrpCat.{u} X}
    (h : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj G ⟶ F) :
    h ≫ (restrAdj (compl hi)).unit.app F = 0 := by
  have h0 : IsZero ((restr (compl hi)).obj
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj G)) := by
    rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
    intro x
    exact (isZero_st_pushforward hi.isClosed_range G (Subtype.property x)).of_iso
      ((leftAdjStalk _ (restrAdj (compl hi)) x).app _)
  exact ((restrAdj (compl hi)).unit.naturality h).trans
    ((congrArg (_ ≫ ·) (congrArg (incl _).map (h0.eq_of_src _ 0))).trans (by simp))

/-- The bijection between the arrows `i_* G → F` and the arrows `G → i^! F`. -/
def upperShriekEquiv (G : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj G ⟶ F) ≃ (G ⟶ (upperShriek hi).obj F) :=
  Equiv.trans
    { toFun h := kernel.lift _ h (pushforward_comp_unit hi h) ≫ (upperShriekIso hi).hom.app F
      invFun k := k ≫ (upperShriekIso hi).inv.app F ≫ suppι _ F
      left_inv h := (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((upperShriekIso hi).hom_inv_id_app_assoc F _)).trans
          (kernel.lift_ι _ _ _))
      right_inv k := by
        have h : kernel.lift _ (k ≫ (upperShriekIso hi).inv.app F ≫ suppι _ F)
            (pushforward_comp_unit hi _) = k ≫ (upperShriekIso hi).inv.app F := by
          refine (cancel_mono (suppι _ F)).1 ((kernel.lift_ι _ _ _).trans ?_)
          exact (Category.assoc _ _ _).symm
        exact (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
          ((congrArg (k ≫ ·) ((upperShriekIso hi).inv_hom_id_app F)).trans
            (Category.comp_id k))) }
    (pushforwardClosedFullyFaithful hi).homEquiv.symm

lemma upperShriekEquiv_symm_apply {G : TopCat.Sheaf AddCommGrpCat.{u} Y}
    {F : TopCat.Sheaf AddCommGrpCat.{u} X} (k : G ⟶ (upperShriek hi).obj F) :
    (upperShriekEquiv hi G F).symm k = (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map k ≫
      (upperShriekIso hi).inv.app F ≫ suppι _ F := rfl

/-- PqCQM3Pcl6Q-13806 (3:50:06) [prop] For a closed embedding `i`, the functor `i_*` on the abelian
sheaves has a right adjoint `i^!`. -/
@[buffalo "PqCQM3Pcl6Q-13806"]
def upperShriekAdj : TopCat.Sheaf.pushforward AddCommGrpCat.{u} i ⊣ upperShriek hi :=
  Adjunction.mkOfHomEquiv
    { homEquiv := upperShriekEquiv hi
      homEquiv_naturality_left_symm f g := by
        rw [upperShriekEquiv_symm_apply, upperShriekEquiv_symm_apply, Functor.map_comp,
          Category.assoc]
      homEquiv_naturality_right {G F F'} f g := by
        apply (upperShriekEquiv hi _ _).symm.injective
        obtain ⟨k, rfl⟩ := (upperShriekEquiv hi _ _).symm.surjective f
        rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, upperShriekEquiv_symm_apply,
          upperShriekEquiv_symm_apply, Functor.map_comp, Category.assoc, Category.assoc,
          Category.assoc, ← suppι_naturality]
        exact congrArg (_ ≫ ·) ((upperShriekIso hi).inv.naturality_assoc g _).symm }

instance : (upperShriek hi).Additive :=
  have : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).Additive := ⟨rfl⟩
  (upperShriekAdj hi).right_adjoint_additive

/-- The right derived functors of the composite of an additive functor `G` and an exact functor `L`
are computed by those of `G`. -/
def rightDerivedCompIso {A B D : Type*} [Category* A] [Category* B] [Category* D] [Abelian A]
    [Abelian B] [Abelian D] [HasInjectiveResolutions A] {G : A ⥤ B} [G.Additive] {L : B ⥤ D}
    [L.Additive] [L.PreservesHomology] {H : A ⥤ D} [H.Additive] (e : H ≅ G ⋙ L) (n : ℕ) (Z : A) :
    (H.rightDerived n).obj Z ≅ L.obj ((G.rightDerived n).obj Z) :=
  let I := injectiveResolution Z
  I.isoRightDerivedObj H n ≪≫
    (HomologicalComplex.homologyFunctor D _ n).mapIso
      ((NatIso.mapHomologicalComplex e _).app I.cocomplex) ≪≫
    ShortComplex.mapHomologyIso (((G.mapHomologicalComplex _).obj I.cocomplex).sc n) L ≪≫
    L.mapIso (I.isoRightDerivedObj G n).symm

/-- The sheaves of local cohomology `𝓗^n_Y(F)`: the right derived functors of `Γ_Y`, for `Y` the
image of the closed embedding `i`. -/
def localCohomology (n : ℕ) :
    TopCat.Sheaf AddCommGrpCat.{u} X ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  have : (supp (compl hi)).Additive := ⟨by
    intro F G φ ψ
    rw [← cancel_mono (suppι _ _)]
    simp [suppι_naturality]⟩
  (supp (compl hi)).rightDerived n

/-- PqCQM3Pcl6Q-13938 (3:52:18) [rem] The right derived functors of `i^!` are the sheaves of local
cohomology: `i_* (R^n i^! F) ≃ 𝓗^n_Y(F)`. -/
@[buffalo "PqCQM3Pcl6Q-13938"]
def localCohomologyIso (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    (localCohomology hi n).obj F ≅
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj
        (((upperShriek hi).rightDerived n).obj F) :=
  have : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).Additive := ⟨rfl⟩
  have : PreservesFiniteColimits (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i) := by
    have := pushforward_closed_preservesColimits hi
    exact PreservesColimitsOfSize.preservesFiniteColimits _
  have : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).PreservesHomology := inferInstance
  have : (supp (compl hi)).Additive := ⟨by
    intro F G φ ψ
    rw [← cancel_mono (suppι _ _)]
    simp [suppι_naturality]⟩
  rightDerivedCompIso (upperShriekIso hi) n F

end Closed

/-! ### Extension by zero -/

section Lower

variable (V : Opens X)

/-- The functor `j_!` on the abelian sheaves, for the inclusion `j` of an open subset `V` of `X`. -/
def lowerShriek : ShOpen V ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  have := V.isOpenEmbedding.functor_isContinuous
  V.isOpenEmbedding.isOpenMap.functor.sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology ((Opens.toTopCat X).obj V)) (Opens.grothendieckTopology X)

/-- The functor `j_!` is left adjoint to the restriction `j^*`. -/
def lowerShriekAdj : lowerShriek V ⊣ restr V :=
  have := V.isOpenEmbedding.functor_isContinuous
  V.isOpenEmbedding.isOpenMap.functor.sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology ((Opens.toTopCat X).obj V)) (Opens.grothendieckTopology X)

lemma isIso_lowerShriekAdj_unit : IsIso (lowerShriekAdj V).unit :=
  (Adjunction.Triple.isIso_unit_iff_isIso_counit ⟨lowerShriekAdj V, restrAdj V⟩).2
    (isIso_restrAdj_counit V)

/-- The canonical arrow `j_! F → j_* F`. -/
def toPushforward (F : ShOpen V) : (lowerShriek V).obj F ⟶ (incl V).obj F :=
  have := isIso_restrAdj_counit V
  ((lowerShriekAdj V).homEquiv F _).symm (inv ((restrAdj V).counit.app F))

/-- The stalks of `j_! F` vanish off `V`. -/
theorem isZero_st_lowerShriek (F : ShOpen V) {x : X} (hx : x ∉ V) :
    IsZero ((st x).obj ((lowerShriek V).obj F)) := by
  rw [IsZero.iff_id_eq_zero]
  refine ((stAdj x).homEquiv _ _).injective (((lowerShriekAdj V).homEquiv _ _).injective ?_)
  classical
  refine IsZero.eq_of_tgt ?_ _ _
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro v
  refine (isZero_st_of_subsingleton V (Subtype.property v) fun W hW => ?_).of_iso
    ((leftAdjStalk _ (restrAdj V) v).app _)
  exact AddCommGrpCat.subsingleton_of_isZero
    (isTerminalSkyscraperSheafObjObjOfNotMem (U := op W) fun h => hx (hW h)).isZero

/-- The arrow `j_! F → j_* F` is an isomorphism on the stalks at the points of `V`. -/
lemma isIso_st_toPushforward (F : ShOpen V) {x : X} (hx : x ∈ V) :
    IsIso ((st x).map (toPushforward V F)) := by
  have := isIso_restrAdj_counit V
  have := isIso_lowerShriekAdj_unit V
  have h1 : (lowerShriekAdj V).unit.app F ≫ (restr V).map (toPushforward V F) =
      inv ((restrAdj V).counit.app F) :=
    ((lowerShriekAdj V).homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have h2 : IsIso ((restr V).map (toPushforward V F)) :=
    have : IsIso ((lowerShriekAdj V).unit.app F ≫ (restr V).map (toPushforward V F)) := by
      rw [h1]; infer_instance
    IsIso.of_isIso_comp_left ((lowerShriekAdj V).unit.app F) _
  exact (NatIso.isIso_map_iff (leftAdjStalk _ (restrAdj V) ⟨x, hx⟩) _).1
    (inferInstanceAs (IsIso ((st _).map ((restr V).map (toPushforward V F)))))

/-- PqCQM3Pcl6Q-14187 (3:56:27) [prop] The canonical arrow `j_! F → j_* F` is a monomorphism, hence
`(j_! F)(U)` is a subgroup of `F(U ∩ V)`. -/
@[buffalo "PqCQM3Pcl6Q-14187"]
instance toPushforward_mono (F : ShOpen V) : Mono (toPushforward V F) := by
  rw [TopCat.Presheaf.mono_iff_stalk_mono]
  intro x
  by_cases hx : x ∈ V
  · have := isIso_st_toPushforward V F hx
    exact inferInstanceAs (Mono ((st x).map (toPushforward V F)))
  · exact (isZero_st_lowerShriek V F hx).mono ((st x).map (toPushforward V F))

lemma toPushforward_app_injective (F : ShOpen V) (U : Opens X) :
    Function.Injective ((toPushforward V F).hom.app (op U)) := by
  refine TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective _ _ fun x _ => ?_
  have : Mono ((st x).map (toPushforward V F)) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).1 this

/-- A section `s` of `j_* F` over `U`, that is a section of `F` over `U ∩ V`, is a section of
`j_! F` if and only if its germs at the points of `U` which are not in `V` vanish. -/
theorem mem_range_iff_germ (F : ShOpen V) (U : Opens X) (s : ((incl V).obj F).obj.obj (op U)) :
    s ∈ Set.range ((toPushforward V F).hom.app (op U)) ↔
      ∀ (x : X) (hx : x ∈ U), x ∉ V →
        TopCat.Presheaf.germ ((incl V).obj F).obj U x hx s = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ x hx hxV
    have : Subsingleton ((st x).obj ((lowerShriek V).obj F)) :=
      AddCommGrpCat.subsingleton_of_isZero (isZero_st_lowerShriek V F hxV)
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx (toPushforward V F).hom t).symm.trans
      ((congrArg ((st x).map (toPushforward V F)) (Subsingleton.elim _ 0)).trans (map_zero _))
  · intro h
    have h1 (x : U) : ∃ (W : Opens X) (_ : x.val ∈ W) (r : W ⟶ U)
        (t : ((lowerShriek V).obj F).obj.obj (op W)),
        (toPushforward V F).hom.app (op W) t = ((incl V).obj F).obj.map r.op s := by
      have h2 : ∃ z : (st x.val).obj ((lowerShriek V).obj F), (st x.val).map (toPushforward V F) z =
          TopCat.Presheaf.germ ((incl V).obj F).obj U x.val x.property s := by
        by_cases hx : x.val ∈ V
        · have := isIso_st_toPushforward V F hx
          exact ((ConcreteCategory.bijective_of_isIso ((st x.val).map (toPushforward V F))).2 _)
        · exact ⟨0, (map_zero _).trans (h x.val x.property hx).symm⟩
      obtain ⟨z, hz⟩ := h2
      obtain ⟨W, hW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq ((lowerShriek V).obj F).obj z
      have h3 := (TopCat.Presheaf.stalkFunctor_map_germ_apply W x.val hW
        (toPushforward V F).hom t).symm.trans hz
      obtain ⟨W', hW', r, r', h4⟩ := TopCat.Presheaf.germ_eq _ x.val hW x.property _ _ h3
      refine ⟨W', hW', r', ((lowerShriek V).obj F).obj.map r.op t, Eq.trans ?_ h4⟩
      exact ConcreteCategory.congr_hom ((toPushforward V F).hom.naturality r.op) t
    choose W hW r t ht using h1
    have hcov : U ≤ iSup W := fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hW ⟨x, hx⟩⟩
    have hcomp : TopCat.Presheaf.IsCompatible ((lowerShriek V).obj F).obj W t := by
      intro x y
      apply toPushforward_app_injective V F
      refine (ConcreteCategory.congr_hom ((toPushforward V F).hom.naturality _) _).trans
        (Eq.trans ?_ (ConcreteCategory.congr_hom ((toPushforward V F).hom.naturality _) _).symm)
      refine (congrArg (((incl V).obj F).obj.map _) (ht x)).trans
        (Eq.trans ?_ (congrArg (((incl V).obj F).obj.map _) (ht y)).symm)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      rfl
    obtain ⟨u, hu, -⟩ := ((lowerShriek V).obj F).existsUnique_gluing' W U r hcov t hcomp
    refine ⟨u, ((incl V).obj F).eq_of_locally_eq' W U r hcov _ _ fun x => ?_⟩
    refine (ConcreteCategory.congr_hom
      ((toPushforward V F).hom.naturality (r x).op) u).symm.trans ?_
    exact (congrArg ((toPushforward V F).hom.app (op (W x))) (hu x)).trans (ht x)

omit V in
lemma germ_eq_zero_iff (F : TopCat.Sheaf AddCommGrpCat.{u} X) {U : Opens X} {x : X} (hx : x ∈ U)
    (s : F.obj.obj (op U)) : TopCat.Presheaf.germ F.obj U x hx s = 0 ↔
      ∃ (W : Opens X) (_ : x ∈ W) (r : W ⟶ U), F.obj.map r.op s = 0 := by
  constructor
  · intro h
    obtain ⟨W, hW, r, r', h1⟩ :=
      TopCat.Presheaf.germ_eq F.obj x hx hx s 0 (h.trans (map_zero _).symm)
    exact ⟨W, hW, r, h1.trans (map_zero _)⟩
  · rintro ⟨W, hW, r, h⟩
    exact (TopCat.Presheaf.germ_res_apply F.obj r x hW s).symm.trans
      ((congrArg _ h).trans (map_zero _))

/-- The support in `U` of a section `s` of `F` over `U ∩ V`. -/
def support (F : ShOpen V) (U : Opens X)
    (s : F.obj.obj (op ((Opens.map V.inclusion').obj U))) : Set U :=
  {x | ∃ hx : x.val ∈ V, TopCat.Presheaf.germ F.obj ((Opens.map V.inclusion').obj U) ⟨x.val, hx⟩
    x.property s ≠ 0}

/-- PqCQM3Pcl6Q-14187 (3:56:27) [prop] For a sheaf `F` of abelian groups on an open subset `V` of
`X`, the sheaf `j_! F` is the extension by zero: `(j_! F)(U) ⊆ F(U ∩ V)` consists of the sections
whose support, closed in `U ∩ V`, is closed in `U`. -/
@[buffalo "PqCQM3Pcl6Q-14187"]
theorem mem_range_toPushforward_iff (F : ShOpen V) (U : Opens X)
    (s : F.obj.obj (op ((Opens.map V.inclusion').obj U))) :
    s ∈ Set.range ((toPushforward V F).hom.app (op U)) ↔ IsClosed (support V F U s) := by
  refine (mem_range_iff_germ V F U s).trans ?_
  constructor
  · intro h
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hxV : x.val ∈ V
    · have h1 : TopCat.Presheaf.germ F.obj ((Opens.map V.inclusion').obj U) ⟨x.val, hxV⟩
          x.property s = 0 := by
        by_contra h2
        exact hx ⟨hxV, h2⟩
      obtain ⟨W, hW, r, h2⟩ := (germ_eq_zero_iff F _ s).1 h1
      refine ⟨{y : U | ∃ hy : y.val ∈ V, (⟨y.val, hy⟩ : V) ∈ W}, ?_, ?_, ⟨hxV, hW⟩⟩
      · rintro y ⟨hy, hyW⟩ ⟨hy', h3⟩
        exact h3 ((germ_eq_zero_iff F _ s).2 ⟨W, hyW, r, h2⟩)
      · have h3 : IsOpen (V.inclusion' '' (W : Set ((Opens.toTopCat X).obj V))) :=
          V.isOpenEmbedding.isOpenMap _ W.isOpen
        have h4 : {y : U | ∃ hy : y.val ∈ V, (⟨y.val, hy⟩ : V) ∈ W} =
            Subtype.val ⁻¹' (V.inclusion' '' (W : Set ((Opens.toTopCat X).obj V))) := by
          ext y
          constructor
          · rintro ⟨hy, hyW⟩
            exact ⟨⟨y.val, hy⟩, hyW, rfl⟩
          · rintro ⟨z, hz, hzy⟩
            have hzy' : z.val = y.val := hzy
            have hy : y.val ∈ V := hzy' ▸ z.property
            have : (⟨y.val, hy⟩ : V) = z := Subtype.ext hzy'.symm
            exact ⟨hy, this ▸ hz⟩
        rw [h4]
        exact h3.preimage continuous_subtypeVal
    · obtain ⟨W, hW, r, h2⟩ := (germ_eq_zero_iff ((incl V).obj F) _ s).1 (h x.val x.property hxV)
      refine ⟨Subtype.val ⁻¹' W, ?_, W.isOpen.preimage continuous_subtypeVal, hW⟩
      rintro y hy ⟨hyV, h3⟩
      exact h3 ((germ_eq_zero_iff F _ s).2
        ⟨(Opens.map V.inclusion').obj W, hy, (Opens.map V.inclusion').map r, h2⟩)
  · intro h x hx hxV
    obtain ⟨W, hW, hWs⟩ := isOpen_induced_iff.1 h.isOpen_compl
    have hxW : x ∈ W := by
      have : (⟨x, hx⟩ : U) ∈ (support V F U s)ᶜ := fun ⟨h1, _⟩ => hxV h1
      rw [← hWs] at this
      exact this
    refine (germ_eq_zero_iff ((incl V).obj F) hx s).2 ⟨⟨W, hW⟩ ⊓ U, ⟨hxW, hx⟩,
      homOfLE inf_le_right, ?_⟩
    refine TopCat.Presheaf.section_ext F _ _ _ fun y hy => ?_
    refine Eq.trans ?_ (map_zero _).symm
    refine (TopCat.Presheaf.germ_res_apply F.obj ((Opens.map V.inclusion').map
      (homOfLE inf_le_right : (⟨W, hW⟩ : Opens X) ⊓ U ⟶ U)) y hy s).trans ?_
    by_contra h1
    have : (⟨y.val, hy.2⟩ : U) ∈ (support V F U s)ᶜ := by
      rw [← hWs]
      exact hy.1
    exact this ⟨y.property, h1⟩

omit V in
/-- PqCQM3Pcl6Q-14438 (4:00:38) [cex] For `U` an open subset of `X`, `U ≠ X`, the functor `j_!` of
the abelian sheaves is not the functor `j_!` of the sheaves of sets: the underlying sheaf of sets of
the extension by zero of an abelian sheaf `F` has non-empty stalks off `U` (they have one element),
whereas the stalks off `U` of a sheaf of sets `j_! G` are empty. -/
@[buffalo "PqCQM3Pcl6Q-14438"]
theorem not_iso_jShriek (U : Opens X) {x : X} (hx : x ∉ U) (F : ShOpen U)
    (G : TopCat.Sheaf (Type u) (Etale.totTop (Torsor.opEt U))) :
    Nonempty ((Torsor.stalkAt X x).obj ((forgetAb X).obj ((lowerShriek U).obj F))) ∧
      IsEmpty ((Torsor.stalkAt X x).obj ((Etale.jShriek U).obj G)) ∧
      IsEmpty ((forgetAb X).obj ((lowerShriek U).obj F) ≅ (Etale.jShriek U).obj G) := by
  have h1 : Nonempty ((Torsor.stalkAt X x).obj ((forgetAb X).obj ((lowerShriek U).obj F))) :=
    ⟨TopCat.Presheaf.germ ((forgetAb X).obj ((lowerShriek U).obj F)).obj ⊤ x trivial
      (show ((lowerShriek U).obj F).obj.obj (op ⊤) from 0)⟩
  have h2 := Etale.jShriek_stalk_isEmpty U G hx
  exact ⟨h1, h2, ⟨fun e => h2.false (((Torsor.stalkAt X x).map e.hom) h1.some)⟩⟩

end Lower

end Buffalo.Topos.AbSheaf
