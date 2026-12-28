/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.SoberTopos
public import Buffalo.CategoryTheory.ToposPart02c
public import Mathlib.CategoryTheory.Sites.Equivalence
import Grothendieck.Attr

/-!
# Buffalo, topos theory: sheaves on a space and on its sober space, essential points

## Main results

* `pushforwardEquiv`: a continuous map inducing a bijection on the open sets induces an equivalence
  between the categories of sheaves of sets;
* `sobEquiv`: `Sh(X) ≌ Sh(X̃)` for `X̃` the sober space attached to `X`;
* `irrFibreIso`: `F_Y`, for `Y ⊆ X` closed irreducible, is the stalk at the point `Y` of the sheaf
  on `X̃` attached to `F`;
* `stalk_products_iff`: the stalk functor at `x` commutes with products if and only if `x` has a
  smallest open neighbourhood.
* `isVeryDense_of_presheaf`: if `Sh(X)` is a category of presheaves, `X` sober, the essential
  points are very dense.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 6:57:25, 8:03:02, 8:10:27, and
  video `PqCQM3Pcl6Q`, 1:56:40, 2:48:55, 2:53:08
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite TypeCat

namespace Buffalo.Topos.Sober

open Buffalo.Topos.Part01 Buffalo.Topos.Part02 Buffalo.Topos.Part03

noncomputable section

variable {X Y : TopCat.{u}}

/-! ## Maps inducing a bijection on open sets -/

section OpensBijective

variable (f : X ⟶ Y) (hf : Function.Bijective (Opens.map f).obj)

include hf in
lemma opens_le_iff (U V : Opens Y) : (Opens.map f).obj U ≤ (Opens.map f).obj V ↔ U ≤ V := by
  refine ⟨fun h => ?_, fun h x hx => h hx⟩
  have h1 : (Opens.map f).obj (U ⊓ V) = (Opens.map f).obj U := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, h hx⟩⟩
  exact inf_eq_left.1 (hf.1 h1)

include hf in
lemma opensMap_isEquivalence : (Opens.map f).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun {U V} k => ⟨homOfLE ((opens_le_iff f hf U V).1 (leOfHom k)), Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun U => by
    obtain ⟨V, rfl⟩ := hf.2 U
    exact ⟨V, ⟨Iso.refl _⟩⟩⟩

include hf in
lemma isDenseSubsite : (Opens.map f).IsDenseSubsite (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology X) := by
  have := opensMap_isEquivalence f hf
  refine { isCoverDense' := ⟨fun U x hx => ?_⟩, functorPushforward_mem_iff := fun {V S} => ?_ }
  · obtain ⟨V, rfl⟩ := hf.2 U
    exact ⟨_, 𝟙 _, Presieve.in_coverByImage _ _, hx⟩
  · constructor
    · intro h
      let W : Opens Y := sSup {W | ∃ k : W ⟶ V, S k}
      have hW : V ≤ W := by
        rw [← opens_le_iff f hf]
        intro x hx
        obtain ⟨U, k, ⟨Z, a, b, ha, -⟩, hxU⟩ := h x hx
        exact Opens.mem_sSup.2 ⟨Z, ⟨a, ha⟩, leOfHom b hxU⟩
      intro y hy
      obtain ⟨Z, ⟨k, hk⟩, hyZ⟩ := Opens.mem_sSup.1 (hW hy)
      exact ⟨Z, k, hk, hyZ⟩
    · intro h x hx
      obtain ⟨Z, k, hk, hxZ⟩ := h (f x) hx
      exact ⟨_, (Opens.map f).map k, ⟨Z, k, 𝟙 _, hk, (Category.id_comp _).symm⟩, hxZ⟩

/-- A continuous map `f : X → Y` such that `V ↦ f⁻¹ V` is a bijection between the open sets induces
an equivalence between the categories of sheaves of sets, given by the direct image. -/
def pushforwardEquiv : TopCat.Sheaf (Type u) X ≌ TopCat.Sheaf (Type u) Y :=
  have := opensMap_isEquivalence f hf
  let e : Opens X ≌ Opens Y := (Opens.map f).asEquivalence.symm
  have : e.inverse.IsDenseSubsite (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
    isDenseSubsite f hf
  e.sheafCongr (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) (Type u)

/-- The functor of `pushforwardEquiv` is the direct image. -/
def pushforwardEquivIso : (pushforwardEquiv f hf).functor ≅ TopCat.Sheaf.pushforward (Type u) f :=
  Iso.refl _

include hf in
lemma pushforward_isEquivalence : (TopCat.Sheaf.pushforward (Type u) f).IsEquivalence :=
  Functor.isEquivalence_of_iso (pushforwardEquivIso f hf)

end OpensBijective

/-! ## The sober space attached to `X` -/

/-- The map `i : X → X̃`, `x ↦ closure {x}`. -/
def sobHom (X : TopCat.{u}) : X ⟶ TopCat.of (Sob X) := TopCat.ofHom ⟨sobMap, continuous_sobMap⟩

lemma sobHom_bijective (X : TopCat.{u}) : Function.Bijective (Opens.map (sobHom X)).obj :=
  (opensSobIso (Z := X)).bijective

/-- URU5jgTvjhU-28982 (8:03:02) [prop] `i_* : Sh(X) → Sh(X̃)` is an equivalence of categories, with
quasi-inverse `i^*`, for `i : X → X̃` the map to the sober space of the irreducible closed subsets
of `X`. -/
@[buffalo "URU5jgTvjhU-28982"]
theorem sob_isEquivalence (X : TopCat.{u}) :
    (TopCat.Sheaf.pushforward (Type u) (sobHom X)).IsEquivalence ∧
      (TopCat.Sheaf.pullback (Type u) (sobHom X)).IsEquivalence := by
  have h := pushforward_isEquivalence (sobHom X) (sobHom_bijective X)
  exact ⟨h, (TopMor.dir_isEquivalence_iff_inv (mor (sobHom X))).1 h⟩

/-- PqCQM3Pcl6Q-7000 (1:56:40) [prop] Spaces with homeomorphic sobrifications have equivalent
categories of sheaves. -/
@[buffalo "PqCQM3Pcl6Q-7000"]
def sheafEquivOfSob (h : Sob X ≃ₜ Sob Y) : TopCat.Sheaf (Type u) X ≌ TopCat.Sheaf (Type u) Y :=
  (pushforwardEquiv _ (sobHom_bijective X)).trans
    ((pushforwardEquiv (X := TopCat.of (Sob X)) (Y := TopCat.of (Sob Y))
      (TopCat.ofHom ⟨h, h.continuous⟩) ⟨fun _ _ hUV => Opens.ext
        (h.surjective.preimage_injective (congrArg SetLike.coe hUV)), fun U =>
          ⟨⟨h.symm ⁻¹' U, U.isOpen.preimage h.symm.continuous⟩, Opens.ext
            (h.toEquiv.preimage_symm_preimage U)⟩⟩).trans
      (pushforwardEquiv _ (sobHom_bijective Y)).symm)

/-- The stalk at the point `Y` of `X̃` of the direct image of `h_U` is empty unless `Y` meets
`U`. -/
lemma nonempty_stalk_pushforward (U : Opens X) (y : Sob X) :
    Nonempty ((stalkAt (X := TopCat.of (Sob X)) y).obj
      ((TopCat.Sheaf.pushforward (Type u) (sobHom X)).obj (opensSheaf U))) ↔
        ((y : Set X) ∩ U).Nonempty := by
  constructor
  · rintro ⟨g⟩
    obtain ⟨V, hV, s, -⟩ := TopCat.Presheaf.exists_germ_eq
      ((TopCat.Sheaf.pushforward (Type u) (sobHom X)).obj (opensSheaf U)).presheaf g
    have h1 : (Opens.map (sobHom X)).obj V ≤ U := leOfHom s
    obtain ⟨V, W, hW, rfl⟩ := V
    obtain ⟨x, hx, hxW⟩ := hV
    refine ⟨x, hx, h1 ?_⟩
    change x ∈ sobMap ⁻¹' tilde W
    rwa [sobMap_preimage_tilde hW]
  · intro h
    let V : Opens (TopCat.of (Sob X)) := ⟨tilde U, isOpen_tilde U.isOpen⟩
    have h1 : (Opens.map (sobHom X)).obj V ≤ U := fun x hx => by
      change x ∈ sobMap ⁻¹' tilde U at hx
      rwa [sobMap_preimage_tilde U.isOpen] at hx
    exact ⟨((TopCat.Sheaf.pushforward (Type u) (sobHom X)).obj (opensSheaf U)).presheaf.germ V y h
      (homOfLE h1)⟩

lemma nonempty_sheafFiber (Φ : GrothendieckTopology.Point.{u} (Opens.grothendieckTopology X))
    (U : Opens X) : Nonempty ((Φ.sheafFiber (A := Type u)).obj (opensSheaf U)) ↔
      Nonempty (Φ.fiber.obj U) := by
  constructor
  · rintro ⟨g⟩
    obtain ⟨V, a, s, -⟩ := Φ.toPresheafFiber_jointly_surjective (P := (opensSheaf U).obj) g
    exact ⟨Φ.fiber.map s a⟩
  · rintro ⟨a⟩
    exact ⟨Φ.toPresheafFiber U a (opensSheaf U).obj (𝟙 U)⟩

/-- URU5jgTvjhU-29427 (8:10:27) [prop] For `Y ⊆ X` closed irreducible, `F_Y` is the stalk at the
point `Y` of `X̃` of the sheaf `i_* F` on `X̃` corresponding to `F`. (And `F_Y = F_x` if `Y` is the
closure of `x`: `Part02.irrPoint_sobMap`.) -/
@[buffalo "URU5jgTvjhU-29427"]
theorem irrFibre_iso (y : Sob X) : Nonempty ((irrPoint y).sheafFiber (A := Type u) ≅
    TopCat.Sheaf.pushforward (Type u) (sobHom X) ⋙ stalkAt (X := TopCat.of (Sob X)) y) := by
  let E := pushforwardEquiv (sobHom X) (sobHom_bijective X)
  have h1 : PreservesFiniteLimits E.inverse :=
    ⟨fun _ _ _ => E.toAdjunction.rightAdjoint_preservesLimits.preservesLimitsOfShape⟩
  have h2 : PreservesColimitsOfSize.{u, u} E.inverse :=
    E.symm.toAdjunction.leftAdjoint_preservesColimits
  obtain ⟨⟨_⟩, ⟨_⟩⟩ := irrPoint_exact y
  have h3 : PreservesFiniteLimits (E.inverse ⋙ (irrPoint y).sheafFiber (A := Type u)) :=
    comp_preservesFiniteLimits _ _
  obtain ⟨z, ⟨α⟩⟩ := exists_iso_stalk (Y := TopCat.of (Sob X))
    (E.inverse ⋙ (irrPoint y).sheafFiber (A := Type u))
  have β : (irrPoint y).sheafFiber (A := Type u) ≅
      TopCat.Sheaf.pushforward (Type u) (sobHom X) ⋙ stalkAt (X := TopCat.of (Sob X)) z :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight E.unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.functor α.symm
  have hz : z = y := by
    refine Sob.ext (closed_eq_of_meets z.isClosed y.isClosed fun U hU => ?_)
    refine (nonempty_stalk_pushforward ⟨U, hU⟩ z).symm.trans (Iff.trans ?_
      ((nonempty_sheafFiber (irrPoint y) ⟨U, hU⟩).trans (nonempty_irrPoint y ⟨U, hU⟩)))
    exact (β.app (opensSheaf ⟨U, hU⟩)).toEquiv.nonempty_congr.symm
  subst hz
  exact ⟨β⟩

/-! ## Essential points -/

/-- URU5jgTvjhU-25045 (6:57:25) [prop] / PqCQM3Pcl6Q-10135 (2:48:55) [prop] The stalk functor at
`x` on the sheaves of sets commutes with products if and only if `x` has a smallest open
neighbourhood. (It then commutes with all limits.) No separation or sobriety hypothesis is
needed. -/
@[buffalo "URU5jgTvjhU-25045"]
theorem stalk_products_iff (x : X) :
    (∀ ι : Type u, Nonempty (PreservesLimitsOfShape (Discrete ι) (stalkAt x))) ↔
      ∃ U : Opens X, x ∈ U ∧ ∀ V : Opens X, x ∈ V → U ≤ V := by
  constructor
  · intro h
    let ι := {U : Opens X // x ∈ U}
    obtain ⟨_⟩ := h ι
    let F : ι → TopCat.Sheaf (Type u) X := fun U => opensSheaf U.val
    have : HasLimitsOfSize.{u, u} (TopCat.Sheaf (Type u) X) :=
      inferInstanceAs (HasLimitsOfSize.{u, u} (Sheaf (Opens.grothendieckTopology X) (Type u)))
    let l := isLimitFanMkObjOfIsLimit (stalkAt x) F _ (productIsProduct F)
    let c : Fan fun i => (stalkAt x).obj (F i) := Fan.mk PUnit.{u + 1} fun i => ↾fun _ =>
      (TopCat.Sheaf.presheaf (F i)).germ i.val x i.property (𝟙 i.val)
    let g : (stalkAt x).obj (∏ᶜ F) := l.lift c PUnit.unit
    obtain ⟨U, hU, s, -⟩ := (TopCat.Sheaf.presheaf (∏ᶜ F)).exists_germ_eq g
    exact ⟨U, hU, fun V hV => leOfHom ((Pi.π F ⟨V, hV⟩).hom.app (op U) s)⟩
  · rintro ⟨U, hU, h⟩ ι
    have h1 := stalk_preservesLimits hU h
    exact ⟨comp_preservesLimitsOfShape _ _⟩

/-- PqCQM3Pcl6Q-10135 (2:48:55) [prop] A point `x` of a space is essential (its fibre functor
commutes with small limits) if and only if `x` has a smallest open neighbourhood. -/
@[buffalo "PqCQM3Pcl6Q-10135"]
theorem essential_iff (x : X) : Nonempty (PreservesLimitsOfSize.{u, u} (stalkAt x)) ↔
    HasMinNbhd (X := X) x := by
  constructor
  · rintro ⟨_⟩
    exact (stalk_products_iff x).1 fun _ => ⟨inferInstance⟩
  · rintro ⟨U, hU, h⟩
    have h1 := stalk_preservesLimits hU h
    exact ⟨comp_preservesLimits _ _⟩

/-- URU5jgTvjhU-25045 (6:57:25) [prop], the case of closed points: if the points of `X` are closed,
the stalk functor at `x` commutes with products if and only if `x` is isolated. -/
@[buffalo "URU5jgTvjhU-25045"]
theorem stalk_products_iff_isolated [T1Space X] (x : X) :
    (∀ ι : Type u, Nonempty (PreservesLimitsOfShape (Discrete ι) (stalkAt x))) ↔
      IsOpen ({x} : Set X) := by
  rw [stalk_products_iff]
  constructor
  · rintro ⟨U, hU, h⟩
    convert U.isOpen
    refine (Set.singleton_subset_iff.2 hU).antisymm fun y hy => ?_
    by_contra hxy
    exact h ⟨{y}ᶜ, isOpen_compl_singleton⟩ (fun h' => hxy h'.symm) hy rfl
  · intro h
    exact ⟨⟨{x}, h⟩, rfl, fun V hV => Set.singleton_subset_iff.2 hV⟩

lemma subsingleton_map_opensSheaf (φ : TopCat.Sheaf (Type u) X ⥤ Type u)
    [PreservesFiniteLimits φ] (U : Opens X) : Subsingleton (φ.obj (opensSheaf U)) := by
  let t : opensSheaf U ⟶ ⊤_ (TopCat.Sheaf (Type u) X) := terminal.from _
  have : Mono t := ⟨fun a b _ => opensHom_ext (subsingleton_opensSheaf U) _ _⟩
  have hT : IsTerminal (φ.obj (⊤_ (TopCat.Sheaf (Type u) X))) := terminalIsTerminal.isTerminalObj φ
  have h1 := (mono_iff_injective (φ.map t)).1 inferInstance
  exact ⟨fun a b => h1 ((Types.isTerminalEquivUnique _ hT).instSubsingleton.elim _ _)⟩

/-- PqCQM3Pcl6Q-10388 (2:53:08) [thm], the converse direction: if `X` is quasi-sober and `Sh(X)` is
equivalent to the category of presheaves of sets on a small category, the essential points of `X`
are very dense. -/
@[buffalo "PqCQM3Pcl6Q-10388"]
theorem isVeryDense_of_presheaf [QuasiSober X] {C : Type u} [SmallCategory C]
    (E : TopCat.Sheaf (Type u) X ≌ (Cᵒᵖ ⥤ Type u)) :
    IsVeryDense {x : X | HasMinNbhd x} := by
  let φ (c : Cᵒᵖ) : TopCat.Sheaf (Type u) X ⥤ Type u :=
    E.functor ⋙ (evaluation Cᵒᵖ (Type u)).obj c
  have hl : PreservesLimitsOfSize.{u, u} E.functor :=
    E.symm.toAdjunction.rightAdjoint_preservesLimits
  have hc : PreservesColimitsOfSize.{u, u} E.functor :=
    E.toAdjunction.leftAdjoint_preservesColimits
  have h1 (c) : PreservesLimitsOfSize.{u, u} (φ c) := comp_preservesLimits _ _
  have h2 (c) : PreservesColimitsOfSize.{u, u} (φ c) := comp_preservesColimits _ _
  have h3 (c) : PreservesFiniteLimits (φ c) := PreservesLimitsOfSize.preservesFiniteLimits _
  have h4 (c) : ∃ x : X, Nonempty (stalkAt x ≅ φ c) := exists_iso_stalk (φ c)
  choose x α using h4
  have hx (c) : HasMinNbhd (X := X) (x c) :=
    (essential_iff _).1 ⟨preservesLimits_of_natIso (α c).some.symm⟩
  have hU (c) (U : Opens X) : Nonempty ((φ c).obj (opensSheaf U)) ↔ x c ∈ U :=
    ((α c).some.app (opensSheaf U)).toEquiv.nonempty_congr.symm.trans
      (nonempty_stalk_opensSheaf U (x c))
  rw [isVeryDense_iff]
  intro U V hUV
  let k : opensSheaf (U ⊓ V) ⟶ opensSheaf U := opensMap inf_le_left
  have h5 : IsIso (E.functor.map k) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro c
    refine (CategoryTheory.isIso_iff_bijective _).2 ⟨fun a b _ =>
      (subsingleton_map_opensSheaf (φ c) (U ⊓ V)).elim a b, fun b => ?_⟩
    have h6 : x c ∈ U := (hU c U).1 ⟨b⟩
    obtain ⟨a⟩ := (hU c (U ⊓ V)).2 ⟨h6, hUV ⟨h6, hx c⟩⟩
    exact ⟨a, (subsingleton_map_opensSheaf (φ c) U).elim _ _⟩
  have h7 : IsIso k := isIso_of_reflects_iso k E.functor
  exact (leOfHom ((inv k).hom.app (op U) (𝟙 U))).trans inf_le_right

/-- PqCQM3Pcl6Q-10388 (2:53:08) [thm] For `X` quasi-sober (for instance sober), `Sh(X)` is
equivalent to the category of presheaves of sets on a small category if and only if the set of the
essential points of `X` is very dense; the category can then be taken to be this set, ordered by
specialization (`Part03.sheafEquivOfVeryDense`). -/
@[buffalo "PqCQM3Pcl6Q-10388"]
theorem presheaf_iff_veryDense [QuasiSober X] :
    (∃ (C : Type u) (_ : SmallCategory C),
      Nonempty (TopCat.Sheaf (Type u) X ≌ (Cᵒᵖ ⥤ Type u))) ↔
        IsVeryDense {x : X | HasMinNbhd x} :=
  ⟨fun ⟨_, _, ⟨E⟩⟩ => isVeryDense_of_presheaf E, fun h =>
    ⟨EssCat X, inferInstance, ⟨sheafEquivOfVeryDense h⟩⟩⟩

end

end Buffalo.Topos.Sober
