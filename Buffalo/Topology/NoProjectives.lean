/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.ExtensionByZero
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Sheaves.Forget
public import Mathlib.Analysis.Normed.Module.Convex
import Grothendieck.Attr

/-!
# Buffalo, topos theory: `Ab(X)` has too few projectives

## Main results

Let `X` be a locally connected `T₁` space with a point which is not isolated, for instance `ℝ`.

* `not_enoughProjectives`: the category of abelian sheaves on `X` does not have enough projectives;
* `not_ab4Star`: the products are not exact in this category;
* `not_ab5Star`: the filtered limits are not exact in this category.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite Topology

noncomputable section

universe u

namespace Buffalo.Topos.AbSheaf

variable {X : TopCat.{u}}

/-! ### The constant sheaf `ℤ` -/

variable (X) in
/-- The presheaf of the locally constant functions with values in `ℤ`. -/
def intPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj U := AddCommGrpCat.of (LocallyConstant U.unop (ULift.{u} ℤ))
  map r := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom
    ⟨Set.inclusion (leOfHom r.unop), continuous_inclusion (leOfHom r.unop)⟩)

variable (X) in
/-- The sheaf `ℤ_X` of the locally constant functions with values in `ℤ`. -/
def intSheaf : TopCat.Sheaf AddCommGrpCat.{u} X :=
  ⟨intPresheaf X, by
    refine (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{u}) _).2 ?_
    refine TopCat.Presheaf.isSheaf_of_iso ?_ (Etale.locConstSheaf X (ULift.{u} ℤ)).property
    exact NatIso.ofComponents fun U => Equiv.toIso
      (show { f : U.unop → ULift.{u} ℤ // IsLocallyConstant f } ≃
          LocallyConstant U.unop (ULift.{u} ℤ) from
        { toFun f := ⟨f.val, f.property⟩
          invFun f := ⟨f.toFun, f.isLocallyConstant⟩
          left_inv _ := rfl
          right_inv _ := rfl })⟩

/-- The constant section `1` of `ℤ_X`. -/
def oneSec (U : Opens X) : (intSheaf X).obj.obj (op U) :=
  (LocallyConstant.const U (ULift.up 1) : LocallyConstant U (ULift.{u} ℤ))

lemma oneSec_map {U W : Opens X} (r : W ⟶ U) : (intSheaf X).obj.map r.op (oneSec U) = oneSec W :=
  rfl

/-- A section of `ℤ_X` over a connected open set which vanishes near a point is zero. -/
lemma intSheaf_eq_zero {U : Opens X} (hU : IsPreconnected (U : Set X))
    (s : (intSheaf X).obj.obj (op U)) {y : X} (hy : y ∈ U)
    (h : TopCat.Presheaf.germ (intSheaf X).obj U y hy s = 0) : s = 0 := by
  obtain ⟨W, hW, r, h1⟩ := (germ_eq_zero_iff (intSheaf X) hy s).1 h
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hU
  let f : LocallyConstant U (ULift.{u} ℤ) := s
  have h2 : f ⟨y, hy⟩ = 0 :=
    congrArg (fun g : LocallyConstant W (ULift.{u} ℤ) => g ⟨y, hW⟩) h1
  exact LocallyConstant.ext fun z => (f.apply_eq_of_preconnectedSpace z ⟨y, hy⟩).trans h2

lemma oneSec_ne_zero {U : Opens X} {x : X} (hx : x ∈ U) : oneSec U ≠ 0 := fun h => by
  have h1 := congrArg (fun g : LocallyConstant U (ULift.{u} ℤ) => (g ⟨x, hx⟩).down) h
  exact one_ne_zero h1

/-! ### The epimorphisms `ℤ_V ⊕ ℤ_{X ∖ {x}} → ℤ_X` -/

/-- The sheaf `ℤ_V`, extension by zero of the constant sheaf on `V`. -/
def zOf (V : Opens X) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (lowerShriek V).obj ((restr V).obj (intSheaf X))

/-- The canonical arrow `ℤ_V → ℤ_X`. -/
def zOfHom (V : Opens X) : zOf V ⟶ intSheaf X :=
  (lowerShriekAdj V).counit.app (intSheaf X)

lemma isIso_of_comp_eq_id {C : Type*} [Category* C] {A B : C} (a : A ⟶ B) (b : B ⟶ A) [IsIso a]
    (h : a ≫ b = 𝟙 A) : IsIso b := by
  rw [IsIso.eq_inv_of_hom_inv_id h]
  infer_instance

lemma isIso_st_zOfHom (V : Opens X) {x : X} (hx : x ∈ V) : IsIso ((st x).map (zOfHom V)) := by
  have := isIso_lowerShriekAdj_unit V
  have h2 : IsIso ((restr V).map (zOfHom V)) :=
    isIso_of_comp_eq_id ((lowerShriekAdj V).unit.app ((restr V).obj (intSheaf X))) _
      ((lowerShriekAdj V).right_triangle_components (intSheaf X))
  exact (NatIso.isIso_map_iff (leftAdjStalk _ (restrAdj V) ⟨x, hx⟩) _).1
    (inferInstanceAs (IsIso ((st _).map ((restr V).map (zOfHom V)))))

/-- For `U` connected and not contained in `V`, the image of `ℤ_V(U) → ℤ(U)` is zero. -/
lemma zOfHom_app_eq_zero (V : Opens X) {U : Opens X} (hU : IsPreconnected (U : Set X))
    (hUV : ¬ U ≤ V) (t : (zOf V).obj.obj (op U)) : (zOfHom V).hom.app (op U) t = 0 := by
  obtain ⟨y, hy, hyV⟩ := IsConcreteLE.not_le_iff_exists.1 hUV
  refine intSheaf_eq_zero hU _ hy ?_
  have : Subsingleton ((st y).obj (zOf V)) :=
    AddCommGrpCat.subsingleton_of_isZero (isZero_st_lowerShriek V _ hyV)
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U y hy (zOfHom V).hom t).symm.trans
    ((congrArg ((st y).map (zOfHom V)) (Subsingleton.elim _ 0)).trans (map_zero _))

section

variable [T1Space X] (x : X)

/-- The complement of a point. -/
def punct : Opens X := ⟨{x}ᶜ, isOpen_compl_singleton⟩

/-- The arrow `ℤ_V ⊕ ℤ_{X ∖ {x}} → ℤ_X`. -/
def cov (V : Opens X) : zOf V ⊞ zOf (punct x) ⟶ intSheaf X :=
  biprod.desc (zOfHom V) (zOfHom (punct x))

/-- If `V` contains `x`, the arrow `ℤ_V ⊕ ℤ_{X ∖ {x}} → ℤ_X` is an epimorphism. -/
lemma epi_cov (V : Opens X) (hx : x ∈ V) : Epi (cov x V) := by
  have h (y : X) : Epi ((st y).map (cov x V)) := by
    by_cases hy : y = x
    · subst hy
      have := isIso_st_zOfHom V hx
      have h1 : (st y).map biprod.inl ≫ (st y).map (cov y V) = (st y).map (zOfHom V) := by
        rw [← Functor.map_comp, cov, biprod.inl_desc]
      exact epi_of_epi_fac h1
    · have := isIso_st_zOfHom (punct x) (x := y) hy
      have h1 : (st y).map biprod.inr ≫ (st y).map (cov x V) = (st y).map (zOfHom (punct x)) := by
        rw [← Functor.map_comp, cov, biprod.inr_desc]
      exact epi_of_epi_fac h1
  have h0 (y : X) : IsZero ((st y).obj (cokernel (cov x V))) := by
    have : Epi ((st y).map (cokernel.π (cov x V))) := inferInstance
    have h2 : (st y).map (cov x V) ≫ (st y).map (cokernel.π (cov x V)) = 0 := by
      rw [← Functor.map_comp, cokernel.condition, Functor.map_zero]
    have h3 : (st y).map (cokernel.π (cov x V)) = 0 := by
      rw [← cancel_epi ((st y).map (cov x V)), h2, comp_zero]
    rw [IsZero.iff_id_eq_zero, ← cancel_epi ((st y).map (cokernel.π (cov x V))), h3, zero_comp,
      zero_comp]
  have h1 : IsZero (cokernel (cov x V)) :=
    (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 h0
  exact Preadditive.epi_of_isZero_cokernel _ h1

variable [LocallyConnectedSpace X]

/-- The key point: if `x` is not isolated, every open neighbourhood `W` of `x` admits an open
neighbourhood `V` of `x` such that the section `1` of `ℤ_X` over `W` is not in the image of
`ℤ_V ⊕ ℤ_{X ∖ {x}}`. -/
lemma exists_not_mem_range (hx : ¬ IsOpen ({x} : Set X)) {W : Opens X} (hW : x ∈ W) :
    ∃ V : Opens X, x ∈ V ∧ ∀ t : (zOf V ⊞ zOf (punct x)).obj.obj (op W),
      (cov x V).hom.app (op W) t ≠ oneSec W := by
  obtain ⟨U, hUW, hUo, hxU, hU⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    inferInstance x W (W.isOpen.mem_nhds hW)
  obtain ⟨y, hyU, hyx⟩ : ∃ y ∈ U, y ≠ x := by
    by_contra! h
    exact hx ((Set.singleton_subset_iff.2 hxU).antisymm (fun y hy => h y hy) ▸ hUo)
  refine ⟨punct y, fun h => hyx h.symm, fun t ht => ?_⟩
  let U' : Opens X := ⟨U, hUo⟩
  let r : U' ⟶ W := homOfLE hUW
  let t' : (zOf (punct y) ⊞ zOf (punct x)).obj.obj (op U') :=
    (zOf (punct y) ⊞ zOf (punct x)).obj.map r.op t
  have h1 : (cov x (punct y)).hom.app (op U') t' = oneSec U' :=
    (ConcreteCategory.congr_hom ((cov x (punct y)).hom.naturality r.op) t).trans
      (congrArg ((intSheaf X).obj.map r.op) ht)
  have h2 : cov x (punct y) = biprod.fst ≫ zOfHom (punct y) + biprod.snd ≫ zOfHom (punct x) :=
    biprod.desc_eq
  rw [h2] at h1
  refine oneSec_ne_zero (U := U') hxU (h1.symm.trans ?_)
  have h3 := zOfHom_app_eq_zero (punct y) (U := U') hU.isPreconnected
    (fun h => h hyU rfl) ((biprod.fst : _ ⟶ zOf (punct y)).hom.app (op U') t')
  have h4 := zOfHom_app_eq_zero (punct x) (U := U') hU.isPreconnected
    (fun h => h hxU rfl) ((biprod.snd : _ ⟶ zOf (punct x)).hom.app (op U') t')
  exact (congrArg₂ (· + ·) h3 h4).trans (add_zero _)

end

/-- An epimorphism of abelian sheaves is locally surjective. -/
lemma exists_section {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : F ⟶ G) [Epi φ] {U : Opens X}
    {x : X} (hx : x ∈ U) (s : G.obj.obj (op U)) :
    ∃ (W : Opens X) (_ : x ∈ W) (r : W ⟶ U) (t : F.obj.obj (op W)),
      φ.hom.app (op W) t = G.obj.map r.op s := by
  have h0 : Epi ((st x).map φ) := inferInstance
  obtain ⟨z, hz⟩ := (AddCommGrpCat.epi_iff_surjective _).1 h0
    (TopCat.Presheaf.germ G.obj U x hx s)
  obtain ⟨W, hW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.obj z
  have h3 := (TopCat.Presheaf.stalkFunctor_map_germ_apply W x hW φ.hom t).symm.trans hz
  obtain ⟨W', hW', r, r', h4⟩ := TopCat.Presheaf.germ_eq _ x hW hx _ _ h3
  exact ⟨W', hW', r', F.obj.map r.op t,
    (ConcreteCategory.congr_hom (φ.hom.naturality r.op) t).trans h4⟩

section

variable [T1Space X] [LocallyConnectedSpace X] (x : X) (hx : ¬ IsOpen ({x} : Set X))
include hx

/-- URU5jgTvjhU-12072 (3:21:12) [cex] In general `Ab(X)` does not have enough projectives: this is
the case when `X` is a locally connected `T₁` space with a point which is not isolated. -/
@[buffalo "URU5jgTvjhU-12072"]
theorem not_enoughProjectives : ¬ EnoughProjectives (TopCat.Sheaf AddCommGrpCat.{u} X) := by
  intro h
  let P := Projective.over (intSheaf X)
  obtain ⟨W, hW, r, s, hs⟩ := exists_section (Projective.π (intSheaf X)) (U := ⊤) (x := x) trivial
    (oneSec ⊤)
  obtain ⟨V, hV, h4⟩ := exists_not_mem_range x hx hW
  have := epi_cov x V hV
  refine h4 ((Projective.factorThru (Projective.π (intSheaf X)) (cov x V)).hom.app (op W) s) ?_
  exact (ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op W))
    (Projective.factorThru_comp (Projective.π (intSheaf X)) (cov x V))) s).trans hs

/-- URU5jgTvjhU-12072 (3:21:12) [cex] In general the products are not exact in `Ab(X)`. -/
@[buffalo "URU5jgTvjhU-12072"]
theorem not_ab4Star : ¬ AB4StarOfSize.{u} (TopCat.Sheaf AddCommGrpCat.{u} X) := by
  intro h
  let ι := {V : Opens X // x ∈ V}
  let F : Discrete ι ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
    Discrete.functor fun V => zOf V.val ⊞ zOf (punct x)
  let G : Discrete ι ⥤ TopCat.Sheaf AddCommGrpCat.{u} X := Discrete.functor fun _ => intSheaf X
  let φ : F ⟶ G := Discrete.natTrans fun V => cov x V.as.val
  have h1 (V : Discrete ι) : Epi (φ.app V) := epi_cov x V.as.val V.as.property
  have h2 : Epi φ := NatTrans.epi_of_epi_app φ
  have h3 : Epi (lim.map φ) := inferInstance
  let δ : intSheaf X ⟶ lim.obj G := limit.lift G ⟨_, Discrete.natTrans fun _ => 𝟙 _⟩
  obtain ⟨W, hW, r, t, ht⟩ := exists_section (lim.map φ) (U := ⊤) (x := x) trivial
    (δ.hom.app (op ⊤) (oneSec ⊤))
  obtain ⟨V, hV, h4⟩ := exists_not_mem_range x hx hW
  refine h4 ((limit.π F ⟨⟨V, hV⟩⟩).hom.app (op W) t) ?_
  have h5 : lim.map φ ≫ limit.π G ⟨⟨V, hV⟩⟩ = limit.π F ⟨⟨V, hV⟩⟩ ≫ cov x V := limMap_π _ _
  have h6 : δ ≫ limit.π G ⟨⟨V, hV⟩⟩ = 𝟙 _ :=
    limit.lift_π (⟨_, Discrete.natTrans fun _ => 𝟙 _⟩ : Cone G) _
  refine (ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op W)) h5) t).symm.trans ?_
  refine (congrArg ((limit.π G ⟨⟨V, hV⟩⟩).hom.app (op W)) ht).trans ?_
  refine (ConcreteCategory.congr_hom
    ((limit.π G ⟨⟨V, hV⟩⟩).hom.naturality r.op) (δ.hom.app (op ⊤) (oneSec ⊤))).trans ?_
  exact congrArg ((intSheaf X).obj.map r.op)
    (ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op ⊤)) h6) (oneSec ⊤))

/-- URU5jgTvjhU-12072 (3:21:12) [cex] In general the filtered limits are not exact in `Ab(X)`. -/
@[buffalo "URU5jgTvjhU-12072"]
theorem not_ab5Star : ¬ AB5StarOfSize.{u, u} (TopCat.Sheaf AddCommGrpCat.{u} X) :=
  have : HasFiniteBiproducts (TopCat.Sheaf AddCommGrpCat.{u} X) :=
    Abelian.hasFiniteBiproducts
  fun _ => not_ab4Star x hx (AB4Star.of_AB5Star _)

end

/-- URU5jgTvjhU-12072 (3:21:12) [cex] The case of the real line. -/
@[buffalo "URU5jgTvjhU-12072"]
theorem real_not_enoughProjectives :
    ¬ EnoughProjectives (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of ℝ)) ∧
      ¬ AB5StarOfSize.{0, 0} (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of ℝ)) :=
  have : T1Space (TopCat.of ℝ) := inferInstanceAs (T1Space ℝ)
  have : LocallyConnectedSpace (TopCat.of ℝ) := inferInstanceAs (LocallyConnectedSpace ℝ)
  have h3 : ¬ IsOpen ({(0 : ℝ)} : Set (TopCat.of ℝ)) := not_isOpen_singleton (X := ℝ) 0
  ⟨not_enoughProjectives _ h3, not_ab5Star _ h3⟩

end Buffalo.Topos.AbSheaf
