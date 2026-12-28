/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02c
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Topology.LocallyConstant.Algebra
public import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.Multiplicative
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 02 (zw): constant schemes

Entries `3ULFIl_2Wis-4291`, `_lTf_L0yvrU-9215`, `_lTf_L0yvrU-29527`, `_lTf_L0yvrU-29590`,
`_lTf_L0yvrU-29654` and `_lTf_L0yvrU-29781` of `docs/buffalo-groupes/index.tex`: the constant
scheme `M_S`, the disjoint union of copies of `S` indexed by `M` (`constScheme`).

## Main results

* `overConstEquiv`: the `S`-morphisms `X → M_S` are the locally constant maps `X → M`, i.e. the
  decompositions of `X` into open and closed pieces indexed by `M`.
* `constProdIso`, `constUnitIso`, `constGrpObj`: `M ↦ M_S` commutes with finite products and sends
  groups to groups over `S`.
* `finiteType_constScheme_iff`, `isAffine_constScheme_iff`: finiteness of `M_S`.
* `isMonHom_iff`, `homConstEquiv`: the homomorphisms `M_S → X` are the homomorphisms `M → X(S)`.
* `homConstGmEquiv`: `Hom_gr(M_S, 𝔾_{m,S}) = Hom(M, Γ(S, 𝒪_S)ˣ)`.

## References

* the Buffalo lectures on algebraic groups (1973), videos `_lTf_L0yvrU` and `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite

universe u

variable (M : Type u) (S : Scheme.{u})

/-- The constant scheme `M_S` as an `S`-scheme. -/
noncomputable abbrev constOver : Over S := Over.mk (Sigma.desc fun _ : M ↦ 𝟙 S)

variable {N : Type u} {M S}

/-- The section of `M_S` of index `m`. -/
noncomputable def constPt (m : M) : 𝟙_ (Over S) ⟶ constOver M S :=
  Over.homMk (Sigma.ι (fun _ : M ↦ S) m) (Sigma.ι_comp_desc _ _)

theorem constOver_hom_ext {X : Over S} {φ ψ : constOver M S ⟶ X}
    (h : ∀ m, constPt m ≫ φ = constPt m ≫ ψ) : φ = ψ :=
  Over.OverMorphism.ext (Sigma.hom_ext _ _ fun m ↦ congrArg CommaMorphism.left (h m))

/-- The index in `M` of the component of a point of `M_S`. -/
noncomputable def constIndex : LocallyConstant (constScheme M S) M where
  toFun x := ((sigmaMk fun _ : M ↦ S).symm x).1
  isLocallyConstant := by
    let _ : TopologicalSpace M := ⊥
    have : DiscreteTopology M := ⟨rfl⟩
    refine (IsLocallyConstant.iff_continuous _).2 (Continuous.comp ?_ (Homeomorph.continuous _))
    exact continuous_sigma fun m ↦ continuous_const

theorem constIndex_ι (m : M) (s : S) : constIndex (Sigma.ι (fun _ : M ↦ S) m s) = m := by
  change ((sigmaMk fun _ : M ↦ S).symm _).1 = m
  rw [← sigmaMk_mk, Homeomorph.symm_apply_apply]

theorem mem_range_of_constIndex {x : constScheme M S} {m : M} (h : constIndex x = m) :
    x ∈ Set.range (Sigma.ι (fun _ : M ↦ S) m) := by
  obtain ⟨⟨n, s⟩, rfl⟩ := (sigmaMk fun _ : M ↦ S).surjective x
  rw [sigmaMk_mk] at h ⊢
  rw [constIndex_ι] at h
  exact h ▸ ⟨s, rfl⟩

/-- The piece of `X` where a locally constant map takes the value `m`. -/
def pieceOpen {X : Scheme.{u}} (c : LocallyConstant X M) (m : M) : X.Opens :=
  ⟨c ⁻¹' {m}, c.isLocallyConstant.isOpen_fiber m⟩

theorem hom_ext_pieces {X Y : Scheme.{u}} (c : LocallyConstant X M) {φ ψ : X ⟶ Y}
    (h : ∀ m, (pieceOpen c m).ι ≫ φ = (pieceOpen c m).ι ≫ ψ) : φ = ψ :=
  Scheme.hom_ext_of_forall _ _ fun x ↦ ⟨pieceOpen c (c x), rfl, h _⟩

/-- `X` is the disjoint union of the pieces of a locally constant map: morphisms on the pieces
define a morphism on `X`. -/
theorem exists_glue {X Y : Scheme.{u}} (c : LocallyConstant X M)
    (g : ∀ m, (pieceOpen c m : Scheme.{u}) ⟶ Y) :
    ∃ φ : X ⟶ Y, ∀ m, (pieceOpen c m).ι ≫ φ = g m := by
  have hcov : TopologicalSpace.IsOpenCover (pieceOpen c) := by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    exact fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨c x, rfl⟩
  have hcomp (m n : M) : pullback.fst (pieceOpen c m).ι (pieceOpen c n).ι ≫ g m =
      pullback.snd _ _ ≫ g n := by
    by_cases h : m = n
    · subst h
      rw [(cancel_mono _).1 (pullback.condition (f := (pieceOpen c m).ι))]
    · have : IsEmpty (pullback (pieceOpen c m).ι (pieceOpen c n).ι : Scheme) := by
        refine ⟨fun z ↦ h ?_⟩
        have h1 : c ((pieceOpen c m).ι (pullback.fst _ (pieceOpen c n).ι z)) = m :=
          (pullback.fst (pieceOpen c m).ι (pieceOpen c n).ι z).property
        have h2 : c ((pieceOpen c n).ι (pullback.snd (pieceOpen c m).ι _ z)) = n :=
          (pullback.snd (pieceOpen c m).ι (pieceOpen c n).ι z).property
        rw [← Scheme.Hom.comp_apply] at h1 h2
        rw [pullback.condition] at h1
        exact h1.symm.trans h2
      exact isInitialOfIsEmpty.hom_ext _ _
  exact ⟨(X.openCoverOfIsOpenCover _ hcov).glueMorphisms g hcomp, fun m ↦
    Scheme.Cover.ι_glueMorphisms (X.openCoverOfIsOpenCover _ hcov) g hcomp m⟩

theorem exists_ofLocallyConstant (X : Over S) (c : LocallyConstant X.left M) :
    ∃ φ : X ⟶ constOver M S, ∀ m, (pieceOpen c m).ι ≫ φ.left =
      (pieceOpen c m).ι ≫ X.hom ≫ Sigma.ι (fun _ : M ↦ S) m := by
  obtain ⟨φ, hφ⟩ := exists_glue c
    fun m ↦ (pieceOpen c m).ι ≫ X.hom ≫ Sigma.ι (fun _ : M ↦ S) m
  refine ⟨Over.homMk φ (hom_ext_pieces c fun m ↦ ?_), hφ⟩
  rw [← Category.assoc, hφ]
  simp

/-- The locally constant map `X → M` defined by an `S`-morphism `X → M_S`. -/
noncomputable def indexOf {X : Over S} (φ : X ⟶ constOver M S) : LocallyConstant X.left M :=
  constIndex.comap ⟨φ.left, φ.left.continuous⟩

theorem indexOf_apply {X : Over S} (φ : X ⟶ constOver M S) (x : X.left) :
    indexOf φ x = constIndex (φ.left x) := rfl

theorem piece_indexOf {X : Over S} (φ : X ⟶ constOver M S) (m : M) :
    (pieceOpen (indexOf φ) m).ι ≫ φ.left =
      (pieceOpen (indexOf φ) m).ι ≫ X.hom ≫ Sigma.ι (fun _ : M ↦ S) m := by
  set f := (pieceOpen (indexOf φ) m).ι
  have h : Set.range (f ≫ φ.left) ⊆ Set.range (Sigma.ι (fun _ : M ↦ S) m) := by
    rintro _ ⟨x, rfl⟩
    exact mem_range_of_constIndex x.property
  have h1 := IsOpenImmersion.lift_fac (Sigma.ι (fun _ : M ↦ S) m) (f ≫ φ.left) h
  have h2 : IsOpenImmersion.lift (Sigma.ι (fun _ : M ↦ S) m) (f ≫ φ.left) h = f ≫ X.hom := by
    rw [← Category.comp_id (IsOpenImmersion.lift _ _ _),
      ← Sigma.ι_comp_desc (fun _ : M ↦ 𝟙 S) m, ← Category.assoc, h1, Category.assoc]
    exact congrArg (f ≫ ·) (Over.w φ)
  rw [← h1, h2, Category.assoc]

theorem indexOf_injective {X : Over S} :
    Function.Injective (indexOf : (X ⟶ constOver M S) → LocallyConstant X.left M) := by
  intro φ ψ h
  refine Over.OverMorphism.ext (hom_ext_pieces (indexOf φ) fun m ↦ ?_)
  rw [piece_indexOf, h, piece_indexOf]

theorem indexOf_surjective {X : Over S} :
    Function.Surjective (indexOf : (X ⟶ constOver M S) → LocallyConstant X.left M) := by
  intro c
  obtain ⟨φ, hφ⟩ := exists_ofLocallyConstant X c
  refine ⟨φ, LocallyConstant.ext fun x ↦ ?_⟩
  let y : (pieceOpen c (c x) : Scheme.{u}) := ⟨x, rfl⟩
  have h1 : φ.left ((pieceOpen c (c x)).ι y) =
      Sigma.ι (fun _ : M ↦ S) (c x) (X.hom ((pieceOpen c (c x)).ι y)) := by
    rw [← Scheme.Hom.comp_apply, hφ]; rfl
  exact (congrArg constIndex h1).trans (constIndex_ι _ _)

/-- 3ULFIl_2Wis-4291 (1:11:31) [prop] The `S`-morphisms from `X` to the constant scheme `M_S` are
the locally constant maps `X → M`, i.e. the decompositions `X = ∐ X_m` into open and closed
pieces indexed by `M`. The base `S` is any scheme. -/
@[buffalo "3ULFIl_2Wis-4291"]
noncomputable def overConstEquiv (X : Over S) :
    (X ⟶ constOver M S) ≃ LocallyConstant X.left M :=
  Equiv.ofBijective indexOf ⟨indexOf_injective, indexOf_surjective⟩

theorem overConstEquiv_apply {X : Over S} (φ : X ⟶ constOver M S) :
    overConstEquiv X φ = indexOf φ := rfl

theorem indexOf_comp {X Y : Over S} (f : X ⟶ Y) (φ : Y ⟶ constOver M S) :
    indexOf (f ≫ φ) = (indexOf φ).comap ⟨f.left, f.left.continuous⟩ := by
  ext x
  change constIndex ((f ≫ φ).left x) = constIndex (φ.left (f.left x))
  rw [← Scheme.Hom.comp_apply, Over.comp_left]

theorem indexOf_constPt (m : M) (x : (𝟙_ (Over S)).left) :
    indexOf (constPt m : 𝟙_ (Over S) ⟶ constOver M S) x = m :=
  constIndex_ι m _

/-! ## Products and groups -/

/-- The morphism `M_S → N_S` defined by a map `M → N`. -/
noncomputable def constMap (f : M → N) : constOver M S ⟶ constOver N S :=
  (overConstEquiv _).symm (LocallyConstant.map f (indexOf (𝟙 _)))

theorem indexOf_constMap (f : M → N) :
    indexOf (constMap f : constOver M S ⟶ _) = LocallyConstant.map f (indexOf (𝟙 _)) :=
  (overConstEquiv _).apply_symm_apply _

theorem indexOf_comp_constMap {X : Over S} (φ : X ⟶ constOver M S) (f : M → N) :
    indexOf (φ ≫ constMap f) = LocallyConstant.map f (indexOf φ) := by
  rw [indexOf_comp, indexOf_constMap]
  rfl

/-- `M ↦ M_S` is a functor. -/
theorem constMap_comp {P : Type u} (f : M → N) (g : N → P) :
    (constMap f ≫ constMap g : constOver M S ⟶ _) = constMap (g ∘ f) :=
  indexOf_injective (by rw [indexOf_comp_constMap, indexOf_constMap, indexOf_constMap]; rfl)

theorem constMap_id : (constMap id : constOver M S ⟶ _) = 𝟙 _ :=
  indexOf_injective (by rw [indexOf_constMap]; rfl)

theorem constPt_constMap (m : M) (f : M → N) :
    (constPt m ≫ constMap f : 𝟙_ (Over S) ⟶ _) = constPt (f m) :=
  indexOf_injective (LocallyConstant.ext fun x ↦ by
    rw [indexOf_comp_constMap, LocallyConstant.map_apply, Function.comp_apply, indexOf_constPt,
      indexOf_constPt])

variable (M S N) in
/-- The canonical morphism `(M × N)_S → M_S ×_S N_S`. -/
noncomputable def constProd : constOver (M × N) S ⟶ constOver M S ⊗ constOver N S :=
  lift (constMap Prod.fst) (constMap Prod.snd)

/-- _lTf_L0yvrU-29527 (8:12:07) [def] `M ↦ M_S` commutes with products:
`(M × N)_S = M_S ×_S N_S`. -/
@[buffalo "_lTf_L0yvrU-29527"]
instance isIso_constProd : IsIso (constProd M S N) := by
  refine isIso_of_yoneda_map_bijective _ fun X ↦ ⟨fun φ ψ h ↦ ?_, fun φ ↦ ?_⟩
  · have h1 := congrArg (fun f ↦ indexOf (f ≫ fst _ _)) h
    have h2 := congrArg (fun f ↦ indexOf (f ≫ snd _ _)) h
    simp only [constProd, Category.assoc, lift_fst, lift_snd, indexOf_comp_constMap] at h1 h2
    exact indexOf_injective (LocallyConstant.ext fun x ↦
      Prod.ext (LocallyConstant.congr_fun h1 x) (LocallyConstant.congr_fun h2 x))
  · let c : LocallyConstant X.left (M × N) :=
      ⟨fun x ↦ (indexOf (φ ≫ fst _ _) x, indexOf (φ ≫ snd _ _) x),
        (indexOf (φ ≫ fst _ _)).isLocallyConstant.prodMk
          (indexOf (φ ≫ snd _ _)).isLocallyConstant⟩
    obtain ⟨ψ, hψ⟩ := indexOf_surjective c
    refine ⟨ψ, CartesianMonoidalCategory.hom_ext _ _ (indexOf_injective ?_)
      (indexOf_injective ?_)⟩
    · rw [constProd, Category.assoc, lift_fst, indexOf_comp_constMap, hψ]; rfl
    · rw [constProd, Category.assoc, lift_snd, indexOf_comp_constMap, hψ]; rfl

/-- _lTf_L0yvrU-29527 (8:12:07) [def] The constant scheme of a point is the final object `S`. -/
@[buffalo "_lTf_L0yvrU-29527"]
instance isIso_constUnit : IsIso (toUnit (constOver PUnit.{u + 1} S)) :=
  ⟨constPt PUnit.unit, constOver_hom_ext fun _ ↦ by
    rw [← Category.assoc, toUnit_unique (constPt _ ≫ toUnit _) (𝟙 _), Category.id_comp,
      Category.comp_id], toUnit_unique _ _⟩

theorem constPt_constProd (m : M) (n : N) :
    (constPt (m, n) ≫ constProd M S N) = lift (constPt m) (constPt n) := by
  rw [constProd, comp_lift, constPt_constMap, constPt_constMap]

theorem constProd_hom_ext {X : Over S} {φ ψ : constOver M S ⊗ constOver N S ⟶ X}
    (h : ∀ m n, lift (constPt m) (constPt n) ≫ φ = lift (constPt m) (constPt n) ≫ ψ) : φ = ψ := by
  rw [← cancel_epi (constProd M S N)]
  refine constOver_hom_ext fun p ↦ ?_
  rw [← Category.assoc, ← Category.assoc, constPt_constProd, h]

/-- The composition law of `M_S` defined by a composition law of `M`. -/
noncomputable def constMul [Mul M] : constOver M S ⊗ constOver M S ⟶ constOver M S :=
  inv (constProd M S M) ≫ constMap fun p ↦ p.1 * p.2

theorem constPt_mul [Mul M] (m n : M) :
    (lift (constPt m) (constPt n) ≫ constMul : 𝟙_ (Over S) ⟶ _) = constPt (m * n) := by
  rw [← constPt_constProd, constMul, Category.assoc, IsIso.hom_inv_id_assoc, constPt_constMap]

/-- _lTf_L0yvrU-29781 (8:16:21) [prop] The `S`-morphisms `M_S → X` are the maps from `M` to the
set `Γ(S, X)` of sections of `X`. -/
@[buffalo "_lTf_L0yvrU-29781"]
noncomputable def constSectionsEquiv (X : Over S) :
    (constOver M S ⟶ X) ≃ (M → (𝟙_ (Over S) ⟶ X)) where
  toFun φ m := constPt m ≫ φ
  invFun ψ := Over.homMk (Sigma.desc fun m ↦ (ψ m).left) (Sigma.hom_ext _ _ fun m ↦ by simp)
  left_inv φ := constOver_hom_ext fun m ↦ Over.OverMorphism.ext (Sigma.ι_comp_desc _ _)
  right_inv ψ := funext fun m ↦ Over.OverMorphism.ext (Sigma.ι_comp_desc _ _)

/-- _lTf_L0yvrU-29781 (8:16:21) [prop] A morphism `M_S → X` is compatible with the composition laws
of `M` and of `X` if and only if the map `M → Γ(S, X)` is. -/
@[buffalo "_lTf_L0yvrU-29781"]
theorem constMul_comp_iff [Mul M] {X : Over S} (μX : X ⊗ X ⟶ X) (φ : constOver M S ⟶ X) :
    constMul ≫ φ = (φ ⊗ₘ φ) ≫ μX ↔ ∀ m n : M,
      constSectionsEquiv X φ (m * n) =
        lift (constSectionsEquiv X φ m) (constSectionsEquiv X φ n) ≫ μX := by
  have key (m n : M) : lift (constPt m) (constPt n) ≫ (φ ⊗ₘ φ) ≫ μX =
      lift (constSectionsEquiv X φ m) (constSectionsEquiv X φ n) ≫ μX := by
    rw [← Category.assoc, lift_map]; rfl
  refine ⟨fun h m n ↦ ?_, fun h ↦ constProd_hom_ext fun m n ↦ ?_⟩
  · rw [← key, ← h, ← Category.assoc, constPt_mul]; rfl
  · rw [key, ← h, ← Category.assoc, constPt_mul]; rfl

section Groups

variable [Group M]

variable (M S) in
/-- The functor in groups `X ↦ {locally constant maps X → M}`. -/
def locConstFunctor : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (LocallyConstant X.unop.left M)
  map f := GrpCat.ofHom (LocallyConstant.comapMonoidHom ⟨f.unop.left, f.unop.left.continuous⟩)

variable (M S) in
/-- `M_S` represents the functor of locally constant maps. -/
noncomputable def constRepr : (locConstFunctor M S ⋙ forget _).RepresentableBy (constOver M S) where
  homEquiv := overConstEquiv _
  homEquiv_comp f φ := indexOf_comp f φ

/-- _lTf_L0yvrU-29527 (8:12:07) [def] If `M` is a group, `M_S` is a group scheme over `S`. -/
@[buffalo "_lTf_L0yvrU-29527"]
noncomputable instance constGrpObj : GrpObj (constOver M S) :=
  GrpObj.ofRepresentableBy _ (locConstFunctor M S) (constRepr M S)

theorem indexOf_mul {X : Over S} (φ ψ : X ⟶ constOver M S) :
    indexOf (φ * ψ) = indexOf φ * indexOf ψ := by
  rw [Hom.mul_def]
  have h : indexOf (μ[constOver M S]) = indexOf (fst _ _) * indexOf (snd _ _) :=
    (overConstEquiv _).apply_symm_apply _
  rw [indexOf_comp, h]
  ext x
  change indexOf (fst _ _) ((lift φ ψ).left x) * indexOf (snd _ _) ((lift φ ψ).left x) = _
  have h1 := congrArg (fun f ↦ indexOf f x) (lift_fst φ ψ)
  have h2 := congrArg (fun f ↦ indexOf f x) (lift_snd φ ψ)
  simp only [indexOf_comp] at h1 h2
  exact congrArg₂ (· * ·) h1 h2

/-- The multiplication of the group `M_S` is the one deduced from the multiplication of `M`. -/
theorem mul_eq_constMul : μ[constOver M S] = constMul :=
  constProd_hom_ext fun m n ↦ by
    rw [constPt_mul]
    refine indexOf_injective (LocallyConstant.ext fun x ↦ ?_)
    have := indexOf_mul (constPt m) (constPt n : 𝟙_ (Over S) ⟶ constOver M S)
    rw [Hom.mul_def] at this
    rw [this, LocallyConstant.mul_apply, indexOf_constPt, indexOf_constPt, indexOf_constPt]

/-- _lTf_L0yvrU-29781 (8:16:21) [prop] For a group scheme `X` over `S`, a morphism `M_S → X` is a
homomorphism if and only if the map `M → X(S)` is. -/
@[buffalo "_lTf_L0yvrU-29781"]
theorem isMonHom_iff {X : Over S} [GrpObj X] (φ : constOver M S ⟶ X) :
    IsMonHom φ ↔ ∀ m n : M, constSectionsEquiv X φ (m * n) =
      constSectionsEquiv X φ m * constSectionsEquiv X φ n := by
  refine Iff.trans ?_ (constMul_comp_iff μ[X] φ)
  rw [← mul_eq_constMul]
  refine ⟨fun h ↦ h.mul_hom, fun h ↦ ⟨?_, h⟩⟩
  have h1 := (constMul_comp_iff μ[X] φ).1 (mul_eq_constMul (M := M) ▸ h) 1 1
  rw [_root_.mul_one, ← Hom.mul_def] at h1
  have h2 := (mul_eq_left (a := constSectionsEquiv X φ (1 : M))).1 h1.symm
  have h3 : constPt (1 : M) = η[constOver M S] := by
    refine indexOf_injective (LocallyConstant.ext fun x ↦ (indexOf_constPt _ x).trans ?_)
    have h4 : indexOf η[constOver M S] = 1 := (overConstEquiv _).apply_symm_apply _
    rw [h4]; rfl
  rw [← h3]
  exact h2.trans (by rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp])

/-- _lTf_L0yvrU-29781 (8:16:21) [prop] The homomorphisms of group schemes `M_S → X` are the
homomorphisms of groups `M → X(S)`. -/
@[buffalo "_lTf_L0yvrU-29781"]
noncomputable def homConstEquiv (X : Over S) [GrpObj X] :
    {φ : constOver M S ⟶ X // IsMonHom φ} ≃ (M →* (𝟙_ (Over S) ⟶ X)) where
  toFun φ := MonoidHom.mk' (constSectionsEquiv X φ.val) ((isMonHom_iff _).1 φ.property)
  invFun f := ⟨(constSectionsEquiv X).symm f, (isMonHom_iff _).2 (by
    simp only [Equiv.apply_symm_apply]; exact map_mul f)⟩
  left_inv φ := Subtype.ext ((constSectionsEquiv X).symm_apply_apply _)
  right_inv f := MonoidHom.ext fun m ↦ congrFun ((constSectionsEquiv X).apply_symm_apply f) m

end Groups

/-! ## Finiteness -/

/-- The structure morphism `M_S → S`. -/
noncomputable abbrev constStr (M : Type u) (S : Scheme.{u}) : constScheme M S ⟶ S :=
  Sigma.desc fun _ ↦ 𝟙 S

theorem constStr_ι (m : M) (s : S) : constStr M S (Sigma.ι (fun _ : M ↦ S) m s) = s := by
  rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
  rfl

theorem finite_of_isCompact {K : Set (constScheme M S)} (hK : IsCompact K)
    (h : ∀ m, ∃ x ∈ K, constIndex x = m) : Finite M := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have h1 : IsCompact (constIndex '' K) :=
    hK.image ((IsLocallyConstant.iff_continuous _).1 (constIndex (S := S)).isLocallyConstant)
  have h2 : constIndex '' K = Set.univ := Set.eq_univ_of_forall h
  exact Set.finite_univ_iff.1 (h2 ▸ h1.finite_of_discrete)

/-- _lTf_L0yvrU-29590 (8:13:10) [prop] For `S` non-empty, `M_S → S` is quasi-compact if and only if
`M` is finite. -/
theorem quasiCompact_constScheme_iff [Nonempty S] : QuasiCompact (constStr M S) ↔ Finite M := by
  constructor
  · intro h
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain ⟨U, hU, hs, -⟩ := exists_isAffineOpen_mem_and_subset (X := S) (U := ⊤) (x := s) trivial
    refine finite_of_isCompact ((constStr M S).isCompact_preimage hU.isCompact) fun m ↦
      ⟨Sigma.ι (fun _ : M ↦ S) m s, ?_, constIndex_ι m s⟩
    change constStr M S (Sigma.ι (fun _ : M ↦ S) m s) ∈ U
    rwa [constStr_ι]
  · intro h
    refine ⟨fun U hU hc ↦ ?_⟩
    have : (constStr M S) ⁻¹' U = ⋃ m, Sigma.ι (fun _ : M ↦ S) m '' U := by
      ext x
      obtain ⟨⟨n, s⟩, rfl⟩ := (sigmaMk fun _ : M ↦ S).surjective x
      rw [sigmaMk_mk, Set.mem_preimage, constStr_ι, Set.mem_iUnion]
      refine ⟨fun hs ↦ ⟨n, s, hs, rfl⟩, ?_⟩
      rintro ⟨m, u, hu, h1⟩
      have h2 := congrArg (constStr M S) h1
      rw [constStr_ι, constStr_ι] at h2
      exact h2 ▸ hu
    rw [this]
    exact isCompact_iUnion fun m ↦ hc.image (Sigma.ι (fun _ : M ↦ S) m).continuous

/-- _lTf_L0yvrU-29590 (8:13:10) [prop] For `S` non-empty, `M_S → S` is of finite type if and only if
`M` is finite. -/
@[buffalo "_lTf_L0yvrU-29590"]
theorem finiteType_constScheme_iff [Nonempty S] :
    (LocallyOfFiniteType (constStr M S) ∧ QuasiCompact (constStr M S)) ↔ Finite M := by
  rw [quasiCompact_constScheme_iff]
  refine and_iff_right ?_
  have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType)
    (𝒰 := sigmaOpenCover fun _ : M ↦ S)]
  intro m
  have : (sigmaOpenCover fun _ : M ↦ S).f m ≫ constStr M S = 𝟙 S := Sigma.ι_comp_desc _ _
  rw [this]
  exact (inferInstance : LocallyOfFiniteType (𝟙 S))

/-- _lTf_L0yvrU-29590 (8:13:10) [prop] For `S` affine and non-empty, `M_S` is affine if and only if
`M` is finite. -/
@[buffalo "_lTf_L0yvrU-29590"]
theorem isAffine_constScheme_iff [Nonempty S] [IsAffine S] :
    IsAffine (constScheme M S) ↔ Finite M := by
  refine ⟨fun h ↦ ?_, fun h ↦ inferInstance⟩
  obtain ⟨s⟩ := ‹Nonempty S›
  exact finite_of_isCompact (K := Set.univ) isCompact_univ fun m ↦
    ⟨Sigma.ι (fun _ : M ↦ S) m s, trivial, constIndex_ι m s⟩

/-! ## The dual of a constant group -/

/-- The multiplicative group over `S` (Stacks project). -/
noncomputable def gmOver (S : Scheme.{u}) : Over S := (multiplicativeGroupBaseChange S).asOver S

noncomputable instance gmGrpObj (S : Scheme.{u}) : GrpObj (gmOver S) :=
  multiplicativeGroupBaseChangeGrpObj S

/-- The points of `𝔾_{m,S}` with values in `X` are the units of `Γ(X, 𝒪_X)`, as a group. -/
noncomputable def gmPoints (X : Over S) : (X ⟶ gmOver S) ≃* Γ(X.left, ⊤)ˣ :=
  ((baseChangePointsIsoGlobalUnits S).app (op X)).groupIsoToMulEquiv

/-- _lTf_L0yvrU-29654 (8:14:14) and _lTf_L0yvrU-9215 (2:33:35) [prop] For an abelian group `M`, the
homomorphisms of group schemes `M_S → 𝔾_{m,S}` over any scheme `S` are the homomorphisms
`M → Γ(S, 𝒪_S)ˣ`, i.e. the points of `D(M)` over `S`. -/
@[buffalo "_lTf_L0yvrU-29654", buffalo "_lTf_L0yvrU-9215"]
noncomputable def homConstGmEquiv (M : Type u) [CommGroup M] (S : Scheme.{u}) :
    {φ : constOver M S ⟶ gmOver S // IsMonHom φ} ≃ (M →* Γ(S, ⊤)ˣ) :=
  (homConstEquiv (gmOver S)).trans (gmPoints (𝟙_ (Over S))).monoidHomCongrRightEquiv

end Buffalo.Groupes.Part02
