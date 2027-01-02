/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart04f
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicGeometry.Sites.Representability
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, parts 04 and 05: functors of points over a base

The functor of points of schemes over a base `S` (and of `k`-schemes on `k`-algebras) is fully
faithful; colimits of Zariski sheaves restrict to colimits on the spaces of the schemes over `S`;
presheaves on schemes over `S` are equivalent to compatible systems of presheaves on the spaces of
the schemes over `S`; an open subfunctor of a representable functor is representable.

## References

* the Buffalo lectures on algebraic geometry (1973), 13 June 1973, video `thSz9ZHDK9o`,
  3:39:43–7:45:17 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

universe w u

namespace Buffalo.AG.Part04

noncomputable section

variable {S : Scheme.{u}}

/-! ### Functors of points over a base -/

/-- The functor of points of schemes over `S`, on affine schemes over `S`:
`X ↦ (R ↦ Hom_S(Spec R, X))`. -/
def ptsOverBase (S : Scheme.{u}) : Over S ⥤ (AffineOver S)ᵒᵖ ⥤ Type u :=
  (zariskiOver S).yoneda ⋙ (affineToOver S).sheafPushforwardContinuous (Type u) (zariskiAffine S)
    (zariskiOver S) ⋙ sheafToPresheaf _ _

theorem ptsOverBase_obj (X : Over S) (T : AffineOver S) :
    ((ptsOverBase S).obj X).obj (op T) = ((affineToOver S).obj T ⟶ X) :=
  rfl

instance : (ptsOverBase S).Full := by
  dsimp only [ptsOverBase]
  infer_instance

instance : (ptsOverBase S).Faithful := by
  dsimp only [ptsOverBase]
  infer_instance

section Algebras

variable (k : Type u) [CommRing k]

/-- The affine `k`-scheme of a `k`-algebra. -/
def specAlg : CommAlgCat.{u} k ⥤ (AffineOver (Spec (.of k)))ᵒᵖ where
  obj A := op (affineObj (Spec.map (CommRingCat.ofHom (algebraMap k A))))
  map {A B} f := Quiver.Hom.op (CostructuredArrow.homMk
    (Quiver.Hom.op (CommRingCat.ofHom f.hom.toRingHom)) (by
      change Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k A)) =
          Spec.map (CommRingCat.ofHom (algebraMap k B))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) f.hom.comp_algebraMap))
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (specAlg k).Faithful where
  map_injective {A B f g} h := by
    apply CommAlgCat.hom_ext
    apply AlgHom.toRingHom_injective
    exact congrArg (fun φ => φ.unop.left.unop.hom) h

instance : (specAlg k).Full where
  map_surjective {A B} f := by
    let φ : A →+* B := f.unop.left.unop.hom
    have h1 : Spec.map (CommRingCat.ofHom φ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k A)) =
          Spec.map (CommRingCat.ofHom (algebraMap k B)) := CostructuredArrow.w f.unop
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h1
    have h2 : φ.comp (algebraMap k A) = algebraMap k B :=
      congrArg (fun ψ => ψ.hom) (Spec.map_injective h1)
    refine ⟨CommAlgCat.ofHom { φ with commutes' := fun r => RingHom.congr_fun h2 r }, ?_⟩
    apply Quiver.Hom.unop_inj
    apply CostructuredArrow.hom_ext
    rfl

instance : (specAlg k).EssSurj where
  mem_essImage T := by
    let R : CommRingCat.{u} := T.unop.ring
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (R := .of k) (S := R) T.unop.hom
    let _ : Algebra k R := φ.hom.toAlgebra
    refine ⟨CommAlgCat.of k R, ⟨Iso.op (CostructuredArrow.isoMk (Iso.refl _) ?_)⟩⟩
    change Spec.map (𝟙 R) ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = T.unop.hom
    rw [← hφ, Spec.map_id, Category.id_comp]
    rfl

instance : (specAlg k).IsEquivalence where

/-- The functor of points of the schemes over `k`, on `k`-algebras:
`X ↦ (A ↦ X(A) = Hom_k(Spec A, X))`. -/
def ptsAlg : Over (Spec (.of k)) ⥤ CommAlgCat.{u} k ⥤ Type u :=
  ptsOverBase (Spec (.of k)) ⋙ (Functor.whiskeringLeft _ _ _).obj (specAlg k)

theorem ptsAlg_obj (X : Over (Spec (.of k))) (A : CommAlgCat.{u} k) :
    ((ptsAlg k).obj X).obj A =
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟶ X) :=
  rfl

/-- thSz9ZHDK9o-13183 (3:39:43) [prop] The functor associating to a `k`-scheme `X` the functor
`k' ↦ X(k')` on `k`-algebras is fully faithful. -/
@[buffalo "thSz9ZHDK9o-13183"]
theorem prop_13183_relative : (ptsAlg k).Full ∧ (ptsAlg k).Faithful := by
  constructor <;> dsimp only [ptsAlg] <;> infer_instance

/-- thSz9ZHDK9o-16404 (4:33:24) [prop] The functor of points of `k`-schemes with values in
`k`-algebras is fully faithful; two `k`-schemes with isomorphic functors of points are
isomorphic, by a unique isomorphism inducing the given one. -/
@[buffalo "thSz9ZHDK9o-16404"]
theorem prop_16404_relative (X Y : Over (Spec (.of k))) (e : (ptsAlg k).obj X ≅ (ptsAlg k).obj Y) :
    ∃! i : X ≅ Y, (ptsAlg k).mapIso i = e := by
  obtain ⟨_, _⟩ := prop_13183_relative k
  refine ⟨(ptsAlg k).preimageIso e, ?_, fun i hi => ?_⟩
  · ext1
    simp
  · ext1
    apply (ptsAlg k).map_injective
    rw [← hi]
    simp

end Algebras

end

end Buffalo.AG.Part04

namespace Buffalo.AG.Part05

open Buffalo.AG.Part04

noncomputable section

variable {S : Scheme.{u}}

/-! ### Colimits of Zariski sheaves -/

/-- thSz9ZHDK9o-26397 (7:19:57) [prop] For an inductive limit `F = lim F_i` in Zariski sheaves on
schemes over `S` and `X` over `S`, the restriction `F_X` to the topological space of `X` is the
inductive limit of the `(F_i)_X` in sheaves on that space. -/
@[buffalo "thSz9ZHDK9o-26397"]
theorem prop_26397 {J : Type*} [Category J] {F : J ⥤ Sheaf (zariskiOver S) (Type u)}
    {c : Cocone F} (hc : IsColimit c) (X : Over S) :
    Nonempty (IsColimit ((resOpens X).mapCocone c)) :=
  ⟨isColimitOfPreserves (resOpens X) hc⟩

/-! ### Open subfunctors -/

/-- An open subfunctor (more generally a relatively representable open immersion) of a
representable functor is representable. -/
theorem isRepresentable_of_presheaf {F G : Scheme.{u}ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hf : IsOpenImmersion.presheaf f) (hG : G.IsRepresentable) : F.IsRepresentable := by
  obtain ⟨X, ⟨hX⟩⟩ := hG
  let e : yoneda.obj X ≅ G := Functor.representableByEquiv hX
  have h := hf.rep.isPullback e.hom
  have h1 : IsIso (hf.rep.fst e.hom) := h.isIso_fst_of_isIso
  exact ⟨_, ⟨Functor.representableByEquiv.symm (asIso (hf.rep.fst e.hom))⟩⟩

/-- thSz9ZHDK9o-27917 (7:45:17) [prop] Let `F ⟶ h_S` be a Zariski sheaf over `S` and `U ⊂ S` an
open set: `U ×_S F ⟶ F` is an open immersion. If a Zariski sheaf `F` is the supremum of open
subfunctors `F_i`, then `F` is representable iff each `F_i` is. -/
@[buffalo "thSz9ZHDK9o-27917"]
theorem prop_27917_iff :
    (∀ (S : Scheme.{u}) (U : S.Opens) (F : Scheme.{u}ᵒᵖ ⥤ Type u) (p : F ⟶ yoneda.obj S),
      IsOpenImmersion.presheaf (pullback.snd (yoneda.map U.ι) p)) ∧
    ∀ (F : Sheaf Scheme.zariskiTopology.{u} (Type u)) {ι : Type u}
      (E : ι → Scheme.{u}ᵒᵖ ⥤ Type u) (f : ∀ i, E i ⟶ F.obj)
      (_ : ∀ i, IsOpenImmersion.presheaf (f i))
      (_ : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f)),
      F.obj.IsRepresentable ↔ ∀ i, (E i).IsRepresentable := by
  refine ⟨fun S U F p => ?_, fun F ι E f hf hs => ⟨fun h i =>
    isRepresentable_of_presheaf (f i) (hf i) h, fun h => ?_⟩⟩
  · have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda (C := Scheme.{u}))
      @IsOpenImmersion
    exact MorphismProperty.pullback_snd _ _
      (MorphismProperty.relative_map (F := yoneda) (inferInstance : IsOpenImmersion U.ι))
  · choose X hX using fun i => (h i).has_representation
    let e : ∀ i, yoneda.obj (X i) ≅ E i := fun i => Functor.representableByEquiv (hX i).some
    have hr := MorphismProperty.relative_respectsIso (F := yoneda (C := Scheme.{u}))
      @IsOpenImmersion
    have hf' : ∀ i, IsOpenImmersion.presheaf ((e i).hom ≫ f i) := fun i =>
      MorphismProperty.RespectsIso.precomp _ _ _ (hf i)
    have hs' : Presheaf.IsLocallySurjective Scheme.zariskiTopology
        (Sigma.desc fun i => (e i).hom ≫ f i) := by
      have : Sigma.desc (fun i => (e i).hom ≫ f i) =
          (Sigma.mapIso e).hom ≫ Sigma.desc f := by
        apply Sigma.hom_ext
        intro i
        simp
      rw [this]
      infer_instance
    exact Scheme.LocalRepresentability.isRepresentable hf'

/-! ### Presheaves as compatible systems of presheaves on the schemes over `S` -/

/-- The pairs `(X, U)` of a scheme `X` over `S` and an open set `U ⊂ X`. -/
structure OpenPair (S : Scheme.{u}) where
  /-- The scheme over `S`. -/
  X : Over S
  /-- The open set. -/
  U : X.left.Opens

/-- A morphism `(X, U) ⟶ (Y, V)` is a morphism `f : X ⟶ Y` over `S` with `f(U) ⊂ V`. -/
@[ext]
structure OpenPair.Hom (P Q : OpenPair S) where
  /-- The morphism of schemes over `S`. -/
  f : P.X ⟶ Q.X
  /-- The open set `U` is sent in `V`. -/
  le : P.U ≤ f.left ⁻¹ᵁ Q.U

instance : Category (OpenPair S) where
  Hom := OpenPair.Hom
  id P := ⟨𝟙 _, fun _ hx => hx⟩
  comp g h := ⟨g.f ≫ h.f, fun _ hx => h.le (g.le hx)⟩

/-- The morphism `U ⟶ V` induced by a morphism `(X, U) ⟶ (Y, V)`. -/
def pairMap {P Q : OpenPair S} (g : P ⟶ Q) : openObj P.X P.U ⟶ openObj Q.X Q.U :=
  (exists_fac_open Q.U (openIncl P.X P.U ≫ g.f) fun z => OpenPair.Hom.le g z.property).choose

theorem pairMap_incl {P Q : OpenPair S} (g : P ⟶ Q) :
    pairMap g ≫ openIncl Q.X Q.U = openIncl P.X P.U ≫ g.f :=
  (exists_fac_open Q.U (openIncl P.X P.U ≫ g.f) fun z => OpenPair.Hom.le g z.property).choose_spec

/-- The scheme `U` over `S` of a pair `(X, U)`. -/
@[implicit_reducible]
def pairToOver (S : Scheme.{u}) : OpenPair S ⥤ Over S where
  obj P := openObj P.X P.U
  map g := pairMap g
  map_id P := by
    rw [← cancel_mono (openIncl _ _)]
    exact (pairMap_incl (𝟙 P)).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  map_comp {P Q R} g h := by
    rw [← cancel_mono (openIncl _ _), Category.assoc, pairMap_incl, pairMap_incl,
      ← Category.assoc, pairMap_incl, Category.assoc]
    rfl

theorem pairToOver_map_incl {P Q : OpenPair S} (g : P ⟶ Q) :
    (pairToOver S).map g ≫ openIncl Q.X Q.U = openIncl P.X P.U ≫ g.f :=
  pairMap_incl g

/-- The pair `(X, X)`. -/
@[implicit_reducible]
def overToPair (S : Scheme.{u}) : Over S ⥤ OpenPair S where
  obj X := ⟨X, ⊤⟩
  map g := ⟨g, fun _ _ => trivial⟩

/-- For a morphism `f : Y ⟶ X` over `S` which is an open immersion and `U ⊂ Y`, the morphism
`(Y, U) ⟶ (X, f(U))`. -/
def imagePair {X Y : Over S} (f : Y ⟶ X) [IsOpenImmersion f.left] (U : Y.left.Opens) :
    (⟨Y, U⟩ : OpenPair S) ⟶ ⟨X, f.left ''ᵁ U⟩ :=
  ⟨f, fun x hx => ⟨x, hx, rfl⟩⟩

/-- A system of presheaves `P_X` on the spaces of the schemes `X` over `S`, functorial in `X`
(a presheaf on the pairs `(X, U)`), is compatible with open immersions if for every open
immersion `f : Y ⟶ X` over `S` the morphism `P_X|_Y ⟶ P_Y` is an isomorphism, i.e. all the maps
`P_X(f(U)) ⟶ P_Y(U)` are bijective. -/
def IsCompatibleSystem (S : Scheme.{u}) : ObjectProperty ((OpenPair S)ᵒᵖ ⥤ Type w) :=
  fun P => ∀ {X Y : Over S} (f : Y ⟶ X) [IsOpenImmersion f.left] (U : Y.left.Opens),
    IsIso (P.map (imagePair f U).op)

/-- The system of presheaves `F_X : U ↦ F(U)` of a presheaf `F` on schemes over `S`. -/
def toSystem (S : Scheme.{u}) :
    ((Over S)ᵒᵖ ⥤ Type w) ⥤ (IsCompatibleSystem.{w} S).FullSubcategory :=
  (IsCompatibleSystem.{w} S).lift ((Functor.whiskeringLeft _ _ _).obj (pairToOver S).op) (by
    intro F X Y f _ U
    have h : IsIso ((pairToOver S).map (imagePair f U)) := by
      have : IsOpenImmersion (openIncl Y U ≫ f).left :=
        inferInstanceAs (IsOpenImmersion ((openIncl Y U).left ≫ f.left))
      obtain ⟨l, hl⟩ := exists_fac_over (openIncl Y U ≫ f) (openIncl X (f.left ''ᵁ U)) (by
        rw [range_openIncl]
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩)
      have hm : Mono (openIncl Y U ≫ f) := by
        have : Mono (openIncl Y U ≫ f).left := inferInstance
        exact Over.mono_of_mono_left _
      have e := pairToOver_map_incl (imagePair f U)
      refine ⟨l, ?_, ?_⟩
      · rw [← cancel_mono (openIncl Y U ≫ f), Category.assoc, hl, Category.id_comp]
        exact e
      · rw [← cancel_mono (openIncl X (f.left ''ᵁ U)), Category.assoc, Category.id_comp]
        exact (congrArg (l ≫ ·) e).trans hl
    change IsIso (F.map ((pairToOver S).map (imagePair f U)).op)
    infer_instance)

/-- The presheaf `X ↦ P_X(X)` of a system. -/
def ofSystem (S : Scheme.{u}) :
    (IsCompatibleSystem.{w} S).FullSubcategory ⥤ ((Over S)ᵒᵖ ⥤ Type w) :=
  (IsCompatibleSystem.{w} S).ι ⋙ (Functor.whiskeringLeft _ _ _).obj (overToPair S).op

instance (X : Over S) : IsIso (openIncl X ⊤) := by
  obtain ⟨l, hl⟩ := exists_fac_open (X := X) ⊤ (𝟙 X) fun _ => trivial
  exact ⟨l, by rw [← cancel_mono (openIncl X ⊤), Category.assoc, hl, Category.comp_id,
    Category.id_comp], hl⟩

/-- The open subscheme `X` of `X` is `X`. -/
def topIso (S : Scheme.{u}) : overToPair S ⋙ pairToOver S ≅ 𝟭 (Over S) :=
  NatIso.ofComponents (fun X => (asIso (openIncl X ⊤) : openObj X ⊤ ≅ X))
    fun _ => pairToOver_map_incl _

/-- The morphisms `(U, U) ⟶ (X, U)`. -/
def pairCounit (S : Scheme.{u}) : pairToOver S ⋙ overToPair S ⟶ 𝟭 (OpenPair S) where
  app P := ⟨openIncl P.X P.U, fun z _ => z.property⟩
  naturality _ _ g := OpenPair.Hom.ext (pairToOver_map_incl g)

theorem isIso_map_pairCounit (P : (OpenPair S)ᵒᵖ ⥤ Type w) (hP : IsCompatibleSystem.{w} S P)
    (Q : OpenPair S) : IsIso (P.map ((pairCounit S).app Q).op) := by
  have h := hP (openIncl Q.X Q.U) ⊤
  have hU : (openIncl Q.X Q.U).left ''ᵁ ⊤ = Q.U := by
    ext1
    change (openIncl Q.X Q.U).left '' Set.univ = _
    rw [Set.image_univ, range_openIncl]
  let e : (⟨Q.X, (openIncl Q.X Q.U).left ''ᵁ ⊤⟩ : OpenPair S) ≅ Q :=
    { hom := ⟨𝟙 _, hU.le⟩
      inv := ⟨𝟙 _, hU.ge⟩
      hom_inv_id := OpenPair.Hom.ext (Category.comp_id _)
      inv_hom_id := OpenPair.Hom.ext (Category.comp_id _) }
  have h1 : (pairCounit S).app Q = imagePair (openIncl Q.X Q.U) ⊤ ≫ e.hom :=
    OpenPair.Hom.ext (Category.comp_id _).symm
  rw [h1, op_comp, P.map_comp]
  exact IsIso.comp_isIso' (P.mapIso e.op).isIso_hom h

/-- The comparison of a system with the system of its presheaf. -/
def systemUnit (S : Scheme.{u}) :
    𝟭 (IsCompatibleSystem.{w} S).FullSubcategory ⟶ ofSystem S ⋙ toSystem S where
  app P := ObjectProperty.homMk (Functor.whiskerRight (NatTrans.op (pairCounit S)) P.obj)
  naturality P Q α := by
    ext R s
    exact (NatTrans.naturality_apply α.hom _ s).symm

instance (S : Scheme.{u}) : IsIso (systemUnit.{w} S) := by
  have h : ∀ P, IsIso ((systemUnit.{w} S).app P) := by
    intro P
    have h1 : IsIso ((IsCompatibleSystem.{w} S).ι.map ((systemUnit.{w} S).app P)) := by
      have h2 : ∀ Q, IsIso (((IsCompatibleSystem.{w} S).ι.map ((systemUnit.{w} S).app P)).app Q) :=
        fun Q => isIso_map_pairCounit P.obj P.property Q.unop
      exact NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso _ (IsCompatibleSystem.{w} S).ι
  exact NatIso.isIso_of_isIso_app _

/-- thSz9ZHDK9o-26123 (7:15:23) [prop] Presheaves `F` on schemes over `S` are equivalent to the
systems of presheaves `F_X` on the spaces of the schemes `X` over `S`, functorial in `X`, for
which `F_X|_Y ⟶ F_Y` is an isomorphism for every open immersion `Y ⟶ X` over `S`; `F_X` is
`U ↦ F(U)` and `F` is recovered by `F(X) = F_X(X)`. -/
@[buffalo "thSz9ZHDK9o-26123"]
def prop_26123_equivalence (S : Scheme.{u}) :
    ((Over S)ᵒᵖ ⥤ Type w) ≌ (IsCompatibleSystem.{w} S).FullSubcategory :=
  CategoryTheory.Equivalence.mk (toSystem S) (ofSystem S)
    (NatIso.ofComponents (fun F => Functor.isoWhiskerRight (NatIso.op (topIso S)) F)
      fun {F G} α => by
        ext X s
        exact (NatTrans.naturality_apply α _ s).symm)
    (asIso (systemUnit S)).symm

end

end Buffalo.AG.Part05
