/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder88Rigidity
public import Mathlib.CategoryTheory.Equivalence
import Grothendieck.Attr

/-!
# Folder 88, page 13: forgetting the metric is an equivalence of categories

The corollary of page 13 says that the functor « oubli de la métrique », from the normalised
standard geodesic maps to the standard maps without metric (isotopy classes of isomorphisms), is an
equivalence of categories.

## Main results

* `GeodesicMap S`: the surfaces with a graph and a set of vertices which are isometric to the
  geodesic map of `S`; the morphisms are the isometries which respect the graph and the vertices.
* `StandardMap p q`: the sets of bi-flags with an action of the cartographic group which are
  isomorphic to `C_{p,q}`; the morphisms are the equivariant maps.
* `forget`: the functor. A bi-flag of a geodesic map is an isometry from the standard one to it
  (the image of the base triangle).
* `forget_isEquivalence`: **it is an equivalence of categories** for each type `(p, q)` with
  `p, q ≠ 1` and `(p, q) ≠ (∞, 2)`, on the sphere, the plane and the half-plane.

## Partial case

The page takes all the types together, regular geodesic maps up to a normalisation of the metric,
and cellular maps on surfaces up to isotopy. Here the type is fixed; the objects of the first
category are by definition isometric to the standard one, which contains the normalisation and the
theorem of existence and uniqueness; and the second category is the combinatorial one. That a
cellular map on a surface is determined up to isotopy by the action of the cartographic group is not
proved here.

For `(∞, 2)` the corollary is false: a translation along the lines is a non-trivial isometry of the
map which preserves every bi-flag (`p13_properly_fails`).

## References

* A. Grothendieck, folder 88, page 13, facsimile; transcription `transcripts/88/batch-01.fr.tex`

The proofs were produced by an AI and are checked by Lean; no person has reviewed them. No claim of
novelty is made.
-/

@[expose] public section

namespace Grothendieck.Folder88.Maps

open CategoryTheory

variable {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {X : Type} [MetricSpace X]

/-- A normalised standard geodesic map of the type of `S`: a surface `Y` with a graph and a set of
vertices, which are the images of `K₀` and `S₀` by an isometry from the standard surface. -/
structure GeodesicMap (S : MirrorSystem (coxMatrix hp hq) X) where
  /-- The surface. -/
  surface : Type
  [metric : MetricSpace surface]
  /-- The graph. -/
  graph : Set surface
  /-- The vertices. -/
  vertices : Set surface
  /-- The map is isometric to the standard one. -/
  exists_isometry : ∃ e : X ≃ᵢ surface, e '' edgeSet S = graph ∧ e '' vertexSet S = vertices

attribute [instance] GeodesicMap.metric

/-- A standard map of type `(p, q)`, without metric: a set of bi-flags with an action of the
cartographic group, isomorphic to `C_{p,q}`. -/
structure StandardMap (p q : ℕ) where
  /-- The set of the bi-flags. -/
  flags : Type
  [action : MulAction Carto flags]
  /-- The map is isomorphic to `C_{p,q}`. -/
  exists_equiv : ∃ f : GammaPQ p q →[Carto] flags, Function.Bijective f

attribute [instance] StandardMap.action

/-- The morphisms of geodesic maps are the isometries which respect the graphs and the vertices. -/
instance (S : MirrorSystem (coxMatrix hp hq) X) : Category (GeodesicMap S) where
  Hom A B := {φ : A.surface ≃ᵢ B.surface //
    φ '' A.graph = B.graph ∧ φ '' A.vertices = B.vertices}
  id A := ⟨IsometryEquiv.refl _, Set.image_id _, Set.image_id _⟩
  comp f g := ⟨f.val.trans g.val, by
    rw [IsometryEquiv.coe_trans, Set.image_comp, Set.image_comp, f.property.1, f.property.2]
    exact g.property⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The morphisms of standard maps are the maps of bi-flags which commute with the cartographic
group. -/
instance : Category (StandardMap p q) where
  Hom A B := A.flags →[Carto] B.flags
  id A := MulActionHom.id Carto
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem StandardMap.isConnected (A : StandardMap p q) : IsConnected A.flags := by
  obtain ⟨f, hf⟩ := A.exists_equiv
  refine ⟨⟨f 1⟩, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := hf.2 x
  obtain ⟨y, rfl⟩ := hf.2 y
  obtain ⟨g, rfl⟩ := (gammaPQ_isConnected p q).exists_smul x y
  exact ⟨g, (map_smul f g x).symm⟩

variable {S : MirrorSystem (coxMatrix hp hq) X}

/-- The bi-flags of a geodesic map: the isometries from the standard one. -/
def GeodesicMap.Flag (A : GeodesicMap S) : Type :=
  {e : X ≃ᵢ A.surface // e '' edgeSet S = A.graph ∧ e '' vertexSet S = A.vertices}

namespace GeodesicMap

variable (A : GeodesicMap S)

/-- The composite of a bi-flag with an element of `Γ_{p,q}`. -/
def Flag.move {A : GeodesicMap S} (e : A.Flag) (γ : GammaPQ p q) : A.Flag :=
  ⟨(geoAct S γ).trans e.val, by
    have h := preserves_geoAct S γ
    rw [IsometryEquiv.coe_trans, Set.image_comp, Set.image_comp, h.1, h.2]
    exact e.property⟩

theorem Flag.move_apply {A : GeodesicMap S} (e : A.Flag) (γ : GammaPQ p q) (x : X) :
    (e.move γ).val x = e.val (geoAct S γ x) := rfl

/-- The cartographic group acts on the bi-flags through `Γ_{p,q}`, by composition on the right with
the inverse. -/
instance : MulAction Carto A.Flag where
  smul g e := e.move (QuotientGroup.mk' _ g)⁻¹
  one_smul e := Subtype.ext <| IsometryEquiv.ext fun x => by
    change e.val (geoAct S _ x) = _
    rw [map_one, inv_one, map_one, IsometryEquiv.coe_one, id]
  mul_smul g h e := Subtype.ext <| IsometryEquiv.ext fun x => by
    change e.val (geoAct S _ x) = e.val (geoAct S _ (geoAct S _ x))
    rw [map_mul, mul_inv_rev, geoAct_mul]

theorem smul_flag (g : Carto) (e : A.Flag) : g • e = e.move (QuotientGroup.mk' _ g)⁻¹ := rfl

/-- The bi-flags of a geodesic map form a map isomorphic to `C_{p,q}`. -/
theorem flag_equiv (hf : IsFull hp hq S) (hS : S.IsTame) :
    ∃ f : GammaPQ p q →[Carto] A.Flag, Function.Bijective f := by
  obtain ⟨e, he⟩ := A.exists_isometry
  let e₀ : A.Flag := ⟨e, he⟩
  refine ⟨⟨fun γ => e₀.move γ⁻¹, fun g γ => ?_⟩, fun a b hab => ?_, fun e' => ?_⟩
  · refine Subtype.ext (IsometryEquiv.ext fun x => ?_)
    rw [smul_gammaPQ, mul_inv_rev, Flag.move_apply, geoAct_mul]
    rfl
  · refine inv_injective (hS.injective _ (IsometryEquiv.ext fun x => e.injective ?_))
    exact DFunLike.congr_fun (congrArg Subtype.val hab) x
  · have hinv : ∀ (T : Set X) (T' : Set A.surface), e '' T = T' → e.symm '' T' = T := by
      rintro T _ rfl
      rw [← Set.image_comp, ← IsometryEquiv.coe_trans, IsometryEquiv.self_trans_symm,
        IsometryEquiv.coe_refl, Set.image_id]
    obtain ⟨γ, hγ⟩ := hf (e'.val.trans e.symm) ⟨by
      rw [IsometryEquiv.coe_trans, Set.image_comp, e'.property.1, hinv _ _ he.1], by
      rw [IsometryEquiv.coe_trans, Set.image_comp, e'.property.2, hinv _ _ he.2]⟩
    refine ⟨γ⁻¹, Subtype.ext (IsometryEquiv.ext fun x => ?_)⟩
    change e (geoAct S γ⁻¹⁻¹ x) = _
    rw [inv_inv, ← hγ]
    exact e.apply_symm_apply _

end GeodesicMap

/-- « Oubli de la métrique »: the functor which sends a geodesic map to its set of bi-flags. -/
@[montpellier "88, 13"]
def forget (hf : IsFull hp hq S) (hS : S.IsTame) : GeodesicMap S ⥤ StandardMap p q where
  obj A := ⟨A.Flag, A.flag_equiv hf hS⟩
  map {A B} φ :=
    { toFun := fun e => ⟨e.val.trans φ.val, by
        rw [IsometryEquiv.coe_trans, Set.image_comp, Set.image_comp, e.property.1, e.property.2]
        exact φ.property⟩
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem forget_isEquivalence_of_isFull (hf : IsFull hp hq S) (hS : S.IsTame) :
    (forget hf hS).IsEquivalence where
  faithful.map_injective {A B φ ψ} h := by
    obtain ⟨e, he⟩ := A.exists_isometry
    have h1 := congrArg Subtype.val (DFunLike.congr_fun h (⟨e, he⟩ : A.Flag))
    refine Subtype.ext (IsometryEquiv.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := e.surjective x
    exact DFunLike.congr_fun h1 x
  full.map_surjective {A B} f := by
    obtain ⟨e, he⟩ := A.exists_isometry
    let e₀ : A.Flag := ⟨e, he⟩
    let e₁ : B.Flag := f e₀
    have hinv : ∀ (T : Set X) (T' : Set A.surface), e '' T = T' → e.symm '' T' = T := by
      rintro T _ rfl
      rw [← Set.image_comp, ← IsometryEquiv.coe_trans, IsometryEquiv.self_trans_symm,
        IsometryEquiv.coe_refl, Set.image_id]
    let φ : A ⟶ B := ⟨e.symm.trans e₁.val, by
      rw [IsometryEquiv.coe_trans, Set.image_comp, Set.image_comp, hinv _ _ he.1, hinv _ _ he.2]
      exact e₁.property⟩
    refine ⟨φ, hom_eq_of_apply_eq ((forget hf hS).obj A).isConnected (x := e₀) ?_⟩
    refine Subtype.ext (IsometryEquiv.ext fun x => ?_)
    exact congrArg e₁.val (e.symm_apply_apply x)
  essSurj.mem_essImage B := by
    let A : GeodesicMap S :=
      ⟨X, edgeSet S, vertexSet S, IsometryEquiv.refl _, Set.image_id _, Set.image_id _⟩
    obtain ⟨f, hf'⟩ := A.flag_equiv hf hS
    obtain ⟨g, hg⟩ := B.exists_equiv
    let f' := f.inverse _ (Function.leftInverse_surjInv hf') (Function.rightInverse_surjInv hf'.2)
    let g' := g.inverse _ (Function.leftInverse_surjInv hg) (Function.rightInverse_surjInv hg.2)
    refine ⟨A, ⟨⟨g.comp f', f.comp g', ?_, ?_⟩⟩⟩
    · refine MulActionHom.ext fun x => ?_
      change f (Function.surjInv hg.2 (g (Function.surjInv hf'.2 x))) = x
      rw [Function.leftInverse_surjInv hg, Function.surjInv_eq]
    · refine MulActionHom.ext fun x => ?_
      change g (Function.surjInv hf'.2 (f (Function.surjInv hg.2 x))) = x
      rw [Function.leftInverse_surjInv hf', Function.surjInv_eq]

/-- **Corollary of page 13**, for a fixed type `(p, q)` with `p, q ≠ 1` and `(p, q) ≠ (∞, 2)`:
forgetting the metric is an equivalence of categories, from the geodesic maps isometric to the
standard one, with their isometries, to the maps isomorphic to `C_{p,q}`, with their isomorphisms.
Partial case: see the header for the objects. -/
@[montpellier "88, 13"]
theorem forget_isEquivalence (hpq : ¬(p = 0 ∧ q = 2)) :
    (∀ h : coeff q ^ 2 + coeff p ^ 2 < 4,
      (forget ((isFull hp hq hpq).1 h) (sphMirrors_isTame hp hq h)).IsEquivalence) ∧
      (∀ h : coeff q ^ 2 + coeff p ^ 2 = 4,
        (forget ((isFull hp hq hpq).2.1 h) (planeMirrors_isTame hp hq h)).IsEquivalence) ∧
      ∀ h : 4 < coeff q ^ 2 + coeff p ^ 2,
        (forget ((isFull hp hq hpq).2.2 h) (hypMirrors_isTame hp hq h)).IsEquivalence :=
  ⟨fun _ => forget_isEquivalence_of_isFull _ _, fun _ => forget_isEquivalence_of_isFull _ _,
    fun _ => forget_isEquivalence_of_isFull _ _⟩

end Grothendieck.Folder88.Maps
