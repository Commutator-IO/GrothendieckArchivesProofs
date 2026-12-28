/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.CategoryTheory.Sites.Gerbe.Defs
public import StacksFrontier.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.CategoryTheory.Endomorphism
import Grothendieck.Attr

/-!
# Gerbes with a non-abelian band

Let `(C, J)` be a site, `G` a presheaf of groups on `C`, not necessarily commutative, and
`p : S ⥤ C` a gerbe. For an object `x` of `S` the automorphisms of the objects over `x` which lie
over an identity form a sheaf of groups `Aut(x)`. A *framing* of `x` is an isomorphism of
`G`, restricted to `p(x)`, with `Aut(x)`; the sections of `G` act on the framings through the inner
automorphisms of `G`. An isomorphism of the band of `S` with the band of `G`, in the sense of
Giraud, is a section of the sheaf of framings modulo inner automorphisms; we describe it by the
set of the framings in this section: this is `Banding`.

The gerbes banded by `G`, up to the equivalences over `C` compatible with the bandings, form
the set `H2 J G`. It is Giraud's definition of `H²(X, G)`, as the set of classes for the band of
`G`.

No choice of inverse images is made: a framing of `x` is a family of isomorphisms indexed by the
arrows `y ⟶ x` of `S`.

## Main definitions

* `Framing`: an isomorphism of the restriction of `G` with the sheaf of the automorphisms of `x`;
* `Banding`: an isomorphism of the band of `S` with the band of `G`;
* `BandedGerbe`: the gerbes banded by `G`;
* `BandedGerbe.Equivalent`: the equivalences compatible with the bandings;
* `H2`: the set of the classes.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:39:09
* J. Giraud, *Cohomologie non abélienne*, IV, 3.1
-/

@[expose] public section

universe w v₁ u₁ v₂ u₂

open CategoryTheory Opposite

namespace Buffalo.Topos.Gerbe

variable {C : Type u₁} [Category.{v₁} C]

/-! ## Framings -/

section Framing

variable {S : Type u₂} [Category.{v₂} S] (p : S ⥤ C) (G : Cᵒᵖ ⥤ GrpCat.{w})

/-- The automorphisms of `x` which lie over the identity of `p(x)`. -/
def vertAut (x : S) : Subgroup (Aut x) where
  carrier := {a | p.map a.asIso.hom = 𝟙 _}
  mul_mem' {a b} ha hb := by
    change p.map (b.asIso.hom ≫ a.asIso.hom) = 𝟙 _
    rw [p.map_comp, ha, hb, Category.comp_id]
  one_mem' := p.map_id x
  inv_mem' {a} ha := by
    change p.map a.asIso.inv = 𝟙 _
    rw [← cancel_epi (p.map a.asIso.hom), ← p.map_comp, Iso.hom_inv_id, p.map_id, ha,
      Category.comp_id]

variable {p G}

/-- The arrow of such an automorphism. -/
abbrev arr {x : S} (a : vertAut p x) : x ⟶ x := a.val.asIso.hom

lemma vertAut_ext {x : S} {a b : vertAut p x} (h : arr a = arr b) : a = b :=
  Subtype.ext (Aut.ext (Iso.ext h))

variable (p G) in
/-- A framing of `x`: an isomorphism of the restriction of `G` to `p(x)` with the sheaf of groups of
the automorphisms of `x`. It is given by an isomorphism of groups `G(p(y)) ≃ Aut(y)` for every
arrow `y ⟶ x`, compatible with the arrows over `x`. -/
@[ext]
structure Framing (x : S) where
  /-- The isomorphisms of groups. -/
  iso (y : S) (φ : y ⟶ x) : G.obj (op (p.obj y)) ≃* vertAut p y
  natural {y z : S} (ψ : z ⟶ y) (φ : y ⟶ x) (g : G.obj (op (p.obj y))) :
    arr (iso z (ψ ≫ φ) (G.map (p.map ψ).op g)) ≫ ψ = ψ ≫ arr (iso y φ g)

namespace Framing

variable {x y z : S}

/-- The restriction of a framing along an arrow. -/
def restrict (i : Framing p G x) (χ : y ⟶ x) : Framing p G y where
  iso z φ := i.iso z (φ ≫ χ)
  natural ψ φ g := by
    rw [Category.assoc]
    exact i.natural ψ (φ ≫ χ) g

lemma restrict_id (i : Framing p G x) : i.restrict (𝟙 x) = i := by
  refine Framing.ext (funext fun z => funext fun φ => ?_)
  change i.iso z (φ ≫ 𝟙 x) = _
  rw [Category.comp_id]

lemma restrict_restrict (i : Framing p G x) (χ : y ⟶ x) (ψ : z ⟶ y) :
    (i.restrict χ).restrict ψ = i.restrict (ψ ≫ χ) := by
  refine Framing.ext (funext fun z => funext fun φ => ?_)
  change i.iso z ((φ ≫ ψ) ≫ χ) = i.iso z (φ ≫ ψ ≫ χ)
  rw [Category.assoc]

/-- The action of a section `a` of `G` on the framings, through the inner automorphism of `a`. -/
def conj (i : Framing p G x) (a : G.obj (op (p.obj x))) : Framing p G x where
  iso y φ := (MulAut.conj (G.map (p.map φ).op a)).trans (i.iso y φ)
  natural {y z} ψ φ g := by
    have h : G.map (p.map (ψ ≫ φ)).op a = G.map (p.map ψ).op (G.map (p.map φ).op a) := by
      rw [p.map_comp, op_comp, G.map_comp]
      rfl
    refine Eq.trans ?_ (i.natural ψ φ _)
    refine congrArg (fun k => arr (i.iso z (ψ ≫ φ) k) ≫ ψ) ?_
    change G.map (p.map (ψ ≫ φ)).op a * _ * (G.map (p.map (ψ ≫ φ)).op a)⁻¹ =
      G.map (p.map ψ).op (G.map (p.map φ).op a * g * (G.map (p.map φ).op a)⁻¹)
    rw [h, map_mul, map_mul, map_inv]

lemma conj_iso (i : Framing p G x) (a : G.obj (op (p.obj x))) (φ : y ⟶ x)
    (g : G.obj (op (p.obj y))) : (i.conj a).iso y φ g =
      i.iso y φ (G.map (p.map φ).op a * g * (G.map (p.map φ).op a)⁻¹) := rfl

lemma conj_one (i : Framing p G x) : i.conj 1 = i := by
  refine Framing.ext (funext fun z => funext fun φ => MulEquiv.ext fun g => ?_)
  rw [conj_iso, map_one, one_mul, inv_one, mul_one]

end Framing

variable (p G) in
/-- A banding by `G` of `p : S ⥤ C`: an isomorphism of the band of `S` with the band of `G`. It is
given by a set of framings of every object, stable under restriction, which exist locally, which
are locally conjugate to each other by sections of `G`, stable under this conjugation, and such that
belonging to the set is a local condition. -/
@[ext]
structure Banding (J : GrothendieckTopology C) where
  /-- The framings which belong to the banding. -/
  mem (x : S) : Set (Framing p G x)
  restrict_mem {x y : S} (χ : y ⟶ x) {i : Framing p G x} : i ∈ mem x → i.restrict χ ∈ mem y
  exists_mem (x : S) : ∃ R ∈ J (p.obj x), ∀ (y : S) (φ : y ⟶ x), R (p.map φ) → (mem y).Nonempty
  inner {x : S} {i j : Framing p G x} : i ∈ mem x → j ∈ mem x → ∃ R ∈ J (p.obj x),
    ∀ (y : S) (φ : y ⟶ x), R (p.map φ) → ∃ a, j.restrict φ = (i.restrict φ).conj a
  conj_mem {x : S} {i : Framing p G x} (a : G.obj (op (p.obj x))) : i ∈ mem x → i.conj a ∈ mem x
  local_mem {x : S} {i : Framing p G x} (R : Sieve (p.obj x)) : R ∈ J (p.obj x) →
    (∀ (y : S) (φ : y ⟶ x), R (p.map φ) → i.restrict φ ∈ mem y) → i ∈ mem x

end Framing

/-! ## Functors over the base -/

section Compat

variable {S S' S'' : Type u₂} [Category.{v₂} S] [Category.{v₂} S'] [Category.{v₂} S'']
  {p : S ⥤ C} {p' : S' ⥤ C} {p'' : S'' ⥤ C} {G : Cᵒᵖ ⥤ GrpCat.{w}}

/-- For a functor `F` over `C`, given with an isomorphism `α : F ⋙ p' ≅ p`: the framing `i'` of
`F(x)` is the image of the framing `i` of `x`. -/
def Compat (F : S ⥤ S') (α : F ⋙ p' ≅ p) {x : S} (i : Framing p G x)
    (i' : Framing p' G (F.obj x)) : Prop :=
  ∀ (y : S) (φ : y ⟶ x) (g : G.obj (op (p.obj y))),
    F.map (arr (i.iso y φ g)) =
      arr (i'.iso (F.obj y) (F.map φ) (G.map (α.hom.app y).op g))

lemma isVert_iff (F : S ⥤ S') (α : F ⋙ p' ≅ p) {x : S} (a : x ⟶ x) :
    p'.map (F.map a) = 𝟙 _ ↔ p.map a = 𝟙 _ := by
  have h : p'.map (F.map a) ≫ α.hom.app x = α.hom.app x ≫ p.map a := α.hom.naturality a
  constructor
  · intro h'
    rw [h', Category.id_comp] at h
    rw [← cancel_epi (α.hom.app x), ← h, Category.comp_id]
  · intro h'
    rw [h', Category.comp_id] at h
    rw [← cancel_mono (α.hom.app x), h, Category.id_comp]

/-- For a fully faithful functor over `C`, the automorphisms are the same. -/
noncomputable def vertAutEquiv (F : S ⥤ S') [F.Full] [F.Faithful] (α : F ⋙ p' ≅ p) (x : S) :
    vertAut p x ≃* vertAut p' (F.obj x) where
  toFun a := ⟨F.mapAut x a.val, (isVert_iff F α (arr a)).2 a.property⟩
  invFun b := ⟨.of (F.preimageIso b.val.asIso), (isVert_iff F α _).1 (by
    change p'.map (F.map (F.preimage (arr b))) = _
    rw [F.map_preimage]
    exact b.property)⟩
  left_inv a := vertAut_ext (F.preimage_map (arr a))
  right_inv b := vertAut_ext (F.map_preimage (arr b))
  map_mul' a b := vertAut_ext (F.map_comp (arr b) (arr a))

/-- The sections of `G` at isomorphic objects. -/
def sectionEquiv (G : Cᵒᵖ ⥤ GrpCat.{w}) {U V : C} (e : V ≅ U) :
    G.obj (op U) ≃* G.obj (op V) where
  toFun := G.map e.hom.op
  invFun := G.map e.inv.op
  left_inv g := by
    change (G.map e.hom.op ≫ G.map e.inv.op) g = g
    rw [← G.map_comp, ← op_comp, e.inv_hom_id, op_id, G.map_id]
    rfl
  right_inv g := by
    change (G.map e.inv.op ≫ G.map e.hom.op) g = g
    rw [← G.map_comp, ← op_comp, e.hom_inv_id, op_id, G.map_id]
    rfl
  map_mul' := map_mul _

lemma map_congr {G : Cᵒᵖ ⥤ GrpCat.{w}} {U V W W' : C} {a : V ⟶ U} {b : W ⟶ V} {a' : W' ⟶ U}
    {b' : W ⟶ W'} (h : b ≫ a = b' ≫ a') (g : G.obj (op U)) :
    G.map b.op (G.map a.op g) = G.map b'.op (G.map a'.op g) := by
  change (G.map a.op ≫ G.map b.op) g = (G.map a'.op ≫ G.map b'.op) g
  rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp, h]

/-- The framing of `x` deduced from a framing of `F(x)`, for a fully faithful functor `F`. -/
noncomputable def Framing.comap (F : S ⥤ S') [F.Full] [F.Faithful] (α : F ⋙ p' ≅ p) {x : S}
    (i' : Framing p' G (F.obj x)) : Framing p G x where
  iso y φ := ((sectionEquiv G (α.app y)).trans (i'.iso (F.obj y) (F.map φ))).trans
    (vertAutEquiv F α y).symm
  natural {y z} ψ φ g := by
    have h₁ : F.map (F.preimage (arr (i'.iso (F.obj z) (F.map (ψ ≫ φ))
        (G.map (α.hom.app z).op (G.map (p.map ψ).op g))))) ≫ F.map ψ =
          F.map ψ ≫ F.map (F.preimage (arr (i'.iso (F.obj y) (F.map φ)
            (G.map (α.hom.app y).op g)))) := by
      rw [F.map_preimage, F.map_preimage, ← i'.natural, F.map_comp]
      refine congrArg (fun k => arr (i'.iso (F.obj z) (F.map ψ ≫ F.map φ) k) ≫ F.map ψ) ?_
      exact map_congr (α.hom.naturality ψ).symm g
    exact F.map_injective ((F.map_comp _ _).trans (h₁.trans (F.map_comp _ _).symm))

lemma compat_comap (F : S ⥤ S') [F.Full] [F.Faithful] (α : F ⋙ p' ≅ p) {x : S}
    (i' : Framing p' G (F.obj x)) : Compat F α (Framing.comap F α i') i' :=
  fun _ _ _ => F.map_preimage _

/-- The composite of two functors over `C`. -/
def compOver {F : S ⥤ S'} {F' : S' ⥤ S''} (α : F ⋙ p' ≅ p) (α' : F' ⋙ p'' ≅ p') :
    (F ⋙ F') ⋙ p'' ≅ p :=
  Functor.isoWhiskerLeft F α' ≪≫ α

/-- The quasi-inverse of an equivalence over `C`. -/
noncomputable def invOver (F : S ⥤ S') [F.IsEquivalence] (α : F ⋙ p' ≅ p) :
    F.asEquivalence.inverse ⋙ p ≅ p' :=
  Functor.isoWhiskerLeft F.asEquivalence.inverse α.symm ≪≫
    Functor.isoWhiskerRight F.asEquivalence.counitIso p'

lemma compat_id {x : S} {i i' : Framing p G x} (h : Compat (𝟭 S) (Iso.refl _) i i') : i = i' := by
  refine Framing.ext (funext fun y => funext fun φ => MulEquiv.ext fun g => vertAut_ext ?_)
  refine (h y φ g).trans ?_
  change arr (i'.iso y φ (G.map (𝟙 _).op g)) = _
  rw [op_id, G.map_id]
  rfl

lemma compat_of_comp {F : S ⥤ S'} {F' : S' ⥤ S''} [F'.Faithful] {α : F ⋙ p' ≅ p}
    {α' : F' ⋙ p'' ≅ p'} {x : S} {i : Framing p G x} {i' : Framing p' G (F.obj x)}
    {i'' : Framing p'' G (F'.obj (F.obj x))} (h : Compat (F ⋙ F') (compOver α α') i i'')
    (h' : Compat F' α' i' i'') : Compat F α i i' := by
  intro y φ g
  refine F'.map_injective ((h y φ g).trans ((h' _ _ _).trans ?_).symm)
  refine congrArg (fun k => arr (i''.iso _ (F'.map (F.map φ)) k)) ?_
  change (G.map (α.hom.app y).op ≫ G.map (α'.hom.app (F.obj y)).op) g = _
  rw [← G.map_comp]
  rfl

lemma compat_inv {F : S ⥤ S'} [F.IsEquivalence] {α : F ⋙ p' ≅ p} {x' : S'}
    {i' : Framing p' G x'} {i : Framing p G (F.asEquivalence.inverse.obj x')}
    (h : Compat F.asEquivalence.inverse (invOver F α) i' i) :
    Compat F α i (i'.restrict (F.asEquivalence.counitIso.hom.app x')) := by
  intro y φ g
  let e := F.asEquivalence
  let η : y ⟶ e.inverse.obj (F.obj y) := e.unitIso.hom.app y
  let b := arr (i'.iso (F.obj y) (F.map φ ≫ e.counitIso.hom.app x') (G.map (α.hom.app y).op g))
  let ψ := e.inverse.map (F.map φ ≫ e.counitIso.hom.app x')
  have hn {z : S} (a : y ⟶ z) :
      a ≫ e.unitIso.hom.app z = η ≫ e.inverse.map (F.map a) := e.unitIso.hom.naturality a
  have h₁ : η ≫ ψ = φ := by
    have h₀ : e.unitIso.hom.app (e.inverse.obj x') ≫ e.inverse.map (e.counitIso.hom.app x') =
        𝟙 _ := e.unit_inverse_comp x'
    refine (congrArg (η ≫ ·) (e.inverse.map_comp _ _)).trans ?_
    rw [← Category.assoc, ← hn, Category.assoc, h₀]
    exact Category.comp_id _
  have h₂ : p.map η ≫ (invOver F α).hom.app (F.obj y) ≫ α.hom.app y = 𝟙 _ := by
    have h₀ : F.map η ≫ e.counitIso.hom.app (F.obj y) = 𝟙 _ := e.functor_unit_comp y
    have h₃ : p.map η ≫ α.inv.app _ = α.inv.app y ≫ p'.map (F.map η) := α.inv.naturality η
    change p.map η ≫ (α.inv.app _ ≫ p'.map (e.counitIso.hom.app (F.obj y))) ≫ _ = _
    rw [Category.assoc, ← Category.assoc, h₃, Category.assoc, ← Category.assoc (p'.map (F.map η)),
      ← p'.map_comp, h₀, p'.map_id, Category.id_comp, Iso.inv_hom_id_app]
  let k := G.map ((invOver F α).hom.app (F.obj y)).op (G.map (α.hom.app y).op g)
  have h₄ : G.map (p.map η).op k = g := by
    change (G.map (α.hom.app y).op ≫ G.map ((invOver F α).hom.app (F.obj y)).op ≫
      G.map (p.map η).op) g = g
    rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp, Category.assoc, h₂, op_id, G.map_id]
    rfl
  have h₅ : arr (i.iso y φ g) ≫ η = η ≫ e.inverse.map b := by
    refine Eq.trans ?_ (congrArg (η ≫ ·) (h (F.obj y) _ _)).symm
    refine Eq.trans ?_ (i.natural η ψ k)
    rw [h₄, h₁]
  refine e.inverse.map_injective ?_
  rw [← cancel_epi η]
  exact (hn _).symm.trans h₅

end Compat

/-! ## Banded gerbes -/

section Classes

variable (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{w})

/-- A gerbe on `(C, J)` banded by `G`: a stack in groupoids, locally nonempty and locally
connected, with an isomorphism of its band with the band of `G`. -/
structure BandedGerbe where
  /-- The category. -/
  S : Type u₂
  /-- Its arrows. -/
  [cat : Category.{v₂} S]
  /-- The projection. -/
  p : S ⥤ C
  isFiberedInGroupoids : p.IsFiberedInGroupoids
  isStack : p.IsStack J
  locallyNonempty : p.LocallyNonempty J
  locallyConnected : p.LocallyConnected J
  /-- The banding. -/
  band : Banding p G J

attribute [instance] BandedGerbe.cat

variable {J G}

namespace BandedGerbe

/-- Two gerbes banded by `G` are equivalent if there is an equivalence over `C` compatible with the
bandings: a framing of `x` belongs to the first one if and only if its image belongs to the
second. -/
def Equivalent (A B : BandedGerbe.{w, v₁, u₁, v₂, u₂} J G) : Prop :=
  ∃ (F : A.S ⥤ B.S) (α : F ⋙ B.p ≅ A.p), F.IsEquivalence ∧
    ∀ (x : A.S) (i : Framing A.p G x) (i' : Framing B.p G (F.obj x)), Compat F α i i' →
      (i ∈ A.band.mem x ↔ i' ∈ B.band.mem (F.obj x))

lemma mem_restrict_iff (A : BandedGerbe.{w, v₁, u₁, v₂, u₂} J G) {x y : A.S} (e : y ≅ x)
    (i : Framing A.p G x) : i.restrict e.hom ∈ A.band.mem y ↔ i ∈ A.band.mem x := by
  refine ⟨fun h => ?_, A.band.restrict_mem _⟩
  have := A.band.restrict_mem e.inv h
  rwa [Framing.restrict_restrict, e.inv_hom_id, Framing.restrict_id] at this

theorem equivalent_equivalence :
    Equivalence (Equivalent : BandedGerbe.{w, v₁, u₁, v₂, u₂} J G → BandedGerbe J G → Prop) where
  refl A := ⟨𝟭 _, Iso.refl _, inferInstance, fun x i i' h => by rw [compat_id h]; rfl⟩
  symm := by
    rintro A B ⟨F, α, hF, h⟩
    refine ⟨F.asEquivalence.inverse, invOver F α, inferInstance, fun x' i' i hi => ?_⟩
    rw [h _ _ _ (compat_inv hi)]
    exact (B.mem_restrict_iff (F.asEquivalence.counitIso.app x') i').symm
  trans := by
    rintro A B D ⟨F, α, hF, h⟩ ⟨F', α', hF', h'⟩
    refine ⟨F ⋙ F', compOver α α', inferInstance, fun x i i'' hi => ?_⟩
    have h₁ := compat_comap F' α' i''
    exact (h _ _ _ (compat_of_comp hi h₁)).trans (h' _ _ _ h₁)

/-- The equivalence relation on the gerbes banded by `G`. -/
def setoid : Setoid (BandedGerbe.{w, v₁, u₁, v₂, u₂} J G) := ⟨Equivalent, equivalent_equivalence⟩

end BandedGerbe

variable (J G) in
/-- URU5jgTvjhU-27549 (7:39:09) [def] The set `H²(C, G)` for a presheaf (in practice a sheaf) of
groups `G`, not necessarily commutative, on the site `(C, J)`, after Giraud: the classes of the
gerbes banded by `G`, for the equivalences compatible with the bandings. The arrows of the gerbes
are in `Type v₂`, their objects in `Type (v₂ + 1)`. -/
@[buffalo "URU5jgTvjhU-27549"]
def H2 : Type _ := Quotient (BandedGerbe.setoid.{w, v₁, u₁, v₂, v₂ + 1} (J := J) (G := G))

/-- The class of a banded gerbe. -/
def BandedGerbe.cl (A : BandedGerbe.{w, v₁, u₁, v₂, v₂ + 1} J G) : H2.{w, v₁, u₁, v₂} J G :=
  Quotient.mk BandedGerbe.setoid A

lemma BandedGerbe.cl_eq_iff (A B : BandedGerbe.{w, v₁, u₁, v₂, v₂ + 1} J G) :
    A.cl = B.cl ↔ A.Equivalent B :=
  Quotient.eq (r := BandedGerbe.setoid)

end Classes

end Buffalo.Topos.Gerbe
