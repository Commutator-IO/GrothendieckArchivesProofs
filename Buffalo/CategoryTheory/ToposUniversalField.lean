/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposRegularFields
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Grothendieck.Attr

/-!
# The universal field and the constructible functions

Let `K` be the category of the finitely presentable regular rings, whose opposite is the category of
the compact spaces `Spec A` with the constructible topology, `A` of finite type over `ℤ`, and of
their constructible morphisms. The classifying topos of fields is the topos of the sheaves on `Kᵒᵖ`
for the topology `geomTopology idemAxioms`. We prove that `K` has finite products, that these
sheaves are the presheaves which turn the finite sums of `Kᵒᵖ` into products, and that the universal
field is the sheaf which takes at an object of `Kᵒᵖ` its ring of functions.

## Main definitions

* `regularSheaf`: the sheaf of the rings of functions;
* `universalField`: the same, as a sheaf of fields.

## Main results

* `isSheaf_idemAxioms_iff`: the sheaves are the presheaves which commute with finite products;
* `sheafEquivFiniteProducts`: the classifying topos of fields as a category of presheaves;
* `universalFieldIso`: the field attached to the identity of the classifying topos.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 4:44:06
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Constructible RegCat
open Buffalo.Topos.Exactness (sheaf_isGiraudTopos)

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-! ## The finite products of `K` -/

lemma bijective_congr {X Y : Type*} {f g : X → Y} (hf : Function.Bijective f)
    (h : ∀ x, f x = g x) : Function.Bijective g := (funext h : f = g) ▸ hf

/-- A zero ring is a terminal object of `K`. -/
noncomputable def isTerminalOfZero {t : FPModel RegCat.{v}} (h : (0 : (rr t).obj) = 1) :
    IsTerminal t :=
  have : Subsingleton (rr t).obj := subsingleton_of_zero_eq_one h
  IsTerminal.ofUniqueHom (fun _ => (FPModel.incl RegCat.{v}).preimage (ObjectProperty.homMk
      (CommRingCat.ofHom
        { toFun := fun _ => 0
          map_one' := Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_zero' := Subsingleton.elim _ _
          map_add' := fun _ _ => Subsingleton.elim _ _ })))
    fun _ _ => rrMap_ext fun _ => Subsingleton.elim _ _

lemma exists_zero_rr : ∃ t : FPModel RegCat.{v}, (0 : (rr t).obj) = 1 := by
  obtain ⟨k, -, -⟩ := exists_free_rr.{v}
  obtain ⟨t, f, hf, -⟩ := exists_quotient_rr k 1
  exact ⟨t, by rw [← hf, map_one]⟩

lemma zero_eq_one_of_isTerminal {t : FPModel RegCat.{v}} (h : IsTerminal t) :
    (0 : (rr t).obj) = 1 := by
  obtain ⟨s, hs⟩ := exists_zero_rr.{v}
  have := congrArg (rrMap (h.from s)).hom hs
  rwa [map_zero, map_one] at this

lemma exists_isProd_rr (a b : FPModel RegCat.{v}) :
    ∃ (k : FPModel RegCat.{v}) (f₀ : k ⟶ a) (f₁ : k ⟶ b), IsProd f₀ f₁ := by
  obtain ⟨k, ⟨e⟩⟩ := exists_rr (prod (rr a) (rr b)) (isFinitelyPresentable_prod _ _
    ((equivSmallModel _).inverse.obj a).property ((equivSmallModel _).inverse.obj b).property)
  let p : prod (rr a) (rr b) ⟶ rr a := ObjectProperty.homMk (CommRingCat.ofHom (RingHom.fst _ _))
  let q : prod (rr a) (rr b) ⟶ rr b := ObjectProperty.homMk (CommRingCat.ofHom (RingHom.snd _ _))
  refine ⟨k, (FPModel.incl RegCat.{v}).preimage (e.hom ≫ p),
    (FPModel.incl RegCat.{v}).preimage (e.hom ≫ q), ?_⟩
  have h1 (x : (rr k).obj) : ((rrMap ((FPModel.incl RegCat.{v}).preimage (e.hom ≫ p))).hom x,
      (rrMap ((FPModel.incl RegCat.{v}).preimage (e.hom ≫ q))).hom x) = e.hom.hom x := by
    rw [rrMap_preimage, rrMap_preimage]
    rfl
  have h2 : Function.Bijective e.hom.hom :=
    Function.bijective_iff_has_inverse.2 ⟨e.inv.hom, hom_inv_apply e, inv_hom_apply e⟩
  exact bijective_congr h2 fun x => (h1 x).symm

instance : HasTerminal (FPModel RegCat.{v}) :=
  (isTerminalOfZero exists_zero_rr.{v}.choose_spec).hasTerminal

instance : HasBinaryProducts (FPModel RegCat.{v}) :=
  have (a b : FPModel RegCat.{v}) : HasLimit (pair a b) := by
    obtain ⟨k, f₀, f₁, h⟩ := exists_isProd_rr a b
    exact ⟨⟨_, h.isLimit⟩⟩
  hasBinaryProducts_of_hasLimit_pair _

/-- The category `K` has finite products; in other words `Kᵒᵖ` has finite sums. -/
instance : HasFiniteProducts (FPModel RegCat.{v}) := hasFiniteProducts_of_has_binary_and_terminal

/-- The products of `K` are products of rings. -/
lemma isProd_of_isLimit {k a b : FPModel RegCat.{v}} {f₀ : k ⟶ a} {f₁ : k ⟶ b}
    (h : IsLimit (BinaryFan.mk f₀ f₁)) : IsProd f₀ f₁ := by
  obtain ⟨k', g₀, g₁, hg⟩ := exists_isProd_rr a b
  let e : k ≅ k' := h.conePointUniqueUpToIso hg.isLimit
  have h₀ : e.hom ≫ g₀ = f₀ := h.conePointUniqueUpToIso_hom_comp hg.isLimit ⟨.left⟩
  have h₁ : e.hom ≫ g₁ = f₁ := h.conePointUniqueUpToIso_hom_comp hg.isLimit ⟨.right⟩
  let e' : rr k ≅ rr k' := (FPModel.incl RegCat.{v}).mapIso e
  have h2 : Function.Bijective e'.hom.hom :=
    Function.bijective_iff_has_inverse.2 ⟨e'.inv.hom, hom_inv_apply e', inv_hom_apply e'⟩
  refine bijective_congr (hg.comp h2) fun x => ?_
  rw [← h₀, ← h₁]
  exact Prod.ext (rrMap_comp e.hom g₀ x).symm (rrMap_comp e.hom g₁ x).symm

/-! ## The sheaves and the finite products -/

/-- A cone of sets over two sets is a product if and only if the map to the product is bijective. -/
lemma nonempty_isLimit_iff {X Y Z : Type v} (p : X ⟶ Y) (q : X ⟶ Z) :
    Nonempty (IsLimit (BinaryFan.mk p q)) ↔ Function.Bijective fun x => (p x, q x) := by
  constructor
  · rintro ⟨h⟩
    let e : X ≅ (Y × Z : Type v) := h.conePointUniqueUpToIso (Types.binaryProductLimit Y Z)
    have h₀ : e.hom ≫ (Types.binaryProductCone Y Z).fst = p :=
      h.conePointUniqueUpToIso_hom_comp (Types.binaryProductLimit Y Z) ⟨.left⟩
    have h₁ : e.hom ≫ (Types.binaryProductCone Y Z).snd = q :=
      h.conePointUniqueUpToIso_hom_comp (Types.binaryProductLimit Y Z) ⟨.right⟩
    refine bijective_congr e.toEquiv.bijective fun x => ?_
    rw [← h₀, ← h₁]
    rfl
  · intro h
    let e : X ≅ (Y × Z : Type v) := (Equiv.ofBijective _ h).toIso
    exact ⟨(Types.binaryProductLimit Y Z).ofIsoLimit (BinaryFan.ext e rfl rfl).symm⟩

/-- The sheaves for the topology generated by the axioms are the presheaves on `Kᵒᵖ` which turn the
finite sums into products. -/
theorem isSheaf_idemAxioms_iff (F : (FPModel RegCat.{v})ᵒᵖᵒᵖ ⥤ Type v) :
    Presheaf.IsSheaf (geomTopology idemAxioms.{v}) F ↔ PreservesFiniteProducts F := by
  let G : FPModel RegCat.{v} ⥤ Type v := opOp _ ⋙ F
  rw [isSheaf_iff_isProd]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : PreservesLimit (Functor.empty.{0} (FPModel RegCat.{v})) G := by
      obtain ⟨t, ht⟩ := exists_zero_rr.{v}
      obtain ⟨u⟩ := h1 t ht
      exact preservesLimit_of_preserves_limit_cone (isTerminalOfZero ht)
        ((isLimitMapConeEmptyConeEquiv G t).symm ((Types.isTerminalEquivUnique _).symm u))
    have h4 : PreservesLimitsOfShape (Discrete PEmpty.{1}) G :=
      preservesLimitsOfShape_pempty_of_preservesTerminal G
    have h5 (a b : FPModel RegCat.{v}) : PreservesLimit (pair a b) G := by
      obtain ⟨k, f₀, f₁, h⟩ := exists_isProd_rr a b
      obtain ⟨hl⟩ := (nonempty_isLimit_iff (G.map f₀) (G.map f₁)).2 (h2 f₀ f₁ h)
      exact preservesLimit_of_preserves_limit_cone h.isLimit
        ((isLimitMapConeBinaryFanEquiv G f₀ f₁).symm hl)
    have h6 : PreservesLimitsOfShape (Discrete WalkingPair) G :=
      ⟨fun {K} => preservesLimit_of_iso_diagram G (diagramIsoPair K).symm⟩
    have h7 : PreservesFiniteProducts G := .of_preserves_binary_and_terminal G
    have h8 : PreservesFiniteProducts ((opOpEquivalence (FPModel RegCat.{v})).functor ⋙ G) :=
      inferInstance
    exact h8
  · intro hF
    have hG : PreservesFiniteProducts G :=
      inferInstanceAs (PreservesFiniteProducts ((opOpEquivalence _).inverse ⋙ F))
    refine ⟨fun t ht => ⟨Types.isTerminalEquivUnique _ ((isTerminalOfZero ht).isTerminalObj G t)⟩,
      fun {k a b} f₀ f₁ h => ?_⟩
    exact (nonempty_isLimit_iff (G.map f₀) (G.map f₁)).1
      ⟨isLimitMapConeBinaryFanEquiv G f₀ f₁ (isLimitOfPreserves G h.isLimit)⟩

/-- The presheaves of sets on `Kᵒᵖ` which turn the finite sums into products. -/
def FiniteProductPresheaf : ObjectProperty ((FPModel RegCat.{v})ᵒᵖᵒᵖ ⥤ Type v) :=
  fun F => PreservesFiniteProducts F

/-- ORG14LNb5gE-17046 (4:44:06) [prop], second part. The classifying topos of fields is the category
of the presheaves of sets on `Kᵒᵖ` which turn the finite sums into products, where `K` is the
category of the finitely presentable regular rings: `Kᵒᵖ` is the category of the compact spaces
`Spec A` with the constructible topology, `A` of finite type over `ℤ`, the morphisms being those of
the rings of constructible functions. -/
@[buffalo "ORG14LNb5gE-17046"]
noncomputable def sheafEquivFiniteProducts : Sheaf (geomTopology idemAxioms.{v}) (Type v) ≌
    FiniteProductPresheaf.{v}.FullSubcategory :=
  ObjectProperty.fullSubcategoryCongr (funext fun F => propext (isSheaf_idemAxioms_iff F))

/-! ## The universal field -/

/-- The presheaf of the rings of functions. -/
noncomputable def regularPresheaf : (FPModel RegCat.{v})ᵒᵖᵒᵖ ⥤ RegCat.{v} :=
  unopUnop _ ⋙ FPModel.incl RegCat.{v}

/-- The sheaf of the rings of functions. -/
noncomputable def regularSheaf : Sheaf (geomTopology idemAxioms.{v}) RegCat.{v} :=
  ⟨regularPresheaf, by
    refine Presheaf.isSheaf_of_isSheaf_comp _ _ isRegular.ι
      ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat.{v})).2
        ((isSheaf_iff_isProd _).2 ⟨fun t ht => ?_, fun f₀ f₁ h => h⟩))
    have : Subsingleton (rr t).obj := subsingleton_of_zero_eq_one ht
    exact ⟨⟨⟨(0 : (rr t).obj)⟩, fun _ => Subsingleton.elim (α := (rr t).obj) _ _⟩⟩⟩

lemma isFieldSheaf_regularSheaf : IsFieldSheaf _ (underRing regularSheaf.{v}) := by
  refine ⟨fun ⟨k⟩ h => mem_geomTopology _ (Or.inr ⟨h, rfl⟩), fun ⟨k⟩ a => ?_⟩
  change (rr k).obj at a
  obtain ⟨b, hb⟩ := (rr k).property a
  have hi : IsIdempotentElem (a * b) := by
    change a * b * (a * b) = a * b
    rw [show a * b * (a * b) = a * a * b * b by ring, hb]
  refine GrothendieckTopology.superset_covering _ ?_
    (mem_geomTopology idemAxioms.{v} (c := op k) (Or.inl ⟨_, hi, rfl⟩))
  rintro ⟨V⟩ g hg
  change (rrMap g.unop).hom a = 0 ∨ IsUnit ((rrMap g.unop).hom a)
  refine hg.imp (fun h => ?_) fun h => ?_
  · rw [← hb, mul_assoc, map_mul, h, mul_zero]
  · rw [map_mul] at h
    exact IsUnit.of_mul_eq_one _ h

/-- The universal field: the sheaf of fields on `Kᵒᵖ` which takes at `X` its ring of functions. -/
noncomputable def universalField : (IsFieldSheaf (geomTopology idemAxioms.{v})).FullSubcategory :=
  ⟨underRing regularSheaf, isFieldSheaf_regularSheaf⟩

/-- The functor attached to the sheaf of the rings of functions is the canonical functor from the
site to its topos. -/
noncomputable def homSheafRegularIso :
    genObj (geomTopology idemAxioms.{v}) ≅ homSheaf (FPModel.incl RegCat.{v}) _ regularSheaf :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun c => NatIso.ofComponents
      (fun d => ((opEquiv d.unop c).trans
        (Functor.FullyFaithful.ofFullyFaithful (FPModel.incl RegCat.{v})).homEquiv).toIso)
        fun f => by
          ext g
          exact (FPModel.incl RegCat.{v}).map_comp _ _) fun f => by
      ext d g
      exact (FPModel.incl RegCat.{v}).map_comp _ _ :
    yoneda ≅ homSheaf (FPModel.incl RegCat.{v}) _ regularSheaf ⋙ sheafToPresheaf _ _)
      (presheafToSheaf _ (Type v)) ≪≫
  Functor.associator _ _ _ ≪≫
  Functor.isoWhiskerLeft _
    (asIso (sheafificationAdjunction (geomTopology idemAxioms.{v}) (Type v)).counit) ≪≫
  Functor.rightUnitor _

/-- The identity of the classifying topos, as an inverse image. -/
noncomputable def idInvIm : InvIm (Sheaf (geomTopology idemAxioms.{v}) (Type v))
    (Sheaf (geomTopology idemAxioms.{v}) (Type v)) :=
  ⟨𝟭 _, ⟨inferInstance, inferInstance⟩⟩

/-- ORG14LNb5gE-17046 (4:44:06) [prop], third part. The universal field, that is the sheaf of fields
on `Kᵒᵖ` attached to the identity of the classifying topos, is the sheaf which takes at an object of
`Kᵒᵖ` its ring of (constructible) functions. -/
@[buffalo "ORG14LNb5gE-17046"]
noncomputable def universalFieldIso :
    (fieldsClassifiedRegular (geomTopology idemAxioms.{v})).functor.obj idInvIm ≅ universalField :=
  let P : (Satisfies (FPModel.incl RegCat.{v}) (geomTopology idemAxioms.{v})
      idemAxioms).FullSubcategory :=
    ⟨regularSheaf, (satisfies_idemAxioms_iff _).2 isFieldSheaf_regularSheaf⟩
  let S := satisfiesEquiv (FPModel.incl RegCat.{v}) (geomTopology idemAxioms.{v}) idemAxioms
  let e : (sheafClassifies (geomTopology idemAxioms.{v}) (sheaf_isGiraudTopos _)).functor.obj
      idInvIm ≅ S.functor.obj P :=
    ObjectProperty.isoMk _ (Functor.rightUnitor _ ≪≫ homSheafRegularIso)
  (idemFieldEquiv _).functor.mapIso (S.inverse.mapIso e ≪≫ (S.unitIso.app P).symm)

end Buffalo.Topos.Classify
