/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.TorsorObjects
import Grothendieck.Attr

/-!
# Buffalo, topos theory: field objects and stalks

A functor `F` which commutes with finite products sends a ring object `A` to a ring object `F(A)`;
if it commutes with finite limits and with binary coproducts, the arrow `F(A)^* ⊔ e → F(A)` is, up
to isomorphism, the image of `A^* ⊔ e → A`. Applied to the stalk functors and to the constant sheaf
functor, this gives the two entries on fields.

## Main results

* `RingObj.map`: the image of a ring object by a functor which commutes with finite products;
* `isFieldObj_map_iff`: `F(A)` is a field object iff `F` sends `A^* ⊔ e → A` to an isomorphism;
* `isFieldObj_type_iff`: a ring object of the category of sets is a field object iff its ring of
  elements is a field;
* `isFieldObj_iff_stalks`: a ring object of `Sh(X)` is a field object iff its stalks are fields;
* `constSheaf_isFieldObj`: the constant sheaf of a field is a field object.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

universe v₁ v₂ u₁ u₂ u

namespace Buffalo.Topos.Field

open Buffalo.Topos.Part02

section General

variable {C : Type u₁} [Category.{v₁} C] [HasFiniteProducts C]
  {D : Type u₂} [Category.{v₂} D] [HasFiniteProducts D] (F : C ⥤ D) [PreservesFiniteProducts F]
  (A : C)

section Ops

variable {A} {Z : D}

/-- The arrow `Z → F(A × A)` with components `a` and `b`. -/
def pairing (a b : Z ⟶ F.obj A) : Z ⟶ F.obj (A ⨯ A) :=
  prod.lift a b ≫ inv (prodComparison F A A)

omit [HasFiniteProducts D] in
lemma pairing_fst (a b : Z ⟶ F.obj A) : pairing F a b ≫ F.map prod.fst = a := by
  simp [pairing, inv_prodComparison_map_fst]

omit [HasFiniteProducts D] in
lemma pairing_snd (a b : Z ⟶ F.obj A) : pairing F a b ≫ F.map prod.snd = b := by
  simp [pairing, inv_prodComparison_map_snd]

omit [HasFiniteProducts D] in
lemma pairing_comp {W : C} (t : Z ⟶ F.obj W) (f g : W ⟶ A) :
    pairing F (t ≫ F.map f) (t ≫ F.map g) = t ≫ F.map (prod.lift f g) := by
  rw [pairing, IsIso.comp_inv_eq, Category.assoc]
  apply prod.hom_ext <;> simp [← F.map_comp]

omit [HasFiniteProducts D] in
/-- Three arrows to `F(A)` come from one arrow to `F(A × (A × A))`. -/
lemma exists_triple (a b c : Z ⟶ F.obj A) : ∃ (W : C) (t : Z ⟶ F.obj W) (f g h : W ⟶ A),
    a = t ≫ F.map f ∧ b = t ≫ F.map g ∧ c = t ≫ F.map h := by
  refine ⟨A ⨯ (A ⨯ A), prod.lift a (pairing F b c) ≫ inv (prodComparison F A (A ⨯ A)), prod.fst,
    prod.snd ≫ prod.fst, prod.snd ≫ prod.snd, ?_, ?_, ?_⟩
  · simp [inv_prodComparison_map_fst]
  · simp [inv_prodComparison_map_snd_assoc, pairing_fst]
  · simp [inv_prodComparison_map_snd_assoc, pairing_snd]

/-- The operation on `Hom(Z, F(A))` defined by an operation `m : A × A → A`. -/
def op₂ (m : A ⨯ A ⟶ A) (a b : Z ⟶ F.obj A) : Z ⟶ F.obj A := pairing F a b ≫ F.map m

omit [HasFiniteProducts D] in
lemma op₂_comp (m : A ⨯ A ⟶ A) {W : C} (t : Z ⟶ F.obj W) (f g : W ⟶ A) :
    op₂ F m (t ≫ F.map f) (t ≫ F.map g) = t ≫ F.map (prod.lift f g ≫ m) := by
  rw [op₂, pairing_comp, Category.assoc, ← F.map_comp]

omit [HasFiniteProducts D] in
lemma comp_op₂ (m : A ⨯ A ⟶ A) {Z' : D} (h : Z' ⟶ Z) (a b : Z ⟶ F.obj A) :
    h ≫ op₂ F m a b = op₂ F m (h ≫ a) (h ≫ b) := by
  simp only [op₂, pairing, ← prod.comp_lift_assoc, Category.assoc]

/-- The constant of `Hom(Z, F(A))` defined by a constant `c : e → A`. -/
def op₀ (c : ⊤_ C ⟶ A) (Z : D) : Z ⟶ F.obj A :=
  terminal.from Z ≫ inv (terminalComparison F) ≫ F.map c

lemma op₀_eq (c : ⊤_ C ⟶ A) {W : C} (t : Z ⟶ F.obj W) :
    op₀ F c Z = t ≫ F.map (terminal.from W ≫ c) := by
  have h : terminal.from Z = t ≫ F.map (terminal.from W) ≫ terminalComparison F :=
    Subsingleton.elim _ _
  simp [op₀, h]

lemma comp_op₀ (c : ⊤_ C ⟶ A) {Z' : D} (h : Z' ⟶ Z) : h ≫ op₀ F c Z = op₀ F c Z' := by
  simp only [op₀, ← Category.assoc]
  congr 2
  exact Subsingleton.elim _ _

end Ops

variable [RingObj A]

/-- The sum `A × A → A`. -/
def ringAdd : A ⨯ A ⟶ A := (prod.fst : A ⨯ A ⟶ A) + prod.snd

variable {A} in
omit [HasFiniteProducts C] in
lemma comp_neg {Z Z' : C} (h : Z' ⟶ Z) (a : Z ⟶ A) : h ≫ (-a) = -(h ≫ a) := by
  rw [eq_neg_iff_add_eq_zero, ← RingObj.comp_add, neg_add_cancel, RingObj.comp_zero]

variable {A} in
lemma lift_ringAdd {Z : C} (a b : Z ⟶ A) : prod.lift a b ≫ ringAdd A = a + b := by
  rw [ringAdd, RingObj.comp_add, prod.lift_fst, prod.lift_snd]

/-- The ring structure on `Hom(Z, F(A))`. -/
@[instance_reducible]
def mapRing (Z : D) : CommRing (Z ⟶ F.obj A) :=
  letI : Add (Z ⟶ F.obj A) := ⟨op₂ F (ringAdd A)⟩
  letI : Zero (Z ⟶ F.obj A) := ⟨op₀ F (ringZero A) Z⟩
  letI : Neg (Z ⟶ F.obj A) := ⟨fun a => a ≫ F.map (-(𝟙 A))⟩
  { add := op₂ F (ringAdd A)
    mul := op₂ F (ringMul A)
    zero := op₀ F (ringZero A) Z
    one := op₀ F (ringOne A) Z
    neg := fun a => a ≫ F.map (-(𝟙 A))
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := fun a b c => by
      obtain ⟨W, t, f, g, h, rfl, rfl, rfl⟩ := exists_triple F a b c
      change op₂ F _ (op₂ F _ _ _) _ = op₂ F _ _ (op₂ F _ _ _)
      simp only [op₂_comp, lift_ringAdd, add_assoc]
    zero_add := fun a => by
      obtain ⟨W, t, f, g, h, rfl, -, -⟩ := exists_triple F a a a
      change op₂ F _ (op₀ F _ _) _ = _
      rw [op₀_eq F _ t, op₂_comp, lift_ringAdd, from_ringZero, zero_add]
    add_zero := fun a => by
      obtain ⟨W, t, f, g, h, rfl, -, -⟩ := exists_triple F a a a
      change op₂ F _ _ (op₀ F _ _) = _
      rw [op₀_eq F _ t, op₂_comp, lift_ringAdd, from_ringZero, add_zero]
    add_comm := fun a b => by
      obtain ⟨W, t, f, g, h, rfl, rfl, -⟩ := exists_triple F a b b
      change op₂ F _ _ _ = op₂ F _ _ _
      simp only [op₂_comp, lift_ringAdd, add_comm]
    neg_add_cancel := fun a => by
      obtain ⟨W, t, f, g, h, rfl, -, -⟩ := exists_triple F a a a
      change op₂ F _ ((t ≫ F.map f) ≫ F.map (-(𝟙 A))) _ = op₀ F _ _
      rw [Category.assoc, ← F.map_comp, op₂_comp, lift_ringAdd, comp_neg, Category.comp_id,
        neg_add_cancel, op₀_eq F _ t, from_ringZero]
    mul_assoc := fun a b c => by
      obtain ⟨W, t, f, g, h, rfl, rfl, rfl⟩ := exists_triple F a b c
      change op₂ F _ (op₂ F _ _ _) _ = op₂ F _ _ (op₂ F _ _ _)
      simp only [op₂_comp, lift_ringMul, mul_assoc]
    one_mul := fun a => by
      obtain ⟨W, t, f, g, h, rfl, -, -⟩ := exists_triple F a a a
      change op₂ F _ (op₀ F _ _) _ = _
      rw [op₀_eq F _ t, op₂_comp, lift_ringMul, from_ringOne, one_mul]
    mul_one := fun a => by
      obtain ⟨W, t, f, g, h, rfl, -, -⟩ := exists_triple F a a a
      change op₂ F _ _ (op₀ F _ _) = _
      rw [op₀_eq F _ t, op₂_comp, lift_ringMul, from_ringOne, mul_one]
    mul_comm := fun a b => by
      obtain ⟨W, t, f, g, h, rfl, rfl, -⟩ := exists_triple F a b b
      change op₂ F _ _ _ = op₂ F _ _ _
      simp only [op₂_comp, lift_ringMul, mul_comm]
    left_distrib := fun a b c => by
      obtain ⟨W, t, f, g, h, rfl, rfl, rfl⟩ := exists_triple F a b c
      change op₂ F _ _ (op₂ F _ _ _) = op₂ F _ (op₂ F _ _ _) (op₂ F _ _ _)
      simp only [op₂_comp, lift_ringMul, lift_ringAdd, mul_add]
    right_distrib := fun a b c => by
      obtain ⟨W, t, f, g, h, rfl, rfl, rfl⟩ := exists_triple F a b c
      change op₂ F _ (op₂ F _ _ _) _ = op₂ F _ (op₂ F _ _ _) (op₂ F _ _ _)
      simp only [op₂_comp, lift_ringMul, lift_ringAdd, add_mul]
    zero_mul := fun a => by
      obtain ⟨W, t, f, g, h, rfl, -, -⟩ := exists_triple F a a a
      change op₂ F _ (op₀ F _ _) _ = op₀ F _ _
      rw [op₀_eq F _ t, op₂_comp, lift_ringMul, from_ringZero, zero_mul]
    mul_zero := fun a => by
      obtain ⟨W, t, f, g, h, rfl, -, -⟩ := exists_triple F a a a
      change op₂ F _ _ (op₀ F _ _) = op₀ F _ _
      rw [op₀_eq F _ t, op₂_comp, lift_ringMul, from_ringZero, mul_zero] }

/-- The image of a ring object by a functor which commutes with finite products. -/
@[instance_reducible]
def RingObj.map : RingObj (F.obj A) where
  ring := mapRing F A
  comp_add h a b := comp_op₂ F _ h a b
  comp_mul h a b := comp_op₂ F _ h a b
  comp_zero h := comp_op₀ F _ h
  comp_one h := comp_op₀ F _ h

attribute [local instance] RingObj.map

lemma prodComparison_ringMul : prodComparison F A A ≫ ringMul (F.obj A) = F.map (ringMul A) := by
  have h : prodComparison F A A = prod.lift (𝟙 _ ≫ F.map prod.fst) (𝟙 _ ≫ F.map prod.snd) := by
    apply prod.hom_ext <;> simp
  rw [h, lift_ringMul]
  change op₂ F (ringMul A) _ _ = _
  rw [op₂_comp, Category.id_comp, prod.lift_fst_snd, Category.id_comp]

omit [Part02.RingObj A] in
lemma terminalComparison_op₀ (c : ⊤_ C ⟶ A) : terminalComparison F ≫ op₀ F c (⊤_ D) = F.map c := by
  rw [comp_op₀, op₀_eq F c (𝟙 _), Category.id_comp,
    Subsingleton.elim (terminal.from (⊤_ C)) (𝟙 _), Category.id_comp]

variable [HasPullbacks C] [HasPullbacks D] [PreservesLimitsOfShape WalkingCospan F]
  [HasBinaryCoproducts C] [HasBinaryCoproducts D]
  [PreservesColimitsOfShape (Discrete WalkingPair) F]

/-- The units of `F(A)` are the image of the units of `A`. -/
def unitsIso : F.obj (unitsObj A) ≅ unitsObj (F.obj A) :=
  PreservesPullback.iso F (ringMul A) (ringOne A) ≪≫
    asIso (pullback.map (F.map (ringMul A)) (F.map (ringOne A)) (ringMul (F.obj A))
      (ringOne (F.obj A)) (prodComparison F A A) (terminalComparison F) (𝟙 _)
      (by rw [Category.comp_id, prodComparison_ringMul])
      (by rw [Category.comp_id]; exact (terminalComparison_op₀ F A (ringOne A)).symm))

/-- `F(A)` is a field object if and only if `F` sends the arrow `A^* ⊔ e → A` to an
isomorphism. -/
theorem isFieldObj_map_iff : IsFieldObj (F.obj A) ↔ IsIso (F.map (unitsZeroArrow A)) := by
  let φ : F.obj (unitsObj A) ⨿ F.obj (⊤_ C) ⟶ unitsObj (F.obj A) ⨿ ⊤_ D :=
    coprod.map (unitsIso F A).hom (terminalComparison F)
  have h : φ ≫ unitsZeroArrow (F.obj A) = coprodComparison F _ _ ≫ F.map (unitsZeroArrow A) := by
    apply coprod.hom_ext
    · simp only [φ, unitsZeroArrow, coprod.inl_map_assoc, coprod.inl_desc, unitsIso, Iso.trans_hom,
        asIso_hom, Category.assoc, pullback.lift_fst_assoc, pullback.map,
        PreservesPullback.iso_hom_fst_assoc, prodComparison_fst, ← F.map_comp,
        inl_coprodComparison_assoc]
    · simp only [φ, unitsZeroArrow, coprod.inr_map_assoc, coprod.inr_desc,
        inr_coprodComparison_assoc, ← F.map_comp]
      exact terminalComparison_op₀ F A _
  rw [IsFieldObj, ← isIso_comp_left_iff φ, h, isIso_comp_left_iff]

theorem IsFieldObj.map (h : IsFieldObj A) : IsFieldObj (F.obj A) := by
  have : IsIso (unitsZeroArrow A) := h
  exact (isFieldObj_map_iff F A).2 inferInstance

end General

/-! ### Sets -/

section Sets

lemma isIso_desc_iff {A B C : Type u} (f : A ⟶ C) (g : B ⟶ C) :
    IsIso (coprod.desc f g) ↔ Function.Injective f ∧ Function.Injective g ∧
      IsCompl (Set.range f) (Set.range g) := by
  refine Iff.trans ⟨fun _ => ⟨?_⟩, fun ⟨h⟩ => ?_⟩
    (Types.binaryCofan_isColimit_iff (BinaryCofan.mk f g))
  · exact IsColimit.ofIsoColimit (coprodIsCoprod A B)
      (BinaryCofan.ext (asIso (coprod.desc f g)) (by simp) (by simp))
  · have h1 : coprod.desc f g = ((coprodIsCoprod A B).coconePointUniqueUpToIso h).hom := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc]
        exact ((coprodIsCoprod A B).comp_coconePointUniqueUpToIso_hom h ⟨.left⟩).symm
      · rw [coprod.inr_desc]
        exact ((coprodIsCoprod A B).comp_coconePointUniqueUpToIso_hom h ⟨.right⟩).symm
    rw [h1]
    infer_instance

/-- An element of a set, seen as an arrow from the one-point set. -/
abbrev pt {A : Type u} (a : A) : PUnit.{u + 1} ⟶ A := ↾fun _ => a

/-- A ring object `A` of the category of sets is a field object if and only if the ring of its
elements is a field. -/
theorem isFieldObj_type_iff (A : Type u) [Part02.RingObj A] :
    IsFieldObj A ↔ IsField (PUnit.{u + 1} ⟶ A) := by
  let uf : unitsObj A ⟶ A := pullback.fst (ringMul A) (ringOne A) ≫ prod.fst
  have hval (w : unitsObj A) : pt (uf w) = (unitsObj_hom A PUnit (pt w)).val := rfl
  have hz (t : (⊤_ Type u : Type u)) : pt (ringZero A t) = 0 := by
    rw [← from_ringZero (A := A) PUnit]
    have h1 : (pt t : PUnit.{u + 1} ⟶ (⊤_ Type u)) = terminal.from _ := Subsingleton.elim _ _
    rw [← h1]
    rfl
  have hsub : Subsingleton (⊤_ Type u : Type u) :=
    (Types.terminalIso.toEquiv : (⊤_ Type u : Type u) ≃ PUnit).subsingleton
  obtain ⟨t₀⟩ : Nonempty (⊤_ Type u : Type u) :=
    ⟨(Types.terminalIso.toEquiv : (⊤_ Type u : Type u) ≃ PUnit).symm PUnit.unit⟩
  have hinj {a b : A} (h : (pt a : PUnit.{u + 1} ⟶ A) = pt b) : a = b :=
    ConcreteCategory.congr_hom h PUnit.unit
  have hrange (a : A) : a ∈ Set.range uf ↔ IsUnit (pt a : PUnit.{u + 1} ⟶ A) := by
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨unitsObj_hom A PUnit (pt w), (hval w).symm⟩
    · rintro ⟨v, hv⟩
      refine ⟨(unitsObj_hom A PUnit).symm v PUnit.unit, hinj ?_⟩
      rw [hval, ← hv]
      exact congrArg Units.val ((unitsObj_hom A PUnit).apply_symm_apply v)
  have hrange' (a : A) : a ∈ Set.range (ringZero A) ↔ (pt a : PUnit.{u + 1} ⟶ A) = 0 :=
    ⟨by rintro ⟨t, rfl⟩; exact hz t, fun h => ⟨t₀, hinj ((hz t₀).trans h.symm)⟩⟩
  have hinj₁ : Function.Injective uf := fun w w' h => by
    have h1 : unitsObj_hom A PUnit (pt w) = unitsObj_hom A PUnit (pt w') :=
      Units.ext (congrArg pt h)
    exact ConcreteCategory.congr_hom ((unitsObj_hom A PUnit).injective h1) PUnit.unit
  have hinj₂ : Function.Injective (ringZero A) := fun a b _ => hsub.elim a b
  refine (isIso_desc_iff uf (ringZero A)).trans ⟨fun ⟨_, _, h⟩ => ?_, fun h => ⟨hinj₁, hinj₂, ?_⟩⟩
  · have hdis := Set.disjoint_left.1 h.disjoint
    have hcod : Set.range uf ∪ Set.range (ringZero A) = Set.univ := codisjoint_iff.1 h.codisjoint
    refine ⟨⟨0, 1, fun h01 => ?_⟩, mul_comm, fun {a} ha => ?_⟩
    · have h1 : (pt ((1 : PUnit.{u + 1} ⟶ A) PUnit.unit) : PUnit.{u + 1} ⟶ A) = 1 := rfl
      exact hdis ((hrange _).2 (h1 ▸ isUnit_one)) ((hrange' _).2 (h1.trans h01.symm))
    · have h1 : (pt (a PUnit.unit) : PUnit.{u + 1} ⟶ A) = a := rfl
      rcases (hcod ▸ Set.mem_univ (a PUnit.unit) :
        a PUnit.unit ∈ Set.range uf ∪ Set.range (ringZero A)) with h2 | h2
      · exact (h1 ▸ (hrange _).1 h2 : IsUnit a).exists_right_inv
      · exact absurd (h1.symm.trans ((hrange' _).1 h2)) ha
  · let _ := h.toField
    constructor
    · rw [Set.disjoint_left]
      intro a h1 h2
      have h3 := (hrange a).1 h1
      rw [(hrange' a).1 h2] at h3
      obtain ⟨x, y, hxy⟩ := h.exists_pair_ne
      have := isUnit_zero_iff.1 h3
      exact hxy (by rw [← one_mul x, ← one_mul y, ← this, zero_mul, zero_mul])
    · refine codisjoint_iff.2 (Set.eq_univ_iff_forall.2 fun a => ?_)
      by_cases ha : (pt a : PUnit.{u + 1} ⟶ A) = 0
      · exact Or.inr ((hrange' a).2 ha)
      · obtain ⟨b, hb⟩ := h.mul_inv_cancel ha
        exact Or.inl ((hrange a).2 (IsUnit.of_mul_eq_one b hb))

/-- The ring object of the category of sets defined by a commutative ring. -/
@[instance_reducible]
def ringObjType (R : Type u) [CommRing R] : Part02.RingObj R where
  ring _ := TypeCat.homEquiv.commRing
  comp_add _ _ _ := rfl
  comp_mul _ _ _ := rfl
  comp_zero _ := rfl
  comp_one _ := rfl

end Sets

/-! ### Sheaves -/

section Sheaves

open Buffalo.Topos.Torsor

variable {X : TopCat.{u}}

attribute [local instance] RingObj.map

instance (x : X) : PreservesColimitsOfSize.{u, u} (stalkAt X x) :=
  have : PreservesColimitsOfSize.{u, u} ((Etale.etaleEquivSheaf X).inverse ⋙
      Equivariant.fibreEt x) := comp_preservesColimits _ _
  preservesColimits_of_natIso
    (Functor.isoWhiskerLeft (Etale.etaleEquivSheaf X).inverse
      (Equivariant.fibreEtIsoStalk x).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Etale.etaleEquivSheaf X).counitIso _ ≪≫ Functor.leftUnitor _)

/-- URU5jgTvjhU-22545 (6:15:45) [prop] A ring object `A` of `Sh(X)` is a field object, that is
`A^* ⊔ e → A` is an isomorphism, if and only if all its stalks `A_x` are fields. -/
@[buffalo "URU5jgTvjhU-22545"]
theorem isFieldObj_iff_stalks (A : TopCat.Sheaf (Type u) X) [Part02.RingObj A] :
    IsFieldObj A ↔ ∀ x : X, IsField (PUnit.{u + 1} ⟶ (stalkAt X x).obj A) := by
  have h (x : X) := (isFieldObj_type_iff ((stalkAt X x).obj A)).symm.trans
    (isFieldObj_map_iff (stalkAt X x) A)
  simp only [h]
  constructor
  · intro (_ : IsIso (unitsZeroArrow A)) x
    infer_instance
  · exact isIso_of_stalks _

/-- URU5jgTvjhU-22740 (6:19:00) [prop] For a field `K`, the constant sheaf `K_X` is a field object
of `Sh(X)`. -/
@[buffalo "URU5jgTvjhU-22740"]
theorem constSheaf_isFieldObj (K : Type u) [Field K] :
    letI := ringObjType K
    letI : Part02.RingObj (constSheaf (X := X) K) :=
      RingObj.map (constantSheaf (Opens.grothendieckTopology X) (Type u)) K
    IsFieldObj (constSheaf (X := X) K) := by
  let := ringObjType K
  have : PreservesColimitsOfSize.{u, u} (constantSheaf (Opens.grothendieckTopology X) (Type u)) :=
    (constantSheaf_adj (X := X)).leftAdjoint_preservesColimits
  refine IsFieldObj.map (constantSheaf (Opens.grothendieckTopology X) (Type u)) K ?_
  rw [isFieldObj_type_iff]
  refine MulEquiv.isField (Field.toIsField K)
    { toFun := fun a => a PUnit.unit, invFun := pt, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }

end Sheaves

end Buffalo.Topos.Field
