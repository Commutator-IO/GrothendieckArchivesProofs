/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ElementaryTopos
public import Buffalo.CategoryTheory.ToposDiaconescu
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.RingTheory.Flat.EquationalCriterion
import Grothendieck.Attr

/-!
# Buffalo, topos theory: flat modules and inverse images

Let `O` be a commutative ring object of a category `E` with finite limits and `M` an `O`-module,
given by the structures of ring and of module on the sets of points `T ⟶ O` and `T ⟶ M`. A functor
`F : E ⥤ E'` which preserves the finite limits sends them to a ring object `F O` and an
`F O`-module `F M` (`RingStr.map`, `AbStr.map`, `ModStr.map`).

The module `M` is flat (`IsFlat`) if it satisfies the equational criterion: every relation
`∑ aᵢ mᵢ = 0` between points defined on `T` is trivial, that is a consequence of relations between
the scalars, after composition with the morphisms of a jointly epimorphic family `T' ⟶ T`. In the
category of sets this is the usual notion (`isFlat_type_iff`). We prove that flatness is stable
under the inverse images by the morphisms of topoi (`IsFlat.map`). No point of the topoi is used.

The comparison of this definition with the exactness of the tensor product by `M` in a general
topos is not treated.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 4:47:21
* SGA 4, exposé V, § 8
-/

@[expose] public section

universe v v' u u'

open CategoryTheory Limits

namespace Buffalo.Topos.FlatObj

/-! ## Rings and modules in a category -/

section Structures

variable {E : Type u} [Category.{v} E]

/-- A structure of commutative ring on an object, given on its points. -/
class RingStr (O : E) where
  /-- the ring of the points defined on `T` -/
  ring : ∀ T : E, CommRing (T ⟶ O)
  comp_add : ∀ {S T : E} (s : S ⟶ T) (a b : T ⟶ O), s ≫ (a + b) = s ≫ a + s ≫ b
  comp_mul : ∀ {S T : E} (s : S ⟶ T) (a b : T ⟶ O), s ≫ (a * b) = s ≫ a * s ≫ b
  comp_one : ∀ {S T : E} (s : S ⟶ T), s ≫ (1 : T ⟶ O) = 1

/-- A structure of abelian group on an object, given on its points. -/
class AbStr (M : E) where
  /-- the group of the points defined on `T` -/
  grp : ∀ T : E, AddCommGroup (T ⟶ M)
  comp_add : ∀ {S T : E} (s : S ⟶ T) (a b : T ⟶ M), s ≫ (a + b) = s ≫ a + s ≫ b

attribute [instance_reducible] RingStr.ring AbStr.grp

attribute [local instance] RingStr.ring AbStr.grp

/-- A structure of module over the ring `O` on an abelian group, given on its points. -/
class ModStr (O M : E) [RingStr O] [AbStr M] where
  /-- the module of the points defined on `T` -/
  mod : ∀ T : E, Module (T ⟶ O) (T ⟶ M)
  comp_smul : ∀ {S T : E} (s : S ⟶ T) (a : T ⟶ O) (m : T ⟶ M), s ≫ (a • m) = (s ≫ a) • (s ≫ m)

attribute [instance_reducible] ModStr.mod

attribute [local instance] ModStr.mod

/-- The morphism of groups `m ↦ s ≫ m`. -/
def AbStr.pre {M : E} [AbStr M] {S T : E} (s : S ⟶ T) : (T ⟶ M) →+ (S ⟶ M) :=
  AddMonoidHom.mk' (s ≫ ·) (AbStr.comp_add s)

/-- The morphism of rings `a ↦ s ≫ a`. -/
def RingStr.pre {O : E} [RingStr O] {S T : E} (s : S ⟶ T) : (T ⟶ O) →+* (S ⟶ O) :=
  RingHom.mk' ⟨⟨(s ≫ ·), RingStr.comp_one s⟩, RingStr.comp_mul s⟩ (RingStr.comp_add s)

variable (O M : E) [RingStr O] [AbStr M] [ModStr O M]

/-- The module `M` is flat over `O`: every relation `∑ aᵢ mᵢ = 0` between points defined on `T` is
trivial on a jointly epimorphic family of morphisms to `T`. -/
def IsFlat : Prop := ∀ (T : E) (n : ℕ) (a : Fin n → (T ⟶ O)) (m : Fin n → (T ⟶ M)),
  ∑ i, a i • m i = 0 → ∀ {W : E} (u w : T ⟶ W), (∀ {S : E} (s : S ⟶ T),
    Module.IsTrivialRelation (fun i => s ≫ a i) (fun i => s ≫ m i) → s ≫ u = s ≫ w) → u = w

variable {O M}

lemma comp_relation {S T : E} (s : S ⟶ T) {n : ℕ} (a : Fin n → (T ⟶ O)) (m : Fin n → (T ⟶ M)) :
    s ≫ ∑ i, a i • m i = ∑ i, (s ≫ a i) • (s ≫ m i) :=
  (map_sum (AbStr.pre (M := M) s) _ _).trans
    (Finset.sum_congr rfl fun _ _ => ModStr.comp_smul s _ _)

lemma trivial_comp {S T : E} (s : S ⟶ T) {n : ℕ} {a : Fin n → (T ⟶ O)} {m : Fin n → (T ⟶ M)}
    (h : Module.IsTrivialRelation a m) :
    Module.IsTrivialRelation (fun i => s ≫ a i) (fun i => s ≫ m i) := by
  obtain ⟨k, b, y, h1, h2⟩ := h
  refine ⟨k, fun i j => s ≫ b i j, fun j => s ≫ y j, fun i => ?_, fun j => ?_⟩
  · change s ≫ m i = _
    rw [h1 i, comp_relation]
  · have h3 := congrArg (RingStr.pre s) (h2 j)
    rw [map_sum, map_zero] at h3
    exact (Finset.sum_congr rfl fun _ _ =>
      (RingStr.comp_mul s _ _).symm).trans h3

/-- In the category of sets, a commutative ring is a ring object. -/
@[instance_reducible]
def ringStrType (R : Type v) [CommRing R] : RingStr R where
  ring T := (TypeCat.homEquiv (X := T) (Y := R)).commRing
  comp_add _ _ _ := rfl
  comp_mul _ _ _ := rfl
  comp_one _ := rfl

/-- In the category of sets, an abelian group is an abelian group object. -/
@[instance_reducible]
def abStrType (M : Type v) [AddCommGroup M] : AbStr M where
  grp T := (TypeCat.homEquiv (X := T) (Y := M)).addCommGroup
  comp_add _ _ _ := rfl

/-- In the category of sets, a module is a module object. -/
@[instance_reducible]
def modStrType (R M : Type v) [CommRing R] [AddCommGroup M] [Module R M] :
    letI := ringStrType R
    letI := abStrType M
    ModStr R M :=
  letI := ringStrType R
  letI := abStrType M
  { mod := fun T =>
      letI : SMul (T ⟶ R) (T ⟶ M) := ⟨fun a m => ↾fun x => a x • m x⟩
      { one_smul := fun m => ConcreteCategory.hom_ext _ _ fun x => one_smul R (m x)
        mul_smul := fun a b m => ConcreteCategory.hom_ext _ _ fun x => mul_smul (a x) (b x) (m x)
        smul_zero := fun a => ConcreteCategory.hom_ext _ _ fun x => smul_zero (a x)
        smul_add := fun a m m' => ConcreteCategory.hom_ext _ _ fun x => smul_add (a x) (m x) (m' x)
        add_smul := fun a b m => ConcreteCategory.hom_ext _ _ fun x => add_smul (a x) (b x) (m x)
        zero_smul := fun m => ConcreteCategory.hom_ext _ _ fun x => zero_smul R (m x) }
    comp_smul := fun _ _ _ => rfl }

section TypeFlat

variable (R M : Type v) [CommRing R] [AddCommGroup M] [Module R M]

attribute [local instance] ringStrType abStrType modStrType

/-- The evaluation of the points of a ring at an element. -/
def evalRing {T : Type v} (x : T) : (T ⟶ R) →+* R :=
  RingHom.mk' ⟨⟨fun a => a x, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

/-- The evaluation of the points of a module at an element. -/
def evalMod {T : Type v} (x : T) : (T ⟶ M) →+ M :=
  AddMonoidHom.mk' (fun m => m x) fun _ _ => rfl

lemma eval_relation {T : Type v} (x : T) {n : ℕ} (a : Fin n → (T ⟶ R)) (m : Fin n → (T ⟶ M)) :
    (∑ i, a i • m i) x = ∑ i, a i x • m i x :=
  map_sum (evalMod M x) _ _

/-- In the category of sets, the flat modules in the sense of `IsFlat` are the flat modules. -/
theorem isFlat_type_iff : IsFlat R M ↔ Module.Flat R M := by
  constructor
  · intro h
    refine Module.Flat.of_forall_isTrivialRelation fun {n f x} hr => ?_
    by_contra hc
    have h1 : (↾fun _ => ULift.up True : PUnit.{v + 1} ⟶ ULift.{v} Prop) =
        ↾fun _ => ULift.up False := by
      refine h PUnit n (fun i => ↾fun _ => f i) (fun i => ↾fun _ => x i)
        (ConcreteCategory.hom_ext _ _ fun p => (eval_relation R M p _ _).trans hr) _ _
        fun {S} s hs => ConcreteCategory.hom_ext _ _ fun p => (hc ?_).elim
      obtain ⟨k, b, y, h1, h2⟩ := hs
      refine ⟨k, fun i j => b i j p, fun j => y j p, fun i => ?_, fun j => ?_⟩
      · exact (congrArg (evalMod M p) (h1 i)).trans (eval_relation R M p _ _)
      · exact (map_sum (evalRing R p) (fun i => (s ≫ ↾fun _ => f i) * b i j) _).symm.trans
          (congrArg (evalRing R p) (h2 j))
    exact false_of_true_eq_false (congrArg (fun g => (g PUnit.unit).down) h1)
  · intro h T n a m hr W u w huw
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have h1 : ∑ i, a i x • m i x = 0 :=
      (eval_relation R M x a m).symm.trans (congrArg (evalMod M x) hr)
    obtain ⟨k, b, y, h2, h3⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h1
    refine congrArg (fun g => g PUnit.unit) (huw (↾fun _ : PUnit.{v + 1} => x)
      ⟨k, fun i j => ↾fun _ => b i j, fun j => ↾fun _ => y j, fun i => ?_, fun j => ?_⟩)
    · exact ConcreteCategory.hom_ext _ _ fun p => (h2 i).trans
        (eval_relation R M p (fun j => ↾fun _ => b i j) fun j => ↾fun _ => y j).symm
    · exact ConcreteCategory.hom_ext _ _ fun p =>
        (map_sum (evalRing R p) _ _).trans (h3 j)

end TypeFlat

end Structures

/-! ## The image of a ring and of a module by a left exact functor -/

section Image

variable {E : Type u} [Category.{v} E] {E' : Type u'} [Category.{v'} E'] [HasFiniteLimits E]
  [HasFiniteLimits E'] (F : E ⥤ E') [PreservesFiniteLimits F]

/-- The operation on the points of the images defined by an operation on points. -/
noncomputable def op₂ {X Y Z : E} (op : ∀ S : E, (S ⟶ X) → (S ⟶ Y) → (S ⟶ Z)) {T : E'}
    (a : T ⟶ F.obj X) (b : T ⟶ F.obj Y) : T ⟶ F.obj Z :=
  prod.lift a b ≫ inv (prodComparison F X Y) ≫ F.map (op _ prod.fst prod.snd)

variable {F}

omit [HasFiniteLimits E'] in
lemma op₂_map {X Y Z : E} {op : ∀ S : E, (S ⟶ X) → (S ⟶ Y) → (S ⟶ Z)}
    (hop : ∀ {S S' : E} (s : S' ⟶ S) a b, s ≫ op S a b = op S' (s ≫ a) (s ≫ b)) {T : E'} {S : E}
    (t : T ⟶ F.obj S) (a : S ⟶ X) (b : S ⟶ Y) :
    op₂ F op (t ≫ F.map a) (t ≫ F.map b) = t ≫ F.map (op S a b) := by
  have h : prod.lift (t ≫ F.map a) (t ≫ F.map b) =
      (t ≫ F.map (prod.lift a b)) ≫ prodComparison F X Y := by
    ext
    · rw [prod.lift_fst, Category.assoc, prodComparison_fst, Category.assoc, ← F.map_comp,
        prod.lift_fst]
    · rw [prod.lift_snd, Category.assoc, prodComparison_snd, Category.assoc, ← F.map_comp,
        prod.lift_snd]
  rw [op₂, h, Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc, ← F.map_comp, hop,
    prod.lift_fst, prod.lift_snd]

omit [HasFiniteLimits E'] in
lemma comp_op₂ {X Y Z : E} (op : ∀ S : E, (S ⟶ X) → (S ⟶ Y) → (S ⟶ Z)) {T T' : E'} (s : T' ⟶ T)
    (a : T ⟶ F.obj X) (b : T ⟶ F.obj Y) : s ≫ op₂ F op a b = op₂ F op (s ≫ a) (s ≫ b) := by
  rw [op₂, op₂, ← prod.comp_lift, Category.assoc]

omit [HasFiniteLimits E'] in
/-- Finitely many points of images come from points of `E`. -/
lemma exists_generic {ι : Type} [Finite ι] {X : ι → E} {T : E'} (x : ∀ i, T ⟶ F.obj (X i)) :
    ∃ (S : E) (t : T ⟶ F.obj S) (x' : ∀ i, S ⟶ X i), ∀ i, t ≫ F.map (x' i) = x i := by
  have h : IsLimit (Fan.mk (F.obj (∏ᶜ X)) fun i => F.map (Pi.π X i)) :=
    isLimitFanMkObjOfIsLimit F _ _ (productIsProduct X)
  exact ⟨∏ᶜ X, Fan.IsLimit.lift h x, Pi.π X, fun i => Fan.IsLimit.fac h x i⟩

omit [HasFiniteLimits E'] in
lemma exists_generic₂ {X Y : E} {T : E'} (x : T ⟶ F.obj X) (y : T ⟶ F.obj Y) :
    ∃ (S : E) (t : T ⟶ F.obj S) (x' : S ⟶ X) (y' : S ⟶ Y), t ≫ F.map x' = x ∧
      t ≫ F.map y' = y :=
  ⟨X ⨯ Y, prod.lift x y ≫ inv (prodComparison F X Y), prod.fst, prod.snd,
    by rw [Category.assoc, inv_prodComparison_map_fst, prod.lift_fst],
    by rw [Category.assoc, inv_prodComparison_map_snd, prod.lift_snd]⟩

omit [HasFiniteLimits E'] in
lemma exists_generic₃ {X Y Z : E} {T : E'} (x : T ⟶ F.obj X) (y : T ⟶ F.obj Y)
    (z : T ⟶ F.obj Z) : ∃ (S : E) (t : T ⟶ F.obj S) (x' : S ⟶ X) (y' : S ⟶ Y) (z' : S ⟶ Z),
      t ≫ F.map x' = x ∧ t ≫ F.map y' = y ∧ t ≫ F.map z' = z := by
  obtain ⟨S, t, x', y', rfl, rfl⟩ := exists_generic₂ x y
  obtain ⟨S', t', s, z', rfl, rfl⟩ := exists_generic₂ t z
  exact ⟨S', t', s ≫ x', s ≫ y', z', by simp, by simp, rfl⟩

variable (F) in
/-- The constant point defined by a point of `E` on the terminal object. -/
noncomputable def cst {Z : E} (z : ⊤_ E ⟶ Z) (T : E') : T ⟶ F.obj Z :=
  terminal.from T ≫ inv (terminalComparison F) ≫ F.map z

lemma map_cst {Z : E} (z : ⊤_ E ⟶ Z) {T : E'} {S : E} (t : T ⟶ F.obj S) (y : S ⟶ Z)
    (h : y = terminal.from S ≫ z) : t ≫ F.map y = cst F z T := by
  have h1 : t ≫ F.map (terminal.from S) = terminal.from T ≫ inv (terminalComparison F) := by
    rw [IsIso.eq_comp_inv]; exact Subsingleton.elim _ _
  rw [h, F.map_comp, reassoc_of% h1, cst]

lemma comp_cst {Z : E} (z : ⊤_ E ⟶ Z) {T T' : E'} (s : T' ⟶ T) : s ≫ cst F z T = cst F z T' := by
  rw [cst, cst, ← Category.assoc]
  exact congrArg (· ≫ _) (Subsingleton.elim _ _)

attribute [local instance] RingStr.ring AbStr.grp ModStr.mod

section Ring

variable (F) (O : E) [RingStr O]

/-- The image of a ring by a left exact functor. -/
noncomputable instance RingStr.map : RingStr (F.obj O) :=
  let add := fun (S : E) (a b : S ⟶ O) => a + b
  let mul := fun (S : E) (a b : S ⟶ O) => a * b
  have hadd : ∀ {T : E'} {S : E} (t : T ⟶ F.obj S) (a b : S ⟶ O),
      op₂ F add (t ≫ F.map a) (t ≫ F.map b) = t ≫ F.map (a + b) :=
    op₂_map fun s => RingStr.comp_add s
  have hmul : ∀ {T : E'} {S : E} (t : T ⟶ F.obj S) (a b : S ⟶ O),
      op₂ F mul (t ≫ F.map a) (t ≫ F.map b) = t ≫ F.map (a * b) :=
    op₂_map fun s => RingStr.comp_mul s
  have h0 : ∀ {T : E'} {S : E} (t : T ⟶ F.obj S), cst F (0 : ⊤_ E ⟶ O) T = t ≫ F.map 0 :=
    fun t => (map_cst _ t _ (map_zero (RingStr.pre _)).symm).symm
  have h1 : ∀ {T : E'} {S : E} (t : T ⟶ F.obj S), cst F (1 : ⊤_ E ⟶ O) T = t ≫ F.map 1 :=
    fun t => (map_cst _ t _ (map_one (RingStr.pre _)).symm).symm
  { ring := fun T =>
      letI : Add (T ⟶ F.obj O) := ⟨op₂ F add⟩
      letI : Mul (T ⟶ F.obj O) := ⟨op₂ F mul⟩
      letI : Zero (T ⟶ F.obj O) := ⟨cst F 0 T⟩
      letI : One (T ⟶ F.obj O) := ⟨cst F 1 T⟩
      letI : Neg (T ⟶ F.obj O) := ⟨fun a => a ≫ F.map (-𝟙 O)⟩
      CommRing.ofMinimalAxioms
        (fun a b c => by
          obtain ⟨S, t, a, b, c, rfl, rfl, rfl⟩ := exists_generic₃ a b c
          change op₂ F add (op₂ F add _ _) _ = op₂ F add _ (op₂ F add _ _)
          rw [hadd, hadd, hadd, hadd, add_assoc])
        (fun a => by
          change op₂ F add (cst F 0 T) a = a
          have h2 := hadd a 0 (𝟙 O)
          rwa [← h0, zero_add, F.map_id, Category.comp_id] at h2)
        (fun a => by
          change op₂ F add (a ≫ F.map (-𝟙 O)) a = cst F 0 T
          have h2 := hadd a (-𝟙 O) (𝟙 O)
          rwa [neg_add_cancel, ← h0, F.map_id, Category.comp_id] at h2)
        (fun a b c => by
          obtain ⟨S, t, a, b, c, rfl, rfl, rfl⟩ := exists_generic₃ a b c
          change op₂ F mul (op₂ F mul _ _) _ = op₂ F mul _ (op₂ F mul _ _)
          rw [hmul, hmul, hmul, hmul, mul_assoc])
        (fun a b => by
          obtain ⟨S, t, a, b, rfl, rfl⟩ := exists_generic₂ a b
          change op₂ F mul _ _ = op₂ F mul _ _
          rw [hmul, hmul, mul_comm])
        (fun a => by
          change op₂ F mul (cst F 1 T) a = a
          have h2 := hmul a 1 (𝟙 O)
          rwa [← h1, one_mul, F.map_id, Category.comp_id] at h2)
        (fun a b c => by
          obtain ⟨S, t, a, b, c, rfl, rfl, rfl⟩ := exists_generic₃ a b c
          change op₂ F mul _ (op₂ F add _ _) = op₂ F add (op₂ F mul _ _) (op₂ F mul _ _)
          rw [hadd, hmul, hmul, hmul, hadd, mul_add])
    comp_add := fun s a b => comp_op₂ add s a b
    comp_mul := fun s a b => comp_op₂ mul s a b
    comp_one := fun s => comp_cst _ s }

variable {F O}

lemma ring_map_add {T : E'} {S : E} (t : T ⟶ F.obj S) (a b : S ⟶ O) :
    t ≫ F.map (a + b) = t ≫ F.map a + t ≫ F.map b :=
  (op₂_map (fun s => RingStr.comp_add s) t a b).symm

lemma ring_map_mul {T : E'} {S : E} (t : T ⟶ F.obj S) (a b : S ⟶ O) :
    t ≫ F.map (a * b) = t ≫ F.map a * t ≫ F.map b :=
  (op₂_map (fun s => RingStr.comp_mul s) t a b).symm

lemma ring_map_one {T : E'} {S : E} (t : T ⟶ F.obj S) : t ≫ F.map (1 : S ⟶ O) = 1 :=
  map_cst _ t _ (map_one (RingStr.pre _)).symm

/-- The morphism of rings from the points of `O` to those of its image. -/
noncomputable def ringMap {T : E'} {S : E} (t : T ⟶ F.obj S) : (S ⟶ O) →+* (T ⟶ F.obj O) :=
  RingHom.mk' ⟨⟨fun a => t ≫ F.map a, ring_map_one t⟩, ring_map_mul t⟩ (ring_map_add t)

end Ring

section Group

variable (F) (M : E) [AbStr M]

/-- The image of an abelian group by a left exact functor. -/
noncomputable instance AbStr.map : AbStr (F.obj M) :=
  let add := fun (S : E) (a b : S ⟶ M) => a + b
  have hadd : ∀ {T : E'} {S : E} (t : T ⟶ F.obj S) (a b : S ⟶ M),
      op₂ F add (t ≫ F.map a) (t ≫ F.map b) = t ≫ F.map (a + b) :=
    op₂_map fun s => AbStr.comp_add s
  have h0 : ∀ {T : E'} {S : E} (t : T ⟶ F.obj S), cst F (0 : ⊤_ E ⟶ M) T = t ≫ F.map 0 :=
    fun t => (map_cst _ t _ (map_zero (AbStr.pre _)).symm).symm
  { grp := fun T =>
      letI : Add (T ⟶ F.obj M) := ⟨op₂ F add⟩
      letI : Zero (T ⟶ F.obj M) := ⟨cst F 0 T⟩
      letI : Neg (T ⟶ F.obj M) := ⟨fun a => a ≫ F.map (-𝟙 M)⟩
      letI : AddGroup (T ⟶ F.obj M) := AddGroup.ofLeftAxioms
        (fun a b c => by
          obtain ⟨S, t, a, b, c, rfl, rfl, rfl⟩ := exists_generic₃ a b c
          change op₂ F add (op₂ F add _ _) _ = op₂ F add _ (op₂ F add _ _)
          rw [hadd, hadd, hadd, hadd, add_assoc])
        (fun a => by
          change op₂ F add (cst F 0 T) a = a
          have h2 := hadd a 0 (𝟙 M)
          rwa [← h0, zero_add, F.map_id, Category.comp_id] at h2)
        (fun a => by
          change op₂ F add (a ≫ F.map (-𝟙 M)) a = cst F 0 T
          have h2 := hadd a (-𝟙 M) (𝟙 M)
          rwa [neg_add_cancel, ← h0, F.map_id, Category.comp_id] at h2)
      { add_comm := fun a b => by
          obtain ⟨S, t, a, b, rfl, rfl⟩ := exists_generic₂ a b
          change op₂ F add _ _ = op₂ F add _ _
          rw [hadd, hadd, add_comm] }
    comp_add := fun s a b => comp_op₂ add s a b }

variable {F M}

lemma grp_map_add {T : E'} {S : E} (t : T ⟶ F.obj S) (a b : S ⟶ M) :
    t ≫ F.map (a + b) = t ≫ F.map a + t ≫ F.map b :=
  (op₂_map (fun s => AbStr.comp_add s) t a b).symm

/-- The morphism of groups from the points of `M` to those of its image. -/
noncomputable def grpMap {T : E'} {S : E} (t : T ⟶ F.obj S) : (S ⟶ M) →+ (T ⟶ F.obj M) :=
  AddMonoidHom.mk' (fun a => t ≫ F.map a) (grp_map_add t)

end Group

section Module

variable (F) (O M : E) [RingStr O] [AbStr M] [ModStr O M]

/-- The image of a module by a left exact functor. -/
noncomputable instance ModStr.map : ModStr (F.obj O) (F.obj M) :=
  let act := fun (S : E) (a : S ⟶ O) (m : S ⟶ M) => a • m
  have hact : ∀ {T : E'} {S : E} (t : T ⟶ F.obj S) (a : S ⟶ O) (m : S ⟶ M),
      op₂ F act (t ≫ F.map a) (t ≫ F.map m) = t ≫ F.map (a • m) :=
    op₂_map fun s => ModStr.comp_smul s
  { mod := fun T =>
      { smul := op₂ F act
        one_smul := fun m => by
          change op₂ F act 1 m = m
          have h2 := hact m 1 (𝟙 M)
          rwa [ring_map_one, one_smul, F.map_id, Category.comp_id] at h2
        mul_smul := fun a b m => by
          obtain ⟨S, t, a, b, m, rfl, rfl, rfl⟩ := exists_generic₃ a b m
          change op₂ F act _ _ = op₂ F act _ (op₂ F act _ _)
          rw [← ring_map_mul, hact, hact, hact, mul_smul]
        smul_zero := fun a => by
          obtain ⟨S, t, a, -, rfl, -⟩ := exists_generic₂ a a
          change op₂ F act _ _ = _
          rw [← map_zero (grpMap (F := F) (M := M) t)]
          exact (hact t a 0).trans (by rw [smul_zero]; rfl)
        smul_add := fun a m m' => by
          obtain ⟨S, t, a, m, m', rfl, rfl, rfl⟩ := exists_generic₃ a m m'
          change op₂ F act _ _ = op₂ F act _ _ + op₂ F act _ _
          rw [← grp_map_add, hact, hact, hact, ← grp_map_add, smul_add]
        add_smul := fun a b m => by
          obtain ⟨S, t, a, b, m, rfl, rfl, rfl⟩ := exists_generic₃ a b m
          change op₂ F act _ _ = op₂ F act _ _ + op₂ F act _ _
          rw [← ring_map_add, hact, hact, hact, ← grp_map_add, add_smul]
        zero_smul := fun m => by
          change op₂ F act 0 m = 0
          have h2 := hact m 0 (𝟙 M)
          have h3 : m ≫ F.map (0 : M ⟶ O) = 0 := map_zero (ringMap (F := F) (O := O) m)
          have h4 : m ≫ F.map (0 : M ⟶ M) = 0 := map_zero (grpMap (F := F) (M := M) m)
          rwa [h3, zero_smul, h4, F.map_id, Category.comp_id] at h2 }
    comp_smul := fun s a m => comp_op₂ act s a m }

variable {F O M}

lemma mod_map_smul {T : E'} {S : E} (t : T ⟶ F.obj S) (a : S ⟶ O) (m : S ⟶ M) :
    t ≫ F.map (a • m) = (t ≫ F.map a) • (t ≫ F.map m) :=
  (op₂_map (fun s => ModStr.comp_smul s) t a m).symm

lemma map_relation {T : E'} {S : E} (t : T ⟶ F.obj S) {n : ℕ} (a : Fin n → (S ⟶ O))
    (m : Fin n → (S ⟶ M)) :
    t ≫ F.map (∑ i, a i • m i) = ∑ i, (t ≫ F.map (a i)) • (t ≫ F.map (m i)) :=
  (map_sum (grpMap (F := F) (M := M) t) _ _).trans
    (Finset.sum_congr rfl fun _ _ => mod_map_smul t _ _)

lemma trivial_map {T : E'} {S : E} (t : T ⟶ F.obj S) {n : ℕ} {a : Fin n → (S ⟶ O)}
    {m : Fin n → (S ⟶ M)} (h : Module.IsTrivialRelation a m) :
    Module.IsTrivialRelation (fun i => t ≫ F.map (a i)) (fun i => t ≫ F.map (m i)) := by
  obtain ⟨k, b, y, h1, h2⟩ := h
  refine ⟨k, fun i j => t ≫ F.map (b i j), fun j => t ≫ F.map (y j), fun i => ?_, fun j => ?_⟩
  · change t ≫ F.map (m i) = _
    rw [h1 i, map_relation]
  · have h3 := congrArg (ringMap (F := F) t) (h2 j)
    rw [map_sum, map_zero] at h3
    exact (Finset.sum_congr rfl fun _ _ =>
      (ring_map_mul t _ _).symm).trans h3

/-- A relation in the image of a module comes from a relation in the module. -/
lemma exists_relation {T : E'} {n : ℕ} (a : Fin n → (T ⟶ F.obj O)) (m : Fin n → (T ⟶ F.obj M))
    (h : ∑ i, a i • m i = 0) : ∃ (S : E) (t : T ⟶ F.obj S) (a' : Fin n → (S ⟶ O))
      (m' : Fin n → (S ⟶ M)), (∀ i, t ≫ F.map (a' i) = a i) ∧ (∀ i, t ≫ F.map (m' i) = m i) ∧
        ∑ i, a' i • m' i = 0 := by
  obtain ⟨S₁, t₁, a₁, h₁⟩ := exists_generic a
  obtain ⟨S₂, t₂, m₂, h₂⟩ := exists_generic m
  obtain ⟨S, t, s₁, s₂, h₃, h₄⟩ := exists_generic₂ t₁ t₂
  have ha : ∀ i, t ≫ F.map (s₁ ≫ a₁ i) = a i := fun i => by
    rw [F.map_comp, reassoc_of% h₃, h₁]
  have hm : ∀ i, t ≫ F.map (s₂ ≫ m₂ i) = m i := fun i => by
    rw [F.map_comp, reassoc_of% h₄, h₂]
  let σ : S ⟶ M := ∑ i, (s₁ ≫ a₁ i) • (s₂ ≫ m₂ i)
  have hσ : t ≫ F.map σ = t ≫ F.map 0 := by
    rw [map_relation]
    simp only [ha, hm]
    exact h.trans (map_zero (grpMap (F := F) (M := M) t)).symm
  let e := (PreservesEqualizer.iso F σ 0).inv
  have he : e ≫ F.map (equalizer.ι σ 0) = equalizer.ι _ _ := by
    rw [Iso.inv_comp_eq, PreservesEqualizer.iso_hom, equalizerComparison_comp_π]
  refine ⟨equalizer σ 0, equalizer.lift t hσ ≫ e, fun i => equalizer.ι σ 0 ≫ s₁ ≫ a₁ i,
    fun i => equalizer.ι σ 0 ≫ s₂ ≫ m₂ i, fun i => ?_, fun i => ?_, ?_⟩
  · rw [F.map_comp, Category.assoc, reassoc_of% he, equalizer.lift_ι_assoc, ha]
  · rw [F.map_comp, Category.assoc, reassoc_of% he, equalizer.lift_ι_assoc, hm]
  · rw [← comp_relation, equalizer.condition]
    exact map_zero (AbStr.pre _)

/-- ORG14LNb5gE-17241 (4:47:21) [prop] Let `F` be the inverse image functor of a morphism of topoi
and `M` a flat module over a commutative ring `O`; then the module `F M` over `F O` is flat.
Flatness is defined by the equational criterion (`IsFlat`); the target `E'` is a topos, and the
category `E` has finite limits. -/
@[buffalo "ORG14LNb5gE-17241"]
theorem IsFlat.map (hE' : Buffalo.Topos.Part02.IsGiraudTopos E') [F.IsLeftAdjoint]
    (h : IsFlat O M) : IsFlat (F.obj O) (F.obj M) := by
  obtain ⟨hel, -, -⟩ := Elementary.isGiraudTopos_iff_elementary.1 hE'
  obtain ⟨_, ⟨_⟩⟩ := hel.closed
  obtain ⟨⟨𝒞⟩⟩ := hel.classifier
  intro T n a m hr W u w huw
  obtain ⟨S, t, a', m', ha, hm, hr'⟩ := exists_relation a m hr
  let κ := Σ S' : E, {s : S' ⟶ S //
    Module.IsTrivialRelation (fun i => s ≫ a' i) (fun i => s ≫ m' i)}
  have hex : Elementary.Extremal 𝒞 fun k : κ => F.map k.2.val := fun φ hφ => by
    let adj := Adjunction.ofIsLeftAdjoint F
    refine (adj.homEquiv _ _).injective (h S n a' m' hr' _ _ fun {S'} s hs => ?_)
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
    exact congrArg _ ((hφ ⟨S', s, hs⟩).trans (Elementary.comp_tr _).symm)
  obtain ⟨φ, hφ⟩ := Elementary.exists_eq 𝒞 u w
  have h1 : φ = Elementary.tr 𝒞 T := hex.stable t φ fun k Z z y hzy => (hφ z).2 (huw z (by
    have h2 := trivial_map (F := F) y k.2.property
    have e1 : ∀ i, y ≫ F.map (k.2.val ≫ a' i) = z ≫ a i := fun i => by
      rw [F.map_comp, ← reassoc_of% hzy, ha]
    have e2 : ∀ i, y ≫ F.map (k.2.val ≫ m' i) = z ≫ m i := fun i => by
      rw [F.map_comp, ← reassoc_of% hzy, hm]
    simpa only [e1, e2] using h2))
  have h3 := (hφ (𝟙 T)).1 (by rw [h1]; exact Elementary.comp_tr _)
  simpa using h3

end Module

end Image

end Buffalo.Topos.FlatObj
