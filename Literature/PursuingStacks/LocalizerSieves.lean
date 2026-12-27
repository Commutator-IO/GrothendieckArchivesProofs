/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.PursuingStacks.TotallyAspheric
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.Order.Extension.Well

/-!
# Unions of sieves and well-founded attachments, for a basic localizer

Let `W` be a basic localizer in the sense of *Pursuing Stacks*, and consider inclusions of full
subcategories of a small category. Two facts are proved, by the axioms of a basic localizer alone:

* `mem_union`: if `U` is the union of an increasing family of sieves `S k` indexed by a partially
  ordered set with a least element, each object having a least index, and if each `S ⊥ → S k` is
  in `W`, then `S ⊥ → U` is in `W`;
* `PairedCells.mem`: if `Q` is obtained from `P` by adding pairs of objects `(x i, e i)`, `x i`
  being a face of `e i`, in a well-founded order, and if the part of the slice over `e i` which
  is already there when the pair is added is aspheric, then `P → Q` is in `W`.

The second statement plays, for small categories, the part of a relative cell complex whose cells
are attached by horns, or of an acyclic matching. Both statements are ours; they serve in
`CellCategory.lean`.
-/

@[expose] public section

universe u

namespace Literature.PursuingStacks

open CategoryTheory CategoryTheory.Limits LeanPool.HomotopyTheoryOfCategories

variable {W : MorphismProperty Cat.{u, u}}

section Union

variable {B : Type u} [SmallCategory B] {J : Type u} [PartialOrder J] [OrderBot J]
  (S : J → ObjectProperty B) (U : ObjectProperty B) (rk : ∀ b, U b → J)
  (hS : ∀ k b, S k b ↔ ∃ h : U b, rk b h ≤ k)

/-- The pairs `(b, k)` with `b` in the step `S k`. -/
abbrev Tele : Type u := ObjectProperty.FullSubcategory fun p : B × J ↦ S p.2 p.1

/-- The telescope over the poset of indices. -/
abbrev teleSnd : Tele S ⥤ J := ObjectProperty.ι _ ⋙ CategoryTheory.Prod.snd B J

variable {S U rk}

omit [OrderBot J] in
include hS in
/-- The steps increase. -/
theorem steps_mono {j k : J} (h : j ≤ k) : S j ≤ S k := fun b hb ↦
  let ⟨hU, hr⟩ := (hS j b).1 hb
  (hS k b).2 ⟨hU, hr.trans h⟩

/-- The telescope projects onto the union. -/
@[simps]
def teleFst : Tele S ⥤ U.FullSubcategory where
  obj p := ⟨p.obj.1, ((hS _ _).1 p.property).1⟩
  map f := ObjectProperty.homMk f.hom.1

/-- The least pair over `b`. -/
@[simps]
def teleMin (hm : ∀ {a b : B} (ha : U a) (hb : U b), (a ⟶ b) → rk a ha ≤ rk b hb) :
    U.FullSubcategory ⥤ Tele S where
  obj b := ⟨(b.obj, rk b.obj b.property), (hS _ _).2 ⟨b.property, le_rfl⟩⟩
  map {a b} f := ObjectProperty.homMk (Prod.mkHom f.hom (homOfLE (hm a.property b.property f.hom)))
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- `teleMin ⊣ teleFst`. -/
def teleAdj (hm : ∀ {a b : B} (ha : U a) (hb : U b), (a ⟶ b) → rk a ha ≤ rk b hb) :
    teleMin hS hm ⊣ teleFst hS :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun a p ↦
        { toFun := fun f ↦ ObjectProperty.homMk f.hom.1
          invFun := fun g ↦ ObjectProperty.homMk (Prod.mkHom g.hom (homOfLE
            ((hm a.property ((hS _ _).1 p.property).1 g.hom).trans
              ((hS _ _).1 p.property).2)))
          left_inv := fun _ ↦ by ext <;> rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by ext <;> rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- The first step times the indices, in the telescope. -/
@[simps]
def teleBot : (S ⊥).FullSubcategory × J ⥤ Tele S where
  obj p := ⟨(p.1.obj, p.2), steps_mono hS bot_le _ p.1.property⟩
  map f := ObjectProperty.homMk (Prod.mkHom f.1.hom f.2)

/-- `a ↦ (a, ⊥)` is left adjoint to the projection. -/
def botAdj (D : Type u) [SmallCategory D] :
    CategoryTheory.Prod.sectL D (⊥ : J) ⊣ CategoryTheory.Prod.fst D J :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ f.1
          invFun := fun g ↦ Prod.mkHom g (homOfLE bot_le)
          left_inv := fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- The slice of the telescope over `c` projects onto the step `S c`. -/
def sliceStep (c : J) : CostructuredArrow (teleSnd S) c ⥤ (S c).FullSubcategory where
  obj p := ⟨p.left.obj.1, steps_mono hS (leOfHom p.hom) _ p.left.property⟩
  map f := ObjectProperty.homMk f.left.hom.1

/-- Its right adjoint `a ↦ ((a, c), id)`. -/
def stepSlice (c : J) : (S c).FullSubcategory ⥤ CostructuredArrow (teleSnd S) c where
  obj a := CostructuredArrow.mk (Y := (⟨(a.obj, c), a.property⟩ : Tele S)) (𝟙 c)
  map f := CostructuredArrow.homMk (ObjectProperty.homMk (Prod.mkHom f.hom (𝟙 c)))
    (Subsingleton.elim _ _)

/-- The adjunction. -/
def sliceStepAdj (c : J) : sliceStep hS c ⊣ stepSlice (S := S) c :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun p a ↦
        { toFun := fun f ↦ CostructuredArrow.homMk
            (ObjectProperty.homMk (Prod.mkHom f.hom p.hom)) (Subsingleton.elim _ _)
          invFun := fun g ↦ ObjectProperty.homMk g.left.hom.1
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ by
            apply CostructuredArrow.hom_ext
            ext
            · rfl
            · exact Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ by
        apply CostructuredArrow.hom_ext
        ext
        · rfl
        · exact Subsingleton.elim _ _ }

/-- **Union of an increasing family of sieves.** -/
theorem mem_union (hW : IsBasicLocalizer W)
    (hm : ∀ {a b : B} (ha : U a) (hb : U b), (a ⟶ b) → rk a ha ≤ rk b hb)
    (H : ∀ k, W (ObjectProperty.ιOfLE (steps_mono hS (bot_le (a := k)))).toCatHom)
    (hU : S ⊥ ≤ U) : W (ObjectProperty.ιOfLE hU).toCatHom := by
  have h₁ : W (teleBot hS).toCatHom := by
    refine hW.of_slices _ (teleSnd S) fun c ↦ ?_
    have := (sliceStepAdj hS c).isLeftAdjoint
    refine hW.of_postcomp _ (sliceStep hS c).toCatHom (mem_of_isLeftAdjoint hW _) ?_
    have := (sliceAdj (S ⊥).FullSubcategory J c).isLeftAdjoint
    exact hW.comp_mem (sliceFst (S ⊥).FullSubcategory J c).toCatHom _
      (mem_of_isLeftAdjoint hW _) (H c)
  have := (teleAdj hS hm).isRightAdjoint
  have := (botAdj (J := J) (S ⊥).FullSubcategory).isRightAdjoint
  exact hW.of_precomp (CategoryTheory.Prod.fst (S ⊥).FullSubcategory J).toCatHom _
    (mem_of_isRightAdjoint hW _)
    (hW.comp_mem (teleBot hS).toCatHom (teleFst hS).toCatHom h₁ (mem_of_isRightAdjoint hW _))

end Union

section Pair

variable {A : Type u} [SmallCategory A]

/-- A full subcategory inclusion is aspheric at an object it contains. -/
theorem isAspherical_slice_of_mem (hW : IsBasicLocalizer W) {P Q : ObjectProperty A} (h : P ≤ Q)
    (b : Q.FullSubcategory) (hb : P b.obj) :
    IsAspherical W (CostructuredArrow (ObjectProperty.ιOfLE h) b) := by
  let b' : P.FullSubcategory := ⟨b.obj, hb⟩
  have : HasTerminal (CostructuredArrow (ObjectProperty.ιOfLE h) b) :=
    (CostructuredArrow.mkIdTerminal (S := ObjectProperty.ιOfLE h) (Y := b')).hasTerminal
  exact hW.aspherical_of_hasTerminal _

/-- **Adding a cell with the ball that contracts it.** -/
theorem mem_pair (hW : IsBasicLocalizer W) {P Q : ObjectProperty A} (h : P ≤ Q) (x e : A)
    (hQ : ∀ a, Q a → P a ∨ a = x ∨ a = e) (hx : Q x) (he : Q e)
    (hxP : ∀ a, P a → (x ⟶ a) → False) (heP : ∀ a, P a → (e ⟶ a) → False)
    (hex : (e ⟶ x) → False) (hxx : Subsingleton (x ⟶ x)) (hee : Subsingleton (e ⟶ e))
    (φ : x ⟶ e) (hφ : ∀ ψ : x ⟶ e, ψ = φ)
    (hasph : IsAspherical W (CostructuredArrow P.ι e)) : W (ObjectProperty.ιOfLE h).toCatHom := by
  let R : ObjectProperty A := fun a ↦ P a ∨ a = e
  have h₁ : P ≤ R := fun a ha ↦ Or.inl ha
  have h₂ : R ≤ Q := fun a ha ↦ ha.elim (h a) fun e' ↦ e' ▸ he
  have m₁ : W (ObjectProperty.ιOfLE h₁).toCatHom := by
    refine mem_of_isAsphericalFunctor hW _ ?_
    rintro ⟨b, hb⟩
    by_cases hbP : P b
    · exact isAspherical_slice_of_mem hW h₁ ⟨b, hb⟩ hbP
    · obtain rfl : b = e := hb.resolve_left hbP
      exact (isAspherical_iff_of_isEquivalence hW
        (CostructuredArrow.post (ObjectProperty.ιOfLE h₁) R.ι ⟨b, hb⟩)).2 hasph
  have m₂ : (ObjectProperty.ιOfLE h₂).IsRightAdjoint := by
    refine isRightAdjoint_iff_hasInitial_structuredArrow.2 ?_
    rintro ⟨b, hb⟩
    by_cases hbR : R b
    · exact (StructuredArrow.mkIdInitial (T := ObjectProperty.ιOfLE h₂)
        (Y := (⟨b, hbR⟩ : R.FullSubcategory))).hasInitial
    · obtain rfl : b = x := by
        rcases hQ b hb with h' | h' | h'
        · exact (hbR (Or.inl h')).elim
        · exact h'
        · exact (hbR (Or.inr h')).elim
      let s : StructuredArrow (⟨b, hb⟩ : Q.FullSubcategory) (ObjectProperty.ιOfLE h₂) :=
        StructuredArrow.mk (Y := (⟨e, Or.inr rfl⟩ : R.FullSubcategory)) (ObjectProperty.homMk φ)
      have hs : ∀ t : StructuredArrow (⟨b, hb⟩ : Q.FullSubcategory) (ObjectProperty.ιOfLE h₂),
          Nonempty (Unique (s ⟶ t)) := by
        rintro ⟨⟨⟨⟩⟩, ⟨t, ht⟩, k⟩
        obtain rfl : t = e := ht.resolve_left fun h' ↦ hxP t h' k.hom
        refine ⟨⟨⟨StructuredArrow.homMk (𝟙 _) ?_⟩, fun f ↦ ?_⟩⟩
        · ext
          exact (hφ _).trans (hφ _).symm
        · apply StructuredArrow.hom_ext
          ext
          exact hee.elim _ _
      have := fun t ↦ (hs t).some
      exact hasInitial_of_unique s
  exact hW.comp_mem (ObjectProperty.ιOfLE h₁).toCatHom (ObjectProperty.ιOfLE h₂).toCatHom m₁
    (mem_of_isRightAdjoint hW _)

end Pair

section Chain

variable {A : Type u} [SmallCategory A]

/-- The data of a well-founded sequence of added pairs. -/
structure PairedCells (W : MorphismProperty Cat.{u, u}) (P Q : ObjectProperty A) (I : Type u) where
  /-- The cells. -/
  x : I → A
  /-- The balls. -/
  e : I → A
  /-- The order of attachment. -/
  r : I → I → Prop
  wf : WellFounded r
  mem_iff : ∀ a, Q a ↔ P a ∨ ∃ i, a = x i ∨ a = e i
  hxP : ∀ i a, P a → (x i ⟶ a) → False
  heP : ∀ i a, P a → (e i ⟶ a) → False
  hxx : ∀ i j, (x i ⟶ x j) → i = j ∨ r i j
  hxe : ∀ i j, (x i ⟶ e j) → i = j ∨ r i j
  hex : ∀ i j, (e i ⟶ x j) → False
  hee : ∀ i j, (e i ⟶ e j) → i = j ∨ r i j
  subx : ∀ i, Subsingleton (x i ⟶ x i)
  sube : ∀ i, Subsingleton (e i ⟶ e i)
  /-- The face `x i` of `e i`. -/
  φ : ∀ i, x i ⟶ e i
  hφ : ∀ i (ψ : x i ⟶ e i), ψ = φ i
  aspherical : ∀ i (D : ObjectProperty A), D ≤ Q → ¬ D (x i) → ¬ D (e i) →
    (∀ a, Q a → a ≠ x i → a ≠ e i → (a ⟶ e i) → D a) → IsAspherical W (CostructuredArrow D.ι (e i))

/-- A well-founded relation extends to a well-order. -/
theorem exists_linearOrder {I : Type u} {r : I → I → Prop} (hr : WellFounded r) :
    ∃ _ : LinearOrder I, WellFoundedLT I ∧ ∀ i j, r i j → i < j := by
  obtain ⟨s, hs, hw⟩ := WellFounded.exists_well_order_ge (r := r)
  classical
  exact ⟨linearOrderOfSTO s, ⟨hw.wf.apply⟩, fun i j h ↦ hs i j h⟩

/-- Membership in `W` of an inclusion depends only on the two properties. -/
theorem mem_ιOfLE_congr {P P' Q : ObjectProperty A} (e : P = P') (h : P ≤ Q) (h' : P' ≤ Q)
    (hm : W (ObjectProperty.ιOfLE h).toCatHom) : W (ObjectProperty.ιOfLE h').toCatHom := by
  subst e
  exact hm

/-- **Matching lemma.** -/
theorem PairedCells.mem (hW : IsBasicLocalizer W) {P Q : ObjectProperty A} {I : Type u}
    (K : PairedCells W P Q I) (h : P ≤ Q) : W (ObjectProperty.ιOfLE h).toCatHom := by
  classical
  obtain ⟨_, _, hlt⟩ := exists_linearOrder K.wf
  have hle : ∀ {i j}, i = j ∨ K.r i j → i ≤ j := fun {i j} hij ↦
    hij.elim (fun e ↦ e.le) fun h ↦ (hlt _ _ h).le
  have hsel : ∀ a, Q a → ¬ P a → ∃ i, a = K.x i ∨ a = K.e i := fun a ha hP ↦
    ((K.mem_iff a).1 ha).resolve_left hP
  let rk : ∀ a, Q a → WithBot I := fun a ha ↦
    if hP : P a then ⊥ else ((hsel a ha hP).choose : I)
  have rk_bot : ∀ a (ha : Q a), P a → rk a ha = ⊥ := fun a ha hP ↦ dite_eq_left hP
  have rk_coe : ∀ a (ha : Q a), ¬ P a → ∃ i : I, rk a ha = i ∧ (a = K.x i ∨ a = K.e i) :=
    fun a ha hP ↦ ⟨_, dite_eq_right hP, (hsel a ha hP).choose_spec⟩
  have hx : ∀ i, Q (K.x i) := fun i ↦ (K.mem_iff _).2 (Or.inr ⟨i, Or.inl rfl⟩)
  have he : ∀ i, Q (K.e i) := fun i ↦ (K.mem_iff _).2 (Or.inr ⟨i, Or.inr rfl⟩)
  have nx : ∀ i, ¬ P (K.x i) := fun i hP ↦ K.hxP i _ hP (𝟙 _)
  have ne : ∀ i, ¬ P (K.e i) := fun i hP ↦ K.heP i _ hP (𝟙 _)
  have hm : ∀ {a b : A} (ha : Q a) (hb : Q b), (a ⟶ b) → rk a ha ≤ rk b hb := by
    intro a b ha hb f
    by_cases hPa : P a
    · rw [rk_bot a ha hPa]
      exact bot_le
    · obtain ⟨i, hi, hi'⟩ := rk_coe a ha hPa
      by_cases hPb : P b
      · rcases hi' with rfl | rfl
        · exact (K.hxP i b hPb f).elim
        · exact (K.heP i b hPb f).elim
      · obtain ⟨j, hj, hj'⟩ := rk_coe b hb hPb
        rw [hi, hj, WithBot.coe_le_coe]
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
        · exact hle (K.hxx i j f)
        · exact hle (K.hxe i j f)
        · exact (K.hex i j f).elim
        · exact hle (K.hee i j f)
  have rkx : ∀ i, rk _ (hx i) = i := by
    intro i
    obtain ⟨j, hj, hj'⟩ := rk_coe _ (hx i) (nx i)
    rw [hj]
    rcases hj' with h' | h'
    · exact congrArg _ (le_antisymm (hle (K.hxx j i (eqToHom h'.symm)))
        (hle (K.hxx i j (eqToHom h'))))
    · exact (K.hex j i (eqToHom h'.symm)).elim
  have rke : ∀ i, rk _ (he i) = i := by
    intro i
    obtain ⟨j, hj, hj'⟩ := rk_coe _ (he i) (ne i)
    rw [hj]
    rcases hj' with h' | h'
    · exact (K.hex i j (eqToHom h')).elim
    · exact congrArg _ (le_antisymm (hle (K.hee j i (eqToHom h'.symm)))
        (hle (K.hee i j (eqToHom h'))))
  let S : WithBot I → ObjectProperty A := fun k a ↦ ∃ ha : Q a, rk a ha ≤ k
  have hS : ∀ k b, S k b ↔ ∃ h : Q b, rk b h ≤ k := fun _ _ ↦ Iff.rfl
  have H : ∀ k, W (ObjectProperty.ιOfLE (steps_mono hS (bot_le (a := k)))).toCatHom := by
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      induction k with
      | bot => exact hW.id_mem _
      | coe i =>
        let L : ObjectProperty A := fun a ↦ ∃ ha : Q a, rk a ha < i
        let _ : OrderBot (Set.Iio (i : WithBot I)) :=
          { bot := ⟨⊥, WithBot.bot_lt_coe i⟩
            bot_le := fun _ ↦ bot_le (α := WithBot I) }
        have hbL : S ⊥ ≤ L := fun a ⟨ha, h'⟩ ↦ ⟨ha, h'.trans_lt (WithBot.bot_lt_coe i)⟩
        have hLS : L ≤ S i := fun a ⟨ha, h'⟩ ↦ ⟨ha, h'.le⟩
        have m₁ : W (ObjectProperty.ιOfLE hbL).toCatHom :=
          mem_union (S := fun j : Set.Iio (i : WithBot I) ↦ S j.val) (U := L)
            (rk := fun b hb ↦ ⟨rk b hb.1, hb.2⟩)
            (fun j b ↦ ⟨fun ⟨hb, hj⟩ ↦ ⟨⟨hb, hj.trans_lt j.prop⟩, hj⟩, fun ⟨hb, hj⟩ ↦ ⟨hb.1, hj⟩⟩)
            hW (fun ha hb f ↦ hm ha.1 hb.1 f) (fun j ↦ ih j.val j.prop) hbL
        have m₂ : W (ObjectProperty.ιOfLE hLS).toCatHom := by
          refine mem_pair hW hLS (K.x i) (K.e i) ?_ ⟨hx i, (rkx i).le⟩ ⟨he i, (rke i).le⟩
            ?_ ?_ (K.hex i i) (K.subx i) (K.sube i) (K.φ i) (K.hφ i) ?_
          · rintro a ⟨ha, hr⟩
            rcases hr.lt_or_eq with hr | hr
            · exact Or.inl ⟨ha, hr⟩
            · right
              by_cases hP : P a
              · rw [rk_bot a ha hP] at hr
                exact absurd hr WithBot.bot_ne_coe
              · obtain ⟨j, hj, hj'⟩ := rk_coe a ha hP
                rw [hj, WithBot.coe_inj] at hr
                exact hr ▸ hj'
          · rintro a ⟨ha, hr⟩ f
            exact absurd ((rkx i).symm.le.trans (hm (hx i) ha f)) hr.not_ge
          · rintro a ⟨ha, hr⟩ f
            exact absurd ((rke i).symm.le.trans (hm (he i) ha f)) hr.not_ge
          · refine K.aspherical i L (fun a ha ↦ ha.1) (fun ha ↦ ha.2.ne (rkx i))
              (fun ha ↦ ha.2.ne (rke i)) fun a ha h₁ h₂ f ↦ ⟨ha, ?_⟩
            refine lt_of_le_of_ne ((hm ha (he i) f).trans (rke i).le) fun hr ↦ ?_
            by_cases hP : P a
            · rw [rk_bot a ha hP] at hr
              exact absurd hr WithBot.bot_ne_coe
            · obtain ⟨j, hj, hj'⟩ := rk_coe a ha hP
              rw [hj, WithBot.coe_inj] at hr
              subst hr
              exact hj'.elim h₁ h₂
        exact hW.comp_mem (ObjectProperty.ιOfLE hbL).toCatHom (ObjectProperty.ιOfLE hLS).toCatHom
          m₁ m₂
  have e : S ⊥ = P := by
    funext a
    refine propext ⟨fun ⟨ha, h'⟩ ↦ ?_, fun hP ↦ ⟨h a hP, (rk_bot a (h a hP) hP).le⟩⟩
    by_contra hP
    obtain ⟨i, hi, -⟩ := rk_coe a ha hP
    rw [hi] at h'
    exact absurd h' (WithBot.bot_lt_coe i).not_ge
  exact mem_ιOfLE_congr e (fun a ha ↦ ha.1) h (mem_union hS hW hm H _)

end Chain

end Literature.PursuingStacks
