/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder142Eliminations
import Grothendieck.Attr

/-!
# Folder 142, pages 105, 119 and 120: the groupoid of a map is free

Page 119 notes that a presentation with no relation but the redundancies `Λ_r Λ_{t r} = 1` is
directly that of a free groupoid: it is enough to keep one arrow in each pair. This file proves it
for the two groupoids of pages 119 and 120, in the sense of `IsFreeGroupoid`, which asks for the
universal property with respect to functors to a group. When the map is connected, the group of
loops at any vertex, in any of the four presentations, is therefore free. It is a statement on the
groupoids given by generators and relations.

Page 105 draws the smallest case, the sphere with three points, which has two flags exchanged by
each of the three involutions. The legends of its figures count the vertices, the arrows and the
relations. The counts of the first figure and of the last one are proved here, and the group of
loops is the free group on two generators.

## Main results

* `Flags.Two.isFree`, `Flags.One.isFree`: the two free groupoids;
* `Flags.isFreeGroup_end`: the groups of loops of a connected map are free;
* `Flags.sphere`, `Flags.card_vertex_sphere`, `Flags.card_arc_sphere`: the first figure of page 105;
* `Flags.sphereEquiv`: the last figure of page 105, one vertex and two free generators.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace Grothendieck.Folder142.Flags

open PresentedGroupoid

/-! ### One arrow in each pair -/

section Chosen

variable {R : Type u} {t : R → R}

theorem rep_ne (ht : Function.Involutive t) (hf : ∀ r, t r ≠ r) {r s : R} (h : s = t r) :
    s = rep (side t s) ↔ r ≠ rep (side t r) := by
  rw [side_eq h]
  rcases rep_or ht r with e | e
  · rw [e]
    simp [h, hf r]
  · rw [e]
    simp [h, (hf r).symm]

open scoped Classical in
/-- A family of elements of a group for the flags chosen gives a family with the relations of
redundancy for all the flags. -/
noncomputable def ofChosen (ht : Function.Involutive t) (hf : ∀ r, t r ≠ r) {X : Type v} [Group X]
    (f : ∀ r s, s = t r → r = rep (side t r) → X) :
    PairArrows t (fun _ => SingleObj.star X) where
  arr r s h := if e : r = rep (side t r) then f r s h e else
    (f s r (by rw [h, ht]) ((rep_ne ht hf h).2 e))⁻¹
  comp r s h h' := by
    by_cases e : r = rep (side t r)
    · have e' : ¬ s = rep (side t s) := fun e' => (rep_ne ht hf h).1 e' e
      rw [dite_eq_left e, dite_eq_right e']
      exact inv_mul_cancel _
    · have e' : s = rep (side t s) := (rep_ne ht hf h).2 e
      rw [dite_eq_right e, dite_eq_left e']
      exact mul_inv_cancel _

theorem ofChosen_arr (ht : Function.Involutive t) (hf : ∀ r, t r ≠ r) {X : Type v} [Group X]
    (f : ∀ r s, s = t r → r = rep (side t r) → X) (r s : R) (h : s = t r)
    (e : r = rep (side t r)) : (ofChosen ht hf f).arr r s h = f r s h e :=
  dite_eq_left e

/-- Two functors that agree on the arrow of a flag agree on the arrow of the other flag. -/
theorem map_arr_eq {C : Type w} [Groupoid.{v} C] {X : Type v} [Group X] {b : R → C}
    (L : PairArrows t b) (F G : C ⥤ SingleObj X) (r s : R) (h : s = t r) (h' : r = t s)
    (e : F.map (L.arr s r h') = G.map (L.arr s r h')) :
    F.map (L.arr r s h) = G.map (L.arr r s h) := by
  have : L.arr r s h = inv (L.arr s r h') := (IsIso.inv_eq_of_hom_inv_id (L.comp s r h' h)).symm
  rw [this]
  exact (functor_map_inv_of_eq F _ e).trans (functor_map_inv_of_eq G _ rfl).symm

end Chosen

variable {R : Type u} {M : Flags R}

namespace Two

/-- The generators (18) that are kept: `a^∞_r`, and one arrow in each pair of (19). -/
def Chosen : ∀ {a b : M.Vertex₁}, M.Arc₁ a b → Prop
  | _, _, .ai _ => True
  | _, _, .L0 r _ _ => r = rep (side M.t1 r)
  | _, _, .L1 r _ _ => r = rep (side M.t0 r)

/-- **142, page 119.** The groupoid of page 119 is free, on the arrows `a^∞_r` and on one arrow
`Λ⁰_r`, `Λ'¹_r` in each pair. That `τ₀` and `τ₁` have no fixed flag is supposed here. -/
@[montpellier "142, 119", instance_reducible]
noncomputable def isFree (h0 : ∀ r, M.t0 r ≠ r) (h1 : ∀ r, M.t1 r ≠ r) :
    IsFreeGroupoid M.Two where
  quiverGenerators := ⟨fun a b => { e : M.Arc₁ a.as.as b.as.as // Chosen e }⟩
  of e := gen M.Rel₁ e.val
  unique_lift := by
    intro X _ f
    let f0 : ∀ r s, s = M.t1 r → r = rep (side M.t1 r) → X := fun r s h e =>
      @f (ob M.Rel₁ (.r01 (side _ r))) (ob M.Rel₁ (.r01 (side _ s))) ⟨.L0 r s h, e⟩
    let f1 : ∀ r s, s = M.t0 r → r = rep (side M.t0 r) → X := fun r s h e =>
      @f (ob M.Rel₁ (.r10 (side _ r))) (ob M.Rel₁ (.r10 (side _ s))) ⟨.L1 r s h, e⟩
    let φ : M.Two ⥤ SingleObj X := desc (fun _ => SingleObj.star X) (fun _ => SingleObj.star X)
      (fun q => @f (ob M.Rel₁ (.r01 q)) (ob M.Rel₁ (.r10 q)) ⟨.ai q, trivial⟩)
      (ofChosen M.t1_inv h1 f0) (ofChosen M.t0_inv h0 f1)
    have hφ : ∀ (a b : IsFreeGroupoid.Generators M.Two)
        (g : { e : M.Arc₁ a.as.as b.as.as // Chosen e }), φ.map (gen M.Rel₁ g.val) = @f a b g := by
      rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨g, hg⟩
      refine (desc_gen _ _ _ _ _ _).trans ?_
      cases g with
      | ai q => rfl
      | L0 r s h => exact ofChosen_arr M.t1_inv h1 f0 r s h hg
      | L1 r s h => exact ofChosen_arr M.t0_inv h0 f1 r s h hg
    refine ⟨φ, hφ, fun F hF => functor_ext ?_⟩
    intro a b (g : M.Arc₁ a b)
    have key : ∀ {a b : M.Vertex₁} (g : M.Arc₁ a b), Chosen g →
        F.map (gen M.Rel₁ g) = φ.map (gen M.Rel₁ g) := fun {a b} g hg =>
      (hF (ob M.Rel₁ a) (ob M.Rel₁ b) ⟨g, hg⟩).trans
        (hφ (ob M.Rel₁ a) (ob M.Rel₁ b) ⟨g, hg⟩).symm
    cases g with
    | ai q => exact key _ trivial
    | L0 r s h =>
      by_cases e : r = rep (side M.t1 r)
      · exact key _ e
      · have h' : r = M.t1 s := by rw [h, M.t1_inv]
        have e' : Chosen (.L0 s r h' : M.Arc₁ _ _) := (rep_ne M.t1_inv h1 h).2 e
        exact map_arr_eq (L0 M) F φ r s h h' (key _ e')
    | L1 r s h =>
      by_cases e : r = rep (side M.t0 r)
      · exact key _ e
      · have h' : r = M.t0 s := by rw [h, M.t0_inv]
        have e' : Chosen (.L1 s r h' : M.Arc₁ _ _) := (rep_ne M.t0_inv h0 h).2 e
        exact map_arr_eq (L1 M) F φ r s h h' (key _ e')

end Two

namespace One

/-- The generators (21) that are kept: one arrow in each pair of (22). -/
def Chosen : ∀ {a b : M.Vertex₂}, M.Arc₂ a b → Prop
  | _, _, .A r _ _ => r = rep (side M.t0 r)
  | _, _, .L0 r _ _ => r = rep (side M.t1 r)

/-- **142, page 120.** The groupoid of page 120 is free, on one arrow `A^{01}_r` or `Λ⁰_r` in each
pair. That `τ₀` and `τ₁` have no fixed flag is supposed here. -/
@[montpellier "142, 120", instance_reducible]
noncomputable def isFree (h0 : ∀ r, M.t0 r ≠ r) (h1 : ∀ r, M.t1 r ≠ r) :
    IsFreeGroupoid M.One where
  quiverGenerators := ⟨fun a b => { e : M.Arc₂ a.as.as b.as.as // Chosen e }⟩
  of e := gen M.Rel₂ e.val
  unique_lift := by
    intro X _ f
    let fA : ∀ r s, s = M.t0 r → r = rep (side M.t0 r) → X := fun r s h e =>
      @f (ob M.Rel₂ (.r01 (side _ r))) (ob M.Rel₂ (.r01 (side _ s))) ⟨.A r s h, e⟩
    let f0 : ∀ r s, s = M.t1 r → r = rep (side M.t1 r) → X := fun r s h e =>
      @f (ob M.Rel₂ (.r01 (side _ r))) (ob M.Rel₂ (.r01 (side _ s))) ⟨.L0 r s h, e⟩
    let φ : M.One ⥤ SingleObj X := desc (fun _ => SingleObj.star X)
      (ofChosen M.t0_inv h0 fA) (ofChosen M.t1_inv h1 f0)
    have hφ : ∀ (a b : IsFreeGroupoid.Generators M.One)
        (g : { e : M.Arc₂ a.as.as b.as.as // Chosen e }), φ.map (gen M.Rel₂ g.val) = @f a b g := by
      rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨g, hg⟩
      refine (desc_gen _ _ _ _).trans ?_
      cases g with
      | A r s h => exact ofChosen_arr M.t0_inv h0 fA r s h hg
      | L0 r s h => exact ofChosen_arr M.t1_inv h1 f0 r s h hg
    refine ⟨φ, hφ, fun F hF => functor_ext ?_⟩
    intro a b (g : M.Arc₂ a b)
    have key : ∀ {a b : M.Vertex₂} (g : M.Arc₂ a b), Chosen g →
        F.map (gen M.Rel₂ g) = φ.map (gen M.Rel₂ g) := fun {a b} g hg =>
      (hF (ob M.Rel₂ a) (ob M.Rel₂ b) ⟨g, hg⟩).trans
        (hφ (ob M.Rel₂ a) (ob M.Rel₂ b) ⟨g, hg⟩).symm
    cases g with
    | A r s h =>
      by_cases e : r = rep (side M.t0 r)
      · exact key _ e
      · have h' : r = M.t0 s := by rw [h, M.t0_inv]
        have e' : Chosen (.A s r h' : M.Arc₂ _ _) := (rep_ne M.t0_inv h0 h).2 e
        exact map_arr_eq (A M) F φ r s h h' (key _ e')
    | L0 r s h =>
      by_cases e : r = rep (side M.t1 r)
      · exact key _ e
      · have h' : r = M.t1 s := by rw [h, M.t1_inv]
        have e' : Chosen (.L0 s r h' : M.Arc₂ _ _) := (rep_ne M.t1_inv h1 h).2 e
        exact map_arr_eq (L0 M) F φ r s h h' (key _ e')

end One

/-! ### The groups of loops -/

variable (M) in
/-- The map is connected: there is a flag, and a set of flags stable by the three involutions is
empty or contains all the flags. -/
structure IsConnected : Prop where
  nonempty : Nonempty R
  eq_univ : ∀ A : Set R, A.Nonempty → (∀ r ∈ A, M.t0 r ∈ A ∧ M.t1 r ∈ A ∧ M.ti r ∈ A) →
    A = Set.univ

theorem isConnected_one (hM : M.IsConnected) : CategoryTheory.IsConnected M.One := by
  obtain ⟨r₀⟩ := hM.nonempty
  let x (r : R) : M.One := ob M.Rel₂ (.r01 (side _ r))
  have key : {r | Nonempty (x r₀ ⟶ x r)} = Set.univ := by
    refine hM.eq_univ _ ⟨r₀, ⟨𝟙 _⟩⟩ ?_
    rintro r ⟨f⟩
    refine ⟨⟨f ≫ (One.A M).arr r _ rfl⟩, ⟨f ≫ (One.L0 M).arr r _ rfl⟩, ?_⟩
    have : x (M.ti r) = x r := by
      simp only [x]
      rw [side_eq (t := M.ti) (rfl : M.ti r = M.ti r)]
    exact ⟨f ≫ eqToHom this.symm⟩
  have h : ∀ j : M.One, Nonempty (x r₀ ⟶ j) := by
    rintro ⟨⟨⟨q⟩⟩⟩
    induction q using Quot.ind with
    | mk r => exact (Set.ext_iff.1 key r).2 trivial
  have : Nonempty M.One := ⟨x r₀⟩
  refine zigzag_isConnected fun j₁ j₂ => ?_
  have e₁ : Zigzag j₁ (x r₀) := Relation.ReflTransGen.single (Or.inr (h j₁))
  have e₂ : Zigzag (x r₀) j₂ := Relation.ReflTransGen.single (Or.inl (h j₂))
  exact e₁.trans e₂

/-- A groupoid equivalent to a connected free groupoid has free groups of loops. -/
theorem isFreeGroup_end_of_equivalence {C D : Type u} [Groupoid.{u} C] [Groupoid.{u} D]
    [CategoryTheory.IsConnected C] [IsFreeGroupoid C] (F : C ⥤ D) [F.IsEquivalence] (x : D) :
    IsFreeGroup (End x) :=
  IsFreeGroup.ofMulEquiv
    ((Functor.FullyFaithful.ofFullyFaithful F.inv).mulEquivEnd x).symm

/-- **142, page 119.** For a connected map, the group of loops at a vertex of the first groupoid is
free. That `τ₀` and `τ₁` have no fixed flag is supposed here. -/
@[montpellier "142, 119"]
theorem isFreeGroup_end (hM : M.IsConnected) (h0 : ∀ r, M.t0 r ≠ r) (h1 : ∀ r, M.t1 r ≠ r)
    (x : M.Full) : IsFreeGroup (End x) := by
  have := isConnected_one hM
  let := One.isFree h0 h1
  have := One.isEquivalence_toTwo (M := M)
  have := Two.isEquivalence_toFull h0 h1
  exact isFreeGroup_end_of_equivalence (One.toTwo ⋙ Two.toFull) x

/-! ### The sphere with three points -/

/-- The map drawn on page 105: the sphere is cut into two triangles by the circle through
`0`, `1`, `∞`, and the three involutions exchange these two flags. -/
@[montpellier "142, 105"]
def sphere : Flags Bool where
  t0 := not
  t1 := not
  ti := not
  t0_inv := Bool.not_not
  t1_inv := Bool.not_not
  ti_inv := Bool.not_not

/-- The two flags are on the same side. -/
instance : Unique (Side Bool.not) where
  default := side _ false
  uniq q := by
    induction q using Quot.ind with
    | mk r =>
      cases r
      · rfl
      · exact side_eq (t := Bool.not) (r := false) rfl

/-- **142, page 105, first figure.** There are 6 vertices. -/
@[montpellier "142, 105"]
theorem card_vertex_sphere : Nat.card sphere.Vertex = 6 := by
  let e : sphere.Vertex ≃ Fin 6 :=
    { toFun := fun
        | .r01 _ => 0 | .r10 _ => 1 | .r1i _ => 2 | .ri1 _ => 3 | .ri0 _ => 4 | .r0i _ => 5
      invFun := ![.r01 (side _ false), .r10 (side _ false), .r1i (side _ false),
        .ri1 (side _ false), .ri0 (side _ false), .r0i (side _ false)]
      left_inv := by
        rintro (q | q | q | q | q | q) <;>
          exact congrArg _ (Subsingleton.elim (α := Side Bool.not) _ _)
      right_inv := by intro i; fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-- **142, page 105, first figure.** There are 9 arrows. The relations (12) are 2 in number, one for
each flag. -/
@[montpellier "142, 105"]
theorem card_arc_sphere : Nat.card (Σ a b, sphere.Arc a b) = 9 := by
  let e : (Σ a b, sphere.Arc a b) ≃ (Fin 3 × Bool) ⊕ Fin 3 :=
    { toFun := fun
        | ⟨_, _, .l0 r⟩ => .inl (0, r)
        | ⟨_, _, .l1 r⟩ => .inl (1, r)
        | ⟨_, _, .li r⟩ => .inl (2, r)
        | ⟨_, _, .a0 _⟩ => .inr 0
        | ⟨_, _, .a1 _⟩ => .inr 1
        | ⟨_, _, .ai _⟩ => .inr 2
      invFun := Sum.elim
        (fun p => ![⟨_, _, .l0 p.2⟩, ⟨_, _, .l1 p.2⟩, ⟨_, _, .li p.2⟩] p.1)
        ![⟨_, _, .a0 (side _ false)⟩, ⟨_, _, .a1 (side _ false)⟩, ⟨_, _, .ai (side _ false)⟩]
      left_inv := by
        rintro ⟨_, _, (r | r | r | q | q | q)⟩
        · rfl
        · rfl
        · rfl
        all_goals
          obtain rfl : q = side Bool.not false := Subsingleton.elim (α := Side Bool.not) _ _
          rfl
      right_inv := by
        rintro (⟨i, r⟩ | i) <;> fin_cases i <;> rfl }
  rw [Nat.card_congr e]
  simp

/-- The pair of arrows `x`, `x⁻¹` of a group, for the two flags of the sphere. -/
def spherePair {X : Type v} [Group X] (x : X) :
    PairArrows Bool.not (fun _ => SingleObj.star X) where
  arr r _ _ := match r with
    | false => x
    | true => x⁻¹
  comp r s h h' := by
    subst h
    cases r
    · exact inv_mul_cancel x
    · exact mul_inv_cancel x

/-- The functor that sends `A^{01}_r` and `Λ⁰_r`, for the first flag, to the two generators. -/
def sphereFunctor : sphere.One ⥤ SingleObj (FreeGroup (Fin 2)) :=
  One.desc (fun _ => SingleObj.star _) (spherePair (.of 0)) (spherePair (.of 1))

/-- The vertex of the last figure of page 105. -/
abbrev spherePt : sphere.One := ob sphere.Rel₂ (.r01 (side _ false))

theorem sphere_ob (q : Side sphere.ti) : spherePt = ob sphere.Rel₂ (.r01 q) := by
  rw [Subsingleton.elim (α := Side Bool.not) q (side _ false)]
  rfl

/-- The loop given by `A^{01}_r` for the first flag. -/
noncomputable def loopA : End spherePt :=
  .of ((One.A sphere).arr false true rfl ≫ eqToHom (sphere_ob _).symm)

/-- The loop given by `Λ⁰_r` for the first flag. -/
noncomputable def loopL : End spherePt :=
  .of ((One.L0 sphere).arr false true rfl ≫ eqToHom (sphere_ob _).symm)

/-- The functor in the other direction. -/
noncomputable def sphereBack : SingleObj (FreeGroup (Fin 2)) ⥤ sphere.One :=
  SingleObj.functor (FreeGroup.lift ![loopA, loopL])

theorem sphereFunctor_A :
    sphereFunctor.map ((One.A sphere).arr false true rfl) = FreeGroup.of 0 :=
  One.desc_gen _ _ _ (Arc₂.A (M := sphere) false true rfl : Vertex₂.r01 _ ⟶ Vertex₂.r01 _)

theorem sphereFunctor_L0 :
    sphereFunctor.map ((One.L0 sphere).arr false true rfl) = FreeGroup.of 1 :=
  One.desc_gen _ _ _ (Arc₂.L0 (M := sphere) false true rfl : Vertex₂.r01 _ ⟶ Vertex₂.r01 _)

theorem sphereFunctor_loopA : sphereFunctor.map loopA.asHom = FreeGroup.of 0 := by
  refine (sphereFunctor.map_comp _ _).trans ?_
  rw [eqToHom_map]
  exact (Category.comp_id _).trans sphereFunctor_A

theorem sphereFunctor_loopL : sphereFunctor.map loopL.asHom = FreeGroup.of 1 := by
  refine (sphereFunctor.map_comp _ _).trans ?_
  rw [eqToHom_map]
  exact (Category.comp_id _).trans sphereFunctor_L0

theorem sphereFunctor_back (g : FreeGroup (Fin 2)) :
    sphereFunctor.map (sphereBack.map (X := SingleObj.star _) (Y := SingleObj.star _) g) = g := by
  let φ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    (SingleObj.toEnd _).symm.toMonoidHom.comp
      ((sphereFunctor.mapEnd spherePt).comp (FreeGroup.lift ![loopA, loopL]))
  have : φ = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    fin_cases i
    · refine Eq.trans ?_ sphereFunctor_loopA
      exact congrArg (fun e : End spherePt => sphereFunctor.map e.asHom)
        (FreeGroup.lift_apply_of ..)
    · refine Eq.trans ?_ sphereFunctor_loopL
      exact congrArg (fun e : End spherePt => sphereFunctor.map e.asHom)
        (FreeGroup.lift_apply_of ..)
  exact DFunLike.congr_fun this g

/-- A commutative square whose horizontal arrows are inverted. -/
theorem square_inv {C : Type w} [Groupoid.{v} C] {a b c d : C} {f f' : a ⟶ b} {e : a ⟶ c}
    {e' : b ⟶ d} {g : c ⟶ d} (hf : f = f') (h : f' ≫ e' = e ≫ g) :
    inv f ≫ e = e' ≫ inv g := by
  subst hf
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, h]

theorem sphere_square (L : PairArrows Bool.not fun r => ob sphere.Rel₂ (.r01 (side _ r)))
    (i : Fin 2) (hL : sphereFunctor.map (L.arr false true rfl) = FreeGroup.of i)
    (hi : ![loopA, loopL] i = .of (L.arr false true rfl ≫ eqToHom (sphere_ob _).symm))
    (r s : Bool) (h : s = !r) :
    (sphereFunctor ⋙ sphereBack).map (L.arr r s h) ≫ eqToHom (sphere_ob (side _ s)) =
      eqToHom (sphere_ob (side _ r)) ≫ L.arr r s h := by
  have sq : (sphereFunctor ⋙ sphereBack).map (L.arr false true rfl) ≫
      eqToHom (sphere_ob (side _ true)) =
        eqToHom (sphere_ob (side _ false)) ≫ L.arr false true rfl := by
    refine (eq_whisker ((congrArg sphereBack.map hL).trans
      (congrArg End.asHom ((FreeGroup.lift_apply_of ..).trans hi))) _).trans ?_
    exact (by simp : (L.arr false true rfl ≫ eqToHom (sphere_ob _).symm) ≫
      eqToHom (sphere_ob (side _ true)) = 𝟙 _ ≫ L.arr false true rfl)
  subst h
  cases r
  · exact sq
  · have e : L.arr true false rfl = inv (L.arr false true rfl) :=
      (IsIso.inv_eq_of_hom_inv_id (L.comp false true rfl rfl)).symm
    refine (eq_whisker ((congrArg _ e).trans (Functor.map_inv _ _)) _).trans ?_
    exact (square_inv rfl sq).trans (congrArg (_ ≫ ·) e.symm)

/-- The two categories are equivalent. -/
theorem isEquivalence_sphereFunctor : sphereFunctor.IsEquivalence := by
  let c : sphereFunctor ⋙ sphereBack ≅ 𝟭 sphere.One :=
    natIso (V := sphere.Vertex₂) (fun | .r01 q => eqToIso (sphere_ob q)) (by
      rintro _ _ (⟨r, s, h⟩ | ⟨r, s, h⟩)
      · exact sphere_square (One.A sphere) 0 sphereFunctor_A rfl r s h
      · exact sphere_square (One.L0 sphere) 1 sphereFunctor_L0 rfl r s h)
  let d : sphereBack ⋙ sphereFunctor ≅ 𝟭 _ := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y g
    exact (Category.comp_id _).trans ((sphereFunctor_back g).trans (Category.id_comp _).symm))
  exact (CategoryTheory.Equivalence.mk sphereFunctor sphereBack c.symm d).isEquivalence_functor

/-- **142, page 105, last figure.** With one vertex, two arrows and no relation, the group of loops
is the free group on the two arrows. -/
@[montpellier "142, 105"]
noncomputable def sphereEquiv : End spherePt ≃* FreeGroup (Fin 2) :=
  have := isEquivalence_sphereFunctor
  ((Functor.FullyFaithful.ofFullyFaithful sphereFunctor).mulEquivEnd spherePt).trans
    (SingleObj.toEnd _).symm

theorem sphereEquiv_loopA : sphereEquiv loopA = FreeGroup.of 0 := sphereFunctor_loopA

theorem sphereEquiv_loopL : sphereEquiv loopL = FreeGroup.of 1 := sphereFunctor_loopL

end Grothendieck.Folder142.Flags
