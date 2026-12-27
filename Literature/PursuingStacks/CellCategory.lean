/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.PursuingStacks.FreeOperations
public import Literature.PursuingStacks.LocalizerSieves

/-!
# The category of cells of a model of a cellularly presented theory

For a model `X` of a globular theory `C` with a cellular presentation `P`:

* `El P X`: the category whose objects are the cells of `X`, and the pairs of a generator and a
  diagram of `X` of shape its arity; into a generator of rank `r` one allows the generator itself
  and the operations of rank `< r`.
* `Reach P ρ B`: the cells obtained from a family `B` by the generators of rank `< ρ`.
* `good_eval`: a property of cells which is stable under the generators of rank `< ρ` is stable
  under all operations of rank `< ρ`.
* `IsFreeOver P B`: unique decomposition relative to `B`; the free cells are then well-founded
  (`FreeCell.wellFounded_before`).
* `good_reach_iff`: in the free model on a shape `T`, the diagrams reached from the maps of
  globular sums in rank `< ρ` are the operations of rank `< ρ`.

All of this is ours.
-/

@[expose] public section

namespace Literature.PursuingStacks.Coherators

open CategoryTheory CategoryTheory.Limits Opposite OAI.Grothendieck
open LeanPool.HomotopyTheoryOfCategories

/-! ## Faces of globes -/

section Faces

/-- Every map between globes comes from a face map. -/
theorem exists_face {m n : ℕ} (φ : Shape.globe m ⟶ Shape.globe n) :
    ∃ f : Globe.Face m n, φ = GlobularTheory.shapeGlobes.map
      (show Globe.mk m ⟶ Globe.mk n from f) :=
  ⟨ULift.down (α := Globe.mk m ⟶ Globe.mk n) ((topCell m).map φ).2, arrow_injective rfl⟩

/-- A map from a globe to a globe of positive dimension is the identity or factors through the
source or the target. -/
theorem base_cases {m n : ℕ} (φ : Shape.globe m ⟶ Shape.globe (n + 1)) :
    (⟨m, φ⟩ : Σ m, (Shape.globe m ⟶ Shape.globe (n + 1))) = ⟨n + 1, 𝟙 _⟩ ∨
      ∃ ψ : Shape.globe m ⟶ Shape.globe n, φ = ψ ≫ Shape.source n ∨ φ = ψ ≫ Shape.target n := by
  obtain ⟨f, rfl⟩ := exists_face φ
  cases f with
  | id => exact Or.inl (congrArg (Sigma.mk (n + 1))
      (GlobularTheory.shapeGlobes.map_id (Globe.mk (n + 1))))
  | face lt side =>
    right
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with h | rfl
    · refine ⟨GlobularTheory.shapeGlobes.map (Globe.face h side), Or.inl ?_⟩
      exact GlobularTheory.shapeGlobes.map_comp (Globe.face h side) (Globe.source n)
    · refine ⟨𝟙 _, ?_⟩
      cases side
      · exact Or.inl (Category.id_comp _).symm
      · exact Or.inr (Category.id_comp _).symm

theorem globe_endo {n : ℕ} (φ : Shape.globe n ⟶ Shape.globe n) : φ = 𝟙 _ := by
  obtain ⟨f, rfl⟩ := exists_face φ
  cases f with
  | id => exact GlobularTheory.shapeGlobes.map_id (Globe.mk n)
  | face lt _ => exact (lt_irrefl _ lt).elim

end Faces

variable {C : GlobularTheory.{0}} (P : C.CellularPresentation)

/-! ## The category of globes and generators -/

section CellObj

/-- The generators, with their ranks. -/
abbrev GenIdx : Type := Σ r, P.generators r

/-- The globes and the generators. -/
inductive CellObj : Type
  /-- A globe. -/
  | globe (n : ℕ) : CellObj
  /-- A generator. -/
  | gen (g : GenIdx P) : CellObj

variable {P}

/-- The shape of a globe, or the arity of a generator. -/
def CellObj.shape : CellObj P → Shape
  | globe n => Shape.globe n
  | gen g => gar P g.2

/-- The operations allowed between globes and generators: the maps of globes; into a generator of
rank `r`, the operations of rank `< r` and the generator itself, or the identity. -/
def Ok : ∀ a b : CellObj P, C.Hom a.shape b.shape → Prop
  | .globe _, .globe _, f => ∃ φ, f = C.base φ
  | .globe m, .gen g, f => Gen P g.1 f ∨
      (⟨m, f⟩ : Σ m, C.Hom (Shape.globe m) (gar P g.2)) = ⟨gdim P g.2 + 1, gop P g.2⟩
  | .gen _, .globe _, _ => False
  | .gen g', .gen g, f => (g'.1 < g.1 ∧ Gen P g.1 f) ∨
      (⟨g', f⟩ : Σ g' : GenIdx P, C.Hom (gar P g'.2) (gar P g.2)) = ⟨g, C.id _⟩

theorem gen_gsrc {r : ℕ} (g : P.generators r) : Gen P r (gsrc P g) := gen_inclusion P r _

theorem gen_gtgt {r : ℕ} (g : P.generators r) : Gen P r (gtgt P g) := gen_inclusion P r _

/-- A face of a generating operation is the operation or has smaller rank. -/
theorem base_gop {m r : ℕ} (g : P.generators r) (φ : Shape.globe m ⟶ Shape.globe (gdim P g + 1)) :
    Gen P r (C.comp (C.base φ) (gop P g)) ∨
      (⟨m, C.comp (C.base φ) (gop P g)⟩ : Σ m, C.Hom (Shape.globe m) (gar P g)) =
        ⟨gdim P g + 1, gop P g⟩ := by
  rcases base_cases φ with h | ⟨ψ, rfl | rfl⟩
  · right
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    rw [C.base_id, C.id_comp]
  · left
    rw [C.base_comp, C.assoc, source_gop]
    exact Gen.comp (Gen.base _) (gen_gsrc g)
  · left
    rw [C.base_comp, C.assoc, target_gop]
    exact Gen.comp (Gen.base _) (gen_gtgt g)

theorem Ok.id : ∀ a : CellObj P, Ok a a (C.id a.shape)
  | .globe _ => ⟨𝟙 _, (C.base_id _).symm⟩
  | .gen _ => Or.inr rfl

theorem gen_gop_lt {r s : ℕ} (g : P.generators r) (h : r < s) : Gen P s (gop P g) :=
  Gen.gop g (by exact_mod_cast h)

theorem Ok.comp : ∀ {a b c : CellObj P} {f : C.Hom a.shape b.shape} {g : C.Hom b.shape c.shape},
    Ok a b f → Ok b c g → Ok a c (C.comp f g)
  | .globe _, .globe _, .globe _, _, _, ⟨φ, hφ⟩, ⟨ψ, hψ⟩ => by
    subst hφ hψ
    exact ⟨φ ≫ ψ, (C.base_comp φ ψ).symm⟩
  | .globe _, .globe _, .gen g, _, f, ⟨φ, hφ⟩, h => by
    subst hφ
    rcases h with h | h
    · exact Or.inl (Gen.comp (Gen.base _) h)
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl := eq_of_heq h
      exact base_gop g.2 φ
  | .globe _, .gen g', .gen g, _, _, h₁, h₂ => by
    rcases h₂ with ⟨hr, h₂⟩ | h₂
    · left
      rcases h₁ with h₁ | h₁
      · exact Gen.comp (h₁.mono (by exact_mod_cast hr.le)) h₂
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h₁
        obtain rfl := eq_of_heq h
        exact Gen.comp (gen_gop_lt _ hr) h₂
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h₂
      obtain rfl := eq_of_heq h
      exact Eq.mpr (congrArg (Ok (.globe _) (.gen g')) (C.comp_id _)) h₁
  | .gen g'', .gen g', .gen g, _, _, h₁, h₂ => by
    rcases h₂ with ⟨hr, h₂⟩ | h₂
    · left
      rcases h₁ with ⟨hr', h₁⟩ | h₁
      · exact ⟨hr'.trans hr, Gen.comp (h₁.mono (by exact_mod_cast hr.le)) h₂⟩
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h₁
        obtain rfl := eq_of_heq h
        exact ⟨hr, Eq.mpr (congrArg (Gen P _) (C.id_comp _)) h₂⟩
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h₂
      obtain rfl := eq_of_heq h
      exact Eq.mpr (congrArg (Ok (.gen g'') (.gen g')) (C.comp_id _)) h₁

end CellObj

/-! ## The cells and the generating operations of a model -/

section El

/-- The objects of the category of cells of a model: its cells, and the diagrams of shape the arity
of a generator, for each generator. -/
structure El (X : C.Model) : Type where
  /-- A globe or a generator. -/
  obj : CellObj P
  /-- A cell or a diagram. -/
  val : Diag X obj.shape

variable {P} {X : C.Model}

instance : Category.{0} (El P X) where
  Hom a b := { f : C.Hom a.obj.shape b.obj.shape // Ok a.obj b.obj f ∧ X.eval f b.val = a.val }
  id _ := ⟨C.id _, Ok.id _, eval_id X _⟩
  comp f g := ⟨C.comp f.val g.val, f.property.1.comp g.property.1,
    (eval_comp X _ _ _).trans ((congrArg _ g.property.2).trans f.property.2)⟩
  id_comp f := Subtype.ext (C.id_comp f.val)
  comp_id f := Subtype.ext (C.comp_id f.val)
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)

/-- The object of a cell. -/
abbrev El.cell {n : ℕ} (x : Diag X (Shape.globe n)) : El P X := ⟨.globe n, x⟩

/-- The object of a generator and a diagram. -/
abbrev El.op (g : GenIdx P) (y : Diag X (gar P g.2)) : El P X := ⟨.gen g, y⟩

/-- All the cells of a diagram have a property. -/
def Good (Q : ∀ n, Diag X (Shape.globe n) → Prop) {S : Shape} (y : Diag X S) : Prop :=
  ∀ c, Q c.1 (cellOf y c)

theorem good_base {Q : ∀ n, Diag X (Shape.globe n) → Prop} {S T : Shape} (φ : S ⟶ T)
    {y : Diag X T} (hy : Good Q y) : Good Q (X.eval (C.base φ) y) := fun c ↦
  (cellOf_base φ y c).symm ▸ hy (c.map φ)

theorem Good.top {Q : ∀ n, Diag X (Shape.globe n) → Prop} {n : ℕ} {y : Diag X (Shape.globe n)}
    (hy : Good Q y) : Q n y := cellOf_topCell y ▸ hy (topCell n)

/-- **Closure under operations**, by induction on the rank and on the operation. -/
theorem good_eval (Q : ∀ n, Diag X (Shape.globe n) → Prop) (ρ : ℕ∞)
    (H : ∀ (r : ℕ) (g : P.generators r) (y : Diag X (gar P g)), (r : ℕ∞) < ρ → Good Q y →
      (∀ (S : Shape) (f : C.Hom S (gar P g)), Gen P r f → Good Q (X.eval f y)) →
        Q _ (X.eval (gop P g) y)) (σ : ℕ∞) (hσ : σ ≤ ρ) {S T : Shape} {f : C.Hom S T}
    (hf : Gen P σ f) {y : Diag X T} (hy : Good Q y) : Good Q (X.eval f y) := by
  induction σ using WellFoundedLT.induction generalizing S T with
  | ind σ ih =>
    induction hf with
    | base φ => exact good_base φ hy
    | comp _ _ h₁ h₂ => exact (eval_comp X _ _ y).symm ▸ h₁ (h₂ hy)
    | @sum S b h hl hr T f _ _ h₁ h₂ =>
      intro c
      rcases attach_cases c with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · have := h₁ hy d
        rw [eval_comp, cellOf_base] at this
        exact this
      · have := h₂ hy d
        rw [eval_comp, cellOf_base] at this
        exact this
    | @gop r g hr =>
      have low : ∀ (S : Shape) (f : C.Hom S (gar P g)), Gen P r f → Good Q (X.eval f y) :=
        fun S f hf ↦ ih r hr (hr.le.trans hσ) hf hy
      have key : ∀ (m : ℕ) (φ : Shape.globe m ⟶ Shape.globe (gdim P g + 1)),
          Q m (X.eval (C.comp (C.base φ) (gop P g)) y) := by
        intro m φ
        rcases base_gop g φ with h | h
        · exact (low _ _ h).top
        · have h' : ∀ (p q : Σ m, C.Hom (Shape.globe m) (gar P g)), p = q →
              Q q.1 (X.eval q.2 y) → Q p.1 (X.eval p.2 y) := by
            rintro p q rfl h
            exact h
          exact h' _ _ h (H r g y (hr.trans_le hσ) hy low)
      intro c
      exact Eq.mp (congrArg (Q c.1) (eval_comp X (C.base c.arrow) (gop P g) y)) (key c.1 c.arrow)

variable (P) in
/-- The cells obtained from a family `B` by the generating operations of rank `< ρ`. -/
inductive Reach (ρ : ℕ∞) (B : ∀ n, Diag X (Shape.globe n) → Prop) :
    ∀ n, Diag X (Shape.globe n) → Prop
  | base {n : ℕ} {x : Diag X (Shape.globe n)} : B n x → Reach ρ B n x
  | op {r : ℕ} (g : P.generators r) (y : Diag X (gar P g)) : (r : ℕ∞) < ρ →
      (∀ c : ShapeCell (gar P g), Reach ρ B c.1 (cellOf y c)) →
        Reach ρ B (gdim P g + 1) (X.eval (gop P g) y)

theorem good_reach {ρ : ℕ∞} {B : ∀ n, Diag X (Shape.globe n) → Prop} {σ : ℕ∞} (hσ : σ ≤ ρ)
    {S T : Shape} {f : C.Hom S T} (hf : Gen P σ f) {y : Diag X T} (hy : Good (Reach P ρ B) y) :
    Good (Reach P ρ B) (X.eval f y) :=
  good_eval _ ρ (fun _ g y hr hy _ ↦ Reach.op g y hr hy) σ hσ hf hy

variable (P) in
/-- The cells reached from `B` in rank `< ρ`, and the generators of rank `< ρ` applied to them. -/
def reachProp (ρ : ℕ∞) (B : ∀ n, Diag X (Shape.globe n) → Prop) : ObjectProperty (El P X)
  | ⟨.globe n, x⟩ => Reach P ρ B n x
  | ⟨.gen g, y⟩ => (g.1 : ℕ∞) < ρ ∧ Good (Reach P ρ B) y

variable (P) in
/-- The cells of `B`, and the generators of rank `< ρ` whose value is in `B`. -/
def baseProp (ρ : ℕ∞) (B : ∀ n, Diag X (Shape.globe n) → Prop) : ObjectProperty (El P X)
  | ⟨.globe n, x⟩ => B n x
  | ⟨.gen g, y⟩ => ((g.1 : ℕ∞) < ρ ∧ Good (Reach P ρ B) y) ∧ B _ (X.eval (gop P g.2) y)

theorem baseProp_le (ρ : ℕ∞) (B : ∀ n, Diag X (Shape.globe n) → Prop) :
    baseProp P ρ B ≤ reachProp P ρ B
  | ⟨.globe _, _⟩, h => Reach.base h
  | ⟨.gen _, _⟩, h => h.1

variable (P) in
/-- **Unique decomposition** relative to a family of cells: `B` is closed under faces, a cell
outside `B` is the value of at most one generator on one diagram, and if a generator has a value
in `B`, the operations of smaller rank also have values in `B` on the same diagram. -/
structure IsFreeOver (B : ∀ n, Diag X (Shape.globe n) → Prop) : Prop where
  face {m n : ℕ} (φ : Shape.globe m ⟶ Shape.globe n) {x : Diag X (Shape.globe n)} : B n x →
    B m (X.eval (C.base φ) x)
  inj (g g' : GenIdx P) (y : Diag X (gar P g.2)) (y' : Diag X (gar P g'.2)) :
    ¬ B _ (X.eval (gop P g.2) y) →
    (⟨_, X.eval (gop P g.2) y⟩ : Σ n, Diag X (Shape.globe n)) = ⟨_, X.eval (gop P g'.2) y'⟩ →
      (⟨g, y⟩ : Σ g : GenIdx P, Diag X (gar P g.2)) = ⟨g', y'⟩
  low {m : ℕ} (g : GenIdx P) (y : Diag X (gar P g.2)) : B _ (X.eval (gop P g.2) y) →
    ∀ f : C.Hom (Shape.globe m) (gar P g.2), Gen P g.1 f → B m (X.eval f y)

/-- The free cells over `B`: a generator applied to a diagram, with value outside `B`. -/
def FreeCell (ρ : ℕ∞) (B : ∀ n, Diag X (Shape.globe n) → Prop) : Type :=
  { p : Σ g : GenIdx P, Diag X (gar P g.2) // ((p.1.1 : ℕ∞) < ρ ∧ Good (Reach P ρ B) p.2) ∧
    ¬ B _ (X.eval (gop P p.1.2) p.2) }

variable {ρ : ℕ∞} {B : ∀ n, Diag X (Shape.globe n) → Prop}

/-- The value of a free cell. -/
abbrev FreeCell.out (i : FreeCell (P := P) ρ B) : Σ n, Diag X (Shape.globe n) :=
  ⟨_, X.eval (gop P i.val.1.2) i.val.2⟩

/-- `i` precedes `j` when its value is obtained from the diagram of `j` by an operation of rank
less than that of `j`. -/
def FreeCell.Before (i j : FreeCell (P := P) ρ B) : Prop :=
  ∃ (m : ℕ) (f : C.Hom (Shape.globe m) (gar P j.val.1.2)), Gen P j.val.1.1 f ∧
    i.out = ⟨m, X.eval f j.val.2⟩

theorem IsFreeOver.out_injective (hB : IsFreeOver P B) :
    Function.Injective (FreeCell.out (P := P) (ρ := ρ) (B := B)) := fun i _ h ↦
  Subtype.ext (hB.inj _ _ _ _ i.property.2 h)

theorem FreeCell.wellFounded_before (hB : IsFreeOver P B) :
    WellFounded (FreeCell.Before (P := P) (ρ := ρ) (B := B)) := by
  let Q : ∀ n, Diag X (Shape.globe n) → Prop := fun n x ↦
    ∀ i : FreeCell (P := P) ρ B, i.out = ⟨n, x⟩ → Acc FreeCell.Before i
  have H : ∀ (r : ℕ) (g : P.generators r) (y : Diag X (gar P g)), (r : ℕ∞) < ρ → Good Q y →
      (∀ (S : Shape) (f : C.Hom S (gar P g)), Gen P r f → Good Q (X.eval f y)) →
        Q _ (X.eval (gop P g) y) := by
    intro r g y hr hy h i hi
    have hi' : i.val = ⟨⟨r, g⟩, y⟩ := hB.inj _ ⟨r, g⟩ _ y i.property.2 hi
    obtain ⟨i, hi₂⟩ := i
    dsimp only at hi'
    subst hi'
    refine Acc.intro _ ?_
    rintro j ⟨m, f, hf, hj⟩
    exact (h _ f hf).top j hj
  have all : ∀ n x, Reach P ρ B n x → Q n x := by
    intro n x hx
    induction hx with
    | base hx =>
      intro i hi
      have : ∀ p q : (Σ n, Diag X (Shape.globe n)), p = q → B q.1 q.2 → B p.1 p.2 := by
        rintro p q rfl h
        exact h
      exact (i.property.2 (this _ _ hi hx)).elim
    | op g y hr _ ih =>
      exact H _ g y hr ih fun S f hf ↦ good_eval Q ρ H _ hr.le hf ih
  exact ⟨fun i ↦ all _ _ (Reach.op i.val.1.2 i.val.2 i.property.1.1 i.property.1.2) i rfl⟩

theorem FreeCell.not_before (hB : IsFreeOver P B) (i : FreeCell (P := P) ρ B) : ¬ i.Before i :=
  fun h ↦ (FreeCell.wellFounded_before hB).irrefl.irrefl i h

end El

/-! ## The operations into a shape -/

section Free

/-- The maps of globular sums, among the operations into `S`. -/
def baseFam (S : Shape) (n : ℕ)
    (x : Diag (GlobularTheory.Model.freeShape C S) (Shape.globe n)) : Prop :=
  ∃ φ : Shape.globe n ⟶ S, x = C.base φ

variable {P}

theorem gen_of_cells {ρ : ℕ∞} {T : Shape} : ∀ {S : Shape} {f : C.Hom S T},
    (∀ c : ShapeCell S, Gen P ρ (C.comp (C.base c.arrow) f)) → Gen P ρ f := by
  rintro ⟨n, S⟩
  induction S with
  | globe n =>
    intro f h
    have h' := h (topCell n)
    have e : C.comp (C.base (topCell n).arrow) f = f := by
      refine (congrArg (fun φ ↦ C.comp (C.base φ) f) (arrow_topCell n)).trans ?_
      exact (congrArg (fun a ↦ C.comp a f) (C.base_id _)).trans (C.id_comp f)
    exact Eq.mp (congrArg (Gen P ρ) e) h'
  | @attach l S b h hl hr ih =>
    intro f hf
    have side : ∀ {R : Shape} (φ : R ⟶ Shape.attach ⟨l, S⟩ b h hl hr) (c : ShapeCell R),
        Gen P ρ (C.comp (C.base c.arrow) (C.comp (C.base φ) f)) := by
      intro R φ c
      have := hf (c.map φ)
      have e : C.comp (C.base (c.map φ).arrow) f =
          C.comp (C.base c.arrow) (C.comp (C.base φ) f) := by
        refine (congrArg (fun φ ↦ C.comp (C.base φ) f) (ShapeCell.arrow_map φ c)).trans ?_
        exact (congrArg (fun a ↦ C.comp a f) (C.base_comp _ _)).trans (C.assoc _ _ _)
      exact Eq.mp (congrArg (Gen P ρ) e) this
    refine Gen.sum (S := ⟨l, S⟩) (hl := hl) (hr := hr) (ih (side _)) ?_
    have h' := side (Shape.inr ⟨l, S⟩ b h hl hr) (topCell h)
    have e : ∀ f' : C.Hom (Shape.globe h) T, C.comp (C.base (topCell h).arrow) f' = f' := by
      intro f'
      refine (congrArg (fun φ ↦ C.comp (C.base φ) f') (arrow_topCell h)).trans ?_
      exact (congrArg (fun a ↦ C.comp a f') (C.base_id _)).trans (C.id_comp f')
    exact Eq.mp (congrArg (Gen P ρ) (e _)) h'

theorem gen_of_reach {ρ : ℕ∞} {S : Shape} {n : ℕ}
    {x : Diag (GlobularTheory.Model.freeShape C S) (Shape.globe n)}
    (h : Reach P ρ (baseFam S) n x) : Gen P ρ (show C.Hom (Shape.globe n) S from x) := by
  induction h with
  | base h =>
    obtain ⟨φ, rfl⟩ := h
    exact Gen.base φ
  | op g y hr _ ih => exact Gen.comp (Gen.gop g hr) (gen_of_cells ih)

/-- The diagrams of cells reached from the maps of globular sums in rank `< ρ` are the operations
of rank `< ρ`. -/
theorem good_reach_iff {ρ : ℕ∞} {S T : Shape} (f : C.Hom S T) :
    Good (X := GlobularTheory.Model.freeShape C T) (Reach P ρ (baseFam T)) (S := S) f ↔
      Gen P ρ f := by
  refine ⟨fun h ↦ gen_of_cells fun c ↦ gen_of_reach (h c), fun h ↦ ?_⟩
  have e : GlobularTheory.Model.eval (GlobularTheory.Model.freeShape C T) f (C.id T) = f :=
    C.comp_id f
  have g : Good (Reach P ρ (baseFam T))
      (GlobularTheory.Model.eval (GlobularTheory.Model.freeShape C T) f (C.id T)) :=
    good_reach (X := GlobularTheory.Model.freeShape C T) (B := baseFam T) (y := C.id T)
      le_rfl h
      fun c ↦ Reach.base ⟨c.arrow, C.comp_id _⟩
  exact Eq.mp (congrArg _ e) g

theorem reach_iff {ρ : ℕ∞} {T : Shape} {n : ℕ} (f : C.Hom (Shape.globe n) T) :
    Reach (X := GlobularTheory.Model.freeShape C T) P ρ (baseFam T) n f ↔ Gen P ρ f :=
  ⟨gen_of_reach, fun h ↦ ((good_reach_iff f).2 h).top⟩

end Free

end Literature.PursuingStacks.Coherators
