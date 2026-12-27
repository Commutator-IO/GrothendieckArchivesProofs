/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.PursuingStacks.CanonicalCoherator

/-!
# The operations of a cellularly presented theory, by rank

Let `C` be a globular theory with a cellular presentation: `C` is the union of theories
`stage r`, each obtained from the preceding one by freely adding fillers of a set of admissible
pairs. A generator added to `stage r` is said to be of rank `r`.

* `Gen P ρ f`: the operation `f` of `C` is obtained from maps of globular sums and generators of
  rank `< ρ` by composition and globular sum.
* `gen_top`: every operation is obtained from generators.
* `gen_inclusion`: the operations of `stage r` are obtained from the generators of rank `< r`.
* `exists_lift`: a theory over `C` in which the generators have suitable lifts receives a morphism
  from `C` over `C`, with prescribed properties on the generators.
* `cellOf_ext`: a diagram in a model is determined by its cells.

Everything here is ours, and elementary; it prepares `CellCategory.lean`.
-/

@[expose] public section

namespace Literature.PursuingStacks.Coherators

open CategoryTheory CategoryTheory.Limits Opposite OAI.Grothendieck

/-! ## Cells of a shape, cells of a diagram -/

section Cells

/-- The cells of a shape, with their dimensions. -/
abbrev ShapeCell (S : Shape) : Type := Σ n : ℕ, S.realize.obj (op (Globe.mk n))

/-- The action of a map of shapes on cells. -/
def ShapeCell.map {S T : Shape} (φ : S ⟶ T) (c : ShapeCell S) : ShapeCell T :=
  ⟨c.1, NatTrans.app (show S.realize ⟶ T.realize from φ) (op (Globe.mk c.1)) c.2⟩

theorem ShapeCell.map_id {S : Shape} (c : ShapeCell S) : c.map (𝟙 S) = c := rfl

theorem ShapeCell.map_comp {R S T : Shape} (φ : R ⟶ S) (ψ : S ⟶ T) (c : ShapeCell R) :
    c.map (φ ≫ ψ) = (c.map φ).map ψ := rfl

/-- The cell of the `n`-globe given by a face map. -/
def faceCell {m n : ℕ} (f : Globe.Face m n) : ShapeCell (Shape.globe n) :=
  ⟨m, (⟨f⟩ : ULift (Globe.mk m ⟶ Globe.mk n))⟩

/-- The top cell of the `n`-globe. -/
abbrev topCell (n : ℕ) : ShapeCell (Shape.globe n) := faceCell (Globe.Face.id n)

theorem exists_faceCell {n : ℕ} (c : ShapeCell (Shape.globe n)) :
    ∃ f : Globe.Face c.1 n, c = faceCell f :=
  ⟨ULift.down (α := Globe.mk c.1 ⟶ Globe.mk n) c.2, rfl⟩

/-- The map of shapes that picks a cell. -/
noncomputable def ShapeCell.arrow {S : Shape} (c : ShapeCell S) : Shape.globe c.1 ⟶ S :=
  S.cellArrow (op (Globe.mk c.1)) c.2

theorem ShapeCell.arrow_map {S T : Shape} (φ : S ⟶ T) (c : ShapeCell S) :
    (c.map φ).arrow = c.arrow ≫ φ :=
  Shape.cellArrow_naturality φ _ _

theorem arrow_topCell (n : ℕ) : (topCell n).arrow = 𝟙 (Shape.globe n) :=
  Shape.cellArrow_identity n

theorem map_topCell {n : ℕ} {S : Shape} (φ : Shape.globe n ⟶ S) :
    ((topCell n).map φ).arrow = φ :=
  (ShapeCell.arrow_map φ (topCell n)).trans
    ((congrArg (· ≫ φ) (arrow_topCell n)).trans (Category.id_comp φ))

theorem arrow_top {S : Shape} (c : ShapeCell S) : (topCell c.1).map c.arrow = c :=
  congrArg (Sigma.mk c.1) (uliftYonedaEquiv.apply_symm_apply c.2)

theorem arrow_injective {S : Shape} {n : ℕ} {φ ψ : Shape.globe n ⟶ S}
    (h : (topCell n).map φ = (topCell n).map ψ) : φ = ψ := by
  have : ∀ (c d : ShapeCell S) (hn : c = d) (hc : c.1 = n) (hd : d.1 = n),
      eqToHom (congrArg Shape.globe hc.symm) ≫ c.arrow =
        eqToHom (congrArg Shape.globe hd.symm) ≫ d.arrow := by
    rintro c d rfl hc hd
    rfl
  have h' := (Category.id_comp _).symm.trans ((this _ _ h rfl rfl).trans (Category.id_comp _))
  exact (map_topCell φ).symm.trans (h'.trans (map_topCell ψ))

theorem isPushout_attach (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) (n : ℕ) :
    IsPushout (NatTrans.app (show (Shape.globe b).realize ⟶ S.realize from S.seam hl)
        (op (Globe.mk n)))
      (NatTrans.app (show (Shape.globe b).realize ⟶ (Shape.globe h).realize from
        Shape.face hr false) (op (Globe.mk n)))
      (NatTrans.app (show S.realize ⟶ (S.attach b h hl hr).realize from S.inl b h hl hr)
        (op (Globe.mk n)))
      (NatTrans.app (show (Shape.globe h).realize ⟶ (S.attach b h hl hr).realize from
        S.inr b h hl hr) (op (Globe.mk n))) :=
  (IsPushout.of_hasPushout (GlobularPresheaf.face hl true ≫ S.2.lastInclusion)
    (GlobularPresheaf.face hr false)).map ((evaluation _ _).obj (op (Globe.mk n)))

/-- Every cell of a glued shape comes from one of the two sides. -/
theorem attach_cases {S : Shape} {b h : ℕ} {hl : b < S.1} {hr : b < h}
    (c : ShapeCell (S.attach b h hl hr)) :
    (∃ d : ShapeCell S, d.map (S.inl b h hl hr) = c) ∨
      ∃ d : ShapeCell (Shape.globe h), d.map (S.inr b h hl hr) = c := by
  obtain ⟨n, c⟩ := c
  let u : (S.attach b h hl hr).realize.obj (op (Globe.mk n)) ⟶ (Prop : Type) := ↾fun _ ↦ True
  let v : (S.attach b h hl hr).realize.obj (op (Globe.mk n)) ⟶ (Prop : Type) := ↾fun c ↦
    (∃ d : ShapeCell S, d.map (S.inl b h hl hr) = ⟨n, c⟩) ∨
      ∃ d : ShapeCell (Shape.globe h), d.map (S.inr b h hl hr) = ⟨n, c⟩
  have huv : u = v := by
    refine (isPushout_attach S b h hl hr n).hom_ext ?_ ?_
    · ext d
      exact iff_of_true trivial (Or.inl ⟨⟨n, d⟩, rfl⟩)
    · ext d
      exact iff_of_true trivial (Or.inr ⟨⟨n, d⟩, rfl⟩)
  exact cast (ConcreteCategory.congr_hom huv c) trivial

/-- Functions on the cells of a glued shape. -/
theorem exists_glue {K : Type} {S : Shape} {b h : ℕ} {hl : b < S.1} {hr : b < h}
    (k₁ : ShapeCell S → K) (k₂ : ShapeCell (Shape.globe h) → K)
    (e : ∀ c, k₁ (ShapeCell.map (S.seam hl) c) = k₂ (ShapeCell.map (Shape.face hr false) c)) :
    ∃ k : ShapeCell (S.attach b h hl hr) → K,
      (∀ c, k (c.map (S.inl b h hl hr)) = k₁ c) ∧ ∀ c, k (c.map (S.inr b h hl hr)) = k₂ c := by
  let d : ∀ n, (S.attach b h hl hr).realize.obj (op (Globe.mk n)) ⟶ K := fun n ↦
    (isPushout_attach S b h hl hr n).desc (↾fun c ↦ k₁ ⟨n, c⟩) (↾fun c ↦ k₂ ⟨n, c⟩)
      (by ext c; exact e ⟨n, c⟩)
  refine ⟨fun c ↦ d c.1 c.2, fun c ↦ ?_, fun c ↦ ?_⟩
  · exact ConcreteCategory.congr_hom ((isPushout_attach S b h hl hr c.1).inl_desc _ _ _) c.2
  · exact ConcreteCategory.congr_hom ((isPushout_attach S b h hl hr c.1).inr_desc _ _ _) c.2

variable {C : GlobularTheory.{0}}

/-- The diagrams of shape `S` in a model. -/
abbrev Diag (X : C.Model) (S : Shape) : Type := X.presheaf.obj (op (⟨S⟩ : C.Obj))

theorem eval_comp (X : C.Model) {R S T : Shape} (f : C.Hom R S) (g : C.Hom S T) (y : Diag X T) :
    X.eval (C.comp f g) y = X.eval f (X.eval g y) :=
  ConcreteCategory.congr_hom (X.presheaf.map_comp
    (show (⟨S⟩ : C.Obj) ⟶ ⟨T⟩ from g).op (show (⟨R⟩ : C.Obj) ⟶ ⟨S⟩ from f).op) y

theorem eval_id (X : C.Model) {S : Shape} (y : Diag X S) : X.eval (C.id S) y = y :=
  ConcreteCategory.congr_hom (X.presheaf.map_id (op (⟨S⟩ : C.Obj))) y

theorem eval_base_id (X : C.Model) {S : Shape} (y : Diag X S) :
    X.eval (C.base (𝟙 S)) y = y := by
  rw [C.base_id, eval_id]

theorem app_eval {X Y : C.Model} (f : X ⟶ Y) {S T : Shape} (a : C.Hom S T) (y : Diag X T) :
    f.app (op (⟨S⟩ : C.Obj)) (X.eval a y) = Y.eval a (f.app (op (⟨T⟩ : C.Obj)) y) :=
  GlobularTheory.Model.map_eval f a y

/-- The cells of a diagram. -/
noncomputable def cellOf {X : C.Model} {S : Shape} (y : Diag X S) (c : ShapeCell S) :
    Diag X (Shape.globe c.1) :=
  X.eval (C.base c.arrow) y

theorem cellOf_base {X : C.Model} {S T : Shape} (φ : S ⟶ T) (y : Diag X T) (c : ShapeCell S) :
    cellOf (X.eval (C.base φ) y) c = cellOf y (c.map φ) :=
  (eval_comp X (C.base c.arrow) (C.base φ) y).symm.trans
    (congrArg (fun f ↦ X.eval f y) ((C.base_comp c.arrow φ).symm.trans
      (congrArg C.base (ShapeCell.arrow_map φ c).symm)))

theorem cellOf_topCell {X : C.Model} {n : ℕ} (y : Diag X (Shape.globe n)) :
    cellOf y (topCell n) = y :=
  (congrArg (fun φ ↦ X.eval (C.base φ) y) (arrow_topCell n)).trans (eval_base_id X y)

/-- A diagram is determined by its cells. -/
theorem cellOf_ext {X : C.Model} : ∀ {S : Shape} {y z : Diag X S},
    (∀ c, cellOf y c = cellOf z c) → y = z := by
  rintro ⟨n, T⟩
  induction T with
  | globe n =>
    intro y z h
    exact (cellOf_topCell y).symm.trans ((h (topCell n)).trans (cellOf_topCell z))
  | @attach l T b h hl hr ih =>
    intro y z hyz
    have hp := ((Types.isPullback_iff _ _ _ _).1 (X.sums ⟨l, T⟩ b h hl hr)).2.1
    refine hp y z ⟨?_, ?_⟩
    · refine @ih (X.eval (C.base (Shape.inl ⟨l, T⟩ b h hl hr)) y)
        (X.eval (C.base (Shape.inl ⟨l, T⟩ b h hl hr)) z) fun c ↦ ?_
      exact (cellOf_base (Shape.inl ⟨l, T⟩ b h hl hr) y c).trans
        ((hyz _).trans (cellOf_base (Shape.inl ⟨l, T⟩ b h hl hr) z c).symm)
    · refine (cellOf_topCell (X := X) (n := h) (X.eval (C.base (Shape.inr ⟨l, T⟩ b h hl hr)) y)
        ).symm.trans (Eq.trans ?_ (cellOf_topCell
          (X.eval (C.base (Shape.inr ⟨l, T⟩ b h hl hr)) z)))
      exact (cellOf_base (Shape.inr ⟨l, T⟩ b h hl hr) y (topCell h)).trans
        ((hyz _).trans (cellOf_base (Shape.inr ⟨l, T⟩ b h hl hr) z (topCell h)).symm)

theorem app_cellOf {X Y : C.Model} (f : X ⟶ Y) {S : Shape} (y : Diag X S) (c : ShapeCell S) :
    f.app (op (⟨Shape.globe c.1⟩ : C.Obj)) (cellOf y c) =
      cellOf (f.app (op (⟨S⟩ : C.Obj)) y) c :=
  app_eval f _ y

end Cells

/-! ## The operations of rank less than `ρ` -/

section Generation

variable {C : GlobularTheory.{0}} (P : C.CellularPresentation)

/-- The dimension of a generator minus one. -/
abbrev gdim {r : ℕ} (g : P.generators r) : ℕ := (P.pair r g).n

/-- The arity of a generator. -/
abbrev gar {r : ℕ} (g : P.generators r) : Shape := (P.pair r g).arity

/-- The source of a generator, in the theory. -/
def gsrc {r : ℕ} (g : P.generators r) : C.Hom (Shape.globe (gdim P g)) (gar P g) :=
  (P.inclusion r).map (P.pair r g).source

/-- The target of a generator, in the theory. -/
def gtgt {r : ℕ} (g : P.generators r) : C.Hom (Shape.globe (gdim P g)) (gar P g) :=
  (P.inclusion r).map (P.pair r g).target

/-- A generating operation, in the theory. -/
def gop {r : ℕ} (g : P.generators r) : C.Hom (Shape.globe (gdim P g + 1)) (gar P g) :=
  (P.inclusion (r + 1)).map (P.filler r g)

theorem inclusion_step (r : ℕ) {S T : Shape} (f : (P.stage r).Hom S T) :
    (P.inclusion (r + 1)).map ((P.step r).map f) = (P.inclusion r).map f :=
  congrArg (fun m : GlobularTheory.Morphism (P.stage r) C ↦ m.map f) (P.compatible r)

theorem source_gop {r : ℕ} (g : P.generators r) :
    C.comp (C.base (Shape.source (gdim P g))) (gop P g) = gsrc P g := by
  have h := congrArg (P.inclusion (r + 1)).map ((P.free r).1 g).1
  rw [(P.inclusion (r + 1)).map_comp, (P.inclusion (r + 1)).map_base, inclusion_step] at h
  exact h

theorem target_gop {r : ℕ} (g : P.generators r) :
    C.comp (C.base (Shape.target (gdim P g))) (gop P g) = gtgt P g := by
  have h := congrArg (P.inclusion (r + 1)).map ((P.free r).1 g).2
  rw [(P.inclusion (r + 1)).map_comp, (P.inclusion (r + 1)).map_base, inclusion_step] at h
  exact h

/-- The operations generated by the generators of rank `< ρ`. -/
inductive Gen (ρ : ℕ∞) : ∀ {S T : Shape}, C.Hom S T → Prop
  | base {S T : Shape} (φ : S ⟶ T) : Gen ρ (C.base φ)
  | comp {R S T : Shape} {f : C.Hom R S} {g : C.Hom S T} :
      Gen ρ f → Gen ρ g → Gen ρ (C.comp f g)
  | sum {S : Shape} {b h : ℕ} {hl : b < S.1} {hr : b < h} {T : Shape}
      {f : C.Hom (S.attach b h hl hr) T} :
      Gen ρ (C.comp (C.base (S.inl b h hl hr)) f) → Gen ρ (C.comp (C.base (S.inr b h hl hr)) f) →
        Gen ρ f
  | gop {r : ℕ} (g : P.generators r) : (r : ℕ∞) < ρ → Gen ρ (gop P g)

variable {P}

theorem Gen.mono {ρ ρ' : ℕ∞} (h : ρ ≤ ρ') {S T : Shape} {f : C.Hom S T} (hf : Gen P ρ f) :
    Gen P ρ' f := by
  induction hf with
  | base φ => exact Gen.base φ
  | comp _ _ h₁ h₂ => exact Gen.comp h₁ h₂
  | sum _ _ h₁ h₂ => exact Gen.sum h₁ h₂
  | gop g hr => exact Gen.gop g (hr.trans_le h)

theorem Gen.id (ρ : ℕ∞) (S : Shape) : Gen P ρ (C.id S) := by
  rw [← C.base_id]
  exact Gen.base _

variable (P)

/-- The sub-theory of the operations of rank `< ρ`. -/
def genData (ρ : ℕ∞) : TheoryData.{0} where
  Hom S T := { f : C.Hom S T // Gen P ρ f }
  id S := ⟨C.id S, Gen.id ρ S⟩
  comp f g := ⟨C.comp f.val g.val, Gen.comp f.property g.property⟩
  id_comp f := Subtype.ext (C.id_comp f.val)
  comp_id f := Subtype.ext (C.comp_id f.val)
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)
  base φ := ⟨C.base φ, Gen.base φ⟩
  base_id S := Subtype.ext (C.base_id S)
  base_comp φ ψ := Subtype.ext (C.base_comp φ ψ)

theorem genData_sums (ρ : ℕ∞) : (genData P ρ).PreservesGlobularSums := by
  intro S b h hl hr
  have hC := C.sums S b h hl hr
  refine ⟨⟨Subtype.ext hC.w⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ ⟨hC.desc (W := (⟨s.pt.shape⟩ : C.Obj)) (Subtype.val s.inl) (Subtype.val s.inr)
      (congrArg Subtype.val s.condition), ?_⟩) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · refine Gen.sum (hl := hl) (hr := hr) ?_ ?_
    · have e := hC.inl_desc (W := (⟨s.pt.shape⟩ : C.Obj)) (Subtype.val s.inl) (Subtype.val s.inr)
        (congrArg Subtype.val s.condition)
      exact Eq.mpr (congrArg (Gen P ρ) e) (Subtype.property s.inl)
    · have e := hC.inr_desc (W := (⟨s.pt.shape⟩ : C.Obj)) (Subtype.val s.inl) (Subtype.val s.inr)
        (congrArg Subtype.val s.condition)
      exact Eq.mpr (congrArg (Gen P ρ) e) (Subtype.property s.inr)
  · exact Subtype.ext (hC.inl_desc _ _ _)
  · exact Subtype.ext (hC.inr_desc _ _ _)
  · refine Subtype.ext (hC.hom_ext (W := (⟨s.pt.shape⟩ : C.Obj)) (k := Subtype.val m)
      (l := hC.desc (W := (⟨s.pt.shape⟩ : C.Obj)) (Subtype.val s.inl) (Subtype.val s.inr)
        (congrArg Subtype.val s.condition)) ?_ ?_)
    · exact (congrArg Subtype.val h₁).trans (hC.inl_desc
        (W := (⟨s.pt.shape⟩ : C.Obj)) (Subtype.val s.inl) (Subtype.val s.inr)
        (congrArg Subtype.val s.condition)).symm
    · exact (congrArg Subtype.val h₂).trans (hC.inr_desc
        (W := (⟨s.pt.shape⟩ : C.Obj)) (Subtype.val s.inl) (Subtype.val s.inr)
        (congrArg Subtype.val s.condition)).symm

/-- The sub-theory of the operations of rank `< ρ`. -/
def genTheory (ρ : ℕ∞) : GlobularTheory.{0} where
  toTheoryData := genData P ρ
  sums := genData_sums P ρ

/-- Its inclusion. -/
def genIncl (ρ : ℕ∞) : GlobularTheory.Morphism (genTheory P ρ) C where
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl
  map_base _ := rfl

/-- **Morphisms over `C` with chosen values on the generators.** -/
theorem exists_lift {D : GlobularTheory.{0}} (π : GlobularTheory.Morphism D C)
    (Φ : ∀ (r : ℕ) (g : P.generators r), D.Hom (Shape.globe (gdim P g + 1)) (gar P g) → Prop)
    (H : ∀ (r : ℕ) (g : P.generators r) (u v : D.Hom (Shape.globe (gdim P g)) (gar P g)),
      D.Parallel (gdim P g) u v → π.map u = gsrc P g → π.map v = gtgt P g →
        ∃ z, D.comp (D.base (Shape.source (gdim P g))) z = u ∧
          D.comp (D.base (Shape.target (gdim P g))) z = v ∧ π.map z = gop P g ∧ Φ r g z) :
    ∃ a : GlobularTheory.Morphism C D, a.comp π = GlobularTheory.Morphism.id C ∧
      ∀ (r : ℕ) (g : P.generators r), Φ r g (a.map (gop P g)) := by
  have hstep : ∀ (r : ℕ) (b : { b : GlobularTheory.Morphism (P.stage r) D //
      b.comp π = P.inclusion r }), ∃ b' : { b' : GlobularTheory.Morphism (P.stage (r + 1)) D //
      b'.comp π = P.inclusion (r + 1) }, (P.step r).comp b'.val = b.val ∧
        ∀ g, Φ r g (b'.val.map (P.filler r g)) := by
    rintro r ⟨b, hb⟩
    have hb' : ∀ {S T : Shape} (f : (P.stage r).Hom S T), π.map (b.map f) = (P.inclusion r).map f :=
      fun f ↦ congrArg (fun m : GlobularTheory.Morphism (P.stage r) C ↦ m.map f) hb
    have hpar : ∀ g, D.Parallel (gdim P g) (b.map (P.pair r g).source)
        (b.map (P.pair r g).target) := by
      intro g
      have hp := (P.pair r g).parallel
      revert hp
      generalize (P.pair r g).source = u
      generalize (P.pair r g).target = v
      change (P.stage r).Parallel (gdim P g) u v → _
      revert u v
      change ∀ u v : (P.stage r).Hom (Shape.globe (gdim P g)) _, _
      cases gdim P g with
      | zero => exact fun _ _ _ ↦ trivial
      | succ n =>
        rintro u v ⟨h₁, h₂⟩
        refine ⟨?_, ?_⟩
        · rw [← b.map_base, ← b.map_comp, h₁, b.map_comp]
        · rw [← b.map_base, ← b.map_comp, h₂, b.map_comp]
    choose z hz₁ hz₂ hz₃ hz₄ using fun g ↦ H r g _ _ (hpar g) (hb' _) (hb' _)
    obtain ⟨b', ⟨h₁, h₂⟩, -⟩ := (P.free r).2 D b z fun g ↦ ⟨hz₁ g, hz₂ g⟩
    refine ⟨⟨b', ?_⟩, h₁, fun g ↦ by rw [h₂]; exact hz₄ g⟩
    obtain ⟨c, -, hc⟩ := (P.free r).2 C (P.inclusion r) (fun g ↦ gop P g) fun g ↦
      ⟨source_gop P g, target_gop P g⟩
    refine (hc _ ⟨?_, fun g ↦ ?_⟩).trans (hc _ ⟨P.compatible r, fun _ ↦ rfl⟩).symm
    · exact (congrArg (fun m ↦ GlobularTheory.Morphism.comp m π) h₁).trans hb
    · exact (congrArg π.map (h₂ g)).trans (hz₃ g)
  choose next hnext₁ hnext₂ using hstep
  let b₀ : { b : GlobularTheory.Morphism (P.stage 0) D // b.comp π = P.inclusion 0 } :=
    ⟨(P.initial D).some.default,
      ((P.initial C).some.uniq _).trans ((P.initial C).some.uniq _).symm⟩
  let b : ∀ r, { b : GlobularTheory.Morphism (P.stage r) D // b.comp π = P.inclusion r } :=
    fun r ↦ Nat.rec b₀ next r
  obtain ⟨a, ha, -⟩ := P.colimit D (fun r ↦ (b r).val) fun r ↦ hnext₁ r (b r)
  refine ⟨a, CellularPresentation.ext P fun r ↦ ?_, fun r g ↦ ?_⟩
  · exact (congrArg (fun m ↦ GlobularTheory.Morphism.comp m π) (ha r)).trans (b r).property
  · have h := congrArg (fun m : GlobularTheory.Morphism (P.stage (r + 1)) D ↦
      m.map (P.filler r g)) (ha (r + 1))
    exact Eq.mpr (congrArg (Φ r g) h) (hnext₂ r (b r) g)

/-- Every operation is generated by the generators. -/
theorem gen_top {S T : Shape} (f : C.Hom S T) : Gen P ⊤ f := by
  obtain ⟨a, ha, -⟩ := exists_lift P (genIncl P ⊤) (fun _ _ _ ↦ True)
    fun r g u v _ hu hv ↦ ⟨⟨gop P g, Gen.gop g (ENat.natCast_lt_top r)⟩,
      Subtype.ext ((source_gop P g).trans hu.symm), Subtype.ext ((target_gop P g).trans hv.symm),
      rfl, trivial⟩
  have h : (a.map f).val = f :=
    congrArg (fun m : GlobularTheory.Morphism C C ↦ m.map f) ha
  exact h ▸ (a.map f).property

/-- The operations of stage `r` are generated by the generators of rank `< r`. -/
theorem gen_inclusion (r : ℕ) {S T : Shape} (f : (P.stage r).Hom S T) :
    Gen P r ((P.inclusion r).map f) := by
  suffices h : ∃ b : GlobularTheory.Morphism (P.stage r) (genTheory P r),
      b.comp (genIncl P r) = P.inclusion r by
    obtain ⟨b, hb⟩ := h
    have h : (b.map f).val = (P.inclusion r).map f :=
      congrArg (fun m : GlobularTheory.Morphism (P.stage r) C ↦ m.map f) hb
    exact h ▸ (b.map f).property
  clear f
  induction r with
  | zero =>
    exact ⟨(P.initial _).some.default,
      ((P.initial C).some.uniq _).trans ((P.initial C).some.uniq _).symm⟩
  | succ r ih =>
    obtain ⟨b, hb⟩ := ih
    have hle : (r : ℕ∞) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.le_succ r
    have hv : ∀ {S T : Shape} (f : (P.stage r).Hom S T), (b.map f).val = (P.inclusion r).map f :=
      fun f ↦ congrArg (fun m : GlobularTheory.Morphism (P.stage r) C ↦ m.map f) hb
    let b₁ : GlobularTheory.Morphism (P.stage r) (genTheory P (r + 1 : ℕ)) :=
      { map := fun f ↦ ⟨(b.map f).val, (b.map f).property.mono hle⟩
        map_id := fun S ↦ Subtype.ext (congrArg (genIncl P r).map (b.map_id S))
        map_comp := fun f g ↦ Subtype.ext (congrArg (genIncl P r).map (b.map_comp f g))
        map_base := fun f ↦ Subtype.ext (congrArg (genIncl P r).map (b.map_base f)) }
    obtain ⟨b', ⟨h₁, h₂⟩, -⟩ := (P.free r).2 _ b₁
      (fun g ↦ ⟨gop P g, Gen.gop g (by exact_mod_cast Nat.lt_succ_self r)⟩) fun g ↦
        ⟨Subtype.ext ((source_gop P g).trans (hv _).symm),
          Subtype.ext ((target_gop P g).trans (hv _).symm)⟩
    refine ⟨b', ?_⟩
    obtain ⟨c, -, hc⟩ := (P.free r).2 C (P.inclusion r) (fun g ↦ gop P g) fun g ↦
      ⟨source_gop P g, target_gop P g⟩
    refine (hc _ ⟨?_, fun g ↦ ?_⟩).trans (hc _ ⟨P.compatible r, fun _ ↦ rfl⟩).symm
    · refine (congrArg (fun m ↦ GlobularTheory.Morphism.comp m (genIncl P _)) h₁).trans ?_
      exact FreeExt.morphism_ext fun f ↦ hv f
    · exact congrArg Subtype.val (h₂ g)

end Generation

end Literature.PursuingStacks.Coherators
