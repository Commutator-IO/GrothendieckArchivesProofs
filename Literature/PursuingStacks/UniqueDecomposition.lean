/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.PursuingStacks.CellCategory

/-!
# Unique decomposition of the operations of a cellularly presented theory

Let `C` be a globular theory with a cellular presentation `P`, and `Y` a model of `C`. The codes
`Code P Y E` are the formal expressions built from cells of `Y`, from new symbols `E`, and from
the generators of `P`. They form a model `codeModel` of `C`, in which a generator applied to a
diagram of cells of `Y` is computed in `Y`, and is a new expression otherwise.

`isFreeOver_of_codes`: if a model `X` under `Y` has a map to the codes which tells apart the cells
of `Y` and a family of new cells, and if every cell of `X` is reached from these, then the
decomposition by generators is unique over them. For the free model on a shape this gives
`isFreeOver_baseFam`: an operation of `C` is in at most one way a generator followed by a diagram
of operations, and such an operation is never a map of globular sums.

All of this is ours.
-/

@[expose] public section

namespace Literature.PursuingStacks.Coherators

open CategoryTheory CategoryTheory.Limits Opposite OAI.Grothendieck

variable {C : GlobularTheory.{0}} (P : C.CellularPresentation) (Y : C.Model) (E : Type)

/-- Formal expressions in the cells of `Y`, the symbols `E` and the generators. -/
inductive Code : Type
  /-- A cell of `Y`. -/
  | leaf (n : ℕ) (y : Diag Y (Shape.globe n)) : Code
  /-- A new symbol. -/
  | ext (e : E) : Code
  /-- A generator applied to a diagram of expressions. -/
  | node (g : GenIdx P) (u : ShapeCell (gar P g.2) → Code) : Code

/-- The diagrams of expressions. -/
abbrev CodeDiag (S : Shape) : Type := ShapeCell S → Code P Y E

variable {P Y E}

/-- The diagram of expressions of a diagram of `Y`. -/
noncomputable def leaves {S : Shape} (y : Diag Y S) : CodeDiag P Y E S :=
  fun c ↦ .leaf c.1 (cellOf y c)

theorem leaves_injective {S : Shape} : Function.Injective (leaves (P := P) (E := E) (Y := Y)
    (S := S)) := fun y z h ↦ cellOf_ext fun c ↦ by
  have h' := congrFun h c
  injection h'

theorem leaves_base {S T : Shape} (φ : S ⟶ T) (y : Diag Y T) (c : ShapeCell S) :
    leaves (P := P) (E := E) (Y.eval (C.base φ) y) c = leaves y (c.map φ) :=
  congrArg (Code.leaf c.1) (cellOf_base φ y c)

section Fill

variable {K : Type} {n : ℕ}

/-- The function on faces with given source, target and top value. -/
def fillFace (u v : ShapeCell (Shape.globe n) → K) (w : K) : ∀ {m k : ℕ}, Globe.Face m k → K
  | _, _, .id _ => w
  | m, _, .face _ side => if h : m < n then u (faceCell (.face h side)) else
      if side then v (topCell n) else u (topCell n)

/-- The function on the cells of a globe with given source, target and top value. -/
def fillCell (u v : ShapeCell (Shape.globe n) → K) (w : K) (c : ShapeCell (Shape.globe (n + 1))) :
    K :=
  fillFace u v w (ULift.down (α := Globe.mk c.1 ⟶ Globe.mk (n + 1)) c.2 : Globe.Face c.1 (n + 1))

theorem fillCell_top (u v : ShapeCell (Shape.globe n) → K) (w : K) :
    fillCell u v w (topCell (n + 1)) = w := rfl

theorem fillCell_source (u v : ShapeCell (Shape.globe n) → K) (w : K)
    (c : ShapeCell (Shape.globe n)) : fillCell u v w (c.map (Shape.source n)) = u c := by
  obtain ⟨f, hf⟩ := exists_faceCell c
  obtain ⟨m, c⟩ := c
  dsimp only at f
  rw [hf]
  cases f with
  | id => exact (dite_eq_right (lt_irrefl n)).trans (ite_eq_right Bool.false_ne_true)
  | face lt side => exact dite_eq_left lt

theorem fillCell_target (u v : ShapeCell (Shape.globe n) → K) (w : K)
    (huv : ∀ (m : ℕ) (lt : m < n) (side : Bool),
      u (faceCell (.face lt side)) = v (faceCell (.face lt side)))
    (c : ShapeCell (Shape.globe n)) : fillCell u v w (c.map (Shape.target n)) = v c := by
  obtain ⟨f, hf⟩ := exists_faceCell c
  obtain ⟨m, c⟩ := c
  dsimp only at f
  rw [hf]
  cases f with
  | id => exact (dite_eq_right (lt_irrefl n)).trans (ite_eq_left rfl)
  | face lt side => exact (dite_eq_left lt).trans (huv _ lt side)

theorem eq_on_faces (u v : ShapeCell (Shape.globe (n + 1)) → K)
    (h₁ : ∀ c, u (ShapeCell.map (Shape.source n) c) = v (ShapeCell.map (Shape.source n) c))
    (h₂ : ∀ c, u (ShapeCell.map (Shape.target n) c) = v (ShapeCell.map (Shape.target n) c))
    (m : ℕ) (lt : m < n + 1) (side : Bool) :
    u (faceCell (.face lt side)) = v (faceCell (.face lt side)) := by
  rcases Nat.lt_succ_iff_lt_or_eq.1 lt with h | rfl
  · exact h₁ (faceCell (.face h side))
  · cases side
    · exact h₁ (topCell m)
    · exact h₂ (topCell m)

end Fill

variable (P Y E)

/-- Operations of `C` with an action on the diagrams of expressions which extends that on `Y`. -/
noncomputable def codeData : TheoryData.{0} where
  Hom S T := { p : C.Hom S T × (CodeDiag P Y E T → CodeDiag P Y E S) //
    ∀ y : Diag Y T, p.2 (leaves y) = leaves (Y.eval p.1 y) }
  id S := ⟨(C.id S, id), fun y ↦ congrArg leaves (eval_id Y y).symm⟩
  comp f g := ⟨(C.comp f.val.1 g.val.1, f.val.2 ∘ g.val.2), fun y ↦
    ((congrArg f.val.2 (g.property y)).trans (f.property _)).trans
      (congrArg leaves (eval_comp Y _ _ y).symm)⟩
  id_comp _ := Subtype.ext (Prod.ext (C.id_comp _) rfl)
  comp_id _ := Subtype.ext (Prod.ext (C.comp_id _) rfl)
  assoc _ _ _ := Subtype.ext (Prod.ext (C.assoc _ _ _) rfl)
  base φ := ⟨(C.base φ, fun u c ↦ u (c.map φ)), fun y ↦ funext fun c ↦ (leaves_base φ y c).symm⟩
  base_id S := Subtype.ext (Prod.ext (C.base_id S) rfl)
  base_comp φ ψ := Subtype.ext (Prod.ext (C.base_comp φ ψ) rfl)

theorem codeData_sums : (codeData P Y E).PreservesGlobularSums := by
  intro S b h hl hr
  have hC := C.sums S b h hl hr
  have key : ∀ (T : Shape) (p : (codeData P Y E).Hom S T)
      (q : (codeData P Y E).Hom (Shape.globe h) T),
      (codeData P Y E).comp ((codeData P Y E).base (S.seam hl)) p =
        (codeData P Y E).comp ((codeData P Y E).base (Shape.face hr false)) q →
      ∃ l : (codeData P Y E).Hom (S.attach b h hl hr) T,
        (codeData P Y E).comp ((codeData P Y E).base (S.inl b h hl hr)) l = p ∧
          (codeData P Y E).comp ((codeData P Y E).base (S.inr b h hl hr)) l = q := by
    intro T p q hpq
    have h₁ : C.comp (C.base (S.seam hl)) p.val.1 = C.comp (C.base (Shape.face hr false)) q.val.1 :=
      congrArg (fun k ↦ k.val.1) hpq
    have h₂ : ∀ u c, p.val.2 u (ShapeCell.map (S.seam hl) c) =
        q.val.2 u (ShapeCell.map (Shape.face hr false) c) := fun u c ↦
      congrFun (congrFun (congrArg (fun k ↦ k.val.2) hpq) u) c
    choose k hk₁ hk₂ using fun u ↦ exists_glue (p.val.2 u) (q.val.2 u) (h₂ u)
    let d : C.Hom (S.attach b h hl hr) T :=
      hC.desc (W := (⟨T⟩ : C.Obj)) (show (⟨S⟩ : C.Obj) ⟶ ⟨T⟩ from p.val.1)
        (show (⟨Shape.globe h⟩ : C.Obj) ⟶ ⟨T⟩ from q.val.1) h₁
    have d₁ : C.comp (C.base (S.inl b h hl hr)) d = p.val.1 := hC.inl_desc _ _ _
    have d₂ : C.comp (C.base (S.inr b h hl hr)) d = q.val.1 := hC.inr_desc _ _ _
    refine ⟨⟨(d, k), fun y ↦ funext fun c ↦ ?_⟩, Subtype.ext (Prod.ext d₁ ?_),
      Subtype.ext (Prod.ext d₂ ?_)⟩
    · rcases attach_cases c with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · refine (hk₁ _ c).trans ((congrFun (p.property y) c).trans ?_)
        rw [← leaves_base, ← eval_comp, d₁]
      · refine (hk₂ _ c).trans ((congrFun (q.property y) c).trans ?_)
        rw [← leaves_base, ← eval_comp, d₂]
    · exact funext fun u ↦ funext fun c ↦ hk₁ u c
    · exact funext fun u ↦ funext fun c ↦ hk₂ u c
  have uniq : ∀ (T : Shape) (l l' : (codeData P Y E).Hom (S.attach b h hl hr) T),
      (codeData P Y E).comp ((codeData P Y E).base (S.inl b h hl hr)) l =
        (codeData P Y E).comp ((codeData P Y E).base (S.inl b h hl hr)) l' →
      (codeData P Y E).comp ((codeData P Y E).base (S.inr b h hl hr)) l =
        (codeData P Y E).comp ((codeData P Y E).base (S.inr b h hl hr)) l' → l = l' := by
    intro T l l' h₁ h₂
    refine Subtype.ext (Prod.ext (hC.hom_ext (W := (⟨T⟩ : C.Obj))
      (k := show (⟨S.attach b h hl hr⟩ : C.Obj) ⟶ ⟨T⟩ from l.val.1)
      (l := show (⟨S.attach b h hl hr⟩ : C.Obj) ⟶ ⟨T⟩ from l'.val.1)
      (congrArg (fun k ↦ k.val.1) h₁) (congrArg (fun k ↦ k.val.1) h₂)) ?_)
    funext u c
    rcases attach_cases c with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact congrFun (congrFun (congrArg (fun k ↦ k.val.2) h₁) u) c
    · exact congrFun (congrFun (congrArg (fun k ↦ k.val.2) h₂) u) c
  choose l hl₁ hl₂ using key
  refine ⟨⟨Subtype.ext (Prod.ext hC.w ?_)⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ l s.pt.shape s.inl s.inr s.condition) (fun s ↦ hl₁ _ _ _ _) (fun s ↦ hl₂ _ _ _ _)
    (fun s m h₁ h₂ ↦ uniq _ _ _ (h₁.trans (hl₁ _ _ _ _).symm) (h₂.trans (hl₂ _ _ _ _).symm))⟩⟩
  funext u c
  exact congrArg (fun c : ShapeCell (S.attach b h hl hr) ↦ u c)
    (congrArg (Sigma.mk c.1) (ConcreteCategory.congr_hom (isPushout_attach S b h hl hr c.1).w c.2))

/-- The theory of these operations. -/
noncomputable def codeTheory : GlobularTheory.{0} where
  toTheoryData := codeData P Y E
  sums := codeData_sums P Y E

/-- Its projection to `C`. -/
noncomputable def codeProj : GlobularTheory.Morphism (codeTheory P Y E) C where
  map f := f.val.1
  map_id _ := rfl
  map_comp _ _ := rfl
  map_base _ := rfl

/-- The action of `C` on expressions. -/
theorem exists_codeAction : ∃ a : GlobularTheory.Morphism C (codeTheory P Y E),
    a.comp (codeProj P Y E) = GlobularTheory.Morphism.id C ∧
      ∀ (r : ℕ) (g : P.generators r) (u : CodeDiag P Y E (gar P g)), (∀ y, leaves y ≠ u) →
        (a.map (gop P g)).val.2 u (topCell _) = .node ⟨r, g⟩ u := by
  classical
  refine exists_lift P (codeProj P Y E) (fun r g z ↦ ∀ u : CodeDiag P Y E (gar P g),
    (∀ y, leaves y ≠ u) → z.val.2 u (topCell _) = .node ⟨r, g⟩ u) ?_
  intro r g u v huv hu hv
  let F : CodeDiag P Y E (gar P g) → CodeDiag P Y E (Shape.globe (gdim P g + 1)) := fun z ↦
    if h : ∃ y, leaves y = z then leaves (Y.eval (gop P g) h.choose)
    else fillCell (u.val.2 z) (v.val.2 z) (.node ⟨r, g⟩ z)
  have F₁ : ∀ y, F (leaves y) = leaves (Y.eval (gop P g) y) := by
    intro y
    have h : ∃ y', leaves (P := P) (E := E) y' = leaves y := ⟨y, rfl⟩
    exact (dite_eq_left h).trans
      (congrArg (fun y ↦ leaves (Y.eval (gop P g) y)) (leaves_injective h.choose_spec))
  have F₂ : ∀ z, (∀ y, leaves y ≠ z) → F z = fillCell (u.val.2 z) (v.val.2 z) (.node ⟨r, g⟩ z) :=
    fun z hz ↦ dite_eq_right (not_exists.2 hz)
  have faces : ∀ z (m : ℕ) (lt : m < gdim P g) (side : Bool),
      u.val.2 z (faceCell (.face lt side)) = v.val.2 z (faceCell (.face lt side)) := by
    intro z
    clear_value F
    clear F₁ F₂ hu hv
    revert u v
    generalize gdim P g = n
    intro u v huv
    cases n with
    | zero => exact fun m lt ↦ (Nat.not_lt_zero m lt).elim
    | succ n =>
      exact eq_on_faces _ _
        (fun c ↦ congrFun (congrFun (congrArg (fun k ↦ k.val.2) huv.1) z) c)
        (fun c ↦ congrFun (congrFun (congrArg (fun k ↦ k.val.2) huv.2) z) c)
  refine ⟨⟨(gop P g, F), F₁⟩, Subtype.ext (Prod.ext ((source_gop P g).trans hu.symm) ?_),
    Subtype.ext (Prod.ext ((target_gop P g).trans hv.symm) ?_), rfl, fun z hz ↦ ?_⟩
  · funext z c
    by_cases h : ∃ y, leaves y = z
    · obtain ⟨y, rfl⟩ := h
      refine (congrFun (F₁ y) _).trans ((leaves_base _ _ c).symm.trans ?_)
      rw [← eval_comp, source_gop]
      exact ((congrArg (fun f ↦ leaves (Y.eval f y) c) hu.symm)).trans
        (congrFun (u.property y) c).symm
    · exact (congrFun (F₂ z (not_exists.1 h)) _).trans (fillCell_source _ _ _ c)
  · funext z c
    by_cases h : ∃ y, leaves y = z
    · obtain ⟨y, rfl⟩ := h
      refine (congrFun (F₁ y) _).trans ((leaves_base _ _ c).symm.trans ?_)
      rw [← eval_comp, target_gop]
      exact ((congrArg (fun f ↦ leaves (Y.eval f y) c) hv.symm)).trans
        (congrFun (v.property y) c).symm
    · exact (congrFun (F₂ z (not_exists.1 h)) _).trans (fillCell_target _ _ _ (faces z) c)
  · exact (congrFun (F₂ z hz) _).trans (fillCell_top _ _ _)

/-- The chosen action. -/
noncomputable def codeAction : GlobularTheory.Morphism C (codeTheory P Y E) :=
  (exists_codeAction P Y E).choose

variable {P Y E}

theorem codeAction_leaves {S T : Shape} (f : C.Hom S T) (y : Diag Y T) :
    ((codeAction P Y E).map f).val.2 (leaves y) = leaves (Y.eval f y) := by
  refine (((codeAction P Y E).map f).property y).trans ?_
  exact congrArg (fun m : GlobularTheory.Morphism C C ↦ leaves (Y.eval (m.map f) y))
    (exists_codeAction P Y E).choose_spec.1

theorem codeAction_node (g : GenIdx P) (u : CodeDiag P Y E (gar P g.2)) (h : ∀ y, leaves y ≠ u) :
    ((codeAction P Y E).map (gop P g.2)).val.2 u (topCell _) = .node g u :=
  (exists_codeAction P Y E).choose_spec.2 g.1 g.2 u h

variable (P Y E)

/-- The model of the expressions. -/
noncomputable def codeModel : C.Model where
  presheaf :=
    { obj := fun S ↦ CodeDiag P Y E S.unop.shape
      map := fun f ↦ ↾((codeAction P Y E).map f.unop).val.2
      map_id := fun S ↦ by
        apply ConcreteCategory.hom_ext
        intro u
        exact congrFun (congrArg (fun k ↦ k.val.2) ((codeAction P Y E).map_id S.unop.shape)) u
      map_comp := fun f g ↦ by
        apply ConcreteCategory.hom_ext
        intro u
        exact congrFun (congrArg (fun k ↦ k.val.2) ((codeAction P Y E).map_comp g.unop f.unop)) u }
  sums S b h hl hr := by
    have hb : ∀ {R T : Shape} (φ : R ⟶ T) (u : CodeDiag P Y E T),
        ((codeAction P Y E).map (C.base φ)).val.2 u = fun c ↦ u (c.map φ) := fun φ u ↦
      congrFun (congrArg (fun k ↦ k.val.2) ((codeAction P Y E).map_base φ)) u
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro u
      refine (congrArg _ (hb (S.inl b h hl hr) u)).trans ((hb (S.seam hl) _).trans ?_)
      refine Eq.trans ?_ ((congrArg _ (hb (S.inr b h hl hr) u)).trans
        (hb (Shape.face hr false) _)).symm
      funext c
      exact congrArg (fun c : ShapeCell (S.attach b h hl hr) ↦ u c) (congrArg (Sigma.mk c.1)
        (ConcreteCategory.congr_hom (isPushout_attach S b h hl hr c.1).w c.2))
    · rintro u v ⟨h₁, h₂⟩
      have h₁ := (hb (S.inl b h hl hr) u).symm.trans (h₁.trans (hb (S.inl b h hl hr) v))
      have h₂ := (hb (S.inr b h hl hr) u).symm.trans (h₂.trans (hb (S.inr b h hl hr) v))
      funext c
      rcases attach_cases c with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact congrFun h₁ c
      · exact congrFun h₂ c
    · intro u v huv
      have huv := (hb (S.seam hl) u).symm.trans (huv.trans (hb (Shape.face hr false) v))
      obtain ⟨k, hk₁, hk₂⟩ := exists_glue (S := S) (hl := hl) (hr := hr) u v (congrFun huv)
      exact ⟨k, (hb (S.inl b h hl hr) k).trans (funext hk₁),
        (hb (S.inr b h hl hr) k).trans (funext hk₂)⟩

/-- `Y` maps to the expressions. -/
noncomputable def leavesMap : Y ⟶ codeModel P Y E :=
  show Y.presheaf ⟶ (codeModel P Y E).presheaf from
  { app := fun S ↦ ↾fun y : Diag Y S.unop.shape ↦ leaves y
    naturality := fun S T f ↦ by
      apply ConcreteCategory.hom_ext
      intro y
      exact (codeAction_leaves f.unop y).symm }

variable {P Y E}

theorem cellOf_code {S : Shape} (u : Diag (codeModel P Y E) S) (c : ShapeCell S) :
    (cellOf u c : CodeDiag P Y E (Shape.globe c.1)) (topCell c.1) =
      (show CodeDiag P Y E S from u) c := by
  refine (congrFun (congrFun (congrArg (fun k ↦ k.val.2)
    ((codeAction P Y E).map_base c.arrow)) u) (topCell c.1)).trans ?_
  exact congrArg (show CodeDiag P Y E S from u) (arrow_top c)

section Free

variable {X : C.Model} (h : X ⟶ codeModel P Y E)

/-- The expression of a cell. -/
noncomputable def code {n : ℕ} (x : Diag X (Shape.globe n)) : Code P Y E :=
  (show CodeDiag P Y E (Shape.globe n) from h.app (op (⟨Shape.globe n⟩ : C.Obj)) x) (topCell n)

/-- The expressions of the cells of a diagram. -/
noncomputable def codes {S : Shape} (x : Diag X S) : CodeDiag P Y E S :=
  h.app (op (⟨S⟩ : C.Obj)) x

theorem codes_apply {S : Shape} (x : Diag X S) (c : ShapeCell S) :
    codes h x c = code h (cellOf x c) := by
  refine (cellOf_code (codes h x) c).symm.trans ?_
  exact congrArg (fun u : CodeDiag P Y E (Shape.globe c.1) ↦ u (topCell c.1))
    (app_cellOf h x c).symm

theorem code_gop_node (g : GenIdx P) (x : Diag X (gar P g.2)) (hx : ∀ y, leaves y ≠ codes h x) :
    code h (X.eval (gop P g.2) x) = .node g (codes h x) :=
  (congrArg (fun u : CodeDiag P Y E _ ↦ u (topCell _)) (app_eval h (gop P g.2) x)).trans
    (codeAction_node g _ hx)

theorem code_gop_leaf (g : GenIdx P) (x : Diag X (gar P g.2)) (y : Diag Y (gar P g.2))
    (hx : leaves y = codes h x) :
    code h (X.eval (gop P g.2) x) = .leaf _ (Y.eval (gop P g.2) y) := by
  refine (congrArg (fun u : CodeDiag P Y E _ ↦ u (topCell _)) (app_eval h (gop P g.2) x)).trans ?_
  refine (congrArg (fun u ↦ ((codeAction P Y E).map (gop P g.2)).val.2 u (topCell _))
    hx.symm).trans ?_
  refine (congrFun (codeAction_leaves (gop P g.2) y) (topCell _)).trans ?_
  exact congrArg (Code.leaf _) (cellOf_topCell _)

/-- The cells of `Y`, and the new cells. -/
inductive OldOrNew (i : Y ⟶ X) (new : E → Σ n, Diag X (Shape.globe n)) :
    ∀ n, Diag X (Shape.globe n) → Prop
  | old {n : ℕ} (y : Diag Y (Shape.globe n)) :
      OldOrNew i new n (i.app (op (⟨Shape.globe n⟩ : C.Obj)) y)
  | new (e : E) : OldOrNew i new (new e).1 (new e).2

variable {h} {i : Y ⟶ X} {new : E → Σ n, Diag X (Shape.globe n)}

/-- A diagram whose cells come from `Y` comes from `Y`. -/
theorem eq_of_leaves (hl : ∀ {n : ℕ} (x : Diag X (Shape.globe n)) (m : ℕ)
    (y : Diag Y (Shape.globe m)), code h x = .leaf m y →
      (⟨n, x⟩ : Σ n, Diag X (Shape.globe n)) = ⟨m, i.app (op (⟨Shape.globe m⟩ : C.Obj)) y⟩)
    {S : Shape} (x : Diag X S) (y : Diag Y S) (hx : leaves y = codes h x) :
    x = i.app (op (⟨S⟩ : C.Obj)) y := cellOf_ext fun c ↦ by
  have h₁ := hl (cellOf x c) c.1 (cellOf y c)
    ((codes_apply h x c).symm.trans (congrFun hx c).symm)
  exact (eq_of_heq (Sigma.mk.inj_iff.1 h₁).2).trans (app_cellOf i y c)

/-- The expressions of the old and of the new cells. -/
theorem code_of_oldOrNew
    (hold : ∀ {n : ℕ} (y : Diag Y (Shape.globe n)),
      code h (i.app (op (⟨Shape.globe n⟩ : C.Obj)) y) = .leaf n y)
    (hnew : ∀ e, code h (new e).2 = .ext e) {n : ℕ} {x : Diag X (Shape.globe n)}
    (hx : OldOrNew i new n x) :
    (∃ m y, code h x = .leaf m y) ∨ ∃ e, code h x = .ext e := by
  cases hx with
  | old y => exact Or.inl ⟨_, y, hold y⟩
  | new e => exact Or.inr ⟨e, hnew e⟩

/-- A cell whose expression is a cell of `Y` comes from `Y`. -/
theorem eq_old_of_leaf
    (hold : ∀ {n : ℕ} (y : Diag Y (Shape.globe n)),
      code h (i.app (op (⟨Shape.globe n⟩ : C.Obj)) y) = .leaf n y)
    (hnew : ∀ e, code h (new e).2 = .ext e)
    (hreach : ∀ n x, Reach P ⊤ (OldOrNew i new) n x) :
    ∀ {n : ℕ} (x : Diag X (Shape.globe n)) (m : ℕ) (y : Diag Y (Shape.globe m)),
      code h x = .leaf m y →
        (⟨n, x⟩ : Σ n, Diag X (Shape.globe n)) =
          ⟨m, i.app (op (⟨Shape.globe m⟩ : C.Obj)) y⟩ := by
  intro n x
  induction hreach n x with
  | base hx =>
    intro m y hy
    cases hx with
    | old y' =>
      have := (hold y').symm.trans hy
      injection this with h₁ h₂
      subst h₁
      obtain rfl := eq_of_heq h₂
      rfl
    | new e => exact nomatch (hnew e).symm.trans hy
  | @op r g x hr hx ih =>
    intro m y hy
    by_cases hz : ∃ z, leaves z = codes h x
    · obtain ⟨z, hz⟩ := hz
      have hx' : x = i.app (op (⟨gar P g⟩ : C.Obj)) z := cellOf_ext fun c ↦ by
        have h₁ := ih c c.1 (cellOf z c)
          ((codes_apply h x c).symm.trans (congrFun hz c).symm)
        exact (eq_of_heq (Sigma.mk.inj_iff.1 h₁).2).trans (app_cellOf i z c)
      have := (code_gop_leaf h ⟨r, g⟩ x z hz).symm.trans hy
      injection this with h₁ h₂
      subst h₁
      obtain rfl := eq_of_heq h₂
      rw [hx']
      exact congrArg (Sigma.mk _) (app_eval i (gop P g) z).symm
    · exact nomatch (code_gop_node h ⟨r, g⟩ x (not_exists.1 hz)).symm.trans hy

/-- A generator whose value is a cell of `Y` or a new cell is applied to a diagram of `Y`. -/
theorem old_of_gop
    (hold : ∀ {n : ℕ} (y : Diag Y (Shape.globe n)),
      code h (i.app (op (⟨Shape.globe n⟩ : C.Obj)) y) = .leaf n y)
    (hnew : ∀ e, code h (new e).2 = .ext e)
    (hreach : ∀ n x, Reach P ⊤ (OldOrNew i new) n x) (g : GenIdx P) (x : Diag X (gar P g.2))
    (hx : OldOrNew i new _ (X.eval (gop P g.2) x)) :
    ∃ z, x = i.app (op (⟨gar P g.2⟩ : C.Obj)) z := by
  by_cases hz : ∃ z, leaves z = codes h x
  · obtain ⟨z, hz⟩ := hz
    exact ⟨z, eq_of_leaves (eq_old_of_leaf hold hnew hreach) x z hz⟩
  · have h₁ := code_gop_node h g x (not_exists.1 hz)
    rcases code_of_oldOrNew hold hnew hx with ⟨m, y, hy⟩ | ⟨e, he⟩
    · exact nomatch h₁.symm.trans hy
    · exact nomatch h₁.symm.trans he

/-- **Unique decomposition**, for a model whose cells are reached from those of `Y` and from new
cells, and which maps to the expressions. -/
theorem isFreeOver_of_codes
    (hold : ∀ {n : ℕ} (y : Diag Y (Shape.globe n)),
      code h (i.app (op (⟨Shape.globe n⟩ : C.Obj)) y) = .leaf n y)
    (hnew : ∀ e, code h (new e).2 = .ext e)
    (hface : ∀ {m n : ℕ} (φ : Shape.globe m ⟶ Shape.globe n) {x : Diag X (Shape.globe n)},
      OldOrNew i new n x → OldOrNew i new m (X.eval (C.base φ) x))
    (hreach : ∀ n x, Reach P ⊤ (OldOrNew i new) n x) : IsFreeOver P (OldOrNew i new) := by
  have hB := @code_of_oldOrNew _ _ _ _ _ _ _ _ hold hnew
  have hl := @eq_old_of_leaf _ _ _ _ _ _ _ _ hold hnew hreach
  have hgen : ∀ (g : GenIdx P) (x : Diag X (gar P g.2)) (z : Diag Y (gar P g.2)),
      leaves z = codes h x → x = i.app (op (⟨gar P g.2⟩ : C.Obj)) z := fun g x z hz ↦
    eq_of_leaves hl x z hz
  have hnode : ∀ (g : GenIdx P) (x : Diag X (gar P g.2)),
      ¬ OldOrNew i new _ (X.eval (gop P g.2) x) →
        code h (X.eval (gop P g.2) x) = .node g (codes h x) := by
    intro g x hx
    refine code_gop_node h g x fun z hz ↦ hx ?_
    rw [hgen g x z hz, ← app_eval]
    exact .old _
  have hext : ∀ {n : ℕ} (x : Diag X (Shape.globe n)) (e : E), code h x = .ext e →
      (⟨n, x⟩ : Σ n, Diag X (Shape.globe n)) = new e := by
    intro n x
    induction hreach n x with
    | base hx =>
      intro e he
      cases hx with
      | old y => exact nomatch (hold y).symm.trans he
      | new e' =>
        have := (hnew e').symm.trans he
        injection this with h₁
        subst h₁
        rfl
    | @op r g x hr hx ih =>
      intro e he
      by_cases hz : ∃ z, leaves z = codes h x
      · obtain ⟨z, hz⟩ := hz
        exact nomatch (code_gop_leaf h ⟨r, g⟩ x z hz).symm.trans he
      · exact nomatch (code_gop_node h ⟨r, g⟩ x (not_exists.1 hz)).symm.trans he
  have hinjB : ∀ {n : ℕ} {x : Diag X (Shape.globe n)}, OldOrNew i new n x → ∀ {m : ℕ}
      (x' : Diag X (Shape.globe m)), code h x = code h x' →
        (⟨n, x⟩ : Σ n, Diag X (Shape.globe n)) = ⟨m, x'⟩ := by
    intro n x hx m x' e
    rcases hB hx with ⟨k, y, hy⟩ | ⟨k, hk⟩
    · exact (hl x k y hy).trans (hl x' k y (e.symm.trans hy)).symm
    · exact (hext x k hk).trans (hext x' k (e.symm.trans hk)).symm
  have hinj : ∀ {n : ℕ} (x : Diag X (Shape.globe n)) {m : ℕ} (x' : Diag X (Shape.globe m)),
      code h x = code h x' → (⟨n, x⟩ : Σ n, Diag X (Shape.globe n)) = ⟨m, x'⟩ := by
    intro n x
    induction hreach n x with
    | base hx => exact fun x' e ↦ hinjB hx x' e
    | @op r g x hr hx ih =>
      intro m x' e
      by_cases hb : OldOrNew i new _ (X.eval (gop P g) x)
      · exact hinjB hb x' e
      · by_cases hb' : OldOrNew i new _ x'
        · exact (hinjB hb' _ e.symm).symm
        · cases hreach m x' with
          | base hx' => exact (hb' hx').elim
          | @op r' g' x' hr' hx' =>
            have h₁ := (hnode ⟨r, g⟩ x hb).symm.trans (e.trans (hnode ⟨r', g'⟩ x' hb'))
            injection h₁ with h₂ h₃
            cases h₂
            have h₃ := eq_of_heq h₃
            have : x = x' := cellOf_ext fun c ↦ by
              have h₄ := ih c (cellOf x' c)
                ((codes_apply h x c).symm.trans ((congrFun h₃ c).trans (codes_apply h x' c)))
              exact eq_of_heq (Sigma.mk.inj_iff.1 h₄).2
            rw [this]
  refine ⟨hface, fun g g' x x' hb e ↦ ?_, fun g x hb f _ ↦ ?_⟩
  · have hb' : ¬ OldOrNew i new _ (X.eval (gop P g'.2) x') := by
      have : ∀ p q : (Σ n, Diag X (Shape.globe n)), p = q → ¬ OldOrNew i new p.1 p.2 →
          ¬ OldOrNew i new q.1 q.2 := by
        rintro p q rfl h
        exact h
      exact this _ _ e hb
    have h₁ : code h (X.eval (gop P g.2) x) = code h (X.eval (gop P g'.2) x') :=
      congrArg (fun p : (Σ n, Diag X (Shape.globe n)) ↦ code h p.2) e
    have h₁ := (hnode g x hb).symm.trans (h₁.trans (hnode g' x' hb'))
    injection h₁ with h₂ h₃
    subst h₂
    have h₃ := eq_of_heq h₃
    have : x = x' := cellOf_ext fun c ↦ by
      have h₄ := hinj (cellOf x c) (cellOf x' c)
        ((codes_apply h x c).symm.trans ((congrFun h₃ c).trans (codes_apply h x' c)))
      exact eq_of_heq (Sigma.mk.inj_iff.1 h₄).2
    rw [this]
  · by_cases hz : ∃ z, leaves z = codes h x
    · obtain ⟨z, hz⟩ := hz
      rw [hgen g x z hz, ← app_eval]
      exact .old _
    · have h₁ := code_gop_node h g x (not_exists.1 hz)
      rcases hB hb with ⟨m, y, hy⟩ | ⟨e, he⟩
      · exact nomatch h₁.symm.trans hy
      · exact nomatch h₁.symm.trans he

end Free

end Literature.PursuingStacks.Coherators
