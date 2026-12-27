/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.PursuingStacks.Coherators

/-!
# Free extensions of globular theories exist

Step 5 of issue #412. For every lean-pool globular theory `C` and every family
`pair : G → C.AdmissiblePair`, we construct the free extension `C[h_G]` of `C` by fillers of the
pairs (Ara 2013, 2.9, where `G` is a set) and prove lean-pool's `IsFreeExtension` for it
(`isFreeExtension`).

**Construction.** Arrows are raw terms (`Tm`): the arrows of `C`, one generator per filler,
composites, and copairings out of an attached shape. They are identified by the smallest
congruence (`Eqv`) containing the laws of a category, the composition of `C`, the two equations of
each filler, and the universal property of the attachment squares (two computation rules, each
under the hypothesis that the copaired arrows agree on the seam, and an extensionality rule). A
term is well formed (`WF`) when each of its copairings is of arrows that agree on the seam, up to
`Eqv`. The theory `freeExt C pair` has for arrows the classes of well-formed terms; its
attachment squares are pushouts by the copairing.

The universal property is proved by interpreting terms in any theory `E` with a morphism
`a : C → E` and chosen fillers (`interp`): the interpretation is partial (a copairing of arrows
that do not agree has no value), every well-formed term has a value, and `Eqv` preserves values.

**The tower.** By recursion, `canonicalStage r` is `Θ₀` for `r = 0` and the free extension of
`canonicalStage r` by all its admissible pairs; `canonicalStep r` is a free extension for every
`r` (`canonicalStep_isFreeExtension`). This is the tower of Ara's canonical coherator (2.12). Its
colimit, and the proof that the colimit is a coherator, are in `CanonicalCoherator.lean`.
-/

@[expose] public section

namespace Literature.PursuingStacks.Coherators

open CategoryTheory CategoryTheory.Limits OAI.Grothendieck

universe v

namespace FreeExt

variable (C : GlobularTheory.{v}) {G : Type v} (pair : G → C.AdmissiblePair)

/-- Raw terms of the free extension. -/
inductive Tm : Shape → Shape → Type v
  | old {S T : Shape} (c : C.Hom S T) : Tm S T
  | fill (g : G) : Tm (Shape.globe ((pair g).n + 1)) (pair g).arity
  | comp {R S T : Shape} (t : Tm R S) (u : Tm S T) : Tm R T
  | copair (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
      (t : Tm S T) (u : Tm (Shape.globe h) T) : Tm (S.attach b h hl hr) T

/-- The congruence on raw terms. -/
inductive Eqv : {S T : Shape} → Tm C pair S T → Tm C pair S T → Prop
  | refl {S T : Shape} (t : Tm C pair S T) : Eqv t t
  | symm {S T : Shape} {t u : Tm C pair S T} : Eqv t u → Eqv u t
  | trans {S T : Shape} {t u w : Tm C pair S T} : Eqv t u → Eqv u w → Eqv t w
  | comp {R S T : Shape} {t t' : Tm C pair R S} {u u' : Tm C pair S T} :
      Eqv t t' → Eqv u u' → Eqv (.comp t u) (.comp t' u')
  | copair (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
      {t t' : Tm C pair S T} {u u' : Tm C pair (Shape.globe h) T} :
      Eqv t t' → Eqv u u' → Eqv (.copair S b h hl hr t u) (.copair S b h hl hr t' u')
  | id_comp {S T : Shape} (t : Tm C pair S T) : Eqv (.comp (.old (C.id S)) t) t
  | comp_id {S T : Shape} (t : Tm C pair S T) : Eqv (.comp t (.old (C.id T))) t
  | assoc {Q R S T : Shape} (t : Tm C pair Q R) (u : Tm C pair R S) (w : Tm C pair S T) :
      Eqv (.comp (.comp t u) w) (.comp t (.comp u w))
  | old_comp {R S T : Shape} (c : C.Hom R S) (d : C.Hom S T) :
      Eqv (.comp (.old c) (.old d)) (.old (C.comp c d))
  | fill_source (g : G) :
      Eqv (.comp (.old (C.base (Shape.source (pair g).n))) (.fill g)) (.old (pair g).source)
  | fill_target (g : G) :
      Eqv (.comp (.old (C.base (Shape.target (pair g).n))) (.fill g)) (.old (pair g).target)
  | inl_copair (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
      (t : Tm C pair S T) (u : Tm C pair (Shape.globe h) T) :
      Eqv (.comp (.old (C.base (S.seam hl))) t) (.comp (.old (C.base (Shape.face hr false))) u) →
      Eqv (.comp (.old (C.base (S.inl b h hl hr))) (.copair S b h hl hr t u)) t
  | inr_copair (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
      (t : Tm C pair S T) (u : Tm C pair (Shape.globe h) T) :
      Eqv (.comp (.old (C.base (S.seam hl))) t) (.comp (.old (C.base (Shape.face hr false))) u) →
      Eqv (.comp (.old (C.base (S.inr b h hl hr))) (.copair S b h hl hr t u)) u
  | eta (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
      (t : Tm C pair (S.attach b h hl hr) T) :
      Eqv t (.copair S b h hl hr (.comp (.old (C.base (S.inl b h hl hr))) t)
        (.comp (.old (C.base (S.inr b h hl hr))) t))

/-- Well-formed terms: every copairing is of arrows that agree on the seam. -/
inductive WF : {S T : Shape} → Tm C pair S T → Prop
  | old {S T : Shape} (c : C.Hom S T) : WF (.old c)
  | fill (g : G) : WF (.fill g)
  | comp {R S T : Shape} {t : Tm C pair R S} {u : Tm C pair S T} : WF t → WF u → WF (.comp t u)
  | copair (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
      {t : Tm C pair S T} {u : Tm C pair (Shape.globe h) T} : WF t → WF u →
      Eqv C pair (.comp (.old (C.base (S.seam hl))) t)
        (.comp (.old (C.base (Shape.face hr false))) u) →
      WF (.copair S b h hl hr t u)

theorem eqv_equivalence (S T : Shape) : Equivalence (Eqv C pair (S := S) (T := T)) :=
  ⟨Eqv.refl, Eqv.symm, Eqv.trans⟩

/-- The arrows of the free extension: classes of well-formed terms. -/
abbrev Hom (S T : Shape) : Type v :=
  Quot (fun x y : {t : Tm C pair S T // WF C pair t} => Eqv C pair x.val y.val)

variable {C pair}

/-- The class of a well-formed term. -/
def mk {S T : Shape} (t : Tm C pair S T) (ht : WF C pair t) : Hom C pair S T :=
  Quot.mk _ ⟨t, ht⟩

theorem mk_eq_mk {S T : Shape} {t t' : Tm C pair S T} {ht : WF C pair t} {ht' : WF C pair t'}
    (h : Eqv C pair t t') : mk t ht = mk t' ht' :=
  Quot.sound h

theorem eqv_of_mk_eq {S T : Shape} {t t' : Tm C pair S T} {ht : WF C pair t}
    {ht' : WF C pair t'} (h : mk t ht = mk t' ht') : Eqv C pair t t' :=
  (((eqv_equivalence C pair S T).comap Subtype.val).eqvGen_iff).1 (Quot.eqvGen_exact h)

/-- Composition of classes. -/
def compH {R S T : Shape} : Hom C pair R S → Hom C pair S T → Hom C pair R T :=
  Quot.map₂ (fun x y => ⟨.comp x.val y.val, .comp x.property y.property⟩)
    (fun _ _ _ h => Eqv.comp (Eqv.refl _) h) (fun _ _ _ h => Eqv.comp h (Eqv.refl _))

theorem compH_mk {R S T : Shape} (t : Tm C pair R S) (u : Tm C pair S T) (ht : WF C pair t)
    (hu : WF C pair u) : compH (mk t ht) (mk u hu) = mk (.comp t u) (.comp ht hu) := rfl

variable (C pair)

theorem old_congr {S T : Shape} {c c' : C.Hom S T} (h : c = c') :
    mk (C := C) (pair := pair) (.old c) (.old c) = mk (.old c') (.old c') := by
  subst h
  rfl

/-- The theory data of the free extension. -/
abbrev theoryData : TheoryData.{v} where
  Hom := Hom C pair
  id S := mk (.old (C.id S)) (.old _)
  comp := compH
  id_comp q := by
    induction q using Quot.ind with | mk x => exact Quot.sound (Eqv.id_comp x.val)
  comp_id q := by
    induction q using Quot.ind with | mk x => exact Quot.sound (Eqv.comp_id x.val)
  assoc q r s := by
    induction q using Quot.ind with | mk x =>
    induction r using Quot.ind with | mk y =>
    induction s using Quot.ind with | mk z =>
    exact Quot.sound (Eqv.assoc x.val y.val z.val)
  base f := mk (.old (C.base f)) (.old _)
  base_id S := old_congr C pair (C.base_id S)
  base_comp f g := (old_congr C pair (C.base_comp f g)).trans
    (mk_eq_mk (Eqv.symm (Eqv.old_comp _ _)))

theorem theoryData_base_comp {S T U : Shape} (f : S ⟶ T) (q : Hom C pair T U) :
    (theoryData C pair).comp ((theoryData C pair).base f) q =
      compH (mk (.old (C.base f)) (.old _)) q := rfl

theorem eqv_out_agree (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    (x : Hom C pair S T) (y : Hom C pair (Shape.globe h) T)
    (w : compH (mk (.old (C.base (S.seam hl))) (.old _)) x =
      compH (mk (.old (C.base (Shape.face hr false))) (.old _)) y) :
    Eqv C pair (.comp (.old (C.base (S.seam hl))) x.out.val)
      (.comp (.old (C.base (Shape.face hr false))) y.out.val) := by
  refine eqv_of_mk_eq (ht := .comp (.old _) x.out.property) (ht' := .comp (.old _) y.out.property)
    ?_
  have w' := w
  rw [← Quot.out_eq x, ← Quot.out_eq y] at w'
  exact w'

/-- The copairing of two classes that agree on the seam. -/
noncomputable def copairH (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    (x : Hom C pair S T) (y : Hom C pair (Shape.globe h) T)
    (w : compH (mk (.old (C.base (S.seam hl))) (.old _)) x =
      compH (mk (.old (C.base (Shape.face hr false))) (.old _)) y) :
    Hom C pair (S.attach b h hl hr) T :=
  mk (.copair S b h hl hr x.out.val y.out.val)
    (.copair S b h hl hr x.out.property y.out.property (eqv_out_agree C pair S b h hl hr x y w))

theorem sums : (theoryData C pair).PreservesGlobularSums := by
  intro S b h hl hr
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk ?_ ?_ ?_ ?_ ?_)
  · change mk (.comp (.old _) (.old _)) (.comp (.old _) (.old _)) =
      mk (.comp (.old _) (.old _)) (.comp (.old _) (.old _))
    exact (mk_eq_mk (Eqv.old_comp _ _)).trans ((old_congr C pair
      (by exact (C.sums S b h hl hr).w)).trans (mk_eq_mk (Eqv.old_comp _ _)).symm)
  · exact fun s => copairH C pair S b h hl hr s.inl s.inr s.condition
  · intro s
    exact (mk_eq_mk (Eqv.inl_copair _ _ _ _ _ _ _
      (eqv_out_agree C pair S b h hl hr s.inl s.inr s.condition))).trans (Quot.out_eq s.inl)
  · intro s
    exact (mk_eq_mk (Eqv.inr_copair _ _ _ _ _ _ _
      (eqv_out_agree C pair S b h hl hr s.inl s.inr s.condition))).trans (Quot.out_eq s.inr)
  · intro s m h₀ h₁
    induction m using Quot.ind with | mk m =>
    change Quot.mk _ m = mk _ _
    have e₀ : Eqv C pair (.comp (.old (C.base (S.inl b h hl hr))) m.val) s.inl.out.val := by
      apply eqv_of_mk_eq (ht := .comp (.old _) m.property) (ht' := s.inl.out.property)
      exact h₀.trans (Quot.out_eq s.inl).symm
    have e₁ : Eqv C pair (.comp (.old (C.base (S.inr b h hl hr))) m.val) s.inr.out.val := by
      apply eqv_of_mk_eq (ht := .comp (.old _) m.property) (ht' := s.inr.out.property)
      exact h₁.trans (Quot.out_eq s.inr).symm
    exact Quot.sound (Eqv.trans (Eqv.eta S b h hl hr m.val) (Eqv.copair _ _ _ _ _ e₀ e₁))

/-- **The free extension** `C[h_G]` of `C` by fillers of the pairs `pair g`. -/
noncomputable abbrev freeExt : GlobularTheory.{v} where
  toTheoryData := theoryData C pair
  sums := sums C pair

/-- The morphism `C → C[h_G]`. -/
def step : GlobularTheory.Morphism C (freeExt C pair) where
  map c := mk (.old c) (.old c)
  map_id _ := rfl
  map_comp c d := (mk_eq_mk (Eqv.old_comp c d)).symm
  map_base _ := rfl

/-- The adjoined fillers. -/
def filler (g : G) : (freeExt C pair).Hom (Shape.globe ((pair g).n + 1)) (pair g).arity :=
  mk (.fill g) (.fill g)

theorem fills (g : G) : GlobularTheory.Fills (step C pair) (pair g) (filler C pair g) :=
  ⟨mk_eq_mk (Eqv.fill_source g), mk_eq_mk (Eqv.fill_target g)⟩

/-! ### Interpretation in a theory with chosen fillers -/

section Interp

variable {C pair} {E : GlobularTheory.{v}} (a : GlobularTheory.Morphism C E)
  (chosen : ∀ g, E.Hom (Shape.globe ((pair g).n + 1)) (pair g).arity)

/-- The map out of an attached shape in `E` with given restrictions. -/
noncomputable def descE (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    (x : E.Hom S T) (y : E.Hom (Shape.globe h) T)
    (w : E.comp (E.base (S.seam hl)) x = E.comp (E.base (Shape.face hr false)) y) :
    E.Hom (S.attach b h hl hr) T :=
  (E.sums S b h hl hr).desc (W := (⟨T⟩ : E.Obj)) x y w

theorem inl_descE (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    (x : E.Hom S T) (y : E.Hom (Shape.globe h) T)
    (w : E.comp (E.base (S.seam hl)) x = E.comp (E.base (Shape.face hr false)) y) :
    E.comp (E.base (S.inl b h hl hr)) (descE S b h hl hr x y w) = x :=
  (E.sums S b h hl hr).inl_desc (W := (⟨T⟩ : E.Obj)) x y w

theorem inr_descE (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    (x : E.Hom S T) (y : E.Hom (Shape.globe h) T)
    (w : E.comp (E.base (S.seam hl)) x = E.comp (E.base (Shape.face hr false)) y) :
    E.comp (E.base (S.inr b h hl hr)) (descE S b h hl hr x y w) = y :=
  (E.sums S b h hl hr).inr_desc (W := (⟨T⟩ : E.Obj)) x y w

theorem homE_ext (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    {k l : E.Hom (S.attach b h hl hr) T}
    (h₀ : E.comp (E.base (S.inl b h hl hr)) k = E.comp (E.base (S.inl b h hl hr)) l)
    (h₁ : E.comp (E.base (S.inr b h hl hr)) k = E.comp (E.base (S.inr b h hl hr)) l) : k = l :=
  (E.sums S b h hl hr).hom_ext (W := (⟨T⟩ : E.Obj)) h₀ h₁

theorem sums_w (E : GlobularTheory.{v}) (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) :
    E.comp (E.base (S.seam hl)) (E.base (S.inl b h hl hr)) =
      E.comp (E.base (Shape.face hr false)) (E.base (S.inr b h hl hr)) :=
  (E.sums S b h hl hr).w

/-- Composition of partial values. -/
def compOpt {R S T : Shape} (x : Option (E.Hom R S)) (y : Option (E.Hom S T)) :
    Option (E.Hom R T) :=
  x.bind fun x => y.map fun y => E.comp x y

open scoped Classical in
/-- Copairing of partial values. -/
noncomputable def copairOpt (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape} :
    Option (E.Hom S T) → Option (E.Hom (Shape.globe h) T) →
      Option (E.Hom (S.attach b h hl hr) T)
  | some x, some y =>
    if w : E.comp (E.base (S.seam hl)) x = E.comp (E.base (Shape.face hr false)) y then
      some (descE S b h hl hr x y w) else none
  | _, _ => none

/-- The partial interpretation of raw terms in `E`. -/
noncomputable def interp : {S T : Shape} → Tm C pair S T → Option (E.Hom S T)
  | _, _, .old c => some (a.map c)
  | _, _, .fill g => some (chosen g)
  | _, _, .comp t u => compOpt (interp t) (interp u)
  | _, _, .copair S b h hl hr t u => copairOpt S b h hl hr (interp t) (interp u)

variable {a chosen}

theorem compOpt_some {R S T : Shape} (x : E.Hom R S) (y : E.Hom S T) :
    compOpt (some x) (some y) = some (E.comp x y) := rfl

theorem compOpt_none_left {R S T : Shape} (y : Option (E.Hom S T)) :
    compOpt (none : Option (E.Hom R S)) y = none := rfl

theorem compOpt_none_right {R S T : Shape} (x : Option (E.Hom R S)) :
    compOpt x (none : Option (E.Hom S T)) = none := by
  cases x <;> rfl

theorem copairOpt_some (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    (x : E.Hom S T) (y : E.Hom (Shape.globe h) T)
    (w : E.comp (E.base (S.seam hl)) x = E.comp (E.base (Shape.face hr false)) y) :
    copairOpt S b h hl hr (some x) (some y) = some (descE S b h hl hr x y w) := by
  simp only [copairOpt]
  split_ifs
  rfl

theorem copairOpt_none_left (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    (y : Option (E.Hom (Shape.globe h) T)) :
    copairOpt S b h hl hr (none : Option (E.Hom S T)) y = none := by
  cases y <;> rfl

theorem copairOpt_none_right (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    (x : Option (E.Hom S T)) :
    copairOpt S b h hl hr x (none : Option (E.Hom (Shape.globe h) T)) = none := by
  cases x <;> rfl

theorem interp_base {S T U : Shape} (f : S ⟶ T) (t : Tm C pair T U) :
    interp a chosen (.comp (.old (C.base f)) t) =
      compOpt (some (E.base f)) (interp a chosen t) := by
  simp only [interp, a.map_base]

/-- `Eqv` preserves the interpretation. -/
theorem interp_eqv (hch : ∀ g, GlobularTheory.Fills a (pair g) (chosen g)) {S T : Shape}
    {t t' : Tm C pair S T} (h : Eqv C pair t t') : interp a chosen t = interp a chosen t' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => simp only [interp, ih₁, ih₂]
  | copair _ _ _ _ _ _ _ ih₁ ih₂ => simp only [interp, ih₁, ih₂]
  | id_comp t =>
    simp only [interp, a.map_id]
    cases interp a chosen t with
    | none => rfl
    | some x => exact congrArg some (E.id_comp x)
  | comp_id t =>
    simp only [interp, a.map_id]
    cases interp a chosen t with
    | none => rfl
    | some x => exact congrArg some (E.comp_id x)
  | assoc t u w =>
    simp only [interp]
    cases interp a chosen t with
    | none => rfl
    | some x =>
      cases interp a chosen u with
      | none => simp only [compOpt_none_left, compOpt_none_right]
      | some y =>
        cases interp a chosen w with
        | none => simp only [compOpt_none_right]
        | some z => exact congrArg some (E.assoc x y z)
  | old_comp c d => simp only [interp, a.map_comp]; rfl
  | fill_source g =>
    simp only [interp, a.map_base]
    exact congrArg some (hch g).1
  | fill_target g =>
    simp only [interp, a.map_base]
    exact congrArg some (hch g).2
  | inl_copair S b h hl hr t u _ ih =>
    rw [interp_base, interp_base] at ih
    rw [interp_base]
    simp only [interp]
    cases ht : interp a chosen t with
    | none => simp only [copairOpt_none_left, compOpt_none_right]
    | some x =>
      cases hu : interp a chosen u with
      | none => rw [ht, hu] at ih; exact absurd ih (by simp [compOpt])
      | some y =>
        rw [ht, hu] at ih
        have w := Option.some_injective _ ih
        rw [copairOpt_some S b h hl hr x y w, compOpt_some, inl_descE]
  | inr_copair S b h hl hr t u _ ih =>
    rw [interp_base, interp_base] at ih
    rw [interp_base]
    simp only [interp]
    cases ht : interp a chosen t with
    | none => rw [ht] at ih; cases hu : interp a chosen u with
      | none => simp only [copairOpt_none_left, compOpt_none_right]
      | some y => rw [hu] at ih; exact absurd ih.symm (by simp [compOpt])
    | some x =>
      cases hu : interp a chosen u with
      | none => simp only [copairOpt_none_right, compOpt_none_right]
      | some y =>
        rw [ht, hu] at ih
        have w := Option.some_injective _ ih
        rw [copairOpt_some S b h hl hr x y w, compOpt_some, inr_descE]
  | eta S b h hl hr t =>
    simp only [interp]
    rw [a.map_base, a.map_base]
    cases ht : interp a chosen t with
    | none => simp only [compOpt_none_right, copairOpt_none_left]
    | some x =>
      have w : E.comp (E.base (S.seam hl)) (E.comp (E.base (S.inl b h hl hr)) x) =
          E.comp (E.base (Shape.face hr false)) (E.comp (E.base (S.inr b h hl hr)) x) := by
        rw [← E.assoc, ← E.assoc, sums_w]
      rw [compOpt_some, compOpt_some, copairOpt_some S b h hl hr _ _ w]
      exact congrArg some (homE_ext S b h hl hr (inl_descE S b h hl hr _ _ w).symm
        (inr_descE S b h hl hr _ _ w).symm)

/-- Every well-formed term has a value. -/
theorem interp_wf (hch : ∀ g, GlobularTheory.Fills a (pair g) (chosen g)) {S T : Shape}
    {t : Tm C pair S T} (ht : WF C pair t) : ∃ x, interp a chosen t = some x := by
  induction ht with
  | old c => exact ⟨_, rfl⟩
  | fill g => exact ⟨_, rfl⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨x, hx⟩ := ih₁
    obtain ⟨y, hy⟩ := ih₂
    exact ⟨E.comp x y, by simp only [interp, hx, hy, compOpt_some]⟩
  | copair S b h hl hr _ _ e ih₁ ih₂ =>
    obtain ⟨x, hx⟩ := ih₁
    obtain ⟨y, hy⟩ := ih₂
    have ie := interp_eqv hch e
    rw [interp_base, interp_base, hx, hy, compOpt_some, compOpt_some] at ie
    have w := Option.some_injective _ ie
    exact ⟨descE S b h hl hr x y w, by simp only [interp, hx, hy, copairOpt_some S b h hl hr x y w]⟩

variable (a chosen)

/-- The value of a class of well-formed terms. -/
noncomputable def liftMap (hch : ∀ g, GlobularTheory.Fills a (pair g) (chosen g)) {S T : Shape} :
    Hom C pair S T → E.Hom S T :=
  Quot.lift (fun x => Classical.choose (interp_wf hch x.property)) fun x y h =>
    Option.some_injective _ (by
      rw [← Classical.choose_spec (interp_wf hch x.property),
        ← Classical.choose_spec (interp_wf hch y.property),
        interp_eqv hch h])

variable {a chosen}

theorem liftMap_mk (hch : ∀ g, GlobularTheory.Fills a (pair g) (chosen g)) {S T : Shape}
    {t : Tm C pair S T} (ht : WF C pair t) {x : E.Hom S T} (hx : interp a chosen t = some x) :
    liftMap a chosen hch (mk t ht) = x :=
  Option.some_injective _ ((Classical.choose_spec (interp_wf hch ht)).symm.trans hx)

variable (a chosen)

/-- The morphism `C[h_G] → E` determined by `a` and the chosen fillers. -/
noncomputable def lift (hch : ∀ g, GlobularTheory.Fills a (pair g) (chosen g)) :
    GlobularTheory.Morphism (freeExt C pair) E where
  map := liftMap a chosen hch
  map_id S := liftMap_mk hch _ (by simp only [interp, a.map_id])
  map_comp q r := by
    induction q using Quot.ind with | mk x =>
    induction r using Quot.ind with | mk y =>
    obtain ⟨u, hu⟩ := interp_wf hch x.property
    obtain ⟨w, hw⟩ := interp_wf hch y.property
    change liftMap a chosen hch (mk _ (.comp x.property y.property)) =
      E.comp (liftMap a chosen hch (mk x.val x.property))
        (liftMap a chosen hch (mk y.val y.property))
    rw [liftMap_mk hch x.property hu, liftMap_mk hch y.property hw]
    exact liftMap_mk hch _ (by simp only [interp, hu, hw, compOpt_some])
  map_base f := liftMap_mk hch _ (by simp only [interp, a.map_base])

end Interp

theorem morphism_ext {D E : GlobularTheory.{v}} {m m' : GlobularTheory.Morphism D E}
    (h : ∀ {S T} (q : D.Hom S T), m.map q = m'.map q) : m = m' := by
  obtain ⟨map, map_id, map_comp, map_base⟩ := m
  obtain ⟨map', map_id', map_comp', map_base'⟩ := m'
  have e : @map = @map' := by
    funext S T q
    exact h q
  subst e
  rfl

/-- A morphism out of `C[h_G]` commutes with the copairing. -/
theorem map_copair {E : GlobularTheory.{v}} (m : GlobularTheory.Morphism (freeExt C pair) E)
    (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    {t : Tm C pair S T} {u : Tm C pair (Shape.globe h) T} (ht : WF C pair t) (hu : WF C pair u)
    (e : Eqv C pair (.comp (.old (C.base (S.seam hl))) t)
      (.comp (.old (C.base (Shape.face hr false))) u)) :
    E.comp (E.base (S.inl b h hl hr)) (m.map (mk _ (.copair S b h hl hr ht hu e))) =
        m.map (mk t ht) ∧
      E.comp (E.base (S.inr b h hl hr)) (m.map (mk _ (.copair S b h hl hr ht hu e))) =
        m.map (mk u hu) := by
  have hl₁ := m.map_comp ((freeExt C pair).base (S.inl b h hl hr))
    (mk _ (.copair S b h hl hr ht hu e))
  have hr₁ := m.map_comp ((freeExt C pair).base (S.inr b h hl hr))
    (mk _ (.copair S b h hl hr ht hu e))
  rw [m.map_base] at hl₁ hr₁
  exact ⟨hl₁.symm.trans (congrArg m.map (mk_eq_mk (Eqv.inl_copair S b h hl hr t u e))),
    hr₁.symm.trans (congrArg m.map (mk_eq_mk (Eqv.inr_copair S b h hl hr t u e)))⟩

/-- **`C[h_G]` is a free extension** in lean-pool's sense (`IsFreeExtension`), Ara 2.9. -/
theorem isFreeExtension :
    GlobularTheory.IsFreeExtension (step C pair) G pair (filler C pair) := by
  refine ⟨fills C pair, fun E a chosen hch => ⟨lift a chosen hch, ⟨?_, fun g => ?_⟩, ?_⟩⟩
  · exact morphism_ext fun c => liftMap_mk hch _ rfl
  · exact liftMap_mk hch _ rfl
  · rintro b' ⟨h₁, h₂⟩
    refine morphism_ext fun q => ?_
    induction q using Quot.ind with | mk x =>
    obtain ⟨t, ht⟩ := x
    change b'.map (mk t ht) = (lift a chosen hch).map (mk t ht)
    induction ht with
    | old c =>
      exact (congrArg (fun m : GlobularTheory.Morphism C E => m.map c) h₁).trans
        (liftMap_mk hch _ rfl).symm
    | fill g => exact (h₂ g).trans (liftMap_mk hch _ rfl).symm
    | comp ht hu ih₁ ih₂ =>
      have e₁ := b'.map_comp (mk _ ht) (mk _ hu)
      have e₂ := (lift a chosen hch).map_comp (mk _ ht) (mk _ hu)
      exact e₁.trans ((congrArg₂ E.comp ih₁ ih₂).trans e₂.symm)
    | copair S b h hl hr ht hu e ih₁ ih₂ =>
      obtain ⟨l₁, r₁⟩ := map_copair C pair b' S b h hl hr ht hu e
      obtain ⟨l₂, r₂⟩ := map_copair C pair (lift a chosen hch) S b h hl hr ht hu e
      exact homE_ext S b h hl hr (l₁.trans (ih₁.trans l₂.symm)) (r₁.trans (ih₂.trans r₂.symm))

end FreeExt

/-! ## The tower of the canonical coherator -/

/-- The stages of the canonical tower: `Θ₀`, then the free extension by all admissible pairs. -/
noncomputable def canonicalStage : ℕ → GlobularTheory.{v}
  | 0 => theta0
  | r + 1 => FreeExt.freeExt (canonicalStage r) (id : (canonicalStage r).AdmissiblePair → _)

/-- The steps of the canonical tower. -/
noncomputable def canonicalStep (r : ℕ) :
    GlobularTheory.Morphism (canonicalStage.{v} r) (canonicalStage (r + 1)) :=
  FreeExt.step (canonicalStage r) id

theorem canonicalStage_zero_initial (D : GlobularTheory.{v}) :
    Nonempty (Unique (GlobularTheory.Morphism (canonicalStage 0) D)) :=
  theta0_initial D

/-- Each step of the canonical tower is a free extension by fillers of all admissible pairs. -/
theorem canonicalStep_isFreeExtension (r : ℕ) :
    GlobularTheory.IsFreeExtension (canonicalStep.{v} r) (canonicalStage r).AdmissiblePair id
      (FreeExt.filler (canonicalStage r) id) :=
  FreeExt.isFreeExtension (canonicalStage r) id

end Literature.PursuingStacks.Coherators
