/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.PursuingStacks.FreeExtension

/-!
# A coherator exists: the canonical coherator

Step 5 of issue #412. We build the sequential colimit of a tower of globular theories (`Colim`),
prove that it is a colimit in lean-pool's sense, and apply it to the tower `canonicalStage` of
`FreeExtension.lean` (`Θ₀`, then the free extension by fillers of all admissible pairs at each
stage). The colimit `canonicalCoherator` has a `CellularPresentation` (`canonicalPresentation`)
and every admissible pair has a filler in it, because such a pair already lives at some stage
and is filled at the next one: it is a coherator in lean-pool's sense
(`canonicalCoherator_isCoherator`), Ara's canonical coherator (Ara 2013, 2.12). In particular the
quantification over coherators in lean-pool's elementary-expansion theorem, and in the
homotopy-hypothesis statement of `OpenProblems/HomotopyHypothesis.lean`, is not over an empty
type (`exists_isCoherator`).

**Construction of the colimit.** An arrow of `colim step` is a class of pairs `⟨r, x⟩` with `x` an
arrow of stage `r`, two pairs being identified when their images at some later stage agree
(`Rel`); `up` transports an arrow to a later stage. Composition goes to a common stage. The
attachment squares are pushouts because a cocone, and its commutativity, already live at some
stage, where the square is a pushout.
-/

@[expose] public section

namespace Literature.PursuingStacks.Coherators

open CategoryTheory CategoryTheory.Limits OAI.Grothendieck

universe v

namespace Colim

variable {stage : ℕ → GlobularTheory.{v}}
  (step : ∀ r, GlobularTheory.Morphism (stage r) (stage (r + 1)))

/-- The image at stage `n` of an arrow of stage `r ≤ n`. -/
def up {r n : ℕ} (h : r ≤ n) {S T : Shape} (x : (stage r).Hom S T) : (stage n).Hom S T :=
  Nat.leRecOn (motive := fun k => (stage k).Hom S T) h (fun {k} y => (step k).map y) x

variable {step}

theorem up_self {r : ℕ} (h : r ≤ r) {S T : Shape} (x : (stage r).Hom S T) : up step h x = x :=
  Nat.leRecOn_self (motive := fun k => (stage k).Hom S T) (next := fun {k} y => (step k).map y) x

theorem up_succ {r n : ℕ} (h : r ≤ n) (h' : r ≤ n + 1) {S T : Shape} (x : (stage r).Hom S T) :
    up step h' x = (step n).map (up step h x) :=
  Nat.leRecOn_succ (motive := fun k => (stage k).Hom S T)
    (next := fun {k} y => (step k).map y) h x

theorem up_trans {r m n : ℕ} (h : r ≤ m) (h' : m ≤ n) (h'' : r ≤ n) {S T : Shape}
    (x : (stage r).Hom S T) : up step h'' x = up step h' (up step h x) :=
  Nat.leRecOn_trans (motive := fun k => (stage k).Hom S T)
    (next := fun {k} y => (step k).map y) h h' x

theorem up_comp {r n : ℕ} (h : r ≤ n) {R S T : Shape} (x : (stage r).Hom R S)
    (y : (stage r).Hom S T) :
    up step h ((stage r).comp x y) = (stage n).comp (up step h x) (up step h y) := by
  induction n, h using Nat.le_induction with
  | base => rw [up_self, up_self, up_self]
  | succ n hn ih => rw [up_succ hn, up_succ hn, up_succ hn, ih, (step n).map_comp]

theorem up_base {r n : ℕ} (h : r ≤ n) {S T : Shape} (f : S ⟶ T) :
    up step h ((stage r).base f) = (stage n).base f := by
  induction n, h using Nat.le_induction with
  | base => rw [up_self]
  | succ n hn ih => rw [up_succ hn, ih, (step n).map_base]

theorem up_id {r n : ℕ} (h : r ≤ n) (S : Shape) : up step h ((stage r).id S) = (stage n).id S := by
  rw [← (stage r).base_id, up_base, (stage n).base_id]

theorem map_up {D : GlobularTheory.{v}} (a : ∀ r, GlobularTheory.Morphism (stage r) D)
    (ha : ∀ r, (step r).comp (a (r + 1)) = a r) {r n : ℕ} (h : r ≤ n) {S T : Shape}
    (x : (stage r).Hom S T) : (a n).map (up step h x) = (a r).map x := by
  induction n, h using Nat.le_induction with
  | base => rw [up_self]
  | succ n hn ih =>
    rw [up_succ hn, ← ih, ← ha n]
    rfl

variable (step)

/-- Two arrows of the tower are identified when their images at some stage agree. -/
def Rel (S T : Shape) (p q : Σ r, (stage r).Hom S T) : Prop :=
  ∃ n, ∃ (hp : p.fst ≤ n) (hq : q.fst ≤ n), up step hp p.snd = up step hq q.snd

variable {step}

/-- Related arrows agree at every large enough stage. -/
theorem Rel.eventually {S T : Shape} {p q : Σ r, (stage r).Hom S T} (h : Rel step S T p q) :
    ∃ n, ∀ N (_ : n ≤ N) (hp : p.fst ≤ N) (hq : q.fst ≤ N),
      up step hp p.snd = up step hq q.snd := by
  obtain ⟨n, hp, hq, e⟩ := h
  refine ⟨n, fun N hN hp' hq' => ?_⟩
  rw [up_trans hp hN hp', up_trans hq hN hq', e]

theorem rel_of_eventually {S T : Shape} {p q : Σ r, (stage r).Hom S T} (n : ℕ)
    (h : ∀ N (_ : n ≤ N) (hp : p.fst ≤ N) (hq : q.fst ≤ N), up step hp p.snd = up step hq q.snd) :
    Rel step S T p q :=
  ⟨max n (max p.fst q.fst), le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_right _ _), h _ (le_max_left _ _) _ _⟩

theorem rel_equivalence (S T : Shape) : Equivalence (Rel step S T) where
  refl p := ⟨p.fst, le_rfl, le_rfl, rfl⟩
  symm := fun ⟨n, hp, hq, e⟩ => ⟨n, hq, hp, e.symm⟩
  trans := fun {_ q _} h h' => by
    obtain ⟨n, hn⟩ := h.eventually
    obtain ⟨m, hm⟩ := h'.eventually
    refine rel_of_eventually (max (max n m) q.fst) fun N hN hp hr => ?_
    have hq : q.fst ≤ N := le_of_max_le_right hN
    have hnm := le_of_max_le_left hN
    exact (hn N (le_of_max_le_left hnm) hp hq).trans (hm N (le_of_max_le_right hnm) hq hr)

variable (step)

/-- The setoid of arrows of the tower. -/
def setoid (S T : Shape) : Setoid (Σ r, (stage r).Hom S T) :=
  ⟨Rel step S T, rel_equivalence S T⟩

/-- The arrows of the colimit. -/
abbrev Hom (S T : Shape) : Type v := Quotient (setoid step S T)

variable {step}

/-- The class of an arrow of stage `r`. -/
def mk {r : ℕ} {S T : Shape} (x : (stage r).Hom S T) : Hom step S T :=
  Quotient.mk (setoid step S T) ⟨r, x⟩

theorem mk_up {r n : ℕ} (h : r ≤ n) {S T : Shape} (x : (stage r).Hom S T) :
    mk (up step h x) = mk (step := step) x :=
  Quotient.sound (s := setoid step S T) ⟨n, le_rfl, h, up_self _ _⟩

theorem mk_step {r : ℕ} {S T : Shape} (x : (stage r).Hom S T) :
    mk ((step r).map x) = mk (step := step) x := by
  rw [← mk_up (Nat.le_succ r) x, up_succ le_rfl, up_self]

theorem mk_eq_mk {r s : ℕ} {S T : Shape} {x : (stage r).Hom S T} {y : (stage s).Hom S T}
    (h : mk (step := step) x = mk y) :
    ∃ n, ∀ N (_ : n ≤ N) (hx : r ≤ N) (hy : s ≤ N), up step hx x = up step hy y :=
  Rel.eventually (Quotient.exact h)

theorem mk_out {S T : Shape} (q : Hom step S T) : mk (step := step) q.out.snd = q :=
  Quotient.out_eq q

variable (step) in
/-- Composition of arrows of the tower, at a common stage. -/
def compRep {R S T : Shape} (p : Σ r, (stage r).Hom R S) (q : Σ r, (stage r).Hom S T) :
    Σ r, (stage r).Hom R T :=
  ⟨max p.fst q.fst, (stage _).comp (up step (le_max_left _ _) p.snd)
    (up step (le_max_right _ _) q.snd)⟩

theorem compRep_rel {R S T : Shape} (p : Σ r, (stage r).Hom R S) (q : Σ r, (stage r).Hom S T)
    (N : ℕ) (hp : p.fst ≤ N) (hq : q.fst ≤ N) :
    Rel step R T (compRep step p q) ⟨N, (stage N).comp (up step hp p.snd) (up step hq q.snd)⟩ :=
  ⟨N, max_le hp hq, le_rfl, by
    change up step (max_le hp hq) ((stage (max p.fst q.fst)).comp _ _) =
      up step le_rfl ((stage N).comp _ _)
    rw [up_self, up_comp, ← up_trans (le_max_left _ _) (max_le hp hq) hp,
      ← up_trans (le_max_right _ _) (max_le hp hq) hq]⟩

theorem compRep_congr {R S T : Shape} {p p' : Σ r, (stage r).Hom R S}
    {q q' : Σ r, (stage r).Hom S T} (hp : Rel step R S p p') (hq : Rel step S T q q') :
    Rel step R T (compRep step p q) (compRep step p' q') := by
  obtain ⟨n, hn⟩ := hp.eventually
  obtain ⟨m, hm⟩ := hq.eventually
  have h1 : max n m ≤ max (max n m) (max (max p.fst q.fst) (max p'.fst q'.fst)) :=
    le_max_left _ _
  have h2 : max p.fst q.fst ≤ max (max n m) (max (max p.fst q.fst) (max p'.fst q'.fst)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : max p'.fst q'.fst ≤ max (max n m) (max (max p.fst q.fst) (max p'.fst q'.fst)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have r1 := compRep_rel (step := step) p q _ (le_of_max_le_left h2) (le_of_max_le_right h2)
  have r2 := compRep_rel (step := step) p' q' _ (le_of_max_le_left h3) (le_of_max_le_right h3)
  rw [← hn _ (le_of_max_le_left h1) (le_of_max_le_left h2) (le_of_max_le_left h3),
    ← hm _ (le_of_max_le_right h1) (le_of_max_le_right h2) (le_of_max_le_right h3)] at r2
  exact (rel_equivalence R T).trans r1 ((rel_equivalence R T).symm r2)

variable (step)

/-- Composition in the colimit. -/
def compH {R S T : Shape} : Hom step R S → Hom step S T → Hom step R T :=
  Quotient.map₂ (compRep step) fun _ _ hp _ _ hq => compRep_congr hp hq

variable {step}

theorem compH_mk {R S T : Shape} {r s : ℕ} (x : (stage r).Hom R S) (y : (stage s).Hom S T)
    (N : ℕ) (hx : r ≤ N) (hy : s ≤ N) :
    compH step (mk x) (mk y) = mk ((stage N).comp (up step hx x) (up step hy y)) :=
  Quotient.sound (s := setoid step R T) (compRep_rel ⟨r, x⟩ ⟨s, y⟩ N hx hy)

theorem compH_mk_same {R S T : Shape} {N : ℕ} (x : (stage N).Hom R S) (y : (stage N).Hom S T) :
    compH step (mk x) (mk y) = mk ((stage N).comp x y) := by
  rw [compH_mk x y N le_rfl le_rfl, up_self, up_self]

theorem mk_base {S T : Shape} (f : S ⟶ T) (N : ℕ) :
    mk (step := step) ((stage 0).base f) = mk ((stage N).base f) := by
  rw [← up_base (step := step) (Nat.zero_le N), mk_up]

theorem mk_id (S : Shape) (N : ℕ) :
    mk (step := step) ((stage 0).id S) = mk ((stage N).id S) := by
  rw [← up_id (step := step) (Nat.zero_le N), mk_up]

/-- Every arrow of the colimit lives at every large enough stage. -/
theorem exists_mk {S T : Shape} (q : Hom step S T) : ∃ r, ∃ x : (stage r).Hom S T, mk x = q :=
  ⟨_, _, mk_out q⟩

variable (step)

/-- The theory data of the colimit. -/
def theoryData : TheoryData.{v} where
  Hom := Hom step
  id S := mk ((stage 0).id S)
  comp := compH step
  id_comp q := by
    obtain ⟨r, x, rfl⟩ := exists_mk q
    rw [mk_id _ r, compH_mk_same, (stage r).id_comp]
  comp_id q := by
    obtain ⟨r, x, rfl⟩ := exists_mk q
    rw [mk_id _ r, compH_mk_same, (stage r).comp_id]
  assoc q₁ q₂ q₃ := by
    obtain ⟨r₁, x₁, rfl⟩ := exists_mk q₁
    obtain ⟨r₂, x₂, rfl⟩ := exists_mk q₂
    obtain ⟨r₃, x₃, rfl⟩ := exists_mk q₃
    let N := max r₁ (max r₂ r₃)
    have h₁ : r₁ ≤ N := le_max_left _ _
    have h₂ : r₂ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
    have h₃ : r₃ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [← mk_up h₁ x₁, ← mk_up h₂ x₂, ← mk_up h₃ x₃, compH_mk_same, compH_mk_same,
      compH_mk_same, compH_mk_same, (stage N).assoc]
  base f := mk ((stage 0).base f)
  base_id S := by rw [(stage 0).base_id]
  base_comp f g := by rw [compH_mk_same, (stage 0).base_comp]


variable {step}

theorem agree_eventually (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    (x : Hom step S T) (y : Hom step (Shape.globe h) T)
    (w : compH step (mk ((stage 0).base (S.seam hl))) x =
      compH step (mk ((stage 0).base (Shape.face hr false))) y) :
    ∃ n, ∀ N (_ : n ≤ N) (hx : x.out.fst ≤ N) (hy : y.out.fst ≤ N),
      (stage N).comp ((stage N).base (S.seam hl)) (up step hx x.out.snd) =
        (stage N).comp ((stage N).base (Shape.face hr false)) (up step hy y.out.snd) := by
  rw [← mk_out x, ← mk_out y, mk_base _ x.out.fst, mk_base _ y.out.fst, compH_mk_same,
    compH_mk_same] at w
  obtain ⟨n, hn⟩ := mk_eq_mk w
  refine ⟨n, fun N hN hx hy => ?_⟩
  have e := hn N hN hx hy
  rwa [up_comp, up_comp, up_base, up_base] at e

/-- The copairing at stage `N`, where the two parts agree on the seam. -/
noncomputable def descAt (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    (x : Hom step S T) (y : Hom step (Shape.globe h) T) (N : ℕ) (hx : x.out.fst ≤ N)
    (hy : y.out.fst ≤ N)
    (e : (stage N).comp ((stage N).base (S.seam hl)) (up step hx x.out.snd) =
      (stage N).comp ((stage N).base (Shape.face hr false)) (up step hy y.out.snd)) :
    Hom step (S.attach b h hl hr) T :=
  mk (FreeExt.descE (E := stage N) S b h hl hr _ _ e)

theorem descAt_spec (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    (x : Hom step S T) (y : Hom step (Shape.globe h) T) (N : ℕ) (hx : x.out.fst ≤ N)
    (hy : y.out.fst ≤ N)
    (e : (stage N).comp ((stage N).base (S.seam hl)) (up step hx x.out.snd) =
      (stage N).comp ((stage N).base (Shape.face hr false)) (up step hy y.out.snd)) :
    compH step (mk ((stage 0).base (S.inl b h hl hr))) (descAt S b h hl hr x y N hx hy e) = x ∧
      compH step (mk ((stage 0).base (S.inr b h hl hr))) (descAt S b h hl hr x y N hx hy e) =
        y := by
  constructor
  · rw [descAt, mk_base _ N, compH_mk_same, FreeExt.inl_descE, mk_up, mk_out]
  · rw [descAt, mk_base _ N, compH_mk_same, FreeExt.inr_descE, mk_up, mk_out]

theorem descAt_unique (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    (x : Hom step S T) (y : Hom step (Shape.globe h) T) (N : ℕ) (hx : x.out.fst ≤ N)
    (hy : y.out.fst ≤ N)
    (e : (stage N).comp ((stage N).base (S.seam hl)) (up step hx x.out.snd) =
      (stage N).comp ((stage N).base (Shape.face hr false)) (up step hy y.out.snd))
    (m : Hom step (S.attach b h hl hr) T)
    (h₀ : compH step (mk ((stage 0).base (S.inl b h hl hr))) m = x)
    (h₁ : compH step (mk ((stage 0).base (S.inr b h hl hr))) m = y) :
    m = descAt S b h hl hr x y N hx hy e := by
  obtain ⟨k, z, rfl⟩ := exists_mk m
  rw [mk_base _ k, compH_mk_same, ← mk_out x] at h₀
  rw [mk_base _ k, compH_mk_same, ← mk_out y] at h₁
  obtain ⟨n₀, hn₀⟩ := mk_eq_mk h₀
  obtain ⟨n₁, hn₁⟩ := mk_eq_mk h₁
  have hM₀ : n₀ ≤ max (max n₀ n₁) (max k N) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM₁ : n₁ ≤ max (max n₀ n₁) (max k N) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hkM : k ≤ max (max n₀ n₁) (max k N) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hNM : N ≤ max (max n₀ n₁) (max k N) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hxM := le_trans hx hNM
  have hyM := le_trans hy hNM
  rw [descAt, ← mk_up hkM z, ← mk_up hNM (FreeExt.descE _ _ _ _ _ _ _ e)]
  congr 1
  apply FreeExt.homE_ext S b h hl hr
  · have a₀ : (stage _).comp ((stage _).base (S.inl b h hl hr)) (up step hkM z) =
        up step hxM x.out.snd := by
      rw [← up_base hkM, ← up_comp]
      exact hn₀ _ hM₀ hkM hxM
    have b₀ : (stage _).comp ((stage _).base (S.inl b h hl hr))
        (up step hNM (FreeExt.descE _ _ _ _ _ _ _ e)) = up step hxM x.out.snd := by
      rw [← up_base hNM, ← up_comp, FreeExt.inl_descE, ← up_trans hx hNM hxM]
    exact a₀.trans b₀.symm
  · have a₁ : (stage _).comp ((stage _).base (S.inr b h hl hr)) (up step hkM z) =
        up step hyM y.out.snd := by
      rw [← up_base hkM, ← up_comp]
      exact hn₁ _ hM₁ hkM hyM
    have b₁ : (stage _).comp ((stage _).base (S.inr b h hl hr))
        (up step hNM (FreeExt.descE _ _ _ _ _ _ _ e)) = up step hyM y.out.snd := by
      rw [← up_base hNM, ← up_comp, FreeExt.inr_descE, ← up_trans hy hNM hyM]
    exact a₁.trans b₁.symm

/-- The copairing of a cocone of the colimit. -/
noncomputable def descRep (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) {T : Shape}
    (x : Hom step S T) (y : Hom step (Shape.globe h) T)
    (w : compH step (mk ((stage 0).base (S.seam hl))) x =
      compH step (mk ((stage 0).base (Shape.face hr false))) y) :
    Hom step (S.attach b h hl hr) T :=
  descAt S b h hl hr x y (max (agree_eventually S b h hl hr x y w).choose (max x.out.fst y.out.fst))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
    ((agree_eventually S b h hl hr x y w).choose_spec _ (le_max_left _ _) _ _)

variable (step)

theorem sums : (theoryData step).PreservesGlobularSums := by
  intro S b h hl hr
  have w0 : ∀ N, (stage N).comp ((stage N).base (S.seam hl)) ((stage N).base (S.inl b h hl hr)) =
      (stage N).comp ((stage N).base (Shape.face hr false))
        ((stage N).base (S.inr b h hl hr)) := fun N => FreeExt.sums_w (stage N) S b h hl hr
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk ?_ ?_ ?_ ?_ ?_)
  · change compH step (mk _) (mk _) = compH step (mk _) (mk _)
    exact (compH_mk_same _ _).trans ((congrArg (mk (step := step)) (w0 0)).trans
      (compH_mk_same _ _).symm)
  · intro s
    exact descRep S b h hl hr s.inl s.inr s.condition
  · intro s
    exact (descAt_spec S b h hl hr s.inl s.inr _ _ _ _).1
  · intro s
    exact (descAt_spec S b h hl hr s.inl s.inr _ _ _ _).2
  · intro s m h₀ h₁
    exact descAt_unique S b h hl hr s.inl s.inr _ _ _ _ m h₀ h₁

/-- **The colimit** of the tower. -/
noncomputable def colim : GlobularTheory.{v} where
  toTheoryData := theoryData step
  sums := sums step

/-- The inclusion of stage `r` into the colimit. -/
def inclusion (r : ℕ) : GlobularTheory.Morphism (stage r) (colim step) where
  map x := mk x
  map_id S := (mk_id S r).symm
  map_comp x y := (compH_mk_same x y).symm
  map_base f := (mk_base f r).symm

theorem compatible (r : ℕ) : (step r).comp (inclusion step (r + 1)) = inclusion step r :=
  FreeExt.morphism_ext fun x => mk_step x

variable {step}

/-- The map out of the colimit determined by a compatible family. -/
noncomputable def descMap {D : GlobularTheory.{v}} (a : ∀ r, GlobularTheory.Morphism (stage r) D)
    (ha : ∀ r, (step r).comp (a (r + 1)) = a r) {S T : Shape} : Hom step S T → D.Hom S T :=
  Quotient.lift (fun p => (a p.fst).map p.snd) fun _ _ ⟨_, hp, hq, e⟩ => by
    rw [← map_up a ha hp, e, map_up a ha hq]

theorem descMap_mk {D : GlobularTheory.{v}} (a : ∀ r, GlobularTheory.Morphism (stage r) D)
    (ha : ∀ r, (step r).comp (a (r + 1)) = a r) {r : ℕ} {S T : Shape} (x : (stage r).Hom S T) :
    descMap a ha (mk (step := step) x) = (a r).map x := rfl

/-- The morphism out of the colimit determined by a compatible family. -/
noncomputable def colimDesc {D : GlobularTheory.{v}}
    (a : ∀ r, GlobularTheory.Morphism (stage r) D) (ha : ∀ r, (step r).comp (a (r + 1)) = a r) :
    GlobularTheory.Morphism (colim step) D where
  map := descMap a ha
  map_id S := (a 0).map_id S
  map_comp q₁ q₂ := by
    obtain ⟨r, x, rfl⟩ := exists_mk q₁
    obtain ⟨s, y, rfl⟩ := exists_mk q₂
    rw [← mk_up (le_max_left r s) x, ← mk_up (le_max_right r s) y]
    change descMap a ha (compH step (mk _) (mk _)) = _
    rw [compH_mk_same, descMap_mk, descMap_mk, descMap_mk, (a _).map_comp]
  map_base f := (a 0).map_base f

variable (step)

/-- The colimit has the universal property of `lim C_n` among globular theories. -/
theorem isColimit (D : GlobularTheory.{v}) (a : ∀ r, GlobularTheory.Morphism (stage r) D)
    (ha : ∀ r, (step r).comp (a (r + 1)) = a r) :
    ∃! b : GlobularTheory.Morphism (colim step) D, ∀ r, (inclusion step r).comp b = a r := by
  refine ⟨colimDesc a ha, fun r => FreeExt.morphism_ext fun x => rfl, fun b hb => ?_⟩
  refine FreeExt.morphism_ext fun q => ?_
  obtain ⟨r, x, rfl⟩ := exists_mk q
  exact (congrArg (fun m : GlobularTheory.Morphism (stage r) D => m.map x) (hb r)).trans rfl

variable {step}

/-- A parallel pair of the colimit is parallel at some stage. -/
theorem parallel_eventually {n : ℕ} {A : Shape} {rx ry : ℕ}
    (x : (stage rx).Hom (Shape.globe n) A) (y : (stage ry).Hom (Shape.globe n) A)
    (h : (colim step).Parallel n (mk x) (mk y)) :
    ∃ N, ∃ (hx : rx ≤ N) (hy : ry ≤ N), (stage N).Parallel n (up step hx x) (up step hy y) := by
  cases n with
  | zero => exact ⟨max rx ry, le_max_left _ _, le_max_right _ _, trivial⟩
  | succ k =>
    obtain ⟨h₁, h₂⟩ := h
    have hx : rx ≤ max rx ry := le_max_left _ _
    have hy : ry ≤ max rx ry := le_max_right _ _
    have key : ∀ f : Shape.globe k ⟶ Shape.globe (k + 1),
        compH step (mk ((stage 0).base f)) (mk x) = compH step (mk ((stage 0).base f)) (mk y) →
        ∃ n, ∀ N (_ : n ≤ N) (hN : max rx ry ≤ N),
          (stage N).comp ((stage N).base f) (up step (le_trans hx hN) x) =
            (stage N).comp ((stage N).base f) (up step (le_trans hy hN) y) := by
      intro f e
      rw [← mk_up hx x, ← mk_up hy y, mk_base _ (max rx ry), compH_mk_same, compH_mk_same] at e
      obtain ⟨n, hn⟩ := mk_eq_mk e
      refine ⟨n, fun N hnN hN => ?_⟩
      have e' := hn N hnN hN hN
      rwa [up_comp, up_comp, up_base, ← up_trans hx hN (le_trans hx hN),
        ← up_trans hy hN (le_trans hy hN)] at e'
    obtain ⟨n₁, hn₁⟩ := key _ h₁
    obtain ⟨n₂, hn₂⟩ := key _ h₂
    have hM : max rx ry ≤ max (max n₁ n₂) (max rx ry) := le_max_right _ _
    exact ⟨_, le_trans hx hM, le_trans hy hM,
      hn₁ _ (le_trans (le_max_left _ _) (le_max_left _ _)) hM,
      hn₂ _ (le_trans (le_max_right _ _) (le_max_left _ _)) hM⟩

end Colim

/-! ## The canonical coherator -/

/-- **The canonical coherator** (Ara 2013, 2.12): the colimit of the canonical tower. -/
noncomputable def canonicalCoherator : GlobularTheory.{v} :=
  Colim.colim canonicalStep

/-- The canonical tower is a cellular presentation of the canonical coherator. -/
noncomputable def canonicalPresentation : canonicalCoherator.{v}.CellularPresentation where
  stage := canonicalStage
  initial := canonicalStage_zero_initial
  step := canonicalStep
  generators r := (canonicalStage r).AdmissiblePair
  pair _ := id
  filler r := FreeExt.filler (canonicalStage r) id
  free r := canonicalStep_isFreeExtension r
  inclusion := Colim.inclusion canonicalStep
  compatible := Colim.compatible canonicalStep
  colimit := Colim.isColimit canonicalStep

/-- Every admissible pair of the canonical coherator has a filler. -/
theorem canonicalCoherator_contractible (p : canonicalCoherator.{v}.AdmissiblePair) :
    ∃ z, GlobularTheory.Fills (GlobularTheory.Morphism.id _) p z := by
  obtain ⟨rx, x, hx⟩ := Colim.exists_mk p.source
  obtain ⟨ry, y, hy⟩ := Colim.exists_mk p.target
  have hp := p.parallel
  rw [← hx, ← hy] at hp
  obtain ⟨N, hxN, hyN, hpar⟩ := Colim.parallel_eventually x y hp
  let pN : (canonicalStage N).AdmissiblePair :=
    ⟨p.n, p.arity, p.height, Colim.up canonicalStep hxN x, Colim.up canonicalStep hyN y, hpar⟩
  have fl := FreeExt.fills (canonicalStage N) id pN
  let z : (canonicalStage (N + 1)).Hom (Shape.globe (p.n + 1)) p.arity :=
    FreeExt.filler (canonicalStage N) id pN
  refine ⟨Colim.mk (step := canonicalStep) z, ?_, ?_⟩
  · change Colim.compH canonicalStep (Colim.mk _) (Colim.mk z) = p.source
    rw [Colim.mk_base _ (N + 1)]
    exact (Colim.compH_mk_same _ z).trans ((congrArg (Colim.mk (step := canonicalStep)
      (r := N + 1)) fl.1).trans ((Colim.mk_step _).trans ((Colim.mk_up _ _).trans hx)))
  · change Colim.compH canonicalStep (Colim.mk _) (Colim.mk z) = p.target
    rw [Colim.mk_base _ (N + 1)]
    exact (Colim.compH_mk_same _ z).trans ((congrArg (Colim.mk (step := canonicalStep)
      (r := N + 1)) fl.2).trans ((Colim.mk_step _).trans ((Colim.mk_up _ _).trans hy)))

/-- **The canonical coherator is a coherator** in lean-pool's sense. -/
theorem canonicalCoherator_isCoherator : canonicalCoherator.{v}.IsCoherator :=
  ⟨⟨canonicalPresentation⟩, canonicalCoherator_contractible⟩

/-- Coherators exist, in every universe: lean-pool's statements quantified over coherators are
not about an empty type. -/
theorem exists_isCoherator : ∃ C : GlobularTheory.{v}, C.IsCoherator :=
  ⟨canonicalCoherator, canonicalCoherator_isCoherator⟩

end Literature.PursuingStacks.Coherators
