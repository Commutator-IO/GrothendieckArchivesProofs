/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_6Lieux
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.DeriveFintype
import Grothendieck.Attr

/-!
# Folder 156-6: the second corollary of page 62, models, and the statements left out

Answers to the review of chapter VI (`docs/geometrie-des-formes/review/chapter-6.md`) on the
ateliers of the second mouture (`Grothendieck.Folder156_6.Atelier`, numbering of this draft). The
numbers 6.x are those of `docs/geometrie-des-formes/chapter-6-ateliers.md`; 6.22 to 6.39 are the
labelled statements of the folder that the first inventory left out.

## Main results

* 6.10, p. 62, second corollary, « (1.58) si 𝔉 satisfait At 9 » « dans le cas des ateliers
  quelconques »: **false** (`Atelier.cor62Second_false`). The six-element atelier `Ex62`
  (`⊥`, `a`, `b`, `a ∨ b`, `x`, `y`; `x ≪ a`, `y ≪ b`, `x`, `y` refining `a ∨ b`, `x` and `y`
  not compatible) satisfies At 1 to At 9 (`Ex62.at8`, `Ex62.at9`), `a ∥ b`, `x ≪ a`, `y ≪ b`,
  but `x`, `y` are not disjoint. It fails Atens 2, At 10 and At 11, each of which, with At 9,
  restores (1.58) (`Atelier.disj_of_ll_of_atens2`, `Atelier.disj_of_ll`). The counterexample is
  the reviewer's, checked here by `decide`.
* A model of At 1 to At 13 in which `≪` is not `≤` (`Ex3.axiomsLieux`, `Ex3.ll_ne_le`): a
  multistrate `cell` refined by a single lieu `pt`, the two incompatible. It shows that the
  axioms of lieux can hold together with a non-trivial refinement; it is small, and not a
  geometric example.
* The Remarque of p. 44: an ordered set with At 1 to At 3 and `≪ := ≤` is an atelier
  (`Atelier.ofLe`). So the Propositions of p. 41 (6.5) and p. 59 (6.9), stated on the page for
  `(𝔉, ≤)` with At 1 to At 3 only, hold at that generality (`Atelier.speciousEquivOfLe`,
  `Atelier.disj_iff_strates_of_le`).
* 6.22, p. 22, Corollaire 1: on the strates of one figure, `≤` and `≪` agree
  (`Atelier.cor1_22`). 6.23, Corollaire 2: for `F ≬ G`, `F ≪ G` iff `F ≤ G` (`Atelier.cor2_22`).
  The page's proof (At 4, At 6).
* 6.24, p. 24, Corollaire 2: disjoint figures have disjoint multiombres, as set figures: their
  intersection is empty and both are closed in a common one (`Atelier.cor2_24`).
* 6.25, p. 26, Corollaire: least elements compose (`Atelier.cor_26`), from At 7, which the page
  introduces for this purpose (« il semble qu'il faille le prendre en axiome »).
* 6.28, p. 46, Corollaire: under At 8, `F` is a multistrate iff `multomb F` has a largest member
  (`Atelier.cor_46`).
* 6.29, p. 68, Corollaire (At 11'): under At 11, `X ≬ Y`, `X' ≪ X`, `Y' ≪ Y` and
  `X'|T = Y'|T` for `T = X ∩ Y` give `X' ≬ Y'` (`Atelier.cor_68`). His argument (p. 68, the
  NB): glue `X'|Z` and `Y'|Z` over the strates of `X ∨ Y`.
* 6.32 and 6.33, p. 76, the two « Cor. Main »: they hold under At 12, the axiom the page states
  next (`Atelier.corMain_76`, `Atelier.corMain_76_mult`), as p. 77 says; whether At 1 to At 11
  imply them, the page's question, is not settled here.
* 6.36, p. 85, Proposition: subdivision `F' ≼ F` (condition (i) of p. 83, `Atelier.Subdiv`) is
  an order (`Atelier.subdiv_refl`, `Atelier.subdiv_trans`, `Atelier.subdiv_antisymm`).
  6.37, p. 85, Proposition: `F' ≼ F` and `G ≤ F` give `F'|G ≼ G` (`Atelier.subdiv_restr`, under
  At 9 to At 11, At 13, by the Lemme of p. 82 as on the page). 6.38, pp. 85–86, Corollaire: for
  `F = Sup Fᵢ`, `F' ≼ F` iff every `F'|Fᵢ ≼ Fᵢ` (`Atelier.subdiv_iff_restr`).

## Not formalised here

The Corollaire 2 of p. 27 (its margin doubts it), the Corollaire 2 of p. 69 for infinite families
and the bijection (ii) of Cor. 3, p. 70, the Corollaires 1 and 2 of At 9_Σ (p. 78, the notion of
Σ-atelier), and the Corollaire 2 of p. 86, which the page turns into the axiom At 14.

## Where the two transcriptions differ

Book V scan 063 reads the second corollary of p. 62 as ours does: « si 𝔉 satisfait At 9 », after
« Dans le cas des ateliers quelconques ».

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VI, « Analysis situs (deuxième
  mouture) » (18–22 June 1986), Folder 156-6, pp. 22–27, 41, 44–46, 59–62, 68–70, 76–78, 85–86
  (reading `transcripts/156-6/156-6.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_6

namespace Atelier

/-! ## Deciding the axioms on a finite ordered set -/

/-- On a finite type, a statement about all parts is one about all finite parts. -/
theorem forall_set_iff {𝔉 : Type*} [Finite 𝔉] {P : Set 𝔉 → Prop} :
    (∀ S, P S) ↔ ∀ s : Finset 𝔉, P ↑s :=
  ⟨fun h s => h s, fun h S => by simpa using h (Set.toFinite S).toFinset⟩

section Finite

variable {𝔉 : Type*} [PartialOrder 𝔉]

theorem isLUB_iff' {S : Set 𝔉} {m : 𝔉} :
    IsLUB S m ↔ (∀ a, a ∈ S → a ≤ m) ∧ ∀ u, (∀ a, a ∈ S → a ≤ u) → m ≤ u := Iff.rfl

theorem isGLB_iff' {S : Set 𝔉} {m : 𝔉} :
    IsGLB S m ↔ (∀ a, a ∈ S → m ≤ a) ∧ ∀ u, (∀ a, a ∈ S → u ≤ a) → u ≤ m := Iff.rfl

theorem isLeast_iff' {S : Set 𝔉} {m : 𝔉} : IsLeast S m ↔ m ∈ S ∧ ∀ a, a ∈ S → m ≤ a := Iff.rfl

theorem bddAbove_iff' {S : Set 𝔉} : BddAbove S ↔ ∃ u, ∀ a, a ∈ S → a ≤ u := Iff.rfl

theorem compat_iff' {F G : 𝔉} : Compat F G ↔ ∃ u, F ≤ u ∧ G ≤ u :=
  ⟨le_of_compat, fun ⟨_, h1, h2⟩ => compat_of_le h1 h2⟩

theorem isRestr_iff {A : Atelier 𝔉} {F' G G' : 𝔉} :
    A.IsRestr F' G G' ↔ G' ≤ F' ∧ ∀ X, X ∈ depl G' ↔ X ∈ depl F' ∧ A.ll X G := by
  simp only [IsRestr, Set.ext_iff, Set.mem_ofPred_eq]

/-- `m` is the supremum of the finite family `s`, in decidable form. -/
def IsLUBF (s : Finset 𝔉) (m : 𝔉) : Prop := (∀ a ∈ s, a ≤ m) ∧ ∀ u, (∀ a ∈ s, a ≤ u) → m ≤ u

instance decIsLUBF [Fintype 𝔉] [DecidableLE 𝔉] (s : Finset 𝔉) (m : 𝔉) : Decidable (IsLUBF s m) :=
  inferInstanceAs (Decidable ((∀ a ∈ s, a ≤ m) ∧ ∀ u, (∀ a ∈ s, a ≤ u) → m ≤ u))

/-- On a finite type, being a multistrate is tested on finite families. -/
theorem isMult_iff_finset [Finite 𝔉] {X : 𝔉} :
    IsMult X ↔ ∀ (s : Finset 𝔉) (m : 𝔉), IsLUBF s m → X ≤ m → ∃ Y ∈ s, X ≤ Y := by
  rw [IsMult, forall_set_iff (P := fun S => ∀ s, IsLUB S s → X ≤ s → ∃ Y ∈ S, X ≤ Y)]
  simp only [isLUB_iff', IsLUBF, Finset.mem_coe]

instance decIsBot [Fintype 𝔉] [DecidableLE 𝔉] (x : 𝔉) : Decidable (IsBot x) :=
  inferInstanceAs (Decidable (∀ b, x ≤ b))

instance decCompat [Fintype 𝔉] [DecidableLE 𝔉] (F G : 𝔉) : Decidable (Compat F G) :=
  decidable_of_iff _ compat_iff'.symm

instance decDisj [Fintype 𝔉] [DecidableLE 𝔉] (F G : 𝔉) : Decidable (Disj F G) :=
  inferInstanceAs (Decidable (Compat F G ∧ ∀ H, H ≤ F → H ≤ G → IsBot H))

instance decMemDepl [DecidablePred (IsMult : 𝔉 → Prop)] [DecidableLE 𝔉] (X F : 𝔉) :
    Decidable (X ∈ depl F) :=
  decidable_of_iff _ mem_depl.symm

instance decIntLl [Fintype 𝔉] [DecidableEq 𝔉] [DecidablePred (IsMult : 𝔉 → Prop)]
    [DecidableLE 𝔉] {ll : 𝔉 → 𝔉 → Prop} [DecidableRel ll] (X Y : 𝔉) :
    Decidable (IntLl ll X Y) :=
  inferInstanceAs (Decidable (ll X Y ∧ ∀ Y', IsMult Y' → ll X Y' → Y' ≤ Y → Y' = Y))

variable [Fintype 𝔉] [DecidableEq 𝔉] [DecidablePred (IsMult : 𝔉 → Prop)] [DecidableLE 𝔉]
  {A : Atelier 𝔉} [DecidableRel A.ll]

instance decIsLieu (x : 𝔉) : Decidable (A.IsLieu x) :=
  inferInstanceAs (Decidable (¬ IsBot x ∧ ∀ G, A.ll G x → IsBot G ∨ G = x))

instance decIsRestr (F' G G' : 𝔉) : Decidable (A.IsRestr F' G G') :=
  decidable_of_iff _ isRestr_iff.symm

end Finite

/-- The second corollary of page 62 as written, « dans le cas des ateliers quelconques »: if the
atelier satisfies At 9, then (1.58) holds (`F ∥ G`, `F' ≪ F`, `G' ≪ G` give `F' ∥ G'`). -/
@[montpellier "156-6, 62"]
def Cor62Second {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉) : Prop :=
  A.At9 → ∀ F G F' G' : 𝔉, Disj F G → A.ll F' F → A.ll G' G → Disj F' G'

end Atelier

/-! ## 6.10: the second corollary of page 62 is false -/

open Atelier (IsMult depl Compat Disj IntLl forall_set_iff isMult_iff_finset bddAbove_iff'
  isLUB_iff' isLeast_iff' isGLB_iff' isRestr_iff)

/-- The six figures of the counterexample: the empty figure, two strates `a`, `b` and their union
`a ∨ b`, and two lieux `x`, `y`, interior to `a` and to `b`, not compatible with each other. -/
inductive Ex62
  /-- The empty figure. -/
  | bot
  /-- The first strate. -/
  | a
  /-- The second strate. -/
  | b
  /-- `a ∨ b`. -/
  | ab
  /-- The lieu interior to `a`. -/
  | x
  /-- The lieu interior to `b`. -/
  | y
  deriving DecidableEq, Fintype

namespace Ex62

/-- The order: `⊥` below everything, `a, b < a ∨ b`. -/
def le (p q : Ex62) : Prop := p = q ∨ p = bot ∨ (q = ab ∧ (p = a ∨ p = b))

instance : DecidableRel le := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem le_trans' : ∀ p q r : Ex62, le p q → le q r → le p r := by decide +kernel

theorem le_antisymm' : ∀ p q : Ex62, le p q → le q p → p = q := by decide +kernel

instance : PartialOrder Ex62 where
  le := le
  le_refl _ := Or.inl rfl
  le_trans := le_trans'
  le_antisymm := le_antisymm'

instance (p q : Ex62) : Decidable (p ≤ q) := inferInstanceAs (Decidable (le p q))

/-- The refinement: `≤`, and `x ≪ a`, `x ≪ a ∨ b`, `y ≪ b`, `y ≪ a ∨ b`. -/
def ll (p q : Ex62) : Prop := p ≤ q ∨ (p = x ∧ (q = a ∨ q = ab)) ∨ (p = y ∧ (q = b ∨ q = ab))

instance : DecidableRel ll := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem isMult_iff (p : Ex62) : IsMult p ↔ (p = a ∨ p = b ∨ p = x ∨ p = y) := by
  rw [isMult_iff_finset]
  revert p
  decide +kernel

instance : DecidablePred (IsMult : Ex62 → Prop) := fun p => decidable_of_iff _ (isMult_iff p).symm

/-- The atelier `Ex62` (At 1 to At 7). -/
def atelier : Atelier Ex62 where
  ll := ll
  ll_refl := by decide +kernel
  ll_trans := by decide +kernel
  ll_antisymm := by decide +kernel
  ll_of_le := by decide +kernel
  at1 := ⟨⟨bot⟩, (forall_set_iff (P := fun S => BddAbove S → ∃ s, IsLUB S s)).2 (by
    simp only [bddAbove_iff', isLUB_iff', Finset.mem_coe]
    decide +kernel)⟩
  at2 := by
    simp only [isLUB_iff']
    decide +kernel
  at3 := by decide +kernel
  at4 := by decide +kernel
  at5 := by
    simp only [isLeast_iff', Set.mem_ofPred_eq]
    decide +kernel
  at6 := by decide +kernel
  at7 := by decide +kernel

instance : DecidableRel atelier.ll := inferInstanceAs (DecidableRel ll)

theorem at8 : atelier.At8 := by
  unfold Atelier.At8
  decide +kernel

theorem at9 : atelier.At9 := by
  unfold Atelier.At9
  simp only [Atelier.mem_omb]
  decide +kernel

/-- (1.58) fails: `a ∥ b`, `x ≪ a`, `y ≪ b`, and `x`, `y` are not disjoint (not even
compatible). -/
theorem not_disj_of_ll :
    ¬ ∀ F G F' G' : Ex62, Disj F G → atelier.ll F' F → atelier.ll G' G → Disj F' G' :=
  fun h => absurd (h a b x y (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem not_at10 : ¬ atelier.At10 := by
  unfold Atelier.At10
  simp only [Atelier.mem_ombInt]
  decide +kernel

theorem not_atens2 : ¬ atelier.Atens2 := by
  unfold Atelier.Atens2
  decide +kernel

/-- At 11 fails too: it gives (1.58) (`Atelier.disj_of_ll`). -/
theorem not_at11 : ¬ atelier.At11 :=
  fun h => not_disj_of_ll fun _ _ _ _ hFG hF' hG' => Atelier.disj_of_ll h hFG hF' hG'

end Ex62

namespace Atelier

/-- **Page 62, second corollary** (6.10), **false**: the atelier `Ex62` satisfies At 1 to At 9
and not (1.58). With At 9 and Atens 2 (`disj_of_ll_of_atens2`), or with At 11 (`disj_of_ll`),
(1.58) holds. -/
theorem cor62Second_false : ¬ Ex62.atelier.Cor62Second :=
  fun h => Ex62.not_disj_of_ll (h Ex62.at9)

end Atelier

/-! ## A model of At 1 to At 13 with `≪ ≠ ≤` -/

/-- Three figures: the empty one, a lieu `x` and a multistrate `X` that `x` refines. -/
inductive Ex3
  /-- The empty figure. -/
  | bot
  /-- The lieu. -/
  | pt
  /-- The multistrate refined by the lieu. -/
  | cell
  deriving DecidableEq, Fintype

namespace Ex3

/-- The order: `⊥` below everything, nothing else. -/
def le (p q : Ex3) : Prop := p = q ∨ p = bot

instance : DecidableRel le := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem le_trans' : ∀ p q r : Ex3, le p q → le q r → le p r := by decide +kernel

theorem le_antisymm' : ∀ p q : Ex3, le p q → le q p → p = q := by decide +kernel

instance : PartialOrder Ex3 where
  le := le
  le_refl _ := Or.inl rfl
  le_trans := le_trans'
  le_antisymm := le_antisymm'

instance (p q : Ex3) : Decidable (p ≤ q) := inferInstanceAs (Decidable (le p q))

instance (p q : Ex3) : Decidable (p < q) := inferInstanceAs (Decidable (p ≤ q ∧ ¬ q ≤ p))

/-- The refinement: `≤` and `pt ≪ cell`. -/
def ll (p q : Ex3) : Prop := p ≤ q ∨ (p = pt ∧ q = cell)

instance : DecidableRel ll := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem isMult_iff (p : Ex3) : IsMult p ↔ (p = pt ∨ p = cell) := by
  rw [isMult_iff_finset]
  revert p
  decide +kernel

instance : DecidablePred (IsMult : Ex3 → Prop) := fun p => decidable_of_iff _ (isMult_iff p).symm

/-- The atelier `Ex3` (At 1 to At 7). -/
def atelier : Atelier Ex3 where
  ll := ll
  ll_refl := by decide +kernel
  ll_trans := by decide +kernel
  ll_antisymm := by decide +kernel
  ll_of_le := by decide +kernel
  at1 := ⟨⟨bot⟩, (forall_set_iff (P := fun S => BddAbove S → ∃ s, IsLUB S s)).2 (by
    simp only [bddAbove_iff', isLUB_iff', Finset.mem_coe]
    decide +kernel)⟩
  at2 := by
    simp only [isLUB_iff']
    decide +kernel
  at3 := by decide +kernel
  at4 := by decide +kernel
  at5 := by
    simp only [isLeast_iff', Set.mem_ofPred_eq]
    decide +kernel
  at6 := by decide +kernel
  at7 := by decide +kernel

instance : DecidableRel atelier.ll := inferInstanceAs (DecidableRel ll)

/-- The body of At 11 for `Ex3`, for one figure `F` and one family `R`. -/
def At11Body (F : Ex3) (R : Ex3 → Ex3) : Prop :=
  (∀ X ∈ depl F, atelier.ll (R X) X) →
    (∀ X ∈ depl F, ∀ Y ∈ depl F, Y < X → atelier.IsRestr (R X) Y (R Y)) →
      ∃ F', atelier.ll F' F ∧ ∀ X ∈ depl F, atelier.IsRestr F' X (R X)

instance (F : Ex3) (R : Ex3 → Ex3) : Decidable (At11Body F R) :=
  have : Decidable (∀ X ∈ depl F, atelier.ll (R X) X) := inferInstance
  have : Decidable (∀ X ∈ depl F, ∀ Y ∈ depl F, Y < X → atelier.IsRestr (R X) Y (R Y)) :=
    inferInstance
  have : Decidable (∃ F', atelier.ll F' F ∧ ∀ X ∈ depl F, atelier.IsRestr F' X (R X)) :=
    inferInstance
  inferInstanceAs (Decidable (_ → _ → _))

theorem at11Body : ∀ F R, At11Body F R := by decide +kernel

/-- `Ex3` satisfies At 8 to At 13. -/
theorem axiomsLieux : atelier.AxiomsLieux where
  at8 := by
    unfold Atelier.At8
    decide +kernel
  at9 := by
    unfold Atelier.At9
    simp only [Atelier.mem_omb]
    decide +kernel
  at10 := by
    unfold Atelier.At10
    simp only [Atelier.mem_ombInt]
    decide +kernel
  at11 := at11Body
  at12 := by
    unfold Atelier.At12
    simp only [isGLB_iff', Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    decide +kernel
  at13 := by
    unfold Atelier.At13
    simp only [Atelier.mem_omb]
    decide +kernel

/-- In `Ex3`, `≪` is not `≤`: `pt ≪ cell` but `pt ≰ cell`. -/
theorem ll_ne_le : atelier.ll pt cell ∧ ¬ pt ≤ cell := by decide +kernel

end Ex3

namespace Atelier

/-! ## The Remarque of page 44: `≪ := ≤` -/

section OfLe

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- **Remarque (page 44).** An ordered set with At 1 to At 3, with `≪ := ≤`, is an atelier:
At 4 to At 7 hold (`X ≪̊ Y` is then `X = Y` on multistrates). -/
@[montpellier "156-6, 44"]
def ofLe (h1 : Nonempty 𝔉 ∧ ∀ S : Set 𝔉, BddAbove S → ∃ s, IsLUB S s)
    (h2 : ∀ F : 𝔉, IsLUB (depl F) F)
    (h3 : ∀ F G : 𝔉, (∀ X ∈ depl F, ∀ Y ∈ depl G, Compat X Y) → Compat F G) : Atelier 𝔉 where
  ll := (· ≤ ·)
  ll_refl := le_refl
  ll_trans _ _ _ := le_trans
  ll_antisymm _ _ := le_antisymm
  ll_of_le _ _ h := h
  at1 := h1
  at2 := h2
  at3 := h3
  at4 F G := ⟨fun h X hX => ⟨X, depl_mono h hX, le_rfl⟩, fun h => (h2 G).2 fun X hX => by
    obtain ⟨Y, hY, hXY⟩ := h X hX
    exact hXY.trans (mem_depl.1 hY).2⟩
  at5 X F hX hXF := ⟨X, ⟨mem_depl.2 ⟨hX, hXF⟩, le_rfl⟩, fun _ hY => hY.2⟩
  at6 _ _ _ _ _ h := h
  at7 X Y Z hX _ _ hXY hYZ := by
    have e : X = Y := hXY.2 X hX le_rfl hXY.1
    exact e ▸ hYZ

/-- 6.9 at the page's generality (p. 59: « on n'y va pas utiliser ≪ »): for an ordered set
with At 1 to At 3, `F ∥ G` iff all their strates are pairwise disjoint. -/
theorem disj_iff_strates_of_le (h1 : Nonempty 𝔉 ∧ ∀ S : Set 𝔉, BddAbove S → ∃ s, IsLUB S s)
    (h2 : ∀ F : 𝔉, IsLUB (depl F) F)
    (h3 : ∀ F G : 𝔉, (∀ X ∈ depl F, ∀ Y ∈ depl G, Compat X Y) → Compat F G) {F G : 𝔉} :
    Disj F G ↔ ∀ X ∈ depl F, ∀ Y ∈ depl G, Disj X Y :=
  (ofLe h1 h2 h3).disj_iff_strates

/-- 6.5 at the page's generality (p. 41, « seulement de ≤ »): the bijection between specious
closed parts and closed parts of `𝓜`, for an ordered set with At 1 to At 3. -/
def speciousEquivOfLe (h1 : Nonempty 𝔉 ∧ ∀ S : Set 𝔉, BddAbove S → ∃ s, IsLUB S s)
    (h2 : ∀ F : 𝔉, IsLUB (depl F) F)
    (h3 : ∀ F G : 𝔉, (∀ X ∈ depl F, ∀ Y ∈ depl G, Compat X Y) → Compat F G) :=
  (ofLe h1 h2 h3).speciousEquiv

end OfLe

/-! ## The labelled statements of pages 22–86 left out of the first inventory -/

section Statements

variable {𝔉 : Type*} [PartialOrder 𝔉] {A : Atelier 𝔉}

/-- **Page 22, Corollaire 1** (6.22): on the strates of one figure, `≤` and `≪` coincide
(At 6). -/
@[montpellier "156-6, 22"]
theorem cor1_22 {F X Y : 𝔉} (hX : X ∈ depl F) (hY : Y ∈ depl F) : A.ll X Y ↔ X ≤ Y :=
  ⟨A.at6 X Y (mem_depl.1 hX).1 (mem_depl.1 hY).1
    (compat_of_le (mem_depl.1 hX).2 (mem_depl.1 hY).2), A.ll_of_le X Y⟩

/-- **Page 22, Corollaire 2** (6.23): for compatible figures, `F ≪ G` iff `F ≤ G`. The page's
proof: by At 4 reduce to strates, then At 6. -/
@[montpellier "156-6, 22"]
theorem cor2_22 {F G : 𝔉} (hFG : Compat F G) : A.ll F G ↔ F ≤ G := by
  refine ⟨fun h => (A.at2 F).2 fun X hX => ?_, A.ll_of_le F G⟩
  obtain ⟨H, hFH, hGH⟩ := le_of_compat hFG
  obtain ⟨Y, hY, hXY⟩ := (A.at4 G F).1 h X hX
  exact (A.at6 X Y (mem_depl.1 hX).1 (mem_depl.1 hY).1
    (compat_of_le ((mem_depl.1 hX).2.trans hFH) ((mem_depl.1 hY).2.trans hGH)) hXY).trans
    (mem_depl.1 hY).2

/-- **Page 24, Corollaire 2** (6.24): if `F ∥ G`, their multiombres are disjoint set figures:
no common strate, and both closed in the multiombre of `F ∨ G`. -/
@[montpellier "156-6, 24"]
theorem cor2_24 {F G : 𝔉} (hFG : Disj F G) :
    A.Multomb F ∩ A.Multomb G = ∅ ∧ ∃ H, SubFam (A.Multomb F) (A.Multomb H) ∧
      SubFam (A.Multomb G) (A.Multomb H) := by
  refine ⟨Set.eq_empty_iff_forall_notMem.2 ?_, ?_⟩
  · rintro _ ⟨⟨X, hX, rfl⟩, ⟨Y, hY, hXY⟩⟩
    have hXm := (mem_depl.1 hX).1
    have hYm := (mem_depl.1 hY).1
    have e : X = Y := A.ll_antisymm _ _ (A.ll_of_Omb_subset hXm hXY.ge)
      (A.ll_of_Omb_subset hYm hXY.le)
    subst e
    exact not_isMult_of_isBot (hFG.2 X (mem_depl.1 hX).2 (mem_depl.1 hY).2) hXm
  · obtain ⟨H, hH⟩ := A.at1.2 {F, G} hFG.1
    exact ⟨H, (A.multomb_sup hH).2⟩

/-- **Page 26, Corollaire** (6.25): for a multistrate `X ≪ G ≪ F`, if `X'` is the least element
of `G^X` and `X''` the least element of `F^{X'}`, then `X''` is the least element of `F^X`. The
page states it and then makes it an axiom, At 7 (p. 27), from which it follows. -/
@[montpellier "156-6, 26"]
theorem cor_26 {F G X X' X'' : 𝔉} (hX : IsMult X)
    (h' : IsLeast {Y | Y ∈ depl G ∧ A.ll X Y} X') (h'' : IsLeast {Y | Y ∈ depl F ∧ A.ll X' Y} X'') :
    IsLeast {Y | Y ∈ depl F ∧ A.ll X Y} X'' :=
  isLeast_of_intLl hX h''.1.1 (A.at7 X X' X'' hX (mem_depl.1 h'.1.1).1 (mem_depl.1 h''.1.1).1
    (intLl_of_isLeast h') (intLl_of_isLeast h''))

/-- **Page 46, Corollaire** (6.28): under At 8, `F` is elementary (a multistrate) iff
`multomb F` is, i.e. has a largest member. -/
@[montpellier "156-6, 46"]
theorem cor_46 (h8 : A.At8) {F : 𝔉} :
    IsMult F ↔ ∃ S ∈ A.multomb F, ∀ T ∈ A.multomb F, T ⊆ S := by
  constructor
  · intro hF
    refine ⟨A.omb F, ⟨F, mem_depl_self hF, rfl⟩, ?_⟩
    rintro _ ⟨Y, hY, rfl⟩ y hy
    exact ⟨hy.1, A.ll_of_ll_of_le hy.2 (mem_depl.1 hY).2⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, hmax⟩
    have hFX : F ≤ X := (A.at2 F).2 fun Y hY =>
      (le_iff_omb h8 hY hX).1.2 (hmax _ ⟨Y, hY, rfl⟩)
    have e : X = F := le_antisymm (mem_depl.1 hX).2 hFX
    exact e ▸ (mem_depl.1 hX).1

/-- The restriction of a refinement `X' ≪ X` to `X` is `X'` itself. -/
theorem isRestr_self {X X' : 𝔉} (h : A.ll X' X) : A.IsRestr X' X X' := by
  refine ⟨le_rfl, Set.ext fun Z => ⟨fun hZ => ⟨hZ, ?_⟩, fun hZ => hZ.1⟩⟩
  exact A.ll_trans _ _ _ (A.ll_of_le _ _ (mem_depl.1 hZ).2) h

/-- **Page 68, Corollaire (At 11')** (6.29): under At 11, for multistrates `X ≬ Y`, `X' ≪ X`,
`Y' ≪ Y` and `T = X ∩ Y`, if `X'|T = Y'|T` then `X' ≬ Y'`. His argument (the NB of p. 68):
the restrictions of `X'` and of `Y'` to the strates of `X ∨ Y` agree where both are defined,
and glue (At 11) into a refinement of `X ∨ Y` of which `X'` and `Y'` are sub-figures. -/
@[montpellier "156-6, 68"]
theorem cor_68 (h11 : A.At11) {X Y X' Y' T R : 𝔉} (hXm : IsMult X) (hYm : IsMult Y)
    (hXY : Compat X Y) (hT : IsGLB {X, Y} T) (hX' : A.ll X' X) (hY' : A.ll Y' Y)
    (hRX : A.IsRestr X' T R) (hRY : A.IsRestr Y' T R) : Compat X' Y' := by
  classical
  obtain ⟨F, hF⟩ := A.at1.2 {X, Y} hXY
  have hXF : X ≤ F := hF.1 (by simp)
  have hYF : Y ≤ F := hF.1 (by simp)
  obtain ⟨RX, hRXf⟩ := exists_restr_fun hX'
  obtain ⟨RY, hRYf⟩ := exists_restr_fun hY'
  set Rf : 𝔉 → 𝔉 := fun Z => if Z ≤ X then RX Z else RY Z with hRf
  have hdF : ∀ Z ∈ depl F, Z ≤ X ∨ Z ≤ Y := fun Z hZ => by
    obtain ⟨W, hW, hZW⟩ := (mem_depl.1 hZ).1 {X, Y} F hF (mem_depl.1 hZ).2
    rcases hW with rfl | hW
    · exact Or.inl hZW
    · exact Or.inr ((Set.mem_singleton_iff.1 hW) ▸ hZW)
  have hRfX : ∀ Z, Z ≤ X → A.IsRestr X' Z (Rf Z) := fun Z hZ => by
    simp only [hRf, ite_eq_left hZ]
    exact hRXf Z hZ
  have hRfY : ∀ Z, Z ≤ Y → A.IsRestr Y' Z (Rf Z) := fun Z hZ => by
    by_cases hZX : Z ≤ X
    · simp only [hRf, ite_eq_left hZX]
      have hZT : Z ≤ T := hT.2 (by
        rintro _ (rfl | hW)
        · exact hZX
        · exact (Set.mem_singleton_iff.1 hW) ▸ hZ)
      have hA := IsRestr.trans hRX (hRXf Z hZX) hZT
      have hB := IsRestr.trans hRY (hRYf Z hZ) hZT
      rw [hA.eq hB]
      exact hRYf Z hZ
    · simp only [hRf, ite_eq_right hZX]
      exact hRYf Z hZ
  obtain ⟨F', -, hF'⟩ := h11 F Rf (fun Z hZ => by
      rcases hdF Z hZ with h | h
      · exact (hRfX Z h).ll
      · exact (hRfY Z h).ll)
    (fun Z hZ W _ hWZ => by
      rcases hdF Z hZ with h | h
      · exact IsRestr.trans (hRfX Z h) (hRfX W (hWZ.le.trans h)) hWZ.le
      · exact IsRestr.trans (hRfY Z h) (hRfY W (hWZ.le.trans h)) hWZ.le)
  have hX'F' : X' ≤ F' := by
    have h := hF' X (mem_depl.2 ⟨hXm, hXF⟩)
    rw [(hRfX X le_rfl).eq (isRestr_self hX')] at h
    exact h.1
  have hY'F' : Y' ≤ F' := by
    have h := hF' Y (mem_depl.2 ⟨hYm, hYF⟩)
    rw [(hRfY Y le_rfl).eq (isRestr_self hY')] at h
    exact h.1
  exact compat_of_le hX'F' hY'F'

/-- **Page 76, Cor. Main** (6.32), for figures: for `G ≤ F`, `F' ≪ F` inducing `F'_G = F'|G`, and
a refinement `G' ≪ G` with `F'_G ≤ G'`, the figures `F'` and `G'` are compatible, and
`F' ∩ G' = F'_G`. The page asks whether it follows from the other axioms and posits At 12, which
implies it (p. 77); here under At 12, through the Proposition of p. 73 (`prop73`). -/
@[montpellier "156-6, 76"]
theorem corMain_76 (h12 : A.At12) {F G F' G' K : 𝔉} (hGF : G ≤ F) (hF' : A.ll F' F)
    (hG' : A.ll G' G) (hK : A.IsRestr F' G K) (hKG' : K ≤ G') :
    Compat F' G' ∧ IsGLB {F', G'} K := by
  have hglb : IsGLB {F, G} G := ⟨by
    rintro _ (rfl | hW)
    · exact hGF
    · exact (Set.mem_singleton_iff.1 hW) ▸ le_rfl, fun _ hu => hu (by simp)⟩
  refine ⟨(prop73 h12 (compat_of_le le_rfl hGF) hglb hF' hG' hK (isRestr_self hG')).2
    (compat_of_le hKG' le_rfl), ⟨?_, fun W hW => ?_⟩⟩
  · rintro _ (rfl | hW)
    · exact hK.1
    · exact (Set.mem_singleton_iff.1 hW) ▸ hKG'
  · have hWF' : W ≤ F' := hW (by simp)
    have hWG' : W ≤ G' := hW (by simp)
    refine A.le_iff_depl_subset.2 fun Z hZ => ?_
    rw [hK.2]
    exact ⟨depl_mono hWF' hZ,
      A.ll_trans _ _ _ (A.ll_of_le _ _ ((mem_depl.1 hZ).2.trans hWG')) hG'⟩

/-- **Page 76, Cor. Main** (6.33), for multistrates: for `Y ≤ X` in `𝓜`, `X' ≪ X`, `Y' ≪ Y`
(the page has `≪̊`; `≪` suffices) and `X'_Y = X'|Y`, if `X'_Y ≬ Y'` then `X' ≬ Y'`. Under At 12,
which the page states next and which implies it (p. 77). -/
@[montpellier "156-6, 76"]
theorem corMain_76_mult (h12 : A.At12) {X Y X' Y' K : 𝔉} (hXm : IsMult X) (hYm : IsMult Y)
    (hYX : Y ≤ X) (hX' : A.ll X' X) (hY' : A.ll Y' Y) (hK : A.IsRestr X' Y K)
    (hKY' : Compat K Y') : Compat X' Y' := by
  have hglb : IsGLB {X, Y} Y := ⟨by
    rintro _ (rfl | hW)
    · exact hYX
    · exact (Set.mem_singleton_iff.1 hW) ▸ le_rfl, fun _ hu => hu (by simp)⟩
  exact h12 X Y X' Y' Y K Y' hXm hYm hX' hY' (compat_of_le le_rfl hYX) hglb hK
    (isRestr_self hY') hKY'

variable (A) in
/-- Page 85, Définition: `F'` is a *subdivision* of `F`, `F' ≼ F`: `F' ≪ F` and condition (i)
of the Corollaire of p. 83 (every figure disjoint from `F'` is disjoint from `F`); under At 8 to
At 11 and At 13 it is equivalent to (ii) and (iii) there (`cor83`). -/
def Subdiv (F' F : 𝔉) : Prop := A.ll F' F ∧ ∀ G, Disj G F' → Disj G F

/-- **Page 85, Proposition** (6.36): `≼` is an order (reflexive, here). -/
@[montpellier "156-6, 85"]
theorem subdiv_refl (F : 𝔉) : A.Subdiv F F := ⟨A.ll_refl F, fun _ h => h⟩

/-- **Page 85, Proposition** (6.36): `≼` is transitive, by the page's argument. -/
@[montpellier "156-6, 85"]
theorem subdiv_trans {F F' F'' : 𝔉} (h₁ : A.Subdiv F'' F') (h₂ : A.Subdiv F' F) :
    A.Subdiv F'' F :=
  ⟨A.ll_trans _ _ _ h₁.1 h₂.1, fun G hG => h₂.2 G (h₁.2 G hG)⟩

/-- **Page 85, Proposition** (6.36): `≼` is antisymmetric, since `≪` is. -/
@[montpellier "156-6, 85"]
theorem subdiv_antisymm {F F' : 𝔉} (h₁ : A.Subdiv F' F) (h₂ : A.Subdiv F F') : F' = F :=
  A.ll_antisymm _ _ h₁.1 h₂.1

/-- **Page 85, second Proposition** (6.37): if `F' ≼ F` and `G ≤ F`, then `F'|G ≼ G` (At 9 to
At 11, At 13). The page's proof: a lieu of `G` disjoint from `F'|G` would be disjoint from `F'`
by the Lemme of p. 82. -/
@[montpellier "156-6, 85"]
theorem subdiv_restr (h9 : A.At9) (h10 : A.At10) (h11 : A.At11) (h13 : A.At13) {F F' G K : 𝔉}
    (hF' : A.Subdiv F' F) (hGF : G ≤ F) (hK : A.IsRestr F' G K) : A.Subdiv K G := by
  refine ⟨hK.ll, fun H hHK => ?_⟩
  by_contra hHG
  obtain ⟨z, hz, hzK⟩ := exists_lieu_disj h9 h10 h11 h13 hK.ll hHK hHG
  have hzF' : Disj z F' := (lemma82 h9 h10 h11 hF'.1 hGF hK hz.2).2 hzK
  exact hz.1.1 (isBot_of_ll_of_ll (hF'.2 z hzF') (A.ll_refl z) (A.ll_of_ll_of_le hz.2 hGF))

/-- **Pages 85–86, Corollaire** (6.38): for `F' ≪ F` with `F = Sup Fᵢ` (`Fᵢ ∈ S`) and
`F'ᵢ = F'|Fᵢ`, `F' ≼ F` iff `F'ᵢ ≼ Fᵢ` for every `i` (At 9 to At 11, At 13). The page's proof:
necessity by the Proposition, sufficiency by placing a lieu of `F` in some `Fᵢ` and the Lemme of
p. 82. -/
@[montpellier "156-6, 85–86"]
theorem subdiv_iff_restr (h9 : A.At9) (h10 : A.At10) (h11 : A.At11) (h13 : A.At13)
    {F F' : 𝔉} (hF' : A.ll F' F) {S : Set 𝔉} (hS : IsLUB S F) {R : 𝔉 → 𝔉}
    (hR : ∀ G ∈ S, A.IsRestr F' G (R G)) :
    A.Subdiv F' F ↔ ∀ G ∈ S, A.Subdiv (R G) G := by
  refine ⟨fun h G hG => subdiv_restr h9 h10 h11 h13 h (hS.1 hG) (hR G hG), fun h => ⟨hF',
    fun H hH => ?_⟩⟩
  by_contra hHF
  obtain ⟨z, hz, hzF'⟩ := exists_lieu_disj h9 h10 h11 h13 hF' hH hHF
  have hzm : IsMult z := A.isMult_of_isLieu hz.1
  obtain ⟨Y, hY, hzY⟩ := (A.at4 F z).1 hz.2 z (mem_depl_self hzm)
  obtain ⟨G, hG, hYG⟩ := (mem_depl.1 hY).1 S F hS (mem_depl.1 hY).2
  have hzG : A.ll z G := A.ll_of_ll_of_le hzY hYG
  have hzR : Disj z (R G) := (lemma82 h9 h10 h11 hF' (hS.1 hG) (hR G hG) hzG).1 hzF'
  exact hz.1.1 (isBot_of_ll_of_ll ((h G hG).2 z hzR) (A.ll_refl z) hzG)

end Statements

end Atelier

end Grothendieck.Folder156_6

