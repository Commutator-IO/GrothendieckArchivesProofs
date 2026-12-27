/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Grothendieck.Order.Folder156_Versions
public import Grothendieck.Order.Folder156_234
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.FinCases
public import Mathlib.Order.Bounds.OrderIso
import Grothendieck.Attr

/-!
# An outside note of 22 December 2026 on *Analysis situs*: the refinement (1.29), and ateliers
that do not come from a magasin

The source is a comment of 22 December 2026 on issue 1 of the repository
grothendieck-montpellier-archive, the edition of the second transcription (Book V)
(AI-produced; not checked by a human), read here
only as a paraphrase. It bears on folders 156-4 (pp. 73, 78, 80–82), 156-6 (pp. 13, 16–27) and
156-8 (pp. 17–20), and on two questions that the comparison of the four drafts
(`Grothendieck.Folder156_Versions`) left open. The models and proofs below are ours; the note
was used as a hint only.

**1. The refinement `G ≪ F ⟺ G ≤ F' ≼ F` of the first mouture** ((1.29), 156-6 p. 13; `Raff`,
156-4 p. 73), on an arbitrary contrée of the fifth start (`Depart5.Contree`, C 1 – C 8). Which of
the axioms At 4 – At 7 of the second mouture (156-6, `Folder156_6.Atelier`) does it satisfy?
At 4 (`⇒`) and At 5 were settled in `Folder156_Versions` (`at4_mp_raff`; At 5 is 4.16 b), false
in `TwoCells`). Here:
* `at6_raff`: **At 6 holds in every contrée**, by the Corollaire of pp. 80–82
  (`cor_p80_82`): a multistrate `X` below a common majorant `H` of `X` and `Y` is a stratum of
  `H`; refining `Y ≤ H`, it is a stratum of `Y`. No sup-primeness is needed.
* `nineFig_not_at7`: **At 7 fails**: `NineFig`, a contrée with sup-prime multistrates
  (`NineFig.contree`, `NineFig.supPrime`), has multistrates `X ≪̊ B ≪̊ Z` with `X` not interior
  to `Z`. It is `TwoCells` with one more figure `Z`, subdivided by `A ∪ B` and by `X`.
* `at7_raff_of_lemma2`: **At 7 holds once Lemme 2 of p. 78 holds** (`Lemma2P78`, which is false
  in general, `not_lemma2_p78`), with sup-prime multistrates: Lemme 1 of p. 77, Lemme 2, and
  the Proposition a) of pp. 78–79.
* `sixFig_not_at4_mpr`: **the converse of At 4 fails**: `SixFig`, a contrée with sup-prime
  multistrates, where a multistrate `Y` has two subdivisions `P`, `Q`; each stratum of `P ∨ Q`
  refines `Y`, and `P ∨ Q` does not.

**2. Not every atelier of 156-7 comes from a magasin.** 156-8 pp. 17–20 attaches to a magasin
its atelier of figures (`Folder156_Versions.figAtelier`) and, p. 19, considers ateliers inside
it. `compat_of_intLl_figAtelier` is a property of every atelier of figures: if `X ≪̊ X₀`,
`X₀ ≬ Y`, `X₀ ≠ Y`, and `X`, `Y` are minimal multistrates, then `X ≬ Y` (Proposition 2 of
156-8 p. 9 makes `X₀ |∘| Y`, Mag 3 carries it to `X |∘| Y`, and `X̃ ∪ Ỹ` is then a figure).
`threeStrata` is the atelier (At 0 – At 7, by `MLambdaOrd.atelier`) of three multistrates
`a ≬ b` and `c ≪̊ a`, `c` incompatible with `b`. `threeStrata_not_figAtelier`: it is isomorphic,
by an order isomorphism matching `≪`, to the atelier of figures of no magasin. The argument uses
only that compatible figures of the magasin have their union among the figures, so it applies
as well to the strict `𝓜`-ateliers of p. 18 (antifiltres containing the `X̃`); that extension is
checked by hand, not in Lean.

## Whether the outside note is confirmed

Its claims on these points (At 6 holds; At 7 fails, in a nine-figure model, and holds under
Lemme 2; the converse of At 4 fails, in a six-figure model; not every atelier comes from a
magasin, with three strata) agree with what is proved here. Its models were not available; the
ones here were found by a brute-force search and checked by `decide`.

## Not formalised

The note's criterion for an atelier to come from a magasin (only a necessary condition is proved
here), and its claim on reversing the two orders.

## References

* A. Grothendieck, folder 156-4, pp. 73, 77–82; folder 156-6, pp. 13, 16–27; folder 156-7,
  pp. 3–6, 42; folder 156-8, pp. 7–10, 17–20
-/

@[expose] public section

namespace Literature.GrothendieckMontpellierArchive2612Issue1

open Grothendieck
open Grothendieck.Folder156_6.Atelier (IsMult depl IntLl)
open Grothendieck.Folder156_Versions (irred_of_isMult isMult_of_irred isMult_iff_irred
  depl_eq_strates)

/-! ## 1. The refinement (1.29) on a contrée -/

section General

open Folder156_4.Depart5

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- **At 6 of 156-6 holds for (1.29) in every contrée**: compatible multistrates `X ≪ Y` have
`X ≤ Y`. By the Corollaire of pages 80–82. -/
@[montpellier "156-6, 13"]
theorem at6_raff (C : Contree 𝔉) {X Y : 𝔉} (hX : IsMult X)
    (hc : Folder156_6.Atelier.Compat X Y) (h : Raff C.sd X Y) : X ≤ Y := by
  obtain ⟨H, hH⟩ := hc
  have hXH : X ≤ H := hH (Set.mem_insert _ _)
  have hYH : Y ≤ H := hH (Set.mem_insert_of_mem _ rfl)
  exact (cor_p80_82 C.isOrder.1 C.c6b hYH ⟨irred_of_isMult hX, hXH⟩ h).2

/-- **At 7 of 156-6 holds for (1.29) in a contrée where Lemme 2 of page 78 holds**, with
sup-prime multistrates. For `X ≪̊ Y ≪̊ Z` and a multistrate `Z' ≤ Z` refined by `X`: take
`Y ≤ Φ ≼ Z` and `Φ'` induced by `Φ` on `Z'`; Lemme 1 (p. 77) gives `X ≪ Φ'`, Lemme 2 gives
`X ≪ Y ∧ Φ'`, the Proposition a) of p. 78 a stratum `W` of `Y ∧ Φ'` with `X ≪ W`, so `W = Y`;
then `Y ≤ Φ' ≼ Z'`, and `Z' = Z` because `Y ≪̊ Z`. -/
@[montpellier "156-6, 13"]
theorem at7_raff_of_lemma2 (C : Contree 𝔉) (hp : SupPrime 𝔉) (h2 : Lemma2P78 C.sd)
    {X Y Z : 𝔉} (hX : IsMult X) (hXY : IntLl (Raff C.sd) X Y) (hYZ : IntLl (Raff C.sd) Y Z) :
    IntLl (Raff C.sd) X Z := by
  refine ⟨raff_trans C.isOrder.2.1 C.c7₀ hXY.1 hYZ.1, fun Z' hZ' hXZ' hZ'Z => ?_⟩
  obtain ⟨Φ, hYΦ, hΦZ⟩ := hYZ.1
  obtain ⟨Φ', ⟨hΦ'Z', hΦ'Φ⟩, -⟩ := C.c6a Φ Z Z' hΦZ hZ'Z
  have hXΦ : Raff C.sd X Φ := raff_trans C.isOrder.2.1 C.c7₀ hXY.1 (raff_of_le C.isOrder.1 hYΦ)
  have hXΦ' : Raff C.sd X Φ' :=
    lemma1_p77 C.isOrder.2.1 C.c2 C.c6a C.c6b hΦZ hZ'Z hΦ'Z' hΦ'Φ hXΦ hXZ'
  obtain ⟨D, hD, -⟩ := prop_p56_b C.c1 (S := {Y, Φ'}) ⟨Y, Set.mem_insert _ _⟩
  have hXD : Raff C.sd X D := h2 Φ Y Φ' D hYΦ hΦ'Φ hD X hXY.1 hXΦ'
  obtain ⟨W, hW, hXW⟩ := prop_p78_a C.c2 C.c6c hp (irred_of_isMult hX) hXD
  have hDY : D ≤ Y := hD.1 (Set.mem_insert _ _)
  have hWY : W = Y := hXY.2 W (isMult_of_irred hp hW.1) hXW (hW.2.trans hDY)
  have hYΦ' : Y ≤ Φ' := hWY ▸ hW.2.trans (hD.1 (Set.mem_insert_of_mem _ rfl))
  exact hYZ.2 Z' hZ' ⟨Φ', hYΦ', hΦ'Z'⟩ hZ'Z

end General

/-- Six figures, closed parts of the points `a, b, c, e` (bits `0` to `3`),
ordered by `a < b`, `a < c`, `a < e`:
`0 = ∅`, `1 = {a}`, `2 = P = {a, b}`, `3 = Q = {a, c}`, `4 = P ∪ Q`, `5 = Y = {a, e}`. -/
def SixFig : Type := Fin 6

namespace SixFig

open Folder156_4.Depart5

instance : DecidableEq SixFig := inferInstanceAs (DecidableEq (Fin 6))
instance : Fintype SixFig := inferInstanceAs (Fintype (Fin 6))

/-- The index of a figure. -/
def toFin (i : SixFig) : Fin 6 := i

/-- The figure of an index. -/
def ofFin (i : Fin 6) : SixFig := i

/-- The points of each figure, as a bit mask. -/
def mask : Fin 6 → ℕ := ![0, 1, 3, 5, 7, 9]

/-- Inclusion of the point sets. -/
def le (i j : Fin 6) : Prop := mask i &&& mask j = mask i

instance (i j : Fin 6) : Decidable (le i j) := inferInstanceAs (Decidable (_ = _))

instance : PartialOrder SixFig where
  le := le
  le_refl := by
    change ∀ a : Fin 6, le a a
    decide
  le_trans := by
    change ∀ a b c : Fin 6, le a b → le b c → le a c
    decide
  le_antisymm := by
    change ∀ a b : Fin 6, le a b → le b a → a = b
    decide

instance : DecidableRel (α := SixFig) (· ≤ ·) :=
  fun (a b : Fin 6) => (inferInstance : Decidable (le a b))

instance : DecidableRel (α := SixFig) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

/-- The subdivisions: `P ≼ Y` and `Q ≼ Y`, two subdivisions of one multistrate. -/
def sd (i j : SixFig) : Prop :=
  i = j ∨ ((toFin i = 2 ∨ toFin i = 3) ∧ toFin j = 5)

instance : DecidableRel sd := fun i j => by unfold sd; infer_instance

instance (G F : SixFig) : Decidable (Raff sd G F) :=
  inferInstanceAs (Decidable (∃ _, _))

theorem irred_iff (X : SixFig) :
    Irred X ↔ toFin X ∈ ({1, 2, 3, 5} : Finset (Fin 6)) := by
  rw [irred_iff_not_isLUB_Iio]
  simp only [IsLUB, IsLeast, upperBounds, lowerBounds, Set.mem_ofPred_eq]
  revert X
  decide

theorem mem_strates (X F : SixFig) :
    X ∈ strates F ↔ toFin X ∈ ({1, 2, 3, 5} : Finset (Fin 6)) ∧ X ≤ F := by
  simp only [strates, Set.mem_ofPred_eq, irred_iff]

theorem strates_eq (F : SixFig) : strates F = ((Finset.univ.filter fun X : SixFig =>
    toFin X ∈ ({1, 2, 3, 5} : Finset (Fin 6)) ∧ X ≤ F : Finset SixFig) :
      Set SixFig) := by
  ext X
  simp [mem_strates]

theorem c1 : C1 SixFig :=
  c1_of_pair ⟨ofFin 0, by decide⟩ (by simp only [isLUB_pair_iff]; decide)

theorem c2 : C2 SixFig := by
  intro F
  rw [strates_eq, isLUB_coe_iff]
  revert F
  decide

theorem c3 : C3 SixFig := by
  intro F G h
  simp only [compat_iff, mem_strates] at h ⊢
  revert h
  revert F G
  decide

theorem one_le_of_irred : ∀ Z : SixFig, Irred Z → ofFin 1 ≤ Z := by
  intro Z hZ
  rw [irred_iff] at hZ
  revert Z
  decide

/-- C 4 is vacuous: every multistrate lies over the figure `1`, so `𝓜` is connected. -/
theorem c4 : C4 SixFig := by
  intro X Y hX hY h
  exfalso
  apply h
  have hA : Irred (ofFin 1 : SixFig) := (irred_iff _).2 (by decide)
  have k : ∀ Z : SixFig, Irred Z → SameComp Z (ofFin 1) := fun Z hZ =>
    Relation.EqvGen.rel _ _ ⟨hZ, hA, Or.inr (one_le_of_irred Z hZ)⟩
  exact Relation.EqvGen.trans _ _ _ (k X hX) (Relation.EqvGen.symm _ _ (k Y hY))

theorem isOrder : IsOrder sd := ⟨by decide, by decide, by decide⟩

/-- C 5 holds: two non-empty figures meet, so only the empty figure is disjoint from anything,
and a subdivision of a non-empty figure is non-empty. -/
theorem c5 : C5 sd := by
  simp only [C5, Disj, compat_iff]
  decide

theorem c6a : C6a sd := by
  simp only [C6a, ExistsUnique]
  decide

theorem c6b : C6b sd := by
  simp only [C6b, mem_strates]
  decide

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
theorem c6c_aux : ∀ F' F : SixFig, sd F' F → ∀ s : Finset SixFig, (∀ H ∈ s, H ≤ F) →
    ∀ G G' : SixFig, IsLUB (s : Set SixFig) G → sd G' G → G' ≤ F' →
      (∀ H', (∃ H ∈ s, sd H' H ∧ H' ≤ F') → H' ≤ G') ∧
        ∀ b, (∀ H', (∃ H ∈ s, sd H' H ∧ H' ≤ F') → H' ≤ b) → G' ≤ b := by
  simp only [isLUB_coe_iff]
  decide +kernel

theorem c6c : C6c sd := by
  intro F' F S G G' hF hS hG hG' hG'F
  obtain ⟨s, rfl⟩ : ∃ s : Finset SixFig, (s : Set SixFig) = S :=
    ⟨S.toFinite.toFinset, by simp⟩
  obtain ⟨h1, h2⟩ := c6c_aux F' F hF s (fun H hH => hS H hH) G G' hG hG' hG'F
  exact ⟨fun H' hH' => h1 H' hH', fun b hb => h2 b fun H' hH' => hb hH'⟩

theorem c7₀ : C7₀ sd := by
  simp only [C7₀]
  decide

/-- The first other choice of subdivision, where there is one. -/
def alt₁ (H : SixFig) : SixFig := ofFin ((![0, 1, 2, 3, 4, 2] : Fin 6 → Fin 6) (toFin H))

/-- The second other choice of subdivision, where there is one. -/
def alt₂ (H : SixFig) : SixFig := ofFin ((![0, 1, 2, 3, 4, 3] : Fin 6 → Fin 6) (toFin H))

theorem sd_iff (y H : SixFig) : sd y H ↔ y = H ∨ y = alt₁ H ∨ y = alt₂ H := by
  revert y H
  decide

theorem alt₁_eq : ∀ H : SixFig, toFin H ∉ ({5} : Finset (Fin 6)) → alt₁ H = H := by
  decide

theorem alt₂_eq : ∀ H : SixFig, toFin H ∉ ({5} : Finset (Fin 6)) → alt₂ H = H := by
  decide

/-- A choice of subdivisions: `alt₁` on `u`, `alt₂` on `v` off `u`, the identity elsewhere. -/
def gsub (u v : Finset (Fin 6)) (H : SixFig) : SixFig :=
  if toFin H ∈ u then alt₁ H else if toFin H ∈ v then alt₂ H else H

/-- The infimum of two figures, as a table. -/
def meet (H H' : SixFig) : SixFig :=
  ofFin ((![![0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 1, 1, 1],
    ![0, 1, 2, 1, 2, 1],
    ![0, 1, 1, 3, 3, 1],
    ![0, 1, 2, 3, 4, 1],
    ![0, 1, 1, 1, 1, 5]] :
    Fin 6 → Fin 6 → Fin 6) (toFin H) (toFin H'))

theorem isGLB_iff_meet (H H' K : SixFig) :
    IsGLB ({H, H'} : Set SixFig) K ↔ K = meet H H' := by
  rw [isGLB_pair_iff]
  revert H H' K
  decide

/-- C 8 at the figure `F` for the family of the figures `H` with `p H`, and the choices of
subdivisions `gsub u v`, with the infima given by `meet`. -/
def C8Core (F : SixFig) (p : SixFig → Bool) : Prop :=
  ((∀ H, p H → H ≤ F) ∧ ∀ b, (∀ H, p H → H ≤ b) → F ≤ b) →
    ∀ u ∈ (({5} : Finset (Fin 6)).filter fun H => ofFin H ≤ F).powerset,
    ∀ v ∈ (({5} : Finset (Fin 6)).filter fun H => ofFin H ≤ F).powerset,
      (∀ H H', p H → p H' → ∀ K', (sd K' (meet H H') ∧ K' ≤ gsub u v H) ↔
        (sd K' (meet H H') ∧ K' ≤ gsub u v H')) →
      ∃ F' : SixFig, ((∀ H, p H → gsub u v H ≤ F') ∧
        ∀ b, (∀ H, p H → gsub u v H ≤ b) → F' ≤ b) ∧ sd F' F

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_0 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
    C8Core (ofFin 0) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅] (toFin H) := by
  unfold C8Core
  decide +kernel

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_1 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
    C8Core (ofFin 1) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅] (toFin H) := by
  unfold C8Core
  intro b₀ b₁
  cases b₁ <;> revert b₀ <;> decide +kernel

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_2 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
    C8Core (ofFin 2) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅] (toFin H) := by
  unfold C8Core
  intro b₀ b₁ b₂
  cases b₁ <;> cases b₂ <;> revert b₀ <;> decide +kernel

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_3 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
    C8Core (ofFin 3) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅] (toFin H) := by
  unfold C8Core
  intro b₀ b₁ b₂ b₃
  cases b₁ <;> cases b₃ <;> revert b₀ b₂ <;> decide +kernel

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_4 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
    C8Core (ofFin 4) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅] (toFin H) := by
  unfold C8Core
  intro b₀ b₁ b₂ b₃ b₄
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> revert b₀ <;> decide +kernel

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_5 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
    C8Core (ofFin 5) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅] (toFin H) := by
  unfold C8Core
  intro b₀ b₁ b₂ b₃ b₄ b₅
  cases b₁ <;> cases b₅ <;> revert b₀ b₂ b₃ b₄ <;> decide +kernel

/-- The values of `q`, as a vector. -/
def qvec (q : SixFig → Bool) : Fin 6 → Bool :=
  ![q (ofFin 0),
    q (ofFin 1),
    q (ofFin 2),
    q (ofFin 3),
    q (ofFin 4),
    q (ofFin 5)]

theorem vec_eta (q : SixFig → Bool) : (fun H => qvec q (toFin H)) = q := by
  funext H
  have key : ∀ i : Fin 6, qvec q i = q (ofFin i) := by
    intro i
    fin_cases i <;> rfl
  exact key (toFin H)

theorem c8Core_all (F : SixFig) (q : SixFig → Bool) : C8Core F q := by
  rw [← vec_eta q]
  have key : ∀ i : Fin 6, ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
      C8Core (ofFin i) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅] (toFin H) := by
    intro i
    fin_cases i
    exacts [c8At_0, c8At_1, c8At_2, c8At_3, c8At_4, c8At_5]
  exact key (toFin F) (q (ofFin 0)) (q (ofFin 1)) (q (ofFin 2)) (q (ofFin 3)) (q (ofFin 4))
    (q (ofFin 5))

theorem c8 : C8 sd := by
  classical
  intro S sub F hF hsub hag
  let u : Finset (Fin 6) :=
    ({5} : Finset (Fin 6)).filter fun H => ofFin H ≤ F ∧
      sub (ofFin H) = alt₁ (ofFin H) ∧ sub (ofFin H) ≠ ofFin H
  let v : Finset (Fin 6) :=
    ({5} : Finset (Fin 6)).filter fun H => ofFin H ≤ F ∧
      sub (ofFin H) = alt₂ (ofFin H) ∧ sub (ofFin H) ≠ ofFin H
  have hg : ∀ H ∈ S, sub H = gsub u v H := by
    intro H hH
    unfold gsub
    split_ifs with hu hv
    · exact (Finset.mem_filter.1 hu).2.2.1
    · exact (Finset.mem_filter.1 hv).2.2.1
    · by_contra hne
      rcases (sd_iff _ _).1 (hsub H hH) with h | h | h
      · exact hne h
      · have hm : toFin H ∈ ({5} : Finset (Fin 6)) := by
          by_contra hm
          exact hne (h.trans (alt₁_eq H hm))
        exact hu (Finset.mem_filter.2 ⟨hm, hF.1 hH, h, hne⟩)
      · have hm : toFin H ∈ ({5} : Finset (Fin 6)) := by
          by_contra hm
          exact hne (h.trans (alt₂_eq H hm))
        exact hv (Finset.mem_filter.2 ⟨hm, hF.1 hH, h, hne⟩)
  have hu : u ∈ (({5} : Finset (Fin 6)).filter fun H => ofFin H ≤ F).powerset :=
    Finset.mem_powerset.2 fun H hH =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hH).1, (Finset.mem_filter.1 hH).2.1⟩
  have hv : v ∈ (({5} : Finset (Fin 6)).filter fun H => ofFin H ≤ F).powerset :=
    Finset.mem_powerset.2 fun H hH =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hH).1, (Finset.mem_filter.1 hH).2.1⟩
  obtain ⟨F', ⟨h1, h2⟩, hF'F⟩ := c8Core_all F (fun H => decide (H ∈ S))
    ⟨fun H hH => hF.1 (of_decide_eq_true hH),
      fun b hb => hF.2 fun H hH => hb H (decide_eq_true hH)⟩ u hu v hv
    (fun H H' hH hH' K' => by
      rw [← hg H (of_decide_eq_true hH), ← hg H' (of_decide_eq_true hH')]
      exact hag H (of_decide_eq_true hH) H' (of_decide_eq_true hH') _
        ((isGLB_iff_meet H H' _).2 rfl) K')
  refine ⟨F', ⟨?_, fun b hb => h2 b fun H hH => ?_⟩, hF'F⟩
  · rintro _ ⟨H, hH, rfl⟩
    rw [hg H hH]
    exact h1 H (decide_eq_true hH)
  · rw [← hg H (of_decide_eq_true hH)]
    exact hb (Set.mem_image_of_mem sub (of_decide_eq_true hH))

/-- `SixFig` is a contrée of the fifth start. -/
def contree : Contree SixFig where
  sd := sd
  isOrder := isOrder
  c1 := c1
  c2 := c2
  c3 := c3
  c4 := c4
  c5 := c5
  c6a := c6a
  c6b := c6b
  c6c := c6c
  c7₀ := c7₀
  c8₀ := c8₀_of_c6a c6a isOrder.1
  c8 := c8

theorem supPrime_aux : ∀ s : Finset SixFig, ∀ F : SixFig, IsLUB (s : Set SixFig) F →
    ∀ X : SixFig, toFin X ∈ ({1, 2, 3, 5} : Finset (Fin 6)) → X ≤ F →
      ∃ G ∈ s, X ≤ G := by
  simp only [isLUB_coe_iff]
  decide +kernel

/-- The multistrates of `SixFig` are sup-prime, so they are those of 156-6 as well. -/
theorem supPrime : SupPrime SixFig := by
  intro S F hF X hX
  obtain ⟨s, rfl⟩ : ∃ s : Finset SixFig, (s : Set SixFig) = S :=
    ⟨S.toFinite.toFinset, by simp⟩
  rw [mem_strates] at hX
  exact supPrime_aux s F hF X hX.1 hX.2

end SixFig

open SixFig Folder156_4.Depart5 in
/-- **The converse of At 4 fails for (1.29)**: in `SixFig`, every stratum of `P ∨ Q` refines a
stratum of `Y`, and `P ∨ Q` does not refine `Y`. -/
@[montpellier "156-6, 13"]
theorem sixFig_not_at4_mpr :
    ¬ ∀ F G : SixFig, (∀ X ∈ depl G, ∃ Y ∈ depl F, Raff sd X Y) → Raff sd G F := by
  intro h
  have h' := h (ofFin 5) (ofFin 4)
  simp only [depl_eq_strates supPrime, mem_strates] at h'
  revert h'
  decide

/-- Nine figures: those of `TwoCells` (points `a, d, p, q, d', x`, bits `0` to `5`) and `Z = ↓z`
for a new point `z > p` (bit `6`): `0 = ∅`, `1 = {a}`, `2 = D`, `3 = A`, `4 = B`, `5 = A ∪ B`,
`6 = P_D`, `7 = X`, `8 = Z = A ∪ {z}`. -/
def NineFig : Type := Fin 9

namespace NineFig

open Folder156_4.Depart5

instance : DecidableEq NineFig := inferInstanceAs (DecidableEq (Fin 9))
instance : Fintype NineFig := inferInstanceAs (Fintype (Fin 9))

/-- The index of a figure. -/
def toFin (i : NineFig) : Fin 9 := i

/-- The figure of an index. -/
def ofFin (i : Fin 9) : NineFig := i

/-- The points of each figure, as a bit mask. -/
def mask : Fin 9 → ℕ := ![0, 1, 3, 7, 11, 15, 17, 49, 71]

/-- Inclusion of the point sets. -/
def le (i j : Fin 9) : Prop := mask i &&& mask j = mask i

instance (i j : Fin 9) : Decidable (le i j) := inferInstanceAs (Decidable (_ = _))

instance : PartialOrder NineFig where
  le := le
  le_refl := by
    change ∀ a : Fin 9, le a a
    decide
  le_trans := by
    change ∀ a b c : Fin 9, le a b → le b c → le a c
    decide
  le_antisymm := by
    change ∀ a b : Fin 9, le a b → le b a → a = b
    decide

instance : DecidableRel (α := NineFig) (· ≤ ·) :=
  fun (a b : Fin 9) => (inferInstance : Decidable (le a b))

instance : DecidableRel (α := NineFig) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

/-- The subdivisions of `TwoCells` (`P_D ≼ D`, `X ≼ A, B, A ∪ B`), and `A ∪ B ≼ Z`, `X ≼ Z`. -/
def sd (i j : NineFig) : Prop :=
  i = j ∨ (toFin i = 6 ∧ toFin j = 2) ∨
    (toFin i = 7 ∧ (toFin j = 3 ∨ toFin j = 4 ∨ toFin j = 5 ∨ toFin j = 8)) ∨
    (toFin i = 5 ∧ toFin j = 8)

instance : DecidableRel sd := fun i j => by unfold sd; infer_instance

instance (G F : NineFig) : Decidable (Raff sd G F) :=
  inferInstanceAs (Decidable (∃ _, _))

theorem irred_iff (X : NineFig) :
    Irred X ↔ toFin X ∈ ({1, 2, 3, 4, 6, 7, 8} : Finset (Fin 9)) := by
  rw [irred_iff_not_isLUB_Iio]
  simp only [IsLUB, IsLeast, upperBounds, lowerBounds, Set.mem_ofPred_eq]
  revert X
  decide

theorem mem_strates (X F : NineFig) :
    X ∈ strates F ↔ toFin X ∈ ({1, 2, 3, 4, 6, 7, 8} : Finset (Fin 9)) ∧ X ≤ F := by
  simp only [strates, Set.mem_ofPred_eq, irred_iff]

theorem strates_eq (F : NineFig) : strates F = ((Finset.univ.filter fun X : NineFig =>
    toFin X ∈ ({1, 2, 3, 4, 6, 7, 8} : Finset (Fin 9)) ∧ X ≤ F : Finset NineFig) :
      Set NineFig) := by
  ext X
  simp [mem_strates]

theorem c1 : C1 NineFig :=
  c1_of_pair ⟨ofFin 0, by decide⟩ (by simp only [isLUB_pair_iff]; decide)

theorem c2 : C2 NineFig := by
  intro F
  rw [strates_eq, isLUB_coe_iff]
  revert F
  decide

theorem c3 : C3 NineFig := by
  intro F G h
  simp only [compat_iff, mem_strates] at h ⊢
  revert h
  revert F G
  decide

theorem one_le_of_irred : ∀ Z : NineFig, Irred Z → ofFin 1 ≤ Z := by
  intro Z hZ
  rw [irred_iff] at hZ
  revert Z
  decide

/-- C 4 is vacuous: every multistrate lies over the figure `1`, so `𝓜` is connected. -/
theorem c4 : C4 NineFig := by
  intro X Y hX hY h
  exfalso
  apply h
  have hA : Irred (ofFin 1 : NineFig) := (irred_iff _).2 (by decide)
  have k : ∀ Z : NineFig, Irred Z → SameComp Z (ofFin 1) := fun Z hZ =>
    Relation.EqvGen.rel _ _ ⟨hZ, hA, Or.inr (one_le_of_irred Z hZ)⟩
  exact Relation.EqvGen.trans _ _ _ (k X hX) (Relation.EqvGen.symm _ _ (k Y hY))

theorem isOrder : IsOrder sd := ⟨by decide, by decide, by decide⟩

/-- C 5 holds: two non-empty figures meet, so only the empty figure is disjoint from anything,
and a subdivision of a non-empty figure is non-empty. -/
theorem c5 : C5 sd := by
  simp only [C5, Disj, compat_iff]
  decide

theorem c6a : C6a sd := by
  simp only [C6a, ExistsUnique]
  decide

theorem c6b : C6b sd := by
  simp only [C6b, mem_strates]
  decide

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
theorem c6c_aux : ∀ F' F : NineFig, sd F' F → ∀ s : Finset NineFig, (∀ H ∈ s, H ≤ F) →
    ∀ G G' : NineFig, IsLUB (s : Set NineFig) G → sd G' G → G' ≤ F' →
      (∀ H', (∃ H ∈ s, sd H' H ∧ H' ≤ F') → H' ≤ G') ∧
        ∀ b, (∀ H', (∃ H ∈ s, sd H' H ∧ H' ≤ F') → H' ≤ b) → G' ≤ b := by
  simp only [isLUB_coe_iff]
  decide +kernel

theorem c6c : C6c sd := by
  intro F' F S G G' hF hS hG hG' hG'F
  obtain ⟨s, rfl⟩ : ∃ s : Finset NineFig, (s : Set NineFig) = S :=
    ⟨S.toFinite.toFinset, by simp⟩
  obtain ⟨h1, h2⟩ := c6c_aux F' F hF s (fun H hH => hS H hH) G G' hG hG' hG'F
  exact ⟨fun H' hH' => h1 H' hH', fun b hb => h2 b fun H' hH' => hb hH'⟩

theorem c7₀ : C7₀ sd := by
  simp only [C7₀]
  decide

/-- The first other choice of subdivision, where there is one. -/
def alt₁ (H : NineFig) : NineFig := ofFin ((![0, 1, 6, 7, 7, 7, 6, 7, 5] : Fin 9 → Fin 9) (toFin H))

/-- The second other choice of subdivision, where there is one. -/
def alt₂ (H : NineFig) : NineFig := ofFin ((![0, 1, 2, 3, 4, 5, 6, 7, 7] : Fin 9 → Fin 9) (toFin H))

theorem sd_iff (y H : NineFig) : sd y H ↔ y = H ∨ y = alt₁ H ∨ y = alt₂ H := by
  revert y H
  decide

theorem alt₁_eq : ∀ H : NineFig, toFin H ∉ ({2, 3, 4, 5, 8} : Finset (Fin 9)) → alt₁ H = H := by
  decide

theorem alt₂_eq : ∀ H : NineFig, toFin H ∉ ({8} : Finset (Fin 9)) → alt₂ H = H := by
  decide

/-- A choice of subdivisions: `alt₁` on `u`, `alt₂` on `v` off `u`, the identity elsewhere. -/
def gsub (u v : Finset (Fin 9)) (H : NineFig) : NineFig :=
  if toFin H ∈ u then alt₁ H else if toFin H ∈ v then alt₂ H else H

/-- The infimum of two figures, as a table. -/
def meet (H H' : NineFig) : NineFig :=
  ofFin ((![![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 1, 2, 2, 2, 2, 1, 1, 2],
    ![0, 1, 2, 3, 2, 3, 1, 1, 3],
    ![0, 1, 2, 2, 4, 4, 1, 1, 2],
    ![0, 1, 2, 3, 4, 5, 1, 1, 3],
    ![0, 1, 1, 1, 1, 1, 6, 6, 1],
    ![0, 1, 1, 1, 1, 1, 6, 7, 1],
    ![0, 1, 2, 3, 2, 3, 1, 1, 8]] :
    Fin 9 → Fin 9 → Fin 9) (toFin H) (toFin H'))

theorem isGLB_iff_meet (H H' K : NineFig) :
    IsGLB ({H, H'} : Set NineFig) K ↔ K = meet H H' := by
  rw [isGLB_pair_iff]
  revert H H' K
  decide

/-- C 8 at the figure `F` for the family of the figures `H` with `p H`, and the choices of
subdivisions `gsub u v`, with the infima given by `meet`. -/
def C8Core (F : NineFig) (p : NineFig → Bool) : Prop :=
  ((∀ H, p H → H ≤ F) ∧ ∀ b, (∀ H, p H → H ≤ b) → F ≤ b) →
    ∀ u ∈ (({2, 3, 4, 5, 8} : Finset (Fin 9)).filter fun H => ofFin H ≤ F).powerset,
    ∀ v ∈ (({8} : Finset (Fin 9)).filter fun H => ofFin H ≤ F).powerset,
      (∀ H H', p H → p H' → ∀ K', (sd K' (meet H H') ∧ K' ≤ gsub u v H) ↔
        (sd K' (meet H H') ∧ K' ≤ gsub u v H')) →
      ∃ F' : NineFig, ((∀ H, p H → gsub u v H ≤ F') ∧
        ∀ b, (∀ H, p H → gsub u v H ≤ b) → F' ≤ b) ∧ sd F' F

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_0 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool,
    C8Core (ofFin 0) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈] (toFin H) := by
  unfold C8Core
  decide +kernel

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_1 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool,
    C8Core (ofFin 1) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈] (toFin H) := by
  unfold C8Core
  intro b₀ b₁
  cases b₁ <;> revert b₀ <;> decide +kernel

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_2 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool,
    C8Core (ofFin 2) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈] (toFin H) := by
  unfold C8Core
  intro b₀ b₁ b₂
  cases b₁ <;> cases b₂ <;> revert b₀ <;> decide +kernel

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_3 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool,
    C8Core (ofFin 3) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈] (toFin H) := by
  unfold C8Core
  intro b₀ b₁ b₂ b₃
  cases b₁ <;> cases b₂ <;> cases b₃ <;> revert b₀ <;> decide +kernel

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_4 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool,
    C8Core (ofFin 4) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈] (toFin H) := by
  unfold C8Core
  intro b₀ b₁ b₂ b₃ b₄
  cases b₁ <;> cases b₂ <;> cases b₄ <;> revert b₀ b₃ <;> decide +kernel

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_5 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool,
    C8Core (ofFin 5) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈] (toFin H) := by
  unfold C8Core
  intro b₀ b₁ b₂ b₃ b₄ b₅
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> revert b₀ <;> decide +kernel

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_6 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool,
    C8Core (ofFin 6) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈] (toFin H) := by
  unfold C8Core
  intro b₀ b₁ b₂ b₃ b₄ b₅ b₆
  cases b₁ <;> cases b₆ <;> revert b₀ b₂ b₃ b₄ b₅ <;> decide +kernel

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_7 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool,
    C8Core (ofFin 7) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈] (toFin H) := by
  unfold C8Core
  intro b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇
  cases b₁ <;> cases b₆ <;> cases b₇ <;> revert b₀ b₂ b₃ b₄ b₅ <;> decide +kernel

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
-- The case split elaborates many finite goals, each checked by the kernel on its own.
theorem c8At_8 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool,
    C8Core (ofFin 8) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈] (toFin H) := by
  unfold C8Core
  intro b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₈ <;> revert b₀ b₄ b₅ b₆ b₇ <;> decide +kernel

/-- The values of `q`, as a vector. -/
def qvec (q : NineFig → Bool) : Fin 9 → Bool :=
  ![q (ofFin 0),
    q (ofFin 1),
    q (ofFin 2),
    q (ofFin 3),
    q (ofFin 4),
    q (ofFin 5),
    q (ofFin 6),
    q (ofFin 7),
    q (ofFin 8)]

theorem vec_eta (q : NineFig → Bool) : (fun H => qvec q (toFin H)) = q := by
  funext H
  have key : ∀ i : Fin 9, qvec q i = q (ofFin i) := by
    intro i
    fin_cases i <;> rfl
  exact key (toFin H)

theorem c8Core_all (F : NineFig) (q : NineFig → Bool) : C8Core F q := by
  rw [← vec_eta q]
  have key : ∀ i : Fin 9, ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool,
      C8Core (ofFin i) fun H => ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈] (toFin H) := by
    intro i
    fin_cases i
    exacts [c8At_0, c8At_1, c8At_2, c8At_3, c8At_4, c8At_5, c8At_6, c8At_7, c8At_8]
  exact key (toFin F) (q (ofFin 0)) (q (ofFin 1)) (q (ofFin 2)) (q (ofFin 3)) (q (ofFin 4))
    (q (ofFin 5)) (q (ofFin 6)) (q (ofFin 7)) (q (ofFin 8))

theorem c8 : C8 sd := by
  classical
  intro S sub F hF hsub hag
  let u : Finset (Fin 9) :=
    ({2, 3, 4, 5, 8} : Finset (Fin 9)).filter fun H => ofFin H ≤ F ∧
      sub (ofFin H) = alt₁ (ofFin H) ∧ sub (ofFin H) ≠ ofFin H
  let v : Finset (Fin 9) :=
    ({8} : Finset (Fin 9)).filter fun H => ofFin H ≤ F ∧
      sub (ofFin H) = alt₂ (ofFin H) ∧ sub (ofFin H) ≠ ofFin H
  have hg : ∀ H ∈ S, sub H = gsub u v H := by
    intro H hH
    unfold gsub
    split_ifs with hu hv
    · exact (Finset.mem_filter.1 hu).2.2.1
    · exact (Finset.mem_filter.1 hv).2.2.1
    · by_contra hne
      rcases (sd_iff _ _).1 (hsub H hH) with h | h | h
      · exact hne h
      · have hm : toFin H ∈ ({2, 3, 4, 5, 8} : Finset (Fin 9)) := by
          by_contra hm
          exact hne (h.trans (alt₁_eq H hm))
        exact hu (Finset.mem_filter.2 ⟨hm, hF.1 hH, h, hne⟩)
      · have hm : toFin H ∈ ({8} : Finset (Fin 9)) := by
          by_contra hm
          exact hne (h.trans (alt₂_eq H hm))
        exact hv (Finset.mem_filter.2 ⟨hm, hF.1 hH, h, hne⟩)
  have hu : u ∈ (({2, 3, 4, 5, 8} : Finset (Fin 9)).filter fun H => ofFin H ≤ F).powerset :=
    Finset.mem_powerset.2 fun H hH =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hH).1, (Finset.mem_filter.1 hH).2.1⟩
  have hv : v ∈ (({8} : Finset (Fin 9)).filter fun H => ofFin H ≤ F).powerset :=
    Finset.mem_powerset.2 fun H hH =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hH).1, (Finset.mem_filter.1 hH).2.1⟩
  obtain ⟨F', ⟨h1, h2⟩, hF'F⟩ := c8Core_all F (fun H => decide (H ∈ S))
    ⟨fun H hH => hF.1 (of_decide_eq_true hH),
      fun b hb => hF.2 fun H hH => hb H (decide_eq_true hH)⟩ u hu v hv
    (fun H H' hH hH' K' => by
      rw [← hg H (of_decide_eq_true hH), ← hg H' (of_decide_eq_true hH')]
      exact hag H (of_decide_eq_true hH) H' (of_decide_eq_true hH') _
        ((isGLB_iff_meet H H' _).2 rfl) K')
  refine ⟨F', ⟨?_, fun b hb => h2 b fun H hH => ?_⟩, hF'F⟩
  · rintro _ ⟨H, hH, rfl⟩
    rw [hg H hH]
    exact h1 H (decide_eq_true hH)
  · rw [← hg H (of_decide_eq_true hH)]
    exact hb (Set.mem_image_of_mem sub (of_decide_eq_true hH))

/-- `NineFig` is a contrée of the fifth start. -/
def contree : Contree NineFig where
  sd := sd
  isOrder := isOrder
  c1 := c1
  c2 := c2
  c3 := c3
  c4 := c4
  c5 := c5
  c6a := c6a
  c6b := c6b
  c6c := c6c
  c7₀ := c7₀
  c8₀ := c8₀_of_c6a c6a isOrder.1
  c8 := c8

theorem supPrime_aux : ∀ s : Finset NineFig, ∀ F : NineFig, IsLUB (s : Set NineFig) F →
    ∀ X : NineFig, toFin X ∈ ({1, 2, 3, 4, 6, 7, 8} : Finset (Fin 9)) → X ≤ F →
      ∃ G ∈ s, X ≤ G := by
  simp only [isLUB_coe_iff]
  decide +kernel

/-- The multistrates of `NineFig` are sup-prime, so they are those of 156-6 as well. -/
theorem supPrime : SupPrime NineFig := by
  intro S F hF X hX
  obtain ⟨s, rfl⟩ : ∃ s : Finset NineFig, (s : Set NineFig) = S :=
    ⟨S.toFinite.toFinset, by simp⟩
  rw [mem_strates] at hX
  exact supPrime_aux s F hF X hX.1 hX.2

end NineFig

open NineFig Folder156_4.Depart5 in
/-- **At 7 fails for (1.29)**: in `NineFig`, `X ≪̊ B ≪̊ Z` and `X ≪ A ≤ Z` with `A ≠ Z`, so
`X` is not an interior refinement of `Z`. -/
@[montpellier "156-6, 13"]
theorem nineFig_not_at7 : ¬ ∀ X Y Z : NineFig, IsMult X → IsMult Y → IsMult Z →
    IntLl (Raff sd) X Y → IntLl (Raff sd) Y Z → IntLl (Raff sd) X Z := by
  intro h
  have h' := h (ofFin 7) (ofFin 4) (ofFin 8)
  simp only [IntLl, isMult_iff_irred supPrime, irred_iff] at h'
  revert h'
  decide

/-! ## 2. An atelier that does not come from a magasin -/

section FromMagasin

open Folder156_6.Atelier (Compat)
open Folder156_8 (IsMagasin IntLe IsFigure)
open Folder156_Versions (figAtelier tildeF isMult_iff_tildeF isMult_tildeF tildeF_le_tildeF
  tildeF_injective intLl_tildeF compat_of_compat_tildeF mem_tildeF)

section Map

variable {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃o β)

include e in
theorem isMult_map {F : α} (hF : IsMult F) : IsMult (e F) := by
  intro S s hs hle
  obtain ⟨_, ⟨Y, hY, rfl⟩, hFY⟩ :=
    hF (e.symm '' S) (e.symm s) ((OrderIso.isLUB_image' e.symm).2 hs) (e.le_symm_apply.2 hle)
  exact ⟨Y, hY, e.le_symm_apply.1 hFY⟩

theorem compat_map {F G : α} (h : Compat F G) : Compat (e F) (e G) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨e H, ?_⟩
  rintro K (rfl | rfl)
  · exact e.monotone (hH (Set.mem_insert _ _))
  · exact e.monotone (hH (Set.mem_insert_of_mem _ rfl))

end Map

variable {M : Type*} {le ref dis : M → M → Prop}

/-- **A property of every atelier of figures of a magasin** (156-8, pp. 8, 17–18): if `X ≪̊ X₀`,
`X₀ ≬ Y`, `X₀ ≠ Y`, and `X`, `Y` have no multistrate below them but themselves, then `X ≬ Y`.
Proposition 2 (p. 9) gives `X₀ |∘| Y`, Mag 3 gives `X |∘| Y`, and `X̃ ∪ Ỹ` is a figure. -/
@[montpellier "156-8, 17–18"]
theorem compat_of_intLl_figAtelier (h : IsMagasin le ref dis)
    {X X₀ Y : Folder156_Versions.Fig le dis} (hX : IsMult X) (hX₀ : IsMult X₀) (hY : IsMult Y)
    (hXm : ∀ W, IsMult W → W ≤ X → W = X) (hYm : ∀ W, IsMult W → W ≤ Y → W = Y)
    (hXX₀ : IntLl (figAtelier h).ll X X₀) (hc : Compat X₀ Y) (hne : X₀ ≠ Y) : Compat X Y := by
  obtain ⟨a, -, rfl⟩ := (isMult_iff_tildeF h).1 hX
  obtain ⟨a₀, -, rfl⟩ := (isMult_iff_tildeF h).1 hX₀
  obtain ⟨b, -, rfl⟩ := (isMult_iff_tildeF h).1 hY
  have haa₀ : IntLe le ref a a₀ := (intLl_tildeF h).1 hXX₀
  have hd₀ : dis a₀ b := Folder156_8.dis_of_compat h (fun he => hne (congrArg (tildeF h) he))
    (compat_of_compat_tildeF h hc)
  have hd : dis a b := h.mag3 a₀ b a b hd₀ haa₀ (Folder156_8.intLe_refl h b)
  have ha : ∀ z, le z a → z = a := fun z hz =>
    tildeF_injective h (hXm _ (isMult_tildeF h z) ((tildeF_le_tildeF h).2 hz))
  have hb : ∀ z, le z b → z = b := fun z hz =>
    tildeF_injective h (hYm _ (isMult_tildeF h z) ((tildeF_le_tildeF h).2 hz))
  have hab : Folder156_8.Compat le dis a b := by
    intro X' Y' h1 _ h3 _
    rw [ha X' h1, hb Y' h3]
    exact hd
  have hfig : IsFigure le dis ((tildeF h a).val ∪ (tildeF h b).val) := by
    refine ⟨?_, ?_⟩
    · rintro Z (hZ | hZ) W hW
      · exact Or.inl (h.le_trans _ _ _ hW hZ)
      · exact Or.inr (h.le_trans _ _ _ hW hZ)
    · rintro Z (hZ | hZ) W (hW | hW)
      · rw [ha Z hZ, ha W hW]
        exact Folder156_8.compat_refl a
      · rw [ha Z hZ, hb W hW]
        exact hab
      · rw [hb Z hZ, ha W hW]
        exact Folder156_8.compat_symm h hab
      · rw [hb Z hZ, hb W hW]
        exact Folder156_8.compat_refl b
  refine ⟨⟨_, hfig⟩, ?_⟩
  rintro K (rfl | rfl)
  · exact Set.subset_union_left
  · exact Set.subset_union_right

/-- Three multistrates: `a` and `b`, compatible, and `c`, an interior refinement of `a`. -/
inductive Tri
  /-- The multistrate refined by `c`. -/
  | a
  /-- The multistrate compatible with `a`. -/
  | b
  /-- The interior refinement of `a`. -/
  | c
  deriving DecidableEq, Fintype

namespace Tri

/-- The order `≤` is equality. -/
instance : PartialOrder Tri where
  le p q := p = q
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := Eq.trans h1 h2
  le_antisymm _ _ h _ := h

instance (p q : Tri) : Decidable (p ≤ q) := inferInstanceAs (Decidable (p = q))

/-- The refinement `≪`: equality, and `c ≪ a`. -/
def ll (p q : Tri) : Prop := p = q ∨ (p = c ∧ q = a)

instance : DecidableRel ll := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The compatibility `≬`: equality, and `a ≬ b`. -/
def compat (p q : Tri) : Prop := p = q ∨ (p = a ∧ q = b) ∨ (p = b ∧ q = a)

instance : DecidableRel compat := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

instance (p q : Tri) : Decidable (Folder156_7.IntLlD ll p q) :=
  inferInstanceAs (Decidable (ll p q ∧ ∀ q', q' ≤ q → ll p q' → q' = q))

theorem mΛ1' : ∀ Y X X' Z : Tri, ll Y X → X' ≤ X → ll Z Y → ll Z X' →
    (∃ Y', Y' ≤ Y ∧ ll Y' X' ∧ ll Z Y') ∧ (Y ≤ X → ∃ Y', Y' ≤ Y ∧ Y' ≤ X' ∧ ll Z Y') := by
  decide +kernel

theorem mΛ5' : ∀ X Y Z : Tri, compat X Y → ll Z X → ll Z Y → ∃ Z', ll Z Z' ∧ Z' ≤ X ∧ Z' ≤ Y :=
  by decide +kernel

end Tri

/-- The data `Tri`, with `Λ = 𝓜`, satisfy MΛ 0 to MΛ 5 of 156-7 p. 42, and `≪` is an order. -/
theorem hTri : Folder156_7.MLambdaOrd Tri Tri.ll Tri.compat Set.univ where
  mΛ0 _ _ h := Or.inl h
  mΛ1 Y X X' Z h1 h2 _ h4 h5 := Tri.mΛ1' Y X X' Z h1 h2 h4 h5
  mΛ2 X := ⟨X, Set.mem_univ X, by revert X; decide +kernel⟩
  mΛ3 X Z _ := by revert X Z; decide +kernel
  mΛ4 := by decide +kernel
  mΛ5 X Y Z h _ := Tri.mΛ5' X Y Z h
  ll_trans := by decide +kernel
  ll_antisymm := by decide +kernel

/-- The atelier (At 0 – At 7 of 156-7) of the figures of `Tri`. -/
def threeStrata : Folder156_7.Atelier (Folder156_7.MLambdaOrd.Fig Tri Tri.compat) :=
  Folder156_7.MLambdaOrd.atelier hTri

open Folder156_7.MLambdaOrd (tilde isMult_tilde compat_tilde intLl_tilde tilde_le_tilde) in
/-- **`threeStrata` does not come from a magasin**: no order isomorphism onto the atelier of
figures of a magasin (156-8, pp. 17–18) matches the refinements. -/
@[montpellier "156-8, 17–20"]
theorem threeStrata_not_figAtelier (h : IsMagasin le ref dis)
    (e : Folder156_7.MLambdaOrd.Fig Tri Tri.compat ≃o Folder156_Versions.Fig le dis)
    (he : ∀ F G, threeStrata.ll F G ↔ (figAtelier h).ll (e F) (e G)) : False := by
  have hmin : ∀ p : Tri, ∀ W, IsMult W → W ≤ e (tilde hTri p) → W = e (tilde hTri p) := by
    intro p W hW hWp
    obtain ⟨q, hq⟩ := (Folder156_7.MLambdaOrd.isMult_iff hTri).1 (isMult_map e.symm hW)
    have hqp : q ≤ p := (tilde_le_tilde hTri).1 (hq ▸ e.symm_apply_le.2 hWp)
    rw [← e.apply_symm_apply W, hq, show q = p from hqp]
  have hint : IntLl (figAtelier h).ll (e (tilde hTri .c)) (e (tilde hTri .a)) := by
    have h0 : IntLl threeStrata.ll (tilde hTri .c) (tilde hTri .a) :=
      (intLl_tilde hTri).2 (by decide)
    refine ⟨(he _ _).1 h0.1, fun W hW hcW hWa => ?_⟩
    rw [← e.apply_symm_apply W] at hcW ⊢
    rw [h0.2 (e.symm W) (isMult_map e.symm hW) ((he _ _).2 hcW) (e.symm_apply_le.2 hWa)]
  have hc : Compat (e (tilde hTri .a)) (e (tilde hTri .b)) :=
    compat_map e ((compat_tilde hTri).2 (by decide))
  have hne : e (tilde hTri .a) ≠ e (tilde hTri .b) := fun h' =>
    absurd ((tilde_le_tilde hTri).1 (e.injective h').le) (by decide)
  have hcb := compat_map e.symm (compat_of_intLl_figAtelier h (isMult_map e (isMult_tilde _ _))
    (isMult_map e (isMult_tilde _ _)) (isMult_map e (isMult_tilde _ _)) (hmin .c) (hmin .b)
    hint hc hne)
  rw [e.symm_apply_apply, e.symm_apply_apply] at hcb
  exact absurd ((compat_tilde hTri).1 hcb) (by decide)

end FromMagasin

end Literature.GrothendieckMontpellierArchive2612Issue1
