/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Grothendieck.Order.Folder156_8
public import Mathlib.Order.Atoms
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00411: the support lattice of the magasin of a finite ordered set

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.00411,
version 3 (11 December 2026, https://hexagonmath.org/2612.00411v3), *A countable nonlattice has
orthomodular interval logic: Jenča's conjecture via Harding's completion criterion*: the
relation `M(L)` and `Σ(L)` of § 1, Theorem 1.2 (`thm-forms-class`) and Example 4.3
(`ex-forms-square`), read in the TeX source posted on Hexagon.

Montpellier folder 156-8, pages 89–95 (« Le magasin d'un ensemble ordonné », 1 July 1986), in
the reading of Commutator-IO/grothendieck-project (`transcripts/156-8/156-8.modern.tex`): the
paper's « scans 90–96 » are pages 89–95 of the edition. For an ordered set `L`, the points `P_x`
and the intervals `S_{a,b}`, `a < b`, with the interior disjointness of page 89, are the cells of
`Grothendieck.Folder156_8`; the paper's symbols `p_x`, `i_{ab}` and its relation `⊥` on `M(L)`
are exactly `Folder156_8.pt`, `Folder156_8.iv` and `Folder156_8.dis`, and its polar `A^⊥` and
closure `cl A = A^⊥⊥` are `Folder156_8.cosupp` and `Folder156_8.supp` (the « supports
intérieurs »), which are reused here. The paper's « scans 105–106 » (pages 104–105, the border
by components of a préfigure) are not used by the statements checked here.

## Definitions

* `IsClosed X`: `supp X = X`; the closed sets form the complete ortholattice `Σ(L)`, with
  intersection as meet, `supp (A ∪ B)` as join and `cosupp` as orthocomplement.
* `Orthomodular L`: `B = A ∨ (B ∩ A^⊥)` for closed `A ⊆ B` (§ 1, the paper's definition).
* `IsBoolean L`: `Σ(L)` is distributive; an orthocomplemented distributive lattice is a Boolean
  algebra, and conversely.
* `ConditionalLattice L`: every pair with a common upper bound has a least upper bound, and
  every pair with a common lower bound has a greatest lower bound (after Theorem 1.2).
* `NonIsolated x`: `x` is comparable with some distinct element; `NonIsolatedChain L`: these
  elements form a chain.

## Main results

* `square_supp_pa`, `square_supp_pab`, `square_cosupp_pab`, `square_inter`,
  `square_not_orthomodular` (Example 4.3): for the « square » `a, b < c, d`, `{p_a}` and
  `{p_a, p_b}` are closed, `{p_a, p_b}^⊥ = {p_c, p_d}`, `{p_a, p_b} ∩ {p_a}^⊥ = ∅`, so
  `Σ(L)` is not orthomodular. `square_intervals_not_dis`: the four proper intervals are pairwise
  non-orthogonal, so the proper-interval space alone has only the two trivial supports.
  `square_not_conditionalLattice`, `square_not_isBoolean`.
* `exists_join_of_orthomodular`, `exists_meet_of_orthomodular`,
  `conditionalLattice_of_orthomodular` (Theorem 1.2, first assertion, necessity, for finite
  `L`): if `Σ(L)` is orthomodular, `L` is a conditional lattice. The proof is the paper's
  (two maximal lower bounds `a ≠ b` of the upper bounds `U` of `x, y`, a minimal `m ≤ a`, the
  basis `p_m, i_{ma}, p_a` of `U^⊥`, the test `i_{az}`), carried out directly in `M(L)` instead
  of in the split order `S(L)`; the meet case is the join case for `Lᵒᵈ` (`orthomodular_dual`).
* `nonIsolatedChain_of_isBoolean` (Theorem 1.2, second assertion, necessity, for every `L`),
  `isBoolean_of_nonIsolatedChain` (sufficiency, for finite `L`), `isBoolean_iff` (finite `L`):
  `Σ(L)` is Boolean iff the non-isolated elements form a chain. `supp_pt_of_nonIsolated`: the
  singleton `{p_x}` of a non-isolated `x` is closed (first step of the paper's proof).
  Sufficiency is proved by an atom model (`isBoolean_of_atoms`), not by the paper's route
  through `S(L)` and Jenča's Proposition 2.3: every cell is sent to the set of elementary cells
  it contains (the points `p_z` and the covering intervals `i_{uv}`, `u ⋖ v`, inside it; all of
  them for an isolated point), orthogonality is disjointness, and the closed sets are the
  `{c | atoms c ⊆ T}`.
* `anti_isBoolean`: two incomparable isolated points give a Boolean `Σ(L)`.

## Not formalised

The sufficiency half of the first assertion of Theorem 1.2 (a finite conditional lattice has
orthomodular `Σ(L)`: Lemma 4.1, through `S(L)`, the maximal-quotient block decomposition and
Dacey's criterion) is not proved; for posets of at most four elements both equivalences were
only checked by a computer enumeration outside Lean (the 25 posets up to isomorphism, 16 of
them with four elements). The Boolean criterion is proved for finite `L` only (the paper
states it for all `L`; its necessity half is proved here for all `L`). Out of scope: Theorem
1.1 (the countable nonlattice `D × D ∖ {0}`), Theorem 1.3 and Corollary 1.4 (`S(L)`, the
MacNeille completion of Kalmbach's orthoposet, Harding's criterion and ladder), Lemmas 3.1 and
4.1, Corollary 4.2, Proposition 4.4, and the remarks of Example 4.3 on Jenča's Corollary 4.5.

## Discrepancies

No mathematical error was found in the statements checked. Two points of bookkeeping:
* the paper cites the folder by scan numbers (« scans 90–96, 105–106 »), one more than the
  page numbers of the edition (pages 89–95 and 104–105);
* version 3 is dated « 10 December 2026 » in its TeX source, while Hexagon records version 3 as
  posted on 11 December 2026.
The paper's proof of the necessity half (§ 4, « Proof of the orthomodular assertion ») asserts
that `X = Q(S(I))` and `Y = Q(S(U))` are each other's polars; only `Y^⊥ ⊆ X` is used, and the
argument is carried out here directly in `M(L)`.

## References

* Alderliefste, *A countable nonlattice has orthomodular interval logic: Jenča's conjecture via
  Harding's completion criterion*, hexagon:2612.00411v3 (December 2026), AI-produced, not
  checked by a human.
* A. Grothendieck, *Vers une géométrie des formes*, chapter VIII, Folder 156-8, pp. 89–95
  (reading `transcripts/156-8/156-8.modern.tex`).
* G. Jenča, Orthogonality spaces associated with posets, *Order* 40 (2023), 575–588.
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00411

open Grothendieck.Folder156_8 Set

/-! ## Closed sets, orthomodularity, Boolean `Σ(L)` -/

section General

variable {L : Type*} [PartialOrder L]

/-- A closed set of `M(L)`: `cl X = X^⊥⊥ = X`. -/
def IsClosed (X : Set (Cell L)) : Prop := supp X = X

/-- `Σ(L)` is orthomodular: `B = A ∨ (B ∩ A^⊥)` whenever `A ⊆ B` are closed. -/
@[montpellier "156-8, 89–95"]
def Orthomodular (L : Type*) [PartialOrder L] : Prop :=
  ∀ A B : Set (Cell L), IsClosed A → IsClosed B → A ⊆ B → B = supp (A ∪ (B ∩ cosupp A))

/-- `Σ(L)` is Boolean: its lattice of closed sets (meet `∩`, join `supp (· ∪ ·)`) is
distributive. -/
@[montpellier "156-8, 89–95"]
def IsBoolean (L : Type*) [PartialOrder L] : Prop :=
  ∀ A B C : Set (Cell L), IsClosed A → IsClosed B → IsClosed C →
    A ∩ supp (B ∪ C) = supp (A ∩ B ∪ A ∩ C)

/-- The conditional lattice property: bounded pairs have joins, and dually meets. -/
def ConditionalLattice (L : Type*) [PartialOrder L] : Prop :=
  (∀ x y z : L, x ≤ z → y ≤ z → ∃ j, x ≤ j ∧ y ≤ j ∧ ∀ w, x ≤ w → y ≤ w → j ≤ w) ∧
    (∀ x y z : L, z ≤ x → z ≤ y → ∃ m, m ≤ x ∧ m ≤ y ∧ ∀ w, w ≤ x → w ≤ y → w ≤ m)

/-- `x` is comparable with some distinct element. -/
def NonIsolated (x : L) : Prop := ∃ y, x < y ∨ y < x

/-- The non-isolated elements of `L` form a chain. -/
def NonIsolatedChain (L : Type*) [PartialOrder L] : Prop :=
  IsChain (· ≤ ·) {x : L | NonIsolated x}

theorem dis_comm {X Y : Cell L} : dis X Y ↔ dis Y X := ⟨dis_symm, dis_symm⟩

theorem cosupp_anti {X Y : Set (Cell L)} (h : X ⊆ Y) : cosupp Y ⊆ cosupp X :=
  fun _ hc Z hZ => hc Z (h hZ)

theorem cosupp_supp (X : Set (Cell L)) : cosupp (supp X) = cosupp X :=
  Subset.antisymm (cosupp_anti (subset_supp X)) (subset_supp (cosupp X))

theorem isClosed_cosupp (X : Set (Cell L)) : IsClosed (cosupp X) := cosupp_supp X

theorem isClosed_supp (X : Set (Cell L)) : IsClosed (supp X) := isClosed_cosupp _

theorem supp_subset_of_isClosed {X B : Set (Cell L)} (h : X ⊆ B) (hB : IsClosed B) :
    supp X ⊆ B :=
  hB ▸ cosupp_anti (cosupp_anti h)

@[simp] theorem cosupp_empty : cosupp (∅ : Set (Cell L)) = univ := by
  ext; simp [cosupp]

@[simp] theorem cosupp_univ : cosupp (univ : Set (Cell L)) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun X h => dis_irrefl X (h X (mem_univ X))

@[simp] theorem supp_empty : supp (∅ : Set (Cell L)) = ∅ := by simp [supp]

@[simp] theorem supp_univ : supp (univ : Set (Cell L)) = univ := by simp [supp]

theorem supp_union_cosupp (X : Set (Cell L)) : supp (X ∪ cosupp X) = univ := by
  have : cosupp (X ∪ cosupp X) = ∅ := eq_empty_iff_forall_notMem.2 fun c h =>
    dis_irrefl c (h c (Or.inr fun Y hY => h Y (Or.inl hY)))
  rw [supp, this, cosupp_empty]

/-! ## Necessity of the conditional lattice property (Theorem 1.2, first assertion) -/

/-- **Theorem 1.2, orthomodular assertion, necessity (joins).** In a finite `L` with
orthomodular `Σ(L)`, a pair with a common upper bound has a least upper bound. -/
@[montpellier "156-8, 89–95"]
theorem exists_join_of_orthomodular [Finite L] (hOM : Orthomodular L) {x y z : L}
    (hx : x ≤ z) (hy : y ≤ z) : ∃ j, x ≤ j ∧ y ≤ j ∧ ∀ w, x ≤ w → y ≤ w → j ≤ w := by
  by_contra hno
  push Not at hno
  let U : Set L := {u | x ≤ u ∧ y ≤ u}
  let I : Set L := {i | ∀ u ∈ U, i ≤ u}
  have hUup : ∀ {u v}, u ∈ U → u ≤ v → v ∈ U := fun hu huv => ⟨hu.1.trans huv, hu.2.trans huv⟩
  have hIU : ∀ {i u}, i ∈ I → u ∈ U → i < u := by
    intro i u hi hu
    refine lt_of_le_of_ne (hi u hu) ?_
    rintro rfl
    obtain ⟨w, hxw, hyw, hnot⟩ := hno i hu.1 hu.2
    exact hnot (hi w ⟨hxw, hyw⟩)
  have hxI : x ∈ I := fun _ hu => hu.1
  have hyI : y ∈ I := fun _ hu => hu.2
  have hzU : z ∈ U := ⟨hx, hy⟩
  obtain ⟨a, hxa, ha⟩ := Finite.exists_le_maximal (p := (· ∈ I)) hxI
  obtain ⟨b, hyb, hb⟩ := Finite.exists_le_maximal (p := (· ∈ I)) hyI
  have haI : a ∈ I := ha.prop
  have hbI : b ∈ I := hb.prop
  have hamax : ∀ v ∈ I, ¬ a < v := fun v hv h => h.not_ge (ha.2 hv h.le)
  have hba : ¬ b ≤ a := fun h => lt_irrefl a (hIU haI ⟨hxa, hyb.trans h⟩)
  obtain ⟨m, hma, hm⟩ := Finite.exists_le_minimal (p := fun _ : L => True) (a := a) trivial
  have hmin : ∀ w, ¬ w < m := fun w h => h.not_ge (hm.2 trivial h.le)
  have hmI : m ∈ I := fun u hu => hma.trans (haI u hu)
  have haz : a < z := hIU haI hzU
  -- `Y`: the cells whose points lie in `U`; `D = {p_m, i_{ma}, p_a}`.
  let Y : Set (Cell L) := {w | Sum.elim (· ∈ U) (fun s => s.val.1 ∈ U) w}
  let D : Set (Cell L) := {w | w = pt m ∨ w = pt a ∨ ∃ h : m < a, w = iv m a h}
  have hDB : D ⊆ cosupp Y := by
    have hm' : ∀ u ∈ U, m < u := fun u hu => hIU hmI hu
    have ha' : ∀ u ∈ U, a < u := fun u hu => hIU haI hu
    rintro d hd (u | ⟨⟨c, e⟩, hce⟩) hw
    · change u ∈ U at hw
      rcases hd with rfl | rfl | ⟨h, rfl⟩
      · exact Or.inr (hm' u hw)
      · exact Or.inr (ha' u hw)
      · exact Or.inr (ha' u hw).le
    · change c ∈ U at hw
      rcases hd with rfl | rfl | ⟨h, rfl⟩
      · exact Or.inl (hm' c hw).le
      · exact Or.inl (ha' c hw).le
      · exact Or.inr (ha' c hw).le
  have hiaz : iv a z haz ∈ cosupp D := by
    rintro d (rfl | rfl | ⟨h, rfl⟩)
    · exact Or.inl hma
    · exact Or.inl le_rfl
    · exact Or.inl le_rfl
  have hempty : cosupp Y ∩ cosupp (supp D) = ∅ := by
    rw [cosupp_supp]
    ext w
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hwY hwD
    have hpm := hwD (pt m) (Or.inl rfl)
    have hpa := hwD (pt a) (Or.inr (Or.inl rfl))
    rcases w with v | ⟨⟨c, e⟩, hce⟩
    · have hvI : v ∈ I := by
        intro u hu
        rcases hwY (pt u) hu with h | h
        · exact absurd (hwY (pt v) (hUup hu h.le)) (dis_irrefl _)
        · exact h.le
      rcases hpa with h | h
      · exact hamax v hvI h
      rcases hpm with h' | h'
      · have hima := hwD (iv m a (h'.trans h)) (Or.inr (Or.inr ⟨_, rfl⟩))
        rcases hima with h'' | h''
        · exact absurd (h'.trans_le h'') (lt_irrefl _)
        · exact absurd (h.trans_le h'') (lt_irrefl _)
      · exact hmin v h'
    · have hcU : c ∉ U := fun hc => dis_irrefl _ (hwY (iv c e hce) hc)
      have heI : e ∈ I := by
        intro u hu
        rcases hwY (pt u) hu with h | h
        · exact absurd (hUup hu h) hcU
        · exact h
      have hcI : c ∈ I := fun u hu => hce.le.trans (heI u hu)
      have hea : e ≤ a := by
        rcases hpa with h | h
        · exact absurd (lt_of_le_of_lt h hce) (hamax e heI)
        · exact h
      have hmc : m ≤ c := by
        rcases hpm with h | h
        · exact h
        · exact absurd (hce.trans_le h) (hmin c)
      have hima := hwD (iv m a ((hmc.trans_lt hce).trans_le hea)) (Or.inr (Or.inr ⟨_, rfl⟩))
      rcases hima with h | h
      · exact absurd ((hce.trans_le hea).trans_le h) (lt_irrefl _)
      · exact absurd ((hmc.trans_lt hce).trans_le h) (lt_irrefl _)
  have hA : IsClosed (supp D) := isClosed_supp D
  have hB : IsClosed (cosupp Y) := isClosed_cosupp Y
  have hAB : supp D ⊆ cosupp Y := supp_subset_of_isClosed hDB hB
  have heq := hOM _ _ hA hB hAB
  rw [hempty, union_empty, hA] at heq
  have hpb : pt b ∈ cosupp Y := by
    rintro (u | ⟨⟨c, e⟩, hce⟩) hw
    · exact Or.inr (hIU hbI hw)
    · exact Or.inl (hIU hbI hw).le
  rw [heq] at hpb
  rcases hpb (iv a z haz) hiaz with h | h
  · exact hba h
  · exact absurd (hIU hbI hzU) h.not_gt

/-! ### Duality: `Σ(Lᵒᵈ)` -/

/-- The cell of `Lᵒᵈ` corresponding to a cell of `L`: `p_x ↦ p_x`, `i_{ab} ↦ i_{ba}`. -/
def dualCell : Cell L → Cell Lᵒᵈ
  | .inl x => .inl (OrderDual.toDual x)
  | .inr s => .inr ⟨(OrderDual.toDual s.val.2, OrderDual.toDual s.val.1), s.property⟩

theorem dis_dualCell (X Y : Cell L) : dis (dualCell X) (dualCell Y) ↔ dis X Y := by
  rcases X with x | s <;> rcases Y with y | t <;> exact or_comm

theorem dualCell_surjective : Function.Surjective (dualCell (L := L))
  | .inl x => ⟨.inl (OrderDual.ofDual x), rfl⟩
  | .inr s => ⟨.inr ⟨(OrderDual.ofDual s.val.2, OrderDual.ofDual s.val.1), s.property⟩, rfl⟩

theorem cosupp_preimage_dualCell (X : Set (Cell Lᵒᵈ)) :
    cosupp (dualCell ⁻¹' X) = dualCell ⁻¹' cosupp X := by
  ext c
  simp only [cosupp, mem_preimage, mem_ofPred_eq]
  constructor
  · intro h Y' hY'
    obtain ⟨Y, rfl⟩ := dualCell_surjective Y'
    exact (dis_dualCell _ _).2 (h Y hY')
  · exact fun h Y hY => (dis_dualCell _ _).1 (h _ hY)

theorem supp_preimage_dualCell (X : Set (Cell Lᵒᵈ)) :
    supp (dualCell ⁻¹' X) = dualCell ⁻¹' supp X := by
  rw [supp, cosupp_preimage_dualCell, cosupp_preimage_dualCell, supp]

/-- Orthomodularity of `Σ(L)` passes to `Σ(Lᵒᵈ)`. -/
theorem orthomodular_dual (hOM : Orthomodular L) : Orthomodular Lᵒᵈ := by
  intro A B hA hB hAB
  have inj := Set.preimage_injective.2 (dualCell_surjective (L := L))
  apply inj
  have hA' : IsClosed (dualCell ⁻¹' A) := by
    rw [IsClosed, supp_preimage_dualCell, hA]
  have hB' : IsClosed (dualCell ⁻¹' B) := by
    rw [IsClosed, supp_preimage_dualCell, hB]
  have := hOM _ _ hA' hB' (preimage_mono hAB)
  rwa [cosupp_preimage_dualCell, ← preimage_inter, ← preimage_union,
    supp_preimage_dualCell] at this

/-- **Theorem 1.2, orthomodular assertion, necessity (meets).** -/
@[montpellier "156-8, 89–95"]
theorem exists_meet_of_orthomodular [Finite L] (hOM : Orthomodular L) {x y z : L}
    (hx : z ≤ x) (hy : z ≤ y) : ∃ m, m ≤ x ∧ m ≤ y ∧ ∀ w, w ≤ x → w ≤ y → w ≤ m := by
  obtain ⟨j, h1, h2, h3⟩ := exists_join_of_orthomodular (L := Lᵒᵈ) (orthomodular_dual hOM)
    (x := OrderDual.toDual x) (y := OrderDual.toDual y) (z := OrderDual.toDual z) hx hy
  exact ⟨OrderDual.ofDual j, h1, h2, fun w hw1 hw2 => h3 (OrderDual.toDual w) hw1 hw2⟩

/-- **Theorem 1.2, orthomodular assertion, necessity**, for finite `L`: if `Σ(L)` is
orthomodular, `L` is a conditional lattice. -/
@[montpellier "156-8, 89–95"]
theorem conditionalLattice_of_orthomodular [Finite L] (hOM : Orthomodular L) :
    ConditionalLattice L :=
  ⟨fun _ _ _ hx hy => exists_join_of_orthomodular hOM hx hy,
    fun _ _ _ hx hy => exists_meet_of_orthomodular hOM hx hy⟩

/-! ## The Boolean criterion (Theorem 1.2, second assertion) -/

/-- The singleton of a non-isolated point is closed. -/
@[montpellier "156-8, 89–95"]
theorem supp_pt_of_nonIsolated {x : L} (hx : NonIsolated x) : supp {pt x} = {pt x} := by
  refine Subset.antisymm (fun w hw => ?_) (subset_supp _)
  have hn : ¬ dis (pt x) w := fun h => not_mem_cosupp_of_mem_supp hw (by simpa [cosupp] using h)
  have hall : ∀ Y, dis (pt x) Y → dis Y w := fun Y hY => hw Y (by simpa [cosupp] using hY)
  rw [mem_singleton_iff]
  obtain ⟨u, hu | hu⟩ := hx
  · have h := hall (iv x u hu) (Or.inl le_rfl)
    rcases w with v | ⟨⟨c, d⟩, hcd⟩
    · simp only [dis, not_or] at hn h
      rcases h with h | h
      · rcases lt_or_eq_of_le h with h' | h'
        · exact (hn.2 h').elim
        · exact congrArg Sum.inl h'
      · exact (hn.1 (hu.trans_le h)).elim
    · simp only [dis, not_or] at hn h
      rcases h with h | h
      · exact (hn.1 (hu.le.trans h)).elim
      · exact (hn.2 h).elim
  · have h := hall (iv u x hu) (Or.inr le_rfl)
    rcases w with v | ⟨⟨c, d⟩, hcd⟩
    · simp only [dis, not_or] at hn h
      rcases h with h | h
      · exact (hn.2 (h.trans_lt hu)).elim
      · rcases lt_or_eq_of_le h with h' | h'
        · exact (hn.1 h').elim
        · exact congrArg Sum.inl h'.symm
    · simp only [dis, not_or] at hn h
      rcases h with h | h
      · exact (hn.1 h).elim
      · exact (hn.2 (h.trans hu.le)).elim

/-- **Theorem 1.2, Boolean assertion, necessity** (any `L`): if `Σ(L)` is Boolean, the
non-isolated elements form a chain. -/
@[montpellier "156-8, 89–95"]
theorem nonIsolatedChain_of_isBoolean (hB : IsBoolean L) : NonIsolatedChain L := by
  intro x hx y hy hxy
  by_contra hc
  push Not at hc
  have h := hB {pt x} {pt y} (cosupp {pt y}) (supp_pt_of_nonIsolated hx)
    (supp_pt_of_nonIsolated hy) (isClosed_cosupp _)
  have h1 : ({pt x} : Set (Cell L)) ∩ {pt y} = ∅ := by
    simp [hxy]
  have h2 : ({pt x} : Set (Cell L)) ∩ cosupp {pt y} = ∅ := by
    ext w
    simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro rfl hw
    rcases hw (pt y) rfl with h | h
    · exact hc.2 h.le
    · exact hc.1 h.le
  rw [supp_union_cosupp, inter_univ, h1, h2, union_empty, supp_empty] at h
  exact (singleton_nonempty _).ne_empty h

/-- An atom model for `M(L)`: if each cell `c` is sent to a set `atoms c ⊆ E`, orthogonality
is disjointness, and every element of `E` is the whole atom set of some cell, then `Σ(L)` is
Boolean (its closed sets are the `{c | atoms c ⊆ T}`). -/
theorem isBoolean_of_atoms {α : Type*} (E : Set α) (atoms : Cell L → Set α)
    (hsub : ∀ c, atoms c ⊆ E) (hdis : ∀ c d, dis c d ↔ Disjoint (atoms c) (atoms d))
    (hsingle : ∀ e ∈ E, ∃ c, atoms c = {e}) : IsBoolean L := by
  let U : Set (Cell L) → Set α := fun X => ⋃ c ∈ X, atoms c
  have hUE : ∀ X, U X ⊆ E := fun X => iUnion₂_subset fun c _ => hsub c
  have hcos : ∀ X, cosupp X = {c | atoms c ⊆ (U X)ᶜ} := by
    intro X
    ext c
    simp only [cosupp, mem_ofPred_eq, hdis, subset_compl_iff_disjoint_right, U,
      disjoint_iUnion₂_right, disjoint_comm (a := atoms c)]
  have hsupp : ∀ X, supp X = {c | atoms c ⊆ U X} := by
    intro X
    ext c
    rw [supp, hcos (cosupp X), hcos X]
    simp only [mem_ofPred_eq, U]
    constructor
    · intro h e he
      by_contra hne
      obtain ⟨c', hc'⟩ := hsingle e (hsub c he)
      have : c' ∈ {c | atoms c ⊆ (⋃ c ∈ X, atoms c)ᶜ} := by
        rw [mem_ofPred_eq, hc', singleton_subset_iff]
        exact hne
      exact h he (mem_biUnion this (hc' ▸ mem_singleton e))
    · intro h e he hmem
      simp only [mem_iUnion] at hmem
      obtain ⟨c', hc', he'⟩ := hmem
      exact hc' he' (h he)
  have hmem : ∀ {X c}, IsClosed X → (c ∈ X ↔ atoms c ⊆ U X) := by
    intro X c hX
    conv_lhs => rw [← hX, hsupp]
    rfl
  have hUinter : ∀ {X Y}, IsClosed X → IsClosed Y → U (X ∩ Y) = U X ∩ U Y := by
    intro X Y hX hY
    refine Subset.antisymm (subset_inter (biUnion_mono inter_subset_left fun _ _ => le_rfl)
      (biUnion_mono inter_subset_right fun _ _ => le_rfl)) ?_
    intro e ⟨heX, heY⟩
    obtain ⟨c, hc⟩ := hsingle e (hUE X heX)
    have hcX : c ∈ X := (hmem hX).2 (hc ▸ singleton_subset_iff.2 heX)
    have hcY : c ∈ Y := (hmem hY).2 (hc ▸ singleton_subset_iff.2 heY)
    exact mem_biUnion (x := c) ⟨hcX, hcY⟩ (hc ▸ mem_singleton e)
  intro A B C hA hB hC
  ext c
  have hUunion : ∀ X Y, U (X ∪ Y) = U X ∪ U Y := fun X Y => biUnion_union X Y atoms
  rw [mem_inter_iff, hmem hA, hsupp, hsupp, mem_ofPred_eq, mem_ofPred_eq, hUunion, hUunion,
    hUinter hA hB, hUinter hA hC, ← inter_union_distrib_left, subset_inter_iff]

/-- The elementary cells: `p_z` for `z` non-isolated, `i_{uv}` for `u ⋖ v`. -/
def Elem : Cell L → Prop
  | .inl z => NonIsolated z
  | .inr s => s.val.1 ⋖ s.val.2

/-- The elementary cells inside the interval `i_{ab}`. -/
def Inside (s : {p : L × L // p.1 < p.2}) : Cell L → Prop
  | .inl z => s.val.1 < z ∧ z < s.val.2
  | .inr t => s.val.1 ≤ t.val.1 ∧ t.val.2 ≤ s.val.2 ∧ t.val.1 ⋖ t.val.2

/-- The atoms of a cell: `{p_x}` for a non-isolated point, all elementary cells for an
isolated point, the elementary cells inside an interval. -/
def atoms : Cell L → Set (Cell L)
  | .inl x => {e | (NonIsolated x ∧ e = pt x) ∨ (¬ NonIsolated x ∧ Elem e)}
  | .inr s => {e | Inside s e}

theorem atoms_pt {x : L} (hx : NonIsolated x) : atoms (pt x) = {pt x} := by
  ext e; simp [atoms, hx]

theorem atoms_pt_of_not {x : L} (hx : ¬ NonIsolated x) : atoms (pt x) = {e | Elem e} := by
  ext e; simp [atoms, hx]

theorem atoms_subset (c : Cell L) : atoms c ⊆ {e | Elem e} := by
  rcases c with x | s
  · by_cases hx : NonIsolated x
    · rw [atoms_pt hx, singleton_subset_iff]; exact hx
    · rw [atoms_pt_of_not hx]
  · rintro (z | t) h
    · exact ⟨s.val.2, Or.inl h.2⟩
    · exact h.2.2

theorem not_dis_of_not_nonIsolated {x : L} (hx : ¬ NonIsolated x) (c : Cell L) :
    ¬ dis (pt x) c := by
  rcases c with y | ⟨⟨a, b⟩, hab⟩
  · exact fun h => hx ⟨y, h⟩
  · rintro (h | h)
    · rcases lt_or_eq_of_le h with h | rfl
      · exact hx ⟨a, Or.inl h⟩
      · exact hx ⟨b, Or.inl hab⟩
    · rcases lt_or_eq_of_le h with h | rfl
      · exact hx ⟨b, Or.inr h⟩
      · exact hx ⟨a, Or.inr hab⟩

section Finite

variable [Finite L]

theorem atoms_nonempty (hN : ∃ x0 : L, NonIsolated x0) (c : Cell L) : (atoms c).Nonempty := by
  rcases c with x | ⟨⟨a, b⟩, hab⟩
  · by_cases hx : NonIsolated x
    · exact ⟨pt x, by rw [atoms_pt hx]; rfl⟩
    · obtain ⟨x0, h0⟩ := hN
      exact ⟨pt x0, by rw [atoms_pt_of_not hx]; exact h0⟩
  · obtain ⟨v, hav, hvb⟩ := exists_covBy_le_of_lt hab
    exact ⟨iv a v hav.lt, le_rfl, hvb, hav⟩

omit [Finite L] in
theorem atoms_iv_of_covBy {s : {p : L × L // p.1 < p.2}} (hs : s.val.1 ⋖ s.val.2) :
    atoms (.inr s) = {.inr s} := by
  obtain ⟨⟨a, b⟩, hab⟩ := s
  ext e
  rcases e with z | ⟨⟨u, v⟩, huv⟩
  · simp only [atoms, Inside, mem_ofPred_eq, mem_singleton_iff, reduceCtorEq, iff_false, not_and]
    exact fun h1 h2 => hs.2 h1 h2
  · simp only [atoms, Inside, mem_ofPred_eq, mem_singleton_iff, Sum.inr.injEq, Subtype.mk.injEq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hau, hvb, -⟩
      have hu : u = a := by
        rcases lt_or_eq_of_le hau with h | h
        · exact (hs.2 h (huv.trans_le hvb)).elim
        · exact h.symm
      subst hu
      refine ⟨rfl, ?_⟩
      rcases lt_or_eq_of_le hvb with h | h
      · exact (hs.2 huv h).elim
      · exact h
    · rintro ⟨rfl, rfl⟩
      exact ⟨le_rfl, le_rfl, hs⟩

/-- **Theorem 1.2, Boolean assertion, sufficiency**, for finite `L`. -/
@[montpellier "156-8, 89–95"]
theorem isBoolean_of_nonIsolatedChain (hC : NonIsolatedChain L) : IsBoolean L := by
  by_cases hN : ∃ x0 : L, NonIsolated x0
  · have tot : ∀ {x y : L}, NonIsolated x → NonIsolated y → x ≤ y ∨ y ≤ x :=
      fun {x y} hx hy => IsChain.total (r := (· ≤ ·)) (s := {x : L | NonIsolated x}) hC hx hy
    have ltne : ∀ {x y : L}, NonIsolated x → NonIsolated y → ¬ y ≤ x → x < y := by
      intro x y hx hy h
      rcases tot hx hy with h' | h'
      · exact lt_of_le_of_ne h' fun e => h (e ▸ le_rfl)
      · exact (h h').elim
    have key : ∀ x : L, ¬ NonIsolated x → ∀ c : Cell L,
        (dis (pt x) c ↔ Disjoint (atoms (pt x)) (atoms c)) := by
      intro x hx c
      refine iff_of_false (not_dis_of_not_nonIsolated hx c) fun h => ?_
      obtain ⟨e, he⟩ := atoms_nonempty hN c
      rw [atoms_pt_of_not hx] at h
      exact Set.disjoint_left.1 h (atoms_subset c he) he
    have hpi : ∀ x (s : {p : L × L // p.1 < p.2}), NonIsolated x →
        (dis (pt x) (.inr s) ↔ Disjoint (atoms (pt x)) (atoms (.inr s))) := by
      rintro x ⟨⟨a, b⟩, hab⟩ hx
      rw [atoms_pt hx, disjoint_singleton_left]
      simp only [dis, atoms, Inside, mem_ofPred_eq, not_and]
      have ha : NonIsolated a := ⟨b, Or.inl hab⟩
      have hb : NonIsolated b := ⟨a, Or.inr hab⟩
      constructor
      · rintro (h | h) h1 h2
        · exact h1.not_ge h
        · exact h2.not_ge h
      · intro h
        by_cases hxa : x ≤ a
        · exact Or.inl hxa
        · right
          by_contra hbx
          exact h (ltne ha hx hxa) (ltne hx hb hbx)
    refine isBoolean_of_atoms {e | Elem e} atoms atoms_subset ?_ ?_
    · rintro (x | s) (y | t)
      · by_cases hx : NonIsolated x
        · by_cases hy : NonIsolated y
          · rw [atoms_pt hx, atoms_pt hy, disjoint_singleton]
            simp only [dis, ne_eq, Sum.inl.injEq]
            constructor
            · rintro (h | h) rfl <;> exact lt_irrefl _ h
            · intro hxy
              by_cases hyx : y ≤ x
              · exact Or.inr (lt_of_le_of_ne hyx fun e => hxy e.symm)
              · exact Or.inl (ltne hx hy hyx)
          · rw [dis_comm, disjoint_comm]; exact key y hy _
        · exact key x hx _
      · by_cases hx : NonIsolated x
        · exact hpi x t hx
        · exact key x hx _
      · by_cases hy : NonIsolated y
        · rw [dis_comm, disjoint_comm]; exact hpi y s hy
        · rw [dis_comm, disjoint_comm]; exact key y hy _
      · obtain ⟨⟨a, b⟩, hab⟩ := s
        obtain ⟨⟨c, d⟩, hcd⟩ := t
        have ha : NonIsolated a := ⟨b, Or.inl hab⟩
        have hb : NonIsolated b := ⟨a, Or.inr hab⟩
        have hc : NonIsolated c := ⟨d, Or.inl hcd⟩
        have hd : NonIsolated d := ⟨c, Or.inr hcd⟩
        change b ≤ c ∨ d ≤ a ↔ _
        rw [Set.disjoint_left]
        constructor
        · rintro (h | h) (z | ⟨⟨u, v⟩, huv⟩) h1 h2
          · exact lt_irrefl _ ((h1.2.trans_le h).trans h2.1)
          · exact lt_irrefl _ ((huv.trans_le h1.2.1).trans_le (h.trans h2.1))
          · exact lt_irrefl _ ((h2.2.trans_le h).trans h1.1)
          · exact lt_irrefl _ ((huv.trans_le h2.2.1).trans_le (h.trans h1.1))
        · intro h
          by_contra hn
          push Not at hn
          have hcb : c < b := ltne hc hb hn.1
          have had : a < d := ltne ha hd hn.2
          obtain ⟨u, hau, hcu, hub, hud⟩ : ∃ u, a ≤ u ∧ c ≤ u ∧ u < b ∧ u < d := by
            rcases tot ha hc with h' | h'
            · exact ⟨c, h', le_rfl, hcb, hcd⟩
            · exact ⟨a, le_rfl, h', hab, had⟩
          obtain ⟨w, hwb, hwd, huw⟩ : ∃ w, w ≤ b ∧ w ≤ d ∧ u < w := by
            rcases tot hb hd with h' | h'
            · exact ⟨b, le_rfl, h', hub⟩
            · exact ⟨d, h', le_rfl, hud⟩
          obtain ⟨v, huv, hvw⟩ := exists_covBy_le_of_lt huw
          exact h (a := iv u v huv.lt) ⟨hau, hvw.trans hwb, huv⟩ ⟨hcu, hvw.trans hwd, huv⟩
    · rintro (z | t) he
      · exact ⟨pt z, atoms_pt he⟩
      · exact ⟨.inr t, atoms_iv_of_covBy he⟩
  · -- No non-isolated element: no orthogonality, and the closed sets are `∅` and `univ`.
    push Not at hN
    have hno : ∀ c d : Cell L, ¬ dis c d := by
      rintro (x | s) d
      · exact not_dis_of_not_nonIsolated (hN x) d
      · exact absurd ⟨s.val.2, Or.inl s.property⟩ (hN s.val.1)
    have hcl : ∀ X : Set (Cell L), IsClosed X → X = ∅ ∨ X = univ := by
      intro X hX
      rcases X.eq_empty_or_nonempty with h | ⟨c, hc⟩
      · exact Or.inl h
      · right
        have : cosupp X = ∅ := eq_empty_iff_forall_notMem.2 fun d hd => hno c d (hd c hc)
        rw [← hX, supp, this, cosupp_empty]
    intro A B C hA hB hC
    rcases hcl A hA with rfl | rfl <;> rcases hcl B hB with rfl | rfl <;>
      rcases hcl C hC with rfl | rfl <;> simp

/-- **Theorem 1.2, Boolean assertion**, for finite `L`: `Σ(L)` is Boolean iff the non-isolated
elements of `L` form a chain. -/
@[montpellier "156-8, 89–95"]
theorem isBoolean_iff : IsBoolean L ↔ NonIsolatedChain L :=
  ⟨nonIsolatedChain_of_isBoolean, isBoolean_of_nonIsolatedChain⟩

end Finite

end General

/-! ## Example 4.3: the square -/

section Square

/-- The « square »: two minima `a, b` below two maxima `c, d`. -/
inductive Sq | a | b | c | d
  deriving DecidableEq

namespace Sq

instance : Fintype Sq := ⟨{a, b, c, d}, fun x => by cases x <;> decide⟩

def leB : Sq → Sq → Bool
  | a, a | b, b | c, c | d, d | a, c | a, d | b, c | b, d => true
  | _, _ => false

instance : LE Sq := ⟨fun x y => leB x y = true⟩

instance : DecidableRel (α := Sq) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (leB x y = true))

instance : PartialOrder Sq where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (α := Sq) (· < ·) :=
  fun x y => inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

end Sq

/-- `p_a`, `p_b`, `p_c`, `p_d`. -/
abbrev Pa : Cell Sq := pt Sq.a
abbrev Pb : Cell Sq := pt Sq.b
abbrev Pc : Cell Sq := pt Sq.c
abbrev Pd : Cell Sq := pt Sq.d

/-- `{p_a}` is closed. -/
@[montpellier "156-8, 89–95"]
theorem square_supp_pa : suppF ({Pa} : Finset (Cell Sq)) = {Pa} := by decide

/-- `{p_a, p_b}^⊥ = {p_c, p_d}`. -/
@[montpellier "156-8, 89–95"]
theorem square_cosupp_pab : cosuppF ({Pa, Pb} : Finset (Cell Sq)) = {Pc, Pd} := by decide

/-- `{p_a, p_b}` is closed: `{p_c, p_d}^⊥ = {p_a, p_b}`. -/
@[montpellier "156-8, 89–95"]
theorem square_supp_pab : suppF ({Pa, Pb} : Finset (Cell Sq)) = {Pa, Pb} := by decide

/-- `{p_a, p_b} ∩ {p_a}^⊥ = ∅`. -/
@[montpellier "156-8, 89–95"]
theorem square_inter : ({Pa, Pb} : Finset (Cell Sq)) ∩ cosuppF {Pa} = ∅ := by decide

/-- The proper intervals of the square are pairwise non-orthogonal: the space of proper
intervals alone has only the two supports `∅` and everything. -/
@[montpellier "156-8, 89–95"]
theorem square_intervals_not_dis :
    ∀ s t : {p : Sq × Sq // p.1 < p.2}, ¬ dis (Sum.inr s : Cell Sq) (Sum.inr t) := by
  decide

/-- **Example 4.3**: the full support lattice of the square is not orthomodular. -/
@[montpellier "156-8, 89–95"]
theorem square_not_orthomodular : ¬ Orthomodular Sq := by
  intro h
  have hA : IsClosed ({Pa} : Set (Cell Sq)) := by
    have := coe_suppF ({Pa} : Finset (Cell Sq))
    rw [square_supp_pa] at this
    simpa [IsClosed] using this.symm
  have hB : IsClosed ({Pa, Pb} : Set (Cell Sq)) := by
    have := coe_suppF ({Pa, Pb} : Finset (Cell Sq))
    rw [square_supp_pab] at this
    simpa [IsClosed] using this.symm
  have hI : ({Pa, Pb} : Set (Cell Sq)) ∩ cosupp {Pa} = ∅ := by
    have := congrArg (fun s : Finset (Cell Sq) => (s : Set (Cell Sq))) square_inter
    simpa [coe_cosuppF] using this
  have := h _ _ hA hB (by simp)
  rw [hI, union_empty, hA] at this
  have hmem : Pb ∈ ({Pa, Pb} : Set (Cell Sq)) := by simp
  rw [this] at hmem
  exact absurd hmem (by simp)

/-- The square is not a conditional lattice (`a, b` have the upper bounds `c, d` and no join),
as Theorem 1.2 requires. -/
theorem square_not_conditionalLattice : ¬ ConditionalLattice Sq := by
  rintro ⟨h, -⟩
  obtain ⟨j, h1, h2, h3⟩ := h Sq.a Sq.b Sq.c (by decide) (by decide)
  have hc := h3 Sq.c (by decide) (by decide)
  have hd := h3 Sq.d (by decide) (by decide)
  revert h1 h2 hc hd
  cases j <;> decide

/-- Nor is its support lattice Boolean: `a` and `b` are non-isolated and incomparable. -/
theorem square_not_isBoolean : ¬ IsBoolean Sq := by
  rw [isBoolean_iff]
  intro h
  have := h (x := Sq.a) ⟨Sq.c, Or.inl (by decide)⟩ (y := Sq.b) ⟨Sq.c, Or.inl (by decide)⟩
    (by decide)
  revert this
  decide

end Square

/-- Two incomparable isolated points (`Folder156_8.Anti`): `Σ(L)` is Boolean. -/
theorem anti_isBoolean : IsBoolean Folder156_8.Anti := by
  apply isBoolean_of_nonIsolatedChain
  rintro x ⟨y, hy⟩
  have : ∀ x y : Folder156_8.Anti, ¬ (x < y ∨ y < x) := by decide
  exact absurd hy (this x y)

end Grothendieck.Alderliefste2612_00411
