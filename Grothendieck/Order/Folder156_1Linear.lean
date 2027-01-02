/-
Copyright (c) 2027 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_1Orientation
import Grothendieck.Attr

/-!
# Folder 156-1, axiom F6, the fork, and graphs (pages 21–25)

The modernised reading `transcripts/156-1/156-1.modern.tex` (chapter I of *Vers une géométrie des
formes*, 1986) adds to F1–F5 and F′3 (`Data.Axioms`, `Folder156_1.lean`) an axiom F6 (page 22):
two segments issued from a lieu `x` that define the same branch at `x` lie in a common segment
issued from `x`. A model of F1–F5, F′3 and F6 is a *réseau*. This file treats the statements of
pages 21–25 that bear on F6.

## Main results

* `Data.F6`, `Data.Reseau` — axiom F6, in the form of the consequence the page draws from it on
  page 22 (`I, J ⊆ K`, `x ∈ ∂K`), not in its literal form `I° ∪ J° ⊆ K°`;
* `Data.Reseau.eq_of_sameBranch` — the lemma of page 25: in a réseau two segments with the same
  extremities `x, y` that define the same branch at `x` are equal;
* `RelDirUp`, `RelDirDown`, `intervals_F6_iff` — the criterion for F6 on intervals (p. 22): for
  a dense poset, locally directed both ways, the interval model satisfies F6 iff the order is
  relatively directed both ways; `intervals_F6_of_relDir` needs neither density nor directedness;
* `Fork.intervals_axioms`, `Fork.not_F6` — the fork of page 21 (the negative rationals below
  two copies of the positive rationals): its interval model satisfies F1–F5 and F′3 and not F6.
  So the linear theorem, which the page states under F1–F5 alone, needs F6: its statement
  here (`exists_lt_lt_of_relDirUp`) is the edition's corrected form;
* `exists_lt_lt_of_relDirUp`, `intervals_exists_lt_lt` — the order half of the linear theorem
  (pp. 17–22): in a connected poset without greatest element, relatively directed upwards, any
  two elements have a common strict upper bound;
* `graphData`, `graphData_weakAxioms`, `graphData_F6`, `graphData_not_axioms` — the graph
  proposition (page 24): a simple graph, its edges as segments, no interior lieux, satisfies F1,
  F3, F′3, F4, F5, F6 and the weak form `Data.F2weak` of F2 a), not the repository's F2 a)
  (`F2_intr`, every segment has an interior lieu), which is the page's form of page 5;
* `graphDataSegsAtEquiv`, `graphData_not_sameBranch` — the segments issued from `x` are in
  bijection with the neighbours of `x`, and no two of them define the same branch;
* `Data.WeakAxioms.noDigon_of_car_eq_bd`, `Data.WeakAxioms.graphEquiv` — conversely, in a model
  of the weak axioms without interior lieux a segment is determined by its extremities, and the
  segments are in bijection with the edges of the graph on the lieux they join.

## Implementation notes

The relation `R_x` of the repository (`Data.SameBranch`) asks for a common interior lieu. In a
graph no segment has one, so `R_x` is empty there, not even reflexive: the branches at `x` are
then the segments issued from `x` themselves, and their number is the degree of `x`
(`graphDataSegsAtEquiv`). The counting of branches by classes of the reflexive closure of `R_x`
is left implicit.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter I, Folder 156-1, pp. 21–25 (reading
  `transcripts/156-1/156-1.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_1

open Set

namespace Data

variable {L S : Type*} (M : Data L S)

/-- **F6** (page 22), in the form of the consequence drawn on the page: two segments `I, J`
issued from `x` that define the same branch at `x` lie in a segment `K` issued from `x`. The
page's literal form, `I° ∪ J° ⊆ K°`, is not the one used. -/
@[montpellier "156-1, 22"]
def F6 : Prop :=
  ∀ I J x, M.SameBranch x I J → ∃ K, x ∈ M.bd K ∧ M.car I ⊆ M.car K ∧ M.car J ⊆ M.car K

/-- A réseau (page 22): a model of F1–F5, F′3 and F6. -/
@[montpellier "156-1, 22"]
structure Reseau : Prop where
  ax : M.Axioms
  F6 : M.F6

/-- The weak form of F2 a) (the edition's, not the page's): a segment inside a segment with an
interior lieu has an interior lieu. It holds when every segment has one (`Axioms.F2_intr`), and
also when none has, as in a graph. -/
def F2weak : Prop :=
  ∀ I J, M.car J ⊆ M.car I → (M.intr I).Nonempty → (M.intr J).Nonempty

/-- The axioms of `Data.Axioms` with F2 a) (`F2_intr`) replaced by `F2weak`: the axioms of
page 24 under which a graph is a model. -/
structure WeakAxioms : Prop where
  /-- `∂I` is a two-element set. -/
  bd_pair : ∀ I, ∃ x y, x ≠ y ∧ M.bd I = {x, y}
  /-- `∂I ⊆ Ĩ`. -/
  bd_sub : ∀ I, M.bd I ⊆ M.car I
  /-- **F1**. -/
  F1 : ∀ I x, x ∈ M.bd I → ∀ z ∈ M.car I, z ≠ x → ∃! J, M.IsSub I x z J
  /-- **F2 a)**, weak form. -/
  F2weak : M.F2weak
  /-- **F2**, second clause. -/
  F2 : ∀ I x y z, M.bd I = {x, y} → z ∈ M.intr I → ∀ Jx Jy, M.IsSub I x z Jx →
    M.IsSub I y z Jy → M.car Jx ∩ M.car Jy = {z} ∧
      ∀ J, M.car J ⊆ M.car I → z ∈ M.bd J → M.car J ⊆ M.car Jx ∨ M.car J ⊆ M.car Jy
  /-- **F3**. -/
  F3 : ∀ I J x, x ∈ M.bd I → x ∈ M.bd J → ∃ u ∈ M.car I, u ≠ x ∧ ∃ v ∈ M.car J, v ≠ x ∧
    ∃ Iu Jv, M.IsSub I x u Iu ∧ M.IsSub J x v Jv ∧ (Iu = Jv ∨ M.car Iu ∩ M.car Jv = {x})
  /-- **F′3**. -/
  F3' : ∀ I x, x ∈ M.bd I → ∀ u ∈ M.intr I, ∀ v ∈ M.intr I, ∃ w ∈ M.intr I,
    ∀ Iu Iv Iw, M.IsSub I x u Iu → M.IsSub I x v Iv → M.IsSub I x w Iw →
      M.car Iw ⊆ M.car Iu ∩ M.car Iv
  /-- **F4**. -/
  F4 : ∀ I' I'' x y z, M.Regular z → M.car I' ∩ M.car I'' = {z} → M.bd I' = {x, z} →
    M.bd I'' = {y, z} → ∃! I, M.car I' ∪ M.car I'' ⊆ M.car I ∧ M.bd I = {x, y}
  /-- **F5**. -/
  F5 : ∀ x, M.Regular x → M.OrderTwo x

variable {M}

/-- The axioms imply the weak axioms. -/
theorem Axioms.weakAxioms (hM : M.Axioms) : M.WeakAxioms :=
  ⟨hM.bd_pair, hM.bd_sub, hM.F1, fun _ J _ _ => hM.F2_intr J, hM.F2, hM.F3, hM.F3', hM.F4,
    hM.F5⟩

/-- **Lemma, page 25.** In a réseau, two segments with the same extremities `x, y` that define
the same branch at `x` are equal: F6 puts both in a segment `K` issued from `x`, and both are
then `K_{x,y}`, unique by F1. -/
@[montpellier "156-1, 25"]
theorem Reseau.eq_of_sameBranch (hM : M.Reseau) {I J : S} {x y : L} (hI : M.bd I = {x, y})
    (hJ : M.bd J = {x, y}) (hb : M.SameBranch x I J) : I = J := by
  obtain ⟨K, hxK, hIK, hJK⟩ := hM.F6 I J x hb
  exact hM.ax.sub_unique hxK (hIK (hM.ax.right_mem hI)) (hM.ax.ne_of_bd hI).symm ⟨hIK, hI⟩
    ⟨hJK, hJ⟩

end Data

/-! ## Interval models and F6: the criterion of page 22 -/

/-- Relatively directed upwards (page 22): two elements above a common element have a common
upper bound. -/
def RelDirUp (α : Type*) [Preorder α] : Prop :=
  ∀ u v w : α, u < v → u < w → ∃ k, v ≤ k ∧ w ≤ k

/-- Relatively directed downwards (page 22): two elements below a common element have a common
lower bound. -/
def RelDirDown (α : Type*) [Preorder α] : Prop :=
  ∀ u v w : α, v < u → w < u → ∃ k, k ≤ v ∧ k ≤ w

section Intervals

variable {α : Type*} [PartialOrder α]

/-- A relatively directed poset gives an interval model satisfying F6: two intervals that define
the same branch at `x` both start at `x` or both end at `x`, and `[x, b] ∪ [x, c] ⊆ [x, k]` for
`k ≥ b, c`. -/
@[montpellier "156-1, 22"]
theorem intervals_F6_of_relDir (hup : RelDirUp α) (hdown : RelDirDown α) :
    (intervals α).F6 := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ x hb
  have hiff := intervals_sameBranch_iff hb.1 hb.2.1 hb
  dsimp only at hiff hab hcd
  rcases intervals_mem_bd.1 hb.1 with hxa | hxb <;> dsimp only at *
  · have hxc : x = c := hiff.1 hxa
    subst hxa hxc
    obtain ⟨k, hbk, hdk⟩ := hup x b d hab hcd
    exact ⟨⟨(x, k), hab.trans_le hbk⟩, by simp [intervals], Icc_subset_Icc le_rfl hbk,
      Icc_subset_Icc le_rfl hdk⟩
  · have hxc : x ≠ c := fun e => hab.ne' (hxb.symm.trans (hiff.2 e))
    have hxd : x = d := (intervals_mem_bd.1 hb.2.1).resolve_left hxc
    subst hxb hxd
    obtain ⟨k, hka, hkc⟩ := hdown x a c hab hcd
    exact ⟨⟨(k, x), hka.trans_lt hab⟩, by simp [intervals], Icc_subset_Icc hka le_rfl,
      Icc_subset_Icc hkc le_rfl⟩

theorem relDirUp_of_intervals_F6 [DenselyOrdered α] (hd : LocDirDown α)
    (h6 : (intervals α).F6) : RelDirUp α := by
  intro u v w huv huw
  obtain ⟨K, -, hvK, hwK⟩ := h6 _ _ u (intervals_sameBranch_up huw huv hd)
  exact ⟨K.val.2, (hvK ⟨huv.le, le_rfl⟩).2, (hwK ⟨huw.le, le_rfl⟩).2⟩

theorem relDirDown_of_intervals_F6 [DenselyOrdered α] (hu : LocDirUp α)
    (h6 : (intervals α).F6) : RelDirDown α := by
  intro u v w hvu hwu
  obtain ⟨K, -, hvK, hwK⟩ := h6 _ _ u (intervals_sameBranch_down hwu hvu hu)
  exact ⟨K.val.1, (hvK ⟨le_rfl, hvu.le⟩).1, (hwK ⟨le_rfl, hwu.le⟩).1⟩

/-- **The criterion for F6 on intervals** (page 22). For a dense poset, locally directed both
ways, the interval model satisfies F6 iff the order is relatively directed upwards and downwards. -/
@[montpellier "156-1, 22"]
theorem intervals_F6_iff [DenselyOrdered α] (hd : LocDirDown α) (hu : LocDirUp α) :
    (intervals α).F6 ↔ RelDirUp α ∧ RelDirDown α :=
  ⟨fun h6 => ⟨relDirUp_of_intervals_F6 hd h6, relDirDown_of_intervals_F6 hu h6⟩,
    fun h => intervals_F6_of_relDir h.1 h.2⟩

/-- The interval model of a dense poset, locally and relatively directed both ways, is a
réseau. -/
theorem intervals_reseau [DenselyOrdered α] (hd : LocDirDown α) (hu : LocDirUp α)
    (hup : RelDirUp α) (hdown : RelDirDown α) : (intervals α).Reseau :=
  ⟨intervals_axioms hd hu, intervals_F6_of_relDir hup hdown⟩

/-- **The linear theorem, the order half** (pages 17–22), as a lemma on posets: in a connected
poset (any two elements joined by a zigzag) without greatest element, relatively directed upwards,
any two elements have a common strict upper bound. -/
@[montpellier "156-1, 22–23"]
theorem exists_lt_lt_of_relDirUp (hup : RelDirUp α) (hmax : ∀ a : α, ∃ b, a < b) {a b : α}
    (hconn : Relation.EqvGen (· ≤ ·) a b) : ∃ k, a < k ∧ b < k := by
  induction hconn with
  | rel x y h =>
    obtain ⟨k, hk⟩ := hmax y
    exact ⟨k, h.trans_lt hk, hk⟩
  | refl x =>
    obtain ⟨k, hk⟩ := hmax x
    exact ⟨k, hk, hk⟩
  | symm x y _ ih =>
    obtain ⟨k, h1, h2⟩ := ih
    exact ⟨k, h2, h1⟩
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨k1, hx1, hy1⟩ := ih1
    obtain ⟨k2, hy2, hz2⟩ := ih2
    obtain ⟨k, h1, h2⟩ := hup y k1 k2 hy1 hy2
    exact ⟨k, hx1.trans_le h1, hz2.trans_le h2⟩

/-- The same, for an order whose interval model is a réseau. -/
theorem intervals_exists_lt_lt [DenselyOrdered α] (hd : LocDirDown α) (h6 : (intervals α).F6)
    (hmax : ∀ a : α, ∃ b, a < b) {a b : α} (hconn : Relation.EqvGen (· ≤ ·) a b) :
    ∃ k, a < k ∧ b < k :=
  exists_lt_lt_of_relDirUp (relDirUp_of_intervals_F6 hd h6) hmax hconn

end Intervals

/-! ## The fork (page 21) -/

namespace Fork

/-- The points of the fork, in `ℚ × ℚ` with the product order: the stem `(t, t)`, `t < 0`, and
the two prongs `(t, 0)` and `(0, t)`, `t > 0`. -/
def carrier (p : ℚ × ℚ) : Prop :=
  (p.1 = p.2 ∧ p.1 < 0) ∨ (p.2 = 0 ∧ 0 < p.1) ∨ (p.1 = 0 ∧ 0 < p.2)

/-- The fork of page 21: the negative rationals below two copies of the positive rationals. -/
def E : Type := {p : ℚ × ℚ // carrier p}

instance : PartialOrder E := Subtype.partialOrder _

/-- A point of the stem. -/
def st (t : ℚ) (h : t < 0) : E := ⟨(t, t), Or.inl ⟨rfl, h⟩⟩

/-- A point of the first prong. -/
def pa (t : ℚ) (h : 0 < t) : E := ⟨(t, 0), Or.inr (Or.inl ⟨rfl, h⟩)⟩

/-- A point of the second prong. -/
def pb (t : ℚ) (h : 0 < t) : E := ⟨(0, t), Or.inr (Or.inr ⟨rfl, h⟩)⟩

theorem cases (p : E) :
    (∃ t h, p = st t h) ∨ (∃ t h, p = pa t h) ∨ (∃ t h, p = pb t h) := by
  obtain ⟨⟨a, b⟩, h | h | h⟩ := p <;> dsimp only at h
  · obtain ⟨rfl, h⟩ := h
    exact Or.inl ⟨a, h, rfl⟩
  · obtain ⟨rfl, h⟩ := h
    exact Or.inr (Or.inl ⟨a, h, rfl⟩)
  · obtain ⟨rfl, h⟩ := h
    exact Or.inr (Or.inr ⟨b, h, rfl⟩)

theorem le_def {p q : E} : p ≤ q ↔ p.val.1 ≤ q.val.1 ∧ p.val.2 ≤ q.val.2 := Iff.rfl

theorem lt_def {p q : E} : p < q ↔ p ≤ q ∧ ¬ q ≤ p := lt_iff_le_not_ge

/-- Below any point the fork is a chain. -/
theorem total_below {x y₁ y₂ : E} (h₁ : y₁ < x) (h₂ : y₂ < x) : y₁ ≤ y₂ ∨ y₂ ≤ y₁ := by
  rw [lt_def, le_def, le_def] at h₁ h₂
  rw [le_def, le_def]
  rcases cases x with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
    rcases cases y₁ with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;>
    rcases cases y₂ with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
    simp only [st, pa, pb] at h₁ h₂ ⊢ <;>
    first
    | (left; constructor <;> linarith)
    | (right; constructor <;> linarith)
    | (rcases le_total s r with h | h
       · left; constructor <;> linarith
       · right; constructor <;> linarith)

/-- Above a point of a prong the fork is a chain. -/
theorem total_above {x y₁ y₂ : E} (hx : 0 ≤ x.val.1 ∧ 0 ≤ x.val.2) (h₁ : x < y₁) (h₂ : x < y₂) :
    y₁ ≤ y₂ ∨ y₂ ≤ y₁ := by
  rw [lt_def, le_def, le_def] at h₁ h₂
  rw [le_def, le_def]
  rcases cases x with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
    rcases cases y₁ with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;>
    rcases cases y₂ with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
    simp only [st, pa, pb] at hx h₁ h₂ ⊢ <;>
    first
    | (left; constructor <;> linarith)
    | (right; constructor <;> linarith)
    | (rcases le_total s r with h | h
       · left; constructor <;> linarith
       · right; constructor <;> linarith)

theorem lt_iff' {p q : E} :
    p < q ↔ (p.val.1 ≤ q.val.1 ∧ p.val.2 ≤ q.val.2) ∧ (p.val.1 < q.val.1 ∨ p.val.2 < q.val.2) := by
  rw [lt_def, le_def, le_def, not_and_or, not_le, not_le]

theorem lt_of {p q : E} (h₁ : p.val.1 ≤ q.val.1) (h₂ : p.val.2 ≤ q.val.2)
    (h₃ : p.val.1 < q.val.1 ∨ p.val.2 < q.val.2) : p < q :=
  lt_iff'.2 ⟨⟨h₁, h₂⟩, h₃⟩

instance : DenselyOrdered E where
  dense a b hab := by
    rw [lt_iff'] at hab
    rcases cases a with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;>
      rcases cases b with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
      simp only [st, pa, pb] at hab <;>
      obtain ⟨⟨h1, h2⟩, h3⟩ := hab
    · have : s < t := h3.elim id id
      exact ⟨st ((s + t) / 2) (by linarith),
        lt_of (by simp only [st]; linarith) (by simp only [st]; linarith)
          (.inl (by simp only [st]; linarith)),
        lt_of (by simp only [st]; linarith) (by simp only [st]; linarith)
          (.inl (by simp only [st]; linarith))⟩
    · exact ⟨st (s / 2) (by linarith),
        lt_of (by simp only [st]; linarith) (by simp only [st]; linarith)
          (.inl (by simp only [st]; linarith)),
        lt_of (by simp only [st, pa]; linarith) (by simp only [st, pa]; linarith)
          (.inl (by simp only [st, pa]; linarith))⟩
    · exact ⟨st (s / 2) (by linarith),
        lt_of (by simp only [st]; linarith) (by simp only [st]; linarith)
          (.inl (by simp only [st]; linarith)),
        lt_of (by simp only [st, pb]; linarith) (by simp only [st, pb]; linarith)
          (.inl (by simp only [st, pb]; linarith))⟩
    · exact absurd h1 (by linarith)
    · have : s < t := h3.resolve_right (lt_irrefl 0)
      exact ⟨pa ((s + t) / 2) (by linarith),
        lt_of (by simp only [pa]; linarith) (by simp only [pa]; linarith)
          (.inl (by simp only [pa]; linarith)),
        lt_of (by simp only [pa]; linarith) (by simp only [pa]; linarith)
          (.inl (by simp only [pa]; linarith))⟩
    · exact absurd h1 (by linarith)
    · exact absurd h2 (by linarith)
    · exact absurd h2 (by linarith)
    · have : s < t := h3.resolve_left (lt_irrefl 0)
      exact ⟨pb ((s + t) / 2) (by linarith),
        lt_of (by simp only [pb]; linarith) (by simp only [pb]; linarith)
          (.inr (by simp only [pb]; linarith)),
        lt_of (by simp only [pb]; linarith) (by simp only [pb]; linarith)
          (.inr (by simp only [pb]; linarith))⟩

theorem locDirUp : LocDirUp E := by
  intro x y₁ y₂ h₁ h₂
  rcases total_below h₁ h₂ with h | h
  · exact ⟨y₂, h, le_rfl, h₂⟩
  · exact ⟨y₁, le_rfl, h, h₁⟩

theorem locDirDown : LocDirDown E := by
  intro x y₁ y₂ h₁ h₂
  by_cases h : y₁ ≤ y₂
  · exact ⟨y₁, h₁, le_rfl, h⟩
  by_cases h' : y₂ ≤ y₁
  · exact ⟨y₂, h₂, h', le_rfl⟩
  rcases cases x with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · -- two incomparable points above a point of the stem lie on the prongs
    refine ⟨st (t / 2) (by linarith), lt_of (by simp only [st]; linarith)
      (by simp only [st]; linarith) (.inl (by simp only [st]; linarith)), ?_, ?_⟩ <;>
      rw [le_def] at h h' ⊢ <;> rw [lt_iff'] at h₁ h₂ <;>
      rcases cases y₁ with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;>
      rcases cases y₂ with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
      simp only [st, pa, pb, not_and_or, not_le] at h h' h₁ h₂ ⊢ <;>
      first
      | (constructor <;> linarith)
      | (exfalso; rcases h with e | e <;> rcases h' with e' | e' <;> linarith)
  · exact absurd (total_above (by simp only [pa]; constructor <;> linarith) h₁ h₂)
      (by tauto)
  · exact absurd (total_above (by simp only [pb]; constructor <;> linarith) h₁ h₂)
      (by tauto)

/-- **Page 21.** The interval model of the fork satisfies F1–F5 and F′3. -/
@[montpellier "156-1, 21"]
theorem intervals_axioms : (intervals E).Axioms :=
  Folder156_1.intervals_axioms locDirDown locDirUp

/-- **Page 21.** The fork is not relatively directed upwards: a point of the stem is below a
point of each prong, and these have no common upper bound. -/
theorem not_relDirUp : ¬ RelDirUp E := by
  intro h
  obtain ⟨k, h1, h2⟩ := h (st (-1) (by norm_num)) (pa 1 one_pos) (pb 1 one_pos)
    (lt_of (by simp only [st, pa]; norm_num) (by simp only [st, pa]; norm_num)
      (.inl (by simp only [st, pa]; norm_num)))
    (lt_of (by simp only [st, pb]; norm_num) (by simp only [st, pb]; norm_num)
      (.inl (by simp only [st, pb]; norm_num)))
  rw [le_def] at h1 h2
  rcases cases k with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
    simp only [pa, pb, st] at h1 h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Page 21.** The interval model of the fork does not satisfy F6: the segments from a point
of the stem to a point of each prong define the same branch there, and no segment contains
both. So F1–F5 and F′3 do not imply F6, and the linear theorem of the page needs F6. -/
@[montpellier "156-1, 21"]
theorem not_F6 : ¬ (intervals E).F6 := fun h6 =>
  not_relDirUp (relDirUp_of_intervals_F6 locDirDown h6)

end Fork

/-! ## Graphs: the graph proposition (page 24) -/

section Graph

variable {V : Type*} (G : SimpleGraph V)

/-- The model of a simple graph (page 24): the lieux are the vertices, the segments the edges,
and an edge `{a, b}` has `{a, b}` both for lieux and for extremities. -/
def graphData : Data V G.edgeSet where
  car e := {v | v ∈ (e : Sym2 V)}
  bd e := {v | v ∈ (e : Sym2 V)}

variable {G}

theorem graphData_intr (e : G.edgeSet) : (graphData G).intr e = ∅ := Set.sdiff_self

theorem graphData_not_mem_intr {e : G.edgeSet} {z : V} : z ∉ (graphData G).intr e := by
  simp [graphData_intr]

theorem graphData_not_regular (z : V) : ¬ (graphData G).Regular z :=
  fun ⟨_, h⟩ => graphData_not_mem_intr h

theorem graphData_bd_of_mem {e : G.edgeSet} {x z : V} (hx : x ∈ (e : Sym2 V))
    (hz : z ∈ (e : Sym2 V)) (hne : x ≠ z) : (graphData G).bd e = {x, z} := by
  have he : (e : Sym2 V) = s(x, z) := (Sym2.mem_and_mem_iff hne).1 ⟨hx, hz⟩
  ext v
  simp [graphData, he]

theorem graphData_eq_of_bd {e e' : G.edgeSet} (h : (graphData G).bd e = (graphData G).bd e') :
    e = e' :=
  Subtype.ext (Sym2.ext fun v => Set.ext_iff.1 h v)

theorem graphData_exists_other {e : G.edgeSet} {x : V} (hx : x ∈ (e : Sym2 V)) :
    ∃ u ∈ (e : Sym2 V), u ≠ x :=
  ⟨Sym2.Mem.other hx, Sym2.other_mem hx, Sym2.other_ne (G.not_isDiag_of_mem_edgeSet e.property) hx⟩

/-- **The graph proposition** (page 24). A simple graph satisfies F1, F2 (its second clause
vacuously), the weak form of F2 a), F3, F′3, F4 and F5. -/
@[montpellier "156-1, 24"]
theorem graphData_weakAxioms : (graphData G).WeakAxioms where
  bd_pair e := by
    obtain ⟨x, hx⟩ : ∃ x, x ∈ (e : Sym2 V) := ⟨(e : Sym2 V).out.1, Sym2.out_fst_mem _⟩
    obtain ⟨u, hu, hux⟩ := graphData_exists_other hx
    exact ⟨x, u, hux.symm, graphData_bd_of_mem hx hu hux.symm⟩
  bd_sub _ := subset_rfl
  F1 e x hx z hz hzx := ⟨e, ⟨subset_rfl, graphData_bd_of_mem hx hz hzx.symm⟩,
    fun J hJ => graphData_eq_of_bd (hJ.2.trans (graphData_bd_of_mem hx hz hzx.symm).symm)⟩
  F2weak _ _ _ := fun ⟨_, h⟩ => absurd h graphData_not_mem_intr
  F2 _ _ _ _ _ hz := absurd hz graphData_not_mem_intr
  F3 I J x hxI hxJ := by
    obtain ⟨u, hu, hux⟩ := graphData_exists_other hxI
    obtain ⟨v, hv, hvx⟩ := graphData_exists_other hxJ
    refine ⟨u, hu, hux, v, hv, hvx, I, J, ⟨subset_rfl, graphData_bd_of_mem hxI hu hux.symm⟩,
      ⟨subset_rfl, graphData_bd_of_mem hxJ hv hvx.symm⟩, ?_⟩
    by_cases hIJ : I = J
    · exact Or.inl hIJ
    refine Or.inr (Subset.antisymm (fun w ⟨hwI, hwJ⟩ => ?_) ?_)
    · by_contra hw
      exact hIJ (graphData_eq_of_bd ((graphData_bd_of_mem hxI hwI (Ne.symm hw)).trans
        (graphData_bd_of_mem hxJ hwJ (Ne.symm hw)).symm))
    · rintro w rfl
      exact ⟨hxI, hxJ⟩
  F3' _ _ _ _ hu := absurd hu graphData_not_mem_intr
  F4 _ _ _ _ z hz := absurd hz (graphData_not_regular z)
  F5 x hx := absurd hx (graphData_not_regular x)

/-- In a graph no two segments define the same branch: `R_x` asks for a common interior lieu,
and there is none. -/
theorem graphData_not_sameBranch (x : V) (I J : G.edgeSet) : ¬ (graphData G).SameBranch x I J :=
  fun ⟨_, _, _, ⟨h, _⟩, _⟩ => graphData_not_mem_intr h

/-- **Page 24.** A simple graph satisfies F6, vacuously. -/
@[montpellier "156-1, 24"]
theorem graphData_F6 : (graphData G).F6 :=
  fun I J x hb => absurd hb (graphData_not_sameBranch x I J)

/-- A graph with an edge does not satisfy the repository's F2 a), `Axioms.F2_intr`: its
segments have no interior lieu. -/
theorem graphData_not_axioms (e : G.edgeSet) : ¬ (graphData G).Axioms := fun h => by
  obtain ⟨z, hz⟩ := h.F2_intr e
  exact graphData_not_mem_intr hz

/-- **Page 24.** The segments issued from `x` are in bijection with the neighbours of `x`: as no
two define the same branch (`graphData_not_sameBranch`), the number of branches at `x` is the
degree of `x`. -/
@[montpellier "156-1, 24"]
def graphDataSegsAtEquiv [DecidableEq V] (x : V) :
    {I : G.edgeSet // x ∈ (graphData G).bd I} ≃ G.neighborSet x where
  toFun I := G.incidenceSetEquivNeighborSet x ⟨I.val.val, I.val.property, I.property⟩
  invFun y := ⟨⟨_, ((G.incidenceSetEquivNeighborSet x).symm y).property.1⟩,
    ((G.incidenceSetEquivNeighborSet x).symm y).property.2⟩
  left_inv I := by simp
  right_inv y := (G.incidenceSetEquivNeighborSet x).apply_symm_apply y

end Graph

namespace Data

variable {L S : Type*} {M : Data L S}

/-- **Page 24, converse.** In a model of the weak axioms without interior lieux, a segment is
determined by its extremities. -/
theorem WeakAxioms.noDigon_of_car_eq_bd (hM : M.WeakAxioms) (h : ∀ I, M.car I = M.bd I) :
    M.NoDigon := by
  intro J J' hJJ'
  obtain ⟨x, y, hxy, hJ⟩ := hM.bd_pair J
  have hx : x ∈ M.bd J := by rw [hJ]; simp
  have hy : y ∈ M.car J := by rw [h, hJ]; simp
  exact (hM.F1 J x hx y hy hxy.symm).unique ⟨subset_rfl, hJ⟩
    ⟨by rw [h, h, hJJ'], hJJ'.symm.trans hJ⟩

/-- The graph of a model: two lieux are adjacent if they are the extremities of a segment. -/
def adjGraph (M : Data L S) : SimpleGraph L where
  Adj a b := a ≠ b ∧ ∃ I, M.bd I = {a, b}
  symm := ⟨fun _ _ ⟨h, I, hI⟩ => ⟨h.symm, I, by rw [hI, pair_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The extremities of a segment, as an unordered pair. -/
noncomputable def bdSym (hM : M.WeakAxioms) (I : S) : Sym2 L :=
  s((hM.bd_pair I).choose, (hM.bd_pair I).choose_spec.choose)

theorem mem_bdSym (hM : M.WeakAxioms) (I : S) (v : L) : v ∈ bdSym hM I ↔ v ∈ M.bd I := by
  rw [(hM.bd_pair I).choose_spec.choose_spec.2]
  simp [bdSym]

theorem bdSym_mem_edgeSet (hM : M.WeakAxioms) (I : S) : bdSym hM I ∈ M.adjGraph.edgeSet :=
  ⟨(hM.bd_pair I).choose_spec.choose_spec.1, I, (hM.bd_pair I).choose_spec.choose_spec.2⟩

/-- **The graph proposition, converse** (page 24). In a model of the weak axioms without
interior lieux, the segments are in bijection with the edges of the graph of the model: such a
model is a simple graph. -/
@[montpellier "156-1, 24"]
noncomputable def WeakAxioms.graphEquiv (hM : M.WeakAxioms) (h : ∀ I, M.car I = M.bd I) :
    S ≃ M.adjGraph.edgeSet :=
  Equiv.ofBijective (fun I => ⟨bdSym hM I, bdSym_mem_edgeSet hM I⟩) <| by
    constructor
    · intro I J hIJ
      refine hM.noDigon_of_car_eq_bd h I J (Set.ext fun v => ?_)
      rw [← mem_bdSym hM, ← mem_bdSym hM]
      exact iff_of_eq (congrArg (v ∈ ·) (congrArg Subtype.val hIJ))
    · rintro ⟨e, he⟩
      revert he
      refine Sym2.ind (fun a b he => ?_) e
      obtain ⟨-, I, hI⟩ := he
      refine ⟨I, Subtype.ext (Sym2.ext fun v => ?_)⟩
      rw [mem_bdSym, hI]
      simp

end Data

end Grothendieck.Folder156_1
