/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_1Orientation
import Grothendieck.Attr

/-!
# Folder 156-1, the orientation theorem (pages 15–17): a non-orientable model

The Théorème of pages 15–17 (`Data.Theorem16`) says that a regular connected model of F1–F5
(with F′3) is orientable. The page has no proof: « Si c'était faux, il faudrait le mettre en
axiome ». In a model each segment, with the order of page 11, is a dense poset locally directed
both ways, and need not be totally ordered (`Diamond.example_segModel`). This lets a loop of
segments reverse the order.

## Main results

* `Moebius.model`: a Lorentzian Möbius band. Take the strip `|t| < 1/4` of `ℚ²` with the open
  cone order of `Diamond` (`p ≺ q` iff `|q₂ − p₂| < q₁ − p₁`), and the interval model on it
  (`intervals_axioms`). The lieux are the points of the strip modulo
  `g : (t, y) ↦ (−t, y + 1)`, which reverses the order. The segments are the images of the
  intervals `[a, b]`, `a ≺ b`.
* `Moebius.axioms`, `Moebius.isRegularModel`, `Moebius.isConnectedModel`: the model satisfies
  F1–F5 and F′3, and it is regular and connected. Every interval has height `< 1/2`, so `g` moves
  no point of one interval, or of two intervals through a common point, into the same one. The
  axioms then pass from the interval model to the quotient.
* `Moebius.not_orientable`, `Moebius.not_theorem16`: the model is not orientable. The intervals
  `D y` from `(−1/8, y)` to `(1/8, y)` are linked by the relation `R` of page 16, extremity to
  extremity, as `y` runs from `0` to `1`. Then `g` carries the lower end of `D 0` to the upper end
  of `D 1 = D 0`. So the two extremities of one segment are in the same class. The Théorème of
  pages 15–17, which the page puts forward with a reserve (« Si c'était faux, il faudrait le
  mettre en axiome »), fails for this model, and so does the axiom the page would posit in its
  place (`Data.Axioms.orientable_iff`).
-/

@[expose] public section

namespace Grothendieck.Folder156_1

open Set Relation

namespace Moebius

open Diamond (cone cone_trans cone_irrefl cone_asymm)

/-- The strip `|t| < 1/4` of `ℚ²`. -/
def Strip : Type := {p : ℚ × ℚ // -1 / 4 < p.1 ∧ p.1 < 1 / 4}

/-- The time coordinate. -/
def tt (p : Strip) : ℚ := p.val.1

/-- The space coordinate. -/
def yy (p : Strip) : ℚ := p.val.2

theorem tt_lt (p : Strip) : tt p < 1 / 4 := p.property.2

theorem lt_tt (p : Strip) : -1 / 4 < tt p := p.property.1

theorem ext' {p q : Strip} (h1 : tt p = tt q) (h2 : yy p = yy q) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

instance : PartialOrder Strip where
  le a b := a = b ∨ cone a.val b.val
  le_refl _ := Or.inl rfl
  le_trans a b c := by
    rintro (h | h) (h' | h')
    · exact Or.inl (h.trans h')
    · exact Or.inr (by rw [h]; exact h')
    · exact Or.inr (by rw [← h']; exact h)
    · exact Or.inr (cone_trans h h')
  le_antisymm a b := by
    rintro (h | h) (h' | h')
    · exact h
    · exact h
    · exact h'.symm
    · exact absurd h' (cone_asymm h)

theorem le_def {a b : Strip} : a ≤ b ↔ a = b ∨ cone a.val b.val := Iff.rfl

theorem lt_iff {a b : Strip} : a < b ↔ cone a.val b.val :=
  lt_iff_le_and_ne.trans ⟨fun ⟨h, hne⟩ => h.resolve_left hne,
    fun h => ⟨Or.inr h, by rintro rfl; exact cone_irrefl _ h⟩⟩

/-- `a ≤ b` bounds the change of space coordinate by the change of time coordinate. -/
theorem le_bound {a b : Strip} (h : a ≤ b) :
    yy b - yy a ≤ tt b - tt a ∧ yy a - yy b ≤ tt b - tt a := by
  rcases h with rfl | h
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨h.1.le, h.2.le⟩

/-- Two points of an interval differ by less than `1/2` in space. -/
theorem diam {a b w w' : Strip} (h1 : a ≤ w) (h2 : w ≤ b) (h3 : a ≤ w') (h4 : w' ≤ b) :
    yy w - yy w' < 1 / 2 := by
  have e1 := le_bound h1
  have e2 := le_bound h2
  have e3 := le_bound h3
  have e4 := le_bound h4
  have := tt_lt b
  have := lt_tt a
  linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

/-- A point of `ℚ²` strictly between two points of the strip in the cone order. -/
def mid (m : ℚ × ℚ) (a b : Strip) (h1 : cone a.val m) (h2 : cone m b.val) : Strip :=
  ⟨m, by have := h1.1; have := h1.2; have := a.property.1; linarith,
    by have := h2.1; have := h2.2; have := b.property.2; linarith⟩

instance : DenselyOrdered Strip := ⟨fun a b hab => by
  have h := lt_iff.1 hab
  have hm : cone a.val ((a.val.1 + b.val.1) / 2, (a.val.2 + b.val.2) / 2) ∧
      cone ((a.val.1 + b.val.1) / 2, (a.val.2 + b.val.2) / 2) b.val := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith [h.1, h.2]
  exact ⟨mid _ a b hm.1 hm.2, lt_iff.2 hm.1, lt_iff.2 hm.2⟩⟩

theorem locDirDown : LocDirDown Strip := by
  intro x y₁ y₂ h₁ h₂
  have g₁ := Diamond.gap_pos (lt_iff.1 h₁)
  have g₂ := Diamond.gap_pos (lt_iff.1 h₂)
  obtain ⟨ε, hε, e₁, e₂⟩ :
      ∃ ε : ℚ, 0 < ε ∧ ε < Diamond.gap x.val y₁.val ∧ ε < Diamond.gap x.val y₂.val :=
    ⟨min (Diamond.gap x.val y₁.val) (Diamond.gap x.val y₂.val) / 2, by
      have := lt_min g₁ g₂; linarith, by
      have := min_le_left (Diamond.gap x.val y₁.val) (Diamond.gap x.val y₂.val); linarith, by
      have := min_le_right (Diamond.gap x.val y₁.val) (Diamond.gap x.val y₂.val); linarith⟩
  obtain ⟨k₁, k₂⟩ := Diamond.shift_up hε e₁
  exact ⟨mid _ x y₁ k₁ k₂, lt_iff.2 k₁, Or.inr k₂, Or.inr (Diamond.shift_up hε e₂).2⟩

theorem locDirUp : LocDirUp Strip := by
  intro x y₁ y₂ h₁ h₂
  have g₁ := Diamond.gap_pos (lt_iff.1 h₁)
  have g₂ := Diamond.gap_pos (lt_iff.1 h₂)
  obtain ⟨ε, hε, e₁, e₂⟩ :
      ∃ ε : ℚ, 0 < ε ∧ ε < Diamond.gap y₁.val x.val ∧ ε < Diamond.gap y₂.val x.val :=
    ⟨min (Diamond.gap y₁.val x.val) (Diamond.gap y₂.val x.val) / 2, by
      have := lt_min g₁ g₂; linarith, by
      have := min_le_left (Diamond.gap y₁.val x.val) (Diamond.gap y₂.val x.val); linarith, by
      have := min_le_right (Diamond.gap y₁.val x.val) (Diamond.gap y₂.val x.val); linarith⟩
  obtain ⟨k₁, k₂⟩ := Diamond.shift_down hε e₁
  exact ⟨mid _ y₁ x k₁ k₂, Or.inr k₁, Or.inr (Diamond.shift_down hε e₂).1, lt_iff.2 k₂⟩

/-- The interval model on the strip. -/
abbrev N : Data Strip (Seg Strip) := intervals Strip

theorem hN : N.Axioms := intervals_axioms locDirDown locDirUp

/-- Every point of the strip is interior to an interval. -/
theorem regN (w : Strip) : N.Regular w := by
  set ε := min (tt w + 1 / 4) (1 / 4 - tt w) / 2 with hε
  have h0 : 0 < ε := by
    have := lt_tt w; have := tt_lt w
    have := lt_min (show 0 < tt w + 1 / 4 by linarith) (show 0 < 1 / 4 - tt w by linarith)
    linarith
  have h1 : ε < tt w + 1 / 4 := by
    have := min_le_left (tt w + 1 / 4) (1 / 4 - tt w); linarith
  have h2 : ε < 1 / 4 - tt w := by
    have := min_le_right (tt w + 1 / 4) (1 / 4 - tt w); linarith
  let a : Strip := ⟨(tt w - ε, yy w), by dsimp only; linarith, by dsimp only; linarith⟩
  let b : Strip := ⟨(tt w + ε, yy w), by dsimp only; linarith, by dsimp only; linarith⟩
  have ha : cone a.val w.val := ⟨by change yy w - yy w < tt w - (tt w - ε); linarith,
    by change yy w - yy w < tt w - (tt w - ε); linarith⟩
  have hb : cone w.val b.val := ⟨by change yy w - yy w < tt w + ε - tt w; linarith,
    by change yy w - yy w < tt w + ε - tt w; linarith⟩
  exact ⟨⟨(a, b), lt_iff.2 (cone_trans ha hb)⟩, intervals_intr.2 ⟨lt_iff.2 ha, lt_iff.2 hb⟩⟩

/-! ### The shift `g : (t, y) ↦ (−t, y + 1)` and its powers -/

/-- The sign `(−1)ⁿ`. -/
def sg (n : ℤ) : ℚ := if Even n then 1 else -1

theorem sg_even {n : ℤ} (h : Even n) : sg n = 1 := by simp only [sg, h, ↓reduceIte]

theorem sg_odd {n : ℤ} (h : ¬ Even n) : sg n = -1 := by simp only [sg, h, ↓reduceIte]

theorem sg_mul (n m : ℤ) : sg m * sg n = sg (n + m) := by
  by_cases hn : Even n <;> by_cases hm : Even m
  · rw [sg_even hn, sg_even hm, sg_even (hn.add hm)]; norm_num
  · rw [sg_even hn, sg_odd hm, sg_odd (fun h => hm (by simpa [hn] using Int.even_add.1 h))]
    norm_num
  · rw [sg_odd hn, sg_even hm, sg_odd (fun h => hn (by simpa [hm] using Int.even_add.1 h))]
    norm_num
  · rw [sg_odd hn, sg_odd hm, sg_even (Int.even_add.2 (iff_of_false hn hm))]; norm_num

theorem sg_cases (n : ℤ) : sg n = 1 ∨ sg n = -1 := by
  by_cases h : Even n
  · exact Or.inl (sg_even h)
  · exact Or.inr (sg_odd h)

/-- `gⁿ`. -/
def gp (n : ℤ) (p : Strip) : Strip :=
  ⟨(sg n * tt p, yy p + n), by
    rcases sg_cases n with h | h <;> rw [h] <;> have := lt_tt p <;> have := tt_lt p <;>
      linarith, by
    rcases sg_cases n with h | h <;> rw [h] <;> have := lt_tt p <;> have := tt_lt p <;>
      linarith⟩

theorem tt_gp (n : ℤ) (p : Strip) : tt (gp n p) = sg n * tt p := rfl

theorem yy_gp (n : ℤ) (p : Strip) : yy (gp n p) = yy p + n := rfl

theorem gp_zero (p : Strip) : gp 0 p = p :=
  ext' (by rw [tt_gp, sg_even (by decide), one_mul]) (by rw [yy_gp]; push_cast; ring)

theorem gp_gp (n m : ℤ) (p : Strip) : gp m (gp n p) = gp (n + m) p :=
  ext' (by rw [tt_gp, tt_gp, tt_gp, ← mul_assoc, sg_mul])
    (by rw [yy_gp, yy_gp, yy_gp]; push_cast; ring)

theorem gp_neg (n : ℤ) (p : Strip) : gp (-n) (gp n p) = p := by
  rw [gp_gp, add_neg_cancel, gp_zero]

theorem gp_injective (n : ℤ) : Function.Injective (gp n) := fun p q h => by
  rw [← gp_neg n p, h, gp_neg]

/-- `gⁿ` preserves the cone for `n` even and reverses it for `n` odd. -/
theorem cone_gp (n : ℤ) (a b : Strip) :
    cone (gp n a).val (gp n b).val ↔
      (sg n = 1 ∧ cone a.val b.val) ∨ (sg n = -1 ∧ cone b.val a.val) := by
  change ((gp n b).val.2 - (gp n a).val.2 < (gp n b).val.1 - (gp n a).val.1 ∧ _) ↔ _
  change (yy (gp n b) - yy (gp n a) < tt (gp n b) - tt (gp n a) ∧
      yy (gp n a) - yy (gp n b) < tt (gp n b) - tt (gp n a)) ↔
    (sg n = 1 ∧ (yy b - yy a < tt b - tt a ∧ yy a - yy b < tt b - tt a)) ∨
      (sg n = -1 ∧ (yy a - yy b < tt a - tt b ∧ yy b - yy a < tt a - tt b))
  rw [tt_gp, tt_gp, yy_gp, yy_gp]
  rcases sg_cases n with h | h <;> rw [h]
  · refine ⟨fun ⟨h1, h2⟩ => Or.inl ⟨rfl, by linarith, by linarith⟩, ?_⟩
    rintro (⟨-, h1, h2⟩ | ⟨e, -⟩)
    · exact ⟨by linarith, by linarith⟩
    · norm_num at e
  · refine ⟨fun ⟨h1, h2⟩ => Or.inr ⟨rfl, by linarith, by linarith⟩, ?_⟩
    rintro (⟨e, -⟩ | ⟨-, h1, h2⟩)
    · norm_num at e
    · exact ⟨by linarith, by linarith⟩

theorem le_gp (n : ℤ) {a b : Strip} :
    gp n a ≤ gp n b ↔ (sg n = 1 ∧ a ≤ b) ∨ (sg n = -1 ∧ b ≤ a) := by
  rw [le_def, le_def, le_def, cone_gp, (gp_injective n).eq_iff]
  rcases sg_cases n with h | h <;> rw [h] <;> norm_num
  rw [eq_comm]

/-- The interval between two points, in either order. -/
def sIcc (u v : Strip) : Set Strip := {w | (u ≤ w ∧ w ≤ v) ∨ (v ≤ w ∧ w ≤ u)}

theorem mem_sIcc_gp (n : ℤ) {u v w : Strip} : gp n w ∈ sIcc (gp n u) (gp n v) ↔ w ∈ sIcc u v := by
  simp only [sIcc, mem_ofPred_eq, le_gp]
  rcases sg_cases n with h | h <;> simp only [h, true_and] <;> norm_num
  tauto

theorem sIcc_comm (u v : Strip) : sIcc u v = sIcc v u := by
  ext w; simp only [sIcc, mem_ofPred_eq]; tauto

theorem sIcc_of_le {u v : Strip} (h : u ≤ v) : sIcc u v = Icc u v := by
  ext w
  simp only [sIcc, mem_ofPred_eq, mem_Icc]
  refine ⟨fun h' => h'.elim id fun ⟨h1, h2⟩ => ?_, Or.inl⟩
  have e : u = v := le_antisymm h (h1.trans h2)
  subst e
  exact ⟨h1, h2⟩

theorem sIcc_subset {a b u v : Strip} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    sIcc u v ⊆ Icc a b := by
  rintro w (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨hu.1.trans h1, h2.trans hv.2⟩
  · exact ⟨hv.1.trans h1, h2.trans hu.2⟩

/-! ### The lieux: the strip modulo `g` -/

/-- `p ∼ q` iff `q = gⁿ p` for some `n`. -/
def rel : Setoid Strip where
  r p q := ∃ n, q = gp n p
  iseqv := ⟨fun p => ⟨0, (gp_zero p).symm⟩, fun ⟨n, h⟩ => ⟨-n, by rw [h, gp_neg]⟩,
    fun ⟨n, h⟩ ⟨m, h'⟩ => ⟨n + m, by rw [h', h, gp_gp]⟩⟩

/-- The lieux of the Möbius band. -/
def Pt : Type := Quotient rel

/-- The projection. -/
def pr (p : Strip) : Pt := Quotient.mk rel p

theorem pr_eq_iff {p q : Strip} : pr p = pr q ↔ ∃ n, q = gp n p := Quotient.eq (r := rel)

theorem pr_gp (n : ℤ) (p : Strip) : pr (gp n p) = pr p :=
  pr_eq_iff.2 ⟨-n, (gp_neg n p).symm⟩

theorem pr_surjective : Function.Surjective pr := Quotient.mk_surjective

/-- Two points closer than `1` in space with the same image are equal. -/
theorem eq_of_pr_eq {u v : Strip} (h : pr u = pr v) (h1 : yy v - yy u < 1)
    (h2 : yy u - yy v < 1) : u = v := by
  obtain ⟨n, rfl⟩ := pr_eq_iff.1 h
  rw [yy_gp] at h1 h2
  have a : (n : ℚ) < 1 := by linarith
  have b : (-1 : ℚ) < n := by linarith
  have a' : n < 1 := by exact_mod_cast a
  have b' : -1 < n := by exact_mod_cast b
  have : n = 0 := by omega
  rw [this, gp_zero]

/-! ### The segments -/

/-- The segments of the Möbius band: the images of the intervals of the strip, given by their
lieux and their extremities. -/
def Sg : Type := {J : Set Pt × Set Pt // ∃ p : Seg Strip, J = (pr '' N.car p, pr '' N.bd p)}

/-- **The Möbius band** as a model: lieux `Pt`, segments `Sg`. -/
def model : Data Pt Sg where
  car J := J.val.1
  bd J := J.val.2

/-- The segment image of an interval. -/
def mk (p : Seg Strip) : Sg := ⟨(pr '' N.car p, pr '' N.bd p), p, rfl⟩

theorem car_mk (p : Seg Strip) : model.car (mk p) = pr '' N.car p := rfl

theorem bd_mk (p : Seg Strip) : model.bd (mk p) = pr '' N.bd p := rfl

theorem exists_mk (J : Sg) : ∃ p, J = mk p := by
  obtain ⟨_, p, rfl⟩ := J
  exact ⟨p, rfl⟩

theorem mk_eq {p q : Seg Strip} (h1 : pr '' N.car p = pr '' N.car q)
    (h2 : pr '' N.bd p = pr '' N.bd q) : mk p = mk q :=
  Subtype.ext (Prod.ext h1 h2)

theorem car_Icc (p : Seg Strip) : N.car p = Icc p.val.1 p.val.2 := rfl

theorem car_sIcc (p : Seg Strip) : N.car p = sIcc p.val.1 p.val.2 :=
  (sIcc_of_le p.property.le).symm

theorem bd_sub_car (p : Seg Strip) : N.bd p ⊆ N.car p := hN.bd_sub p

theorem fst_mem (p : Seg Strip) : p.val.1 ∈ N.car p := ⟨le_rfl, p.property.le⟩

theorem snd_mem (p : Seg Strip) : p.val.2 ∈ N.car p := ⟨p.property.le, le_rfl⟩

/-- Two intervals through a common point carry no two distinct points with the same image. -/
theorem eq_of_common {p q : Seg Strip} {w v v' : Strip} (hwp : w ∈ N.car p) (hwq : w ∈ N.car q)
    (hv : v ∈ N.car p) (hv' : v' ∈ N.car q) (h : pr v = pr v') : v = v' :=
  eq_of_pr_eq h (by linarith [diam hv'.1 hv'.2 hwq.1 hwq.2, diam hwp.1 hwp.2 hv.1 hv.2])
    (by linarith [diam hv.1 hv.2 hwp.1 hwp.2, diam hwq.1 hwq.2 hv'.1 hv'.2])

theorem eq_of_mem {p : Seg Strip} {v v' : Strip} (hv : v ∈ N.car p) (hv' : v' ∈ N.car p)
    (h : pr v = pr v') : v = v' :=
  eq_of_common hv hv hv hv' h

theorem mem_of_pr_mem {p : Seg Strip} {A : Set Strip} {x : Strip} (hx : x ∈ N.car p)
    (hA : A ⊆ N.car p) (h : pr x ∈ pr '' A) : x ∈ A := by
  obtain ⟨a, ha, e⟩ := h
  exact (eq_of_mem (hA ha) hx e) ▸ ha

theorem image_inter {p q : Seg Strip} {w : Strip} (hwp : w ∈ N.car p) (hwq : w ∈ N.car q)
    {A B : Set Strip} (hA : A ⊆ N.car p) (hB : B ⊆ N.car q) :
    pr '' A ∩ pr '' B = pr '' (A ∩ B) := by
  refine Subset.antisymm ?_ (image_inter_subset _ _ _)
  rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, e⟩⟩
  have := eq_of_common hwp hwq (hA ha) (hB hb) e.symm
  subst this
  exact ⟨a, ⟨ha, hb⟩, rfl⟩

theorem exists_seg {u v : Strip} (hne : u ≠ v) (hc : u ≤ v ∨ v ≤ u) :
    ∃ p : Seg Strip, N.car p = sIcc u v ∧ N.bd p = {u, v} := by
  rcases hc with h | h
  · exact ⟨⟨(u, v), lt_of_le_of_ne h hne⟩, (sIcc_of_le h).symm, rfl⟩
  · exact ⟨⟨(v, u), lt_of_le_of_ne h (Ne.symm hne)⟩, by rw [sIcc_comm, sIcc_of_le h]; rfl,
      pair_comm v u⟩

theorem image_sIcc_gp (n : ℤ) (u v : Strip) : pr '' sIcc (gp n u) (gp n v) = pr '' sIcc u v := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨gp (-n) w, ?_, pr_gp _ _⟩
    rw [← mem_sIcc_gp n, gp_gp, neg_add_cancel, gp_zero]
    exact hw
  · rintro ⟨w, hw, rfl⟩
    exact ⟨gp n w, (mem_sIcc_gp n).2 hw, pr_gp _ _⟩

theorem image_pair_gp (n : ℤ) (u v : Strip) : pr '' {gp n u, gp n v} = pr '' {u, v} := by
  rw [image_pair, image_pair, pr_gp, pr_gp]

theorem comparable_gp (n : ℤ) {u v : Strip} (h : u ≤ v ∨ v ≤ u) :
    gp n u ≤ gp n v ∨ gp n v ≤ gp n u := by
  have hv : v ∈ sIcc u v := h.elim (fun h => Or.inl ⟨h, le_rfl⟩) (fun h => Or.inr ⟨le_rfl, h⟩)
  rcases (mem_sIcc_gp n).2 hv with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

/-- A segment through `pr w` is the image of an interval through `w`. -/
theorem lift_point {J : Sg} {w : Strip} (h : pr w ∈ model.car J) :
    ∃ p, J = mk p ∧ w ∈ N.car p := by
  obtain ⟨p0, rfl⟩ := exists_mk J
  obtain ⟨w0, hw0, e⟩ := h
  obtain ⟨n, rfl⟩ := pr_eq_iff.1 e
  have hne : gp n p0.val.1 ≠ gp n p0.val.2 := fun h => p0.property.ne (gp_injective n h)
  obtain ⟨p, hc, hb⟩ := exists_seg hne (comparable_gp n (Or.inl p0.property.le))
  refine ⟨p, (mk_eq ?_ ?_).symm, ?_⟩
  · rw [hc, image_sIcc_gp, car_sIcc]
  · rw [hb, image_pair_gp]
    rfl
  · rw [hc]
    exact (mem_sIcc_gp n).2 (by rw [← car_sIcc]; exact hw0)

/-- A segment inside the image of an interval is the image of an interval inside it. -/
theorem lift_sub {p q : Seg Strip} (h : model.car (mk q) ⊆ model.car (mk p)) :
    ∃ q', mk q' = mk q ∧ N.car q' ⊆ N.car p := by
  obtain ⟨c', hc', ec⟩ := h ⟨q.val.1, fst_mem q, rfl⟩
  obtain ⟨d', hd', ed⟩ := h ⟨q.val.2, snd_mem q, rfl⟩
  obtain ⟨n, hn⟩ := pr_eq_iff.1 ec
  obtain ⟨m, hm⟩ := pr_eq_iff.1 ed
  have e1 := diam (fst_mem q).1 (fst_mem q).2 (snd_mem q).1 (snd_mem q).2
  have e2 := diam (snd_mem q).1 (snd_mem q).2 (fst_mem q).1 (fst_mem q).2
  have e3 := diam hc'.1 hc'.2 hd'.1 hd'.2
  have e4 := diam hd'.1 hd'.2 hc'.1 hc'.2
  have y1 : yy q.val.1 = yy c' + n := by rw [hn, yy_gp]
  have y2 : yy q.val.2 = yy d' + m := by rw [hm, yy_gp]
  have hnm : m = n := by
    have a : ((n - m : ℤ) : ℚ) < 1 := by push_cast; linarith
    have b : (-1 : ℚ) < ((n - m : ℤ) : ℚ) := by push_cast; linarith
    have a' : n - m < 1 := by exact_mod_cast a
    have b' : -1 < n - m := by exact_mod_cast b
    omega
  subst hnm
  have hc'' : c' = gp (-m) q.val.1 := by rw [hn, gp_neg]
  have hd'' : d' = gp (-m) q.val.2 := by rw [hm, gp_neg]
  have hne : c' ≠ d' := fun e => q.property.ne (by rw [hn, hm, e])
  have hcmp : c' ≤ d' ∨ d' ≤ c' := by
    rw [hc'', hd'']
    exact comparable_gp (-m) (Or.inl q.property.le)
  obtain ⟨q', hc, hb⟩ := exists_seg hne hcmp
  refine ⟨q', mk_eq ?_ ?_, ?_⟩
  · rw [hc, hc'', hd'', image_sIcc_gp, car_sIcc]
  · rw [hb, hc'', hd'', image_pair_gp]
    rfl
  · rw [hc]
    exact sIcc_subset hc' hd'

/-- Inside an interval, extremities are read off their images. -/
theorem bd_eq_of_image {p q : Seg Strip} {e w : Strip} (hsub : N.car q ⊆ N.car p)
    (he : e ∈ N.car p) (hw : w ∈ N.car p) (hb : pr '' N.bd q = {pr e, pr w}) :
    N.bd q = {e, w} := by
  have hbq : N.bd q ⊆ N.car p := (bd_sub_car q).trans hsub
  ext b
  constructor
  · intro hb'
    have : pr b ∈ ({pr e, pr w} : Set Pt) := hb ▸ mem_image_of_mem pr hb'
    simp only [mem_insert_iff, mem_singleton_iff] at this
    rcases this with h | h
    · exact Or.inl (eq_of_mem (hbq hb') he h)
    · exact Or.inr (eq_of_mem (hbq hb') hw h)
  · intro hb'
    have hb'' : pr b ∈ pr '' N.bd q := by
      rw [hb]
      rcases hb' with rfl | hb'
      · exact Or.inl rfl
      · rw [mem_singleton_iff.1 hb']
        exact Or.inr rfl
    have hbp : b ∈ N.car p := by
      rcases hb' with rfl | hb'
      · exact he
      · rw [mem_singleton_iff.1 hb']
        exact hw
    exact mem_of_pr_mem hbp hbq hb''

/-- A sub-segment of the image of an interval, with extremities given by points of it. -/
theorem lift_isSub {p : Seg Strip} {e w : Strip} {J : Sg} (he : e ∈ N.car p) (hw : w ∈ N.car p)
    (h : model.IsSub (mk p) (pr e) (pr w) J) : ∃ q, J = mk q ∧ N.IsSub p e w q := by
  obtain ⟨q0, rfl⟩ := exists_mk J
  obtain ⟨q, hq, hsub⟩ := lift_sub h.1
  refine ⟨q, hq.symm, hsub, bd_eq_of_image hsub he hw ?_⟩
  rw [← bd_mk, hq]
  exact h.2

theorem isSub_mk {p q : Seg Strip} {e w : Strip} (h : N.IsSub p e w q) :
    model.IsSub (mk p) (pr e) (pr w) (mk q) :=
  ⟨image_mono h.1, by rw [bd_mk, h.2, image_pair]⟩

/-- The extremities of the image of an interval, read through a point of it. -/
theorem mem_bd_of_pr {p : Seg Strip} {e : Strip} (he : e ∈ N.car p)
    (h : pr e ∈ model.bd (mk p)) : e ∈ N.bd p :=
  mem_of_pr_mem he (bd_sub_car p) h

theorem pr_mem_intr {p : Seg Strip} {w : Strip} (hw : w ∈ N.intr p) :
    pr w ∈ model.intr (mk p) :=
  ⟨mem_image_of_mem pr hw.1, fun h => hw.2 (mem_bd_of_pr hw.1 h)⟩

theorem mem_intr_of_pr {p : Seg Strip} {w : Strip} (hw : w ∈ N.car p)
    (h : pr w ∈ model.intr (mk p)) : w ∈ N.intr p :=
  ⟨hw, fun hb => h.2 (mem_image_of_mem pr hb)⟩

/-- An extremity of the image of an interval is the image of an extremity, and the other
extremity is then determined. -/
theorem bd_split {p : Seg Strip} {x z : Pt} {w : Strip} (hb : model.bd (mk p) = {x, z})
    (hw : w ∈ N.bd p) (hz : pr w = z) : ∃ e, N.bd p = {e, w} ∧ pr e = x := by
  rcases intervals_mem_bd.1 hw with rfl | rfl
  · refine ⟨p.val.2, pair_comm _ _, ?_⟩
    have h2 : pr p.val.2 ∈ ({x, z} : Set Pt) := hb ▸ mem_image_of_mem pr (Or.inr rfl)
    rcases h2 with h2 | h2
    · exact h2
    · rw [mem_singleton_iff, ← hz] at h2
      exact absurd (eq_of_mem (snd_mem p) (fst_mem p) h2) p.property.ne'
  · refine ⟨p.val.1, rfl, ?_⟩
    have h1 : pr p.val.1 ∈ ({x, z} : Set Pt) := hb ▸ mem_image_of_mem pr (Or.inl rfl)
    rcases h1 with h1 | h1
    · exact h1
    · rw [mem_singleton_iff, ← hz] at h1
      exact absurd (eq_of_mem (fst_mem p) (snd_mem p) h1) p.property.ne

theorem model_bd_sub (J : Sg) : model.bd J ⊆ model.car J := by
  obtain ⟨p, rfl⟩ := exists_mk J
  exact image_mono (bd_sub_car p)

/-- The branches at an extremity are read on the intervals. -/
theorem sameBranch_iff {p q : Seg Strip} {e : Strip} (hp : e ∈ N.bd p) (hq : e ∈ N.bd q) :
    model.SameBranch (pr e) (mk p) (mk q) ↔ N.SameBranch e p q := by
  have hep := bd_sub_car p hp
  have heq := bd_sub_car q hq
  constructor
  · rintro ⟨-, -, z, ⟨hzp, hzq⟩, K, hKp, hKq⟩
    obtain ⟨w, hw, rfl⟩ := hzp.1
    obtain ⟨w', hw', e'⟩ := hzq.1
    have := eq_of_common hep heq hw hw' e'.symm
    subst this
    obtain ⟨k1, rfl, hk1⟩ := lift_isSub hep hw hKp
    obtain ⟨k2, -, hk2⟩ := lift_isSub heq hw' hKq
    have hk : k2 = k1 := intervals_noDigon k2 k1 (hk2.2.trans hk1.2.symm)
    subst hk
    exact ⟨hp, hq, w, ⟨mem_intr_of_pr hw hzp, mem_intr_of_pr hw' hzq⟩, k2, hk1, hk2⟩
  · rintro ⟨-, -, z, ⟨hzp, hzq⟩, K, hKp, hKq⟩
    exact ⟨mem_image_of_mem pr hp, mem_image_of_mem pr hq, pr z,
      ⟨pr_mem_intr hzp, pr_mem_intr hzq⟩, mk K, isSub_mk hKp, isSub_mk hKq⟩

/-- **The Möbius band satisfies F1–F5 and F′3.** -/
theorem axioms : model.Axioms where
  bd_pair J := by
    obtain ⟨p, rfl⟩ := exists_mk J
    exact ⟨pr p.val.1, pr p.val.2,
      fun h => p.property.ne (eq_of_mem (fst_mem p) (snd_mem p) h), image_pair _ _ _⟩
  bd_sub := model_bd_sub
  F1 I x hx z hz hzx := by
    obtain ⟨p, rfl⟩ := exists_mk I
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hz
    have hwe : w ≠ e := fun h => hzx (h ▸ rfl)
    obtain ⟨K, hK, hKu⟩ := hN.F1 p e he w hw hwe
    refine ⟨mk K, isSub_mk hK, fun J hJ => ?_⟩
    obtain ⟨q, rfl, hq⟩ := lift_isSub (bd_sub_car p he) hw hJ
    rw [hKu q hq]
  F2_intr I := by
    obtain ⟨p, rfl⟩ := exists_mk I
    obtain ⟨w, hw⟩ := hN.F2_intr p
    exact ⟨pr w, pr_mem_intr hw⟩
  F2 I x y z hI hz Jx Jy hJx hJy := by
    obtain ⟨p, rfl⟩ := exists_mk I
    obtain ⟨w, hw, rfl⟩ := hz.1
    have hwi : w ∈ N.intr p := mem_intr_of_pr hw hz
    obtain ⟨ex, hex, rfl⟩ : x ∈ model.bd (mk p) := by rw [hI]; exact Or.inl rfl
    obtain ⟨ey, hbd, rfl⟩ := bd_split (hI.trans (pair_comm _ _)) hex rfl
    have hey : ey ∈ N.bd p := by rw [hbd]; exact Or.inl rfl
    obtain ⟨qx, rfl, hqx⟩ := lift_isSub (bd_sub_car p hex) hw hJx
    obtain ⟨qy, rfl, hqy⟩ := lift_isSub (bd_sub_car p hey) hw hJy
    obtain ⟨h1, h2⟩ := hN.F2 p ex ey w (hbd.trans (pair_comm _ _)) hwi qx qy hqx hqy
    refine ⟨?_, fun J hJ hzJ => ?_⟩
    · rw [car_mk, car_mk, image_inter hw hw hqx.1 hqy.1, h1, image_singleton]
    · obtain ⟨q0, rfl⟩ := exists_mk J
      obtain ⟨q, hq, hsub⟩ := lift_sub hJ
      rw [← hq] at hzJ ⊢
      have hwq : w ∈ N.bd q := mem_of_pr_mem hw ((bd_sub_car q).trans hsub) hzJ
      rcases h2 q hsub hwq with h | h
      · exact Or.inl (image_mono h)
      · exact Or.inr (image_mono h)
  F3 I J x hxI hxJ := by
    obtain ⟨p, rfl⟩ := exists_mk I
    obtain ⟨e, he, rfl⟩ := hxI
    obtain ⟨q, rfl, heq⟩ := lift_point (model_bd_sub J hxJ)
    have he' : e ∈ N.bd q := mem_bd_of_pr heq hxJ
    obtain ⟨u, hu, hue, v, hv, hve, Iu, Jv, hIu, hJv, hor⟩ := hN.F3 p q e he he'
    refine ⟨pr u, mem_image_of_mem pr hu, fun h => hue (eq_of_mem hu (bd_sub_car p he) h),
      pr v, mem_image_of_mem pr hv, fun h => hve (eq_of_mem hv heq h), mk Iu, mk Jv,
      isSub_mk hIu, isSub_mk hJv, ?_⟩
    rcases hor with rfl | h
    · exact Or.inl rfl
    · right
      rw [car_mk, car_mk, image_inter (bd_sub_car p he) heq hIu.1 hJv.1, h, image_singleton]
  F3' I x hx u hu v hv := by
    obtain ⟨p, rfl⟩ := exists_mk I
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨u0, hu0, rfl⟩ := hu.1
    obtain ⟨v0, hv0, rfl⟩ := hv.1
    obtain ⟨w, hw, hW⟩ :=
      hN.F3' p e he u0 (mem_intr_of_pr hu0 hu) v0 (mem_intr_of_pr hv0 hv)
    refine ⟨pr w, pr_mem_intr hw, fun Iu Iv Iw hIu hIv hIw => ?_⟩
    have he' := bd_sub_car p he
    obtain ⟨qu, rfl, hqu⟩ := lift_isSub he' hu0 hIu
    obtain ⟨qv, rfl, hqv⟩ := lift_isSub he' hv0 hIv
    obtain ⟨qw, rfl, hqw⟩ := lift_isSub he' hw.1 hIw
    exact (image_mono (hW qu qv qw hqu hqv hqw)).trans (image_inter_subset _ _ _)
  F4 I' I'' x y z _ hint hI' hI'' := by
    obtain ⟨w, rfl⟩ := pr_surjective z
    have hz : pr w ∈ model.car I' ∩ model.car I'' := by rw [hint]; rfl
    obtain ⟨p', rfl, hwp'⟩ := lift_point hz.1
    obtain ⟨p'', rfl, hwp''⟩ := lift_point hz.2
    have hb' : w ∈ N.bd p' := mem_bd_of_pr hwp' (by rw [hI']; exact Or.inr rfl)
    have hb'' : w ∈ N.bd p'' := mem_bd_of_pr hwp'' (by rw [hI'']; exact Or.inr rfl)
    obtain ⟨ex, hbx, rfl⟩ := bd_split hI' hb' rfl
    obtain ⟨ey, hby, rfl⟩ := bd_split hI'' hb'' rfl
    have hint' : N.car p' ∩ N.car p'' = {w} := by
      ext v
      constructor
      · rintro ⟨h1, h2⟩
        have : pr v ∈ model.car (mk p') ∩ model.car (mk p'') :=
          ⟨mem_image_of_mem pr h1, mem_image_of_mem pr h2⟩
        rw [hint, mem_singleton_iff] at this
        exact eq_of_mem h1 hwp' this
      · rintro rfl
        exact ⟨hwp', hwp''⟩
    obtain ⟨K, hK, hKu⟩ := hN.F4 p' p'' ex ey w (regN w) hint' hbx hby
    refine ⟨mk K, ⟨?_, by rw [bd_mk, hK.2, image_pair]⟩, fun J hJ => ?_⟩
    · rw [car_mk, car_mk, car_mk, ← image_union]
      exact image_mono hK.1
    · obtain ⟨q, rfl, hwq⟩ := lift_point (hJ.1 (Or.inl (mem_image_of_mem pr hwp')))
      have hsub : N.car p' ∪ N.car p'' ⊆ N.car q := by
        rintro v (hv | hv)
        · obtain ⟨v', hv', e⟩ := hJ.1 (Or.inl (mem_image_of_mem pr hv))
          exact (eq_of_common hwq hwp' hv' hv e) ▸ hv'
        · obtain ⟨v', hv', e⟩ := hJ.1 (Or.inr (mem_image_of_mem pr hv))
          exact (eq_of_common hwq hwp'' hv' hv e) ▸ hv'
      have hex : ex ∈ N.car q := hsub (Or.inl (bd_sub_car p' (by rw [hbx]; exact Or.inl rfl)))
      have hey : ey ∈ N.car q := hsub (Or.inr (bd_sub_car p'' (by rw [hby]; exact Or.inl rfl)))
      rw [hKu q ⟨hsub, bd_eq_of_image subset_rfl hex hey hJ.2⟩]
  F5 x _ := by
    obtain ⟨e, rfl⟩ := pr_surjective x
    obtain ⟨I, J, hI, hJ, hn, hall⟩ := hN.F5 e (regN e)
    refine ⟨mk I, mk J, mem_image_of_mem pr hI, mem_image_of_mem pr hJ,
      fun h => hn ((sameBranch_iff hI hJ).1 h), fun K hK => ?_⟩
    obtain ⟨q, rfl, heq⟩ := lift_point (model_bd_sub K hK)
    have hq := mem_bd_of_pr heq hK
    rcases hall q hq with h | h
    · exact Or.inl ((sameBranch_iff hq hI).2 h)
    · exact Or.inr ((sameBranch_iff hq hJ).2 h)

/-- The Möbius band is regular. -/
theorem isRegularModel : model.IsRegularModel := by
  intro x
  obtain ⟨e, rfl⟩ := pr_surjective x
  obtain ⟨p, hp⟩ := regN e
  exact ⟨mk p, pr_mem_intr hp⟩

/-! ### Connectedness -/

/-- The relation « on a common segment ». -/
def Conn (a b : Pt) : Prop := EqvGen (fun a b => ∃ I, a ∈ model.car I ∧ b ∈ model.car I) a b

theorem conn_of_mem {p : Seg Strip} {u v : Strip} (hu : u ∈ N.car p) (hv : v ∈ N.car p) :
    Conn (pr u) (pr v) :=
  EqvGen.rel _ _ ⟨mk p, mem_image_of_mem pr hu, mem_image_of_mem pr hv⟩

theorem le_of_bounds {a b : Strip} (h1 : yy b - yy a < tt b - tt a)
    (h2 : yy a - yy b < tt b - tt a) : a ≤ b :=
  Or.inr ⟨h1, h2⟩

/-- The point `(t, y)` of the strip, for `|t| ≤ 1/8`. -/
def pt (t y : ℚ) (h1 : -1 / 8 ≤ t) (h2 : t ≤ 1 / 8) : Strip :=
  ⟨(t, y), by dsimp only; linarith, by dsimp only; linarith⟩

theorem tt_pt {t y : ℚ} {h1 h2} : tt (pt t y h1 h2) = t := rfl

theorem yy_pt {t y : ℚ} {h1 h2} : yy (pt t y h1 h2) = y := rfl

/-- The point `(0, y)`. -/
def base (y : ℚ) : Strip := pt 0 y (by norm_num) (by norm_num)

theorem conn_base (u : Strip) : Conn (pr u) (pr (base (yy u))) := by
  have hu := abs_lt.2 ⟨by have := lt_tt u; linarith, tt_lt u⟩
  have e1 := le_abs_self (tt u)
  have e2 := neg_abs_le (tt u)
  set s := (|tt u| + 1 / 4) / 2 with hs
  let a : Strip := ⟨(-s, yy u), by dsimp only; linarith, by dsimp only; linarith⟩
  let b : Strip := ⟨(s, yy u), by dsimp only; linarith, by dsimp only; linarith⟩
  have hab : a < b := lt_iff.2 ⟨by change yy u - yy u < s - -s; linarith,
    by change yy u - yy u < s - -s; linarith⟩
  let p : Seg Strip := ⟨(a, b), hab⟩
  exact conn_of_mem (p := p)
    ⟨le_of_bounds (by change yy u - yy u < tt u - -s; linarith)
        (by change yy u - yy u < tt u - -s; linarith),
      le_of_bounds (by change yy u - yy u < s - tt u; linarith)
        (by change yy u - yy u < s - tt u; linarith)⟩
    ⟨le_of_bounds (by change yy u - yy u < 0 - -s; linarith)
        (by change yy u - yy u < 0 - -s; linarith),
      le_of_bounds (by change yy u - yy u < s - 0; linarith)
        (by change yy u - yy u < s - 0; linarith)⟩

/-- The point `(−1/8, y)`. -/
def lo (y : ℚ) : Strip := pt (-1 / 8) y (by norm_num) (by norm_num)

/-- The point `(1/8, y)`. -/
def hi (y : ℚ) : Strip := pt (1 / 8) y (by norm_num) (by norm_num)

/-- The interval `D y` from `(−1/8, y)` to `(1/8, y)`. -/
def D (y : ℚ) : Seg Strip :=
  ⟨(lo y, hi y), lt_iff.2 ⟨by change y - y < 1 / 8 - -1 / 8; norm_num,
    by change y - y < 1 / 8 - -1 / 8; norm_num⟩⟩

theorem conn_step (y y' : ℚ) (h1 : y' - y ≤ 1 / 16) (h2 : y - y' ≤ 1 / 16) :
    Conn (pr (base y)) (pr (base y')) :=
  conn_of_mem (p := D y)
    ⟨le_of_bounds (by change y - y < 0 - -1 / 8; norm_num)
        (by change y - y < 0 - -1 / 8; norm_num),
      le_of_bounds (by change y - y < 1 / 8 - 0; norm_num)
        (by change y - y < 1 / 8 - 0; norm_num)⟩
    ⟨le_of_bounds (by change y' - y < 0 - -1 / 8; linarith)
        (by change y - y' < 0 - -1 / 8; linarith),
      le_of_bounds (by change y - y' < 1 / 8 - 0; linarith)
        (by change y' - y < 1 / 8 - 0; linarith)⟩

theorem conn_int (k : ℤ) : Conn (pr (base 0)) (pr (base (k / 16))) := by
  induction k using Int.induction_on with
  | zero =>
    rw [Int.cast_zero, zero_div]
    exact EqvGen.refl _
  | succ i ih =>
    refine EqvGen.trans _ _ _ ih (conn_step _ _ ?_ ?_) <;> push_cast <;> linarith
  | pred i ih =>
    refine EqvGen.trans _ _ _ ih (conn_step _ _ ?_ ?_) <;> push_cast <;> linarith

theorem conn_zero (y : ℚ) : Conn (pr (base 0)) (pr (base y)) := by
  have h1 := Int.floor_le (16 * y)
  have h2 := Int.lt_floor_add_one (16 * y)
  exact EqvGen.trans _ _ _ (conn_int ⌊16 * y⌋) (conn_step _ _ (by linarith) (by linarith))

/-- The Möbius band is connected. -/
theorem isConnectedModel : model.IsConnectedModel := by
  intro x x'
  obtain ⟨u, rfl⟩ := pr_surjective x
  obtain ⟨u', rfl⟩ := pr_surjective x'
  exact EqvGen.trans _ _ _ (conn_base u) (EqvGen.trans _ _ _
    (EqvGen.symm _ _ (conn_zero (yy u))) (EqvGen.trans _ _ _ (conn_zero (yy u'))
      (EqvGen.symm _ _ (conn_base u'))))

/-! ### The orientation reverses along the band -/

/-- `(I, x) ∼ (J, u)` by a) of page 16, for intervals `J ⊆ I` read from their lower ends. -/
theorem corr_of_le {P Q : Seg Strip} (h1 : P.val.1 ≤ Q.val.1) (h2 : Q.val.2 ≤ P.val.2) :
    model.Corr (mk P) (pr P.val.1) (mk Q) (pr Q.val.1) := by
  refine ⟨image_mono (Icc_subset_Icc h1 h2), pr Q.val.2, image_pair _ _ _, Or.inr ?_⟩
  let K : Seg Strip := ⟨(P.val.1, Q.val.2), lt_of_le_of_lt h1 Q.property⟩
  exact ⟨mk K, ⟨image_mono (Icc_subset_Icc le_rfl h2), image_pair _ _ _⟩,
    mem_image_of_mem pr ⟨h1, Q.property.le⟩⟩

/-- The point `(−1/64, y + 1/32)`. -/
def c1 (y : ℚ) : Strip := pt (-1 / 64) (y + 1 / 32) (by norm_num) (by norm_num)

/-- The point `(1/64, y + 1/32)`. -/
def c2 (y : ℚ) : Strip := pt (1 / 64) (y + 1 / 32) (by norm_num) (by norm_num)

/-- The small interval `C y`, inside `D y` and `D (y + 1/16)`. -/
def C (y : ℚ) : Seg Strip :=
  ⟨(c1 y, c2 y), lt_iff.2 ⟨by change y + 1 / 32 - (y + 1 / 32) < 1 / 64 - -1 / 64; norm_num,
    by change y + 1 / 32 - (y + 1 / 32) < 1 / 64 - -1 / 64; norm_num⟩⟩

/-- The extremity `(D y, (−1/8, y))`. -/
def E (y : ℚ) : model.Ext := ⟨(mk (D y), pr (lo y)), mem_image_of_mem pr (Or.inl rfl)⟩

theorem orRel_step (y : ℚ) :
    model.OrRel (.inl (E y)) (.inl (E (y + 1 / 16))) := by
  let F : model.Ext := ⟨(mk (C y), pr (c1 y)), mem_image_of_mem pr (Or.inl rfl)⟩
  have h1 : model.Elem (.inl (E y)) (.inl F) := Data.Elem.a (corr_of_le (P := D y) (Q := C y)
    (le_of_bounds (by change y + 1 / 32 - y < -1 / 64 - -1 / 8; linarith)
      (by change y - (y + 1 / 32) < -1 / 64 - -1 / 8; linarith))
    (le_of_bounds (by change y - (y + 1 / 32) < 1 / 8 - 1 / 64; linarith)
      (by change y + 1 / 32 - y < 1 / 8 - 1 / 64; linarith)))
  have h2 : model.Elem (.inl (E (y + 1 / 16))) (.inl F) :=
    Data.Elem.a (corr_of_le (P := D (y + 1 / 16)) (Q := C y)
      (le_of_bounds (by change y + 1 / 32 - (y + 1 / 16) < -1 / 64 - -1 / 8; linarith)
        (by change y + 1 / 16 - (y + 1 / 32) < -1 / 64 - -1 / 8; linarith))
      (le_of_bounds (by change y + 1 / 16 - (y + 1 / 32) < 1 / 8 - 1 / 64; linarith)
        (by change y + 1 / 32 - (y + 1 / 16) < 1 / 8 - 1 / 64; linarith)))
  exact EqvGen.trans _ _ _ (EqvGen.rel _ _ h1) (EqvGen.symm _ _ (EqvGen.rel _ _ h2))

theorem orRel_nat (k : ℕ) : model.OrRel (.inl (E 0)) (.inl (E (k / 16))) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_div]
    exact EqvGen.refl _
  | succ k ih =>
    have e : ((k + 1 : ℕ) : ℚ) / 16 = (k : ℚ) / 16 + 1 / 16 := by push_cast; ring
    rw [e]
    exact EqvGen.trans _ _ _ ih (orRel_step _)

theorem odd_one : ¬ Even (1 : ℤ) := by decide

theorem lo_one : lo 1 = gp 1 (hi 0) :=
  ext' (by rw [tt_gp, sg_odd odd_one]; change -1 / 8 = -1 * (1 / 8); norm_num)
    (by rw [yy_gp]; change (1 : ℚ) = 0 + ((1 : ℤ) : ℚ); norm_num)

theorem hi_one : hi 1 = gp 1 (lo 0) :=
  ext' (by rw [tt_gp, sg_odd odd_one]; change 1 / 8 = -1 * (-1 / 8); norm_num)
    (by rw [yy_gp]; change (1 : ℚ) = 0 + ((1 : ℤ) : ℚ); norm_num)

/-- `g` carries `D 0` onto `D 1`, exchanging the ends: they are one segment of the band. -/
theorem mk_D_one : mk (D 1) = mk (D 0) := by
  refine mk_eq ?_ ?_
  · rw [car_sIcc, car_sIcc]
    change pr '' sIcc (lo 1) (hi 1) = pr '' sIcc (lo 0) (hi 0)
    rw [lo_one, hi_one, image_sIcc_gp, sIcc_comm]
  · change pr '' {lo 1, hi 1} = pr '' {lo 0, hi 0}
    rw [lo_one, hi_one, image_pair_gp, pair_comm]

theorem E_one : E 1 = ⟨(mk (D 0), pr (hi 0)), mem_image_of_mem pr (Or.inr rfl)⟩ :=
  Subtype.ext (Prod.ext mk_D_one (by change pr (lo 1) = pr (hi 0); rw [lo_one, pr_gp]))

/-- **The Möbius band is not orientable**: the two extremities of `D 0` are in one class of
the relation `R` of page 16. -/
theorem not_orientable : ¬ model.Orientable := by
  rintro ⟨f, hf, hends⟩
  have h := (hf _ _).1 (orRel_nat 16)
  have e : ((16 : ℕ) : ℚ) / 16 = 1 := by norm_num
  rw [e, E_one] at h
  refine hends (mk (D 0)) (pr (lo 0)) (pr (hi 0)) _ _ (fun h' => ?_) h
  exact (D 0).property.ne (eq_of_mem (fst_mem _) (snd_mem _) h')

/-- **Pages 15–17, Théorème** (1.6), put forward with a reserve on the page: it fails for the
Möbius band, a regular connected model of F1–F5 and F′3 that is not orientable. -/
@[montpellier "156-1, 15–17"]
theorem not_theorem16 : ¬ model.Theorem16 :=
  fun h => not_orientable (h axioms isRegularModel isConnectedModel)

end Moebius

/-- **Pages 15–17, Théorème** (1.6): a regular connected model of F1–F5 and F′3 need not be
orientable (`Moebius.not_theorem16`). -/
theorem theorem16_fails : ¬ ∀ (L S : Type) (M : Data L S), M.Theorem16 :=
  fun h => Moebius.not_theorem16 (h _ _ _)

end Grothendieck.Folder156_1
