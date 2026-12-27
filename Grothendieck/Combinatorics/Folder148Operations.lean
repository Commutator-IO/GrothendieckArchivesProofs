/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147Normalisation
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Grothendieck.Combinatorics.Folder148
import Grothendieck.Attr

/-!
# Folder 148, pages 48 to 60: marked points on the edges, and the elementary operations

A cut surface with marked points on its circles gives a weighted graph, and for every edge `a` a
finite set `R_a` with a circular permutation for each orientation of `a` (p. 49). The pages list the
elementary operations on such surfaces, and what they become on the graphs.

* `IsCirc`, `IsCirc.inv`, `exists_torsor`, `torsor_unique` (p. 49): a circular permutation of a set
  with `r ≥ 1` elements is the same thing as a structure of torsor under `ℤ/r`.
* `card_antiIso` (p. 59): two torsors have `r` anti-isomorphisms.
* `frame0`, `frame1`, `frame_transitive` (p. 50): the « contour combinatoire » and its two
  involutions; `frame_stable_part` (p. 53).
* `overMark`, `over_isCirc`, `card_over`, `over_pow_eq` (p. 55): the « surmarquage ».
* `partial_erasing` (pp. 56, 60): the uniform partial erasing with `r = d r'` has `d` choices;
  `over_uniform`: the uniform « surmarquage ».
* `isolated_iff`, `isolated_type` (p. 48): the graphs without edges, and the pair `(g, ν)`.
* `cap`, `toSimple_cap`, `cap_type` (p. 54): the filling of holes.
* `cut_glue`, `totalGenus_cut` (pp. 57, 59): cutting an edge and glueing two free edges.

**On p. 53.** The page says that the erasing of a part `R'` of the marked points, any part of `R` on
p. 51, is the removal of a part of the set of frames stable by `𝔻_∞`. In a contour the only stable
parts are the empty one and the whole one (`frame_stable_part`): this describes only the case where
`R'` contains all the marked points of a circle or none; otherwise the involutions change too.

The surfaces, the groupoids and the functors between them are not formalised. The glueing of the
circles is in `Folder148`; the contraction of edges of p. 53 is `Folder147Contraction.contract`.

## References

* A. Grothendieck, folder 148, pp. 48-60, transcription `transcripts/148/batch-03.fr.tex`. The
  facsimile was read.
-/

@[expose] public section

open Finset Equiv

namespace Grothendieck.Folder148

/-! ### Circular permutations and torsors (pp. 49, 59) -/

variable {R R' : Type*}

/-- P. 49: `u` is a circular permutation of `R`: any two elements are in the same cycle. -/
@[montpellier "148, 49"]
def IsCirc (u : Perm R) : Prop := ∀ x y, u.SameCycle x y

/-- P. 49: the two orientations of an edge give inverse permutations, both circular. -/
@[montpellier "148, 49"]
theorem IsCirc.inv {u : Perm R} (hu : IsCirc u) : IsCirc u⁻¹ := fun x y =>
  Perm.sameCycle_inv.2 (hu x y)

lemma IsCirc.isCycleOn [Fintype R] {u : Perm R} (hu : IsCirc u) :
    u.IsCycleOn (univ : Finset R) :=
  ⟨⟨fun _ _ => by simp, u.injective.injOn, fun y _ => ⟨u.symm y, by simp⟩⟩,
    fun x _ y _ => hu x y⟩

/-- P. 49: a circular permutation `u` of a non-empty set `R` with `r` elements makes `R` a torsor
under `ℤ/r`: there is a bijection `ℤ/r ≃ R` for which `u` is `k ↦ k + 1`. -/
@[montpellier "148, 49"]
theorem exists_torsor [Fintype R] [Nonempty R] {u : Perm R} (hu : IsCirc u) :
    ∃ e : ZMod (Fintype.card R) ≃ R, ∀ k, e (k + 1) = u (e k) := by
  classical
  obtain ⟨x⟩ := ‹Nonempty R›
  have hc := hu.isCycleOn
  have hx : x ∈ (univ : Finset R) := mem_univ x
  have : NeZero (Fintype.card R) := ⟨(Fintype.card_pos_iff.2 ⟨x⟩).ne'⟩
  have key : ∀ m n : ℤ, (u ^ m) x = (u ^ n) x ↔ (m : ZMod (Fintype.card R)) = n := fun m n => by
    rw [hc.zpow_apply_eq_zpow_apply hx, ZMod.intCast_eq_intCast_iff, card_univ]
  let f : ZMod (Fintype.card R) → R := fun k => (u ^ (k.cast : ℤ)) x
  have hf : ∀ m : ℤ, f m = (u ^ m) x := fun m => (key _ _).2 (ZMod.intCast_zmod_cast _)
  have h1 : Function.Bijective f := by
    constructor
    · intro k l h
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective l
      rw [hf, hf] at h
      exact (key m n).1 h
    · intro y
      obtain ⟨n, hn⟩ := hu x y
      exact ⟨n, (hf n).trans hn⟩
  refine ⟨Equiv.ofBijective f h1, fun k => ?_⟩
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
  change f ((m : ZMod _) + 1) = u (f m)
  rw [← Int.cast_one, ← Int.cast_add, hf, hf, add_comm, zpow_add, zpow_one, Perm.mul_apply]

/-- P. 49: two such bijections differ by a translation. -/
@[montpellier "148, 49"]
theorem torsor_unique {r : ℕ} {u : Perm R} {e e' : ZMod r ≃ R} (h : ∀ k, e (k + 1) = u (e k))
    (h' : ∀ k, e' (k + 1) = u (e' k)) : ∃! c, ∀ k, e' k = e (k + c) := by
  have key : ∀ (f : ZMod r ≃ R), (∀ k, f (k + 1) = u (f k)) → ∀ (n : ℤ) k,
      f (k + n) = (u ^ n) (f k) := by
    intro f hf n
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      intro k
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ← ih, ← hf]
      push_cast
      congr 1
      ring
    | pred m ih =>
      intro k
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, ← ih, Perm.eq_inv_iff_eq, ← hf]
      push_cast
      congr 1
      ring
  refine ⟨e.symm (e' 0), fun k => ?_, fun c hc => ?_⟩
  · obtain ⟨n, rfl⟩ := ZMod.intCast_surjective k
    rw [add_comm, key e h, e.apply_symm_apply, ← key e' h', zero_add]
  · rw [hc 0, zero_add, e.symm_apply_apply]

/-- P. 59: between two torsors `R_a`, `R_{a'}` under `ℤ/r`, `r ≥ 1`, there are `r`
anti-isomorphisms, the elements of `R_a ∧ R_{a'}`. The glueing of two circles (pp. 58 to 60) needs
the choice of one of them. -/
@[montpellier "148, 59", montpellier "148, 60"]
theorem card_antiIso [Fintype R] [Fintype R'] [Nonempty R] {u : Perm R} {u' : Perm R'}
    (hu : IsCirc u) (hu' : IsCirc u') (hc : Fintype.card R = Fintype.card R') :
    Nat.card {φ : R ≃ R' // ∀ x, φ (u x) = u'⁻¹ (φ x)} = Fintype.card R := by
  have : Nonempty R' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨e, he⟩ := exists_torsor hu
  obtain ⟨e', he'⟩ : ∃ e' : ZMod (Fintype.card R) ≃ R', ∀ k, e' (k + 1) = u' (e' k) := by
    rw [hc]; exact exists_torsor hu'
  have : NeZero (Fintype.card R) := ⟨Fintype.card_ne_zero⟩
  have he2 : ∀ k, e' (k - 1) = u'⁻¹ (e' k) := fun k => by
    rw [Perm.eq_inv_iff_eq, ← he', sub_add_cancel]
  have hinv : ∀ c x, (e.symm.trans ((Equiv.subLeft c).trans e')) (u x) =
      u'⁻¹ ((e.symm.trans ((Equiv.subLeft c).trans e')) x) := fun c x => by
    obtain ⟨k, rfl⟩ := e.surjective x
    simp only [trans_apply, Equiv.subLeft_apply]
    rw [← he, e.symm_apply_apply, e.symm_apply_apply, ← he2, sub_sub]
  refine (Nat.card_congr (β := ZMod (Fintype.card R))
    { toFun := fun φ => e'.symm (φ.val (e 0))
      invFun := fun c => ⟨e.symm.trans ((Equiv.subLeft c).trans e'), hinv c⟩
      left_inv := fun φ => ?_
      right_inv := fun c => by simp }).trans (Nat.card_zmod _)
  · refine Subtype.ext (Equiv.ext fun x => ?_)
    obtain ⟨k, rfl⟩ := e.surjective x
    have := antiIso_eq (fun k => e'.symm (φ.val (e k)))
      (fun k => by rw [he, φ.property, Equiv.symm_apply_eq, he2, e'.apply_symm_apply]) k
    simp only [trans_apply, Equiv.subLeft_apply]
    rw [e.symm_apply_apply, ← this, e'.apply_symm_apply]

/-! ### The frames (pp. 50, 53) -/

/-- P. 50: the involution `σ₀` of the frames of a polygon: a frame is a vertex with an orientation,
hence with one of its two edges, and `σ₀` takes the other edge. -/
@[montpellier "148, 50"]
def frame0 (R : Type*) : Perm (R × Bool) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- P. 50: the involution `σ₁` of the frames of the polygon `(R, u)`: it takes the other end of the
edge. -/
@[montpellier "148, 50"]
def frame1 (u : Perm R) : Perm (R × Bool) where
  toFun x := (cond x.2 (u x.1) (u⁻¹ x.1), !x.2)
  invFun x := (cond x.2 (u x.1) (u⁻¹ x.1), !x.2)
  left_inv := by rintro ⟨x, _ | _⟩ <;> simp
  right_inv := by rintro ⟨x, _ | _⟩ <;> simp

/-- P. 50: `σ₀² = σ₁² = 1`, so that `𝔻_∞` acts on the frames; both generators reverse the
orientation, which is the compatibility with `ε : 𝔻_∞ → {±1}`. -/
@[montpellier "148, 50"]
theorem frame_sq (u : Perm R) : frame0 R * frame0 R = 1 ∧ frame1 u * frame1 u = 1 ∧
    (∀ x, (frame0 R x).2 = !x.2) ∧ ∀ x, (frame1 u x).2 = !x.2 :=
  ⟨by ext ⟨x, b⟩ <;> simp [frame0], by ext ⟨x, _ | _⟩ <;> simp [frame1], fun _ => rfl,
    fun _ => rfl⟩

/-- P. 50: the permutations `u_ω` are recovered from the frames: `σ₁ σ₀` is `u⁻¹` on the frames of
one orientation and `u` on those of the other. -/
@[montpellier "148, 50"]
theorem frame_mul (u : Perm R) (x : R) : (frame1 u * frame0 R) (x, true) = (u⁻¹ x, true) ∧
    (frame1 u * frame0 R) (x, false) = (u x, false) := ⟨rfl, rfl⟩

/-- P. 53: a part of the frames of a contour stable by `σ₀` and `σ₁` is empty or contains all of
them. So the erasing of a stable part removes whole contours. -/
@[montpellier "148, 53"]
theorem frame_stable_part {u : Perm R} (hu : IsCirc u) {P : Set (R × Bool)}
    (h0 : ∀ x ∈ P, frame0 R x ∈ P) (h1 : ∀ x ∈ P, frame1 u x ∈ P) : P = ∅ ∨ P = Set.univ := by
  refine P.eq_empty_or_nonempty.imp_right fun ⟨⟨x, b⟩, hx⟩ => Set.eq_univ_of_forall ?_
  have key : ∀ y, ((y, true) ∈ P ∧ (y, false) ∈ P) → ∀ n : ℤ,
      ((u ^ n) y, true) ∈ P ∧ ((u ^ n) y, false) ∈ P := by
    intro y hy n
    induction n using Int.induction_on with
    | zero => simpa using hy
    | succ m ih =>
      have := h1 _ ih.1
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
      exact ⟨h0 _ this, this⟩
    | pred m ih =>
      have := h1 _ ih.2
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
      exact ⟨this, h0 _ this⟩
  have hx' : (x, true) ∈ P ∧ (x, false) ∈ P := by
    cases b
    · exact ⟨h0 _ hx, hx⟩
    · exact ⟨hx, h0 _ hx⟩
  rintro ⟨y, c⟩
  obtain ⟨n, rfl⟩ := hu x y
  cases c
  · exact (key x hx' n).2
  · exact (key x hx' n).1

/-- P. 50: `𝔻_∞` is transitive on the frames of a contour. -/
@[montpellier "148, 50"]
theorem frame_transitive {u : Perm R} (hu : IsCirc u) (x y : R × Bool) :
    ∃ w ∈ Subgroup.closure {frame0 R, frame1 u}, w x = y := by
  have m0 : frame0 R ∈ Subgroup.closure {frame0 R, frame1 u} := Subgroup.subset_closure (by simp)
  have m1 : frame1 u ∈ Subgroup.closure {frame0 R, frame1 u} := Subgroup.subset_closure (by simp)
  have := frame_stable_part hu (P := {y | ∃ w ∈ Subgroup.closure {frame0 R, frame1 u}, w x = y})
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨_, mul_mem m0 hw, rfl⟩)
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨_, mul_mem m1 hw, rfl⟩)
  rcases this with h | h
  · exact absurd (show x ∈ {y | ∃ w ∈ Subgroup.closure {frame0 R, frame1 u}, w x = y} from
      ⟨1, one_mem _, rfl⟩) (h ▸ Set.notMem_empty x)
  · exact (Set.ext_iff.1 h y).2 (Set.mem_univ y)

/-! ### Adding and removing marked points (pp. 55, 56, 60) -/

/-- The next marked point after the « surmarquage ». -/
def overNext (u : Perm R) (m : R → ℕ) (p : Σ x, Fin (m x + 1)) : Σ x, Fin (m x + 1) :=
  if h : p.2.val < m p.1 then ⟨p.1, ⟨p.2.val + 1, by lia⟩⟩ else ⟨u p.1, 0⟩

/-- The previous marked point after the « surmarquage ». -/
def overPrev (u : Perm R) (m : R → ℕ) (p : Σ x, Fin (m x + 1)) : Σ x, Fin (m x + 1) :=
  if p.2.val = 0 then ⟨u⁻¹ p.1, Fin.last _⟩ else ⟨p.1, ⟨p.2.val - 1, by lia⟩⟩

lemma overNext_lt (u : Perm R) (m : R → ℕ) {x : R} {i : ℕ} (hi : i < m x) :
    overNext u m ⟨x, ⟨i, by lia⟩⟩ = ⟨x, ⟨i + 1, by lia⟩⟩ := dite_eq_left hi

lemma overNext_last (u : Perm R) (m : R → ℕ) (x : R) :
    overNext u m ⟨x, ⟨m x, by lia⟩⟩ = ⟨u x, 0⟩ := dite_eq_right (lt_irrefl (m x))

lemma overPrev_zero (u : Perm R) (m : R → ℕ) (x : R) :
    overPrev u m ⟨x, 0⟩ = ⟨u⁻¹ x, Fin.last _⟩ := ite_eq_left rfl

lemma overPrev_succ (u : Perm R) (m : R → ℕ) {x : R} {i : ℕ} (hi : i < m x) :
    overPrev u m ⟨x, ⟨i + 1, by lia⟩⟩ = ⟨x, ⟨i, by lia⟩⟩ := ite_eq_right (Nat.succ_ne_zero i)

/-- P. 55: the « surmarquage »: `m x` new marked points on the arc from `x` to `u x`. Once the
circle is oriented, the arcs are numbered by their origins. -/
@[montpellier "148, 55"]
def overMark (u : Perm R) (m : R → ℕ) : Perm (Σ x, Fin (m x + 1)) where
  toFun := overNext u m
  invFun := overPrev u m
  left_inv := by
    rintro ⟨x, i, hi⟩
    by_cases h : i < m x
    · rw [overNext_lt u m h, overPrev_succ u m h]
    · obtain rfl : i = m x := by lia
      rw [overNext_last, overPrev_zero]
      have h1 : ∀ y, y = x → (⟨y, Fin.last _⟩ : Σ x, Fin (m x + 1)) = ⟨x, Fin.last _⟩ := by
        rintro _ rfl; rfl
      exact h1 _ (u.symm_apply_apply x)
  right_inv := by
    rintro ⟨x, i, hi⟩
    cases i with
    | zero =>
      change overNext u m (overPrev u m ⟨x, 0⟩) = ⟨x, 0⟩
      rw [overPrev_zero]
      exact (overNext_last u m _).trans (by rw [show u (u⁻¹ x) = x from u.apply_symm_apply x])
    | succ i => rw [overPrev_succ u m (by lia), overNext_lt u m (by lia)]

lemma over_pow_of_le (u : Perm R) (m : R → ℕ) (x : R) {i : ℕ} (hi : i < m x + 1) :
    (overMark u m ^ i) ⟨x, 0⟩ = ⟨x, ⟨i, hi⟩⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply, ih (by lia)]
    exact overNext_lt u m (by lia)

/-- P. 55: the erasing of the new points gives back `u`: starting from an old point `x`, the next
old point is met after `m x + 1` steps, and it is `u x`. -/
@[montpellier "148, 55"]
theorem over_pow_eq (u : Perm R) (m : R → ℕ) (x : R) :
    (overMark u m ^ (m x + 1)) ⟨x, 0⟩ = ⟨u x, 0⟩ ∧
      ∀ i, 0 < i → i < m x + 1 → ∀ y, (overMark u m ^ i) ⟨x, 0⟩ ≠ ⟨y, 0⟩ := by
  constructor
  · rw [pow_succ', Perm.mul_apply, over_pow_of_le u m x (Nat.lt_succ_self _)]
    exact overNext_last u m x
  · intro i h0 hi y h
    rw [over_pow_of_le u m x hi] at h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    have := congrArg Fin.val (eq_of_heq h)
    simp only [Fin.val_zero] at this
    lia

/-- P. 55: the new permutation is circular. -/
@[montpellier "148, 55"]
theorem over_isCirc {u : Perm R} (hu : IsCirc u) (m : R → ℕ) : IsCirc (overMark u m) := by
  have h1 : ∀ p : Σ x, Fin (m x + 1), (overMark u m).SameCycle ⟨p.1, 0⟩ p := by
    rintro ⟨x, i, hi⟩
    exact ⟨i, by rw [zpow_natCast]; exact over_pow_of_le u m x hi⟩
  have h2 : ∀ x (n : ℤ), (overMark u m).SameCycle ⟨x, 0⟩ ⟨(u ^ n) x, 0⟩ := by
    intro x n
    have step : ∀ y, (overMark u m).SameCycle ⟨y, 0⟩ ⟨u y, 0⟩ := fun y =>
      ⟨(m y + 1 : ℕ), by rw [zpow_natCast]; exact (over_pow_eq u m y).1⟩
    induction n using Int.induction_on with
    | zero => exact Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
      exact ih.trans (step _)
    | pred k ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
      have := step (u⁻¹ ((u ^ (-(k : ℤ))) x))
      rw [show u (u⁻¹ _) = _ from u.apply_symm_apply _] at this
      exact ih.trans this.symm
  intro p q
  obtain ⟨n, hn⟩ := hu p.1 q.1
  exact (h1 p).symm.trans ((hn ▸ h2 p.1 n).trans (h1 q))

/-- P. 55: the number of marked points after the « surmarquage ». -/
@[montpellier "148, 55"]
theorem card_over [Fintype R] (m : R → ℕ) :
    Fintype.card (Σ x, Fin (m x + 1)) = Fintype.card R + ∑ x, m x := by
  simp [sum_add_distrib, add_comm]

/-- Pp. 56, 60: the uniform « surmarquage » of exponent `d` multiplies the number of marked points
by `d`, and `u` is the `d`-th power of the new permutation on the old points. -/
@[montpellier "148, 56", montpellier "148, 60"]
theorem over_uniform [Fintype R] (u : Perm R) (d : ℕ) :
    Fintype.card (Σ _ : R, Fin (d + 1)) = (d + 1) * Fintype.card R ∧
      ∀ x, (overMark u (fun _ => d) ^ (d + 1)) ⟨x, 0⟩ = ⟨u x, 0⟩ :=
  ⟨by simp [mul_comm], fun x => (over_pow_eq u _ x).1⟩

/-- Pp. 56, 60: the uniform partial erasing. When the number of marked points is `d r'`, `r' ≥ 1`,
the parts to be kept are the orbits of `u ^ d`, that is the orbits of the subgroup `ℤ/r'`; there are
`d` of them, and `u ^ d` is a circular permutation of each. -/
@[montpellier "148, 56", montpellier "148, 60"]
theorem partial_erasing [Fintype R] [Nonempty R] {u : Perm R} (hu : IsCirc u) {d r' : ℕ}
    (hr : Fintype.card R = d * r') :
    Nat.card (Quotient (Perm.SameCycle.setoid (u ^ d))) = d := by
  obtain ⟨e, he⟩ := exists_torsor hu
  have hpow : ∀ (n : ℤ) k, e (k + n) = (u ^ n) (e k) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      intro k
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ← ih, ← he]
      push_cast
      congr 1
      ring
    | pred m ih =>
      intro k
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, ← ih, Perm.eq_inv_iff_eq, ← he]
      push_cast
      congr 1
      ring
  let g : R → ZMod d := fun x => ZMod.castHom (Dvd.intro r' hr.symm) (ZMod d) (e.symm x)
  have hg : Function.Surjective g := (ZMod.castHom_surjective _).comp e.symm.surjective
  have key : ∀ x y, (u ^ d).SameCycle x y ↔ g x = g y := by
    intro x y
    obtain ⟨k, rfl⟩ := e.surjective x
    obtain ⟨l, rfl⟩ := e.surjective y
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective k
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective l
    simp only [g, e.symm_apply_apply, map_intCast]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    constructor
    · rintro ⟨n, hn⟩
      rw [← zpow_natCast, ← zpow_mul, ← hpow, e.apply_eq_iff_eq, ← Int.cast_add,
        ZMod.intCast_eq_intCast_iff_dvd_sub, hr] at hn
      have h1 : (d : ℤ) ∣ b - (a + d * n) := (Dvd.intro _ (by push_cast; rfl)).trans hn
      have := h1.add (Dvd.intro n rfl : (d : ℤ) ∣ d * n)
      ring_nf at this ⊢
      exact this
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [← zpow_natCast, ← zpow_mul, ← hpow, ← Int.cast_add, ← hn]
      congr 2
      ring
  rw [Nat.card_congr (Equiv.ofBijective (Quotient.lift g fun a b h => (key a b).1 h)
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y h => Quotient.sound ((key x y).2 h),
      fun c => (hg c).imp' (fun x => Quotient.mk _ x) fun _ h => h⟩), Nat.card_zmod]

/-! ### The operations on the graphs (pp. 48, 54, 57, 59) -/

open Folder147 WeightedGraph

variable {S H S' H' : Type*}

/-- P. 48: a graph without edges is connected if and only if it has one vertex. -/
@[montpellier "148, 48"]
theorem isolated_iff {G : WeightedGraph S H} (hG : ∀ h, G.inv h = h) :
    G.Connected ↔ Nonempty S ∧ Subsingleton S := by
  constructor
  · intro h
    refine ⟨h.nonempty, ⟨fun a b => ?_⟩⟩
    obtain ⟨p⟩ := h.preconnected a b
    cases p with
    | nil => rfl
    | cons hadj _ =>
      obtain ⟨hne, h, h1, h2⟩ := G.toSimple_adj.1 hadj
      rw [hG] at h2
      exact absurd (h1.symm.trans h2) hne
  · rintro ⟨h1, h2⟩
    exact ⟨fun a b => Subsingleton.elim a b ▸ SimpleGraph.Reachable.refl _⟩

/-- P. 48: the connected graphs without edges are given by the pair `(g, ν)`: two of them are
isomorphic if and only if the genera of the vertices and the numbers of free edges are the same. -/
@[montpellier "148, 48"]
theorem isolated_type [Fintype H] [Fintype H'] {G : WeightedGraph S H} {G' : WeightedGraph S' H'}
    (hG : ∀ h, G.inv h = h) (hG' : ∀ h, G'.inv h = h) (hc : G.Connected) (hc' : G'.Connected)
    (s : S) (s' : S') : Nonempty (Iso G G') ↔
      G.genus s = G'.genus s' ∧ Fintype.card H = Fintype.card H' := by
  obtain ⟨-, h1⟩ := (isolated_iff hG).1 hc
  obtain ⟨-, h2⟩ := (isolated_iff hG').1 hc'
  constructor
  · rintro ⟨φ⟩
    exact ⟨by rw [← φ.genus_vert s, Subsingleton.elim (φ.vert s) s'], Fintype.card_congr φ.half⟩
  · rintro ⟨h3, h4⟩
    exact ⟨{ vert := ⟨fun _ => s', fun _ => s, fun _ => Subsingleton.elim _ _,
              fun _ => Subsingleton.elim _ _⟩
             half := Fintype.equivOfCardEq h4
             origin_half := fun _ => Subsingleton.elim _ _
             inv_half := fun h => by rw [hG, hG']
             genus_vert := fun a => by rw [Subsingleton.elim a s]; exact h3.symm }⟩

/-- P. 48: every pair `(g, ν)` is obtained. -/
@[montpellier "148, 48"]
theorem isolated_exists (g n : ℕ) : ∃ G : WeightedGraph Unit (Fin n),
    (∀ h, G.inv h = h) ∧ G.Connected ∧ G.genus () = g :=
  ⟨⟨fun _ => (), id, fun _ => rfl, fun _ => g⟩, fun _ => rfl,
    (isolated_iff fun _ => rfl).2 ⟨⟨()⟩, inferInstance⟩, rfl⟩

section Cap

variable (G : WeightedGraph S H) (L : Set H) (hL : ∀ h ∈ L, G.inv h = h)

/-- P. 54: the filling of holes: the free edges of the set `L` are removed, and the genera of the
vertices are not changed. -/
@[montpellier "148, 54"]
def cap : WeightedGraph S {h // h ∉ L} where
  origin h := G.origin h.val
  inv h := ⟨G.inv h.val, fun h1 => h.property (by
    have := hL _ h1
    rw [G.inv_inv] at this
    rwa [← this] at h1)⟩
  inv_inv h := Subtype.ext (G.inv_inv _)
  genus := G.genus

/-- P. 54: the edges which are not free, and so the connected components, do not change. -/
@[montpellier "148, 54"]
theorem toSimple_cap : (cap G L hL).toSimple = G.toSimple := by
  ext a b
  rw [toSimple_adj, toSimple_adj]
  refine and_congr_right fun hne => ⟨fun ⟨h, h1, h2⟩ => ⟨h.val, h1, h2⟩, fun ⟨h, h1, h2⟩ => ?_⟩
  refine ⟨⟨h, fun h3 => hne ?_⟩, h1, h2⟩
  rw [← h1, ← h2, hL h h3]

/-- P. 54: the filling of the holes of `L` lowers `ν` by the number of elements of `L`; the number
of edges and the total genus do not change. -/
@[montpellier "148, 54"]
theorem cap_type [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H] [DecidablePred (· ∈ L)] :
    (cap G L hL).nu + (univ.filter (· ∈ L)).card = G.nu ∧
      (cap G L hL).edges.card = G.edges.card ∧ (cap G L hL).totalGenus = G.totalGenus := by
  classical
  have h1 : (cap G L hL).nu + (univ.filter (· ∈ L)).card = G.nu := by
    have h2 : (cap G L hL).nu = (G.legs.filter fun h => h ∉ L).card := by
      rw [nu, legs]
      refine card_bij (fun h _ => h.val) (fun h hh => ?_) (fun a _ b _ e => Subtype.ext e)
        fun h hh => ?_
      · rw [mem_filter] at hh ⊢
        exact ⟨mem_filter.2 ⟨mem_univ _, congrArg Subtype.val hh.2⟩, h.property⟩
      · rw [mem_filter, legs, mem_filter] at hh
        exact ⟨⟨h, hh.2⟩, mem_filter.2 ⟨mem_univ _, Subtype.ext hh.1.2⟩, rfl⟩
    have h3 : univ.filter (· ∈ L) = G.legs.filter (· ∈ L) := by
      ext h
      simp only [mem_filter, mem_univ, true_and, legs]
      exact ⟨fun h1 => ⟨hL h h1, h1⟩, fun h1 => h1.2⟩
    rw [h2, h3, add_comm]
    exact card_filter_add_card_filter_not _
  have h2 : (cap G L hL).edges.card = G.edges.card := by
    have a := (cap G L hL).card_halfEdges
    have b := G.card_halfEdges
    have c := Fintype.card_subtype_compl (· ∈ L)
    have d := Fintype.card_subtype (· ∈ L)
    have e := Fintype.card_subtype_le (· ∈ L)
    lia
  refine ⟨h1, h2, ?_⟩
  have a := (cap G L hL).h1_add_card
  have b := G.h1_add_card
  have c : Fintype.card (cap G L hL).Pi0 = Fintype.card G.Pi0 :=
    Fintype.card_congr (by rw [Pi0, Pi0, toSimple_cap])
  have d : (cap G L hL).h1 = G.h1 := by lia
  rw [totalGenus, totalGenus, d]
  rfl

end Cap

/-- The total genus when edges are cut (the operation of p. 57): it loses the number of edges cut,
and gains the number of new connected components. The genera of the vertices do not change (p. 59),
and this formula, which is not on the page, follows. -/
theorem totalGenus_cut [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (G : WeightedGraph S H) {C : Finset (Sym2 H)} (hC : C ⊆ G.edges) [Fintype G.Pi0]
    [Fintype (G.cut C).Pi0] : (G.cut C).totalGenus + C.card + Fintype.card G.Pi0 =
      G.totalGenus + Fintype.card (G.cut C).Pi0 := by
  have a := (G.cut C).h1_add_card
  have b := G.h1_add_card
  have c := (nu_cut hC).2
  have d := card_sdiff_add_card_eq_card hC
  rw [c] at a
  have e : ∑ α, (G.cut C).genus α = ∑ α, G.genus α := rfl
  rw [totalGenus, totalGenus, e]
  lia

/-- Pp. 57, 59: the cutting is undone by the glueing: cutting the edges of `C` and glueing the pairs
of free edges so obtained gives back the graph. -/
@[montpellier "148, 57", montpellier "148, 59"]
theorem cut_glue [Fintype H] [DecidableEq H] (G : WeightedGraph S H) {C : Finset (Sym2 H)} :
    ∃ (τ : H → H) (hτ : ∀ h, τ (τ h) = h) (hG : ∀ h, τ h ≠ h → (G.cut C).inv h = h),
      (∀ h, τ h ≠ h → s(h, τ h) ∈ C) ∧ (G.cut C).glue τ hτ hG = G := by
  let τ : H → H := fun h => if s(h, G.inv h) ∈ C then G.inv h else h
  have t1 : ∀ {h}, s(h, G.inv h) ∈ C → τ h = G.inv h := fun h => ite_eq_left h
  have t2 : ∀ {h}, s(h, G.inv h) ∉ C → τ h = h := fun h => ite_eq_right h
  have hτ : ∀ h, τ (τ h) = h := fun h => by
    by_cases h1 : s(h, G.inv h) ∈ C
    · rw [t1 h1, t1 (by rwa [G.mk_inv]), G.inv_inv]
    · rw [t2 h1, t2 h1]
  have hG : ∀ h, τ h ≠ h → (G.cut C).inv h = h := fun h hh => by
    by_contra h1
    exact hh (t2 (cut_inv_ne_iff.1 h1).2)
  refine ⟨τ, hτ, hG, fun h hh => ?_, WeightedGraph.ext rfl (funext fun h => ?_) rfl⟩
  · by_cases h1 : s(h, G.inv h) ∈ C
    · rwa [t1 h1]
    · exact absurd (t2 h1) hh
  · change (if τ h = h then (G.cut C).inv h else τ h) = G.inv h
    by_cases h1 : s(h, G.inv h) ∈ C
    · by_cases h2 : τ h = h
      · have h3 : G.inv h = h := (t1 h1).symm.trans h2
        rw [ite_eq_left h2, h3]
        by_contra h4
        exact (cut_inv_ne_iff.1 h4).1 h3
      · rw [ite_eq_right h2, t1 h1]
    · rw [ite_eq_left (t2 h1)]
      by_cases h3 : G.inv h = h
      · rw [h3]
        by_contra h4
        exact (cut_inv_ne_iff.1 h4).1 h3
      · exact (cut_inv_of_ne (cut_inv_ne_iff.2 ⟨h3, h1⟩)).symm

end Grothendieck.Folder148
