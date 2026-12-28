/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.Combinatorics.Folder154Reflections
import Grothendieck.Attr

/-!
# Folder 154, page 85: the half-turn around a side of the polygon

As read, page 85 says that the image of `π₁(𝒳~, D) → Aut Pol(D) = 𝔻_{2n}`, where one may not cross
the supersingular positions, contains the reflection of the polygon of `D` in each of its sides, by
a closed path which makes a « "demi-tour" de `D` autour de […] cette arête », and that it is
therefore of index `1` or `2`. In `Folder154Reflections` the reflections in the image are a
hypothesis. Here they are computed, in a model, from the half-turn.

## The model, which is ours

* A position is the cyclic sequence of the `2n` sides of `Pol(D)`, each in a region of `Σ` on the
  double covering of the plane, and of the lines met between them (`Position`).
* The steps are the sweeps over a vertex of `Σ` (`Sweeps`) and, as an option, the crossing of a
  supersingular position (`Crosses`); both keep the places of the sides.
* `π₁` is replaced by the closed paths made of these steps, and its image by the group `loops₀` of
  the transports along those without crossing (`Path`).

## Main results

* `HalfTurn.eq_renumber`, `HalfTurn.sideRefl_mem`: if `D` passes once each vertex and its side `t₀`
  stays in its region, `D` is found again, and the transport is the reflection in the side `t₀`;
* `Path.mem_sideGroup_iff`: a closed path keeps the two classes of sides exactly when its number of
  crossings is even;
* `loops₀_eq_sideGroup`: if the half-turns exist, `loops₀ D` is the subgroup of index `2` generated
  by the reflections in the sides; `tri_loops₀`: this is so, without hypothesis, for three lines.

## What is not proved

That the half-turns exist for every `Σ`: this is the hypothesis of `loops₀_eq_sideGroup`. That
`loops₀ D` is the image of the topological `π₁(𝒳~, D)`: it stands for it. The reflections in the
vertices, for which the page allows a crossing, and the end of the page, of very uncertain reading,
are not treated.

## References

* A. Grothendieck, Folder 154, pp. 85, 86 (reading `transcripts/154/154.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder154HalfTurn

open DihedralGroup Folder154Reflections

variable {n : ℕ} {L : Type*} [DecidableEq L]

/-! ## Positions -/

/-- A position `D` relative to the system `Σ` of the `n` lines `L`, whose regions, on the double
covering of the plane, are given by the set `T` of their signs: the polygon `Pol(D)`, with its sides
numbered in cyclic order. The side `t` lies in the region `reg t`, and `D` meets the line `line t`
between the sides `t` and `t + 1`; the sides `t` and `t + n` are the two banks of one segment of `D`
and lie in opposite regions. -/
@[montpellier "154, 85", ext (iff := false)]
structure Position (T : Set (L → ZMod 2)) (n : ℕ) where
  /-- the region of a side -/
  reg : ZMod (2 * n) → L → ZMod 2
  /-- the line met between two sides -/
  line : ZMod (2 * n) → L
  mem : ∀ t, reg t ∈ T
  step : ∀ t, reg (t + 1) = reg t + Pi.single (line t) 1
  bank : ∀ t, reg (t + n) = reg t + 1
  card : Nat.card L = n

namespace Position

variable {T : Set (L → ZMod 2)}

theorem step_apply (D : Position T n) (t : ZMod (2 * n)) (l : L) :
    D.reg (t + 1) l = D.reg t l + if D.line t = l then 1 else 0 := by
  rw [D.step, Pi.add_apply, Pi.single_apply]; simp only [eq_comm]

theorem line_eq {D E : Position T n} {t t' : ZMod (2 * n)} (h : E.reg t' = D.reg t)
    (h' : E.reg (t' + 1) = D.reg (t + 1)) : E.line t' = D.line t := by
  have := congrFun h' (E.line t')
  rw [step_apply, step_apply, h, ite_eq_left rfl] at this
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at this
  exact one_ne_zero (add_left_cancel this)

theorem ext_reg {D E : Position T n} (h : ∀ t, D.reg t = E.reg t) : D = E :=
  Position.ext (funext h) (funext fun t => line_eq (h t) (h _))

theorem line_bank (D : Position T n) (t : ZMod (2 * n)) : D.line (t + n) = D.line t := by
  have h := congrFun (D.bank (t + 1)) (D.line (t + n))
  rw [add_right_comm, step_apply, D.bank, Pi.add_apply, Pi.add_apply, step_apply,
    ite_eq_left rfl] at h
  by_contra hne
  rw [ite_eq_right (Ne.symm hne), add_zero] at h
  exact one_ne_zero (add_eq_left.1 h)

theorem exists_line (D : Position T n) (t : ZMod (2 * n)) (l : L) :
    ∃ i < n, D.line (t + (i : ℕ)) = l := by
  by_contra! h
  have key : ∀ i ≤ n, D.reg (t + (i : ℕ)) l = D.reg t l := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [Nat.cast_succ, ← add_assoc, step_apply, ite_eq_right (h i hi), add_zero, ih (by omega)]
  have := key n le_rfl
  rw [D.bank] at this
  exact one_ne_zero (add_eq_left.1 this)

theorem line_bij (D : Position T n) (t : ZMod (2 * n)) :
    Function.Bijective fun i : Fin n => D.line (t + (i : ℕ)) := by
  have hs : Function.Surjective fun i : Fin n => D.line (t + (i : ℕ)) := fun l =>
    let ⟨i, hi, h⟩ := D.exists_line t l
    ⟨⟨i, hi⟩, h⟩
  have : Finite L := Finite.of_surjective _ hs
  exact (Nat.bijective_iff_surjective_and_card _).2 ⟨hs, by rw [D.card, Nat.card_fin]⟩

/-- The rank of the line `l` when one goes along `D` from the side `t`. -/
noncomputable def rank (D : Position T n) (t : ZMod (2 * n)) (l : L) : ℕ :=
  (D.exists_line t l).choose

theorem rank_lt (D : Position T n) (t : ZMod (2 * n)) (l : L) : D.rank t l < n :=
  (D.exists_line t l).choose_spec.1

theorem line_rank (D : Position T n) (t : ZMod (2 * n)) (l : L) :
    D.line (t + (D.rank t l : ℕ)) = l := (D.exists_line t l).choose_spec.2

theorem rank_eq_iff (D : Position T n) (t : ZMod (2 * n)) {l : L} {i : ℕ} (hi : i < n) :
    D.rank t l = i ↔ D.line (t + (i : ℕ)) = l := by
  refine ⟨fun h => h ▸ D.line_rank t l, fun h => ?_⟩
  exact congrArg Fin.val ((D.line_bij t).1 (a₁ := ⟨_, D.rank_lt t l⟩) (a₂ := ⟨i, hi⟩)
    ((D.line_rank t l).trans h.symm))

theorem rank_injective (D : Position T n) (t : ZMod (2 * n)) : Function.Injective (D.rank t) :=
  fun l l' h => by rw [← D.line_rank t l, h, D.line_rank]

/-- The regions of the sides from the ranks of the lines. -/
theorem reg_add (D : Position T n) (t : ZMod (2 * n)) (l : L) {i : ℕ} (hi : i ≤ n) :
    D.reg (t + (i : ℕ)) l = D.reg t l + if D.rank t l < i then 1 else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ, ← add_assoc, step_apply, ih (by omega), add_assoc]
    simp only [← D.rank_eq_iff t (show i < n by omega)]
    congr 1
    split_ifs <;> first | omega | simp

end Position

/-! ## Changes of numbering -/

theorem sideAct_mul (g h : DihedralGroup (2 * n)) (t : ZMod (2 * n)) :
    sideAct (g * h) t = sideAct g (sideAct h t) := by
  rcases g with i | i <;> rcases h with j | j <;>
    simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, sideAct] <;> ring

@[simp] theorem sideAct_one (t : ZMod (2 * n)) : sideAct 1 t = t := add_zero t

/-- `sideRefl t₀` is the symmetry of the polygon which keeps the side `t₀`. -/
theorem sideAct_sideRefl (t₀ t : ZMod (2 * n)) : sideAct (sideRefl t₀) t = 2 * t₀ - t := by
  rw [sideRefl, sideAct]; ring

variable {T : Set (L → ZMod 2)}

/-- The same position with its sides numbered otherwise: the side `t` gets the number `g t`. -/
@[montpellier "154, 85"]
def Position.renumber (D : Position T n) (g : DihedralGroup (2 * n)) : Position T n where
  reg t := D.reg (sideAct g⁻¹ t)
  line t := match g with
    | r i => D.line (t - i)
    | sr i => D.line (-i - t - 2)
  mem _ := D.mem _
  step t := by
    rcases g with i | i
    · rw [inv_r, sideAct, sideAct, show t + 1 + -i = t + -i + 1 by ring, D.step,
        ← sub_eq_add_neg]
    · rw [inv_sr, sideAct, sideAct, show -i - t - 1 = -i - t - 2 + 1 by ring, D.step,
        show -i - (t + 1) - 1 = -i - t - 2 by ring, add_assoc]
      exact (add_eq_left.2 (funext fun _ => CharTwo.add_self_eq_zero _)).symm
  bank t := by
    rcases g with i | i
    · rw [inv_r, sideAct, sideAct, add_right_comm, D.bank]
    · rw [inv_sr, sideAct, sideAct, ← D.bank]
      congr 1; linear_combination -Folder154Transport.bank n
  card := D.card

theorem Position.reg_renumber (D : Position T n) (g : DihedralGroup (2 * n)) (t : ZMod (2 * n)) :
    (D.renumber g).reg (sideAct g t) = D.reg t := by
  change D.reg (sideAct g⁻¹ (sideAct g t)) = _
  rw [← sideAct_mul, inv_mul_cancel, sideAct_one]

theorem Position.renumber_renumber (D : Position T n) (g h : DihedralGroup (2 * n)) :
    (D.renumber g).renumber h = D.renumber (h * g) :=
  ext_reg fun t => by simp only [renumber, mul_inv_rev, sideAct_mul]

theorem Position.renumber_one (D : Position T n) : D.renumber 1 = D :=
  ext_reg fun t => by simp only [renumber, inv_one, sideAct_one]

/-! ## The steps -/

/-- `D` sweeps over a vertex of `Σ` and becomes `E`. The `k + 1` lines through the vertex are met by
`D` at the places `a, …, a + k` (and, on the other bank, `a + n, …, a + k + n`), and by `E` in the
opposite order; the other sides stay in their regions, at the same places, and this is how the
numberings of `Pol(D)` and `Pol(E)` are compared. The regions which only these lines separate from
the side `a` are those of the sides which end at the vertex, for `D` and for `E`: this says that the
lines pass through one point. -/
@[montpellier "154, 85"]
structure Sweeps (D E : Position T n) (a : ZMod (2 * n)) (k : ℕ) : Prop where
  pos : 1 ≤ k
  lt : k < n
  line : ∀ i ≤ k, E.line (a + (i : ℕ)) = D.line (a + ((k - i : ℕ) : ZMod (2 * n)))
  reg : ∀ i, k < i → i ≤ n → E.reg (a + (i : ℕ)) = D.reg (a + (i : ℕ))
  vertex : ∀ x ∈ T, (∀ l, (∀ i ≤ k, D.line (a + (i : ℕ)) ≠ l) → x l = D.reg a l) →
    ∃ i ≤ k + 1, x = D.reg (a + (i : ℕ)) ∨ x = E.reg (a + (i : ℕ))

/-- `D`, close to the line `l`, crosses the supersingular position `D_l`: every side passes to the
other bank of `l`, and keeps its place. -/
@[montpellier "154, 85"]
def Crosses (D E : Position T n) (l : L) : Prop := ∀ t, E.reg t = D.reg t + Pi.single l 1

variable {D E : Position T n} {a : ZMod (2 * n)} {k : ℕ}

theorem Sweeps.reg_base (h : Sweeps D E a k) : E.reg a = D.reg a := by
  have := h.reg n h.lt le_rfl
  rwa [D.bank, E.bank, add_left_inj] at this

theorem Sweeps.symm (h : Sweeps D E a k) : Sweeps E D a k where
  pos := h.pos
  lt := h.lt
  line i hi := by rw [h.line _ (Nat.sub_le _ _), Nat.sub_sub_self hi]
  reg i h1 h2 := (h.reg i h1 h2).symm
  vertex x hx hl := by
    obtain ⟨i, hi, e⟩ := h.vertex x hx fun l hl' => by
      rw [hl l fun i hi => by rw [h.line i hi]; exact hl' _ (Nat.sub_le _ _), h.reg_base]
    exact ⟨i, hi, e.symm⟩

/-- The sides which end at the vertex change their regions: this is where `D` moves. -/
theorem Sweeps.reg_ne (h : Sweeps D E a k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) :
    E.reg (a + (i : ℕ)) ≠ D.reg (a + (i : ℕ)) := by
  intro e
  have hn := h.lt
  have e1 := congrFun e (D.line a)
  have r1 : D.rank a (D.line a) = 0 := (D.rank_eq_iff a (by omega)).2 (by simp)
  have r2 : E.rank a (D.line a) = k :=
    (E.rank_eq_iff a hn).2 (by rw [h.line k le_rfl]; simp)
  rw [E.reg_add a _ (by omega), D.reg_add a _ (by omega), r1, r2, h.reg_base,
    ite_eq_right (by omega), ite_eq_left (by omega)] at e1
  exact zero_ne_one (add_left_cancel e1)

/-! ## Paths, and the group of the transports along the closed ones -/

/-- `Path D E ν g`: one goes from `D` to `E` by sweeps, by `ν` crossings of supersingular positions
and by changes of numbering, and `g` is the transport `Pol(D) → Pol(E)`. A sweep and a crossing keep
the places; the numbering of the sides is an arbitrary choice, and its change is recorded. -/
@[montpellier "154, 85"]
inductive Path : Position T n → Position T n → ℕ → DihedralGroup (2 * n) → Prop
  | renumber (D : Position T n) (g) : Path D (D.renumber g) 0 g
  | sweep {D E : Position T n} {a k} : Sweeps D E a k → Path D E 0 1
  | cross {D E : Position T n} {l} : Crosses D E l → Path D E 1 1
  | trans {D E F : Position T n} {μ ν g h} : Path D E μ g → Path E F ν h → Path D F (μ + ν) (h * g)

theorem Path.refl (D : Position T n) : Path D D 0 1 := by
  simpa only [D.renumber_one] using Path.renumber D 1

theorem Path.symm {ν : ℕ} {g : DihedralGroup (2 * n)} (h : Path D E ν g) : Path E D ν g⁻¹ := by
  induction h with
  | renumber D g =>
    simpa only [D.renumber_renumber, inv_mul_cancel, D.renumber_one] using
      Path.renumber (D.renumber g) g⁻¹
  | sweep h => rw [inv_one]; exact .sweep h.symm
  | @cross D E l h =>
    rw [inv_one]
    refine .cross (l := l) fun t => ?_
    rw [h t, add_assoc]
    exact (add_eq_left.2 (funext fun _ => CharTwo.add_self_eq_zero _)).symm
  | trans _ _ h1 h2 => rw [mul_inv_rev, add_comm]; exact h2.trans h1

/-- The transports along the closed paths at `D` without crossing. It stands for the image of
`π₁(𝒳~, D)`. -/
@[montpellier "154, 85"]
def loops₀ (D : Position T n) : Subgroup (DihedralGroup (2 * n)) where
  carrier := {g | Path D D 0 g}
  one_mem' := .refl D
  mul_mem' := fun h h' => h'.trans h
  inv_mem' := fun h => h.symm

/-! ## The two classes of sides -/

theorem sum_reg [Fintype L] (D : Position T n) (t s : ZMod (2 * n)) :
    ∑ l, D.reg (t + s) l = ∑ l, D.reg t l + red n s := by
  have hc : ∀ t, ∑ l, D.reg (t + 1) l = ∑ l, D.reg t l + 1 := fun t => by
    rw [D.step]; simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, Finset.sum_pi_single']; simp
  have hn : 0 < n := (Nat.zero_le _).trans_lt (D.rank_lt 0 (D.line 0))
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [← ZMod.natCast_zmod_val s]
  induction s.val with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ, ← add_assoc, hc, ih, map_add, map_one, add_assoc]

theorem Path.sum_reg [Fintype L] {ν : ℕ} {g : DihedralGroup (2 * n)} (h : Path D E ν g)
    (t : ZMod (2 * n)) :
    ∑ l, E.reg (sideAct g t) l = ∑ l, D.reg t l + ν := by
  induction h generalizing t with
  | renumber D g => rw [D.reg_renumber]; simp
  | @sweep D E a k h =>
    have e : t = a + (t - a) := by ring
    rw [sideAct_one, e, Folder154HalfTurn.sum_reg E, Folder154HalfTurn.sum_reg D, h.reg_base]
    simp
  | cross h =>
    rw [sideAct_one, h]; simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, Finset.sum_pi_single']; simp
  | trans _ _ h1 h2 => rw [sideAct_mul, h2, h1]; push_cast; ring

/-- **The transport along a closed path keeps the two classes of sides exactly when the number of
crossings is even.** -/
@[montpellier "154, 85"]
theorem Path.mem_sideGroup_iff {ν : ℕ} {g : DihedralGroup (2 * n)} (h : Path D D ν g) :
    g ∈ sideGroup n ↔ Even ν := by
  have : Finite L := .of_surjective _ (D.line_bij 0).2
  have := Fintype.ofFinite L
  have h1 := h.sum_reg 0
  rw [← zero_add (sideAct g 0), Folder154HalfTurn.sum_reg] at h1
  rw [← ZMod.natCast_eq_zero_iff_even, ← add_left_cancel h1]
  rcases g with i | i
  · rw [sideGroup, mem_ker_r, sideAct, zero_add, one_mul]
  · rw [sideGroup, mem_ker_sr, sideAct, map_sub, map_sub, map_neg, map_zero, map_one]
    generalize red n i = x; revert x; decide

/-- Without crossing, the two classes of sides are kept. -/
@[montpellier "154, 85"]
theorem loops₀_le_sideGroup (D : Position T n) : loops₀ D ≤ sideGroup n := fun _ h =>
  (Path.mem_sideGroup_iff h).2 Even.zero

/-! ## The half-turn around a side -/

/-- `D` makes a half-turn around its side `t₀`, and becomes `E`: it goes on by sweeps, the side `t₀`
stays in its region (`D` turns around a point of this side), and `D` passes once each vertex
of `Σ`: as two lines meet at one point, for any two lines there is one sweep over a vertex
common to them. That `E` is again the line `D` is not supposed. -/
@[montpellier "154, 85"]
structure HalfTurn (D : Position T n) (t₀ : ZMod (2 * n)) (E : Position T n) where
  /-- the number of vertices -/
  m : ℕ
  /-- the successive positions -/
  pos : ℕ → Position T n
  /-- the place of the vertex swept over -/
  a : ℕ → ZMod (2 * n)
  /-- the number of the lines through this vertex, minus one -/
  k : ℕ → ℕ
  first : pos 0 = D
  last : pos m = E
  sweeps : ∀ j < m, Sweeps (pos j) (pos (j + 1)) (a j) (k j)
  fixed : ∀ j ≤ m, (pos j).reg t₀ = D.reg t₀
  once : ∀ l l', l ≠ l' → ∃! j, j < m ∧ (∃ i ≤ k j, (pos j).line (a j + (i : ℕ)) = l) ∧
    ∃ i ≤ k j, (pos j).line (a j + (i : ℕ)) = l'

/-- A sweep which does not move the side `t₀` takes place, seen from `t₀`, between the places `s`
and `s + k`, with `s + k < n`. -/
theorem Sweeps.exists_place (h : Sweeps D E a k) {t₀ : ZMod (2 * n)}
    (h0 : E.reg t₀ = D.reg t₀) :
    ∃ s, s + k < n ∧ (t₀ + (s : ℕ) = a ∨ t₀ + (s : ℕ) = a + n) := by
  have hk := h.lt
  have hb := Folder154Transport.bank n
  have : NeZero (2 * n) := ⟨by omega⟩
  have hv := ZMod.val_lt (a - t₀)
  have hc := ZMod.natCast_zmod_val (a - t₀)
  obtain ⟨s, hs, e⟩ : ∃ s < n, t₀ + (s : ℕ) = a ∨ t₀ + (s : ℕ) = a + n := by
    rcases lt_or_ge (a - t₀).val n with h | h
    · exact ⟨_, h, .inl (by rw [hc]; ring)⟩
    · refine ⟨(a - t₀).val - n, by omega, .inr ?_⟩
      rw [Nat.cast_sub h, hc]; linear_combination -hb
  refine ⟨s, ?_, e⟩
  by_contra! hsk
  refine h.reg_ne (i := n - s) (by omega) (by omega) ?_
  rw [Nat.cast_sub hs.le]
  rcases e with e | e
  · rw [show a + ((n : ZMod (2 * n)) - s) = t₀ + n by rw [← e]; ring, E.bank, D.bank, h0]
  · rw [show a + ((n : ZMod (2 * n)) - s) = t₀ by linear_combination -e, h0]

/-- The effect of a sweep on the ranks of the lines, seen from the side `t₀`. -/
theorem Sweeps.rank_eq (h : Sweeps D E a k) {t₀ : ZMod (2 * n)} (h0 : E.reg t₀ = D.reg t₀) :
    ∃ s, s + k < n ∧
      (∀ l, (∃ i ≤ k, D.line (a + (i : ℕ)) = l) ↔ s ≤ D.rank t₀ l ∧ D.rank t₀ l ≤ s + k) ∧
      ∀ l, E.rank t₀ l =
        if s ≤ D.rank t₀ l ∧ D.rank t₀ l ≤ s + k then 2 * s + k - D.rank t₀ l
        else D.rank t₀ l := by
  obtain ⟨s, hs, e⟩ := h.exists_place h0
  have hb := Folder154Transport.bank n
  have key : ∀ (F : Position T n) (i : ℕ), F.line (t₀ + ((s + i : ℕ) : ZMod (2 * n))) =
      F.line (a + (i : ℕ)) := by
    intro F i
    rcases e with e | e
    · congr 1; push_cast; linear_combination e
    · rw [← F.line_bank (a + (i : ℕ))]; congr 1; push_cast; linear_combination e
  refine ⟨s, hs, fun l => ?_, fun l => ?_⟩
  · constructor
    · rintro ⟨i, hi, hl⟩
      rw [(D.rank_eq_iff t₀ (i := s + i) (by omega)).2 (by rw [key, hl])]; omega
    · intro hl
      refine ⟨D.rank t₀ l - s, by omega, ?_⟩
      rw [← key, Nat.add_sub_cancel' hl.1, D.line_rank]
  · have hr := D.rank_lt t₀ l
    have hl := D.line_rank t₀ l
    split_ifs with hc
    · refine (E.rank_eq_iff t₀ (by omega)).2 ?_
      rw [show 2 * s + k - D.rank t₀ l = s + (k - (D.rank t₀ l - s)) by omega, key,
        h.line _ (Nat.sub_le _ _), Nat.sub_sub_self (by omega), ← key,
        Nat.add_sub_cancel' hc.1, hl]
    · refine (E.rank_eq_iff t₀ hr).2 ?_
      have hout : ∀ i, k < i → i < n → E.line (a + (i : ℕ)) = D.line (a + (i : ℕ)) :=
        fun i h1 h2 => Position.line_eq (h.reg i h1 h2.le) (by
          have := h.reg (i + 1) (by omega) h2
          rwa [Nat.cast_succ, ← add_assoc] at this)
      by_cases hlt : s ≤ D.rank t₀ l
      · conv_rhs => rw [← hl]
        rw [← Nat.add_sub_cancel' hlt, key, key]
        exact hout _ (by omega) (by omega)
      · conv_rhs => rw [← hl]
        rw [← E.line_bank, ← D.line_bank]
        have e2 : t₀ + ((D.rank t₀ l : ℕ) : ZMod (2 * n)) + n =
            t₀ + ((s + (n + D.rank t₀ l - s) : ℕ) : ZMod (2 * n)) := by
          rw [Nat.add_sub_cancel' (by omega)]; push_cast; ring
        rw [e2, key, key]
        exact hout _ (by omega) (by omega)

/-- After the half-turn the lines are met in the opposite order from the side `t₀`. -/
theorem HalfTurn.rank_lt_iff {t₀ : ZMod (2 * n)} (H : HalfTurn D t₀ E) {l l' : L} (hne : l ≠ l') :
    E.rank t₀ l < E.rank t₀ l' ↔ D.rank t₀ l' < D.rank t₀ l := by
  obtain ⟨j₀, ⟨hj₀, hs⟩, hu⟩ := H.once l l' hne
  have hD : D.rank t₀ l ≠ D.rank t₀ l' := (D.rank_injective t₀).ne hne
  have key : ∀ j ≤ H.m, ((H.pos j).rank t₀ l < (H.pos j).rank t₀ l' ↔
      if j₀ < j then D.rank t₀ l' < D.rank t₀ l else D.rank t₀ l < D.rank t₀ l') := by
    intro j
    induction j with
    | zero => intro _; rw [H.first]; simp
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have hP : (H.pos j).rank t₀ l ≠ (H.pos j).rank t₀ l' :=
        ((H.pos j).rank_injective t₀).ne hne
      obtain ⟨s, hs', hm, hr⟩ := (H.sweeps j hj).rank_eq (t₀ := t₀)
        ((H.fixed _ hj).trans (H.fixed _ (by omega)).symm)
      rw [hr, hr]
      by_cases e : j = j₀
      · subst e
        rw [hm, hm] at hs
        rw [ite_eq_right (lt_irrefl _)] at ih
        rw [ite_eq_left hs.1, ite_eq_left hs.2, ite_eq_left (Nat.lt_succ_self _)]
        omega
      · have hn : ¬((s ≤ (H.pos j).rank t₀ l ∧ (H.pos j).rank t₀ l ≤ s + H.k j) ∧
            s ≤ (H.pos j).rank t₀ l' ∧ (H.pos j).rank t₀ l' ≤ s + H.k j) := by
          rw [← hm, ← hm]; exact fun hc => e (hu j ⟨hj, hc⟩)
        have e2 : j₀ < j + 1 ↔ j₀ < j := by omega
        simp only [e2, ← ih]
        split_ifs <;> omega
  have := key H.m le_rfl
  rwa [H.last, ite_eq_left hj₀] at this

theorem HalfTurn.rank_add {t₀ : ZMod (2 * n)} (H : HalfTurn D t₀ E) (l : L) :
    D.rank t₀ l + E.rank t₀ l + 1 = n := by
  let ψ : Fin n → Fin n := fun i =>
    Fin.rev ⟨E.rank t₀ (D.line (t₀ + (i : ℕ))), E.rank_lt t₀ _⟩
  have hψ : StrictMono ψ := fun i j hij => by
    refine Fin.rev_lt_rev.2 (Fin.mk_lt_mk.2 ?_)
    rw [H.rank_lt_iff ((D.line_bij t₀).1.ne hij.ne'), (D.rank_eq_iff t₀ i.isLt).2 rfl,
      (D.rank_eq_iff t₀ j.isLt).2 rfl]
    exact hij
  have h := congrArg Fin.val (DFunLike.congr_fun (Subsingleton.elim
    (hψ.orderIsoOfSurjective _ (Finite.surjective_of_injective hψ.injective))
    (OrderIso.refl _)) ⟨D.rank t₀ l, D.rank_lt t₀ l⟩)
  have h1 := E.rank_lt t₀ l
  simp only [StrictMono.coe_orderIsoOfSurjective, OrderIso.refl_apply, ψ, D.line_rank,
    Fin.val_rev] at h
  omega

/-- **Page 85**: after a half-turn around the side `t₀`, the position `D` is found again, with its
sides numbered by the symmetry with respect to `t₀`. -/
@[montpellier "154, 85"]
theorem HalfTurn.eq_renumber {t₀ : ZMod (2 * n)} (H : HalfTurn D t₀ E) :
    E = D.renumber (sideRefl t₀) := by
  have h0 : E.reg t₀ = D.reg t₀ := by rw [← H.last]; exact H.fixed _ le_rfl
  have hb := Folder154Transport.bank n
  have key : ∀ i ≤ n, E.reg (t₀ + (i : ℕ)) = D.reg (t₀ - (i : ℕ)) := by
    intro i hi
    have e : t₀ - ((i : ℕ) : ZMod (2 * n)) = t₀ + ((n - i : ℕ) : ZMod (2 * n)) + n := by
      rw [Nat.cast_sub hi]; linear_combination -hb
    rw [e, D.bank]
    funext l
    rw [Pi.add_apply, Pi.one_apply, E.reg_add t₀ l hi, D.reg_add t₀ l (Nat.sub_le _ _), h0,
      add_assoc]
    have := H.rank_add l
    congr 1
    split_ifs <;> first | omega | decide
  refine Position.ext_reg fun t => ?_
  have hn : 0 < n := (Nat.zero_le _).trans_lt (D.rank_lt 0 (D.line 0))
  have : NeZero (2 * n) := ⟨by omega⟩
  have hv := ZMod.val_lt (t - t₀)
  have hc := ZMod.natCast_zmod_val (t - t₀)
  have hR : (D.renumber (sideRefl t₀)).reg t = D.reg (2 * t₀ - t) := by
    rw [← D.reg_renumber (sideRefl t₀) (2 * t₀ - t), sideAct_sideRefl]; congr 1; ring
  rw [hR]
  rcases le_or_gt (t - t₀).val n with h | h
  · have := key _ h
    rw [hc] at this
    convert this using 2 <;> ring
  · have := key ((t - t₀).val - n) (by omega)
    rw [Nat.cast_sub h.le, hc] at this
    rw [show t = t₀ + (t - t₀ - n) + n by ring, E.bank, this, ← D.bank]
    congr 1; linear_combination hb

/-- **Page 85**: the closed path along a half-turn of `D` around a side, without crossing, has for
transport the symmetry of `Pol(D)` with respect to this side. -/
@[montpellier "154, 85"]
theorem HalfTurn.sideRefl_mem {t₀ : ZMod (2 * n)} (H : HalfTurn D t₀ E) :
    sideRefl t₀ ∈ loops₀ D := by
  have h1 : ∀ j ≤ H.m, Path D (H.pos j) 0 1 := by
    intro j
    induction j with
    | zero => intro _; rw [H.first]; exact .refl D
    | succ j ih =>
      intro hj
      simpa using (ih (by omega)).trans (.sweep (H.sweeps j hj))
  have h2 := h1 H.m le_rfl
  rw [H.last, H.eq_renumber] at h2
  have h3 : Path D D 0 (sideRefl t₀)⁻¹ := by simpa using h2.trans (Path.renumber D _).symm
  rw [← inv_inv (sideRefl t₀)]
  exact h3.symm

/-! ## The image -/

/-- **Page 85, « L'image de `π₁(𝒳~)` dans `𝔻_{2n}` est donc d'indice `1` ou `2` »**, if `D` can make
a half-turn around each of its sides; in the model the index is `2`. -/
@[montpellier "154, 85"]
theorem loops₀_eq_sideGroup (h : ∀ t, ∃ E, Nonempty (HalfTurn D t E)) :
    loops₀ D = sideGroup n ∧ (loops₀ D).index = 2 := by
  have e := (image_eq_sideGroup (G := loops₀ D)
    (fun t => let ⟨_, ⟨H⟩⟩ := h t; H.sideRefl_mem) (loops₀_le_sideGroup D)).1
  exact ⟨e, by rw [e, index_sideGroup]⟩

/-! ## Three lines, side by side -/

/-- Three lines without common point: all the signs are regions. The position after `j` sweeps of
the half-turn around the side `t₀`, from a position which meets the lines `0, 1, 2, 0, 1, 2`; the
lines, in the order in which they are first met from `t₀`, become `012, 102, 120, 210`. -/
def tri (t₀ : ZMod (2 * 3)) (j : Fin 4) : Position (Set.univ : Set (Fin 3 → ZMod 2)) 3 :=
  let w : Fin 4 → Fin 3 → Fin 3 := ![![0, 1, 2], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]]
  let line (t₀ : ZMod (2 * 3)) (j : Fin 4) (t : ZMod (2 * 3)) : Fin 3 :=
    Fin.ofNat 3 (t₀.val + w j (Fin.ofNat 3 (t - t₀).val))
  let reg (t₀ : ZMod (2 * 3)) (j : Fin 4) (t : ZMod (2 * 3)) (l : Fin 3) : ZMod 2 :=
    (if (t₀ - l.val - 1).val < 3 then 1 else 0) +
      ∑ i : Fin 6, if i.val < (t - t₀).val ∧ line t₀ j (t₀ + i.val) = l then 1 else 0
  { reg := reg t₀ j
    line := line t₀ j
    mem := fun _ => trivial
    step := by revert t₀ j; decide +kernel
    bank := by revert t₀ j; decide +kernel
    card := by simp }

/-- **For three lines the hypothesis holds**: `D` can make a half-turn around each of its six sides,
and the transports without crossing are the subgroup of index `2`. -/
@[montpellier "154, 85"]
theorem tri_loops₀ : loops₀ (tri 0 0) = sideGroup 3 ∧ (loops₀ (tri 0 0)).index = 2 := by
  refine loops₀_eq_sideGroup fun t₀ => ⟨tri t₀ 3, ⟨{
    m := 3, pos := fun j => tri t₀ (Fin.ofNat 4 j)
    a := fun j => t₀ + ((j % 2 : ℕ)), k := fun _ => 1
    first := Position.ext_reg (by revert t₀; decide +kernel)
    last := rfl
    sweeps := fun j hj => ⟨le_rfl, by norm_num, ?_, fun i h1 h2 => ?_, fun x hx => ?_⟩
    fixed := by revert t₀; decide +kernel
    once := fun l l' h => ?_ }⟩⟩
  · revert t₀ j; decide +kernel
  · have : ∀ t₀, ∀ j < 3, ∀ i ≤ 3, 1 < i → (tri t₀ (Fin.ofNat 4 (j + 1))).reg
        (t₀ + ((j % 2 : ℕ)) + (i : ℕ)) = (tri t₀ (Fin.ofNat 4 j)).reg
        (t₀ + ((j % 2 : ℕ)) + (i : ℕ)) := by decide +kernel
    exact this t₀ j hj i h2 h1
  · clear hx; revert t₀ j x; decide +kernel
  · have : ∀ t₀, ∀ l l' : Fin 3, l ≠ l' → ∃ j < 3, ∀ j' < 3,
        ((∃ i ≤ 1, (tri t₀ (Fin.ofNat 4 j')).line (t₀ + ((j' % 2 : ℕ)) + (i : ℕ)) = l) ∧
          ∃ i ≤ 1, (tri t₀ (Fin.ofNat 4 j')).line (t₀ + ((j' % 2 : ℕ)) + (i : ℕ)) = l') ↔
        j' = j := by decide +kernel
    obtain ⟨j, hj, hu⟩ := this t₀ l l' h
    exact ⟨j, ⟨hj, (hu j hj).2 rfl⟩, fun j' h' => (hu j' h'.1).1 h'.2⟩

end Grothendieck.Folder154HalfTurn
