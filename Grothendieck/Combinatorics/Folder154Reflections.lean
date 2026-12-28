/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.Combinatorics.Folder154Transport
import Grothendieck.Attr

/-!
# Folder 154, pages 85 and 86: reflections of the polygon and the image of the monodromy

`Pol(D)` is a polygon with `2n` vertices, the places `t : ℤ/2n` where `D` meets the lines of `Σ`,
and `𝔻_{2n}` is its group, of order `4n`. Page 85 says that the image of `π₁(𝒳, D)` contains the
reflections in the vertices and in the sides, so that `π₁(𝒳, D) → 𝔻_{2n}` is surjective; and that,
if one may not cross the supersingular positions (surface `𝒳~`), the argument gives the reflections
in the sides only, which generate a subgroup of index `2`.

## Main results

* `closure_reflections`: the two sorts of reflections generate `𝔻_{2n}`;
* `closure_side`, `index_sideGroup`: those in the sides generate a subgroup of index `2`, the
  rotations by an even number of places and these reflections; `index_eq_two_iff`: it is one of the
  three subgroups of index `2`, the others being those the page names;
* `index_of_side_le`, `eq_top_of_side_le`: a subgroup which contains the reflections in the sides
  has index `1` or `2`, and one more element gives everything; `lam_mem_iff`, `closure_side_lam`:
  for `n` even the half-turn around a line of the system is such an element, for `n` odd it is not;
* `mem_sideGroup_of_chain`, `image_eq_sideGroup`: a circuit without a supersingular crossing keeps
  the two classes of sides, so that the image is then this subgroup of index `2`;
* `half_turn_three`: the half-turn around one of three lines, side by side.

## What the page asserts and does not justify

That the reflections are in the image is asserted (« J'ai vérifié »), and is a hypothesis here.
As read, page 86 concludes « dans tous les cas » that `π₁(𝒳~) → 𝔻_{2n}` is surjective. This does
not hold in the model of `mem_sideGroup_of_chain`, where the polygon of `D` is its inverse image in
the double covering of the plane and the sides keep their regions. The argument of the page replaces
a crossing by a half-turn, counted as the translation by `n + 1` (`lam_mem_iff`). If the two
positions on each side of `D_i` are identified in the double covering, without exchange of the
banks, the half-turn is the translation by `1` (`Folder154Transport.translation_iff`), which never
keeps the classes of sides (`one_not_mem`). The two pages are of uncertain reading. It is not proved
here that a circuit of `𝒳~` gives such a chain, nor that the half-turns give the reflections.

## References

* A. Grothendieck, Folder 154, pp. 57, 58, 63, 85, 86 (reading `transcripts/154/154.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder154Reflections

open DihedralGroup Folder154Transport

variable {n : ℕ}

/-- Places of the polygon modulo `2`. -/
abbrev red (n : ℕ) : ZMod (2 * n) →+* ZMod 2 := ZMod.castHom (Dvd.intro n rfl) (ZMod 2)

theorem red_eq_zero_iff (i : ZMod (2 * n)) : red n i = 0 ↔ ∃ j, i = j + j := by
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    obtain ⟨k, rfl⟩ := h
    exact ⟨k, by push_cast; ring⟩
  · rintro ⟨j, rfl⟩
    rw [map_add]; exact CharTwo.add_self_eq_zero _

/-- The characters of `𝔻_{2n}`: `a` is the value at the rotation by one place, `b` at a reflection
`t ↦ -t`. `parity 0 1` is the effect on orientations, `parity 1 0` on the two classes of vertices,
`parity 1 1` on the two classes of sides. -/
@[montpellier "154, 85"]
def parity (a b : ZMod 2) : DihedralGroup (2 * n) →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (match g with
    | r i => a * red n i
    | sr i => a * red n i + b)) (by
    have h : ∀ a b x y : ZMod 2, a * (y - x) = a * x + b + (a * y + b) ∧
        a * (y - x) + b = a * x + (a * y + b) := by decide
    rintro (i | i) (j | j) <;> refine congrArg Multiplicative.ofAdd ?_
    · change a * red n (i + j) = _; rw [map_add, mul_add]; rfl
    · change a * red n (j - i) + b = _; rw [map_sub]; exact (h a b _ _).2
    · change a * red n (i + j) + b = _; rw [map_add, mul_add, add_right_comm]; rfl
    · change a * red n (j - i) = _; rw [map_sub]; exact (h a b _ _).1)

theorem mem_ker_r (a b : ZMod 2) (i : ZMod (2 * n)) :
    r i ∈ (parity a b).ker ↔ a * red n i = 0 := Iff.rfl
theorem mem_ker_sr (a b : ZMod 2) (i : ZMod (2 * n)) :
    sr i ∈ (parity a b).ker ↔ a * red n i + b = 0 := Iff.rfl

/-- The reflection in the vertex `s`. -/
@[montpellier "154, 85"]
def vertexRefl (s : ZMod (2 * n)) : DihedralGroup (2 * n) := sr (-(2 * s))

/-- The reflection in the side `{t, t + 1}`. -/
@[montpellier "154, 85"]
def sideRefl (t : ZMod (2 * n)) : DihedralGroup (2 * n) := sr (-(2 * t + 1))

/-- They are the reflections in question: the first fixes `s`, the second exchanges `t`, `t + 1`. -/
@[montpellier "154, 85"]
theorem polyAct_refl (t : ZMod (2 * n)) : polyAct (2 * n) (vertexRefl t) t = t ∧
    polyAct (2 * n) (sideRefl t) t = t + 1 ∧ polyAct (2 * n) (sideRefl t) (t + 1) = t := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vertexRefl, sideRefl, polyAct_sr] <;> ring

/-- **Page 85**: the reflections in the vertices and in the sides generate `𝔻_{2n}`. -/
@[montpellier "154, 85"]
theorem closure_reflections (n : ℕ) :
    Subgroup.closure (Set.range (vertexRefl (n := n)) ∪ Set.range sideRefl) = ⊤ := by
  have h : ∀ i, sr i ∈ Subgroup.closure (Set.range (vertexRefl (n := n)) ∪ Set.range sideRefl) := by
    intro i
    refine Subgroup.subset_closure ?_
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective i
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' z
    · exact .inl ⟨-k, by rw [vertexRefl, ← hz, hk]; congr 1; push_cast; ring⟩
    · exact .inr ⟨-k - 1, by rw [sideRefl, ← hz, hk]; congr 1; push_cast; ring⟩
  refine (Subgroup.eq_top_iff' _).2 ?_
  rintro (i | i)
  · have := mul_mem (h 0) (h i)
    rwa [sr_mul_sr, sub_zero] at this
  · exact h i

/-- The subgroup which keeps the two classes of sides. -/
@[montpellier "154, 85"]
def sideGroup (n : ℕ) : Subgroup (DihedralGroup (2 * n)) := (parity 1 1).ker

theorem index_ker {a b : ZMod 2} (h : a ≠ 0 ∨ b ≠ 0) :
    (parity (n := n) a b).ker.index = 2 := by
  have hs : Function.Surjective (parity (n := n) a b) := by
    have h1 : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = .ofAdd 1 := by decide
    have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    intro x
    rcases h1 x with rfl | rfl
    · exact ⟨1, map_one _⟩
    · by_cases ha : a = 0
      · exact ⟨sr 0, congrArg Multiplicative.ofAdd (by
          change a * red n 0 + b = 1
          rw [map_zero, mul_zero, zero_add]; exact h2 b (h.resolve_left (· ha)))⟩
      · exact ⟨r 1, congrArg Multiplicative.ofAdd (by
          change a * red n 1 = 1
          rw [map_one, mul_one]; exact h2 a ha)⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top]
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)

/-- « un groupe d'indice `2` ». -/
@[montpellier "154, 85"]
theorem index_sideGroup (n : ℕ) : (sideGroup n).index = 2 := index_ker (.inl one_ne_zero)

/-- **Page 85**: the reflections in the sides generate the subgroup formed of the rotations by an
even number of places and of these reflections. -/
@[montpellier "154, 85"]
theorem closure_side (n : ℕ) : Subgroup.closure (Set.range (sideRefl (n := n))) = sideGroup n := by
  have h2 : ∀ x : ZMod 2, 1 * x + 1 = 0 ↔ x - 1 = 0 := by decide
  have h : ∀ i, sr i ∈ sideGroup n → sr i ∈ Subgroup.closure (Set.range (sideRefl (n := n))) := by
    intro i hi
    rw [sideGroup, mem_ker_sr, h2, ← map_one (red n), ← map_sub, red_eq_zero_iff] at hi
    obtain ⟨j, hj⟩ := hi
    refine Subgroup.subset_closure ⟨-j - 1, ?_⟩
    rw [sideRefl, sr.injEq]; linear_combination -hj
  have h1 : (sr 1 : DihedralGroup (2 * n)) ∈ sideGroup n := by
    rw [sideGroup, mem_ker_sr, map_one]; decide
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨t, rfl⟩
    change _ ∈ sideGroup n
    rw [sideRefl, sideGroup, mem_ker_sr, map_neg, map_add, map_mul, map_one]
    generalize red n t = x; generalize hy : red n 2 = y
    have : y = 0 := by rw [← hy, map_ofNat]; rfl
    rw [this]; revert x; decide
  · rintro (i | i) hi
    · have := mul_mem (h 1 h1) (h (1 + i) (by simpa using mul_mem h1 hi))
      simpa using this
    · exact h i hi

/-- **Page 85**: the subgroups of index `2` are three, the kernels of the three characters: the
rotations, the group generated by the reflections in the vertices, and that of the sides. -/
@[montpellier "154, 85"]
theorem index_eq_two_iff (H : Subgroup (DihedralGroup (2 * n))) :
    H.index = 2 ↔ H = (parity 0 1).ker ∨ H = (parity 1 0).ker ∨ H = sideGroup n := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl | rfl) <;> exact index_ker (by decide)⟩
  have hd : ∀ i : ZMod (2 * n), r (i + i) ∈ H := fun i => by
    rw [← r_mul_r, Subgroup.mul_mem_iff_of_index_two h]
  have key : ∀ i : ZMod (2 * n), (red n i = 0 ∧ r i ∈ H) ∨ (red n i = 1 ∧ (r i ∈ H ↔ r 1 ∈ H)) := by
    intro i
    have h1 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h1 (red n i) with hi | hi
    · obtain ⟨j, rfl⟩ := (red_eq_zero_iff i).1 hi; exact .inl ⟨hi, hd j⟩
    · obtain ⟨j, hj⟩ := (red_eq_zero_iff (i - 1)).1 (by rw [map_sub, hi, map_one, sub_self])
      refine .inr ⟨hi, ?_⟩
      rw [show i = j + j + 1 by linear_combination hj, ← r_mul_r,
        Subgroup.mul_mem_iff_of_index_two h]
      exact iff_true_left (hd j)
  have hs : ∀ i : ZMod (2 * n), sr i ∈ H ↔ (sr 0 ∈ H ↔ r i ∈ H) := fun i => by
    rw [← Subgroup.mul_mem_iff_of_index_two h, sr_mul_r, zero_add]
  have hne : ¬ (r 1 ∈ H ∧ sr 0 ∈ H) := by
    rintro ⟨h1, h0⟩
    have ht : H = ⊤ := by
      refine (Subgroup.eq_top_iff' _).2 ?_
      have hr : ∀ i, r i ∈ H := fun i => (key i).elim And.right fun h => h.2.2 h1
      rintro (i | i)
      exacts [hr i, (hs i).2 (iff_of_true h0 (hr i))]
    rw [ht, Subgroup.index_top] at h; omega
  have hk : ∀ a b, (r 1 ∈ H ↔ a = 0) → (sr 0 ∈ H ↔ b = 0) → H = (parity a b).ker := by
    intro a b h1 h0
    ext (i | i)
    · rw [mem_ker_r]
      rcases key i with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> simp [h', h1]
    · rw [mem_ker_sr, hs, h0]
      rcases key i with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · simp [h']
      · have : ∀ a b : ZMod 2, (b = 0 ↔ a = 0) ↔ a * 1 + b = 0 := by decide
        rw [h', h1]; exact this a b
  by_cases h1 : r 1 ∈ H
  · exact .inl (hk 0 1 (iff_of_true h1 rfl) (iff_of_false (fun h => hne ⟨h1, h⟩) one_ne_zero))
  · by_cases h0 : sr 0 ∈ H
    · exact .inr (.inl (hk 1 0 (iff_of_false h1 one_ne_zero) (iff_of_true h0 rfl)))
    · exact .inr (.inr (hk 1 1 (iff_of_false h1 one_ne_zero) (iff_of_false h0 one_ne_zero)))

/-- « L'image [...] est donc d'indice `1` ou `2` »; if the index is `2`, it is the subgroup. -/
@[montpellier "154, 85"]
theorem index_of_side_le {G : Subgroup (DihedralGroup (2 * n))} (h : ∀ t, sideRefl t ∈ G) :
    G.index = 1 ∨ G = sideGroup n := by
  have hle : sideGroup n ≤ G := by
    rw [← closure_side, Subgroup.closure_le]; rintro _ ⟨t, rfl⟩; exact h t
  have hm := Subgroup.relIndex_mul_index hle
  rw [index_sideGroup] at hm
  rcases (Nat.dvd_prime Nat.prime_two).1 (Dvd.intro_left _ hm) with h1 | h1
  · exact .inl h1
  · rw [h1] at hm
    exact .inr (le_antisymm (Subgroup.relIndex_eq_one.1 (by omega)) hle)

/-- One element outside the subgroup, with the reflections in the sides, gives everything. -/
@[montpellier "154, 86"]
theorem eq_top_of_side_le {G : Subgroup (DihedralGroup (2 * n))} (h : ∀ t, sideRefl t ∈ G)
    {g : DihedralGroup (2 * n)} (hg : g ∈ G) (hg' : g ∉ sideGroup n) : G = ⊤ :=
  (index_of_side_le h).elim Subgroup.index_eq_one.1 fun e => absurd (e ▸ hg) hg'

theorem parity_lam (n : ℕ) : parity 1 1 (lam n) = .ofAdd ((n : ZMod 2) + 1) := by
  refine congrArg Multiplicative.ofAdd ?_
  change 1 * red n (-((n : ZMod (2 * n)) - 1)) = _
  rw [one_mul, map_neg, map_sub, map_natCast, map_one]
  generalize (n : ZMod 2) = x; revert x; decide

/-- **Pages 85 and 86**: the half-turn around a line of the system, « translation de `(n+1)` »,
keeps the two classes of sides exactly when `n` is odd. -/
@[montpellier "154, 85"]
theorem lam_mem_iff (n : ℕ) : lam n ∈ sideGroup n ↔ Odd n := by
  rw [sideGroup, MonoidHom.mem_ker, parity_lam, ← ZMod.natCast_eq_one_iff_odd]
  change (n : ZMod 2) + 1 = 0 ↔ _
  generalize (n : ZMod 2) = x; revert x; decide

/-- The translation by one place exchanges the two classes of sides, for every `n`. -/
theorem one_not_mem (n : ℕ) : r 1 ∉ sideGroup n := by
  rw [sideGroup, mem_ker_r, map_one]; decide

/-- So for `n` even the reflections in the sides and this half-turn generate `𝔻_{2n}`. -/
@[montpellier "154, 85"]
theorem closure_side_lam (h : Even n) :
    Subgroup.closure (insert (lam n) (Set.range sideRefl)) = ⊤ :=
  eq_top_of_side_le (fun t => Subgroup.subset_closure (.inr ⟨t, rfl⟩))
    (Subgroup.subset_closure (Set.mem_insert _ _))
    fun h' => Nat.not_odd_iff_even.2 h ((lam_mem_iff n).1 h')

/-! ## Page 86: the circuits without supersingular crossing -/

/-- The action on the sides, the side `{t, t + 1}` being numbered `t`. -/
def sideAct (g : DihedralGroup (2 * n)) (t : ZMod (2 * n)) : ZMod (2 * n) :=
  match g with
  | r i => t + i
  | sr i => -i - t - 1

/-- A chain of positions `D_0, …, D_m` on the double covering of the plane: `reg k t` says on which
side of each line lies the side `t` of the polygon of `D_k`, and `w k t` is the line met between the
sides `t` and `t + 1`. From one position to the next, by a sweep over a vertex, a side which does
not touch this vertex stays in its region, at the same place. If `g` brings the last position back
to the first, it keeps the two classes of sides: they are told apart by the parity of the number of
lines of which they are on the positive side. -/
@[montpellier "154, 86"]
theorem mem_sideGroup_of_chain {L : Type*} [Finite L] [DecidableEq L]
    {reg : ℕ → ZMod (2 * n) → L → ZMod 2} {w : ℕ → ZMod (2 * n) → L} {m : ℕ}
    (hw : ∀ k t, reg k (t + 1) = reg k t + Pi.single (w k t) 1)
    (hs : ∀ k < m, ∃ t, reg (k + 1) t = reg k t) {g : DihedralGroup (2 * n)}
    (hg : ∃ t, reg m (sideAct g t) = reg 0 t) : g ∈ sideGroup n := by
  have := Fintype.ofFinite L
  have h1 : ∀ k t, ∑ l, reg k t l = ∑ l, reg k 0 l + red n t := by
    have hc : ∀ k t, ∑ l, reg k (t + 1) l = ∑ l, reg k t l + 1 := fun k t => by
      simp only [hw, Pi.add_apply]
      rw [Finset.sum_add_distrib, Finset.sum_pi_single']; simp
    intro k t
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective t
    induction z using Int.induction_on with
    | zero => simp
    | succ i ih => push_cast at ih ⊢; rw [hc, ih, map_add, map_one, add_assoc]
    | pred i ih =>
      have := hc k ((-i - 1 : ℤ) : ZMod (2 * n))
      rw [show ((-i - 1 : ℤ) : ZMod (2 * n)) + 1 = ((-i : ℤ) : ZMod (2 * n)) by push_cast; ring,
        ih] at this
      rw [Int.cast_sub, Int.cast_one, map_sub, map_one]
      push_cast at this ⊢
      linear_combination -this
  have h2 : ∀ k ≤ m, ∑ l, reg k 0 l = ∑ l, reg 0 0 l := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨t, ht⟩ := hs k hk
      have : ∑ l, reg (k + 1) t l = ∑ l, reg k t l := by rw [ht]
      rw [h1, h1 k, ih (by omega)] at this
      exact add_right_cancel this
  obtain ⟨t, ht⟩ := hg
  have h3 : ∑ l, reg m (sideAct g t) l = ∑ l, reg 0 t l := by rw [ht]
  rw [h1, h1 0, h2 m le_rfl] at h3
  have h4 := add_left_cancel h3
  rcases g with i | i
  · rw [sideAct, map_add] at h4
    rw [sideGroup, mem_ker_r]; linear_combination h4
  · rw [sideAct, map_sub, map_sub, map_neg, map_one] at h4
    rw [sideGroup, mem_ker_sr]
    revert h4; generalize red n i = x; generalize red n t = y; revert x y; decide

/-- **The image without supersingular crossing**: if it contains the reflections in the sides, as
page 85 says, and if its elements come from chains as in `mem_sideGroup_of_chain`, it is the
subgroup of index `2`, for every `n`, and the principal covering of page 86 is not connected. -/
@[montpellier "154, 86"]
theorem image_eq_sideGroup {G : Subgroup (DihedralGroup (2 * n))} (h : ∀ t, sideRefl t ∈ G)
    (hG : G ≤ sideGroup n) : G = sideGroup n ∧ G ≠ ⊤ := by
  have hne : sideGroup n ≠ ⊤ := fun e => by
    have := index_sideGroup n
    rw [e, Subgroup.index_top] at this; omega
  have e := (index_of_side_le h).resolve_left
    fun h1 => hne (top_le_iff.1 (Subgroup.index_eq_one.1 h1 ▸ hG))
  exact ⟨e, e ▸ hne⟩

/-! ### Three lines: the half-turn around one of them, side by side -/

/-- The names of the lines `0, 1, 2` on `D`, close to the line `0`, before the half-turn around it,
between its two sweeps, and after. -/
def names₃ : Fin 3 → Fin 6 → Fin 3 :=
  ![![0, 1, 2, 0, 1, 2], ![1, 0, 2, 1, 0, 2], ![1, 2, 0, 1, 2, 0]]

/-- The regions of the sides of `D`, in the double covering of the plane. -/
def regions₃ (k : Fin 3) (t : Fin 6) (l : Fin 3) : ZMod 2 :=
  ∑ s : Fin 6, if s < t ∧ names₃ k s = l then 1 else 0

/-- **For three lines the two identifications differ.** The positions before and after the half-turn
are on the two sides of the line `0`, and their sides have the same regions but for this line,
exactly when the places are compared by the translation by `1`; the translation by `-(n - 1)`, which
is `4` modulo `6`, matches the names of the lines only. -/
@[montpellier "154, 57"]
theorem half_turn_three :
    (∀ c, (∀ t, regions₃ 2 t = regions₃ 0 (t + c) + Pi.single 0 1) ↔ c = 1) ∧
      ∀ c, (∀ t, names₃ 2 t = names₃ 0 (t + c)) ↔ c = 1 ∨ c = 4 := by
  decide

end Grothendieck.Folder154Reflections
