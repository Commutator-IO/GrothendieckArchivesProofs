/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic.Order
import Grothendieck.Attr

/-!
# Folder 152, the criterion of page 9

The boxed *Critère* of page 9 of folder 152, in purely combinatorial form.

In folder 152 a plane map is a pair `(σ_Γ, ρ_Γ)` of permutations of the set of arcs: `σ_Γ`
reverses an arc and `ρ_Γ` turns around its origin. The contour has `ρ_C = ρ_Γ σ_Γ` and
`σ_C = σ_Γ`, and the vertices are the cycles of `ρ_Γ = ρ_C σ_C`. When the contour is one
polygon with `2n` sides, `ρ_C` is the cyclic successor `cyc` of a linearly ordered set of `2n`
sides, and the gluing `σ_C` is a fixed-point-free involution. The graph then has `n` edges and
is connected, so it is a tree iff it has `n + 1` vertices. The criterion says that this happens
iff the gluing is non-crossing: no `a < b < σ a < σ b`.

We prove, for a fixed-point-free involution `σ` of a finite linear order of cardinality `2n`
with `n ≥ 1`, that the permutation `cyc * σ` has at most `n + 1` cycles, with equality iff `σ`
is non-crossing.

## Main results

* `numCycles_cyc_mul_le`: `cyc * σ` has at most `n + 1` cycles.
* `numCycles_cyc_mul_eq_iff`: it has exactly `n + 1` cycles iff `σ` is non-crossing.
* `numCycles_finRotate_mul_le`, `numCycles_finRotate_mul_eq_iff`: the same on `Fin (2 * n)`,
  with `cyc = finRotate (2 * n)`.

Along the way, two general facts on the number of cycles of a permutation:
`two_mul_numCycles_le` (without fixed points, at most half as many cycles as points) and
`numCycles_eq_add_one_of_contract` (removing a fixed point and a point passed through).

## Implementation notes

The proof is by induction on `n`, on `Fin (2 * n)`. If `cyc * σ` has a fixed point, there are
two adjacent sides `x`, `cyc x` glued together; removing them removes exactly one cycle, keeps
the gluing non-crossing or crossing, and leaves a polygon with `2n - 2` sides. If `cyc * σ` has
no fixed point, every cycle has at least two elements, so there are at most `n` cycles, and `σ`
is crossing, since an innermost arc of a non-crossing gluing joins two adjacent sides. The
general linear order is reduced to `Fin (2 * n)` by its order isomorphism with `Fin (2 * n)`,
which carries the cyclic successor to `finRotate`.

The converse direction of the boxed criterion, « tree ⇒ one polygon », and the criterion as a
single equivalence for an arbitrary circularised graph, are in
`Grothendieck/Combinatorics/Folder152Genus.lean`, through the genus bound
`numCycles ρ + numCycles (ρ σ) ≤ n + 2`.

## References

* A. Grothendieck, folder 152, p. 9; modernised reading `transcripts/152/152.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder152

open Equiv Function

section Definitions

variable {α : Type*}

/-- The number of cycles of a permutation, fixed points counted as cycles of length one: the
number of classes of the relation « being in the same cycle ». -/
noncomputable def numCycles (π : Perm α) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid π))

/-- A permutation `σ` of a linear order is *non-crossing* when there are no `a < b < σ a < σ b`:
drawn as chords of a circle through the points in their order, no two pairs cross. -/
def NonCrossing [LinearOrder α] (σ : Perm α) : Prop :=
  ∀ a b, a < b → b < σ a → σ a < σ b → False

/-- `c` is the cyclic successor of a linear order: `c x` is the least element greater than `x`,
or the least element of all when `x` is the greatest one. -/
def IsCyclicSucc [LinearOrder α] (c : α → α) : Prop :=
  (∀ x y, x < y → x < c x ∧ c x ≤ y) ∧ ∀ x, (∀ y, y ≤ x) → ∀ y, c x ≤ y

end Definitions

section General

variable {α β : Type*}

/-- Two points one of which is sent to the other by a power of `π` are in the same cycle. -/
theorem sameCycle_of_pow_eq {π : Perm α} {a b : α} (n : ℕ) (h : (π ^ n) a = b) :
    π.SameCycle a b :=
  ⟨n, by simpa using h⟩

/-- A permutation all of whose points are fixed has as many cycles as points. -/
theorem numCycles_eq_card_of_forall_eq {π : Perm α} (h : ∀ x, π x = x) :
    numCycles π = Nat.card α := by
  symm
  refine Nat.card_eq_of_bijective (fun x => Quotient.mk (Perm.SameCycle.setoid π) x)
    ⟨fun x y hxy => ?_, fun q => ?_⟩
  · exact (Quotient.exact hxy : π.SameCycle x y).eq_of_left (h x)
  · induction q using Quotient.inductionOn with
    | h x => exact ⟨x, rfl⟩

/-- A permutation without fixed points has at most half as many cycles as points. -/
theorem two_mul_numCycles_le [Finite α] {π : Perm α} (h : ∀ x, π x ≠ x) :
    2 * numCycles π ≤ Nat.card α := by
  classical
  let s := Perm.SameCycle.setoid π
  have hcls : ∀ q : Quotient s, Quotient.mk s (π q.out) = q := fun q => by
    conv_rhs => rw [← Quotient.out_eq q]
    exact Quotient.sound (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl _ _))
  have key : Injective (fun p : Bool × Quotient s =>
      if p.fst then π p.snd.out else p.snd.out) := by
    rintro ⟨b₁, q₁⟩ ⟨b₂, q₂⟩ hq
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq
    · rw [Quotient.out_inj.mp hq]
    · have hq' : q₁ = q₂ := by rw [← hcls q₂, ← hq, Quotient.out_eq]
      subst hq'
      exact absurd hq.symm (h _)
    · have hq' : q₁ = q₂ := by rw [← hcls q₁, hq, Quotient.out_eq]
      subst hq'
      exact absurd hq (h _)
    · rw [Quotient.out_inj.mp (π.injective hq)]
  have := Nat.card_le_card_of_injective _ key
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  exact this

/-- Two permutations intertwined by a bijection have the same number of cycles. -/
theorem numCycles_eq_of_semiconj [Finite α] (π : Perm α) (ρ : Perm β) (e : α ≃ β)
    (h : ∀ a, e (π a) = ρ (e a)) : numCycles π = numCycles ρ := by
  have : Finite β := Finite.of_equiv α e
  have hpow : ∀ n : ℕ, ∀ a, e ((π ^ n) a) = (ρ ^ n) (e a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro a
      rw [pow_succ', Perm.mul_apply, h, ih, pow_succ', Perm.mul_apply]
  refine Nat.card_eq_of_bijective (Quotient.map e fun a b hab => ?_)
    ⟨fun q₁ q₂ => ?_, fun q => ?_⟩
  · obtain ⟨n, rfl⟩ := (hab : π.SameCycle a b).exists_nat_pow_eq
    exact sameCycle_of_pow_eq n (hpow n a).symm
  · induction q₁ using Quotient.inductionOn with
    | h a =>
    induction q₂ using Quotient.inductionOn with
    | h b =>
    intro hq
    simp only [Quotient.map_mk] at hq
    obtain ⟨n, hn⟩ := (Quotient.exact hq : ρ.SameCycle (e a) (e b)).exists_nat_pow_eq
    rw [← hpow] at hn
    exact Quotient.sound (sameCycle_of_pow_eq n (e.injective hn))
  · induction q using Quotient.inductionOn with
    | h y => exact ⟨Quotient.mk _ (e.symm y), by simp [Quotient.map_mk]⟩

/-- **Removing a fixed point and a point passed through.** Let `π` be a permutation of `α` and
`ρ` one of `β`, where `β` embeds into `α` by `e`, the image of `e` missing exactly two points:
a fixed point `p` of `π` and a point `x`. Assume that `ρ` is the map induced by `π` on the image,
skipping `x`: `ρ j` is `π (e j)`, or `π x` when `π (e j) = x`. Then `π` has one cycle more than
`ρ`, the cycle `{p}`. -/
theorem numCycles_eq_add_one_of_contract [Finite α] [Finite β] (π : Perm α) (ρ : Perm β)
    (e : β → α) (he : Injective e) (p x : α) (hp : π p = p) (hep : ∀ j, e j ≠ p)
    (hex : ∀ j, e j ≠ x) (hcover : ∀ z, z = p ∨ z = x ∨ ∃ j, e j = z)
    (hx : ∃ j, e j = π x)
    (hρ : ∀ j, e (ρ j) = π (e j) ∨ (π (e j) = x ∧ e (ρ j) = π x)) :
    numCycles π = numCycles ρ + 1 := by
  have step : ∀ j, π.SameCycle (e j) (e (ρ j)) := by
    intro j
    rcases hρ j with h | ⟨h1, h2⟩
    · exact sameCycle_of_pow_eq 1 (by rw [pow_one, h])
    · exact sameCycle_of_pow_eq 2 (by rw [pow_two, Perm.mul_apply, h1, h2])
  have fwd : ∀ i j, ρ.SameCycle i j → π.SameCycle (e i) (e j) := by
    intro i j hij
    obtain ⟨n, rfl⟩ := hij.exists_nat_pow_eq
    induction n with
    | zero => rw [pow_zero, Perm.one_apply]
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact (ih (sameCycle_of_pow_eq n rfl)).trans (step _)
  have bwd : ∀ n : ℕ, ∀ i j, (π ^ n) (e i) = e j → ρ.SameCycle i j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro i j hij
    rcases n with _ | n
    · rw [pow_zero, Perm.one_apply] at hij
      rw [he hij]
    · rw [pow_succ, Perm.mul_apply] at hij
      have hρi : ρ.SameCycle i (ρ i) := sameCycle_of_pow_eq 1 (by rw [pow_one])
      rcases hρ i with h | ⟨h1, h2⟩
      · rw [← h] at hij
        exact hρi.trans (ih n (by omega) _ _ hij)
      · rw [h1] at hij
        rcases n with _ | n
        · rw [pow_zero, Perm.one_apply] at hij
          exact absurd hij.symm (hex j)
        · rw [pow_succ, Perm.mul_apply, ← h2] at hij
          exact hρi.trans (ih n (by omega) _ _ hij)
  have sc : ∀ i j, ρ.SameCycle i j ↔ π.SameCycle (e i) (e j) := fun i j =>
    ⟨fwd i j, fun h => by
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      exact bwd n i j hn⟩
  let F : Option (Quotient (Perm.SameCycle.setoid ρ)) → Quotient (Perm.SameCycle.setoid π) :=
    fun o => o.elim (Quotient.mk _ p) (Quotient.map e fun a b hab => fwd a b hab)
  have hFp : ∀ j, F none ≠ F (some (Quotient.mk _ j)) := by
    intro j hq
    simp only [F, Option.elim, Quotient.map_mk] at hq
    exact hep j ((Quotient.exact hq : π.SameCycle p (e j)).eq_of_left hp).symm
  have hF : Bijective F := by
    refine ⟨?_, fun q => ?_⟩
    · rintro (_ | q₁) (_ | q₂) hq
      · rfl
      · induction q₂ using Quotient.inductionOn with
        | h j => exact absurd hq (hFp j)
      · induction q₁ using Quotient.inductionOn with
        | h j => exact absurd hq.symm (hFp j)
      · induction q₁ using Quotient.inductionOn with
        | h i =>
        induction q₂ using Quotient.inductionOn with
        | h j =>
        simp only [F, Option.elim, Quotient.map_mk] at hq
        exact congrArg some (Quotient.sound ((sc i j).mpr (Quotient.exact hq)))
    · induction q using Quotient.inductionOn with
      | h z =>
      rcases hcover z with rfl | rfl | ⟨j, rfl⟩
      · exact ⟨none, rfl⟩
      · obtain ⟨j, hj⟩ := hx
        refine ⟨some (Quotient.mk _ j), ?_⟩
        simp only [F, Option.elim, Quotient.map_mk]
        exact Quotient.sound (by rw [hj]; exact Perm.sameCycle_apply_left.mpr (.refl _ _))
      · exact ⟨some (Quotient.mk _ j), rfl⟩
  have : Finite (Quotient (Perm.SameCycle.setoid ρ)) := inferInstance
  rw [numCycles, numCycles, ← Nat.card_eq_of_bijective F hF, Finite.card_option]

end General

section Order

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The cyclic successor of a linear order is unique. -/
theorem IsCyclicSucc.unique {c c' : α → α} (hc : IsCyclicSucc c) (hc' : IsCyclicSucc c') :
    c = c' := by
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hc1', hc2'⟩ := hc'
  funext x
  by_cases h : ∃ y, x < y
  · obtain ⟨y, hy⟩ := h
    obtain ⟨h1, -⟩ := hc1 x y hy
    obtain ⟨h2, -⟩ := hc1' x y hy
    exact le_antisymm (hc1 x _ h2).right (hc1' x _ h1).right
  · push Not at h
    exact le_antisymm (hc2 x h _) (hc2' x h _)

/-- An order isomorphism carries a cyclic successor to the cyclic successor. -/
theorem IsCyclicSucc.orderIso {c : α → α} (hc : IsCyclicSucc c) (f : α ≃o β) :
    IsCyclicSucc fun y => f (c (f.symm y)) := by
  obtain ⟨hc1, hc2⟩ := hc
  refine ⟨fun x y hxy => ?_, fun x hx y => ?_⟩
  · obtain ⟨h1, h2⟩ := hc1 (f.symm x) (f.symm y) (f.symm.lt_iff_lt.mpr hxy)
    refine ⟨?_, ?_⟩
    · simpa using f.lt_iff_lt.mpr h1
    · simpa using f.le_iff_le.mpr h2
  · have := hc2 (f.symm x) (fun z => by simpa using f.symm.le_iff_le.mpr (hx (f z))) (f.symm y)
    simpa using f.le_iff_le.mpr this

/-- In a crossing `a < b < σ a < σ b` of an involution, each of the four points `u` is the end
of an arc `{u, σ u}` with a point strictly inside and a point strictly outside. -/
theorem crossing_arc {σ : Perm α} (hinv : ∀ z, σ (σ z) = z) {a b : α} (h1 : a < b)
    (h2 : b < σ a) (h3 : σ a < σ b) (u : α) (hu : u = a ∨ u = b ∨ u = σ a ∨ u = σ b) :
    (∃ z, (u < z ∧ z < σ u) ∨ (σ u < z ∧ z < u)) ∧
      ∃ w, (w < u ∧ w < σ u) ∨ (u < w ∧ σ u < w) := by
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨⟨b, Or.inl ⟨h1, h2⟩⟩, ⟨σ b, Or.inr ⟨by order, h3⟩⟩⟩
  · exact ⟨⟨σ a, Or.inl ⟨h2, h3⟩⟩, ⟨a, Or.inl ⟨h1, by order⟩⟩⟩
  · rw [hinv]
    exact ⟨⟨b, Or.inr ⟨h1, h2⟩⟩, ⟨σ b, Or.inr ⟨h3, by order⟩⟩⟩
  · rw [hinv]
    exact ⟨⟨σ a, Or.inr ⟨h2, h3⟩⟩, ⟨a, Or.inl ⟨by order, h1⟩⟩⟩

/-- **Contraction of two adjacent glued sides.** Let `σ` be a fixed-point-free involution of
`α` gluing two adjacent sides `x` and `c x` (`c` a cyclic permutation, `x`, `c x` with nothing
between them, or nothing outside them). Let `e : β → α` be an order embedding onto the other
points, with left inverse `d`, along which `c' : Perm β` is the map induced by `c` (skipping
`x` and `c x`). Then the involution induced by `σ` on `β` is fixed-point-free, `c' τ` has one
cycle less than `c σ`, and `τ` is non-crossing iff `σ` is. -/
theorem contract [Finite α] [Finite β] (c : Perm α) (c' : Perm β) (σ : Perm α)
    (hfix : ∀ z, σ z ≠ z) (hinv : ∀ z, σ (σ z) = z) (x : α) (hx : σ x = c x)
    (e : β → α) (d : α → β) (he : StrictMono e)
    (hde : ∀ j, d (e j) = j) (hed : ∀ i, i ≠ x → i ≠ c x → e (d i) = i)
    (hrx : ∀ j, e j ≠ x) (hrc : ∀ j, e j ≠ c x)
    (hstep : ∀ i, e (c' i) = c (e i) ∨ (c (e i) = x ∧ e (c' i) = c (c x)))
    (hcc : ∃ j, e j = c (c x))
    (hgap : (x < c x ∧ ∀ z, ¬ (x < z ∧ z < c x)) ∨ ∀ z, c x ≤ z ∧ z ≤ x) :
    ∃ τ : Perm β, (∀ j, τ j ≠ j) ∧ (∀ j, τ (τ j) = j) ∧
      numCycles (c * σ) = numCycles (c' * τ) + 1 ∧ (NonCrossing σ ↔ NonCrossing τ) := by
  have hσx : σ (c x) = x := by rw [← hx, hinv]
  have hS : ∀ j, σ (e j) ≠ x ∧ σ (e j) ≠ c x := fun j =>
    ⟨fun h => hrc j (by rw [← hinv (e j), h, hx]),
      fun h => hrx j (by rw [← hinv (e j), h, hσx])⟩
  have hinvτ : Involutive (fun j => d (σ (e j))) := fun j => by
    simp only
    rw [hed _ (hS j).left (hS j).right, hinv, hde]
  let τ : Perm β := Involutive.toPerm _ hinvτ
  have heτ : ∀ j, e (τ j) = σ (e j) := fun j => hed _ (hS j).left (hS j).right
  refine ⟨τ, fun j hj => hfix (e j) (by rw [← heτ, hj]), hinvτ, ?_, ?_⟩
  · refine numCycles_eq_add_one_of_contract (c * σ) (c' * τ) e he.injective (c x) x
      (by rw [Perm.mul_apply, hσx]) hrc hrx (fun z => ?_) ?_ (fun j => ?_)
    · by_cases h1 : z = c x
      · exact Or.inl h1
      by_cases h2 : z = x
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨d z, hed z h2 h1⟩)
    · rw [Perm.mul_apply, hx]
      exact hcc
    · simp only [Perm.mul_apply]
      rcases hstep (τ j) with h | ⟨h1, h2⟩
      · left
        rw [h, heτ]
      · right
        rw [heτ] at h1
        exact ⟨h1, by rw [h2, hx]⟩
  · constructor
    · intro hσ a b h1 h2 h3
      refine hσ (e a) (e b) (he h1) ?_ ?_
      · rw [← heτ]
        exact he h2
      · rw [← heτ, ← heτ]
        exact he h3
    · intro hτ a b h1 h2 h3
      have arc : ∀ u, u = a ∨ u = b ∨ u = σ a ∨ u = σ b → u ≠ x ∧ u ≠ c x := by
        intro u hu
        obtain ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ := crossing_arc hinv h1 h2 h3 u hu
        constructor
        · rintro rfl
          rw [hx] at hz hw
          rcases hgap with ⟨hlt, hno⟩ | hall
          · rcases hz with hz | hz
            · exact hno z hz
            · order
          · have := hall w
            rcases hw with hw | hw <;> order
        · rintro rfl
          rw [hσx] at hz hw
          rcases hgap with ⟨hlt, hno⟩ | hall
          · rcases hz with hz | hz
            · order
            · exact hno z hz
          · have := hall w
            rcases hw with hw | hw <;> order
      have hpull : ∀ u, u = a ∨ u = b ∨ u = σ a ∨ u = σ b → e (d u) = u := fun u hu =>
        hed u (arc u hu).left (arc u hu).right
      have ha := hpull a (Or.inl rfl)
      have hb := hpull b (Or.inr (Or.inl rfl))
      refine hτ (d a) (d b) ?_ ?_ ?_
      · rw [← he.lt_iff_lt, ha, hb]
        exact h1
      · rw [← he.lt_iff_lt, heτ, ha, hb]
        exact h2
      · rw [← he.lt_iff_lt, heτ, heτ, ha, hb]
        exact h3

end Order

section Fin

/-- The value of `finRotate`, as a natural number. -/
theorem finRotate_val {N : ℕ} (i : Fin N) :
    (finRotate N i : ℕ) = if (i : ℕ) + 1 = N then 0 else (i : ℕ) + 1 := by
  rcases N with _ | N
  · exact i.elim0
  · rw [coe_finRotate]
    by_cases h : (i : ℕ) = N
    · have : i = Fin.last N := Fin.ext h
      simp [this]
    · have : i ≠ Fin.last N := fun h' => h (by simp [h'])
      simp [this, h]

/-- `finRotate N` is the cyclic successor of `Fin N`. -/
@[montpellier "152, 9"]
theorem isCyclicSucc_finRotate (N : ℕ) : IsCyclicSucc (finRotate N) := by
  refine ⟨fun x y hxy => ?_, fun x hx y => ?_⟩
  · rw [Fin.lt_def] at hxy
    rw [Fin.lt_def, Fin.le_def, finRotate_val]
    have := y.isLt
    split_ifs <;> omega
  · have := x.isLt
    have := Fin.le_def.mp (hx ⟨N - 1, by omega⟩)
    change N - 1 ≤ (x : ℕ) at this
    rw [Fin.le_def, finRotate_val]
    have := x.isLt
    split_ifs <;> omega

/-- A non-crossing fixed-point-free involution of `Fin m`, `m > 0`, glues two adjacent sides:
an innermost arc joins `a` and `a + 1`. -/
theorem exists_adjacent_of_nonCrossing {m : ℕ} (hm : 0 < m) (σ : Perm (Fin m))
    (hfix : ∀ z, σ z ≠ z) (hinv : ∀ z, σ (σ z) = z) (hnc : NonCrossing σ) :
    ∃ a, σ a = finRotate m a := by
  classical
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun a : Fin m => a < σ a)
    (fun a => (σ a : ℕ) - a) ⟨⟨0, hm⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hfix ⟨0, hm⟩
      have h0 : ((⟨0, hm⟩ : Fin m) : ℕ) = 0 := rfl
      rw [Ne, Fin.ext_iff] at this
      rw [Fin.lt_def]
      omega⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hmin
  have hlt : (a : ℕ) + 1 < m := by
    rw [Fin.lt_def] at ha
    have := (σ a).isLt
    omega
  obtain ⟨b, hbv⟩ : ∃ b : Fin m, (b : ℕ) = a + 1 := ⟨⟨a + 1, hlt⟩, rfl⟩
  by_cases hb : σ a = b
  · refine ⟨a, ?_⟩
    rw [hb, Fin.ext_iff, finRotate_val, hbv]
    split_ifs <;> omega
  · exfalso
    have hb' : (σ a : ℕ) ≠ a + 1 := fun h => hb (Fin.ext (by rw [h, hbv]))
    rw [Fin.lt_def] at ha
    have hab : a < b := by rw [Fin.lt_def]; omega
    have hbσ : b < σ a := by rw [Fin.lt_def]; omega
    rcases lt_trichotomy (σ b) (σ a) with h | h | h
    · have hne : σ b ≠ a := fun h' => hb (by rw [← h', hinv])
      have hbb := hfix b
      rw [Ne, Fin.ext_iff] at hne hbb
      rw [Fin.lt_def] at h
      by_cases h' : (σ b : ℕ) < a
      · exact hnc (σ b) a (Fin.lt_def.mpr h') (by rw [hinv]; exact hab)
          (by rw [hinv]; exact hbσ)
      · have := hmin b (by rw [Fin.lt_def]; omega)
        omega
    · exact (Fin.ne_of_lt hab) (σ.injective h).symm
    · exact hnc a b hab hbσ h

/-- Contraction on `Fin (m + 2)`: if `σ` glues two adjacent sides `x` and `x + 1` (or the last
and the first), then removing them gives a fixed-point-free involution `τ` of `Fin m` with
one cycle less for `finRotate * τ` and the same crossing behaviour. -/
theorem contract_fin {m : ℕ} (hm : 1 ≤ m) (σ : Perm (Fin (m + 2))) (hfix : ∀ z, σ z ≠ z)
    (hinv : ∀ z, σ (σ z) = z) (x : Fin (m + 2)) (hx : σ x = finRotate (m + 2) x) :
    ∃ τ : Perm (Fin m), (∀ j, τ j ≠ j) ∧ (∀ j, τ (τ j) = j) ∧
      numCycles (finRotate (m + 2) * σ) = numCycles (finRotate m * τ) + 1 ∧
      (NonCrossing σ ↔ NonCrossing τ) := by
  have hcx := finRotate_val x
  have hxlt := x.isLt
  by_cases hk : (x : ℕ) + 1 < m + 2
  · -- the glued sides are `x` and `x + 1`
    refine contract (finRotate (m + 2)) (finRotate m) σ hfix hinv x hx
      (fun j => ⟨if (j : ℕ) < x then j else j + 2, by have := j.isLt; split_ifs <;> omega⟩)
      (fun i => ⟨if (i : ℕ) < x then i else i - 2, by have := i.isLt; split_ifs <;> omega⟩)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j j' h
      rw [Fin.lt_def] at h ⊢
      simp only
      split_ifs <;> omega
    · intro j
      rw [Fin.ext_iff]
      simp only
      split_ifs <;> omega
    · intro i h1 h2
      rw [Ne, Fin.ext_iff] at h1 h2
      rw [hcx] at h2
      rw [Fin.ext_iff]
      simp only
      split_ifs at h2 ⊢ <;> omega
    · intro j h
      rw [Fin.ext_iff] at h
      simp only at h
      split_ifs at h <;> omega
    · intro j h
      rw [Fin.ext_iff, hcx] at h
      simp only at h
      split_ifs at h <;> omega
    · intro i
      have := i.isLt
      simp only [Fin.ext_iff, finRotate_val]
      split_ifs <;> omega
    · refine ⟨⟨if (x : ℕ) = m then 0 else x, by split_ifs <;> omega⟩, ?_⟩
      simp only [Fin.ext_iff, finRotate_val]
      split_ifs <;> omega
    · left
      refine ⟨?_, fun z hz => ?_⟩
      · rw [Fin.lt_def, hcx]
        split_ifs <;> omega
      · rw [Fin.lt_def, Fin.lt_def, hcx] at hz
        split_ifs at hz <;> omega
  · -- the glued sides are the last one and the first one
    refine contract (finRotate (m + 2)) (finRotate m) σ hfix hinv x hx
      (fun j => ⟨j + 1, by omega⟩)
      (fun i => ⟨if (i : ℕ) - 1 < m then i - 1 else 0, by split_ifs <;> omega⟩)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j j' h
      rw [Fin.lt_def] at h ⊢
      simp only
      omega
    · intro j
      rw [Fin.ext_iff]
      simp only
      split_ifs <;> omega
    · intro i h1 h2
      rw [Ne, Fin.ext_iff] at h1 h2
      rw [hcx] at h2
      rw [Fin.ext_iff]
      simp only
      split_ifs at h2 ⊢ <;> omega
    · intro j h
      rw [Fin.ext_iff] at h
      simp only at h
      omega
    · intro j h
      rw [Fin.ext_iff, hcx] at h
      simp only at h
      split_ifs at h
      omega
    · intro i
      have := i.isLt
      simp only [Fin.ext_iff, finRotate_val]
      split_ifs <;> omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [Fin.ext_iff, finRotate_val]
      split_ifs <;> omega
    · right
      intro z
      have := z.isLt
      rw [Fin.le_def, Fin.le_def, hcx]
      split_ifs <;> omega

/-- The criterion on `Fin m`, `m` even and positive, by induction on `m`. -/
theorem criterion_fin_aux (m : ℕ) (hm2 : m % 2 = 0) (hm : 2 ≤ m) (σ : Perm (Fin m))
    (hfix : ∀ z, σ z ≠ z) (hinv : ∀ z, σ (σ z) = z) :
    numCycles (finRotate m * σ) ≤ m / 2 + 1 ∧
      (numCycles (finRotate m * σ) = m / 2 + 1 ↔ NonCrossing σ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · -- two sides glued together: two vertices
    have hid : ∀ z, (finRotate 2 * σ) z = z := by
      intro z
      have h := hfix z
      rw [Ne, Fin.ext_iff] at h
      rw [Perm.mul_apply, Fin.ext_iff, finRotate_val]
      have := (σ z).isLt
      have := z.isLt
      split_ifs <;> omega
    rw [numCycles_eq_card_of_forall_eq hid, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨le_rfl, iff_of_true rfl fun a b h1 h2 h3 => ?_⟩
    rw [Fin.lt_def] at h1 h2 h3
    have := (σ b).isLt
    omega
  by_cases hfp : ∃ y, (finRotate (m + 2) * σ) y = y
  · obtain ⟨y, hy⟩ := hfp
    have hx : σ (σ y) = finRotate (m + 2) (σ y) := by
      rw [hinv]
      exact hy.symm
    obtain ⟨τ, hτfix, hτinv, hcount, hnc⟩ := contract_fin hpos σ hfix hinv (σ y) hx
    obtain ⟨hle, hiff⟩ := ih m (by omega) (by omega) (by omega) τ hτfix hτinv
    rw [hcount, hnc, ← hiff]
    constructor <;> omega
  · push Not at hfp
    have h2 := two_mul_numCycles_le hfp
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
    refine ⟨by omega, iff_of_false (by omega) fun hnc => ?_⟩
    obtain ⟨a, ha⟩ := exists_adjacent_of_nonCrossing (by omega) σ hfix hinv hnc
    refine hfp (finRotate (m + 2) a) ?_
    rw [Perm.mul_apply, ← ha, hinv]
    exact ha.symm

/-- **The criterion of page 9, bound, on `Fin (2 * n)`.** For a fixed-point-free involution `σ`
of `Fin (2 * n)`, `n ≥ 1`, the permutation `finRotate (2 * n) * σ` has at most `n + 1`
cycles. -/
@[montpellier "152, 9"]
theorem numCycles_finRotate_mul_le {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin (2 * n)))
    (hfix : ∀ z, σ z ≠ z) (hinv : ∀ z, σ (σ z) = z) :
    numCycles (finRotate (2 * n) * σ) ≤ n + 1 := by
  have := (criterion_fin_aux (2 * n) (by omega) (by omega) σ hfix hinv).left
  rwa [show 2 * n / 2 = n by omega] at this

/-- **The criterion of page 9 on `Fin (2 * n)`.** For a fixed-point-free involution `σ` of
`Fin (2 * n)`, `n ≥ 1`, the permutation `finRotate (2 * n) * σ` has exactly `n + 1` cycles iff
`σ` is non-crossing. -/
@[montpellier "152, 9"]
theorem numCycles_finRotate_mul_eq_iff {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin (2 * n)))
    (hfix : ∀ z, σ z ≠ z) (hinv : ∀ z, σ (σ z) = z) :
    numCycles (finRotate (2 * n) * σ) = n + 1 ↔ NonCrossing σ := by
  have := (criterion_fin_aux (2 * n) (by omega) (by omega) σ hfix hinv).right
  rwa [show 2 * n / 2 = n by omega] at this

end Fin

section LinearOrder

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- Transfer of the situation to `Fin (2 * n)` along the order isomorphism. -/
theorem exists_fin_transfer {n : ℕ} (hcard : Fintype.card α = 2 * n) (cyc σ : Perm α)
    (hcyc : IsCyclicSucc cyc) (hfix : ∀ z, σ z ≠ z) (hinv : ∀ z, σ (σ z) = z) :
    ∃ σ' : Perm (Fin (2 * n)), (∀ z, σ' z ≠ z) ∧ (∀ z, σ' (σ' z) = z) ∧
      numCycles (cyc * σ) = numCycles (finRotate (2 * n) * σ') ∧
      (NonCrossing σ ↔ NonCrossing σ') := by
  let f : α ≃o Fin (2 * n) := (Fintype.orderIsoFinOfCardEq α hcard).symm
  let σ' : Perm (Fin (2 * n)) := f.toEquiv.permCongr σ
  have hσ' : ∀ a, σ' (f a) = f (σ a) := fun a => by simp [σ', Equiv.permCongr_apply]
  have hrot : ∀ a, f (cyc a) = finRotate (2 * n) (f a) := fun a => by
    have := (hcyc.orderIso f).unique (isCyclicSucc_finRotate (2 * n))
    have := congrFun this (f a)
    simpa using this
  refine ⟨σ', fun z h => ?_, fun z => ?_, ?_, ⟨fun hnc a b h1 h2 h3 => ?_,
    fun hnc a b h1 h2 h3 => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := f.surjective z
    rw [hσ'] at h
    exact hfix a (f.injective h)
  · obtain ⟨a, rfl⟩ := f.surjective z
    rw [hσ', hσ', hinv]
  · refine numCycles_eq_of_semiconj _ _ f.toEquiv fun a => ?_
    change f (cyc (σ a)) = finRotate (2 * n) (σ' (f a))
    rw [hrot, hσ']
  · obtain ⟨a, rfl⟩ := f.surjective a
    obtain ⟨b, rfl⟩ := f.surjective b
    rw [hσ'] at h2 h3
    rw [hσ'] at h3
    exact hnc a b (f.lt_iff_lt.mp h1) (f.lt_iff_lt.mp h2) (f.lt_iff_lt.mp h3)
  · refine hnc (f a) (f b) (f.lt_iff_lt.mpr h1) ?_ ?_
    · rw [hσ']
      exact f.lt_iff_lt.mpr h2
    · rw [hσ', hσ']
      exact f.lt_iff_lt.mpr h3

/-- **The criterion of page 9, bound.** Let `α` be a finite linear order with `2n` elements,
`n ≥ 1`, `cyc` its cyclic successor and `σ` a fixed-point-free involution of `α` (a gluing of
the sides of a `2n`-gon in pairs). Then `cyc * σ` has at most `n + 1` cycles: the graph obtained
has at most `n + 1` vertices. -/
@[montpellier "152, 9"]
theorem numCycles_cyc_mul_le {n : ℕ} (hcard : Fintype.card α = 2 * n) (hn : 1 ≤ n)
    (cyc σ : Perm α) (hcyc : IsCyclicSucc cyc) (hfix : ∀ z, σ z ≠ z)
    (hinv : ∀ z, σ (σ z) = z) :
    numCycles (cyc * σ) ≤ n + 1 := by
  obtain ⟨σ', hfix', hinv', hcount, -⟩ := exists_fin_transfer hcard cyc σ hcyc hfix hinv
  rw [hcount]
  exact numCycles_finRotate_mul_le hn σ' hfix' hinv'

/-- **The criterion of page 9.** Let `α` be a finite linear order with `2n` elements, `n ≥ 1`,
`cyc` its cyclic successor and `σ` a fixed-point-free involution of `α`. Then `cyc * σ` has
exactly `n + 1` cycles iff `σ` is non-crossing: the graph whose contour is a `2n`-gon glued by
`σ` is a tree iff the gluing is non-crossing. -/
@[montpellier "152, 9"]
theorem numCycles_cyc_mul_eq_iff {n : ℕ} (hcard : Fintype.card α = 2 * n) (hn : 1 ≤ n)
    (cyc σ : Perm α) (hcyc : IsCyclicSucc cyc) (hfix : ∀ z, σ z ≠ z)
    (hinv : ∀ z, σ (σ z) = z) :
    numCycles (cyc * σ) = n + 1 ↔ NonCrossing σ := by
  obtain ⟨σ', hfix', hinv', hcount, hnc⟩ := exists_fin_transfer hcard cyc σ hcyc hfix hinv
  rw [hcount, hnc]
  exact numCycles_finRotate_mul_eq_iff hn σ' hfix' hinv'

end LinearOrder

end Grothendieck.Folder152
