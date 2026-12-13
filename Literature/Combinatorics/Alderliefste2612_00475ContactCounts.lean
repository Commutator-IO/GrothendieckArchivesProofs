/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
public import Grothendieck.Combinatorics.Folder154
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00475: the contact counts of the alternating arrangement

Alderliefste (AI-produced research programme; not checked by a human), *Contact positions in the
alternating arrangement are half the Boolean intervals of the higher Bruhat order `B(n, n − 3)`,
rank by rank*, hexagon:2612.00475, version 2 (https://hexagonmath.org/2612.00475v2), and version 3
of 10 December 2026 (https://hexagonmath.org/2612.00475v3; its internal identifier on Hexagon is
2612.00475v4, a package of 9 December having been cancelled and never made public), retitled
« Contact polynomials of pseudoline arrangements count Boolean intervals in `B(n,n-3)` and
determine Grothendieck's
relative-position surfaces », which names GPT-6 Astra, Claude Fable 5.2 and Gemini 4 Neon as
authors and says no human has checked it: Theorem A (formula (3), its specialisations, the
polynomials `F₆`, Table 1), the identities (6) of Theorem D, and the crosscap numbers of
Theorem E, (9), for the alternating arrangement. Theorem A, (3), (6) and the rows `n ≤ 7` of
Table 1 are the same in both versions; version 3 states the specialisation `c_m(2m) = m + 1`
for `m ≥ 2` and gives the crosscap number `n + 1 + 4 Σ_{k ≥ 1} k c_{2k+1}` (the column `h(X₂)`
of Table 1) as part of Theorem E.

Montpellier folder 154, page 153 (« Les générisations stables de `D` correspondent aux sommets
d'un cube de dimension `ν` »: the positions of an added pseudoline through `ν` vertices, which
`c_ν(n)` counts) and page 119 (`χ(𝒳) = s₀ − s₁ + s₂ = 1 − g` for the surface of relative
positions, whose genus the paper computes from `F(−1)` and `F'(−1)`); the paper's « scans 120,
154 » are the edition's pages 119 and 153. Finding rows of Commutator-IO/grothendieck-project:
`154-generisation-cube` (page 153; its Lean model, `Grothendieck.Folder154`, is the one used here)
and `154-dihedral-monodromy-half-turn` (its alternating sum `Σ (ν(s) − 1) = n − 1` around one
position `D_i`, page 55, is a local count; the identity `F(−1) = 1 − n` checked here is the
paper's global one, and is not that sum).

## The model

The sign model of folder 154 (`Grothendieck.Folder154.Arrangement.IsPosition`): a position of an
added pseudoline is a signature `σ : V → {−, 0, +}` on one representative cocircuit per vertex,
valid on every line by Las Vergnas's criterion (`+ … + (0) − … −` up to reversal, at most one
zero, not all zero; so the new element is neither a loop nor parallel to an old line: the
paper's « ordinary » positions). Its contacts are the zeros of `σ`, and the paper identifies `σ`
with its reorientation `−σ`.

The alternating chirotope `χ(i, j, k) = +1` for `i < j < k` is `altχ`. Its vertices are the pairs
`a < b` (`Vtx`), with the cocircuit `k ↦ χ(a, b, k)` (`cocircuit`), and the line `ℓ` carries the
vertices `{ℓ, j}` in the increasing order of `j`, all with orientation sign `+1` (`alt`). That
this is the reading of `altχ` along each line is `alt_cocircuit` and `alt_order`: the `i`-th
vertex is the cocircuit `εᵢ · χ(ℓ, jᵢ, ·)` of the contraction at `ℓ`, and
`εᵢ ε_{i'} χ(ℓ, jᵢ, j_{i'}) = +1` for `i < i'` (the cocircuits follow one another on a half-turn).

## Main results

* `orientedCount n j`: the positions with `j` contacts; `c n j` is half of it, the count up to
  reorientation (`IsPosition.neg`, `IsPosition.ne_neg`: `σ ↦ −σ` is an involution of the
  positions without fixed point).
* `orientedCount_eq_zero`, `c_eq_zero`: `c_j(n) = 0` for `2j > n`, for every `n` (two contacts
  never share a line, `two_mul_card_zero_le`).
* `orientedCount_three`, …, `orientedCount_seven`, `c_table`: the counts for `3 ≤ n ≤ 7`, by an
  exhaustive search checked by the kernel. They are the rows `n ≤ 7` of Table 1:
  `F₃ = 4 + 6t`, `F₄ = 12 + 18t + 3t²`, `F₅ = 31 + 50t + 15t²`, `F₆ = 74 + 132t + 57t² + 4t³`,
  `F₇ = 169 + 336t + 189t² + 28t³`.
* `c_eq_cFormula` (Theorem A, (3)): `c_j(n) = n 2^{n−2j−3} (n−j−2)!/(j!(n−2j)!) (n² + 3n − 6j − 4)
  − n·[j = 0]` for `3 ≤ n ≤ 7`, `2j ≤ n`.
* `c_specialisations`: `c₀(n) = (n + 4) 2^{n−3} − n`, `c₁(n) = n (n + 5) 2^{n−5}`,
  `c_m(2m) = m + 1`, `c_m(2m + 1) = (2m + 1)(m + 1)`, for `n ≤ 7`.
* `F_neg_one`, `F_deriv_neg_one` (Theorem D, (6), alternating case): `F_n(−1) = 1 − n` and
  `F_n'(−1) = b = n(n − 1)` for `3 ≤ n ≤ 7`.
* `crosscap_table` (Theorem E, the column `h(X₂)` of Table 1, version 3): the crosscap numbers
  `n + 1 + 4 Σ_{k ≥ 1} k c_{2k+1}(n)` are `4, 5, 6, 23, 120` for `n = 3, …, 7`; this is the
  arithmetic of the counts, not the surface.

## Method

`search` counts the words over `{0, +, −}` accepted by an automaton, pruning at dead states;
`search_eq` proves it exact. The vertices are signed in lexicographic order (`pairs`), each line
reading its signs through the automaton `lstep`, which recognises Las Vergnas's condition
(`validSeq_iff_accept`, checked for lines of 2 to 6 vertices); `foldl_gstep` and
`orientedCount_eq_searchCount` identify the accepted words with the positions. The counts are
then evaluated by `decide +kernel` (no `native_decide`).

## Discrepancies

None found: for `3 ≤ n ≤ 7` every coefficient of Table 1, formula (3), the four specialisations,
`F₆`, both identities (6) and the column `h(X₂)` hold in the model.

## Not formalised

That `altχ` satisfies the Grassmann–Plücker relations and is realised by the lines `(1, t, t²)`;
Las Vergnas's theorem and the topological representation, which make the sign model the space of
positions (the model is the edition's); Theorem A for `n ≥ 8` and its proof; Theorem B (the
Boolean intervals of `B(n, n − 3)`), Theorem C, Theorem D for arbitrary arrangements, and the
surface of Theorem E (its gluing, that it is a closed nonorientable surface, and that its
crosscap number is `n + 1 + 4 Σ_k k c_{2k+1}`; only the values of that expression are checked).
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00475

open Grothendieck.Folder154

/-! ## The alternating arrangement -/

/-- The alternating rank-three chirotope on `Fin n`: `+1` on increasing triples, extended by
alternation, `0` when two arguments coincide. -/
def altχ {n : ℕ} (a b c : Fin n) : SignType :=
  if a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b then 1
  else if a < c ∧ c < b ∨ c < b ∧ b < a ∨ b < a ∧ a < c then -1 else 0

theorem altχ_of_lt {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) : altχ a b c = 1 := by
  simp [altχ, hab, hbc]

theorem altχ_swap₁₂ {n : ℕ} (a b c : Fin n) : altχ b a c = -altχ a b c := by
  simp only [altχ, Fin.lt_def]
  split_ifs <;> first | rfl | omega

theorem altχ_swap₂₃ {n : ℕ} (a b c : Fin n) : altχ a c b = -altχ a b c := by
  simp only [altχ, Fin.lt_def]
  split_ifs <;> first | rfl | omega

/-- The vertices of the arrangement: the pairs `a < b` of lines (the arrangement is uniform).
The pair `(a, b)` stands for the cocircuit `k ↦ χ(a, b, k)`, its other copy being the negative. -/
abbrev Vtx (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The representative cocircuit of a vertex: `k ↦ χ(a, b, k)` for the vertex `a < b`. -/
def cocircuit {n : ℕ} (v : Vtx n) (k : Fin n) : SignType := altχ v.val.1 v.val.2 k

/-- The vertex where two distinct lines meet. -/
def edge {n : ℕ} (a b : Fin n) (h : a ≠ b) : Vtx n := ⟨(min a b, max a b), min_lt_max.2 h⟩

theorem mem_edge {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    (edge a b h).val.1 = a ∨ (edge a b h).val.2 = a := by
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [edge, min_eq_left h'.le]
  · simp [edge, max_eq_left h'.le]

/-- The alternating arrangement `A_{3,n}` in the sign model of folder 154: line `ℓ` carries the
vertices `{ℓ, j}`, `j ≠ ℓ`, in the increasing order of `j`, all with orientation sign `+1`
(`alt_cocircuit`, `alt_order`: this is the reading of the chirotope `altχ` along `ℓ`). -/
def alt : (n : ℕ) → Arrangement (Vtx n) (Fin n)
  | 0 => ⟨fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0,
      fun ℓ => ℓ.elim0⟩
  | m + 1 =>
    { len := fun _ => m
      vert := fun ℓ i => edge ℓ (ℓ.succAbove i) (Fin.succAbove_ne ℓ i).symm
      vert_injective := fun ℓ i i' h => by
        have hi := Fin.succAbove_ne ℓ i
        have hi' := Fin.succAbove_ne ℓ i'
        apply Fin.succAbove_right_injective (p := ℓ)
        simp only [edge, Subtype.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        simp only [Fin.ext_iff, Fin.val_min, Fin.val_max, ne_eq, Fin.ext_iff] at h1 h2 hi hi' ⊢
        omega
      ori := fun _ _ => 1
      ori_ne_zero := fun _ _ => one_ne_zero }

/-- The sign comparing the `i`-th vertex of the line `ℓ` with the cocircuit
`k ↦ χ(ℓ, j, k)` of the contraction at `ℓ`, `j` the other line through it. -/
def ε {m : ℕ} (ℓ : Fin (m + 1)) (i : Fin m) : SignType := if ℓ.succAbove i < ℓ then -1 else 1

/-- Along the line `ℓ`, the `i`-th vertex, with its orientation sign, is the cocircuit
`ε · χ(ℓ, j, ·)` of the contraction at `ℓ`. -/
@[montpellier "154, 153"]
theorem alt_cocircuit {m : ℕ} (ℓ : Fin (m + 1)) (i : Fin m) (k : Fin (m + 1)) :
    (alt (m + 1)).ori ℓ i * cocircuit ((alt (m + 1)).vert ℓ i) k =
      ε ℓ i * altχ ℓ (ℓ.succAbove i) k := by
  have hne := Fin.succAbove_ne ℓ i
  simp only [alt, cocircuit, edge, ε, one_mul]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, min_eq_right h.le, max_eq_left h.le, altχ_swap₁₂ (ℓ.succAbove i) ℓ k]
  · simp [h.not_gt, min_eq_left h.le, max_eq_right h.le]

/-- The cocircuits `ε_i · χ(ℓ, jᵢ, ·)` along the line `ℓ` follow one another on a half-turn of
the contraction at `ℓ`: `ε_i ε_{i'} χ(ℓ, jᵢ, j_{i'}) = +1` for `i < i'`. So `alt` is the reading
of the chirotope `altχ` (the order of the vertices on each line, and their signs). -/
@[montpellier "154, 153"]
theorem alt_order {m : ℕ} (ℓ : Fin (m + 1)) {i i' : Fin m} (h : i < i') :
    ε ℓ i * ε ℓ i' * altχ ℓ (ℓ.succAbove i) (ℓ.succAbove i') = 1 := by
  have h1 := Fin.succAbove_ne ℓ i
  have h2 := Fin.succAbove_ne ℓ i'
  have h3 : ℓ.succAbove i < ℓ.succAbove i' := Fin.strictMono_succAbove ℓ h
  simp only [ε, altχ, Fin.lt_def, ne_eq, Fin.ext_iff] at h1 h2 h3 ⊢
  split_ifs <;> first | rfl | omega

/-! ## Positions up to reorientation -/

theorem validSeq_neg {n : ℕ} {s : Fin n → SignType} (h : ValidSeq s) : ValidSeq (-s) := by
  obtain ⟨⟨i, hi⟩, a, ha, c, h1, h2⟩ := h
  exact ⟨⟨i, by simpa using hi⟩, -a, by simpa using ha, c,
    fun k hk => by rw [Pi.neg_apply, h1 k hk], fun k hk => by rw [Pi.neg_apply, h2 k hk]⟩

/-- Reorientation of the new element: `σ ↦ −σ` preserves positions. -/
theorem IsPosition.neg {V L : Type*} {A : Arrangement V L} {σ : V → SignType}
    (h : A.IsPosition σ) : A.IsPosition (-σ) := fun ℓ => by
  have := validSeq_neg (h ℓ)
  convert this using 1
  funext i
  simp [Arrangement.restr]

/-- A position is not its own reorientation: `σ ≠ −σ` (a position is not identically zero). So
the positions come in pairs `{σ, −σ}`, the unoriented positions of the paper. -/
theorem IsPosition.ne_neg {V L : Type*} [Nonempty L] {A : Arrangement V L} {σ : V → SignType}
    (h : A.IsPosition σ) : σ ≠ -σ := by
  intro he
  obtain ⟨⟨i, hi⟩, -⟩ := h (Classical.arbitrary L)
  apply hi
  have : σ (A.vert _ i) = -σ (A.vert _ i) := congrFun he _
  simp only [Arrangement.restr]
  rw [signType_eq_zero_of_eq_neg this, mul_zero]

/-! ## Two contacts never share a line: `2j ≤ n` -/

/-- A position of the alternating arrangement on `n` lines has at most `n / 2` contacts. -/
theorem two_mul_card_zero_le {n : ℕ} {σ : Vtx n → SignType} (h : (alt n).IsPosition σ) :
    2 * Fintype.card {v // σ v = 0} ≤ n := by
  rcases n with _ | m
  · simp
  have key : ∀ (v w : {v // σ v = 0}) (ℓ : Fin (m + 1)), (v.val.val.1 = ℓ ∨ v.val.val.2 = ℓ) →
      (w.val.val.1 = ℓ ∨ w.val.val.2 = ℓ) → v = w := by
    have onLine : ∀ (u : Vtx (m + 1)) (ℓ : Fin (m + 1)), (u.val.1 = ℓ ∨ u.val.2 = ℓ) →
        ∃ i, (alt (m + 1)).vert ℓ i = u := by
      rintro ⟨⟨a, b⟩, hab⟩ ℓ hu
      simp only at hu
      rcases hu with rfl | rfl
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hab.ne'
        refine ⟨i, Subtype.ext ?_⟩
        change (min _ _, max _ _) = _
        rw [hi, min_eq_left hab.le, max_eq_right hab.le]
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hab.ne
        refine ⟨i, Subtype.ext ?_⟩
        change (min _ _, max _ _) = _
        rw [hi, min_eq_right hab.le, max_eq_left hab.le]
    intro v w ℓ hv hw
    obtain ⟨i, hi⟩ := onLine _ ℓ hv
    obtain ⟨i', hi'⟩ := onLine _ ℓ hw
    have := h.eq_of_zero_on_line ℓ (i := i) (j := i') (by rw [hi]; exact v.property)
      (by rw [hi']; exact w.property)
    subst this
    exact Subtype.ext (hi.symm.trans hi')
  let f : {v // σ v = 0} × Fin 2 → Fin (m + 1) := fun p =>
    if p.2 = 0 then p.1.val.val.1 else p.1.val.val.2
  have hf : Function.Injective f := by
    rintro ⟨v, i⟩ ⟨w, i'⟩ he
    have hv := v.val.property
    have hvw : v = w := by
      fin_cases i <;> fin_cases i' <;> simp only [f] at he <;>
        first
        | exact key v w _ (Or.inl rfl) (Or.inl he.symm)
        | exact key v w _ (Or.inl rfl) (Or.inr he.symm)
        | exact key v w _ (Or.inr rfl) (Or.inl he.symm)
        | exact key v w _ (Or.inr rfl) (Or.inr he.symm)
    subst hvw
    clear key
    refine Prod.ext rfl ?_
    fin_cases i <;> fin_cases i'
    · rfl
    · exact absurd he hv.ne
    · exact absurd he hv.ne'
    · rfl
  simpa [mul_comm] using Fintype.card_le_of_injective f hf

/-! ## Las Vergnas's condition on a line, read by an automaton -/

/-- The states of the automaton reading the signs along a line: nothing read; a single `0`;
a block of `a`; the final block `b` (after a change of sign or a zero); failure. -/
inductive LSt
  | start
  | zero
  | first (a : SignType)
  | last (b : SignType)
  | dead
  deriving DecidableEq

/-- One step of the automaton. -/
def lstep : LSt → SignType → LSt
  | .start, x => if x = 0 then .zero else .first x
  | .zero, x => if x = 0 then .dead else .last x
  | .first a, x => if x = a then .first a else .last (-a)
  | .last b, x => if x = b then .last b else .dead
  | .dead, _ => .dead

/-- The accepting states. -/
def accept : LSt → Bool
  | .first _ => true
  | .last _ => true
  | _ => false

/-- `ValidSeq` with the cut `c` bounded by the length. -/
theorem validSeq_iff {m : ℕ} (s : Fin m → SignType) :
    ValidSeq s ↔ (∃ i, s i ≠ 0) ∧ ∃ a ∈ [(1 : SignType), -1], ∃ c : Fin (m + 1),
      (∀ i : Fin m, (i : ℕ) < c → s i = a) ∧ (∀ i : Fin m, (c : ℕ) < i → s i = -a) := by
  refine ⟨fun ⟨h0, a, ha, c, h1, h2⟩ => ⟨h0, a, ?_, ⟨min c m, by omega⟩, fun i hi => h1 i ?_,
    fun i hi => h2 i ?_⟩, fun ⟨h0, a, ha, c, h1, h2⟩ => ⟨h0, a, ?_, c, h1, h2⟩⟩
  · cases a <;> simp_all
  · simp only at hi; omega
  · simp only at hi; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> decide

/-- The automaton recognises Las Vergnas's condition, for lines of `2` to `6` vertices. -/
theorem validSeq_iff_accept {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 6) (s : Fin m → SignType) :
    ValidSeq s ↔ accept ((List.ofFn s).foldl lstep .start) := by
  rw [validSeq_iff]
  obtain ⟨h2, h6⟩ := hm
  revert s
  interval_cases m <;> decide +kernel

/-! ## A verified exhaustive search -/

section Search

variable {S : Type*} (step : S → SignType → S) (dead final : S → Bool)

/-- Counts the words of length `k` over `{0, +, −}` read from `s` into an accepting state,
pruning at the dead states. -/
def search : ℕ → S → ℕ
  | 0, s => if final s then 1 else 0
  | k + 1, s => if dead s then 0 else
      search k (step s 0) + search k (step s 1) + search k (step s (-1))

variable {step dead final}

theorem dead_foldl (hd : ∀ s x, dead s → dead (step s x)) {s : S} (hs : dead s) :
    ∀ xs : List SignType, dead (xs.foldl step s) := by
  intro xs
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih => exact ih (hd s x hs)

theorem sum_signType {M : Type*} [AddCommMonoid M] (g : SignType → M) :
    ∑ a, g a = g 0 + g 1 + g (-1) := by
  rw [show (Finset.univ : Finset SignType) = {0, 1, -1} by decide]
  simp [add_assoc]

/-- The search is exact, provided dead states stay dead and are never accepting. -/
theorem search_eq (hd : ∀ s x, dead s → dead (step s x)) (hf : ∀ s, dead s → final s = false) :
    ∀ (k : ℕ) (s : S), search step dead final k s =
      Fintype.card {f : Fin k → SignType // final ((List.ofFn f).foldl step s) = true} := by
  intro k
  induction k with
  | zero =>
    intro s
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_unique]
    simp [search]
  | succ k ih =>
    intro s
    rw [Fintype.card_subtype, Finset.card_filter,
      ← (Fin.consEquiv fun _ => SignType).sum_comp, Fintype.sum_prod_type, sum_signType]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.foldl_cons]
    by_cases hs : dead s
    · have : ∀ x (g : Fin k → SignType),
          final ((List.ofFn g).foldl step (step s x)) = false := fun x g =>
        hf _ (dead_foldl hd (hd s x hs) _)
      simp [search, hs, this]
    · simp only [search, hs, Bool.false_eq_true, ite_false, ih, Fintype.card_subtype,
        Finset.card_filter]

end Search

/-! ## The search over the vertices of the alternating arrangement -/

/-- The vertices in lexicographic order. -/
def pairs (n : ℕ) : List (Vtx n) :=
  (List.finRange n).flatMap fun a =>
    (List.finRange n).filterMap fun b => if h : a < b then some ⟨(a, b), h⟩ else none

/-- The state of the search: the vertices still to be signed, the automaton state of each line,
and the number of zeros so far. -/
abbrev GSt (n : ℕ) := List (Vtx n) × List LSt × ℕ

/-- Signing the next vertex `(a, b)` advances the automata of the lines `a` and `b`. -/
def gstep {n : ℕ} : GSt n → SignType → GSt n
  | ([], st, z), _ => ([], st, z)
  | (v :: ps, st, z), x =>
    let st₁ := st.set v.val.1 (lstep (st.getD v.val.1 .dead) x)
    (ps, st₁.set v.val.2 (lstep (st₁.getD v.val.2 .dead) x), if x = 0 then z + 1 else z)

/-- A state is dead when a line has failed or there are more than `j` zeros. -/
def gdead {n : ℕ} (j : ℕ) (s : GSt n) : Bool := s.2.1.contains .dead || decide (j < s.2.2)

/-- A state is accepting when every vertex is signed, every line accepts and there are `j`
zeros. -/
def gfinal {n : ℕ} (j : ℕ) (s : GSt n) : Bool :=
  s.1.isEmpty && s.2.2 == j && s.2.1.all accept

/-- The number of signatures of the vertices of `A_{3,n}`, valid on every line, with `j` zeros,
computed by the search. -/
def searchCount (n j : ℕ) : ℕ :=
  search gstep (gdead (n := n) j) (gfinal j) (pairs n).length
    (pairs n, List.replicate n .start, 0)

theorem getD_set {α : Type*} (l : List α) (i k : ℕ) (x d : α) :
    (l.set i x).getD k d = if i = k ∧ k < l.length then x else l.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 h2 <;> simp_all

theorem dead_mem_set (l : List LSt) (i : ℕ) (x : SignType) (h : LSt.dead ∈ l) :
    LSt.dead ∈ l.set i (lstep (l.getD i .dead) x) := by
  obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem h
  rw [List.mem_iff_getElem]
  refine ⟨k, by simpa using hk, ?_⟩
  rw [List.getElem_set]
  split_ifs with hik
  · subst hik
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hk']
    rfl
  · exact hk'

theorem gstep_dead {n : ℕ} (j : ℕ) (s : GSt n) (x : SignType) (hs : gdead j s) :
    gdead j (gstep s x) := by
  obtain ⟨_ | ⟨v, ps⟩, st, z⟩ := s
  · exact hs
  have hz : z ≤ (gstep (v :: ps, st, z) x).2.2 := by
    change z ≤ if x = 0 then z + 1 else z
    split_ifs <;> omega
  have hd : LSt.dead ∈ st → LSt.dead ∈ (gstep (v :: ps, st, z) x).2.1 := fun h =>
    dead_mem_set _ _ _ (dead_mem_set _ _ _ h)
  simp only [gdead, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hs ⊢
  exact hs.imp hd fun h => lt_of_lt_of_le h hz

theorem gfinal_of_dead {n : ℕ} (j : ℕ) (s : GSt n) (hs : gdead j s) : gfinal j s = false := by
  simp only [gdead, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hs
  simp only [gfinal, Bool.and_eq_false_iff, beq_eq_false_iff_ne, List.all_eq_false]
  rcases hs with hs | hs
  · exact .inr ⟨_, hs, by decide⟩
  · exact .inl (.inr (by omega))

/-- The vertex `v` lies on the line `ℓ`. -/
def onLine {n : ℕ} (ℓ : Fin n) (v : Vtx n) : Bool := decide (v.val.1 = ℓ ∨ v.val.2 = ℓ)

theorem getD_gstep {n : ℕ} (v : Vtx n) (ps : List (Vtx n)) (st : List LSt) (z : ℕ)
    (x : SignType) (hst : st.length = n) (ℓ : Fin n) :
    (gstep (v :: ps, st, z) x).2.1.getD ℓ .dead =
      if onLine ℓ v then lstep (st.getD ℓ .dead) x else st.getD ℓ .dead := by
  have hv : (v.val.1 : ℕ) < v.val.2 := v.property
  have hℓ := ℓ.isLt
  simp only [gstep, getD_set, List.length_set, hst, onLine, decide_eq_true_eq, Fin.ext_iff]
  by_cases h1 : (v.val.1 : ℕ) = ℓ
  · have h2 : (v.val.2 : ℕ) ≠ ℓ := by omega
    simp [h1, h2]
  · by_cases h2 : (v.val.2 : ℕ) = ℓ
    · simp [h1, h2]
    · simp [h1, h2]

/-- The run of the search on the signs of `σ`: it consumes the vertices, counts the zeros, and
feeds each line's automaton the signs of the vertices on that line, in the order of `ps`. -/
theorem foldl_gstep {n : ℕ} (σ : Vtx n → SignType) :
    ∀ (ps : List (Vtx n)) (st : List LSt) (z : ℕ), st.length = n →
      ((ps.map σ).foldl gstep (ps, st, z)).1 = [] ∧
      ((ps.map σ).foldl gstep (ps, st, z)).2.1.length = n ∧
      ((ps.map σ).foldl gstep (ps, st, z)).2.2 = z + (ps.map σ).count 0 ∧
      ∀ ℓ : Fin n, ((ps.map σ).foldl gstep (ps, st, z)).2.1.getD ℓ .dead =
        ((ps.filter (onLine ℓ)).map σ).foldl lstep (st.getD ℓ .dead) := by
  intro ps
  induction ps with
  | nil => intro st z hst; simp [hst]
  | cons v ps ih =>
    intro st z hst
    have hlen : (gstep (v :: ps, st, z) (σ v)).2.1.length = n := by simp [gstep, hst]
    obtain ⟨h1, h2, h3, h4⟩ := ih _ (if σ v = 0 then z + 1 else z) hlen
    have hstep : gstep (v :: ps, st, z) (σ v) =
        (ps, (gstep (v :: ps, st, z) (σ v)).2.1, if σ v = 0 then z + 1 else z) := rfl
    simp only [List.map_cons, List.foldl_cons]
    rw [hstep]
    refine ⟨h1, h2, ?_, fun ℓ => ?_⟩
    · rw [h3, List.count_cons]
      by_cases h : σ v = 0
      · simp only [h, ite_true, beq_self_eq_true]
        omega
      · simp [h]
    · rw [h4, getD_gstep _ _ _ _ _ hst, List.filter_cons]
      split_ifs <;> simp

theorem all_iff_getD {α : Type*} (p : α → Bool) (d : α) {n : ℕ} (l : List α)
    (hl : l.length = n) : l.all p = true ↔ ∀ ℓ : Fin n, p (l.getD ℓ d) = true := by
  subst hl
  simp only [List.all_eq_true, List.mem_iff_getElem]
  refine ⟨fun h ℓ => ?_, fun h x ⟨i, hi, hx⟩ => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ℓ.isLt, Option.getD_some]
    exact h _ ⟨ℓ, ℓ.isLt, rfl⟩
  · have := h ⟨i, hi⟩
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hx] at this

/-- The number of contacts read off the list of the vertices. -/
theorem card_zero_eq_count {n : ℕ} (hnd : (pairs n).Nodup) (hall : ∀ v, v ∈ pairs n)
    (σ : Vtx n → SignType) :
    Fintype.card {v // σ v = 0} = ((pairs n).map σ).count 0 := by
  rw [Fintype.card_subtype, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
    List.toFinset_filter]
  congr 1
  ext v
  simp [hall v]

/-- The positions of the alternating arrangement on `n` lines with `j` contacts, counted with
their orientation: `2 c_j(n)`. -/
noncomputable def orientedCount (n j : ℕ) : ℕ :=
  Nat.card {σ : Vtx n → SignType // (alt n).IsPosition σ ∧ Fintype.card {v // σ v = 0} = j}

/-- The contact count `c_j(n)` of the paper: the positions with `j` contacts up to
reorientation (`σ ~ −σ`, `IsPosition.neg`, `IsPosition.ne_neg`). -/
noncomputable def c (n j : ℕ) : ℕ := orientedCount n j / 2

/-- The bridge: the search counts the positions with `j` contacts, given three finite facts about
the vertex list (`pairs`) and the lines, checked below for each `n`. -/
theorem orientedCount_eq_searchCount (m j : ℕ) (hm : 2 ≤ m ∧ m ≤ 6)
    (hnd : (pairs (m + 1)).Nodup) (hall : ∀ v, v ∈ pairs (m + 1))
    (hline : ∀ ℓ : Fin (m + 1),
      (pairs (m + 1)).filter (onLine ℓ) = List.ofFn ((alt (m + 1)).vert ℓ)) :
    orientedCount (m + 1) j = searchCount (m + 1) j := by
  set ps := pairs (m + 1)
  let init : GSt (m + 1) := (ps, List.replicate (m + 1) .start, 0)
  have key : ∀ σ : Vtx (m + 1) → SignType,
      ((alt (m + 1)).IsPosition σ ∧ Fintype.card {v // σ v = 0} = j) ↔
        gfinal j ((ps.map σ).foldl gstep init) = true := by
    intro σ
    obtain ⟨h1, h2, h3, h4⟩ := foldl_gstep σ ps (List.replicate (m + 1) .start) 0 (by simp)
    simp only [gfinal, Bool.and_eq_true, beq_iff_eq, h1, h3, List.isEmpty_nil, true_and,
      zero_add, all_iff_getD accept .dead _ h2, h4, card_zero_eq_count hnd hall, init]
    rw [and_comm]
    refine and_congr_right fun _ => forall_congr' fun ℓ => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt (by simpa using ℓ.isLt),
      Option.getD_some,
      hline ℓ, List.map_ofFn]
    exact validSeq_iff_accept hm _
  let e := List.Nodup.getEquivOfForallMemList ps hnd hall
  have hofFn : ∀ σ : Vtx (m + 1) → SignType, List.ofFn (σ ∘ e) = ps.map σ := fun σ => by
    rw [← List.map_ofFn]
    congr 1
    exact List.ofFn_get ps
  rw [orientedCount, searchCount, search_eq (gstep_dead j) (gfinal_of_dead j),
    ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((e.arrowCongr (Equiv.refl SignType)).symm.subtypeEquiv fun σ => ?_)
  rw [key]
  simp [Equiv.arrowCongr, ← hofFn σ, init]
  rfl

/-- Theorem A, « all other coefficients vanish »: no position has more than `n / 2` contacts. -/
theorem orientedCount_eq_zero {n j : ℕ} (h : n < 2 * j) : orientedCount n j = 0 := by
  rw [orientedCount, Nat.card_eq_zero]
  refine .inl ⟨fun ⟨σ, hσ, hj⟩ => ?_⟩
  have := two_mul_card_zero_le hσ
  omega

theorem c_eq_zero {n j : ℕ} (h : n < 2 * j) : c n j = 0 := by
  simp [c, orientedCount_eq_zero h]

/-! ## The counts for `n ≤ 7` -/

theorem orientedCount_eq (m j : ℕ) (hm : 2 ≤ m ∧ m ≤ 6) :
    orientedCount (m + 1) j = searchCount (m + 1) j := by
  obtain ⟨h2, h6⟩ := hm
  refine orientedCount_eq_searchCount m j ⟨h2, h6⟩ ?_ ?_ ?_ <;>
    interval_cases m <;> decide +kernel

/-- Three lines: `F₃ = 4 + 6t`. -/
@[montpellier "154, 153"]
theorem orientedCount_three :
    orientedCount 3 0 = 8 ∧ orientedCount 3 1 = 12 := by
  simp only [orientedCount_eq 2 _ (by norm_num)]
  constructor <;> decide +kernel

/-- Four lines: `F₄ = 12 + 18t + 3t²`. -/
@[montpellier "154, 153"]
theorem orientedCount_four :
    orientedCount 4 0 = 24 ∧ orientedCount 4 1 = 36 ∧ orientedCount 4 2 = 6 := by
  simp only [orientedCount_eq 3 _ (by norm_num)]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Five lines: `F₅ = 31 + 50t + 15t²`. -/
@[montpellier "154, 153"]
theorem orientedCount_five :
    orientedCount 5 0 = 62 ∧ orientedCount 5 1 = 100 ∧ orientedCount 5 2 = 30 := by
  simp only [orientedCount_eq 4 _ (by norm_num)]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Six lines: `F₆ = 74 + 132t + 57t² + 4t³`. -/
@[montpellier "154, 153"]
theorem orientedCount_six :
    orientedCount 6 0 = 148 ∧ orientedCount 6 1 = 264 ∧ orientedCount 6 2 = 114 ∧
      orientedCount 6 3 = 8 := by
  simp only [orientedCount_eq 5 _ (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 2000000 in
-- The kernel evaluates the search over the 21 vertices of `A_{3,7}` (about 25000 nodes per `j`).
/-- Seven lines: `F₇ = 169 + 336t + 189t² + 28t³`. -/
@[montpellier "154, 153"]
theorem orientedCount_seven :
    orientedCount 7 0 = 338 ∧ orientedCount 7 1 = 672 ∧ orientedCount 7 2 = 378 ∧
      orientedCount 7 3 = 56 := by
  simp only [orientedCount_eq 6 _ (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The contact counts `c_j(n)`, `3 ≤ n ≤ 7`: the rows `n ≤ 7` of Table 1 of the paper. -/
@[montpellier "154, 153"]
theorem c_table :
    c 3 0 = 4 ∧ c 3 1 = 6 ∧
    c 4 0 = 12 ∧ c 4 1 = 18 ∧ c 4 2 = 3 ∧
    c 5 0 = 31 ∧ c 5 1 = 50 ∧ c 5 2 = 15 ∧
    c 6 0 = 74 ∧ c 6 1 = 132 ∧ c 6 2 = 57 ∧ c 6 3 = 4 ∧
    c 7 0 = 169 ∧ c 7 1 = 336 ∧ c 7 2 = 189 ∧ c 7 3 = 28 := by
  simp only [c, orientedCount_three, orientedCount_four, orientedCount_five, orientedCount_six,
    orientedCount_seven]
  norm_num

/-- The closed formula (3) of Theorem A, in `ℚ` (the power of two may be negative). -/
noncomputable def cFormula (n j : ℕ) : ℚ :=
  n * 2 ^ ((n : ℤ) - 2 * j - 3) *
      ((n - j - 2).factorial / ((j.factorial : ℚ) * (n - 2 * j).factorial)) *
      ((n : ℚ) ^ 2 + 3 * n - 6 * j - 4) - if j = 0 then (n : ℚ) else 0

/-- Theorem A, formula (3), for `3 ≤ n ≤ 7` and `0 ≤ j ≤ ⌊n/2⌋` (the other coefficients vanish,
`c_eq_zero`). -/
@[montpellier "154, 153"]
theorem c_eq_cFormula {n j : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 7) (hj : 2 * j ≤ n) :
    (c n j : ℚ) = cFormula n j := by
  obtain ⟨h30, h31, h40, h41, h42, h50, h51, h52, h60, h61, h62, h63, h70, h71, h72, h73⟩ :=
    c_table
  have hj3 : j ≤ 3 := by omega
  interval_cases n <;> interval_cases j <;>
    first | omega | (simp only [*]; norm_num [cFormula, Nat.factorial])

/-- The first specialisations of Theorem A: `c₀ = (n + 4) 2^{n−3} − n`, `c₁ = n (n + 5) 2^{n−5}`,
`c_m(2m) = m + 1`, `c_m(2m + 1) = (2m + 1)(m + 1)`, for `n ≤ 7`. -/
@[montpellier "154, 153"]
theorem c_specialisations :
    (∀ n, 3 ≤ n → n ≤ 7 → c n 0 + n = (n + 4) * 2 ^ (n - 3)) ∧
    (∀ n, 3 ≤ n → n ≤ 7 → (c n 1 : ℚ) = n * (n + 5) * 2 ^ ((n : ℤ) - 5)) ∧
    (∀ m, 2 ≤ m → 2 * m ≤ 7 → c (2 * m) m = m + 1) ∧
    (∀ m, 1 ≤ m → 2 * m + 1 ≤ 7 → c (2 * m + 1) m = (2 * m + 1) * (m + 1)) := by
  obtain ⟨h30, h31, h40, h41, h42, h50, h51, h52, h60, h61, h62, h63, h70, h71, h72, h73⟩ :=
    c_table
  refine ⟨fun n h h' => ?_, fun n h h' => ?_, fun m h h' => ?_, fun m h h' => ?_⟩
  · interval_cases n <;> simp [*]
  · interval_cases n <;> norm_num [*]
  · have : m ≤ 3 := by omega
    interval_cases m <;> simp [*]
  · have : m ≤ 3 := by omega
    interval_cases m <;> simp [*]

/-- Theorem D, first identity, for the alternating arrangement: `F_n(−1) = 1 − n`. -/
@[montpellier "154, 119"]
theorem F_neg_one {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 7) :
    ∑ j ∈ Finset.range (n / 2 + 1), (-1 : ℤ) ^ j * c n j = 1 - n := by
  obtain ⟨h30, h31, h40, h41, h42, h50, h51, h52, h60, h61, h62, h63, h70, h71, h72, h73⟩ :=
    c_table
  interval_cases n <;> simp [Finset.sum_range_succ, *]

/-- Theorem D, second identity, for the alternating arrangement: `F_n'(−1) = b = n(n − 1)`, the
number of incidences between lines and vertices. -/
@[montpellier "154, 119"]
theorem F_deriv_neg_one {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 7) :
    ∑ j ∈ Finset.range (n / 2 + 1), (-1 : ℤ) ^ (j + 1) * j * c n j = n * (n - 1) := by
  obtain ⟨h30, h31, h40, h41, h42, h50, h51, h52, h60, h61, h62, h63, h70, h71, h72, h73⟩ :=
    c_table
  interval_cases n <;> simp [Finset.sum_range_succ, *]

/-- Theorem E of version 3, the column `h(X₂)` of Table 1: for `n = 3, …, 7` the crosscap numbers
`n + 1 + 4 Σ_{k ≥ 1} k c_{2k+1}(n)` of the relative-position surfaces are `4, 5, 6, 23, 120`. -/
@[montpellier "154, 119"]
theorem crosscap_table :
    3 + 1 + 4 * ∑ k ∈ Finset.range 2, k * c 3 (2 * k + 1) = 4 ∧
    4 + 1 + 4 * ∑ k ∈ Finset.range 3, k * c 4 (2 * k + 1) = 5 ∧
    5 + 1 + 4 * ∑ k ∈ Finset.range 3, k * c 5 (2 * k + 1) = 6 ∧
    6 + 1 + 4 * ∑ k ∈ Finset.range 4, k * c 6 (2 * k + 1) = 23 ∧
    7 + 1 + 4 * ∑ k ∈ Finset.range 4, k * c 7 (2 * k + 1) = 120 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h63, -, -, -, h73⟩ := c_table
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [c_eq_zero (n := 3) (j := 3) (by norm_num), c_eq_zero (n := 4) (j := 3) (by norm_num),
    c_eq_zero (n := 4) (j := 5) (by norm_num), c_eq_zero (n := 5) (j := 3) (by norm_num),
    c_eq_zero (n := 5) (j := 5) (by norm_num), c_eq_zero (n := 6) (j := 5) (by norm_num),
    c_eq_zero (n := 6) (j := 7) (by norm_num), c_eq_zero (n := 7) (j := 5) (by norm_num),
    c_eq_zero (n := 7) (j := 7) (by norm_num), h63, h73]
  norm_num

end Grothendieck.Alderliefste2612_00475
