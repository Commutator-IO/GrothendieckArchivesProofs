/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.Powerset
import Grothendieck.Attr

/-!
# Folder 68: games of position (pages 1–12, 23–33, 47)

The two complete « moutures » of the theory of games of position of folder 68
(« Jeux de position »), and the data of the third (p. 47), in the order of the pages.

A game is a set `C` of positions, a relation `R` (`y ∈ R x`: `y` is a successor of `x`), the
terminal positions `C₀ = {x | R x = ∅}`, a set `J` of players with the initiative
`α : C ∖ C₀ → J`, and for each player `j` a set `G₀ j ⊆ C₀` of terminal positions winning for
`j` (pp. 1, 23). A strategy for `j` allows, at each non-terminal position where `j` has the
initiative, a nonempty set of moves (p. 2, p. 23); it is winning for `x` if no partie from `x`
played according to it is infinite and every terminated one ends in `G₀ j` (p. 2; p. 24 says
the same in one sentence); `G j` is the set of positions with a winning strategy.

## Main results

* (pp. 1–2) the levels `C_i`: increasing, `C_i` the positions all of whose parties have at
  most `i` moves (`page1_level`); a circular partie gives an infinite one, and conversely if `C`
  is finite (`page1_circular`); `C = ⋃ C_i` iff there is `ℓ : C → ℕ` decreasing along moves
  (`page2_cor`); then there is no infinite partie, and for finite `C` the converse holds with
  `C = C_{N-1}` (`page2_nb`).
* (pp. 3, 25–28) the fixed-point theorem: for `x ∈ C(j)`, `x ∈ G j ↔ R x ∩ G j ≠ ∅`; for `x`
  non-terminal with the initiative to another player, `x ∈ G j ↔ R x ⊆ G j`; on `C₀`,
  `G j = G₀ j` (`page25`, `page3`, `page2_terminal`), in full generality, by the proof of
  pp. 25–28 (the strategy modified at one point, then the well-ordering argument).
* (pp. 5, 7–8) the Corollary: without infinite parties, for `Γ ⊂ G(j)` stable (`IsStable`, the
  definition ours), the strategy `R(z) ∩ G(j)` on `Γ`, `R(z)` elsewhere, is winning on `Γ`
  (`page7`) and contains every strategy winning on `Γ` (`page8`), whence the largest one
  (`page5_cor`); with infinite parties there may be none (`page5_cor_no_largest`).
* (p. 24) the lemma on maximal parties (`page24_lemma`) and the proposition: no position is
  winning for all players of `J'` when the `G₀ j`, `j ∈ J'`, have empty intersection (`page24`).
* (pp. 9–10, 28–29) a position is not winning for `j` iff it is admissible against `j`, and one
  explicit counter-strategy is admissible for all of them (`page29`, `page9`); for two players
  with disjoint `G₀`, `C = G j ⊔ G j' ⊔ N` (`page29_cor`); without infinite parties and with
  `C₀ = G₀ j ⊔ G₀ j'`, every position is winning for exactly one player (`page11`).
* (p. 11) the coalition game `J(j')` for any number of players (`coalition`): its strategies
  for the coalition are those of `J ∖ {j'}` (`Counter.toCoalition`, `Counter.ofCoalition`,
  inverse up to the positions of `j'`, `coalition_inverse`), and without infinite parties
  acceptable means winning for the coalition (`page11_acceptable_iff`, `page11_coalition`);
  the margin is needed (`page11_coalition_margin`).
* (p. 12) the recursive construction `G_i(j)`: increasing, inside `G j` (`page12`), and
  « ? Th 3 » `⋃ G_i(j) = G j` when `C = ⋃ C_i`, by his induction on `i`
  (`page12_th3`), in particular for `C` finite without infinite parties. Outside the margin:
  `G j` is the least set stable under the operator (`G_subset_of_F_subset`), whence Th 3 for
  every finite `C` (`page12_finite`); without the finiteness, the absence of infinite parties
  is not enough (`page12_no_infinite_not_enough`).
* (pp. 31–33) alternating two-player games: the criterion for an extension `α̂` of `α`
  (`page31`, `page31_unique`), the recursion of winning and losing positions (`page32`), the
  proposition of p. 33 (`page33`), with its closing parenthesis (`page33_union`). The
  corollary of p. 33 fails as written: the pair `(G, P)` itself need not satisfy condition 1)
  at a terminal position (`page33_cor_fails`); with 1) asked only at non-terminal positions it
  holds (`page33_cor`).
* (pp. 30–32) the NB of p. 30: `G*`, `P*` (`Gstar`, `Pstar`), the `G(j)` recovered from them
  and the `G₀(j)`, and `N* = N ∩ (C ∖ C₀)` (`page30_nb`); for an alternating game, `G`, `P`
  against `G*`, `P*`, `N` and the `Ĉ(j)` (`page31_sets`).
* (p. 47) the permutation `ρ` of a circular game is unique (`page47`).

## Implementation notes

The initiative is a map `α : C → J` defined everywhere; only its values on non-terminal
positions are used (the page defines it on `C ∖ C₀`, a restriction added in blue ink on p. 1).
A strategy is a map `C → Set C`, its values at positions where `j` has no initiative being
unused (the NB of p. 24 extends it by `R` there). Finite parties are taken through their end
points, as the reflexive-transitive closure of the move relation; infinite parties are maps
`ℕ → C`. A counter-strategy against `j` (p. 28) is a map with `Σ' x = R x` on `C(j)`.

## Not formalised

The definitions of pp. 1–2, 23–24, 28 and 47 are set up (`Game`, `Game.Strategy`,
`Game.Counter`, …) with nothing to prove beyond the theorems above.

## References

* A. Grothendieck, folder 68, pp. 1–13, 23–33, 47; modernised reading
  `transcripts/68/68.modern.tex`, sections I–III
-/

@[expose] public section

namespace Grothendieck.Folder68Games

open Relation Set

variable {C J : Type*}

/-! ## General facts on parties -/

/-- Dependent choice: if every point satisfying `P` has an `M`-successor satisfying `P`, there
is an infinite `M`-chain from any point satisfying `P`. -/
theorem exists_seq {M : C → C → Prop} {P : C → Prop} {x : C} (hx : P x)
    (h : ∀ y, P y → ∃ z, M y z ∧ P z) : ∃ f : ℕ → C, f 0 = x ∧ ∀ n, M (f n) (f (n + 1)) := by
  choose g hg using h
  let f : ℕ → {y // P y} := fun n =>
    Nat.rec ⟨x, hx⟩ (fun _ y => ⟨g y.val y.property, (hg y.val y.property).2⟩) n
  exact ⟨fun n => (f n).val, rfl, fun n => (hg (f n).val (f n).property).1⟩

theorem inf_cons {M : C → C → Prop} {a b : C} (hab : M a b)
    (h : ∃ f : ℕ → C, f 0 = b ∧ ∀ n, M (f n) (f (n + 1))) :
    ∃ f : ℕ → C, f 0 = a ∧ ∀ n, M (f n) (f (n + 1)) := by
  obtain ⟨f, hf0, hf⟩ := h
  refine ⟨fun n => Nat.casesOn n a fun m => f m, rfl, fun n => ?_⟩
  cases n with
  | zero => change M a (f 0); rw [hf0]; exact hab
  | succ m => exact hf m

theorem inf_of_reach {M : C → C → Prop} {x y : C} (h : ReflTransGen M x y)
    (hy : ∃ f : ℕ → C, f 0 = y ∧ ∀ n, M (f n) (f (n + 1))) :
    ∃ f : ℕ → C, f 0 = x ∧ ∀ n, M (f n) (f (n + 1)) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact hy
  | head hab _ ih => exact inf_cons hab ih

/-- In a set with an element `c` such that every element is `c` or `d`, two elements
different from a third are equal. -/
theorem two_eq {j j' : J} (hJ : ∀ k, k = j ∨ k = j') {a b c : J} (ha : a ≠ c) (hb : b ≠ c) :
    a = b := by
  rcases hJ a with rfl | rfl <;> rcases hJ b with rfl | rfl <;> rcases hJ c with rfl | rfl <;>
    first | rfl | exact absurd rfl ha | exact absurd rfl hb

/-! ## The data (pages 1, 23) -/

/-- **Pages 1, 23.** A game of position: positions `C`, the relation `R` (`y ∈ R x`: `y` is a
successor of `x`), the initiative `α` (only its values on non-terminal positions matter: the
page defines it on `C ∖ C₀`), and for each player `j` the terminal positions `G₀ j ⊆ C₀`
winning for `j`. -/
@[montpellier "68, 1, 23"]
structure Game (C J : Type*) where
  /-- The successors of a position. -/
  R : C → Set C
  /-- The player who has the initiative. -/
  α : C → J
  /-- The terminal positions winning for a player. -/
  G₀ : J → Set C
  G₀_sub : ∀ j, G₀ j ⊆ {x | R x = ∅}

namespace Game

variable (Γ : Game C J)

/-- `C(j)`: the non-terminal positions where `j` has the initiative. -/
def own (j : J) : Set C := {x | (Γ.R x).Nonempty ∧ Γ.α x = j}

/-- `C̄(j)`: the non-terminal positions where another player has the initiative. This is the
`C̄(j) = (C ∖ C₀) ∖ C(j)` of p. 23; that of p. 2, `C ∖ C(j)`, contains `C₀`. -/
def opp (j : J) : Set C := {x | (Γ.R x).Nonempty ∧ Γ.α x ≠ j}

/-- **Pages 2, 23–24.** A strategy for `j`: at each position of `C(j)`, a nonempty set of
allowed moves (its values elsewhere are unused). -/
@[montpellier "68, 2, 23–24"]
structure Strategy (Γ : Game C J) (j : J) where
  /-- The allowed moves. -/
  S : C → Set C
  sub : ∀ x, S x ⊆ Γ.R x
  nonempty : ∀ x ∈ Γ.own j, (S x).Nonempty

/-- The strategy allowing every move. -/
def Strategy.full (j : J) : Γ.Strategy j := ⟨Γ.R, fun _ => subset_rfl, fun _ hx => hx.1⟩

/-- A move `x → y` of a partie compatible with the strategy `σ` (p. 2). -/
def Move {j : J} (σ : Γ.Strategy j) (x y : C) : Prop :=
  y ∈ Γ.R x ∧ (Γ.α x = j → y ∈ σ.S x)

/-- **Pages 2, 24.** `σ` is winning for `x`: no infinite partie from `x` compatible with `σ`,
and every terminated one ends in `G₀ j`. -/
@[montpellier "68, 2, 24"]
def Wins {j : J} (σ : Γ.Strategy j) (x : C) : Prop :=
  (¬ ∃ f : ℕ → C, f 0 = x ∧ ∀ n, Γ.Move σ (f n) (f (n + 1))) ∧
    ∀ y, ReflTransGen (Γ.Move σ) x y → Γ.R y = ∅ → y ∈ Γ.G₀ j

/-- **Pages 2, 24.** `G(j)`: the positions winning for `j`. -/
@[montpellier "68, 2, 24"]
def G (j : J) : Set C := {x | ∃ σ : Γ.Strategy j, Γ.Wins σ x}

/-- No infinite partie in `C`. -/
def NoInfinite : Prop := ¬ ∃ f : ℕ → C, ∀ n, f (n + 1) ∈ Γ.R (f n)

/-! ## Pages 1–2: the levels `C_i` -/

/-- **Page 1.** `C₀` the terminal positions, `C_i = {x | R x ⊆ C_{i-1}}`. -/
@[montpellier "68, 1"]
def level : ℕ → Set C
  | 0 => {x | Γ.R x = ∅}
  | i + 1 => {x | Γ.R x ⊆ level i}

/-- A partie with `n` moves from `x`. -/
def HasPartie (x : C) (n : ℕ) : Prop :=
  ∃ f : ℕ → C, f 0 = x ∧ ∀ k < n, f (k + 1) ∈ Γ.R (f k)

theorem level_mono (i : ℕ) : Γ.level i ⊆ Γ.level (i + 1) := by
  induction i with
  | zero => intro x hx; change Γ.R x ⊆ _; rw [show Γ.R x = ∅ from hx]; exact empty_subset _
  | succ i ih => intro x hx; exact (show Γ.R x ⊆ Γ.level i from hx).trans ih

/-- **Page 1.** The sequence `(C_i)` is increasing, and `C_i` is the set of positions all of
whose parties have at most `i` moves. -/
@[montpellier "68, 1"]
theorem page1_level : Monotone Γ.level ∧
    ∀ i x, x ∈ Γ.level i ↔ ∀ n, Γ.HasPartie x n → n ≤ i := by
  refine ⟨monotone_nat_of_le_succ Γ.level_mono, fun i => ?_⟩
  induction i with
  | zero =>
    intro x
    constructor
    · rintro hx (_ | n) ⟨f, hf0, hf⟩
      · exact le_rfl
      · have := hf 0 (Nat.succ_pos n); rw [hf0, show Γ.R x = ∅ from hx] at this
        exact this.elim
    · intro h
      change Γ.R x = ∅
      refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
      have := h 1 ⟨fun k => Nat.casesOn k x fun _ => y, rfl, fun k hk => ?_⟩
      · exact absurd this (by omega)
      · obtain rfl : k = 0 := by omega
        exact hy
  | succ i ih =>
    intro x
    constructor
    · rintro hx (_ | n) ⟨f, hf0, hf⟩
      · exact Nat.zero_le _
      · have h1 : f 1 ∈ Γ.R x := by have := hf 0 (by omega); rwa [hf0] at this
        have := (ih (f 1)).1 (hx h1) n ⟨fun k => f (k + 1), rfl, fun k hk => hf (k + 1) (by omega)⟩
        omega
    · intro h y hy
      refine (ih y).2 fun n ⟨g, hg0, hg⟩ => ?_
      have := h (n + 1) ⟨fun k => Nat.casesOn k x fun m => g m, rfl, fun k hk => ?_⟩
      · omega
      · cases k with
        | zero => change g 0 ∈ Γ.R x; rw [hg0]; exact hy
        | succ m => exact hg m (by omega)

/-- **Page 1.** If there is a circular partie, there is an infinite partie; the converse holds
if `C` is finite. -/
@[montpellier "68, 1"]
theorem page1_circular :
    ((∃ x n, 1 ≤ n ∧ ∃ f : ℕ → C, f 0 = x ∧ f n = x ∧ ∀ k < n, f (k + 1) ∈ Γ.R (f k)) →
      ∃ f : ℕ → C, ∀ n, f (n + 1) ∈ Γ.R (f n)) ∧
    ([Finite C] → (∃ f : ℕ → C, ∀ n, f (n + 1) ∈ Γ.R (f n)) →
      ∃ x n, 1 ≤ n ∧ ∃ f : ℕ → C, f 0 = x ∧ f n = x ∧ ∀ k < n, f (k + 1) ∈ Γ.R (f k)) := by
  refine ⟨fun ⟨x, n, hn, f, hf0, hfn, hf⟩ => ?_, fun ⟨f, hf⟩ => ?_⟩
  · obtain ⟨g, -, hg⟩ := exists_seq (M := fun a b => b ∈ Γ.R a)
      (P := fun y => ∃ m < n, y = f m) ⟨0, hn, rfl⟩ fun y ⟨m, hm, hy⟩ => by
        subst hy
        by_cases h : m + 1 < n
        · exact ⟨f (m + 1), hf m hm, m + 1, h, rfl⟩
        · refine ⟨f 0, ?_, 0, hn, rfl⟩
          have := hf m hm; rwa [show m + 1 = n by omega, hfn, ← hf0] at this
    exact ⟨g, hg⟩
  · obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨f a, b - a, by omega, fun k => f (a + k), rfl, by
        change f (a + (b - a)) = f a; rw [Nat.add_sub_cancel' h.le]; exact he.symm,
        fun k _ => hf (a + k)⟩
    · exact ⟨f b, a - b, by omega, fun k => f (b + k), rfl, by
        change f (b + (a - b)) = f b; rw [Nat.add_sub_cancel' h.le]; exact he,
        fun k _ => hf (b + k)⟩

/-- **Page 2, Cor.** `C = ⋃ C_i` if and only if there is `ℓ : C → ℕ` with `ℓ y < ℓ x` for
`y ∈ R x`; then `x ∈ C_{ℓ x}`. The page glosses a) as « l'une des longueurs des parties
partant de `x` est finie »; what is equivalent to `C = C_∞` is that they be bounded, as the
corollary of p. 1 says. -/
@[montpellier "68, 2"]
theorem page2_cor : ((∀ x, ∃ i, x ∈ Γ.level i) ↔ ∃ ℓ : C → ℕ, ∀ x, ∀ y ∈ Γ.R x, ℓ y < ℓ x) ∧
    ∀ ℓ : C → ℕ, (∀ x, ∀ y ∈ Γ.R x, ℓ y < ℓ x) → ∀ x, x ∈ Γ.level (ℓ x) := by
  have key : ∀ ℓ : C → ℕ, (∀ x, ∀ y ∈ Γ.R x, ℓ y < ℓ x) → ∀ x, x ∈ Γ.level (ℓ x) := by
    intro ℓ hℓ
    suffices ∀ n x, ℓ x ≤ n → x ∈ Γ.level n from fun x => this _ x le_rfl
    intro n
    induction n with
    | zero =>
      intro x hx
      exact eq_empty_iff_forall_notMem.2 fun y hy => by have := hℓ x y hy; omega
    | succ n ih => intro x hx y hy; exact ih y (by have := hℓ x y hy; omega)
  refine ⟨⟨fun h => ?_, fun ⟨ℓ, hℓ⟩ x => ⟨ℓ x, key ℓ hℓ x⟩⟩, key⟩
  classical
  refine ⟨fun x => Nat.find (h x), fun x y hy => ?_⟩
  change Nat.find (h y) < Nat.find (h x)
  have hx := Nat.find_spec (h x)
  obtain h0 | ⟨m, hm⟩ : Nat.find (h x) = 0 ∨ ∃ m, Nat.find (h x) = m + 1 :=
    (Nat.eq_zero_or_eq_succ_pred _).imp id fun h => ⟨_, h⟩
  · rw [h0] at hx
    rw [show Γ.R x = ∅ from hx] at hy
    exact hy.elim
  · rw [hm] at hx ⊢
    exact Nat.lt_succ_of_le (Nat.find_min' (h y) (hx hy))

/-- **Page 2, NB.** These conditions imply that there is no infinite partie; if `C` is finite,
of cardinal `N`, the converse holds and `C = C_{N-1}`. -/
@[montpellier "68, 2"]
theorem page2_nb : ((∀ x, ∃ i, x ∈ Γ.level i) → Γ.NoInfinite) ∧
    ∀ [Fintype C], Γ.NoInfinite → ∀ x, x ∈ Γ.level (Fintype.card C - 1) := by
  refine ⟨fun h ⟨f, hf⟩ => ?_, fun hno x => ?_⟩
  · obtain ⟨ℓ, hℓ⟩ := Γ.page2_cor.1.1 h
    have : ∀ n, ℓ (f n) + n ≤ ℓ (f 0) := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih => have := hℓ _ _ (hf n); omega
    have := this (ℓ (f 0) + 1); omega
  · have hN : 0 < Fintype.card C := Fintype.card_pos_iff.2 ⟨x⟩
    refine ((Γ.page1_level).2 _ x).2 fun n ⟨f, hf0, hf⟩ => ?_
    by_contra hn
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card C + 1) => f i) (by simp)
    have key : ∀ {a b : ℕ}, a < b → b ≤ Fintype.card C → f a = f b → False := by
      intro a b hab hb he
      apply hno
      obtain ⟨g, -, hg⟩ := exists_seq (M := fun a b => b ∈ Γ.R a)
        (P := fun y => ∃ m, a ≤ m ∧ m < b ∧ y = f m) ⟨a, le_rfl, hab, rfl⟩
        fun y ⟨m, hm, hmb, hy⟩ => by
          subst hy
          have hR := hf m (by omega)
          by_cases h : m + 1 < b
          · exact ⟨f (m + 1), hR, m + 1, by omega, h, rfl⟩
          · refine ⟨f a, ?_, a, le_rfl, hab, rfl⟩
            rwa [show m + 1 = b by omega, ← he] at hR
      exact ⟨g, hg⟩
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hab) with h | h
    · exact key h (by omega) he
    · exact key h (by omega) he.symm

/-! ## Pages 2–6, 24–28: the fixed-point theorem -/

variable {Γ}

/-- **Page 25, Proposition** (and the Lemma of p. 3). If `σ` is winning for `x`, every position
of a partie from `x` played according to `σ` is winning for `σ`. -/
@[montpellier "68, 3, 25"]
theorem Wins.of_reach {j : J} {σ : Γ.Strategy j} {x y : C} (hx : Γ.Wins σ x)
    (h : ReflTransGen (Γ.Move σ) x y) : Γ.Wins σ y :=
  ⟨fun hy => hx.1 (inf_of_reach h hy), fun z hz => hx.2 z (h.trans hz)⟩

theorem reach_of_terminal {M : C → C → Prop} {x y : C} (hM : ∀ z, ¬ M x z)
    (h : ReflTransGen M x y) : y = x := by
  rcases h.cases_head with h | ⟨c, hc, -⟩
  · exact h.symm
  · exact (hM c hc).elim

theorem mem_G_terminal {j : J} {x : C} (hx : Γ.R x = ∅) : x ∈ Γ.G j ↔ x ∈ Γ.G₀ j := by
  have hM : ∀ (σ : Γ.Strategy j) z, ¬ Γ.Move σ x z := fun σ z h => by
    have := h.1; rw [hx] at this; exact this
  refine ⟨fun ⟨σ, hσ⟩ => hσ.2 x ReflTransGen.refl hx, fun h0 => ⟨Strategy.full Γ j, ?_, ?_⟩⟩
  · rintro ⟨f, hf0, hf⟩
    exact hM _ (f 1) (hf0 ▸ hf 0)
  · intro y hy _
    rw [reach_of_terminal (hM _) hy]
    exact h0

theorem G₀_subset_G (j : J) : Γ.G₀ j ⊆ Γ.G j := fun _ hx =>
  (mem_G_terminal (Γ.G₀_sub j hx)).2 hx

/-- **Pages 2, 24, NB.** `G(j) ∩ C₀ = G₀(j)`. -/
@[montpellier "68, 2, 24"]
theorem page2_terminal (j : J) : Γ.G j ∩ {x | Γ.R x = ∅} = Γ.G₀ j := by
  ext x
  exact ⟨fun ⟨h, hx⟩ => (mem_G_terminal hx).1 h,
    fun h => ⟨G₀_subset_G j h, Γ.G₀_sub j h⟩⟩

theorem mem_G_own {j : J} {x : C} (hx : x ∈ Γ.own j) :
    x ∈ Γ.G j ↔ (Γ.R x ∩ Γ.G j).Nonempty := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨y, hy⟩ := σ.nonempty x hx
    have hm : Γ.Move σ x y := ⟨σ.sub x hy, fun _ => hy⟩
    exact ⟨y, σ.sub x hy, σ, hσ.of_reach (ReflTransGen.single hm)⟩
  · rintro ⟨y, hyR, σ₁, h₁⟩
    by_cases hx₁ : Γ.Wins σ₁ x
    · exact ⟨σ₁, hx₁⟩
    classical
    -- p. 25: `Σ₀(x₀) = {x₁}`, `Σ₀ = Σ₁` elsewhere
    let σ₀ : Γ.Strategy j :=
      { S := fun z => if z = x then {y} else σ₁.S z
        sub := fun z => by
          by_cases hz : z = x
          · rw [ite_eq_left hz, hz]; exact singleton_subset_iff.2 hyR
          · rw [ite_eq_right hz]; exact σ₁.sub z
        nonempty := fun z hz => by
          by_cases h : z = x
          · rw [ite_eq_left h]; exact singleton_nonempty y
          · rw [ite_eq_right h]; exact σ₁.nonempty z hz }
    have hS : ∀ z, σ₀.S z = if z = x then {y} else σ₁.S z := fun _ => rfl
    -- p. 26: a `Σ₁`-partie from `x₁` never comes back to `x₀`
    have hne : ∀ z, ReflTransGen (Γ.Move σ₁) y z → z ≠ x := fun z hz hzx =>
      hx₁ (hzx ▸ h₁.of_reach hz)
    have hconv : ∀ z w, z ≠ x → Γ.Move σ₀ z w → Γ.Move σ₁ z w := fun z w hz h =>
      ⟨h.1, fun ha => by have := h.2 ha; rwa [hS, ite_eq_right hz] at this⟩
    have hreach : ∀ z, ReflTransGen (Γ.Move σ₀) y z → ReflTransGen (Γ.Move σ₁) y z := by
      intro z hz
      induction hz with
      | refl => exact ReflTransGen.refl
      | tail _ hbc ih => exact ih.tail (hconv _ _ (hne _ ih) hbc)
    have hfirst : ∀ z, Γ.Move σ₀ x z → z = y := fun z h => by
      have := h.2 hx.2; rwa [hS, ite_eq_left rfl] at this
    refine ⟨σ₀, ?_, ?_⟩
    · rintro ⟨f, hf0, hf⟩
      have h1 : f 1 = y := hfirst _ (hf0 ▸ hf 0)
      have hr : ∀ n, ReflTransGen (Γ.Move σ₁) y (f (n + 1)) := by
        intro n
        induction n with
        | zero => rw [h1]
        | succ n ih => exact ih.tail (hconv _ _ (hne _ ih) (hf (n + 1)))
      exact h₁.1 ⟨fun n => f (n + 1), h1, fun n => hconv _ _ (hne _ (hr n)) (hf (n + 1))⟩
    · intro z hz hzt
      rcases hz.cases_head with h | ⟨c, hc, hcz⟩
      · subst h
        exact absurd hzt (ne_empty_iff_nonempty.2 hx.1)
      · rw [hfirst c hc] at hcz
        exact h₁.2 z (hreach z hcz) hzt

theorem mem_G_opp {j : J} {x₀ : C} (hx : x₀ ∈ Γ.opp j) : x₀ ∈ Γ.G j ↔ Γ.R x₀ ⊆ Γ.G j := by
  constructor
  · rintro ⟨σ, hσ⟩ y hy
    exact ⟨σ, hσ.of_reach (ReflTransGen.single ⟨hy, fun h => absurd h hx.2⟩)⟩
  intro hR
  classical
  -- p. 26: a winning strategy `Σ_{x₁}` for each `x₁ ∈ R(x₀)`
  have hT : ∀ y, ∃ τ : Γ.Strategy j, y ∈ Γ.G j → Γ.Wins τ y := fun y => by
    by_cases hy : y ∈ Γ.G j
    · obtain ⟨τ, hτ⟩ := hy; exact ⟨τ, fun _ => hτ⟩
    · exact ⟨Strategy.full Γ j, fun h => absurd h hy⟩
  choose T hT using hT
  -- and a well-ordering of `R(x₀)` (here of `C`)
  let r := @WellOrderingRel C
  have wf : WellFounded r := WellOrderingRel.isWellOrder.wf
  -- p. 26: `E(x)`, p. 27: `C'`, `ε`, `Σ₀`
  let E : C → Set C := fun x => {y | y ∈ Γ.R x₀ ∧ ReflTransGen (Γ.Move (T y)) y x}
  let ε : C → C := fun x => if h : (E x).Nonempty then wf.min (E x) h else x₀
  have hεmem : ∀ x, (E x).Nonempty → ε x ∈ E x := fun x h => by
    simp only [ε, dite_eq_left h]; exact wf.min_mem _ h
  have hεle : ∀ x y, y ∈ E x → ¬ r y (ε x) := fun x y hy => by
    simp only [ε, dite_eq_left (show (E x).Nonempty from ⟨y, hy⟩)]; exact wf.not_lt_min _ hy
  let σ₀ : Γ.Strategy j :=
    { S := fun x => if (E x).Nonempty then (T (ε x)).S x else Γ.R x
      sub := fun x => by
        by_cases h : (E x).Nonempty
        · rw [ite_eq_left h]; exact (T _).sub x
        · rw [ite_eq_right h]
      nonempty := fun x hx => by
        by_cases h : (E x).Nonempty
        · rw [ite_eq_left h]; exact (T _).nonempty x hx
        · rw [ite_eq_right h]; exact hx.1 }
  -- the lemma of p. 27
  have L1 : ∀ x, (E x).Nonempty → Γ.Wins (T (ε x)) x := fun x h =>
    (hT _ (hR (hεmem x h).1)).of_reach (hεmem x h).2
  have L2 : ∀ x w, (E x).Nonempty → Γ.Move σ₀ x w → Γ.Move (T (ε x)) x w ∧ ε x ∈ E w := by
    intro x w h hm
    have hm' : Γ.Move (T (ε x)) x w :=
      ⟨hm.1, fun ha => by have := hm.2 ha; rwa [show σ₀.S x = _ from ite_eq_left h] at this⟩
    exact ⟨hm', (hεmem x h).1, (hεmem x h).2.tail hm'⟩
  have hreach : ∀ y ∈ Γ.R x₀, ∀ z, ReflTransGen (Γ.Move σ₀) y z → (E z).Nonempty := by
    intro y hy z hz
    induction hz with
    | refl => exact ⟨y, hy, ReflTransGen.refl⟩
    | tail _ hbc ih => exact ⟨_, (L2 _ _ ih hbc).2⟩
  have hfirst : ∀ z, Γ.Move σ₀ x₀ z → z ∈ Γ.R x₀ := fun z h => h.1
  refine ⟨σ₀, ?_, ?_⟩
  · -- p. 28: the `ε(xᵢ)` decrease, hence are stationary, and the tail is a `Σ_ξ`-partie
    rintro ⟨f, hf0, hf⟩
    have h1 : f 1 ∈ Γ.R x₀ := hfirst _ (hf0 ▸ hf 0)
    have hE : ∀ n, (E (f (n + 1))).Nonempty := fun n => by
      refine hreach _ h1 _ ?_
      induction n with
      | zero => exact ReflTransGen.refl
      | succ n ih => exact ih.tail (hf (n + 1))
    let V : Set C := range fun n => ε (f (n + 1))
    have hV : V.Nonempty := ⟨_, 0, rfl⟩
    obtain ⟨n, hn⟩ := wf.min_mem V hV
    have hdec : ∀ m, ¬ r (ε (f (m + 1))) (ε (f (m + 2))) := fun m =>
      hεle _ _ (L2 _ _ (hE m) (hf (m + 1))).2
    have hst : ∀ k, ε (f (n + k + 1)) = wf.min V hV := by
      intro k
      induction k with
      | zero => exact hn
      | succ k ih =>
        have a := hdec (n + k)
        have b := wf.not_lt_min V (x := ε (f (n + (k + 1) + 1))) ⟨n + (k + 1), rfl⟩
        rw [ih] at a
        rcases trichotomous_of r (ε (f (n + (k + 1) + 1))) (wf.min V hV) with h | h | h
        · exact absurd h b
        · exact h
        · exact absurd h a
    have hw := L1 _ (hE n)
    rw [hst 0] at hw
    refine hw.1 ⟨fun k => f (n + k + 1), rfl, fun k => ?_⟩
    have := (L2 _ _ (hE (n + k)) (hf (n + k + 1))).1
    rwa [hst k] at this
  · intro z hz hzt
    rcases hz.cases_head with h | ⟨c, hc, hcz⟩
    · subst h; exact absurd hzt (ne_empty_iff_nonempty.2 hx.1)
    · have hE := hreach c (hfirst c hc) z hcz
      exact (L1 z hE).2 z ReflTransGen.refl hzt

/-- **Page 25, Theorem** (its proof pp. 25–28). For `x ∈ C(j)`, `x ∈ G(j)` iff
`R(x) ∩ G(j) ≠ ∅`; for `x ∈ C̄(j)`, `x ∈ G(j)` iff `R(x) ⊆ G(j)`; and `G(j) ∩ C₀ = G₀(j)`.
No hypothesis: the proof of a) `⊃` modifies a winning strategy at one point, that of b) `⊃`
combines winning strategies `Σ_{x₁}` through a well-ordering, as on the pages (the decreasing
sequence `ε(xᵢ)` of p. 28 is made stationary at its least value). -/
@[montpellier "68, 25"]
theorem page25 (j : J) :
    (∀ x ∈ Γ.own j, x ∈ Γ.G j ↔ (Γ.R x ∩ Γ.G j).Nonempty) ∧
      (∀ x ∈ Γ.opp j, x ∈ Γ.G j ↔ Γ.R x ⊆ Γ.G j) ∧
        ∀ x, Γ.R x = ∅ → (x ∈ Γ.G j ↔ x ∈ Γ.G₀ j) :=
  ⟨fun _ hx => mem_G_own hx, fun _ hx => mem_G_opp hx, fun _ hx => mem_G_terminal hx⟩

/-- **Page 3, Theorem 1.** 1°) `(C(j) ∖ C₀) ∩ G(j) = {x ∈ C(j) | R(x) ∩ G(j) ≠ ∅}`;
2°) `(C̄(j) ∖ C̄₀(j)) ∩ G(j) = {x ∈ C̄(j) | R(x) ⊆ G(j)}`. On p. 2, `C̄(j) = C ∖ C(j)` contains
`C₀`, and the clause on `R(x) = ∅` of the right side of 2° is struck: as written, the right
side contains every terminal position, which the left side excludes. The `∖ C̄₀(j)` of the left
side shows that the non-terminal positions are meant; both sides are read on them here
(`opp j`, the `C̄(j)` of p. 23), a slip not counted false. The margin restricts the theorem to
the case without infinite parties, under which the proof of 2°, `⇐`, of p. 5 holds; it is true
without it, by the proof of pp. 25–28 (`page25`). -/
@[montpellier "68, 3"]
theorem page3 (j : J) :
    Γ.own j ∩ Γ.G j = {x | x ∈ Γ.own j ∧ (Γ.R x ∩ Γ.G j).Nonempty} ∧
      Γ.opp j ∩ Γ.G j = {x | x ∈ Γ.opp j ∧ Γ.R x ⊆ Γ.G j} := by
  constructor <;> ext x
  · exact ⟨fun ⟨hx, h⟩ => ⟨hx, (mem_G_own hx).1 h⟩, fun ⟨hx, h⟩ => ⟨hx, (mem_G_own hx).2 h⟩⟩
  · exact ⟨fun ⟨hx, h⟩ => ⟨hx, (mem_G_opp hx).1 h⟩, fun ⟨hx, h⟩ => ⟨hx, (mem_G_opp hx).2 h⟩⟩

/-! ## Pages 5, 7–8: the largest winning strategy -/

variable (Γ) in
/-- **Page 5, Corollary**, « `Γ ⊂ G(j)` stable ». The word is of uncertain reading and is not
defined on the page; this definition is read in the struck conditions of p. 7 (positions
reached from `Γ` inside `G(j)`): `A ⊆ G(j)`, `R(z) ∩ G(j) ⊆ A` for `z ∈ A ∩ C(j)`, and
`R(z) ⊆ A` for `z ∈ A ∩ C̄(j)`. -/
@[montpellier "68, 5"]
def IsStable (j : J) (A : Set C) : Prop :=
  A ⊆ Γ.G j ∧ (∀ z ∈ A, z ∈ Γ.own j → Γ.R z ∩ Γ.G j ⊆ A) ∧ ∀ z ∈ A, z ∈ Γ.opp j → Γ.R z ⊆ A

/-- `G(j)` itself is stable (by Theorem 1). -/
theorem isStable_G (j : J) : Γ.IsStable j (Γ.G j) :=
  ⟨subset_rfl, fun _ _ _ => inter_subset_right, fun _ hz ho => (mem_G_opp ho).1 hz⟩

open scoped Classical in
variable (Γ) in
/-- **Page 7.** The strategy `Σ(z) = R(z) ∩ G(j)` for `z ∈ Γ`, `Σ(z) = R(z)` otherwise (taken
as `R(z)` also at the points of `A` outside `G(j)`, which a stable `A` does not have). -/
@[montpellier "68, 7"]
noncomputable def largest (j : J) (A : Set C) : Γ.Strategy j where
  S z := if z ∈ A ∧ z ∈ Γ.G j then Γ.R z ∩ Γ.G j else Γ.R z
  sub z := by
    by_cases h : z ∈ A ∧ z ∈ Γ.G j
    · rw [ite_eq_left h]; exact inter_subset_left
    · rw [ite_eq_right h]
  nonempty z hz := by
    by_cases h : z ∈ A ∧ z ∈ Γ.G j
    · rw [ite_eq_left h]; exact (mem_G_own hz).1 h.2
    · rw [ite_eq_right h]; exact hz.1

open scoped Classical in
/-- **Page 7.** Without infinite parties, the strategy `Σ` of p. 7 is winning for every
position of a stable `A`. The page proves only that terminated parties end in `G₀(j)`; the
finiteness of parties, not written there, is the margin hypothesis of Theorem 1 (p. 3), and it
is needed (`page5_cor_no_largest`). -/
@[montpellier "68, 7"]
theorem page7 (hno : Γ.NoInfinite) {j : J} {A : Set C} (hA : Γ.IsStable j A) :
    ∀ x ∈ A, Γ.Wins (Γ.largest j A) x := by
  intro x hx
  refine ⟨fun ⟨f, _, hf⟩ => hno ⟨f, fun n => (hf n).1⟩, fun y hy hyt => ?_⟩
  have key : ∀ z, ReflTransGen (Γ.Move (Γ.largest j A)) x z → z ∈ A := by
    intro z hz
    induction hz with
    | refl => exact hx
    | @tail b c _ hbc ih =>
      have hb : (Γ.R b).Nonempty := ⟨c, hbc.1⟩
      by_cases hα : Γ.α b = j
      · have hc := hbc.2 hα
        change c ∈ (if b ∈ A ∧ b ∈ Γ.G j then Γ.R b ∩ Γ.G j else Γ.R b) at hc
        rw [ite_eq_left ⟨ih, hA.1 ih⟩] at hc
        exact hA.2.1 b ih ⟨hb, hα⟩ hc
      · exact hA.2.2 b ih ⟨hb, hα⟩ hbc.1
  exact (mem_G_terminal hyt).1 (hA.1 (key y hy))

open scoped Classical in
/-- **Page 8.** Every strategy `Σ'` winning for all the positions of `A` is contained in the
strategy `Σ` of p. 7, by the lemma after the proposition (`Wins.of_reach`). The page's
`Γ ⊂ G(j)` is not used. -/
@[montpellier "68, 8"]
theorem page8 {j : J} {A : Set C} (σ' : Γ.Strategy j)
    (h : ∀ x ∈ A, Γ.Wins σ' x) (z : C) : σ'.S z ⊆ (Γ.largest j A).S z := by
  intro y hy
  change y ∈ (if z ∈ A ∧ z ∈ Γ.G j then Γ.R z ∩ Γ.G j else Γ.R z)
  by_cases hz : z ∈ A ∧ z ∈ Γ.G j
  · rw [ite_eq_left hz]
    exact ⟨σ'.sub z hy, σ', (h z hz.1).of_reach (ReflTransGen.single ⟨σ'.sub z hy, fun _ => hy⟩)⟩
  · rw [ite_eq_right hz]; exact σ'.sub z hy

/-- **Page 5, Corollary.** Without infinite parties, for `A ⊆ G(j)` stable: a) there is a
strategy winning for every `x ∈ A`; b) among these there is a largest one (pp. 7–8). -/
@[montpellier "68, 5"]
theorem page5_cor (hno : Γ.NoInfinite) {j : J} {A : Set C} (hA : Γ.IsStable j A) :
    ∃ σ : Γ.Strategy j, (∀ x ∈ A, Γ.Wins σ x) ∧
      ∀ σ' : Γ.Strategy j, (∀ x ∈ A, Γ.Wins σ' x) → ∀ z, σ'.S z ⊆ σ.S z :=
  ⟨Γ.largest j A, page7 hno hA, fun σ' h => page8 σ' h⟩

/-- If a map `ℓ` decreases along the moves allowed by `σ` and every terminal position is in
`G₀(j)`, then `σ` is winning everywhere. -/
theorem wins_of_rank {j : J} (σ : Γ.Strategy j) (ℓ : C → ℕ)
    (hℓ : ∀ y z, Γ.Move σ y z → ℓ z < ℓ y) (ht : ∀ y, Γ.R y = ∅ → y ∈ Γ.G₀ j) (x : C) :
    Γ.Wins σ x := by
  refine ⟨fun ⟨f, _, hf⟩ => ?_, fun y _ hy => ht y hy⟩
  have : ∀ n, ℓ (f n) + n ≤ ℓ (f 0) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := hℓ _ _ (hf n); omega
  have := this (ℓ (f 0) + 1)
  omega

/-- The successors of the counterexample of p. 5: `0 → {1, 2}`, `1 → {0, 2}`, `2` terminal. -/
def R5 : Fin 3 → Set (Fin 3)
  | 0 => {1, 2}
  | 1 => {0, 2}
  | 2 => ∅

/-- The counterexample of p. 5: one player, who wins at the terminal position `2`. -/
def ex5 : Game (Fin 3) Unit where
  R := R5
  α := fun _ => ()
  G₀ := fun _ => {2}
  G₀_sub := by rintro - x rfl; rfl

/-- A strategy of `ex5`, given by its values at `0` and `1`. -/
def ex5S (s0 s1 : Set (Fin 3)) (h0 : s0 ⊆ R5 0) (h1 : s1 ⊆ R5 1) (n0 : s0.Nonempty)
    (n1 : s1.Nonempty) : ex5.Strategy () where
  S := fun | 0 => s0 | 1 => s1 | 2 => ∅
  sub := fun | 0 => h0 | 1 => h1 | 2 => empty_subset _
  nonempty := fun
    | 0, _ => n0
    | 1, _ => n1
    | 2, h => absurd h.1 (not_nonempty_empty)

theorem ex5_terminal : ∀ y : Fin 3, ex5.R y = ∅ → y ∈ ex5.G₀ () := by
  intro y hy
  match y, hy with
  | 0, hy =>
    have h : (1 : Fin 3) ∈ ex5.R 0 := Or.inl rfl
    rw [hy] at h; exact absurd h (notMem_empty _)
  | 1, hy =>
    have h : (0 : Fin 3) ∈ ex5.R 1 := Or.inl rfl
    rw [hy] at h; exact absurd h (notMem_empty _)
  | 2, _ => rfl

/-- **Page 5, Corollary b), with infinite parties.** Without the margin hypothesis of
Theorem 1, there may be no largest strategy among those winning on a stable set: here `G(j)`
itself, with the strategies `(Σ(0), Σ(1)) = ({1, 2}, {2})` and `({2}, {0, 2})`, both winning
everywhere; one containing both allows the loop `0, 1, 0, …`. Not counted false: the corollary
follows Theorem 1, whose margin excludes infinite parties. -/
@[montpellier "68, 5"]
theorem page5_cor_no_largest :
    ∃ Γ : Game (Fin 3) Unit, Γ.IsStable () (Γ.G ()) ∧ ¬ ∃ σ : Γ.Strategy (),
      (∀ x ∈ Γ.G (), Γ.Wins σ x) ∧
        ∀ σ' : Γ.Strategy (), (∀ x ∈ Γ.G (), Γ.Wins σ' x) → ∀ z, σ'.S z ⊆ σ.S z := by
  refine ⟨ex5, isStable_G (), fun ⟨σ, hσ, hmax⟩ => ?_⟩
  let σ₁ := ex5S {1, 2} {2} subset_rfl (by rintro x rfl; exact Or.inr rfl)
    (insert_nonempty _ _) (singleton_nonempty _)
  let σ₂ := ex5S {2} {0, 2} (by rintro x rfl; exact Or.inr rfl) subset_rfl
    (singleton_nonempty _) (insert_nonempty _ _)
  have w₁ : ∀ x, ex5.Wins σ₁ x := wins_of_rank σ₁ (fun | 0 => 2 | 1 => 1 | 2 => 0)
    (fun y z h => by
      match y, z, h with
      | 0, 1, _ => decide
      | 0, 2, _ => decide
      | 1, 2, _ => decide
      | 0, 0, h => exact absurd (show (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) from h.1) (by simp)
      | 1, 0, h => exact absurd (show (0 : Fin 3) ∈ ({2} : Set (Fin 3)) from h.2 rfl) (by simp)
      | 1, 1, h => exact absurd (show (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) from h.1) (by simp)
      | 2, _, h => exact absurd h.1 (notMem_empty _)) ex5_terminal
  have w₂ : ∀ x, ex5.Wins σ₂ x := wins_of_rank σ₂ (fun | 0 => 1 | 1 => 2 | 2 => 0)
    (fun y z h => by
      match y, z, h with
      | 1, 0, _ => decide
      | 1, 2, _ => decide
      | 0, 2, _ => decide
      | 1, 1, h => exact absurd (show (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) from h.1) (by simp)
      | 0, 1, h => exact absurd (show (1 : Fin 3) ∈ ({2} : Set (Fin 3)) from h.2 rfl) (by simp)
      | 0, 0, h => exact absurd (show (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) from h.1) (by simp)
      | 2, _, h => exact absurd h.1 (notMem_empty _)) ex5_terminal
  have h01 : (1 : Fin 3) ∈ σ.S 0 := hmax σ₁ (fun x _ => w₁ x) 0 (Or.inl rfl)
  have h10 : (0 : Fin 3) ∈ σ.S 1 := hmax σ₂ (fun x _ => w₂ x) 1 (Or.inl rfl)
  have h0 : (0 : Fin 3) ∈ ex5.G () := ⟨σ₁, w₁ 0⟩
  refine (hσ 0 h0).1 ⟨fun n => if n % 2 = 0 then 0 else 1, rfl, fun n => ?_⟩
  change ex5.Move σ (if n % 2 = 0 then 0 else 1) (if (n + 1) % 2 = 0 then 0 else 1)
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [ite_eq_left h, ite_eq_right (show ¬ (n + 1) % 2 = 0 by omega)]
    exact ⟨σ.sub 0 h01, fun _ => h01⟩
  · rw [ite_eq_right (show ¬ n % 2 = 0 by omega), ite_eq_left (show (n + 1) % 2 = 0 by omega)]
    exact ⟨σ.sub 1 h10, fun _ => h10⟩

/-! ## Page 24: maximal parties -/

/-- From `x`, a relation `M` giving each non-terminal position a successor yields an infinite
partie or a finite one ending at a terminal position (dependent choice). -/
theorem maximal_partie {M : C → C → Prop} (hM : ∀ x, (Γ.R x).Nonempty → ∃ y, M x y) (x : C) :
    (∃ f : ℕ → C, f 0 = x ∧ ∀ n, M (f n) (f (n + 1))) ∨
      ∃ y, ReflTransGen M x y ∧ Γ.R y = ∅ := by
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  refine h1 (exists_seq (P := fun y => ReflTransGen M x y) ReflTransGen.refl fun y hy => ?_)
  obtain ⟨z, hz⟩ := hM y (ne_empty_iff_nonempty.1 fun he => h2 ⟨y, hy, he⟩)
  exact ⟨z, hz, hy.tail hz⟩

/-- **Page 24, Lemma.** Given strategies `Σ_j` for the players `j ∈ J'`, from every position
there is a maximal partie (infinite, or ending at a terminal position) compatible with all of
them. -/
@[montpellier "68, 24"]
theorem page24_lemma (J' : Set J) (σ : ∀ j, Γ.Strategy j) (x : C) :
    (∃ f : ℕ → C, f 0 = x ∧ ∀ n, ∀ j ∈ J', Γ.Move (σ j) (f n) (f (n + 1))) ∨
      ∃ y, ReflTransGen (fun a b => ∀ j ∈ J', Γ.Move (σ j) a b) x y ∧ Γ.R y = ∅ := by
  refine maximal_partie (M := fun a b => ∀ j ∈ J', Γ.Move (σ j) a b) (fun y hy => ?_) x
  by_cases hα : Γ.α y ∈ J'
  · obtain ⟨z, hz⟩ := (σ (Γ.α y)).nonempty y ⟨hy, rfl⟩
    refine ⟨z, fun k _ => ⟨(σ _).sub y hz, fun hk => ?_⟩⟩
    subst hk; exact hz
  · obtain ⟨z, hz⟩ := hy
    exact ⟨z, fun k hk => ⟨hz, fun he => absurd (he ▸ hk) hα⟩⟩

/-- **Page 24, Proposition.** If some position is winning for every `j ∈ J'`, then the
`G₀(j)`, `j ∈ J'`, have a common point. -/
@[montpellier "68, 24"]
theorem page24 (J' : Set J) (h : (⋂ j ∈ J', Γ.G j).Nonempty) : (⋂ j ∈ J', Γ.G₀ j).Nonempty := by
  obtain ⟨x, hx⟩ := h
  rw [mem_iInter₂] at hx
  by_cases hJ : J'.Nonempty
  swap
  · exact ⟨x, mem_iInter₂.2 fun j hj => (hJ ⟨j, hj⟩).elim⟩
  obtain ⟨j₀, hj₀⟩ := hJ
  have : ∀ j, ∃ τ : Γ.Strategy j, j ∈ J' → Γ.Wins τ x := fun j => by
    by_cases hj : j ∈ J'
    · obtain ⟨τ, hτ⟩ := hx j hj; exact ⟨τ, fun _ => hτ⟩
    · exact ⟨Strategy.full Γ j, fun h => absurd h hj⟩
  choose σ hσ using this
  rcases page24_lemma J' σ x with ⟨f, hf0, hf⟩ | ⟨y, hy, hyt⟩
  · exact ((hσ j₀ hj₀).1 ⟨f, hf0, fun n => hf n j₀ hj₀⟩).elim
  · exact ⟨y, mem_iInter₂.2 fun j hj =>
      (hσ j hj).2 y (ReflTransGen.mono (fun a b h => h j hj) _ _ hy) hyt⟩

theorem G_inter_G {a b : J} (h : Γ.G₀ a ∩ Γ.G₀ b = ∅) : Γ.G a ∩ Γ.G b = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x ⟨ha, hb⟩ => ?_
  obtain ⟨y, hy⟩ := page24 (Γ := Γ) {a, b} ⟨x, mem_iInter₂.2 fun k hk => by
    rcases hk with rfl | rfl
    exacts [ha, hb]⟩
  rw [mem_iInter₂] at hy
  exact (eq_empty_iff_forall_notMem.1 h) y ⟨hy a (Or.inl rfl), hy b (Or.inr rfl)⟩

/-! ## Pages 8–11, 28–29: strategies against `j`, admissible positions -/

/-- **Page 28.** A strategy against `j`: `Σ'(x) = R(x)` on `C(j)`, and a nonempty
`Σ'(x) ⊆ R(x)` on `C̄(j)` (p. 8 calls it a `J'`-strategy, `J' = J ∖ {j}`). -/
@[montpellier "68, 8, 28"]
structure Counter (Γ : Game C J) (j : J) where
  /-- The allowed moves. -/
  S : C → Set C
  sub : ∀ x, S x ⊆ Γ.R x
  eq_own : ∀ x ∈ Γ.own j, S x = Γ.R x
  nonempty : ∀ x ∈ Γ.opp j, (S x).Nonempty

/-- **Pages 8, 28.** `Σ'` is admissible for `x` (« acceptable », p. 8): every terminated partie
from `x` played according to `Σ'` ends outside `G₀(j)` (infinite parties are allowed). -/
@[montpellier "68, 8, 28"]
def Admissible {j : J} (σ : Γ.Counter j) (x : C) : Prop :=
  ∀ y, ReflTransGen (fun a b => b ∈ σ.S a) x y → Γ.R y = ∅ → y ∉ Γ.G₀ j

open scoped Classical in
/-- **Pages 10, 28–29.** The counter-strategy `Σ'(x) = R(x)` on `C(j) ∪ G(j)`,
`R(x) ∖ G(j)` on `C̄(j) ∖ G(j)`. -/
@[montpellier "68, 10, 29"]
noncomputable def counterStar (Γ : Game C J) (j : J) : Γ.Counter j where
  S x := if x ∈ Γ.own j ∨ x ∈ Γ.G j then Γ.R x else Γ.R x \ Γ.G j
  sub x := by
    by_cases h : x ∈ Γ.own j ∨ x ∈ Γ.G j
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact sdiff_subset
  eq_own x hx := ite_eq_left (Or.inl hx)
  nonempty x hx := by
    by_cases h : x ∈ Γ.own j ∨ x ∈ Γ.G j
    · rw [ite_eq_left h]; exact hx.1
    · rw [ite_eq_right h]
      obtain ⟨y, hy, hyG⟩ := not_subset.1 fun hs => h (Or.inr ((mem_G_opp hx).2 hs))
      exact ⟨y, hy, hyG⟩

/-- **Pages 28–29, Theorem** (Theorem 2 of p. 9). For `x ∈ C`: a) `x ∉ G(j)`; b) `x` is
admissible against `j`; c) `x` is admissible for `Σ'` (`counterStar`) against `j`; the three
are equivalent. -/
@[montpellier "68, 9, 28–29"]
theorem page29 (j : J) (x : C) :
    (x ∉ Γ.G j ↔ ∃ σ : Γ.Counter j, Γ.Admissible σ x) ∧
      (x ∉ Γ.G j ↔ Γ.Admissible (Γ.counterStar j) x) := by
  have ac : x ∉ Γ.G j → Γ.Admissible (Γ.counterStar j) x := by
    intro hx y hy hyt hy0
    have : ∀ z, ReflTransGen (fun a b => b ∈ (Γ.counterStar j).S a) x z → z ∉ Γ.G j := by
      intro z hz
      induction hz with
      | refl => exact hx
      | @tail b c _ hbc ih =>
        by_cases hb : b ∈ Γ.own j
        · intro hc
          have hbc' : c ∈ Γ.R b := (Γ.counterStar j).sub b hbc
          exact ih ((mem_G_own hb).2 ⟨c, hbc', hc⟩)
        · have hbc' := hbc
          simp only [counterStar, ite_eq_right (not_or.2 ⟨hb, ih⟩)] at hbc'
          exact hbc'.2
    exact this y hy (G₀_subset_G j hy0)
  have ba : (∃ σ : Γ.Counter j, Γ.Admissible σ x) → x ∉ Γ.G j := by
    rintro ⟨σ', h'⟩ ⟨σ, hσ⟩
    have hM : ∀ y, (Γ.R y).Nonempty → ∃ z, Γ.Move σ y z ∧ z ∈ σ'.S y := by
      intro y hy
      by_cases hα : Γ.α y = j
      · obtain ⟨z, hz⟩ := σ.nonempty y ⟨hy, hα⟩
        exact ⟨z, ⟨σ.sub y hz, fun _ => hz⟩, by rw [σ'.eq_own y ⟨hy, hα⟩]; exact σ.sub y hz⟩
      · obtain ⟨z, hz⟩ := σ'.nonempty y ⟨hy, hα⟩
        exact ⟨z, ⟨σ'.sub y hz, fun h => absurd h hα⟩, hz⟩
    rcases maximal_partie hM x with ⟨f, hf0, hf⟩ | ⟨y, hy, hyt⟩
    · exact hσ.1 ⟨f, hf0, fun n => (hf n).1⟩
    · exact h' y (ReflTransGen.mono (fun a b h => h.2) _ _ hy) hyt
        (hσ.2 y (ReflTransGen.mono (fun a b h => h.1) _ _ hy) hyt)
  exact ⟨⟨fun h => ⟨_, ac h⟩, ba⟩, ⟨ac, fun h => ba ⟨_, h⟩⟩⟩

/-- **Page 9, Theorem 2.** `x ∉ G(j')` iff `x` is acceptable against `j'`. -/
@[montpellier "68, 9"]
theorem page9 (j' : J) (x : C) : x ∉ Γ.G j' ↔ ∃ σ : Γ.Counter j', Γ.Admissible σ x :=
  (page29 j' x).1

/-- **Page 29, Corollary.** If `G₀(j) ∩ G₀(j') = ∅` and `N` is the set of positions admissible
against `j` and against `j'`, then `C` is the disjoint union of `G(j)`, `G(j')` and `N`. The
page takes `J = {j, j'}` with `j ≠ j'`; neither is used. -/
@[montpellier "68, 29"]
theorem page29_cor {j j' : J} (h0 : Γ.G₀ j ∩ Γ.G₀ j' = ∅) :
    Γ.G j ∪ Γ.G j' ∪ {x | (∃ σ : Γ.Counter j, Γ.Admissible σ x) ∧
        ∃ σ : Γ.Counter j', Γ.Admissible σ x} = univ ∧
      Γ.G j ∩ Γ.G j' = ∅ ∧
      Γ.G j ∩ {x | (∃ σ : Γ.Counter j, Γ.Admissible σ x) ∧
        ∃ σ : Γ.Counter j', Γ.Admissible σ x} = ∅ ∧
      Γ.G j' ∩ {x | (∃ σ : Γ.Counter j, Γ.Admissible σ x) ∧
        ∃ σ : Γ.Counter j', Γ.Admissible σ x} = ∅ := by
  refine ⟨eq_univ_of_forall fun x => ?_, G_inter_G h0, ?_, ?_⟩
  · by_cases hj : x ∈ Γ.G j
    · exact Or.inl (Or.inl hj)
    by_cases hj' : x ∈ Γ.G j'
    · exact Or.inl (Or.inr hj')
    exact Or.inr ⟨(page29 j x).1.1 hj, (page29 j' x).1.1 hj'⟩
  · exact eq_empty_iff_forall_notMem.2 fun x ⟨h, hN, _⟩ => (page29 j x).1.2 hN h
  · exact eq_empty_iff_forall_notMem.2 fun x ⟨h, _, hN⟩ => (page29 j' x).1.2 hN h

/-- **Page 11** (two players). Without infinite parties, in a game with two players `j, j'`
where the terminal positions winning for `j` are those not winning for `j'` (the game `J(j')`
of the page, for `J = {j, j'}`), the positions not winning for `j'` are those winning for `j`
(« gagnante pour `j` ⇒ non gagnante pour `j'` », and the converse). -/
@[montpellier "68, 11"]
theorem page11 {j j' : J} (hjj : j ≠ j') (hJ : ∀ k, k = j ∨ k = j') (hno : Γ.NoInfinite)
    (h0 : ∀ x, x ∈ Γ.G₀ j ↔ Γ.R x = ∅ ∧ x ∉ Γ.G₀ j') (x : C) : x ∉ Γ.G j' ↔ x ∈ Γ.G j := by
  have hdisj : Γ.G₀ j ∩ Γ.G₀ j' = ∅ :=
    eq_empty_iff_forall_notMem.2 fun y ⟨h1, h2⟩ => ((h0 y).1 h1).2 h2
  refine ⟨fun hx => ?_, fun hx hx' => (eq_empty_iff_forall_notMem.1 (G_inter_G hdisj)) x
    ⟨hx, hx'⟩⟩
  have hadm := (page29 j' x).2.1 hx
  let σ' := Γ.counterStar j'
  let σ : Γ.Strategy j :=
    ⟨σ'.S, σ'.sub, fun y hy => σ'.nonempty y ⟨hy.1, fun h => hjj (hy.2.symm.trans h)⟩⟩
  have hconv : ∀ a b, Γ.Move σ a b → b ∈ σ'.S a := by
    intro a b h
    by_cases hα : Γ.α a = j
    · exact h.2 hα
    · have ha : a ∈ Γ.own j' := ⟨⟨b, h.1⟩, (hJ _).resolve_left hα⟩
      rw [σ'.eq_own a ha]; exact h.1
  refine ⟨σ, fun ⟨f, _, hf⟩ => hno ⟨f, fun n => (hf n).1⟩, fun y hy hyt => ?_⟩
  exact (h0 y).2 ⟨hyt, hadm y (ReflTransGen.mono hconv _ _ hy) hyt⟩

open scoped Classical in
variable (Γ) in
/-- **Page 11.** The auxiliary game `J(j')`: two players, `j'` (`true`) and the coalition
`J' = J ∖ {j'}` (`false`), the same positions and moves, `C'(j') = C(j')`, `C'(j̄) = C(J')`,
`G'₀(j') = G₀(j')` and `G'₀(j̄) = C₀ ∖ G₀(j')`. -/
@[montpellier "68, 11"]
noncomputable def coalition (j' : J) : Game C Bool where
  R := Γ.R
  α x := decide (Γ.α x = j')
  G₀ b := if b then Γ.G₀ j' else {x | Γ.R x = ∅ ∧ x ∉ Γ.G₀ j'}
  G₀_sub b := by
    cases b
    · exact fun x hx => hx.1
    · exact Γ.G₀_sub j'

/-- **Page 11.** A strategy of `J' = J ∖ {j'}` against `j'` is a strategy of the coalition in
`J(j')`. -/
@[montpellier "68, 11"]
def Counter.toCoalition {j' : J} (σ : Γ.Counter j') : (Γ.coalition j').Strategy false where
  S := σ.S
  sub := σ.sub
  nonempty x hx := σ.nonempty x ⟨hx.1, fun h => by
    have := hx.2; simp only [coalition, decide_eq_false_iff_not] at this; exact this h⟩

open scoped Classical in
/-- **Page 11.** Conversely a strategy of the coalition in `J(j')` gives a strategy of `J'`
against `j'`, extended by `R` on `C(j')`. -/
@[montpellier "68, 11"]
noncomputable def Counter.ofCoalition {j' : J} (τ : (Γ.coalition j').Strategy false) :
    Γ.Counter j' where
  S x := if Γ.α x = j' then Γ.R x else τ.S x
  sub x := by
    by_cases h : Γ.α x = j'
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact τ.sub x
  eq_own x hx := ite_eq_left hx.2
  nonempty x hx := by
    rw [ite_eq_right hx.2]
    exact τ.nonempty x ⟨hx.1, by simp only [coalition, decide_eq_false_iff_not]; exact hx.2⟩

/-- **Page 11.** The strategies of `J'` against `j'` are the strategies of the coalition in
`J(j')`: `ofCoalition` inverts `toCoalition`, and `toCoalition ∘ ofCoalition` changes a strategy
of the coalition only at positions of `j'`, where it does not act (same moves, `Move`). -/
@[montpellier "68, 11"]
theorem coalition_inverse {j' : J} (σ : Γ.Counter j') (τ : (Γ.coalition j').Strategy false) :
    Counter.ofCoalition σ.toCoalition = σ ∧
    (∀ x, Γ.α x ≠ j' → (Counter.ofCoalition τ).toCoalition.S x = τ.S x) ∧
    ∀ a b, (Γ.coalition j').Move (Counter.ofCoalition τ).toCoalition a b ↔
      (Γ.coalition j').Move τ a b := by
  classical
  have hS : ∀ x, (Counter.ofCoalition τ).toCoalition.S x =
      if Γ.α x = j' then Γ.R x else τ.S x := fun x => by
    change (if Γ.α x = j' then Γ.R x else τ.S x) = _
    congr
  have hown : ∀ x, ¬ (Γ.α x = j') ↔ (Γ.coalition j').α x = false := fun x => by
    simp only [coalition, decide_eq_false_iff_not]
  refine ⟨?_, fun x hx => by rw [hS, ite_eq_right hx], fun a b => ?_⟩
  · obtain ⟨S, sub, eo, ne⟩ := σ
    have e : (fun x => if Γ.α x = j' then Γ.R x else S x) = S := funext fun x => by
      by_cases hα : Γ.α x = j'
      · rw [ite_eq_left hα]
        rcases (Γ.R x).eq_empty_or_nonempty with h0 | h0
        · rw [h0]
          exact (Set.subset_empty_iff.1 (h0 ▸ sub x)).symm
        · exact (eo x ⟨h0, hα⟩).symm
      · rw [ite_eq_right hα]
    change Counter.mk (fun x => if Γ.α x = j' then Γ.R x else S x) _ _ _ = _
    congr
  · unfold Move
    refine and_congr_right fun _ => imp_congr_right fun h => ?_
    rw [hS, ite_eq_right ((hown a).2 h)]

theorem move_toCoalition {j' : J} (σ : Γ.Counter j') (a b : C) :
    (Γ.coalition j').Move σ.toCoalition a b ↔ b ∈ σ.S a := by
  refine ⟨fun h => ?_, fun h => ⟨σ.sub a h, fun _ => h⟩⟩
  by_cases hα : Γ.α a = j'
  · rw [σ.eq_own a ⟨⟨b, h.1⟩, hα⟩]; exact h.1
  · exact h.2 (by simp only [coalition, decide_eq_false_iff_not]; exact hα)

/-- **Page 11.** Without infinite parties (the margin), a strategy `Σ'` of `J'` is acceptable
for `x` against `j'` iff it is winning for `x` as a strategy of the coalition in `J(j')`. -/
@[montpellier "68, 11"]
theorem page11_acceptable_iff (hno : Γ.NoInfinite) {j' : J} (σ : Γ.Counter j') (x : C) :
    Γ.Admissible σ x ↔ (Γ.coalition j').Wins σ.toCoalition x := by
  have hr : ∀ y, ReflTransGen ((Γ.coalition j').Move σ.toCoalition) x y ↔
      ReflTransGen (fun a b => b ∈ σ.S a) x y := fun y =>
    ⟨ReflTransGen.mono (fun a b => (move_toCoalition σ a b).1) _ _,
      ReflTransGen.mono (fun a b => (move_toCoalition σ a b).2) _ _⟩
  refine ⟨fun h => ⟨fun ⟨f, _, hf⟩ => hno ⟨f, fun n => (hf n).1⟩, fun y hy hyt => ?_⟩,
    fun h y hy hyt => ?_⟩
  · exact ⟨hyt, h y ((hr y).1 hy) hyt⟩
  · exact (h.2 y ((hr y).2 hy) hyt).2

/-- **Page 11.** Without infinite parties (the margin), the positions acceptable against `j'`,
that is (Theorem 2) not winning for `j'`, are the positions winning for the coalition in the
game `J(j')`. For any number of players; the case `J = {j, j'}` is `page11`. -/
@[montpellier "68, 11"]
theorem page11_coalition (hno : Γ.NoInfinite) (j' : J) (x : C) :
    x ∉ Γ.G j' ↔ x ∈ (Γ.coalition j').G false := by
  classical
  rw [page9]
  refine ⟨fun ⟨σ, hσ⟩ => ⟨σ.toCoalition, (page11_acceptable_iff hno σ x).1 hσ⟩,
    fun ⟨τ, hτ⟩ => ⟨Counter.ofCoalition τ, fun y hy hyt => ?_⟩⟩
  have hm : ∀ a b, b ∈ (Counter.ofCoalition τ).S a → (Γ.coalition j').Move τ a b := by
    intro a b h
    by_cases hα : Γ.α a = j'
    · have h' : b ∈ Γ.R a := by
        have := h; change b ∈ (if Γ.α a = j' then Γ.R a else τ.S a) at this
        rwa [ite_eq_left hα] at this
      refine ⟨h', fun hf => ?_⟩
      simp only [coalition, decide_eq_false_iff_not] at hf
      exact absurd hα hf
    · have h' : b ∈ τ.S a := by
        have := h; change b ∈ (if Γ.α a = j' then Γ.R a else τ.S a) at this
        rwa [ite_eq_right hα] at this
      exact ⟨τ.sub a h', fun _ => h'⟩
  exact (hτ.2 y (ReflTransGen.mono hm _ _ hy) hyt).2

/-- The counterexample to `page11_coalition` without the margin: one position, its own
successor, two players, no terminal position. -/
def ex11 : Game Unit Bool where
  R := fun _ => univ
  α := fun _ => false
  G₀ := fun _ => ∅
  G₀_sub := fun _ => empty_subset _

/-- **Page 11, margin.** The margin hypothesis « no infinite partie » is needed: in `ex11`, the
position is not winning for `true`, but it is not winning for the coalition of `J(true)`
either, since the partie never ends. -/
@[montpellier "68, 11"]
theorem page11_coalition_margin :
    ∃ Γ : Game Unit Bool, () ∉ Γ.G true ∧ () ∉ (Γ.coalition true).G false := by
  refine ⟨ex11, fun ⟨σ, hσ⟩ => hσ.1 ⟨fun _ => (), rfl, fun _ => ⟨mem_univ _, fun h => ?_⟩⟩,
    fun ⟨τ, hτ⟩ => ?_⟩
  · exact absurd h Bool.false_ne_true
  · obtain ⟨y, hy⟩ := τ.nonempty () ⟨⟨(), mem_univ _⟩, by simp [coalition, ex11]⟩
    exact hτ.1 ⟨fun _ => (), rfl, fun _ => ⟨mem_univ _, fun _ => by
      rwa [show y = () from rfl] at hy⟩⟩

/-! ## Page 12: the recursive construction of `G(j)` -/

variable (Γ) in
/-- The operator of p. 12: `X ↦ G₀(j) ∪ {x ∈ C(j) | R x ∩ X ≠ ∅} ∪ {x ∈ C̄(j) | R x ⊆ X}`. -/
def F (j : J) (X : Set C) : Set C :=
  Γ.G₀ j ∪ {x | x ∈ Γ.own j ∧ (Γ.R x ∩ X).Nonempty} ∪ {x | x ∈ Γ.opp j ∧ Γ.R x ⊆ X}

variable (Γ) in
/-- **Page 12.** `G_0(j)` given, `G_i(j) = G₀(j) ∪ {x ∈ C(j) | R(x) ∩ G_{i-1}(j) ≠ ∅} ∪
{x ∈ C̄(j) ∖ C̄₀(j) | R(x) ⊆ G_{i-1}(j)}`. -/
@[montpellier "68, 12"]
def Gi (j : J) : ℕ → Set C
  | 0 => Γ.G₀ j
  | i + 1 => Γ.F j (Gi j i)

theorem F_mono (j : J) {X Y : Set C} (h : X ⊆ Y) : Γ.F j X ⊆ Γ.F j Y := by
  rintro x ((hx | ⟨hx, y, hy⟩) | ⟨hx, hs⟩)
  · exact Or.inl (Or.inl hx)
  · exact Or.inl (Or.inr ⟨hx, y, hy.1, h hy.2⟩)
  · exact Or.inr ⟨hx, hs.trans h⟩

theorem F_G (j : J) : Γ.F j (Γ.G j) ⊆ Γ.G j := by
  rintro x ((hx | ⟨hx, h⟩) | ⟨hx, h⟩)
  · exact G₀_subset_G j hx
  · exact (mem_G_own hx).2 h
  · exact (mem_G_opp hx).2 h

/-- **Page 12.** `G_i(j) ⊆ G_{i+1}(j)` and `G_i(j) ⊆ G(j)`, by induction on `i` using the
theorem (`page25`). -/
@[montpellier "68, 12"]
theorem page12 (j : J) : (∀ i, Γ.Gi j i ⊆ Γ.Gi j (i + 1)) ∧ ∀ i, Γ.Gi j i ⊆ Γ.G j := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · induction i with
    | zero => exact fun x hx => Or.inl (Or.inl hx)
    | succ i ih => exact F_mono j ih
  · induction i with
    | zero => exact G₀_subset_G j
    | succ i ih => exact (F_mono j ih).trans (F_G j)

theorem G_inter_level_subset (j : J) (i : ℕ) : Γ.G j ∩ Γ.level i ⊆ Γ.Gi j i := by
  induction i with
  | zero => rintro x ⟨hx, hl⟩; exact (mem_G_terminal hl).1 hx
  | succ i ih =>
    rintro x ⟨hx, hl⟩
    have hl' : Γ.R x ⊆ Γ.level i := hl
    by_cases ht : Γ.R x = ∅
    · exact Or.inl (Or.inl ((mem_G_terminal ht).1 hx))
    have hne : (Γ.R x).Nonempty := ne_empty_iff_nonempty.1 ht
    by_cases hα : Γ.α x = j
    · obtain ⟨y, hy, hyG⟩ := (mem_G_own ⟨hne, hα⟩).1 hx
      exact Or.inl (Or.inr ⟨⟨hne, hα⟩, y, hy, ih ⟨hyG, hl' hy⟩⟩)
    · exact Or.inr ⟨⟨hne, hα⟩, fun y hy => ih ⟨(mem_G_opp ⟨hne, hα⟩).1 hx hy, hl' hy⟩⟩

/-- **Page 12, « ? Th 3 ».** `G_∞(j) ∩ C_i = G(j) ∩ C_i` for every `i`, hence `G_∞(j) = G(j)`
when `C = ⋃ C_i`. His proof, by induction on `i` with the theorem, run with the index made
explicit (`G(j) ∩ C_i ⊆ G_i(j)`). The margin reads « Si `C` fini et [s'il] n'existe [pas de]
partie infinie. Plus généralement si `C = ⋃ C_i` » (facsimile and second transcription; ours
reads « ou »); the first case is a case of the second (`page2_nb`). -/
@[montpellier "68, 12"]
theorem page12_th3 (j : J) :
    (∀ i, (⋃ k, Γ.Gi j k) ∩ Γ.level i = Γ.G j ∩ Γ.level i) ∧
      ((∀ x, ∃ i, x ∈ Γ.level i) → ⋃ i, Γ.Gi j i = Γ.G j) := by
  have sub : ⋃ i, Γ.Gi j i ⊆ Γ.G j := iUnion_subset fun i => (page12 j).2 i
  refine ⟨fun i => subset_antisymm (fun x ⟨hx, hl⟩ => ⟨sub hx, hl⟩)
    fun x hx => ⟨mem_iUnion.2 ⟨i, G_inter_level_subset j i hx⟩, hx.2⟩, fun h => ?_⟩
  refine subset_antisymm sub fun x hx => ?_
  obtain ⟨i, hi⟩ := h x
  exact mem_iUnion.2 ⟨i, G_inter_level_subset j i ⟨hx, hi⟩⟩

/-- `G(j)` is contained in every `X` with `F(X) ⊆ X`: with `page25`, it is the least fixed point
of the operator of p. 12 (not on the page). -/
theorem G_subset_of_F_subset (j : J) {X : Set C} (hX : Γ.F j X ⊆ X) : Γ.G j ⊆ X := by
  rintro x ⟨σ, hσ⟩
  by_contra hx
  refine hσ.1 (exists_seq (P := fun y => ReflTransGen (Γ.Move σ) x y ∧ y ∉ X)
    ⟨ReflTransGen.refl, hx⟩ fun y ⟨hy, hyX⟩ => ?_)
  by_cases ht : Γ.R y = ∅
  · exact (hyX (hX (Or.inl (Or.inl ((hσ.of_reach hy).2 y ReflTransGen.refl ht))))).elim
  have hne := ne_empty_iff_nonempty.1 ht
  by_cases hα : Γ.α y = j
  · obtain ⟨z, hz⟩ := σ.nonempty y ⟨hne, hα⟩
    have hm : Γ.Move σ y z := ⟨σ.sub y hz, fun _ => hz⟩
    by_cases hzX : z ∈ X
    · exact (hyX (hX (Or.inl (Or.inr ⟨⟨hne, hα⟩, z, σ.sub y hz, hzX⟩)))).elim
    · exact ⟨z, hm, hy.tail hm, hzX⟩
  · obtain ⟨z, hz, hzX⟩ := not_subset.1 fun hs => hyX (hX (Or.inr ⟨⟨hne, hα⟩, hs⟩))
    have hm : Γ.Move σ y z := ⟨hz, fun h => absurd h hα⟩
    exact ⟨z, hm, hy.tail hm, hzX⟩

/-- **Page 12, « ? Th 3 », for every finite `C`**, with or without circular parties (outside
the margin): the increasing sequence `G_i(j)` is stationary, its limit is stable under the
operator, hence contains `G(j)` (`G_subset_of_F_subset`). -/
@[montpellier "68, 12"]
theorem page12_finite [Finite C] (j : J) : ⋃ i, Γ.Gi j i = Γ.G j := by
  have hmono : Monotone (Γ.Gi j) := monotone_nat_of_le_succ (page12 j).1
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (Γ.Gi j)
  have key : ∀ a b, a < b → Γ.Gi j a = Γ.Gi j b → ⋃ i, Γ.Gi j i = Γ.G j := by
    intro a b h he
    have hst : Γ.Gi j (a + 1) ⊆ Γ.Gi j a :=
      (hmono (Nat.succ_le_of_lt h)).trans he.symm.subset
    refine subset_antisymm (iUnion_subset fun i => (page12 j).2 i) ?_
    exact (G_subset_of_F_subset j hst).trans (subset_iUnion _ a)
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h he
  · exact key b a h he.symm

/-- The successors of the counterexample of p. 12: `none` leads to every `some (n, n)`, and
`some (n, k + 1)` to `some (n, k)`. -/
def R12 : Option (ℕ × ℕ) → Set (Option (ℕ × ℕ))
  | none => range fun n => some (n, n)
  | some (_, 0) => ∅
  | some (n, k + 1) => {some (n, k)}

/-- The counterexample of p. 12: player `false` has the initiative everywhere, `G₀(true)` the
ends `some (n, 0)` of the chains. -/
def ex12 : Game (Option (ℕ × ℕ)) Bool where
  R := R12
  α := fun _ => false
  G₀ := fun b => {x | b = true ∧ ∃ n, x = some (n, 0)}
  G₀_sub := by rintro b x ⟨-, n, rfl⟩; rfl

theorem ex12_not_Gi (i : ℕ) : ∀ n k, i < k → some (n, k) ∉ ex12.Gi true i := by
  induction i with
  | zero =>
    rintro n k hk ⟨-, m, hm⟩
    have : k = 0 := congrArg Prod.snd (Option.some.inj hm)
    omega
  | succ i ih =>
    rintro n k hk ((⟨-, m, hm⟩ | ⟨⟨-, hα⟩, -⟩) | ⟨-, hs⟩)
    · have : k = 0 := congrArg Prod.snd (Option.some.inj hm)
      omega
    · exact Bool.false_ne_true hα
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact ih n k (by omega) (hs (show some (n, k) ∈ ex12.R (some (n, k + 1)) from rfl))

theorem ex12_G (k : ℕ) : ∀ n, some (n, k) ∈ ex12.G true := by
  induction k with
  | zero => intro n; exact (mem_G_terminal (Γ := ex12) (x := some (n, 0)) rfl).2 ⟨rfl, n, rfl⟩
  | succ k ih =>
    intro n
    refine (mem_G_opp (Γ := ex12) (x₀ := some (n, k + 1))
      ⟨⟨some (n, k), rfl⟩, Bool.false_ne_true⟩).2 fun y hy => ?_
    rw [show y = some (n, k) from hy]
    exact ih n

/-- **Page 12, « ? Th 3 », without finiteness.** The absence of infinite parties alone does not
give `G_∞(j) = G(j)`: from the position `none`, every partie is finite and won by `true`, but
the chains it opens have unbounded lengths, so `none ∉ G_i(true)` for every `i`. Not counted
false: the page heads the statement with « ? », and its margin asks for `C` finite. -/
@[montpellier "68, 12"]
theorem page12_no_infinite_not_enough :
    ∃ Γ : Game (Option (ℕ × ℕ)) Bool, Γ.NoInfinite ∧ ⋃ i, Γ.Gi true i ≠ Γ.G true := by
  refine ⟨ex12, ?_, fun h => ?_⟩
  · rintro ⟨f, hf⟩
    have key : ∀ k n m, f m ≠ some (n, k) := by
      intro k
      induction k with
      | zero => intro n m hm; have := hf m; rw [hm] at this; exact this
      | succ k ih => intro n m hm; have := hf m; rw [hm] at this; exact ih n (m + 1) this
    cases h0 : f 0 with
    | none =>
      have := hf 0
      rw [h0] at this
      obtain ⟨n, hn⟩ := this
      exact key n n 1 hn.symm
    | some p => exact key p.2 p.1 0 h0
  · have hnone : none ∈ ex12.G true := by
      refine (mem_G_opp (Γ := ex12) (x₀ := none) ⟨⟨some (0, 0), 0, rfl⟩, Bool.false_ne_true⟩).2 ?_
      rintro y ⟨n, rfl⟩
      exact ex12_G n n
    rw [← h] at hnone
    obtain ⟨i, hi⟩ := mem_iUnion.1 hnone
    cases i with
    | zero => obtain ⟨-, m, hm⟩ := hi; cases hm
    | succ i =>
      rcases hi with (⟨-, m, hm⟩ | ⟨⟨-, hα⟩, -⟩) | ⟨-, hs⟩
      · cases hm
      · exact Bool.false_ne_true hα
      · exact ex12_not_Gi i (i + 1) (i + 1) (by omega)
          (hs (show some (i + 1, i + 1) ∈ ex12.R none from ⟨i + 1, rfl⟩))

/-! ## Pages 30–33: two players playing alternately -/

variable (Γ) in
/-- **Page 30.** An extension `α̂ : C → J` of the initiative that changes along every move: the
game is alternating. -/
@[montpellier "68, 30"]
def IsAlternation (β : C → J) : Prop :=
  (∀ x, (Γ.R x).Nonempty → β x = Γ.α x) ∧ ∀ x, ∀ y ∈ Γ.R x, β y ≠ β x

/-- **Page 31.** With two players, an alternating extension `α̂` of `α` exists iff 1) two
consecutive moves to non-terminal positions change player, and 2) `α` is constant on the
predecessors `T(y)` of each terminal position `y`. -/
@[montpellier "68, 31"]
theorem page31 {j j' : J} (hjj : j ≠ j') (hJ : ∀ k, k = j ∨ k = j') :
    (∃ β, Γ.IsAlternation β) ↔ (∀ x, ∀ y ∈ Γ.R x, (Γ.R y).Nonempty → Γ.α y ≠ Γ.α x) ∧
      ∀ y, Γ.R y = ∅ → ∀ x x', y ∈ Γ.R x → y ∈ Γ.R x' → Γ.α x = Γ.α x' := by
  constructor
  · rintro ⟨β, hβ, hβ'⟩
    refine ⟨fun x y hy hne => ?_, fun y _ x x' hx hx' => ?_⟩
    · rw [← hβ y hne, ← hβ x ⟨y, hy⟩]; exact hβ' x y hy
    · rw [← hβ x ⟨y, hx⟩, ← hβ x' ⟨y, hx'⟩]
      exact two_eq hJ (hβ' x y hx).symm (hβ' x' y hx').symm
  · rintro ⟨h1, h2⟩
    classical
    let o : J → J := fun k => if k = j then j' else j
    have ho : ∀ k, o k ≠ k := fun k => by
      rcases hJ k with rfl | rfl
      · change (if k = k then j' else k) ≠ k
        rw [ite_eq_left rfl]; exact hjj.symm
      · change (if k = j then k else j) ≠ k
        rw [ite_eq_right hjj.symm]; exact hjj
    refine ⟨fun y => if (Γ.R y).Nonempty then Γ.α y else
      if h : ∃ x, y ∈ Γ.R x then o (Γ.α h.choose) else Γ.α y, fun x hx => ite_eq_left hx, ?_⟩
    intro x y hy
    simp only [ite_eq_left (show (Γ.R x).Nonempty from ⟨y, hy⟩)]
    by_cases hne : (Γ.R y).Nonempty
    · rw [ite_eq_left hne]; exact h1 x y hy hne
    · have ht : Γ.R y = ∅ := not_nonempty_iff_eq_empty.1 hne
      have hex : ∃ x, y ∈ Γ.R x := ⟨x, hy⟩
      rw [ite_eq_right hne, dite_eq_left hex, h2 y ht _ x hex.choose_spec hy]
      exact ho _

/-- **Page 31.** `α̂` is determined on the positions that are not isolated. -/
@[montpellier "68, 31"]
theorem page31_unique {j j' : J} (hJ : ∀ k, k = j ∨ k = j') {β β' : C → J}
    (hβ : Γ.IsAlternation β) (hβ' : Γ.IsAlternation β') {y : C}
    (hy : ∃ x, y ∈ Γ.R x ∨ x ∈ Γ.R y) : β y = β' y := by
  by_cases hne : (Γ.R y).Nonempty
  · rw [hβ.1 y hne, hβ'.1 y hne]
  obtain ⟨x, hx | hx⟩ := hy
  · refine two_eq hJ (c := Γ.α x) ?_ ?_
    · rw [← hβ.1 x ⟨y, hx⟩]; exact hβ.2 x y hx
    · rw [← hβ'.1 x ⟨y, hx⟩]; exact hβ'.2 x y hx
  · exact (hne ⟨x, hx⟩).elim

variable (Γ) in
/-- **Page 31.** `G`: the positions winning for the player `α̂(x)`. -/
@[montpellier "68, 31"]
def winSet (β : C → J) : Set C := {x | x ∈ Γ.G (β x)}

variable (Γ) in
/-- **Page 31.** `P`: the positions winning for the other player. -/
@[montpellier "68, 31"]
def loseSet (β : C → J) : Set C := {x | ∃ k ≠ β x, x ∈ Γ.G k}

theorem exists_ne {j j' : J} (hjj : j ≠ j') (hJ : ∀ k, k = j ∨ k = j') (a : J) :
    ∃ k, k ≠ a := by
  rcases hJ a with h | h
  · exact ⟨j', by rw [h]; exact hjj.symm⟩
  · exact ⟨j, by rw [h]; exact hjj⟩

variable (Γ) in
/-- **Page 30, NB.** `G*`: the non-terminal positions winning for the player who has the
initiative. -/
@[montpellier "68, 30"]
def Gstar : Set C := {x | (Γ.R x).Nonempty ∧ x ∈ Γ.G (Γ.α x)}

variable (Γ) in
/-- **Page 30, NB.** `P*`: the non-terminal positions winning for the player who has not the
initiative. -/
@[montpellier "68, 30"]
def Pstar : Set C := {x | (Γ.R x).Nonempty ∧ ∃ k ≠ Γ.α x, x ∈ Γ.G k}

/-- With two players, `x` is winning for `a` or for the other player iff it is winning for `j`
or for `j'`. -/
theorem mem_G_or_iff {j j' : J} (hJ : ∀ k, k = j ∨ k = j') (a : J) (x : C) :
    (x ∈ Γ.G a ∨ ∃ k ≠ a, x ∈ Γ.G k) ↔ x ∈ Γ.G j ∨ x ∈ Γ.G j' := by
  constructor
  · rintro (h | ⟨k, -, h⟩)
    · rcases hJ a with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    · rcases hJ k with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
  · rintro (h | h)
    · by_cases ha : j = a
      · exact Or.inl (ha ▸ h)
      · exact Or.inr ⟨j, ha, h⟩
    · by_cases ha : j' = a
      · exact Or.inl (ha ▸ h)
      · exact Or.inr ⟨j', ha, h⟩

/-- **Page 30, NB.** For two players `j ≠ j'`: `G(j) ∩ C(j) = G* ∩ C(j)`, `C̄(j) = C(j')`,
`G(j) ∩ C(j') = P* ∩ C(j')`, `G(j) ∩ C₀ = G₀(j)`, so the `G(j)` are recovered from `G*`, `P*`
and the `G₀(j)`; and `N* = (C ∖ C₀) ∖ (G* ∪ P*)` is `N ∩ (C ∖ C₀)`, `N` the positions admissible
against `j` and against `j'` (Corollary of p. 29). -/
@[montpellier "68, 30"]
theorem page30_nb {j j' : J} (hjj : j ≠ j') (hJ : ∀ k, k = j ∨ k = j') :
    Γ.G j ∩ Γ.own j = Γ.Gstar ∩ Γ.own j ∧ Γ.opp j = Γ.own j' ∧
    Γ.G j ∩ Γ.own j' = Γ.Pstar ∩ Γ.own j' ∧ Γ.G j ∩ {x | Γ.R x = ∅} = Γ.G₀ j ∧
    {x | (Γ.R x).Nonempty} \ (Γ.Gstar ∪ Γ.Pstar) =
      {x | (∃ σ : Γ.Counter j, Γ.Admissible σ x) ∧ ∃ σ : Γ.Counter j', Γ.Admissible σ x} ∩
        {x | (Γ.R x).Nonempty} := by
  refine ⟨Set.ext fun x => ⟨fun ⟨h, hx⟩ => ⟨⟨hx.1, by rw [hx.2]; exact h⟩, hx⟩,
      fun ⟨h, hx⟩ => ⟨by rw [← hx.2]; exact h.2, hx⟩⟩,
    Set.ext fun x => ⟨fun ⟨hn, ha⟩ => ⟨hn, (hJ _).resolve_left ha⟩,
      fun ⟨hn, ha⟩ => ⟨hn, by rw [ha]; exact hjj.symm⟩⟩,
    Set.ext fun x => ⟨fun ⟨h, hx⟩ => ⟨⟨hx.1, j, by rw [hx.2]; exact hjj, h⟩, hx⟩,
      fun ⟨⟨_, k, hk, h⟩, hx⟩ => ⟨?_, hx⟩⟩, Γ.page2_terminal j, Set.ext fun x => ?_⟩
  · rw [hx.2] at hk
    rwa [(hJ k).resolve_right hk] at h
  · have e := Γ.mem_G_or_iff hJ (Γ.α x) x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Gstar, Pstar,
      ← page9 (Γ := Γ)]
    rw [← and_or_left, e, ← not_or]
    exact ⟨fun ⟨hn, h⟩ => ⟨fun h' => h ⟨hn, h'⟩, hn⟩, fun ⟨h, hn⟩ => ⟨hn, fun h' => h h'.2⟩⟩

/-- **Pages 31–32.** For two players and an alternating extension `α̂` of `α`, with `G`, `P`
the positions winning for `α̂(x)`, for the other player: `G ∩ (C ∖ C₀) = G*`,
`P ∩ (C ∖ C₀) = P*`, `C ∖ (G ∪ P) = N`, `G(j) ∩ Ĉ(j) = Ĉ(j) ∩ G` and
`G(j) ∩ Ĉ(j') = Ĉ(j') ∩ P`, where `Ĉ(j) = {α̂ = j}`. -/
@[montpellier "68, 31–32"]
theorem page31_sets {j j' : J} (hjj : j ≠ j') (hJ : ∀ k, k = j ∨ k = j') {β : C → J}
    (hβ : Γ.IsAlternation β) :
    Γ.winSet β ∩ {x | (Γ.R x).Nonempty} = Γ.Gstar ∧
    Γ.loseSet β ∩ {x | (Γ.R x).Nonempty} = Γ.Pstar ∧
    (Γ.winSet β ∪ Γ.loseSet β)ᶜ =
      {x | (∃ σ : Γ.Counter j, Γ.Admissible σ x) ∧ ∃ σ : Γ.Counter j', Γ.Admissible σ x} ∧
    Γ.G j ∩ {x | β x = j} = {x | β x = j} ∩ Γ.winSet β ∧
    Γ.G j ∩ {x | β x = j'} = {x | β x = j'} ∩ Γ.loseSet β := by
  refine ⟨Set.ext fun x => ⟨fun ⟨h, hn⟩ => ⟨hn, hβ.1 x hn ▸ h⟩,
      fun ⟨hn, h⟩ => ⟨show x ∈ Γ.G (β x) by rw [hβ.1 x hn]; exact h, hn⟩⟩,
    Set.ext fun x => ⟨fun ⟨h, hn⟩ => ⟨hn, hβ.1 x hn ▸ h⟩,
      fun ⟨hn, h⟩ => ⟨show ∃ k ≠ β x, x ∈ Γ.G k by rw [hβ.1 x hn]; exact h, hn⟩⟩,
    Set.ext fun x => ?_,
    Set.ext fun x => ⟨fun ⟨h, hx⟩ => ⟨hx, by
        change x ∈ Γ.G (β x)
        rw [hx]
        exact h⟩, fun ⟨hx, h⟩ => ⟨hx ▸ h, hx⟩⟩,
    Set.ext fun x => ⟨fun ⟨h, hx⟩ => ⟨hx, j, by rw [show β x = j' from hx]; exact hjj, h⟩,
      fun ⟨hx, k, hk, h⟩ => ⟨?_, hx⟩⟩⟩
  · have e := Γ.mem_G_or_iff hJ (β x) x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, winSet, loseSet,
      ← page9 (Γ := Γ)]
    rw [e, not_or]
  · rw [show β x = j' from hx] at hk
    rwa [(hJ k).resolve_right hk] at h

/-- **Page 32.** For a non-terminal `x`: `x ∈ G ⇔ R(x) ∩ P ≠ ∅` and `x ∈ P ⇔ R(x) ⊆ G`. -/
@[montpellier "68, 32"]
theorem page32 {j j' : J} (hjj : j ≠ j') (hJ : ∀ k, k = j ∨ k = j') {β : C → J}
    (hβ : Γ.IsAlternation β) {x : C} (hx : (Γ.R x).Nonempty) :
    (x ∈ Γ.winSet β ↔ ∃ y ∈ Γ.R x, y ∈ Γ.loseSet β) ∧
      (x ∈ Γ.loseSet β ↔ Γ.R x ⊆ Γ.winSet β) := by
  have hk := hβ.1 x hx
  have hown : x ∈ Γ.own (β x) := ⟨hx, hk.symm⟩
  have hP : ∀ y ∈ Γ.R x, y ∈ Γ.loseSet β ↔ y ∈ Γ.G (β x) := fun y hy =>
    ⟨fun ⟨k, hk', hyk⟩ => two_eq hJ hk' (hβ.2 x y hy).symm ▸ hyk,
      fun h => ⟨β x, (hβ.2 x y hy).symm, h⟩⟩
  obtain ⟨k', hk'⟩ := exists_ne hjj hJ (β x)
  have hopp : x ∈ Γ.opp k' := ⟨hx, by rw [← hk]; exact hk'.symm⟩
  have hW : ∀ y ∈ Γ.R x, y ∈ Γ.winSet β ↔ y ∈ Γ.G k' := fun y hy => by
    change y ∈ Γ.G (β y) ↔ _
    rw [show β y = k' from two_eq hJ (hβ.2 x y hy) hk']
  constructor
  · rw [show x ∈ Γ.winSet β ↔ x ∈ Γ.G (β x) from Iff.rfl, mem_G_own hown]
    exact ⟨fun ⟨y, hy, hyG⟩ => ⟨y, hy, (hP y hy).2 hyG⟩,
      fun ⟨y, hy, hyP⟩ => ⟨y, hy, (hP y hy).1 hyP⟩⟩
  · rw [show x ∈ Γ.loseSet β ↔ x ∈ Γ.G k' from
      ⟨fun ⟨k, hk1, hxk⟩ => two_eq hJ hk1 hk' ▸ hxk, fun h => ⟨k', hk', h⟩⟩, mem_G_opp hopp]
    exact ⟨fun h y hy => (hW y hy).2 (h hy), fun h y hy => (hW y hy).1 (h hy)⟩

theorem win_not_lose {j j' : J} (hJ : ∀ k, k = j ∨ k = j') (h0 : Γ.G₀ j ∩ Γ.G₀ j' = ∅)
    {β : C → J} {x : C} (hw : x ∈ Γ.winSet β) : x ∉ Γ.loseSet β := by
  rintro ⟨k, hk, hxk⟩
  have h0' : ∀ a b, a ≠ b → Γ.G₀ a ∩ Γ.G₀ b = ∅ := by
    intro a b hab
    rcases hJ a with rfl | rfl <;> rcases hJ b with rfl | rfl
    · exact absurd rfl hab
    · exact h0
    · rw [inter_comm]; exact h0
    · exact absurd rfl hab
  exact (eq_empty_iff_forall_notMem.1 (G_inter_G (h0' _ _ (Ne.symm hk)))) x ⟨hw, hxk⟩

/-- **Page 33, Proposition.** In an alternating two-player game without infinite parties, two
sets `G̃, P̃` with 1) every non-terminal `x ∈ G̃` has a move into `P̃`, 2) every move from
`P̃` lands in `G̃`, 3) `x ∈ G₀(α̂(x))` on `G̃ ∩ C₀`, 4) `x ∈ G₀(ᾱ̂(x))` on `P̃ ∩ C₀`, satisfy
`G̃ ⊆ G`, `P̃ ⊆ P`; if moreover they are complementary and `G₀(j) ∩ G₀(j') = ∅`, then
`G̃ = G`, `P̃ = P`. The page asks 1) of every `x ∈ G̃`; asked only of the non-terminal ones,
as here, the proposition is stronger. -/
@[montpellier "68, 33"]
theorem page33 {j j' : J} (hjj : j ≠ j') (hJ : ∀ k, k = j ∨ k = j') {β : C → J}
    (hβ : Γ.IsAlternation β) (hno : Γ.NoInfinite) {G' P' : Set C}
    (h1 : ∀ x ∈ G', (Γ.R x).Nonempty → ∃ y ∈ Γ.R x, y ∈ P') (h2 : ∀ x ∈ P', Γ.R x ⊆ G')
    (h3 : ∀ x ∈ G', Γ.R x = ∅ → x ∈ Γ.G₀ (β x))
    (h4 : ∀ x ∈ P', Γ.R x = ∅ → ∀ k ≠ β x, x ∈ Γ.G₀ k) :
    (G' ⊆ Γ.winSet β ∧ P' ⊆ Γ.loseSet β) ∧
      (G'ᶜ = P' → Γ.G₀ j ∩ Γ.G₀ j' = ∅ → G' = Γ.winSet β ∧ P' = Γ.loseSet β) := by
  classical
  have key : ∀ k, {x | (x ∈ G' ∧ β x = k) ∨ (x ∈ P' ∧ β x ≠ k)} ⊆ Γ.G k := by
    intro k
    let W : Set C := {x | (x ∈ G' ∧ β x = k) ∨ (x ∈ P' ∧ β x ≠ k)}
    let σ : Γ.Strategy k :=
      { S := fun x => if x ∈ G' then Γ.R x ∩ P' else Γ.R x
        sub := fun x => by
          by_cases h : x ∈ G'
          · rw [ite_eq_left h]; exact inter_subset_left
          · rw [ite_eq_right h]
        nonempty := fun x hx => by
          by_cases h : x ∈ G'
          · rw [ite_eq_left h]; obtain ⟨y, hy, hyP⟩ := h1 x h hx.1; exact ⟨y, hy, hyP⟩
          · rw [ite_eq_right h]; exact hx.1 }
    have hstep : ∀ x y, x ∈ W → Γ.Move σ x y → y ∈ W := by
      rintro x y (⟨hxG, hxk⟩ | ⟨hxP, hxk⟩) hm
      · have hα : Γ.α x = k := (hβ.1 x ⟨y, hm.1⟩).symm.trans hxk
        have := hm.2 hα
        rw [show σ.S x = _ from ite_eq_left hxG] at this
        exact Or.inr ⟨this.2, fun h => hβ.2 x y hm.1 (h.trans hxk.symm)⟩
      · exact Or.inl ⟨h2 x hxP hm.1, two_eq hJ (hβ.2 x y hm.1) (Ne.symm hxk)⟩
    intro x hx
    refine ⟨σ, fun ⟨f, _, hf⟩ => hno ⟨f, fun n => (hf n).1⟩, fun y hy hyt => ?_⟩
    have hyW : y ∈ W := by
      clear hyt
      induction hy with
      | refl => exact hx
      | tail _ hbc ih => exact hstep _ _ ih hbc
    rcases hyW with ⟨hyG, hyk⟩ | ⟨hyP, hyk⟩
    · rw [← hyk]; exact h3 y hyG hyt
    · exact h4 y hyP hyt k (Ne.symm hyk)
  have hG : G' ⊆ Γ.winSet β := fun x hx => key (β x) (Or.inl ⟨hx, rfl⟩)
  have hP : P' ⊆ Γ.loseSet β := fun x hx => by
    obtain ⟨k, hk⟩ := exists_ne hjj hJ (β x)
    exact ⟨k, hk, key k (Or.inr ⟨hx, Ne.symm hk⟩)⟩
  refine ⟨⟨hG, hP⟩, fun hc h0 => ⟨subset_antisymm hG fun x hx => ?_,
    subset_antisymm hP fun x hx => ?_⟩⟩
  · by_contra h
    exact win_not_lose hJ h0 hx (hP (by rw [← hc]; exact h))
  · by_contra h
    have : x ∈ G' := by
      by_contra h'
      exact h (by rw [← hc]; exact h')
    exact win_not_lose hJ h0 (hG this) hx

/-- **Page 33, Proposition, the closing parenthesis.** Under the hypotheses of its second part
(`G̃`, `P̃` complementary, `G₀(j) ∩ G₀(j') = ∅`), « et par suite » `G ∪ P = C`, so
`G₀(j) ∪ G₀(j') = C₀`. Condition 1) is asked of non-terminal positions only, as in `page33`. -/
@[montpellier "68, 33"]
theorem page33_union {j j' : J} (hjj : j ≠ j') (hJ : ∀ k, k = j ∨ k = j') {β : C → J}
    (hβ : Γ.IsAlternation β) (hno : Γ.NoInfinite) {G' P' : Set C}
    (h1 : ∀ x ∈ G', (Γ.R x).Nonempty → ∃ y ∈ Γ.R x, y ∈ P') (h2 : ∀ x ∈ P', Γ.R x ⊆ G')
    (h3 : ∀ x ∈ G', Γ.R x = ∅ → x ∈ Γ.G₀ (β x))
    (h4 : ∀ x ∈ P', Γ.R x = ∅ → ∀ k ≠ β x, x ∈ Γ.G₀ k) (hc : G'ᶜ = P')
    (h0 : Γ.G₀ j ∩ Γ.G₀ j' = ∅) :
    Γ.winSet β ∪ Γ.loseSet β = univ ∧ Γ.G₀ j ∪ Γ.G₀ j' = {x | Γ.R x = ∅} := by
  obtain ⟨hG, hP⟩ := (page33 hjj hJ hβ hno h1 h2 h3 h4).2 hc h0
  have hU : Γ.winSet β ∪ Γ.loseSet β = univ := by
    rw [← hG, ← hP, ← hc, union_compl_self]
  refine ⟨hU, subset_antisymm (union_subset (Γ.G₀_sub j) (Γ.G₀_sub j')) fun x hx => ?_⟩
  have hxU : x ∈ Γ.winSet β ∪ Γ.loseSet β := hU ▸ mem_univ x
  rcases hxU with hw | ⟨k, -, hk⟩
  · have hw' : x ∈ Γ.G (β x) := hw
    have h := (mem_G_terminal hx).1 hw'
    rcases hJ (β x) with he | he
    · exact Or.inl (he ▸ h)
    · exact Or.inr (he ▸ h)
  · have h := (mem_G_terminal hx).1 hk
    rcases hJ k with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h

/-- **Page 33, Corollary, corrected.** In an alternating two-player game without infinite
parties where `C₀` is the disjoint union of `G₀(j)` and `G₀(j')`, `(G, P)` is the only pair of
complementary sets satisfying 1)–4), condition 1) being asked of non-terminal positions only
(as written, it fails for `(G, P)` itself: `page33_cor_fails`). -/
@[montpellier "68, 33"]
theorem page33_cor {j j' : J} (hjj : j ≠ j') (hJ : ∀ k, k = j ∨ k = j') {β : C → J}
    (hβ : Γ.IsAlternation β) (hno : Γ.NoInfinite)
    (hC₀ : ∀ x, Γ.R x = ∅ → x ∈ Γ.G₀ j ∪ Γ.G₀ j') (h0 : Γ.G₀ j ∩ Γ.G₀ j' = ∅)
    (G' P' : Set C) :
    (G' = Γ.winSet β ∧ P' = Γ.loseSet β) ↔
      (G'ᶜ = P' ∧ (∀ x ∈ G', (Γ.R x).Nonempty → ∃ y ∈ Γ.R x, y ∈ P') ∧
        (∀ x ∈ P', Γ.R x ⊆ G') ∧ (∀ x ∈ G', Γ.R x = ∅ → x ∈ Γ.G₀ (β x)) ∧
          ∀ x ∈ P', Γ.R x = ∅ → ∀ k ≠ β x, x ∈ Γ.G₀ k) := by
  constructor
  swap
  · rintro ⟨hc, h1, h2, h3, h4⟩
    exact (page33 hjj hJ hβ hno h1 h2 h3 h4).2 hc h0
  rintro ⟨rfl, rfl⟩
  have hA : ∀ x, x ∈ Γ.G₀ j ↔ Γ.R x = ∅ ∧ x ∉ Γ.G₀ j' := fun x =>
    ⟨fun h => ⟨Γ.G₀_sub j h, fun h' => (eq_empty_iff_forall_notMem.1 h0) x ⟨h, h'⟩⟩,
      fun ⟨ht, h⟩ => (hC₀ x ht).resolve_right h⟩
  have hZ : ∀ x, x ∈ Γ.G j ∨ x ∈ Γ.G j' := fun x => by
    by_cases h : x ∈ Γ.G j'
    · exact Or.inr h
    · exact Or.inl ((page11 hjj hJ hno hA x).1 h)
  refine ⟨?_, fun x hx hne => (page32 hjj hJ hβ hne).1.1 hx, fun x hx y hy => ?_,
    fun x hx ht => (mem_G_terminal ht).1 hx, fun x ⟨k₀, hk₀, hx⟩ ht k hk => ?_⟩
  · ext x
    refine ⟨fun h => ?_, fun h hw => win_not_lose hJ h0 hw h⟩
    obtain ⟨k, hk⟩ := exists_ne hjj hJ (β x)
    have hk' : ∀ a, a = β x ∨ a = k := fun a => by
      by_cases ha : a = β x
      exacts [Or.inl ha, Or.inr (two_eq hJ ha hk)]
    rcases hZ x with hx | hx <;> rcases hk' _ with h' | h'
    · exact (h (show x ∈ Γ.G (β x) from h' ▸ hx)).elim
    · exact ⟨k, hk, h' ▸ hx⟩
    · exact (h (show x ∈ Γ.G (β x) from h' ▸ hx)).elim
    · exact ⟨k, hk, h' ▸ hx⟩
  · by_cases hne : (Γ.R x).Nonempty
    · exact (page32 hjj hJ hβ hne).2.1 hx hy
    · exact (hne ⟨y, hy⟩).elim
  · rw [two_eq hJ hk hk₀]
    exact (mem_G_terminal ht).1 hx

/-- The game of `page33_cor_fails`: one move `true → false`, `α̂ = id`,
`G₀(false) = {false}`, `G₀(true) = ∅`. -/
def ex33 : Game Bool Bool where
  R := fun x => {y | x = true ∧ y = false}
  α := id
  G₀ := fun k => {y | k = false ∧ y = false}
  G₀_sub := by
    rintro k y ⟨-, rfl⟩
    exact eq_empty_iff_forall_notMem.2 fun z hz => Bool.false_ne_true hz.1

/-- **Page 33, Corollary, as written.** « Il faut » fails: in the alternating game
`true → false` without infinite parties, with `C₀ = G₀(false) ⊔ G₀(true)`, the terminal
position `false` is winning for the player `α̂(false)`, so `(G, P)` does not satisfy 1) of the
page (« `∀ x ∈ G̃`, `∃ y ∈ R(x)`… », read the same in both transcriptions and on the
facsimile, unstruck). Corrected form: `page33_cor`. -/
@[montpellier "68, 33"]
theorem page33_cor_fails : ∃ (Γ : Game Bool Bool) (β : Bool → Bool), Γ.IsAlternation β ∧
    Γ.NoInfinite ∧ (∀ x, Γ.R x = ∅ → x ∈ Γ.G₀ true ∪ Γ.G₀ false) ∧
      Γ.G₀ true ∩ Γ.G₀ false = ∅ ∧ ¬ ∀ x ∈ Γ.winSet β, ∃ y ∈ Γ.R x, y ∈ Γ.loseSet β := by
  have hf : ex33.R false = ∅ :=
    eq_empty_iff_forall_notMem.2 fun z hz => Bool.false_ne_true hz.1
  refine ⟨ex33, id, ⟨fun _ _ => rfl, ?_⟩, ?_, ?_, ?_, fun h => ?_⟩
  · rintro x y ⟨rfl, rfl⟩; exact Bool.false_ne_true
  · rintro ⟨f, hf⟩
    exact Bool.false_ne_true ((hf 0).2.symm.trans (hf 1).1)
  · intro x hx
    cases x with
    | false => exact Or.inr ⟨rfl, rfl⟩
    | true => exact ((eq_empty_iff_forall_notMem.1 hx) false ⟨rfl, rfl⟩).elim
  · exact eq_empty_iff_forall_notMem.2 fun y ⟨h1, _⟩ => Bool.noConfusion h1.1
  · obtain ⟨y, hy, -⟩ := h false ((mem_G_terminal (Γ := ex33) hf).2 ⟨rfl, rfl⟩)
    exact Bool.false_ne_true hy.1

end Game

/-! ## Page 47: games with `N` players -/

/-- **Page 47, NB.** In a game where `j : C → J` gives the player whose turn it is and `σ` the
following configurations, a map `ρ : J → J` with `j(y) = ρ(j(x))` along every move is unique as
soon as every player has the turn at some configuration with a successor. -/
@[montpellier "68, 47"]
theorem page47 (pl : C → J) (σ : C → Set C) {ρ ρ' : J → J}
    (hρ : ∀ x, ∀ y ∈ σ x, pl y = ρ (pl x)) (hρ' : ∀ x, ∀ y ∈ σ x, pl y = ρ' (pl x))
    (h : ∀ k, ∃ x, (σ x).Nonempty ∧ pl x = k) : ρ = ρ' := by
  funext k
  obtain ⟨x, ⟨y, hy⟩, rfl⟩ := h k
  rw [← hρ x y hy, hρ' x y hy]

end Grothendieck.Folder68Games
