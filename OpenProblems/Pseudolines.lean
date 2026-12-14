/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder80Maps2
import Grothendieck.Attr

/-!
# Pseudoline arrangements: the dichotomy of pp. 20–24, the theorem of p. 24 and the numbering lemma

Section « Pseudoline arrangements » of the note on the open problems of the Montpellier notes
(`docs/problems/article.tex`) and the edition's article on folder 80 (`docs/bigon/article.tex`)
hold three questions of folder 80, stated below as `Prop`s in one setting, the combinatorial
pseudoline maps of `Grothendieck/Combinatorics/Folder80Maps2.lean` with finitely many flags and
lines:

* `Dichotomy` (pp. 20, 24, boxed; the article's Theorem 8): every bigon-free arrangement is
  `II_4` or contains `II_5`, `II′_{3,2}` or `III_6`. Proved, as
  `Grothendieck.Folder80Page24.dichotomy`, from
  `Grothendieck.Folder80Maps2.PseudolineMap.map_dichotomy` (the proof is the edition's).
* `Page24Theorem` (p. 24, the theorem from which the page derives the boxed statement), as
  written, with the hypothesis `N ≥ 5` that the page strikes and restores: false. Refuted, as
  `Grothendieck.Folder80Page24.not_page24Theorem`, by the map of six straight lines of the
  article's Example 12 (`Grothendieck.Folder80.six`).
* `NumberingLemma` (p. 28): proved, as `Grothendieck.Folder80Numbering.numberingLemma`
  (`Grothendieck/Combinatorics/Folder80Numbering.lean`).

The proofs are in `Grothendieck/Combinatorics/Folder80Page24.lean` and
`Grothendieck/Combinatorics/Folder80Numbering.lean`.

## The combinatorial setting

The questions are about arrangements of pseudolines in the real projective plane, a topological
notion. The `Prop`s quantify over `PseudolineMap`s instead: generalised maps of Euler
characteristic one whose flags are labelled by lines, each line passing once through each of its
vertices and two lines meeting at exactly one vertex. The cell decomposition of the projective
plane cut out by a topological arrangement is such a map, with the same lines, vertices and
incidences; this passage is standard and is argued in prose, not formalised (Mathlib has no
pseudolines). So `Dichotomy`, proved over all maps, gives the topological statement through that
passage. Conversely the map refuting `Page24Theorem` is the one cut out by six straight lines: its
tables were computed once from their coordinates, outside Lean, and Lean checks every axiom of a
`PseudolineMap` on them, and that its concurrent triples are exactly those of the six lines; that
it is the cell decomposition of those six lines is, again, the prose passage.

« Bigon-free » is `BigonFree`: every line carries at least three vertices. The article's
arrangements exclude pencils (all lines through one point), where every line carries one
vertex; `BigonFree` excludes them too.

## Not formalised

The passage from a topological arrangement to its map (above); the corrected theorem of page 24
(`II′_{3,2}` excluded as well, conclusion `III_6`) and the article's corollary on near-pencils.
Folders 80 and 154 are otherwise covered by `Grothendieck/Combinatorics/Folder80*.lean` and
`Grothendieck/Combinatorics/Folder154*.lean`.

## References

* the note on the open problems of the Montpellier notes (`docs/problems/article.tex`), section
  « Pseudoline arrangements »
* the edition's article on folder 80 (`docs/bigon/article.tex`), Theorem 8, Section « The
  statement of page 24 as written », Example 12
* A. Grothendieck, folder 80, pp. 20, 24, 28
-/

@[expose] public section


namespace OpenProblems.Pseudolines

open Grothendieck.Folder80Maps2

variable {D L : Type*}

/-- The vertices of the partial arrangement formed by the lines of `S`: the vertices of the map
through two distinct lines of `S`. -/
def PartialVtx (X : PseudolineMap D L) (S : Set L) : Type _ :=
  {v : X.M.Vtx // ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ X.On v a ∧ X.On v b}

/-- Incidence in the partial arrangement formed by the lines of `S`. -/
def PartialOn (X : PseudolineMap D L) (S : Set L) : PartialVtx X S → S → Prop :=
  fun v l => X.On v.val l.val

variable {P : Type*}

/-- The arrangement *is* a complete quadrangle `III_6`: it contains one, and has six lines (the
six lines joining its four vertices). -/
def IsIII6 (on : P → L → Prop) : Prop := HasIII6 on ∧ Nat.card L = 6

/-- The arrangement *is* `IV_7`, a complete quadrilateral with its three diagonals: seven lines,
four of them `a, b, c, d` in general position, and the other three `δ₁, δ₂, δ₃` through the
three pairs of opposite vertices `a ∩ b, c ∩ d`, `a ∩ c, b ∩ d`, `a ∩ d, b ∩ c`. -/
def IsIV7 (on : P → L → Prop) : Prop :=
  Nat.card L = 7 ∧ ∃ a b c d δ₁ δ₂ δ₃ : L, GP4 on a b c d ∧ C on a b δ₁ ∧ C on c d δ₁ ∧
    C on a c δ₂ ∧ C on b d δ₂ ∧ C on a d δ₃ ∧ C on b c δ₃ ∧
    ∀ m, m = a ∨ m = b ∨ m = c ∨ m = d ∨ m = δ₁ ∨ m = δ₂ ∨ m = δ₃

/-- **The dichotomy** (folder 80, pp. 20 and 24, boxed; the edition's article on folder 80,
Theorem 8): every bigon-free arrangement of pseudolines either is `II_4` (four pseudolines in
general position) or contains `II_5` (five in general position), `II′_{3,2}` (a pencil of three
and a pencil of two, without the line joining their centres) or `III_6` (a complete
quadrangle).

Status: true, proved as `Grothendieck.Folder80Page24.dichotomy` from
`Grothendieck.Folder80Maps2.PseudolineMap.map_dichotomy` (the proof is the edition's; the page
derives the statement from `Page24Theorem`, which is false). Choices: the arrangement is a
combinatorial `PseudolineMap` with finitely many flags and lines (see the module docstring for
the passage from topological arrangements, which is prose); bigon-free is `BigonFree`, every
line carries at least three vertices, which also excludes the pencils; the configurations are
those of `Grothendieck/Combinatorics/Folder80Maps2.lean`, read on the incidence `X.On`. -/
@[montpellier "80, 20, 24"]
def Dichotomy : Prop :=
  ∀ {D L : Type} [Fintype D] [Finite L] (X : PseudolineMap D L), BigonFree X.On →
    IsII4 X.On ∨ HasII5 X.On ∨ HasII32 X.On ∨ HasIII6 X.On

/-- **The theorem of page 24, as written** (folder 80, p. 24): if there are no two vertices such
that every pseudoline passes through one of them, if the number `N` of pseudolines is at least
`5` (« sinon c'est le cas `II_4` »; the clause is struck, then restored by a row of dashes), and
if the arrangement contains no `II_5`, then it is a complete quadrangle `III_6` or a complete
quadrilateral with its three diagonals, `IV_7`.

Status: false, refuted as `Grothendieck.Folder80Page24.not_page24Theorem` by the six straight
lines of the edition's Example 12 (`Grothendieck.Folder80.six`: a triangle and one more line
through each vertex), which satisfy every hypothesis, `N = 6` included, and are neither `III_6`
nor `IV_7`. They contain a `II′_{3,2}`, so the boxed `Dichotomy` stands; with `II′_{3,2}`
excluded as well and `IV_7` dropped from the conclusion, the statement is true (the article,
Section « The statement of page 24 as written »; not formalised). Choices: as for `Dichotomy`;
« two vertices » are two distinct vertices; « is of type `III_6`, `IV_7` » is `IsIII6`,
`IsIV7`. -/
@[montpellier "80, 24"]
def Page24Theorem : Prop :=
  ∀ {D L : Type} [Fintype D] [Finite L] (X : PseudolineMap D L),
    (¬∃ p q : X.M.Vtx, p ≠ q ∧ ∀ l, X.On p l ∨ X.On q l) → 5 ≤ Nat.card L → ¬HasII5 X.On →
      IsIII6 X.On ∨ IsIV7 X.On

/-- **The numbering lemma** (folder 80, p. 28; the proof is the edition's, in the note's
Proposition of § Pseudoline arrangements). The lines of a bigon-free pseudoline map can be
numbered `ℓ₀, ℓ₁, …` so that the first four form a `II_4` or the first six a complete quadrangle
`III_6`, and every partial arrangement `{ℓ₀, …, ℓ_{k-1}}` from there on is bigon-free.

Status: proved, as `Grothendieck.Folder80Numbering.numberingLemma`
(`Grothendieck/Combinatorics/Folder80Numbering.lean`). Choices: the arrangement is a combinatorial
`PseudolineMap` of `Grothendieck/Combinatorics/Folder80Maps2.lean` with finitely many flags and
lines; the partial arrangements are read on the incidence (`PartialOn`), a vertex of the partial
arrangement being a vertex of the map met by two of its lines. -/
@[montpellier "80, 28"]
def NumberingLemma : Prop :=
  ∀ {D L : Type} [Fintype D] [Finite L] (X : PseudolineMap D L), BigonFree X.On →
    ∃ (n : ℕ) (e : Fin n ≃ L) (k₀ : ℕ),
      ((k₀ = 4 ∧ IsII4 (PartialOn X (e '' {i | (i : ℕ) < 4}))) ∨
        (k₀ = 6 ∧ HasIII6 (PartialOn X (e '' {i | (i : ℕ) < 6})))) ∧
      ∀ k, k₀ ≤ k → k ≤ n → BigonFree (PartialOn X (e '' {i | (i : ℕ) < k}))

end OpenProblems.Pseudolines
