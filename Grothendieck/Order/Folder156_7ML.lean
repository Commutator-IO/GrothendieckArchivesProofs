/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_7
import Grothendieck.Attr

/-!
# Folder 156-7, pages 24–34 and 91–98: the axioms ML, and the theorem on the `S_A`

The modernised reading `transcripts/156-7/156-7.modern.tex` (chapter VII, « Analysis situs
(troisième mouture) », 23–26 June 1986) reconstructs, on pages 24 to 38, an atelier from its
multistrates `𝓜`, their two orders `≤`, `≪`, the lieux `𝓛` (the elements of `𝓜` minimal for
`≪`) and a disjunction `∥` between lieux, subject to six axioms ML 0 to ML 5 (final numbering
of page 34). This draft is kept apart from the others: `ML` is its own structure, unrelated to
the At of folder 156-6 (`Grothendieck.Folder156_6.Atelier`), to the C of 156-4 or to the Mag of
156-8.

## The structure `ML`

`≤` is the order of `𝓜`, `≪` the field `ll` (an order), `∥` the field `par`.
* ML 0: `X ≤ Y ⇒ X ≪ Y`.
* ML 1 (« raffinements induits »): for `Z ≪ X ≥ X'` and a lieu `x ≪ Z`, `x ≪ X'`, there is
  `Z' ≤ Z` with `Z' ≪ X'` and `x ≪ Z'`; if moreover `Z ≤ X`, one can take `Z' ≤ X'`.
* ML 2 (divisibility): `omb(X)° ≠ ∅`. ML 3: a lieu `x ≪ X` is interior to some `X' ≤ X`.
* ML 4: `∥` is symmetric and antireflexive. It is a relation on `𝓜` here, of which only the
  values on lieux enter; the page has it on `𝓛`.
* ML 5: for `Y ≤ X`, `y ∈ omb Y` and `x ∈ omb X ∖ omb Y`, `x ∥ y`.

`omb X` is the set of lieux `x ≪ X`, `X ≪̊ Y` the interior refinement (`X ≪ Y`, and
`X ≪ Y' ≤ Y ⇒ Y' = Y`, page 25), `omb(X)°` the lieux `x ≪̊ X`, and compatibility is *defined*
by formula (1) of page 29: `X ≬ Y` iff `x ∥ y` for all `x ∈ omb X ∖ omb L`,
`y ∈ omb Y ∖ omb L`, `omb L` being the union of the `omb Z`, `Z ≤ X, Y` (`ML.Compat`).

## Main results, in page order (inventory numbers)

* 7.4, p. 25, Lemme 1: `ML.lemme1`. For `X`, `Y` under a common element — hypothesis added by
  the reading: the page's hypothesis is illegible, its proof applies ML 1 to `X ≤ W ≥ Y`, and
  the reprise of page 40 states it — `X ≤ Y`, `X ≪ Y`, `omb X ⊂ omb Y`, `omb(X)° ⊂ omb Y`,
  `omb(X)° ∩ omb Y ≠ ∅` are equivalent.
* 7.5, p. 26, Corollaire: `ML.cor26` (distinct such strates have disjoint interiors) and
  `ML.ml3_isLeast` (the NB: the strate of ML 3 is the least strate refined by `x`).
* 7.6, p. 27, Lemme 2: `ML.lemme2_ll`, `ML.lemme2`.
* 7.7, pp. 28–29, Corollaires 1–4: `ML.cor1_28`, `ML.cor2_28`, `ML.cor3_28`, `ML.cor4_29`; the
  last is At 7 (`≪̊` is transitive).
* 7.8, p. 29, Lemme 3: `ML.lemme3` (two strates of one multistrate are compatible).
* 7.9, p. 30, Lemme 4: `ML.lemme4` (Lemme 1 under `X ≬ Y`).
* 7.10, pp. 30–31, Lemme 5: `ML.lemme5` (compatibility is hereditary).
* 7.11, p. 32, Lemme 6 and its corollary: `ML.lemme6`, `ML.lemme6_cor`.
* 7.12, p. 32, Lemme 7 a): `ML.lemme7` (for lieux, `x ≬ y` iff `x = y` or `x ∥ y`).
* 7.13, p. 33, Lemme 8: `ML.lemme8` (disjunction in the atelier built from the data, `X ≬ Y`
  with no common strate, is At L 2: all lieux pairwise `∥`).
* 7.23, p. 93, Théorème, and its proof pp. 94–97. Page 96 sees the theorem as a case of a
  formal *Lemme*: `∥` symmetric antireflexive on `𝓜`, non-empty parts `Aᵢ` pairwise `∥`, and
  `S_J = Supp (⋃_{i ∈ J} Aᵢ)` (in the theorem, `I = F̃`, `A_X = X°`; hypothesis a) is the
  divisibility At L 1, hypothesis b) is Lemme 4 of page 95). Proved for the formal lemma:
  (a) `thm93_a` (`S_J ⊂ S_K ⟺ J ⊂ K`, by Lemmes 1 and 2 of page 97: `lemme97_1`,
  `lemme97_2`); (b) for suprema, `thm93_sup`; (d) `thm93_d`, from the corollary of Lemme 1 of
  page 89 taken as hypothesis, as page 94 does. Refuted for the formal lemma: (b) for infima,
  `thm93_inf_false` (a graph on five points, three singletons); (c), `thm93_diff_false` on the
  path of page 98 (Lemme 3 of page 97 is the difference formula, `path_lemma3_false`) and
  `thm93_diff_false_cycle` on the five-cycle.
  In each of these graphs the cliques form an atelier whose multistrates are the points, with
  `≤` and `≪` equality on them; there `X° = {X}`, so `S_A = Supp A` and the formal lemma *is*
  the theorem. That these ateliers satisfy At 1 to At 7 and At L 1 to At L 3 of the third
  mouture is checked in Book V, *Tame topology and finite figures*, working version of
  15 December 2026, chapter `06af_support_counterexamples.tex` (AI-produced, no human review),
  for the path and the five-cycle; it is not checked in Lean here, the ateliers of the third
  mouture being not encoded.
* 7.24, p. 94, Lemme 3: `lemme97_1` is its formal form (`X° ⊂ S_B ⇒ X ∈ B`), from a) and b);
  in an atelier it rests on Lemme 4, not formalised here.

## Not formalised here

7.1 to 7.3 (pp. 8, 21: they need the restrictions `F_P` of the third mouture), 7.14 (the
Théorème-Scholie itself: the construction of the atelier `Φ` of page 35 and the converse; its
lemmas 1 to 8 are above), 7.15 to 7.18, 7.20 to 7.22, 7.25 (Lemme 4 of page 95, which needs
At D and the restrictions), 7.27 to 7.32.

## Where the two transcriptions differ

Page 29 calls « ML 0 » the symmetry of `∥` and page 30 « ML 4 » the disjunction of lieux;
page 34 renumbers, and both transcriptions agree on that renumbering. On page 34 the footnote
« l'axiome ML 4 est vide » is read the same way in both; with the numbering of page 34 it is
ML 5 that is vacuous when `≤` is discrete.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VII, « Analysis situs (troisième
  mouture) » (23–26 June 1986), Folder 156-7, pp. 24–35, 89–98 (reading
  `transcripts/156-7/156-7.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_7

/-- The data `(𝓜, ≤, ≪, ∥)` of pages 24–34 with the axioms ML 0 to ML 5 of page 34. -/
@[montpellier "156-7, 25–34"]
structure ML (M : Type*) [PartialOrder M] where
  /-- The refinement `≪`. -/
  ll : M → M → Prop
  /-- `≪` is reflexive. -/
  ll_refl : ∀ X : M, ll X X
  /-- `≪` is transitive. -/
  ll_trans : ∀ X Y Z : M, ll X Y → ll Y Z → ll X Z
  /-- `≪` is antisymmetric. -/
  ll_antisymm : ∀ X Y : M, ll X Y → ll Y X → X = Y
  /-- The disjunction `∥` (only its values on lieux matter). -/
  par : M → M → Prop
  /-- ML 0. -/
  ml0 : ∀ X Y : M, X ≤ Y → ll X Y
  /-- ML 1, raffinements induits. -/
  ml1 : ∀ Z X X' x : M, ll Z X → X' ≤ X → (∀ y, ll y x → y = x) → ll x Z → ll x X' →
    (∃ Z', Z' ≤ Z ∧ ll Z' X' ∧ ll x Z') ∧ (Z ≤ X → ∃ Z', Z' ≤ Z ∧ Z' ≤ X' ∧ ll x Z')
  /-- ML 2, divisibility: every `X` has a lieu `x ≪̊ X`. -/
  ml2 : ∀ X : M, ∃ x, (∀ y, ll y x → y = x) ∧ ll x X ∧ ∀ X', X' ≤ X → ll x X' → X' = X
  /-- ML 3: a lieu `x ≪ X` is an interior refinement of some `X' ≤ X`. -/
  ml3 : ∀ X x : M, (∀ y, ll y x → y = x) → ll x X →
    ∃ X', X' ≤ X ∧ ll x X' ∧ ∀ X'', X'' ≤ X' → ll x X'' → X'' = X'
  /-- ML 4: `∥` is symmetric and antireflexive. -/
  ml4 : ∀ x y : M, par x y → par y x ∧ x ≠ y
  /-- ML 5, disjunction of lieux. -/
  ml5 : ∀ X Y y x : M, Y ≤ X → (∀ z, ll z y → z = y) → ll y Y → (∀ z, ll z x → z = x) →
    ll x X → ¬ ll x Y → par x y

namespace ML

variable {M : Type*} [PartialOrder M] (D : ML M)

/-- A lieu: an element minimal for `≪`. -/
def IsLieu (x : M) : Prop := ∀ y, D.ll y x → y = x

/-- The interior refinement `Y ≪̊ X` (page 25): `Y ≪ X`, and `Y ≪ X' ≤ X ⇒ X' = X`. -/
def IntLl (Y X : M) : Prop := D.ll Y X ∧ ∀ X', X' ≤ X → D.ll Y X' → X' = X

/-- `omb X`: the lieux refining `X`. -/
def omb (X : M) : Set M := {x | D.IsLieu x ∧ D.ll x X}

/-- `omb(X)°`: the lieux interior refinements of `X`. -/
def ombInt (X : M) : Set M := {x | D.IsLieu x ∧ D.IntLl x X}

/-- `omb L` for `L = X ∩ Y`: the union of the `omb Z`, `Z ≤ X, Y`. -/
def ombL (X Y : M) : Set M := {x | ∃ Z, Z ≤ X ∧ Z ≤ Y ∧ x ∈ D.omb Z}

/-- Formula (1) of page 29: the compatibility `X ≬ Y` defined by the lieux. -/
@[montpellier "156-7, 29"]
def Compat (X Y : M) : Prop :=
  ∀ x ∈ D.omb X, x ∉ D.ombL X Y → ∀ y ∈ D.omb Y, y ∉ D.ombL X Y → D.par x y

variable {D}

theorem ombInt_subset_omb {X : M} : D.ombInt X ⊆ D.omb X := fun _ hx => ⟨hx.1, hx.2.1⟩

theorem ombL_comm {X Y : M} : D.ombL X Y = D.ombL Y X := by
  ext x
  exact ⟨fun ⟨Z, h1, h2, h3⟩ => ⟨Z, h2, h1, h3⟩, fun ⟨Z, h1, h2, h3⟩ => ⟨Z, h2, h1, h3⟩⟩

theorem compat_comm {X Y : M} (h : D.Compat X Y) : D.Compat Y X := by
  intro y hy hyL x hx hxL
  rw [ombL_comm] at hyL hxL
  exact (D.ml4 _ _ (h x hx hxL y hy hyL)).1

theorem nonempty_ombInt (X : M) : (D.ombInt X).Nonempty := by
  obtain ⟨x, hx, h1, h2⟩ := D.ml2 X
  exact ⟨x, hx, h1, h2⟩

theorem mem_omb_of_le {X Y x : M} (hx : x ∈ D.omb X) (h : X ≤ Y) : x ∈ D.omb Y :=
  ⟨hx.1, D.ll_trans _ _ _ hx.2 (D.ml0 _ _ h)⟩

/-- The key step of Lemme 1: under a common bound, `omb(X)° ∩ omb Y ≠ ∅ ⇒ X ≤ Y` (ML 1). -/
theorem le_of_ombInt_of_bound {X Y W x : M} (hXW : X ≤ W) (hYW : Y ≤ W)
    (hxX : x ∈ D.ombInt X) (hxY : x ∈ D.omb Y) : X ≤ Y := by
  obtain ⟨Z', hZ'X, hZ'Y, hxZ'⟩ :=
    (D.ml1 X W Y x (D.ml0 _ _ hXW) hYW hxX.1 hxX.2.1 hxY.2).2 hXW
  have : Z' = X := hxX.2.2 Z' hZ'X hxZ'
  exact this ▸ hZ'Y

/-- Page 25, Lemme 1: for `X`, `Y` under a common element, (i) `X ≤ Y`, (ii) `X ≪ Y`,
(ii bis) `omb X ⊂ omb Y`, (iii) `omb(X)° ⊂ omb Y`, (iv) `omb(X)° ∩ omb Y ≠ ∅` are
equivalent. -/
@[montpellier "156-7, 25"]
theorem lemme1 {X Y W : M} (hXW : X ≤ W) (hYW : Y ≤ W) :
    (X ≤ Y ↔ D.ll X Y) ∧ (X ≤ Y ↔ D.omb X ⊆ D.omb Y) ∧ (X ≤ Y ↔ D.ombInt X ⊆ D.omb Y) ∧
      (X ≤ Y ↔ (D.ombInt X ∩ D.omb Y).Nonempty) := by
  have h1 : X ≤ Y → D.ll X Y := D.ml0 X Y
  have h2 : D.ll X Y → D.omb X ⊆ D.omb Y := fun h x hx => ⟨hx.1, D.ll_trans _ _ _ hx.2 h⟩
  have h3 : D.omb X ⊆ D.omb Y → D.ombInt X ⊆ D.omb Y := fun h => ombInt_subset_omb.trans h
  have h4 : D.ombInt X ⊆ D.omb Y → (D.ombInt X ∩ D.omb Y).Nonempty := fun h => by
    obtain ⟨x, hx⟩ := nonempty_ombInt (D := D) X
    exact ⟨x, hx, h hx⟩
  have h5 : (D.ombInt X ∩ D.omb Y).Nonempty → X ≤ Y := fun ⟨_, hxX, hxY⟩ =>
    le_of_ombInt_of_bound hXW hYW hxX hxY
  exact ⟨⟨h1, fun h => h5 (h4 (h3 (h2 h)))⟩, ⟨fun h => h2 (h1 h), fun h => h5 (h4 (h3 h))⟩,
    ⟨fun h => h3 (h2 (h1 h)), fun h => h5 (h4 h)⟩, ⟨fun h => h4 (h3 (h2 (h1 h))), h5⟩⟩

/-- Page 26, Corollaire: under a common bound, `omb(X)° ∩ omb(Y)° ≠ ∅ ⇒ X = Y`. -/
@[montpellier "156-7, 26"]
theorem cor26 {X Y W : M} (hXW : X ≤ W) (hYW : Y ≤ W)
    (h : (D.ombInt X ∩ D.ombInt Y).Nonempty) : X = Y := by
  obtain ⟨x, hxX, hxY⟩ := h
  exact le_antisymm (le_of_ombInt_of_bound hXW hYW hxX (ombInt_subset_omb hxY))
    (le_of_ombInt_of_bound hYW hXW hxY (ombInt_subset_omb hxX))

/-- Page 26, NB: the strate `X'` of ML 3 is the least `X'' ≤ X` refined by `x`. -/
@[montpellier "156-7, 26"]
theorem ml3_isLeast {X X' x : M} (hX' : X' ≤ X) (hx : x ∈ D.ombInt X') :
    IsLeast {X'' | X'' ≤ X ∧ D.ll x X''} X' :=
  ⟨⟨hX', hx.2.1⟩, fun _ hX'' => le_of_ombInt_of_bound hX' hX''.1 hx ⟨hx.1, hX''.2⟩⟩

/-- Page 27, Lemme 2, first part: if `Z ≪ X ≥ X'` and a lieu `x ≪̊ Z` refines `X'`, then
`Z ≪ X'`. -/
@[montpellier "156-7, 27"]
theorem lemme2_ll {Z X X' x : M} (hZX : D.ll Z X) (hX' : X' ≤ X) (hx : x ∈ D.ombInt Z)
    (hxX' : D.ll x X') : D.ll Z X' := by
  obtain ⟨Z', hZ'Z, hZ'X', hxZ'⟩ := (D.ml1 Z X X' x hZX hX' hx.1 hx.2.1 hxX').1
  have : Z' = Z := hx.2.2 Z' hZ'Z hxZ'
  exact this ▸ hZ'X'

/-- Page 27, Lemme 2: if `Z ≪ X ≥ X'` and a lieu `x ≪̊ Z` refines `X'`, then
`x ≪̊ X' ⟺ Z ≪̊ X'`. -/
@[montpellier "156-7, 27"]
theorem lemme2 {Z X X' x : M} (hZX : D.ll Z X) (hX' : X' ≤ X) (hx : x ∈ D.ombInt Z)
    (hxX' : D.ll x X') : D.IntLl x X' ↔ D.IntLl Z X' := by
  constructor
  · intro h
    exact ⟨lemme2_ll hZX hX' hx hxX', fun X'' hX'' hZX'' =>
      h.2 X'' hX'' (D.ll_trans _ _ _ hx.2.1 hZX'')⟩
  · intro h
    exact ⟨hxX', fun X'' hX'' hxX'' =>
      h.2 X'' hX'' (lemme2_ll hZX (hX''.trans hX') hx hxX'')⟩

/-- Page 28, Corollaire 1: every `Z ≪ X` is an interior refinement of some `X' ≤ X`. -/
@[montpellier "156-7, 28"]
theorem cor1_28 {Z X : M} (hZX : D.ll Z X) : ∃ X', X' ≤ X ∧ D.IntLl Z X' := by
  obtain ⟨x, hx⟩ := nonempty_ombInt (D := D) Z
  obtain ⟨X', hX'X, hxX', hint⟩ := D.ml3 X x hx.1 (D.ll_trans _ _ _ hx.2.1 hZX)
  exact ⟨X', hX'X, (lemme2 hZX hX'X hx hxX').1 ⟨hxX', hint⟩⟩

/-- Page 28, Corollaire 2: for `Z ≪ X ≥ X'`, (i) `Z ≪ X'`, (i bis) `omb Z ⊂ omb X'`,
(ii) `omb(Z)° ⊂ omb X'`, (iii) `omb(Z)° ∩ omb X' ≠ ∅` are equivalent. -/
@[montpellier "156-7, 28"]
theorem cor2_28 {Z X X' : M} (hZX : D.ll Z X) (hX' : X' ≤ X) :
    (D.ll Z X' ↔ D.omb Z ⊆ D.omb X') ∧ (D.ll Z X' ↔ D.ombInt Z ⊆ D.omb X') ∧
      (D.ll Z X' ↔ (D.ombInt Z ∩ D.omb X').Nonempty) := by
  have h1 : D.ll Z X' → D.omb Z ⊆ D.omb X' := fun h x hx => ⟨hx.1, D.ll_trans _ _ _ hx.2 h⟩
  have h2 : D.omb Z ⊆ D.omb X' → D.ombInt Z ⊆ D.omb X' := fun h => ombInt_subset_omb.trans h
  have h3 : D.ombInt Z ⊆ D.omb X' → (D.ombInt Z ∩ D.omb X').Nonempty := fun h => by
    obtain ⟨x, hx⟩ := nonempty_ombInt (D := D) Z
    exact ⟨x, hx, h hx⟩
  have h4 : (D.ombInt Z ∩ D.omb X').Nonempty → D.ll Z X' := fun ⟨_, hxZ, hxX'⟩ =>
    lemme2_ll hZX hX' hxZ hxX'.2
  exact ⟨⟨h1, fun h => h4 (h3 (h2 h))⟩, ⟨fun h => h2 (h1 h), fun h => h4 (h3 h)⟩,
    ⟨fun h => h3 (h2 (h1 h)), h4⟩⟩

/-- Page 28, Corollaire 3: for `Z ≪ X ≥ X'`, (i) `Z ≪̊ X'`, (ii) `omb(Z)° ⊂ omb(X')°`,
(iii) `omb(Z)° ∩ omb(X')° ≠ ∅`, (v) `X'` is the least element of `{X'' ≤ X | Z ≪ X''}` are
equivalent; (iv), minimality, is (i) by definition. -/
@[montpellier "156-7, 28–29"]
theorem cor3_28 {Z X X' : M} (hZX : D.ll Z X) (hX' : X' ≤ X) :
    (D.IntLl Z X' ↔ D.ombInt Z ⊆ D.ombInt X') ∧
      (D.IntLl Z X' ↔ (D.ombInt Z ∩ D.ombInt X').Nonempty) ∧
      (D.IntLl Z X' ↔ IsLeast {X'' | X'' ≤ X ∧ D.ll Z X''} X') := by
  have h1 : D.IntLl Z X' → D.ombInt Z ⊆ D.ombInt X' := fun h x hx =>
    ⟨hx.1, (lemme2 hZX hX' hx (D.ll_trans _ _ _ hx.2.1 h.1)).2 h⟩
  have h2 : D.ombInt Z ⊆ D.ombInt X' → (D.ombInt Z ∩ D.ombInt X').Nonempty := fun h => by
    obtain ⟨x, hx⟩ := nonempty_ombInt (D := D) Z
    exact ⟨x, hx, h hx⟩
  have h3 : (D.ombInt Z ∩ D.ombInt X').Nonempty →
      IsLeast {X'' | X'' ≤ X ∧ D.ll Z X''} X' := by
    rintro ⟨x, hxZ, hxX'⟩
    refine ⟨⟨hX', lemme2_ll hZX hX' hxZ hxX'.2.1⟩, fun X'' hX'' => ?_⟩
    exact le_of_ombInt_of_bound hX' hX''.1 hxX' ⟨hxZ.1, D.ll_trans _ _ _ hxZ.2.1 hX''.2⟩
  have h4 : IsLeast {X'' | X'' ≤ X ∧ D.ll Z X''} X' → D.IntLl Z X' := fun h =>
    ⟨h.1.2, fun X'' hX'' hZX'' => le_antisymm hX'' (h.2 ⟨hX''.trans hX', hZX''⟩)⟩
  exact ⟨⟨h1, fun h => h4 (h3 (h2 h))⟩, ⟨fun h => h2 (h1 h), fun h => h4 (h3 h)⟩,
    ⟨fun h => h3 (h2 (h1 h)), h4⟩⟩

/-- Page 29, Corollaire 4 (At 7): the interior refinement is transitive. -/
@[montpellier "156-7, 29"]
theorem cor4_29 {X Y Z : M} (hXY : D.IntLl X Y) (hYZ : D.IntLl Y Z) : D.IntLl X Z := by
  have hXZ : D.ll X Z := D.ll_trans _ _ _ hXY.1 hYZ.1
  have h1 := ((cor3_28 hXY.1 le_rfl).1).1 hXY
  have h2 := ((cor3_28 hYZ.1 le_rfl).1).1 hYZ
  exact ((cor3_28 hXZ le_rfl).1).2 (h1.trans h2)

/-- Under a common bound, a lieu of `X` and `Y` is in `omb L` (ML 1). -/
theorem mem_ombL_of_bound {X Y W x : M} (hXW : X ≤ W) (hYW : Y ≤ W) (hxX : x ∈ D.omb X)
    (hxY : x ∈ D.omb Y) : x ∈ D.ombL X Y := by
  obtain ⟨Z', hZ'X, hZ'Y, hxZ'⟩ :=
    (D.ml1 X W Y x (D.ml0 _ _ hXW) hYW hxX.1 hxX.2 hxY.2).2 hXW
  exact ⟨Z', hZ'X, hZ'Y, hxX.1, hxZ'⟩

/-- Page 29, Lemme 3: two strates of one multistrate are compatible. -/
@[montpellier "156-7, 29–30"]
theorem lemme3 {X Y W : M} (hXW : X ≤ W) (hYW : Y ≤ W) : D.Compat X Y := by
  intro x hx hxL y hy _
  refine D.ml5 W Y y x hYW hy.1 hy.2 hx.1 (D.ll_trans _ _ _ hx.2 (D.ml0 _ _ hXW)) fun hxY => ?_
  exact hxL (mem_ombL_of_bound hXW hYW hx ⟨hx.1, hxY⟩)

/-- Under `X ≬ Y`, a common lieu of `X` and `Y` is in `omb L` (antireflexivity of `∥`). -/
theorem mem_ombL_of_compat {X Y x : M} (h : D.Compat X Y) (hxX : x ∈ D.omb X)
    (hxY : x ∈ D.omb Y) : x ∈ D.ombL X Y := by
  by_contra hx
  exact (D.ml4 x x (h x hxX hx x hxY hx)).2 rfl

/-- Page 30, Lemme 4: under `X ≬ Y`, the conditions of Lemme 1 are equivalent. -/
@[montpellier "156-7, 30"]
theorem lemme4 {X Y : M} (h : D.Compat X Y) :
    (X ≤ Y ↔ D.ll X Y) ∧ (X ≤ Y ↔ D.omb X ⊆ D.omb Y) ∧ (X ≤ Y ↔ D.ombInt X ⊆ D.omb Y) ∧
      (X ≤ Y ↔ (D.ombInt X ∩ D.omb Y).Nonempty) := by
  have h1 : X ≤ Y → D.ll X Y := D.ml0 X Y
  have h2 : D.ll X Y → D.omb X ⊆ D.omb Y := fun h x hx => ⟨hx.1, D.ll_trans _ _ _ hx.2 h⟩
  have h3 : D.omb X ⊆ D.omb Y → D.ombInt X ⊆ D.omb Y := fun h => ombInt_subset_omb.trans h
  have h4 : D.ombInt X ⊆ D.omb Y → (D.ombInt X ∩ D.omb Y).Nonempty := fun h => by
    obtain ⟨x, hx⟩ := nonempty_ombInt (D := D) X
    exact ⟨x, hx, h hx⟩
  have h5 : (D.ombInt X ∩ D.omb Y).Nonempty → X ≤ Y := by
    rintro ⟨x, hxX, hxY⟩
    obtain ⟨Z, hZX, hZY, hxZ⟩ := mem_ombL_of_compat h (ombInt_subset_omb hxX) hxY
    have : Z = X := hxX.2.2 Z hZX hxZ.2
    exact this ▸ hZY
  exact ⟨⟨h1, fun h => h5 (h4 (h3 (h2 h)))⟩, ⟨fun h => h2 (h1 h), fun h => h5 (h4 (h3 h))⟩,
    ⟨fun h => h3 (h2 (h1 h)), fun h => h5 (h4 h)⟩, ⟨fun h => h4 (h3 (h2 (h1 h))), h5⟩⟩

/-- The second case of Lemme 5: a lieu `x` of `X' ≤ X` lying in `omb (X ∩ Y)` and outside
`omb (X' ∩ Y')` is disjoint from every lieu of `Y' ≤ Y` (ML 1, ML 5). -/
theorem par_of_mem_ombL {X Y X' Y' x y : M} (hX' : X' ≤ X) (hY' : Y' ≤ Y)
    (hxL : x ∈ D.ombL X Y) (hx : x ∈ D.omb X') (hxL' : x ∉ D.ombL X' Y')
    (hy : y ∈ D.omb Y') : D.par x y := by
  obtain ⟨Z, hZX, hZY, hxZ⟩ := hxL
  obtain ⟨S, hSZ, hSX', hxS⟩ := (D.ml1 Z X X' x (D.ml0 _ _ hZX) hX' hx.1 hxZ.2 hx.2).2 hZX
  have hSY : S ≤ Y := hSZ.trans hZY
  refine D.ml5 Y Y' y x hY' hy.1 hy.2 hx.1 (D.ll_trans _ _ _ hxS (D.ml0 _ _ hSY))
    fun hxY' => ?_
  obtain ⟨T, hTS, hTY', hxT⟩ := (D.ml1 S Y Y' x (D.ml0 _ _ hSY) hY' hx.1 hxS hxY').2 hSY
  exact hxL' ⟨T, hTS.trans hSX', hTY', hx.1, hxT⟩

/-- Pages 30–31, Lemme 5: compatibility is hereditary, `X ≬ Y`, `X' ≤ X`, `Y' ≤ Y` ⇒
`X' ≬ Y'`. -/
@[montpellier "156-7, 30–31"]
theorem lemme5 {X Y X' Y' : M} (h : D.Compat X Y) (hX' : X' ≤ X) (hY' : Y' ≤ Y) :
    D.Compat X' Y' := by
  intro x hx hxL' y hy hyL'
  by_cases hxL : x ∈ D.ombL X Y
  · exact par_of_mem_ombL hX' hY' hxL hx hxL' hy
  by_cases hyL : y ∈ D.ombL X Y
  · rw [ombL_comm] at hyL hxL' hyL'
    exact (D.ml4 _ _ (par_of_mem_ombL hY' hX' hyL hy hyL' hx)).1
  exact h x (mem_omb_of_le hx hX') hxL y (mem_omb_of_le hy hY') hyL

/-- Page 32, Corollaire of Lemme 6: if `X ≬ Y`, `Z ≪̊ X` and `Z ≪ Y`, then `X ≤ Y`. -/
@[montpellier "156-7, 32"]
theorem lemme6_cor {X Y Z : M} (h : D.Compat X Y) (hZX : D.IntLl Z X) (hZY : D.ll Z Y) :
    X ≤ Y := by
  obtain ⟨x, hx⟩ := nonempty_ombInt (D := D) Z
  have hxX : x ∈ D.ombInt X := ⟨hx.1, cor4_29 hx.2 hZX⟩
  exact ((lemme4 h).2.2.2).2 ⟨x, hxX, hx.1, D.ll_trans _ _ _ hx.2.1 hZY⟩

/-- Page 32, Lemme 6 (`At_𝓜 4 b)`): `Z ≪̊ X`, `Z ≪̊ Y`, `X ≬ Y` ⇒ `X = Y`. -/
@[montpellier "156-7, 32"]
theorem lemme6 {X Y Z : M} (h : D.Compat X Y) (hZX : D.IntLl Z X) (hZY : D.IntLl Z Y) :
    X = Y :=
  le_antisymm (lemme6_cor h hZX hZY.1) (lemme6_cor (compat_comm h) hZY hZX.1)

theorem omb_of_isLieu {x : M} (hx : D.IsLieu x) : D.omb x = {x} := by
  ext y
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hyx⟩
    exact hx y hyx
  · rintro rfl
    exact ⟨hx, D.ll_refl y⟩

/-- Page 32, Lemme 7 a): for two lieux, `x ≬ y` iff `x = y` or `x ∥ y`. -/
@[montpellier "156-7, 32"]
theorem lemme7 {x y : M} (hx : D.IsLieu x) (hy : D.IsLieu y) :
    D.Compat x y ↔ x = y ∨ D.par x y := by
  constructor
  · intro h
    by_cases hxy : x = y
    · exact Or.inl hxy
    · have hL : ∀ z, z ∉ D.ombL x y := by
        rintro z ⟨Z, hZx, hZy, -⟩
        exact hxy ((hx Z (D.ml0 _ _ hZx)).symm.trans (hy Z (D.ml0 _ _ hZy)))
      exact Or.inr (h x ⟨hx, D.ll_refl x⟩ (hL x) y ⟨hy, D.ll_refl y⟩ (hL y))
  · rintro (rfl | hp)
    · intro a ha haL
      have hax : a = x := hx a ha.2
      subst hax
      exact absurd ⟨a, le_rfl, le_rfl, hx, D.ll_refl a⟩ haL
    · intro a ha _ b hb _
      rw [omb_of_isLieu hx, Set.mem_singleton_iff] at ha
      rw [omb_of_isLieu hy, Set.mem_singleton_iff] at hb
      subst ha hb
      exact hp

/-- Page 33, Lemme 8 (At L 2, « tautologique »): `X ≬ Y` with no common strate — disjunction
in the atelier built from the data — iff all lieux of `X` and of `Y` are pairwise `∥`. -/
@[montpellier "156-7, 33"]
theorem lemme8 {X Y : M} :
    (D.Compat X Y ∧ ∀ Z, Z ≤ X → Z ≤ Y → False) ↔
      ∀ x ∈ D.omb X, ∀ y ∈ D.omb Y, D.par x y := by
  constructor
  · rintro ⟨h, hL⟩ x hx y hy
    exact h x hx (fun ⟨Z, h1, h2, _⟩ => hL Z h1 h2) y hy (fun ⟨Z, h1, h2, _⟩ => hL Z h1 h2)
  · intro h
    refine ⟨fun x hx _ y hy _ => h x hx y hy, fun Z hZX hZY => ?_⟩
    obtain ⟨z, hz⟩ := nonempty_ombInt (D := D) Z
    have hzZ := ombInt_subset_omb hz
    exact (D.ml4 z z (h z (mem_omb_of_le hzZ hZX) z (mem_omb_of_le hzZ hZY))).2 rfl

end ML

section FormalLemma

variable {M I : Type*}

/-- Page 92: `S_J = Supp (⋃_{i ∈ J} Aᵢ)` for a family `A` of parts of `𝓜` (in the theorem of
page 93, `I = F̃` and `A_X = X°`). -/
def SJ (r : M → M → Prop) (A : I → Set M) (J : Set I) : Set M := supp r (⋃ i ∈ J, A i)

variable {r : M → M → Prop}

theorem cosupp_anti {S T : Set M} (h : S ⊆ T) : cosupp r T ⊆ cosupp r S :=
  fun _ hX Y hY => hX Y (h hY)

theorem supp_mono {S T : Set M} (h : S ⊆ T) : supp r S ⊆ supp r T :=
  cosupp_anti (cosupp_anti h)

theorem subset_supp (hs : ∀ x y, r x y → r y x) (S : Set M) : S ⊆ supp r S :=
  fun a ha _ ht => hs _ _ (ht a ha)

theorem cosupp_supp (hs : ∀ x y, r x y → r y x) (S : Set M) :
    cosupp r (supp r S) = cosupp r S :=
  Set.Subset.antisymm (cosupp_anti (subset_supp hs S)) (subset_supp hs (cosupp r S))

theorem supp_supp (hs : ∀ x y, r x y → r y x) (S : Set M) : supp r (supp r S) = supp r S := by
  rw [supp, cosupp_supp hs]
  rfl

variable {A : I → Set M}

/-- Page 97, Lemme 2: for disjoint `B`, `C`, every element of `S_B` is `∥` to every element
of `S_C`. -/
@[montpellier "156-7, 97"]
theorem lemme97_2 (hb : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, r x y) {B C : Set I}
    (hBC : Disjoint B C) : ∀ s ∈ SJ r A B, ∀ t ∈ SJ r A C, r s t := by
  have hU : (⋃ i ∈ B, A i) ⊆ cosupp r (⋃ j ∈ C, A j) := by
    intro x hx y hy
    simp only [Set.mem_iUnion, exists_prop] at hx hy
    obtain ⟨i, hi, hxi⟩ := hx
    obtain ⟨j, hj, hyj⟩ := hy
    exact hb i j (fun h => Set.disjoint_left.1 hBC hi (h ▸ hj)) x hxi y hyj
  intro s hs t ht
  exact hs t (cosupp_anti hU ht)

/-- Page 97, Lemme 1, the formal form of Lemme 3 of page 94: `S_{i} ⊂ S_B ⇒ i ∈ B`. -/
@[montpellier "156-7, 94, 97"]
theorem lemme97_1 (hirr : ∀ x, ¬ r x x) (hs : ∀ x y, r x y → r y x)
    (ha : ∀ i, (A i).Nonempty) (hb : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, r x y) {i : I}
    {B : Set I} (h : SJ r A {i} ⊆ SJ r A B) : i ∈ B := by
  by_contra hi
  obtain ⟨a, ha⟩ := ha i
  have haS : a ∈ SJ r A {i} := subset_supp hs _ (Set.mem_biUnion (Set.mem_singleton i) ha)
  exact hirr a (lemme97_2 hb (Set.disjoint_singleton_left.2 hi) a haS a (h haS))

/-- Page 93, Théorème (a), for the formal lemma of page 96: `J ↦ S_J` is an order embedding
of `𝔓(I)` into the supports, `S_J ⊂ S_K ⟺ J ⊂ K`. -/
@[montpellier "156-7, 93–97"]
theorem thm93_a (hirr : ∀ x, ¬ r x x) (hs : ∀ x y, r x y → r y x)
    (ha : ∀ i, (A i).Nonempty) (hb : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, r x y)
    {J K : Set I} : SJ r A J ⊆ SJ r A K ↔ J ⊆ K := by
  constructor
  · intro h i hi
    exact lemme97_1 hirr hs ha hb ((supp_mono (Set.biUnion_subset_biUnion_left
      (Set.singleton_subset_iff.2 hi))).trans h)
  · exact fun h => supp_mono (Set.biUnion_subset_biUnion_left h)

/-- Page 93, Théorème (b), suprema (« trivial »): `S_{⋃ Jₖ} = Supp (⋃ S_{Jₖ})`, the supremum
in the supports. -/
@[montpellier "156-7, 92–93"]
theorem thm93_sup (hs : ∀ x y, r x y → r y x) {κ : Type*} (J : κ → Set I) :
    SJ r A (⋃ k, J k) = supp r (⋃ k, SJ r A (J k)) := by
  have hU : (⋃ i ∈ ⋃ k, J k, A i) = ⋃ k, ⋃ i ∈ J k, A i := Set.biUnion_iUnion J A
  apply Set.Subset.antisymm
  · rw [SJ, hU]
    exact supp_mono (Set.iUnion_mono fun k => subset_supp hs _)
  · rw [SJ, hU]
    refine (supp_mono (Set.iUnion_subset fun k => ?_)).trans (supp_supp hs _).le
    exact supp_mono (Set.subset_iUnion (fun k => ⋃ i ∈ J k, A i) k)

/-- Page 93, Théorème (d), from the corollary of Lemme 1 of page 89 as page 94 uses it: if `Z`
is disjoint from the figure `G` (`d Z`) exactly when `Z ∥` every element of `⋃_{X ∈ G̃} X°`,
then `S_{G̃} = supp G`, the elements disjoint from everything disjoint from `G`. -/
@[montpellier "156-7, 93–94"]
theorem thm93_d {d : M → Prop} {J : Set I}
    (hd : ∀ Z, d Z ↔ ∀ i ∈ J, ∀ W ∈ A i, r Z W) : SJ r A J = {Z | ∀ W, d W → r Z W} := by
  have hc : cosupp r (⋃ i ∈ J, A i) = {W | d W} := by
    ext W
    simp only [cosupp, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, hd]
    exact ⟨fun h i hi V hV => h V ⟨i, hi, hV⟩, fun h V ⟨i, hi, hV⟩ => h i hi V hV⟩
  rw [SJ, supp, hc]
  rfl

end FormalLemma

section Finite

/-- A finite graph given by its list of edges (in both directions). -/
def edgeRel {n : ℕ} (E : Finset (ℕ × ℕ)) (x y : Fin n) : Prop := (x.val, y.val) ∈ E

instance {n : ℕ} (E : Finset (ℕ × ℕ)) : DecidableRel (edgeRel (n := n) E) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

/-- The cosupport, computed on a finite graph. -/
def cosuppF {n : ℕ} (E : Finset (ℕ × ℕ)) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x => ∀ y ∈ S, edgeRel E x y

theorem coe_cosuppF {n : ℕ} (E : Finset (ℕ × ℕ)) (S : Finset (Fin n)) :
    (cosuppF E S : Set (Fin n)) = cosupp (edgeRel E) S := by
  ext x
  simp [cosuppF, cosupp]

/-- `S_J` for the family of singletons `{f i}` of a finite graph, computed. -/
theorem SJ_singletons {n m : ℕ} (E : Finset (ℕ × ℕ)) (f : Fin m → Fin n) (J : Finset (Fin m)) :
    SJ (edgeRel E) (fun i => ({f i} : Set (Fin n))) J =
      (cosuppF E (cosuppF E (J.image f)) : Set (Fin n)) := by
  rw [coe_cosuppF, coe_cosuppF, SJ, supp]
  congr 2
  ext x
  simp [eq_comm]

/-- The graph on five points with edges `0 — 1`, `0 — 2`, `0 — 4`, `1 — 2`, `1 — 3`,
`2 — 3`. -/
def E5 : Finset (ℕ × ℕ) :=
  {(0, 1), (1, 0), (0, 2), (2, 0), (0, 4), (4, 0), (1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2)}

/-- The singletons `{0}`, `{1}`, `{2}` of the five points. -/
def f5 (i : Fin 3) : Fin 5 := Fin.castLE (by decide) i

/-- Page 93, Théorème (b), infima, **false for the formal lemma of page 96**: on the graph `E5`
(symmetric, antireflexive), the singletons `{0}`, `{1}`, `{2}` are non-empty and pairwise `∥`,
yet `S_{0,1} ∩ S_{0,2} = {0, 3}` while `S_{{0,1} ∩ {0,2}} = S_{0} = {0}`. -/
@[montpellier "156-7, 93, 96"]
theorem thm93_inf_false :
    (∀ x y : Fin 5, edgeRel E5 x y → edgeRel E5 y x) ∧ (∀ x : Fin 5, ¬ edgeRel E5 x x) ∧
      (∀ i j : Fin 3, i ≠ j → edgeRel E5 (f5 i) (f5 j)) ∧
      SJ (edgeRel E5) (fun i => {f5 i}) ({0, 1} : Finset (Fin 3)) ∩
        SJ (edgeRel E5) (fun i => {f5 i}) ({0, 2} : Finset (Fin 3)) = {0, 3} ∧
      SJ (edgeRel E5) (fun i => {f5 i}) (({0, 1} ∩ {0, 2} : Finset (Fin 3)) : Set (Fin 3)) =
        {0} := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [SJ_singletons, SJ_singletons, ← Finset.coe_inter]
    have : cosuppF E5 (cosuppF E5 (({0, 1} : Finset (Fin 3)).image f5)) ∩
        cosuppF E5 (cosuppF E5 (({0, 2} : Finset (Fin 3)).image f5)) = {0, 3} := by decide
    rw [this]
    simp
  · rw [SJ_singletons]
    have : cosuppF E5 (cosuppF E5 (({0, 1} ∩ {0, 2} : Finset (Fin 3)).image f5)) = {0} := by
      decide
    rw [this]
    simp

/-- The path `A' — A — B — B'` of page 98 (`0, 1, 2, 3`), as an edge list. -/
def E4 : Finset (ℕ × ℕ) := {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)}

/-- The indices of `{A}`, `{B}` on the path: `A = 1`, `B = 2`. -/
def fpath (i : Fin 2) : Fin 4 := Fin.castLE (by decide) i + 1

/-- The points `0`, `1` of the five-cycle. -/
def fcyc (i : Fin 2) : Fin 5 := Fin.castLE (by decide) i

/-- The five-cycle `0 — 1 — 2 — 3 — 4 — 0`. -/
def C5 : Finset (ℕ × ℕ) :=
  {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 0), (0, 4)}

/-- Page 93, Théorème (c), **false for the formal lemma of page 96**, on the path of page 98:
`{A}`, `{B}` are non-empty and `∥`; for `B = {0} ⊂ A = {0, 1}` (indices of `{A}`, `{B}`),
`S_{A ∖ B} = {B}` while `S_A ∩ ∁ S_B = {A', B}`. -/
@[montpellier "156-7, 93, 96–98"]
theorem thm93_diff_false :
    SJ (edgeRel E4) (fun i => {fpath i}) (({1} : Finset (Fin 2)) : Set _) =
        {2} ∧
      SJ (edgeRel E4) (fun i => {fpath i}) (({0, 1} : Finset (Fin 2)) : Set _)
        ∩ cosupp (edgeRel E4)
          (SJ (edgeRel E4) (fun i => {fpath i})
            (({0} : Finset (Fin 2)) : Set _)) = {0, 2} := by
  refine ⟨?_, ?_⟩
  · rw [SJ_singletons (f := fpath)]
    have : cosuppF E4 (cosuppF E4 (({1} : Finset (Fin 2)).image
        fpath)) = {2} := by decide
    rw [this]
    simp
  · rw [SJ_singletons (f := fpath),
      SJ_singletons (f := fpath), ← coe_cosuppF,
      ← Finset.coe_inter]
    have : cosuppF E4 (cosuppF E4 (({0, 1} : Finset (Fin 2)).image
        fpath)) ∩ cosuppF E4 (cosuppF E4 (cosuppF E4
        (({0} : Finset (Fin 2)).image fpath))) = {0, 2} := by
      decide
    rw [this]
    simp

/-- Page 93, Théorème (c), on the five-cycle: for the singletons `{0}`, `{1}`,
`S_{{0,1} ∖ {0}} = {1}` while `S_{0,1} ∩ ∁ S_{0} = {1, 4}`. -/
@[montpellier "156-7, 93, 96"]
theorem thm93_diff_false_cycle :
    (∀ x y : Fin 5, edgeRel C5 x y → edgeRel C5 y x) ∧ (∀ x : Fin 5, ¬ edgeRel C5 x x) ∧
      edgeRel (n := 5) C5 0 1 ∧
      SJ (edgeRel C5) (fun i => {fcyc i}) (({1} : Finset (Fin 2)) : Set _) =
        {1} ∧
      SJ (edgeRel C5) (fun i => {fcyc i}) (({0, 1} : Finset (Fin 2)) : Set _)
        ∩ cosupp (edgeRel C5)
          (SJ (edgeRel C5) (fun i => {fcyc i})
            (({0} : Finset (Fin 2)) : Set _)) = {1, 4} := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [SJ_singletons (f := fcyc)]
    have : cosuppF C5 (cosuppF C5 (({1} : Finset (Fin 2)).image
        fcyc)) = {1} := by decide
    rw [this]
    simp
  · rw [SJ_singletons (f := fcyc),
      SJ_singletons (f := fcyc), ← coe_cosuppF, ← Finset.coe_inter]
    have : cosuppF C5 (cosuppF C5 (({0, 1} : Finset (Fin 2)).image
        fcyc)) ∩ cosuppF C5 (cosuppF C5 (cosuppF C5
        (({0} : Finset (Fin 2)).image fcyc))) = {1, 4} := by
      decide
    rw [this]
    simp

end Finite

end Grothendieck.Folder156_7
