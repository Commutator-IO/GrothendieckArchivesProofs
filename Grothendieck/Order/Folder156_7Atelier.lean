/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_6Atelier
public import Grothendieck.Order.Folder156_7ML
public import Mathlib.Order.UpperLower.Basic
import Grothendieck.Attr

/-!
# Folder 156-7: the ateliers of the third mouture, the Théorème-Scholie, and the `X°`

The modernised reading `transcripts/156-7/156-7.modern.tex` (chapter VII, « Analysis situs
(troisième mouture) », 23–26 June 1986). This file encodes the ateliers of this draft, with
their own axioms (`Atelier`, kept apart from the second mouture `Folder156_6.Atelier`, whose At 5
and At 6 are exchanged), builds the atelier `Φ` of page 35 from the data ML of
`Folder156_7ML.lean`, proves the Théorème-Scholie of pages 33–37 in both directions, and takes up
the open strata `X°` and the theorem of page 93 for ateliers.

## The structure `Atelier`

`≤` is the order of `𝔉`, `≪` the field `ll`; At 0 to At 7 are fields, numbered as in the
récapitulation of page 23. The order-theoretic notions are those of 156-6, which are literally
the same on pages 3–7: multistrates (completely sup-prime elements, `IsMult`), déploiement
`depl`, compatibility `Compat` (`{F, G}` majorised), disjunction `Disj` (compatible, with only
`∅_𝔉` below both), interior refinement `IntLl`. Lieux (`IsLieu`, page 4 (f)), `omb`, `omb(X)°`
are redefined for this structure. The other axioms are propositions: At L 1, At L 2, At L 3
(pages 19–20), At CL (spéc) (page 20), At D (page 15, with the restriction `X'_L` of page 14 as
the predicate `IsRestr`), At supp 1 (page 86). `Mult 𝔉` is the type of multistrates.

At 6 is stated for `X ≪ F`, as page 6 (`At_𝓜 4 a)`) and the name of page 23 have it. Page 5
writes `X ◁ F`; under that hypothesis At 6 follows from At 5 (`at6_page`), so it is vacuous.

## Main results, in page order (inventory numbers)

* 7.2, p. 21, Lemme 1: `Atelier.lemme1_21` (for a lieu `x`, `x_P = ∅ ⟺ x ∉ omb P`; the
  hypotheses `P ≤ Q`, `x ∈ omb Q` of the page are not needed).
* 7.3, p. 21, Lemme 2: `Atelier.lemme2_21` (`P ≤ Q`, `F ≪ Q`: `F_P = ∅ ⟺ F ∥ P`; `⇐` with
  At 1 to At 7, `⇒` with At D, as the page says).
* 7.14, pp. 33–37, Théorème-Scholie: `theoreme_scholie`. For `∥` symmetric antireflexive, ML 0
  to ML 5 hold iff `(𝓜, ≤, ≪, ∥)` is isomorphic to the data of an atelier with At 1 to At 7,
  At L 1 to At L 3 and At CL (spéc) (its multistrates, the induced `≤`, `≪`, and its disjunction
  on the lieux).
  - Necessity: `Atelier.toML`. Only At L 1 and At L 3 are used, with At 0, At 2, At 4 to At 7;
    At L 2 and At CL (spéc) are not needed for ML 0 to ML 5.
  - Sufficiency, page 35: `ML.atelier` is the atelier `Φ` (parts of `𝓜` closed for `≤` and
    pairwise compatible in the sense (1) of page 29, inclusion, `F ≪ G` iff each element of `F`
    refines one of `G`), and more generally any sous-atelier spécieux of `Φ` (`ML.IsSousAtelier`:
    (i), (ii), (iii) of pages 35–36, with non-emptiness added). Its multistrates are the
    `X̃ = 𝓜_{≤ X}` (`ML.isMult_iff`), its lieux the `{x}` (`ML.isLieu_atelier`); `X ↦ X̃`
    induces `≤`, `≪` (`ML.tilde_le_tilde`, `ML.figLl_tilde`) and `∥` on the lieux
    (`ML.disj_tilde_lieu`); it satisfies At L 1 to At L 3 and At CL (spéc) (`ML.atL1`,
    `ML.atL2`, `ML.atL3`, `ML.atCL`), and also At D (`ML.atD`, not claimed on the page; it is
    the implication c) of page 22, proved here on the lieux). The antisymmetry of `≪` on `Φ`,
    which the page does not check, needs ML 1 to ML 3 (`ML.figLl_subset`).
  - Pages 35–36, « tout atelier correspondant … s'identifie à un sous-atelier spécieux de Φ »:
    `Atelier.sous_atelier` (under At L 1, At L 3, At CL (spéc); At CL gives (ii)).
* 7.20, p. 86, Corollaire: `Atelier.cor86`. Under At supp 1 and At D, `X°_s = supp_𝓜 X ∩
  cosupp_𝓜 ∂X` (`interiorS`) is the `X°` of page 89; the condition `Y_{∂X} = ∅` of page 86 is
  taken in the form `Y ∥ ∂X`, which page 89 gives as equivalent.
* 7.21, p. 89, Lemme 1: `Atelier.lemme1_89` (`X ∥ Y` iff `X'° ∥ Y'°` for all strates; At D,
  At L 2, At L 3).
* 7.22, p. 89, Lemme 2: `Atelier.lemme2a_89`, `Atelier.lemme2b_89` (At L 1 to At L 3, At D). The
  direct sense of a) and the converse of b) are proved on the lieux (At L 2, At L 3, At 7), not
  by the restrictions of pages 90–91; the converse of a) follows page 90, with At 5 for At D.
* 7.23, p. 93, Théorème, for ateliers (`X°` of page 89: `Atelier.interior`; `S_B`:
  `Atelier.SA`, the `SJ` of the formal lemma for the family `X ↦ X°`):
  - (a) `Atelier.thm93_a_atelier` and (b) for suprema `Atelier.thm93_sup_atelier`, under At L 1
    to At L 3 and At D, by Lemmes 3 and 4 as on pages 94–95;
  - (b) for infima is **false**: `thm93_inf_false_atelier`; (c) is **false**:
    `thm93_diff_false_atelier` (path of page 98), `thm93_diff_false_cycle_atelier` (five-cycle).
    The ateliers are the clique ateliers `cliqueAtelier` of the graphs of `thm93_inf_false`,
    `thm93_diff_false`, `thm93_diff_false_cycle`: `Φ` of the data with discrete `≤` and `≪`
    (`discreteML`; ML 5 is then vacuous, as the NB of page 34 says). They satisfy At 1 to At 7,
    At L 1 to At L 3, At CL (spéc) and At D (`cliqueAtelier_axioms`, a case of the Scholie);
    there `{x}° = {{x}}` (`interior_pt`) and `S_B` is the support in the graph (`SA_pt`), so the
    counterexamples of the formal lemma transfer (`inf_false_of_graph`, `diff_false_of_graph`).
    This confirms in Lean the claim of Book V, *Tame topology and finite figures*, working
    version of 15 December 2026, chapter `06af_support_counterexamples.tex` (AI-produced, no
    human review), which was used only as a cross-check.
  - (d) is not formalised for ateliers (`thm93_d` of `Folder156_7ML.lean` is the formal step).
* 7.24, p. 94, Lemme 3: `Atelier.lemme3_94` (`B ∪ {X}` admissible, `X° ⊂ S_B ⇒ X ∈ B`; At L 1
  to At L 3, At D), with `Atelier.interior_nonempty` (`X° ≠ ∅`, page 90).
* 7.25, p. 95, Lemme 4: `Atelier.lemme4_95` (`X ≬ Y`, `X ≠ Y` ⇒ `X° ∥ Y°`; At D), his proof.

## Not formalised here

7.1 (p. 8, Proposition 1, whose converse is the axiom At C), 7.15 to 7.18, 7.23 (d) for
ateliers, 7.26 (refuted in `Folder156_7.lean`), 7.27 to 7.32; the variant for polyhedral
ateliers (ML 0 pol, page 37), ML 6 (page 37), the type-finite discussion of page 36.

## Where the two transcriptions differ

Page 33: ours reads « il faut et suffit », the second transcription (Book V) « il faut s. »; it
reads « atlas », « spacieux » where ours reads « atelier », « spécieux » (also page 35). Page 36:
the passage on figures of finite type is read differently (Book V: for the figures of `𝔉` to
be of finite type it is necessary and sufficient that `𝔉 = 𝔉₀`, which gives an atelier only
under b)); both read `{{X}}` in (iii). Page 86: ours reads that the set of the second member
« est contenu dans » `X°` by At supp 1, Book V that it « contient » `X°`; At supp 1 gives the
latter, which `cor86` proves. Page 94: Lemme « 3 » (ours) or « 3|8 » (Book V), « mutuellement
compatibles » (ours, doubtful) or « admissibles » (Book V). Page 95: in the case `L = Y`, ours
reads `Y' ≤ Y ≤ ∂X` (noting the first sign could be `≪`), Book V `Y' ≪ Y ≤ ∂X`; the proof needs
`Y' ≪ Y` (At D₀), which `lemme4_95` uses.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VII, « Analysis situs (troisième
  mouture) » (23–26 June 1986), Folder 156-7, pp. 3–6, 14–23, 33–37, 84–98 (reading
  `transcripts/156-7/156-7.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_7

open Grothendieck.Folder156_6.Atelier (IsMult depl Compat Disj IntLl mem_depl
  not_isMult_of_isBot depl_mono mem_depl_self depl_of_isLUB compat_of_le le_of_compat)

/-- An *atelier* of the third mouture (pages 3–5, numbering of the récapitulation of page 23):
two orders `≤` (the order of `𝔉`) and `≪` (`ll`) with At 0, and the axioms At 1 to At 7. At 5
and At 6 are exchanged with respect to the second mouture (`Folder156_6.Atelier`). At 6 is
stated for `X ≪ F`, as on page 6 and in its name on page 23; page 5 writes `X ◁ F`, under which
it is vacuous (`Atelier.at6_page`). -/
@[montpellier "156-7, 3–6, 23"]
structure Atelier (𝔉 : Type*) [PartialOrder 𝔉] where
  /-- The refinement `≪`. -/
  ll : 𝔉 → 𝔉 → Prop
  /-- `≪` is reflexive. -/
  ll_refl : ∀ F : 𝔉, ll F F
  /-- `≪` is transitive. -/
  ll_trans : ∀ F G H : 𝔉, ll F G → ll G H → ll F H
  /-- `≪` is antisymmetric. -/
  ll_antisymm : ∀ F G : 𝔉, ll F G → ll G F → F = G
  /-- At 0: a sub-figure is a refinement. -/
  at0 : ∀ F G : 𝔉, F ≤ G → ll F G
  /-- At 1: `𝔉 ≠ ∅`, and every majorised family has a supremum. -/
  at1 : Nonempty 𝔉 ∧ ∀ S : Set 𝔉, BddAbove S → ∃ s, IsLUB S s
  /-- At 2: every figure is the supremum of its strates. -/
  at2 : ∀ F : 𝔉, IsLUB (depl F) F
  /-- At 3: if the strates of `F` and of `G` are pairwise compatible, so are `F` and `G`. -/
  at3 : ∀ F G : 𝔉, (∀ X ∈ depl F, ∀ Y ∈ depl G, Compat X Y) → Compat F G
  /-- At 4: `F ≪ G` iff every strate of `F` refines a strate of `G`. -/
  at4 : ∀ F G : 𝔉, ll F G ↔ ∀ X ∈ depl F, ∃ Y ∈ depl G, ll X Y
  /-- At 5: for compatible multistrates, `X ≪ Y ⇒ X ≤ Y`. -/
  at5 : ∀ X Y : 𝔉, IsMult X → IsMult Y → Compat X Y → ll X Y → X ≤ Y
  /-- At 6: for `X ∈ 𝓜` with `X ≪ F`, `F^X = {Y ∈ F̃ | X ≪ Y}` has a least element. -/
  at6 : ∀ X F : 𝔉, IsMult X → ll X F → ∃ Y, IsLeast {Y | Y ∈ depl F ∧ ll X Y} Y
  /-- At 7: the interior refinement is transitive. -/
  at7 : ∀ X Y Z : 𝔉, IsMult X → IsMult Y → IsMult Z → IntLl ll X Y → IntLl ll Y Z → IntLl ll X Z

/-- The multistrates `𝓜` of `𝔉` (page 4 (e)), with the induced order. -/
abbrev Mult (𝔉 : Type*) [PartialOrder 𝔉] := {X : 𝔉 // IsMult X}

namespace Atelier

variable {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉)

/-- Page 4 (f): a *lieu*, a minimal element of `𝔉 ∖ {∅_𝔉}` for `≪`. -/
def IsLieu (x : 𝔉) : Prop := ¬ IsBot x ∧ ∀ G, A.ll G x → IsBot G ∨ G = x

/-- The *petite ombre* `omb F`: the lieux refining `F`. -/
def omb (F : 𝔉) : Set 𝔉 := {x | A.IsLieu x ∧ A.ll x F}

/-- `omb(X)°`: the lieux interior refinements of `X`. -/
def ombInt (X : 𝔉) : Set 𝔉 := {x | A.IsLieu x ∧ IntLl A.ll x X}

/-- At 6 as page 5 writes it, for `X ◁ F` (a strate of `F`). -/
@[montpellier "156-7, 5"]
def At6Page : Prop := ∀ X F : 𝔉, X ∈ depl F → ∃ Y, IsLeast {Y | Y ∈ depl F ∧ A.ll X Y} Y

/-- At L 1 (page 19, axiom of divisibility): every multistrate has a lieu `x ≪̊ X`. -/
@[montpellier "156-7, 19"]
def AtL1 : Prop := ∀ X, IsMult X → (A.ombInt X).Nonempty

/-- At L 2 (page 20, criterion of disjunction by the lieux). -/
@[montpellier "156-7, 20"]
def AtL2 : Prop :=
  ∀ X Y, IsMult X → IsMult Y → (Disj X Y ↔ ∀ x ∈ A.omb X, ∀ y ∈ A.omb Y, Disj x y)

/-- At L 3 (page 20, criterion of disjunction for the lieux): lieux interior to two distinct
compatible multistrates are disjoint. -/
@[montpellier "156-7, 20"]
def AtL3 : Prop :=
  ∀ X Y, IsMult X → IsMult Y → Compat X Y → X ≠ Y → ∀ x ∈ A.ombInt X, ∀ y ∈ A.ombInt Y,
    Disj x y

/-- At CL (spéc) (page 20, criterion of compatibility by the lieux, specious ateliers), with
`L = X ∩ Y` the infimum of `X` and `Y`. -/
@[montpellier "156-7, 20"]
def AtCL : Prop :=
  ∀ X Y L, IsMult X → IsMult Y → IsGLB {X, Y} L →
    (∀ x ∈ A.omb X, x ∉ A.omb L → ∀ y ∈ A.omb Y, y ∉ A.omb L → Disj x y) → Compat X Y

/-- Page 14: `R = X'_L`, the sub-figure of `X'` whose strates are those of `X'` refining `L`. -/
def IsRestr (F' L R : 𝔉) : Prop := R ≤ F' ∧ depl R = {Z | Z ∈ depl F' ∧ A.ll Z L}

/-- At D (page 15, criterion of disjunction of refinements of sub-figures): for `X ≬ Y`,
`L = X ∩ Y`, `X' ≪ X`, `Y' ≪ Y`, `X'_L ∥ Y'_L ⇒ X' ∥ Y'`. -/
@[montpellier "156-7, 15"]
def AtD : Prop :=
  ∀ X Y X' Y' L R S, IsMult X → IsMult Y → IsMult X' → IsMult Y' → A.ll X' X → A.ll Y' Y →
    Compat X Y → IsGLB {X, Y} L → A.IsRestr X' L R → A.IsRestr Y' L S → Disj R S → Disj X' Y'

section Basic

variable {A}

theorem disj_comm {F G : 𝔉} (h : Disj F G) : Disj G F := by
  refine ⟨?_, fun H h1 h2 => h.2 H h2 h1⟩
  obtain ⟨K, hFK, hGK⟩ := le_of_compat h.1
  exact compat_of_le hGK hFK

theorem disj_of_le {F G F' : 𝔉} (h : Disj F G) (hF' : F' ≤ F) : Disj F' G := by
  obtain ⟨K, hFK, hGK⟩ := le_of_compat h.1
  exact ⟨compat_of_le (hF'.trans hFK) hGK, fun H h1 h2 => h.2 H (h1.trans hF') h2⟩

theorem not_disj_self {X : 𝔉} (hX : IsMult X) : ¬ Disj X X :=
  fun h => not_isMult_of_isBot (h.2 X le_rfl le_rfl) hX

theorem isBot_iff_depl_eq_empty (A : Atelier 𝔉) {F : 𝔉} : IsBot F ↔ depl F = ∅ := by
  constructor
  · intro hF
    ext X
    simp only [Set.mem_empty_iff_false, iff_false, mem_depl, not_and]
    intro hX hXF
    exact not_isMult_of_isBot (fun b => hXF.trans (hF b)) hX
  · intro h
    have := A.at2 F
    rw [h] at this
    exact isLUB_empty_iff.1 this

theorem disj_of_isBot {F G : 𝔉} (hF : IsBot F) : Disj F G :=
  ⟨compat_of_le (hF G) le_rfl, fun _ h _ => fun b => h.trans (hF b)⟩

theorem le_iff_depl_subset (A : Atelier 𝔉) {F G : 𝔉} : F ≤ G ↔ depl F ⊆ depl G :=
  ⟨depl_mono, fun h => (A.at2 F).2 fun _ hX => (mem_depl.1 (h hX)).2⟩

theorem isMult_of_isLieu {x : 𝔉} (hx : A.IsLieu x) : IsMult x := by
  obtain ⟨X, hX⟩ : (depl x).Nonempty :=
    Set.ne_empty_iff_nonempty.1 fun h => hx.1 (A.isBot_iff_depl_eq_empty.2 h)
  rcases hx.2 X (A.at0 _ _ (mem_depl.1 hX).2) with hb | rfl
  · exact absurd (mem_depl.1 hX).1 (not_isMult_of_isBot hb)
  · exact (mem_depl.1 hX).1

/-- For a multistrate, being a lieu is being minimal among multistrates for `≪`. -/
theorem isLieu_iff {x : 𝔉} (hx : IsMult x) :
    A.IsLieu x ↔ ∀ y, IsMult y → A.ll y x → y = x := by
  constructor
  · intro h y hy hyx
    exact (h.2 y hyx).resolve_left fun hb => not_isMult_of_isBot hb hy
  · intro h
    refine ⟨fun hb => not_isMult_of_isBot hb hx, fun G hG => or_iff_not_imp_left.2 fun hGb => ?_⟩
    have hsub : ∀ Y ∈ depl G, Y = x := fun Y hY =>
      h Y (mem_depl.1 hY).1 (A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hY).2) hG)
    obtain ⟨Y, hY⟩ : (depl G).Nonempty :=
      Set.ne_empty_iff_nonempty.1 fun h => hGb (A.isBot_iff_depl_eq_empty.2 h)
    have hxG : x ≤ G := hsub Y hY ▸ (mem_depl.1 hY).2
    have hGx : G ≤ x := (A.at2 G).2 fun Z hZ => (hsub Z hZ).le
    exact le_antisymm hGx hxG

/-- At 1: every two figures have an infimum `X ∩ Y`. -/
theorem exists_isGLB (A : Atelier 𝔉) (X Y : 𝔉) : ∃ L, IsGLB {X, Y} L := by
  obtain ⟨s, hs⟩ := A.at1.2 (lowerBounds {X, Y}) ⟨X, fun _ h => h (by simp)⟩
  refine ⟨s, fun Z hZ => ?_, fun t ht => hs.1 ht⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
  rcases hZ with rfl | rfl
  · exact hs.2 fun _ h => h (by simp)
  · exact hs.2 fun _ h => h (by simp)

/-- The least strate of At 6, with its interior refinement. -/
theorem exists_least_strate {X F : 𝔉} (hX : IsMult X) (h : A.ll X F) :
    ∃ Y ∈ depl F, IntLl A.ll X Y ∧ ∀ Y' ∈ depl F, A.ll X Y' → Y ≤ Y' := by
  obtain ⟨Y, hY⟩ := A.at6 X F hX h
  refine ⟨Y, hY.1.1, ⟨hY.1.2, fun Y' hY' hXY' hY'Y => le_antisymm hY'Y (hY.2 ⟨?_, hXY'⟩)⟩,
    fun Y' hY' hXY' => hY.2 ⟨hY', hXY'⟩⟩
  exact mem_depl.2 ⟨hY', hY'Y.trans (mem_depl.1 hY.1.1).2⟩

/-- Page 5, At 6 as written there (`X ◁ F`) is vacuous: by At 5, `X` itself is the least
element of `F^X`. -/
theorem at6_page : A.At6Page := fun X _ hX =>
  ⟨X, ⟨hX, A.ll_refl X⟩, fun Y hY => A.at5 X Y (mem_depl.1 hX).1 (mem_depl.1 hY.1).1
    (compat_of_le (mem_depl.1 hX).2 (mem_depl.1 hY.1).2) hY.2⟩

/-- The restriction `F'_L` exists (At 1, At 2). -/
theorem exists_restr (F' L : 𝔉) : ∃ R, A.IsRestr F' L R := by
  set S := {Z | Z ∈ depl F' ∧ A.ll Z L}
  obtain ⟨R, hR⟩ := A.at1.2 S ⟨F', fun Z hZ => (mem_depl.1 hZ.1).2⟩
  have hRF : R ≤ F' := hR.2 fun Z hZ => (mem_depl.1 hZ.1).2
  refine ⟨R, hRF, Set.ext fun Z => ⟨fun hZ => ?_, fun hZ => mem_depl.2 ⟨hZ.1.1, hR.1 hZ⟩⟩⟩
  obtain ⟨W, hW, hZW⟩ := (mem_depl.1 hZ).1 S R hR (mem_depl.1 hZ).2
  exact ⟨mem_depl.2 ⟨(mem_depl.1 hZ).1, (mem_depl.1 hZ).2.trans hRF⟩,
    A.ll_trans _ _ _ (A.at0 _ _ hZW) hW.2⟩

/-- A restriction with no strate is the empty figure. -/
theorem isBot_of_restr {F' L R : 𝔉} (h : A.IsRestr F' L R)
    (hn : ∀ Z ∈ depl F', ¬ A.ll Z L) : IsBot R := by
  refine A.isBot_iff_depl_eq_empty.2 ?_
  rw [h.2]
  ext Z
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact hn Z

/-- At D₀ (page 17, corollary of At D): disjunction is stable under refinement. -/
theorem disj_of_ll (hD : A.AtD) {X Y X' Y' : 𝔉} (hX : IsMult X) (hY : IsMult Y)
    (hX' : IsMult X') (hY' : IsMult Y') (h : Disj X Y) (hXX : A.ll X' X) (hYY : A.ll Y' Y) :
    Disj X' Y' := by
  obtain ⟨L, hL⟩ := A.exists_isGLB X Y
  have hLb : IsBot L := h.2 L (hL.1 (by simp)) (hL.1 (by simp))
  have hn : ∀ Z, IsMult Z → ¬ A.ll Z L := fun Z hZ hZL => by
    obtain ⟨W, hW, -⟩ := (A.at4 Z L).1 hZL Z (mem_depl_self hZ)
    exact not_isMult_of_isBot (fun b => (mem_depl.1 hW).2.trans (hLb b)) (mem_depl.1 hW).1
  obtain ⟨R, hR⟩ := A.exists_restr X' L
  obtain ⟨S, hS⟩ := A.exists_restr Y' L
  exact hD X Y X' Y' L R S hX hY hX' hY' hXX hYY h.1 hL hR hS
    (disj_of_isBot (isBot_of_restr hR fun Z hZ => hn Z (mem_depl.1 hZ).1))

end Basic

section Page21

variable {A}

/-- Disjunction is tested on strates (At 2, At 3). -/
theorem disj_of_strates (A : Atelier 𝔉) {F G : 𝔉} (h : ∀ X ∈ depl F, ∀ Y ∈ depl G, Disj X Y) :
    Disj F G := by
  refine ⟨A.at3 F G fun X hX Y hY => (h X hX Y hY).1, fun H hHF hHG => ?_⟩
  refine A.isBot_iff_depl_eq_empty.2 (Set.eq_empty_iff_forall_notMem.2 fun W hW => ?_)
  obtain ⟨X, hX, hWX⟩ := (mem_depl.1 hW).1 _ F (A.at2 F) ((mem_depl.1 hW).2.trans hHF)
  obtain ⟨Y, hY, hWY⟩ := (mem_depl.1 hW).1 _ G (A.at2 G) ((mem_depl.1 hW).2.trans hHG)
  exact not_isMult_of_isBot ((h X hX Y hY).2 W hWX hWY) (mem_depl.1 hW).1

/-- Page 21, **Lemme 1**: for a lieu `x`, the restriction `x_P` is empty iff `x ∉ omb P`. The
page takes `P ≤ Q` and `x ∈ omb Q`, which the proof does not use: `x_P` is `x` or `∅`. -/
@[montpellier "156-7, 21"]
theorem lemme1_21 {P x R : 𝔉} (hx : A.IsLieu x) (hR : A.IsRestr x P R) :
    IsBot R ↔ x ∉ A.omb P := by
  rw [A.isBot_iff_depl_eq_empty, hR.2]
  constructor
  · intro he hxP
    have : x ∈ {Z | Z ∈ depl x ∧ A.ll Z P} := ⟨mem_depl_self (A.isMult_of_isLieu hx), hxP.2⟩
    rw [he] at this
    exact this
  · intro hn
    refine Set.eq_empty_iff_forall_notMem.2 fun Z ⟨hZ, hZP⟩ => hn ⟨hx, ?_⟩
    have hZx : Z = x := (hx.2 Z (A.at0 _ _ (mem_depl.1 hZ).2)).resolve_left
      fun hb => not_isMult_of_isBot hb (mem_depl.1 hZ).1
    exact hZx ▸ hZP

/-- Page 21, **Lemme 2**: for `P ≤ Q` and `F ≪ Q`, `F_P = ∅` iff `F ∥ P`. The sense `⇐` uses
At 1 to At 7 only (At 4, At 5), the sense `⇒` At D, as the page says: each strate `X` of `F`
refines a strate `Q₁` of `Q`, compatible with every strate `Y` of `P`, and `X_L = ∅` for
`L = Q₁ ∩ Y ≤ P`. -/
@[montpellier "156-7, 21"]
theorem lemme2_21 (hD : A.AtD) {P Q F R : 𝔉} (hPQ : P ≤ Q) (hFQ : A.ll F Q)
    (hR : A.IsRestr F P R) : IsBot R ↔ Disj F P := by
  constructor
  · intro hRb
    refine A.disj_of_strates fun X hX Y hY => ?_
    obtain ⟨Q₁, hQ₁, hXQ₁⟩ := (A.at4 F Q).1 hFQ X hX
    have hc : Compat Q₁ Y := compat_of_le (mem_depl.1 hQ₁).2 ((mem_depl.1 hY).2.trans hPQ)
    obtain ⟨L, hL⟩ := A.exists_isGLB Q₁ Y
    have hLP : L ≤ P := (hL.1 (Set.mem_insert_of_mem _ rfl)).trans (mem_depl.1 hY).2
    obtain ⟨R', hR'⟩ := A.exists_restr X L
    obtain ⟨S', hS'⟩ := A.exists_restr Y L
    refine hD Q₁ Y X Y L R' S' (mem_depl.1 hQ₁).1 (mem_depl.1 hY).1 (mem_depl.1 hX).1
      (mem_depl.1 hY).1 hXQ₁ (A.ll_refl _) hc hL hR' hS' (disj_of_isBot ?_)
    refine isBot_of_restr hR' fun Z hZ hZL => ?_
    have hZR : Z ∈ depl R := by
      rw [hR.2]
      exact ⟨mem_depl.2 ⟨(mem_depl.1 hZ).1, (mem_depl.1 hZ).2.trans (mem_depl.1 hX).2⟩,
        A.ll_trans _ _ _ hZL (A.at0 _ _ hLP)⟩
    rw [A.isBot_iff_depl_eq_empty.1 hRb] at hZR
    exact hZR
  · intro hd
    refine isBot_of_restr hR fun Z hZ hZP => ?_
    obtain ⟨W, hW, hZW⟩ := (A.at4 Z P).1 hZP Z (mem_depl_self (mem_depl.1 hZ).1)
    have hd' : Disj Z W :=
      disj_comm (disj_of_le (disj_comm (disj_of_le hd (mem_depl.1 hZ).2)) (mem_depl.1 hW).2)
    have hZW' : Z ≤ W := A.at5 Z W (mem_depl.1 hZ).1 (mem_depl.1 hW).1 hd'.1 hZW
    exact not_isMult_of_isBot (hd'.2 Z le_rfl hZW') (mem_depl.1 hZ).1

end Page21

section Necessity

variable {A}

theorem isLieu_of_mult {x : Mult 𝔉} (hx : ∀ y : Mult 𝔉, A.ll y.val x.val → y = x) :
    A.IsLieu x.val :=
  (A.isLieu_iff x.property).2 fun y hy h => congrArg Subtype.val (hx ⟨y, hy⟩ h)

/-- Pages 33–34, the necessity in the Théorème-Scholie: the multistrates of an atelier with
At L 1 and At L 3, with `≤`, `≪` and the disjunction `∥` of the atelier, satisfy ML 0 to ML 5.
At L 2 and At CL (spéc) are not used. -/
@[montpellier "156-7, 33–34"]
def toML (hL1 : A.AtL1) (hL3 : A.AtL3) : ML (Mult 𝔉) where
  ll X Y := A.ll X.val Y.val
  ll_refl X := A.ll_refl X.val
  ll_trans X Y Z := A.ll_trans X.val Y.val Z.val
  ll_antisymm X Y h1 h2 := Subtype.ext (A.ll_antisymm _ _ h1 h2)
  par X Y := Disj X.val Y.val
  ml0 X Y h := A.at0 _ _ h
  ml1 Z X X' x hZX hX' _ hxZ hxX' := by
    obtain ⟨Z₀, hZ₀, hxZ₀, -⟩ := A.exists_least_strate x.property hxZ
    obtain ⟨X₀, hX₀, hZ₀X₀, -⟩ := A.exists_least_strate (mem_depl.1 hZ₀).1
      (A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hZ₀).2) hZX)
    have hxX₀ : IntLl A.ll x.val X₀ :=
      A.at7 _ _ _ x.property (mem_depl.1 hZ₀).1 (mem_depl.1 hX₀).1 hxZ₀ hZ₀X₀
    obtain ⟨X₁, hX₁, hxX₁, hX₁min⟩ :=
      A.exists_least_strate x.property (A.ll_trans _ _ _ hxX' (A.at0 _ _ hX'))
    have h1 : X₁ ≤ X'.val := hX₁min X'.val (mem_depl.2 ⟨X'.property, hX'⟩) hxX'
    have h2 : X₁ = X₀ := hxX₀.2 X₁ (mem_depl.1 hX₁).1 hxX₁.1 (hX₁min X₀ hX₀ hxX₀.1)
    have hX₀X' : X₀ ≤ X'.val := h2 ▸ h1
    refine ⟨⟨⟨Z₀, (mem_depl.1 hZ₀).1⟩, (mem_depl.1 hZ₀).2,
      A.ll_trans _ _ _ hZ₀X₀.1 (A.at0 _ _ hX₀X'), hxZ₀.1⟩, fun hZX' => ?_⟩
    refine ⟨⟨Z₀, (mem_depl.1 hZ₀).1⟩, (mem_depl.1 hZ₀).2, ?_, hxZ₀.1⟩
    have hc : Compat Z₀ X₀ :=
      compat_of_le ((mem_depl.1 hZ₀).2.trans hZX') (mem_depl.1 hX₀).2
    exact (A.at5 _ _ (mem_depl.1 hZ₀).1 (mem_depl.1 hX₀).1 hc hZ₀X₀.1).trans hX₀X'
  ml2 X := by
    obtain ⟨x, hx⟩ := hL1 X.val X.property
    refine ⟨⟨x, A.isMult_of_isLieu hx.1⟩, fun y hy => Subtype.ext ?_, hx.2.1,
      fun X' hX' h => Subtype.ext (hx.2.2 X'.val X'.property h hX')⟩
    exact (A.isLieu_iff (A.isMult_of_isLieu hx.1)).1 hx.1 y.val y.property hy
  ml3 X x _ hxX := by
    obtain ⟨X', hX', hxX', hmin⟩ := A.exists_least_strate x.property hxX
    refine ⟨⟨X', (mem_depl.1 hX').1⟩, (mem_depl.1 hX').2, hxX'.1, fun X'' h1 h2 =>
      Subtype.ext (le_antisymm h1 (hmin X''.val ?_ h2))⟩
    exact mem_depl.2 ⟨X''.property, h1.trans (mem_depl.1 hX').2⟩
  ml4 x y h := ⟨disj_comm h, fun hxy => by subst hxy; exact not_disj_self x.property h⟩
  ml5 X Y y x hYX hy hyY hx hxX hxY := by
    obtain ⟨X₁, hX₁, hxX₁, -⟩ := A.exists_least_strate x.property hxX
    obtain ⟨Y₁, hY₁, hyY₁, -⟩ := A.exists_least_strate y.property hyY
    have hne : X₁ ≠ Y₁ := fun h => hxY (A.ll_trans _ _ _ hxX₁.1
      (A.at0 _ _ (h ▸ (mem_depl.1 hY₁).2)))
    have hc : Compat X₁ Y₁ :=
      compat_of_le (mem_depl.1 hX₁).2 ((mem_depl.1 hY₁).2.trans hYX)
    exact hL3 X₁ Y₁ (mem_depl.1 hX₁).1 (mem_depl.1 hY₁).1 hc hne x.val
      ⟨isLieu_of_mult hx, hxX₁⟩ y.val ⟨isLieu_of_mult hy, hyY₁⟩

end Necessity

section SousAtelier

variable {A}

theorem compat_toML (hL1 : A.AtL1) (hL3 : A.AtL3) {X Y : Mult 𝔉} (hc : Compat X.val Y.val) :
    (A.toML hL1 hL3).Compat X Y := by
  intro x hx hxL y hy _
  obtain ⟨X₁, hX₁, hxX₁, -⟩ := A.exists_least_strate x.property hx.2
  obtain ⟨Y₁, hY₁, hyY₁, -⟩ := A.exists_least_strate y.property hy.2
  have hne : X₁ ≠ Y₁ := by
    rintro rfl
    exact hxL ⟨⟨X₁, (mem_depl.1 hX₁).1⟩, (mem_depl.1 hX₁).2, (mem_depl.1 hY₁).2, hx.1, hxX₁.1⟩
  obtain ⟨K, hXK, hYK⟩ := le_of_compat hc
  exact hL3 X₁ Y₁ (mem_depl.1 hX₁).1 (mem_depl.1 hY₁).1
    (compat_of_le ((mem_depl.1 hX₁).2.trans hXK) ((mem_depl.1 hY₁).2.trans hYK)) hne x.val
    ⟨isLieu_of_mult hx.1, hxX₁⟩ y.val ⟨isLieu_of_mult hy.1, hyY₁⟩

theorem compat_of_toML (hL1 : A.AtL1) (hL3 : A.AtL3) (hCL : A.AtCL) {X Y : Mult 𝔉}
    (hc : (A.toML hL1 hL3).Compat X Y) : Compat X.val Y.val := by
  obtain ⟨L, hL⟩ := A.exists_isGLB X.val Y.val
  have hl : ∀ {z : 𝔉} (hz : A.IsLieu z), z ∉ A.omb L →
      (⟨z, A.isMult_of_isLieu hz⟩ : Mult 𝔉) ∉ (A.toML hL1 hL3).ombL X Y := by
    rintro z hz hzL ⟨Z, hZX, hZY, -, hzZ⟩
    refine hzL ⟨hz, A.ll_trans _ _ _ hzZ (A.at0 _ _ (hL.2 ?_))⟩
    rintro _ (rfl | rfl)
    exacts [hZX, hZY]
  have hlieu : ∀ {z : 𝔉} (hz : A.IsLieu z),
      (A.toML hL1 hL3).IsLieu (⟨z, A.isMult_of_isLieu hz⟩ : Mult 𝔉) := fun hz w hw =>
    Subtype.ext ((A.isLieu_iff (A.isMult_of_isLieu hz)).1 hz w.val w.property hw)
  exact hCL X.val Y.val L X.property Y.property hL fun x hx hxL y hy hyL =>
    hc _ ⟨hlieu hx.1, hx.2⟩ (hl hx.1 hxL) _ ⟨hlieu hy.1, hy.2⟩ (hl hy.1 hyL)

end SousAtelier

end Atelier


namespace ML

open Grothendieck.Folder156_6.Atelier renaming Compat → FCompat, IntLl → FIntLl

variable {M : Type*} [PartialOrder M]

section Comap

variable {N : Type*} [PartialOrder N]

/-- ML 0 to ML 5 are carried along an isomorphism of the data `(≤, ≪)` that matches `∥` on the
lieux, `∥` being symmetric and antireflexive on `M`. -/
def comap (D' : ML N) (e : M → N) (he : Function.Surjective e) (hle : ∀ X Y, e X ≤ e Y ↔ X ≤ Y)
    (ll : M → M → Prop) (hll : ∀ X Y, D'.ll (e X) (e Y) ↔ ll X Y) (par : M → M → Prop)
    (hpar : ∀ x y, par x y → par y x ∧ x ≠ y)
    (hpar' : ∀ x y, (∀ z, ll z x → z = x) → (∀ z, ll z y → z = y) →
      (D'.par (e x) (e y) ↔ par x y)) : ML M :=
  have hinj : ∀ X Y, e X = e Y → X = Y := fun X Y h =>
    le_antisymm ((hle X Y).1 h.le) ((hle Y X).1 h.ge)
  have hlieu : ∀ x, D'.IsLieu (e x) → ∀ z, ll z x → z = x := fun x hx z hz =>
    hinj z x (hx (e z) ((hll z x).2 hz))
  have hlieu' : ∀ x, (∀ z, ll z x → z = x) → D'.IsLieu (e x) := fun x hx y hy => by
    obtain ⟨z, rfl⟩ := he y
    rw [hx z ((hll z x).1 hy)]
  { ll := ll
    ll_refl := fun X => (hll X X).1 (D'.ll_refl _)
    ll_trans := fun X Y Z h1 h2 =>
      (hll X Z).1 (D'.ll_trans _ _ _ ((hll X Y).2 h1) ((hll Y Z).2 h2))
    ll_antisymm := fun X Y h1 h2 => hinj X Y (D'.ll_antisymm _ _ ((hll X Y).2 h1) ((hll Y X).2 h2))
    par := par
    ml0 := fun X Y h => (hll X Y).1 (D'.ml0 _ _ ((hle X Y).2 h))
    ml1 := fun Z X X' x hZX hX' hx hxZ hxX' => by
      obtain ⟨⟨Z', h1, h2, h3⟩, h4⟩ := D'.ml1 (e Z) (e X) (e X') (e x) ((hll Z X).2 hZX)
        ((hle X' X).2 hX') (hlieu' x hx) ((hll x Z).2 hxZ) ((hll x X').2 hxX')
      obtain ⟨Z', rfl⟩ := he Z'
      refine ⟨⟨Z', (hle Z' Z).1 h1, (hll Z' X').1 h2, (hll x Z').1 h3⟩, fun hZX => ?_⟩
      obtain ⟨Z'', h5, h6, h7⟩ := h4 ((hle Z X).2 hZX)
      obtain ⟨Z'', rfl⟩ := he Z''
      exact ⟨Z'', (hle Z'' Z).1 h5, (hle Z'' X').1 h6, (hll x Z'').1 h7⟩
    ml2 := fun X => by
      obtain ⟨x, h1, h2, h3⟩ := D'.ml2 (e X)
      obtain ⟨x, rfl⟩ := he x
      exact ⟨x, hlieu x h1, (hll x X).1 h2, fun X' hX' h =>
        hinj X' X (h3 (e X') ((hle X' X).2 hX') ((hll x X').2 h))⟩
    ml3 := fun X x hx hxX => by
      obtain ⟨X', h1, h2, h3⟩ := D'.ml3 (e X) (e x) (hlieu' x hx) ((hll x X).2 hxX)
      obtain ⟨X', rfl⟩ := he X'
      exact ⟨X', (hle X' X).1 h1, (hll x X').1 h2, fun X'' h4 h5 =>
        hinj X'' X' (h3 (e X'') ((hle X'' X').2 h4) ((hll x X'').2 h5))⟩
    ml4 := hpar
    ml5 := fun X Y y x hYX hy hyY hx hxX hxY =>
      (hpar' x y hx hy).1 (D'.ml5 (e X) (e Y) (e y) (e x) ((hle Y X).2 hYX) (hlieu' y hy)
        ((hll y Y).2 hyY) (hlieu' x hx) ((hll x X).2 hxX) fun h => hxY ((hll x Y).1 h)) }

end Comap

variable (D : ML M)

/-- Page 35: `F ∈ Φ`, a part of `𝓜` closed for `≤` and formed of pairwise compatible elements
(compatibility (1) of page 29). -/
@[montpellier "156-7, 35"]
def IsPhi (F : Set M) : Prop := IsLowerSet F ∧ ∀ X ∈ F, ∀ Y ∈ F, D.Compat X Y

/-- Page 35: the set `Φ`. -/
@[montpellier "156-7, 35"]
def phi : Set (Set M) := {F | D.IsPhi F}

/-- Page 35: the refinement of `Φ`, `F ≪ G` iff every element of `F` refines an element
of `G`. -/
@[montpellier "156-7, 35"]
def FigLl (F G : Set M) : Prop := ∀ X ∈ F, ∃ Y ∈ G, D.ll X Y

/-- Pages 35–36: a *sous-atelier spécieux* of `Φ`, a part `𝔉 ⊂ Φ` with (i) closed parts of a
member are members, (ii) the union of two members is a member as soon as it is in `Φ`,
(iii) the `X̃ = 𝓜_{≤ X}` are members (page 36 writes `{{X}}`; page 35 names the `X̃` as the
elementary figures). Non-emptiness, which (iii) gives when `𝓜 ≠ ∅`, is added. -/
@[montpellier "156-7, 35–36"]
structure IsSousAtelier (𝔉 : Set (Set M)) : Prop where
  /-- `𝔉 ⊂ Φ`. -/
  sub : ∀ F ∈ 𝔉, D.IsPhi F
  /-- `𝔉 ≠ ∅` (added). -/
  nonempty : 𝔉.Nonempty
  /-- (i) -/
  i : ∀ F ∈ 𝔉, ∀ G : Set M, IsLowerSet G → G ⊆ F → G ∈ 𝔉
  /-- (ii) -/
  ii : ∀ F ∈ 𝔉, ∀ G ∈ 𝔉, D.IsPhi (F ∪ G) → F ∪ G ∈ 𝔉
  /-- (iii) -/
  iii : ∀ X : M, Set.Iic X ∈ 𝔉

variable {D}

theorem isPhi_Iic (X : M) : D.IsPhi (Set.Iic X) :=
  ⟨IsLowerSet.Iic X, fun _ h1 _ h2 => lemme3 h1 h2⟩

theorem compat_Iic {X Y : M} (h : D.Compat X Y) : D.IsPhi (Set.Iic X ∪ Set.Iic Y) := by
  refine ⟨(IsLowerSet.Iic X).union (IsLowerSet.Iic Y), ?_⟩
  rintro A (hA | hA) B (hB | hB)
  · exact lemme3 hA hB
  · exact lemme5 h hA hB
  · exact compat_comm (lemme5 h hB hA)
  · exact lemme3 hA hB

variable (D) in
/-- `Φ` itself is a sous-atelier spécieux. -/
theorem isSousAtelier_phi : D.IsSousAtelier D.phi where
  sub _ h := h
  nonempty := ⟨∅, isLowerSet_empty, by simp⟩
  i _ hF _ hG hGF := ⟨hG, fun _ hX _ hY => hF.2 _ (hGF hX) _ (hGF hY)⟩
  ii _ _ _ _ hc := hc
  iii := isPhi_Iic

theorem figLl_Iic {X : M} {G : Set M} : D.FigLl (Set.Iic X) G ↔ ∃ Y ∈ G, D.ll X Y := by
  refine ⟨fun h => h X le_rfl, fun ⟨Y, hY, hXY⟩ X' hX' => ⟨Y, hY, ?_⟩⟩
  exact D.ll_trans _ _ _ (D.ml0 _ _ hX') hXY

theorem Iic_eq_singleton {x : M} (hx : D.IsLieu x) : Set.Iic x = {x} := by
  ext y
  exact ⟨fun hy => hx y (D.ml0 _ _ hy), fun hy => hy ▸ le_rfl⟩

/-- At L 3 for the data: lieux interior to two distinct compatible elements are `∥` (ML 5). -/
theorem par_of_ombInt {X Y x y : M} (hc : D.Compat X Y) (hne : X ≠ Y) (hx : x ∈ D.ombInt X)
    (hy : y ∈ D.ombInt Y) : D.par x y := by
  by_cases hxL : x ∈ D.ombL X Y
  · obtain ⟨Z, hZX, hZY, hxZ⟩ := hxL
    have hXY : X ≤ Y := by
      rw [← hx.2.2 Z hZX hxZ.2]
      exact hZY
    exact (D.ml4 _ _ (D.ml5 Y X x y hXY hx.1 hx.2.1 hy.1 hy.2.1
      fun hyX => hne (hy.2.2 X hXY hyX))).1
  · by_cases hyL : y ∈ D.ombL X Y
    · obtain ⟨Z, hZX, hZY, hyZ⟩ := hyL
      have hYX : Y ≤ X := by
        rw [← hy.2.2 Z hZY hyZ.2]
        exact hZX
      exact D.ml5 X Y y x hYX hy.1 hy.2.1 hx.1 hx.2.1 fun hxY => hne (hx.2.2 Y hYX hxY).symm
    · exact hc x ⟨hx.1, hx.2.1⟩ hxL y ⟨hy.1, hy.2.1⟩ hyL

section Sous

variable {𝔉 : Set (Set M)} (h : D.IsSousAtelier 𝔉)

include h

theorem empty_mem : (∅ : Set M) ∈ 𝔉 := by
  obtain ⟨F, hF⟩ := h.nonempty
  exact h.i F hF ∅ isLowerSet_empty (Set.empty_subset F)

/-- The supremum of a family of `𝔉` is its union. -/
theorem isLUB_val {S : Set 𝔉} {s : 𝔉} (hs : IsLUB S s) : s.val = ⋃ F ∈ S, F.val := by
  have hU : IsLowerSet (⋃ F ∈ S, F.val) :=
    isLowerSet_iUnion₂ fun F _ => (h.sub F.val F.property).1
  have hUs : (⋃ F ∈ S, F.val) ⊆ s.val := Set.iUnion₂_subset fun F hF => hs.1 hF
  have hmem := h.i s.val s.property _ hU hUs
  refine Set.Subset.antisymm ?_ hUs
  have hub : (⟨_, hmem⟩ : 𝔉) ∈ upperBounds S := fun F hF =>
    Set.subset_biUnion_of_mem (u := fun F : 𝔉 => F.val) hF
  exact hs.2 hub

theorem isBot_iff {F : 𝔉} : IsBot F ↔ F.val = ∅ := by
  refine ⟨fun hF => Set.subset_empty_iff.1 (hF ⟨∅, empty_mem h⟩), fun hF G => ?_⟩
  change F.val ⊆ G.val
  rw [hF]
  exact Set.empty_subset _

/-- Page 35: the elementary figure `X̃ = 𝓜_{≤ X}`. -/
def tilde (X : M) : 𝔉 := ⟨Set.Iic X, h.iii X⟩

theorem tilde_val (X : M) : (tilde h X).val = Set.Iic X := rfl

theorem tilde_le_tilde {X Y : M} : tilde h X ≤ tilde h Y ↔ X ≤ Y := Set.Iic_subset_Iic

theorem tilde_injective : Function.Injective (tilde h) := fun _ _ hXY =>
  le_antisymm ((tilde_le_tilde h).1 hXY.le) ((tilde_le_tilde h).1 hXY.ge)

theorem tilde_le_iff {X : M} {F : 𝔉} : tilde h X ≤ F ↔ X ∈ F.val :=
  ⟨fun hX => hX (Set.mem_Iic.2 le_rfl), fun hX _ hY => (h.sub F.val F.property).1 hY hX⟩

theorem isMult_tilde (X : M) : IsMult (tilde h X) := by
  intro S s hs hle
  have hX : X ∈ s.val := hle (Set.mem_Iic.2 le_rfl)
  rw [isLUB_val h hs] at hX
  simp only [Set.mem_iUnion, exists_prop] at hX
  obtain ⟨F, hF, hXF⟩ := hX
  exact ⟨F, hF, (tilde_le_iff h).2 hXF⟩

theorem isLUB_tilde (F : 𝔉) : IsLUB (tilde h '' F.val) F := by
  refine ⟨?_, fun K hK X hX => (tilde_le_iff h).1 (hK ⟨X, hX, rfl⟩)⟩
  rintro _ ⟨X, hX, rfl⟩
  exact (tilde_le_iff h).2 hX

theorem exists_eq_tilde {F : 𝔉} (hF : IsMult F) : ∃ X ∈ F.val, F = tilde h X := by
  obtain ⟨_, ⟨X, hX, rfl⟩, hFX⟩ := hF _ F (isLUB_tilde h F) le_rfl
  exact ⟨X, hX, le_antisymm hFX ((tilde_le_iff h).2 hX)⟩

theorem isMult_iff {F : 𝔉} : IsMult F ↔ ∃ X, F = tilde h X :=
  ⟨fun hF => (exists_eq_tilde h hF).imp fun _ h => h.2, fun ⟨X, hX⟩ => hX ▸ isMult_tilde h X⟩

theorem compat_iff {F G : 𝔉} : FCompat F G ↔ D.IsPhi (F.val ∪ G.val) := by
  constructor
  · intro hc
    obtain ⟨H, hFH, hGH⟩ := le_of_compat hc
    refine ⟨(h.sub F.val F.property).1.union (h.sub G.val G.property).1, fun X hX Y hY => ?_⟩
    exact (h.sub H.val H.property).2 X (Set.union_subset hFH hGH hX) Y
      (Set.union_subset hFH hGH hY)
  · intro hc
    exact compat_of_le (H := ⟨_, h.ii F.val F.property G.val G.property hc⟩)
      Set.subset_union_left Set.subset_union_right

theorem compat_tilde {X Y : M} : FCompat (tilde h X) (tilde h Y) ↔ D.Compat X Y := by
  rw [compat_iff h]
  exact ⟨fun hc => hc.2 X (Or.inl le_rfl) Y (Or.inr le_rfl), compat_Iic⟩

theorem disj_tilde {X Y : M} :
    Disj (tilde h X) (tilde h Y) ↔ D.Compat X Y ∧ ∀ Z, Z ≤ X → Z ≤ Y → False := by
  rw [Disj, compat_tilde h]
  refine and_congr_right fun _ => ⟨fun hd Z hZX hZY => ?_, fun hd H hHX hHY => ?_⟩
  · have := (isBot_iff h).1 (hd (tilde h Z) ((tilde_le_tilde h).2 hZX)
      ((tilde_le_tilde h).2 hZY))
    exact (Set.eq_empty_iff_forall_notMem.1 this) Z (Set.mem_Iic.2 le_rfl)
  · refine (isBot_iff h).2 (Set.eq_empty_iff_forall_notMem.2 fun Z hZ => ?_)
    exact hd Z (hHX hZ) (hHY hZ)

/-- Disjoint figures of `𝔉` have pairwise disjoint lieux (At L 2, through Lemme 8). -/
theorem par_of_disj {F G : 𝔉} (hd : Disj F G) {Z₁ Z₂ : M} (h₁ : Z₁ ∈ F.val) (h₂ : Z₂ ∈ G.val) :
    ∀ x ∈ D.omb Z₁, ∀ y ∈ D.omb Z₂, D.par x y := by
  have h1 : Disj (tilde h Z₁) G := Atelier.disj_of_le hd ((tilde_le_iff h).2 h₁)
  have h2 : Disj (tilde h Z₂) (tilde h Z₁) :=
    Atelier.disj_of_le (Atelier.disj_comm h1) ((tilde_le_iff h).2 h₂)
  exact lemme8.1 ((disj_tilde h).1 (Atelier.disj_comm h2))

theorem disj_tilde_lieu {x y : M} (hx : D.IsLieu x) (hy : D.IsLieu y) :
    Disj (tilde h x) (tilde h y) ↔ D.par x y := by
  rw [disj_tilde h, lemme7 hx hy]
  constructor
  · rintro ⟨hc | hc, hn⟩
    · exact absurd (hc ▸ le_rfl) (hn x le_rfl)
    · exact hc
  · intro hp
    refine ⟨Or.inr hp, fun Z hZx hZy => (D.ml4 x y hp).2 ?_⟩
    rw [← hx Z (D.ml0 _ _ hZx), ← hy Z (D.ml0 _ _ hZy)]

theorem figLl_tilde {X Y : M} : D.FigLl (tilde h X).val (tilde h Y).val ↔ D.ll X Y :=
  figLl_Iic.trans ⟨fun ⟨_, hW, hXW⟩ => D.ll_trans _ _ _ hXW (D.ml0 _ _ hW),
    fun hXY => ⟨Y, Set.mem_Iic.2 le_rfl, hXY⟩⟩

theorem intLl_tilde {X Y : M} :
    FIntLl (fun F G : 𝔉 => D.FigLl F.val G.val) (tilde h X) (tilde h Y) ↔ D.IntLl X Y := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(figLl_tilde h).1 h1, fun X' hX'Y hll => tilde_injective h
      (h2 (tilde h X') (isMult_tilde h X') ((figLl_tilde h).2 hll) ((tilde_le_tilde h).2 hX'Y))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(figLl_tilde h).2 h1, fun Y' hY' hll hle => ?_⟩
    obtain ⟨Y₀, -, rfl⟩ := exists_eq_tilde h hY'
    exact congrArg (tilde h) (h2 Y₀ ((tilde_le_tilde h).1 hle) ((figLl_tilde h).1 hll))

/-- The refinement of page 35 is antisymmetric on `Φ` (ML 1 to ML 3, Lemmes 2 and 4). -/
theorem figLl_subset {F G : 𝔉} (h1 : D.FigLl F.val G.val) (h2 : D.FigLl G.val F.val) :
    F.val ⊆ G.val := by
  intro X hX
  obtain ⟨x, hx⟩ := nonempty_ombInt (D := D) X
  obtain ⟨Y, hY, hXY⟩ := h1 X hX
  obtain ⟨Y', hY'Y, hxY', hint⟩ := D.ml3 Y x hx.1 (D.ll_trans _ _ _ hx.2.1 hXY)
  have hY'G : Y' ∈ G.val := (h.sub G.val G.property).1 hY'Y hY
  obtain ⟨X₃, hX₃, hY'X₃⟩ := h2 Y' hY'G
  have hc := (h.sub F.val F.property).2 X hX X₃ hX₃
  have hXX₃ : X ≤ X₃ := ((lemme4 hc).2.2.2).2 ⟨x, hx, hx.1, D.ll_trans _ _ _ hxY' hY'X₃⟩
  have h3 : D.ll Y' X := lemme2_ll hY'X₃ hXX₃ ⟨hx.1, hxY', hint⟩ hx.2.1
  have h4 : D.ll X Y' := lemme2_ll hXY hY'Y hx hxY'
  rw [D.ll_antisymm _ _ h4 h3]
  exact hY'G

/-- Page 35: a sous-atelier spécieux of `Φ` (in particular `Φ`), with inclusion for `≤` and the
refinement `F ≪ G` iff every element of `F` refines an element of `G`, is an atelier: At 0 to
At 7. -/
@[montpellier "156-7, 35"]
def atelier : Atelier 𝔉 where
  ll F G := D.FigLl F.val G.val
  ll_refl _ X hX := ⟨X, hX, D.ll_refl X⟩
  ll_trans _ _ _ h1 h2 X hX := by
    obtain ⟨Y, hY, hXY⟩ := h1 X hX
    obtain ⟨Z, hZ, hYZ⟩ := h2 Y hY
    exact ⟨Z, hZ, D.ll_trans _ _ _ hXY hYZ⟩
  ll_antisymm _ _ h1 h2 :=
    Subtype.ext (Set.Subset.antisymm (figLl_subset h h1 h2) (figLl_subset h h2 h1))
  at0 _ _ hFG X hX := ⟨X, hFG hX, D.ll_refl X⟩
  at1 := by
    refine ⟨⟨⟨∅, empty_mem h⟩⟩, fun S ⟨H, hH⟩ => ?_⟩
    have hU : IsLowerSet (⋃ F ∈ S, F.val) :=
      isLowerSet_iUnion₂ fun F _ => (h.sub F.val F.property).1
    have hUH : (⋃ F ∈ S, F.val) ⊆ H.val := Set.iUnion₂_subset fun F hF => hH hF
    exact ⟨⟨_, h.i H.val H.property _ hU hUH⟩,
      fun F hF => Set.subset_biUnion_of_mem (u := fun F : 𝔉 => F.val) hF,
      fun K hK => Set.iUnion₂_subset fun F hF => hK hF⟩
  at2 F := ⟨fun _ hX => (mem_depl.1 hX).2, fun K hK X hX => (tilde_le_iff h).1
    (hK (mem_depl.2 ⟨isMult_tilde h X, (tilde_le_iff h).2 hX⟩))⟩
  at3 F G hc := by
    rw [compat_iff h]
    refine ⟨(h.sub F.val F.property).1.union (h.sub G.val G.property).1, ?_⟩
    have key : ∀ X ∈ F.val, ∀ Y ∈ G.val, D.Compat X Y := fun X hX Y hY =>
      (compat_tilde h).1 (hc _ (mem_depl.2 ⟨isMult_tilde h X, (tilde_le_iff h).2 hX⟩) _
        (mem_depl.2 ⟨isMult_tilde h Y, (tilde_le_iff h).2 hY⟩))
    rintro X (hX | hX) Y (hY | hY)
    · exact (h.sub F.val F.property).2 X hX Y hY
    · exact key X hX Y hY
    · exact compat_comm (key Y hY X hX)
    · exact (h.sub G.val G.property).2 X hX Y hY
  at4 F G := by
    constructor
    · intro hll X hX
      obtain ⟨X₀, -, rfl⟩ := exists_eq_tilde h (mem_depl.1 hX).1
      obtain ⟨Y₀, hY₀, hXY⟩ := hll X₀ ((tilde_le_iff h).1 (mem_depl.1 hX).2)
      exact ⟨tilde h Y₀, mem_depl.2 ⟨isMult_tilde h Y₀, (tilde_le_iff h).2 hY₀⟩,
        (figLl_tilde h).2 hXY⟩
    · intro H X hX
      obtain ⟨Y, hY, hXY⟩ := H (tilde h X) (mem_depl.2 ⟨isMult_tilde h X, (tilde_le_iff h).2 hX⟩)
      obtain ⟨Y₀, -, rfl⟩ := exists_eq_tilde h (mem_depl.1 hY).1
      exact ⟨Y₀, (tilde_le_iff h).1 (mem_depl.1 hY).2, (figLl_tilde h).1 hXY⟩
  at5 X Y hX hY hc hll := by
    obtain ⟨X₀, -, rfl⟩ := exists_eq_tilde h hX
    obtain ⟨Y₀, -, rfl⟩ := exists_eq_tilde h hY
    exact (tilde_le_tilde h).2 (((lemme4 ((compat_tilde h).1 hc)).1).2 ((figLl_tilde h).1 hll))
  at6 X F hX hll := by
    obtain ⟨X₀, -, rfl⟩ := exists_eq_tilde h hX
    obtain ⟨Y₀, hY₀, hXY⟩ := hll X₀ (Set.mem_Iic.2 le_rfl)
    obtain ⟨X', hX'Y, hint⟩ := cor1_28 hXY
    have hX'F : X' ∈ F.val := (h.sub F.val F.property).1 hX'Y hY₀
    refine ⟨tilde h X', ⟨mem_depl.2 ⟨isMult_tilde h X', (tilde_le_iff h).2 hX'F⟩,
      (figLl_tilde h).2 hint.1⟩, ?_⟩
    rintro Y ⟨hY, hXY'⟩
    obtain ⟨Y₁, -, rfl⟩ := exists_eq_tilde h (mem_depl.1 hY).1
    exact (tilde_le_tilde h).2 (lemme6_cor ((h.sub F.val F.property).2 X' hX'F Y₁
      ((tilde_le_iff h).1 (mem_depl.1 hY).2)) hint ((figLl_tilde h).1 hXY'))
  at7 X Y Z hX hY hZ hXY hYZ := by
    obtain ⟨X₀, -, rfl⟩ := exists_eq_tilde h hX
    obtain ⟨Y₀, -, rfl⟩ := exists_eq_tilde h hY
    obtain ⟨Z₀, -, rfl⟩ := exists_eq_tilde h hZ
    exact (intLl_tilde h).2 (cor4_29 ((intLl_tilde h).1 hXY) ((intLl_tilde h).1 hYZ))

theorem atelier_ll {F G : 𝔉} : (atelier h).ll F G ↔ D.FigLl F.val G.val := Iff.rfl

/-- The lieux of the atelier are the `x̃ = {x}`, `x` a lieu of the data. -/
theorem isLieu_atelier {F : 𝔉} : (atelier h).IsLieu F ↔ ∃ x, D.IsLieu x ∧ F = tilde h x := by
  constructor
  · rintro ⟨hb, hmin⟩
    obtain ⟨X, hX⟩ := Set.nonempty_iff_ne_empty'.2 fun he => hb ((isBot_iff h).2 he)
    obtain ⟨x, hx⟩ := nonempty_ombInt (D := D) X
    rcases hmin (tilde h x) (figLl_Iic.2 ⟨X, hX, hx.2.1⟩) with hb' | heq
    · exact absurd ((isBot_iff h).1 hb') (Set.nonempty_of_mem (Set.mem_Iic.2 le_rfl)).ne_empty
    · exact ⟨x, hx.1, heq.symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun hb => (Set.eq_empty_iff_forall_notMem.1 ((isBot_iff h).1 hb)) x
      (Set.mem_Iic.2 le_rfl), fun G hG => ?_⟩
    by_cases he : G.val = ∅
    · exact Or.inl ((isBot_iff h).2 he)
    · right
      have hsub : G.val ⊆ {x} := fun Y hY => by
        obtain ⟨W, hW, hYW⟩ := hG Y hY
        have hWx : W = x := hx W (D.ml0 _ _ hW)
        rw [hWx] at hYW
        exact hx Y hYW
      apply Subtype.ext
      rw [tilde_val, Iic_eq_singleton hx]
      obtain ⟨Y, hY⟩ := Set.nonempty_iff_ne_empty'.2 he
      have hYx : Y = x := hsub hY
      rw [hYx] at hY
      exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 hY)

theorem mem_omb_tilde {F : 𝔉} {X : M} :
    F ∈ (atelier h).omb (tilde h X) ↔ ∃ x ∈ D.omb X, F = tilde h x := by
  constructor
  · rintro ⟨hl, hll⟩
    obtain ⟨x, hx, rfl⟩ := (isLieu_atelier h).1 hl
    exact ⟨x, ⟨hx, (figLl_tilde h).1 hll⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(isLieu_atelier h).2 ⟨x, hx.1, rfl⟩, (figLl_tilde h).2 hx.2⟩

theorem mem_ombInt_tilde {F : 𝔉} {X : M} :
    F ∈ (atelier h).ombInt (tilde h X) ↔ ∃ x ∈ D.ombInt X, F = tilde h x := by
  constructor
  · rintro ⟨hl, hll⟩
    obtain ⟨x, hx, rfl⟩ := (isLieu_atelier h).1 hl
    exact ⟨x, ⟨hx, (intLl_tilde h).1 hll⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(isLieu_atelier h).2 ⟨x, hx.1, rfl⟩, (intLl_tilde h).2 hx.2⟩

/-- Page 35: the atelier satisfies At L 1 (ML 2). -/
@[montpellier "156-7, 35"]
theorem atL1 : (atelier h).AtL1 := fun X hX => by
  obtain ⟨X₀, -, rfl⟩ := exists_eq_tilde h hX
  obtain ⟨x, hx⟩ := nonempty_ombInt (D := D) X₀
  exact ⟨tilde h x, (mem_ombInt_tilde h).2 ⟨x, hx, rfl⟩⟩

/-- Page 35: the atelier satisfies At L 2 (Lemme 8 of page 33). -/
@[montpellier "156-7, 33, 35"]
theorem atL2 : (atelier h).AtL2 := fun X Y hX hY => by
  obtain ⟨X₀, -, rfl⟩ := exists_eq_tilde h hX
  obtain ⟨Y₀, -, rfl⟩ := exists_eq_tilde h hY
  rw [disj_tilde h, lemme8]
  constructor
  · intro H x hx y hy
    obtain ⟨x₀, hx₀, rfl⟩ := (mem_omb_tilde h).1 hx
    obtain ⟨y₀, hy₀, rfl⟩ := (mem_omb_tilde h).1 hy
    exact (disj_tilde_lieu h hx₀.1 hy₀.1).2 (H x₀ hx₀ y₀ hy₀)
  · intro H x hx y hy
    exact (disj_tilde_lieu h hx.1 hy.1).1 (H _ ((mem_omb_tilde h).2 ⟨x, hx, rfl⟩) _
      ((mem_omb_tilde h).2 ⟨y, hy, rfl⟩))

/-- Page 35: the atelier satisfies At L 3. -/
@[montpellier "156-7, 35"]
theorem atL3 : (atelier h).AtL3 := fun X Y hX hY hc hne x hx y hy => by
  obtain ⟨X₀, -, rfl⟩ := exists_eq_tilde h hX
  obtain ⟨Y₀, -, rfl⟩ := exists_eq_tilde h hY
  obtain ⟨x₀, hx₀, rfl⟩ := (mem_ombInt_tilde h).1 hx
  obtain ⟨y₀, hy₀, rfl⟩ := (mem_ombInt_tilde h).1 hy
  exact (disj_tilde_lieu h hx₀.1 hy₀.1).2 (par_of_ombInt ((compat_tilde h).1 hc)
    (fun he => hne (congrArg (tilde h) he)) hx₀ hy₀)

theorem isGLB_val {X Y : M} {L : 𝔉} (hL : IsGLB {tilde h X, tilde h Y} L) :
    L.val = Set.Iic X ∩ Set.Iic Y := by
  have h1 : L.val ⊆ Set.Iic X ∩ Set.Iic Y :=
    Set.subset_inter (hL.1 (Set.mem_insert _ _)) (hL.1 (Set.mem_insert_of_mem _ rfl))
  have hmem : Set.Iic X ∩ Set.Iic Y ∈ 𝔉 := h.i _ (h.iii X) _
    ((IsLowerSet.Iic X).inter (IsLowerSet.Iic Y)) Set.inter_subset_left
  have hlb : (⟨_, hmem⟩ : 𝔉) ∈ lowerBounds {tilde h X, tilde h Y} := by
    rintro _ (rfl | rfl)
    · exact Set.inter_subset_left
    · exact Set.inter_subset_right
  exact Set.Subset.antisymm h1 (hL.2 hlb)

/-- Page 35: the atelier satisfies At CL (spéc) (« vraie par définition », page 33). -/
@[montpellier "156-7, 33, 35"]
theorem atCL : (atelier h).AtCL := fun X Y L hX hY hL H => by
  obtain ⟨X₀, -, rfl⟩ := exists_eq_tilde h hX
  obtain ⟨Y₀, -, rfl⟩ := exists_eq_tilde h hY
  have hLv := isGLB_val h hL
  have hmemL : ∀ {x}, D.IsLieu x → tilde h x ∈ (atelier h).omb L → x ∈ D.ombL X₀ Y₀ :=
    fun hx ⟨_, hll⟩ => by
      obtain ⟨W, hW, hxW⟩ := figLl_Iic.1 hll
      rw [hLv] at hW
      exact ⟨W, hW.1, hW.2, hx, hxW⟩
  refine (compat_tilde h).2 fun x hx hxL y hy hyL => ?_
  exact (disj_tilde_lieu h hx.1 hy.1).1 (H _ ((mem_omb_tilde h).2 ⟨x, hx, rfl⟩)
    (fun h' => hxL (hmemL hx.1 h')) _ ((mem_omb_tilde h).2 ⟨y, hy, rfl⟩)
    (fun h' => hyL (hmemL hy.1 h')))

/-- The atelier satisfies At D (page 15), hence At D₀: a consequence of At L 2 and At L 3
(page 22, c)), proved here on the lieux, by ML 1, ML 3, ML 5. -/
theorem atD : (atelier h).AtD := by
  intro X Y X' Y' L R S hX hY hX' hY' hXX hYY hc hL hR hS hRS
  obtain ⟨X₀, -, rfl⟩ := exists_eq_tilde h hX
  obtain ⟨Y₀, -, rfl⟩ := exists_eq_tilde h hY
  obtain ⟨X₁, -, rfl⟩ := exists_eq_tilde h hX'
  obtain ⟨Y₁, -, rfl⟩ := exists_eq_tilde h hY'
  have hLv := isGLB_val h hL
  have hc₀ := (compat_tilde h).1 hc
  have hX₁ : D.ll X₁ X₀ := (figLl_tilde h).1 hXX
  have hY₁ : D.ll Y₁ Y₀ := (figLl_tilde h).1 hYY
  have restr_mem : ∀ {T : M} {Q : 𝔉}, (atelier h).IsRestr (tilde h T) L Q →
      ∀ {Z W : M}, Z ≤ T → W ≤ X₀ → W ≤ Y₀ → D.ll Z W → Z ∈ Q.val := by
    intro T Q hQ Z W hZT hWX hWY hZW
    have hWL : W ∈ L.val := by
      rw [hLv]
      exact ⟨hWX, hWY⟩
    have : tilde h Z ∈ depl Q := by
      rw [hQ.2]
      exact ⟨mem_depl.2 ⟨isMult_tilde h Z, (tilde_le_tilde h).2 hZT⟩, figLl_Iic.2 ⟨W, hWL, hZW⟩⟩
    exact (tilde_le_iff h).1 (mem_depl.1 this).2
  have inR : ∀ {T T₀ : M} {Q : 𝔉} {z Z : M}, (atelier h).IsRestr (tilde h T) L Q → D.ll T T₀ →
      Z ≤ T₀ → Z ≤ X₀ → Z ≤ Y₀ → z ∈ D.omb T → D.ll z Z → ∃ Z' ∈ Q.val, z ∈ D.omb Z' := by
    intro T T₀ Q z Z hQ hTT₀ hZT₀ hZX hZY hz hzZ
    obtain ⟨Z', hZ'T, hzZ', hint⟩ := D.ml3 T z hz.1 hz.2
    have hZ'Z : D.ll Z' Z :=
      lemme2_ll (D.ll_trans _ _ _ (D.ml0 _ _ hZ'T) hTT₀) hZT₀ ⟨hz.1, hzZ', hint⟩ hzZ
    exact ⟨Z', restr_mem hQ hZ'T hZX hZY hZ'Z, hz.1, hzZ'⟩
  refine (disj_tilde h).2 (lemme8.2 fun x hx y hy => ?_)
  have hxX₀ : x ∈ D.omb X₀ := ⟨hx.1, D.ll_trans _ _ _ hx.2 hX₁⟩
  have hyY₀ : y ∈ D.omb Y₀ := ⟨hy.1, D.ll_trans _ _ _ hy.2 hY₁⟩
  by_cases hxL : x ∈ D.ombL X₀ Y₀
  · obtain ⟨Z, hZX, hZY, hxZ⟩ := hxL
    by_cases hyL : y ∈ D.ombL X₀ Y₀
    · obtain ⟨Z₂, hZ₂X, hZ₂Y, hyZ₂⟩ := hyL
      obtain ⟨Z', hZ', hxZ'⟩ := inR hR hX₁ hZX hZX hZY hx hxZ.2
      obtain ⟨Z'', hZ'', hyZ''⟩ := inR hS hY₁ hZ₂Y hZ₂X hZ₂Y hy hyZ₂.2
      exact par_of_disj h hRS hZ' hZ'' x hxZ' y hyZ''
    · exact (D.ml4 _ _ (D.ml5 Y₀ Z x y hZY hx.1 hxZ.2 hy.1 hyY₀.2
        fun hyZ => hyL ⟨Z, hZX, hZY, hy.1, hyZ⟩)).1
  · by_cases hyL : y ∈ D.ombL X₀ Y₀
    · obtain ⟨Z, hZX, hZY, hyZ⟩ := hyL
      exact D.ml5 X₀ Z y x hZX hy.1 hyZ.2 hx.1 hxX₀.2 fun hxZ => hxL ⟨Z, hZX, hZY, hx.1, hxZ⟩
    · exact hc₀ x hxX₀ hxL y hyY₀ hyL

end Sous

end ML

/-- `F̃` as a part of the multistrates `𝓜`. -/
def deplM {𝔉 : Type*} [PartialOrder 𝔉] (F : 𝔉) : Set (Mult 𝔉) := {X | X.val ≤ F}

namespace Atelier

variable {𝔉 : Type*} [PartialOrder 𝔉] {A : Atelier 𝔉}

/-- Pages 35–36: every atelier with At L 1, At L 3, At CL (spéc) is, through `F ↦ F̃`, a
sous-atelier spécieux of the `Φ` built from its own data ML: `F̃` is in `Φ`, `F ↦ F̃` is an
embedding for `≤` and `≪`, and its image satisfies (i), (ii), (iii). -/
@[montpellier "156-7, 35–36"]
theorem sous_atelier (hL1 : A.AtL1) (hL3 : A.AtL3) (hCL : A.AtCL) :
    (∀ F : 𝔉, (A.toML hL1 hL3).IsPhi (deplM F)) ∧ (∀ F G : 𝔉, deplM F ⊆ deplM G ↔ F ≤ G) ∧
      (∀ F G : 𝔉, A.ll F G ↔ (A.toML hL1 hL3).FigLl (deplM F) (deplM G)) ∧
      (A.toML hL1 hL3).IsSousAtelier (Set.range (deplM (𝔉 := 𝔉))) := by
  have h1 : ∀ F : 𝔉, (A.toML hL1 hL3).IsPhi (deplM F) := fun F =>
    ⟨fun _ _ hba ha => le_trans hba ha, fun _ hX _ hY => compat_toML hL1 hL3 (compat_of_le hX hY)⟩
  refine ⟨h1, fun F G => ⟨fun hs => A.le_iff_depl_subset.2 fun X hX => ?_,
    fun hFG _ hX => le_trans hX hFG⟩, fun F G => ⟨fun hll X hX => ?_, fun H => ?_⟩, ?_⟩
  · exact mem_depl.2 ⟨(mem_depl.1 hX).1, @hs ⟨X, (mem_depl.1 hX).1⟩ (mem_depl.1 hX).2⟩
  · obtain ⟨Y, hY, hXY⟩ := (A.at4 F G).1 hll X.val (mem_depl.2 ⟨X.property, hX⟩)
    exact ⟨⟨Y, (mem_depl.1 hY).1⟩, (mem_depl.1 hY).2, hXY⟩
  · refine (A.at4 F G).2 fun X hX => ?_
    obtain ⟨Y, hY, hXY⟩ := H ⟨X, (mem_depl.1 hX).1⟩ (mem_depl.1 hX).2
    exact ⟨Y.val, mem_depl.2 ⟨Y.property, hY⟩, hXY⟩
  refine ⟨?_, ⟨_, ⟨A.at1.1.some, rfl⟩⟩, ?_, ?_, fun X => ⟨X.val, rfl⟩⟩
  · rintro _ ⟨F, rfl⟩
    exact h1 F
  · rintro _ ⟨F, rfl⟩ G hG hGF
    obtain ⟨H, hH⟩ := A.at1.2 (Subtype.val '' G) ⟨F, by rintro _ ⟨X, hX, rfl⟩; exact hGF hX⟩
    refine ⟨H, Set.ext fun X => ⟨fun hX => ?_, fun hX => hH.1 ⟨X, hX, rfl⟩⟩⟩
    obtain ⟨_, ⟨Y, hY, rfl⟩, hXY⟩ := X.property _ H hH hX
    exact hG hXY hY
  · rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ hc
    have hFG : Compat F G := A.at3 F G fun X hX Y hY =>
      compat_of_toML hL1 hL3 hCL (X := ⟨X, (mem_depl.1 hX).1⟩) (Y := ⟨Y, (mem_depl.1 hY).1⟩)
        (hc.2 _ (Or.inl (mem_depl.1 hX).2) _ (Or.inr (mem_depl.1 hY).2))
    obtain ⟨H, hH⟩ := A.at1.2 {F, G} hFG
    refine ⟨H, Set.ext fun X => ⟨fun hX => ?_, ?_⟩⟩
    · obtain ⟨K, hK, hXK⟩ := X.property _ H hH hX
      rcases hK with rfl | rfl
      · exact Or.inl hXK
      · exact Or.inr hXK
    · rintro (hX | hX)
      · exact le_trans hX (hH.1 (by simp))
      · exact le_trans hX (hH.1 (by simp))

end Atelier

/-- The disjunction `∥` on the multistrates. -/
def parM {𝔉 : Type*} [PartialOrder 𝔉] (X Y : Mult 𝔉) : Prop := Disj X.val Y.val

namespace Atelier

variable {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉)

/-- `∂X`, the strates `Y < X` (page 84). -/
def bd (X : 𝔉) : Set 𝔉 := {Y | IsMult Y ∧ Y < X}

/-- Page 89, Définition: `X° = {Y ∈ Omb X | Y ∥ ∂X}`, a part of `𝓜`. -/
@[montpellier "156-7, 89"]
def interior (X : 𝔉) : Set (Mult 𝔉) := {Y | A.ll Y.val X ∧ ∀ W ∈ bd X, Disj Y.val W}

/-- Page 92: `S_B = Supp_𝓜 (⋃_{X ∈ B} X°)` for a part `B` of `𝓜`; it is the `S_J` of the
formal lemma of page 96 for the family `X ↦ X°`. -/
@[montpellier "156-7, 92"]
def SA (B : Set (Mult 𝔉)) : Set (Mult 𝔉) := SJ parM (fun X : Mult 𝔉 => A.interior X.val) B

variable {A}

theorem parM_symm : ∀ X Y : Mult 𝔉, parM X Y → parM Y X := fun _ _ h => disj_comm h

theorem parM_irrefl : ∀ X : Mult 𝔉, ¬ parM X X := fun X => not_disj_self X.property

/-- A lieu interior to `X` is in `X°` (At L 2, At L 3). -/
theorem mem_interior_of_ombInt (hL2 : A.AtL2) (hL3 : A.AtL3) {X x : 𝔉} (hX : IsMult X)
    (hx : x ∈ A.ombInt X) : (⟨x, A.isMult_of_isLieu hx.1⟩ : Mult 𝔉) ∈ A.interior X := by
  refine ⟨hx.2.1, fun W hW => (hL2 x W (A.isMult_of_isLieu hx.1) hW.1).2 fun x' hx' y hy => ?_⟩
  have hx'x : x' = x :=
    (hx.1.2 x' hx'.2).resolve_left fun hb => not_isMult_of_isBot hb (A.isMult_of_isLieu hx'.1)
  subst hx'x
  obtain ⟨W₁, hW₁, hyW₁, -⟩ := A.exists_least_strate (A.isMult_of_isLieu hy.1) hy.2
  have hW₁X : W₁ < X := lt_of_le_of_lt (mem_depl.1 hW₁).2 hW.2
  exact hL3 X W₁ hX (mem_depl.1 hW₁).1 (compat_of_le le_rfl hW₁X.le) hW₁X.ne' x' hx y
    ⟨hy.1, hyW₁⟩

/-- Page 90: `X° ≠ ∅`, from At L 1 (with At L 2, At L 3). -/
@[montpellier "156-7, 90, 95"]
theorem interior_nonempty (hL1 : A.AtL1) (hL2 : A.AtL2) (hL3 : A.AtL3) {X : 𝔉}
    (hX : IsMult X) : (A.interior X).Nonempty := by
  obtain ⟨x, hx⟩ := hL1 X hX
  exact ⟨_, mem_interior_of_ombInt hL2 hL3 hX hx⟩

/-- An element of `X°` is disjoint from the restriction to a proper sub-figure `L < X`, which
is therefore empty. -/
theorem isBot_restr_of_mem_interior {X L R : 𝔉} {X' : Mult 𝔉} (hX' : X' ∈ A.interior X)
    (hLX : L < X) (hR : A.IsRestr X'.val L R) : IsBot R := by
  refine isBot_of_restr hR fun Z hZ hZL => ?_
  obtain ⟨W, hW, hZW⟩ := (A.at4 Z L).1 hZL Z (mem_depl_self (mem_depl.1 hZ).1)
  have hd : Disj Z W := disj_of_le (hX'.2 W ⟨(mem_depl.1 hW).1,
    lt_of_le_of_lt (mem_depl.1 hW).2 hLX⟩) (mem_depl.1 hZ).2
  have hZW' : Z ≤ W := A.at5 Z W (mem_depl.1 hZ).1 (mem_depl.1 hW).1 hd.1 hZW
  exact not_isMult_of_isBot (hd.2 Z le_rfl hZW') (mem_depl.1 hZ).1

/-- Page 95, **Lemme 4**: for compatible multistrates `X ≠ Y`, `X° ∥ Y°`. His proof, by At D:
for `L = X ∩ Y` distinct from `X` and `Y` the restrictions `X'_L`, `Y'_L` are empty; for
`L = Y` (say), `Y < X`, `X' ∥ Y`, and `Y' ≪ Y` gives `X' ∥ Y'` (At D₀). -/
@[montpellier "156-7, 95"]
theorem lemme4_95 (hD : A.AtD) {X Y : 𝔉} (hX : IsMult X) (hY : IsMult Y) (hc : Compat X Y)
    (hne : X ≠ Y) : ∀ X' ∈ A.interior X, ∀ Y' ∈ A.interior Y, parM X' Y' := by
  intro X' hX' Y' hY'
  obtain ⟨L, hL⟩ := A.exists_isGLB X Y
  have hLX : L ≤ X := hL.1 (Set.mem_insert _ _)
  have hLY : L ≤ Y := hL.1 (Set.mem_insert_of_mem _ rfl)
  by_cases h1 : L = X
  · have hXY : X < Y := lt_of_le_of_ne (h1 ▸ hLY) hne
    have hd : Disj Y'.val X := hY'.2 X ⟨hX, hXY⟩
    exact disj_comm (disj_of_ll hD Y'.property hX Y'.property X'.property hd
      (A.ll_refl _) hX'.1)
  by_cases h2 : L = Y
  · have hYX : Y < X := lt_of_le_of_ne (h2 ▸ hLX) (Ne.symm hne)
    have hd : Disj X'.val Y := hX'.2 Y ⟨hY, hYX⟩
    exact disj_of_ll hD X'.property hY X'.property Y'.property hd (A.ll_refl _) hY'.1
  obtain ⟨R, hR⟩ := A.exists_restr X'.val L
  obtain ⟨S, hS⟩ := A.exists_restr Y'.val L
  exact hD X Y X'.val Y'.val L R S hX hY X'.property Y'.property hX'.1 hY'.1 hc hL hR hS
    (disj_of_isBot (isBot_restr_of_mem_interior hX' (lt_of_le_of_ne hLX h1) hR))

/-- Page 94, **Lemme 3**: if `B ∪ {X}` is admissible (pairwise compatible), `X° ⊂ S_B ⇒ X ∈ B`.
His proof: an element `Z ∈ X°` (At L 1) is disjoint from `⋃_{Y ∈ B} Y°` by Lemme 4. -/
@[montpellier "156-7, 94–95"]
theorem lemme3_94 (hL1 : A.AtL1) (hL2 : A.AtL2) (hL3 : A.AtL3) (hD : A.AtD) {X : Mult 𝔉}
    {B : Set (Mult 𝔉)} (hadm : ∀ Y ∈ insert X B, ∀ Z ∈ insert X B, Compat Y.val Z.val)
    (h : A.interior X.val ⊆ A.SA B) : X ∈ B := by
  by_contra hXB
  obtain ⟨a, ha⟩ := interior_nonempty hL1 hL2 hL3 X.property
  have hco : a ∈ cosupp parM (⋃ Y ∈ B, A.interior Y.val) := by
    intro b hb
    simp only [Set.mem_iUnion, exists_prop] at hb
    obtain ⟨Y, hY, hbY⟩ := hb
    have hne : X.val ≠ Y.val := fun he => hXB (Subtype.ext he ▸ hY)
    exact lemme4_95 hD X.property Y.property (hadm X (Set.mem_insert _ _) Y
      (Set.mem_insert_of_mem _ hY)) hne a ha b hbY
  exact parM_irrefl a (h ha a hco)

/-- Page 93, **Théorème (a)**, for an atelier with At L 1 to At L 3 and At D: on the parts of
`F̃`, `B ↦ S_B` is an order embedding, `S_B ⊂ S_C ⟺ B ⊂ C` (Lemme 3, as on page 94). -/
@[montpellier "156-7, 93–95"]
theorem thm93_a_atelier (hL1 : A.AtL1) (hL2 : A.AtL2) (hL3 : A.AtL3) (hD : A.AtD) {F : 𝔉}
    {B C : Set (Mult 𝔉)} (hB : B ⊆ deplM F) (hC : C ⊆ deplM F) : A.SA B ⊆ A.SA C ↔ B ⊆ C := by
  refine ⟨fun h X hX => lemme3_94 hL1 hL2 hL3 hD ?_ ?_, fun h => supp_mono
    (Set.biUnion_subset_biUnion_left h)⟩
  · intro Y hY Z hZ
    have hY' : Y.val ≤ F := by
      rcases hY with rfl | hY
      exacts [hB hX, hC hY]
    have hZ' : Z.val ≤ F := by
      rcases hZ with rfl | hZ
      exacts [hB hX, hC hZ]
    exact compat_of_le hY' hZ'
  · refine (subset_supp parM_symm _).trans (h.trans' (supp_mono ?_))
    exact Set.subset_biUnion_of_mem (u := fun X : Mult 𝔉 => A.interior X.val) hX

/-- Page 93, **Théorème (b)**, suprema (« trivial »): `S_{⋃ Bₖ} = Supp (⋃ S_{Bₖ})`. -/
@[montpellier "156-7, 92–93"]
theorem thm93_sup_atelier {κ : Type*} (B : κ → Set (Mult 𝔉)) :
    A.SA (⋃ k, B k) = supp parM (⋃ k, A.SA (B k)) :=
  thm93_sup parM_symm B

/-- Page 89, **Lemme 1**: `X ∥ Y` iff `X'° ∥ Y'°` for all strates `X'` of `X`, `Y'` of `Y`.
The direct sense by At D₀, as on the page; the converse by At L 2 and At L 3, placing each lieu
in its least strate (At 6). -/
@[montpellier "156-7, 89"]
theorem lemme1_89 (hL2 : A.AtL2) (hL3 : A.AtL3) (hD : A.AtD) {X Y : 𝔉} (hX : IsMult X)
    (hY : IsMult Y) : Disj X Y ↔ ∀ X' ∈ depl X, ∀ Y' ∈ depl Y,
      ∀ U ∈ A.interior X', ∀ V ∈ A.interior Y', parM U V := by
  constructor
  · intro h X' hX' Y' hY' U hU V hV
    exact disj_of_ll hD hX hY U.property V.property h
      (A.ll_trans _ _ _ hU.1 (A.at0 _ _ (mem_depl.1 hX').2))
      (A.ll_trans _ _ _ hV.1 (A.at0 _ _ (mem_depl.1 hY').2))
  · intro H
    refine (hL2 X Y hX hY).2 fun x hx y hy => ?_
    obtain ⟨X₁, hX₁, hxX₁, -⟩ := A.exists_least_strate (A.isMult_of_isLieu hx.1) hx.2
    obtain ⟨Y₁, hY₁, hyY₁, -⟩ := A.exists_least_strate (A.isMult_of_isLieu hy.1) hy.2
    exact H X₁ hX₁ Y₁ hY₁ _ (mem_interior_of_ombInt hL2 hL3 (mem_depl.1 hX₁).1 ⟨hx.1, hxX₁⟩)
      _ (mem_interior_of_ombInt hL2 hL3 (mem_depl.1 hY₁).1 ⟨hy.1, hyY₁⟩)

/-- A lieu interior to a strate `X₀` of `X` with `X₀ ≪̊ X` is disjoint from `∂X` (At 7, At L 2,
At L 3). -/
theorem disj_bd_of_intLl (hL2 : A.AtL2) (hL3 : A.AtL3) {X x : 𝔉} (hX : IsMult X)
    (hx : A.IsLieu x) (hxX : IntLl A.ll x X) : ∀ W ∈ bd X, Disj x W :=
  (mem_interior_of_ombInt (x := x) hL2 hL3 hX ⟨hx, hxX⟩).2

/-- Page 89, **Lemme 2 a)**: for `Y ≪ X`, `Y ≪̊ X ⟺ Y° ⊂ X°` (At L 1 to At L 3, At D). The
direct sense is proved on the lieux (At L 2, At L 3) rather than by the restrictions of page 90;
the converse follows page 90, with At 5 in place of At D. -/
@[montpellier "156-7, 89–90"]
theorem lemme2a_89 (hL1 : A.AtL1) (hL2 : A.AtL2) (hL3 : A.AtL3) (hD : A.AtD) {X Y : 𝔉}
    (hX : IsMult X) (hY : IsMult Y) (hYX : A.ll Y X) :
    IntLl A.ll Y X ↔ A.interior Y ⊆ A.interior X := by
  constructor
  · intro hint Y' hY'
    refine ⟨A.ll_trans _ _ _ hY'.1 hYX, fun W hW => ?_⟩
    refine (hL2 Y'.val W Y'.property hW.1).2 fun x hx w hw => ?_
    obtain ⟨Y₁, hY₁, hxY₁, -⟩ :=
      A.exists_least_strate (A.isMult_of_isLieu hx.1) (A.ll_trans _ _ _ hx.2 hY'.1)
    have hY₁Y : Y₁ = Y := by
      by_contra hne
      have hd : Disj Y'.val Y₁ := hY'.2 Y₁ ⟨(mem_depl.1 hY₁).1,
        lt_of_le_of_ne (mem_depl.1 hY₁).2 hne⟩
      exact not_disj_self (A.isMult_of_isLieu hx.1) (disj_of_ll hD Y'.property
        (mem_depl.1 hY₁).1 (A.isMult_of_isLieu hx.1) (A.isMult_of_isLieu hx.1) hd hx.2 hxY₁.1)
    subst hY₁Y
    have hxX : IntLl A.ll x X := A.at7 _ _ _ (A.isMult_of_isLieu hx.1) hY hX hxY₁ hint
    have := disj_bd_of_intLl hL2 hL3 hX hx.1 hxX W hW
    exact disj_of_ll hD (A.isMult_of_isLieu hx.1) hW.1 (A.isMult_of_isLieu hx.1)
      (A.isMult_of_isLieu hw.1) this (A.ll_refl _) hw.2
  · intro hsub
    refine ⟨hYX, fun W hW hYW hWX => by_contra fun hne => ?_⟩
    obtain ⟨Z, hZ⟩ := interior_nonempty hL1 hL2 hL3 hY
    have hd : Disj Z.val W := (hsub hZ).2 W ⟨hW, lt_of_le_of_ne hWX hne⟩
    have hZW : Z.val ≤ W := A.at5 _ _ Z.property hW hd.1 (A.ll_trans _ _ _ hZ.1 hYW)
    exact not_isMult_of_isBot (hd.2 _ le_rfl hZW) Z.property

/-- Page 89, **Lemme 2 b)**: for `Y ≪ X`, `Y ∈ X°` iff `Y'° ⊂ X°` for every strate `Y'` of `Y`.
The direct sense as on page 90 (`X°` is closed under `≪`, by At D₀); the converse on the lieux,
through a). -/
@[montpellier "156-7, 89–91"]
theorem lemme2b_89 (hL1 : A.AtL1) (hL2 : A.AtL2) (hL3 : A.AtL3) (hD : A.AtD) {X Y : 𝔉}
    (hX : IsMult X) (hY : IsMult Y) (hYX : A.ll Y X) :
    (⟨Y, hY⟩ : Mult 𝔉) ∈ A.interior X ↔ ∀ Y' ∈ depl Y, A.interior Y' ⊆ A.interior X := by
  constructor
  · intro hYi Y' hY' Z hZ
    have hZY : A.ll Z.val Y := A.ll_trans _ _ _ hZ.1 (A.at0 _ _ (mem_depl.1 hY').2)
    refine ⟨A.ll_trans _ _ _ hZY hYX, fun W hW => ?_⟩
    exact disj_of_ll hD hY hW.1 Z.property hW.1 (hYi.2 W hW) hZY (A.ll_refl _)
  · intro H
    refine ⟨hYX, fun W hW => (hL2 Y W hY hW.1).2 fun x hx w hw => ?_⟩
    obtain ⟨Y₁, hY₁, hxY₁, -⟩ := A.exists_least_strate (A.isMult_of_isLieu hx.1) hx.2
    have hY₁X : A.ll Y₁ X := A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hY₁).2) hYX
    have hint := (lemme2a_89 hL1 hL2 hL3 hD hX (mem_depl.1 hY₁).1 hY₁X).2 (H Y₁ hY₁)
    have hxX : IntLl A.ll x X :=
      A.at7 _ _ _ (A.isMult_of_isLieu hx.1) (mem_depl.1 hY₁).1 hX hxY₁ hint
    exact disj_of_ll hD (A.isMult_of_isLieu hx.1) hW.1 (A.isMult_of_isLieu hx.1)
      (A.isMult_of_isLieu hw.1) (disj_bd_of_intLl hL2 hL3 hX hx.1 hxX W hW) (A.ll_refl _) hw.2

end Atelier

/-- Page 86: `X°_s = supp_𝓜 X ∩ cosupp_𝓜 ∂X`, the open stratum defined by supports (page 84). -/
@[montpellier "156-7, 84, 86"]
def interiorS {𝔉 : Type*} [PartialOrder 𝔉] (X : Mult 𝔉) : Set (Mult 𝔉) :=
  supp parM {X} ∩ cosupp parM {Y | Y.val < X.val}

namespace Atelier

variable {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉)

/-- At supp 1 (page 86): `Y ∈ X°_s ⇒ Y ≪ X`. The margin of page 86 finds it « un peu
artificiel ». -/
@[montpellier "156-7, 86"]
def AtSupp1 : Prop := ∀ X Y : Mult 𝔉, Y ∈ interiorS X → A.ll Y.val X.val

variable {A}

/-- Page 86, **Corollaire**: under At supp 1 and At D, `X°_s` is the set of `Y ∈ Omb X`
disjoint from `∂X` (the `X°` of page 89). Page 86 writes the condition as `Y_{∂X} = ∅`, which
page 89 glosses as `Y ∥ ∂X`; the latter is used. The inclusion `⊂` is At supp 1; for `⊃`,
`Y ≪ X` gives `Y ∈ supp_𝓜 X` by At D₀. -/
@[montpellier "156-7, 86"]
theorem cor86 (hS : A.AtSupp1) (hD : A.AtD) (X : Mult 𝔉) : interiorS X = A.interior X.val := by
  ext Y
  constructor
  · intro hY
    exact ⟨hS X Y hY, fun W hW => hY.2 ⟨W, hW.1⟩ hW.2⟩
  · intro hY
    refine ⟨fun W hW => disj_comm (disj_of_ll hD W.property X.property W.property Y.property
      (hW X rfl) (A.ll_refl _) hY.1), fun Y' hY' => hY.2 Y'.val ⟨Y'.property, hY'⟩⟩

end Atelier

section Cliques

theorem cosupp_image {β γ : Type*} {r : β → β → Prop} {r' : γ → γ → Prop} {e : β → γ}
    (he : Function.Bijective e) (hr : ∀ a b, r' (e a) (e b) ↔ r a b) (S : Set β) :
    cosupp r' (e '' S) = e '' cosupp r S := by
  ext y
  obtain ⟨a, rfl⟩ := he.2 y
  rw [he.1.mem_set_image]
  constructor
  · intro h b hb
    exact (hr a b).1 (h (e b) ⟨b, hb, rfl⟩)
  · rintro h _ ⟨b, hb, rfl⟩
    exact (hr a b).2 (h b hb)

theorem supp_image {β γ : Type*} {r : β → β → Prop} {r' : γ → γ → Prop} {e : β → γ}
    (he : Function.Bijective e) (hr : ∀ a b, r' (e a) (e b) ↔ r a b) (S : Set β) :
    supp r' (e '' S) = e '' supp r S := by
  rw [supp, supp, cosupp_image he hr, cosupp_image he hr]

theorem SJ_singleton {β ι : Type*} (r : β → β → Prop) (f : ι → β) (J : Set ι) :
    SJ r (fun i => {f i}) J = supp r (f '' J) := by
  rw [SJ, Set.image_eq_iUnion]

/-- `Fin n` with the discrete order (`≤` is equality). -/
def Pt (n : ℕ) : Type := Fin n

instance (n : ℕ) : PartialOrder (Pt n) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

variable {α : Type*} [PartialOrder α] (hle : ∀ x y : α, x ≤ y → x = y) (par : α → α → Prop)
  (hpar : ∀ x y, par x y → par y x ∧ x ≠ y)

/-- The data `(𝓜, ≤, ≪, ∥)` of a graph `∥` on a discretely ordered set, `≪` being equality:
ML 1 to ML 3 are trivial and ML 5 is vacuous (the NB of page 34). -/
def discreteML : ML α where
  ll := Eq
  ll_refl _ := rfl
  ll_trans _ _ _ h1 h2 := h1.trans h2
  ll_antisymm _ _ h _ := h
  par := par
  ml0 := hle
  ml1 Z _ _ _ hZX hX' _ hxZ _ := ⟨⟨Z, le_rfl, hZX.trans (hle _ _ hX').symm, hxZ⟩,
    fun _ => ⟨Z, le_rfl, (hZX.trans (hle _ _ hX').symm).le, hxZ⟩⟩
  ml2 X := ⟨X, fun _ h => h, rfl, fun _ hX' _ => hle _ _ hX'⟩
  ml3 X _ _ hxX := ⟨X, le_rfl, hxX, fun _ h1 _ => hle _ _ h1⟩
  ml4 := hpar
  ml5 _ _ _ _ hYX _ _ _ hxX hxY := absurd (hxX.trans (hle _ _ hYX).symm) hxY

/-- The *clique atelier* of a graph: `Φ` of page 35 for the discrete data, whose figures are
the cliques (sets of pairwise `∥` points), the multistrates and lieux being the points. -/
abbrev cliqueAtelier : Atelier (discreteML hle par hpar).phi :=
  ML.atelier (ML.isSousAtelier_phi _)

/-- The point `x` as the multistrate `{x}` of the clique atelier. -/
def ptM (x : α) : Mult (discreteML hle par hpar).phi :=
  ⟨ML.tilde (ML.isSousAtelier_phi _) x, ML.isMult_tilde _ x⟩

/-- The clique atelier satisfies At 1 to At 7 (it is an `Atelier`), At L 1 to At L 3,
At CL (spéc) and At D. -/
theorem cliqueAtelier_axioms : (cliqueAtelier hle par hpar).AtL1 ∧
    (cliqueAtelier hle par hpar).AtL2 ∧ (cliqueAtelier hle par hpar).AtL3 ∧
    (cliqueAtelier hle par hpar).AtCL ∧ (cliqueAtelier hle par hpar).AtD :=
  ⟨ML.atL1 _, ML.atL2 _, ML.atL3 _, ML.atCL _, ML.atD _⟩

theorem ptM_bijective : Function.Bijective (ptM hle par hpar) := by
  refine ⟨fun x y hxy => ML.tilde_injective (ML.isSousAtelier_phi _)
    (congrArg Subtype.val hxy), fun X => ?_⟩
  obtain ⟨x, -, hx⟩ := ML.exists_eq_tilde (ML.isSousAtelier_phi _) X.property
  exact ⟨x, Subtype.ext hx.symm⟩

theorem parM_pt (x y : α) : parM (ptM hle par hpar x) (ptM hle par hpar y) ↔ par x y :=
  ML.disj_tilde_lieu (ML.isSousAtelier_phi (discreteML hle par hpar)) (fun _ h => h)
    (fun _ h => h)

/-- In the clique atelier `{x}° = {{x}}`: `∂{x}` is empty. -/
theorem interior_pt (x : α) :
    (cliqueAtelier hle par hpar).interior (ptM hle par hpar x).val = {ptM hle par hpar x} := by
  have h := ML.isSousAtelier_phi (discreteML hle par hpar)
  ext ⟨Y, hY⟩
  obtain ⟨y, -, rfl⟩ := ML.exists_eq_tilde h hY
  constructor
  · rintro ⟨hll, -⟩
    have hyx : y = x := (ML.figLl_tilde h).1 hll
    subst hyx
    rfl
  · intro hmem
    have hyx : y = x := ML.tilde_injective h (Subtype.ext_iff.1 hmem)
    subst hyx
    refine ⟨(cliqueAtelier hle par hpar).ll_refl _, fun W hW => absurd hW.2 ?_⟩
    obtain ⟨w, -, rfl⟩ := ML.exists_eq_tilde h hW.1
    intro hlt
    exact hlt.ne (congrArg (ML.tilde h) (hle _ _ ((ML.tilde_le_tilde h).1 hlt.le)))

/-- In the clique atelier, `S_B` for `B = {{x} | x ∈ S}` is the support of `S` in the graph. -/
theorem SA_pt (S : Set α) :
    (cliqueAtelier hle par hpar).SA (ptM hle par hpar '' S) = ptM hle par hpar '' supp par S := by
  have hU : (⋃ X ∈ ptM hle par hpar '' S, (cliqueAtelier hle par hpar).interior X.val) =
      ptM hle par hpar '' S := by
    rw [Set.biUnion_image]
    simp_rw [interior_pt]
    exact (Set.image_eq_iUnion _ S).symm
  rw [Atelier.SA, SJ, hU, supp_image (ptM_bijective hle par hpar) (parM_pt hle par hpar)]

theorem cosupp_pt (S : Set α) :
    cosupp parM (ptM hle par hpar '' S) = ptM hle par hpar '' cosupp par S :=
  cosupp_image (ptM_bijective hle par hpar) (parM_pt hle par hpar) S

/-- A family of pairwise `∥` points is a figure of the clique atelier. -/
theorem exists_figure {ι : Type*} (f : ι → α) (hadj : ∀ i j, i ≠ j → par (f i) (f j)) :
    ∃ F : (discreteML hle par hpar).phi, ∀ x, (ptM hle par hpar x).val ≤ F ↔ x ∈ Set.range f := by
  have hF : (discreteML hle par hpar).IsPhi (Set.range f) := by
    refine ⟨fun _ _ hba ha => (hle _ _ hba) ▸ ha, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine (ML.lemme7 (D := discreteML hle par hpar) (fun _ h => h) (fun _ h => h)).2 ?_
    by_cases hij : i = j
    · exact Or.inl (congrArg f hij)
    · exact Or.inr (hadj i j hij)
  exact ⟨⟨_, hF⟩, fun x => ML.tilde_le_iff (ML.isSousAtelier_phi _)⟩

end Cliques

section Counterexamples

variable {α : Type} [PartialOrder α] (hle : ∀ x y : α, x ≤ y → x = y) (par : α → α → Prop)
  (hpar : ∀ x y, par x y → par y x ∧ x ≠ y)

include hle hpar in
/-- Transfer of a failure of (b) for infima from the formal lemma of page 96, for singletons
`{f i}` pairwise `∥` in a graph, to the clique atelier of the graph, where `{x}° = {{x}}` and
`S_B` is the support in the graph. -/
theorem inf_false_of_graph {ι : Type*} (f : ι → α) (hf : Function.Injective f)
    (hadj : ∀ i j, i ≠ j → par (f i) (f j)) (J K : Set ι)
    (h : SJ par (fun i => {f i}) J ∩ SJ par (fun i => {f i}) K ≠
      SJ par (fun i => {f i}) (J ∩ K)) :
    ∃ (𝔉 : Type) (_ : PartialOrder 𝔉) (A : Atelier 𝔉) (F : 𝔉) (B C : Set (Mult 𝔉)),
      A.AtL1 ∧ A.AtL2 ∧ A.AtL3 ∧ A.AtCL ∧ A.AtD ∧ B ⊆ deplM F ∧ C ⊆ deplM F ∧
      A.SA B ∩ A.SA C ≠ A.SA (B ∩ C) := by
  have hinj := (ptM_bijective hle par hpar).1
  obtain ⟨F, hF⟩ := exists_figure hle par hpar f hadj
  obtain ⟨h1, h2, h3, h4, h5⟩ := cliqueAtelier_axioms hle par hpar
  refine ⟨_, inferInstance, cliqueAtelier hle par hpar, F, ptM hle par hpar '' (f '' J),
    ptM hle par hpar '' (f '' K), h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩
    exact (hF _).2 ⟨i, rfl⟩
  · rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩
    exact (hF _).2 ⟨i, rfl⟩
  · rw [← Set.image_inter hinj, ← Set.image_inter hf, SA_pt, SA_pt, SA_pt,
      ← Set.image_inter hinj]
    intro heq
    refine h ?_
    rw [SJ_singleton, SJ_singleton, SJ_singleton]
    exact hinj.image_injective heq

include hle hpar in
/-- Transfer of a failure of (c) from the formal lemma of page 96 to the clique atelier. -/
theorem diff_false_of_graph {ι : Type*} (f : ι → α) (hf : Function.Injective f)
    (hadj : ∀ i j, i ≠ j → par (f i) (f j)) (J K : Set ι) (hKJ : K ⊆ J)
    (h : SJ par (fun i => {f i}) (J \ K) ≠
      SJ par (fun i => {f i}) J ∩ cosupp par (SJ par (fun i => {f i}) K)) :
    ∃ (𝔉 : Type) (_ : PartialOrder 𝔉) (A : Atelier 𝔉) (F : 𝔉) (B C : Set (Mult 𝔉)),
      A.AtL1 ∧ A.AtL2 ∧ A.AtL3 ∧ A.AtCL ∧ A.AtD ∧ C ⊆ B ∧ B ⊆ deplM F ∧
      A.SA (B \ C) ≠ A.SA B ∩ cosupp parM (A.SA C) := by
  have hinj := (ptM_bijective hle par hpar).1
  obtain ⟨F, hF⟩ := exists_figure hle par hpar f hadj
  obtain ⟨h1, h2, h3, h4, h5⟩ := cliqueAtelier_axioms hle par hpar
  refine ⟨_, inferInstance, cliqueAtelier hle par hpar, F, ptM hle par hpar '' (f '' J),
    ptM hle par hpar '' (f '' K), h1, h2, h3, h4, h5, Set.image_mono (Set.image_mono hKJ), ?_,
    ?_⟩
  · rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩
    exact (hF _).2 ⟨i, rfl⟩
  · rw [← Set.image_sdiff hinj, ← Set.image_sdiff hf, SA_pt, SA_pt, SA_pt, cosupp_pt,
      ← Set.image_inter hinj]
    intro heq
    refine h ?_
    rw [SJ_singleton, SJ_singleton, SJ_singleton]
    exact hinj.image_injective heq

theorem par_of_graph {n : ℕ} (E : Finset (ℕ × ℕ))
    (hs : ∀ x y : Fin n, edgeRel E x y → edgeRel E y x) (hirr : ∀ x : Fin n, ¬ edgeRel E x x) :
    ∀ x y : Pt n, edgeRel E x y → edgeRel E y x ∧ x ≠ y := fun x y hxy =>
  ⟨hs x y hxy, fun he => hirr x (by rw [he] at hxy ⊢; exact hxy)⟩

/-- Page 93, **Théorème (b) for infima is false for ateliers**: the clique atelier of the
five-point graph `E5` (`thm93_inf_false`) satisfies At 1 to At 7, At L 1 to At L 3,
At CL (spéc) and At D; in it the figure `F = {0, 1, 2}` (a clique) and `B = {0, 1}`,
`C = {0, 2}` have `S_B ∩ S_C = {0, 3} ≠ {0} = S_{B ∩ C}`. -/
@[montpellier "156-7, 93"]
theorem thm93_inf_false_atelier :
    ∃ (𝔉 : Type) (_ : PartialOrder 𝔉) (A : Atelier 𝔉) (F : 𝔉) (B C : Set (Mult 𝔉)),
      A.AtL1 ∧ A.AtL2 ∧ A.AtL3 ∧ A.AtCL ∧ A.AtD ∧ B ⊆ deplM F ∧ C ⊆ deplM F ∧
      A.SA B ∩ A.SA C ≠ A.SA (B ∩ C) := by
  obtain ⟨hs, hirr, hadj, h1, h2⟩ := thm93_inf_false
  have hne : SJ (edgeRel E5) (fun i => {f5 i}) (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ∩
      SJ (edgeRel E5) (fun i => {f5 i}) (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) ≠
      SJ (edgeRel E5) (fun i => {f5 i}) ((({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ∩
        (({0, 2} : Finset (Fin 3)) : Set (Fin 3))) := by
    rw [h1, ← Finset.coe_inter, h2]
    intro h
    have : (3 : Fin 5) ∈ ({0} : Set (Fin 5)) := h ▸ Or.inr rfl
    exact absurd this (by decide)
  exact inf_false_of_graph (α := Pt 5) (fun _ _ h => h) (edgeRel E5) (par_of_graph E5 hs hirr)
    f5 (Fin.castLE_injective (by decide)) hadj _ _ hne

/-- Page 93, **Théorème (c) is false for ateliers**, on the clique atelier of the path
`A' — A — B — B'` of page 98: for `F = {A, B}`, `B = {A, B}`, `C = {A}`,
`S_{B ∖ C} = {B} ≠ {A', B} = S_B ∩ ∁ S_C`. -/
@[montpellier "156-7, 93, 98"]
theorem thm93_diff_false_atelier :
    ∃ (𝔉 : Type) (_ : PartialOrder 𝔉) (A : Atelier 𝔉) (F : 𝔉) (B C : Set (Mult 𝔉)),
      A.AtL1 ∧ A.AtL2 ∧ A.AtL3 ∧ A.AtCL ∧ A.AtD ∧ C ⊆ B ∧ B ⊆ deplM F ∧
      A.SA (B \ C) ≠ A.SA B ∩ cosupp parM (A.SA C) := by
  obtain ⟨h1, h2⟩ := thm93_diff_false
  have hne : SJ (edgeRel E4) (fun i => {fpath i})
      ((({0, 1} : Finset (Fin 2)) : Set (Fin 2)) \ (({0} : Finset (Fin 2)) : Set (Fin 2))) ≠
      SJ (edgeRel E4) (fun i => {fpath i}) (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) ∩
        cosupp (edgeRel E4) (SJ (edgeRel E4) (fun i => {fpath i})
          (({0} : Finset (Fin 2)) : Set (Fin 2))) := by
    rw [← Finset.coe_sdiff, show ({0, 1} \ {0} : Finset (Fin 2)) = {1} by decide, h1, h2]
    intro h
    have : (0 : Fin 4) ∈ ({2} : Set (Fin 4)) := h ▸ Or.inl rfl
    exact absurd this (by decide)
  exact diff_false_of_graph (α := Pt 4) (fun _ _ h => h) (edgeRel E4)
    (par_of_graph E4 (by decide) (by decide)) fpath
    (fun a b => (show ∀ a b : Fin 2, fpath a = fpath b → a = b by decide) a b)
    (by decide) _ _ (by simp) hne

/-- Page 93, Théorème (c), on the clique atelier of the five-cycle (`thm93_diff_false_cycle`):
`S_{{0,1} ∖ {0}} = {1} ≠ {1, 4} = S_{0,1} ∩ ∁ S_{0}`. -/
@[montpellier "156-7, 93"]
theorem thm93_diff_false_cycle_atelier :
    ∃ (𝔉 : Type) (_ : PartialOrder 𝔉) (A : Atelier 𝔉) (F : 𝔉) (B C : Set (Mult 𝔉)),
      A.AtL1 ∧ A.AtL2 ∧ A.AtL3 ∧ A.AtCL ∧ A.AtD ∧ C ⊆ B ∧ B ⊆ deplM F ∧
      A.SA (B \ C) ≠ A.SA B ∩ cosupp parM (A.SA C) := by
  obtain ⟨hs, hirr, -, h1, h2⟩ := thm93_diff_false_cycle
  have hne : SJ (edgeRel C5) (fun i => {fcyc i})
      ((({0, 1} : Finset (Fin 2)) : Set (Fin 2)) \ (({0} : Finset (Fin 2)) : Set (Fin 2))) ≠
      SJ (edgeRel C5) (fun i => {fcyc i}) (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) ∩
        cosupp (edgeRel C5) (SJ (edgeRel C5) (fun i => {fcyc i})
          (({0} : Finset (Fin 2)) : Set (Fin 2))) := by
    rw [← Finset.coe_sdiff, show ({0, 1} \ {0} : Finset (Fin 2)) = {1} by decide, h1, h2]
    intro h
    have : (4 : Fin 5) ∈ ({1} : Set (Fin 5)) := h ▸ Or.inr rfl
    exact absurd this (by decide)
  exact diff_false_of_graph (α := Pt 5) (fun _ _ h => h) (edgeRel C5)
    (par_of_graph C5 hs hirr) fcyc
    (fun a b => (show ∀ a b : Fin 2, fcyc a = fcyc b → a = b by decide) a b)
    (by decide) _ _ (by simp) hne

end Counterexamples

section Scholie

universe u

/-- Pages 33–37, **Théorème-Scholie**: for `(𝓜, ≤, ≪, ∥)`, `∥` symmetric and antireflexive,
ML 0 to ML 5 hold iff the data are isomorphic to those of an atelier (At 1 to At 7) satisfying
At L 1, At L 2, At L 3 and At CL (spéc): its multistrates with `≤`, `≪`, and the disjunction of
the atelier on the lieux. The atelier of the sufficiency is `Φ` of page 35 (`ML.atelier`), with
`X ↦ X̃` (`ML.tilde`). That `≪` is an order is part of both sides (fields of `ML`, and
transported from the atelier), so it is not a separate hypothesis. -/
@[montpellier "156-7, 33–37"]
theorem theoreme_scholie {M : Type u} [PartialOrder M] (ll par : M → M → Prop)
    (hpar : ∀ x y, par x y → par y x ∧ x ≠ y) :
    (∃ D : ML M, D.ll = ll ∧ D.par = par) ↔
      ∃ (𝔉 : Type u) (_ : PartialOrder 𝔉) (A : Atelier 𝔉) (e : M → 𝔉),
        A.AtL1 ∧ A.AtL2 ∧ A.AtL3 ∧ A.AtCL ∧ (∀ X, IsMult (e X)) ∧
        (∀ F, IsMult F → ∃ X, e X = F) ∧ (∀ X Y, e X ≤ e Y ↔ X ≤ Y) ∧
        (∀ X Y, A.ll (e X) (e Y) ↔ ll X Y) ∧
        ∀ x y, (∀ z, ll z x → z = x) → (∀ z, ll z y → z = y) → (Disj (e x) (e y) ↔ par x y) := by
  constructor
  · rintro ⟨D, rfl, rfl⟩
    have h := ML.isSousAtelier_phi D
    refine ⟨D.phi, inferInstance, ML.atelier h, ML.tilde h, ML.atL1 h, ML.atL2 h, ML.atL3 h,
      ML.atCL h, ML.isMult_tilde h, fun F hF => ?_, fun _ _ => ML.tilde_le_tilde h,
      fun _ _ => ML.figLl_tilde h, fun _ _ hx hy => ML.disj_tilde_lieu h hx hy⟩
    obtain ⟨X, -, rfl⟩ := ML.exists_eq_tilde h hF
    exact ⟨X, rfl⟩
  · rintro ⟨𝔉, _, A, e, hL1, -, hL3, -, he, hsurj, hle, hll, hpar'⟩
    refine ⟨ML.comap (A.toML hL1 hL3) (fun X => ⟨e X, he X⟩) (fun F => ?_) hle ll hll par hpar
      hpar', rfl, rfl⟩
    obtain ⟨X, hX⟩ := hsurj F.val F.property
    exact ⟨X, Subtype.ext hX⟩

end Scholie

end Grothendieck.Folder156_7
