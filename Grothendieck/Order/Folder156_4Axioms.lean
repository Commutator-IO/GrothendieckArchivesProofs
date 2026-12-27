/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Basic
import Grothendieck.Attr

/-!
# Folder 156-4, pages 45–88: the axioms C of the fourth and fifth starts

Folder 156-4 is the first mouture of the *Analysis situs* of *Vers une géométrie des formes*
(10–14 June 1986). Its last two starts each number their axioms « C » (for *contrée*), and the
two lists are different (the modernised reading `transcripts/156-4/156-4.modern.tex`, §§ X–XVII,
always cites an axiom with its page for that reason). They are kept apart here, in two
namespaces, each with its structure whose fields are named after his numbering:

* `Depart4` (« Donc, nouveau départ ! », pages 45–51): a contrée is a triple `(𝓜, 𝔉, Σ)`,
  a set of multistrates, a set `𝔉 ⊂ 𝔓(𝓜)` of figures and a relation `Σ`, « `F'` subdivise
  `F` »; axioms C 1 to C 7 (`Depart4.Contree`), C 4 in the corrected form of the margin of
  page 47.
* `Depart5` (13–14 June, pages 52–88; the page titles it « Contrée »): a contrée is a set `𝔉`
  of figures with two orders, `≤` (sous-figure) and `≼` (subdivision); axioms C 1 to C 3 on `≤`
  (pages 53–58), C 4 (page 64), C 5 (page 69), C 6 (page 71), C 7₀ (page 72), C 8 (0) (page 82)
  and C 8, the gluing of subdivisions (page 86) (`Depart5.Contree`). Here a multistrate is a
  completely sup-irreducible figure (`Irred`), and `G ≪ F`, « `G` raffine `F` », means
  `G ≤ F' ≼ F` for some `F'` (page 73).

The numbers 4.x are those of the register
`docs/registers/geometrie-des-formes/chapter-4-contrees.md`.

## Main results

Fourth start.

* 4.5, `Depart4.cor3_p48`: `G ⊂ F` iff `G` is compatible with `F` and refines it (Corollaire 3,
  page 48), by the corrected C 4, as on the page. The direction `⇒` uses that `Σ` is
  reflexive, which the page needs for `≪` to be an order (its Cor. 2) but does not state.
* 4.6, `Depart4.prop_p50`: for `G ⊂ F` and `F' ≪ F`, the `X ∈ F'` refining `G` form the largest
  sub-figure of `F'` refining `G` (Proposition, page 50), by the page's argument through C 6.

Fifth start.

* `Depart5.not_cor1_p54`, `Depart5.not_prop_p56_a`, `Depart5.not_prop_p56_57`: in the diamond
  lattice `M₃` (`DiamondM3`), which satisfies C 1 to C 4 (`DiamondM3.axioms`), the strata of
  `a ∨ b` are `a, b, c`. So the map `F ↦ F̄` does not turn suprema into unions (Corollaire 1,
  page 54), the closed part `{a, b}` of the strata of `1` comes from no sub-figure
  (Proposition a), page 56, 4.8), and the sub-figure `c` of `a ∪ b` is no union of sub-figures of
  the disjoint figures `a` and `b` (Proposition, pages 56–57, 4.9). These three need that the
  multistrates be sup-prime (`SupPrime`), which the reading adds up to page 68.
  `Depart5.prop_p56_a_of_supPrime`: 4.8 a) under that hypothesis.
  `Depart5.prop_p56_b`: 4.8 b), infima exist and `strates (⋀ Fᵢ) = ⋂ strates Fᵢ`, from C 1 only.
* 4.23, `Depart5.Cor2P54`, `Depart5.not_cor2_p54`, `Depart5.cor2_p54_of_supPrime`: Corollaire 2
  of page 54 fails in `M₃` (`{a} ∪ {b}` is no `F̄`) and holds under C 1, C 2 and sup-primeness.
* 4.27, `Depart5.cor_p70`: the cosupport of a figure is closed for `≤` and for `≼` (Corollaire,
  page 70), the latter being C 5.
* 4.40, `Depart4.cor1_p47` (Cor. 1, page 47, the first clause of the corrected C 4); 4.43,
  `Depart5.cor_p53` (a least figure, from C 1); 4.44, `Depart5.cor_p58_compat` (compatible iff the
  strata are, C 3 and the NB of page 58); 4.45, `Depart5.cor2_p58` (compatibility with `F ∪ G`,
  « if » under C 3 and sup-primeness).
* 4.12, `Depart5.lemma_p73`: `F ≼ K ≤ F` implies `K = F`, **from the uniqueness in C 6 (a)
  alone**. The page derives it from C 5 and a Corollaire on supports, and says that Corollaire
  does not follow from C 1–C 4 (pages 74–75). `Depart5.not_cor_p74`: the page's own model (all
  closed parts of `0 < 1`, `≼` the equality) satisfies C 1 to C 8 and not the Corollaire of
  page 74, as the page says; the Lemma does not need it.
* `Depart5.raff_trans`, `Depart5.raff_antisymm`, `Depart5.remarque_p84_i`: `≪` is an order
  (Corollaire, page 73; 4.19, Corollaire, pages 82–83; Remarque (i), page 84), from C 6 (a) and
  C 7₀. The step `F ≤ H ≼ F ⇒ F = H` that the page draws from C 8 (a), stated for multistrates
  only (the gap of 4.19), also follows from C 6 (a) (`Depart5.eq_of_le_sd`), and so does C 8 (0)
  (`Depart5.c8₀_of_c6a`).
* 4.13 (first half), `Depart5.prop_p76`: for `G ≪ F` and `F' ≤ F`, there is a largest
  sub-figure of `G` refining `F'`, whose strata are the strata of `G` refining `F'`.
* 4.14, `Depart5.lemma1_p77`: Lemme 1 of page 77, by C 6 (b) and the transitivity of the
  induction, which the page uses without saying so.
* 4.16 a), `Depart5.prop_p78_a`: a multistrate refining `F` refines a stratum of `F`, under
  `SupPrime`.

## Not formalised

* 4.1–4.4 (pages 5–44, the topological model and the third start) and 4.10–4.11.
* 4.7 (Corollaire, page 51): the step from `Φ ⊂ Ḡ'` to `Φ ≪ G'` is missing on the page.
* The infimum property of 4.13, that is Lemme 2 of page 78 (4.15), abandoned on the page; 4.16 b)
  and 4.17, which use it (« propriétés fonctorielles des Inf »); 4.18 (pages 80–82), whose proof
  goes through the same inverse images; 4.20 (page 88). A search among the finite models of the
  fifth start whose figures are the closed compatible parts of a poset (at most six figures, all
  orders `≼`, C 1 to C 8 checked) found no counterexample to 4.13, 4.15, 4.16 or 4.18, while
  counterexamples to 4.13, 4.15 and 4.16 b) exist once C 5 is dropped.
* C 4 as first written on page 47 (`G' ∪ (F ∖ G)` subdivides `F`): only the corrected form is
  used.

## The two transcriptions

The second transcription (Book V) and ours agree on the statements used here. They differ on
the page referred to in the Corollaire of page 82: « prop. p. 76 » in Book V, « p. 78 » read
with doubt in ours (the Proposition meant is that of pages 78–79). On page 74, Book V reads
the axiom invoked for the Lemma as « C5 » over a struck « 6 ».

## Cross-check with Book V

Book V, *Tame topology and finite figures*, working version of 15 December 2026, chapter
`05r_abstract_calculus` (AI-produced, no human review), reaches the same verdict on 4.19: the
no-cycle law `F ≤ H ≼ F ⇒ F = H` from the uniqueness in C 6 (a), then antisymmetry with C 7₀.
The proofs here follow the page (pages 73 and 82–83), with C 6 (a) in place of C 8 (a). Its
chapter `05f_events` likewise needs a primeness hypothesis for the representation of
pages 54–61, as the reading does.

## References

* A. Grothendieck, Folder 156-4, pp. 45–88 (reading `transcripts/156-4/156-4.modern.tex`,
  §§ X–XVII)
-/

@[expose] public section


namespace Grothendieck.Folder156_4

/-! ## Part 1. The fourth start, pages 45–51 -/

namespace Depart4

variable {M : Type*} (fig : Set (Set M)) (Sd : Set M → Set M → Prop)

/-- `E` is the elementary figure `F_X` of `X`: the smallest figure containing `X`. -/
def IsElem (X : M) (E : Set M) : Prop :=
  E ∈ fig ∧ X ∈ E ∧ ∀ G ∈ fig, X ∈ G → E ⊆ G

/-- `Σ` is a relation on figures. -/
def OnFig : Prop := ∀ F' F, Sd F' F → F' ∈ fig ∧ F ∈ fig

/-- **C 1** (page 45): every `X` has an elementary figure `F_X`, and `X ≠ Y ⇒ F_X ≠ F_Y`. -/
@[montpellier "156-4, 45"]
def C1 : Prop :=
  (∀ X, ∃ E, IsElem fig X E) ∧ ∀ X Y E, IsElem fig X E → IsElem fig Y E → X = Y

/-- `X ≤ Y` (page 45): `X ∈ F_Y`. -/
def Le (X Y : M) : Prop := ∃ E, IsElem fig Y E ∧ X ∈ E

/-- Two figures are compatible (page 46) when their union is a figure. -/
def Compat (F G : Set M) : Prop := F ∪ G ∈ fig

/-- Two multistrates are compatible when their elementary figures are. -/
def CompatM (X Y : M) : Prop := ∃ E E', IsElem fig X E ∧ IsElem fig Y E' ∧ Compat fig E E'

/-- **C 2** (page 46). -/
@[montpellier "156-4, 46"]
def C2 : Prop :=
  ∀ F ∈ fig, ∀ G ∈ fig, Compat fig F G ↔ ∀ X ∈ F, ∀ Y ∈ G, CompatM fig X Y

/-- **C 3** (page 46): a part of a figure closed for `≤` is a figure. -/
@[montpellier "156-4, 46"]
def C3 : Prop := ∀ F ∈ fig, ∀ F' ⊆ F, (∀ X ∈ F', ∀ Y, Le fig Y X → Y ∈ F') → F' ∈ fig

/-- `G ≪ F`, « `G` raffine `F` » (page 47): `G ⊂ F'` for a subdivision `F'` of `F`. -/
def Raff (G F : Set M) : Prop := ∃ F', Sd F' F ∧ G ⊆ F'

/-- A multistrate refines `G` when its elementary figure does. -/
def RaffM (X : M) (G : Set M) : Prop := ∃ E, IsElem fig X E ∧ Raff Sd E G

/-- **C 4** (page 47), in the corrected form of the margin: a subdivision `G'` of a sub-figure
`G` of `F` is induced by a subdivision of `F`, and `G' ∩ F ⊂ G`. « Induced » is read as
`G' ⊂ F'`, which determines the induced subdivision by C 6. -/
@[montpellier "156-4, 47"]
def C4 : Prop :=
  ∀ F ∈ fig, ∀ G ∈ fig, G ⊆ F → ∀ G', Sd G' G → (∃ F', Sd F' F ∧ G' ⊆ F') ∧ G' ∩ F ⊆ G

/-- Two figures are disjoint (page 48): compatible with empty intersection. -/
def Disj (F G : Set M) : Prop := Compat fig F G ∧ F ∩ G = ∅

/-- **C 5** (page 49). -/
@[montpellier "156-4, 49"]
def C5 : Prop := ∀ F' F, Sd F' F → ∀ G ∈ fig, (Disj fig G F ↔ Disj fig G F')

/-- **C 6** (page 49), the induced subdivision: for `F'` subdividing `F` and `G ⊂ F`, a unique
subdivision `G'` of `G` contained in `F'`, formed of the `X ∈ F'` refining `G`. -/
@[montpellier "156-4, 49"]
def C6 : Prop :=
  ∀ F' F G, Sd F' F → G ∈ fig → G ⊆ F →
    (∃! G', Sd G' G ∧ G' ⊆ F') ∧ ∀ G', Sd G' G → G' ⊆ F' → G' = {X ∈ F' | RaffM fig Sd X G}

/-- **C 7** (pages 49–50), gluing: subdivisions of sub-figures covering `F` that induce the same
subdivisions on the intersections come from a unique subdivision of `F`. The family is indexed
by a set `S` of sub-figures, `sub H` being the subdivision given on `H`. -/
@[montpellier "156-4, 49–50"]
def C7 : Prop :=
  ∀ F ∈ fig, ∀ (S : Set (Set M)) (sub : Set M → Set M), S ⊆ fig → ⋃₀ S = F →
    (∀ H ∈ S, Sd (sub H) H) →
    (∀ H ∈ S, ∀ H' ∈ S, ∀ K', Sd K' (H ∩ H') → (K' ⊆ sub H ↔ K' ⊆ sub H')) →
    ∃! F', Sd F' F ∧ ∀ H ∈ S, sub H ⊆ F'

/-- A contrée of the fourth start (pages 45–50). -/
structure Contree (M : Type*) where
  /-- The figures. -/
  fig : Set (Set M)
  /-- `Sd F' F`: `F'` subdivises `F`. -/
  Sd : Set M → Set M → Prop
  onFig : OnFig fig Sd
  c1 : C1 fig
  c2 : C2 fig
  c3 : C3 fig
  c4 : C4 fig Sd
  c5 : C5 fig Sd
  c6 : C6 fig Sd
  c7 : C7 fig Sd

variable {fig Sd}

/-- A figure is closed for `≤` (page 46). -/
theorem mem_of_le {F : Set M} (hF : F ∈ fig) {X Y : M} (hX : X ∈ F) (hY : Le fig Y X) :
    Y ∈ F := by
  obtain ⟨E, hE, hYE⟩ := hY
  exact hE.2.2 F hF hX hYE

/-- **Cor. 1** (page 47): a subdivision of a sub-figure of `F` is induced by a subdivision of `F`.
This is the first clause of C 4 in the corrected form of the margin of page 47. -/
@[montpellier "156-4, 47"]
theorem cor1_p47 (h4 : C4 fig Sd) {F G G' : Set M} (hF : F ∈ fig) (hG : G ∈ fig) (hGF : G ⊆ F)
    (hG' : Sd G' G) : ∃ F', Sd F' F ∧ G' ⊆ F' :=
  (h4 F hF G hG hGF G' hG').1

/-- **Corollaire 3** (page 48): `G` is a sub-figure of `F` iff `G` is compatible with `F` and
refines it. For `⇒`, `Σ` is taken reflexive. -/
@[montpellier "156-4, 48"]
theorem cor3_p48 (h4 : C4 fig Sd) (hrefl : ∀ F ∈ fig, Sd F F) {F G : Set M} (hF : F ∈ fig) :
    G ⊆ F ↔ Compat fig G F ∧ Raff Sd G F := by
  constructor
  · intro h
    refine ⟨?_, F, hrefl F hF, h⟩
    rw [Compat, Set.union_eq_right.2 h]
    exact hF
  · rintro ⟨hc, F', hF', hGF'⟩
    have hH : F ∪ G ∈ fig := by rw [Set.union_comm]; exact hc
    have key := (h4 (F ∪ G) hH F hF Set.subset_union_left F' hF').2
    intro x hx
    exact key ⟨hGF' hx, Or.inr hx⟩

/-- **Proposition** (page 50): for `G ⊂ F` and `F' ≪ F`, `G' = {X ∈ F' | X ≪ G}` is a
sub-figure of `F'` refining `G`, and the largest such. -/
@[montpellier "156-4, 50"]
theorem prop_p50 (hon : OnFig fig Sd) (h1 : C1 fig) (h3 : C3 fig) (h6 : C6 fig Sd)
    {F G F' : Set M} (hG : G ∈ fig) (hGF : G ⊆ F) (hF' : F' ∈ fig) (hF'F : Raff Sd F' F) :
    {X ∈ F' | RaffM fig Sd X G} ∈ fig ∧ {X ∈ F' | RaffM fig Sd X G} ⊆ F' ∧
      Raff Sd {X ∈ F' | RaffM fig Sd X G} G ∧
      ∀ K ∈ fig, K ⊆ F' → Raff Sd K G → K ⊆ {X ∈ F' | RaffM fig Sd X G} := by
  obtain ⟨Fb, hFb, hF'Fb⟩ := hF'F
  obtain ⟨⟨Gb, ⟨hGb, hGbFb⟩, -⟩, hchar⟩ := h6 Fb F G hFb hG hGF
  have hGbeq := hchar Gb hGb hGbFb
  have hGbfig := (hon _ _ hGb).1
  have hsub : {X ∈ F' | RaffM fig Sd X G} ⊆ Gb := by
    intro X hX
    rw [hGbeq]
    exact ⟨hF'Fb hX.1, hX.2⟩
  refine ⟨?_, fun X hX => hX.1, ⟨Gb, hGb, hsub⟩, ?_⟩
  · refine h3 Gb hGbfig _ hsub ?_
    intro X hX Y hY
    refine ⟨mem_of_le hF' hX.1 hY, ?_⟩
    have hYGb : Y ∈ Gb := mem_of_le hGbfig (hsub hX) hY
    rw [hGbeq] at hYGb
    exact hYGb.2
  · rintro K hK hKF' ⟨K', hK', hKK'⟩ X hX
    obtain ⟨E, hE⟩ := h1.1 X
    exact ⟨hKF' hX, E, hE, K', hK', (hE.2.2 K hK hX).trans hKK'⟩

end Depart4

/-! ## Part 2. The fifth start, pages 52–88

`𝔉` carries its order `≤` (sous-figure) as a `PartialOrder`, and the subdivision `≼` as a
relation `sd`, `sd F G` meaning `F ≼ G`. -/

namespace Depart5

section Axioms

variable (𝔉 : Type*) [PartialOrder 𝔉]

/-- **C 1** (page 53): `𝔉 ≠ ∅`, and every bounded family of figures has a supremum. -/
@[montpellier "156-4, 53"]
def C1 : Prop := Nonempty 𝔉 ∧ ∀ S : Set 𝔉, BddAbove S → ∃ F, IsLUB S F

variable {𝔉}

/-- A figure is irreducible (page 53), a *multistrate*, if it belongs to every family of which
it is the supremum. The empty figure, supremum of the empty family, is not irreducible. -/
def Irred (F : 𝔉) : Prop := ∀ S : Set 𝔉, IsLUB S F → F ∈ S

/-- The strata `F̄` of `F` (page 54): the multistrates below `F`. -/
def strates (F : 𝔉) : Set 𝔉 := {X | Irred X ∧ X ≤ F}

variable (𝔉) in
/-- **C 2** (page 54): every figure is the supremum of its strata. -/
@[montpellier "156-4, 54"]
def C2 : Prop := ∀ F : 𝔉, IsLUB (strates F) F

/-- Two figures are compatible (page 53) when they are bounded above. -/
def Compat (F G : 𝔉) : Prop := BddAbove ({F, G} : Set 𝔉)

variable (𝔉) in
/-- **C 3** (page 58): figures whose strata are pairwise compatible are compatible. -/
@[montpellier "156-4, 58"]
def C3 : Prop := ∀ F G : 𝔉, (∀ X ∈ strates F, ∀ Y ∈ strates G, Compat X Y) → Compat F G

/-- Two comparable multistrates: the edges of the connected components of `(𝓜, ≤)`. -/
def Adj (X Y : 𝔉) : Prop := Irred X ∧ Irred Y ∧ (X ≤ Y ∨ Y ≤ X)

/-- Two multistrates lie in the same connected component of `𝓜` (page 63). -/
def SameComp (X Y : 𝔉) : Prop := Relation.EqvGen Adj X Y

variable (𝔉) in
/-- **C 4** (page 64): multistrates in distinct components of `𝓜` are compatible. -/
@[montpellier "156-4, 64"]
def C4 : Prop := ∀ X Y : 𝔉, Irred X → Irred Y → ¬ SameComp X Y → Compat X Y

/-- Two figures are disjoint (page 56): compatible, with infimum the empty figure (every common
lower bound is the least element). -/
def Disj (F G : 𝔉) : Prop := Compat F G ∧ ∀ H, H ≤ F → H ≤ G → ∀ K, H ≤ K

variable (𝔉) in
/-- The multistrates are *sup-prime*: a stratum of a supremum lies under one of the terms. Not
an axiom of the page; the reading adds it up to page 68, where Corollaire 1 of page 54 uses it
without saying so. -/
def SupPrime : Prop := ∀ (S : Set 𝔉) (F : 𝔉), IsLUB S F → ∀ X ∈ strates F, ∃ G ∈ S, X ≤ G

variable (sd : 𝔉 → 𝔉 → Prop)

/-- `≼` is an order (page 52). -/
def IsOrder : Prop :=
  (∀ F, sd F F) ∧ (∀ F G H, sd F G → sd G H → sd F H) ∧ ∀ F G, sd F G → sd G F → F = G

/-- **C 5** (page 69): a subdivision has the same disjoint figures. -/
@[montpellier "156-4, 69"]
def C5 : Prop := ∀ F' F, sd F' F → ∀ G, Disj G F ↔ Disj G F'

/-- `G ≪ F`, « `G` raffine `F` » (page 73): `G ≤ F' ≼ F` for some `F'`. -/
@[montpellier "156-4, 73"]
def Raff (G F : 𝔉) : Prop := ∃ F', G ≤ F' ∧ sd F' F

/-- **C 6 (a)** (page 71): for `F' ≼ F` and `G ≤ F`, a unique `G'` with `G' ≼ G` and
`G' ≤ F'`, the subdivision of `G` induced by `F'`. -/
@[montpellier "156-4, 71"]
def C6a : Prop := ∀ F' F G, sd F' F → G ≤ F → ∃! G', sd G' G ∧ G' ≤ F'

/-- **C 6 (b)** (page 71): the strata of the induced `G'` are the strata of `F'` refining `G`. -/
@[montpellier "156-4, 71"]
def C6b : Prop :=
  ∀ F' F G G', sd F' F → G ≤ F → sd G' G → G' ≤ F' →
    ∀ X, X ∈ strates G' ↔ X ∈ strates F' ∧ Raff sd X G

/-- **C 6 (c)** (margin of page 71): for a fixed `F' ≼ F`, `G ↦ G'` commutes with suprema. -/
@[montpellier "156-4, 71"]
def C6c : Prop :=
  ∀ F' F (S : Set 𝔉) G G', sd F' F → (∀ H ∈ S, H ≤ F) → IsLUB S G → sd G' G → G' ≤ F' →
    IsLUB {H' | ∃ H ∈ S, sd H' H ∧ H' ≤ F'} G'

/-- **C 7₀** (page 72): for `G ≤ F` and `G' ≼ G`, a subdivision of `F` induces `G'`. -/
@[montpellier "156-4, 72"]
def C7₀ : Prop := ∀ F G G', G ≤ F → sd G' G → ∃ F', sd F' F ∧ G' ≤ F'

/-- **C 8 (0)** (page 82, « provisoire ! »): for a multistrate `X`, `X ≤ Φ ≼ X` and
`X ≼ Ψ ≤ X` imply `X = Φ` and `X = Ψ`. -/
@[montpellier "156-4, 82"]
def C8₀ : Prop :=
  (∀ X Φ, Irred X → X ≤ Φ → sd Φ X → X = Φ) ∧ ∀ X Ψ, Irred X → sd X Ψ → Ψ ≤ X → X = Ψ

/-- **C 8** (page 86), gluing of subdivisions: if `F = Sup Fᵢ` and subdivisions `F'ᵢ ≼ Fᵢ`
induce the same subdivisions on the `Fᵢ ∧ Fⱼ`, then `Sup F'ᵢ` exists and subdivides `F`. The
family is indexed by a set `S`, `sub H` being the subdivision given on `H`. -/
@[montpellier "156-4, 86"]
def C8 : Prop :=
  ∀ (S : Set 𝔉) (sub : 𝔉 → 𝔉) F, IsLUB S F → (∀ H ∈ S, sd (sub H) H) →
    (∀ H ∈ S, ∀ H' ∈ S, ∀ K, IsGLB {H, H'} K →
      ∀ K', (sd K' K ∧ K' ≤ sub H) ↔ (sd K' K ∧ K' ≤ sub H')) →
    ∃ F', IsLUB (sub '' S) F' ∧ sd F' F

end Axioms

/-- A contrée of the fifth start (pages 52–86): `(𝔉, ≤, ≼)` with the axioms C 1 to C 8. -/
structure Contree (𝔉 : Type*) [PartialOrder 𝔉] where
  /-- `sd F G`: `F ≼ G`, `F` subdivises `G`. -/
  sd : 𝔉 → 𝔉 → Prop
  isOrder : IsOrder sd
  c1 : C1 𝔉
  c2 : C2 𝔉
  c3 : C3 𝔉
  c4 : C4 𝔉
  c5 : C5 sd
  c6a : C6a sd
  c6b : C6b sd
  c6c : C6c sd
  c7₀ : C7₀ sd
  c8₀ : C8₀ sd
  c8 : C8 sd

section Le

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- **Corollaire 1** (page 54), as stated: `F ↦ F̄` turns suprema into unions. -/
@[montpellier "156-4, 54"]
def Cor1P54 (𝔉 : Type*) [PartialOrder 𝔉] : Prop :=
  ∀ (S : Set 𝔉) (F : 𝔉), IsLUB S F → strates F = ⋃ G ∈ S, strates G

/-- **Corollaire 2** (page 54), as stated: the set `Φ` of the `F̄` satisfies a) if `A ∈ Φ` and the
`Aᵢ ∈ Φ` are contained in `A`, then `⋃ Aᵢ ∈ Φ`; b) every multistrate `X` lies in a least
`A_X ∈ Φ`. -/
@[montpellier "156-4, 54"]
def Cor2P54 (𝔉 : Type*) [PartialOrder 𝔉] : Prop :=
  (∀ (F : 𝔉) (S : Set 𝔉), (∀ G ∈ S, strates G ⊆ strates F) →
    ∃ H : 𝔉, strates H = ⋃ G ∈ S, strates G) ∧
  ∀ X : 𝔉, Irred X → ∃ F : 𝔉, X ∈ strates F ∧ ∀ G : 𝔉, X ∈ strates G → strates F ⊆ strates G

/-- **Proposition a)** (page 56), as stated: the sub-figures of `F` correspond, by
`F' ↦ F̄'`, to the closed parts of `F̄`. Injectivity is `strates_injective`; this is the rest. -/
@[montpellier "156-4, 56"]
def PropP56a (𝔉 : Type*) [PartialOrder 𝔉] : Prop :=
  ∀ F : 𝔉, ∀ A ⊆ strates F, (∀ X ∈ A, ∀ Y, Irred Y → Y ≤ X → Y ∈ A) →
    ∃ F' ≤ F, strates F' = A

/-- **Proposition** (pages 56–57), as stated, surjectivity of `(F', G') ↦ F' ∪ G'` from
`𝔉_{≤F} × 𝔉_{≤G}` to `𝔉_{≤F ∪ G}` for disjoint `F`, `G`. -/
@[montpellier "156-4, 56–57"]
def PropP56b (𝔉 : Type*) [PartialOrder 𝔉] : Prop :=
  ∀ F G H : 𝔉, Disj F G → IsLUB {F, G} H → ∀ H' ≤ H, ∃ F' ≤ F, ∃ G' ≤ G, IsLUB {F', G'} H'

/-- Under C 2, `F ↦ F̄` is injective (first half of Corollaire 1, page 54). -/
@[montpellier "156-4, 54"]
theorem strates_injective (h2 : C2 𝔉) {F G : 𝔉} (h : strates F = strates G) : F = G :=
  (h2 F).unique (h ▸ h2 G)

/-- **Proposition b)** (page 56): a non-empty family has an infimum, whose strata are the
common strata. From C 1 only. -/
@[montpellier "156-4, 56"]
theorem prop_p56_b (h1 : C1 𝔉) {S : Set 𝔉} (hS : S.Nonempty) :
    ∃ K, IsGLB S K ∧ strates K = ⋂ F ∈ S, strates F := by
  obtain ⟨F, hF⟩ := hS
  obtain ⟨K, hK⟩ := h1.2 (lowerBounds S) ⟨F, fun _ h => h hF⟩
  have hK' : IsGLB S K := isLUB_lowerBounds.1 hK
  refine ⟨K, hK', ?_⟩
  ext X
  simp only [strates, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hX, hXK⟩ G hG
    exact ⟨hX, hXK.trans (hK'.1 hG)⟩
  · intro h
    exact ⟨(h F hF).1, hK'.2 fun G hG => (h G hG).2⟩

/-- Proposition a) of page 56 holds when the multistrates are sup-prime. -/
theorem prop_p56_a_of_supPrime (h1 : C1 𝔉) (hp : SupPrime 𝔉) : PropP56a 𝔉 := by
  intro F A hA hcl
  obtain ⟨H, hH⟩ := h1.2 A ⟨F, fun X hX => (hA hX).2⟩
  refine ⟨H, hH.2 fun X hX => (hA hX).2, Set.Subset.antisymm ?_ ?_⟩
  · intro X hX
    obtain ⟨G, hG, hXG⟩ := hp A H hH X hX
    exact hcl G hG X hX.1 hXG
  · intro X hX
    exact ⟨(hA hX).1, hH.1 hX⟩

/-- Under sup-primeness, Corollaire 1 of page 54 holds. -/
theorem cor1_p54_of_supPrime (hp : SupPrime 𝔉) : Cor1P54 𝔉 := by
  intro S F hF
  ext X
  simp only [Set.mem_iUnion]
  constructor
  · intro hX
    obtain ⟨G, hG, hXG⟩ := hp S F hF X hX
    exact ⟨G, hG, hX.1, hXG⟩
  · rintro ⟨G, hG, hX, hXG⟩
    exact ⟨hX, hXG.trans (hF.1 hG)⟩

/-- Under C 1, C 2 and sup-primeness, Corollaire 2 of page 54 holds: a) the family is bounded by
`F` (C 2), has a supremum (C 1), whose strata are the union (Corollaire 1 under sup-primeness);
b) `A_X = X̄`, with no hypothesis. -/
theorem cor2_p54_of_supPrime (h1 : C1 𝔉) (h2 : C2 𝔉) (hp : SupPrime 𝔉) : Cor2P54 𝔉 := by
  refine ⟨fun F S hS => ?_, fun X hX => ⟨X, ⟨hX, le_rfl⟩, fun G hG Y hY => ⟨hY.1, hY.2.trans hG.2⟩⟩⟩
  obtain ⟨H, hH⟩ := h1.2 S ⟨F, fun G hG => (h2 G).2 fun X hX => (hS G hG hX).2⟩
  exact ⟨H, cor1_p54_of_supPrime hp S H hH⟩

end Le

/-! ### Finite models

On a finite type the quantifiers over families of figures reduce to finsets. -/

section Finite

variable {α : Type*}

theorem forall_set_iff_finset [Finite α] {P : Set α → Prop} :
    (∀ S : Set α, P S) ↔ ∀ s : Finset α, P s :=
  ⟨fun h s => h s, fun h S => by simpa using h S.toFinite.toFinset⟩

theorem isLUB_coe_iff [Preorder α] {s : Finset α} {a : α} :
    IsLUB (s : Set α) a ↔ (∀ x ∈ s, x ≤ a) ∧ ∀ b, (∀ x ∈ s, x ≤ b) → a ≤ b := by
  simp [IsLUB, IsLeast, upperBounds, lowerBounds]

theorem bddAbove_coe_iff [Preorder α] {s : Finset α} :
    BddAbove (s : Set α) ↔ ∃ b, ∀ x ∈ s, x ≤ b := by
  simp [BddAbove, upperBounds, Set.Nonempty]

theorem isLUB_pair_iff [Preorder α] {a b c : α} :
    IsLUB ({a, b} : Set α) c ↔ (a ≤ c ∧ b ≤ c) ∧ ∀ d, a ≤ d → b ≤ d → c ≤ d := by
  simp [IsLUB, IsLeast, upperBounds, lowerBounds]

theorem compat_iff [PartialOrder α] {a b : α} : Compat a b ↔ ∃ c, a ≤ c ∧ b ≤ c := by
  simp [Compat, BddAbove, upperBounds, Set.Nonempty]

theorem irred_iff_finset [PartialOrder α] [Finite α] {F : α} :
    Irred F ↔ ∀ s : Finset α, IsLUB (s : Set α) F → F ∈ s := by
  rw [Irred, forall_set_iff_finset (P := fun S => IsLUB S F → F ∈ S)]
  simp only [Finset.mem_coe]

end Finite

/-! ### Corollaries of pages 53 and 58 -/

section Compat

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- **Corollaire** (page 53): `𝔉` has a least element, the supremum of the empty family (C 1). -/
@[montpellier "156-4, 53"]
theorem cor_p53 (h1 : C1 𝔉) : ∃ F : 𝔉, ∀ G : 𝔉, F ≤ G := by
  have := h1.1
  obtain ⟨F, hF⟩ := h1.2 ∅ bddAbove_empty
  exact ⟨F, fun G => hF.2 (by simp)⟩

/-- **Cor** (margin of page 58): `F` and `G` are compatible iff their strata are pairwise
compatible. « If » is C 3; « only if » is the NB of the page (sub-figures of compatible figures
are compatible). -/
@[montpellier "156-4, 58"]
theorem cor_p58_compat (h3 : C3 𝔉) (F G : 𝔉) :
    Compat F G ↔ ∀ X ∈ strates F, ∀ Y ∈ strates G, Compat X Y := by
  refine ⟨fun h X hX Y hY => ?_, h3 F G⟩
  obtain ⟨U, hFU, hGU⟩ := compat_iff.1 h
  exact compat_iff.2 ⟨U, hX.2.trans hFU, hY.2.trans hGU⟩

/-- **Cor** (page 58), for two figures: with `K = F ∪ G`, `H` is compatible with `K` iff it is
with `F` and with `G`. « Only if » holds outright; « if » is proved here under C 3 and
sup-primeness (a stratum of `K` lies under `F` or `G`), not from C 1–C 3 alone. -/
theorem cor2_p58 (h3 : C3 𝔉) (hp : SupPrime 𝔉) {F G K H : 𝔉} (hK : IsLUB {F, G} K) :
    Compat H K ↔ Compat H F ∧ Compat H G := by
  constructor
  · intro h
    obtain ⟨U, hHU, hKU⟩ := compat_iff.1 h
    exact ⟨compat_iff.2 ⟨U, hHU, (hK.1 (Set.mem_insert _ _)).trans hKU⟩,
      compat_iff.2 ⟨U, hHU, (hK.1 (Set.mem_insert_of_mem _ rfl)).trans hKU⟩⟩
  · rintro ⟨hF, hG⟩
    refine h3 H K fun X hX Y hY => ?_
    obtain ⟨L, hL, hYL⟩ := hp _ K hK Y hY
    rcases hL with rfl | rfl
    · exact (cor_p58_compat h3 H _).1 hF X hX Y ⟨hY.1, hYL⟩
    · exact (cor_p58_compat h3 H _).1 hG X hX Y ⟨hY.1, hYL⟩

end Compat

/-! ### The diamond `M₃`: C 1 to C 4 without sup-primeness -/

/-- The diamond lattice `M₃`: `0` least, `4` greatest, three atoms `1, 2, 3` (`a, b, c`). -/
def DiamondM3 : Type := Fin 5

namespace DiamondM3

instance : DecidableEq DiamondM3 := inferInstanceAs (DecidableEq (Fin 5))
instance : Fintype DiamondM3 := inferInstanceAs (Fintype (Fin 5))

/-- The order of `M₃`. -/
def le (a b : Fin 5) : Prop := a = 0 ∨ b = 4 ∨ a = b

instance (a b : Fin 5) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a = 0 ∨ b = 4 ∨ a = b))

instance : PartialOrder DiamondM3 where
  le := le
  le_refl a := Or.inr (Or.inr rfl)
  le_trans := by
    change ∀ a b c : Fin 5, le a b → le b c → le a c
    decide
  le_antisymm := by
    change ∀ a b : Fin 5, le a b → le b a → a = b
    decide

instance : DecidableRel (α := DiamondM3) (· ≤ ·) :=
  fun (a b : Fin 5) => (inferInstance : Decidable (le a b))

/-- The atom `a`. -/
def a : DiamondM3 := (1 : Fin 5)
/-- The atom `b`. -/
def b : DiamondM3 := (2 : Fin 5)
/-- The atom `c`. -/
def c : DiamondM3 := (3 : Fin 5)
/-- The greatest element. -/
def top : DiamondM3 := (4 : Fin 5)

theorem irred_iff (X : DiamondM3) : Irred X ↔ X = a ∨ X = b ∨ X = c := by
  rw [irred_iff_finset]
  simp only [isLUB_coe_iff]
  revert X
  decide +kernel

theorem mem_strates (X F : DiamondM3) : X ∈ strates F ↔ (X = a ∨ X = b ∨ X = c) ∧ X ≤ F := by
  rw [strates, Set.mem_ofPred_eq, irred_iff]

theorem compat (X Y : DiamondM3) : Compat X Y :=
  compat_iff.2 ⟨top, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩

/-- `M₃` satisfies C 1 to C 4. -/
theorem axioms : C1 DiamondM3 ∧ C2 DiamondM3 ∧ C3 DiamondM3 ∧ C4 DiamondM3 := by
  refine ⟨⟨⟨a⟩, ?_⟩, fun F => ?_, fun F G _ => compat F G, fun X Y _ _ _ => compat X Y⟩
  · rw [forall_set_iff_finset (P := fun S => BddAbove S → ∃ F, IsLUB S F)]
    simp only [bddAbove_coe_iff, isLUB_coe_iff]
    decide +kernel
  · have : strates F = ((Finset.univ.filter fun X : DiamondM3 =>
        (X = a ∨ X = b ∨ X = c) ∧ X ≤ F : Finset DiamondM3) : Set DiamondM3) := by
      ext X
      simp [mem_strates]
    rw [this, isLUB_coe_iff]
    clear this
    revert F
    decide +kernel

end DiamondM3

open DiamondM3 in
/-- **Corollaire 1 of page 54 fails in `M₃`**: `a ∨ b = 1`, whose strata `a, b, c` are not the
union of the strata of `a` and `b`. -/
@[montpellier "156-4, 54"]
theorem not_cor1_p54 : ¬ Cor1P54 DiamondM3 := by
  intro h
  have hlub : IsLUB ({a, b} : Set DiamondM3) top := by
    rw [isLUB_pair_iff]
    decide
  have hc := congrArg (c ∈ ·) (h _ _ hlub)
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop,
    exists_eq_or_imp, exists_eq_left, eq_iff_iff, mem_strates] at hc
  revert hc
  decide

open DiamondM3 in
/-- **Corollaire 2 of page 54 fails in `M₃`**: `{a}` and `{b}` are the strata of `a` and `b`, both
contained in the strata `{a, b, c}` of `1`, and their union `{a, b}` is the set of strata of no
figure. Condition b) holds (`cor2_p54_of_supPrime`, whose b) needs no hypothesis). -/
@[montpellier "156-4, 54"]
theorem not_cor2_p54 : ¬ Cor2P54 DiamondM3 := by
  intro h
  obtain ⟨H, hH⟩ := h.1 top {a, b} (by
    rintro G (rfl | rfl) X hX <;> rw [mem_strates] at hX ⊢ <;> revert hX <;> revert X <;> decide)
  have h1 := congrArg (a ∈ ·) hH
  have h2 := congrArg (b ∈ ·) hH
  have h3 := congrArg (c ∈ ·) hH
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop,
    exists_eq_or_imp, exists_eq_left, eq_iff_iff, mem_strates, true_or, or_true, true_and,
    le_refl] at h1 h2 h3
  clear hH
  revert h1 h2 h3
  revert H
  decide

open DiamondM3 in
/-- **Proposition a) of page 56 fails in `M₃`**: the closed part `{a, b}` of the strata of `1`
is the set of strata of no figure. -/
@[montpellier "156-4, 56"]
theorem not_prop_p56_a : ¬ PropP56a DiamondM3 := by
  intro h
  obtain ⟨F', -, hF'⟩ := h top {a, b} (by
      rintro X (rfl | rfl) <;> rw [mem_strates] <;> decide)
    (by
      rintro X (rfl | rfl) Y hY hYX <;> rw [irred_iff] at hY <;> revert hY hYX <;>
        revert Y <;> decide)
  have h1 := congrArg (a ∈ ·) hF'
  have h2 := congrArg (b ∈ ·) hF'
  have h3 := congrArg (c ∈ ·) hF'
  simp only [mem_strates, Set.mem_insert_iff, Set.mem_singleton_iff, eq_iff_iff] at h1 h2 h3
  clear hF'
  revert h1 h2 h3
  revert F'
  decide

open DiamondM3 in
/-- **The Proposition of pages 56–57 fails in `M₃`**: `a` and `b` are disjoint, `a ∪ b = 1`,
and the sub-figure `c` of `1` is no `F' ∪ G'` with `F' ≤ a`, `G' ≤ b`. -/
@[montpellier "156-4, 56–57"]
theorem not_prop_p56_57 : ¬ PropP56b DiamondM3 := by
  intro h
  have hd : Disj a b := ⟨compat a b, by
    intro H hHa hHb K
    revert hHa hHb
    revert H K
    decide⟩
  have hlub : IsLUB ({a, b} : Set DiamondM3) top := by
    rw [isLUB_pair_iff]
    decide
  obtain ⟨F', hF', G', hG', hFG⟩ := h a b top hd hlub c (by decide)
  rw [isLUB_pair_iff] at hFG
  revert hF' hG' hFG
  revert F' G'
  decide

/-! ### Subdivision and refinement (pages 69–88) -/

section Sd

variable {𝔉 : Type*} [PartialOrder 𝔉] {sd : 𝔉 → 𝔉 → Prop}

/-- `F ≤ H ≼ F` implies `H = F`, by the uniqueness in C 6 (a): `F` and `H` are both
subdivisions of `F` contained in `H`. -/
theorem eq_of_le_sd (h6 : C6a sd) (hrefl : ∀ F, sd F F) {F H : 𝔉} (h1 : F ≤ H) (h2 : sd H F) :
    H = F := by
  obtain ⟨G', -, hu⟩ := h6 H F F h2 le_rfl
  exact (hu H ⟨h2, le_rfl⟩).trans (hu F ⟨hrefl F, h1⟩).symm

/-- **Corollaire** (page 70): the cosupport `{F | F disjoint from G}` of a figure `G` is closed
for `≤` (downwards) and for `≼` (both ways, which is C 5). That it is then a sub-contrée is not
formalised. -/
@[montpellier "156-4, 70"]
theorem cor_p70 (h5 : C5 sd) (G : 𝔉) :
    (∀ F F', F' ≤ F → Disj G F → Disj G F') ∧ ∀ F F', sd F' F → (Disj G F ↔ Disj G F') := by
  refine ⟨fun F F' hle hd => ⟨?_, fun H hG hF' K => hd.2 H hG (hF'.trans hle) K⟩,
    fun F F' h => h5 F' F h G⟩
  obtain ⟨U, hGU, hFU⟩ := compat_iff.1 hd.1
  exact compat_iff.2 ⟨U, hGU, hle.trans hFU⟩

/-- **Lemme** (page 73): `F ≼ K ≤ F` implies `K = F`. By the uniqueness in C 6 (a), applied to
`F ≼ F` and `K ≤ F`: `K` and `F` are both subdivisions of `K` contained in `F`. The page
deduces it from C 5 and the Corollaire of page 74, which does not hold (`not_cor_p74`). -/
@[montpellier "156-4, 73"]
theorem lemma_p73 (h6 : C6a sd) (hrefl : ∀ F, sd F F) {F K : 𝔉} (h1 : sd F K) (h2 : K ≤ F) :
    K = F := by
  obtain ⟨G', -, hu⟩ := h6 F F K (hrefl F) h2
  exact (hu K ⟨hrefl K, h2⟩).trans (hu F ⟨h1, le_rfl⟩).symm

/-- C 8 (0) of page 82 follows from C 6 (a), for all figures and not only multistrates. -/
theorem c8₀_of_c6a (h6 : C6a sd) (hrefl : ∀ F, sd F F) : C8₀ sd :=
  ⟨fun _ _ _ h1 h2 => (eq_of_le_sd h6 hrefl h1 h2).symm,
    fun _ _ _ h1 h2 => (lemma_p73 h6 hrefl h1 h2).symm⟩

theorem raff_of_le (hrefl : ∀ F, sd F F) {G F : 𝔉} (h : G ≤ F) : Raff sd G F :=
  ⟨F, h, hrefl F⟩

theorem raff_of_sd {G F : 𝔉} (h : sd G F) : Raff sd G F := ⟨G, le_rfl, h⟩

theorem Raff.of_le {X G F : 𝔉} (hX : X ≤ G) (h : Raff sd G F) : Raff sd X F :=
  let ⟨F', hGF', hF'⟩ := h
  ⟨F', hX.trans hGF', hF'⟩

/-- **Corollaire** (page 73), transitivity of `≪`, by C 7₀. -/
@[montpellier "156-4, 73"]
theorem raff_trans (hsd : ∀ F G H, sd F G → sd G H → sd F H) (h7 : C7₀ sd) {F G H : 𝔉}
    (hFG : Raff sd F G) (hGH : Raff sd G H) : Raff sd F H := by
  obtain ⟨G', hFG', hG'G⟩ := hFG
  obtain ⟨H', hGH', hH'H⟩ := hGH
  obtain ⟨H'', hH''H', hG'H''⟩ := h7 H' G G' hGH' hG'G
  exact ⟨H'', hFG'.trans hG'H'', hsd _ _ _ hH''H' hH'H⟩

/-- **Corollaire** (pages 82–83): `≪` is antisymmetric. As on the page, from
`F ≤ G' ≼ G ≤ F' ≼ F`, C 7₀ gives `F ≤ H ≼ F`; then `F = H` by C 6 (a) (`eq_of_le_sd`), where
the page invokes C 8 (a), stated for multistrates only; then `F ≼ G ≤ F` and the Lemme of
page 73. -/
@[montpellier "156-4, 82–83"]
theorem raff_antisymm (ho : IsOrder sd) (h6 : C6a sd) (h7 : C7₀ sd) {F G : 𝔉}
    (hFG : Raff sd F G) (hGF : Raff sd G F) : F = G := by
  obtain ⟨G', hFG', hG'G⟩ := hFG
  obtain ⟨F', hGF', hF'F⟩ := hGF
  obtain ⟨H, hHF', hG'H⟩ := h7 F' G G' hGF' hG'G
  have hHF : sd H F := ho.2.1 _ _ _ hHF' hF'F
  have hHeq : H = F := eq_of_le_sd h6 ho.1 (hFG'.trans hG'H) hHF
  rw [hHeq] at hG'H hHF'
  have hG'eq : G' = F := le_antisymm hG'H hFG'
  have hF'eq : F' = F := ho.2.2 _ _ hF'F hHF'
  rw [hG'eq] at hG'G
  rw [hF'eq] at hGF'
  exact (lemma_p73 h6 ho.1 hG'G hGF').symm

/-- **Remarque (i)** (page 84): under a) (C 6 (a)) and b) (C 7₀), `≪` is an order. The
condition c) of the Remarque is not needed: it follows from a) (`lemma_p73`). -/
@[montpellier "156-4, 84"]
theorem remarque_p84_i (ho : IsOrder sd) (h6 : C6a sd) (h7 : C7₀ sd) :
    (∀ F, Raff sd F F) ∧ (∀ F G H, Raff sd F G → Raff sd G H → Raff sd F H) ∧
      ∀ F G, Raff sd F G → Raff sd G F → F = G :=
  ⟨fun _ => raff_of_le ho.1 le_rfl, fun _ _ _ => raff_trans ho.2.1 h7,
    fun _ _ => raff_antisymm ho h6 h7⟩

/-- **Proposition** (page 76), first half: for `G ≪ F` and `F' ≤ F`, there is a largest
sub-figure `G'` of `G` refining `F'`, and its strata are the strata of `G` refining `F'`.
As on page 77, `G' = G ∧ F̄'` where `G ≤ F̄ ≼ F` and `F̄'` is induced by `F̄` on `F'`. The
infimum property, the second half, is not proved (Lemme 2, page 78). -/
@[montpellier "156-4, 76"]
theorem prop_p76 (h1 : C1 𝔉) (h2 : C2 𝔉) (h6 : C6a sd) (h6b : C6b sd) {G F F' : 𝔉}
    (hGF : Raff sd G F) (hF' : F' ≤ F) :
    ∃ G', G' ≤ G ∧ Raff sd G' F' ∧ (∀ H, H ≤ G → Raff sd H F' → H ≤ G') ∧
      ∀ X, X ∈ strates G' ↔ X ∈ strates G ∧ Raff sd X F' := by
  obtain ⟨Fb, hGFb, hFbF⟩ := hGF
  obtain ⟨Fb', ⟨hFb'F', hFb'Fb⟩, -⟩ := h6 Fb F F' hFbF hF'
  have hc := h6b Fb F F' Fb' hFbF hF' hFb'F' hFb'Fb
  obtain ⟨G', hG', -⟩ := prop_p56_b h1 (S := {G, Fb'}) ⟨G, Or.inl rfl⟩
  have hG'G : G' ≤ G := hG'.1 (Or.inl rfl)
  have hG'Fb' : G' ≤ Fb' := hG'.1 (Or.inr rfl)
  -- a sub-figure of `G` refining `F'` lies under `F̄'`
  have key : ∀ H, H ≤ G → Raff sd H F' → H ≤ Fb' := by
    intro H hHG hHF'
    refine (h2 H).2 fun X hX => ?_
    exact ((hc X).2 ⟨⟨hX.1, hX.2.trans (hHG.trans hGFb)⟩, hHF'.of_le hX.2⟩).2
  refine ⟨G', hG'G, ⟨Fb', hG'Fb', hFb'F'⟩, fun H hHG hHF' => ?_, fun X => ?_⟩
  · exact hG'.2 (by rintro _ (rfl | rfl); exacts [hHG, key H hHG hHF'])
  · constructor
    · rintro ⟨hX, hXG'⟩
      exact ⟨⟨hX, hXG'.trans hG'G⟩, ⟨Fb', hXG'.trans hG'Fb', hFb'F'⟩⟩
    · rintro ⟨⟨hX, hXG⟩, hXF'⟩
      refine ⟨hX, hG'.2 ?_⟩
      rintro _ (rfl | rfl)
      exacts [hXG, key X hXG hXF']

/-- **Lemme 1** (page 77): if `G ≼ F`, `F' ≤ F` and `G'` is the subdivision of `F'` induced by
`G` (C 6), every `K` refining `G` and `F'` refines `G'`. As on the page, with `K ≤ Ḡ ≼ G` and
C 6 (b) applied to `Ḡ ≼ F`; that the subdivision `Ḡ'` so induced subdivides `G'`
(transitivity of the induction, page 49) is proved by the uniqueness in C 6 (a). -/
@[montpellier "156-4, 77"]
theorem lemma1_p77 (hsd : ∀ F G H, sd F G → sd G H → sd F H) (h2 : C2 𝔉)
    (h6 : C6a sd) (h6b : C6b sd) {F G F' G' K : 𝔉} (hGF : sd G F) (hF'F : F' ≤ F)
    (hG'F' : sd G' F') (hG'G : G' ≤ G) (hKG : Raff sd K G) (hKF' : Raff sd K F') :
    Raff sd K G' := by
  obtain ⟨Gb, hKGb, hGbG⟩ := hKG
  have hGbF : sd Gb F := hsd _ _ _ hGbG hGF
  obtain ⟨Gb', ⟨hGb'F', hGb'Gb⟩, hu⟩ := h6 Gb F F' hGbF hF'F
  have hc := h6b Gb F F' Gb' hGbF hF'F hGb'F' hGb'Gb
  -- `K ≤ Ḡ'`
  have hK : K ≤ Gb' := (h2 K).2 fun X hX =>
    ((hc X).2 ⟨⟨hX.1, hX.2.trans hKGb⟩, hKF'.of_le hX.2⟩).2
  -- `Ḡ' ≼ G'`: the subdivision of `G'` induced by `Ḡ` is `Ḡ'`
  obtain ⟨H, ⟨hHG', hHGb⟩, -⟩ := h6 Gb G G' hGbG hG'G
  have hH : H = Gb' := hu H ⟨hsd _ _ _ hHG' hG'F', hHGb⟩
  exact ⟨Gb', hK, hH ▸ hHG'⟩

/-- **Proposition a)** (page 78), under sup-primeness: a multistrate `X ≪ F` refines a stratum
of `F`. With `X ≤ F'' ≼ F`, C 2 and C 6 (c) write `F''` as the supremum of the subdivisions
induced on the strata of `F`, and `X`, irreducible, lies under one of them. The page uses the
commutation of the induced refinement with suprema instead (margin of page 78). -/
@[montpellier "156-4, 78"]
theorem prop_p78_a (h2 : C2 𝔉) (h6c : C6c sd) (hp : SupPrime 𝔉)
    {X F : 𝔉} (hX : Irred X) (hXF : Raff sd X F) : ∃ Y ∈ strates F, Raff sd X Y := by
  obtain ⟨F'', hXF'', hF''F⟩ := hXF
  have hlub := h6c F'' F (strates F) F F'' hF''F (fun _ hH => hH.2) (h2 F) hF''F le_rfl
  obtain ⟨_, ⟨Y, hY, hY'Y, -⟩, hXY'⟩ := hp _ F'' hlub X ⟨hX, hXF''⟩
  · exact ⟨Y, hY, _, hXY', hY'Y⟩

end Sd

/-! ### The model of pages 74–75

All closed parts of the ordered set `0 < 1`, that is `∅ ⊂ {0} ⊂ {0, 1}`, are the figures
(`Fin 3`); compatibility is always true; `≼` is the equality. -/

/-- **Corollaire** (page 74), as stated: a strict sub-figure `K` of `F` has a figure disjoint
from `K` and not from `F` (`supp K ≠ supp F`). -/
@[montpellier "156-4, 74"]
def CorP74 (𝔉 : Type*) [PartialOrder 𝔉] : Prop :=
  ∀ F K : 𝔉, K ≤ F → K ≠ F → ∃ G, Disj G K ∧ ¬ Disj G F

section Discrete

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- With `≼` the equality, C 5 to C 8 hold in any `(𝔉, ≤)` (page 75: « C6, C7
tautologiques »). -/
@[montpellier "156-4, 75"]
theorem eq_axioms : IsOrder (· = · : 𝔉 → 𝔉 → Prop) ∧ C5 (· = · : 𝔉 → 𝔉 → Prop) ∧
    C6a (· = · : 𝔉 → 𝔉 → Prop) ∧ C6b (· = · : 𝔉 → 𝔉 → Prop) ∧
    C6c (· = · : 𝔉 → 𝔉 → Prop) ∧ C7₀ (· = · : 𝔉 → 𝔉 → Prop) ∧
    C8₀ (· = · : 𝔉 → 𝔉 → Prop) ∧ C8 (· = · : 𝔉 → 𝔉 → Prop) := by
  refine ⟨⟨fun _ => rfl, fun _ _ _ h1 h2 => h1.trans h2, fun _ _ h _ => h⟩,
    fun _ _ h _ => h ▸ Iff.rfl, ?_, ?_, ?_, ?_, ⟨fun _ _ _ _ h => h.symm, fun _ _ _ h _ => h⟩,
    ?_⟩
  · intro F' F G hF hG
    exact ⟨G, ⟨rfl, by rw [hF]; exact hG⟩, fun _ h => h.1⟩
  · intro F' F G G' hF hG hG' _ X
    rw [hG', hF]
    constructor
    · rintro ⟨hX, hXG⟩
      exact ⟨⟨hX, hXG.trans hG⟩, G, hXG, rfl⟩
    · rintro ⟨⟨hX, -⟩, G'', hXG'', hG''⟩
      exact ⟨hX, hG'' ▸ hXG''⟩
  · intro F' F S G G' hF hS hG hG' _
    have : {H' | ∃ H ∈ S, H' = H ∧ H' ≤ F'} = S := by
      ext H'
      exact ⟨fun ⟨H, hH, h, _⟩ => h ▸ hH, fun h => ⟨H', h, rfl, hF ▸ hS H' h⟩⟩
    rw [this, hG']
    exact hG
  · intro F G G' hG hG'
    exact ⟨F, rfl, by rw [hG']; exact hG⟩
  · intro S sub F hF hsub _
    have : sub '' S = S := by
      ext H
      exact ⟨fun ⟨H', hH', h⟩ => by rw [← h, hsub H' hH']; exact hH',
        fun h => ⟨H, h, hsub H h⟩⟩
    exact ⟨F, by rw [this]; exact hF, rfl⟩

end Discrete

theorem fin3_irred_iff (X : Fin 3) : Irred X ↔ X ≠ 0 := by
  rw [irred_iff_finset]
  simp only [isLUB_coe_iff]
  revert X
  decide +kernel

/-- **The Corollaire of page 74 does not follow from the axioms** (pages 74–75): the closed
parts of `0 < 1`, with `≼` the equality, satisfy C 1 to C 8, and `K = {0}` and `F = {0, 1}`
are disjoint from the same figures (the empty one only). In this model the Lemme of page 73
holds all the same (`lemma_p73`). -/
@[montpellier "156-4, 74–75"]
theorem not_cor_p74 :
    C1 (Fin 3) ∧ C2 (Fin 3) ∧ C3 (Fin 3) ∧ C4 (Fin 3) ∧ C5 (· = · : Fin 3 → Fin 3 → Prop) ∧
      C6a (· = · : Fin 3 → Fin 3 → Prop) ∧ C6b (· = · : Fin 3 → Fin 3 → Prop) ∧
      C6c (· = · : Fin 3 → Fin 3 → Prop) ∧ C7₀ (· = · : Fin 3 → Fin 3 → Prop) ∧
      C8₀ (· = · : Fin 3 → Fin 3 → Prop) ∧ C8 (· = · : Fin 3 → Fin 3 → Prop) ∧
      ¬ CorP74 (Fin 3) := by
  have hc : ∀ X Y : Fin 3, Compat X Y := fun X Y => compat_iff.2 ⟨2, by omega, by omega⟩
  obtain ⟨-, h5, h6a, h6b, h6c, h7, h8₀, h8⟩ := eq_axioms (𝔉 := Fin 3)
  refine ⟨⟨⟨0⟩, ?_⟩, fun F => ?_, fun F G _ => hc F G, fun X Y _ _ _ => hc X Y, h5, h6a, h6b,
    h6c, h7, h8₀, h8, ?_⟩
  · rw [forall_set_iff_finset (P := fun S => BddAbove S → ∃ F, IsLUB S F)]
    simp only [bddAbove_coe_iff, isLUB_coe_iff]
    decide +kernel
  · have : strates F = ((Finset.univ.filter fun X : Fin 3 => X ≠ 0 ∧ X ≤ F : Finset (Fin 3)) :
        Set (Fin 3)) := by
      ext X
      simp [strates, fin3_irred_iff]
    rw [this, isLUB_coe_iff]
    clear this
    revert F
    decide +kernel
  · intro h
    obtain ⟨G, hGK, hGF⟩ := h 2 1 (by decide) (by decide)
    simp only [Disj, hc, true_and] at hGK hGF
    revert hGK hGF
    revert G
    decide

end Depart5

end Grothendieck.Folder156_4
