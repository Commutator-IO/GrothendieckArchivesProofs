/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
import Grothendieck.Attr

/-!
# Folder 156-5, page 31: the Corollaire on the extended subdivision is false

Chapter V of *Vers une géométrie des formes* (folder 156-5) builds, for a sub-figure `G` of a
set figure `F` and a subdivision `G'` of `G`, the subdivision `F' = G' ∪ (F ∖ G)` of `F`
inducing `G'` on `G` (pages 29–31). The Corollaire of page 31 claims that among the
subdivisions `F''` of `F` inducing `G'` on `G`, `F'` is characterised by each of the equivalent
conditions

* b) `φ : F'' → F` (a member goes to the smallest member of `F` containing it) induces a
  bijection `F'' ∖ G' ≃ F ∖ G`;
* c) for every `A ∈ F ∖ G`, the open stratum `A°` of `F` is an open stratum of `F''`;
* d) `F'' ⊃ F ∖ G`.

A condition a), « `F'` is the largest for `≼` », is struck out with a cross on the page, and
the margin says « Ultra faux ». The page proves `b ⇔ c ⇔ d` (pages 32–33) by a lemma (« for
`A ∈ F`, `A ∈ F''` iff `A°` is an open stratum of `F''` ») announced and never written.

**What the formalisation finds** (inventory 5.11). `not_corP31`: the Corollaire as stated is
false already on two points `L = {p, q}`:
`example1_p31`: `F = {{p, q}}`, `G = G' = ∅`, `F'' = {{p}, {p, q}}` satisfies d) and not b),
and `F'' ≠ F'`; `example2_p31`: `F = {{p}, {p, q}}`, `G = G' = {{p}}`, `F'' = {{p}, {q}}`
satisfies b) and c) and not d), and `F'' ≠ F'`. These are the two examples of the modernised
reading (`transcripts/156-5/156-5.modern.tex`, « Comment caractériser `F'` »), which also
refute the lemma in each direction. `condD_iff`: d) says exactly `F' ⊂ F''`, so `F'` satisfies
d) and `F'' = F'` implies d).

## Encoding

Figures are finite families `Finset (Finset L)`; the definitions are those of the folder:
open stratum (page 1), admissible family (pages 1–4), sub-figure (page 6), refinement `≪` in
form a) of the Proposition of pages 19–22, subdivision `≼` (refinement with the same support,
pages 22–23), and the induced subdivision `F''.G = {A ∈ F'' | A ⊂ |G|}` of the Corollaire of
page 29.

## Not formalised

The implications that the reading proves true: `b ⇔ c`; `c` and `d` together characterise
`F'`; a) holds (every such `F''` subdivides `F'`). The finite examples here do not prove them.

## The two transcriptions

The second transcription (Book V) and ours agree on b), c), d) and on the struck a). They differ
in the margin: ours reads b), c), d) « équivalentes à a) », Book V « impliquées par a) »; and in
the proof of d) ⇒ b), `φ | F ∖ G` is « l'identité » in ours, « l'inclusion can. » in Book V.

## References

* A. Grothendieck, Folder 156-5, pp. 29–33 (reading `transcripts/156-5/156-5.modern.tex`)
-/

@[expose] public section


namespace Grothendieck.Folder156_5

namespace Sets

variable {L : Type*} [DecidableEq L]

/-- The open stratum `A° = A ∖ ⋃ {B ∈ F | B ⊊ A}` (page 1). -/
def ostrat (F : Finset (Finset L)) (A : Finset L) : Finset L :=
  A \ (F.filter (· ⊂ A)).biUnion id

/-- The support `|F|`. -/
def supp (F : Finset (Finset L)) : Finset L := F.biUnion id

/-- An admissible family, a figure (pages 1–4): each point of a member lies in a least member,
and every open stratum is non-empty. -/
def IsFigure (F : Finset (Finset L)) : Prop :=
  (∀ A ∈ F, ∀ x ∈ A, ∃ A₀ ∈ F, x ∈ A₀ ∧ ∀ B ∈ F, x ∈ B → A₀ ⊆ B) ∧
    ∀ A ∈ F, (ostrat F A).Nonempty

/-- `G` is a sub-figure of `F` (page 6): a part of `F` closed downwards. -/
def SubFig (G F : Finset (Finset L)) : Prop := G ⊆ F ∧ ∀ A ∈ G, ∀ B ∈ F, B ⊆ A → B ∈ G

/-- `B = φ(A)`: the smallest member of `F` containing `A`. -/
def IsPhi (F : Finset (Finset L)) (A B : Finset L) : Prop :=
  B ∈ F ∧ A ⊆ B ∧ ∀ B' ∈ F, A ⊆ B' → B ⊆ B'

/-- `F ≪ G` (pages 19–22, form a)): every `A ∈ F` has a smallest member of `G` containing it,
and `A ∩ B` is a union of members of `F` for `A ∈ F`, `B ∈ G`. -/
def Raff (F G : Finset (Finset L)) : Prop :=
  (∀ A ∈ F, ∃ B ∈ G, IsPhi G A B) ∧
    ∀ A ∈ F, ∀ B ∈ G, A ∩ B = (F.filter (· ⊆ A ∩ B)).biUnion id

/-- `F ≼ G` (pages 22–23): a refinement with the same support. -/
def Subd (F G : Finset (Finset L)) : Prop := Raff F G ∧ supp F = supp G

/-- The subdivision `F''.G` of `G ≤ F` induced by `F'' ≼ F` (Corollaire, page 29). -/
def trace (F'' G : Finset (Finset L)) : Finset (Finset L) := F''.filter (· ⊆ supp G)

/-- Condition b) of page 31: `φ` induces a bijection `F'' ∖ G' ≃ F ∖ G`. -/
def CondB (F G G' F'' : Finset (Finset L)) : Prop :=
  (∀ A ∈ F'' \ G', ∀ B ∈ F, IsPhi F A B → B ∈ F \ G) ∧
    (∀ B ∈ F \ G, ∃ A ∈ F'' \ G', IsPhi F A B) ∧
    ∀ A₁ ∈ F'' \ G', ∀ A₂ ∈ F'' \ G', ∀ B ∈ F, IsPhi F A₁ B → IsPhi F A₂ B → A₁ = A₂

/-- Condition c) of page 31: every `A°`, `A ∈ F ∖ G`, is an open stratum of `F''`. -/
def CondC (F G F'' : Finset (Finset L)) : Prop :=
  ∀ A ∈ F \ G, ∃ C ∈ F'', ostrat F'' C = ostrat F A

/-- Condition d) of page 31: `F'' ⊃ F ∖ G`. -/
def CondD (F G F'' : Finset (Finset L)) : Prop := F \ G ⊆ F''


instance (F : Finset (Finset L)) : Decidable (IsFigure F) := by unfold IsFigure; infer_instance
instance (G F : Finset (Finset L)) : Decidable (SubFig G F) := by unfold SubFig; infer_instance
instance (F : Finset (Finset L)) (A B : Finset L) : Decidable (IsPhi F A B) := by
  unfold IsPhi; infer_instance
instance (F G : Finset (Finset L)) : Decidable (Raff F G) := by unfold Raff; infer_instance
instance (F G : Finset (Finset L)) : Decidable (Subd F G) := by unfold Subd; infer_instance
instance (F G G' F'' : Finset (Finset L)) : Decidable (CondB F G G' F'') := by
  unfold CondB; infer_instance
instance (F G F'' : Finset (Finset L)) : Decidable (CondC F G F'') := by
  unfold CondC; infer_instance
instance (F G F'' : Finset (Finset L)) : Decidable (CondD F G F'') := by
  unfold CondD; infer_instance

variable (L) in
/-- **Corollaire** (page 31), as stated: for a subdivision `F''` of `F` inducing `G'` on the
sub-figure `G`, conditions b), c), d) are equivalent, and equivalent to `F'' = G' ∪ (F ∖ G)`. -/
@[montpellier "156-5, 31"]
def CorP31 : Prop :=
  ∀ F G G' F'' : Finset (Finset L), IsFigure F → SubFig G F → IsFigure G' → Subd G' G →
    IsFigure F'' → Subd F'' F → trace F'' G = G' →
      (CondB F G G' F'' ↔ CondC F G F'') ∧ (CondC F G F'' ↔ CondD F G F'') ∧
        (CondD F G F'' ↔ F'' = G' ∪ (F \ G))

/-- d) says that `F'' ⊃ F' = G' ∪ (F ∖ G)`, since `G' = F''.G ⊂ F''`. -/
theorem condD_iff {F G G' F'' : Finset (Finset L)} (h : trace F'' G = G') :
    CondD F G F'' ↔ G' ∪ (F \ G) ⊆ F'' := by
  have hG' : G' ⊆ F'' := h ▸ Finset.filter_subset _ _
  exact ⟨fun hd => Finset.union_subset hG' hd,
    fun hs => Finset.union_subset_right hs⟩

/-! ### The two examples on `L = {p, q}` (`p = 0`, `q = 1`) -/

/-- `{{p, q}}`. -/
def F₁ : Finset (Finset (Fin 2)) := {{0, 1}}
/-- The empty family. -/
def G₁ : Finset (Finset (Fin 2)) := ∅
/-- `{{p}, {p, q}}`. -/
def F₁'' : Finset (Finset (Fin 2)) := {{0}, {0, 1}}
/-- `{{p}, {p, q}}`. -/
def F₂ : Finset (Finset (Fin 2)) := {{0}, {0, 1}}
/-- `{{p}}`. -/
def G₂ : Finset (Finset (Fin 2)) := {{0}}
/-- `{{p}, {q}}`. -/
def F₂'' : Finset (Finset (Fin 2)) := {{0}, {1}}

/-- First example: `F = {{p, q}}`, `G = G' = ∅`, `F'' = {{p}, {p, q}}` is a subdivision of `F`
inducing `G'`, satisfies d), not b), and is not `F'`. -/
@[montpellier "156-5, 31"]
theorem example1_p31 :
    IsFigure F₁ ∧ SubFig G₁ F₁ ∧ IsFigure G₁ ∧ Subd G₁ G₁ ∧ IsFigure F₁'' ∧ Subd F₁'' F₁ ∧
      trace F₁'' G₁ = G₁ ∧ CondD F₁ G₁ F₁'' ∧ ¬ CondB F₁ G₁ G₁ F₁'' ∧
      F₁'' ≠ G₁ ∪ (F₁ \ G₁) := by
  decide +kernel

/-- Second example: `F = {{p}, {p, q}}`, `G = G' = {{p}}`, `F'' = {{p}, {q}}` is a subdivision
of `F` inducing `G'`, satisfies b) and c), not d), and is not `F'`. -/
@[montpellier "156-5, 31"]
theorem example2_p31 :
    IsFigure F₂ ∧ SubFig G₂ F₂ ∧ IsFigure G₂ ∧ Subd G₂ G₂ ∧ IsFigure F₂'' ∧ Subd F₂'' F₂ ∧
      trace F₂'' G₂ = G₂ ∧ CondB F₂ G₂ G₂ F₂'' ∧ CondC F₂ G₂ F₂'' ∧ ¬ CondD F₂ G₂ F₂'' ∧
      F₂'' ≠ G₂ ∪ (F₂ \ G₂) := by
  decide +kernel

/-- **The Corollaire of page 31 is false**: by the second example, b) does not imply d). -/
@[montpellier "156-5, 31"]
theorem not_corP31 : ¬ CorP31 (Fin 2) := by
  intro h
  obtain ⟨hF, hG, hG', hGG, hF'', hF''F, htr, hb, hc, hd, -⟩ := example2_p31
  exact hd ((h _ _ _ _ hF hG hG' hGG hF'' hF''F htr).2.1.1 hc)

end Sets

end Grothendieck.Folder156_5
