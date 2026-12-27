/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Set
import Grothendieck.Attr

/-!
# Folder 156-6: the ateliers of the second mouture, axioms At 1 to At 13

The modernised reading `transcripts/156-6/156-6.modern.tex` (chapter VI, « Analysis situs
(deuxième mouture) », 18–22 June 1986) axiomatises an *atelier*: a set `𝔉` of *figures* with
two orders, `≤` (sous-figure) and `≪` (raffinement), `F ≤ G ⇒ F ≪ G` (1.30), subject to the
axioms At 1 to At 7, then to the *axiomes des lieux* At 8 to At 10, the axiom of gluing of
refinements At 11, the criterion of compatibility by refinements At 12 and At 13. This file
encodes this draft only: its At 4 to At 7 are not those of the third mouture (folder 156-7,
where At 5 and At 6 are exchanged), and nothing here is shared with the C of 156-4, the ML of
156-7 or the Mag of 156-8.

## The structure

`Atelier 𝔉` carries `≤` as the order of `𝔉` and `≪` as the field `ll`, with At 1 to At 7 as
fields `at1` … `at7`. At 8 to At 13 are propositions `Atelier.At8` … `Atelier.At13` on an
atelier, gathered in `Atelier.AxiomsLieux`; each statement below assumes only those it uses.

* *Multistrates* (1.20): the *strictement irréductibles* elements, `X ≤ Sup Fᵢ ⇒ X ≤ Fᵢ` for
  some `i` (`IsMult`: completely sup-prime, in current terms); the *déploiement*
  `F̃ = {X ∈ 𝓜 | X ≤ F}` (`depl`). The empty figure is a bottom element (`IsBot`).
* *Compatible* (1.12): `{F, G}` majorised (`Compat`); *disjoint*: compatible with only the empty
  figure below both (`Disj`).
* *Lieux* (1.26): non-empty figures whose only non-empty refinement is themselves (`IsLieu`).
* Shadows: `Omb F = {X ∈ 𝓜 | X ≪ F}`, `omb F` its lieux, `Multomb F = {Omb X | X ∈ F̃}`,
  `multomb F = {omb X | X ∈ F̃}`; the interior refinement `X ≪̊ Y` (1.43): `X ≪ Y` and `Y` is
  the only `Y' ≤ Y` in `𝓜` with `X ≪ Y'` (`IntLl`); `omb(X)°` the lieux `x ≪̊ X` (`ombInt`).
* At 1 (p. 16, recalled p. 41): `𝔉 ≠ ∅`, majorised families have a supremum. At 2: every
  figure is the supremum of its strates. At 3: strates pairwise compatible ⇒ compatible.
  At 4 (p. 21): `G ≪ F` iff every strate of `G` refines a strate of `F`. At 5 (p. 21): for
  `X ∈ 𝓜`, `X ≪ F`, `F^X = {Y ∈ F̃ | X ≪ Y}` has a least element. At 6 (p. 21): compatible
  multistrates, `X ≪ Y ⇒ X ≤ Y`. At 7 (p. 27): `≪̊` is transitive.
* At 8 (p. 45): every multistrate has a lieu `x ≪̊ X`. At 9 (p. 61): lieux pairwise disjoint ⇒
  multistrates disjoint. At 10 (p. 64): lieux interior to two distinct compatible multistrates
  are disjoint — the page is an oblique note read by fragments; the statement is the reading's
  restitution, and the second transcription (Book V) reads the hypothesis `X ≬ Y` written in
  where ours finds it struck. At 11 (p. 67): a family of refinements of the strates, compatible
  under restriction, comes from a refinement of `F`. At 12 (pp. 76–77): `X'|K ≬ Y'|K ⇒ X' ≬ Y'`
  for `K = X ∩ Y`. At 13 (p. 83). The restriction `F'|G` is encoded as a predicate `IsRestr`
  (`G' ≤ F'` with `G̃' = {X ∈ F̃' | X ≪ G}`, formula (1.60)); its existence is the Proposition
  of page 64.

## Main results, in page order (numbers of the register of chapter VI)

The register is `docs/registers/geometrie-des-formes/chapter-6-ateliers.md` in the edition.

* 6.1, p. 23, Proposition: `prop23`. `F ≤ G` iff `F̃ ⊂ G̃` iff `Multomb F ⊂ Multomb G` iff
  `Multomb F` is a closed sub-family of `Multomb G` (`SubFam`). The last step uses At 6, which
  the page calls « connu et trivial ».
* 6.2, p. 23, Corollaire: `multomb_sup`, `multomb_inf`. For `F ≬ G` (the existence of `F ∨ G`),
  `Multomb (F ∨ G) = Multomb F ∪ Multomb G`, both being closed in it; `Multomb (F ∧ G)` is the
  intersection. Not formalised: the NB that the converse fails.
* 6.3, pp. 24–27, Proposition: `ll_iff_multombLl`. `G ≪ F` iff `Omb G ⊂ Omb F` and an increasing
  `f : G̃ → F̃` makes the square (1.42) commute — encoded, as page 26 does, by
  `Z ≪̊ X ⇒ Z ≪̊ f X` (`MultombLl`). The direct sense uses At 5 and At 7, the converse At 4 only,
  and not the growth of `f`, as page 27 notes.
* 6.5, p. 41, Proposition: `speciousEquiv`. `𝔉' ↦ 𝔉' ∩ 𝓜` and `𝓜' ↦ Env 𝓜'` are inverse
  bijections between specious closed parts of `𝔉` and closed parts of `𝓜`. Only At 2 is used;
  the page names At 1 to At 3 just below.
* 6.6, pp. 45–46, Corollaire: `le_iff_omb` (the four conditions a) to d), under At 8) and the
  bijection (1.53), `multomb_injOn` and `exists_multomb_eq`: `F' ↦ multomb F'` is injective on
  sub-figures of `F` and onto the closed sub-families of `multomb F`. The second corollary (« `F`
  élémentaire iff `multomb F` l'est ») is `cor_46` in `Folder156_6Answers.lean`.
* 6.9, p. 59, Proposition: `disj_iff_strates`, under At 1 to At 3 (At 2, At 3 used).
* 6.11, p. 64, Proposition: `prop64`, `IsRestr.ll`. `G' = Inf^≪(F', G)` exists and is the
  sub-figure (1.60). Uses At 1, At 2, At 4, At 5, At 7.
* 6.12, p. 65, Lemme: `lemma65`.
* 6.13, p. 66, Corollaire 1: `restr_isGLB` (for `F' ≤ F`, `F'|G = F' ∧ G`; uses At 6).
* 6.14, p. 66, Corollaire 2: `restr_isLUB`, `restr_isGLB_of_nonempty`. `G ↦ F'|G` commutes with
  suprema and with non-empty infima of sub-figures. The page's proof by `φ⁻¹` is followed:
  `ll_iff_least_le` says `X ≪ G ⟺ φ X ≤ G`.
* 6.15, pp. 66–67, Corollaire 3: `cor3_66`, (i) to (iii).
* 6.17, p. 72, Corollaire 5: `cor5_72`, under At 8, At 9, At 10 (the page's first route).
* 6.18, p. 73, Proposition (?): `prop73_of_compat`, the direct sense here (with
  `F' ∨ G' ≪ F ∨ G`). The converse is not proved on the page; it became At 12, under which it is
  proved in `Folder156_6Lieux.lean` (`prop73`).

## Elsewhere

6.4 (Théorème-scholie, pp. 32–33) is refuted as listed and corrected in `Folder156_6Lieux.lean`
and `Folder156_6Scholie.lean`; 6.7 is in `Folder156_6.lean`; 6.8, 6.10 (with the
counterexample to its second corollary in `Folder156_6Answers.lean`), 6.16 and 6.18 to 6.21 are
in `Folder156_6Lieux.lean`, where the stability (1.58) of disjointness under refinement is
derived from At 11, as the page does.

## Where the two transcriptions differ

On the pages used, our transcription and the second one (Book V) agree on every statement
formalised. They differ on: p. 41, « spécieuses » (ours) and « spacieuses » (Book V); p. 45,
`∂X` (ours) and `δX` (Book V) for the boundary; p. 23, « Corollaire » followed by « ! » (ours)
and « Corollaire 1 » (Book V); p. 64, the hypothesis `X ≬ Y` of At 10, struck in ours, inserted
in Book V — the statement here keeps it, as the reading and page 83 do.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VI, « Analysis situs (deuxième
  mouture) » (18–22 June 1986), Folder 156-6, pp. 16, 21–27, 41, 45–46, 59–73, 83 (reading
  `transcripts/156-6/156-6.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_6

namespace Atelier

section Order

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- (1.20) A *multistrate*: an element `X` such that `X ≤ Sup Fᵢ` implies `X ≤ Fᵢ` for some `i`
(« strictement irréductible »; completely sup-prime, in current terms). -/
def IsMult (X : 𝔉) : Prop := ∀ (S : Set 𝔉) (s : 𝔉), IsLUB S s → X ≤ s → ∃ Y ∈ S, X ≤ Y

/-- The *déploiement* `F̃`: the strates of `F`, multistrates below `F`. -/
def depl (F : 𝔉) : Set 𝔉 := {X | IsMult X ∧ X ≤ F}

/-- (1.12) `F ≬ G`: `{F, G}` is majorised. -/
def Compat (F G : 𝔉) : Prop := BddAbove ({F, G} : Set 𝔉)

/-- (1.12) `F ∥ G`: compatible, with only the empty figure below both. -/
def Disj (F G : 𝔉) : Prop := Compat F G ∧ ∀ H, H ≤ F → H ≤ G → IsBot H

/-- (1.43) The interior refinement `X ≪̊ Y` for a relation `ll`: `X ≪ Y`, and `X ≪ Y' ≤ Y` with
`Y'` a multistrate forces `Y' = Y`. -/
def IntLl (ll : 𝔉 → 𝔉 → Prop) (X Y : 𝔉) : Prop :=
  ll X Y ∧ ∀ Y', IsMult Y' → ll X Y' → Y' ≤ Y → Y' = Y

@[simp] theorem mem_depl {F X : 𝔉} : X ∈ depl F ↔ IsMult X ∧ X ≤ F := Iff.rfl

end Order

end Atelier

open Atelier in
/-- An *atelier* of the second mouture: two orders `≤` (the order of `𝔉`) and `≪` (`ll`) with
`F ≤ G ⇒ F ≪ G` (1.30), and the axioms At 1 to At 7. -/
@[montpellier "156-6, 12, 16, 21–27, 41"]
structure Atelier (𝔉 : Type*) [PartialOrder 𝔉] where
  /-- The refinement `≪`. -/
  ll : 𝔉 → 𝔉 → Prop
  /-- `≪` is reflexive. -/
  ll_refl : ∀ F : 𝔉, ll F F
  /-- `≪` is transitive. -/
  ll_trans : ∀ F G H : 𝔉, ll F G → ll G H → ll F H
  /-- `≪` is antisymmetric. -/
  ll_antisymm : ∀ F G : 𝔉, ll F G → ll G F → F = G
  /-- (1.30) A sub-figure is a refinement. -/
  ll_of_le : ∀ F G : 𝔉, F ≤ G → ll F G
  /-- At 1: `𝔉 ≠ ∅`, and every majorised family has a supremum. -/
  at1 : Nonempty 𝔉 ∧ ∀ S : Set 𝔉, BddAbove S → ∃ s, IsLUB S s
  /-- At 2: every figure is the supremum of its strates. -/
  at2 : ∀ F : 𝔉, IsLUB (depl F) F
  /-- At 3: if the strates of `F` and of `G` are pairwise compatible, so are `F` and `G`. -/
  at3 : ∀ F G : 𝔉, (∀ X ∈ depl F, ∀ Y ∈ depl G, Compat X Y) → Compat F G
  /-- At 4: `G ≪ F` iff every strate of `G` refines a strate of `F`. -/
  at4 : ∀ F G : 𝔉, ll G F ↔ ∀ X ∈ depl G, ∃ Y ∈ depl F, ll X Y
  /-- At 5: for `X ∈ 𝓜` with `X ≪ F`, `F^X = {Y ∈ F̃ | X ≪ Y}` has a least element. -/
  at5 : ∀ X F : 𝔉, IsMult X → ll X F → ∃ Y, IsLeast {Y | Y ∈ depl F ∧ ll X Y} Y
  /-- At 6: for compatible multistrates, `X ≪ Y ⇒ X ≤ Y`. -/
  at6 : ∀ X Y : 𝔉, IsMult X → IsMult Y → Compat X Y → ll X Y → X ≤ Y
  /-- At 7: the interior refinement is transitive. -/
  at7 : ∀ X Y Z : 𝔉, IsMult X → IsMult Y → IsMult Z → IntLl ll X Y → IntLl ll Y Z → IntLl ll X Z

namespace Atelier

variable {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉)

/-- (1.26) A *lieu*: a non-empty figure whose only non-empty refinement is itself. -/
def IsLieu (x : 𝔉) : Prop := ¬ IsBot x ∧ ∀ G, A.ll G x → IsBot G ∨ G = x

/-- The *grande ombre* `Omb F`: the multistrates refining `F`. -/
def Omb (F : 𝔉) : Set 𝔉 := {X | IsMult X ∧ A.ll X F}

/-- (1.9) The *petite ombre* `omb F`: the lieux refining `F`. -/
def omb (F : 𝔉) : Set 𝔉 := {x | A.IsLieu x ∧ A.ll x F}

/-- (1.52) `omb(X)°`: the lieux interior refinements of `X`. -/
def ombInt (X : 𝔉) : Set 𝔉 := {x | A.IsLieu x ∧ IntLl A.ll x X}

/-- (1.7) The *multiombre*: the family of the grandes ombres of the strates. -/
def Multomb (F : 𝔉) : Set (Set 𝔉) := A.Omb '' depl F

/-- (1.9) The *petite multiombre*: the family of the petites ombres of the strates (page 45
keeps the `X` with `omb(X)° ≠ ∅`, all of them under At 8). -/
def multomb (F : 𝔉) : Set (Set 𝔉) := A.omb '' depl F

/-- A sub-figure of a set figure: a sub-family, closed for inclusion inside the family. -/
def SubFam {α : Type*} (Ψ Φ : Set (Set α)) : Prop := Ψ ⊆ Φ ∧ ∀ a ∈ Ψ, ∀ b ∈ Φ, b ⊆ a → b ∈ Ψ

/-- Pages 25–26: `Multomb G ≪ Multomb F`, i.e. `Omb G ⊂ Omb F` and an increasing
`f : G̃ → F̃` making (1.42) commute: the open stratum `φ_G Z` of `Z` is sent to `φ_F Z`. Since
`φ_F Z` is the strate of which `Z` is an interior refinement, commutation reads
`Z ≪̊ X ⇒ Z ≪̊ f X`. -/
def MultombLl (G F : 𝔉) : Prop :=
  A.Omb G ⊆ A.Omb F ∧ ∃ f : 𝔉 → 𝔉, (∀ X ∈ depl G, f X ∈ depl F) ∧
    (∀ X ∈ depl G, ∀ X' ∈ depl G, X' ≤ X → f X' ≤ f X) ∧
    ∀ Z ∈ A.Omb G, ∀ X ∈ depl G, IntLl A.ll Z X → IntLl A.ll Z (f X)

/-- (1.60) `G'` is the restriction `F'|G`: the sub-figure of `F'` whose strates are those of
`F'` refining `G`. -/
def IsRestr (F' G G' : 𝔉) : Prop := G' ≤ F' ∧ depl G' = {X | X ∈ depl F' ∧ A.ll X G}

/-- At 8 (page 45, axiom of lieux): every multistrate has a lieu `x ≪̊ X`. -/
@[montpellier "156-6, 45"]
def At8 : Prop := ∀ X, IsMult X → ∃ x, A.IsLieu x ∧ IntLl A.ll x X

/-- At 9 (page 61, criterion of disjunction by the lieux). -/
@[montpellier "156-6, 61"]
def At9 : Prop :=
  ∀ X Y, IsMult X → IsMult Y → (∀ x ∈ A.omb X, ∀ y ∈ A.omb Y, Disj x y) → Disj X Y

/-- At 10 (page 64, criterion of disjunction for the lieux, as restituted by the reading):
lieux interior to two distinct compatible multistrates are disjoint. -/
@[montpellier "156-6, 64"]
def At10 : Prop :=
  ∀ X Y, IsMult X → IsMult Y → X ≠ Y → Compat X Y → ∀ x ∈ A.ombInt X, ∀ y ∈ A.ombInt Y, Disj x y

/-- At 11 (page 67, gluing of refinements): refinements `R X ≪ X` of the strates of `F` with
`R Y = R X | Y` for `Y < X` come from one refinement of `F`. -/
@[montpellier "156-6, 67"]
def At11 : Prop :=
  ∀ (F : 𝔉) (R : 𝔉 → 𝔉), (∀ X ∈ depl F, A.ll (R X) X) →
    (∀ X ∈ depl F, ∀ Y ∈ depl F, Y < X → A.IsRestr (R X) Y (R Y)) →
    ∃ F', A.ll F' F ∧ ∀ X ∈ depl F, A.IsRestr F' X (R X)

/-- At 12 (pages 76–77, criterion of compatibility by refinements). -/
@[montpellier "156-6, 76–77"]
def At12 : Prop :=
  ∀ X Y X' Y' K K₁ K₂, IsMult X → IsMult Y → A.ll X' X → A.ll Y' Y → Compat X Y →
    IsGLB {X, Y} K → A.IsRestr X' K K₁ → A.IsRestr Y' K K₂ → Compat K₁ K₂ → Compat X' Y'

/-- At 13 (page 83). -/
@[montpellier "156-6, 83"]
def At13 : Prop :=
  ∀ X F, IsMult X → A.ll F X → (∃ G, ¬ IsBot G ∧ Disj G F ∧ ¬ Disj G X) →
    ∃ x ∈ A.omb X, Disj x F

/-- The axioms At 8 to At 13 of an atelier, one field each. -/
structure AxiomsLieux : Prop where
  /-- At 8. -/
  at8 : A.At8
  /-- At 9. -/
  at9 : A.At9
  /-- At 10. -/
  at10 : A.At10
  /-- At 11. -/
  at11 : A.At11
  /-- At 12. -/
  at12 : A.At12
  /-- At 13. -/
  at13 : A.At13

section Basic

variable {A}

theorem not_isMult_of_isBot {b : 𝔉} (hb : IsBot b) : ¬ IsMult b := fun h => by
  obtain ⟨Y, hY, -⟩ := h ∅ b (isLUB_empty_iff.2 hb) le_rfl
  simp at hY

theorem depl_mono {F G : 𝔉} (h : F ≤ G) : depl F ⊆ depl G :=
  fun _ hX => mem_depl.2 ⟨(mem_depl.1 hX).1, (mem_depl.1 hX).2.trans h⟩

theorem mem_depl_self {X : 𝔉} (hX : IsMult X) : X ∈ depl X := mem_depl.2 ⟨hX, le_rfl⟩

/-- The strates of a supremum are those of the members (the « premier » form of (1.20)). -/
theorem depl_of_isLUB {S : Set 𝔉} {s : 𝔉} (h : IsLUB S s) : depl s = ⋃ F ∈ S, depl F := by
  ext X
  simp only [Set.mem_iUnion, exists_prop, mem_depl]
  constructor
  · rintro ⟨hX, hXs⟩
    obtain ⟨F, hF, hXF⟩ := hX S s h hXs
    exact ⟨F, hF, hX, hXF⟩
  · rintro ⟨F, hF, hX, hXF⟩
    exact ⟨hX, hXF.trans (h.1 hF)⟩

theorem mem_depl_of_isGLB {S : Set 𝔉} {s X : 𝔉} (h : IsGLB S s) :
    X ∈ depl s ↔ IsMult X ∧ ∀ F ∈ S, X ≤ F := by
  rw [mem_depl, le_isGLB_iff h, mem_lowerBounds]

theorem compat_of_le {F G H : 𝔉} (hF : F ≤ H) (hG : G ≤ H) : Compat F G := by
  refine ⟨H, fun x hx => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact hF
  · exact hG

theorem le_of_compat {F G : 𝔉} (h : Compat F G) : ∃ H, F ≤ H ∧ G ≤ H := by
  obtain ⟨H, hH⟩ := h
  exact ⟨H, hH (by simp), hH (by simp)⟩

theorem mem_Omb {F X : 𝔉} : X ∈ A.Omb F ↔ IsMult X ∧ A.ll X F := Iff.rfl

theorem mem_omb {F x : 𝔉} : x ∈ A.omb F ↔ A.IsLieu x ∧ A.ll x F := Iff.rfl

theorem mem_ombInt {X x : 𝔉} : x ∈ A.ombInt X ↔ A.IsLieu x ∧ IntLl A.ll x X := Iff.rfl

theorem ll_of_le_of_ll {F G H : 𝔉} (h1 : F ≤ G) (h2 : A.ll G H) : A.ll F H :=
  A.ll_trans _ _ _ (A.ll_of_le _ _ h1) h2

theorem ll_of_ll_of_le {F G H : 𝔉} (h1 : A.ll F G) (h2 : G ≤ H) : A.ll F H :=
  A.ll_trans _ _ _ h1 (A.ll_of_le _ _ h2)

/-- At 2 gives (1.23): `F ≤ G` iff `F̃ ⊂ G̃`. -/
theorem le_iff_depl_subset (A : Atelier 𝔉) {F G : 𝔉} : F ≤ G ↔ depl F ⊆ depl G :=
  ⟨depl_mono, fun h => (A.at2 F).2 fun _ hX => (mem_depl.1 (h hX)).2⟩

theorem eq_of_depl_eq (A : Atelier 𝔉) {F G : 𝔉} (h : depl F = depl G) : F = G :=
  le_antisymm (A.le_iff_depl_subset.2 h.le) (A.le_iff_depl_subset.2 h.ge)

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

theorem isMult_of_isLieu {x : 𝔉} (hx : A.IsLieu x) : IsMult x := by
  obtain ⟨X, hX⟩ : (depl x).Nonempty := by
    exact Set.ne_empty_iff_nonempty.1 fun h => hx.1 (A.isBot_iff_depl_eq_empty.2 h)
  rcases hx.2 X (A.ll_of_le _ _ (mem_depl.1 hX).2) with hb | rfl
  · exact absurd (mem_depl.1 hX).1 (not_isMult_of_isBot hb)
  · exact (mem_depl.1 hX).1

theorem eq_of_isLieu_of_ll {x y : 𝔉} (hx : A.IsLieu x) (hy : A.IsLieu y) (h : A.ll y x) :
    y = x :=
  (hx.2 y h).resolve_left hy.1

theorem depl_of_isLieu {x : 𝔉} (hx : A.IsLieu x) : depl x = {x} := by
  ext X
  simp only [mem_depl, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hX, hXx⟩
    exact (hx.2 X (A.ll_of_le _ _ hXx)).resolve_left fun hb => not_isMult_of_isBot hb hX
  · rintro rfl
    exact ⟨A.isMult_of_isLieu hx, le_rfl⟩

theorem intLl_self {X : 𝔉} : IntLl A.ll X X :=
  ⟨A.ll_refl X, fun _ _ hXY' hY'X => A.ll_antisymm _ _ (A.ll_of_le _ _ hY'X) hXY'⟩

/-- If `Y` is the least element of `F^X`, then `X ≪̊ Y`. -/
theorem intLl_of_isLeast {F X Y : 𝔉} (hY : IsLeast {Y | Y ∈ depl F ∧ A.ll X Y} Y) :
    IntLl A.ll X Y := by
  refine ⟨hY.1.2, fun Y' hY' hXY' hY'Y => le_antisymm hY'Y (hY.2 ⟨?_, hXY'⟩)⟩
  exact mem_depl.2 ⟨hY', hY'Y.trans (mem_depl.1 hY.1.1).2⟩

/-- Conversely (At 5), a strate `Y` of `F` with `X ≪̊ Y` is the least element of `F^X`. -/
theorem isLeast_of_intLl {F X Y : 𝔉} (hX : IsMult X) (hY : Y ∈ depl F)
    (h : IntLl A.ll X Y) : IsLeast {Y | Y ∈ depl F ∧ A.ll X Y} Y := by
  obtain ⟨V, hV⟩ := A.at5 X F hX (A.ll_of_ll_of_le h.1 (mem_depl.1 hY).2)
  have hVY : V ≤ Y := hV.2 ⟨hY, h.1⟩
  have : V = Y := h.2 V (mem_depl.1 hV.1.1).1 hV.1.2 hVY
  exact this ▸ hV

theorem ll_of_Omb_subset {X Y : 𝔉} (hX : IsMult X) (h : A.Omb X ⊆ A.Omb Y) : A.ll X Y :=
  (h (A.mem_Omb.2 ⟨hX, A.ll_refl X⟩)).2

end Basic

section Page23

variable {A}

theorem depl_subset_iff_multomb_subset {F G : 𝔉} :
    depl F ⊆ depl G ↔ A.Multomb F ⊆ A.Multomb G := by
  constructor
  · exact fun h => Set.image_mono h
  · intro h X hX
    obtain ⟨Y, hY, hYX⟩ := h (Set.mem_image_of_mem A.Omb hX)
    have hXY : X = Y := A.ll_antisymm _ _ (A.ll_of_Omb_subset (mem_depl.1 hX).1 hYX.ge)
      (A.ll_of_Omb_subset (mem_depl.1 hY).1 hYX.le)
    exact hXY ▸ hY

theorem multomb_subset_iff_subFam {F G : 𝔉} :
    A.Multomb F ⊆ A.Multomb G ↔ SubFam (A.Multomb F) (A.Multomb G) := by
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  have hFG : F ≤ G := A.le_iff_depl_subset.2 (depl_subset_iff_multomb_subset.2 h)
  rintro a ⟨X, hX, rfl⟩ b ⟨Y, hY, rfl⟩ hYX
  have hXG := depl_mono hFG hX
  have hll : A.ll Y X := A.ll_of_Omb_subset (mem_depl.1 hY).1 hYX
  have hle : Y ≤ X := A.at6 Y X (mem_depl.1 hY).1 (mem_depl.1 hX).1
    (compat_of_le (mem_depl.1 hY).2 (mem_depl.1 hXG).2) hll
  exact ⟨Y, mem_depl.2 ⟨(mem_depl.1 hY).1, hle.trans (mem_depl.1 hX).2⟩, rfl⟩

/-- Page 23, Proposition: (i) `F ≤ G`, (i bis) `F̃ ⊂ G̃`, (ii bis) `Multomb F ⊂ Multomb G` and
(ii) `Multomb F` is a sub-figure of `Multomb G` are equivalent. -/
@[montpellier "156-6, 23"]
theorem prop23 {F G : 𝔉} :
    (F ≤ G ↔ depl F ⊆ depl G) ∧ (depl F ⊆ depl G ↔ A.Multomb F ⊆ A.Multomb G) ∧
      (A.Multomb F ⊆ A.Multomb G ↔ SubFam (A.Multomb F) (A.Multomb G)) :=
  ⟨A.le_iff_depl_subset, depl_subset_iff_multomb_subset, multomb_subset_iff_subFam⟩

/-- Page 23, Corollaire, first formula: if `F ∨ G` exists, its multiombre is the union of those
of `F` and `G`, both closed in it. -/
@[montpellier "156-6, 23–24"]
theorem multomb_sup {F G H : 𝔉} (hH : IsLUB {F, G} H) :
    A.Multomb H = A.Multomb F ∪ A.Multomb G ∧ SubFam (A.Multomb F) (A.Multomb H) ∧
      SubFam (A.Multomb G) (A.Multomb H) := by
  have hd : depl H = depl F ∪ depl G := by
    rw [depl_of_isLUB hH, Set.biUnion_insert, Set.biUnion_singleton]
  refine ⟨by rw [Multomb, hd, Set.image_union]; rfl, ?_, ?_⟩
  · exact (prop23 (A := A)).2.2.1 ((prop23 (A := A)).2.1.1
      ((prop23 (A := A)).1.1 (hH.1 (by simp))))
  · exact (prop23 (A := A)).2.2.1 ((prop23 (A := A)).2.1.1
      ((prop23 (A := A)).1.1 (hH.1 (by simp))))

/-- Page 23, Corollaire, second formula: the multiombre of `F ∧ G` is the intersection. -/
@[montpellier "156-6, 23–24"]
theorem multomb_inf {F G K : 𝔉} (hK : IsGLB {F, G} K) :
    A.Multomb K = A.Multomb F ∩ A.Multomb G := by
  have hd : depl K = depl F ∩ depl G := by
    ext X
    rw [mem_depl_of_isGLB hK, Set.mem_inter_iff, mem_depl, mem_depl]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    tauto
  have hinj : Set.InjOn A.Omb {X | IsMult X} := fun X hX Y hY h =>
    A.ll_antisymm _ _ (A.ll_of_Omb_subset hX h.le) (A.ll_of_Omb_subset hY h.ge)
  rw [Multomb, hd]
  exact hinj.image_inter (fun X hX => (mem_depl.1 hX).1) (fun X hX => (mem_depl.1 hX).1)

end Page23

section Page24

variable {A}

/-- Pages 24–27, Proposition: `G ≪ F` iff `Multomb G ≪ Multomb F`. -/
@[montpellier "156-6, 24–27"]
theorem ll_iff_multombLl {F G : 𝔉} : A.ll G F ↔ A.MultombLl G F := by
  constructor
  · intro h
    refine ⟨fun Z hZ => A.mem_Omb.2 ⟨(A.mem_Omb.1 hZ).1, A.ll_trans _ _ _ (A.mem_Omb.1 hZ).2 h⟩,
      ?_⟩
    have hex : ∀ X, ∃ Y, X ∈ depl G → IsLeast {Y | Y ∈ depl F ∧ A.ll X Y} Y := by
      intro X
      by_cases hX : X ∈ depl G
      · obtain ⟨Y, hY⟩ := A.at5 X F (mem_depl.1 hX).1 (A.ll_of_le_of_ll (mem_depl.1 hX).2 h)
        exact ⟨Y, fun _ => hY⟩
      · exact ⟨X, fun h' => absurd h' hX⟩
    choose f hf using hex
    refine ⟨f, fun X hX => (hf X hX).1.1, fun X hX X' hX' hle => ?_, fun Z hZ X hX hZX => ?_⟩
    · exact (hf X' hX').2 ⟨(hf X hX).1.1, A.ll_of_le_of_ll hle (hf X hX).1.2⟩
    · exact A.at7 Z X (f X) (A.mem_Omb.1 hZ).1 (mem_depl.1 hX).1 (mem_depl.1 (hf X hX).1.1).1
        hZX (intLl_of_isLeast (hf X hX))
  · rintro ⟨-, f, hfF, -, hsq⟩
    refine (A.at4 F G).2 fun X hX => ⟨f X, hfF X hX, ?_⟩
    exact (hsq X (A.mem_Omb.2 ⟨(mem_depl.1 hX).1, A.ll_of_le _ _ (mem_depl.1 hX).2⟩) X hX
      A.intLl_self).1

end Page24

section Page41

variable {A}

/-- A closed part of `(𝔉, ≤)`. -/
def IsClosedPart (P : Set 𝔉) : Prop := ∀ F ∈ P, ∀ G, G ≤ F → G ∈ P

/-- A *spécieuse* part: stable under the suprema of the families majorised in `𝔉`. -/
def IsSpeciousPart (P : Set 𝔉) : Prop := ∀ S ⊆ P, BddAbove S → ∀ s, IsLUB S s → s ∈ P

/-- A closed part of `(𝓜, ≤)`. -/
def IsClosedMult (Q : Set 𝔉) : Prop := (∀ X ∈ Q, IsMult X) ∧ ∀ X ∈ Q, ∀ Y, IsMult Y → Y ≤ X → Y ∈ Q

/-- `Env(𝓜') = {F ∈ 𝔉 | F̃ ⊂ 𝓜'}`. -/
def Env (Q : Set 𝔉) : Set 𝔉 := {F | depl F ⊆ Q}

theorem env_isClosedPart (Q : Set 𝔉) : IsClosedPart (Env Q) :=
  fun _ hF _ hGF => (depl_mono hGF).trans hF

theorem env_isSpeciousPart (Q : Set 𝔉) : IsSpeciousPart (Env Q) := by
  intro S hS _ s hs
  change depl s ⊆ Q
  rw [depl_of_isLUB hs]
  exact Set.iUnion₂_subset fun F hF => hS hF

theorem env_inter_mult (A : Atelier 𝔉) {P : Set 𝔉} (hP : IsClosedPart P ∧ IsSpeciousPart P) :
    Env (P ∩ {X | IsMult X}) = P := by
  ext F
  constructor
  · intro hF
    exact hP.2 (depl F) (fun X hX => (hF hX).1) ⟨F, fun X hX => (mem_depl.1 hX).2⟩ F (A.at2 F)
  · intro hF X hX
    exact ⟨hP.1 F hF X (mem_depl.1 hX).2, (mem_depl.1 hX).1⟩

theorem env_inter_mult' {Q : Set 𝔉} (hQ : IsClosedMult Q) : Env Q ∩ {X | IsMult X} = Q := by
  ext X
  constructor
  · rintro ⟨hX, hXm⟩
    exact hX (mem_depl_self hXm)
  · intro hX
    exact ⟨fun Y hY => hQ.2 X hX Y (mem_depl.1 hY).1 (mem_depl.1 hY).2, hQ.1 X hX⟩

/-- Page 41, Proposition: `𝔉' ↦ 𝔉' ∩ 𝓜` and `𝓜' ↦ Env(𝓜')` are inverse bijections between the
specious closed parts of `𝔉` and the closed parts of `𝓜`. Only At 2 is used. -/
@[montpellier "156-6, 41"]
def speciousEquiv (A : Atelier 𝔉) :
    {P : Set 𝔉 // IsClosedPart P ∧ IsSpeciousPart P} ≃ {Q : Set 𝔉 // IsClosedMult Q} where
  toFun P := ⟨P.val ∩ {X | IsMult X},
    ⟨fun _ hX => hX.2, fun X hX Y hY hYX => ⟨P.property.1 X hX.1 Y hYX, hY⟩⟩⟩
  invFun Q := ⟨Env Q.val, env_isClosedPart Q.val, env_isSpeciousPart Q.val⟩
  left_inv P := Subtype.ext (A.env_inter_mult P.property)
  right_inv Q := Subtype.ext (env_inter_mult' Q.property)

end Page41

section Page45

variable {A}

theorem ombInt_subset_omb {X : 𝔉} : A.ombInt X ⊆ A.omb X := fun _ hx => ⟨hx.1, hx.2.1⟩

theorem le_of_ombInt_inter_omb {F X Y x : 𝔉} (hX : X ∈ depl F) (hY : Y ∈ depl F)
    (hxX : x ∈ A.ombInt X) (hxY : x ∈ A.omb Y) : X ≤ Y := by
  have hxm := A.isMult_of_isLieu hxX.1
  obtain ⟨W, hW⟩ := A.at5 x F hxm (A.ll_of_ll_of_le hxX.2.1 (mem_depl.1 hX).2)
  have hWX : W ≤ X := hW.2 ⟨hX, hxX.2.1⟩
  have hWY : W ≤ Y := hW.2 ⟨hY, hxY.2⟩
  have : W = X := hxX.2.2 W (mem_depl.1 hW.1.1).1 hW.1.2 hWX
  exact this ▸ hWY

/-- Pages 45–46, Corollaire: for two strates `X`, `Y` of one figure, a) `X ≤ Y`,
b) `omb X ⊂ omb Y`, c) `omb(X)° ⊂ omb Y`, d) `omb(X)° ∩ omb Y ≠ ∅` are equivalent (At 8). -/
@[montpellier "156-6, 45–46"]
theorem le_iff_omb (h8 : A.At8) {F X Y : 𝔉} (hX : X ∈ depl F) (hY : Y ∈ depl F) :
    (X ≤ Y ↔ A.omb X ⊆ A.omb Y) ∧ (X ≤ Y ↔ A.ombInt X ⊆ A.omb Y) ∧
      (X ≤ Y ↔ (A.ombInt X ∩ A.omb Y).Nonempty) := by
  have h1 : X ≤ Y → A.omb X ⊆ A.omb Y := fun h x hx => ⟨hx.1, A.ll_of_ll_of_le hx.2 h⟩
  have h3 : A.ombInt X ⊆ A.omb Y → (A.ombInt X ∩ A.omb Y).Nonempty := by
    intro h
    obtain ⟨x, hx⟩ := h8 X (mem_depl.1 hX).1
    exact ⟨x, hx, h hx⟩
  have h4 : (A.ombInt X ∩ A.omb Y).Nonempty → X ≤ Y := by
    rintro ⟨x, hxX, hxY⟩
    exact le_of_ombInt_inter_omb hX hY hxX hxY
  exact ⟨⟨h1, fun h => h4 (h3 (ombInt_subset_omb.trans h))⟩,
    ⟨fun h => ombInt_subset_omb.trans (h1 h), fun h => h4 (h3 h)⟩, ⟨fun h => h3
      (ombInt_subset_omb.trans (h1 h)), h4⟩⟩

theorem depl_subset_of_multomb_subset (h8 : A.At8) {F F₁ F₂ : 𝔉} (h₁ : F₁ ≤ F) (h₂ : F₂ ≤ F)
    (h : A.multomb F₁ ⊆ A.multomb F₂) : depl F₁ ⊆ depl F₂ := by
  intro X hX
  obtain ⟨Y, hY, hYX⟩ := h (Set.mem_image_of_mem A.omb hX)
  have hXF := depl_mono h₁ hX
  have hYF := depl_mono h₂ hY
  have hXY : X ≤ Y := ((le_iff_omb h8 hXF hYF).1).2 hYX.ge
  have hYX' : Y ≤ X := ((le_iff_omb h8 hYF hXF).1).2 hYX.le
  exact le_antisymm hXY hYX' ▸ hY

/-- Pages 45–46, (1.53), injectivity: `F' ↦ multomb F'` is injective on the sub-figures of `F`.
-/
@[montpellier "156-6, 46"]
theorem multomb_injOn (h8 : A.At8) {F F₁ F₂ : 𝔉} (h₁ : F₁ ≤ F) (h₂ : F₂ ≤ F)
    (h : A.multomb F₁ = A.multomb F₂) : F₁ = F₂ :=
  A.eq_of_depl_eq (Set.Subset.antisymm (depl_subset_of_multomb_subset h8 h₁ h₂ h.le)
    (depl_subset_of_multomb_subset h8 h₂ h₁ h.ge))

/-- Pages 45–46, (1.53), surjectivity: every sub-figure (closed sub-family) of `multomb F` is
the `multomb` of a sub-figure of `F`. -/
@[montpellier "156-6, 46"]
theorem exists_multomb_eq (h8 : A.At8) {F : 𝔉} {Ψ : Set (Set 𝔉)}
    (hΨ : SubFam Ψ (A.multomb F)) : ∃ F', F' ≤ F ∧ A.multomb F' = Ψ := by
  set D : Set 𝔉 := {X | X ∈ depl F ∧ A.omb X ∈ Ψ} with hD
  obtain ⟨s, hs⟩ := A.at1.2 D ⟨F, fun X hX => (mem_depl.1 hX.1).2⟩
  have hds : depl s = D := by
    rw [depl_of_isLUB hs]
    apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun X hX Z hZ => ?_
      have hZF : Z ∈ depl F :=
        mem_depl.2 ⟨(mem_depl.1 hZ).1, (mem_depl.1 hZ).2.trans (mem_depl.1 hX.1).2⟩
      refine ⟨hZF, hΨ.2 _ hX.2 _ (Set.mem_image_of_mem A.omb hZF) ?_⟩
      exact ((le_iff_omb h8 hZF hX.1).1).1 (mem_depl.1 hZ).2
    · intro X hX
      exact Set.mem_biUnion hX (mem_depl_self (mem_depl.1 hX.1).1)
  refine ⟨s, hs.2 fun X hX => (mem_depl.1 hX.1).2, ?_⟩
  rw [multomb, hds]
  apply Set.Subset.antisymm
  · rintro a ⟨X, hX, rfl⟩
    exact hX.2
  · intro a ha
    obtain ⟨X, hX, rfl⟩ := hΨ.1 ha
    exact ⟨X, ⟨hX, ha⟩, rfl⟩

end Page45

section Page59

variable {A}

/-- Page 59, Proposition (At 1 to At 3): `F ∥ G` iff every strate of `F` is disjoint from every
strate of `G`. -/
@[montpellier "156-6, 59"]
theorem disj_iff_strates (A : Atelier 𝔉) {F G : 𝔉} :
    Disj F G ↔ ∀ X ∈ depl F, ∀ Y ∈ depl G, Disj X Y := by
  constructor
  · rintro ⟨hc, hb⟩ X hX Y hY
    obtain ⟨H, hFH, hGH⟩ := le_of_compat hc
    exact ⟨compat_of_le ((mem_depl.1 hX).2.trans hFH) ((mem_depl.1 hY).2.trans hGH),
      fun K hKX hKY => hb K (hKX.trans (mem_depl.1 hX).2) (hKY.trans (mem_depl.1 hY).2)⟩
  · intro h
    refine ⟨A.at3 F G fun X hX Y hY => (h X hX Y hY).1, fun K hKF hKG => ?_⟩
    rw [A.isBot_iff_depl_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro Z hZ
    have := (h Z (depl_mono hKF hZ) Z (depl_mono hKG hZ)).2 Z le_rfl le_rfl
    exact not_isMult_of_isBot this (mem_depl.1 hZ).1

end Page59

section Page64

variable {A}

/-- Page 65, Lemme: if `F' ≪ F`, `X' ≤ F'`, `G ≤ F`, `Z ≪̊ X'` and `Z ≪ G`, then `X' ≪ G`. -/
@[montpellier "156-6, 65"]
theorem lemma65 {F F' G X' Z : 𝔉} (hF' : A.ll F' F) (hX' : X' ∈ depl F') (hG : G ≤ F)
    (hZ : IsMult Z) (hZX' : IntLl A.ll Z X') (hZG : A.ll Z G) : A.ll X' G := by
  have hX'm := (mem_depl.1 hX').1
  obtain ⟨X, hX⟩ := A.at5 X' F hX'm (A.ll_of_le_of_ll (mem_depl.1 hX').2 hF')
  have hXm := (mem_depl.1 hX.1.1).1
  have hZX : IntLl A.ll Z X := A.at7 Z X' X hZ hX'm hXm hZX' (intLl_of_isLeast hX)
  have hXl := A.isLeast_of_intLl hZ hX.1.1 hZX
  obtain ⟨Y, hY, hZY⟩ := (A.at4 G Z).1 hZG Z (mem_depl_self hZ)
  have hXY : X ≤ Y := hXl.2 ⟨depl_mono hG hY, hZY⟩
  exact A.ll_of_ll_of_le hX.1.2 (hXY.trans (mem_depl.1 hY).2)

/-- A restriction `F'|G` refines `G` (At 4). -/
theorem IsRestr.ll {F' G G' : 𝔉} (h : A.IsRestr F' G G') : A.ll G' G := by
  refine (A.at4 G G').2 fun X hX => ?_
  rw [h.2] at hX
  exact (A.at4 G X).1 hX.2 X (mem_depl_self (mem_depl.1 hX.1).1)

/-- Page 64, Proposition: for `F' ≪ F` and `G ≤ F`, the sub-figure `G'` of `F'` given by (1.60)
exists, refines `G`, and is the infimum of `F'` and `G` for `≪`. -/
@[montpellier "156-6, 64–65"]
theorem prop64 {F F' G : 𝔉} (hF' : A.ll F' F) (hG : G ≤ F) :
    ∃ G', A.IsRestr F' G G' ∧ A.ll G' F' ∧ A.ll G' G ∧
      ∀ H, A.ll H F' → A.ll H G → A.ll H G' := by
  set D : Set 𝔉 := {X | X ∈ depl F' ∧ A.ll X G} with hD
  obtain ⟨s, hs⟩ := A.at1.2 D ⟨F', fun X hX => (mem_depl.1 hX.1).2⟩
  have hds : depl s = D := by
    rw [depl_of_isLUB hs]
    apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun X hX Z hZ => ?_
      exact ⟨mem_depl.2 ⟨(mem_depl.1 hZ).1, (mem_depl.1 hZ).2.trans (mem_depl.1 hX.1).2⟩,
        A.ll_of_le_of_ll (mem_depl.1 hZ).2 hX.2⟩
    · intro X hX
      exact Set.mem_biUnion hX (mem_depl_self (mem_depl.1 hX.1).1)
  have hsF' : s ≤ F' := hs.2 fun X hX => (mem_depl.1 hX.1).2
  have hr : A.IsRestr F' G s := ⟨hsF', hds⟩
  refine ⟨s, hr, A.ll_of_le _ _ hsF', hr.ll, fun H hHF' hHG => ?_⟩
  refine (A.at4 s H).2 fun Z hZ => ?_
  have hZm := (mem_depl.1 hZ).1
  obtain ⟨X', hX'⟩ := A.at5 Z F' hZm (A.ll_of_le_of_ll (mem_depl.1 hZ).2 hHF')
  have hX'G : A.ll X' G := lemma65 hF' hX'.1.1 hG hZm (intLl_of_isLeast hX')
    (A.ll_of_le_of_ll (mem_depl.1 hZ).2 hHG)
  exact ⟨X', hds ▸ ⟨hX'.1.1, hX'G⟩, hX'.1.2⟩

/-- Page 66, Corollaire 1: if `F' ≤ F` (and `G ≤ F`), `F'|G = F' ∧ G`. -/
@[montpellier "156-6, 66"]
theorem restr_isGLB {F F' G G' : 𝔉} (hF' : F' ≤ F) (hG : G ≤ F) (h : A.IsRestr F' G G') :
    IsGLB {F', G} G' := by
  have hd : depl G' = depl F' ∩ depl G := by
    rw [h.2]
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hX, hXG⟩
      obtain ⟨Y, hY, hXY⟩ := (A.at4 G X).1 hXG X (mem_depl_self (mem_depl.1 hX).1)
      have hle : X ≤ Y := A.at6 X Y (mem_depl.1 hX).1 (mem_depl.1 hY).1
        (compat_of_le ((mem_depl.1 hX).2.trans hF') ((mem_depl.1 hY).2.trans hG)) hXY
      exact ⟨hX, depl_mono (mem_depl.1 hY).2 (mem_depl.2 ⟨(mem_depl.1 hX).1, hle⟩)⟩
    · rintro ⟨hX, hXG⟩
      exact ⟨hX, A.ll_of_le _ _ (mem_depl.1 hXG).2⟩
  refine ⟨fun K hK => ?_, fun K hK => ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hK
    rcases hK with rfl | rfl
    · exact h.1
    · rw [A.le_iff_depl_subset, hd]
      exact Set.inter_subset_right
  · rw [A.le_iff_depl_subset, hd]
    exact Set.subset_inter (A.le_iff_depl_subset.1 (hK (by simp)))
      (A.le_iff_depl_subset.1 (hK (by simp)))

/-- The map `φ` of page 66: for `X ≪ F` with `φ X` least in `F^X`, `X ≪ G ⟺ φ X ≤ G` for every
sub-figure `G` of `F`. -/
theorem ll_iff_least_le {F G X Y : 𝔉} (hX : IsMult X)
    (hY : IsLeast {Y | Y ∈ depl F ∧ A.ll X Y} Y) (hG : G ≤ F) : A.ll X G ↔ Y ≤ G := by
  constructor
  · intro hXG
    obtain ⟨V, hV, hXV⟩ := (A.at4 G X).1 hXG X (mem_depl_self hX)
    exact (hY.2 ⟨depl_mono hG hV, hXV⟩).trans (mem_depl.1 hV).2
  · exact fun h => A.ll_of_ll_of_le hY.1.2 h

theorem mem_depl_restr_iff {F F' G X : 𝔉} (hG : G ≤ F) (hX : X ∈ depl F')
    {Y : 𝔉} (hY : IsLeast {Y | Y ∈ depl F ∧ A.ll X Y} Y) : A.ll X G ↔ Y ∈ depl G := by
  rw [ll_iff_least_le (mem_depl.1 hX).1 hY hG, mem_depl]
  exact ⟨fun h => ⟨(mem_depl.1 hY.1.1).1, h⟩, fun h => h.2⟩

/-- Page 66, Corollaire 2, suprema: `G ↦ F'|G` commutes with the suprema of sub-figures of `F`.
-/
@[montpellier "156-6, 66"]
theorem restr_isLUB {F F' : 𝔉} (hF' : A.ll F' F) {S : Set 𝔉} {s : 𝔉} (hS : IsLUB S s)
    (hSF : ∀ G ∈ S, G ≤ F) {R : 𝔉 → 𝔉} (hR : ∀ G ∈ S, A.IsRestr F' G (R G)) {s' : 𝔉}
    (hs' : A.IsRestr F' s s') : IsLUB (R '' S) s' := by
  have hsF : s ≤ F := hS.2 hSF
  have hd : depl s' = ⋃ G ∈ S, depl (R G) := by
    rw [hs'.2]
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hX, hXs⟩
      obtain ⟨Y, hY⟩ := A.at5 X F (mem_depl.1 hX).1 (A.ll_of_le_of_ll (mem_depl.1 hX).2 hF')
      have hYs := (mem_depl_restr_iff hsF hX hY).1 hXs
      rw [depl_of_isLUB hS] at hYs
      simp only [Set.mem_iUnion, exists_prop] at hYs
      obtain ⟨G, hG, hYG⟩ := hYs
      refine ⟨G, hG, ?_⟩
      rw [(hR G hG).2]
      exact ⟨hX, (mem_depl_restr_iff (hSF G hG) hX hY).2 hYG⟩
    · rintro ⟨G, hG, hX⟩
      rw [(hR G hG).2] at hX
      exact ⟨hX.1, A.ll_of_ll_of_le hX.2 (hS.1 hG)⟩
  refine ⟨?_, fun U hU => ?_⟩
  · rintro _ ⟨G, hG, rfl⟩
    rw [A.le_iff_depl_subset, hd]
    exact Set.subset_biUnion_of_mem (u := fun G => depl (R G)) hG
  · rw [A.le_iff_depl_subset, hd]
    exact Set.iUnion₂_subset fun G hG =>
      A.le_iff_depl_subset.1 (hU (Set.mem_image_of_mem R hG))

/-- Page 66, Corollaire 2, infima: `G ↦ F'|G` commutes with the infima of non-empty families of
sub-figures of `F`. -/
@[montpellier "156-6, 66"]
theorem restr_isGLB_of_nonempty {F F' : 𝔉} (hF' : A.ll F' F) {S : Set 𝔉} (hne : S.Nonempty)
    {i : 𝔉} (hS : IsGLB S i) (hSF : ∀ G ∈ S, G ≤ F) {R : 𝔉 → 𝔉}
    (hR : ∀ G ∈ S, A.IsRestr F' G (R G)) {i' : 𝔉} (hi' : A.IsRestr F' i i') :
    IsGLB (R '' S) i' := by
  obtain ⟨G₀, hG₀⟩ := hne
  have hiF : i ≤ F := (hS.1 hG₀).trans (hSF G₀ hG₀)
  have hd : depl i' = {X | X ∈ depl F' ∧ ∀ G ∈ S, A.ll X G} := by
    rw [hi'.2]
    ext X
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hX
    obtain ⟨Y, hY⟩ := A.at5 X F (mem_depl.1 hX).1 (A.ll_of_le_of_ll (mem_depl.1 hX).2 hF')
    rw [mem_depl_restr_iff hiF hX hY, mem_depl_of_isGLB hS]
    constructor
    · rintro ⟨-, h⟩ G hG
      exact (mem_depl_restr_iff (hSF G hG) hX hY).2 (mem_depl.2 ⟨(mem_depl.1 hY.1.1).1, h G hG⟩)
    · intro h
      exact ⟨(mem_depl.1 hY.1.1).1, fun G hG =>
        (mem_depl.1 ((mem_depl_restr_iff (hSF G hG) hX hY).1 (h G hG))).2⟩
  refine ⟨?_, fun L hL => ?_⟩
  · rintro _ ⟨G, hG, rfl⟩
    rw [A.le_iff_depl_subset, hd, (hR G hG).2]
    exact fun X hX => ⟨hX.1, hX.2 G hG⟩
  · rw [A.le_iff_depl_subset, hd]
    intro X hX
    have hXR : ∀ G ∈ S, X ∈ depl (R G) := fun G hG =>
      A.le_iff_depl_subset.1 (hL (Set.mem_image_of_mem R hG)) hX
    refine ⟨?_, fun G hG => ?_⟩
    · have := hXR G₀ hG₀
      rw [(hR G₀ hG₀).2] at this
      exact this.1
    · have := hXR G hG
      rw [(hR G hG).2] at this
      exact this.2

/-- Pages 66–67, Corollaire 3: for `F' ≪ F = Sup Fᵢ`, with `F'ᵢ = F'|Fᵢ`: (i) `F'ᵢ ≪ Fᵢ`;
(ii) `F'ᵢ` and `F'ⱼ` induce the same refinement of `Fᵢ ∩ Fⱼ`; (iii) `F' = Sup F'ᵢ`. -/
@[montpellier "156-6, 66–67"]
theorem cor3_66 {F F' : 𝔉} (hF' : A.ll F' F) {S : Set 𝔉} (hS : IsLUB S F) {R : 𝔉 → 𝔉}
    (hR : ∀ G ∈ S, A.IsRestr F' G (R G)) :
    (∀ G ∈ S, A.ll (R G) G) ∧
    (∀ G₁ ∈ S, ∀ G₂ ∈ S, ∀ K K₁ K₂, IsGLB {G₁, G₂} K → A.IsRestr (R G₁) K K₁ →
      A.IsRestr (R G₂) K K₂ → K₁ = K₂) ∧
    IsLUB (R '' S) F' := by
  refine ⟨fun G hG => (hR G hG).ll, fun G₁ hG₁ G₂ hG₂ K K₁ K₂ hK hK₁ hK₂ => ?_, ?_⟩
  · have key : ∀ G ∈ S, K ≤ G → ∀ K', A.IsRestr (R G) K K' →
        depl K' = {X | X ∈ depl F' ∧ A.ll X K} := by
      intro G hG hKG K' hK'
      rw [hK'.2, (hR G hG).2]
      ext X
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, A.ll_of_ll_of_le h.2 hKG⟩, h.2⟩⟩
    refine A.eq_of_depl_eq ?_
    rw [key G₁ hG₁ (hK.1 (by simp)) K₁ hK₁, key G₂ hG₂ (hK.1 (by simp)) K₂ hK₂]
  · refine restr_isLUB hF' hS (fun G hG => hS.1 hG) hR ⟨le_rfl, ?_⟩
    ext X
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h, A.ll_of_le_of_ll (mem_depl.1 h).2 hF'⟩, fun h => h.1⟩

end Page64

section Page72

variable {A}

/-- Page 72, Corollaire 5 (At 8, At 9, At 10, by the page's first route): if `G` is a
sub-figure of `F` distinct from `F`, some lieu `x ≪ F` is disjoint from `G`. -/
@[montpellier "156-6, 72"]
theorem cor5_72 (h8 : A.At8) (h9 : A.At9) (h10 : A.At10) {F G : 𝔉} (hGF : G ≤ F) (hne : G ≠ F) :
    ∃ x, A.IsLieu x ∧ A.ll x F ∧ Disj x G := by
  obtain ⟨X, hXF, hXG⟩ : ∃ X ∈ depl F, X ∉ depl G := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hne (le_antisymm hGF (A.le_iff_depl_subset.2 h))
  have hXm := (mem_depl.1 hXF).1
  obtain ⟨x, hxl, hxX⟩ := h8 X hXm
  have hxm := A.isMult_of_isLieu hxl
  refine ⟨x, hxl, A.ll_of_ll_of_le hxX.1 (mem_depl.1 hXF).2, ?_⟩
  refine A.disj_iff_strates.2 fun X₁ hX₁ Y hY => ?_
  rw [A.depl_of_isLieu hxl, Set.mem_singleton_iff] at hX₁
  subst hX₁
  have hYm := (mem_depl.1 hY).1
  refine h9 X₁ Y hxm hYm fun x' hx' y hy => ?_
  have hx'x : x' = X₁ := A.eq_of_isLieu_of_ll hxl hx'.1 hx'.2
  subst hx'x
  have hym := A.isMult_of_isLieu hy.1
  have hYF : Y ∈ depl F := depl_mono hGF hY
  obtain ⟨Y₀, hY₀⟩ := A.at5 y F hym (A.ll_of_ll_of_le hy.2 (mem_depl.1 hYF).2)
  have hY₀Y : Y₀ ≤ Y := hY₀.2 ⟨hYF, hy.2⟩
  have hY₀m := (mem_depl.1 hY₀.1.1).1
  have hXY₀ : X ≠ Y₀ := by
    rintro rfl
    exact hXG (mem_depl.2 ⟨hXm, hY₀Y.trans (mem_depl.1 hY).2⟩)
  exact h10 X Y₀ hXm hY₀m hXY₀ (compat_of_le (mem_depl.1 hXF).2 (mem_depl.1 hY₀.1.1).2) x'
    ⟨hx'.1, hxX⟩ y ⟨hy.1, intLl_of_isLeast hY₀⟩

end Page72

section Page73

variable {A}

/-- Page 73, Proposition (?), the direct sense: if `F' ≬ G'`, then `F'|K ≬ G'|K` and
`F' ∨ G' ≪ F ∨ G`. The converse is not proved on the page (it became At 12). -/
@[montpellier "156-6, 73"]
theorem prop73_of_compat {F G F' G' K K₁ K₂ H H' : 𝔉} (hF' : A.ll F' F) (hG' : A.ll G' G)
    (hK₁ : A.IsRestr F' K K₁) (hK₂ : A.IsRestr G' K K₂) (hH : IsLUB {F, G} H)
    (hH' : IsLUB {F', G'} H') : Compat K₁ K₂ ∧ A.ll H' H := by
  refine ⟨compat_of_le (hK₁.1.trans (hH'.1 (by simp))) (hK₂.1.trans (hH'.1 (by simp))), ?_⟩
  refine (A.at4 H H').2 fun X hX => ?_
  rw [depl_of_isLUB hH', Set.biUnion_insert, Set.biUnion_singleton] at hX
  rcases hX with hX | hX
  · obtain ⟨Y, hY, hXY⟩ := (A.at4 F F').1 hF' X hX
    exact ⟨Y, depl_mono (hH.1 (by simp)) hY, hXY⟩
  · obtain ⟨Y, hY, hXY⟩ := (A.at4 G G').1 hG' X hX
    exact ⟨Y, depl_mono (hH.1 (by simp)) hY, hXY⟩

end Page73

end Atelier

end Grothendieck.Folder156_6
