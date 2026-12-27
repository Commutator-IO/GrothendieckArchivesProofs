/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_4Axioms
public import Mathlib.Data.Fin.VecNotation
import Grothendieck.Attr

/-!
# Folder 156-4, pages 32–63: the third start, the Corollaire of page 51, the order of figures

Folder 156-4 restarts its axioms several times. This file treats statements of the third start
(pages 32–44: a contrée `(𝓜, ≪, R, 𝔉)`, multistrates with a refinement order `≪`, a
compatibility `R`, and figures `𝔉 ⊂ 𝔓(𝓜)` with the axioms Fig 1–Fig 4, Cont 1–Cont 8), of the
fourth start (`Depart4`, page 51), and of the fifth start (`Depart5`, pages 52–63: the order `≤`
of figures, axioms C 1–C 3). The numbers
4.x are those of the inventory `docs/review/folder-156-inventory.md`.

## Main results

Third start (`Depart3`).

* 4.2, `Depart3.prop_p38`: `F` is a sub-figure of a figure `G` iff `F` refines `G` and is
  compatible with it (Proposition, page 38), by the page's argument (Cont 1 and Fig 2).
* 4.3, `Depart3.prop_p41`: the three conditions of the Proposition of page 41 are equivalent.
  a) ⇒ b) by the page's argument (`Depart3.prop_p41_ab`, with `F' ∪ F_X` where the page writes
  `F ∪ F_X`), b) ⇒ c), « tautologique » (`Depart3.prop_p41_bc`), and c) ⇒ a), the step the page
  marks « à vérifier » (`Depart3.prop_p41_ca`), under Cont 4 (page 35), Cont 6 (page 39), the
  Cont 7 that the page introduces for it, and the covering of the shadows by the open shadows,
  which follows from Cont′3 (`Depart3.coverOmb_of_cont3'`).
* 4.4, `Depart3.cor_p44`: the Corollaire of page 44 (the open shadow of an element of a
  refinement `F'` of `F` lies in the open shadow of a unique element of `F`), from Cont 8 through
  the Corollaire of page 43 (`Depart3.cor_p43`), with Cont 1, Cont′3 and Cont 4, as on the page.

Fourth start (`Depart4`).

* 4.7, `Depart4.not_cor_p51`: the Corollaire of page 51 (`G' = {X ∈ F' | X ≪ G}` is the infimum
  of `F'` and `G` for `≪`) is false. `Depart4.TwoCellsSets.contree` is a contrée of the fourth
  start — C 1 to C 7, C 4 in its corrected form — on six points `a < d < p, q`, `a < d' < x`,
  with `P_D = ↓d' ≼ D = ↓d` and `X = ↓x ≼ A = ↓p, B = ↓q, A ∪ B`; there `G = A ⊂ F = A ∪ B`,
  `F' = B`, `G' = D`, and `X` refines `B` and `A` but not `D`. The page's proof asserts
  `F̄' ∩ G̃ = Ḡ'`, the induced subdivision commuting with intersection; that is the step that
  fails. The same model, read in the fifth start, refutes Lemme 2 of page 78
  (`Folder156_4Rest.lean`).

Fifth start (`Depart5`).

* 4.10, `Depart5.not_prop_p61`: the Proposition of pages 59–61 (under C 1–C 3, with finite
  figures, a figure is the same thing as a finite closed part of `𝓜` formed of pairwise
  compatible multistrates) fails in the diamond `M₃`, which satisfies C 1–C 4: the closed part
  `{a, b}` is the set of strata of no figure. `Depart5.prop_p61_of_supPrime`: it holds when the
  multistrates are sup-prime (the reading's added hypothesis); with `strates_injective` and
  `Depart5.le_iff_strates_subset`, `F ↦ F̄` is then an order isomorphism onto those parts, and
  the compatibility of multistrates is reflexive, symmetric and inherited downwards
  (`Depart5.compat_hered`), conditions a), b) of page 60.
* 4.11, `Depart5.not_lemma_p61`, `Depart5.lemma_p61_of_supPrime`: the Lemme of pages 61–62
  (a connected sub-figure of `F' ⊔ F''`, `F'` and `F''` disjoint, lies in `F'` or in `F''`)
  fails in `M₃` (the atom `c` under `a ⊔ b`) and holds under sup-primeness, by the page's
  argument through Proposition 4.9, which needs it. The Proposition of pages 62–63 that
  follows (components of `F` and of the ordered set `F̄`) is in `Folder156_4Completions.lean`.
* 4.9, `Depart5.prop_p56_57_of_supPrime`: the Proposition of pages 56–57 under C 1, C 2 and
  sup-primeness, surjectivity and injectivity of `(F', G') ↦ F' ∪ G'`.

## Not formalised

4.1 (pages 5–6, the topological model; the page's induction on dimension stops).

## The two transcriptions

The second transcription (Book V) and ours agree on the statements used here. On page 41 both
read `F ∪ F_X` in the proof of a) ⇒ b), where `F' ∪ F_X` is meant. Page 39: ours reads Cont 6
« (F. cellulaire ?) », Book V « (Facultatif ?) »; the statement is the same. Page 43: Book V
reads « `Y' ≪ X` » in the definition of `R_{X'}`, as the facsimile has it, ours `Y' ≪ X'`,
which the diagram and the sequel (« raffinant `X'` ») need; `X'` is used.

## References

* A. Grothendieck, Folder 156-4, pp. 32–44, 52–63 (reading `transcripts/156-4/156-4.modern.tex`)
-/

@[expose] public section


namespace Grothendieck.Folder156_4

/-! ## The third start, pages 32–44 -/

namespace Depart3

variable {M : Type*} (raff : M → M → Prop) (R : M → M → Prop) (fig : Set (Set M))

/-- `X ≤ Y` (Cont 1, page 33): `X ≪ Y` and `X` compatible with `Y`. -/
def Le (X Y : M) : Prop := raff X Y ∧ R X Y

/-- **Fig 2** (page 33): two elements of a figure are compatible, and a figure is closed for
`≤`. -/
@[montpellier "156-4, 33"]
def Fig2 : Prop := ∀ F ∈ fig, (∀ X ∈ F, ∀ Y ∈ F, R X Y) ∧ ∀ X ∈ F, ∀ Y, Le raff R Y X → Y ∈ F

/-- **Fig 1** (page 33): `F_X = 𝓜_{≤X}` is a figure, the elementary figure of `X`. -/
@[montpellier "156-4, 33"]
def Fig1 : Prop := ∀ X, {Y | Le raff R Y X} ∈ fig

/-- **Fig 4** (page 34): two figures whose elements are pairwise compatible have a figure as
union. -/
@[montpellier "156-4, 34"]
def Fig4 : Prop := ∀ F ∈ fig, ∀ G ∈ fig, (∀ X ∈ F, ∀ Y ∈ G, R X Y) → F ∪ G ∈ fig

/-- `F` raffine `G` (page 38): every element of `F` refines an element of `G`. -/
def RaffF (F G : Set M) : Prop := ∀ X ∈ F, ∃ Y ∈ G, raff X Y

/-- Two figures are compatible when their elements are pairwise compatible (page 34). -/
def CompatF (F G : Set M) : Prop := ∀ X ∈ F, ∀ Y ∈ G, R X Y

/-- Two figures are disjoint (page 38): compatible, with empty intersection. -/
def DisjF (F G : Set M) : Prop := CompatF R F G ∧ F ∩ G = ∅

/-- `F'` is a subdivision of `F` (page 40): a figure refining `F`, maximal for `⊂` among the
figures refining `F`. -/
@[montpellier "156-4, 40"]
def IsSubdiv (F' F : Set M) : Prop :=
  F' ∈ fig ∧ RaffF raff F' F ∧ ∀ G ∈ fig, RaffF raff G F → F' ⊆ G → G = F'

/-- A lieu (page 35): an element of `𝓜` minimal for `≪`. -/
def IsLieu (x : M) : Prop := ∀ y, raff y x → y = x

/-- **Proposition** (page 38) (4.2): `F` is a sub-figure of the figure `G` iff `F` refines `G`
and is compatible with it. As on the page: `X ≪ Y` and `X` compatible with `Y` give `X ≤ Y`,
so `X ∈ G` by Fig 2. -/
@[montpellier "156-4, 38"]
theorem prop_p38 (hrefl : ∀ X, raff X X) (h2 : Fig2 raff R fig) {F G : Set M} (hG : G ∈ fig) :
    F ⊆ G ↔ RaffF raff F G ∧ CompatF R F G := by
  constructor
  · intro h
    exact ⟨fun X hX => ⟨X, h hX, hrefl X⟩, fun X hX Y hY => (h2 G hG).1 X (h hX) Y hY⟩
  · rintro ⟨hr, hc⟩ X hX
    obtain ⟨Y, hY, hXY⟩ := hr X hX
    exact (h2 G hG).2 Y hY X ⟨hXY, hc X hX Y hY⟩

/-- **Proposition** (page 41), a) ⇒ b) (4.3): if `F'` is a subdivision of `F`, no `X ∈ 𝓜`
refining `F` is disjoint from `F'`. As on the page: otherwise `F' ∪ F_X` (the page writes
`F ∪ F_X`) is a figure by Fig 4, refines `F`, and is strictly larger than `F'`. The relations `≪`
and `R` are reflexive (page 32). -/
@[montpellier "156-4, 41"]
theorem prop_p41_ab (hrefl : ∀ X, raff X X) (hR : ∀ X, R X X) (h1 : Fig1 raff R fig)
    (h4 : Fig4 R fig) {F F' : Set M}
    (hF' : IsSubdiv raff fig F' F) (X : M) (hXF : RaffF raff {Y | Le raff R Y X} F) :
    ¬ DisjF R {Y | Le raff R Y X} F' := by
  rintro ⟨hc, hdisj⟩
  have hU : F' ∪ {Y | Le raff R Y X} ∈ fig := by
    rw [Set.union_comm]
    exact h4 _ (h1 X) F' hF'.1 hc
  have hR' : RaffF raff (F' ∪ {Y | Le raff R Y X}) F := by
    rintro Y (hY | hY)
    · exact hF'.2.1 Y hY
    · obtain ⟨Z, hZ, hYZ⟩ := hXF Y hY
      exact ⟨Z, hZ, hYZ⟩
  have heq := hF'.2.2 _ hU hR' Set.subset_union_left
  have hX : X ∈ F' := heq ▸ Set.mem_union_right _ (show Le raff R X X from ⟨hrefl X, hR X⟩)
  exact (Set.eq_empty_iff_forall_notMem.1 hdisj) X ⟨⟨hrefl X, hR X⟩, hX⟩

/-- **Proposition** (page 41), b) ⇒ c) (« tautologique »): if no `X ∈ 𝓜` refining `F` is
disjoint from `F'`, no lieu `x` in the shadow of `F` is disjoint from `F'`. -/
@[montpellier "156-4, 41"]
theorem prop_p41_bc {F F' : Set M}
    (hb : ∀ X, RaffF raff {Y | Le raff R Y X} F → ¬ DisjF R {Y | Le raff R Y X} F') (x : M)
    (hx : IsLieu raff x) (hxF : ∃ Y ∈ F, raff x Y) : ¬ DisjF R {Y | Le raff R Y x} F' := by
  refine hb x fun y hy => ?_
  rw [hx y hy.1]
  exact hxF

/-! ### Pages 35–44: shadows, Cont 1, Cont′3, Cont 4, Cont 6 to Cont 8 -/

/-- `X < Y`: `X ≤ Y` and `X ≠ Y`. -/
def Lt (X Y : M) : Prop := Le raff R X Y ∧ X ≠ Y

/-- The shadow `𝓛_X` of `X` (page 35): the lieux `x ≪ X`. -/
def omb (X : M) : Set M := {x | IsLieu raff x ∧ raff x X}

/-- The open shadow `𝓛°_X = 𝓛_X ∖ ⋃_{Y < X} 𝓛_Y` (page 35). -/
def ombO (X : M) : Set M := {x | x ∈ omb raff X ∧ ∀ Y, Lt raff R Y X → x ∉ omb raff Y}

/-- Two multistrates are disjoint (page 38) when their elementary figures `F_X`, `F_Y` are:
compatible, with no common `Z ≤ X, Y`. -/
def DisjM (X Y : M) : Prop := DisjF R {Z | Le raff R Z X} {Z | Le raff R Z Y}

/-- **Cont 1** (page 33): `X ≤ Y` (`X ≪ Y` and `X` compatible with `Y`) is an order. -/
@[montpellier "156-4, 33"]
def Cont1 : Prop :=
  (∀ X, Le raff R X X) ∧ (∀ X Y Z, Le raff R X Y → Le raff R Y Z → Le raff R X Z) ∧
    ∀ X Y, Le raff R X Y → Le raff R Y X → X = Y

/-- **Cont′3** (page 35): for every `X`, `𝓜_{≤X}` is finite. -/
@[montpellier "156-4, 35"]
def Cont3' : Prop := ∀ X, {Y | Le raff R Y X}.Finite

/-- **Cont 4** (page 35): a) the open shadows are non-empty; b) those of two distinct compatible
multistrates are disjoint. -/
@[montpellier "156-4, 35"]
def Cont4 : Prop :=
  (∀ X, (ombO raff R X).Nonempty) ∧
    ∀ X Y, R X Y → X ≠ Y → ombO raff R X ∩ ombO raff R Y = ∅

/-- **Cont 6** (page 39): if `𝓛_X ∩ 𝓛_Y = ∅` and every lieu of `𝓛_X` is compatible with every
lieu of `𝓛_Y`, then `X` and `Y` are disjoint. -/
@[montpellier "156-4, 39"]
def Cont6 : Prop :=
  ∀ X Y, omb raff X ∩ omb raff Y = ∅ → (∀ x ∈ omb raff X, ∀ y ∈ omb raff Y, R x y) →
    DisjM raff R X Y

/-- **Cont 7** (page 41): if `X ≠ Y` are compatible, every lieu of `𝓛°_X` is disjoint from
every lieu of `𝓛°_Y`. -/
@[montpellier "156-4, 41"]
def Cont7 : Prop :=
  ∀ X Y, R X Y → X ≠ Y → ∀ x ∈ ombO raff R X, ∀ y ∈ ombO raff R Y, DisjM raff R x y

/-- **Cont 8** (page 43), « axiome du raffinement induit »: for `Y ≪ X` and `X' < X`, the
`Y' ≤ Y` refining `X'` form a figure `R_{X'}` (« le raffinement de `X'` induit par `Y` »), and
every common refinement `Z` of `Y` and `X'` refines one of them. The page writes « `Y' ≪ X` »
in the definition of `R_{X'}` (so Book V; ours reads `Y' ≪ X'`); the diagram (`Y' ≪ X'`) and the
sequel (« raffinant `X'` ») need `X'`, and with `X` every `Y' ≤ Y` would qualify. -/
@[montpellier "156-4, 43"]
def Cont8 : Prop :=
  ∀ X Y X', raff Y X → Lt raff R X' X →
    {Y' | Le raff R Y' Y ∧ raff Y' X'} ∈ fig ∧
      ∀ Z, raff Z Y → raff Z X' → ∃ Y', Le raff R Y' Y ∧ raff Y' X' ∧ raff Z Y'

/-- The open shadows of the `X' ≤ X` cover the shadow of `X` (pages 21 and 36, Scholie b)): every
lieu of `𝓛_X` is in some `𝓛°_{X'}`, `X' ≤ X`. The page takes it for granted; it follows from
Cont′3 (`coverOmb_of_cont3'`). -/
def CoverOmb : Prop := ∀ X, ∀ x ∈ omb raff X, ∃ X', Le raff R X' X ∧ x ∈ ombO raff R X'

section Axioms

variable {raff R fig}

/-- Under Cont 1 and Cont′3, a property holding at `X₀` holds at some `X ≤ X₀` minimal for it. -/
theorem exists_minimal_le (h1 : Cont1 raff R) (h3 : Cont3' raff R) (P : M → Prop) {X₀ : M}
    (hX₀ : P X₀) : ∃ X, Le raff R X X₀ ∧ P X ∧ ∀ Y, Lt raff R Y X → ¬ P Y := by
  classical
  suffices H : ∀ n, ∀ X₀, (h3 X₀).toFinset.card = n → P X₀ →
      ∃ X, Le raff R X X₀ ∧ P X ∧ ∀ Y, Lt raff R Y X → ¬ P Y from H _ X₀ rfl hX₀
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X₀ hn hX₀
    by_cases hmin : ∀ Y, Lt raff R Y X₀ → ¬ P Y
    · exact ⟨X₀, h1.1 X₀, hX₀, hmin⟩
    · push Not at hmin
      obtain ⟨Y, hY, hPY⟩ := hmin
      have hsub : {Z | Le raff R Z Y} ⊂ {Z | Le raff R Z X₀} :=
        ⟨fun Z hZ => h1.2.1 _ _ _ hZ hY.1, fun hs => hY.2 (h1.2.2 _ _ hY.1 (hs (h1.1 X₀)))⟩
      have hlt : (h3 Y).toFinset.card < n :=
        hn ▸ Finset.card_lt_card (Set.Finite.toFinset_ssubset_toFinset.2 hsub)
      obtain ⟨X, hXY, hPX, hm⟩ := ih _ hlt Y rfl hPY
      exact ⟨X, h1.2.1 _ _ _ hXY hY.1, hPX, hm⟩

/-- Cont′3 gives the covering of the shadows by the open shadows: for `x ∈ 𝓛_X`, a minimal
`X' ≤ X` with `x ∈ 𝓛_{X'}` has `x ∈ 𝓛°_{X'}` (page 21). -/
theorem coverOmb_of_cont3' (h1 : Cont1 raff R) (h3 : Cont3' raff R) : CoverOmb raff R := by
  intro X x hx
  obtain ⟨X', hX'X, hxX', hm⟩ := exists_minimal_le h1 h3 (fun Y => x ∈ omb raff Y) hx
  exact ⟨X', hX'X, hxX', hm⟩

/-- **Proposition** (page 41), c) ⇒ a) (4.3), the step the page marks « à vérifier »: under
Cont 4, Cont 6, Cont 7 and the covering of the shadows by the open shadows, a figure `F'`
refining `F` such that no lieu of the shadow of `F` is disjoint from `F'` is a subdivision of
`F`. As on the page: for `F' ⊊ G ≪ F`, `X ∈ G ∖ F'` and `x ∈ 𝓛°_X` (Cont 4 a)), `x` is in the
shadow of `F`; it is disjoint from `F'` by Cont 7 and Cont 6, as the modernised reading says
(`x ∉ 𝓛_Y` for `Y ∈ F'` by Cont 4 b) and the covering). `≪` is taken transitive (page 32). -/
@[montpellier "156-4, 41"]
theorem prop_p41_ca (h1 : Cont1 raff R) (htrans : ∀ X Y Z, raff X Y → raff Y Z → raff X Z)
    (h2 : Fig2 raff R fig) (h4 : Cont4 raff R) (h6 : Cont6 raff R) (h7 : Cont7 raff R)
    (hcov : CoverOmb raff R) {F F' : Set M} (hF' : F' ∈ fig) (hF'F : RaffF raff F' F)
    (hc : ∀ x, IsLieu raff x → (∃ Y ∈ F, raff x Y) → ¬ DisjF R {Y | Le raff R Y x} F') :
    IsSubdiv raff fig F' F := by
  refine ⟨hF', hF'F, fun G hG hGF hF'G => ?_⟩
  by_contra hne
  obtain ⟨X, hXG, hXF'⟩ : ∃ X ∈ G, X ∉ F' := by
    by_contra h
    push Not at h
    exact hne (Set.Subset.antisymm h hF'G)
  obtain ⟨x, hx⟩ := h4.1 X
  have hxl : IsLieu raff x := hx.1.1
  have hxX : raff x X := hx.1.2
  have hFx : ∀ a, Le raff R a x → a = x := fun a ha => hxl a ha.1
  have hnot : ∀ Y ∈ F', x ∉ omb raff Y := by
    intro Y hY hxY
    obtain ⟨Y', hY'Y, hxY'⟩ := hcov Y x hxY
    have hY'G : Y' ∈ G := (h2 G hG).2 Y (hF'G hY) Y' hY'Y
    by_cases e : X = Y'
    · exact hXF' ((h2 F' hF').2 Y hY X (e ▸ hY'Y))
    · have h0 := h4.2 X Y' ((h2 G hG).1 X hXG Y' hY'G) e
      exact (Set.eq_empty_iff_forall_notMem.1 h0) x ⟨hx, hxY'⟩
  have hR : ∀ Y ∈ F', R x Y := by
    intro Y hY
    have hd : DisjM raff R x Y := by
      refine h6 x Y (Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_) fun a ha y hy => ?_
      · have hzx : z = x := hxl z hz.1.2
        exact hnot Y hY (hzx ▸ hz.2)
      · have hax : a = x := hxl a ha.2
        obtain ⟨Y', hY'Y, hyY'⟩ := hcov Y y hy
        have hY'F' : Y' ∈ F' := (h2 F' hF').2 Y hY Y' hY'Y
        have hne' : X ≠ Y' := fun e => hXF' (e ▸ hY'F')
        have hd' := h7 X Y' ((h2 G hG).1 X hXG Y' (hF'G hY'F')) hne' x hx y hyY'
        exact hax ▸ hd'.1 x (h1.1 x) y (h1.1 y)
    exact hd.1 x (h1.1 x) Y (h1.1 Y)
  have hxF' : x ∉ F' := by
    intro hxF'
    have hle : Le raff R x X := ⟨hxX, (h2 G hG).1 x (hF'G hxF') X hXG⟩
    have hne' : x ≠ X := fun e => hXF' (e ▸ hxF')
    exact hx.2 x ⟨hle, hne'⟩ ⟨hxl, (h1.1 x).1⟩
  obtain ⟨Z, hZ, hXZ⟩ := hGF X hXG
  refine hc x hxl ⟨Z, hZ, htrans _ _ _ hxX hXZ⟩ ⟨fun a ha Y hY => ?_, ?_⟩
  · exact (hFx a ha) ▸ hR Y hY
  · refine Set.eq_empty_iff_forall_notMem.2 fun a ha => hxF' ?_
    exact hFx a ha.1 ▸ ha.2

/-- **Proposition** (page 41) (4.3): under Cont 1, Fig 1, Fig 2, Fig 4, Cont 4, Cont 6, Cont 7
and the covering of the shadows (here from Cont′3), for a figure `F'` refining `F`, the three
conditions a) `F'` is a subdivision of `F`, b) no `X` refining `F` is disjoint from `F'`, c) no
lieu of the shadow of `F` is disjoint from `F'`, are equivalent. -/
@[montpellier "156-4, 41"]
theorem prop_p41 (h1 : Cont1 raff R) (htrans : ∀ X Y Z, raff X Y → raff Y Z → raff X Z)
    (hf1 : Fig1 raff R fig) (h2 : Fig2 raff R fig) (hf4 : Fig4 R fig) (h3 : Cont3' raff R)
    (h4 : Cont4 raff R) (h6 : Cont6 raff R) (h7 : Cont7 raff R) {F F' : Set M}
    (hF' : F' ∈ fig) (hF'F : RaffF raff F' F) :
    (IsSubdiv raff fig F' F ↔
      ∀ X, RaffF raff {Y | Le raff R Y X} F → ¬ DisjF R {Y | Le raff R Y X} F') ∧
    ((∀ X, RaffF raff {Y | Le raff R Y X} F → ¬ DisjF R {Y | Le raff R Y X} F') ↔
      ∀ x, IsLieu raff x → (∃ Y ∈ F, raff x Y) → ¬ DisjF R {Y | Le raff R Y x} F') := by
  have ab : IsSubdiv raff fig F' F →
      ∀ X, RaffF raff {Y | Le raff R Y X} F → ¬ DisjF R {Y | Le raff R Y X} F' :=
    fun ha X hX => prop_p41_ab raff R fig (fun X => (h1.1 X).1) (fun X => (h1.1 X).2) hf1 hf4
      ha X hX
  have ca := prop_p41_ca h1 htrans h2 h4 h6 h7 (coverOmb_of_cont3' h1 h3) hF' hF'F
  exact ⟨⟨ab, fun hb => ca (prop_p41_bc raff R hb)⟩,
    ⟨fun hb => prop_p41_bc raff R hb, fun hc => ab (ca hc)⟩⟩

/-- **Corollaire** (page 43): under Cont 8, if `Y ≪ X` and no `X₁` has `Y ≪ X₁ < X`, then
`𝓛°_Y ⊂ 𝓛°_X`. As on the page: a lieu `x ∈ 𝓛°_Y` in `𝓛_{X'}`, `X' < X`, would refine a
`Y' ∈ R_{X'}` (Cont 8), so `Y' = Y` by the definition of `𝓛°_Y`, and `Y ≪ X' < X`. -/
@[montpellier "156-4, 43"]
theorem cor_p43 (htrans : ∀ X Y Z, raff X Y → raff Y Z → raff X Z) (h8 : Cont8 raff R fig)
    {X Y : M} (hYX : raff Y X) (hmin : ¬ ∃ X₁, raff Y X₁ ∧ Lt raff R X₁ X) :
    ombO raff R Y ⊆ ombO raff R X := by
  rintro x ⟨⟨hxl, hxY⟩, hxo⟩
  refine ⟨⟨hxl, htrans _ _ _ hxY hYX⟩, fun X' hX' hxX' => ?_⟩
  obtain ⟨Y', hY'Y, hY'X', hxY'⟩ := (h8 X Y X' hYX hX').2 x hxY hxX'.2
  by_cases e : Y' = Y
  · exact hmin ⟨X', e ▸ hY'X', hX'⟩
  · exact hxo Y' ⟨hY'Y, e⟩ ⟨hxl, hxY'⟩

/-- **Corollaire** (page 44) (4.4): if `F'` refines the figure `F`, the open shadow of every
element `Y` of `F'` is contained in the open shadow of a unique element of `F`. As on the page:
take for `X` a minimal element of `F` refined by `Y` (Cont′3) and apply the Corollaire of page 43;
uniqueness by Cont 4. -/
@[montpellier "156-4, 44"]
theorem cor_p44 (h1 : Cont1 raff R) (h3 : Cont3' raff R)
    (htrans : ∀ X Y Z, raff X Y → raff Y Z → raff X Z) (h2 : Fig2 raff R fig)
    (h4 : Cont4 raff R) (h8 : Cont8 raff R fig) {F F' : Set M} (hF : F ∈ fig)
    (hF'F : RaffF raff F' F) {Y : M} (hY : Y ∈ F') :
    ∃! X, X ∈ F ∧ ombO raff R Y ⊆ ombO raff R X := by
  obtain ⟨X₀, hX₀F, hYX₀⟩ := hF'F Y hY
  obtain ⟨X, -, ⟨hXF, hYX⟩, hm⟩ :=
    exists_minimal_le h1 h3 (fun X => X ∈ F ∧ raff Y X) ⟨hX₀F, hYX₀⟩
  have hsub : ombO raff R Y ⊆ ombO raff R X := cor_p43 htrans h8 hYX fun ⟨X₁, hYX₁, hX₁⟩ =>
    hm X₁ hX₁ ⟨(h2 F hF).2 X hXF X₁ hX₁.1, hYX₁⟩
  refine ⟨X, ⟨hXF, hsub⟩, fun X₁ hX₁ => ?_⟩
  by_contra e
  obtain ⟨y, hy⟩ := h4.1 Y
  have h0 := h4.2 X₁ X ((h2 F hF).1 X₁ hX₁.1 X hXF) e
  exact (Set.eq_empty_iff_forall_notMem.1 h0) y ⟨hX₁.2 hy, hsub hy⟩

end Axioms

end Depart3

/-! ## The fourth start, page 51: the Corollaire is false -/

namespace Depart4

/-- **Corollaire** (page 51), as stated (4.7): for `G ⊂ F` and `F' ≪ F`, the sub-figure
`G' = {X ∈ F' | X ≪ G}` of `F'` (Proposition of page 50) is the infimum of `F'` and `G` for
`≪`: every figure `Φ` refining `F'` and `G` refines `G'`. -/
@[montpellier "156-4, 51"]
def CorP51 {M : Type*} (fig : Set (Set M)) (Sd : Set M → Set M → Prop) : Prop :=
  ∀ F G F' Φ : Set M, F ∈ fig → G ∈ fig → G ⊆ F → F' ∈ fig → Raff Sd F' F → Φ ∈ fig →
    Raff Sd Φ F' → Raff Sd Φ G → Raff Sd Φ {X ∈ F' | RaffM fig Sd X G}

/-! The model of `Depart5.TwoCells` (file `Folder156_4Rest.lean`) as a contrée of the fourth
start: the points `0, …, 5` are `a, d, p, q, d', x`, ordered by `a < d < p, q` and
`a < d' < x`, and the eight figures are the closed parts `∅, {a}, D = ↓d, A = ↓p, B = ↓q,
A ∪ B, P_D = ↓d', X = ↓x`. -/

namespace TwoCellsSets

/-- The eight figures, by index. -/
def figIdx : Fin 8 → Finset (Fin 6) :=
  ![∅, {0}, {0, 1}, {0, 1, 2}, {0, 1, 3}, {0, 1, 2, 3}, {0, 4}, {0, 4, 5}]

/-- The figure of an index, as a part of the set of points. -/
def figOf (i : Fin 8) : Set (Fin 6) := (figIdx i : Set (Fin 6))

/-- The figures. -/
def fig : Set (Set (Fin 6)) := Set.range figOf

/-- The subdivision on indices: `P_D ≼ D` and `X ≼ A, B, A ∪ B`. -/
def sdI (i j : Fin 8) : Prop := i = j ∨ (i = 6 ∧ j = 2) ∨ (i = 7 ∧ (j = 3 ∨ j = 4 ∨ j = 5))

instance : DecidableRel sdI := fun i j => by unfold sdI; infer_instance

/-- The subdivision on figures. -/
def Sd (S T : Set (Fin 6)) : Prop := ∃ i j, sdI i j ∧ S = figOf i ∧ T = figOf j

/-- The elementary figure of each point, by index. -/
def elem : Fin 6 → Fin 8 := ![1, 2, 3, 4, 6, 7]

theorem figOf_inj {i j : Fin 8} : figOf i = figOf j ↔ i = j := by
  rw [figOf, figOf, Finset.coe_inj]
  revert i j
  decide +kernel

theorem figOf_subset {i j : Fin 8} : figOf i ⊆ figOf j ↔ figIdx i ⊆ figIdx j :=
  Finset.coe_subset

theorem sd_right {S : Set (Fin 6)} {j : Fin 8} : Sd S (figOf j) ↔ ∃ i, sdI i j ∧ S = figOf i :=
  ⟨fun ⟨i, _, h, hS, hj⟩ => ⟨i, figOf_inj.1 hj ▸ h, hS⟩, fun ⟨i, h, hS⟩ => ⟨i, j, h, hS, rfl⟩⟩

theorem sd_figOf {i j : Fin 8} : Sd (figOf i) (figOf j) ↔ sdI i j := by
  rw [sd_right]
  exact ⟨fun ⟨i', h, hi⟩ => figOf_inj.1 hi ▸ h, fun h => ⟨i, h, rfl⟩⟩

theorem isElem_iff (X : Fin 6) (E : Set (Fin 6)) : IsElem fig X E ↔ E = figOf (elem X) := by
  have hmin : ∀ (X : Fin 6) (j : Fin 8), X ∈ figIdx j → figIdx (elem X) ⊆ figIdx j := by
    decide +kernel
  have hmem : ∀ X : Fin 6, X ∈ figIdx (elem X) := by decide +kernel
  constructor
  · rintro ⟨⟨i, rfl⟩, hX, h⟩
    refine Set.Subset.antisymm (h _ ⟨elem X, rfl⟩ (hmem X)) ?_
    exact figOf_subset.2 (hmin X i hX)
  · rintro rfl
    refine ⟨⟨elem X, rfl⟩, hmem X, ?_⟩
    rintro G ⟨j, rfl⟩ hX
    exact figOf_subset.2 (hmin X j hX)

theorem le_iff (Y X : Fin 6) : Le fig Y X ↔ Y ∈ figIdx (elem X) :=
  ⟨fun ⟨_, hE, hY⟩ => by rw [isElem_iff] at hE; subst hE; exact hY,
    fun h => ⟨_, (isElem_iff X _).2 rfl, h⟩⟩

theorem mem_fig_coe (s : Finset (Fin 6)) : (s : Set (Fin 6)) ∈ fig ↔ ∃ k, figIdx k = s := by
  simp only [fig, Set.mem_range, figOf, Finset.coe_inj]

theorem compat_iff (i j : Fin 8) :
    Compat fig (figOf i) (figOf j) ↔ ∃ k, figIdx k = figIdx i ∪ figIdx j := by
  rw [Compat, figOf, figOf, ← Finset.coe_union, mem_fig_coe]

theorem compatM_iff (X Y : Fin 6) :
    CompatM fig X Y ↔ ∃ k, figIdx k = figIdx (elem X) ∪ figIdx (elem Y) := by
  rw [← compat_iff]
  constructor
  · rintro ⟨E, E', hE, hE', h⟩
    rw [isElem_iff] at hE hE'
    exact hE ▸ hE' ▸ h
  · exact fun h => ⟨_, _, (isElem_iff X _).2 rfl, (isElem_iff Y _).2 rfl, h⟩

theorem raff_iff (i j : Fin 8) :
    Raff Sd (figOf i) (figOf j) ↔ ∃ k, sdI k j ∧ figIdx i ⊆ figIdx k := by
  constructor
  · rintro ⟨F', hF', h⟩
    obtain ⟨k, hk, rfl⟩ := sd_right.1 hF'
    exact ⟨k, hk, figOf_subset.1 h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨figOf k, sd_figOf.2 hk, figOf_subset.2 h⟩

theorem raffM_iff (X : Fin 6) (j : Fin 8) :
    RaffM fig Sd X (figOf j) ↔ ∃ k, sdI k j ∧ figIdx (elem X) ⊆ figIdx k := by
  rw [← raff_iff]
  constructor
  · rintro ⟨E, hE, h⟩
    rw [isElem_iff] at hE
    exact hE ▸ h
  · exact fun h => ⟨_, (isElem_iff X _).2 rfl, h⟩

theorem onFig : OnFig fig Sd := fun _ _ ⟨i, j, _, hi, hj⟩ => ⟨⟨i, hi.symm⟩, ⟨j, hj.symm⟩⟩

theorem c1 : C1 fig := by
  refine ⟨fun X => ⟨_, (isElem_iff X _).2 rfl⟩, fun X Y E hX hY => ?_⟩
  rw [isElem_iff] at hX hY
  have := figOf_inj.1 (hX.symm.trans hY)
  clear hX hY
  revert this
  revert X Y
  decide +kernel

theorem c2 : C2 fig := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [compat_iff]
  simp only [compatM_iff, figOf, Finset.mem_coe]
  revert i j
  decide +kernel

theorem c3 : C3 fig := by
  rintro _ ⟨i, rfl⟩ F' hF' hcl
  obtain ⟨s, rfl⟩ : ∃ s : Finset (Fin 6), (s : Set (Fin 6)) = F' :=
    ⟨F'.toFinite.toFinset, by simp⟩
  rw [mem_fig_coe]
  have hs : s ⊆ figIdx i := Finset.coe_subset.1 hF'
  have hc : ∀ X ∈ s, ∀ Y, Y ∈ figIdx (elem X) → Y ∈ s :=
    fun X hX Y hY => hcl X hX Y ((le_iff Y X).2 hY)
  clear hF' hcl
  revert hs hc
  revert i s
  decide +kernel

theorem c4 : C4 fig Sd := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hji G' hG'
  obtain ⟨l, hl, rfl⟩ := sd_right.1 hG'
  have hji' := figOf_subset.1 hji
  have key : ∀ i j l : Fin 8, figIdx j ⊆ figIdx i → sdI l j →
      (∃ k, sdI k i ∧ figIdx l ⊆ figIdx k) ∧ figIdx l ∩ figIdx i ⊆ figIdx j := by
    decide +kernel
  obtain ⟨⟨k, hk, hlk⟩, h⟩ := key i j l hji' hl
  refine ⟨⟨figOf k, sd_figOf.2 hk, figOf_subset.2 hlk⟩, ?_⟩
  rw [figOf, figOf, figOf, ← Finset.coe_inter]
  exact Finset.coe_subset.2 h

theorem disj_iff (i j : Fin 8) :
    Disj fig (figOf i) (figOf j) ↔ (∃ k, figIdx k = figIdx i ∪ figIdx j) ∧
      figIdx i ∩ figIdx j = ∅ := by
  rw [Disj, compat_iff, figOf, figOf, ← Finset.coe_inter, Finset.coe_eq_empty]

theorem c5 : C5 fig Sd := by
  rintro F' F ⟨i, j, h, rfl, rfl⟩ _ ⟨k, rfl⟩
  rw [disj_iff, disj_iff]
  revert h
  revert i j k
  decide +kernel

/-- The induced subdivision of `C 6`, computed. -/
theorem c6_idx : ∀ i j k : Fin 8, sdI i j → figIdx k ⊆ figIdx j →
    (∃ l, (sdI l k ∧ figIdx l ⊆ figIdx i) ∧ ∀ l', sdI l' k → figIdx l' ⊆ figIdx i → l' = l) ∧
      ∀ l, sdI l k → figIdx l ⊆ figIdx i →
        figIdx l = (figIdx i).filter fun X => ∃ m, sdI m k ∧ figIdx (elem X) ⊆ figIdx m := by
  decide +kernel

theorem c6 : C6 fig Sd := by
  rintro F' F G ⟨i, j, h, rfl, rfl⟩ ⟨k, rfl⟩ hkj
  obtain ⟨⟨l, ⟨hl, hli⟩, hu⟩, hset⟩ := c6_idx i j k h (figOf_subset.1 hkj)
  refine ⟨⟨figOf l, ⟨sd_figOf.2 hl, figOf_subset.2 hli⟩, ?_⟩, ?_⟩
  · rintro G' ⟨hG', hG'i⟩
    obtain ⟨l', hl', rfl⟩ := sd_right.1 hG'
    rw [hu l' hl' (figOf_subset.1 hG'i)]
  · intro G' hG' hG'i
    obtain ⟨l', hl', rfl⟩ := sd_right.1 hG'
    have := hset l' hl' (figOf_subset.1 hG'i)
    ext X
    rw [Set.mem_sep_iff, raffM_iff]
    simp only [figOf, Finset.mem_coe]
    rw [this, Finset.mem_filter]

/-- The other subdivision, where there is one. -/
def altI : Fin 8 → Fin 8 := ![0, 1, 6, 7, 7, 7, 6, 7]

/-- A choice of subdivisions: `altI` on `u`, the identity elsewhere. -/
def gI (u : Finset (Fin 8)) (j : Fin 8) : Fin 8 := if j ∈ u then altI j else j

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
theorem c7_idx : ∀ i : Fin 8, ∀ t : Finset (Fin 8), t.biUnion figIdx = figIdx i →
    ∀ u ∈ ({2, 3, 4, 5} : Finset (Fin 8)).powerset,
      (∀ j ∈ t, ∀ j' ∈ t, ∀ l m : Fin 8, sdI l m → figIdx m = figIdx j ∩ figIdx j' →
        (figIdx l ⊆ figIdx (gI u j) ↔ figIdx l ⊆ figIdx (gI u j'))) →
      ∃ k, (sdI k i ∧ ∀ j ∈ t, figIdx (gI u j) ⊆ figIdx k) ∧
        ∀ k', sdI k' i → (∀ j ∈ t, figIdx (gI u j) ⊆ figIdx k') → k' = k := by
  decide +kernel

theorem c7 : C7 fig Sd := by
  classical
  rintro _ ⟨i, rfl⟩ S sub hSfig hU hsub hag
  obtain ⟨t, rfl⟩ : ∃ t : Finset (Fin 8), figOf '' (t : Set (Fin 8)) = S := by
    refine ⟨(Set.toFinite (figOf ⁻¹' S)).toFinset, ?_⟩
    ext H
    simp only [Set.Finite.coe_toFinset, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hH
      obtain ⟨j, rfl⟩ := hSfig hH
      exact ⟨j, hH, rfl⟩
  let u : Finset (Fin 8) :=
    ({2, 3, 4, 5} : Finset (Fin 8)).filter fun j => sub (figOf j) ≠ figOf j
  have halt : ∀ l j : Fin 8, sdI l j → l = j ∨ l = altI j := by decide +kernel
  have halt' : ∀ j : Fin 8, j ∉ ({2, 3, 4, 5} : Finset (Fin 8)) → altI j = j := by decide +kernel
  have hg : ∀ j ∈ t, sub (figOf j) = figOf (gI u j) := by
    intro j hj
    obtain ⟨l, hl, hsl⟩ := sd_right.1 (hsub _ ⟨j, hj, rfl⟩)
    unfold gI
    split_ifs with hu
    · rcases halt l j hl with rfl | rfl
      · exact absurd hsl (Finset.mem_filter.1 hu).2
      · exact hsl
    · by_cases h2 : sub (figOf j) = figOf j
      · exact h2
      · rcases halt l j hl with rfl | rfl
        · exact absurd hsl h2
        · rw [hsl, halt' j fun hm => hu (Finset.mem_filter.2 ⟨hm, h2⟩)]
  have hU' : t.biUnion figIdx = figIdx i := by
    rw [← Finset.coe_inj, Finset.coe_biUnion]
    rw [Set.sUnion_image] at hU
    exact hU
  obtain ⟨k, ⟨hk, hkt⟩, hku⟩ := c7_idx i t hU' u
    (Finset.mem_powerset.2 (Finset.filter_subset _ _))
    (fun j hj j' hj' l m hlm hm => by
      have := hag _ ⟨j, hj, rfl⟩ _ ⟨j', hj', rfl⟩ (figOf l)
        ⟨l, m, hlm, rfl, by rw [figOf, figOf, figOf, ← Finset.coe_inter, hm]⟩
      rw [hg j hj, hg j' hj', figOf_subset, figOf_subset] at this
      exact this)
  refine ⟨figOf k, ⟨sd_figOf.2 hk, ?_⟩, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    rw [hg j hj]
    exact figOf_subset.2 (hkt j hj)
  · rintro F' ⟨hF', hsubF'⟩
    obtain ⟨k', hk', rfl⟩ := sd_right.1 hF'
    rw [hku k' hk' fun j hj => by
      have := hsubF' _ ⟨j, hj, rfl⟩
      rw [hg j hj] at this
      exact figOf_subset.1 this]

/-- The model as a contrée of the fourth start. -/
def contree : Contree (Fin 6) where
  fig := fig
  Sd := Sd
  onFig := onFig
  c1 := c1
  c2 := c2
  c3 := c3
  c4 := c4
  c5 := c5
  c6 := c6
  c7 := c7

end TwoCellsSets

open TwoCellsSets in
/-- **The Corollaire of page 51 is false** (4.7): in `TwoCellsSets`, a contrée of the fourth
start, take `F = A ∪ B`, its sub-figure `G = A`, and `F' = B ≪ F`. Then
`G' = {X ∈ B | X ≪ A} = D`, and `X = ↓x` refines `B` and `A` (`X ≼ A`, `X ≼ B`) but not `D`.
The page's proof asserts `F̄' ∩ G̃ = Ḡ'` without argument; that is the step that fails. -/
@[montpellier "156-4, 51"]
theorem not_cor_p51 : ¬ CorP51 fig Sd := by
  intro h
  have hG' : {X ∈ figOf 4 | RaffM fig Sd X (figOf 3)} = figOf 2 := by
    ext X
    rw [Set.mem_sep_iff, raffM_iff]
    simp only [figOf, Finset.mem_coe]
    revert X
    decide +kernel
  have := h (figOf 5) (figOf 3) (figOf 4) (figOf 7) ⟨5, rfl⟩ ⟨3, rfl⟩
    (figOf_subset.2 (by decide +kernel)) ⟨4, rfl⟩ ((raff_iff _ _).2 (by decide +kernel)) ⟨7, rfl⟩
    ((raff_iff _ _).2 (by decide +kernel)) ((raff_iff _ _).2 (by decide +kernel))
  rw [hG', raff_iff] at this
  revert this
  decide +kernel

end Depart4

/-! ## The fifth start, pages 59–63 -/

namespace Depart5

section Order

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- **Proposition** (pages 59–61), as stated (4.10), the surjective half: under C 1–C 3, a finite
closed part of `𝓜` formed of pairwise compatible multistrates is the set of strata of a figure.
-/
@[montpellier "156-4, 59–61"]
def PropP61 (𝔉 : Type*) [PartialOrder 𝔉] : Prop :=
  ∀ A : Set 𝔉, (∀ X ∈ A, Irred X) → A.Finite → (∀ X ∈ A, ∀ Y, Irred Y → Y ≤ X → Y ∈ A) →
    (∀ X ∈ A, ∀ Y ∈ A, Compat X Y) → ∃ F, strates F = A

/-- Under C 2, `F ≤ G` iff `F̄ ⊂ Ḡ`: `F ↦ F̄` is an order embedding. -/
@[montpellier "156-4, 59–61"]
theorem le_iff_strates_subset (h2 : C2 𝔉) {F G : 𝔉} : F ≤ G ↔ strates F ⊆ strates G :=
  ⟨fun h _ hX => ⟨hX.1, hX.2.trans h⟩, fun h => (h2 F).2 fun _ hX => (h hX).2⟩

/-- Compatibility is inherited downwards (condition b) of page 60). -/
@[montpellier "156-4, 60"]
theorem compat_hered {X Y X' Y' : 𝔉} (h : Compat X Y) (hX : X' ≤ X) (hY : Y' ≤ Y) :
    Compat X' Y' := by
  obtain ⟨c, hXc, hYc⟩ := compat_iff.1 h
  exact compat_iff.2 ⟨c, hX.trans hXc, hY.trans hYc⟩

/-- Under C 1, C 3 and sup-primeness, a finite family of pairwise compatible multistrates is
bounded above. -/
theorem bddAbove_of_compat (h1 : C1 𝔉) (h3 : C3 𝔉) (hp : SupPrime 𝔉) {A : Set 𝔉}
    (hA : A.Finite) (hc : ∀ X ∈ A, ∀ Y ∈ A, Compat X Y) : BddAbove A := by
  have key : ∀ B ⊆ A, B.Finite → BddAbove B := by
    intro B hBA hB
    induction B, hB using Set.Finite.induction_on with
    | empty => exact ⟨Classical.choice h1.1, fun _ h => h.elim⟩
    | @insert X B hXB hB ih =>
      obtain ⟨L, hL⟩ := h1.2 B (ih fun _ h => hBA (Set.mem_insert_of_mem _ h))
      have hXL : Compat L X := h3 L X fun Y hY Z hZ => by
        obtain ⟨G, hG, hYG⟩ := hp B L hL Y hY
        exact compat_hered (hc G (hBA (Set.mem_insert_of_mem _ hG)) X
          (hBA (Set.mem_insert _ _))) hYG hZ.2
      obtain ⟨c, hLc, hXc⟩ := compat_iff.1 hXL
      refine ⟨c, ?_⟩
      rintro Y (rfl | hY)
      · exact hXc
      · exact (hL.1 hY).trans hLc
  exact key A le_rfl hA

/-- **Proposition** (pages 59–61) under sup-primeness: a finite closed part of `𝓜` formed of
pairwise compatible multistrates is the set of strata of a figure. -/
theorem prop_p61_of_supPrime (h1 : C1 𝔉) (h3 : C3 𝔉) (hp : SupPrime 𝔉) : PropP61 𝔉 := by
  intro A hirr hfin hcl hc
  obtain ⟨b, hb⟩ := bddAbove_of_compat h1 h3 hp hfin hc
  obtain ⟨F, -, hF⟩ := prop_p56_a_of_supPrime h1 hp b A (fun X hX => ⟨hirr X hX, hb hX⟩)
    fun X hX Y hY hYX => hcl X hX Y hY hYX
  exact ⟨F, hF⟩

end Order

open DiamondM3 in
/-- **The Proposition of pages 59–61 fails in `M₃`** (4.10): `{a, b}` is a finite closed part of
pairwise compatible multistrates, and the set of strata of no figure. -/
@[montpellier "156-4, 59–61"]
theorem not_prop_p61 : ¬ PropP61 DiamondM3 := by
  intro h
  obtain ⟨F, hF⟩ := h {a, b} (by rintro X (rfl | rfl) <;> rw [irred_iff] <;> decide)
    (Set.toFinite _)
    (by
      rintro X (rfl | rfl) Y hY hYX <;> rw [irred_iff] at hY <;> revert hY hYX <;>
        revert Y <;> decide)
    (fun X _ Y _ => compat X Y)
  have h1 := congrArg (a ∈ ·) hF
  have h2 := congrArg (b ∈ ·) hF
  have h3 := congrArg (c ∈ ·) hF
  simp only [mem_strates, Set.mem_insert_iff, Set.mem_singleton_iff, eq_iff_iff] at h1 h2 h3
  clear hF
  revert h1 h2 h3
  revert F
  decide

section Connexe

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- **Proposition** (pages 56–57) (4.9) **under sup-primeness**: for disjoint `F`, `G`,
`(F', G') ↦ F' ∪ G'` is a bijection `𝔉_{≤F} × 𝔉_{≤G} → 𝔉_{≤F ∪ G}`. Surjectivity
(`PropP56b`): `H' ≤ F ∪ G` is the supremum of `H' ∧ F` and `H' ∧ G`, since a stratum of `H'` lies
under `F` or `G` (sup-primeness). Injectivity: `F'` is recovered as `(F' ∪ G') ∧ F`, since a
stratum of `F' ∪ G'` under `F` lies under `F'` or under `G'`, and in the second case under both
`F` and `G`, hence is the empty figure. The page's argument; false without sup-primeness
(`not_prop_p56_57`). The decomposition is the step of the Lemme of pages 61–62
(`lemma_p61_of_supPrime`). -/
theorem prop_p56_57_of_supPrime (h1 : C1 𝔉) (h2 : C2 𝔉) (hp : SupPrime 𝔉) :
    PropP56b 𝔉 ∧ ∀ F G F' G' H' : 𝔉, Disj F G → F' ≤ F → G' ≤ G → IsLUB {F', G'} H' →
      IsGLB {H', F} F' ∧ IsGLB {H', G} G' := by
  refine ⟨fun F G H hd hH H' hH'H => ?_, fun F G F' G' H' hd hF' hG' hH' => ?_⟩
  · obtain ⟨F', hF', -⟩ := prop_p56_b h1 (S := {H', F}) ⟨H', Set.mem_insert _ _⟩
    obtain ⟨G', hG', -⟩ := prop_p56_b h1 (S := {H', G}) ⟨H', Set.mem_insert _ _⟩
    refine ⟨F', hF'.1 (Set.mem_insert_of_mem _ rfl), G', hG'.1 (Set.mem_insert_of_mem _ rfl),
      ⟨by rintro _ (rfl | rfl); exacts [hF'.1 (Set.mem_insert _ _), hG'.1 (Set.mem_insert _ _)],
        fun b hb => (h2 H').2 fun X hX => ?_⟩⟩
    obtain ⟨K, hK, hXK⟩ := hp _ H hH X ⟨hX.1, hX.2.trans hH'H⟩
    rcases hK with rfl | rfl
    · exact (hF'.2 (by rintro _ (rfl | rfl); exacts [hX.2, hXK])).trans (hb (Set.mem_insert _ _))
    · exact (hG'.2 (by rintro _ (rfl | rfl); exacts [hX.2, hXK])).trans
        (hb (Set.mem_insert_of_mem _ rfl))
  · have side : ∀ {P Q P' Q' : 𝔉}, Disj P Q → P' ≤ P → Q' ≤ Q → IsLUB {P', Q'} H' →
        IsGLB {H', P} P' := by
      intro P Q P' Q' hd hP' hQ' hH'
      refine ⟨by rintro _ (rfl | rfl); exacts [hH'.1 (Set.mem_insert _ _), hP'], fun K hK => ?_⟩
      have hKH : K ≤ H' := hK (Set.mem_insert _ _)
      have hKP : K ≤ P := hK (Set.mem_insert_of_mem _ rfl)
      refine (h2 K).2 fun X hX => ?_
      obtain ⟨L, hL, hXL⟩ := hp _ H' hH' X ⟨hX.1, hX.2.trans hKH⟩
      rcases hL with rfl | rfl
      · exact hXL
      · exact hd.2 X (hX.2.trans hKP) (hXL.trans hQ') _
    refine ⟨side hd hF' hG' hH', side ⟨?_, fun H hG hF K => hd.2 H hF hG K⟩ hG' hF' ?_⟩
    · change BddAbove ({G, F} : Set 𝔉)
      rw [Set.pair_comm]
      exact hd.1
    · rwa [Set.pair_comm]

/-- A figure is connected (page 61) if it is the union of two disjoint figures only trivially. -/
@[montpellier "156-4, 61"]
def Connexe (F : 𝔉) : Prop := ∀ F' F'', Disj F' F'' → IsLUB {F', F''} F → F' = F ∨ F'' = F

/-- **Lemme** (pages 61–62), as stated (4.11): if `F = F' ⊔ F''` with `F'`, `F''` disjoint, a
connected sub-figure of `F` lies in `F'` or in `F''`. -/
@[montpellier "156-4, 61–62"]
def LemmaP61 (𝔉 : Type*) [PartialOrder 𝔉] : Prop :=
  ∀ F F' F'' G : 𝔉, Disj F' F'' → IsLUB {F', F''} F → G ≤ F → Connexe G → G ≤ F' ∨ G ≤ F''

/-- **Lemme** (pages 61–62) under sup-primeness, by the page's argument: `G = G' ⊔ G''` with
`G' = G ∧ F'`, `G'' = G ∧ F''` disjoint (the Proposition of page 57, which needs
sup-primeness), so `G = G'` or `G = G''`. -/
theorem lemma_p61_of_supPrime (h1 : C1 𝔉) (h2 : C2 𝔉) (hp : SupPrime 𝔉) : LemmaP61 𝔉 := by
  intro F F' F'' G hd hF hGF hG
  obtain ⟨G', hG', -⟩ := prop_p56_b h1 (S := {G, F'}) ⟨G, Set.mem_insert _ _⟩
  obtain ⟨G'', hG'', -⟩ := prop_p56_b h1 (S := {G, F''}) ⟨G, Set.mem_insert _ _⟩
  have hG'G : G' ≤ G := hG'.1 (Set.mem_insert _ _)
  have hG''G : G'' ≤ G := hG''.1 (Set.mem_insert _ _)
  have hlub : IsLUB {G', G''} G := by
    refine ⟨by rintro _ (rfl | rfl); exacts [hG'G, hG''G], fun b hb => (h2 G).2 fun X hX => ?_⟩
    obtain ⟨H, hH, hXH⟩ := hp _ F hF X ⟨hX.1, hX.2.trans hGF⟩
    rcases hH with rfl | rfl
    · exact (hG'.2 (by rintro _ (rfl | rfl); exacts [hX.2, hXH])).trans
        (hb (Set.mem_insert _ _))
    · exact (hG''.2 (by rintro _ (rfl | rfl); exacts [hX.2, hXH])).trans
        (hb (Set.mem_insert_of_mem _ rfl))
  have hdisj : Disj G' G'' := by
    refine ⟨compat_iff.2 ⟨G, hG'G, hG''G⟩, fun H hH1 hH2 K => hd.2 H ?_ ?_ K⟩
    · exact hH1.trans (hG'.1 (Set.mem_insert_of_mem _ rfl))
    · exact hH2.trans (hG''.1 (Set.mem_insert_of_mem _ rfl))
  rcases hG G' G'' hdisj hlub with h | h
  · exact Or.inl (h ▸ hG'.1 (Set.mem_insert_of_mem _ rfl))
  · exact Or.inr (h ▸ hG''.1 (Set.mem_insert_of_mem _ rfl))

end Connexe

open DiamondM3 in
/-- **The Lemme of pages 61–62 fails in `M₃`** (4.11): `a` and `b` are disjoint with supremum
`1`, the atom `c` is a connected sub-figure of `1`, and lies under neither `a` nor `b`. -/
@[montpellier "156-4, 61–62"]
theorem not_lemma_p61 : ¬ LemmaP61 DiamondM3 := by
  intro h
  have hd : Disj a b := ⟨compat a b, by
    intro H hHa hHb K
    revert hHa hHb
    revert H K
    decide⟩
  have hlub : IsLUB ({a, b} : Set DiamondM3) top := by
    rw [isLUB_pair_iff]
    decide
  have hc : Connexe c := by
    intro F' F'' hd' hl
    simp only [Disj, compat_iff] at hd'
    rw [isLUB_pair_iff] at hl
    revert hd' hl
    revert F' F''
    decide
  have := h top a b c hd hlub (by decide) hc
  revert this
  decide

end Depart5

end Grothendieck.Folder156_4
