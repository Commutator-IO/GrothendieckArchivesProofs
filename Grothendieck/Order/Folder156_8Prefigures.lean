/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_8Magasin
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Data.Set.Card
import Grothendieck.Attr

/-!
# Folder 156-8, pages 96–125: préfigures of the magasin of an ordered set, and their supports

On 4 July 1986 (pages 102 to 126 of the folder) Grothendieck determines the *préfigures* of the
magasin `𝓜` of an ordered set `L` (« profigures » on pages 102–112: the parts of `𝓜` formed of
mutually compatible elements, i.e. the parts of figures), their connected components, and their
interior supports `supp° Φ`. The cells `Cell L`, the disjointness `dis`, `supp`, Hypothesis H,
`F_T` (`canonFig`), `δ` (`deltaF`) and `Omb°` (`ombInt`) are those of `Folder156_8` and
`Folder156_8Magasin`. Everything holds for an arbitrary partial order `L`, with H where the page
asks for it.

## Main results

* Pages 105–106: `posLt` (the order of position `X <_pos Y`), `posLt_iff_dis` (its second
  form), `posLt_trans`, `posLt_irrefl`, and `dis_iff_posLt`: **interior disjointness is the
  comparability of `<_pos`**. `PosLtSet`, `Lt1` (`Φ <¹ Ψ`).
* Page 96: `canonFig_maximal`, `F_T` is the largest part of mutually compatible elements with
  `δF = T`. Page 97: `deltaF_canonFig`.
* Page 98, **the theorem left open in `Folder156_8Magasin` (8.22)**: `figOf_isFigure`,
  `figOf_injective`, `exists_figOf`: `𝒯 ↦ F_𝒯` is a bijection from the flags of non-empty finite
  flags onto the finite figures, by the page's indication (connected components).
* Pages 107–108, **the lemma (8.24)**: `union_isPrefig_iff` (for connected préfigures, `Φ ∩ Ψ = ∅`
  and `Φ ∪ Ψ` a préfigure iff `Φ <_pos Ψ` or `Ψ <_pos Φ`) and `components_iff` (`Φ`, `Ψ` are the
  components of `Φ ∪ Ψ` iff `Φ <¹ Ψ` or `Ψ <¹ Φ`). `union_isPrefig_one_sided_false`: the
  one-sided reading of the page is false.
* Pages 108–110, **the theorem (8.25)**: 1) `isPrefig_prefigConn`, `isConn_prefigConn`,
  `deltaF_prefigConn`, `prefigConn_injective`, `eq_prefigConn_of_isConn`:
  `(D, α) ↦ F_D ∖ α` is a bijection onto the connected préfigures; 2) `isClosedPart_prefigConn_iff`:
  closed iff `α = ∅`; 3) `sUnion_components`, `sUnion_injective`, `exists_components`: every
  préfigure is, in a unique way, the union of a family of connected préfigures pairwise
  comparable for `<¹`, its components; 4) `isClosedPart_sUnion_iff`.
* Page 112, the lemma behind the « énoncé réductif »: `supp_union_of_posLt` (the singular `X` of
  the page's proof) and `supp_union_of_posLt'` (as stated, for préfigures), without H.
* Page 114, **the composition lemma (8.26)**: `cosupp_compose`, `supp_compose`, without H;
  `pt_mem_cosupp_pair`: `P_b` cannot be left out.
* Pages 115–116, **the theorem (8.27)**: `IsRedundantVertex`, `Irredundant` (« non morcelée »,
  « irredondante »), `ombIntSet`; `supp_eq_ombIntSet`: under H, `supp° Φ = Omb° Φ` for an
  irredundant `Φ`; `ombInt_disjoint`: the union is disjoint; `exists_irredundant`: every finite
  préfigure has an irredundant one with the same `cosupp°` (no H); `eq_maximal_ombIntSet`,
  `eq_of_supp_eq`: `Φ` is the set of `≪̊`-maximal elements of its support, so it is determined by
  it; `constructible_support` puts these together.
* Page 125, **Corollary 2 (8.30)**: `supp_eq_ombIntSet_union`, `supp° Φ = Omb°(Φ₁) ∪ Φ₀`.

## What differs from the sources

* Page 107, the lemma: our transcription reads « `Φ ≤_pos Ψ` », the second transcription (Book V)
  « `Φ <_pos Ψ` », both one-sided; the statement is symmetric in `Φ`, `Ψ` and needs the
  alternative (`union_isPrefig_one_sided_false`), as the modernised reading has it.
* Page 108, `F_D` is « la figure fermée des strates constructibles » (doubtful) in our
  transcription, « formée des strates interstitielles » in the second one: both mean `F_D`.
* Page 108, 2) on open préfigures and page 110, 4) for open ones: « ouverte » is not defined on
  these pages; not formalised.
* Page 112: the lemma is stated for « deux parties de `𝓜` (profigures ?) »; the margin (and the
  second transcription: « Oui, il faut supposer `Φ, Ψ` des préfigures ») asks for préfigures.
  The proof (pages 113–114) treats only the singular `X`; `supp_union_of_posLt'` reduces the
  general case to it, for préfigures with finitely many vertices.
* Page 116, 8.27: the formula `supp° Φ = Omb° Φ` is proved directly (each vertex is cut off by an
  element of `cosupp° Φ`), not by the page's route through the components, the lemma of page 112
  and the composition lemma; the existence of an irredundant `Φ` follows the page (gluing by the
  composition lemma). The page describes the points of `Φ` from `S` in another way than
  `eq_maximal_ombIntSet`; that description is not formalised.
* The page's préfigures are finite, and its flags `Drap*` finite: finiteness is asked only where
  used (`δΦ` finite in 8.27 and 8.30); 8.24, 8.25 surjectivity and 3) hold without it.
* The readings of these pages are machine passes not checked by a human reader.

## Not formalised

* Pages 121–124, the proposition describing a préfigure by data `(Ψ, ∂₀, Δ, Δ_lac)` (8.28) and
  its Corollary 1 (8.29), and the « présentation plus simple » and the complementary préfigure of
  pages 125–126.
* The case b) of pages 111–112 (`supp° Φ_{T,α} = Omb°(S_{a,b}) ∪ β`) as a separate statement.
* The « autre présentation » in the margin of page 99.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VIII, « Analysis situs (quatrième
  mouture) » (26 June – 4 July 1986), Folder 156-8, pp. 96–126 (transcription
  `transcripts/156-8/batch-05.fr.tex`, `batch-06.fr.tex`, `batch-07.fr.tex`; reading
  `transcripts/156-8/156-8.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_8

section Prefigures

variable {L : Type*} [PartialOrder L]

/-! ### The order of position (pages 105 and 106) -/

/-- The order of position `X <_pos Y` of page 105: a) `P_x < P_y` if `x < y`;
b) `P_x < S_{a,b}` if `x ≤ a`; c) `S_{a,b} < P_y` if `b ≤ y`; d) `S_{a,b} < S_{a',b'}` if
`b ≤ a'`. -/
@[montpellier "156-8, 105"]
def posLt : Cell L → Cell L → Prop
  | .inl x, .inl y => x < y
  | .inl x, .inr s => x ≤ s.val.1
  | .inr s, .inl y => s.val.2 ≤ y
  | .inr s, .inr t => s.val.2 ≤ t.val.1

theorem eq_pt_of_lo_eq_hi {X : Cell L} (h : lo X = hi X) : X = pt (lo X) := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩
  · rfl
  · exact (hab.ne h).elim

/-- `X <_pos Y` iff the last vertex of `X` is at most the first vertex of `Y`, and `X ≠ Y`. -/
theorem posLt_iff {X Y : Cell L} : posLt X Y ↔ hi X ≤ lo Y ∧ X ≠ Y := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩
  · simp [posLt, hi, lo, lt_iff_le_and_ne]
  · simp [posLt, hi, lo]
  · simp [posLt, hi, lo]
  · simp only [posLt, hi, lo, ne_eq, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq,
      iff_self_and]
    rintro h ⟨rfl, rfl⟩
    exact lt_irrefl _ (hab.trans_le h)

theorem posLt_irrefl (X : Cell L) : ¬ posLt X X := fun h => (posLt_iff.1 h).2 rfl

/-- Two cells with `hi X ≤ lo Y ≤ hi Y ≤ lo X'` and `X = X'` are the same point. -/
theorem eq_of_hi_le_lo_chain {X Y : Cell L} (h1 : hi X ≤ lo Y) (h2 : hi Y ≤ lo X) : X = Y := by
  have hX := lo_le_hi X
  have hY := lo_le_hi Y
  have e1 : lo X = hi X := le_antisymm hX (h1.trans (hY.trans h2))
  have e2 : lo Y = hi Y := le_antisymm hY (h2.trans (hX.trans h1))
  rw [eq_pt_of_lo_eq_hi e1, eq_pt_of_lo_eq_hi e2]
  exact congrArg pt (le_antisymm (e1 ▸ h1) (e2 ▸ h2))

theorem posLt_trans {X Y Z : Cell L} (h1 : posLt X Y) (h2 : posLt Y Z) : posLt X Z := by
  rw [posLt_iff] at *
  refine ⟨h1.1.trans ((lo_le_hi Y).trans h2.1), ?_⟩
  rintro rfl
  exact h1.2 (eq_of_hi_le_lo_chain h1.1 h2.1)

/-- Page 106: interior disjointness is the comparability of the order of position,
`X |∘| Y ⇔ X <_pos Y` or `Y <_pos X`. -/
@[montpellier "156-8, 106"]
theorem dis_iff_posLt {X Y : Cell L} : dis X Y ↔ posLt X Y ∨ posLt Y X := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;>
    first | exact Iff.rfl | exact or_comm

theorem posLt_asymm {X Y : Cell L} (h : posLt X Y) : ¬ posLt Y X :=
  fun h' => posLt_irrefl X (posLt_trans h h')

/-- Page 105, the second form of the definition: `X <_pos Y` iff `X |∘| Y` and the first vertex
of `X` is strictly below the last vertex of `Y`. -/
@[montpellier "156-8, 105"]
theorem posLt_iff_dis {X Y : Cell L} : posLt X Y ↔ dis X Y ∧ lo X < hi Y := by
  constructor
  · intro h
    refine ⟨dis_iff_posLt.2 (Or.inl h), lt_of_le_of_ne ((lo_le_hi X).trans
      ((posLt_iff.1 h).1.trans (lo_le_hi Y))) fun e => (posLt_iff.1 h).2 ?_⟩
    exact eq_of_hi_le_lo_chain (posLt_iff.1 h).1 e.symm.le
  · rintro ⟨h1, h2⟩
    exact (dis_iff_posLt.1 h1).resolve_right fun h => lt_irrefl _ (h2.trans_le
      (posLt_iff.1 h).1)

/-- Page 106: `Φ <_pos Ψ` for parts of `𝓜`: every element of `Φ` is before every element of
`Ψ`. -/
@[montpellier "156-8, 106"]
def PosLtSet (Φ Ψ : Set (Cell L)) : Prop := ∀ X ∈ Φ, ∀ Y ∈ Ψ, posLt X Y

/-! ### Préfigures and their connected components (pages 102 to 108) -/

/-- A *préfigure* (« profigure » on pages 102–112): a part of `𝓜` formed of mutually
compatible elements, i.e. a part of a figure (`isPrefig_iff_subset_canonFig`). -/
def IsPrefig (Φ : Set (Cell L)) : Prop := ∀ X ∈ Φ, ∀ Y ∈ Φ, Compat cle dis X Y

theorem isPrefig_iff {Φ : Set (Cell L)} : IsPrefig Φ ↔ ∀ X ∈ Φ, ∀ Y ∈ Φ, X = Y ∨ dis X Y := by
  simp only [IsPrefig, compat_iff]

theorem IsPrefig.mono {Φ Ψ : Set (Cell L)} (h : IsPrefig Ψ) (hΦ : Φ ⊆ Ψ) : IsPrefig Φ :=
  fun X hX Y hY => h X (hΦ hX) Y (hΦ hY)

/-- A préfigure is a part of the canonical figure `F_T` of its flag of vertices `T = δΦ` (the
proposition of page 96, read with `δΦ`). -/
theorem isPrefig_iff_subset_canonFig {Φ : Set (Cell L)} :
    IsPrefig Φ ↔ IsChain (· ≤ ·) (deltaF Φ) ∧ Φ ⊆ canonFig (deltaF Φ) :=
  compat_pairwise_iff Φ

/-- The incidence graph of a part `Φ`: two elements of `Φ`, one a face of the other. -/
def IncStep (Φ : Set (Cell L)) (X Y : Cell L) : Prop := X ∈ Φ ∧ Y ∈ Φ ∧ (cle X Y ∨ cle Y X)

/-- Paths in the incidence graph of `Φ` (the « relation d'ordre réduite » of page 102). -/
def IncPath (Φ : Set (Cell L)) : Cell L → Cell L → Prop := Relation.ReflTransGen (IncStep Φ)

/-- A *connected* part: non-empty, any two of its elements joined by a path of incidences inside
it (page 102). -/
def IsConn (Φ : Set (Cell L)) : Prop := Φ.Nonempty ∧ ∀ X ∈ Φ, ∀ Y ∈ Φ, IncPath Φ X Y

theorem IncPath.symm {Φ : Set (Cell L)} {X Y : Cell L} (h : IncPath Φ X Y) : IncPath Φ Y X := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact .head ⟨hst.2.1, hst.1, hst.2.2.symm⟩ ih

theorem IncPath.step {Φ : Set (Cell L)} {X Y : Cell L} (hX : X ∈ Φ) (hY : Y ∈ Φ)
    (h : cle X Y ∨ cle Y X) : IncPath Φ X Y :=
  .single ⟨hX, hY, h⟩

/-- A property constant along the incidences of `Φ` is constant along its paths. -/
theorem IncPath.iff_of_step {Φ : Set (Cell L)} {A : Cell L → Prop}
    (hA : ∀ X Y, IncStep Φ X Y → (A X ↔ A Y)) {X Y : Cell L} (h : IncPath Φ X Y) :
    A X ↔ A Y := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hst ih => exact ih.trans (hA _ _ hst)

theorem IncPath.mem {Φ : Set (Cell L)} {X Y : Cell L} (h : IncPath Φ X Y) (hX : X ∈ Φ) :
    Y ∈ Φ := by
  induction h with
  | refl => exact hX
  | tail _ hst _ => exact hst.2.1

/-- A face is inside the cell: `X ≤ X'` gives `lo X' ≤ lo X` and `hi X ≤ hi X'`. -/
theorem cle_bounds {X X' : Cell L} (h : cle X X') : lo X' ≤ lo X ∧ hi X ≤ hi X' := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases X' with y | ⟨⟨c, d⟩, hcd⟩
  · simp only [cle] at h
    subst h
    exact ⟨le_rfl, le_rfl⟩
  · simp only [cle] at h
    rcases h with rfl | rfl
    · exact ⟨le_rfl, hcd.le⟩
    · exact ⟨hcd.le, le_rfl⟩
  · exact h.elim
  · simp only [cle, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨le_rfl, le_rfl⟩

/-- Two incident cells cannot lie on both sides of a third one. -/
theorem not_posLt_posLt_of_inc {X X' Y : Cell L} (h : cle X X' ∨ cle X' X) (h1 : posLt X Y)
    (h2 : posLt Y X') : False := by
  rw [posLt_iff] at h1 h2
  rcases h with h | h
  · exact h1.2 (eq_of_hi_le_lo_chain h1.1 (h2.1.trans (cle_bounds h).1))
  · exact h2.2 (eq_of_hi_le_lo_chain h2.1 ((cle_bounds h).2.trans h1.1))

theorem posLt_comm_of_dis {X Y : Cell L} (h : dis X Y) : posLt Y X ↔ ¬ posLt X Y :=
  ⟨fun h' h'' => posLt_asymm h'' h', fun hn => (dis_iff_posLt.1 h).resolve_left hn⟩

/-- Along a path in `Φ`, all of whose elements are interiorly disjoint from `Z`, being before `Z`
does not change. -/
theorem posLt_iff_of_incPath {Φ : Set (Cell L)} {Z X X' : Cell L} (hZ : ∀ Y ∈ Φ, dis Y Z)
    (h : IncPath Φ X X') : posLt X Z ↔ posLt X' Z := by
  refine IncPath.iff_of_step (A := (posLt · Z)) (fun A B hAB => ⟨fun hA => ?_, fun hB => ?_⟩) h
  · exact (dis_iff_posLt.1 (hZ B hAB.2.1)).resolve_right fun h' =>
      not_posLt_posLt_of_inc hAB.2.2 hA h'
  · exact (dis_iff_posLt.1 (hZ A hAB.1)).resolve_right fun h' =>
      not_posLt_posLt_of_inc hAB.2.2.symm hB h'

theorem posLt_left_iff_of_incPath {Φ : Set (Cell L)} {Z X X' : Cell L} (hZ : ∀ Y ∈ Φ, dis Y Z)
    (h : IncPath Φ X X') (hX : X ∈ Φ) : posLt Z X ↔ posLt Z X' := by
  rw [posLt_comm_of_dis (hZ X hX), posLt_comm_of_dis (hZ X' (h.mem hX)),
    posLt_iff_of_incPath hZ h]

theorem disjoint_isPrefig_union_of_posLtSet {Φ Ψ : Set (Cell L)} (hΦ : IsPrefig Φ)
    (hΨ : IsPrefig Ψ) (h : PosLtSet Φ Ψ) : Disjoint Φ Ψ ∧ IsPrefig (Φ ∪ Ψ) := by
  refine ⟨Set.disjoint_left.2 fun X hX hX' => posLt_irrefl X (h X hX X hX'), ?_⟩
  rw [isPrefig_iff] at hΦ hΨ ⊢
  rintro X (hX | hX) Y (hY | hY)
  · exact hΦ X hX Y hY
  · exact Or.inr (dis_iff_posLt.2 (Or.inl (h X hX Y hY)))
  · exact Or.inr (dis_iff_posLt.2 (Or.inr (h Y hY X hX)))
  · exact hΨ X hX Y hY

/-- **Lemma of pages 107–108**, first part: for connected préfigures `Φ`, `Ψ`, the union is a
préfigure with `Φ ∩ Ψ = ∅` iff `Φ <_pos Ψ` or `Ψ <_pos Φ`. The page writes `Φ ≤_pos Ψ`; two
disjoint parts cannot be equal, and the alternative is read strictly, as in the modernised
reading. The direct implication uses that `Φ` and `Ψ` are connected, the converse does not. -/
@[montpellier "156-8, 107–108"]
theorem union_isPrefig_iff {Φ Ψ : Set (Cell L)} (hΦ : IsPrefig Φ) (hΨ : IsPrefig Ψ)
    (hcΦ : IsConn Φ) (hcΨ : IsConn Ψ) :
    (Disjoint Φ Ψ ∧ IsPrefig (Φ ∪ Ψ)) ↔ PosLtSet Φ Ψ ∨ PosLtSet Ψ Φ := by
  constructor
  · rintro ⟨hd, hu⟩
    rw [isPrefig_iff] at hu
    have hdis : ∀ X ∈ Φ, ∀ Y ∈ Ψ, dis X Y := fun X hX Y hY =>
      (hu X (Or.inl hX) Y (Or.inr hY)).resolve_left fun he =>
        Set.disjoint_left.1 hd hX (he ▸ hY)
    obtain ⟨X₀, hX₀⟩ := hcΦ.1
    obtain ⟨Y₀, hY₀⟩ := hcΨ.1
    have hd₀ : ∀ Y' ∈ Ψ, dis Y' X₀ := fun Y' hY' => dis_symm (hdis X₀ hX₀ Y' hY')
    rcases dis_iff_posLt.1 (hdis X₀ hX₀ Y₀ hY₀) with h | h
    · refine Or.inl fun X hX Y hY => ?_
      have h1 : posLt X₀ Y := (posLt_left_iff_of_incPath hd₀ (hcΨ.2 Y₀ hY₀ Y hY) hY₀).1 h
      exact (posLt_iff_of_incPath (fun X' hX' => hdis X' hX' Y hY) (hcΦ.2 X₀ hX₀ X hX)).1 h1
    · refine Or.inr fun Y hY X hX => ?_
      have h1 : posLt Y X₀ := (posLt_iff_of_incPath hd₀ (hcΨ.2 Y₀ hY₀ Y hY)).1 h
      exact (posLt_left_iff_of_incPath (fun X' hX' => hdis X' hX' Y hY)
        (hcΦ.2 X₀ hX₀ X hX) hX₀).1 h1
  · rintro (h | h)
    · exact disjoint_isPrefig_union_of_posLtSet hΦ hΨ h
    · obtain ⟨hd, hu⟩ := disjoint_isPrefig_union_of_posLtSet hΨ hΦ h
      exact ⟨hd.symm, Set.union_comm Φ Ψ ▸ hu⟩

/-- Page 106: `Φ <¹ Ψ`: `Φ <_pos Ψ` and, when the last vertex of `Φ` is the first vertex of
`Ψ`, say `a`, then `P_a ∉ Φ` and `P_a ∉ Ψ` (the « raccord » is excluded). -/
@[montpellier "156-8, 106"]
def Lt1 (Φ Ψ : Set (Cell L)) : Prop :=
  PosLtSet Φ Ψ ∧ ∀ X ∈ Φ, ∀ Y ∈ Ψ, hi X = lo Y → pt (hi X) ∉ Φ ∧ pt (hi X) ∉ Ψ

/-- For `Φ <_pos Ψ`, no element of `Φ` is incident to an element of `Ψ` iff `Φ <¹ Ψ`. -/
theorem noCross_iff_lt1 {Φ Ψ : Set (Cell L)} (h : PosLtSet Φ Ψ) :
    (∀ X ∈ Φ, ∀ Y ∈ Ψ, ¬ (cle X Y ∨ cle Y X)) ↔ Lt1 Φ Ψ := by
  constructor
  · intro hc
    refine ⟨h, fun X hX Y hY he => ⟨fun hP => ?_, fun hP => ?_⟩⟩
    · rcases Y with y | s
      · change hi X = y at he
        rw [he] at hP
        exact posLt_irrefl _ (h _ hP _ hY)
      · exact hc _ hP _ hY (Or.inl (Or.inl he))
    · rcases X with x | s
      · exact posLt_irrefl _ (h _ hX _ hP)
      · exact hc _ hX _ hP (Or.inr (Or.inr rfl))
  · rintro ⟨-, hc⟩ X hX Y hY hXY
    have hp := h X hX Y hY
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;>
      simp only [cle, Subtype.mk.injEq, Prod.mk.injEq, or_false, false_or] at hXY
    · rcases hXY with rfl | rfl <;> exact posLt_irrefl _ hp
    · change x ≤ c at hp
      rcases hXY with rfl | rfl
      · exact (hc _ hX _ hY rfl).1 hX
      · exact absurd (hcd.trans_le hp) (lt_irrefl _)
    · change b ≤ y at hp
      rcases hXY with rfl | rfl
      · exact absurd (hab.trans_le hp) (lt_irrefl _)
      · exact (hc _ hX _ hY rfl).2 hY
    · rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact posLt_irrefl _ hp

theorem not_incPath_iff_noCross {Φ Ψ : Set (Cell L)} (hd : Disjoint Φ Ψ) :
    (∀ X ∈ Φ, ∀ Y ∈ Ψ, ¬ IncPath (Φ ∪ Ψ) X Y) ↔ ∀ X ∈ Φ, ∀ Y ∈ Ψ, ¬ (cle X Y ∨ cle Y X) := by
  refine ⟨fun h X hX Y hY hi => h X hX Y hY (IncPath.step (Or.inl hX) (Or.inr hY) hi),
    fun h X hX Y hY hp => ?_⟩
  have key : X ∈ Φ ↔ Y ∈ Φ := by
    refine IncPath.iff_of_step (A := (· ∈ Φ)) (fun A B hAB => ⟨fun hA => ?_, fun hB => ?_⟩) hp
    · by_contra hB
      exact h A hA B (hAB.2.1.resolve_left hB) hAB.2.2
    · by_contra hA
      exact h B hB A (hAB.1.resolve_left hA) hAB.2.2.symm
  exact Set.disjoint_left.1 hd (key.1 hX) hY

/-- **Lemma of pages 107–108**, second part: for connected préfigures `Φ`, `Ψ` with
`Φ ∩ Ψ = ∅` and `Φ ∪ Ψ` a préfigure, `Φ` and `Ψ` are the connected components of `Φ ∪ Ψ` (no
path of incidences in `Φ ∪ Ψ` joins them) iff `Φ <¹ Ψ` or `Ψ <¹ Φ`. -/
@[montpellier "156-8, 108"]
theorem components_iff {Φ Ψ : Set (Cell L)} (hΦ : IsPrefig Φ) (hΨ : IsPrefig Ψ)
    (hcΦ : IsConn Φ) (hcΨ : IsConn Ψ) (hd : Disjoint Φ Ψ) (hu : IsPrefig (Φ ∪ Ψ)) :
    (∀ X ∈ Φ, ∀ Y ∈ Ψ, ¬ IncPath (Φ ∪ Ψ) X Y) ↔ Lt1 Φ Ψ ∨ Lt1 Ψ Φ := by
  rw [not_incPath_iff_noCross hd]
  obtain ⟨X₀, hX₀⟩ := hcΦ.1
  obtain ⟨Y₀, hY₀⟩ := hcΨ.1
  rcases (union_isPrefig_iff hΦ hΨ hcΦ hcΨ).1 ⟨hd, hu⟩ with h | h
  · rw [noCross_iff_lt1 h]
    exact ⟨Or.inl, fun h' => h'.resolve_right fun h'' =>
      posLt_asymm (h X₀ hX₀ Y₀ hY₀) (h''.1 Y₀ hY₀ X₀ hX₀)⟩
  · have hs : (∀ X ∈ Φ, ∀ Y ∈ Ψ, ¬ (cle X Y ∨ cle Y X)) ↔
        ∀ Y ∈ Ψ, ∀ X ∈ Φ, ¬ (cle Y X ∨ cle X Y) :=
      ⟨fun h Y hY X hX hi => h X hX Y hY hi.symm, fun h X hX Y hY hi => h Y hY X hX hi.symm⟩
    rw [hs, noCross_iff_lt1 h]
    exact ⟨Or.inr, fun h' => h'.resolve_left fun h'' =>
      posLt_asymm (h Y₀ hY₀ X₀ hX₀) (h''.1 X₀ hX₀ Y₀ hY₀)⟩

/-! ### Canonical figures and flags (pages 96 to 98) -/

theorem verts_subset_of_interstitial {T : Set L} {X : Cell L} (h : Interstitial T X) :
    verts X ⊆ T := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩
  · rintro u (rfl : u = x)
    exact h
  · rintro u (rfl | rfl)
    exacts [h.1, h.2.1]

theorem deltaF_mono {Φ Ψ : Set (Cell L)} (h : Φ ⊆ Ψ) : deltaF Φ ⊆ deltaF Ψ := by
  intro t ht
  simp only [deltaF, Set.mem_iUnion] at ht ⊢
  obtain ⟨X, hX, htX⟩ := ht
  exact ⟨X, h hX, htX⟩

theorem mem_deltaF {Φ : Set (Cell L)} {t : L} : t ∈ deltaF Φ ↔ ∃ X ∈ Φ, t ∈ verts X := by
  simp only [deltaF, Set.mem_iUnion, exists_prop]

/-- `δ F_T = T` (the NB of page 97). -/
@[montpellier "156-8, 97"]
theorem deltaF_canonFig (T : Set L) : deltaF (canonFig T) = T := by
  ext t
  rw [mem_deltaF]
  exact ⟨fun ⟨X, hX, ht⟩ => verts_subset_of_interstitial hX ht, fun ht => ⟨pt t, ht, rfl⟩⟩

theorem isPrefig_canonFig {T : Set L} (hT : IsChain (· ≤ ·) T) : IsPrefig (canonFig T) := by
  rw [isPrefig_iff_subset_canonFig, deltaF_canonFig]
  exact ⟨hT, subset_rfl⟩

/-- **Page 96, after the proposition**: for a flag `T`, `F_T` is formed of mutually compatible
elements, has `δ F_T = T`, and contains every part `F` formed of mutually compatible elements
with `δ F = T`: it is the largest such part. -/
@[montpellier "156-8, 96"]
theorem canonFig_maximal {T : Set L} (hT : IsChain (· ≤ ·) T) :
    IsPrefig (canonFig T) ∧ deltaF (canonFig T) = T ∧
      ∀ F : Set (Cell L), IsPrefig F → deltaF F = T → F ⊆ canonFig T := by
  refine ⟨isPrefig_canonFig hT, deltaF_canonFig T, fun F hF hδ => ?_⟩
  rw [← hδ]
  exact (isPrefig_iff_subset_canonFig.1 hF).2

theorem comp_of_chain {T : Set L} (hT : IsChain (· ≤ ·) T) {u v : L} (hu : u ∈ T)
    (hv : v ∈ T) : u ≤ v ∨ v ≤ u := by
  by_cases h : u = v
  · exact Or.inl h.le
  · exact hT hu hv h

/-- An interstitial cell of a flag `T` lies on one side of every `t ∈ T`. -/
theorem interstitial_side {T : Set L} (hT : IsChain (· ≤ ·) T) {t : L} (ht : t ∈ T)
    {X : Cell L} (hX : Interstitial T X) : hi X ≤ t ∨ t ≤ lo X := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩
  · exact comp_of_chain hT hX ht
  · obtain ⟨ha, hb, hn⟩ := hX
    rcases comp_of_chain hT ht ha with h | h
    · exact Or.inr h
    rcases comp_of_chain hT hb ht with h' | h'
    · exact Or.inl h'
    rcases eq_or_lt_of_le h with rfl | h
    · exact Or.inr le_rfl
    rcases eq_or_lt_of_le h' with rfl | h'
    · exact Or.inl le_rfl
    exact (hn t ht ⟨h, h'⟩).elim

/-- An interstitial cell of `T` other than `S_{u,v}`, `u < v` consecutive in `T`, lies before `u`
or after `v`. -/
theorem interstitial_consec {T : Set L} (hT : IsChain (· ≤ ·) T) {u v : L} (hu : u ∈ T)
    (hv : v ∈ T) (huv : u < v) (hn : ∀ w ∈ T, ¬ (u < w ∧ w < v)) {X : Cell L}
    (hX : Interstitial T X) (hne : X ≠ iv u v huv) : hi X ≤ u ∨ v ≤ lo X := by
  rcases interstitial_side hT hu hX with h | h
  · exact Or.inl h
  rcases interstitial_side hT hv hX with h' | h'
  swap
  · exact Or.inr h'
  rcases X with x | ⟨⟨a, b⟩, hab⟩
  · change u ≤ x at h
    change x ≤ v at h'
    rcases eq_or_lt_of_le h with rfl | h1
    · exact Or.inl le_rfl
    rcases eq_or_lt_of_le h' with rfl | h2
    · exact Or.inr le_rfl
    exact (hn x hX ⟨h1, h2⟩).elim
  · obtain ⟨ha, hb, -⟩ := hX
    change u ≤ a at h
    change b ≤ v at h'
    rcases eq_or_lt_of_le h with rfl | h1
    · rcases eq_or_lt_of_le h' with rfl | h2
      · exact (hne rfl).elim
      · exact (hn b hb ⟨hab, h2⟩).elim
    · exact (hn a ha ⟨h1, hab.trans_le h'⟩).elim

theorem exists_next {T : Set L} (hT : T.Finite) {t u : L} (hu : u ∈ T) (htu : t < u) :
    ∃ v ∈ T, t < v ∧ ∀ w ∈ T, ¬ (t < w ∧ w < v) := by
  obtain ⟨v, hv⟩ := (hT.subset (Set.sep_subset T (t < ·))).exists_minimal ⟨u, hu, htu⟩
  exact ⟨v, hv.prop.1, hv.prop.2, fun w hw h => lt_irrefl _ (h.2.trans_le (hv.2 ⟨hw, h.1⟩
    h.2.le))⟩

theorem exists_prev {T : Set L} (hT : T.Finite) {t u : L} (hu : u ∈ T) (hut : u < t) :
    ∃ p ∈ T, p < t ∧ ∀ w ∈ T, ¬ (p < w ∧ w < t) := by
  obtain ⟨p, hp⟩ := (hT.subset (Set.sep_subset T (· < t))).exists_maximal ⟨u, hu, hut⟩
  exact ⟨p, hp.prop.1, hp.prop.2, fun w hw h => lt_irrefl _ (h.1.trans_le (hp.2 ⟨hw, h.2⟩
    h.1.le))⟩

/-- In a finite flag with at least two elements, every element is a vertex of an interstitial
interval. -/
theorem exists_iv_of_ne {T : Set L} (hT : IsChain (· ≤ ·) T) (hfin : T.Finite) {t u : L}
    (ht : t ∈ T) (hu : u ∈ T) (hne : u ≠ t) :
    ∃ s : {p : L × L // p.1 < p.2}, Interstitial T (.inr s) ∧ t ∈ verts (.inr s : Cell L) := by
  rcases comp_of_chain hT hu ht with h | h
  · obtain ⟨p, hp, hpt, hn⟩ := exists_prev hfin hu (lt_of_le_of_ne h hne)
    exact ⟨⟨(p, t), hpt⟩, ⟨hp, ht, hn⟩, Or.inr rfl⟩
  · obtain ⟨v, hv, htv, hn⟩ := exists_next hfin hu (lt_of_le_of_ne h (Ne.symm hne))
    exact ⟨⟨(t, v), htv⟩, ⟨ht, hv, hn⟩, Or.inl rfl⟩

/-- Two interstitial intervals of a flag with the same first vertex are equal. -/
theorem eq_of_interstitial_lo {T : Set L} (hT : IsChain (· ≤ ·) T) {a b c : L} {hab : a < b}
    {hac : a < c} (h1 : Interstitial T (iv a b hab)) (h2 : Interstitial T (iv a c hac)) :
    b = c := by
  rcases comp_of_chain hT h1.2.1 h2.2.1 with h | h
  · rcases eq_or_lt_of_le h with e | h
    · exact e
    · exact (h2.2.2 b h1.2.1 ⟨hab, h⟩).elim
  · rcases eq_or_lt_of_le h with e | h
    · exact e.symm
    · exact (h1.2.2 c h2.2.1 ⟨hac, h⟩).elim

/-- Two interstitial intervals of a flag with the same last vertex are equal. -/
theorem eq_of_interstitial_hi {T : Set L} (hT : IsChain (· ≤ ·) T) {a b c : L} {hac : a < c}
    {hbc : b < c} (h1 : Interstitial T (iv a c hac)) (h2 : Interstitial T (iv b c hbc)) :
    a = b := by
  rcases comp_of_chain hT h1.1 h2.1 with h | h
  · rcases eq_or_lt_of_le h with e | h
    · exact e
    · exact (h1.2.2 b h2.1 ⟨h, hbc⟩).elim
  · rcases eq_or_lt_of_le h with e | h
    · exact e.symm
    · exact (h2.2.2 a h1.1 ⟨h, hac⟩).elim

/-! ### Connected préfigures (pages 103 and 108) -/

/-- `∂T` (margin of page 108): empty if `card T = 1`, the least and the greatest element of `T`
if `card T ≥ 2`. -/
@[montpellier "156-8, 108"]
def bord (T : Set L) : Set L :=
  {t | t ∈ T ∧ (∃ u ∈ T, u ≠ t) ∧ ((∀ u ∈ T, t ≤ u) ∨ ∀ u ∈ T, u ≤ t)}

/-- `Φ_{D,α} = F_D ∖ α` (page 108), `α` a part of `∂D` identified with points `P_a`. -/
@[montpellier "156-8, 108"]
def prefigConn (T α : Set L) : Set (Cell L) := canonFig T \ pt '' α

theorem mem_prefigConn_pt {T α : Set L} {t : L} : pt t ∈ prefigConn T α ↔ t ∈ T ∧ t ∉ α := by
  simp only [prefigConn, Set.mem_sdiff, Set.mem_image, Sum.inl.injEq, exists_eq_right]
  exact Iff.rfl

theorem mem_prefigConn_iv {T α : Set L} {s : {p : L × L // p.1 < p.2}} :
    (.inr s : Cell L) ∈ prefigConn T α ↔ Interstitial T (.inr s) := by
  simp only [prefigConn, Set.mem_sdiff, Set.mem_image, reduceCtorEq, and_false, exists_false,
    not_false_eq_true, and_true]
  exact Iff.rfl

theorem prefigConn_subset (T α : Set L) : prefigConn T α ⊆ canonFig T := Set.sdiff_subset

theorem isPrefig_prefigConn {T : Set L} (hT : IsChain (· ≤ ·) T) (α : Set L) :
    IsPrefig (prefigConn T α) :=
  (isPrefig_canonFig hT).mono (prefigConn_subset T α)

/-- `δ Φ_{D,α} = D`. -/
theorem deltaF_prefigConn {T α : Set L} (hT : IsChain (· ≤ ·) T) (hfin : T.Finite)
    (hα : α ⊆ bord T) : deltaF (prefigConn T α) = T := by
  refine Set.Subset.antisymm ((deltaF_mono (prefigConn_subset T α)).trans
    (deltaF_canonFig T).subset) fun t ht => ?_
  rw [mem_deltaF]
  by_cases htα : t ∈ α
  · obtain ⟨u, hu, hne⟩ := (hα htα).2.1
    obtain ⟨s, hs, hts⟩ := exists_iv_of_ne hT hfin ht hu hne
    exact ⟨.inr s, mem_prefigConn_iv.2 hs, hts⟩
  · exact ⟨pt t, mem_prefigConn_pt.2 ⟨ht, htα⟩, rfl⟩

/-- Two elements of `Φ_{D,α}` with a common vertex are joined by a path. -/
theorem incPath_of_common_vertex {T α : Set L} (hT : IsChain (· ≤ ·) T) (hα : α ⊆ bord T)
    {X Y : Cell L} (hX : X ∈ prefigConn T α) (hY : Y ∈ prefigConn T α) {t : L}
    (htX : t ∈ verts X) (htY : t ∈ verts Y) : IncPath (prefigConn T α) X Y := by
  have hiX : Interstitial T X := (prefigConn_subset T α hX)
  have hiY : Interstitial T Y := (prefigConn_subset T α hY)
  -- an interior vertex `t`, between `p` and `q`, is in `Φ`
  have hint : ∀ p q, p ∈ T → q ∈ T → p < t → t < q → pt t ∈ prefigConn T α := by
    intro p q hp hq hpt htq
    have ht : t ∈ T := by
      rcases X with x | ⟨⟨a, b⟩, hab⟩
      · exact (show t = x from htX) ▸ hiX
      · rcases htX with rfl | rfl
        exacts [hiX.1, hiX.2.1]
    refine mem_prefigConn_pt.2 ⟨ht, fun htα => ?_⟩
    rcases (hα htα).2.2 with h | h
    · exact lt_irrefl _ (hpt.trans_le (h p hp))
    · exact lt_irrefl _ (htq.trans_le (h q hq))
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩
  · have h1 : t = x := htX
    have h2 : t = y := htY
    rw [← h1, ← h2]
    exact .refl
  · have h1 : t = x := htX
    subst h1
    exact IncPath.step hX hY (Or.inl htY)
  · have h2 : t = y := htY
    subst h2
    exact IncPath.step hX hY (Or.inr htX)
  · rcases htX with rfl | rfl <;> rcases htY with rfl | h
    · obtain rfl := eq_of_interstitial_lo hT hiX hiY
      exact .refl
    · subst h
      have hP := hint c b hiY.1 hiX.2.1 hcd hab
      exact (IncPath.step hX hP (Or.inr (Or.inl rfl))).trans
        (IncPath.step hP hY (Or.inl (Or.inr rfl)))
    · have hP := hint a d hiX.1 hiY.2.1 hab hcd
      exact (IncPath.step hX hP (Or.inr (Or.inr rfl))).trans
        (IncPath.step hP hY (Or.inl (Or.inl rfl)))
    · subst h
      obtain rfl := eq_of_interstitial_hi hT hiX hiY
      exact .refl

theorem lo_mem_of_interstitial {T : Set L} {X : Cell L} (h : Interstitial T X) : lo X ∈ T :=
  (lo_hi_mem_of_interstitial h).1

/-- `Φ_{D,α}` is connected, for a finite non-empty flag `D` and `α ⊂ ∂D`. -/
theorem isConn_prefigConn {T α : Set L} (hT : IsChain (· ≤ ·) T) (hfin : T.Finite)
    (hne : T.Nonempty) (hα : α ⊆ bord T) : IsConn (prefigConn T α) := by
  obtain ⟨m, hm⟩ := hfin.exists_minimal hne
  have hmδ : m ∈ deltaF (prefigConn T α) := (deltaF_prefigConn hT hfin hα).symm ▸ hm.prop
  obtain ⟨B, hB, hmB⟩ := mem_deltaF.1 hmδ
  have key : ∀ t ∈ T, ∀ X ∈ prefigConn T α, t ∈ verts X → IncPath (prefigConn T α) X B := by
    intro t ht
    refine (Set.Finite.wellFoundedOn (r := (· < ·)) hfin).induction ht
      (P := fun t => ∀ X ∈ prefigConn T α, t ∈ verts X → IncPath (prefigConn T α) X B) ?_
    intro t ht ih X hX htX
    by_cases hlt : ∃ u ∈ T, u < t
    · obtain ⟨u, hu, hut⟩ := hlt
      obtain ⟨p, hp, hpt, hn⟩ := exists_prev hfin hu hut
      have hS : iv p t hpt ∈ prefigConn T α := mem_prefigConn_iv.2 ⟨hp, ht, hn⟩
      exact (incPath_of_common_vertex hT hα hX hS htX (Or.inr rfl)).trans
        (ih p hp hpt _ hS (Or.inl rfl))
    · have htm : t = m := by
        rcases comp_of_chain hT ht hm.prop with h | h
        · exact le_antisymm h (hm.2 ht h)
        · rcases eq_or_lt_of_le h with h | h
          · exact h.symm
          · exact (hlt ⟨m, hm.prop, h⟩).elim
      subst htm
      exact incPath_of_common_vertex hT hα hX hB htX hmB
  refine ⟨⟨B, hB⟩, fun X hX Y hY => ?_⟩
  have hX' := key _ (lo_mem_of_interstitial (prefigConn_subset T α hX)) X hX (lo_mem_verts X)
  have hY' := key _ (lo_mem_of_interstitial (prefigConn_subset T α hY)) Y hY (lo_mem_verts Y)
  exact hX'.trans hY'.symm

/-- A property preserved by the incidences of a connected part holds on all of it as soon as it
holds at one element. -/
theorem IsConn.of_step {Φ : Set (Cell L)} (hc : IsConn Φ) {A : Cell L → Prop}
    (hA : ∀ X ∈ Φ, ∀ Y ∈ Φ, (cle X Y ∨ cle Y X) → A X → A Y) {X Y : Cell L} (hX : X ∈ Φ)
    (hY : Y ∈ Φ) (hAX : A X) : A Y :=
  (IncPath.iff_of_step (A := A) (fun U V hUV => ⟨hA U hUV.1 V hUV.2.1 hUV.2.2,
    hA V hUV.2.1 U hUV.1 hUV.2.2.symm⟩) (hc.2 X hX Y hY)).1 hAX

theorem lo_le_of_mem_verts {X : Cell L} {u : L} (hu : u ∈ verts X) : lo X ≤ u := by
  rcases mem_verts_lo_hi hu with rfl | rfl
  exacts [le_rfl, lo_le_hi X]

theorem le_hi_of_mem_verts {X : Cell L} {u : L} (hu : u ∈ verts X) : u ≤ hi X := by
  rcases mem_verts_lo_hi hu with rfl | rfl
  exacts [lo_le_hi X, le_rfl]

/-- In a connected préfigure, an inner vertex `t` of `δΦ` (neither the least nor the greatest)
has its point `P_t` in `Φ`. -/
theorem pt_mem_of_isConn {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) (hc : IsConn Φ) {t u v : L}
    (ht : t ∈ deltaF Φ) (hu : u ∈ deltaF Φ) (hv : v ∈ deltaF Φ) (hut : u < t) (htv : t < v) :
    pt t ∈ Φ := by
  obtain ⟨hch, hsub⟩ := isPrefig_iff_subset_canonFig.1 hΦ
  by_contra hP
  obtain ⟨X, hX, huX⟩ := mem_deltaF.1 hu
  obtain ⟨Y, hY, hvY⟩ := mem_deltaF.1 hv
  have hAX : hi X ≤ t := (interstitial_side hch ht (hsub hX)).resolve_right fun h =>
    lt_irrefl _ ((h.trans (lo_le_of_mem_verts huX)).trans_lt hut)
  refine absurd (hc.of_step (A := fun Z => hi Z ≤ t) (fun Z hZ W hW hZW hAZ => ?_) hX hY hAX)
    fun h => lt_irrefl _ (htv.trans_le ((le_hi_of_mem_verts hvY).trans h))
  by_contra hAW
  have hW := (interstitial_side hch ht (hsub hW)).resolve_left hAW
  rcases hZW with h | h
  · have hb := cle_bounds h
    have e : lo Z = hi Z := le_antisymm (lo_le_hi Z)
      (hAZ.trans (hW.trans hb.1))
    have e' : lo Z = t := le_antisymm ((lo_le_hi Z).trans hAZ) (hW.trans hb.1)
    exact hP (e' ▸ eq_pt_of_lo_eq_hi e ▸ hZ)
  · exact hAW ((cle_bounds h).2.trans hAZ)

/-- In a connected préfigure, the interval between two consecutive vertices is in `Φ`. -/
theorem iv_mem_of_isConn {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) (hc : IsConn Φ) {u v : L}
    (hu : u ∈ deltaF Φ) (hv : v ∈ deltaF Φ) (huv : u < v)
    (hn : ∀ w ∈ deltaF Φ, ¬ (u < w ∧ w < v)) : iv u v huv ∈ Φ := by
  obtain ⟨hch, hsub⟩ := isPrefig_iff_subset_canonFig.1 hΦ
  by_contra hS
  have side : ∀ Z ∈ Φ, hi Z ≤ u ∨ v ≤ lo Z := fun Z hZ =>
    interstitial_consec hch hu hv huv hn (hsub hZ) fun he => hS (he ▸ hZ)
  obtain ⟨X, hX, huX⟩ := mem_deltaF.1 hu
  obtain ⟨Y, hY, hvY⟩ := mem_deltaF.1 hv
  have hAX : hi X ≤ u := (side X hX).resolve_right fun h =>
    lt_irrefl _ ((h.trans (lo_le_of_mem_verts huX)).trans_lt huv)
  refine absurd (hc.of_step (A := fun Z => hi Z ≤ u) (fun Z hZ W hW hZW hAZ => ?_) hX hY hAX)
    fun h => lt_irrefl _ (huv.trans_le ((le_hi_of_mem_verts hvY).trans h))
  by_contra hAW
  have hW := (side W hW).resolve_left hAW
  rcases hZW with h | h
  · exact lt_irrefl _ (huv.trans_le (hW.trans ((cle_bounds h).1.trans ((lo_le_hi Z).trans
      hAZ))))
  · exact hAW ((cle_bounds h).2.trans hAZ)

/-- **Theorem of page 108, 1), surjectivity**: every connected préfigure `Φ`, with flag of
vertices `D = δΦ`, is `Φ_{D,α} = F_D ∖ α` for a part `α` of `∂D`. Finiteness is not needed. -/
@[montpellier "156-8, 108"]
theorem eq_prefigConn_of_isConn {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) (hc : IsConn Φ) :
    ∃ α ⊆ bord (deltaF Φ), Φ = prefigConn (deltaF Φ) α := by
  obtain ⟨hch, hsub⟩ := isPrefig_iff_subset_canonFig.1 hΦ
  refine ⟨{t | t ∈ deltaF Φ ∧ pt t ∉ Φ}, fun t ⟨ht, hP⟩ => ⟨ht, ?_, ?_⟩, ?_⟩
  · obtain ⟨X₀, hX₀⟩ := hc.1
    have hlo := mem_deltaF.2 ⟨X₀, hX₀, lo_mem_verts X₀⟩
    have hhi := mem_deltaF.2 ⟨X₀, hX₀, hi_mem_verts X₀⟩
    by_cases h1 : lo X₀ = t
    · by_cases h2 : hi X₀ = t
      · exact (hP (h1 ▸ eq_pt_of_lo_eq_hi (h1.trans h2.symm) ▸ hX₀)).elim
      · exact ⟨_, hhi, h2⟩
    · exact ⟨_, hlo, h1⟩
  · by_contra hn
    simp only [not_or, not_forall] at hn
    obtain ⟨⟨u, hu, hut⟩, ⟨v, hv, hvt⟩⟩ := hn
    have hut' : u < t := lt_of_le_of_ne ((comp_of_chain hch ht hu).resolve_left hut)
      fun e => hut (e ▸ le_rfl)
    have htv : t < v := lt_of_le_of_ne ((comp_of_chain hch hv ht).resolve_left hvt)
      fun e => hvt (e ▸ le_rfl)
    exact hP (pt_mem_of_isConn hΦ hc ht hu hv hut' htv)
  · ext X
    constructor
    · intro hX
      refine ⟨hsub hX, ?_⟩
      rintro ⟨t, ⟨-, hP⟩, rfl⟩
      exact hP hX
    · rintro ⟨hXi, hXn⟩
      rcases X with t | ⟨⟨a, b⟩, hab⟩
      · by_contra hP
        exact hXn ⟨t, ⟨hXi, hP⟩, rfl⟩
      · exact iv_mem_of_isConn hΦ hc hXi.1 hXi.2.1 hab hXi.2.2

theorem bord_subset (T : Set L) : bord T ⊆ T := fun _ h => h.1

theorem mem_of_prefigConn_iff {T α : Set L} (hα : α ⊆ T) {t : L} :
    t ∈ α ↔ t ∈ T ∧ pt t ∉ prefigConn T α := by
  rw [mem_prefigConn_pt]
  exact ⟨fun h => ⟨hα h, fun h' => h'.2 h⟩, fun ⟨h, h'⟩ => by_contra fun h'' => h' ⟨h, h''⟩⟩

/-- **Theorem of page 108, 1), injectivity**: `(D, α) ↦ Φ_{D,α}` is injective on finite
flags `D` and parts `α ⊂ ∂D`. -/
@[montpellier "156-8, 108"]
theorem prefigConn_injective {T T' α α' : Set L} (hT : IsChain (· ≤ ·) T)
    (hT' : IsChain (· ≤ ·) T') (hfin : T.Finite) (hfin' : T'.Finite) (hα : α ⊆ bord T)
    (hα' : α' ⊆ bord T') (h : prefigConn T α = prefigConn T' α') : T = T' ∧ α = α' := by
  have hTT : T = T' := by
    rw [← deltaF_prefigConn hT hfin hα, ← deltaF_prefigConn hT' hfin' hα', h]
  refine ⟨hTT, Set.ext fun t => ?_⟩
  rw [mem_of_prefigConn_iff (hα.trans (bord_subset T)),
    mem_of_prefigConn_iff (hα'.trans (bord_subset T')), h, hTT]

/-- A part of `𝓜` closed for the incidence `≤` (page 7): with an element, all its faces. -/
def IsClosedPart (Φ : Set (Cell L)) : Prop := ∀ X ∈ Φ, ∀ Y, cle Y X → Y ∈ Φ

theorem isClosedPart_canonFig (T : Set L) : IsClosedPart (canonFig T) := by
  intro X hX Y hYX
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩
  · have e : y = x := hYX
    exact e ▸ hX
  · exact hYX.elim
  · rcases (hYX : y = a ∨ y = b) with rfl | rfl
    exacts [hX.1, hX.2.1]
  · have e : (⟨(c, d), hcd⟩ : {p : L × L // p.1 < p.2}) = ⟨(a, b), hab⟩ := hYX
    exact e ▸ hX

/-- **Theorem of page 108, 2), first half**: `Φ_{D,α}` is closed (a figure) iff `α = ∅`. The
second half, on open préfigures, is not formalised: « ouverte » is not defined on these pages. -/
@[montpellier "156-8, 108"]
theorem isClosedPart_prefigConn_iff {T α : Set L} (hT : IsChain (· ≤ ·) T) (hfin : T.Finite)
    (hα : α ⊆ bord T) : IsClosedPart (prefigConn T α) ↔ α = ∅ := by
  constructor
  · intro h
    refine Set.eq_empty_of_forall_notMem fun t htα => ?_
    obtain ⟨u, hu, hne⟩ := (hα htα).2.1
    obtain ⟨s, hs, hts⟩ := exists_iv_of_ne hT hfin (hα htα).1 hu hne
    have := h _ (mem_prefigConn_iv.2 hs) (pt t) hts
    exact (mem_prefigConn_pt.1 this).2 htα
  · rintro rfl
    simpa [prefigConn] using isClosedPart_canonFig T

/-! ### Supports of préfigures (pages 110 to 114) -/

theorem cosupp_antitone {Φ Ψ : Set (Cell L)} (h : Φ ⊆ Ψ) : cosupp Ψ ⊆ cosupp Φ :=
  fun _ hX Y hY => hX Y (h hY)

theorem supp_mono {Φ Ψ : Set (Cell L)} (h : Φ ⊆ Ψ) : supp Φ ⊆ supp Ψ :=
  cosupp_antitone (cosupp_antitone h)

theorem cosupp_union (Φ Ψ : Set (Cell L)) : cosupp (Φ ∪ Ψ) = cosupp Φ ∩ cosupp Ψ := by
  ext X
  simp only [cosupp, Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun Y hY => h Y (Or.inl hY), fun Y hY => h Y (Or.inr hY)⟩,
    fun h Y hY => hY.elim (h.1 Y) (h.2 Y)⟩

/-- **Lemma of composition of intervals (page 114)**, in the form of its proof: for `a < b < c`,
`{S_{a,b}, P_b, S_{b,c}}` and `S_{a,c}` have the same `cosupp°`. No hypothesis on `L`
(« trivial (sans Hyp) »). -/
@[montpellier "156-8, 114"]
theorem cosupp_compose {a b c : L} (hab : a < b) (hbc : b < c) :
    cosupp {iv a b hab, pt b, iv b c hbc} = cosupp {iv a c (hab.trans hbc)} := by
  ext X
  simp only [cosupp, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  rcases X with x | ⟨⟨d, e⟩, hde⟩
  · change (x ≤ a ∨ b ≤ x) ∧ (b < x ∨ x < b) ∧ (x ≤ b ∨ c ≤ x) ↔ x ≤ a ∨ c ≤ x
    constructor
    · rintro ⟨h1 | h1, h2, h3 | h3⟩
      · exact Or.inl h1
      · exact Or.inl h1
      · exfalso
        rcases h2 with h2 | h2 <;> order
      · exact Or.inr h3
    · rintro (h | h)
      · exact ⟨Or.inl h, Or.inr (h.trans_lt hab), Or.inl (h.trans hab.le)⟩
      · exact ⟨Or.inr (hbc.le.trans h), Or.inl (hbc.trans_le h), Or.inr h⟩
  · change (b ≤ d ∨ e ≤ a) ∧ (b ≤ d ∨ e ≤ b) ∧ (c ≤ d ∨ e ≤ b) ↔ c ≤ d ∨ e ≤ a
    have hde' : d < e := hde
    constructor
    · rintro ⟨h1 | h1, -, h3 | h3⟩
      · exact Or.inl h3
      · exfalso
        order
      · exact Or.inl h3
      · exact Or.inr h1
    · rintro (h | h)
      · exact ⟨Or.inl (hbc.le.trans h), Or.inl (hbc.le.trans h), Or.inl h⟩
      · exact ⟨Or.inr h, Or.inr (h.trans hab.le), Or.inr (h.trans hab.le)⟩

/-- **Lemma of composition of intervals (page 114)**: for `a < b < c`,
`supp° {S_{a,b}, P_b, S_{b,c}} = supp° (S_{a,c})`. -/
@[montpellier "156-8, 114"]
theorem supp_compose {a b c : L} (hab : a < b) (hbc : b < c) :
    supp {iv a b hab, pt b, iv b c hbc} = supp {iv a c (hab.trans hbc)} := by
  rw [supp, supp, cosupp_compose]

/-- The point `P_b` cannot be left out of the composition lemma: it is in `cosupp° {S_{a,b},
S_{b,c}}` but not in `cosupp° (S_{a,c})`. -/
theorem pt_mem_cosupp_pair {a b c : L} (hab : a < b) (hbc : b < c) :
    pt b ∈ cosupp {iv a b hab, iv b c hbc} ∧ pt b ∉ cosupp {iv a c (hab.trans hbc)} := by
  refine ⟨?_, fun h => ?_⟩
  · rintro Y (rfl | rfl)
    · exact Or.inr le_rfl
    · exact Or.inl le_rfl
  · rcases h _ rfl with h | h
    · exact lt_irrefl _ (hab.trans_le h)
    · exact lt_irrefl _ (hbc.trans_le h)

theorem posLt_of_hi_le_lo {Z X Y : Cell L} (h1 : hi Z ≤ lo X) (h2 : posLt X Y) :
    posLt Z Y := by
  rw [posLt_iff] at h2 ⊢
  refine ⟨h1.trans ((lo_le_hi X).trans h2.1), ?_⟩
  rintro rfl
  exact h2.2 (eq_of_hi_le_lo_chain h2.1 h1)

theorem posLt_of_hi_le_lo' {Z X Y : Cell L} (h1 : hi X ≤ lo Z) (h2 : posLt Y X) :
    posLt Y Z := by
  rw [posLt_iff] at h2 ⊢
  refine ⟨h2.1.trans ((lo_le_hi X).trans h1), ?_⟩
  rintro rfl
  exact h2.2 (eq_of_hi_le_lo_chain h2.1 h1)

/-- Page 113: under the hypotheses of the lemma of page 112, an element `Z` of
`supp° (Φ ∪ Ψ)` before `X` is in `supp° Φ`. -/
theorem mem_supp_left {Φ Ψ : Set (Cell L)} {X Z C : Cell L} (hXΨ : ∀ Y ∈ Ψ, posLt X Y)
    (hC : C ∈ Φ) (hCX : hi C = lo X) (hZ : Z ∈ supp (Φ ∪ Ψ)) (hZX : posLt Z X) :
    Z ∈ supp Φ := by
  intro Z' hZ'
  by_cases h : hi Z' ≤ lo X
  · refine hZ Z' ?_
    rintro Y (hY | hY)
    · exact hZ' Y hY
    · exact dis_iff_posLt.2 (Or.inr (posLt_of_hi_le_lo h (hXΨ Y hY)))
  · have hCZ' : posLt C Z' := (dis_iff_posLt.1 (hZ' C hC)).resolve_right fun h' =>
      h ((posLt_iff.1 h').1.trans ((lo_le_hi C).trans hCX.le))
    have h1 : lo X ≤ lo Z' := hCX.symm.le.trans (posLt_iff.1 hCZ').1
    refine dis_iff_posLt.2 (Or.inr ?_)
    rw [posLt_iff] at hZX ⊢
    refine ⟨hZX.1.trans h1, ?_⟩
    rintro rfl
    exact h hZX.1

/-- Page 113, the second case (« la seconde » is left to the reader on the page). -/
theorem mem_supp_right {Φ Ψ : Set (Cell L)} {X Z C : Cell L} (hΦX : ∀ Y ∈ Φ, posLt Y X)
    (hC : C ∈ Ψ) (hCX : lo C = hi X) (hZ : Z ∈ supp (Φ ∪ Ψ)) (hXZ : posLt X Z) :
    Z ∈ supp Ψ := by
  intro Z' hZ'
  by_cases h : hi X ≤ lo Z'
  · refine hZ Z' ?_
    rintro Y (hY | hY)
    · exact dis_iff_posLt.2 (Or.inl (posLt_of_hi_le_lo' h (hΦX Y hY)))
    · exact hZ' Y hY
  · have hZ'C : posLt Z' C := (dis_iff_posLt.1 (hZ' C hC)).resolve_left fun h' =>
      h (hCX.symm.le.trans ((lo_le_hi C).trans (posLt_iff.1 h').1))
    have h1 : hi Z' ≤ hi X := (posLt_iff.1 hZ'C).1.trans hCX.le
    refine dis_iff_posLt.2 (Or.inl ?_)
    rw [posLt_iff] at hXZ ⊢
    refine ⟨h1.trans hXZ.1, ?_⟩
    rintro rfl
    exact h hXZ.1

/-- **Lemma of page 112**, in the « singular » case that the page's proof treats (page 113):
if `Φ <_pos X <_pos Ψ`, where the first vertex of `X` is the last vertex of an element of `Φ`
and the last vertex of `X` the first vertex of an element of `Ψ`, then
`supp° (Φ ∪ Ψ) = supp° Φ ∪ supp° Ψ`. No hypothesis on `L` (« Je n'ai pas eu à utiliser
Hyp. »); `supp_union_of_posLt'` deduces the page's statement for finite préfigures. -/
theorem supp_union_of_posLt {Φ Ψ : Set (Cell L)} {X : Cell L} (hΦX : ∀ Y ∈ Φ, posLt Y X)
    (hXΨ : ∀ Y ∈ Ψ, posLt X Y) (hl : ∃ C ∈ Φ, hi C = lo X) (hr : ∃ C ∈ Ψ, lo C = hi X) :
    supp (Φ ∪ Ψ) = supp Φ ∪ supp Ψ := by
  refine Set.Subset.antisymm (fun Z hZ => ?_)
    (Set.union_subset (supp_mono Set.subset_union_left) (supp_mono Set.subset_union_right))
  have hXc : X ∈ cosupp (Φ ∪ Ψ) := by
    rintro Y (hY | hY)
    · exact dis_iff_posLt.2 (Or.inl (hΦX Y hY))
    · exact dis_iff_posLt.2 (Or.inr (hXΨ Y hY))
  obtain ⟨C, hC, hCX⟩ := hl
  obtain ⟨C', hC', hC'X⟩ := hr
  rcases dis_iff_posLt.1 (hZ X hXc) with h | h
  · exact Or.inr (mem_supp_right hΦX hC' hC'X hZ h)
  · exact Or.inl (mem_supp_left hXΨ hC hCX hZ h)

theorem supp_empty : supp (∅ : Set (Cell L)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun X h => dis_irrefl X (h X fun _ h => h.elim)

/-- A non-empty préfigure with finitely many vertices has an element carrying its last
vertex. -/
theorem exists_last_vertex {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) (hfin : (deltaF Φ).Finite)
    (hne : Φ.Nonempty) : ∃ C ∈ Φ, ∀ Y ∈ Φ, hi Y ≤ hi C := by
  have hch := (isPrefig_iff_subset_canonFig.1 hΦ).1
  obtain ⟨X₀, hX₀⟩ := hne
  obtain ⟨a, ha⟩ := hfin.exists_maximal ⟨lo X₀, mem_deltaF.2 ⟨X₀, hX₀, lo_mem_verts X₀⟩⟩
  obtain ⟨C, hC, haC⟩ := mem_deltaF.1 ha.prop
  refine ⟨C, hC, fun Y hY => ?_⟩
  have hY : hi Y ∈ deltaF Φ := mem_deltaF.2 ⟨Y, hY, hi_mem_verts Y⟩
  refine le_trans ?_ (le_hi_of_mem_verts haC)
  rcases comp_of_chain hch hY ha.prop with h | h
  · exact h
  · exact ha.2 hY h

/-- A non-empty préfigure with finitely many vertices has an element carrying its first
vertex. -/
theorem exists_first_vertex {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) (hfin : (deltaF Φ).Finite)
    (hne : Φ.Nonempty) : ∃ C ∈ Φ, ∀ Y ∈ Φ, lo C ≤ lo Y := by
  have hch := (isPrefig_iff_subset_canonFig.1 hΦ).1
  obtain ⟨X₀, hX₀⟩ := hne
  obtain ⟨a, ha⟩ := hfin.exists_minimal ⟨lo X₀, mem_deltaF.2 ⟨X₀, hX₀, lo_mem_verts X₀⟩⟩
  obtain ⟨C, hC, haC⟩ := mem_deltaF.1 ha.prop
  refine ⟨C, hC, fun Y hY => ?_⟩
  have hY : lo Y ∈ deltaF Φ := mem_deltaF.2 ⟨Y, hY, lo_mem_verts Y⟩
  refine le_trans (lo_le_of_mem_verts haC) ?_
  rcases comp_of_chain hch ha.prop hY with h | h
  · exact h
  · exact ha.2 hY h

/-- **Lemma of page 112**, as stated: if `Φ`, `Ψ` are préfigures (with finitely many vertices)
and `Φ <_pos X <_pos Ψ` for some `X`, then `supp° (Φ ∪ Ψ) = supp° Φ ∪ supp° Ψ`. As the bracket
of the page indicates, `X` is replaced by the singular `X`, `S_{a,b}` or `P_a` with `a` the last
vertex of `Φ` and `b` the first vertex of `Ψ`, and `supp_union_of_posLt` applies. -/
@[montpellier "156-8, 112"]
theorem supp_union_of_posLt' {Φ Ψ : Set (Cell L)} {X : Cell L} (hΦ : IsPrefig Φ)
    (hΨ : IsPrefig Ψ) (hfΦ : (deltaF Φ).Finite) (hfΨ : (deltaF Ψ).Finite)
    (hΦX : ∀ Y ∈ Φ, posLt Y X) (hXΨ : ∀ Y ∈ Ψ, posLt X Y) :
    supp (Φ ∪ Ψ) = supp Φ ∪ supp Ψ := by
  rcases Φ.eq_empty_or_nonempty with rfl | hne
  · simp [supp_empty]
  rcases Ψ.eq_empty_or_nonempty with rfl | hne'
  · simp [supp_empty]
  obtain ⟨C, hC, hCmax⟩ := exists_last_vertex hΦ hfΦ hne
  obtain ⟨C', hC', hC'min⟩ := exists_first_vertex hΨ hfΨ hne'
  have h1 := (posLt_iff.1 (hΦX C hC)).1
  have h2 := (posLt_iff.1 (hXΨ C' hC')).1
  have hab : hi C ≤ lo C' := h1.trans ((lo_le_hi X).trans h2)
  rcases eq_or_lt_of_le hab with he | hlt
  · refine supp_union_of_posLt (X := pt (hi C)) (fun Y hY => ?_) (fun Y hY => ?_)
      ⟨C, hC, rfl⟩ ⟨C', hC', he.symm⟩
    · refine posLt_iff.2 ⟨hCmax Y hY, ?_⟩
      rintro rfl
      exact posLt_irrefl _ ((eq_of_hi_le_lo_chain (posLt_iff.1 (hΦX _ hY)).1
        (h2.trans he.symm.le)).symm ▸ hΦX _ hY)
    · refine posLt_iff.2 ⟨he.le.trans (hC'min Y hY), ?_⟩
      rintro rfl
      exact posLt_irrefl _ ((eq_of_hi_le_lo_chain (posLt_iff.1 (hXΨ _ hY)).1 h1) ▸ hXΨ _ hY)
  · refine supp_union_of_posLt (X := iv (hi C) (lo C') hlt) (fun Y hY => ?_) (fun Y hY => ?_)
      ⟨C, hC, rfl⟩ ⟨C', hC', rfl⟩
    · refine posLt_iff.2 ⟨hCmax Y hY, ?_⟩
      rintro rfl
      exact lt_irrefl _ (hlt.trans_le (hCmax _ hY))
    · refine posLt_iff.2 ⟨hC'min Y hY, ?_⟩
      rintro rfl
      exact lt_irrefl _ (hlt.trans_le (hC'min _ hY))

/-! ### Constructible supports (pages 115 to 117, and 125) -/

/-- A *redundant* vertex (« sommet de morcellement », pages 115–119) of `Φ`: `P_c ∈ Φ`, and two
distinct intervals of `Φ` have `c` as a vertex (`ord(c, Φ) = 2`). -/
@[montpellier "156-8, 115"]
def IsRedundantVertex (Φ : Set (Cell L)) (c : L) : Prop :=
  pt c ∈ Φ ∧ ∃ X ∈ Φ, ∃ Y ∈ Φ, X ≠ Y ∧ X ≠ pt c ∧ Y ≠ pt c ∧ cle (pt c) X ∧ cle (pt c) Y

/-- A préfigure *non morcelée*, or *irredondante* (pages 115–116): without redundant vertex. -/
@[montpellier "156-8, 116"]
def Irredundant (Φ : Set (Cell L)) : Prop := ∀ c, ¬ IsRedundantVertex Φ c

/-- `Omb° Φ = ⋃_{X ∈ Φ} Omb° X` (page 116). -/
@[montpellier "156-8, 116"]
def ombIntSet (Φ : Set (Cell L)) : Set (Cell L) := ⋃ X ∈ Φ, ombInt X

theorem cle_pt_of_lo_eq {X : Cell L} {t : L} (h : lo X = t) (hne : X ≠ pt t) :
    cle (pt t) X := by
  rcases X with x | s
  · exact (hne (congrArg pt h)).elim
  · exact Or.inl h.symm

theorem cle_pt_of_hi_eq {X : Cell L} {t : L} (h : hi X = t) (hne : X ≠ pt t) :
    cle (pt t) X := by
  rcases X with x | s
  · exact (hne (congrArg pt h)).elim
  · exact Or.inr h.symm

/-- At a non-redundant vertex `t` with `P_t ∈ Φ`, no interval of `Φ` starts at `t`, or none
ends at `t`. -/
theorem free_side {Φ : Set (Cell L)} {t : L} (hP : pt t ∈ Φ) (hr : ¬ IsRedundantVertex Φ t) :
    (∀ X ∈ Φ, lo X = t → X = pt t) ∨ ∀ X ∈ Φ, hi X = t → X = pt t := by
  by_contra hn
  simp only [not_or, not_forall] at hn
  obtain ⟨⟨X, hX, hlo, hXne⟩, ⟨Y, hY, hhi, hYne⟩⟩ := hn
  refine hr ⟨hP, X, hX, Y, hY, fun e => hXne ?_, hXne, hYne, cle_pt_of_lo_eq hlo hXne,
    cle_pt_of_hi_eq hhi hYne⟩
  subst e
  rw [← hlo]
  exact eq_pt_of_lo_eq_hi (hlo.trans hhi.symm)

/-- A cell interiorly disjoint from a cell `W` with `lo W ≤ t ≤ hi W` lies on one side of `t`. -/
theorem side_of_dis_cell {W Z : Cell L} {t : L} (h : dis W Z) (h1 : lo W ≤ t) (h2 : t ≤ hi W) :
    hi Z ≤ t ∨ t ≤ lo Z := by
  rcases dis_iff_posLt.1 h with h | h
  · exact Or.inr (h2.trans (posLt_iff.1 h).1)
  · exact Or.inl ((posLt_iff.1 h).1.trans h1)

/-- The interstitial elements of `δΦ` that are not in a préfigure `Φ` are in `cosupp° Φ`. -/
theorem mem_cosupp_of_interstitial {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) {W : Cell L}
    (hW : Interstitial (deltaF Φ) W) (hWΦ : W ∉ Φ) : W ∈ cosupp Φ := by
  obtain ⟨hch, hsub⟩ := isPrefig_iff_subset_canonFig.1 hΦ
  intro Y hY
  exact ((isPrefig_iff.1 (isPrefig_canonFig hch)) Y (hsub hY) W hW).resolve_left
    fun e => hWΦ (e ▸ hY)

/-- The key step of the theorem of page 116: under H, an element of the support of an
irredundant préfigure lies on one side of each vertex. -/
theorem side_of_mem_supp (H : HypH L) {Φ : Set (Cell L)} (hΦ : IsPrefig Φ)
    (hfin : (deltaF Φ).Finite) (hirr : Irredundant Φ) {Z : Cell L} (hZ : Z ∈ supp Φ) {t : L}
    (ht : t ∈ deltaF Φ) : hi Z ≤ t ∨ t ≤ lo Z := by
  obtain ⟨hch, hsub⟩ := isPrefig_iff_subset_canonFig.1 hΦ
  by_cases hP : pt t ∈ Φ
  swap
  · exact side_of_dis_cell (hZ _ (mem_cosupp_of_interstitial hΦ (W := pt t) ht hP)) le_rfl le_rfl
  rcases free_side hP (hirr t) with hfree | hfree
  · -- no interval of `Φ` starts at `t`: cut on the right of `t`
    by_cases hmax : ∀ x, x ≤ t
    · exact Or.inl (hmax _)
    by_cases hv : ∃ v ∈ deltaF Φ, t < v
    · obtain ⟨u, hu, htu⟩ := hv
      obtain ⟨v, hv, htv, hn⟩ := exists_next hfin hu htu
      have hW : iv t v htv ∉ Φ := fun h => by
        have := hfree _ h rfl
        exact Sum.inr_ne_inl this
      exact side_of_dis_cell (hZ _ (mem_cosupp_of_interstitial hΦ (W := iv t v htv)
        ⟨ht, hv, hn⟩ hW)) le_rfl htv.le
    · obtain ⟨y, hty⟩ := H.exists_gt hmax
      refine side_of_dis_cell (hZ (iv t y hty) fun Y hY => dis_iff_posLt.2 (Or.inl ?_)) le_rfl
        hty.le
      have hle : hi Y ≤ t := by
        have hY' : hi Y ∈ deltaF Φ := mem_deltaF.2 ⟨Y, hY, hi_mem_verts Y⟩
        rcases comp_of_chain hch hY' ht with h | h
        · exact h
        · rcases eq_or_lt_of_le h with e | h
          · exact e.symm.le
          · exact (hv ⟨_, hY', h⟩).elim
      refine posLt_iff.2 ⟨hle, fun e => ?_⟩
      rw [e] at hle
      exact lt_irrefl _ (hty.trans_le hle)
  · -- no interval of `Φ` ends at `t`: cut on the left of `t`
    by_cases hmin : ∀ x, t ≤ x
    · exact Or.inr (hmin _)
    by_cases hu : ∃ u ∈ deltaF Φ, u < t
    · obtain ⟨u, hu, hut⟩ := hu
      obtain ⟨p, hp, hpt, hn⟩ := exists_prev hfin hu hut
      have hW : iv p t hpt ∉ Φ := fun h => by
        have := hfree _ h rfl
        exact Sum.inr_ne_inl this
      exact side_of_dis_cell (hZ _ (mem_cosupp_of_interstitial hΦ (W := iv p t hpt)
        ⟨hp, ht, hn⟩ hW)) hpt.le le_rfl
    · obtain ⟨x, hxt⟩ := H.exists_lt hmin
      refine side_of_dis_cell (hZ (iv x t hxt) fun Y hY => dis_iff_posLt.2 (Or.inr ?_)) hxt.le
        le_rfl
      have hle : t ≤ lo Y := by
        have hY' : lo Y ∈ deltaF Φ := mem_deltaF.2 ⟨Y, hY, lo_mem_verts Y⟩
        rcases comp_of_chain hch ht hY' with h | h
        · exact h
        · rcases eq_or_lt_of_le h with e | h
          · exact e.symm.le
          · exact (hu ⟨_, hY', h⟩).elim
      refine posLt_iff.2 ⟨hle, fun e => ?_⟩
      rw [← e] at hle
      exact lt_irrefl _ (hxt.trans_le hle)

/-- **Theorem of page 116, the formula**: under H, for an irredundant (« non morcelée »)
préfigure `Φ` with finitely many vertices, `supp° Φ = Omb° Φ = ⋃_{X ∈ Φ} Omb° X`. Any ordered
set satisfying H. The proof is direct, not the page's route (decomposition into connected
components, lemma of page 112 and composition lemma of page 114): each vertex `t` of `Φ` is
either missing from `Φ`, and then `P_t ∈ cosupp° Φ`, or has a side without interval of `Φ`, and
then an interval of `cosupp° Φ` (given by `δΦ`, or by H at the ends) has `t` as a vertex; so
every element of `supp° Φ` lies on one side of every vertex, and inside an element of `Φ`. -/
@[montpellier "156-8, 116"]
theorem supp_eq_ombIntSet (H : HypH L) {Φ : Set (Cell L)} (hΦ : IsPrefig Φ)
    (hfin : (deltaF Φ).Finite) (hirr : Irredundant Φ) : supp Φ = ombIntSet Φ := by
  refine Set.Subset.antisymm (fun Z hZ => ?_) (Set.iUnion₂_subset fun X hX =>
    ombInt_subset_supp hX)
  have hn : Z ∉ cosupp Φ := not_mem_cosupp_of_mem_supp hZ
  simp only [cosupp, Set.mem_ofPred_eq, not_forall] at hn
  obtain ⟨X, hX, hXZ⟩ := hn
  refine Set.mem_iUnion₂.2 ⟨X, hX, ?_⟩
  have hsub := (isPrefig_iff_subset_canonFig.1 hΦ).2
  have side := fun t ht => side_of_mem_supp H hΦ hfin hirr hZ (t := t) ht
  have hv : ∀ u ∈ verts X, u ∈ deltaF Φ := fun u hu => mem_deltaF.2 ⟨X, hX, hu⟩
  rcases X with t | ⟨⟨u, v⟩, huv⟩
  · have hs := side t (hv t rfl)
    rcases Z with z | ⟨⟨p, q⟩, hpq⟩
    · change ¬ (t < z ∨ z < t) at hXZ
      change z ≤ t ∨ t ≤ z at hs
      change z = t
      rcases hs with h | h
      · exact (eq_or_lt_of_le h).resolve_right fun h' => hXZ (Or.inr h')
      · exact ((eq_or_lt_of_le h).resolve_right fun h' => hXZ (Or.inl h')).symm
    · change ¬ (t ≤ p ∨ q ≤ t) at hXZ
      change q ≤ t ∨ t ≤ p at hs
      exact (hXZ hs.symm).elim
  · have hu := side u (hv u (Or.inl rfl))
    have hv' := side v (hv v (Or.inr rfl))
    rcases Z with z | ⟨⟨p, q⟩, hpq⟩
    · change ¬ (z ≤ u ∨ v ≤ z) at hXZ
      change z ≤ u ∨ u ≤ z at hu
      change z ≤ v ∨ v ≤ z at hv'
      simp only [not_or] at hXZ
      exact ⟨lt_of_le_of_ne (hu.resolve_left hXZ.1) fun e => hXZ.1 e.ge,
        lt_of_le_of_ne (hv'.resolve_right hXZ.2) fun e => hXZ.2 e.ge⟩
    · change ¬ (v ≤ p ∨ q ≤ u) at hXZ
      change q ≤ u ∨ u ≤ p at hu
      change q ≤ v ∨ v ≤ p at hv'
      simp only [not_or] at hXZ
      exact ⟨hu.resolve_left hXZ.2, hv'.resolve_right hXZ.1⟩

/-- The union `⋃_{X ∈ Φ} Omb° X` of page 116 is disjoint, for any préfigure `Φ` (Mag 3′). -/
@[montpellier "156-8, 116"]
theorem ombInt_disjoint {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) {X Y : Cell L} (hX : X ∈ Φ)
    (hY : Y ∈ Φ) (hne : X ≠ Y) : Disjoint (ombInt X) (ombInt Y) :=
  Set.disjoint_left.2 fun Z hZX hZY => dis_irrefl Z (isMagasin'_cell.mag3' X Y Z Z
    ((isPrefig_iff.1 hΦ X hX Y hY).resolve_left hne) hZX hZY)

theorem ombInt_pt (t : L) : ombInt (pt t) = {pt t} := by
  ext Z
  rcases Z with z | s
  · simp only [ombInt, Set.mem_singleton_iff, Sum.inl.injEq]
    exact Iff.rfl
  · simp only [ombInt, Set.mem_singleton_iff, reduceCtorEq, iff_false]
    exact id

/-- **Corollary 2 of page 125** (« pour mémoire »): under H, for an irredundant préfigure `Φ`,
`supp° Φ = Omb°(Φ₁) ∪ Φ₀`, `Φ₁` its intervals and `Φ₀` its points. -/
@[montpellier "156-8, 125"]
theorem supp_eq_ombIntSet_union (H : HypH L) {Φ : Set (Cell L)} (hΦ : IsPrefig Φ)
    (hfin : (deltaF Φ).Finite) (hirr : Irredundant Φ) :
    supp Φ = ombIntSet {X ∈ Φ | ∃ s, X = .inr s} ∪ {X ∈ Φ | ∃ t, X = pt t} := by
  rw [supp_eq_ombIntSet H hΦ hfin hirr]
  ext Z
  simp only [ombIntSet, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨X, hX, hZ⟩
    rcases X with t | s
    · rw [ombInt_pt] at hZ
      exact Or.inr ⟨hZ ▸ hX, t, hZ⟩
    · exact Or.inl ⟨_, ⟨hX, s, rfl⟩, hZ⟩
  · rintro (⟨X, ⟨hX, -⟩, hZ⟩ | ⟨hZ, t, rfl⟩)
    · exact ⟨X, hX, hZ⟩
    · exact ⟨pt t, hZ, by rw [ombInt_pt]; rfl⟩

/-- An irredundant… or any préfigure is the set of the `≪̊`-maximal elements of `Omb° Φ`. -/
theorem eq_maximal_ombIntSet {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) :
    Φ = {Y | Y ∈ ombIntSet Φ ∧ ∀ W ∈ ombIntSet Φ, cintLe Y W → W = Y} := by
  have hm := isMagasin'_cell (L := L)
  ext Y
  simp only [ombIntSet, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, forall_exists_index,
    and_imp]
  constructor
  · intro hY
    refine ⟨⟨Y, hY, hm.intLe_refl Y⟩, fun W X' hX' hWX' hYW => ?_⟩
    have hYX' : cintLe Y X' := hm.intLe_trans _ _ _ hYW hWX'
    by_cases he : Y = X'
    · subst he
      exact hm.intLe_antisymm _ _ hWX' hYW
    · exact (dis_irrefl Y (hm.mag3' Y X' Y Y ((isPrefig_iff.1 hΦ Y hY X' hX').resolve_left he)
        (hm.intLe_refl Y) hYX')).elim
  · rintro ⟨⟨X', hX', hYX'⟩, hmax⟩
    exact hmax X' X' hX' (hm.intLe_refl X') hYX' ▸ hX'

/-- **Theorem of page 116, uniqueness** (« `Φ` est bien déterminé par la connaissance de `S` »):
under H, two irredundant préfigures with finitely many vertices and the same support are equal;
`Φ` is the set of the `≪̊`-maximal elements of `S = supp° Φ` (`eq_maximal_ombIntSet`). The page
describes the intervals of `Φ` as the maximal intervals of `S`, as here, and its points in
another way, which is not formalised. -/
@[montpellier "156-8, 116"]
theorem eq_of_supp_eq (H : HypH L) {Φ Φ' : Set (Cell L)} (hΦ : IsPrefig Φ)
    (hΦ' : IsPrefig Φ') (hfin : (deltaF Φ).Finite) (hfin' : (deltaF Φ').Finite)
    (hirr : Irredundant Φ) (hirr' : Irredundant Φ') (h : supp Φ = supp Φ') : Φ = Φ' := by
  rw [eq_maximal_ombIntSet hΦ, eq_maximal_ombIntSet hΦ', ← supp_eq_ombIntSet H hΦ hfin hirr,
    ← supp_eq_ombIntSet H hΦ' hfin' hirr', h]

/-- A redundant vertex `c` of a préfigure is between two intervals `S_{a,c}`, `S_{c,b}` of `Φ`.
-/
theorem exists_glue {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) {c : L} (hc : IsRedundantVertex Φ c) :
    ∃ a b : L, ∃ (hac : a < c) (hcb : c < b), iv a c hac ∈ Φ ∧ iv c b hcb ∈ Φ := by
  obtain ⟨hch, hsub⟩ := isPrefig_iff_subset_canonFig.1 hΦ
  obtain ⟨-, X, hX, Y, hY, hXY, hXc, hYc, hcX, hcY⟩ := hc
  rcases X with x | ⟨⟨a, b⟩, hab⟩
  · exact (hXc (congrArg pt hcX.symm)).elim
  rcases Y with y | ⟨⟨d, e⟩, hde⟩
  · exact (hYc (congrArg pt hcY.symm)).elim
  have hiX := hsub hX
  have hiY := hsub hY
  rcases (hcX : c = a ∨ c = b) with rfl | rfl <;> rcases (hcY : c = d ∨ c = e) with h | h
  · subst h
    obtain rfl := eq_of_interstitial_lo hch hiX hiY
    exact (hXY rfl).elim
  · subst h
    exact ⟨d, b, hde, hab, hY, hX⟩
  · subst h
    exact ⟨a, e, hab, hde, hX, hY⟩
  · subst h
    obtain rfl := eq_of_interstitial_hi hch hiX hiY
    exact (hXY rfl).elim

theorem deltaF_finite {Φ : Set (Cell L)} (hfin : Φ.Finite) : (deltaF Φ).Finite := by
  refine hfin.biUnion fun X _ => ?_
  rcases X with x | s
  · exact Set.finite_singleton x
  · exact (Set.finite_singleton _).insert _

/-- **Theorem of page 116, existence**, by the page's route (the composition lemma of page
114, which « recolle les morceaux »): for every finite préfigure `Φ` there is a finite
irredundant préfigure `Φ'` with the same `cosupp°`, hence the same support. No hypothesis on
`L`. -/
@[montpellier "156-8, 115–116"]
theorem exists_irredundant {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) (hfin : Φ.Finite) :
    ∃ Φ' : Set (Cell L), Φ'.Finite ∧ IsPrefig Φ' ∧ Irredundant Φ' ∧ cosupp Φ' = cosupp Φ := by
  induction hn : Φ.ncard using Nat.strong_induction_on generalizing Φ with
  | _ n ih =>
  by_cases hirr : Irredundant Φ
  · exact ⟨Φ, hfin, hΦ, hirr, rfl⟩
  simp only [Irredundant, not_forall, not_not] at hirr
  obtain ⟨c, hc⟩ := hirr
  obtain ⟨a, b, hac, hcb, hA, hB⟩ := exists_glue hΦ hc
  set three : Set (Cell L) := {iv a c hac, pt c, iv c b hcb} with hthree
  have h3 : three ⊆ Φ := by
    rintro Z (rfl | rfl | rfl)
    exacts [hA, hc.1, hB]
  set Φ' := insert (iv a b (hac.trans hcb)) (Φ \ three) with hΦ'
  have hcos : cosupp Φ' = cosupp Φ := by
    rw [hΦ', Set.insert_eq, cosupp_union, ← cosupp_compose hac hcb, ← cosupp_union,
      Set.union_sdiff_cancel h3]
  have hpre : IsPrefig Φ' := by
    have hd : ∀ Z ∈ Φ \ three, dis (iv a b (hac.trans hcb)) Z := by
      intro Z hZ
      have : Z ∈ cosupp three := fun W hW =>
        (isPrefig_iff.1 hΦ W (h3 hW) Z hZ.1).resolve_left fun e => hZ.2 (e ▸ hW)
      rw [hthree, cosupp_compose hac hcb] at this
      exact this _ rfl
    rw [isPrefig_iff]
    rintro X (rfl | hX) Y (rfl | hY)
    · exact Or.inl rfl
    · exact Or.inr (hd Y hY)
    · exact Or.inr (dis_symm (hd X hX))
    · exact isPrefig_iff.1 hΦ X hX.1 Y hY.1
  have hfin' : Φ'.Finite := (hfin.sdiff).insert _
  have hcard3 : three.ncard = 3 := by
    rw [hthree, Set.ncard_insert_of_notMem, Set.ncard_pair]
    all_goals simp [hac.ne]
  have hlt : Φ'.ncard < n := by
    have h1 : Φ'.ncard ≤ (Φ \ three).ncard + 1 := Set.ncard_insert_le _ _
    have h2 := Set.ncard_sdiff_add_ncard_of_subset h3 hfin
    omega
  obtain ⟨Ψ, hΨfin, hΨ, hΨirr, hΨc⟩ := ih _ hlt hpre hfin' rfl
  exact ⟨Ψ, hΨfin, hΨ, hΨirr, hΨc.trans hcos⟩

/-- **Theorem of page 116, 1)**: under H, every constructible support `supp° Φ` (`Φ` a finite
préfigure) is `supp° Φ'` for a finite irredundant préfigure `Φ'`, unique, and then
`supp° Φ' = Omb° Φ'`, a disjoint union (`ombInt_disjoint`). -/
@[montpellier "156-8, 116"]
theorem constructible_support (H : HypH L) {Φ : Set (Cell L)} (hΦ : IsPrefig Φ)
    (hfin : Φ.Finite) :
    ∃ Φ' : Set (Cell L), Φ'.Finite ∧ IsPrefig Φ' ∧ Irredundant Φ' ∧ supp Φ = supp Φ' ∧
      supp Φ' = ombIntSet Φ' ∧ ∀ Φ'' : Set (Cell L), Φ''.Finite → IsPrefig Φ'' →
        Irredundant Φ'' → supp Φ = supp Φ'' → Φ'' = Φ' := by
  obtain ⟨Φ', hfin', hΦ', hirr', hc⟩ := exists_irredundant hΦ hfin
  have hs : supp Φ = supp Φ' := by rw [supp, supp, hc]
  refine ⟨Φ', hfin', hΦ', hirr', hs,
    supp_eq_ombIntSet H hΦ' (deltaF_finite hfin') hirr', fun Φ'' hfin'' hΦ'' hirr'' h => ?_⟩
  exact eq_of_supp_eq H hΦ'' hΦ' (deltaF_finite hfin'') (deltaF_finite hfin') hirr'' hirr'
    (h.symm.trans hs)

/-! ### Connected components (pages 102, 109 and 110) -/

/-- The connected component of `X` in `Φ`. -/
def comp (Φ : Set (Cell L)) (X : Cell L) : Set (Cell L) := {Y | IncPath Φ X Y}

theorem IncPath.mono_set {Φ Ψ : Set (Cell L)} (h : Φ ⊆ Ψ) {X Y : Cell L} (hp : IncPath Φ X Y) :
    IncPath Ψ X Y := by
  induction hp with
  | refl => exact .refl
  | tail _ hst ih => exact ih.tail ⟨h hst.1, h hst.2.1, hst.2.2⟩

theorem comp_subset {Φ : Set (Cell L)} {X : Cell L} (hX : X ∈ Φ) : comp Φ X ⊆ Φ :=
  fun _ h => IncPath.mem h hX

theorem incPath_comp {Φ : Set (Cell L)} {X Y : Cell L} (h : IncPath Φ X Y) :
    IncPath (comp Φ X) X Y := by
  induction h with
  | refl => exact .refl
  | tail hab hst ih => exact ih.tail ⟨hab, hab.tail hst, hst.2.2⟩

theorem isConn_comp {Φ : Set (Cell L)} (X : Cell L) : IsConn (comp Φ X) :=
  ⟨⟨X, .refl⟩, fun _ hY _ hZ => (incPath_comp hY).symm.trans (incPath_comp hZ)⟩

/-- Two distinct connected components of a préfigure are comparable for `<¹`. -/
theorem comp_lt1 {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) {X Y : Cell L} (hX : X ∈ Φ) (hY : Y ∈ Φ)
    (hne : ¬ IncPath Φ X Y) : Lt1 (comp Φ X) (comp Φ Y) ∨ Lt1 (comp Φ Y) (comp Φ X) := by
  have hs := Set.union_subset (comp_subset hX) (comp_subset hY)
  refine (components_iff (hΦ.mono (comp_subset hX)) (hΦ.mono (comp_subset hY)) (isConn_comp X)
    (isConn_comp Y) (Set.disjoint_left.2 fun Z h1 h2 => hne (h1.trans h2.symm))
    (hΦ.mono hs)).1 fun A hA B hB hp => hne (Relation.ReflTransGen.trans hA ((hp.mono_set hs).trans
      (IncPath.symm hB)))

theorem noCross_of_lt1 {Φ Ψ : Set (Cell L)} (h : Lt1 Φ Ψ) :
    ∀ X ∈ Φ, ∀ Y ∈ Ψ, ¬ (cle X Y ∨ cle Y X) :=
  (noCross_iff_lt1 h.1).2 h

/-- **Theorem of page 109, 3), first half**: for a set `𝒟` of connected préfigures, pairwise
comparable for `<¹`, the union `Φ_𝒟 = ⋃ 𝒟` is a disjoint union, a préfigure, and its connected
components are the members of `𝒟`. The page takes `𝒟` finite; it is not needed. -/
@[montpellier "156-8, 109"]
theorem sUnion_components {𝒟 : Set (Set (Cell L))} (hpre : ∀ C ∈ 𝒟, IsPrefig C)
    (hconn : ∀ C ∈ 𝒟, IsConn C) (hlt : ∀ C ∈ 𝒟, ∀ C' ∈ 𝒟, C ≠ C' → Lt1 C C' ∨ Lt1 C' C) :
    IsPrefig (⋃₀ 𝒟) ∧ (∀ C ∈ 𝒟, ∀ C' ∈ 𝒟, C ≠ C' → Disjoint C C') ∧
      ∀ C ∈ 𝒟, ∀ X ∈ C, comp (⋃₀ 𝒟) X = C := by
  refine ⟨?_, fun C hC C' hC' hne => ?_, fun C hC X hX => ?_⟩
  · rw [isPrefig_iff]
    rintro X ⟨C, hC, hX⟩ Y ⟨C', hC', hY⟩
    by_cases he : C = C'
    · subst he
      exact isPrefig_iff.1 (hpre C hC) X hX Y hY
    rcases hlt C hC C' hC' he with h | h
    · exact Or.inr (dis_iff_posLt.2 (Or.inl (h.1 X hX Y hY)))
    · exact Or.inr (dis_iff_posLt.2 (Or.inr (h.1 Y hY X hX)))
  · refine Set.disjoint_left.2 fun Z h1 h2 => ?_
    rcases hlt C hC C' hC' hne with h | h
    · exact posLt_irrefl Z (h.1 Z h1 Z h2)
    · exact posLt_irrefl Z (h.1 Z h2 Z h1)
  · have step : ∀ U ∈ C, ∀ V ∈ ⋃₀ 𝒟, (cle U V ∨ cle V U) → V ∈ C := by
      rintro U hU V ⟨C', hC', hV⟩ hi
      by_contra hVC
      have hne : C ≠ C' := fun e => hVC (e ▸ hV)
      rcases hlt C hC C' hC' hne with h | h
      · exact noCross_of_lt1 h U hU V hV hi
      · exact noCross_of_lt1 h V hV U hU hi.symm
    ext Y
    refine ⟨fun hY => ?_, fun hY => ((hconn C hC).2 X hX Y hY).mono_set
      (Set.subset_sUnion_of_mem hC)⟩
    refine (IncPath.iff_of_step (A := (· ∈ C)) (fun U V hUV => ⟨fun hU => step U hU V hUV.2.1
      hUV.2.2, fun hV => step V hV U hUV.1 hUV.2.2.symm⟩) hY).1 hX

/-- **Theorem of page 109, 3), bijectivity**: `𝒟 ↦ Φ_𝒟 = ⋃ 𝒟` is injective on the sets of
connected préfigures pairwise comparable for `<¹`, … -/
@[montpellier "156-8, 109"]
theorem sUnion_injective {𝒟 𝒟' : Set (Set (Cell L))} (hpre : ∀ C ∈ 𝒟, IsPrefig C)
    (hconn : ∀ C ∈ 𝒟, IsConn C) (hlt : ∀ C ∈ 𝒟, ∀ C' ∈ 𝒟, C ≠ C' → Lt1 C C' ∨ Lt1 C' C)
    (hpre' : ∀ C ∈ 𝒟', IsPrefig C) (hconn' : ∀ C ∈ 𝒟', IsConn C)
    (hlt' : ∀ C ∈ 𝒟', ∀ C' ∈ 𝒟', C ≠ C' → Lt1 C C' ∨ Lt1 C' C) (h : ⋃₀ 𝒟 = ⋃₀ 𝒟') :
    𝒟 = 𝒟' := by
  have key : ∀ {𝒟 𝒟' : Set (Set (Cell L))}, (∀ C ∈ 𝒟, IsConn C) →
      (∀ C ∈ 𝒟, ∀ X ∈ C, comp (⋃₀ 𝒟) X = C) → (∀ C ∈ 𝒟', ∀ X ∈ C, comp (⋃₀ 𝒟') X = C) →
      ⋃₀ 𝒟 = ⋃₀ 𝒟' → 𝒟 ⊆ 𝒟' := by
    intro 𝒟 𝒟' hc h1 h2 h C hC
    obtain ⟨X, hX⟩ := (hc C hC).1
    obtain ⟨C', hC', hX'⟩ := (h ▸ Set.mem_sUnion_of_mem hX hC : X ∈ ⋃₀ 𝒟')
    rw [← h1 C hC X hX, h, h2 C' hC' X hX']
    exact hC'
  have c1 := (sUnion_components hpre hconn hlt).2.2
  have c2 := (sUnion_components hpre' hconn' hlt').2.2
  exact Set.Subset.antisymm (key hconn c1 c2 h) (key hconn' c2 c1 h.symm)

/-- **Theorem of page 109, 3), surjectivity**: … and every préfigure is the union of its
connected components, which are connected préfigures pairwise comparable for `<¹`. -/
@[montpellier "156-8, 109"]
theorem exists_components {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) :
    ∃ 𝒟 : Set (Set (Cell L)), (∀ C ∈ 𝒟, IsPrefig C) ∧ (∀ C ∈ 𝒟, IsConn C) ∧
      (∀ C ∈ 𝒟, ∀ C' ∈ 𝒟, C ≠ C' → Lt1 C C' ∨ Lt1 C' C) ∧ ⋃₀ 𝒟 = Φ := by
  refine ⟨comp Φ '' Φ, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact hΦ.mono (comp_subset hX)
  · rintro _ ⟨X, -, rfl⟩
    exact isConn_comp X
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hne
    refine comp_lt1 hΦ hX hY fun hp => hne ?_
    ext Z
    exact ⟨fun h => hp.symm.trans h, fun h => hp.trans h⟩
  · refine Set.Subset.antisymm (Set.sUnion_subset ?_) fun X hX => ⟨_, ⟨X, hX, rfl⟩, .refl⟩
    rintro _ ⟨X, hX, rfl⟩
    exact comp_subset hX

/-- **Theorem of page 110, 4), closed part**: `Φ_𝒟` is closed iff its components are. Open
préfigures are not formalised. -/
@[montpellier "156-8, 110"]
theorem isClosedPart_sUnion_iff {𝒟 : Set (Set (Cell L))} (hpre : ∀ C ∈ 𝒟, IsPrefig C)
    (hconn : ∀ C ∈ 𝒟, IsConn C) (hlt : ∀ C ∈ 𝒟, ∀ C' ∈ 𝒟, C ≠ C' → Lt1 C C' ∨ Lt1 C' C) :
    IsClosedPart (⋃₀ 𝒟) ↔ ∀ C ∈ 𝒟, IsClosedPart C := by
  have hc := (sUnion_components hpre hconn hlt).2.2
  constructor
  · intro h C hC X hX Y hYX
    have hY := h X (Set.mem_sUnion_of_mem hX hC) Y hYX
    rw [← hc C hC X hX]
    exact IncPath.step (Set.mem_sUnion_of_mem hX hC) hY (Or.inr hYX)
  · rintro h X ⟨C, hC, hX⟩ Y hYX
    exact Set.mem_sUnion_of_mem (h C hC X hX Y hYX) hC

/-! ### Finite figures are flags of flags (page 98) -/

theorem canonFig_finite {T : Set L} (hT : T.Finite) : (canonFig T).Finite := by
  refine ((hT.image pt).union (((hT.prod hT).preimage
    Subtype.val_injective.injOn).image Sum.inr)).subset ?_
  rintro (x | s) hX
  · exact Or.inl ⟨x, hX, rfl⟩
  · exact Or.inr ⟨s, ⟨hX.1, hX.2.1⟩, rfl⟩

theorem prefigConn_empty (T : Set L) : prefigConn T ∅ = canonFig T := by
  simp [prefigConn]

theorem isConn_canonFig {T : Set L} (hT : IsChain (· ≤ ·) T) (hfin : T.Finite)
    (hne : T.Nonempty) : IsConn (canonFig T) :=
  prefigConn_empty T ▸ isConn_prefigConn hT hfin hne (Set.empty_subset _)

theorem lt1_canonFig {T T' : Set L} (h : FlagLt T T') : Lt1 (canonFig T) (canonFig T') := by
  have hlt : ∀ X ∈ canonFig T, ∀ Y ∈ canonFig T', hi X < lo Y := fun X hX Y hY =>
    h _ (lo_hi_mem_of_interstitial hX).2 _ (lo_hi_mem_of_interstitial hY).1
  refine ⟨fun X hX Y hY => posLt_iff.2 ⟨(hlt X hX Y hY).le, ?_⟩, fun X hX Y hY he =>
    (lt_irrefl _ (he ▸ hlt X hX Y hY)).elim⟩
  rintro rfl
  exact lt_irrefl _ ((hlt X hX X hY).trans_le (lo_le_hi X))

theorem flagLt_of_lt1 {T T' : Set L} (h : Lt1 (canonFig T) (canonFig T')) : FlagLt T T' :=
  fun t ht t' ht' => h.1 (pt t) ht (pt t') ht'

/-- A flag of non-empty finite flags (an element of `Drap(Drap*(L))`, page 98, without the
finiteness of the family): finite non-empty flags, pairwise comparable for `<`. -/
def IsFlagOfFlags (𝒯 : Set (Set L)) : Prop :=
  (∀ T ∈ 𝒯, T.Finite ∧ T.Nonempty ∧ IsChain (· ≤ ·) T) ∧
    ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → FlagLt T T' ∨ FlagLt T' T

/-- The figure `F_𝒯 = ⋃_{T ∈ 𝒯} F_T` of page 98. -/
@[montpellier "156-8, 98"]
def figOf (𝒯 : Set (Set L)) : Set (Cell L) := ⋃ T ∈ 𝒯, canonFig T

theorem figOf_eq_sUnion (𝒯 : Set (Set L)) : figOf 𝒯 = ⋃₀ (canonFig '' 𝒯) :=
  (Set.sUnion_image canonFig 𝒯).symm

theorem flagOfFlags_hyps {𝒯 : Set (Set L)} (h : IsFlagOfFlags 𝒯) :
    (∀ C ∈ canonFig '' 𝒯, IsPrefig C) ∧ (∀ C ∈ canonFig '' 𝒯, IsConn C) ∧
      ∀ C ∈ canonFig '' 𝒯, ∀ C' ∈ canonFig '' 𝒯, C ≠ C' → Lt1 C C' ∨ Lt1 C' C := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨T, hT, rfl⟩
    exact isPrefig_canonFig (h.1 T hT).2.2
  · rintro _ ⟨T, hT, rfl⟩
    exact isConn_canonFig (h.1 T hT).2.2 (h.1 T hT).1 (h.1 T hT).2.1
  · rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ hne
    rcases h.2 T hT T' hT' fun e => hne (e ▸ rfl) with h' | h'
    · exact Or.inl (lt1_canonFig h')
    · exact Or.inr (lt1_canonFig h')

/-- **Theorem of page 98**, first part: for a flag of non-empty finite flags `𝒯`, `F_𝒯` is a
figure (a préfigure closed for `≤`), finite when `𝒯` is. -/
@[montpellier "156-8, 98"]
theorem figOf_isFigure {𝒯 : Set (Set L)} (h : IsFlagOfFlags 𝒯) :
    IsPrefig (figOf 𝒯) ∧ IsClosedPart (figOf 𝒯) ∧ (𝒯.Finite → (figOf 𝒯).Finite) := by
  obtain ⟨h1, h2, h3⟩ := flagOfFlags_hyps h
  rw [figOf_eq_sUnion]
  refine ⟨(sUnion_components h1 h2 h3).1, (isClosedPart_sUnion_iff h1 h2 h3).2 ?_,
    fun hf => (hf.image _).sUnion ?_⟩
  · rintro _ ⟨T, -, rfl⟩
    exact isClosedPart_canonFig T
  · rintro _ ⟨T, hT, rfl⟩
    exact canonFig_finite (h.1 T hT).1

/-- **Theorem of page 98**, injectivity of `𝒯 ↦ F_𝒯`. -/
@[montpellier "156-8, 98"]
theorem figOf_injective {𝒯 𝒯' : Set (Set L)} (h : IsFlagOfFlags 𝒯) (h' : IsFlagOfFlags 𝒯')
    (he : figOf 𝒯 = figOf 𝒯') : 𝒯 = 𝒯' := by
  obtain ⟨h1, h2, h3⟩ := flagOfFlags_hyps h
  obtain ⟨h1', h2', h3'⟩ := flagOfFlags_hyps h'
  rw [figOf_eq_sUnion, figOf_eq_sUnion] at he
  have hinj : Function.Injective (canonFig (L := L)) := fun T T' e => by
    rw [← deltaF_canonFig T, e, deltaF_canonFig]
  exact Set.image_injective.2 hinj (sUnion_injective h1 h2 h3 h1' h2' h3' he)

/-- **Theorem of page 98**, surjectivity, by the page's indication: the `F_T` are recovered as
the connected components of the figure, and these are of the form `F_T` (here by the theorem
of page 108, a connected closed préfigure being `Φ_{T,∅} = F_T`). -/
@[montpellier "156-8, 98"]
theorem exists_figOf {F : Set (Cell L)} (hF : IsPrefig F) (hc : IsClosedPart F)
    (hfin : F.Finite) : ∃ 𝒯 : Set (Set L), 𝒯.Finite ∧ IsFlagOfFlags 𝒯 ∧ F = figOf 𝒯 := by
  obtain ⟨𝒟, h1, h2, h3, hU⟩ := exists_components hF
  have hcl := (isClosedPart_sUnion_iff h1 h2 h3).1 (hU ▸ hc)
  have hsub : ∀ C ∈ 𝒟, C ⊆ F := fun C hC => hU ▸ Set.subset_sUnion_of_mem hC
  have hfC : ∀ C ∈ 𝒟, (deltaF C).Finite := fun C hC => deltaF_finite (hfin.subset (hsub C hC))
  have hcan : ∀ C ∈ 𝒟, C = canonFig (deltaF C) := by
    intro C hC
    obtain ⟨α, hα, he⟩ := eq_prefigConn_of_isConn (h1 C hC) (h2 C hC)
    have hch := (isPrefig_iff_subset_canonFig.1 (h1 C hC)).1
    have h0 : α = ∅ := (isClosedPart_prefigConn_iff hch (hfC C hC) hα).1 (he ▸ hcl C hC)
    rw [h0, prefigConn_empty] at he
    exact he
  refine ⟨deltaF '' 𝒟, ((hfin.finite_subsets.subset hsub).image _), ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨X, hX⟩ := (h2 C hC).1
    exact ⟨hfC C hC, ⟨lo X, mem_deltaF.2 ⟨X, hX, lo_mem_verts X⟩⟩,
      (isPrefig_iff_subset_canonFig.1 (h1 C hC)).1⟩
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨C', hC', rfl⟩ hne
    rcases h3 C hC C' hC' fun e => hne (e ▸ rfl) with h | h
    · rw [hcan C hC, hcan C' hC'] at h
      exact Or.inl (flagLt_of_lt1 h)
    · rw [hcan C hC, hcan C' hC'] at h
      exact Or.inr (flagLt_of_lt1 h)
  · rw [figOf_eq_sUnion, ← hU, Set.image_image]
    congr 1
    refine Set.ext fun C => ⟨fun hC => ⟨C, hC, (hcan C hC).symm⟩, ?_⟩
    rintro ⟨C', hC', rfl⟩
    change canonFig (deltaF C') ∈ 𝒟
    rw [← hcan C' hC']
    exact hC'

end Prefigures

/-! ### The lemma of page 107 read one-sidedly -/

/-- The lemma of page 107 as transcribed, with « `Φ ≤_pos Ψ` » alone (« `Φ <_pos Ψ` » in the
second transcription), is false by symmetry: on `ℕ`, `Φ = {P_1}` and `Ψ = {P_0}` are disjoint
connected préfigures with union a préfigure, and neither `Φ <_pos Ψ` nor `Φ = Ψ`. The corrected
statement, with the alternative, is `union_isPrefig_iff`. -/
theorem union_isPrefig_one_sided_false :
    ∃ Φ Ψ : Set (Cell ℕ), IsPrefig Φ ∧ IsPrefig Ψ ∧ IsConn Φ ∧ IsConn Ψ ∧ Disjoint Φ Ψ ∧
      IsPrefig (Φ ∪ Ψ) ∧ ¬ PosLtSet Φ Ψ ∧ Φ ≠ Ψ := by
  have hsing : ∀ X : Cell ℕ, IsPrefig {X} ∧ IsConn {X} := fun X =>
    ⟨fun _ h1 _ h2 => h1 ▸ h2 ▸ compat_refl _, ⟨X, rfl⟩, fun _ h1 _ h2 => by
      rw [Set.mem_singleton_iff] at h1 h2
      subst h1 h2
      exact .refl⟩
  refine ⟨{pt 1}, {pt 0}, (hsing _).1, (hsing _).1, (hsing _).2, (hsing _).2, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [isPrefig_iff]
    rintro X (rfl | rfl) Y (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr Nat.zero_lt_one)
    · exact Or.inr (Or.inl Nat.zero_lt_one)
    · exact Or.inl rfl
  · intro h
    have : (1 : ℕ) < 0 := h (pt 1) rfl (pt 0) rfl
    omega
  · simp

end Grothendieck.Folder156_8
