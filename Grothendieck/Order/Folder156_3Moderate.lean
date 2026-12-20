/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_3
import Grothendieck.Attr

/-!
# Folder 156-3, closed moderate parts (pages 17–19) and moderate parts (pages 27–29)

The modernised reading `transcripts/156-3/156-3.modern.tex` (chapter III of *Vers une
géométrie des formes*) studies, in a tronçon ordonné `𝓛`, the parts that are finite unions of
pseudo-tronçons in moderate relative position. This file treats the four statements of pages
18–29 left open in `Folder156_3.lean`, in the order of the pages, with the encoding `PT` of a
pseudo-tronçon by its ends, the moderate position `PT.Moderate` (`∂T ∪ ∂T'` a chain, page 26)
and `≪` in its second form of page 27 (`Ll`, which is `PT.CondB` on pseudo-tronçons).

## Main results

* `PT.thm18_unique`, `PT.thm18_comps` — the Théorème of page 18, 1°: a closed moderate part
  `X = ⋃ T_i` (a finite set of closed pseudo-tronçons, pairwise disjoint and in moderate
  position, `PT.ModFam`) determines its components, which are the maximal pseudo-tronçons
  contained in `X`;
* `PT.thm18_frontier`, `PT.union_eq_empty_iff` — page 18, 2° and its margin: with
  `Ẋ = ⋃ Ṫ_i`, `Ẋ = ∅` iff `X = ∅` or `X = 𝓛`; `X = ∅` iff `I = ∅`;
* `PT.prop19_inter`, `PT.prop19_sup` — the Proposition of page 19: for `X`, `Y` closed
  moderate parts in moderate relative position, `X ∩ Y` is a closed moderate part, `X` and `Y`
  have a least upper bound `X ∪_mod Y` among closed moderate parts, and both have their
  frontier in `Ẋ ∪ Ẏ`; `PT.prop19_inter_family`, `PT.prop19_sup_family` — the same for a
  finite family;
* `PT.prop27` — the Proposition of page 27: two pseudo-tronçons in moderate position meet in
  the empty set or in a pseudo-tronçon, with `∂(T ∩ T') ⊂ ∂T ∪ ∂T'`;
* `PT.prop29`, `PT.prop29_comps`, `PT.flag_pairwiseDisjoint` — the Proposition of page 29:
  `Φ ↦ X_Φ` is injective on the finite flags of `(Tr(𝓛), ≪)`; the members of `Φ` are the
  maximal pseudo-tronçons in `X_Φ`; the union is disjoint.

## Implementation notes

The proofs. None of the four statements is proved on the page (page 27: « Immédiat »). The
key step is the reading's footnote to page 29: a convex part of `X_Φ` meeting two members
`A ≪ B` of `Φ` would contain a point between `A` and the next member, which lies in no
member (`not_ll_of_meets`, by a `≪`-minimal choice of the next member). Uniqueness on pages
18 and 29 follows (`eq_of_sUnion_eq`), once two disjoint closed pseudo-tronçons in moderate
position are seen to be `≪`-comparable (`PT.ll_or_ll_of_closed`, the reading's footnote to
page 18: range their ends in a chain). The intersections of page 19 are those of page 27
(`PT.exists_inter`: from the larger lower end to the smaller upper end); this needs no axiom
of tronçon. For the borne supérieure we follow the margin of page 19 as the second
transcription reads it, « double récurrence sur nb de comp. conn. de `X` et de `Y` »: by
induction on the number of components, two components that meet are replaced by their hull
(`PT.exists_hull`, `PT.exists_modSup`), the minimality coming again from `not_ll_of_meets`.
The axioms of tronçon used: density (c)) and directedness (b)), so that pseudo-tronçons are
non-empty and the hull of a part without lower end stays below everything above it.

What differs from the page. The moderate relative position of two closed moderate parts is
read on all the ends of their components (page 26) rather than on `Ẋ ∪ Ẏ` (page 18): the two
differ only by extreme elements of `𝓛`, which are comparable to everything. The frontier `Ṫ` of
a closed pseudo-tronçon (`PT.frontier`) is its set of ends, an extreme element of `𝓛` being left
out unless it is the whole of `T`, as on pages 17 and 29. `X ∪_mod Y` is proved least among
closed moderate parts; our transcription writes « des parties modérées » for two parts and
« des parties fermées modérées » for a family, the second transcription « parties modérées
ordonnées par l'inclusion ». The statement of page 29 is made on parts of `𝓛`: the encoding
`PT` of a pseudo-tronçon by its ends is not unique (an end may be an extreme element of `𝓛`),
so injectivity is stated for flags of subsets.

The two transcriptions. Page 18: ours « `I` est unique », the second « `I` est l'unique »; in
2°, the struck words before « `X = L` » are illegible in ours, « `I = ∅` ou » in the second.
Page 19: the second transcription calls the family statement « Cor », reads the margin as the
start of a proof by induction (« Dém double récurrence … »), and a second margin, « toute partie
modérée en pos. rel. avec `X` et `Y` l'est avec `X ∩ Y` et `X ∪_mod Y` » (here: no new end); ours
reads both margins only in fragments. Page 17, the second transcription reads in full the
intersection of two closed « tronçons larges » in moderate position, empty or a closed one,
with frontier in the union of the frontiers, which is `PT.exists_inter` for closed
pseudo-tronçons. Page 27: ours « Si il faut que … », the second « Ça implique … » (see
`Folder156_3.lean`). Page 29: both read « Drap^*_≪(Tr(L)) » with an illegible word after
« y inclus »; the empty flag is admitted.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter III, Folder 156-3, pp. 17–19,
  24–29 (reading `transcripts/156-3/156-3.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_3

open Set

section Chains

variable {α : Type*} [PartialOrder α]

/-- `A ≪ B`, for parts of `𝓛`, in the second form of page 27: some `x` with `A ⊂ 𝓛_{<x}` and
`B ⊂ 𝓛_{>x}`. On pseudo-tronçons it is `PT.CondB`. -/
def Ll (A B : Set α) : Prop := ∃ x, (∀ a ∈ A, a < x) ∧ ∀ b ∈ B, x < b

theorem ll_trans {A B C : Set α} (hB : B.Nonempty) (h1 : Ll A B) (h2 : Ll B C) : Ll A C := by
  obtain ⟨x, hx1, hx2⟩ := h1
  obtain ⟨y, hy1, hy2⟩ := h2
  obtain ⟨b, hb⟩ := hB
  exact ⟨y, fun a ha => (hx1 a ha).trans ((hx2 b hb).trans (hy1 b hb)), hy2⟩

theorem ll_irrefl {A : Set α} (hA : A.Nonempty) : ¬ Ll A A := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨a, ha⟩ := hA
  exact lt_asymm (h1 a ha) (h2 a ha)

/-- A finite set of non-empty convex parts of `𝓛`, totally ordered by `≪`: the shape of a flag
of page 29, and of the components of a closed moderate part (page 18). -/
def IsLlChain (Φ : Set (Set α)) : Prop :=
  Φ.Finite ∧ (∀ A ∈ Φ, A.Nonempty ∧ A.OrdConnected) ∧
    ∀ A ∈ Φ, ∀ B ∈ Φ, A ≠ B → Ll A B ∨ Ll B A

variable {Φ Ψ : Set (Set α)} {S A B : Set α}

/-- The argument of the reading's footnote to page 29: a convex part `S` of `⋃ Φ` cannot meet
two members `A ≪ B` of `Φ`, for it would contain a point between `A` and the next member,
which lies in no member. -/
theorem not_ll_of_meets (hΦ : IsLlChain Φ) (hS : S.OrdConnected) (hSX : S ⊆ ⋃₀ Φ)
    (hA : A ∈ Φ) (hB : B ∈ Φ) (hAB : Ll A B) (hSA : (S ∩ A).Nonempty)
    (hSB : (S ∩ B).Nonempty) : False := by
  obtain ⟨hfin, hne, hcmp⟩ := hΦ
  have : Finite Φ := hfin.to_subtype
  let r : Φ → Φ → Prop := fun P Q => Ll P.val Q.val
  have : IsTrans Φ r := ⟨fun _ Q _ h1 h2 => ll_trans (hne Q.val Q.property).1 h1 h2⟩
  have : Std.Irrefl r := ⟨fun P h => ll_irrefl (hne P.val P.property).1 h⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨s, hsS, hsA⟩ := hSA
  obtain ⟨s', hs'S, hs'B⟩ := hSB
  let C : Set Φ := {K | Ll A K.val ∧ (K.val = B ∨ Ll K.val B)}
  obtain ⟨M, hMC, hmin⟩ := wf.has_min C ⟨⟨B, hB⟩, hAB, Or.inl rfl⟩
  obtain ⟨⟨x, hx1, hx2⟩, hMB⟩ := hMC
  obtain ⟨m, hm⟩ := (hne M.val M.property).1
  have hsx : s < x := hx1 s hsA
  have hxs' : x < s' := by
    rcases hMB with e | ⟨y, hy1, hy2⟩
    · exact hx2 s' (e ▸ hs'B)
    · exact (hx2 m hm).trans ((hy1 m hm).trans (hy2 s' hs'B))
  obtain ⟨K, hK, hxK⟩ := mem_sUnion.1 (hSX (hS.out hsS hs'S ⟨hsx.le, hxs'.le⟩))
  have hAK : Ll A K := by
    rcases eq_or_ne A K with rfl | hne'
    · exact absurd (hx1 x hxK) (lt_irrefl x)
    rcases hcmp A hA K hK hne' with h | ⟨z, hz1, hz2⟩
    · exact h
    · exact absurd ((hz1 x hxK).trans (hz2 s hsA)) (lt_asymm hsx)
  have hKM : Ll K M.val := by
    rcases eq_or_ne K M.val with e | hne'
    · exact absurd (hx2 x (e ▸ hxK)) (lt_irrefl x)
    rcases hcmp K hK M.val M.property hne' with h | ⟨w, hw1, hw2⟩
    · exact h
    · exact absurd ((hx2 m hm).trans ((hw1 m hm).trans (hw2 x hxK))) (lt_irrefl x)
  refine hmin ⟨K, hK⟩ ⟨hAK, Or.inr ?_⟩ hKM
  rcases hMB with e | h
  · exact e ▸ hKM
  · exact ll_trans ⟨m, hm⟩ hKM h

/-- A convex part of `⋃ Φ` meeting a member `A` of `Φ` lies in `A`. -/
theorem subset_of_meets (hΦ : IsLlChain Φ) (hS : S.OrdConnected) (hSX : S ⊆ ⋃₀ Φ)
    (hA : A ∈ Φ) (hSA : (S ∩ A).Nonempty) : S ⊆ A := by
  intro s' hs'
  by_contra hs'A
  obtain ⟨B, hB, hs'B⟩ := mem_sUnion.1 (hSX hs')
  have hAB : A ≠ B := fun e => hs'A (e ▸ hs'B)
  rcases hΦ.2.2 A hA B hB hAB with h | h
  · exact not_ll_of_meets hΦ hS hSX hA hB h hSA ⟨s', hs', hs'B⟩
  · exact not_ll_of_meets hΦ hS hSX hB hA h ⟨s', hs', hs'B⟩ hSA

theorem mem_of_sUnion_eq (hΦ : IsLlChain Φ) (hΨ : IsLlChain Ψ) (e : ⋃₀ Φ = ⋃₀ Ψ)
    (hA : A ∈ Ψ) : A ∈ Φ := by
  obtain ⟨⟨a, ha⟩, hAc⟩ := hΨ.2.1 A hA
  have hAX : A ⊆ ⋃₀ Φ := e ▸ subset_sUnion_of_mem hA
  obtain ⟨B, hB, haB⟩ := mem_sUnion.1 (hAX ha)
  have h1 : A ⊆ B := subset_of_meets hΦ hAc hAX hB ⟨a, ha, haB⟩
  have hBX : B ⊆ ⋃₀ Ψ := e ▸ subset_sUnion_of_mem hB
  have h2 : B ⊆ A := subset_of_meets hΨ (hΦ.2.1 B hB).2 hBX hA ⟨a, haB, ha⟩
  exact (h1.antisymm h2) ▸ hB

/-- Two `≪`-chains with the same union are equal. -/
theorem eq_of_sUnion_eq (hΦ : IsLlChain Φ) (hΨ : IsLlChain Ψ) (e : ⋃₀ Φ = ⋃₀ Ψ) : Φ = Ψ :=
  Set.ext fun _ => ⟨mem_of_sUnion_eq hΨ hΦ e.symm, mem_of_sUnion_eq hΦ hΨ e⟩

/-- The members of a `≪`-chain are the maximal parts, among a class `P` of non-empty convex
parts containing them, that are contained in its union. -/
theorem mem_iff_maximal (hΦ : IsLlChain Φ) {P : Set α → Prop} (hP : ∀ A ∈ Φ, P A)
    (hP' : ∀ B, P B → B.Nonempty ∧ B.OrdConnected) :
    A ∈ Φ ↔ P A ∧ A ⊆ ⋃₀ Φ ∧ ∀ B, P B → B ⊆ ⋃₀ Φ → A ⊆ B → B = A := by
  constructor
  · intro hA
    refine ⟨hP A hA, subset_sUnion_of_mem hA, fun B hB hBX hAB => ?_⟩
    obtain ⟨a, ha⟩ := (hΦ.2.1 A hA).1
    exact (subset_of_meets hΦ (hP' B hB).2 hBX hA ⟨a, hAB ha, ha⟩).antisymm hAB
  · rintro ⟨hA, hAX, hmax⟩
    obtain ⟨a, ha⟩ := (hP' A hA).1
    obtain ⟨B, hB, haB⟩ := mem_sUnion.1 (hAX ha)
    have hAB : A ⊆ B := subset_of_meets hΦ (hP' A hA).2 hAX hB ⟨a, ha, haB⟩
    exact (hmax B (hP B hB) (subset_sUnion_of_mem hB) hAB) ▸ hB

end Chains

section PseudoTroncons

namespace PT

variable {α : Type*} [PartialOrder α] {T T' A B W : PT α} {x : α}

/-- `T` is closed (pages 17 and 24): it contains its ends. A closed pseudo-tronçon is a point
or a sub-tronçon `[a, b]`, `𝓛_{≤a}`, `𝓛_{≥b}`, `𝓛`. -/
def Closed (T : PT α) : Prop := T.loIn ∧ T.hiIn

/-- The frontier `Ṫ` of a closed pseudo-tronçon (pages 17, 18, 29): its ends, an extreme element
of `𝓛` being left out unless `T` is that point. -/
def frontier (T : PT α) : Set α := {e | e ∈ T.ends ∧ (¬ (IsBot e ∨ IsTop e) ∨ T.carrier = {e})}

/-- `𝓛` itself, as a closed pseudo-tronçon. -/
def univ' : PT α := ⟨none, True, none, True⟩

theorem ordConnected_carrier (T : PT α) : T.carrier.OrdConnected := by
  refine ⟨fun x hx y hy z hz => ⟨fun c hc => ?_, fun d hd => ?_⟩⟩
  · rcases hx.1 c hc with h | ⟨hin, rfl⟩
    · exact Or.inl (h.trans_le hz.1)
    · exact hz.1.lt_or_eq.imp id fun e => ⟨hin, e⟩
  · rcases hy.2 d hd with h | ⟨hin, rfl⟩
    · exact Or.inl (hz.2.trans_lt h)
    · exact hz.2.lt_or_eq.imp id fun e => ⟨hin, e⟩

/-- In a tronçon a pseudo-tronçon is non-empty. -/
theorem nonempty_carrier (h : Troncon α) (hT : T.Valid) : T.carrier.Nonempty := by
  cases hlo : T.lo with
  | some c => exact exists_mem_of_lo h.dense hT hlo
  | none =>
    cases hhi : T.hi with
    | some d => exact exists_mem_of_hi h.dense hT hhi
    | none =>
      obtain ⟨x, -, -⟩ := h.card
      exact ⟨x, fun c hc => by simp [hlo] at hc, fun d hd => by simp [hhi] at hd⟩

/-- Data with a point are a pseudo-tronçon. -/
theorem valid_of_nonempty (hT : T.carrier.Nonempty) : T.Valid := by
  obtain ⟨x, h1, h2⟩ := hT
  refine ⟨fun c d hc hd => ?_, fun _ d hd => ?_, fun _ c hc => ?_⟩
  · rcases h1 c hc with h | ⟨i, rfl⟩ <;> rcases h2 d hd with h' | ⟨i', rfl⟩
    · exact Or.inl (h.trans h')
    · exact Or.inl h
    · exact Or.inl h'
    · exact Or.inr ⟨rfl, i, i'⟩
  · rcases h2 d hd with h | ⟨i, -⟩
    · exact Or.inr ⟨x, h⟩
    · exact Or.inl i
  · rcases h1 c hc with h | ⟨i, -⟩
    · exact Or.inr ⟨x, h⟩
    · exact Or.inl i

theorem mem_of_closed (hT : T.Closed) :
    x ∈ T.carrier ↔ (∀ c, T.lo = some c → c ≤ x) ∧ ∀ d, T.hi = some d → x ≤ d :=
  ⟨fun h => ⟨fun _ hc => le_of_mem_lo h hc, fun _ hd => le_of_mem_hi h hd⟩, fun h =>
    ⟨fun c hc => (h.1 c hc).lt_or_eq.imp id fun e => ⟨hT.1, e⟩,
      fun d hd => (h.2 d hd).lt_or_eq.imp id fun e => ⟨hT.2, e⟩⟩⟩

theorem lo_mem (hT : T.Valid) (cT : T.Closed) {c : α} (hc : T.lo = some c) : c ∈ T.carrier := by
  refine (mem_of_closed cT).2 ⟨fun c' hc' => (Option.some_injective _ (hc.symm.trans hc')).ge,
    fun d hd => ?_⟩
  rcases hT.both c d hc hd with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem hi_mem (hT : T.Valid) (cT : T.Closed) {d : α} (hd : T.hi = some d) : d ∈ T.carrier := by
  refine (mem_of_closed cT).2 ⟨fun c hc => ?_,
    fun d' hd' => (Option.some_injective _ (hd.symm.trans hd')).le⟩
  rcases hT.both c d hc hd with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

/-- The ends of a pseudo-tronçon form a chain. -/
theorem cmp_ends_self (hT : T.Valid) : ∀ x ∈ T.ends, ∀ y ∈ T.ends, Cmp x y := by
  have hcd : ∀ c d, T.lo = some c → T.hi = some d → c ≤ d := fun c d hc hd =>
    (hT.both c d hc hd).elim le_of_lt fun h => h.1.le
  rintro x (hx | hx) y (hy | hy)
  · exact Or.inl (Option.some_injective _ (hx.symm.trans hy)).le
  · exact Or.inl (hcd x y hx hy)
  · exact Or.inr (hcd y x hy hx)
  · exact Or.inl (Option.some_injective _ (hx.symm.trans hy)).le

/-! ### Intersection (page 27, and page 17 for closed ones) -/

theorem exists_lo_inter (T T' : PT α)
    (hc : ∀ c c', T.lo = some c → T'.lo = some c' → Cmp c c') :
    ∃ (lo : Option α) (lin : Prop), (lo = T.lo ∨ lo = T'.lo) ∧ (T.loIn → T'.loIn → lin) ∧
      ∀ x, (∀ c, lo = some c → c < x ∨ (lin ∧ c = x)) ↔
        (∀ c, T.lo = some c → c < x ∨ (T.loIn ∧ c = x)) ∧
          (∀ c, T'.lo = some c → c < x ∨ (T'.loIn ∧ c = x)) := by
  cases h1 : T.lo with
  | none => exact ⟨T'.lo, T'.loIn, Or.inr rfl, fun _ h => h, fun x => by simp⟩
  | some c =>
    cases h2 : T'.lo with
    | none => exact ⟨some c, T.loIn, Or.inl rfl, fun h _ => h, fun x => by simp⟩
    | some c' =>
      rcases hc c c' h1 h2 with h | h <;> rcases h.lt_or_eq with h | rfl
      · refine ⟨some c', T'.loIn, Or.inr rfl, fun _ h => h, fun x => ?_⟩
        simp only [Option.some.injEq, forall_eq']
        refine ⟨fun h' => ⟨?_, h'⟩, fun h' => h'.2⟩
        rcases h' with h' | ⟨-, rfl⟩
        · exact Or.inl (h.trans h')
        · exact Or.inl h
      · exact ⟨some c, T.loIn ∧ T'.loIn, Or.inl rfl, fun a b => ⟨a, b⟩, fun x => by
          simp only [Option.some.injEq, forall_eq']; tauto⟩
      · refine ⟨some c, T.loIn, Or.inl rfl, fun h _ => h, fun x => ?_⟩
        simp only [Option.some.injEq, forall_eq']
        refine ⟨fun h' => ⟨h', ?_⟩, fun h' => h'.1⟩
        rcases h' with h' | ⟨-, rfl⟩
        · exact Or.inl (h.trans h')
        · exact Or.inl h
      · exact ⟨some c', T.loIn ∧ T'.loIn, Or.inl rfl, fun a b => ⟨a, b⟩, fun x => by
          simp only [Option.some.injEq, forall_eq']; tauto⟩

theorem exists_hi_inter (T T' : PT α)
    (hc : ∀ d d', T.hi = some d → T'.hi = some d' → Cmp d d') :
    ∃ (hi : Option α) (hin : Prop), (hi = T.hi ∨ hi = T'.hi) ∧ (T.hiIn → T'.hiIn → hin) ∧
      ∀ x, (∀ d, hi = some d → x < d ∨ (hin ∧ x = d)) ↔
        (∀ d, T.hi = some d → x < d ∨ (T.hiIn ∧ x = d)) ∧
          (∀ d, T'.hi = some d → x < d ∨ (T'.hiIn ∧ x = d)) := by
  cases h1 : T.hi with
  | none => exact ⟨T'.hi, T'.hiIn, Or.inr rfl, fun _ h => h, fun x => by simp⟩
  | some d =>
    cases h2 : T'.hi with
    | none => exact ⟨some d, T.hiIn, Or.inl rfl, fun h _ => h, fun x => by simp⟩
    | some d' =>
      rcases hc d d' h1 h2 with h | h <;> rcases h.lt_or_eq with h | rfl
      · refine ⟨some d, T.hiIn, Or.inl rfl, fun h _ => h, fun x => ?_⟩
        simp only [Option.some.injEq, forall_eq']
        refine ⟨fun h' => ⟨h', ?_⟩, fun h' => h'.1⟩
        rcases h' with h' | ⟨-, rfl⟩
        · exact Or.inl (h'.trans h)
        · exact Or.inl h
      · exact ⟨some d, T.hiIn ∧ T'.hiIn, Or.inl rfl, fun a b => ⟨a, b⟩, fun x => by
          simp only [Option.some.injEq, forall_eq']; tauto⟩
      · refine ⟨some d', T'.hiIn, Or.inr rfl, fun _ h => h, fun x => ?_⟩
        simp only [Option.some.injEq, forall_eq']
        refine ⟨fun h' => ⟨?_, h'⟩, fun h' => h'.2⟩
        rcases h' with h' | ⟨-, rfl⟩
        · exact Or.inl (h'.trans h)
        · exact Or.inl h
      · exact ⟨some d', T.hiIn ∧ T'.hiIn, Or.inl rfl, fun a b => ⟨a, b⟩, fun x => by
          simp only [Option.some.injEq, forall_eq']; tauto⟩

/-- In moderate position, the intersection has the form of a pseudo-tronçon whose ends are
among those of `T` and `T'`, closed if both are. -/
theorem exists_inter (hm : Moderate T T') :
    ∃ S : PT α, S.carrier = T.carrier ∩ T'.carrier ∧ S.ends ⊆ T.ends ∪ T'.ends ∧
      (T.Closed → T'.Closed → S.Closed) := by
  obtain ⟨lo, lin, hlo, hlin, hl⟩ := exists_lo_inter T T' fun c c' hc hc' =>
    hm c (Or.inl (Or.inl hc)) c' (Or.inr (Or.inl hc'))
  obtain ⟨hi, hin, hhi, hhin, hh⟩ := exists_hi_inter T T' fun d d' hd hd' =>
    hm d (Or.inl (Or.inr hd)) d' (Or.inr (Or.inr hd'))
  refine ⟨⟨lo, lin, hi, hin⟩, ?_, ?_, fun h1 h2 => ⟨hlin h1.1 h2.1, hhin h1.2 h2.2⟩⟩
  · ext x
    change ((∀ c, lo = some c → _) ∧ ∀ d, hi = some d → _) ↔ (_ ∧ _) ∧ (_ ∧ _)
    rw [hl x, hh x]
    tauto
  · rintro e (he | he)
    · change lo = some e at he
      rcases hlo with h | h
      · exact Or.inl (Or.inl (h.symm.trans he))
      · exact Or.inr (Or.inl (h.symm.trans he))
    · change hi = some e at he
      rcases hhi with h | h
      · exact Or.inl (Or.inr (h.symm.trans he))
      · exact Or.inr (Or.inr (h.symm.trans he))

/-- **Proposition, page 27.** If `T`, `T'` are pseudo-tronçons in moderate relative position,
`T ∩ T'` is empty or a pseudo-tronçon, with `∂(T ∩ T') ⊂ ∂T ∪ ∂T'`. -/
@[montpellier "156-3, 27"]
theorem prop27 (hm : Moderate T T') :
    T.carrier ∩ T'.carrier = ∅ ∨ ∃ S : PT α, S.Valid ∧ S.carrier = T.carrier ∩ T'.carrier ∧
      S.ends ⊆ T.ends ∪ T'.ends := by
  obtain ⟨S, hS, he, -⟩ := exists_inter hm
  rcases (T.carrier ∩ T'.carrier).eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · exact Or.inr ⟨S, valid_of_nonempty (hS ▸ h), hS, he⟩

/-! ### Two closed pseudo-tronçons in moderate position -/

omit [PartialOrder α] in
theorem forall_some {p : α → Prop} {c : α} (h : p c) : ∀ c', some c = some c' → p c' :=
  fun _ e => Option.some_injective _ e ▸ h

omit [PartialOrder α] in
theorem forall_none {p : α → Prop} : ∀ c', (none : Option α) = some c' → p c' :=
  fun _ e => by cases e

/-- Two closed pseudo-tronçons that are disjoint and in moderate position are comparable for
`≪` (the reading's footnote to page 18: range their ends in a chain). -/
theorem ll_or_ll_of_closed (h : Troncon α) (hT : T.Valid) (hT' : T'.Valid) (cT : T.Closed)
    (cT' : T'.Closed) (hd : Disjoint T.carrier T'.carrier) (hm : Moderate T T') :
    CondB T T' ∨ CondB T' T := by
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.1 hc
  have k1 : ∀ d c', T.hi = some d → T'.lo = some c' → c' ≤ d := by
    intro d c' hd hc'
    rcases hm d (Or.inl (Or.inr hd)) c' (Or.inr (Or.inl hc')) with h' | h'
    · rcases h'.lt_or_eq with h' | rfl
      · obtain ⟨z, hz1, hz2⟩ := h.dense d c' h'
        exact absurd ⟨z, fun t ht => (le_of_mem_hi ht hd).trans_lt hz1,
          fun t ht => hz2.trans_le (le_of_mem_lo ht hc')⟩ h1
      · exact le_rfl
    · exact h'
  have k2 : ∀ d' c, T'.hi = some d' → T.lo = some c → c ≤ d' := by
    intro d' c hd' hc
    rcases hm d' (Or.inr (Or.inr hd')) c (Or.inl (Or.inl hc)) with h' | h'
    · rcases h'.lt_or_eq with h' | rfl
      · obtain ⟨z, hz1, hz2⟩ := h.dense d' c h'
        exact absurd ⟨z, fun t ht => (le_of_mem_hi ht hd').trans_lt hz1,
          fun t ht => hz2.trans_le (le_of_mem_lo ht hc)⟩ h2
      · exact le_rfl
    · exact h'
  have v : ∀ {S : PT α}, S.Valid → ∀ c d, S.lo = some c → S.hi = some d → c ≤ d :=
    fun hS c d hc hd => (hS.both c d hc hd).elim le_of_lt fun h => h.1.le
  suffices ∃ m, m ∈ T.carrier ∧ m ∈ T'.carrier by
    obtain ⟨m, hm1, hm2⟩ := this
    exact disjoint_left.1 hd hm1 hm2
  simp only [mem_of_closed cT, mem_of_closed cT']
  cases hl : T.lo with
  | some c =>
    cases hl' : T'.lo with
    | some c' =>
      rcases hm c (Or.inl (Or.inl hl)) c' (Or.inr (Or.inl hl')) with hcc | hcc
      · exact ⟨c', ⟨forall_some hcc, fun d hd => k1 d c' hd hl'⟩,
          forall_some le_rfl, fun d' hd' => v hT' c' d' hl' hd'⟩
      · exact ⟨c, ⟨forall_some le_rfl, fun d hd => v hT c d hl hd⟩,
          forall_some hcc, fun d' hd' => k2 d' c hd' hl⟩
    | none =>
      exact ⟨c, ⟨forall_some le_rfl, fun d hd => v hT c d hl hd⟩,
        forall_none, fun d' hd' => k2 d' c hd' hl⟩
  | none =>
    cases hl' : T'.lo with
    | some c' =>
      exact ⟨c', ⟨forall_none, fun d hd => k1 d c' hd hl'⟩,
        forall_some le_rfl, fun d' hd' => v hT' c' d' hl' hd'⟩
    | none =>
      cases hh : T.hi with
      | some d =>
        cases hh' : T'.hi with
        | some d' =>
          rcases hm d (Or.inl (Or.inr hh)) d' (Or.inr (Or.inr hh')) with hdd | hdd
          · exact ⟨d, ⟨forall_none, forall_some le_rfl⟩, forall_none, forall_some hdd⟩
          · exact ⟨d', ⟨forall_none, forall_some hdd⟩, forall_none, forall_some le_rfl⟩
        | none => exact ⟨d, ⟨forall_none, forall_some le_rfl⟩, forall_none, forall_none⟩
      | none =>
        cases hh' : T'.hi with
        | some d' => exact ⟨d', ⟨forall_none, forall_none⟩, forall_none, forall_some le_rfl⟩
        | none =>
          obtain ⟨x, -, -⟩ := h.card
          exact ⟨x, ⟨forall_none, forall_none⟩, forall_none, forall_none⟩

/-! ### The hull of two closed pseudo-tronçons -/

/-- A closed part with no lower end lies above the lower end of any closed part containing
it, in a tronçon (axiom b) of page 8). -/
theorem le_of_lo_none (h : Troncon α) (hA : A.Valid) (cA : A.Closed) (hAl : A.lo = none)
    (hAW : A.carrier ⊆ W.carrier) (x : α) {w : α} (hw : W.lo = some w) :
    w ≤ x := by
  obtain ⟨a, ha⟩ := nonempty_carrier h hA
  obtain ⟨z, hzx, hza⟩ := h.low x a
  have hz : z ∈ A.carrier := (mem_of_closed cA).2
    ⟨fun c hc => by simp [hAl] at hc, fun d hd => hza.trans (le_of_mem_hi ha hd)⟩
  exact (le_of_mem_lo (hAW hz) hw).trans hzx

theorem le_of_hi_none (h : Troncon α) (hA : A.Valid) (cA : A.Closed) (hAh : A.hi = none)
    (hAW : A.carrier ⊆ W.carrier) (x : α) {w : α} (hw : W.hi = some w) :
    x ≤ w := by
  obtain ⟨a, ha⟩ := nonempty_carrier h hA
  obtain ⟨z, hxz, haz⟩ := h.high x a
  have hz : z ∈ A.carrier := (mem_of_closed cA).2
    ⟨fun c hc => (le_of_mem_lo ha hc).trans haz, fun d hd => by simp [hAh] at hd⟩
  exact hxz.trans (le_of_mem_hi (hAW hz) hw)

theorem exists_lo_hull (h : Troncon α) (hA : A.Valid) (cA : A.Closed) (hB : B.Valid)
    (cB : B.Closed) (hc : ∀ a b, A.lo = some a → B.lo = some b → Cmp a b) :
    ∃ lo : Option α, (∀ c, lo = some c → c ∈ A.ends ∪ B.ends) ∧
      (∀ x ∈ A.carrier ∪ B.carrier, ∀ c, lo = some c → c ≤ x) ∧
      ∀ W : PT α, A.carrier ∪ B.carrier ⊆ W.carrier →
        ∀ x, (∀ c, lo = some c → c ≤ x) → ∀ w, W.lo = some w → w ≤ x := by
  cases hAl : A.lo with
  | none =>
    exact ⟨none, forall_none, fun _ _ => forall_none, fun W hW x _ w hw =>
      le_of_lo_none h hA cA hAl (subset_union_left.trans hW) x hw⟩
  | some a =>
    cases hBl : B.lo with
    | none =>
      exact ⟨none, forall_none, fun _ _ => forall_none, fun W hW x _ w hw =>
        le_of_lo_none h hB cB hBl (subset_union_right.trans hW) x hw⟩
    | some b =>
      have ha : a ∈ A.carrier := lo_mem hA cA hAl
      have hb : b ∈ B.carrier := lo_mem hB cB hBl
      rcases hc a b hAl hBl with hab | hab
      · refine ⟨some a, forall_some (Or.inl (Or.inl hAl)), ?_, fun W hW x hx w hw =>
          (le_of_mem_lo (hW (Or.inl ha)) hw).trans (hx a rfl)⟩
        rintro x (hx | hx)
        · exact forall_some (le_of_mem_lo hx hAl)
        · exact forall_some (hab.trans (le_of_mem_lo hx hBl))
      · refine ⟨some b, forall_some (Or.inr (Or.inl hBl)), ?_, fun W hW x hx w hw =>
          (le_of_mem_lo (hW (Or.inr hb)) hw).trans (hx b rfl)⟩
        rintro x (hx | hx)
        · exact forall_some (hab.trans (le_of_mem_lo hx hAl))
        · exact forall_some (le_of_mem_lo hx hBl)

theorem exists_hi_hull (h : Troncon α) (hA : A.Valid) (cA : A.Closed) (hB : B.Valid)
    (cB : B.Closed) (hc : ∀ a b, A.hi = some a → B.hi = some b → Cmp a b) :
    ∃ hi : Option α, (∀ d, hi = some d → d ∈ A.ends ∪ B.ends) ∧
      (∀ x ∈ A.carrier ∪ B.carrier, ∀ d, hi = some d → x ≤ d) ∧
      ∀ W : PT α, A.carrier ∪ B.carrier ⊆ W.carrier →
        ∀ x, (∀ d, hi = some d → x ≤ d) → ∀ w, W.hi = some w → x ≤ w := by
  cases hAh : A.hi with
  | none =>
    exact ⟨none, forall_none, fun _ _ => forall_none, fun W hW x _ w hw =>
      le_of_hi_none h hA cA hAh (subset_union_left.trans hW) x hw⟩
  | some a =>
    cases hBh : B.hi with
    | none =>
      exact ⟨none, forall_none, fun _ _ => forall_none, fun W hW x _ w hw =>
        le_of_hi_none h hB cB hBh (subset_union_right.trans hW) x hw⟩
    | some b =>
      have ha : a ∈ A.carrier := hi_mem hA cA hAh
      have hb : b ∈ B.carrier := hi_mem hB cB hBh
      rcases hc a b hAh hBh with hab | hab
      · refine ⟨some b, forall_some (Or.inr (Or.inr hBh)), ?_, fun W hW x hx w hw =>
          (hx b rfl).trans (le_of_mem_hi (hW (Or.inr hb)) hw)⟩
        rintro x (hx | hx)
        · exact forall_some ((le_of_mem_hi hx hAh).trans hab)
        · exact forall_some (le_of_mem_hi hx hBh)
      · refine ⟨some a, forall_some (Or.inl (Or.inr hAh)), ?_, fun W hW x hx w hw =>
          (hx a rfl).trans (le_of_mem_hi (hW (Or.inl ha)) hw)⟩
        rintro x (hx | hx)
        · exact forall_some (le_of_mem_hi hx hAh)
        · exact forall_some ((le_of_mem_hi hx hBh).trans hab)

/-- The hull of two closed pseudo-tronçons whose ends form a chain: the closed pseudo-tronçon
from the lowest lower end to the highest upper end, the least closed pseudo-tronçon
containing both. -/
theorem exists_hull (h : Troncon α) (hA : A.Valid) (cA : A.Closed) (hB : B.Valid)
    (cB : B.Closed) (hm : Moderate A B) :
    ∃ H : PT α, H.Valid ∧ H.Closed ∧ H.ends ⊆ A.ends ∪ B.ends ∧
      A.carrier ∪ B.carrier ⊆ H.carrier ∧
      ∀ W : PT α, W.Closed → A.carrier ∪ B.carrier ⊆ W.carrier → H.carrier ⊆ W.carrier := by
  obtain ⟨lo, hlo1, hlo2, hlo3⟩ := exists_lo_hull h hA cA hB cB fun a b ha hb =>
    hm a (Or.inl (Or.inl ha)) b (Or.inr (Or.inl hb))
  obtain ⟨hi, hhi1, hhi2, hhi3⟩ := exists_hi_hull h hA cA hB cB fun a b ha hb =>
    hm a (Or.inl (Or.inr ha)) b (Or.inr (Or.inr hb))
  have cH : (⟨lo, True, hi, True⟩ : PT α).Closed := ⟨trivial, trivial⟩
  have sub : A.carrier ∪ B.carrier ⊆ (⟨lo, True, hi, True⟩ : PT α).carrier := fun x hx =>
    (mem_of_closed cH).2 ⟨hlo2 x hx, hhi2 x hx⟩
  obtain ⟨a, ha⟩ := nonempty_carrier h hA
  refine ⟨⟨lo, True, hi, True⟩, valid_of_nonempty ⟨a, sub (Or.inl ha)⟩, cH, ?_, sub,
    fun W cW hW x hx => ?_⟩
  · rintro e (he | he)
    · exact hlo1 e he
    · exact hhi1 e he
  · rw [mem_of_closed cH] at hx
    exact (mem_of_closed cW).2 ⟨hlo3 W hW x hx.1, hhi3 W hW x hx.2⟩

/-! ### Closed moderate parts (pages 18 and 19) -/

/-- The hypotheses of the Théorème of page 18 on a finite set `I ⊂ Pstrf(𝓛)`: closed
pseudo-tronçons, pairwise disjoint and in moderate relative position (condition a)). -/
structure ModFam (I : Finset (PT α)) : Prop where
  /-- the members are pseudo-tronçons -/
  valid : ∀ T ∈ I, T.Valid
  /-- … closed -/
  closed : ∀ T ∈ I, T.Closed
  /-- … pairwise disjoint -/
  disj : ∀ T ∈ I, ∀ T' ∈ I, T ≠ T' → Disjoint T.carrier T'.carrier
  /-- … and pairwise in moderate relative position -/
  mod : ∀ T ∈ I, ∀ T' ∈ I, T ≠ T' → Moderate T T'

/-- `X = ⋃ T_i` (condition b) of page 18). -/
def union (I : Finset (PT α)) : Set α := ⋃ T ∈ I, T.carrier

/-- The components `T_i`, as parts of `𝓛`. -/
def comps (I : Finset (PT α)) : Set (Set α) := (fun T : PT α => T.carrier) '' (I : Set (PT α))

/-- The union of the ends of the members of `I`. -/
def allEnds (I : Finset (PT α)) : Set α := ⋃ T ∈ I, T.ends

variable {I J : Finset (PT α)}

theorem sUnion_comps (I : Finset (PT α)) : ⋃₀ comps I = union I := by
  simp [comps, union, sUnion_image]

/-- `A` is a pseudo-tronçon of `𝓛`, an element of `Tr(𝓛)` (pages 26 and 29). -/
def IsPT (A : Set α) : Prop := ∃ T : PT α, T.Valid ∧ T.carrier = A

theorem IsPT.nonempty_ordConnected (h : Troncon α) {A : Set α} (hA : IsPT A) :
    A.Nonempty ∧ A.OrdConnected := by
  obtain ⟨T, hT, rfl⟩ := hA
  exact ⟨nonempty_carrier h hT, ordConnected_carrier T⟩

theorem isLlChain_comps (h : Troncon α) (hI : ModFam I) : IsLlChain (comps I) := by
  refine ⟨(I.finite_toSet.image _), ?_, ?_⟩
  · rintro _ ⟨T, hT, rfl⟩
    exact ⟨nonempty_carrier h (hI.valid T hT), ordConnected_carrier T⟩
  · rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ hne
    have : T ≠ T' := fun e => hne (e ▸ rfl)
    exact ll_or_ll_of_closed h (hI.valid T hT) (hI.valid T' hT') (hI.closed T hT)
      (hI.closed T' hT') (hI.disj T hT T' hT' this) (hI.mod T hT T' hT' this)

theorem isPT_of_mem_comps (hI : ModFam I) {A : Set α} (hA : A ∈ comps I) : IsPT A := by
  obtain ⟨T, hT, rfl⟩ := hA
  exact ⟨T, hI.valid T hT, rfl⟩

/-- **Théorème, page 18, 1°.** In a tronçon, a closed moderate part `X` determines the family
`I` of its components: two families as in a), b) with the same union have the same members. -/
@[montpellier "156-3, 18"]
theorem thm18_unique (h : Troncon α) (hI : ModFam I) (hJ : ModFam J)
    (e : union I = union J) : comps I = comps J :=
  eq_of_sUnion_eq (isLlChain_comps h hI) (isLlChain_comps h hJ)
    (by rw [sUnion_comps, sUnion_comps, e])

/-- **Page 18, « les `T_i` sont les composantes connexes de `X` ».** The components of a closed
moderate part are exactly the maximal pseudo-tronçons contained in it. -/
@[montpellier "156-3, 18"]
theorem thm18_comps (h : Troncon α) (hI : ModFam I) {A : Set α} :
    A ∈ comps I ↔ IsPT A ∧ A ⊆ union I ∧ ∀ B, IsPT B → B ⊆ union I → A ⊆ B → B = A := by
  rw [← sUnion_comps]
  exact mem_iff_maximal (isLlChain_comps h hI) (fun _ => isPT_of_mem_comps hI)
    fun _ hB => hB.nonempty_ordConnected h

/-- The margin of page 18: `X = ∅` iff `I = ∅`. -/
@[montpellier "156-3, 18"]
theorem union_eq_empty_iff (h : Troncon α) (hI : ModFam I) : union I = ∅ ↔ I = ∅ := by
  constructor
  · intro e
    by_contra hne
    obtain ⟨T, hT⟩ := Finset.nonempty_of_ne_empty hne
    obtain ⟨x, hx⟩ := nonempty_carrier h (hI.valid T hT)
    have : x ∈ union I := mem_biUnion hT hx
    rw [e] at this
    exact this
  · rintro rfl
    simp [union]

theorem modFam_univ : ModFam {(univ' : PT α)} where
  valid T hT := by
    rw [Finset.mem_singleton.1 hT]
    exact ⟨fun c _ hc => by simp [univ'] at hc, fun _ d _ => Or.inl trivial,
      fun _ c _ => Or.inl trivial⟩
  closed T hT := by rw [Finset.mem_singleton.1 hT]; exact ⟨trivial, trivial⟩
  disj T hT T' hT' hne := absurd ((Finset.mem_singleton.1 hT).trans
    (Finset.mem_singleton.1 hT').symm) hne
  mod T hT T' hT' hne := absurd ((Finset.mem_singleton.1 hT).trans
    (Finset.mem_singleton.1 hT').symm) hne

theorem carrier_univ' : (univ' : PT α).carrier = univ := by
  ext x; simp [univ', carrier]

/-- A closed pseudo-tronçon without frontier is `𝓛`. -/
theorem carrier_eq_univ_of_frontier (h : Troncon α) (hT : T.Valid) (cT : T.Closed)
    (hF : T.frontier = ∅) : T.carrier = univ := by
  have key : ∀ e ∈ T.ends, (IsBot e ∨ IsTop e) ∧ T.carrier ≠ {e} := fun e he => by
    by_contra hc
    have : e ∈ T.frontier := ⟨he, by tauto⟩
    rw [hF] at this
    exact this
  obtain ⟨y, hy⟩ := nonempty_carrier h hT
  refine eq_univ_of_forall fun x => (mem_of_closed cT).2 ⟨fun c hc => ?_, fun d hd => ?_⟩
  · obtain ⟨hbt | htp, hne⟩ := key c (Or.inl hc)
    · exact hbt x
    · refine absurd (eq_singleton_iff_unique_mem.2 ⟨lo_mem hT cT hc, fun z hz => ?_⟩) hne
      exact (htp z).antisymm (le_of_mem_lo hz hc)
  · obtain ⟨hbt | htp, hne⟩ := key d (Or.inr hd)
    · refine absurd (eq_singleton_iff_unique_mem.2 ⟨hi_mem hT cT hd, fun z hz => ?_⟩) hne
      exact (le_of_mem_hi hz hd).antisymm (hbt z)
    · exact htp x

/-- `𝓛` has no frontier, however its ends are written. -/
theorem frontier_eq_empty_of_univ (h : Troncon α) (hT : T.carrier = univ) :
    T.frontier = ∅ := by
  obtain ⟨a, b, hab⟩ := h.card
  refine eq_empty_of_forall_notMem fun e ⟨he, hF⟩ => ?_
  have hsing : T.carrier ≠ {e} := by
    rw [hT]
    intro h'
    exact hab ((eq_singleton_iff_unique_mem.1 h').2 a trivial ▸
      ((eq_singleton_iff_unique_mem.1 h').2 b trivial).symm)
  refine hF.elim (fun hn => hn ?_) fun h' => hsing h'
  rcases he with he | he
  · exact Or.inl fun x => le_of_mem_lo (hT ▸ mem_univ x) he
  · exact Or.inr fun x => le_of_mem_hi (hT ▸ mem_univ x) he

/-- **Théorème, page 18, 2°** (« donc `Ẋ = ∅` ssi `X = 𝓛` ou `X = ∅` »): with `Ẋ = ⋃ Ṫ_i`, the
frontier of a closed moderate part is empty iff the part is empty or `𝓛`. -/
@[montpellier "156-3, 18"]
theorem thm18_frontier (h : Troncon α) (hI : ModFam I) :
    (⋃ T ∈ I, T.frontier) = ∅ ↔ union I = ∅ ∨ union I = univ := by
  simp only [iUnion_eq_empty]
  constructor
  · intro hF
    by_cases hne : I = ∅
    · exact Or.inl ((union_eq_empty_iff h hI).2 hne)
    · obtain ⟨T, hT⟩ := Finset.nonempty_of_ne_empty hne
      refine Or.inr (eq_univ_of_forall fun x => mem_biUnion hT ?_)
      rw [carrier_eq_univ_of_frontier h (hI.valid T hT) (hI.closed T hT) (hF T hT)]
      trivial
  · rintro (he | he) T hT
    · exact absurd ((union_eq_empty_iff h hI).1 he ▸ hT) (Finset.notMem_empty T)
    · have hc := thm18_unique h hI modFam_univ (he.trans (by simp [union, carrier_univ']))
      have : T.carrier ∈ comps {(univ' : PT α)} := hc ▸ mem_image_of_mem _ hT
      obtain ⟨U, hU, hUT⟩ := this
      rw [Finset.coe_singleton, mem_singleton_iff] at hU
      subst hU
      exact frontier_eq_empty_of_univ h (hUT.symm.trans carrier_univ')

/-- The ends of the components of two closed moderate parts in moderate relative position form
a chain. -/
theorem cmp_allEnds [DecidableEq (PT α)] (hI : ModFam I) (hJ : ModFam J)
    (hm : ∀ T ∈ I, ∀ T' ∈ J, Moderate T T') :
    ∀ x ∈ allEnds (I ∪ J), ∀ y ∈ allEnds (I ∪ J), Cmp x y := by
  have mem : ∀ T ∈ I ∪ J, T.Valid := fun T hT => (Finset.mem_union.1 hT).elim
    (hI.valid T) (hJ.valid T)
  intro x hx y hy
  simp only [allEnds, mem_iUnion] at hx hy
  obtain ⟨T, hT, hxT⟩ := hx
  obtain ⟨T', hT', hyT'⟩ := hy
  by_cases e : T = T'
  · subst e; exact cmp_ends_self (mem T hT) x hxT y hyT'
  rcases Finset.mem_union.1 hT with hT | hT <;> rcases Finset.mem_union.1 hT' with hT' | hT'
  · exact hI.mod T hT T' hT' e x (Or.inl hxT) y (Or.inr hyT')
  · exact hm T hT T' hT' x (Or.inl hxT) y (Or.inr hyT')
  · exact hm T' hT' T hT x (Or.inr hxT) y (Or.inl hyT')
  · exact hJ.mod T hT T' hT' e x (Or.inl hxT) y (Or.inr hyT')

/-- **Proposition, page 19, intersection.** In a tronçon, if `X = ⋃ I` and `Y = ⋃ J` are closed
moderate parts in moderate relative position (all the ends of their components form a chain),
`X ∩ Y` is a closed moderate part, and its frontier lies in `Ẋ ∪ Ẏ`: the components of
`X ∩ Y` have their ends among those of `X` and `Y`. -/
@[montpellier "156-3, 19"]
theorem prop19_inter (hI : ModFam I) (hJ : ModFam J)
    (hm : ∀ T ∈ I, ∀ T' ∈ J, Moderate T T') :
    ∃ K : Finset (PT α), ModFam K ∧ union K = union I ∩ union J ∧
      allEnds K ⊆ allEnds I ∪ allEnds J := by
  classical
  have hc := cmp_allEnds hI hJ hm
  have hmod : ∀ p : PT α × PT α, p ∈ I ×ˢ J → Moderate p.1 p.2 := fun p hp =>
    hm p.1 (Finset.mem_product.1 hp).1 p.2 (Finset.mem_product.1 hp).2
  let f : PT α × PT α → PT α := fun p =>
    if hp : Moderate p.1 p.2 then (exists_inter hp).choose else p.1
  have hf : ∀ p ∈ I ×ˢ J, (f p).carrier = p.1.carrier ∩ p.2.carrier ∧
      (f p).ends ⊆ p.1.ends ∪ p.2.ends ∧ (p.1.Closed → p.2.Closed → (f p).Closed) := by
    intro p hp
    simp only [f, hmod p hp, ↓reduceDIte]
    exact (exists_inter (hmod p hp)).choose_spec
  let P := (I ×ˢ J).filter fun p => (p.1.carrier ∩ p.2.carrier).Nonempty
  have hP : ∀ p ∈ P, p ∈ I ×ˢ J ∧ (p.1.carrier ∩ p.2.carrier).Nonempty := fun p hp =>
    Finset.mem_filter.1 hp
  refine ⟨P.image f, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro S hS
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hS
    exact valid_of_nonempty ((hf p (hP p hp).1).1 ▸ (hP p hp).2)
  · intro S hS
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hS
    have hp1 := Finset.mem_product.1 (hP p hp).1
    exact (hf p (hP p hp).1).2.2 (hI.closed _ hp1.1) (hJ.closed _ hp1.2)
  · intro S hS S' hS' hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hS'
    have hpq : p ≠ q := fun e => hne (e ▸ rfl)
    have hp1 := Finset.mem_product.1 (hP p hp).1
    have hq1 := Finset.mem_product.1 (hP q hq).1
    rw [(hf p (hP p hp).1).1, (hf q (hP q hq).1).1]
    by_cases e1 : p.1 = q.1
    · have e2 : p.2 ≠ q.2 := fun e2 => hpq (Prod.ext e1 e2)
      exact (hJ.disj _ hp1.2 _ hq1.2 e2).mono inter_subset_right inter_subset_right
    · exact (hI.disj _ hp1.1 _ hq1.1 e1).mono inter_subset_left inter_subset_left
  · intro S hS S' hS' _ x hx y hy
    have sub : ∀ S ∈ P.image f, S.ends ⊆ allEnds (I ∪ J) := by
      intro S hS z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hS
      have hp1 := Finset.mem_product.1 (hP p hp).1
      simp only [allEnds, mem_iUnion]
      rcases (hf p (hP p hp).1).2.1 hz with hz | hz
      · exact ⟨p.1, Finset.mem_union_left _ hp1.1, hz⟩
      · exact ⟨p.2, Finset.mem_union_right _ hp1.2, hz⟩
    have ends_sub : S.ends ∪ S'.ends ⊆ allEnds (I ∪ J) := union_subset (sub S hS) (sub S' hS')
    exact hc x (ends_sub hx) y (ends_sub hy)
  · ext x
    simp only [union, mem_iUnion, mem_inter_iff, Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨S, ⟨p, hp, rfl⟩, hx⟩
      have hp1 := Finset.mem_product.1 (hP p hp).1
      rw [(hf p (hP p hp).1).1] at hx
      exact ⟨⟨p.1, hp1.1, hx.1⟩, ⟨p.2, hp1.2, hx.2⟩⟩
    · rintro ⟨⟨T, hT, hxT⟩, ⟨T', hT', hxT'⟩⟩
      have hp : (T, T') ∈ P := Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hT, hT'⟩, ⟨x, hxT, hxT'⟩⟩
      refine ⟨f (T, T'), ⟨(T, T'), hp, rfl⟩, ?_⟩
      rw [(hf _ (hP _ hp).1).1]
      exact ⟨hxT, hxT'⟩
  · intro z hz
    simp only [allEnds, mem_iUnion, Finset.mem_image, exists_prop] at hz
    obtain ⟨S, ⟨p, hp, rfl⟩, hzS⟩ := hz
    have hp1 := Finset.mem_product.1 (hP p hp).1
    rcases (hf p (hP p hp).1).2.1 hzS with hz | hz
    · exact Or.inl (mem_biUnion hp1.1 hz)
    · exact Or.inr (mem_biUnion hp1.2 hz)

/-- The induction for the borne supérieure of page 19 (the margin of the second transcription:
« double récurrence sur nb de comp. conn. »): a finite set of closed pseudo-tronçons whose ends
form a chain has a least closed moderate part containing it, with no new end. Two members that
meet are replaced by their hull, which lowers the number of members. -/
theorem exists_modSup (h : Troncon α) (n : ℕ) : ∀ I : Finset (PT α), I.card = n →
    (∀ T ∈ I, T.Valid ∧ T.Closed) → (∀ x ∈ allEnds I, ∀ y ∈ allEnds I, Cmp x y) →
    ∃ K : Finset (PT α), ModFam K ∧ union I ⊆ union K ∧ allEnds K ⊆ allEnds I ∧
      ∀ J, ModFam J → union I ⊆ union J → union K ⊆ union J := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I hn hvc hc
  by_cases hd : ∀ T ∈ I, ∀ T' ∈ I, T ≠ T' → Disjoint T.carrier T'.carrier
  · refine ⟨I, ⟨fun T hT => (hvc T hT).1, fun T hT => (hvc T hT).2, hd, ?_⟩, le_rfl, le_rfl,
      fun _ _ h => h⟩
    intro T hT T' hT' _ x hx y hy
    have sub : T.ends ∪ T'.ends ⊆ allEnds I := union_subset
      (fun z hz => mem_biUnion hT hz) fun z hz => mem_biUnion hT' hz
    exact hc x (sub hx) y (sub hy)
  push Not at hd
  obtain ⟨A, hA, B, hB, hAB, hmeet⟩ := hd
  obtain ⟨m, hmA, hmB⟩ := not_disjoint_iff.1 hmeet
  have hmAB : Moderate A B := by
    have sub : A.ends ∪ B.ends ⊆ allEnds I := union_subset
      (fun z hz => mem_biUnion hA hz) fun z hz => mem_biUnion hB hz
    exact fun x hx y hy => hc x (sub hx) y (sub hy)
  obtain ⟨H, hHv, hHc, hHe, hHsub, hHmin⟩ :=
    exists_hull h (hvc A hA).1 (hvc A hA).2 (hvc B hB).1 (hvc B hB).2 hmAB
  have hcard : (insert H ((I.erase A).erase B)).card < n := by
    have h1 : ((I.erase A).erase B).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hAB.symm, hB⟩),
        Finset.card_erase_of_mem hA, hn]
      omega
    have h2 : 2 ≤ n := by
      rw [← hn]
      exact Finset.one_lt_card.2 ⟨A, hA, B, hB, hAB⟩
    have := Finset.card_insert_le H ((I.erase A).erase B)
    omega
  set I' := insert H ((I.erase A).erase B) with hI'
  have memI' : ∀ T ∈ I', T = H ∨ T ∈ I := fun T hT => by
    rcases Finset.mem_insert.1 hT with rfl | hT
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hT))
  have endsI' : allEnds I' ⊆ allEnds I := by
    intro z hz
    simp only [allEnds, mem_iUnion] at hz
    obtain ⟨T, hT, hzT⟩ := hz
    rcases memI' T hT with rfl | hT
    · rcases hHe hzT with hz | hz
      · exact mem_biUnion hA hz
      · exact mem_biUnion hB hz
    · exact mem_biUnion hT hzT
  have hvc' : ∀ T ∈ I', T.Valid ∧ T.Closed := fun T hT => by
    rcases memI' T hT with rfl | hT
    · exact ⟨hHv, hHc⟩
    · exact hvc T hT
  obtain ⟨K, hK, hK1, hK2, hK3⟩ := ih _ hcard I' rfl hvc'
    fun x hx y hy => hc x (endsI' hx) y (endsI' hy)
  have hII' : union I ⊆ union I' := by
    intro x hx
    simp only [union, mem_iUnion] at hx ⊢
    obtain ⟨T, hT, hxT⟩ := hx
    by_cases e1 : T = A
    · exact ⟨H, Finset.mem_insert_self _ _, hHsub (Or.inl (e1 ▸ hxT))⟩
    by_cases e2 : T = B
    · exact ⟨H, Finset.mem_insert_self _ _, hHsub (Or.inr (e2 ▸ hxT))⟩
    exact ⟨T, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e2, Finset.mem_erase.2 ⟨e1, hT⟩⟩),
      hxT⟩
  refine ⟨K, hK, hII'.trans hK1, hK2.trans endsI', fun J hJ hIJ => hK3 J hJ ?_⟩
  -- the hull of `A` and `B` lies in one component of `J`
  have hch := isLlChain_comps h hJ
  have hX : ⋃₀ comps J = union J := sUnion_comps J
  have comp_of : ∀ C ∈ I, ∃ W ∈ J, C.carrier ⊆ W.carrier := fun C hC => by
    obtain ⟨c, hc'⟩ := nonempty_carrier h (hvc C hC).1
    have hCX : C.carrier ⊆ ⋃₀ comps J := hX ▸ fun y hy => hIJ (mem_biUnion hC hy)
    obtain ⟨_, ⟨W, hW, rfl⟩, hcW⟩ := mem_sUnion.1 (hCX hc')
    exact ⟨W, hW, subset_of_meets hch (ordConnected_carrier C) hCX
      (mem_image_of_mem _ hW) ⟨c, hc', hcW⟩⟩
  obtain ⟨W, hW, hAW⟩ := comp_of A hA
  obtain ⟨W', hW', hBW'⟩ := comp_of B hB
  have hWW' : W = W' := by
    by_contra hne
    exact disjoint_left.1 (hJ.disj W hW W' hW' hne) (hAW hmA) (hBW' hmB)
  subst hWW'
  intro x hx
  simp only [union, mem_iUnion] at hx
  obtain ⟨T, hT, hxT⟩ := hx
  rcases memI' T hT with rfl | hT
  · exact mem_biUnion hW (hHmin W (hJ.closed W hW) (union_subset hAW hBW') hxT)
  · exact hIJ (mem_biUnion hT hxT)

/-- **Proposition, page 19, borne supérieure.** In a tronçon, two closed moderate parts `X`, `Y`
in moderate relative position have a least upper bound `X ∪_mod Y` among closed moderate parts
(ordered by inclusion), and its frontier lies in `Ẋ ∪ Ẏ`: its components have their ends among
those of `X` and `Y`. -/
@[montpellier "156-3, 19"]
theorem prop19_sup (h : Troncon α) (hI : ModFam I) (hJ : ModFam J)
    (hm : ∀ T ∈ I, ∀ T' ∈ J, Moderate T T') :
    ∃ K : Finset (PT α), ModFam K ∧ union I ∪ union J ⊆ union K ∧
      (∀ L, ModFam L → union I ∪ union J ⊆ union L → union K ⊆ union L) ∧
      allEnds K ⊆ allEnds I ∪ allEnds J := by
  classical
  have hU : union (I ∪ J) = union I ∪ union J := by
    simp only [union, Finset.set_biUnion_union]
  have hE : allEnds (I ∪ J) = allEnds I ∪ allEnds J := by
    simp only [allEnds, Finset.set_biUnion_union]
  obtain ⟨K, hK, h1, h2, h3⟩ := exists_modSup h _ (I ∪ J) rfl
    (fun T hT => (Finset.mem_union.1 hT).elim (fun hT => ⟨hI.valid T hT, hI.closed T hT⟩)
      fun hT => ⟨hJ.valid T hT, hJ.closed T hT⟩) (cmp_allEnds hI hJ hm)
  exact ⟨K, hK, hU ▸ h1, fun L hL hsub => h3 L hL (hU ▸ hsub), hE ▸ h2⟩

/-- **Page 19, the finite families: intersection.** A non-empty finite family of closed moderate
parts, mutually in moderate relative position, has a closed moderate part for intersection,
whose components have their ends among those of the `X_i`. -/
@[montpellier "156-3, 19"]
theorem prop19_inter_family {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (I : ι → Finset (PT α)) (hI : ∀ i ∈ s, ModFam (I i))
    (hm : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ allEnds (I i), ∀ y ∈ allEnds (I j), Cmp x y) :
    ∃ K : Finset (PT α), ModFam K ∧ union K = ⋂ i ∈ s, union (I i) ∧
      allEnds K ⊆ ⋃ i ∈ s, allEnds (I i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨I a, hI a (Finset.mem_singleton_self a), by simp, ?_⟩
    simp
  | cons a s ha hs ih =>
    obtain ⟨K, hK, hKu, hKe⟩ := ih (fun i hi => hI i (Finset.mem_cons_of_mem hi))
      fun i hi j hj => hm i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj)
    have hIa := hI a (Finset.mem_cons_self a s)
    have hmod : ∀ T ∈ I a, ∀ T' ∈ K, Moderate T T' := by
      intro T hT T' hT'
      have key : ∀ z ∈ T.ends ∪ T'.ends, ∃ i ∈ Finset.cons a s ha, z ∈ allEnds (I i) := by
        rintro z (hz | hz)
        · exact ⟨a, Finset.mem_cons_self a s, mem_biUnion hT hz⟩
        · have := hKe (mem_biUnion hT' hz)
          simp only [mem_iUnion] at this
          obtain ⟨i, hi, hz⟩ := this
          exact ⟨i, Finset.mem_cons_of_mem hi, hz⟩
      intro x hx y hy
      obtain ⟨i, hi, hxi⟩ := key x hx
      obtain ⟨j, hj, hyj⟩ := key y hy
      exact hm i hi j hj x hxi y hyj
    obtain ⟨K', hK', hK'u, hK'e⟩ := prop19_inter hIa hK hmod
    refine ⟨K', hK', ?_, ?_⟩
    · rw [hK'u, hKu, Finset.cons_eq_insert, Finset.set_biInter_insert]
    · refine hK'e.trans (union_subset ?_ (hKe.trans ?_))
      · exact subset_biUnion_of_mem (u := fun i => allEnds (I i)) (Finset.mem_cons_self a s)
      · exact biUnion_subset_biUnion_left (Finset.coe_subset.2 (Finset.subset_cons ha))

/-- **Page 19, the finite families: borne supérieure.** A finite family of closed moderate
parts, mutually in moderate relative position, has a least upper bound among closed moderate
parts, whose components have their ends among those of the `X_i`. -/
@[montpellier "156-3, 19"]
theorem prop19_sup_family (h : Troncon α) {ι : Type*} (s : Finset ι) (I : ι → Finset (PT α))
    (hI : ∀ i ∈ s, ModFam (I i))
    (hm : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ allEnds (I i), ∀ y ∈ allEnds (I j), Cmp x y) :
    ∃ K : Finset (PT α), ModFam K ∧ (⋃ i ∈ s, union (I i)) ⊆ union K ∧
      (∀ L, ModFam L → (⋃ i ∈ s, union (I i)) ⊆ union L → union K ⊆ union L) ∧
      allEnds K ⊆ ⋃ i ∈ s, allEnds (I i) := by
  classical
  have hU : union (s.biUnion I) = ⋃ i ∈ s, union (I i) := by
    simp only [union, Finset.set_biUnion_biUnion]
  have hE : allEnds (s.biUnion I) = ⋃ i ∈ s, allEnds (I i) := by
    simp only [allEnds, Finset.set_biUnion_biUnion]
  have hc : ∀ x ∈ allEnds (s.biUnion I), ∀ y ∈ allEnds (s.biUnion I), Cmp x y := by
    rw [hE]
    intro x hx y hy
    simp only [mem_iUnion] at hx hy
    obtain ⟨i, hi, hx⟩ := hx
    obtain ⟨j, hj, hy⟩ := hy
    exact hm i hi j hj x hx y hy
  obtain ⟨K, hK, h1, h2, h3⟩ := exists_modSup h _ (s.biUnion I) rfl
    (fun T hT => by
      obtain ⟨i, hi, hT⟩ := Finset.mem_biUnion.1 hT
      exact ⟨(hI i hi).valid T hT, (hI i hi).closed T hT⟩) hc
  exact ⟨K, hK, hU ▸ h1, fun L hL hsub => h3 L hL (hU ▸ hsub), hE ▸ h2⟩

/-! ### Moderate parts (page 29) -/

/-- A finite flag of `(Tr(𝓛), ≪)` (page 29): a finite set of pseudo-tronçons, totally ordered
by `≪`. -/
def IsFlag (Φ : Set (Set α)) : Prop :=
  Φ.Finite ∧ (∀ A ∈ Φ, IsPT A) ∧ ∀ A ∈ Φ, ∀ B ∈ Φ, A ≠ B → Ll A B ∨ Ll B A

theorem IsFlag.isLlChain (h : Troncon α) {Φ : Set (Set α)} (hΦ : IsFlag Φ) : IsLlChain Φ :=
  ⟨hΦ.1, fun A hA => (hΦ.2.1 A hA).nonempty_ordConnected h, hΦ.2.2⟩

/-- **Proposition, page 29.** In a tronçon, `Φ ↦ X_Φ = ⋃_{T ∈ Φ} T` is injective on the finite
flags of `(Tr(𝓛), ≪)`, the empty flag included. -/
@[montpellier "156-3, 29"]
theorem prop29 (h : Troncon α) : InjOn (fun Φ : Set (Set α) => ⋃₀ Φ) {Φ | IsFlag Φ} :=
  fun _ hΦ _ hΨ e => eq_of_sUnion_eq (IsFlag.isLlChain h hΦ) (IsFlag.isLlChain h hΨ) e

/-- Page 29, the reading's argument: the members of a flag are the maximal pseudo-tronçons
contained in `X_Φ` (the « composantes (connexes !) » of the margin). -/
theorem prop29_comps (h : Troncon α) {Φ : Set (Set α)} (hΦ : IsFlag Φ) {A : Set α} :
    A ∈ Φ ↔ IsPT A ∧ A ⊆ ⋃₀ Φ ∧ ∀ B, IsPT B → B ⊆ ⋃₀ Φ → A ⊆ B → B = A :=
  mem_iff_maximal (hΦ.isLlChain h) hΦ.2.1 fun _ hB => hB.nonempty_ordConnected h

/-- The union of a flag is a disjoint union (« NB réunion disjointe », page 29). -/
@[montpellier "156-3, 29"]
theorem flag_pairwiseDisjoint {Φ : Set (Set α)} (hΦ : IsFlag Φ) :
    Φ.PairwiseDisjoint id := by
  intro A hA B hB hne
  rcases hΦ.2.2 A hA B hB hne with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
  · exact disjoint_left.2 fun a ha hb => lt_asymm (h1 a ha) (h2 a hb)
  · exact disjoint_left.2 fun a ha hb => lt_asymm (h1 a hb) (h2 a ha)

end PT

end PseudoTroncons

end Grothendieck.Folder156_3
