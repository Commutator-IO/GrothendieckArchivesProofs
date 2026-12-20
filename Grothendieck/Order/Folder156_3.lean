/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 156-3, betweenness on a tronçon (pages 11–15) and interstitial pseudo-tronçons (27–28)

The modernised reading `transcripts/156-3/156-3.modern.tex` (chapter III of
*Vers une géométrie des formes*, « Réseaux via découpages ») defines on page 8 a
*tronçon ordonné*: a poset, locally directed downwards (a) and upwards (a′),
directed both ways (b), dense (c), with more than one element (d). The
0-spheres are the comparable pairs `ε = {a, b}`, `a < b`; the moderate
complement `C(ε)` is the set of elements comparable to both and distinct from
both, and its pieces are `L_{<a}`, `]a, b[`, `L_{>b}` (pages 8 and 14).

The finding `156-3-betweenness-from-cuts` (`src/content/findings.ts`) states
that comparability together with, for each comparable pair, the unlabelled
partition of `C(ε)` into its pieces determines the strict betweenness relation,
hence the order up to reversal: in a 3-chain `J`, the middle element is the
unique one for which the pieces of `C(ε)` and `C(ε′)` containing the third
element, `ε, ε′` the two pairs through it, are disjoint. Proved. What this certifies is that
the reading holds together, not that it is what the page says (issue #26), and not that the
statement is new: the finding stays open as a literature question.

## Main results

* `piece_above`, `piece_below`, `piece_between` — the three pieces computed on
  page 15 (`X_{a,b} = L_{>b}`, `X_{b,c} = L_{<b}`, `X_{c,a} = ]a, c[`);
* `middle_iff` — page 15: in a 3-chain, `q` is strictly between `p` and `r`
  iff the two pieces attached to the pairs through `q` are disjoint;
* `btw_transport` — hence a bijection preserving comparability and the
  partitions preserves strict betweenness;
* `le_iff_readLe`, `order_eq_or_dual` — pages 11–13: on a poset directed both
  ways, strict betweenness and comparability determine the order up to
  reversal;
* `order_of_cuts` — the finding's statement for tronçons: a bijection between
  tronçons preserving comparability and the partitions of the `C(ε)` is an
  order isomorphism or an order anti-isomorphism;
* `cmp_alone_insufficient` — comparability alone does not suffice, already on
  the tronçon `ℚ`;
* `btwLe_iff`, `btwLe_reading_fails` — the non-strict betweenness of page 11;
* `cmp_iff_exists_btw`, `troncon_order_of_btw` — the Lemme of page 11 in full: on tronçons,
  comparability is read on betweenness (density), so a bijection preserving strict betweenness
  alone is an order isomorphism or anti-isomorphism;
* `lemma_p13`, `lemma_p13'` — the Lemme of page 13, with b), and with c) in its place;
* `PT`, `PT.Valid`, `PT.Prec`, `PT.Moderate`, `PT.Raccord` — pseudo-tronçons given by their
  ends (pages 24–27), `≺` of the body of page 27, the moderate position, « se raccorder »;
* `PT.Prop28`, `PT.Prop28Set`, `PT.Cor1`, `PT.Cor2` — the Proposition of page 28, its
  description of the interstitial `S`, and its two corollaries, as on the page;
* `DO.troncon`, `DO.not_prop28`, `DO.not_condC`, `DO.prec_not_moderate` — in the tronçon with
  doubled origin, `]-1, 0[ ≺ {0'}` satisfies a) but neither b) nor c): the Proposition fails
  with `≺` as in the body of page 27, and `Sup T ≤ Inf T'` (page 27) fails too;
* `DO.not_prop28Set`, `DO.not_cor1`, `DO.not_cor2` — even in moderate position, the set of
  `x` with `T < x < T'` is not a pseudo-tronçon (`{0, 0'}`), nor are the sets of strict
  minorants and majorants of Corollaires 1 and 2;
* `PT.sup_le_inf`, `PT.prop28_corrected`, `PT.interstitial_spec`, `PT.interstitial_unique` —
  the corrected Proposition: in a tronçon, for `T`, `T'` in moderate position, a), b), c) are
  equivalent, and the interstitial is the pseudo-tronçon of ends `a`, `b` containing `a` iff
  `a ∉ T` and `b` iff `b ∉ T'`, unique;
* `PT.Prop28Sup`, `PT.Prop28SetSup`, `PT.prop28_sup`, `PT.prop28Set_sup` — the Proposition of
  page 28 and its description of `S` with `a = Sup T`, `b = Inf T'` a genuine supremum and
  infimum, as the page says: true in any tronçon, `≺` as in the body of page 27; the moderate
  position follows (`PT.sup_le_inf_of_isLUB`, `PT.moderate_of_le`). The counterexamples above
  read `a`, `b` as ends of a chosen closure: `]-1, 0[` has no supremum in the doubled origin
  (`DO.not_isLUB_T₁`), and its closure is not unique (`DO.two_closures`, against the margin of
  page 25);
* `PT.cor1_corrected`, `PT.cor1_unique`, `PT.cor2_corrected`, `PT.cor2_unique` — the
  corrected corollaries: the left interstitial is `𝓛_{≤c}` or `𝓛_{<c}`, characterised by
  `(*)`; dually on the right.

## Implementation notes

What the proof makes plain. Only density (c) and directedness (b) are used:
the local conditions a), a′) and d) play no part. Density serves twice — to
make the two other intersections non-empty on page 15 — and directedness only
in the lemma of pages 11–13. The non-strict relation `R̄(a, b, c)` is
`R(a, b, c)` or (`b ∈ {a, c}` and `a, c` comparable): the reading's « `R(a, b, c)`
or `b ∈ {a, c}` » fails for `a, c` incomparable, which the lemma never meets
since it is applied with `x < y`.

What pages 27–28 need. The moderate position (margin of page 27) is used once, for
`Sup T ≤ Inf T'`, and that is where the page fails without it: a) ⇒ b) and a) ⇒ c) break, and
b) does not imply the moderate position (`]-1, 0[` and `]0', 1[` are separated by `0`), so it is
a standing hypothesis of `prop28_corrected`, not part of condition a). The description of `S` as
`{x | T < x < T'}`, and of the corollaries' `S` as sets of strict minorants or majorants, holds
when `𝓛` is totally ordered, not in general. b) ⇒ a) uses axioms a), a′) of page 8. The
proofs follow the page's own argument (`a ≤ b`, then `x` between `a` and `b`), completed.
Pseudo-tronçons are encoded by their ends (`PT`), the extreme elements of `𝓛` being left out
of `∂T`; « sans minorant » is read « without strict minorant », as in the reading.

The two transcriptions. Page 27, margin beside `≺`: ours reads a requirement (« il faut que
`T`, `T'` [soient] en pos. rel. mod. et `T ∩ T' = ∅` »), the second transcription (Book V) a
claim (« ça implique … »); read as a claim it is false (`DO.prec_not_moderate`). Page 28, the
description of `S`: ours `T ⊂ 𝓛_{<x}`, Book V `T ⊂ 𝓛_{<a}`; we formalise ours (`Prop28Set`), the
one that agrees with b). Page 28, « Cor 2 »: ours a second corollary, Book V a struck
beginning, the right interstitial being defined « de même » after Cor 1; `Cor2` formalises
that sentence. Page 27, the subscript of `𝓛_{≤x}` in `≪`: both readings hesitate between
`≤` and `<`; page 28 has `<`.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter III, Folder 156-3, pp. 8, 11–15,
  22, 24–28
  (reading `transcripts/156-3/156-3.modern.tex`; finding `156-3-betweenness-from-cuts`)
-/

@[expose] public section


namespace Grothendieck.Folder156_3

open Set

section Defs

variable {α : Type*} [PartialOrder α]

/-- `x` and `y` are comparable. -/
def Cmp (x y : α) : Prop := x ≤ y ∨ y ≤ x

/-- Strict betweenness `𝓡(a, b, c)`: `a < b < c` or `a > b > c` (page 11). -/
def Btw (a b c : α) : Prop := (a < b ∧ b < c) ∨ (c < b ∧ b < a)

/-- Non-strict betweenness `𝓡̄(a, b, c)`: `a ≤ b ≤ c` or `a ≥ b ≥ c` (page 11). -/
def BtwLe (a b c : α) : Prop := (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)

/-- `t ∈ C({a, b})`: `t ∉ {a, b}` and `{a, b, t}` is a chain (page 14). -/
def InC (a b t : α) : Prop := t ≠ a ∧ t ≠ b ∧ Cmp t a ∧ Cmp t b

/-- `s` and `t` lie in the same piece of `C({a, b})`: both below `a` and `b`,
both strictly between them, or both above them (pages 8 and 14). The relation
is symmetric in `a, b`, so it depends only on the pair. -/
def SamePiece (a b s t : α) : Prop :=
  (s < a ∧ s < b ∧ t < a ∧ t < b) ∨ (Btw a s b ∧ Btw a t b) ∨ (a < s ∧ b < s ∧ a < t ∧ b < t)

/-- `X_ε`, for `ε = {a, b}`: the piece of `C(ε)` containing `t` (page 15). -/
def piece (a b t : α) : Set α := {s | InC a b s ∧ SamePiece a b s t}

/-- A tronçon ordonné (page 8). -/
@[montpellier "156-3, 8"]
structure Troncon (α : Type*) [PartialOrder α] : Prop where
  /-- a) `L_{>a}` is directed downwards. -/
  dir_down : ∀ a x y : α, a < x → a < y → ∃ z, a < z ∧ z ≤ x ∧ z ≤ y
  /-- a′) `L_{<a}` is directed upwards. -/
  dir_up : ∀ a x y : α, x < a → y < a → ∃ z, x ≤ z ∧ y ≤ z ∧ z < a
  /-- b) `L` is directed downwards … -/
  low : ∀ x y : α, ∃ z, z ≤ x ∧ z ≤ y
  /-- … and upwards. -/
  high : ∀ x y : α, ∃ z, x ≤ z ∧ y ≤ z
  /-- c) `L` is dense (« divisible »). -/
  dense : ∀ x y : α, x < y → ∃ z, x < z ∧ z < y
  /-- d) `card L > 1`. -/
  card : ∃ x y : α, x ≠ y

end Defs

section Pieces

variable {α : Type*} [PartialOrder α] {a b s t : α}

theorem btw_comm : Btw a s b ↔ Btw b s a := by
  unfold Btw; exact or_comm

theorem samePiece_comm : SamePiece a b s t ↔ SamePiece b a s t := by
  unfold SamePiece
  rw [btw_comm (a := a) (s := s) (b := b), btw_comm (a := a) (s := t) (b := b)]
  tauto

theorem piece_comm (a b t : α) : piece a b t = piece b a t := by
  ext s
  simp only [piece, InC, mem_ofPred_eq]
  rw [samePiece_comm]
  tauto

/-- Page 15: for `a < b < t`, the piece of `C({a, b})` containing `t` is `L_{>b}`. -/
@[montpellier "156-3, 15"]
theorem piece_above (hab : a < b) (hbt : b < t) : piece a b t = {s | b < s} := by
  ext s
  constructor
  · rintro ⟨-, h | h | h⟩
    · exact absurd h.2.2.1 (lt_asymm (hab.trans hbt))
    · rcases h.2 with ⟨-, htb⟩ | ⟨-, hta⟩
      · exact absurd htb (lt_asymm hbt)
      · exact absurd hta (lt_asymm (hab.trans hbt))
    · exact h.2.1
  · intro hs
    have hs : b < s := hs
    exact ⟨⟨(hab.trans hs).ne', hs.ne', Or.inr (hab.trans hs).le, Or.inr hs.le⟩,
      Or.inr (Or.inr ⟨hab.trans hs, hs, hab.trans hbt, hbt⟩)⟩

/-- Page 15: for `t < a < b`, the piece of `C({a, b})` containing `t` is `L_{<a}`. -/
@[montpellier "156-3, 15"]
theorem piece_below (hab : a < b) (hta : t < a) : piece a b t = {s | s < a} := by
  ext s
  constructor
  · rintro ⟨-, h | h | h⟩
    · exact h.1
    · rcases h.2 with ⟨hat, -⟩ | ⟨hbt, -⟩
      · exact absurd hat (lt_asymm hta)
      · exact absurd hbt (lt_asymm (hta.trans hab))
    · exact absurd h.2.2.1 (lt_asymm hta)
  · intro hs
    have hs : s < a := hs
    exact ⟨⟨hs.ne, (hs.trans hab).ne, Or.inl hs.le, Or.inl (hs.trans hab).le⟩,
      Or.inl ⟨hs, hs.trans hab, hta, hta.trans hab⟩⟩

/-- Page 15: for `a < t < b`, the piece of `C({a, b})` containing `t` is `]a, b[`. -/
@[montpellier "156-3, 15"]
theorem piece_between (hat : a < t) (htb : t < b) : piece a b t = Ioo a b := by
  ext s
  constructor
  · rintro ⟨-, h | h | h⟩
    · exact absurd h.2.2.1 (lt_asymm hat)
    · rcases h.1 with h1 | ⟨hbs, hsa⟩
      · exact h1
      · exact absurd (hbs.trans hsa) (lt_asymm (hat.trans htb))
    · exact absurd h.2.2.2 (lt_asymm htb)
  · rintro ⟨has, hsb⟩
    exact ⟨⟨has.ne', hsb.ne, Or.inr has.le, Or.inl hsb.le⟩,
      Or.inr (Or.inl ⟨Or.inl ⟨has, hsb⟩, Or.inl ⟨hat, htb⟩⟩)⟩

/-- **Page 15.** In a 3-chain `{p, q, r}` of a dense poset, `q` is strictly
between `p` and `r` iff the piece of `C({p, q})` containing `r` and the piece of
`C({q, r})` containing `p` are disjoint. -/
@[montpellier "156-3, 15"]
theorem middle_iff (hd : ∀ x y : α, x < y → ∃ z, x < z ∧ z < y) {p q r : α}
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (cpq : Cmp p q) (cqr : Cmp q r)
    (cpr : Cmp p r) : Btw p q r ↔ Disjoint (piece p q r) (piece q r p) := by
  have lt_or : ∀ {x y : α}, x ≠ y → Cmp x y → x < y ∨ y < x := fun hxy c =>
    c.elim (fun h => Or.inl (lt_of_le_of_ne h hxy)) fun h => Or.inr (lt_of_le_of_ne h hxy.symm)
  have nd : ∀ {X Y : Set α} {x : α}, x ∈ X → x ∈ Y → ¬ Disjoint X Y := fun hX hY hd =>
    Set.disjoint_left.1 hd hX hY
  rcases lt_or hpq cpq with h1 | h1 <;> rcases lt_or hqr cqr with h2 | h2 <;>
    rcases lt_or hpr cpr with h3 | h3
  · -- p < q < r
    rw [piece_above h1 h2, piece_below h2 h1]
    refine ⟨fun _ => Set.disjoint_left.2 fun s hs hs' => lt_asymm (hs : q < s) hs', fun _ =>
      Or.inl ⟨h1, h2⟩⟩
  · exact absurd (h1.trans h2) (lt_asymm h3)
  · -- p < r < q
    rw [piece_between h3 h2, piece_comm q r, piece_below h2 h3]
    obtain ⟨s, hps, hsr⟩ := hd p r h3
    refine ⟨fun hb => ?_, fun hdis => absurd hdis (nd ⟨hps, hsr.trans h2⟩ (hsr : s < r))⟩
    rcases hb with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h (lt_asymm h2)
    · exact absurd h (lt_asymm h1)
  · -- r < p < q
    rw [piece_below h1 h3, piece_comm q r, piece_between h3 h1]
    obtain ⟨s, hrs, hsp⟩ := hd r p h3
    refine ⟨fun hb => ?_, fun hdis => absurd hdis (nd (hsp : s < p) ⟨hrs, hsp.trans h1⟩)⟩
    rcases hb with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h (lt_asymm h2)
    · exact absurd h (lt_asymm h1)
  · -- q < p < r
    rw [piece_comm p q, piece_above h1 h3, piece_between h1 h3]
    obtain ⟨s, hps, hsr⟩ := hd p r h3
    refine ⟨fun hb => ?_, fun hdis => absurd hdis (nd (hps : p < s) ⟨h1.trans hps, hsr⟩)⟩
    rcases hb with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (lt_asymm h1)
    · exact absurd h (lt_asymm h2)
  · -- q < r < p
    rw [piece_comm p q, piece_between h2 h3, piece_above h2 h3]
    obtain ⟨s, hrs, hsp⟩ := hd r p h3
    refine ⟨fun hb => ?_, fun hdis => absurd hdis (nd ⟨h2.trans hrs, hsp⟩ (hrs : r < s))⟩
    rcases hb with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (lt_asymm h1)
    · exact absurd h (lt_asymm h2)
  · exact absurd (h2.trans h1) (lt_asymm h3)
  · -- r < q < p
    rw [piece_comm p q, piece_below h1 h2, piece_comm q r, piece_above h2 h1]
    refine ⟨fun _ => Set.disjoint_left.2 fun s hs hs' => lt_asymm (hs : s < q) hs', fun _ =>
      Or.inr ⟨h2, h1⟩⟩

end Pieces

section Transport

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- The data of page 14 preserved by a bijection `e`: comparability, and for each
comparable pair `ε` the partition of `C(ε)` into its pieces. -/
structure PreservesCuts (e : α ≃ β) : Prop where
  cmp : ∀ x y, Cmp (e x) (e y) ↔ Cmp x y
  piece : ∀ a b, a ≠ b → Cmp a b → ∀ s t, InC a b s → InC a b t →
    (SamePiece (e a) (e b) (e s) (e t) ↔ SamePiece a b s t)

theorem inC_transport {e : α ≃ β} (hcmp : ∀ x y, Cmp (e x) (e y) ↔ Cmp x y) (a b t : α) :
    InC (e a) (e b) (e t) ↔ InC a b t := by
  simp only [InC, hcmp, ne_eq, e.injective.eq_iff]

theorem chain_of_btw {a b c : α} (h : Btw a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Cmp a b ∧ Cmp b c ∧ Cmp a c := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1.ne, h2.ne, (h1.trans h2).ne, Or.inl h1.le, Or.inl h2.le, Or.inl (h1.trans h2).le⟩
  · exact ⟨h2.ne', h1.ne', (h1.trans h2).ne', Or.inr h2.le, Or.inr h1.le,
      Or.inr (h1.trans h2).le⟩

theorem preimage_piece {e : α ≃ β} (he : PreservesCuts e) {a b t : α} (hab : a ≠ b)
    (cab : Cmp a b) (ht : InC a b t) : e ⁻¹' piece (e a) (e b) (e t) = piece a b t := by
  ext s
  simp only [mem_preimage, piece, mem_ofPred_eq, inC_transport he.cmp]
  exact and_congr_right fun hs => he.piece a b hab cab s t hs ht

omit [PartialOrder α] [PartialOrder β] in
theorem disjoint_preimage_equiv (e : α ≃ β) (X Y : Set β) :
    Disjoint (e ⁻¹' X) (e ⁻¹' Y) ↔ Disjoint X Y := by
  refine ⟨fun h => ?_, fun h => h.preimage e⟩
  simpa using h.preimage e.symm

/-- **Pages 14–15.** A bijection between dense posets that preserves
comparability and the partitions of the `C(ε)` preserves strict betweenness. -/
@[montpellier "156-3, 14–15"]
theorem btw_transport (hdα : ∀ x y : α, x < y → ∃ z, x < z ∧ z < y)
    (hdβ : ∀ x y : β, x < y → ∃ z, x < z ∧ z < y) {e : α ≃ β} (he : PreservesCuts e)
    (p q r : α) : Btw (e p) (e q) (e r) ↔ Btw p q r := by
  by_cases hc : p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ Cmp p q ∧ Cmp q r ∧ Cmp p r
  · obtain ⟨hpq, hqr, hpr, cpq, cqr, cpr⟩ := hc
    rw [middle_iff hdα hpq hqr hpr cpq cqr cpr,
      middle_iff hdβ (e.injective.ne hpq) (e.injective.ne hqr) (e.injective.ne hpr)
        ((he.cmp _ _).2 cpq) ((he.cmp _ _).2 cqr) ((he.cmp _ _).2 cpr),
      ← disjoint_preimage_equiv e,
      preimage_piece he hpq cpq ⟨hpr.symm, hqr.symm, Or.symm cpr, Or.symm cqr⟩,
      preimage_piece he hqr cqr ⟨hpq, hpr, cpq, cpr⟩]
  · refine iff_of_false (fun h => hc ?_) fun h => hc (chain_of_btw h)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := chain_of_btw h
    exact ⟨e.injective.ne_iff.1 h1, e.injective.ne_iff.1 h2, e.injective.ne_iff.1 h3,
      (he.cmp _ _).1 h4, (he.cmp _ _).1 h5, (he.cmp _ _).1 h6⟩

end Transport

section Order

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- Page 11, with the exact condition: `𝓡̄(a, b, c)` iff `𝓡(a, b, c)`, or
`b ∈ {a, c}` with `a, c` comparable. -/
@[montpellier "156-3, 11"]
theorem btwLe_iff (a b c : α) : BtwLe a b c ↔ Btw a b c ∨ ((b = a ∨ b = c) ∧ Cmp a c) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · by_cases e1 : b = a
      · exact Or.inr ⟨Or.inl e1, Or.inl (h1.trans h2)⟩
      by_cases e2 : b = c
      · exact Or.inr ⟨Or.inr e2, Or.inl (h1.trans h2)⟩
      exact Or.inl (Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm e1), lt_of_le_of_ne h2 e2⟩)
    · by_cases e1 : b = a
      · exact Or.inr ⟨Or.inl e1, Or.inr (h1.trans h2)⟩
      by_cases e2 : b = c
      · exact Or.inr ⟨Or.inr e2, Or.inr (h1.trans h2)⟩
      exact Or.inl (Or.inr ⟨lt_of_le_of_ne h1 (Ne.symm e2), lt_of_le_of_ne h2 e1⟩)
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨rfl | rfl, h | h⟩)
    · exact Or.inl ⟨h1.le, h2.le⟩
    · exact Or.inr ⟨h1.le, h2.le⟩
    · exact Or.inl ⟨le_rfl, h⟩
    · exact Or.inr ⟨h, le_rfl⟩
    · exact Or.inl ⟨h, le_rfl⟩
    · exact Or.inr ⟨le_rfl, h⟩

/-- The reading's form « `𝓡̄(a, b, c)` iff `𝓡(a, b, c)` or `b ∈ {a, c}` » fails
for incomparable `a, c`: here `b = a` and `𝓡̄(a, a, c)` is false. -/
@[montpellier "156-3, 11"]
theorem btwLe_reading_fails : ¬ BtwLe ((0 : ℕ), (1 : ℕ)) (0, 1) (1, 0) := by
  simp [BtwLe, Prod.le_def]

/-- The order read on betweenness from a pair `a < b` (pages 11–13): `u ≤ v`
iff there are `x ∈ L_{≤a}` and `y ∈ L_{≥b}` with `u, v` between `x` and `y`
and `u` between `x` and `v`. -/
def ReadLe (a b u v : α) : Prop :=
  ∃ x y, (x = a ∨ Btw b a x) ∧ (y = b ∨ Btw a b y) ∧ BtwLe x u y ∧ BtwLe x v y ∧ BtwLe x u v

/-- **Pages 11–13.** On a poset directed both ways (condition b), the order is
read on betweenness from any pair `a < b`. -/
@[montpellier "156-3, 11–13"]
theorem le_iff_readLe (low : ∀ x y : α, ∃ z, z ≤ x ∧ z ≤ y)
    (high : ∀ x y : α, ∃ z, x ≤ z ∧ y ≤ z) {a b : α} (hab : a < b) (u v : α) :
    u ≤ v ↔ ReadLe a b u v := by
  constructor
  · intro huv
    obtain ⟨x, hxu, hxa⟩ := low u a
    obtain ⟨y, hvy, hby⟩ := high v b
    exact ⟨x, y, hxa.eq_or_lt.imp id fun e => Or.inr ⟨e, hab⟩,
      hby.eq_or_lt.imp Eq.symm fun e => Or.inl ⟨hab, e⟩, Or.inl ⟨hxu, huv.trans hvy⟩,
      Or.inl ⟨hxu.trans huv, hvy⟩, Or.inl ⟨hxu, huv⟩⟩
  · rintro ⟨x, y, hx, hy, h1, h2, h3⟩
    have hxa : x ≤ a := by
      rcases hx with rfl | ⟨h, -⟩ | ⟨h, -⟩
      · exact le_rfl
      · exact absurd h (lt_asymm hab)
      · exact h.le
    have hby : b ≤ y := by
      rcases hy with rfl | ⟨-, h⟩ | ⟨-, h⟩
      · exact le_rfl
      · exact h.le
      · exact absurd h (lt_asymm hab)
    have hxy : x < y := hxa.trans_lt (hab.trans_le hby)
    have mid : ∀ w, BtwLe x w y → x ≤ w := fun w hw => by
      rcases hw with ⟨h, -⟩ | ⟨h, h'⟩
      · exact h
      · exact absurd (h.trans h') (not_le_of_gt hxy)
    rcases h3 with ⟨-, h⟩ | ⟨-, hux⟩
    · exact h
    · exact (le_antisymm hux (mid u h1)).trans_le (mid v h2)

theorem btwLe_transport {e : α ≃ β} (hcmp : ∀ x y, Cmp (e x) (e y) ↔ Cmp x y)
    (hbtw : ∀ x y z, Btw (e x) (e y) (e z) ↔ Btw x y z) (a b c : α) :
    BtwLe (e a) (e b) (e c) ↔ BtwLe a b c := by
  rw [btwLe_iff, btwLe_iff, hbtw, hcmp, e.injective.eq_iff, e.injective.eq_iff]

theorem readLe_transport {e : α ≃ β} (hcmp : ∀ x y, Cmp (e x) (e y) ↔ Cmp x y)
    (hbtw : ∀ x y z, Btw (e x) (e y) (e z) ↔ Btw x y z) (a b u v : α) :
    ReadLe (e a) (e b) (e u) (e v) ↔ ReadLe a b u v := by
  simp only [ReadLe, e.surjective.exists, btwLe_transport hcmp hbtw, hbtw, e.injective.eq_iff]

/-- The case of `order_eq_or_dual` where `e` keeps the orientation of one
strict pair. -/
theorem iso_of_lt (lowα : ∀ x y : α, ∃ z, z ≤ x ∧ z ≤ y)
    (highα : ∀ x y : α, ∃ z, x ≤ z ∧ y ≤ z) (lowβ : ∀ x y : β, ∃ z, z ≤ x ∧ z ≤ y)
    (highβ : ∀ x y : β, ∃ z, x ≤ z ∧ y ≤ z) {e : α ≃ β}
    (hcmp : ∀ x y, Cmp (e x) (e y) ↔ Cmp x y)
    (hbtw : ∀ x y z, Btw (e x) (e y) (e z) ↔ Btw x y z) {a b : α} (hab : a < b)
    (heab : e a < e b) (x y : α) : e x ≤ e y ↔ x ≤ y := by
  rw [le_iff_readLe lowβ highβ heab, le_iff_readLe lowα highα hab,
    readLe_transport hcmp hbtw]

/-- **Pages 11–13.** On posets directed both ways, a bijection preserving
comparability and strict betweenness is an order isomorphism or an order
anti-isomorphism: betweenness determines the order up to reversal. -/
@[montpellier "156-3, 11–13"]
theorem order_eq_or_dual (lowα : ∀ x y : α, ∃ z, z ≤ x ∧ z ≤ y)
    (highα : ∀ x y : α, ∃ z, x ≤ z ∧ y ≤ z) (lowβ : ∀ x y : β, ∃ z, z ≤ x ∧ z ≤ y)
    (highβ : ∀ x y : β, ∃ z, x ≤ z ∧ y ≤ z) (e : α ≃ β)
    (hcmp : ∀ x y, Cmp (e x) (e y) ↔ Cmp x y)
    (hbtw : ∀ x y z, Btw (e x) (e y) (e z) ↔ Btw x y z) :
    (∀ x y, e x ≤ e y ↔ x ≤ y) ∨ (∀ x y, e y ≤ e x ↔ x ≤ y) := by
  by_cases hex : ∃ a b : α, a < b
  · obtain ⟨a, b, hab⟩ := hex
    rcases (hcmp a b).2 (Or.inl hab.le) with h | h
    · exact Or.inl (iso_of_lt lowα highα lowβ highβ hcmp hbtw hab
        (lt_of_le_of_ne h (e.injective.ne hab.ne)))
    · -- reverse `β`
      let e' : α ≃ βᵒᵈ := e.trans OrderDual.toDual
      have hcmp' : ∀ x y, Cmp (e' x) (e' y) ↔ Cmp x y := fun x y => by
        rw [← hcmp]; exact or_comm
      have hbtw' : ∀ x y z, Btw (e' x) (e' y) (e' z) ↔ Btw x y z := fun x y z => by
        rw [← hbtw]; unfold Btw; simp only [e', Equiv.trans_apply, OrderDual.toDual_lt_toDual]
        tauto
      have := iso_of_lt (β := βᵒᵈ) lowα highα (fun x y => highβ x y)
        (fun x y => lowβ x y) hcmp' hbtw' hab
        (show e' a < e' b from (lt_of_le_of_ne h (e.injective.ne hab.ne') : e b < e a))
      exact Or.inr fun x y => by simpa [e'] using this x y
  · simp only [not_exists] at hex
    have eq_of_le : ∀ {x y : α}, x ≤ y → x = y := fun h => h.eq_of_not_lt (hex _ _)
    exact Or.inl fun x y => ⟨fun h => ((hcmp x y).1 (Or.inl h)).elim id fun h' => (eq_of_le h').ge,
      fun h => eq_of_le h ▸ le_rfl⟩

/-- **The finding, pages 11–15.** A bijection between tronçons ordonnés that
preserves comparability and, for every comparable pair `ε`, the partition of
`C(ε)` into its pieces, is an order isomorphism or an order anti-isomorphism.
Only conditions b) and c) of page 8 are used. -/
@[montpellier "156-3, 11–15"]
theorem order_of_cuts (hα : Troncon α) (hβ : Troncon β) {e : α ≃ β}
    (he : PreservesCuts e) :
    (∀ x y, e x ≤ e y ↔ x ≤ y) ∨ (∀ x y, e y ≤ e x ↔ x ≤ y) :=
  order_eq_or_dual hα.low hα.high hβ.low hβ.high e he.cmp
    (btw_transport hα.dense hβ.dense he)

/-- `ℚ` is a tronçon (an « intervalle »). -/
theorem troncon_rat : Troncon ℚ where
  dir_down a x y hx hy := ⟨min x y, lt_min hx hy, min_le_left _ _, min_le_right _ _⟩
  dir_up a x y hx hy := ⟨max x y, le_max_left _ _, le_max_right _ _, max_lt hx hy⟩
  low x y := ⟨min x y, min_le_left _ _, min_le_right _ _⟩
  high x y := ⟨max x y, le_max_left _ _, le_max_right _ _⟩
  dense x y h := exists_between h
  card := ⟨0, 1, by norm_num⟩

/-- Comparability alone does not determine the order up to reversal, already
for the totally ordered tronçon `ℚ`: the transposition of `0` and `1` preserves
comparability and is neither increasing nor decreasing. -/
@[montpellier "156-3, 11–15"]
theorem cmp_alone_insufficient :
    ∃ e : ℚ ≃ ℚ, (∀ x y, Cmp (e x) (e y) ↔ Cmp x y) ∧
      ¬ ((∀ x y, e x ≤ e y ↔ x ≤ y) ∨ (∀ x y, e y ≤ e x ↔ x ≤ y)) := by
  refine ⟨Equiv.swap 0 1, fun x y => ⟨fun _ => le_total x y, fun _ => le_total _ _⟩, ?_⟩
  rintro (h | h)
  · have := h 0 1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
    norm_num at this
  · have := h 1 2
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)]
      at this
    norm_num at this

end Order

section Lemmas

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- **Lemme, page 13**, with b): if `u, v` are between `x` and `y`, `u` between `x`
and `v`, and `x < y`, then `x ≤ u ≤ v ≤ y`. -/
@[montpellier "156-3, 13"]
theorem lemma_p13 {x y u v : α} (hu : BtwLe x u y) (hv : BtwLe x v y) (hb : BtwLe x u v)
    (hxy : x < y) : x ≤ u ∧ u ≤ v ∧ v ≤ y := by
  have hu' : x ≤ u ∧ u ≤ y := hu.resolve_right fun h => not_le_of_gt hxy (h.1.trans h.2)
  have hv' : x ≤ v ∧ v ≤ y := hv.resolve_right fun h => not_le_of_gt hxy (h.1.trans h.2)
  rcases hb with ⟨-, h⟩ | ⟨hvu, hux⟩
  · exact ⟨hu'.1, h, hv'.2⟩
  · have e1 : u = x := le_antisymm hux hu'.1
    have e2 : v = x := le_antisymm (hvu.trans hux) hv'.1
    exact ⟨hu'.1, (e1.trans e2.symm).le, hv'.2⟩

/-- **Lemme, page 13**, with c) in place of b) (« une des deux suffit »): if `u, v`
are between `x` and `y`, `v` between `u` and `y`, and `x < y`, then `x ≤ u ≤ v ≤ y`. -/
@[montpellier "156-3, 13"]
theorem lemma_p13' {x y u v : α} (hu : BtwLe x u y) (hv : BtwLe x v y) (hc : BtwLe u v y)
    (hxy : x < y) : x ≤ u ∧ u ≤ v ∧ v ≤ y := by
  have hu' : x ≤ u ∧ u ≤ y := hu.resolve_right fun h => not_le_of_gt hxy (h.1.trans h.2)
  have hv' : x ≤ v ∧ v ≤ y := hv.resolve_right fun h => not_le_of_gt hxy (h.1.trans h.2)
  rcases hc with ⟨h, -⟩ | ⟨hyv, hvu⟩
  · exact ⟨hu'.1, h, hv'.2⟩
  · have e1 : v = y := le_antisymm hv'.2 hyv
    have e2 : u = y := le_antisymm hu'.2 (hyv.trans hvu)
    exact ⟨hu'.1, (e2.trans e1.symm).le, hv'.2⟩

/-- Page 11: in a dense poset, two distinct elements are comparable (« disjoints »)
iff some element is strictly between them. -/
@[montpellier "156-3, 11"]
theorem cmp_iff_exists_btw (hd : ∀ x y : α, x < y → ∃ z, x < z ∧ z < y) {a b : α}
    (hab : a ≠ b) : Cmp a b ↔ ∃ c, Btw a c b := by
  constructor
  · rintro (h | h)
    · obtain ⟨c, h1, h2⟩ := hd a b (lt_of_le_of_ne h hab)
      exact ⟨c, Or.inl ⟨h1, h2⟩⟩
    · obtain ⟨c, h1, h2⟩ := hd b a (lt_of_le_of_ne h hab.symm)
      exact ⟨c, Or.inr ⟨h1, h2⟩⟩
  · rintro ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl (h1.trans h2).le
    · exact Or.inr (h1.trans h2).le

/-- **Lemme, page 11**, in full: a bijection between tronçons that preserves strict
betweenness is an order isomorphism or an order anti-isomorphism. Comparability need
not be assumed: by density it is read on betweenness (`cmp_iff_exists_btw`). -/
@[montpellier "156-3, 11"]
theorem troncon_order_of_btw (hα : Troncon α) (hβ : Troncon β) (e : α ≃ β)
    (hbtw : ∀ x y z, Btw (e x) (e y) (e z) ↔ Btw x y z) :
    (∀ x y, e x ≤ e y ↔ x ≤ y) ∨ (∀ x y, e y ≤ e x ↔ x ≤ y) := by
  refine order_eq_or_dual hα.low hα.high hβ.low hβ.high e (fun x y => ?_) hbtw
  by_cases hxy : x = y
  · subst hxy
    exact iff_of_true (Or.inl le_rfl) (Or.inl le_rfl)
  rw [cmp_iff_exists_btw hβ.dense (e.injective.ne hxy), cmp_iff_exists_btw hα.dense hxy]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := e.surjective c
    exact ⟨c, (hbtw x c y).1 hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨e c, (hbtw x c y).2 hc⟩

end Lemmas

section PseudoTroncons

/-- A pseudo-tronçon of `𝓛` given by its ends (pages 24–26): a lower end `lo` and an upper
end `hi` (`none` when there is none on that side), each with whether it belongs to the
part. `]a, b[`, `]a, b]`, `[a, b]`, `𝓛_{<a}`, `𝓛_{≥b}`, `𝓛`, a point `{a}` are all of this
form; `Valid` below says which data are pseudo-tronçons. The ends are those of the closure,
`∂T' = ∂T` for `T' = T ∖ α` (page 26), the extreme elements of `𝓛` left aside: they are
comparable to everything, so they play no part in the moderate position. -/
structure PT (α : Type*) where
  /-- the lower end, `none` when the part is not bounded below by an end -/
  lo : Option α
  /-- the lower end belongs to the part -/
  loIn : Prop
  /-- the upper end, `none` when the part is not bounded above by an end -/
  hi : Option α
  /-- the upper end belongs to the part -/
  hiIn : Prop

namespace PT

variable {α : Type*} [PartialOrder α]

/-- The points of a pseudo-tronçon. -/
def carrier (T : PT α) : Set α :=
  {x | (∀ c, T.lo = some c → c < x ∨ (T.loIn ∧ c = x)) ∧
    ∀ d, T.hi = some d → x < d ∨ (T.hiIn ∧ x = d)}

/-- Its ends `∂T` (page 26). -/
def ends (T : PT α) : Set α := {c | T.lo = some c} ∪ {d | T.hi = some d}

/-- The data are a pseudo-tronçon: a point `{c}` (both ends `c`, both in), or a tronçon with
`c < d`; a part bounded on one side only is non-empty. -/
structure Valid (T : PT α) : Prop where
  /-- two ends: `c < d`, or a point -/
  both : ∀ c d, T.lo = some c → T.hi = some d → c < d ∨ (c = d ∧ T.loIn ∧ T.hiIn)
  /-- `𝓛_{≤d}` or `𝓛_{<d}` is non-empty -/
  left : T.lo = none → ∀ d, T.hi = some d → T.hiIn ∨ ∃ x, x < d
  /-- `𝓛_{≥c}` or `𝓛_{>c}` is non-empty -/
  right : T.hi = none → ∀ c, T.lo = some c → T.loIn ∨ ∃ x, c < x

/-- `T ≺ T'`, as in the body of page 27: `t < t'` for all `t ∈ T`, `t' ∈ T'`. -/
def Prec (T T' : PT α) : Prop := ∀ t ∈ T.carrier, ∀ t' ∈ T'.carrier, t < t'

/-- `T` and `T'` are in moderate relative position (page 26): `∂T ∪ ∂T'` is a chain. -/
def Moderate (T T' : PT α) : Prop :=
  ∀ x ∈ T.ends ∪ T'.ends, ∀ y ∈ T.ends ∪ T'.ends, Cmp x y

/-- `T ≺ T'` with the margin of page 27: moderate position (and disjointness, which
follows). -/
def PrecM (T T' : PT α) : Prop := Prec T T' ∧ Moderate T T'

/-- `T` and `T'` « se raccordent » (page 27): the upper end of `T` is the lower end `a` of
`T'`, and `a` belongs to `T` or to `T'`. -/
def Raccord (T T' : PT α) : Prop :=
  ∃ a, T.hi = some a ∧ T'.lo = some a ∧ (a ∈ T.carrier ∨ a ∈ T'.carrier)

/-- Condition a) of page 28, for a relation `r` standing for `≺`: `T ≺ T'`, and `T`, `T'`
do not « se raccorder »: `a ∈ T` or `b ∈ T'` implies `a ≠ b`. -/
def CondA (r : PT α → PT α → Prop) (T T' : PT α) (a b : α) : Prop :=
  r T T' ∧ ((a ∈ T.carrier ∨ b ∈ T'.carrier) → a ≠ b)

/-- Condition b) of page 28: some `x` with `T ⊂ 𝓛_{<x}` and `T' ⊂ 𝓛_{>x}`. -/
def CondB (T T' : PT α) : Prop :=
  ∃ x, (∀ t ∈ T.carrier, t < x) ∧ ∀ t' ∈ T'.carrier, x < t'

/-- Condition c) of page 28: a pseudo-tronçon `S` with `T ≺ S ≺ T'`, `T` and `S`, `S` and
`T'` « se raccordant ». -/
def CondC (r : PT α → PT α → Prop) (T T' : PT α) : Prop :=
  ∃ S : PT α, S.Valid ∧ r T S ∧ r S T' ∧ Raccord T S ∧ Raccord S T'

/-- The interstitial pseudo-tronçon between `T` and `T'` (page 28), as the reading
describes it: ends `a`, `b`, containing `a` iff `a ∉ T`, and `b` iff `b ∉ T'`. -/
def interstitial (T T' : PT α) (a b : α) : PT α :=
  ⟨some a, a ∉ T.carrier, some b, b ∉ T'.carrier⟩

/-- The open tronçon `]p, q[`. -/
def Ioo (p q : α) : PT α := ⟨some p, False, some q, False⟩

/-- The point `{p}`. -/
def point (p : α) : PT α := ⟨some p, True, some p, True⟩

/-- `T` has no strict minorant (Corollaire 1 of page 28, « sans minorant »). -/
def NoStrictMinorant (T : PT α) : Prop := ¬ ∃ x, ∀ s ∈ T.carrier, x < s

/-- `T` has no strict majorant. -/
def NoStrictMajorant (T : PT α) : Prop := ¬ ∃ x, ∀ s ∈ T.carrier, s < x

variable {T T' S : PT α} {a b c d x : α}

theorem mem_of_lt (h1 : ∀ c, T.lo = some c → c < x) (h2 : ∀ d, T.hi = some d → x < d) :
    x ∈ T.carrier :=
  ⟨fun c hc => Or.inl (h1 c hc), fun d hd => Or.inl (h2 d hd)⟩

theorem le_of_mem_lo (hx : x ∈ T.carrier) (hc : T.lo = some c) : c ≤ x :=
  (hx.1 c hc).elim le_of_lt fun h => h.2.le

theorem le_of_mem_hi (hx : x ∈ T.carrier) (hd : T.hi = some d) : x ≤ d :=
  (hx.2 d hd).elim le_of_lt fun h => h.2.le

theorem mem_point_of (hc : T.lo = some c) (hd : T.hi = some c) (h1 : T.loIn) (h2 : T.hiIn) :
    c ∈ T.carrier :=
  ⟨fun _ hc' => Or.inr ⟨h1, Option.some_injective _ (hc'.symm.trans hc)⟩,
    fun _ hd' => Or.inr ⟨h2, Option.some_injective _ (hd.symm.trans hd')⟩⟩

theorem mem_Ioo {p q : α} : x ∈ (Ioo p q).carrier ↔ p < x ∧ x < q := by
  simp [Ioo, carrier]

theorem mem_point {p : α} : x ∈ (point p).carrier ↔ x = p := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 p rfl with h | ⟨-, h⟩ <;> rcases h2 p rfl with h' | ⟨-, h'⟩
    · exact absurd (h.trans h') (lt_irrefl _)
    · exact h'
    · exact h.symm
    · exact h'
  · rintro rfl
    exact mem_point_of rfl rfl trivial trivial

theorem valid_Ioo {p q : α} (h : p < q) : (Ioo p q).Valid where
  both c d hc hd := by
    simp only [Ioo, Option.some.injEq] at hc hd
    exact Or.inl (hc ▸ hd ▸ h)
  left h := by simp [Ioo] at h
  right h := by simp [Ioo] at h

theorem valid_point (p : α) : (point p).Valid where
  both c d hc hd := by
    simp only [point, Option.some.injEq] at hc hd
    exact Or.inr ⟨hc.symm.trans hd, trivial, trivial⟩
  left h := by simp [point] at h
  right h := by simp [point] at h

theorem mem_interstitial :
    x ∈ (interstitial T T' a b).carrier ↔
      (a < x ∨ (a ∉ T.carrier ∧ a = x)) ∧ (x < b ∨ (b ∉ T'.carrier ∧ x = b)) := by
  simp [interstitial, carrier]

/-- A pseudo-tronçon with a lower end is non-empty. -/
theorem exists_mem_of_lo (hd : ∀ x y : α, x < y → ∃ z, x < z ∧ z < y) (hT : T.Valid)
    (hc : T.lo = some c) : ∃ x, x ∈ T.carrier := by
  cases hhi : T.hi with
  | none =>
    rcases hT.right hhi c hc with h | ⟨x, hx⟩
    · exact ⟨c, fun c' hc' => Or.inr ⟨h, Option.some_injective _ (hc'.symm.trans hc)⟩,
        fun d' hd' => by simp [hhi] at hd'⟩
    · exact ⟨x, mem_of_lt (fun c' hc' => Option.some_injective _ (hc.symm.trans hc') ▸ hx)
        fun d' hd' => by simp [hhi] at hd'⟩
  | some d =>
    rcases hT.both c d hc hhi with h | ⟨rfl, h1, h2⟩
    · obtain ⟨x, h1, h2⟩ := hd c d h
      exact ⟨x, mem_of_lt (fun c' hc' => Option.some_injective _ (hc.symm.trans hc') ▸ h1)
        fun d' hd' => Option.some_injective _ (hhi.symm.trans hd') ▸ h2⟩
    · exact ⟨c, mem_point_of hc hhi h1 h2⟩

/-- A pseudo-tronçon with an upper end is non-empty. -/
theorem exists_mem_of_hi (hd : ∀ x y : α, x < y → ∃ z, x < z ∧ z < y) (hT : T.Valid)
    (hd' : T.hi = some d) : ∃ x, x ∈ T.carrier := by
  cases hlo : T.lo with
  | none =>
    rcases hT.left hlo d hd' with h | ⟨x, hx⟩
    · exact ⟨d, fun c' hc' => by simp [hlo] at hc',
        fun d' h' => Or.inr ⟨h, Option.some_injective _ (hd'.symm.trans h')⟩⟩
    · exact ⟨x, mem_of_lt (fun c' hc' => by simp [hlo] at hc')
        fun d' h' => Option.some_injective _ (hd'.symm.trans h') ▸ hx⟩
  | some c => exact exists_mem_of_lo hd hT hlo

/-- Four bounds in two chains: some `z` lies strictly above both lower ones and below both
upper ones. -/
theorem exists_between₂ (hd : ∀ x y : α, x < y → ∃ z, x < z ∧ z < y) {x₁ x₂ y₁ y₂ : α}
    (h11 : x₁ < y₁) (h12 : x₁ < y₂) (h21 : x₂ < y₁) (h22 : x₂ < y₂) (hx : Cmp x₁ x₂)
    (hy : Cmp y₁ y₂) : ∃ z, x₁ < z ∧ x₂ < z ∧ z < y₁ ∧ z < y₂ := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨z, h1, h2⟩ := hd x₂ y₁ h21
    exact ⟨z, hx.trans_lt h1, h1, h2, h2.trans_le hy⟩
  · obtain ⟨z, h1, h2⟩ := hd x₂ y₂ h22
    exact ⟨z, hx.trans_lt h1, h1, h2.trans_le hy, h2⟩
  · obtain ⟨z, h1, h2⟩ := hd x₁ y₁ h11
    exact ⟨z, h1, hx.trans_lt h1, h2, h2.trans_le hy⟩
  · obtain ⟨z, h1, h2⟩ := hd x₁ y₂ h12
    exact ⟨z, h1, hx.trans_lt h1, h2.trans_le hy, h2⟩

/-- The Proposition of page 28 as on the page, `≺` being the relation of the body of
page 27: for pseudo-tronçons with `a = Sup T` and `b = Inf T'`, conditions a), b), c) are
equivalent. -/
@[montpellier "156-3, 28"]
def Prop28 (α : Type*) [PartialOrder α] : Prop :=
  ∀ (T T' : PT α) (a b : α), T.Valid → T'.Valid → T.hi = some a → T'.lo = some b →
    (CondA Prec T T' a b ↔ CondB T T') ∧ (CondA Prec T T' a b ↔ CondC Prec T T')

/-- The description of the interstitial on page 28: under a), `S` is the set of `x` with
`T ⊂ 𝓛_{<x}`, `T' ⊂ 𝓛_{>x}`. -/
@[montpellier "156-3, 28"]
def Prop28Set (α : Type*) [PartialOrder α] : Prop :=
  ∀ (T T' : PT α) (a b : α), T.Valid → T'.Valid → T.hi = some a → T'.lo = some b →
    CondA Prec T T' a b → ∃ S : PT α,
      S.carrier = {x | (∀ t ∈ T.carrier, t < x) ∧ ∀ t' ∈ T'.carrier, x < t'}

/-- **Corollaire 1, page 28**, as on the page: for a tronçon `T` strictly bounded below, the
set of its strict minorants is a pseudo-tronçon `S` with `S ≺ T`, `S` and `T` « se
raccordant », `S` without strict minorant. -/
@[montpellier "156-3, 28"]
def Cor1 (α : Type*) [PartialOrder α] : Prop :=
  ∀ T : PT α, T.Valid → (∀ c, T.lo = some c → T.hi ≠ some c) →
    (∃ x, ∀ t ∈ T.carrier, x < t) → ∃ S : PT α, S.Valid ∧
      S.carrier = {x | ∀ t ∈ T.carrier, x < t} ∧ Prec S T ∧ Raccord S T ∧ NoStrictMinorant S

/-- **Corollaire 2, page 28**, as on the page (« on définit de même »): for a tronçon `T`
strictly bounded above, the set of its strict majorants is a pseudo-tronçon `S` with
`T ≺ S`, `T` and `S` « se raccordant », `S` without strict majorant. -/
@[montpellier "156-3, 28"]
def Cor2 (α : Type*) [PartialOrder α] : Prop :=
  ∀ T : PT α, T.Valid → (∀ c, T.lo = some c → T.hi ≠ some c) →
    (∃ x, ∀ t ∈ T.carrier, t < x) → ∃ S : PT α, S.Valid ∧
      S.carrier = {x | ∀ t ∈ T.carrier, t < x} ∧ Prec T S ∧ Raccord T S ∧ NoStrictMajorant S

/-- **Page 27, corrected.** If `T ≺ T'` and `T`, `T'` are in moderate position, then
`Sup T ≤ Inf T'`. The page says « on voit de suite que `a ≤ b` »; without the moderate
position `a` and `b` need not be comparable (`DO.prec_not_moderate`). -/
theorem sup_le_inf (hd : ∀ x y : α, x < y → ∃ z, x < z ∧ z < y) (hT : T.Valid)
    (hT' : T'.Valid) (ha : T.hi = some a) (hb : T'.lo = some b) (hm : Moderate T T')
    (hp : Prec T T') : a ≤ b := by
  have ea : a ∈ T.ends ∪ T'.ends := Or.inl (Or.inr ha)
  have eb : b ∈ T.ends ∪ T'.ends := Or.inr (Or.inl hb)
  rcases hm a ea b eb with h | h
  · exact h
  rcases h.lt_or_eq with hba | rfl
  swap
  · exact le_rfl
  exfalso
  have key1 : ∀ z, z ∈ T.carrier → z ∈ T'.carrier → False := fun z h1 h2 =>
    lt_irrefl z (hp z h1 z h2)
  have key2 : ∀ t t', t ∈ T.carrier → t' ∈ T'.carrier → t' ≤ t → False := fun t t' h1 h2 h =>
    (hp t h1 t' h2).not_ge h
  have memT : ∀ z, (∀ c, T.lo = some c → c < z) → z < a → z ∈ T.carrier := fun z h1 h2 =>
    mem_of_lt h1 fun d hd => Option.some_injective _ (ha.symm.trans hd) ▸ h2
  have memT' : ∀ z, b < z → (∀ d, T'.hi = some d → z < d) → z ∈ T'.carrier := fun z h1 h2 =>
    mem_of_lt (fun c hc => Option.some_injective _ (hb.symm.trans hc) ▸ h1) h2
  cases hlo : T.lo with
  | none =>
    cases hhi : T'.hi with
    | none =>
      obtain ⟨z, h1, h2⟩ := hd b a hba
      exact key1 z (memT z (fun c hc => by simp [hlo] at hc) h2)
        (memT' z h1 fun d hd => by simp [hhi] at hd)
    | some d =>
      have cad := hm a ea d (Or.inr (Or.inr hhi))
      rcases hT'.both b d hb hhi with hbd | ⟨rfl, h1, h2⟩
      · obtain ⟨z, h1, -, h3, h4⟩ := exists_between₂ hd hba hbd hba hbd (Or.inl le_rfl) cad
        exact key1 z (memT z (fun c hc => by simp [hlo] at hc) h3)
          (memT' z h1 fun d' hd' => Option.some_injective _ (hhi.symm.trans hd') ▸ h4)
      · exact key1 b (memT b (fun c hc => by simp [hlo] at hc) hba)
          (mem_point_of hb hhi h1 h2)
  | some c =>
    have ec : c ∈ T.ends ∪ T'.ends := Or.inl (Or.inl hlo)
    have hlo' : ∀ c', T.lo = some c' → c' = c := fun c' hc' =>
      Option.some_injective _ (hc'.symm.trans hlo)
    cases hhi : T'.hi with
    | none =>
      rcases hT.both c a hlo ha with hca | ⟨rfl, h1, h2⟩
      · obtain ⟨z, h1, h2, h3, -⟩ :=
          exists_between₂ hd hba hba hca hca (hm b eb c ec) (Or.inl le_rfl)
        exact key1 z (memT z (fun c' hc' => hlo' c' hc' ▸ h2) h3)
          (memT' z h1 fun d hd => by simp [hhi] at hd)
      · exact key1 c (mem_point_of hlo ha h1 h2) (memT' c hba fun d hd => by simp [hhi] at hd)
    | some d =>
      have ed : d ∈ T.ends ∪ T'.ends := Or.inr (Or.inr hhi)
      rcases hT.both c a hlo ha with hca | ⟨rfl, h1, h2⟩ <;>
        rcases hT'.both b d hb hhi with hbd | ⟨rfl, h1', h2'⟩
      · rcases hm c ec d ed with hcd | hdc
        · rcases hcd.lt_or_eq with hcd | rfl
          · obtain ⟨z, h1, h2, h3, h4⟩ :=
              exists_between₂ hd hba hbd hca hcd (hm b eb c ec) (hm a ea d ed)
            exact key1 z (memT z (fun c' hc' => hlo' c' hc' ▸ h2) h3)
              (memT' z h1 fun d' hd' => Option.some_injective _ (hhi.symm.trans hd') ▸ h4)
          · obtain ⟨t, ht⟩ := exists_mem_of_lo hd hT hlo
            obtain ⟨t', ht'⟩ := exists_mem_of_hi hd hT' hhi
            exact key2 t t' ht ht' ((le_of_mem_hi ht' hhi).trans (le_of_mem_lo ht hlo))
        · obtain ⟨t, ht⟩ := exists_mem_of_lo hd hT hlo
          obtain ⟨t', ht'⟩ := exists_mem_of_hi hd hT' hhi
          exact key2 t t' ht ht'
            (((le_of_mem_hi ht' hhi).trans hdc).trans (le_of_mem_lo ht hlo))
      · -- `T'` is the point `{b}`
        have hbT' := mem_point_of hb hhi h1' h2'
        rcases hm b eb c ec with hbc | hcb
        · obtain ⟨t, ht⟩ := exists_mem_of_lo hd hT hlo
          exact key2 t b ht hbT' (hbc.trans (le_of_mem_lo ht hlo))
        · rcases hcb.lt_or_eq with hcb | rfl
          · exact key1 b (memT b (fun c' hc' => hlo' c' hc' ▸ hcb) hba) hbT'
          · obtain ⟨t, ht⟩ := exists_mem_of_lo hd hT hlo
            exact key2 t c ht hbT' (le_of_mem_lo ht hlo)
      · -- `T` is the point `{c}`
        have hcT := mem_point_of hlo ha h1 h2
        rcases hm c ec d ed with hcd | hdc
        · rcases hcd.lt_or_eq with hcd | rfl
          · exact key1 c hcT (memT' c hba fun d' hd' =>
              Option.some_injective _ (hhi.symm.trans hd') ▸ hcd)
          · obtain ⟨t', ht'⟩ := exists_mem_of_hi hd hT' hhi
            exact key2 c t' hcT ht' (le_of_mem_hi ht' hhi)
        · obtain ⟨t', ht'⟩ := exists_mem_of_hi hd hT' hhi
          exact key2 c t' hcT ht' ((le_of_mem_hi ht' hhi).trans hdc)
      · exact key2 c b (mem_point_of hlo ha h1 h2) (mem_point_of hb hhi h1' h2') hba.le

/-- In a tronçon, a pseudo-tronçon `T'` with lower end `b ∉ T'` has points below any
`x > b` (axiom a) of page 8). -/
theorem exists_mem_le (h : Troncon α) (hT' : T'.Valid) (hb : T'.lo = some b)
    (hnb : b ∉ T'.carrier) (hbx : b < x) : ∃ z ∈ T'.carrier, z ≤ x := by
  have hlo : ∀ c, T'.lo = some c → c = b := fun c hc =>
    Option.some_injective _ (hc.symm.trans hb)
  obtain ⟨e, he, hbe⟩ : ∃ e ∈ T'.carrier, b < e := by
    obtain ⟨e, he⟩ := exists_mem_of_lo h.dense hT' hb
    refine ⟨e, he, ?_⟩
    rcases he.1 b hb with h1 | ⟨-, rfl⟩
    · exact h1
    · exact absurd he hnb
  obtain ⟨z, hbz, hzx, hze⟩ := h.dir_down b x e hbx hbe
  refine ⟨z, ⟨fun c hc => Or.inl (hlo c hc ▸ hbz), fun d hd => ?_⟩, hzx⟩
  rcases he.2 d hd with h1 | ⟨h1, rfl⟩
  · exact Or.inl (hze.trans_lt h1)
  · exact hze.lt_or_eq.imp id fun e => ⟨h1, e⟩

/-- Dually, a pseudo-tronçon `T` with upper end `a ∉ T` has points above any `x < a`
(axiom a′) of page 8). -/
theorem exists_mem_ge (h : Troncon α) (hT : T.Valid) (ha : T.hi = some a)
    (hna : a ∉ T.carrier) (hxa : x < a) : ∃ z ∈ T.carrier, x ≤ z := by
  have hhi : ∀ d, T.hi = some d → d = a := fun d hd =>
    Option.some_injective _ (hd.symm.trans ha)
  obtain ⟨e, he, hea⟩ : ∃ e ∈ T.carrier, e < a := by
    obtain ⟨e, he⟩ := exists_mem_of_hi h.dense hT ha
    refine ⟨e, he, ?_⟩
    rcases he.2 a ha with h1 | ⟨-, rfl⟩
    · exact h1
    · exact absurd he hna
  obtain ⟨z, hxz, hez, hza⟩ := h.dir_up a x e hxa hea
  refine ⟨z, ⟨fun c hc => ?_, fun d hd => Or.inl (hhi d hd ▸ hza)⟩, hxz⟩
  rcases he.1 c hc with h1 | ⟨h1, rfl⟩
  · exact Or.inl (h1.trans_le hez)
  · exact hez.lt_or_eq.imp id fun e => ⟨h1, e⟩

theorem moderate_of_subset (hm : Moderate T T') {A B : PT α}
    (hs : A.ends ∪ B.ends ⊆ T.ends ∪ T'.ends) : Moderate A B := fun x hx y hy =>
  hm x (hs hx) y (hs hy)

theorem ends_interstitial_subset (ha : T.hi = some a) (hb : T'.lo = some b) :
    (interstitial T T' a b).ends ⊆ T.ends ∪ T'.ends := by
  rintro x (hx | hx)
  · simp only [interstitial, Set.mem_ofPred_eq, Option.some.injEq] at hx
    exact hx ▸ Or.inl (Or.inr ha)
  · simp only [interstitial, Set.mem_ofPred_eq, Option.some.injEq] at hx
    exact hx ▸ Or.inr (Or.inl hb)

/-- **Page 28**, a) ⇒ c) and the description of `S`: under a), with `a ≤ b`, the
interstitial `S` of the reading is a pseudo-tronçon with `∂S = {a, b}`, `T ≺ S ≺ T'`, `T` and
`S`, `S` and `T'` « se raccordant ». -/
theorem interstitial_spec (hm : Moderate T T') (ha : T.hi = some a) (hb : T'.lo = some b)
    (hab : a ≤ b) (hA : (a ∈ T.carrier ∨ b ∈ T'.carrier) → a ≠ b) :
    (interstitial T T' a b).Valid ∧ PrecM T (interstitial T T' a b) ∧
      PrecM (interstitial T T' a b) T' ∧ Raccord T (interstitial T T' a b) ∧
      Raccord (interstitial T T' a b) T' ∧ (interstitial T T' a b).ends = {a, b} := by
  have hnab : a = b → a ∉ T.carrier ∧ b ∉ T'.carrier := fun e =>
    ⟨fun h => hA (Or.inl h) e, fun h => hA (Or.inr h) e⟩
  refine ⟨⟨fun c d hc hd => ?_, fun h => by simp [interstitial] at h,
    fun h => by simp [interstitial] at h⟩, ⟨fun t ht s hs => ?_, ?_⟩,
    ⟨fun s hs t' ht' => ?_, ?_⟩, ⟨a, ha, rfl, ?_⟩, ⟨b, rfl, hb, ?_⟩, ?_⟩
  · simp only [interstitial, Option.some.injEq] at hc hd
    subst hc hd
    rcases hab.lt_or_eq with h | e
    · exact Or.inl h
    · exact Or.inr ⟨e, hnab e⟩
  · rw [mem_interstitial] at hs
    rcases hs.1 with h | ⟨h, rfl⟩
    · exact (le_of_mem_hi ht ha).trans_lt h
    · exact lt_of_le_of_ne (le_of_mem_hi ht ha) fun e => h (e ▸ ht)
  · exact moderate_of_subset hm (Set.union_subset Set.subset_union_left
      ((ends_interstitial_subset ha hb).trans le_rfl))
  · rw [mem_interstitial] at hs
    rcases hs.2 with h | ⟨h, rfl⟩
    · exact h.trans_le (le_of_mem_lo ht' hb)
    · exact lt_of_le_of_ne (le_of_mem_lo ht' hb) fun e => h (e ▸ ht')
  · exact moderate_of_subset hm (Set.union_subset (ends_interstitial_subset ha hb)
      Set.subset_union_right)
  · by_cases h : a ∈ T.carrier
    · exact Or.inl h
    · refine Or.inr (mem_interstitial.2 ⟨Or.inr ⟨h, rfl⟩, ?_⟩)
      rcases hab.lt_or_eq with h' | e
      · exact Or.inl h'
      · exact Or.inr ⟨(hnab e).2, e⟩
  · by_cases h : b ∈ T'.carrier
    · exact Or.inr h
    · refine Or.inl (mem_interstitial.2 ⟨?_, Or.inr ⟨h, rfl⟩⟩)
      rcases hab.lt_or_eq with h' | e
      · exact Or.inl h'
      · exact Or.inr ⟨(hnab e).1, e⟩
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    change some a = some x ∨ some b = some x ↔ _
    rw [Option.some.injEq, Option.some.injEq, eq_comm (a := a), eq_comm (a := b)]

/-- **Page 28**, uniqueness of the interstitial: any `S` as in c) has the points of
`interstitial T T' a b`. -/
theorem interstitial_unique (ha : T.hi = some a) (hb : T'.lo = some b) (hTS : Prec T S)
    (hST' : Prec S T') (h1 : Raccord T S) (h2 : Raccord S T') :
    S.carrier = (interstitial T T' a b).carrier := by
  obtain ⟨a', ha', hSa, hra⟩ := h1
  obtain ⟨b', hSb, hb', hrb⟩ := h2
  obtain rfl : a = a' := Option.some_injective _ (ha.symm.trans ha')
  obtain rfl : b = b' := Option.some_injective _ (hb.symm.trans hb')
  ext x
  rw [mem_interstitial]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · rcases hx.1 a hSa with h | ⟨-, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨fun h => lt_irrefl _ (hTS _ h _ hx), rfl⟩
    · rcases hx.2 b hSb with h | ⟨-, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨fun h => lt_irrefl _ (hST' _ hx _ h), rfl⟩
  · rintro ⟨h1 | ⟨h1, rfl⟩, h2 | ⟨h2, rfl⟩⟩
    · exact mem_of_lt (fun c hc => Option.some_injective _ (hSa.symm.trans hc) ▸ h1)
        fun d hd => Option.some_injective _ (hSb.symm.trans hd) ▸ h2
    · exact hrb.resolve_right h2
    · exact hra.resolve_left h1
    · exact hra.resolve_left h1

/-- **Proposition, page 28, corrected.** In a tronçon, for pseudo-tronçons `T`, `T'` *in
moderate position*, with `a = Sup T`, `b = Inf T'`, and `≺` taken with the margin of page 27
(`PrecM`), conditions a), b), c) are equivalent. The moderate position is added: without
it the statement fails (`DO.not_prop28`). Where the page uses it: only for `a ≤ b`
(`sup_le_inf`), in a) ⇒ b). -/
theorem prop28_corrected (h : Troncon α) (hT : T.Valid) (hT' : T'.Valid)
    (ha : T.hi = some a) (hb : T'.lo = some b) (hm : Moderate T T') :
    (CondA PrecM T T' a b ↔ CondB T T') ∧ (CondA PrecM T T' a b ↔ CondC PrecM T T') := by
  have AB : CondA PrecM T T' a b → CondB T T' := by
    rintro ⟨⟨hp, -⟩, hA⟩
    have hab := sup_le_inf h.dense hT hT' ha hb hm hp
    rcases hab.lt_or_eq with hlt | rfl
    · obtain ⟨x, h1, h2⟩ := h.dense a b hlt
      exact ⟨x, fun t ht => (le_of_mem_hi ht ha).trans_lt h1,
        fun t' ht' => h2.trans_le (le_of_mem_lo ht' hb)⟩
    · refine ⟨a, fun t ht => lt_of_le_of_ne (le_of_mem_hi ht ha) fun e => ?_,
        fun t' ht' => lt_of_le_of_ne (le_of_mem_lo ht' hb) fun e => ?_⟩
      · exact hA (Or.inl (e ▸ ht)) rfl
      · exact hA (Or.inr (e ▸ ht')) rfl
  have BA : CondB T T' → CondA PrecM T T' a b := by
    rintro ⟨x, h1, h2⟩
    refine ⟨⟨fun t ht t' ht' => (h1 t ht).trans (h2 t' ht'), hm⟩, ?_⟩
    rintro (haT | hbT') rfl
    · by_cases haT' : a ∈ T'.carrier
      · exact lt_asymm (h1 a haT) (h2 a haT')
      · obtain ⟨z, hz, hzx⟩ := exists_mem_le h hT' hb haT' (h1 a haT)
        exact (h2 z hz).not_ge hzx
    · by_cases haT : a ∈ T.carrier
      · exact lt_asymm (h1 a haT) (h2 a hbT')
      · obtain ⟨z, hz, hxz⟩ := exists_mem_ge h hT ha haT (h2 a hbT')
        exact (h1 z hz).not_ge hxz
  have AC : CondA PrecM T T' a b → CondC PrecM T T' := by
    rintro ⟨⟨hp, -⟩, hA⟩
    obtain ⟨h1, h2, h3, h4, h5, -⟩ :=
      interstitial_spec hm ha hb (sup_le_inf h.dense hT hT' ha hb hm hp) hA
    exact ⟨_, h1, h2, h3, h4, h5⟩
  have CA : CondC PrecM T T' → CondA PrecM T T' a b := by
    rintro ⟨S, hS, ⟨hTS, -⟩, ⟨hST', -⟩, ⟨a', ha', hSa, -⟩, ⟨b', hSb, hb', -⟩⟩
    obtain rfl : a = a' := Option.some_injective _ (ha.symm.trans ha')
    obtain rfl : b = b' := Option.some_injective _ (hb.symm.trans hb')
    obtain ⟨s, hs⟩ := exists_mem_of_lo h.dense hS hSa
    refine ⟨⟨fun t ht t' ht' => (hTS t ht s hs).trans (hST' s hs t' ht'), hm⟩, ?_⟩
    rintro hab rfl
    rcases hS.both a a hSa hSb with h' | ⟨-, h1, h2⟩
    · exact lt_irrefl _ h'
    · have haS := mem_point_of hSa hSb h1 h2
      rcases hab with h' | h'
      · exact lt_irrefl _ (hTS a h' a haS)
      · exact lt_irrefl _ (hST' a haS a h')
  exact ⟨⟨AB, BA⟩, ⟨AC, CA⟩⟩

/-- **The Proposition of page 28 with `a`, `b` a genuine supremum and infimum.** The page
says « si `a = Sup T`, `b = Inf T'` » (both transcriptions); here `a`, `b` are the ends of `T`,
`T'` and in addition `IsLUB T a`, `IsGLB T' b`. In a tronçon with doubled origin `]-1, 0[` has no
supremum (`DO.not_isLUB_T₁`), so `DO.not_prop28` does not refute this form. -/
@[montpellier "156-3, 28"]
def Prop28Sup (α : Type*) [PartialOrder α] : Prop :=
  ∀ (T T' : PT α) (a b : α), T.Valid → T'.Valid → T.hi = some a → T'.lo = some b →
    IsLUB T.carrier a → IsGLB T'.carrier b →
    (CondA Prec T T' a b ↔ CondB T T') ∧ (CondA Prec T T' a b ↔ CondC Prec T T')

/-- The description of the interstitial on page 28 with `a = Sup T`, `b = Inf T'` genuine: under
a), the set of `x` with `T ⊂ 𝓛_{<x}`, `T' ⊂ 𝓛_{>x}` is a pseudo-tronçon. -/
@[montpellier "156-3, 28"]
def Prop28SetSup (α : Type*) [PartialOrder α] : Prop :=
  ∀ (T T' : PT α) (a b : α), T.Valid → T'.Valid → T.hi = some a → T'.lo = some b →
    IsLUB T.carrier a → IsGLB T'.carrier b → CondA Prec T T' a b → ∃ S : PT α, S.Valid ∧
      S.carrier = {x | (∀ t ∈ T.carrier, t < x) ∧ ∀ t' ∈ T'.carrier, x < t'}

/-- With `a = Sup T` and `b = Inf T'` genuine, `T ≺ T'` gives `a ≤ b`: every point of `T'` bounds
`T`, so `a` bounds `T'` from below. -/
theorem sup_le_inf_of_isLUB (hlub : IsLUB T.carrier a) (hglb : IsGLB T'.carrier b)
    (hp : Prec T T') : a ≤ b :=
  hglb.2 fun _ ht' => hlub.2 fun _ ht => (hp _ ht _ ht').le

/-- With `a = Sup T`, `b = Inf T'` genuine and `a ≤ b`, the ends of `T` and `T'` form the chain
`c ≤ a ≤ b ≤ d`: `T` and `T'` are in moderate position. -/
theorem moderate_of_le (hd : ∀ x y : α, x < y → ∃ z, x < z ∧ z < y) (hT : T.Valid)
    (hT' : T'.Valid) (ha : T.hi = some a) (hb : T'.lo = some b) (hab : a ≤ b) :
    Moderate T T' := by
  obtain ⟨t, ht⟩ := exists_mem_of_hi hd hT ha
  obtain ⟨t', ht'⟩ := exists_mem_of_lo hd hT' hb
  have hc : ∀ c, T.lo = some c → c ≤ a := fun c hc =>
    (le_of_mem_lo ht hc).trans (le_of_mem_hi ht ha)
  have hd' : ∀ d, T'.hi = some d → b ≤ d := fun d hd =>
    (le_of_mem_lo ht' hb).trans (le_of_mem_hi ht' hd)
  -- each end is low (`≤ a`, the lower end of `T` or `a`) or high (`≥ b`)
  have cls : ∀ x ∈ T.ends ∪ T'.ends, (x ≤ a ∧ (T.lo = some x ∨ x = a)) ∨
      (b ≤ x ∧ (T'.hi = some x ∨ x = b)) := by
    rintro x ((hx | hx) | (hx | hx))
    · exact Or.inl ⟨hc x hx, Or.inl hx⟩
    · obtain rfl := Option.some_injective _ (ha.symm.trans hx)
      exact Or.inl ⟨le_rfl, Or.inr rfl⟩
    · obtain rfl := Option.some_injective _ (hb.symm.trans hx)
      exact Or.inr ⟨le_rfl, Or.inr rfl⟩
    · exact Or.inr ⟨hd' x hx, Or.inl hx⟩
  intro x hx y hy
  rcases cls x hx with ⟨hxa, hx'⟩ | ⟨hbx, hx'⟩ <;> rcases cls y hy with ⟨hya, hy'⟩ | ⟨hby, hy'⟩
  · rcases hx' with hx' | rfl <;> rcases hy' with hy' | rfl
    · exact Or.inl (Option.some_injective _ (hx'.symm.trans hy')).le
    · exact Or.inl hxa
    · exact Or.inr hya
    · exact Or.inl le_rfl
  · exact Or.inl ((hxa.trans hab).trans hby)
  · exact Or.inr ((hya.trans hab).trans hbx)
  · rcases hx' with hx' | rfl <;> rcases hy' with hy' | rfl
    · exact Or.inl (Option.some_injective _ (hx'.symm.trans hy')).le
    · exact Or.inr hbx
    · exact Or.inl hby
    · exact Or.inl le_rfl

/-- **Proposition, page 28, as the page states it** (`a = Sup T`, `b = Inf T'` genuine): in a
tronçon, with `≺` as in the body of page 27, a), b), c) are equivalent. The moderate position,
which `prop28_corrected` has to assume, follows here from the existence of the supremum and the
infimum (`moderate_of_le`); the failure in the doubled origin comes from `]-1, 0[` having no
supremum (`DO.not_isLUB_T₁`), the uniqueness of closures claimed in the margin of page 25 being
false (`DO.two_closures`). -/
theorem prop28_sup (h : Troncon α) : Prop28Sup α := by
  intro T T' a b hT hT' ha hb hlub hglb
  have key : Prec T T' → Moderate T T' := fun hp =>
    moderate_of_le h.dense hT hT' ha hb (sup_le_inf_of_isLUB hlub hglb hp)
  have hc := prop28_corrected h hT hT' ha hb
  have CA : CondC Prec T T' → CondA Prec T T' a b := by
    rintro ⟨S, hS, hTS, hST', ⟨a', ha', hSa, -⟩, ⟨b', hSb, hb', -⟩⟩
    obtain rfl : a = a' := Option.some_injective _ (ha.symm.trans ha')
    obtain rfl : b = b' := Option.some_injective _ (hb.symm.trans hb')
    obtain ⟨s, hs⟩ := exists_mem_of_lo h.dense hS hSa
    refine ⟨fun t ht t' ht' => (hTS t ht s hs).trans (hST' s hs t' ht'), ?_⟩
    rintro hab rfl
    rcases hS.both a a hSa hSb with h' | ⟨-, h1, h2⟩
    · exact lt_irrefl _ h'
    · have haS := mem_point_of hSa hSb h1 h2
      rcases hab with h' | h'
      · exact lt_irrefl _ (hTS a h' a haS)
      · exact lt_irrefl _ (hST' a haS a h')
  refine ⟨⟨fun hA => ?_, fun hB => ?_⟩, ⟨fun hA => ?_, CA⟩⟩
  · exact ((hc (key hA.1)).1.1 ⟨⟨hA.1, key hA.1⟩, hA.2⟩)
  · obtain ⟨x, h1, h2⟩ := hB
    have hp : Prec T T' := fun t ht t' ht' => (h1 t ht).trans (h2 t' ht')
    obtain ⟨⟨hp', -⟩, h'⟩ := (hc (key hp)).1.2 ⟨x, h1, h2⟩
    exact ⟨hp', h'⟩
  · obtain ⟨S, hS, ⟨hTS, -⟩, ⟨hST', -⟩, r1, r2⟩ :=
      (hc (key hA.1)).2.1 ⟨⟨hA.1, key hA.1⟩, hA.2⟩
    exact ⟨S, hS, hTS, hST', r1, r2⟩

/-- **The description of `S` on page 28, as the page states it** (`a = Sup T`, `b = Inf T'`
genuine): under a), `{x | T < x < T'}` is the interstitial pseudo-tronçon of ends `a`, `b`. -/
theorem prop28Set_sup (h : Troncon α) : Prop28SetSup α := by
  intro T T' a b hT hT' ha hb hlub hglb hA
  have hab := sup_le_inf_of_isLUB hlub hglb hA.1
  obtain ⟨hv, -⟩ := interstitial_spec (moderate_of_le h.dense hT hT' ha hb hab) ha hb hab hA.2
  refine ⟨_, hv, ?_⟩
  ext x
  rw [mem_interstitial, Set.mem_ofPred_eq]
  refine and_congr ⟨fun hx t ht => ?_, fun hx => ?_⟩ ⟨fun hx t ht => ?_, fun hx => ?_⟩
  · rcases hx with h' | ⟨haT, rfl⟩
    · exact (hlub.1 ht).trans_lt h'
    · exact lt_of_le_of_ne (hlub.1 ht) fun e => haT (e ▸ ht)
  · rcases (hlub.2 fun t ht => (hx t ht).le).lt_or_eq with h' | rfl
    · exact Or.inl h'
    · exact Or.inr ⟨fun haT => lt_irrefl _ (hx _ haT), rfl⟩
  · rcases hx with h' | ⟨hbT, rfl⟩
    · exact h'.trans_le (hglb.1 ht)
    · exact lt_of_le_of_ne (hglb.1 ht) fun e => hbT (e.symm ▸ ht)
  · rcases (hglb.2 fun t ht => (hx t ht).le).lt_or_eq with h' | rfl
    · exact Or.inl h'
    · exact Or.inr ⟨fun hbT => lt_irrefl _ (hx _ hbT), rfl⟩

/-- The left interstitial pseudo-tronçon of `T`, of lower end `c` (Corollaire 1, page 28,
as the reading gives it): `𝓛_{≤c}` if `c ∉ T`, `𝓛_{<c}` if `c ∈ T`. -/
def leftInterstitial (T : PT α) (c : α) : PT α := ⟨none, False, some c, c ∉ T.carrier⟩

/-- The right interstitial pseudo-tronçon of `T`, of upper end `d` (Corollaire 2):
`𝓛_{≥d}` if `d ∉ T`, `𝓛_{>d}` if `d ∈ T`. -/
def rightInterstitial (T : PT α) (d : α) : PT α := ⟨some d, d ∉ T.carrier, none, False⟩

theorem mem_leftInterstitial : x ∈ (leftInterstitial T c).carrier ↔
    x < c ∨ (c ∉ T.carrier ∧ x = c) := by
  simp [leftInterstitial, carrier]

theorem mem_rightInterstitial : x ∈ (rightInterstitial T d).carrier ↔
    d < x ∨ (d ∉ T.carrier ∧ d = x) := by
  simp [rightInterstitial, carrier]

/-- **Corollaire 1, page 28, corrected.** Let `T` be a pseudo-tronçon of lower end `c`,
strictly bounded below. The left interstitial `S` is a pseudo-tronçon with `S ≺ T` (moderate
position included), `S` and `T` « se raccordant », and no strict minorant. The page says `S`
is the set of strict minorants of `T`, which fails (`DO.not_cor1`). -/
theorem cor1_corrected (h : Troncon α) (hT : T.Valid) (hc : T.lo = some c)
    (hmin : ∃ x, ∀ t ∈ T.carrier, x < t) :
    (leftInterstitial T c).Valid ∧ PrecM (leftInterstitial T c) T ∧
      Raccord (leftInterstitial T c) T ∧ NoStrictMinorant (leftInterstitial T c) := by
  obtain ⟨x₀, hx₀⟩ := hmin
  -- if `c ∈ T`, some `y < c`
  have hlt : c ∈ T.carrier → ∃ y, y < c := fun hcT => by
    obtain ⟨z, hzx, hzc⟩ := h.low x₀ c
    rcases hzc.lt_or_eq with hzc | rfl
    · exact ⟨z, hzc⟩
    · exact absurd (hzx.trans_lt (hx₀ z hcT)) (lt_irrefl _)
  refine ⟨⟨fun c' d hc' _ => by simp [leftInterstitial] at hc', fun _ d hd => ?_,
    fun h' => by simp [leftInterstitial] at h'⟩, ⟨fun s hs t ht => ?_, fun u hu v hv => ?_⟩,
    ⟨c, rfl, hc, ?_⟩, ?_⟩
  · simp only [leftInterstitial, Option.some.injEq] at hd
    subst hd
    by_cases hcT : c ∈ T.carrier
    · exact Or.inr (hlt hcT)
    · exact Or.inl hcT
  · rw [mem_leftInterstitial] at hs
    rcases hs with hs | ⟨hcT, rfl⟩
    · exact hs.trans_le (le_of_mem_lo ht hc)
    · exact lt_of_le_of_ne (le_of_mem_lo ht hc) fun e => hcT (e ▸ ht)
  · -- the ends are `c` and those of `T`
    have key : ∀ w ∈ (leftInterstitial T c).ends ∪ T.ends, w = c ∨ T.hi = some w := by
      rintro w ((hw | hw) | (hw | hw))
      · simp [leftInterstitial] at hw
      · simp only [leftInterstitial, Set.mem_ofPred_eq, Option.some.injEq] at hw
        exact Or.inl hw.symm
      · exact Or.inl (Option.some_injective _ (hw.symm.trans hc))
      · exact Or.inr hw
    have cc : ∀ w, T.hi = some w → Cmp c w := fun w hw =>
      (hT.both c w hc hw).elim (fun h => Or.inl h.le) fun h => Or.inl h.1.le
    rcases key u hu with rfl | hu' <;> rcases key v hv with rfl | hv'
    · exact Or.inl le_rfl
    · exact cc v hv'
    · exact (cc u hu').symm
    · obtain rfl := Option.some_injective _ (hu'.symm.trans hv')
      exact Or.inl le_rfl
  · by_cases hcT : c ∈ T.carrier
    · exact Or.inr hcT
    · exact Or.inl (mem_leftInterstitial.2 (Or.inr ⟨hcT, rfl⟩))
  · rintro ⟨x, hx⟩
    obtain ⟨z, hzx, hzc⟩ := h.low x c
    rcases hzc.lt_or_eq with hzc | rfl
    · exact (hx z (mem_leftInterstitial.2 (Or.inl hzc))).not_ge hzx
    · by_cases hzT : z ∈ T.carrier
      · obtain ⟨y, hy⟩ := hlt hzT
        exact (hx y (mem_leftInterstitial.2 (Or.inl hy))).not_ge (hy.le.trans hzx)
      · exact (hx z (mem_leftInterstitial.2 (Or.inr ⟨hzT, rfl⟩))).not_ge hzx

/-- **Corollaire 1, page 28**: the conditions `(*)` characterise `S`. -/
theorem cor1_unique (h : Troncon α) (hc : T.lo = some c) (hS : Prec S T) (hr : Raccord S T)
    (hn : NoStrictMinorant S) : S.carrier = (leftInterstitial T c).carrier := by
  obtain ⟨c', hSc, hc', hrc⟩ := hr
  obtain rfl : c = c' := Option.some_injective _ (hc.symm.trans hc')
  ext x
  rw [mem_leftInterstitial]
  constructor
  · intro hx
    rcases hx.2 c hSc with h' | ⟨-, rfl⟩
    · exact Or.inl h'
    · exact Or.inr ⟨fun h' => lt_irrefl _ (hS _ hx _ h'), rfl⟩
  · rintro (hxc | ⟨hcT, rfl⟩)
    · refine ⟨fun e he => ?_, fun d hd => Or.inl (Option.some_injective _
        (hSc.symm.trans hd) ▸ hxc)⟩
      -- `e` belongs to `S` and is minimal
      have hin : S.loIn := by
        by_contra hne
        refine hn ⟨e, fun s hs => ?_⟩
        rcases hs.1 e he with h' | ⟨h', -⟩
        · exact h'
        · exact absurd h' hne
      have hmin : ∀ y, ¬ y < e := fun y hy => hn ⟨y, fun s hs => hy.trans_le
        (le_of_mem_lo hs he)⟩
      obtain ⟨z, hzx, hze⟩ := h.low x e
      rcases hze.lt_or_eq with hze | rfl
      · exact absurd hze (hmin z)
      · exact hzx.lt_or_eq.imp id fun e => ⟨hin, e⟩
    · exact hrc.resolve_right hcT

/-- **Corollaire 2, page 28, corrected** (the right interstitial, « de même »): for `T` of
upper end `d`, strictly bounded above, the right interstitial `S` satisfies `T ≺ S`, `T` and
`S` « se raccordant », and `S` has no strict majorant. -/
theorem cor2_corrected (h : Troncon α) (hT : T.Valid) (hd : T.hi = some d)
    (hmaj : ∃ x, ∀ t ∈ T.carrier, t < x) :
    (rightInterstitial T d).Valid ∧ PrecM T (rightInterstitial T d) ∧
      Raccord T (rightInterstitial T d) ∧ NoStrictMajorant (rightInterstitial T d) := by
  obtain ⟨x₀, hx₀⟩ := hmaj
  have hlt : d ∈ T.carrier → ∃ y, d < y := fun hdT => by
    obtain ⟨z, hxz, hdz⟩ := h.high x₀ d
    rcases hdz.lt_or_eq with hdz | rfl
    · exact ⟨z, hdz⟩
    · exact absurd ((hx₀ d hdT).trans_le hxz) (lt_irrefl _)
  refine ⟨⟨fun c' d' _ hd' => by simp [rightInterstitial] at hd',
    fun h' => by simp [rightInterstitial] at h', fun _ c hc' => ?_⟩,
    ⟨fun t ht s hs => ?_, fun u hu v hv => ?_⟩, ⟨d, hd, rfl, ?_⟩, ?_⟩
  · simp only [rightInterstitial, Option.some.injEq] at hc'
    subst hc'
    by_cases hdT : d ∈ T.carrier
    · exact Or.inr (hlt hdT)
    · exact Or.inl hdT
  · rw [mem_rightInterstitial] at hs
    rcases hs with hs | ⟨hdT, rfl⟩
    · exact (le_of_mem_hi ht hd).trans_lt hs
    · exact lt_of_le_of_ne (le_of_mem_hi ht hd) fun e => hdT (e ▸ ht)
  · have key : ∀ w ∈ T.ends ∪ (rightInterstitial T d).ends, w = d ∨ T.lo = some w := by
      rintro w ((hw | hw) | (hw | hw))
      · exact Or.inr hw
      · exact Or.inl (Option.some_injective _ (hw.symm.trans hd))
      · simp only [rightInterstitial, Set.mem_ofPred_eq, Option.some.injEq] at hw
        exact Or.inl hw.symm
      · simp [rightInterstitial] at hw
    have cc : ∀ w, T.lo = some w → Cmp w d := fun w hw =>
      (hT.both w d hw hd).elim (fun h => Or.inl h.le) fun h => Or.inl h.1.le
    rcases key u hu with rfl | hu' <;> rcases key v hv with rfl | hv'
    · exact Or.inl le_rfl
    · exact (cc v hv').symm
    · exact cc u hu'
    · obtain rfl := Option.some_injective _ (hu'.symm.trans hv')
      exact Or.inl le_rfl
  · by_cases hdT : d ∈ T.carrier
    · exact Or.inl hdT
    · exact Or.inr (mem_rightInterstitial.2 (Or.inr ⟨hdT, rfl⟩))
  · rintro ⟨x, hx⟩
    obtain ⟨z, hxz, hdz⟩ := h.high x d
    rcases hdz.lt_or_eq with hdz | rfl
    · exact (hx z (mem_rightInterstitial.2 (Or.inl hdz))).not_ge hxz
    · by_cases hzT : d ∈ T.carrier
      · obtain ⟨y, hy⟩ := hlt hzT
        exact (hx y (mem_rightInterstitial.2 (Or.inl hy))).not_ge (hxz.trans hy.le)
      · exact (hx d (mem_rightInterstitial.2 (Or.inr ⟨hzT, rfl⟩))).not_ge hxz

/-- **Corollaire 2, page 28**: the right interstitial is characterised likewise. -/
theorem cor2_unique (h : Troncon α) (hd : T.hi = some d) (hS : Prec T S) (hr : Raccord T S)
    (hn : NoStrictMajorant S) : S.carrier = (rightInterstitial T d).carrier := by
  obtain ⟨d', hd', hSd, hrd⟩ := hr
  obtain rfl : d = d' := Option.some_injective _ (hd.symm.trans hd')
  ext x
  rw [mem_rightInterstitial]
  constructor
  · intro hx
    rcases hx.1 d hSd with h' | ⟨-, rfl⟩
    · exact Or.inl h'
    · exact Or.inr ⟨fun h' => lt_irrefl _ (hS _ h' _ hx), rfl⟩
  · rintro (hdx | ⟨hdT, rfl⟩)
    · refine ⟨fun c hc => Or.inl (Option.some_injective _ (hSd.symm.trans hc) ▸ hdx),
        fun e he => ?_⟩
      have hin : S.hiIn := by
        by_contra hne
        refine hn ⟨e, fun s hs => ?_⟩
        rcases hs.2 e he with h' | ⟨h', -⟩
        · exact h'
        · exact absurd h' hne
      have hmax : ∀ y, ¬ e < y := fun y hy => hn ⟨y, fun s hs =>
        (le_of_mem_hi hs he).trans_lt hy⟩
      obtain ⟨z, hxz, hez⟩ := h.high x e
      rcases hez.lt_or_eq with hez | rfl
      · exact absurd hez (hmax z)
      · exact hxz.lt_or_eq.imp id fun e => ⟨hin, e⟩
    · exact hrd.resolve_left hdT

end PT

end PseudoTroncons


section DoubledOrigin

/-- The rationals with the origin doubled: two incomparable points `0` and `0'`, both above
the negative rationals and below the positive ones. A point is a pair `(q, flag)`, the flag
being `false` except for `0'`. This is the reading's example (page 22) of a tronçon that is
not `T₀`; here it serves as counterexample on page 28. -/
def DO : Type := {p : ℚ × Bool // p.1 ≠ 0 → p.2 = false}

namespace DO

instance : PartialOrder DO where
  le p q := p.val.1 < q.val.1 ∨ p = q
  le_refl _ := Or.inr rfl
  le_trans p q r hpq hqr := by
    rcases hpq with h | rfl
    · rcases hqr with h' | rfl
      · exact Or.inl (h.trans h')
      · exact Or.inl h
    · exact hqr
  le_antisymm p q hpq hqp := by
    rcases hpq with h | h
    · rcases hqp with h' | h'
      · exact absurd (h.trans h') (lt_irrefl _)
      · exact h'.symm
    · exact h

theorem le_def {p q : DO} : p ≤ q ↔ p.val.1 < q.val.1 ∨ p = q := Iff.rfl

theorem lt_iff {p q : DO} : p < q ↔ p.val.1 < q.val.1 := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  constructor
  · rintro ⟨h | rfl, h'⟩
    · exact h
    · exact absurd (Or.inr rfl) h'
  · intro h
    refine ⟨Or.inl h, ?_⟩
    rintro (h' | rfl)
    · exact lt_asymm h h'
    · exact lt_irrefl _ h

/-- The point `q` (for `q = 0`, the origin `0`). -/
def pt (q : ℚ) : DO := ⟨(q, false), fun _ => rfl⟩

/-- The second origin `0'`. -/
def o' : DO := ⟨(0, true), fun h => absurd rfl h⟩

@[simp] theorem pt_fst (q : ℚ) : (pt q).val.1 = q := rfl

@[simp] theorem o'_fst : o'.val.1 = 0 := rfl

theorem pt_ne_o' : pt 0 ≠ o' := fun h => by
  have := congrArg (fun p : DO => p.val.2) h
  simp [pt, o'] at this

theorem not_cmp : ¬ Cmp (pt 0) o' := by
  simp only [Cmp, le_def, pt_fst, o'_fst, lt_irrefl, false_or]
  rintro (h | h)
  · exact pt_ne_o' h
  · exact pt_ne_o' h.symm

theorem cmp_pt (q r : ℚ) : Cmp (pt q) (pt r) := by
  rcases le_total q r with h | h
  · rcases h.lt_or_eq with h | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl le_rfl
  · rcases h.lt_or_eq with h | rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inl le_rfl

/-- The rationals with doubled origin form a tronçon (axioms a)–d) of page 8). -/
theorem troncon : Troncon DO where
  dir_down a x y hx hy := by
    rw [lt_iff] at hx hy
    have := lt_min hx hy
    refine ⟨pt ((a.val.1 + min x.val.1 y.val.1) / 2), lt_iff.2 ?_, (lt_iff.2 ?_).le,
      (lt_iff.2 ?_).le⟩ <;> simp only [pt_fst]
    · linarith
    · linarith [min_le_left x.val.1 y.val.1]
    · linarith [min_le_right x.val.1 y.val.1]
  dir_up a x y hx hy := by
    rw [lt_iff] at hx hy
    have := max_lt hx hy
    refine ⟨pt ((a.val.1 + max x.val.1 y.val.1) / 2), (lt_iff.2 ?_).le, (lt_iff.2 ?_).le,
      lt_iff.2 ?_⟩ <;> simp only [pt_fst]
    · linarith [le_max_left x.val.1 y.val.1]
    · linarith [le_max_right x.val.1 y.val.1]
    · linarith
  low x y := ⟨pt (min x.val.1 y.val.1 - 1), (lt_iff.2 (by
    simp only [pt_fst]; linarith [min_le_left x.val.1 y.val.1])).le, (lt_iff.2 (by
    simp only [pt_fst]; linarith [min_le_right x.val.1 y.val.1])).le⟩
  high x y := ⟨pt (max x.val.1 y.val.1 + 1), (lt_iff.2 (by
    simp only [pt_fst]; linarith [le_max_left x.val.1 y.val.1])).le, (lt_iff.2 (by
    simp only [pt_fst]; linarith [le_max_right x.val.1 y.val.1])).le⟩
  dense x y h := by
    rw [lt_iff] at h
    exact ⟨pt ((x.val.1 + y.val.1) / 2), lt_iff.2 (by simp only [pt_fst]; linarith),
      lt_iff.2 (by simp only [pt_fst]; linarith)⟩
  card := ⟨pt 0, o', pt_ne_o'⟩

open PT

/-- A pseudo-tronçon containing both origins contains points of `]0, 1[` and of `]-1, 0[`:
it is never `{0, 0'}`, `𝓛_{<0} ∪ {0, 0'}` or `𝓛_{>0} ∪ {0, 0'}`. -/
theorem both_origins {S : PT DO} (h0 : pt 0 ∈ S.carrier) (h0' : o' ∈ S.carrier) :
    (∃ p ∈ S.carrier, 0 < p.val.1 ∧ p.val.1 < 1) ∧
      ∃ p ∈ S.carrier, -1 < p.val.1 ∧ p.val.1 < 0 := by
  have hlo : ∀ e, S.lo = some e → e.val.1 < 0 := fun e he => by
    rcases h0.1 e he with h | ⟨-, rfl⟩
    · simpa using lt_iff.1 h
    · rcases h0'.1 _ he with h | ⟨-, h⟩
      · simpa using lt_iff.1 h
      · exact absurd h pt_ne_o'
  have hhi : ∀ d, S.hi = some d → 0 < d.val.1 := fun d hd => by
    rcases h0.2 d hd with h | ⟨-, rfl⟩
    · simpa using lt_iff.1 h
    · rcases h0'.2 _ hd with h | ⟨-, h⟩
      · simpa using lt_iff.1 h
      · exact absurd h.symm pt_ne_o'
  refine ⟨?_, ?_⟩
  · cases hS : S.hi with
    | none =>
      refine ⟨pt (1 / 2), mem_of_lt (fun e he => lt_iff.2 ?_) (fun d hd => by simp [hS] at hd),
        by simp only [pt_fst]; norm_num, by simp only [pt_fst]; norm_num⟩
      simp only [pt_fst]; linarith [hlo e he]
    | some d =>
      have hd := hhi d hS
      have h1 := min_le_left d.val.1 1
      have h2 := min_le_right d.val.1 1
      have h3 : 0 < min d.val.1 1 := lt_min hd one_pos
      refine ⟨pt (min d.val.1 1 / 2), mem_of_lt (fun e he => lt_iff.2 ?_) (fun d' hd' => ?_),
        by simp only [pt_fst]; linarith, by simp only [pt_fst]; linarith⟩
      · simp only [pt_fst]; linarith [hlo e he]
      · obtain rfl := Option.some_injective _ (hS.symm.trans hd')
        exact lt_iff.2 (by simp only [pt_fst]; linarith)
  · cases hS : S.lo with
    | none =>
      refine ⟨pt (-1 / 2), mem_of_lt (fun e he => by simp [hS] at he) (fun d hd => lt_iff.2 ?_),
        by simp only [pt_fst]; norm_num, by simp only [pt_fst]; norm_num⟩
      simp only [pt_fst]; linarith [hhi d hd]
    | some e =>
      have he := hlo e hS
      have h1 := le_max_left e.val.1 (-1)
      have h2 := le_max_right e.val.1 (-1)
      have h3 : max e.val.1 (-1) < 0 := max_lt he (by norm_num)
      refine ⟨pt (max e.val.1 (-1) / 2), mem_of_lt (fun e' he' => ?_)
        (fun d hd => lt_iff.2 ?_), by simp only [pt_fst]; linarith,
        by simp only [pt_fst]; linarith⟩
      · obtain rfl := Option.some_injective _ (hS.symm.trans he')
        exact lt_iff.2 (by simp only [pt_fst]; linarith)
      · simp only [pt_fst]; linarith [hhi d hd]

/-- `]-1, 0[` in the tronçon with doubled origin. -/
abbrev T₁ : PT DO := Ioo (pt (-1)) (pt 0)

/-- `]0, 1[`. -/
abbrev T₂ : PT DO := Ioo (pt 0) (pt 1)

theorem mem_T₁ {x : DO} : x ∈ T₁.carrier ↔ -1 < x.val.1 ∧ x.val.1 < 0 := by
  rw [PT.mem_Ioo, lt_iff, lt_iff, pt_fst, pt_fst]

theorem mem_T₂ {x : DO} : x ∈ T₂.carrier ↔ 0 < x.val.1 ∧ x.val.1 < 1 := by
  rw [PT.mem_Ioo, lt_iff, lt_iff, pt_fst, pt_fst]

/-- Page 27, with `≺` as in the body of the page: `]-1, 0[ ≺ {0'}`, yet the ends `0` and `0'`
are incomparable, so the two are not in moderate position and `Sup T ≤ Inf T'` fails. The
second transcription (Book V) reads the margin as asserting that `≺` implies the moderate
position; this is the counterexample to that reading. -/
theorem prec_not_moderate :
    Prec T₁ (point o') ∧ ¬ Moderate T₁ (point o') ∧ ¬ pt 0 ≤ o' := by
  refine ⟨fun t ht t' ht' => ?_, fun hm => not_cmp (hm _ (Or.inl (Or.inr rfl)) _
    (Or.inr (Or.inl rfl))), fun h => not_cmp (Or.inl h)⟩
  rw [mem_point] at ht'
  subst ht'
  exact lt_iff.2 (by simpa using (mem_T₁.1 ht).2)

/-- **Page 28, the Proposition fails as stated.** In the tronçon with doubled origin,
`T = ]-1, 0[` and `T' = {0'}` satisfy a) (`a = 0 ≠ 0' = b`) but neither b) nor c). -/
theorem not_prop28 : ¬ Prop28 DO := by
  intro H
  have hA : CondA Prec T₁ (point o') (pt 0) o' := ⟨prec_not_moderate.1, fun _ => pt_ne_o'⟩
  have hT₁ : T₁.Valid := valid_Ioo (lt_iff.2 (by simp))
  obtain ⟨⟨hB, -⟩, -⟩ := H T₁ (point o') (pt 0) o' hT₁ (valid_point _) rfl rfl
  obtain ⟨x, h1, h2⟩ := hB hA
  have hx : x.val.1 < 0 := by simpa using lt_iff.1 (h2 o' (mem_point.2 rfl))
  have hm : -1 ≤ max x.val.1 (-1) := le_max_right _ _
  have hm' : x.val.1 ≤ max x.val.1 (-1) := le_max_left _ _
  have hm'' : max x.val.1 (-1) < 0 := max_lt hx (by norm_num)
  have ht : pt (max x.val.1 (-1) / 2) ∈ T₁.carrier :=
    mem_T₁.2 ⟨by simp only [pt_fst]; linarith, by simp only [pt_fst]; linarith⟩
  have := lt_iff.1 (h1 _ ht)
  simp only [pt_fst] at this
  linarith

/-- With `≺` as in the body of page 27, c) fails too for `]-1, 0[` and `{0'}`: no
pseudo-tronçon has ends `0` and `0'`. -/
theorem not_condC : ¬ CondC Prec T₁ (point o') := by
  rintro ⟨S, hS, -, -, ⟨a, ha, hSa, -⟩, ⟨b, hSb, hb, -⟩⟩
  obtain rfl : pt 0 = a := Option.some_injective _ ha
  obtain rfl : o' = b := Option.some_injective _ hb
  rcases hS.both _ _ hSa hSb with h | ⟨h, -⟩
  · exact not_cmp (Or.inl h.le)
  · exact pt_ne_o' h

/-- **Page 28, the description of `S` fails, even in moderate position.** For
`T = ]-1, 0[` and `T' = ]0, 1[`, in moderate position and not « se raccordant », the set
of `x` with `T < x < T'` is `{0, 0'}`, which is no pseudo-tronçon; the interstitial is
`{0}` (`interstitial_spec`). -/
theorem not_prop28Set : Moderate T₁ T₂ ∧ CondA PrecM T₁ T₂ (pt 0) (pt 0) ∧ ¬ Prop28Set DO := by
  have hm : Moderate T₁ T₂ := by
    have key : ∀ x ∈ T₁.ends ∪ T₂.ends, ∃ q, x = pt q := by
      rintro x ((h | h) | (h | h)) <;> exact ⟨_, (Option.some_injective _ h).symm⟩
    intro x hx y hy
    obtain ⟨q, rfl⟩ := key x hx
    obtain ⟨r, rfl⟩ := key y hy
    exact cmp_pt q r
  have hp : Prec T₁ T₂ := fun t ht t' ht' =>
    lt_iff.2 (by linarith [(mem_T₁.1 ht).2, (mem_T₂.1 ht').1])
  have hA : CondA PrecM T₁ T₂ (pt 0) (pt 0) := by
    refine ⟨⟨hp, hm⟩, ?_⟩
    rintro (h | h)
    · exact absurd (mem_T₁.1 h).2 (by simp)
    · exact absurd (mem_T₂.1 h).1 (by simp)
  refine ⟨hm, hA, fun H => ?_⟩
  obtain ⟨S, hS⟩ := H T₁ T₂ (pt 0) (pt 0) (valid_Ioo (lt_iff.2 (by simp)))
    (valid_Ioo (lt_iff.2 (by simp))) rfl rfl ⟨hA.1.1, hA.2⟩
  have mem : ∀ x : DO, x.val.1 = 0 → x ∈ S.carrier := fun x hx => by
    rw [hS]
    exact ⟨fun t ht => lt_iff.2 (by linarith [(mem_T₁.1 ht).2]),
      fun t ht => lt_iff.2 (by linarith [(mem_T₂.1 ht).1])⟩
  obtain ⟨⟨p, hp, hp1, hp2⟩, -⟩ := both_origins (mem _ rfl) (mem _ rfl)
  rw [hS] at hp
  exact lt_irrefl _ (hp.2 p (mem_T₂.2 ⟨hp1, hp2⟩))

/-- **`]-1, 0[` has no supremum** in the tronçon with doubled origin: `0` and `0'` are two
minimal upper bounds. So the counterexample `not_prop28` takes for `Sup T` an end of a chosen
closure, not a supremum, and does not refute `Prop28Sup`. -/
theorem not_isLUB_T₁ : ¬ ∃ a, IsLUB T₁.carrier a := by
  rintro ⟨a, ha⟩
  have ub : ∀ u : DO, 0 ≤ u.val.1 → u ∈ upperBounds T₁.carrier := fun u hu t ht =>
    (lt_iff.2 (lt_of_lt_of_le (mem_T₁.1 ht).2 hu)).le
  have h0 := ha.2 (ub (pt 0) (by simp))
  have h0' := ha.2 (ub o' (by simp))
  have hpos : 0 ≤ a.val.1 := by
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have hm : max a.val.1 (-1) < 0 := max_lt hneg (by norm_num)
    have ht : pt (max a.val.1 (-1) / 2) ∈ T₁.carrier := mem_T₁.2
      ⟨by simp only [pt_fst]; linarith [le_max_right a.val.1 (-1)],
        by simp only [pt_fst]; linarith⟩
    rcases ha.1 ht with h' | h'
    · simp only [pt_fst] at h'
      linarith [le_max_left a.val.1 (-1)]
    · have := congrArg (fun p : DO => p.val.1) h'
      simp only [pt_fst] at this
      linarith [le_max_left a.val.1 (-1)]
  rcases h0 with h0 | rfl
  · simp only [pt_fst] at h0
    linarith
  · rcases h0' with h0' | h0'
    · simp at h0'
    · exact pt_ne_o' h0'

/-- The closed pseudo-tronçon `[-1, 0]`. -/
abbrev C₀ : PT DO := ⟨some (pt (-1)), True, some (pt 0), True⟩

/-- The closed pseudo-tronçon `[-1, 0']`. -/
abbrev C₀' : PT DO := ⟨some (pt (-1)), True, some o', True⟩

/-- **The margin of page 25 fails in a non-total tronçon.** The margin says that the writing
`T' = T ∖ α` is unique, `T` being the smallest closed sub-tronçon containing `T'`. In the
tronçon with doubled origin `]-1, 0[` is `[-1, 0] ∖ {-1, 0}` and `[-1, 0'] ∖ {-1, 0'}`, and
neither closure contains the other. -/
theorem two_closures : C₀.Valid ∧ C₀'.Valid ∧ C₀.carrier \ {pt (-1), pt 0} = T₁.carrier ∧
    C₀'.carrier \ {pt (-1), o'} = T₁.carrier ∧ ¬ C₀.carrier ⊆ C₀'.carrier ∧
    ¬ C₀'.carrier ⊆ C₀.carrier := by
  have m0 : ∀ x : DO, x ∈ C₀.carrier ↔ (-1 < x.val.1 ∨ x = pt (-1)) ∧ (x.val.1 < 0 ∨ x = pt 0) :=
    fun x => by simp [carrier, lt_iff, eq_comm]
  have m0' : ∀ x : DO, x ∈ C₀'.carrier ↔ (-1 < x.val.1 ∨ x = pt (-1)) ∧ (x.val.1 < 0 ∨ x = o') :=
    fun x => by simp [carrier, lt_iff, eq_comm]
  have hne : pt (-1) ≠ pt 0 := fun e => by
    have := congrArg (fun p : DO => p.val.1) e
    norm_num at this
  have hne' : pt (-1) ≠ o' := fun e => by
    have := congrArg (fun p : DO => p.val.1) e
    norm_num at this
  refine ⟨⟨fun c d hc hd => Or.inl ?_, fun h => by simp at h, fun h => by simp at h⟩,
    ⟨fun c d hc hd => Or.inl ?_, fun h => by simp at h, fun h => by simp at h⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Option.some.injEq] at hc hd
    subst hc hd
    exact lt_iff.2 (by simp)
  · simp only [Option.some.injEq] at hc hd
    subst hc hd
    exact lt_iff.2 (by simp)
  · ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, m0, mem_T₁]
    constructor
    · rintro ⟨⟨h1 | h1, h2 | h2⟩, h3⟩
      · exact ⟨h1, h2⟩
      all_goals first | exact absurd (Or.inl h1) h3 | exact absurd (Or.inr h2) h3
    · rintro ⟨h1, h2⟩
      refine ⟨⟨Or.inl h1, Or.inl h2⟩, ?_⟩
      rintro (rfl | rfl) <;> simp at h1 h2
  · ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, m0', mem_T₁]
    constructor
    · rintro ⟨⟨h1 | h1, h2 | h2⟩, h3⟩
      · exact ⟨h1, h2⟩
      all_goals first | exact absurd (Or.inl h1) h3 | exact absurd (Or.inr h2) h3
    · rintro ⟨h1, h2⟩
      refine ⟨⟨Or.inl h1, Or.inl h2⟩, ?_⟩
      rintro (rfl | rfl) <;> simp at h1 h2
  · intro hs
    have := (m0' _).1 (hs ((m0 (pt 0)).2 ⟨Or.inl (by simp), Or.inr rfl⟩))
    rcases this.2 with h | h
    · simp at h
    · exact pt_ne_o' h
  · intro hs
    have := (m0 _).1 (hs ((m0' o').2 ⟨Or.inl (by simp), Or.inr rfl⟩))
    rcases this.2 with h | h
    · simp at h
    · exact pt_ne_o' h.symm

/-- **Corollaire 1 fails as stated**: the strict minorants of `]0, 1[` are
`𝓛_{<0} ∪ {0, 0'}`, which is no pseudo-tronçon. -/
theorem not_cor1 : ¬ Cor1 DO := by
  intro H
  obtain ⟨S, -, hS, -⟩ := H T₂ (valid_Ioo (lt_iff.2 (by simp)))
    (fun c hc h => by
      have := congrArg (fun p : DO => p.val.1)
        ((Option.some_injective _ hc).trans (Option.some_injective _ h).symm)
      norm_num at this)
    ⟨pt (-1), fun t ht => lt_iff.2 (by simp only [pt_fst]; linarith [(mem_T₂.1 ht).1])⟩
  have mem : ∀ x : DO, x.val.1 = 0 → x ∈ S.carrier := fun x hx => by
    rw [hS]
    exact fun t ht => lt_iff.2 (by linarith [(mem_T₂.1 ht).1])
  obtain ⟨⟨p, hp, hp1, hp2⟩, -⟩ := both_origins (mem _ rfl) (mem _ rfl)
  rw [hS] at hp
  exact lt_irrefl _ (hp p (mem_T₂.2 ⟨hp1, hp2⟩))

/-- **Corollaire 2 fails as stated**: the strict majorants of `]-1, 0[` are
`{0, 0'} ∪ 𝓛_{>0}`, which is no pseudo-tronçon. -/
theorem not_cor2 : ¬ Cor2 DO := by
  intro H
  obtain ⟨S, -, hS, -⟩ := H T₁ (valid_Ioo (lt_iff.2 (by simp)))
    (fun c hc h => by
      have := congrArg (fun p : DO => p.val.1)
        ((Option.some_injective _ hc).trans (Option.some_injective _ h).symm)
      norm_num at this)
    ⟨pt 1, fun t ht => lt_iff.2 (by simp only [pt_fst]; linarith [(mem_T₁.1 ht).2])⟩
  have mem : ∀ x : DO, x.val.1 = 0 → x ∈ S.carrier := fun x hx => by
    rw [hS]
    exact fun t ht => lt_iff.2 (by linarith [(mem_T₁.1 ht).2])
  obtain ⟨-, ⟨p, hp, hp1, hp2⟩⟩ := both_origins (mem _ rfl) (mem _ rfl)
  rw [hS] at hp
  exact lt_irrefl _ (hp p (mem_T₁.2 ⟨hp1, hp2⟩))

end DO

end DoubledOrigin

end Grothendieck.Folder156_3
