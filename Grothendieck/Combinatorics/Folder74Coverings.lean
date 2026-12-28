/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Hexagons
public import LeanPool.TwentySevenLines.OppositePairs
import Grothendieck.Attr

/-!
# Folder 74: the diagram of coverings `tria → Tria' → Hex`, `tria → Trtria → Hex` (page 72)

`T` is the set `tria` of the triads, `Hex` the set of the hexagons of linked triads (the
connected components of `triGraph`), `Trtria` the set of the triangles of biliées triads (the
classes of `biRel`), `Tria'` the set of the pairs of opposite triads (the classes of `oppRel`).

## Main results

* `page72_diagram`: the maps `T → Tria'`, `Tria' → Hex`, `T → Trtria`, `Trtria → Hex` have
  fibres of `2`, `3`, `3`, `2` elements, the square commutes (both composites are the hexagon
  of a triad) and is cartesian: `T ≃ Trtria ×_Hex Tria'`.

The covering `Hex → triHex` of degree 3 is `Folder74Hexagons.card_trihexagons` through
`Folder74Hexagons.page49_12`.

## References

* A. Grothendieck, folder 74, p. 72; modernised reading `transcripts/74/74.modern.tex`
* lean-pool, `LeanPool.TwentySevenLines` (the proofs taken from there)
-/

@[expose] public section

namespace Grothendieck.Folder74Coverings

open Function Folder69 Folder74Lines Folder74Counts Folder74Hexagons

/-- The triads. -/
abbrev T := {τ // τ ∈ triads}

/-- Equal or opposite triads. -/
def oppRel (τ σ : T) : Prop := τ = σ ∨ Opp τ.val σ.val

theorem opp_symm' {τ σ : Finset (Fin 27)} (h : Opp τ σ) : Opp σ τ :=
  fun x hx y hy => (h y hy x hx).symm

theorem opp_E (h : C ≃g C) (i : Fin 6) (σ : T) : Opp (hexE h i).val σ.val ↔ σ = hexE h (i + 3) :=
  (opp_hex h i σ.property).trans ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

theorem oppRel_equivalence : Equivalence oppRel :=
  LeanPool.TwentySevenLines.oppositeOrEq_equivalence

/-- The setoid of the pairs of opposite triads. -/
def oppSetoid : Setoid T := ⟨oppRel, oppRel_equivalence⟩

/-- `Tria'`: the pairs of opposite triads. -/
abbrev TriaP := Quotient oppSetoid

/-- `Trtria`: the triangles of biliées triads. -/
abbrev Trtria := Quotient biSetoid

/-- `Hex`: the hexagons of linked triads. -/
abbrev Hex := triGraph.ConnectedComponent

theorem reach_E (h : C ≃g C) (i j : Fin 6) :
    triGraph.connectedComponentMk (hexE h i) = triGraph.connectedComponentMk (hexE h j) :=
  SimpleGraph.ConnectedComponent.eq.2 ((reachable_hex h i _).2 ⟨j, rfl⟩)

/-- `Trtria → Hex`. -/
def trHex : Trtria → Hex :=
  Quotient.lift triGraph.connectedComponentMk fun τ σ (hb : biRel τ σ) => by
    obtain ⟨h, rfl⟩ := exists_hexE τ
    obtain ⟨j, rfl, -⟩ := (biRel_hex h 0 σ).1 hb
    exact reach_E h 0 j

/-- `Tria' → Hex`. -/
def pHex : TriaP → Hex := LeanPool.TwentySevenLines.pairHexagon

/-- The fibres of `g ∘ f` as a sum of the fibres of `f` over those of `g`. -/
def fibEquiv {α β γ : Type*} (f : α → β) (g : β → γ) (c : γ) :
    {a // g (f a) = c} ≃ Σ b : {b // g b = c}, {a // f a = b.val} :=
  LeanPool.TwentySevenLines.fibreCompEquiv f g c

theorem card_comp {α β γ : Type*} [Finite α] [Finite β] (f : α → β) (g : β → γ) (c : γ) {m : ℕ}
    (hf : ∀ b, Nat.card {a // f a = b} = m) :
    Nat.card {a // g (f a) = c} = Nat.card {b // g b = c} * m :=
  LeanPool.TwentySevenLines.card_fibre_comp f g c hf

theorem card_hexFib (c : Hex) : Nat.card {τ : T // triGraph.connectedComponentMk τ = c} = 6 :=
  LeanPool.TwentySevenLines.card_hexagon_fibre c

theorem card_biFib (t : Trtria) : Nat.card {τ : T // Quotient.mk biSetoid τ = t} = 3 := by
  induction t using Quotient.ind with | _ τ
  rw [← card_biRel τ]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun σ =>
    Quotient.eq.trans ⟨biRel_equivalence.symm, biRel_equivalence.symm⟩)

theorem card_oppFib (P : TriaP) : Nat.card {τ : T // Quotient.mk oppSetoid τ = P} = 2 :=
  LeanPool.TwentySevenLines.card_pair_fibre P

theorem parity : ∀ j : Fin 6, j.val % 2 = (0 : Fin 6).val % 2 ∨
    (j + 3).val % 2 = (0 : Fin 6).val % 2 :=
  LeanPool.TwentySevenLines.parity_or_antipode

/-- **Page 72.** The diagram of coverings
`Tria' ←² tria ≃ hex`, `Tria' →³ Hex`, `tria →³ Trtria →² Hex`:
the fibres of `tria → Tria'`, `Tria' → Hex`, `tria → Trtria`, `Trtria → Hex` have `2`, `3`, `3`,
`2` elements (« Les rev. d'ordre 2 sont les passages aux triades opposées resp. aux triangles de
triades par. opposés »), both composites `tria → Hex` are the hexagon of a triad, and the square
is cartesian (« cart »): a triad is given by its triangle and its pair, over the same hexagon. -/
@[montpellier "74, 72"]
theorem page72_diagram :
    (∀ P : TriaP, Nat.card {τ : T // Quotient.mk oppSetoid τ = P} = 2) ∧
    (∀ c : Hex, Nat.card {P : TriaP // pHex P = c} = 3) ∧
    (∀ t : Trtria, Nat.card {τ : T // Quotient.mk biSetoid τ = t} = 3) ∧
    (∀ c : Hex, Nat.card {t : Trtria // trHex t = c} = 2) ∧
    (∀ τ : T, trHex (Quotient.mk _ τ) = pHex (Quotient.mk _ τ)) ∧
    Bijective fun τ : T => (⟨(Quotient.mk biSetoid τ, Quotient.mk oppSetoid τ), rfl⟩ :
      {q : Trtria × TriaP // trHex q.1 = pHex q.2}) := by
  refine ⟨card_oppFib, fun c => ?_, card_biFib, fun c => ?_, fun _ => rfl, ⟨?_, ?_⟩⟩
  · have := card_comp (Quotient.mk oppSetoid) pHex c card_oppFib
    have e : Nat.card {τ : T // pHex (Quotient.mk oppSetoid τ) = c} = 6 := card_hexFib c
    have h2 : Nat.card {P : TriaP // pHex P = c} * 2 = 6 := by
      rw [← e]
      exact this.symm
    omega
  · have := card_comp (Quotient.mk biSetoid) trHex c card_biFib
    have e : Nat.card {τ : T // trHex (Quotient.mk biSetoid τ) = c} = 6 := card_hexFib c
    have h2 : Nat.card {t : Trtria // trHex t = c} * 3 = 6 := by
      rw [← e]
      exact this.symm
    omega
  · intro τ σ e
    have e1 := Quotient.eq.1 (congrArg (fun q => q.val.1) e)
    have e2 := Quotient.eq.1 (congrArg (fun q => q.val.2) e)
    change biRel τ σ at e1
    change oppRel τ σ at e2
    rcases e2 with e2 | e2
    · exact e2
    obtain ⟨h, rfl⟩ := exists_hexE τ
    rw [(opp_E h 0 σ).1 e2] at e1
    obtain ⟨j, hj, hp⟩ := (biRel_hex h 0 _).1 e1
    rw [← (hexE h).injective hj] at hp
    exact absurd hp (by decide)
  · rintro ⟨⟨t, P⟩, hq⟩
    induction t using Quotient.ind with | _ τ
    induction P using Quotient.ind with | _ σ
    obtain ⟨h, rfl⟩ := exists_hexE τ
    obtain ⟨j, rfl⟩ := (reachable_hex h 0 σ).1 (SimpleGraph.ConnectedComponent.eq.1 hq)
    rcases parity j with hj | hj
    · refine ⟨hexE h j, Subtype.ext (Prod.ext ?_ rfl)⟩
      exact Quotient.sound (biRel_equivalence.symm ((biRel_hex h 0 _).2 ⟨j, rfl, hj⟩))
    · refine ⟨hexE h (j + 3), Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact Quotient.sound (biRel_equivalence.symm ((biRel_hex h 0 _).2 ⟨j + 3, rfl, hj⟩))
      · exact Quotient.sound (Or.inr (opp_symm' ((opp_E h j _).2 rfl)))

end Grothendieck.Folder74Coverings
