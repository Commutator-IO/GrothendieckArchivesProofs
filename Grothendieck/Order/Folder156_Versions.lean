/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_4Rest
public import Grothendieck.Order.Folder156_6Lieux
public import Grothendieck.Order.Folder156_7Supports
public import Grothendieck.Order.Folder156_8Figures
import Grothendieck.Attr

/-!
# Folders 156-4, 156-6, 156-7, 156-8: the four drafts of *Analysis situs* compared

Folders 156-4, 156-6, 156-7 and 156-8 are four successive drafts (« moutures ») of the
*Analysis situs* of *Vers une géométrie des formes* (10 June – 4 July 1986). Each has its own
structure in this library, with its axioms as fields named after his numbering, and nothing is
shared between them: the contrées of the fifth start of 156-4 (`Folder156_4.Depart5.Contree`,
C 1 – C 8), the ateliers of 156-6 (`Folder156_6.Atelier`, At 1 – At 7, then At 8 – At 13), the
data ML of 156-7 (`Folder156_7.ML`, ML 0 – ML 5) and its ateliers (`Folder156_7.Atelier`,
At 0 – At 7, At L 1 – At L 3, At CL (spéc), At D) and magasin spécial (`Folder156_7.MagSpec`),
the magasins of 156-8 (`Folder156_8.IsMagasin`, Mag 1 – Mag 4; `Folder156_8.IsMagasin'`,
Mag 1′ – Mag 4′). This file compares them by theorems (step 8 of issue 203), without merging
or changing any of them: it builds the translations the pages give, says which axioms each
carries to which, and separates the others by the finite models already in the library.

## What the pages say about the earlier drafts

* 156-6, p. 13: the first mouture took `≤` and `≼` as primitive and defined `≪` by
  (1.29), `G ≪ F ⟺ G ≤ F' ≼ F`; deducing the order properties of `≪` was laborious and
  multiplied the axioms, so the second mouture starts from `≤` and `≪`.
* 156-6, p. 16: the conditions C 1, C 2, C 3 of GF IV (156-4, the fifth start, pp. 53–58) are
  renamed At 1, At 2, At 3 (margin). The margin of p. 30 and p. 38 refer back to GF IV
  pp. 53–58 for the strictly irreducible figures and for C 3.
* 156-7, pp. 1–3: the previous work showed that the fundamental notion is the figure, not the
  multistrate or the lieu; At 1 – At 7 are kept as the « sine qua non » axioms (récapitulation
  of p. 23, where At 5 and At 6 of 156-6 change places).
* 156-7, p. 8: the Proposition 1 there is « equivalent to the old At 12 », renamed At CD 1.
* 156-7, pp. 105–110: Scholie comparing the magasins `(≤, ≪, ≬)` and `(≤, ≪, |∘|)`: from data
  with At L 1 – At L 3 one defines `X |∘| Y` by the interior lieux, `(*)`, and Mag 4'', Mag 5''
  hold; p. 108 « je change d'optique »; p. 109 « Je reprends tout, une nouvelle fois ! », a first
  list Mag 1 – Mag 3 struck (its Mag 3 is the axiom of induced refinements); p. 110 the final
  Mag 1 – Mag 4.
* 156-8, p. 7: Mag 1 – Mag 4 « (cf GF VII, p. 110) », with a margin note by Mag 4 on « l'ancien
  At … » (see the two transcriptions below). Pp. 17–20: « il vaut décidément mieux partir du
  magasin »; the atelier canonique of a magasin is the set of its figures; p. 20, an atelier in
  the sense At 1 – At 5 + Mag 1 – Mag 4 and a magasin with « Mag at » are « équivalents ».
  Pp. 28–30: Mag 1′ – Mag 4′, with `≪̊` primitive, neither simpler nor less simple, he says.

## Main results

Part 1, 156-4 and the ateliers (p. 16 of 156-6).
* `irred_of_isMult`, `isMult_iff_irred`, `depl_eq_strates`: a multistrate of 156-6 (strictly
  irreducible, completely sup-prime) is one of 156-4 (irreducible); the converse is the
  sup-primeness `SupPrime` that the reading adds to 156-4.
* `at1_iff_c1` (At 1 is C 1, as the page says), `at2_iff` (**At 2 is C 2 plus sup-primeness**,
  not C 2 alone), `at3_iff_c3` (under sup-primeness), `second_c123`, `third_c123`,
  `at123_of_c123`.
* `diamondM3_not_at2`, `diamondM3_no_second`, `diamondM3_no_third`: the diamond `M₃` satisfies
  C 1 – C 4 and carries no atelier of 156-6 or of 156-7.
* `cliqueAtelier_not_c4`: the clique atelier of two points without edge satisfies At 1 – At 7,
  At L 1 – At L 3, At CL (spéc), At D and not C 4.

Part 2, the refinement (1.29) of the first mouture (p. 13 of 156-6).
* `contree_raff`: in a contrée, (1.29) is an order containing `≤`.
* `at4_mp_raff`: the direction `⇒` of At 4 is 4.16 a) of 156-4 (`prop_p78_a`).
* `at5_raff_iff`: **At 5 of 156-6 is 4.16 b) of 156-4** (Proposition b) of pp. 78–79),
  under sup-primeness; `twoCells_no_second`, `twoCells_no_third`: the contrée `TwoCells`
  (C 1 – C 8, sup-prime) gives no atelier with (1.29), because 4.16 b) fails there
  (`not_prop_p78_b`).

Part 3, 156-6 and 156-7.
* `toThird`, `toSecond`, `atelierEquiv`: the ateliers of the two moutures are the same
  structures, At 5 and At 6 exchanged.
* `toThird_isLieu`, `toThird_omb`, `toThird_ombInt`; `at8_iff_atL1` (At 8 is At L 1),
  `at10_iff_atL3` (At 10 is At L 3), `at9_of_atL2`, `atL2_of_at9_at11`, `atL2_of_at9_atD`
  (At L 2 is At 9 plus (1.58)), `at12_of_atL3_atCL` (the old At 12 follows from At L 3 and
  At CL (spéc), by `Folder156_7.Atelier.prop1_8_mpr`), `toML` (an atelier of 156-6 with At 8 and
  At 10 gives data ML 0 – ML 5, the Théorème-Scholie `theoreme_scholie` read in 156-6).

Part 4, the magasin spécial of 156-7 and the magasins of 156-8.
* `induced_of_isMagasin`: **the axiom of induced refinements (Mag 3'' of 156-7, the Mag 3
  struck on p. 109) follows from Mag 1 – Mag 4**; `toMagSpec`, `MagSpec.isMagasin`,
  `magSpec_iff`: Mag 1 – Mag 4 of 156-8 p. 7 (= 156-7 p. 110) and the magasin spécial of 156-7
  pp. 101–103 are the same structure.
* `isMagasin'_of_isMagasin`: Mag 1 – Mag 4 give Mag 1′ – Mag 4′ with `≪̊` derived;
  `le_intLe_iff_eq` (p. 30, 1°).

Part 5, from an atelier to a magasin (156-7, p. 105).
* `disInt` (`(*)` of p. 105), `isMagasin_mult`: the multistrates of an atelier of 156-7 with
  At L 1 and At L 3 form a magasin (Mag 1 – Mag 4); `isMagasin_mult_second` for 156-6 (At 8,
  At 10). Mag 4 comes from At L 3 and Mag 3 from `X' ≪̊ X ⇒ omb(X')° ⊂ omb(X)°` (At 7), as
  the page says.

Part 6, from a magasin to the atelier of its figures (156-8, pp. 8, 17–19).
* `figAtelier`: **the figures of a magasin satisfy At 0 – At 7 of 156-7**: At 5 is Corollary 3
  of p. 10, At 6 is Mag 2 with Corollary 2 of p. 9, At 7 is Proposition 3 of p. 10; its
  multistrates are the `X̃` (`isMult_iff_tildeF`), and `≪̊` between them is that of the
  magasin (`intLl_tildeF`). `cellAtelier`: for every ordered set `L`, the figures of the magasin
  of `L` (156-8 pp. 89–91, the `𝒜(L)` of 156-9) form an atelier of 156-7.

Part 7, divisibility.
* `isLieu_tildeF_iff`, `atL1_figAtelier_iff`: the lieux of the atelier of figures are the `x̃`
  for the lieux `x` of the magasin, and it satisfies At L 1 iff the magasin satisfies Mag L 1
  (which is ML 2 of 156-7 in the data `(𝓜, ≤, ≪)`).
* `fin2_isMagasin_not_magL1`, `cellAtelier_fin2_not_atL1`: the magasin of the two-element chain
  satisfies Mag 1 – Mag 4 and not Mag L 1, and its atelier of figures satisfies At 0 – At 7 and
  not At L 1 (nor At 8 of 156-6): the magasins do not contain divisibility, the ML data do.

## Settled in other files

These questions were left open here; the answers are proved elsewhere.
* At 1 – At 9 do not give (1.58) (stability of disjunction under refinement), nor At L 2:
  `Folder156_6.Atelier.cor62Second_false` (`Folder156_6Answers.lean`),
  `Folder156_6.atelierN4_not_atL2` (`Folder156_6Page62.lean`).
* For (1.29) in an arbitrary contrée, At 6 holds, At 7 and At 4 (`⇐`) fail; and not every atelier
  of 156-7 comes from a magasin:
  `Literature/Order/GrothendieckMontpellierArchive2612Issue1Formes.lean`.
* Mag 1′ – Mag 4′ give Mag 1 – Mag 4, with `≪` defined by `(*)` of p. 28, when Mag 4′ is read as
  Mag 4 (p. 29), and not with Mag 4′ as written on p. 30:
  `Literature/Order/Alderliefste2612_02941MagPrime.lean`.
* Which ateliers come from a magasin, what must be added to C 1 – C 8 for (1.29) to give an
  atelier, and the mirror exchanging ateliers and magasins:
  `Literature/Order/GrothendieckMontpellierArchive2612Chapter66.lean`.

## What is not settled here

* The fourth start of 156-4 (`Depart4.Contree`) is not compared with the fifth beyond the shared
  model `TwoCellsSets` / `TwoCells`. The part of the axiom « At Fil » (156-8 p. 19), for ateliers
  inside the set of all figures of a magasin, is not studied.
* The equivalence of categories of 156-8 p. 20 and of 156-7 p. 107 is not formalised; only
  the constructions on objects are.

## The two transcriptions

The passages cited agree in our transcription and the second one (Book V) except:
* 156-6 p. 16: the places of C 1 – C 3 in GF IV, « §§ 5, 6, 8 » (ours, doubtful) / « pages 53,
  54, 58 » (Book V). The latter are the pages of C 1, C 2, C 3 in the fifth start, the start
  compared here.
* 156-8 p. 7, margin by Mag 4: « assouplit légèrement l'ancien At 2 » (ours, doubtful) /
  « absorbe élégamment l'ancien At L3 » (Book V). The mathematics supports the second reading:
  in `isMagasin_mult`, Mag 4 is exactly At L 3.
* 156-7 p. 106: the divisibility axiom is labelled « Mag 5'' » in ours (doubtful) and « Mag 6'' »
  in Book V; « (certain) » (ours) / « (sans condition supplémentaire) » (Book V).
None changes a statement used here.

## Cross-check with Book V

Book V, *Tame topology and finite figures*, working version of 15 December 2026, chapter
`05i_magazines_ateliers` (AI-produced, no human review), also uses the diamond with three atoms
to show that a figure order with At-type clauses need not come from a magasin; it was used as
a cross-check only. No proof here follows Book V.

## References

* A. Grothendieck, *Vers une géométrie des formes*, Folder 156-4 pp. 52–88, Folder 156-6
  pp. 13, 16, 30, 38, Folder 156-7 pp. 1–8, 23, 33–37, 101–110, Folder 156-8 pp. 7–10, 17–20,
  28–30 (transcriptions `transcripts/156-N/batch-*.fr.tex`, readings
  `transcripts/156-N/156-N.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_Versions

/-! ## Part 1. Contrées (156-4, fifth start) and ateliers: C 1 – C 3 and At 1 – At 3 -/

section C123

open Folder156_4.Depart5 (Irred strates C1 C2 C3 C4 SupPrime Adj SameComp)
open Folder156_6.Atelier (IsMult depl mem_depl)

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- A multistrate of 156-6 (strictly irreducible: completely sup-prime) is a multistrate of the
fifth start of 156-4 (irreducible: completely sup-irreducible). -/
theorem irred_of_isMult {X : 𝔉} (h : IsMult X) : Irred X := fun S hS => by
  obtain ⟨Y, hY, hXY⟩ := h S X hS le_rfl
  rwa [le_antisymm hXY (hS.1 hY)]

/-- Under sup-primeness (the hypothesis the reading adds to 156-4 up to page 68) the two
notions of multistrate agree. -/
theorem isMult_of_irred (hp : SupPrime 𝔉) {X : 𝔉} (h : Irred X) : IsMult X :=
  fun S s hS hXs => hp S s hS X ⟨h, hXs⟩

theorem isMult_iff_irred (hp : SupPrime 𝔉) {X : 𝔉} : IsMult X ↔ Irred X :=
  ⟨irred_of_isMult, isMult_of_irred hp⟩

/-- Under sup-primeness the déploiement `F̃` of 156-6 is the set `F̄` of strata of 156-4. -/
theorem depl_eq_strates (hp : SupPrime 𝔉) (F : 𝔉) : depl F = strates F := by
  ext X
  rw [mem_depl, isMult_iff_irred hp]
  rfl

/-- At 1 (156-6, page 16; 156-7, page 4) is C 1 of the fifth start (156-4, page 53),
word for word. -/
@[montpellier "156-6, 16"]
theorem at1_iff_c1 :
    (Nonempty 𝔉 ∧ ∀ S : Set 𝔉, BddAbove S → ∃ s, IsLUB S s) ↔ C1 𝔉 := Iff.rfl

/-- **At 2 is C 2 plus sup-primeness.** Page 16 of 156-6 renames C 1 – C 3 as At 1 – At 3; but
At 2 speaks of the strictly irreducible figures (1.20), C 2 of the irreducible ones. `At 2`
holds iff C 2 holds and the multistrates of 156-4 are sup-prime. -/
theorem at2_iff : (∀ F : 𝔉, IsLUB (depl F) F) ↔ C2 𝔉 ∧ SupPrime 𝔉 := by
  constructor
  · intro h
    have hp : SupPrime 𝔉 := by
      intro S F hF X hX
      have hXm : X ∈ depl X := hX.1 _ (h X)
      exact (mem_depl.1 hXm).1 S F hF hX.2
    refine ⟨fun F => ?_, hp⟩
    rw [← depl_eq_strates hp]
    exact h F
  · rintro ⟨h2, hp⟩ F
    rw [depl_eq_strates hp]
    exact h2 F

/-- Under sup-primeness, At 3 is C 3 (156-4, page 58). -/
theorem at3_iff_c3 (hp : SupPrime 𝔉) :
    (∀ F G : 𝔉, (∀ X ∈ depl F, ∀ Y ∈ depl G, Folder156_6.Atelier.Compat X Y) →
      Folder156_6.Atelier.Compat F G) ↔ C3 𝔉 := by
  simp only [depl_eq_strates hp]
  rfl

/-- Every atelier of 156-6 satisfies C 1, C 2, C 3 of the fifth start, and its multistrates are
sup-prime. -/
theorem second_c123 (A : Folder156_6.Atelier 𝔉) : C1 𝔉 ∧ C2 𝔉 ∧ C3 𝔉 ∧ SupPrime 𝔉 := by
  obtain ⟨h2, hp⟩ := at2_iff.1 A.at2
  exact ⟨A.at1, h2, (at3_iff_c3 hp).1 A.at3, hp⟩

/-- Every atelier of 156-7 satisfies C 1, C 2, C 3 of the fifth start, with sup-prime
multistrates. -/
theorem third_c123 (A : Folder156_7.Atelier 𝔉) : C1 𝔉 ∧ C2 𝔉 ∧ C3 𝔉 ∧ SupPrime 𝔉 := by
  obtain ⟨h2, hp⟩ := at2_iff.1 A.at2
  exact ⟨A.at1, h2, (at3_iff_c3 hp).1 A.at3, hp⟩

/-- Conversely C 1 – C 3 and sup-primeness give At 1 – At 3. -/
theorem at123_of_c123 (h1 : C1 𝔉) (h2 : C2 𝔉) (h3 : C3 𝔉) (hp : SupPrime 𝔉) :
    (Nonempty 𝔉 ∧ ∀ S : Set 𝔉, BddAbove S → ∃ s, IsLUB S s) ∧ (∀ F : 𝔉, IsLUB (depl F) F) ∧
      ∀ F G : 𝔉, (∀ X ∈ depl F, ∀ Y ∈ depl G, Folder156_6.Atelier.Compat X Y) →
        Folder156_6.Atelier.Compat F G :=
  ⟨h1, at2_iff.2 ⟨h2, hp⟩, (at3_iff_c3 hp).2 h3⟩

open Folder156_4.Depart5 in
/-- The diamond `M₃` of 156-4 satisfies C 1 – C 4 (`DiamondM3.axioms`) but not At 2: its strata
`a, b, c` are irreducible and not sup-prime. -/
theorem diamondM3_not_at2 : ¬ ∀ F : DiamondM3, IsLUB (depl F) F := fun h =>
  not_cor1_p54 (cor1_p54_of_supPrime (at2_iff.1 h).2)

open Folder156_4.Depart5 in
/-- **C 1 – C 4 do not give an atelier**: `M₃` carries no atelier of 156-6, whatever `≪`. -/
theorem diamondM3_no_second : IsEmpty (Folder156_6.Atelier DiamondM3) :=
  ⟨fun A => diamondM3_not_at2 A.at2⟩

open Folder156_4.Depart5 in
/-- `M₃` carries no atelier of 156-7 either. -/
theorem diamondM3_no_third : IsEmpty (Folder156_7.Atelier DiamondM3) :=
  ⟨fun A => diamondM3_not_at2 A.at2⟩

end C123

/-! ### C 4 is not among the axioms of the ateliers

The clique atelier of the graph with two points and no edge (`Folder156_7.cliqueAtelier`, the
atelier `Φ` of page 35 of 156-7 for discrete data) satisfies At 1 – At 7, At L 1 – At L 3,
At CL (spéc) and At D, and its two multistrates `{0}`, `{1}` lie in distinct components and are
not compatible: C 4 of 156-4 (page 64) fails. -/

section NoC4

open Folder156_4.Depart5 (Irred C4 Adj SameComp)
open Folder156_7 (Pt discreteML cliqueAtelier)

/-- The empty graph on `Pt 2`. -/
def noEdge : Pt 2 → Pt 2 → Prop := fun _ _ => False

theorem noEdge_symm : ∀ x y : Pt 2, noEdge x y → noEdge y x ∧ x ≠ y := fun _ _ h => False.elim h

theorem pt_le_eq : ∀ x y : Pt 2, x ≤ y → x = y := fun _ _ h => h

/-- The point `0` of `Pt 2`. -/
def pt0 : Pt 2 := (0 : Fin 2)

/-- The point `1` of `Pt 2`. -/
def pt1 : Pt 2 := (1 : Fin 2)

/-- The data of two points with no edge. -/
abbrev twoPoints := discreteML pt_le_eq noEdge noEdge_symm

theorem twoPoints_sous : twoPoints.IsSousAtelier twoPoints.phi :=
  Folder156_7.ML.isSousAtelier_phi _

theorem twoPoints_not_compat (x y : Pt 2) (hxy : x ≠ y) : ¬ twoPoints.Compat x y := by
  intro h
  have hl : ∀ z : Pt 2, twoPoints.IsLieu z := fun _ _ h => h
  refine h x ⟨hl x, rfl⟩ ?_ y ⟨hl y, rfl⟩ ?_
  · rintro ⟨Z, hZx, hZy, -⟩
    exact hxy ((show Z = x from hZx).symm.trans (show Z = y from hZy))
  · rintro ⟨Z, hZx, hZy, -⟩
    exact hxy ((show Z = x from hZx).symm.trans (show Z = y from hZy))

/-- **At 1 – At 7, At L 1 – At L 3, At CL (spéc), At D do not give C 4.** -/
theorem cliqueAtelier_not_c4 :
    (cliqueAtelier pt_le_eq noEdge noEdge_symm).AtL1 ∧
      (cliqueAtelier pt_le_eq noEdge noEdge_symm).AtL2 ∧
      (cliqueAtelier pt_le_eq noEdge noEdge_symm).AtL3 ∧
      (cliqueAtelier pt_le_eq noEdge noEdge_symm).AtCL ∧
      (cliqueAtelier pt_le_eq noEdge noEdge_symm).AtD ∧ ¬ C4 twoPoints.phi := by
  obtain ⟨h1, h2, h3, h5, h6⟩ := Folder156_7.cliqueAtelier_axioms pt_le_eq noEdge noEdge_symm
  refine ⟨h1, h2, h3, h5, h6, fun h4 => ?_⟩
  have h := twoPoints_sous
  have hp := (third_c123 (cliqueAtelier pt_le_eq noEdge noEdge_symm)).2.2.2
  have htilde : ∀ F : twoPoints.phi, Irred F → ∃ x, F = Folder156_7.ML.tilde h x := fun F hF =>
    (Folder156_7.ML.isMult_iff h).1 (isMult_of_irred hp hF)
  have hadj : ∀ F G : twoPoints.phi, Adj F G → F = G := by
    rintro F G ⟨hF, hG, hFG⟩
    obtain ⟨x, rfl⟩ := htilde F hF
    obtain ⟨y, rfl⟩ := htilde G hG
    rcases hFG with hFG | hFG
    · exact congrArg (Folder156_7.ML.tilde h) ((Folder156_7.ML.tilde_le_tilde h).1 hFG : x = y)
    · exact (congrArg (Folder156_7.ML.tilde h)
        ((Folder156_7.ML.tilde_le_tilde h).1 hFG : y = x)).symm
  have hcomp : ∀ F G : twoPoints.phi, SameComp F G → F = G := by
    intro F G hFG
    induction hFG with
    | rel _ _ hr => exact hadj _ _ hr
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have h01 : pt0 ≠ pt1 := fun h => (by decide : (0 : Fin 2) ≠ 1) h
  have hc := h4 (Folder156_7.ML.tilde h pt0) (Folder156_7.ML.tilde h pt1)
    (irred_of_isMult (Folder156_7.ML.isMult_tilde h pt0))
    (irred_of_isMult (Folder156_7.ML.isMult_tilde h pt1))
    fun hs => h01 (Folder156_7.ML.tilde_injective h (hcomp _ _ hs))
  exact twoPoints_not_compat pt0 pt1 h01 ((Folder156_7.ML.compat_tilde h).1 hc)

end NoC4

/-! ## Part 2. The refinement of the first mouture, `G ≪ F ⟺ G ≤ F' ≼ F` (1.29)

Page 13 of 156-6 recalls that the first mouture took `≤` and `≼` as primitive and defined `≪`
as the relation they generate, (1.29); the second mouture takes `≤` and `≪`. -/

section Raff

open Folder156_4.Depart5
open Folder156_6.Atelier (IsMult depl mem_depl)

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- In a contrée of the fifth start, (1.29) is an order containing `≤`: the data `≪`, (1.30) of
an atelier of 156-6. -/
theorem contree_raff (C : Contree 𝔉) :
    (∀ F, Raff C.sd F F) ∧ (∀ F G H, Raff C.sd F G → Raff C.sd G H → Raff C.sd F H) ∧
      (∀ F G, Raff C.sd F G → Raff C.sd G F → F = G) ∧ ∀ F G : 𝔉, F ≤ G → Raff C.sd F G :=
  ⟨fun _ => raff_of_le C.isOrder.1 le_rfl,
    fun _ _ _ h1 h2 => raff_trans C.isOrder.2.1 C.c7₀ h1 h2,
    fun _ _ h1 h2 => raff_antisymm C.isOrder C.c6a C.c7₀ h1 h2,
    fun _ _ h => raff_of_le C.isOrder.1 h⟩

/-- At 4 of 156-6, direction `⇒`, for (1.29): it is the Proposition a) of pages 78–79 of 156-4
(`prop_p78_a`), under sup-primeness. -/
theorem at4_mp_raff (C : Contree 𝔉) (hp : SupPrime 𝔉) {G F : 𝔉} (h : Raff C.sd G F) :
    ∀ X ∈ depl G, ∃ Y ∈ depl F, Raff C.sd X Y := by
  intro X hX
  rw [depl_eq_strates hp] at hX
  rw [depl_eq_strates hp]
  exact prop_p78_a C.c2 C.c6c hp hX.1 (Raff.of_le hX.2 h)

/-- **At 5 of 156-6 is the Proposition b) of pages 78–79 of 156-4**, for (1.29), under
sup-primeness: a multistrate refining `F` refines a smallest stratum of `F`. -/
theorem at5_raff_iff (sd : 𝔉 → 𝔉 → Prop) (hp : SupPrime 𝔉) :
    (∀ X F : 𝔉, IsMult X → Raff sd X F → ∃ Y, IsLeast {Y | Y ∈ depl F ∧ Raff sd X Y} Y) ↔
      PropP78b sd := by
  simp only [depl_eq_strates hp, isMult_iff_irred hp]
  constructor
  · intro h X F hX hXF
    obtain ⟨Y, ⟨hY, hXY⟩, hmin⟩ := h X F hX hXF
    exact ⟨Y, hY, hXY, fun Y' hY' hXY' => hmin ⟨hY', hXY'⟩⟩
  · intro h X F hX hXF
    obtain ⟨Y, hY, hXY, hmin⟩ := h X F hX hXF
    exact ⟨Y, ⟨hY, hXY⟩, fun Y' hY' => hmin Y' hY'.1 hY'.2⟩

/-- **A contrée is not an atelier.** `TwoCells` (156-4, a contrée with C 1 – C 8 and sup-prime
multistrates) carries no atelier of 156-6 with `≪` given by (1.29): At 5 would be the
Proposition b) of pages 78–79, which fails there (`not_prop_p78_b`). -/
theorem twoCells_no_second :
    ¬ ∃ A : Folder156_6.Atelier TwoCells, A.ll = Raff TwoCells.sd := by
  rintro ⟨A, hA⟩
  have h5 := A.at5
  rw [hA] at h5
  exact not_prop_p78_b ((at5_raff_iff TwoCells.sd TwoCells.supPrime).1 h5)

/-- The same for the third mouture (its At 6 is the At 5 of 156-6). -/
theorem twoCells_no_third :
    ¬ ∃ A : Folder156_7.Atelier TwoCells, A.ll = Raff TwoCells.sd := by
  rintro ⟨A, hA⟩
  have h6 := A.at6
  rw [hA] at h6
  exact not_prop_p78_b ((at5_raff_iff TwoCells.sd TwoCells.supPrime).1 h6)

end Raff

/-! ## Part 3. The ateliers of 156-6 and of 156-7

The axioms At 1 – At 7 of the third mouture (156-7, pages 3–6, récapitulation of page 23) are
those of the second (156-6, pages 16–27), At 5 and At 6 exchanged. -/

section Ateliers

open Folder156_6.Atelier (IsMult depl Compat Disj IntLl)

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- An atelier of 156-6 as an atelier of 156-7: the same fields, At 5 and At 6 exchanged. -/
def toThird (A : Folder156_6.Atelier 𝔉) : Folder156_7.Atelier 𝔉 where
  ll := A.ll
  ll_refl := A.ll_refl
  ll_trans := A.ll_trans
  ll_antisymm := A.ll_antisymm
  at0 := A.ll_of_le
  at1 := A.at1
  at2 := A.at2
  at3 := A.at3
  at4 F G := A.at4 G F
  at5 := A.at6
  at6 := A.at5
  at7 := A.at7

/-- An atelier of 156-7 as an atelier of 156-6. -/
def toSecond (A : Folder156_7.Atelier 𝔉) : Folder156_6.Atelier 𝔉 where
  ll := A.ll
  ll_refl := A.ll_refl
  ll_trans := A.ll_trans
  ll_antisymm := A.ll_antisymm
  ll_of_le := A.at0
  at1 := A.at1
  at2 := A.at2
  at3 := A.at3
  at4 F G := A.at4 G F
  at5 := A.at6
  at6 := A.at5
  at7 := A.at7

/-- **The ateliers of the second and third moutures are the same structures**, At 5 and At 6
renumbered. -/
def atelierEquiv : Folder156_6.Atelier 𝔉 ≃ Folder156_7.Atelier 𝔉 where
  toFun := toThird
  invFun := toSecond
  left_inv _ := rfl
  right_inv _ := rfl

variable (A : Folder156_6.Atelier 𝔉)

theorem toThird_ll : (toThird A).ll = A.ll := rfl

theorem toThird_isLieu (x : 𝔉) : (toThird A).IsLieu x ↔ A.IsLieu x := Iff.rfl

theorem toThird_omb (F : 𝔉) : (toThird A).omb F = A.omb F := rfl

theorem toThird_ombInt (X : 𝔉) : (toThird A).ombInt X = A.ombInt X := rfl

/-- At 8 of 156-6 (page 45) is At L 1 of 156-7 (page 19). -/
theorem at8_iff_atL1 : A.At8 ↔ (toThird A).AtL1 :=
  ⟨fun h X hX => h X hX, fun h X hX => h X hX⟩

/-- At 10 of 156-6 (page 64, as restituted) is At L 3 of 156-7 (page 20). -/
theorem at10_iff_atL3 : A.At10 ↔ (toThird A).AtL3 :=
  ⟨fun h X Y hX hY hc hne => h X Y hX hY hne hc, fun h X Y hX hY hne hc => h X Y hX hY hc hne⟩

/-- At L 2 of 156-7 (page 20), an equivalence, contains At 9 of 156-6 (page 61). -/
theorem at9_of_atL2 (h : (toThird A).AtL2) : A.At9 :=
  fun X Y hX hY hd => (h X Y hX hY).2 hd

/-- With At 11 of 156-6 (gluing, through (1.58), `Atelier.disj_of_ll`), At 9 gives At L 2. -/
theorem atL2_of_at9_at11 (h9 : A.At9) (h11 : A.At11) : (toThird A).AtL2 := fun X Y hX hY =>
  ⟨fun hd _ hx _ hy => Folder156_6.Atelier.disj_of_ll (A := A) h11 hd hx.2 hy.2, h9 X Y hX hY⟩

/-- With At D of 156-7 (page 15) instead, At 9 gives At L 2 as well. -/
theorem atL2_of_at9_atD (h9 : A.At9) (hD : (toThird A).AtD) : (toThird A).AtL2 :=
  fun X Y hX hY => ⟨fun hd _ hx _ hy => Folder156_7.Atelier.disj_of_ll (A := toThird A) hD hX hY
    ((toThird A).isMult_of_isLieu hx.1) ((toThird A).isMult_of_isLieu hy.1) hd hx.2 hy.2,
    h9 X Y hX hY⟩

/-- **At 12 of 156-6 (pages 76–77), which 156-7 calls « l'ancien At 12 » and renames At CD 1
(page 8), follows from At L 3 and At CL (spéc) of 156-7** (`Atelier.prop1_8_mpr`). -/
theorem at12_of_atL3_atCL (hL3 : (toThird A).AtL3) (hCL : (toThird A).AtCL) : A.At12 :=
  fun _ _ _ _ _ _ _ _ _ hX' hY' hc hK hR hS hRS =>
    Folder156_7.Atelier.prop1_8_mpr (A := toThird A) hL3 hCL hc hK hX' hY' hR hS hRS

/-- The data ML of 156-7 of an atelier of 156-6 with At 8 and At 10: the Théorème-Scholie
(necessity, `Atelier.toML`) read in the second mouture. -/
def toML (h8 : A.At8) (h10 : A.At10) : Folder156_7.ML (Folder156_7.Mult 𝔉) :=
  (toThird A).toML ((at8_iff_atL1 A).1 h8) ((at10_iff_atL3 A).1 h10)

end Ateliers

/-! ## Part 4. Magasins: the magasin spécial of 156-7 and Mag 1 – Mag 4 of 156-8

156-8, page 7, takes Mag 1 – Mag 4 from 156-7, page 110 (« cf GF VII, p. 110 »). There they
replace the magasin spécial of pages 101–103 (`Folder156_7.MagSpec`) and the struck axioms of
page 109, whose Mag 3 was the axiom of induced refinements. That axiom follows from
Mag 1 – Mag 4. -/

section Magasins

open Folder156_8 (IsMagasin IntLe exists_intLe intLe_refl intLe_trans IsMagasin')

variable {M : Type*} {le ref dis : M → M → Prop}

/-- Two faces of one element in which `Z` is interior are equal (Mag 3, Mag 4). -/
theorem eq_of_intLe_of_le (h : IsMagasin le ref dis) {X Y₁ Y₂ Z : M} (h1 : le Y₁ X)
    (h2 : le Y₂ X) (hZ1 : IntLe le ref Z Y₁) (hZ2 : IntLe le ref Z Y₂) : Y₁ = Y₂ := by
  by_contra hne
  exact h.dis_irrefl Z (h.mag3 Y₁ Y₂ Z Z (h.mag4 X Y₁ Y₂ h1 h2 hne) hZ1 hZ2)

/-- **The axiom of induced refinements (Mag 3'' of 156-7, page 103; Mag 3 struck on page 109)
follows from Mag 1 – Mag 4** of page 110 of 156-7 and page 7 of 156-8. -/
theorem induced_of_isMagasin (h : IsMagasin le ref dis) {Y X X' Z : M} (hYX : ref Y X)
    (hX' : le X' X) (hZY : ref Z Y) (hZX' : ref Z X') :
    (∃ Y', le Y' Y ∧ ref Y' X' ∧ ref Z Y') ∧ (le Y X → ∃ Y', le Y' Y ∧ le Y' X' ∧ ref Z Y') := by
  obtain ⟨Y', hY'Y, hZY'⟩ := exists_intLe h hZY
  obtain ⟨X'', hX''X, hY'X''⟩ :=
    exists_intLe h (h.ref_trans _ _ _ (h.le_ref _ _ hY'Y) hYX)
  obtain ⟨X₃, hX₃X', hZX₃⟩ := exists_intLe h hZX'
  have he : X'' = X₃ := eq_of_intLe_of_le h hX''X (h.le_trans _ _ _ hX₃X' hX')
    (intLe_trans h hZY' hY'X'') hZX₃
  subst he
  refine ⟨⟨Y', hY'Y, h.ref_trans _ _ _ hY'X''.1 (h.le_ref _ _ hX₃X'), hZY'.1⟩, fun hYX' => ?_⟩
  have he' : Y' = X'' := eq_of_intLe_of_le h (h.le_trans _ _ _ hY'Y hYX') hX''X
    (intLe_refl h Y') hY'X''
  subst he'
  exact ⟨Y', hY'Y, hX₃X', hZY'.1⟩

/-- **Mag 1 – Mag 4 give Mag 1′ – Mag 4′** (156-8, pages 28–30), with `≪̊` derived from `≪` by
Mag 2. -/
theorem isMagasin'_of_isMagasin (h : IsMagasin le ref dis) :
    IsMagasin' le (IntLe le ref) dis where
  le_refl := h.le_refl
  le_trans := h.le_trans
  le_antisymm := h.le_antisymm
  intLe_refl := intLe_refl h
  intLe_trans _ _ _ := intLe_trans h
  intLe_antisymm _ _ h1 h2 := h.ref_antisymm _ _ h1.1 h2.1
  dis_symm := h.dis_symm
  dis_irrefl := h.dis_irrefl
  mag2'a _ _ _ _ h1 h2 h3 h4 := eq_of_intLe_of_le h h2 h4 h1 h3
  mag2'b _ _ _ hXY hX' := exists_intLe h (h.ref_trans _ _ _ (h.le_ref _ _ hX') hXY.1)
  mag3' := h.mag3
  mag4' X Y hXY hne := h.mag4 Y X Y hXY (h.le_refl Y) hne

/-- Page 30 of 156-8, 1°): `≤` and `≪̊` meet only on the diagonal. -/
@[montpellier "156-8, 30"]
theorem le_intLe_iff_eq (h : IsMagasin le ref dis) {X Y : M} :
    le X Y ∧ IntLe le ref X Y ↔ X = Y :=
  ⟨fun ⟨h1, h2⟩ => h2.2 X h1 (h.ref_refl X), fun he => by
    subst he
    exact ⟨h.le_refl X, intLe_refl h X⟩⟩

variable [PartialOrder M]

/-- **A magasin (Mag 1 – Mag 4) is a magasin spécial of 156-7** (pages 101–103). -/
def toMagSpec (h : IsMagasin (· ≤ ·) ref dis) : Folder156_7.MagSpec M where
  ll := ref
  ll_refl := h.ref_refl
  ll_trans := h.ref_trans
  ll_antisymm := h.ref_antisymm
  io := dis
  mag1 := h.le_ref
  mag2 _ _ hZX := exists_intLe h hZX
  mag3 _ _ _ _ hYX hX' hZY hZX' := induced_of_isMagasin h hYX hX' hZY hZX'
  mag4 := h.mag4
  mag5 X Y hXY := ⟨h.dis_symm X Y hXY, fun he => by
    subst he
    exact h.dis_irrefl X hXY⟩
  mag5' := h.mag3

/-- **A magasin spécial of 156-7 satisfies Mag 1 – Mag 4**: Mag 2 (least element) follows from
Mag 2'' and Mag 3''. -/
theorem isMagasin_of_magSpec (G : Folder156_7.MagSpec M) : IsMagasin (· ≤ ·) G.ll G.io where
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm
  ref_refl := G.ll_refl
  ref_trans := G.ll_trans
  ref_antisymm := G.ll_antisymm
  le_ref := G.mag1
  mag2 X Y hXY := by
    obtain ⟨Y₀, hY₀Y, hXY₀⟩ := G.mag2 X Y hXY
    refine ⟨Y₀, hY₀Y, hXY₀.1, fun W hWY hXW => ?_⟩
    obtain ⟨Y', hY'Y₀, hY'W, hXY'⟩ :=
      (G.mag3 Y₀ Y W X (G.mag1 _ _ hY₀Y) hWY hXY₀.1 hXW).2 hY₀Y
    have he := hXY₀.2 Y' hY'Y₀ hXY'
    subst he
    exact hY'W
  dis_symm X Y h := (G.mag5 X Y h).1
  dis_irrefl X h := (G.mag5 X X h).2 rfl
  mag3 := G.mag5'
  mag4 := G.mag4

/-- **Mag 1 – Mag 4 (156-8, page 7) and the magasin spécial (156-7, pages 101–103) are the same
structure.** -/
theorem magSpec_iff : (∃ G : Folder156_7.MagSpec M, G.ll = ref ∧ G.io = dis) ↔
    IsMagasin (· ≤ ·) ref dis := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    exact isMagasin_of_magSpec G
  · intro h
    exact ⟨toMagSpec h, rfl, rfl⟩

end Magasins

/-! ## Part 5. From an atelier to a magasin (156-7, pages 105–106)

Page 105 of 156-7: from data with At L 1 – At L 3 one *defines* `X |∘| Y` by the interior lieux,
`(*)`, « et Mag 4'' et Mag 5'' sont vérifiés (Mag 4'' en raison de At L3, et Mag 5'' provenant de
`X' ≪̊ X ⇒ omb(X')° ⊂ omb(X)°`) ». -/

section ToMagasin

open Folder156_6.Atelier (IsMult depl mem_depl Compat Disj IntLl compat_of_le)
open Folder156_8 (IsMagasin IntLe)

variable {𝔉 : Type*} [PartialOrder 𝔉] (A : Folder156_7.Atelier 𝔉)

/-- `(*)` of page 105 of 156-7: `X |∘| Y` iff the interior lieux of `X` and of `Y` are pairwise
disjoint. -/
@[montpellier "156-7, 105"]
def disInt (X Y : Folder156_7.Mult 𝔉) : Prop :=
  ∀ x ∈ A.ombInt X.val, ∀ y ∈ A.ombInt Y.val, Disj x y

theorem intLe_mult_iff {X Y : Folder156_7.Mult 𝔉} :
    IntLe (· ≤ ·) (fun X Y : Folder156_7.Mult 𝔉 => A.ll X.val Y.val) X Y ↔
      IntLl A.ll X.val Y.val :=
  ⟨fun h => ⟨h.1, fun Y' hY' hXY' hY'Y => congrArg Subtype.val (h.2 ⟨Y', hY'⟩ hY'Y hXY')⟩,
    fun h => ⟨h.1, fun Z hZY hXZ => Subtype.ext (h.2 Z.val Z.property hXZ hZY)⟩⟩

/-- **The multistrates of an atelier of 156-7 with At L 1 and At L 3 form a magasin**
(Mag 1 – Mag 4 of 156-8), `|∘|` being defined by `(*)` (page 105 of 156-7). -/
theorem isMagasin_mult (hL1 : A.AtL1) (hL3 : A.AtL3) :
    IsMagasin (· ≤ ·) (fun X Y : Folder156_7.Mult 𝔉 => A.ll X.val Y.val) (disInt A) where
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm
  ref_refl X := A.ll_refl X.val
  ref_trans X Y Z := A.ll_trans X.val Y.val Z.val
  ref_antisymm X Y h1 h2 := Subtype.ext (A.ll_antisymm _ _ h1 h2)
  le_ref X Y h := A.at0 _ _ h
  mag2 X Y hXY := by
    obtain ⟨Y₀, hY₀, hXY₀, hmin⟩ := A.exists_least_strate X.property hXY
    exact ⟨⟨Y₀, (mem_depl.1 hY₀).1⟩, (mem_depl.1 hY₀).2, hXY₀.1,
      fun W hWY hXW => hmin W.val (mem_depl.2 ⟨W.property, hWY⟩) hXW⟩
  dis_symm X Y h y hy x hx := Folder156_7.Atelier.disj_comm (h x hx y hy)
  dis_irrefl X h := by
    obtain ⟨x, hx⟩ := hL1 X.val X.property
    exact Folder156_7.Atelier.not_disj_self (A.isMult_of_isLieu hx.1) (h x hx x hx)
  mag3 X Y X' Y' h hX hY x hx y hy := by
    have hX' := (intLe_mult_iff A).1 hX
    have hY' := (intLe_mult_iff A).1 hY
    exact h x ⟨hx.1, A.at7 _ _ _ (A.isMult_of_isLieu hx.1) X'.property X.property hx.2 hX'⟩
      y ⟨hy.1, A.at7 _ _ _ (A.isMult_of_isLieu hy.1) Y'.property Y.property hy.2 hY'⟩
  mag4 X Y Z hYX hZX hne := hL3 Y.val Z.val Y.property Z.property (compat_of_le hYX hZX)
    fun he => hne (Subtype.ext he)

/-- The same for an atelier of 156-6 with At 8 and At 10. -/
theorem isMagasin_mult_second (A : Folder156_6.Atelier 𝔉) (h8 : A.At8) (h10 : A.At10) :
    IsMagasin (· ≤ ·) (fun X Y : Folder156_7.Mult 𝔉 => A.ll X.val Y.val) (disInt (toThird A)) :=
  isMagasin_mult (toThird A) ((at8_iff_atL1 A).1 h8) ((at10_iff_atL3 A).1 h10)

end ToMagasin

/-! ## Part 6. From a magasin to the atelier of its figures (156-8, pages 8, 17–19)

Pages 17–18 of 156-8: « il vaut décidément mieux partir du magasin », the atelier canonique of a
magasin being its set of figures `F_𝓜` (page 8: parts closed for `≤`, of pairwise compatible
elements), ordered by inclusion, with `G ≪ F` iff every element of `G` refines one of `F`. -/

section FigAtelier

open Folder156_6.Atelier (IsMult depl mem_depl Compat IntLl)
open Folder156_8 (IsMagasin IntLe IsFigure IsFerme FigRef exists_intLe intLe_refl intLe_trans
  compat_mono compat_refl compat_symm ref_iff_le_of_compat eq_of_intLe_mem figRef_antisymm)

variable {M : Type*} {le ref dis : M → M → Prop}

variable (le dis) in
/-- The figures of a magasin (156-8, page 8), ordered by inclusion. -/
abbrev Fig := {F : Set M // IsFigure le dis F}

/-- The elementary figure `X̃` (page 7). -/
def tildeF (h : IsMagasin le ref dis) (X : M) : Fig le dis :=
  ⟨{Y | le Y X}, fun _ hY _ hZ => h.le_trans _ _ _ hZ hY,
    fun _ hY _ hZ => compat_mono h hY hZ (compat_refl X)⟩

theorem mem_tildeF (h : IsMagasin le ref dis) {X Y : M} : Y ∈ (tildeF h X).val ↔ le Y X := Iff.rfl

theorem tildeF_le_iff (h : IsMagasin le ref dis) {X : M} {F : Fig le dis} :
    tildeF h X ≤ F ↔ X ∈ F.val :=
  ⟨fun hX => hX (h.le_refl X), fun hX _ hY => F.property.1 X hX _ hY⟩

theorem tildeF_le_tildeF (h : IsMagasin le ref dis) {X Y : M} :
    tildeF h X ≤ tildeF h Y ↔ le X Y := tildeF_le_iff h

theorem tildeF_injective (h : IsMagasin le ref dis) : Function.Injective (tildeF h) :=
  fun _ _ he => h.le_antisymm _ _ ((tildeF_le_tildeF h).1 he.le) ((tildeF_le_tildeF h).1 he.ge)

theorem isFigure_sUnion {S : Set (Fig le dis)} {H : Fig le dis} (hH : H ∈ upperBounds S) :
    IsFigure le dis (⋃ F ∈ S, F.val) := by
  refine ⟨fun X hX Y hY => ?_, fun X hX Y hY => ?_⟩
  · simp only [Set.mem_iUnion, exists_prop] at hX ⊢
    obtain ⟨F, hF, hXF⟩ := hX
    exact ⟨F, hF, F.property.1 X hXF Y hY⟩
  · have hsub : (⋃ F ∈ S, F.val) ⊆ H.val := Set.iUnion₂_subset fun F hF => hH hF
    exact H.property.2 X (hsub hX) Y (hsub hY)

theorem isLUB_sUnion {S : Set (Fig le dis)} {H : Fig le dis} (hH : H ∈ upperBounds S) :
    IsLUB S ⟨_, isFigure_sUnion hH⟩ :=
  ⟨fun _ hF => Set.subset_biUnion_of_mem (u := fun F : Fig le dis => F.val) hF,
    fun _ hK => Set.iUnion₂_subset fun _ hF => hK hF⟩

theorem val_of_isLUB {S : Set (Fig le dis)} {s : Fig le dis} (hs : IsLUB S s) :
    s.val = ⋃ F ∈ S, F.val :=
  congrArg Subtype.val (hs.unique (isLUB_sUnion hs.1))

theorem isMult_tildeF (h : IsMagasin le ref dis) (X : M) : IsMult (tildeF h X) := by
  intro S s hs hle
  have hX : X ∈ s.val := hle (h.le_refl X)
  rw [val_of_isLUB hs] at hX
  simp only [Set.mem_iUnion, exists_prop] at hX
  obtain ⟨F, hF, hXF⟩ := hX
  exact ⟨F, hF, (tildeF_le_iff h).2 hXF⟩

theorem isLUB_tildeF (h : IsMagasin le ref dis) (F : Fig le dis) : IsLUB (tildeF h '' F.val) F := by
  refine ⟨?_, fun K hK X hX => (tildeF_le_iff h).1 (hK ⟨X, hX, rfl⟩)⟩
  rintro _ ⟨X, hX, rfl⟩
  exact (tildeF_le_iff h).2 hX

theorem isMult_iff_tildeF (h : IsMagasin le ref dis) {F : Fig le dis} :
    IsMult F ↔ ∃ X ∈ F.val, F = tildeF h X := by
  refine ⟨fun hF => ?_, fun ⟨X, _, hX⟩ => hX ▸ isMult_tildeF h X⟩
  obtain ⟨_, ⟨X, hX, rfl⟩, hFX⟩ := hF _ F (isLUB_tildeF h F) le_rfl
  exact ⟨X, hX, le_antisymm hFX ((tildeF_le_iff h).2 hX)⟩

theorem mem_depl_iff (h : IsMagasin le ref dis) {F G : Fig le dis} :
    G ∈ depl F ↔ ∃ X ∈ F.val, G = tildeF h X := by
  rw [mem_depl, isMult_iff_tildeF h]
  constructor
  · rintro ⟨⟨X, -, rfl⟩, hX⟩
    exact ⟨X, (tildeF_le_iff h).1 hX, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨⟨X, h.le_refl X, rfl⟩, (tildeF_le_iff h).2 hX⟩

theorem compat_of_compat_tildeF (h : IsMagasin le ref dis) {X Y : M}
    (hc : Compat (tildeF h X) (tildeF h Y)) :
    Folder156_8.Compat le dis X Y := by
  obtain ⟨H, hH⟩ := hc
  have hX : X ∈ H.val := (tildeF_le_iff h).1 (hH (by simp))
  have hY : Y ∈ H.val := (tildeF_le_iff h).1 (hH (by simp))
  exact H.property.2 X hX Y hY

theorem figRef_tildeF (h : IsMagasin le ref dis) {X Y : M} :
    FigRef ref (tildeF h X).val (tildeF h Y).val ↔ ref X Y := by
  constructor
  · intro hXY
    obtain ⟨Z, hZY, hXZ⟩ := hXY X (h.le_refl X)
    exact h.ref_trans _ _ _ hXZ (h.le_ref _ _ hZY)
  · intro hXY Z hZX
    exact ⟨Y, h.le_refl Y, h.ref_trans _ _ _ (h.le_ref _ _ hZX) hXY⟩

theorem intLl_tildeF (h : IsMagasin le ref dis) {X Y : M} :
    IntLl (fun F G : Fig le dis => FigRef ref F.val G.val) (tildeF h X) (tildeF h Y) ↔
      IntLe le ref X Y := by
  constructor
  · rintro ⟨hXY, hmin⟩
    refine ⟨(figRef_tildeF h).1 hXY, fun Z hZY hXZ => ?_⟩
    exact tildeF_injective h (hmin _ (isMult_tildeF h Z) ((figRef_tildeF h).2 hXZ)
      ((tildeF_le_tildeF h).2 hZY))
  · rintro ⟨hXY, hmin⟩
    refine ⟨(figRef_tildeF h).2 hXY, fun G hG hXG hGY => ?_⟩
    obtain ⟨Z, -, rfl⟩ := (isMult_iff_tildeF h).1 hG
    rw [hmin Z ((tildeF_le_tildeF h).1 hGY) ((figRef_tildeF h).1 hXG)]

/-- **The atelier canonique of a magasin** (156-8, pages 8 and 17–18): its figures, with
inclusion and the refinement of figures, satisfy At 0 – At 7 of 156-7. At 5 is Corollary 3 of
page 10 (`ref_iff_le_of_compat`), At 6 is Mag 2 with Corollary 2 of page 9, At 7 is
Proposition 3 of page 10 (`intLe_trans`). -/
def figAtelier (h : IsMagasin le ref dis) : Folder156_7.Atelier (Fig le dis) where
  ll F G := FigRef ref F.val G.val
  ll_refl F X hX := ⟨X, hX, h.ref_refl X⟩
  ll_trans F G H hFG hGH X hX := by
    obtain ⟨Y, hY, hXY⟩ := hFG X hX
    obtain ⟨Z, hZ, hYZ⟩ := hGH Y hY
    exact ⟨Z, hZ, h.ref_trans _ _ _ hXY hYZ⟩
  ll_antisymm F G h1 h2 := Subtype.ext (figRef_antisymm h F.property G.property h1 h2)
  at0 F G hFG X hX := ⟨X, hFG hX, h.ref_refl X⟩
  at1 := by
    refine ⟨⟨⟨∅, fun _ hX => by simp at hX, fun _ hX => by simp at hX⟩⟩, fun S ⟨H, hH⟩ => ?_⟩
    exact ⟨_, isLUB_sUnion hH⟩
  at2 F := by
    refine ⟨fun G hG => (mem_depl.1 hG).2, fun K hK X hX => ?_⟩
    exact (tildeF_le_iff h).1 (hK ((mem_depl_iff h).2 ⟨X, hX, rfl⟩))
  at3 F G hFG := by
    have hfig : IsFigure le dis (F.val ∪ G.val) := by
      refine ⟨fun X hX Y hY => ?_, fun X hX Y hY => ?_⟩
      · rcases hX with hX | hX
        · exact Or.inl (F.property.1 X hX Y hY)
        · exact Or.inr (G.property.1 X hX Y hY)
      · have key : ∀ X ∈ F.val, ∀ Y ∈ G.val, Folder156_8.Compat le dis X Y := fun X hX Y hY =>
          compat_of_compat_tildeF h (hFG _ ((mem_depl_iff h).2 ⟨X, hX, rfl⟩) _
            ((mem_depl_iff h).2 ⟨Y, hY, rfl⟩))
        rcases hX with hX | hX <;> rcases hY with hY | hY
        · exact F.property.2 X hX Y hY
        · exact key X hX Y hY
        · exact compat_symm h (key Y hY X hX)
        · exact G.property.2 X hX Y hY
    refine ⟨⟨_, hfig⟩, ?_⟩
    rintro K (rfl | rfl)
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  at4 F G := by
    constructor
    · intro hFG X hX
      obtain ⟨X₀, hX₀, rfl⟩ := (mem_depl_iff h).1 hX
      obtain ⟨Y₀, hY₀, hXY⟩ := hFG X₀ hX₀
      exact ⟨tildeF h Y₀, (mem_depl_iff h).2 ⟨Y₀, hY₀, rfl⟩, (figRef_tildeF h).2 hXY⟩
    · intro hFG X hX
      obtain ⟨_, hY, hXY⟩ := hFG (tildeF h X) ((mem_depl_iff h).2 ⟨X, hX, rfl⟩)
      obtain ⟨Y₀, hY₀, rfl⟩ := (mem_depl_iff h).1 hY
      exact ⟨Y₀, hY₀, (figRef_tildeF h).1 hXY⟩
  at5 X Y hX hY hc hXY := by
    obtain ⟨X₀, -, rfl⟩ := (isMult_iff_tildeF h).1 hX
    obtain ⟨Y₀, -, rfl⟩ := (isMult_iff_tildeF h).1 hY
    exact (tildeF_le_tildeF h).2 ((ref_iff_le_of_compat h (compat_of_compat_tildeF h hc)).1
      ((figRef_tildeF h).1 hXY))
  at6 X F hX hXF := by
    obtain ⟨X₀, -, rfl⟩ := (isMult_iff_tildeF h).1 hX
    obtain ⟨Y, hY, hXY⟩ := hXF X₀ (h.le_refl X₀)
    obtain ⟨Z, hZY, hXZ⟩ := exists_intLe h hXY
    have hZ : Z ∈ F.val := F.property.1 Y hY Z hZY
    refine ⟨tildeF h Z, ⟨(mem_depl_iff h).2 ⟨Z, hZ, rfl⟩, (figRef_tildeF h).2 hXZ.1⟩, ?_⟩
    rintro _ ⟨hW, hXW⟩
    obtain ⟨W, hWF, rfl⟩ := (mem_depl_iff h).1 hW
    obtain ⟨Z', hZ'W, hXZ'⟩ := exists_intLe h ((figRef_tildeF h).1 hXW)
    have hZ' : Z' ∈ F.val := F.property.1 W hWF Z' hZ'W
    rw [eq_of_intLe_mem h F.property hZ hZ' hXZ hXZ']
    exact (tildeF_le_tildeF h).2 hZ'W
  at7 X Y Z hX hY hZ hXY hYZ := by
    obtain ⟨X₀, -, rfl⟩ := (isMult_iff_tildeF h).1 hX
    obtain ⟨Y₀, -, rfl⟩ := (isMult_iff_tildeF h).1 hY
    obtain ⟨Z₀, -, rfl⟩ := (isMult_iff_tildeF h).1 hZ
    exact (intLl_tildeF h).2 (intLe_trans h ((intLl_tildeF h).1 hXY) ((intLl_tildeF h).1 hYZ))

/-- The lieux of the atelier of figures are the `x̃` for the lieux `x` of the magasin. -/
theorem isLieu_tildeF_iff (h : IsMagasin le ref dis) {x : M} :
    (figAtelier h).IsLieu (tildeF h x) ↔ Folder156_8.IsLieu ref x := by
  have hne : ∀ y : M, ¬ IsBot (tildeF h y) := fun y hb => by
    have hsub : (tildeF h y).val ⊆ (∅ : Set M) :=
      hb ⟨∅, fun _ hX => by simp at hX, fun _ hX => by simp at hX⟩
    exact hsub (h.le_refl y)
  constructor
  · intro hl y hy
    rcases hl.2 (tildeF h y) ((figRef_tildeF h).2 hy) with hb | he
    · exact (hne y hb).elim
    · exact tildeF_injective h he
  · intro hl
    refine ⟨hne x, fun G hG => ?_⟩
    have hx : ∀ Y ∈ G.val, Y = x := fun Y hY => by
      obtain ⟨Z, hZx, hYZ⟩ := hG Y hY
      exact hl Y (h.ref_trans _ _ _ hYZ (h.le_ref _ _ hZx))
    by_cases hG0 : G.val = ∅
    · exact Or.inl fun K => by
        change G.val ⊆ K.val
        rw [hG0]
        exact Set.empty_subset _
    · obtain ⟨Y, hY⟩ := Set.ne_empty_iff_nonempty.1 hG0
      have hxG : x ∈ G.val := hx Y hY ▸ hY
      refine Or.inr (Subtype.ext (Set.Subset.antisymm (fun Z hZ => ?_) fun Z hZ => ?_))
      · rw [hx Z hZ]
        exact h.le_refl x
      · rwa [hl Z (h.le_ref _ _ hZ)]

/-- **Divisibility corresponds**: the atelier of figures satisfies At L 1 of 156-7 iff the
magasin satisfies Mag L 1 (`omb(X)° ≠ ∅`, which is ML 2). -/
theorem atL1_figAtelier_iff (h : IsMagasin le ref dis) :
    (figAtelier h).AtL1 ↔ Folder156_8.MagL1 le ref := by
  constructor
  · intro hL X
    obtain ⟨F, hF, hFX⟩ := hL (tildeF h X) (isMult_tildeF h X)
    obtain ⟨x, -, rfl⟩ := (isMult_iff_tildeF h).1 ((figAtelier h).isMult_of_isLieu hF)
    exact ⟨x, (isLieu_tildeF_iff h).1 hF, (intLl_tildeF h).1 hFX⟩
  · intro hM X hX
    obtain ⟨X₀, -, rfl⟩ := (isMult_iff_tildeF h).1 hX
    obtain ⟨x, hx, hxX⟩ := hM X₀
    exact ⟨tildeF h x, (isLieu_tildeF_iff h).2 hx, (intLl_tildeF h).2 hxX⟩

end FigAtelier

/-- For every ordered set `L`, the figures of the magasin of `L` (156-8, pages 89–91, which is
the `𝒜(L)` of 156-9) form an atelier of 156-7. -/
def cellAtelier (L : Type*) [PartialOrder L] :
    Folder156_7.Atelier (Fig (Folder156_8.cle (L := L)) Folder156_8.dis) :=
  figAtelier Folder156_8.isMagasin_cell

/-! ## Part 7. Divisibility -/

open Folder156_8 in
/-- **Mag 1 – Mag 4 do not give divisibility** (ML 2 of 156-7, At L 1 of 156-7, At 8 of 156-6,
Mag L 1 of 156-8, all stating `omb(X)° ≠ ∅`): the magasin of the two-element chain. -/
theorem fin2_isMagasin_not_magL1 :
    IsMagasin (cle (L := Fin 2)) cref dis ∧ ¬ MagL1 (cle (L := Fin 2)) cref := by
  refine ⟨isMagasin_cell, fun h => ?_⟩
  obtain ⟨x, h0, h1⟩ := magL1_iff.1 h 0 1 (by decide)
  revert h0 h1
  revert x
  decide

/-- The atelier of figures of the magasin of the two-element chain satisfies At 0 – At 7 of
156-7 and not At L 1. -/
theorem cellAtelier_fin2_not_atL1 : ¬ (cellAtelier (Fin 2)).AtL1 := fun hL =>
  fin2_isMagasin_not_magL1.2 ((atL1_figAtelier_iff Folder156_8.isMagasin_cell).1 hL)

end Grothendieck.Folder156_Versions
