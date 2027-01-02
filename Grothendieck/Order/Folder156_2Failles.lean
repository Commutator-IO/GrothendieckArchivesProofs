/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
import Grothendieck.Attr

/-!
# Folder 156-2, pages 1–9: failles, their lieux, and the order of the lieux

Chapter II of *Vers une géométrie des formes* (« Réalisations topologiques des réseaux », 6 June
1986). A *faille* `(X, {A, B})` (pages 2–3) is a space with two disjoint closed ends that are not
open, with `(X ∖ A)/B` and `(X ∖ B)/A` connected and the ends regularly immersed (the point
`a ∈ X/A` has a conical neighbourhood, page 1). A *lieu* (page 4) is an end, or a closed `C` such
that `X ∖ C` is the sum of a part `U_{A,C} ⊇ A` and a part `U_{B,C} ⊇ B`, connected once the end
is contracted; page 6 asks moreover that `C` be regularly immersed. In current terms a faille is a
cobordism-like space and a lieu a separating level. This file treats the four labelled statements
of pages 5–9 (register numbers 2.1–2.4) in the order of the pages, with the notions they use;
`Folder156_2.lean` (the rives of pages 14–15) is left as it is.

## Setting

Spaces are parts of an ambient topological space `α`; « open (closed) in `X` » is `RelOpen X`
(`RelClosed X`). « `Y/B` connected » is `ConnMod Y B`: a part of `Y` open and closed in `Y` that
contains `B` is all of `Y` (the open and closed parts of `Y/B` are those of `Y` that contain `B`
or miss it); for `B` a point of `Y` it is `IsPreconnected Y` (`connMod_singleton_iff`). For regular
immersion the quotient `X/A` is the actual quotient space `Contract X A`, and `Cône(S)` is
`Cone S`, `S × [0,1]` with `S × {0}` and an extra vertex identified (so that the cone on `∅` is a
point, page 2, NB (2)), with the quotient topology. The base `S` is compact, as both
transcriptions read page 1 (ours with doubt); the modernised reading drops the word.

| His term | Lean |
|---|---|
| voisinage conique, `V ≅ Cône(S)` | `IsConeNbhd`, `HasConeNbhd`, `Cone` |
| `V_t = tV` | `Cone.level`, `Cone.scale` (the homothety `V ≅ V_t`) |
| régulièrement immergé | `RegImm` |
| `X'/A ↪ X/A` (page 1) | `Contract.incl` |
| faille, conditions a)–c) / a)–d) | `FailleABC` / `Faille` (fields `fi_a` … `fi_d`) |
| lieu (page 4), distinct from the ends | `IsLieu`, `IsLieuInt` (decomposition `IsSplit`) |
| lieu with the condition of page 6 | `IsLieuReg` |
| `U_{A,C}`, `X_{A,C} = closure(U_{A,C}) ∪ C` | `side X C A`, `xSide X C A` |
| `𝓕_C`, `C ≤ D` (page 8) | `lieuxF`, `LieuLe` (`lieuxFReg`, `LieuLeReg` for page 6) |
| lieux disjoints (page 8) | `LieuxDisj` |

## Main results, by register number

* **2.1, page 5 — proved.** `prop_p5`: for a lieu `C` distinct from the ends, `(X_{A,C}, {A, C})`
  and `(X_{B,C}, {B, C})` satisfy a), b), c). Condition d) of `F` is not used. `xSide_eq`: the
  closure adds only points of `C`, `X_{A,C} = U_{A,C} ∪ C`.
* **2.2, page 6 — corrected.** `LemmeP6Page` (the page, without `Z = Z' ∪ Z''`) is false:
  `lemmeP6Page_false`, with `Z = ℚ`, `Z' = Z'' = {0}` (`not_hasConeNbhd_rat`). `lemme_p6`: with
  `Z = Z' ∪ Z''` (the reading's addition, as the lemma is used), `c` has a conical neighbourhood
  in `Z` iff it has one in `Z'` and in `Z''`, both directions.
* **Page 2, NB (1) — proved, with a separation hypothesis.** `regImm_local`: for a
  neighbourhood `X'` of `A` in `X`, `A` is regularly immersed in `X` iff it is in `X'`, when `X/A`
  is Hausdorff. From `X` down to any `Y ⊆ X` containing an open neighbourhood of `A` no hypothesis
  is needed (`regImm_of_relOpen`, `regImm_of_relOpen_subset`); the converse uses that a compact
  part of `X/A` is closed there (`regImm_of_relOpen'`). The locality as stated, for arbitrary
  spaces, fails without separation (`regImm_local_fails_sierpinski`: the Sierpiński space,
  `A = X' = {True}` open); the page's setting (separated spaces, `A` not open, as for the ends of a
  faille) is not settled.
* **2.3, page 7 — proved.** `lemme_p7`: for lieux `C ≠ D` of `F` distinct from the ends, `D` is a
  lieu of `F_{B,C}` iff `C` is a lieu of `F_{A,D}`, and the same with `A`, `B` exchanged — for the
  lieux of page 4. `lemme_p7_reg`: the same for the lieux of page 6, with no separation
  hypothesis (the regular immersion of `C` in `X_{A,D}` is the downward locality,
  `regImm_of_relOpen_subset`).
* **2.4, page 9 — b), b′), c) false.** `PropP9Page` is the conclusion for one faille, with
  the order axioms (reflexivity, antisymmetry, transitivity) and a), b), b′), c); `PropP9` is the
  statement with its hypothesis, `∀ X A B, Faille X A B → PropP9Page X A B`. Proved: `≤` is
  reflexive and antisymmetric and a) holds (`prop_p9_refl_antisymm_a`); for the lieux of page 4 also
  transitivity (`lieuLe_refl`, `lieuLe_antisymm`, `lieuLe_trans`, `prop_p9_a`), the explicit
  form `lieuLe_iff` (`C ≤ D` iff `C = A`, `D = B`, `C = D`, or `C ⊆ U_{A,D}` and
  `U_{A,C} ⊆ U_{A,D}`), and NB (1) of page 9, « disjoint iff `x < y` or `y < x` » (`nb1_p9`).
  For the lieux of page 6, transitivity (`lieuLeReg_trans`), so the order axioms and a) of
  `PropP9Page` hold for every faille (`prop_p9_order_a`). **b) and b′) are false** in a frame
  with a tail: for the lieux of page 4, `not_filtrantP9b_box`, `not_filtrantP9b'_box`; for the
  lieux of page 6, which are those of the page, `propP9Page_box_false` (b)),
  `propP9Page_box_swap_false` (b′)) and `propP9_false`, the regular immersion of the finite sets
  involved being proved (each point has a neighbourhood that is a cone on finitely many points,
  `regImm_of_segments`). The counterexample uses a disconnected lieu `x`; the page does not ask
  lieux to be connected (page 11 lists connectedness among the extra conditions one may impose).
  It holds as well for the first definition of the order of page 8, `𝓕_C ⊂ 𝓕_D`: `𝓕_x` (`A`,
  `x` and the points `(t, 0)`, `0 < t < 1`) lies in `𝓕_y` and in `𝓕_z` (checked by hand, not
  formalised). **c) is false** too, in a cross: for the lieux of page 4 `not_denseP9c_cross`,
  for those of page 6 `propP9Page_cross_false`; there the lieux `x < y` hold the free ends of
  the two branches of the cross, which Li a) allows. At the ends, b) and b′) hold, from the
  Example of page 6: for the lieux of page 4 `filtrantP9b_left` (`x = A`), `filtrantP9b'_right`
  (`x = B`) (`exists_lieu_near_left`); for those of page 6 and the order of `PropP9Page`,
  without separation hypothesis, `filtrantP9b_left_reg`, `filtrantP9b'_right_reg`
  (`regImm_cone_level`, `regImm_of_relOpen_subset`).

Two unlabelled claims fail, in a « T » (`teeX`: `[0,5] × {0}` with a branch `{1} × [0,2]`, ends
`(0,0)` and `(5,0)`), where `D = {(1,2), (3,0)}` and `E = {(4,0)}` are lieux and
`C = {(2,0), (1,1)}` is a lieu of `F_{A,D}`:

* page 7, « tout lieu d'une des failles composantes est un lieu de `F` » (`LieuComposantePage`):
  false, `lieuComposantePage_false` — in `X ∖ C` the piece `{1} × (1,2]` reaches neither end;
* page 8, « `C ≤ D` ssi `𝓕_C ⊂ 𝓕_D`, cela signifie simplement que `C ∈ 𝓕_D` » (`OrdreP8Page`):
  the two definitions differ, `ordreP8Page_false` (`D ≤ E` but `C ∈ 𝓕_D ∖ 𝓕_E`); they agree once
  `𝓕` is cut down to lieux of `F` (`lieuLe_iff_subset`), and the order (second definition) is
  still a partial order on the lieux of `F`.

These are failles in the sense of conditions a)–c), proved here; the ends and lieux of the « T »
have neighbourhoods that are cones on finitely many points, so d) and the condition of page 6 hold
as well (checked by hand, not formalised).

Conditions b) and b′) of page 9 fail in a frame with a tail (`boxX`: `[0,1] × {0}` from
`A = {(0,0)}`, the sides `{1, 3} × [-1,1]` and `[1,4] × {-1, 1}`, `B = {(4,1), (4,-1)}`). The lieu
`x = {(1,0), (3,0)}` is disconnected: its point `(3,0)` reaches `A` only around the frame. The
lieux `y = {(1,-1/2), (3,-1/2), (7/2,1)}` and `z = {(1,1/2), (3,1/2), (7/2,-1)}` lie above `x`,
`y` keeping the upper way from `(3,0)` to `A` on the side of `A`, `z` the lower one; a lieu `w`
with `x < w ≤ y, z` would have `U_{A,w} ⊆ U_{A,y} ∩ U_{A,z}`, where `(3,0)` is cut off from `A`
(`box_no_common`). So b) fails (`not_filtrantP9b_box`), and b′) for the frame oriented from `B`
(`not_filtrantP9b'_box`, changing the orientation reverses the order, `lieuLe_swap_iff`). For the
lieux of page 6 the same holds since the finite sets `x`, `y`, `z` are regularly immersed (in `X`,
and `x` in `X_{A,y}`, `X_{A,z}`, `y`, `z` in `X_{B,x}`): near a finite set the frame is a finite
star, and `X/C` is then locally a cone on finitely many points (`regImm_of_segments`, through
`Contract.t2Space_of_metric`, `X/C` Hausdorff). Hence `propP9Page_box_false`,
`propP9Page_box_swap_false`, `propP9_false`; `not_propP9Page_box` and `not_propP9_of_regImm` are
the same statements with the regular immersions as hypotheses.

Condition c) of page 9 fails in a cross (`crsX`: `[-2,2] × {0} ∪ {0} × [-1,1]`, `A = {(-2,0)}`,
`B = {(2,0)}`). The lieu `x = {(-1,0), (0,1)}` holds the free end of the upper branch, the lieu
`y = {(0,-1), (1,0)}` the free end of the lower one, and `x < y` (`crs_P_le_Y`). A lieu `w` with
`x < w < y` has `(0,1)` on its side of `A` and `(0,-1)` off it, so it meets the vertical branch;
the part of that branch beyond `w` is then open and closed in `X ∖ w` and reaches neither end,
against Li a) (`crs_no_between`). So c) fails for the lieux of page 4 (`not_denseP9c_cross`) and,
the finite sets involved being regularly immersed, for those of page 6
(`propP9Page_cross_false`).

## Proofs, and what was followed

* 2.1 follows the page (a) `c` not isolated, then b), his c)), transposed from the reduced faille
  `X'` to `X` by working with saturated open and closed parts instead of contracting. For `c` not
  isolated the page argues that `X` would not be connected; a non-reduced faille need not be
  connected, and the contradiction used is with `(X ∖ B)/A` connected. In c) the page concludes
  « `X ∖ {c}` ne serait pas connexe » (both transcriptions); the contradiction is with
  `(X ∖ A)/B` connected, as the reading corrects (`X ∖ {a}`).
* 2.2 has no proof on the page; we follow the reading's footnote. Sufficiency glues the two cones,
  `C(S') ∨ C(S'') = C(S' ⊔ S'')` (`hasConeNbhd_glue`); necessity cuts the cone: the segments
  `{s} × ]0,1]` stay on one side (`Z' ∖ {c}` and `Z'' ∖ {c}` are open in `Z ∖ {c}`), so the trace of
  `Z'` is the cone on a closed part `T` of `S`, and the cone of a closed embedding is a closed
  embedding (`Cone.isClosedEmbedding_map`), which gives the homeomorphism (`hasConeNbhd_restrict`).
* 2.3: the page reduces to points and writes `X = X_{a,c} ⊔_c X_{c,d} ⊔_d X_{d,b}`. Here the
  decomposition is `lieuInt_xSide_iff`: for lieux `C`, `D` of `F`, `C` is a lieu of `F_{A,D}` iff
  `C ⊆ U_{A,D}` and `U_{A,C} ⊆ U_{A,D}`; both sides of the lemma become inclusions of sides,
  which exchange by complement (`swap_aux`). This is his argument, without contracting.
* 2.4 has no proof on the page. The reading derives b), c) from the Example of page 6 (the
  boundaries `S_{x,t}` of small conical neighbourhoods are lieux). For `x` an end this is the
  Example; for an interior `x` the boundary must be taken on the side of `B` (the half faille
  `F_{x,B}`, `lemme_p6`), and it is a lieu of `F` only if every piece of `x` reaches `A` from
  its side; in the frame above, `(3,0)` does not, and b) fails. For c) the boundary must lie
  between `x` and `y`; in the cross it cannot (`crs_no_between`).

## The gap of 2.4

b), b′) and c) are false (above). At the ends `x = A`, `x = B`, b) and b′) hold for the lieux of
page 4 (`filtrantP9b_left`, `filtrantP9b'_right`), by the Example of page 6: (1) the `V_t` form a
fundamental system of neighbourhoods of the vertex (page 2) with a compact base
(`Cone.exists_level_subset`, tube lemma), not without it (`Cone.not_exists_level_subset_nat`: the
cone on `ℕ`), so the word « compact » of page 1 is needed; (2) the boundary `S_t` is a lieu
(`exists_lieu_near_left`): its side of `A` is connected modulo `A` through the rays of the cone,
and its side of `B` modulo `B` by the collar argument — an open and closed part `P` of that side
containing `B` extends along the rays ending in `P` to an open and closed part of `X ∖ A`, which
by c) of the faille is all of `X ∖ A`. For the lieux of page 6 (`filtrantP9b_left_reg`,
`filtrantP9b'_right_reg`), `S_t` is moreover regularly immersed in `X` (`regImm_cone_level`):
the band `t/2 ≤ u ≤ 3t/2`, its level `t` contracted, is a cone on `S ⊔ S` around the point `S_t`
of `X/S_t`; with no separation hypothesis the topologies of `X/A` and `X/S_t` are compared on the
band by hand, the fold of the band being a continuous left inverse of the cone map on the open
band. It is then regularly immersed in every `Y ⊆ X` containing an open neighbourhood of it in
`X`, such as `X_{A,y}` (`regImm_of_relOpen_subset`, no separation either: the small cone found in
the open part is closed in `X/S_t`). (3) The locality of regular immersion (page 2, NB (1)),
which again rests on the `V_t`. Downwards, from `X` to a `Y ⊆ X` containing an open
neighbourhood, it holds with no hypothesis (`regImm_of_relOpen_subset`), and this is all that 2.3
and the transitivity of `≤` on the lieux of page 6 use (`lemme_p7_reg`, `lieuLeReg_trans`,
`prop_p9_order_a`, no separation). Upwards, from an open `X'` to `X`, it is formalised as
`regImm_local` with `X/A` Hausdorff, which the page does not state: `IsConeNbhd` asks the
neighbourhood closed in `X/A`, and a conical neighbourhood in `X'/A`, compact, is closed in `X/A`
once `X/A` is Hausdorff. As stated, for arbitrary spaces, it fails without separation
(`regImm_local_fails_sierpinski`, the Sierpiński space, `A` open); the page's setting (separated
spaces, `A` not open) is not settled (an end of a segment doubled by a point, see `regImm_local`,
is a sketch, not formalised). For `x` interior the reading's sketch fails
(the frame, the cross). Book V does not cite folder
156-2; no proof is taken from it.

## The two transcriptions

* Ours reads « faille » throughout, the second (Book V) « ficelle ».
* Page 1: « compact » for the base of the cone, doubtful in ours, plain in the second.
* Page 4, Li a): ours names the two parts `U_{A,C}`, `U_{B,C}`; the second reads `X_{A,C}`,
  `X_{B,C}` (over a struck `U`). We keep `U` (page 5 defines `X_{A,C}` from `U_{A,C}`).
* Page 6, the added condition: ours « `C ∈ {A,B}` ou `C` régulièrement immergé dans `X` », the
  second « Li c) `C` est régulièrement immergé dans `U` ». `IsLieuReg` follows ours.
* Page 8: `𝓕_C` for `C = B` is illegible in ours, « `= 𝓛` » in the second (followed); « signifie
  simplement » (ours) / « signifie aussi » (second); in the definition of « disjoints », ours has
  `⟺`, the second `⇒` (`nb1_p9` and `lemme_p7` give `⟺`).
* Page 9, margin: ours « `F_{A,C} ⊂ F_{A,D}`, `F_{A,C} = F_{A,D} ⇒ C = D` »; the second « `X_{A,C} ⊂
  X_{A,D}` (and even `=`) does not imply `C ≤ D` ». The second agrees with `lieuLe_iff`, where
  `C ≤ D` asks `C ⊆ U_{A,D}` and not only `X_{A,C} ⊆ X_{A,D}`; not formalised.

## Not formalised

The equivalences of categories of pages 7–9; the reduction to reduced failles (page 3); the
variant c′) (page 3); the Example of page 6; condition d) for the halves `F_{A,C}`, `F_{B,C}`
(which `lemme_p6` is meant to give); pages 10–13.

## References

* A. Grothendieck, Folder 156-2, pp. 1–9 (transcription `transcripts/156-2/batch-01.fr.tex`,
  reading `transcripts/156-2/156-2.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_2

open Set Filter Topology

universe u

section Rel

variable {α : Type u} [TopologicalSpace α]

/-- `P` is open in the subspace `Y`: some open set of the ambient space has the same points of
`Y` as `P`. -/
def RelOpen (Y P : Set α) : Prop := ∃ O, IsOpen O ∧ ∀ x ∈ Y, x ∈ O ↔ x ∈ P

/-- `P` is closed in the subspace `Y`. -/
def RelClosed (Y P : Set α) : Prop := ∃ K, IsClosed K ∧ ∀ x ∈ Y, x ∈ K ↔ x ∈ P

theorem relClosed_iff_relOpen_compl {Y P : Set α} : RelClosed Y P ↔ RelOpen Y Pᶜ := by
  constructor
  · rintro ⟨K, hK, h⟩
    exact ⟨Kᶜ, hK.isOpen_compl, fun x hx => not_congr (h x hx)⟩
  · rintro ⟨O, hO, h⟩
    refine ⟨Oᶜ, hO.isClosed_compl, fun x hx => ?_⟩
    have := h x hx
    simp only [mem_compl_iff] at this ⊢
    tauto

theorem relOpen_compl_iff {Y P : Set α} : RelClosed Y Pᶜ ↔ RelOpen Y P := by
  rw [relClosed_iff_relOpen_compl, compl_compl]

theorem relOpen_of_isOpen {Y P : Set α} (h : IsOpen P) : RelOpen Y P :=
  ⟨P, h, fun _ _ => Iff.rfl⟩

theorem relClosed_of_isClosed {Y P : Set α} (h : IsClosed P) : RelClosed Y P :=
  ⟨P, h, fun _ _ => Iff.rfl⟩

theorem RelOpen.congr {Y P Q : Set α} (h : RelOpen Y P) (hPQ : ∀ x ∈ Y, x ∈ P ↔ x ∈ Q) :
    RelOpen Y Q := by
  obtain ⟨O, hO, hh⟩ := h
  exact ⟨O, hO, fun x hx => (hh x hx).trans (hPQ x hx)⟩

theorem RelClosed.congr {Y P Q : Set α} (h : RelClosed Y P) (hPQ : ∀ x ∈ Y, x ∈ P ↔ x ∈ Q) :
    RelClosed Y Q := by
  obtain ⟨K, hK, hh⟩ := h
  exact ⟨K, hK, fun x hx => (hh x hx).trans (hPQ x hx)⟩

theorem RelOpen.mono {Y Y' P : Set α} (h : RelOpen Y P) (hY : Y' ⊆ Y) : RelOpen Y' P := by
  obtain ⟨O, hO, hh⟩ := h
  exact ⟨O, hO, fun x hx => hh x (hY hx)⟩

theorem RelClosed.mono {Y Y' P : Set α} (h : RelClosed Y P) (hY : Y' ⊆ Y) : RelClosed Y' P := by
  obtain ⟨K, hK, hh⟩ := h
  exact ⟨K, hK, fun x hx => hh x (hY hx)⟩

theorem RelOpen.trans {Y Z P : Set α} (hP : RelOpen Y P) (hY : RelOpen Z Y) (hPY : P ⊆ Y) :
    RelOpen Z P := by
  obtain ⟨O, hO, h⟩ := hP
  obtain ⟨O', hO', h'⟩ := hY
  refine ⟨O' ∩ O, hO'.inter hO, fun x hx => ?_⟩
  rw [mem_inter_iff, h' x hx]
  exact ⟨fun ⟨hxY, hxO⟩ => (h x hxY).1 hxO, fun hxP => ⟨hPY hxP, (h x (hPY hxP)).2 hxP⟩⟩

theorem RelClosed.trans {Y Z P : Set α} (hP : RelClosed Y P) (hY : RelClosed Z Y)
    (hPY : P ⊆ Y) : RelClosed Z P := by
  obtain ⟨K, hK, h⟩ := hP
  obtain ⟨K', hK', h'⟩ := hY
  refine ⟨K' ∩ K, hK'.inter hK, fun x hx => ?_⟩
  rw [mem_inter_iff, h' x hx]
  exact ⟨fun ⟨hxY, hxK⟩ => (h x hxY).1 hxK, fun hxP => ⟨hPY hxP, (h x (hPY hxP)).2 hxP⟩⟩

theorem RelClosed.isClosed {Y V : Set α} (h : RelClosed Y V) (hY : IsClosed Y) (hV : V ⊆ Y) :
    IsClosed V := by
  obtain ⟨K, hK, hh⟩ := h
  convert hY.inter hK using 1
  ext x
  exact ⟨fun hx => ⟨hV hx, (hh x (hV hx)).2 hx⟩, fun ⟨hxY, hxK⟩ => (hh x hxY).1 hxK⟩

theorem relOpen_univ_iff {P : Set α} : RelOpen univ P ↔ IsOpen P := by
  refine ⟨fun ⟨O, hO, h⟩ => ?_, relOpen_of_isOpen⟩
  convert hO using 1
  ext x
  exact (h x (mem_univ x)).symm

theorem relClosed_univ_iff {P : Set α} : RelClosed univ P ↔ IsClosed P := by
  refine ⟨fun ⟨K, hK, h⟩ => ?_, relClosed_of_isClosed⟩
  convert hK using 1
  ext x
  exact (h x (mem_univ x)).symm

/-- `Y / B` is connected, `B` a non-empty part of `Y` contracted to a point: a part of `Y`
open and closed in `Y` that contains `B` is all of `Y` (the open and closed parts of `Y / B`
are those of `Y` that contain `B` or miss it). -/
def ConnMod (Y B : Set α) : Prop :=
  B.Nonempty ∧ ∀ P, RelOpen Y P → RelClosed Y P → B ⊆ P → Y ⊆ P

theorem ConnMod.eq_empty {Y B Q : Set α} (h : ConnMod Y B) (hQo : RelOpen Y Q)
    (hQc : RelClosed Y Q) (hQB : Disjoint Q B) : ∀ x ∈ Y, x ∉ Q := fun _ hx =>
  h.2 Qᶜ (relClosed_iff_relOpen_compl.1 hQc) (relOpen_compl_iff.2 hQo)
    (fun _ hb hq => hQB.ne_of_mem hq hb rfl) hx

/-- A preconnected part of `Y` that meets a part open and closed in `Y` lies in it. -/
theorem subset_of_relClopen {Y Y₁ P : Set α} (hY₁ : IsPreconnected Y₁) (h₁ : Y₁ ⊆ Y)
    (hPo : RelOpen Y P) (hPc : RelClosed Y P) (hne : (Y₁ ∩ P).Nonempty) : Y₁ ⊆ P := by
  obtain ⟨O, hO, hOP⟩ := hPo
  obtain ⟨O', hO', hO'P⟩ := relClosed_iff_relOpen_compl.1 hPc
  intro y hy
  by_contra hyP
  obtain ⟨z, hz1, hzO, hzO'⟩ := hY₁ O O' hO hO'
    (fun x hx => by
      by_cases hxP : x ∈ P
      · exact Or.inl ((hOP x (h₁ hx)).2 hxP)
      · exact Or.inr ((hO'P x (h₁ hx)).2 hxP))
    (let ⟨x, hx1, hxP⟩ := hne; ⟨x, hx1, (hOP x (h₁ hx1)).2 hxP⟩)
    ⟨y, hy, (hO'P y (h₁ hy)).2 hyP⟩
  exact (hO'P z (h₁ hz1)).1 hzO' ((hOP z (h₁ hz1)).1 hzO)

/-- `Y / B` is connected when `Y` is covered by two preconnected parts, each meeting `B`. -/
theorem connMod_of_pieces {Y B Y₁ Y₂ : Set α} (hB : B.Nonempty) (hY : Y ⊆ Y₁ ∪ Y₂)
    (h₁ : Y₁ ⊆ Y) (h₂ : Y₂ ⊆ Y) (c₁ : IsPreconnected Y₁) (c₂ : IsPreconnected Y₂)
    (m₁ : (Y₁ ∩ B).Nonempty) (m₂ : (Y₂ ∩ B).Nonempty) : ConnMod Y B := by
  refine ⟨hB, fun P hPo hPc hBP => ?_⟩
  have k₁ := subset_of_relClopen c₁ h₁ hPo hPc (let ⟨x, hx, hxB⟩ := m₁; ⟨x, hx, hBP hxB⟩)
  have k₂ := subset_of_relClopen c₂ h₂ hPo hPc (let ⟨x, hx, hxB⟩ := m₂; ⟨x, hx, hBP hxB⟩)
  exact hY.trans (union_subset k₁ k₂)

/-- With `B = {b}` a point of `Y`, « `Y / B` connected » is « `Y` connected ». -/
theorem connMod_singleton_iff {Y : Set α} {b : α} (hb : b ∈ Y) :
    ConnMod Y {b} ↔ IsPreconnected Y := by
  constructor
  · rintro ⟨-, h⟩ O O' hO hO' hcov ⟨x, hx, hxO⟩ ⟨x', hx', hxO'⟩
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hdisj : ∀ y ∈ Y, y ∈ O → y ∉ O' := fun y hy h1 h2 =>
      (eq_empty_iff_forall_notMem.1 hne) y ⟨hy, h1, h2⟩
    have key : ∀ W W' : Set α, IsOpen W → IsOpen W' → (∀ y ∈ Y, y ∈ W ∨ y ∈ W') →
        (∀ y ∈ Y, y ∈ W → y ∉ W') → b ∈ W → ∀ y ∈ Y, y ∉ W' := by
      intro W W' hW hW' hc hd hbW
      have hsub := h W (relOpen_of_isOpen hW)
        ⟨W'ᶜ, hW'.isClosed_compl, fun y hy => by
          rcases hc y hy with h1 | h1
          · exact ⟨fun _ => h1, fun hyW => hd y hy hyW⟩
          · exact ⟨fun h2 => absurd h1 h2, fun hyW => hd y hy hyW⟩⟩
        (singleton_subset_iff.2 hbW)
      exact fun y hy => hd y hy (hsub hy)
    rcases hcov hb with hbO | hbO'
    · exact key O O' hO hO' (fun y hy => hcov hy) hdisj hbO x' hx' hxO'
    · exact key O' O hO' hO (fun y hy => (hcov hy).symm)
        (fun y hy h1 h2 => hdisj y hy h2 h1) hbO' x hx hxO
  · intro hY
    exact connMod_of_pieces (singleton_nonempty b) (subset_union_left) subset_rfl subset_rfl hY hY
      ⟨b, hb, rfl⟩ ⟨b, hb, rfl⟩

end Rel

section Cone

open unitInterval

variable (S : Type u)

/-- The points of `S × [0,1] ⊔ {o}` that go to the vertex of the cone. -/
def coneBot : (S × I) ⊕ Unit → Prop := Sum.elim (fun p => p.2 = 0) (fun _ => True)

/-- The relation of the cone: `S × {0}` and the extra point are identified. -/
def coneRel (x y : (S × I) ⊕ Unit) : Prop := x = y ∨ (coneBot S x ∧ coneBot S y)

/-- **The cone `Cône(S)` (page 1)**, `S × [0,1]` with `S × {0}` contracted to the vertex `o`,
with the quotient topology; the extra point makes the cone on the empty space a point
(page 2, NB (2)). -/
abbrev Cone : Type u := Quot (coneRel S)

variable {S}

/-- The point `(s, t)` of the cone. -/
def Cone.pt (s : S) (t : I) : Cone S := Quot.mk _ (Sum.inl (s, t))

/-- The vertex `o` of the cone. -/
def Cone.apex : Cone S := Quot.mk _ (Sum.inr ())

/-- The base `S × {1}` of the cone; `V ∖ B` on page 1 is the complement. -/
def Cone.base : Set (Cone S) := range fun s => Cone.pt s 1

theorem coneRel_equivalence : Equivalence (coneRel S) where
  refl _ := Or.inl rfl
  symm := fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2, h.1⟩
  trans := by
    rintro x y z (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h3, h4⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h4⟩

theorem Cone.mk_eq_mk {x y : (S × I) ⊕ Unit} :
    (Quot.mk (coneRel S) x = Quot.mk _ y) ↔ coneRel S x y :=
  ⟨fun h => coneRel_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

theorem Cone.pt_eq_pt {s s' : S} {t t' : I} :
    Cone.pt s t = Cone.pt s' t' ↔ (s = s' ∧ t = t') ∨ (t = 0 ∧ t' = 0) := by
  unfold Cone.pt
  rw [Cone.mk_eq_mk]
  simp [coneRel, coneBot, Prod.ext_iff]

theorem Cone.pt_eq_apex {s : S} {t : I} : Cone.pt s t = Cone.apex ↔ t = 0 := by
  unfold Cone.pt Cone.apex
  rw [Cone.mk_eq_mk]
  simp [coneRel, coneBot]

theorem Cone.pt_zero (s : S) : Cone.pt s 0 = Cone.apex := Cone.pt_eq_apex.2 rfl

theorem Cone.cases (p : Cone S) : p = Cone.apex ∨ ∃ s t, p = Cone.pt s t := by
  induction p using Quot.ind with
  | mk x =>
    rcases x with ⟨s, t⟩ | ⟨⟩
    · exact Or.inr ⟨s, t, rfl⟩
    · exact Or.inl rfl

theorem Cone.pt_mem_base {s : S} {t : I} : Cone.pt s t ∈ Cone.base ↔ t = 1 := by
  constructor
  · rintro ⟨s', h⟩
    rcases Cone.pt_eq_pt.1 h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.symm
    · exact absurd h one_ne_zero
  · rintro rfl
    exact ⟨s, rfl⟩

theorem Cone.apex_notMem_base : (Cone.apex : Cone S) ∉ Cone.base := by
  rintro ⟨s, h⟩
  exact one_ne_zero (Cone.pt_eq_apex.1 h)

theorem Cone.continuous_pt [TopologicalSpace S] : Continuous fun x : S × I => Cone.pt x.1 x.2 :=
  continuous_quot_mk.comp continuous_inl

variable {T : Type u}

/-- The cone of a map. -/
def Cone.map (f : S → T) : Cone S → Cone T :=
  Quot.map (Sum.map (Prod.map f id) id) fun x y h => by
    rcases h with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · rcases x with ⟨s, t⟩ | ⟨⟩ <;> exact h1
      · rcases y with ⟨s, t⟩ | ⟨⟩ <;> exact h2

@[simp] theorem Cone.map_pt (f : S → T) (s : S) (t : I) :
    Cone.map f (Cone.pt s t) = Cone.pt (f s) t := rfl

@[simp] theorem Cone.map_apex (f : S → T) : Cone.map f Cone.apex = Cone.apex := rfl

theorem Cone.continuous_map [TopologicalSpace S] [TopologicalSpace T] {f : S → T}
    (hf : Continuous f) : Continuous (Cone.map f) :=
  continuous_quot_lift _ (continuous_quot_mk.comp
    ((hf.prodMap continuous_id).sumMap continuous_id))

theorem Cone.map_mem_base (f : S → T) (p : Cone S) : Cone.map f p ∈ Cone.base ↔ p ∈ Cone.base := by
  rcases Cone.cases p with rfl | ⟨s, t, rfl⟩
  · exact ⟨fun h => absurd h Cone.apex_notMem_base, fun h => absurd h Cone.apex_notMem_base⟩
  · rw [Cone.map_pt, Cone.pt_mem_base, Cone.pt_mem_base]

/-- The cone of a closed embedding is a closed embedding. -/
theorem Cone.isClosedEmbedding_map [TopologicalSpace S] [TopologicalSpace T] {f : T → S}
    (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (Cone.map f) := by
  refine .of_continuous_injective_isClosedMap (Cone.continuous_map hf.continuous) ?_ ?_
  · intro p q h
    rcases Cone.cases p with rfl | ⟨s, t, rfl⟩ <;> rcases Cone.cases q with rfl | ⟨s', t', rfl⟩
    · rfl
    · rw [Cone.map_apex, Cone.map_pt, eq_comm, Cone.pt_eq_apex] at h
      rw [h, Cone.pt_zero]
    · rw [Cone.map_apex, Cone.map_pt, Cone.pt_eq_apex] at h
      rw [h, Cone.pt_zero]
    · rw [Cone.map_pt, Cone.map_pt, Cone.pt_eq_pt] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf.injective h1, h2]
      · rw [h1, h2, Cone.pt_zero, Cone.pt_zero]
  · intro K hK
    let J : (T × I) ⊕ Unit → (S × I) ⊕ Unit := Sum.map (Prod.map f id) id
    have hpre : Quot.mk (coneRel S) ⁻¹' (Cone.map f '' K) =
        J '' (Quot.mk (coneRel T) ⁻¹' K) ∪ {x | coneBot S x ∧ Cone.apex ∈ K} := by
      ext x
      constructor
      · rintro ⟨k, hk, hkx⟩
        induction k using Quot.ind with
        | mk y =>
          have h' : coneRel S (J y) x := Cone.mk_eq_mk.1 hkx
          rcases h' with h' | ⟨h1, h2⟩
          · exact Or.inl ⟨y, hk, h'⟩
          · refine Or.inr ⟨h2, ?_⟩
            have : Quot.mk (coneRel T) y = Cone.apex := by
              unfold Cone.apex
              rw [Cone.mk_eq_mk]
              refine Or.inr ⟨?_, trivial⟩
              rcases y with ⟨s, t⟩ | ⟨⟩ <;> exact h1
            exact this ▸ hk
      · rintro (⟨y, hy, rfl⟩ | ⟨h1, h2⟩)
        · exact ⟨_, hy, rfl⟩
        · refine ⟨Cone.apex, h2, ?_⟩
          change Quot.mk _ (Sum.inr ()) = Quot.mk _ x
          rw [Cone.mk_eq_mk]
          exact Or.inr ⟨trivial, h1⟩
    refine isClosed_coinduced.2 ?_
    rw [hpre]
    have hJ : IsClosedMap J := by
      intro F hF
      rw [isClosed_sum_iff] at hF ⊢
      constructor
      · have : Sum.inl ⁻¹' (J '' F) = Prod.map f id '' (Sum.inl ⁻¹' F) := by
          ext x
          constructor
          · rintro ⟨y, hy, hyx⟩
            rcases y with y | y
            · exact ⟨y, hy, Sum.inl_injective hyx⟩
            · exact absurd hyx (by simp [J])
          · rintro ⟨y, hy, rfl⟩
            exact ⟨Sum.inl y, hy, rfl⟩
        rw [this]
        exact (hf.prodMap IsClosedEmbedding.id).isClosedMap _ hF.1
      · exact isClosed_discrete _
    refine (hJ _ (hK.preimage continuous_quot_mk)).union ?_
    by_cases hK0 : (Cone.apex : Cone T) ∈ K
    · simp only [hK0, and_true]
      rw [isClosed_sum_iff]
      refine ⟨?_, isClosed_discrete _⟩
      have : Sum.inl ⁻¹' {x : (S × I) ⊕ Unit | coneBot S x} = {p | p.2 = 0} := rfl
      rw [this]
      exact isClosed_eq continuous_snd continuous_const
    · simp only [hK0, and_false, ofPred_false, isClosed_empty]

/-- **Conical neighbourhood (page 1)** of `c` in the subspace `Y`: a part `V ⊆ Y`, closed in `Y`
and a neighbourhood of `c` in `Y`, with a homeomorphism `h : V ≃ Cône(S)`, `S` compact, sending
`c` to the vertex, such that `V° = V ∖ B` (the complement of the base) is open in `Y`. -/
def IsConeNbhd {Z : Type u} [TopologicalSpace Z] (Y : Set Z) (c : Z) (V : Set Z) : Prop :=
  V ⊆ Y ∧ RelClosed Y V ∧ V ∈ 𝓝[Y] c ∧
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : CompactSpace S) (h : V ≃ₜ Cone S) (hc : c ∈ V),
      h ⟨c, hc⟩ = Cone.apex ∧ RelOpen Y {z | ∃ hz : z ∈ V, h ⟨z, hz⟩ ∉ Cone.base}

/-- `c` has a conical neighbourhood in `Y`. -/
def HasConeNbhd {Z : Type u} [TopologicalSpace Z] (Y : Set Z) (c : Z) : Prop :=
  ∃ V, IsConeNbhd Y c V

end Cone

section Level

open unitInterval

variable {S : Type u}

/-- `C_t(S)`, the image of `S × [0, t]` in the cone: `V_t = tV` on page 1. -/
def Cone.level (t : ℝ) : Set (Cone S) :=
  {p | p = Cone.apex ∨ ∃ s, ∃ u : I, (u : ℝ) ≤ t ∧ p = Cone.pt s u}

/-- **The `V_t` form a fundamental system of neighbourhoods of the vertex (page 2)** when the base
`S` is compact, as both transcriptions read it on page 1 (tube lemma). -/
theorem Cone.exists_level_subset [TopologicalSpace S] [CompactSpace S] {O : Set (Cone S)}
    (hO : O ∈ 𝓝 Cone.apex) : ∃ t > 0, Cone.level t ⊆ O := by
  obtain ⟨O1, hO1O, hO1, hapex⟩ := mem_nhds_iff.1 hO
  let N : Set (S × I) := (fun x => Cone.pt x.1 x.2) ⁻¹' O1
  have hN : IsOpen N := hO1.preimage Cone.continuous_pt
  have hsub : (univ : Set S) ×ˢ ({0} : Set I) ⊆ N := by
    rintro ⟨s, t⟩ ⟨-, ht⟩
    rw [mem_singleton_iff] at ht
    subst ht
    change Cone.pt s 0 ∈ O1
    rw [Cone.pt_zero]
    exact hapex
  obtain ⟨u, v, -, hv, hsu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hN hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  rintro p (rfl | ⟨s, w, hw, rfl⟩)
  · exact hO1O hapex
  · apply hO1O
    have hwv : w ∈ v := hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
        abs_of_nonneg w.property.1]
      linarith)
    exact huv (mk_mem_prod (hsu (mem_univ s)) hwv)

/-- **Without compactness the `V_t` are not a fundamental system**: in the cone on `ℕ` (discrete),
with the quotient topology, the points `(n, u)` with `u < 1/(n+2)` form an open neighbourhood of
the vertex that contains no `C_t`. -/
theorem Cone.not_exists_level_subset_nat :
    ∃ O ∈ 𝓝 (Cone.apex : Cone ℕ), ∀ t > 0, ¬ Cone.level t ⊆ O := by
  let O : Set (Cone ℕ) :=
    {p | p = Cone.apex ∨ ∃ (n : ℕ) (u : I), (u : ℝ) < 1 / ((n : ℝ) + 2) ∧ p = Cone.pt n u}
  have key : ∀ (n : ℕ) (u : I), Cone.pt n u ∈ O ↔ (u : ℝ) < 1 / ((n : ℝ) + 2) := by
    intro n u
    constructor
    · rintro (h | ⟨m, w, hw, h⟩)
      · rw [Cone.pt_eq_apex.1 h, Icc.coe_zero]
        positivity
      · rcases Cone.pt_eq_pt.1 h with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
        · exact hw
        · rw [Icc.coe_zero]
          positivity
    · exact fun h => Or.inr ⟨n, u, h, rfl⟩
  have hO : IsOpen O := by
    refine isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨?_, isOpen_discrete _⟩)
    have : Sum.inl ⁻¹' (Quot.mk (coneRel ℕ) ⁻¹' O) =
        {x : ℕ × I | (x.2 : ℝ) < 1 / ((x.1 : ℝ) + 2)} := by
      ext x
      exact key x.1 x.2
    rw [this]
    exact isOpen_lt (continuous_subtypeVal.comp continuous_snd)
      ((continuous_of_discreteTopology (f := fun n : ℕ => 1 / ((n : ℝ) + 2))).comp continuous_fst)
  refine ⟨O, hO.mem_nhds (Or.inl rfl), fun t ht hsub => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  let u : I := ⟨1 / ((n : ℝ) + 2), by positivity, by
    rw [div_le_one hpos]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith⟩
  have hle : (u : ℝ) ≤ t := by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact this.trans hn.le
  have := (key n u).1 (hsub (Or.inr ⟨n, u, hle, rfl⟩))
  exact lt_irrefl _ this

end Level

section Failles

variable {α : Type u} [TopologicalSpace α]

/-! ### Regular immersion (page 1) -/

/-- `X / A`: the subspace `X` with `A` contracted to a point (page 1), quotient topology. -/
abbrev Contract (X A : Set α) : Type u := Quot fun p q : X => p = q ∨ (p.val ∈ A ∧ q.val ∈ A)

/-- **`A` régulièrement immergé dans `X` (page 1)**: the point `a` of `X / A` has a conical
neighbourhood (`A` non-empty, as added above the line on page 1). -/
@[montpellier "156-2, 1"]
def RegImm (X A : Set α) : Prop :=
  ∃ a : X, a.val ∈ A ∧ HasConeNbhd (univ : Set (Contract X A)) (Quot.mk _ a)

/-! ### Failles (pages 2–3) -/

/-- **Conditions a), b), c) of a faille (pages 2–3).** `(X, {A, B})`: `A`, `B` closed in `X`
and not open in `X` (the points `a ∈ X/A`, `b ∈ X/B` are not isolated, page 3), disjoint, with
`(X ∖ A)/B` and `(X ∖ B)/A` connected. -/
@[montpellier "156-2, 3"]
structure FailleABC (X A B : Set α) : Prop where
  subset_left : A ⊆ X
  subset_right : B ⊆ X
  fi_a : RelClosed X A ∧ RelClosed X B ∧ ¬ RelOpen X A ∧ ¬ RelOpen X B
  fi_b : Disjoint A B
  fi_c : ConnMod (X \ A) B ∧ ConnMod (X \ B) A

variable {X A B C D E : Set α}

theorem FailleABC.symm (h : FailleABC X A B) : FailleABC X B A :=
  ⟨h.subset_right, h.subset_left, ⟨h.fi_a.2.1, h.fi_a.1, h.fi_a.2.2.2, h.fi_a.2.2.1⟩,
    h.fi_b.symm, ⟨h.fi_c.2, h.fi_c.1⟩⟩

theorem FailleABC.nonempty_left (h : FailleABC X A B) : A.Nonempty := by
  by_contra hA
  rw [not_nonempty_iff_eq_empty] at hA
  exact h.fi_a.2.2.1 (hA ▸ relOpen_of_isOpen isOpen_empty)

theorem FailleABC.nonempty_right (h : FailleABC X A B) : B.Nonempty := h.symm.nonempty_left

theorem FailleABC.ne (h : FailleABC X A B) : A ≠ B := by
  intro hAB
  obtain ⟨a, ha⟩ := h.nonempty_left
  exact h.fi_b.ne_of_mem ha (hAB ▸ ha) rfl

/-- A part open and closed in `X` that contains `A` contains `X ∖ B`. -/
theorem FailleABC.absorb (h : FailleABC X A B) {P : Set α} (hPo : RelOpen X P)
    (hPc : RelClosed X P) (hAP : A ⊆ P) : X \ B ⊆ P :=
  h.fi_c.2.2 P (hPo.mono sdiff_subset) (hPc.mono sdiff_subset) hAP

/-- **Faille topologique (pages 2–3)**: conditions a), b), c) and d), `A` and `B` regularly
immersed. -/
@[montpellier "156-2, 3"]
structure Faille (X A B : Set α) : Prop extends FailleABC X A B where
  fi_d : RegImm X A ∧ RegImm X B

/-! ### Lieux (page 4) -/

/-- **Li a) (page 4).** `X ∖ C` is the topological sum of `U_A ⊇ A` and `U_B ⊇ B`, with
`U_A / A` and `U_B / B` connected. -/
structure IsSplit (X A B C UA UB : Set α) : Prop where
  union_eq : UA ∪ UB = X \ C
  disj : Disjoint UA UB
  relOpen_left : RelOpen (X \ C) UA
  relOpen_right : RelOpen (X \ C) UB
  subset_left : A ⊆ UA
  subset_right : B ⊆ UB
  conn_left : ConnMod UA A
  conn_right : ConnMod UB B

/-- **Lieu (page 4)** distinct from the ends: a part `C` closed in `X` with a decomposition Li a).
-/
def IsLieuInt (X A B C : Set α) : Prop :=
  C ⊆ X ∧ RelClosed X C ∧ ∃ UA UB, IsSplit X A B C UA UB

/-- **Lieu (page 4)** of `(X, {A, B})`: `C ∈ {A, B}`, or a lieu distinct from the ends. -/
@[montpellier "156-2, 4"]
def IsLieu (X A B C : Set α) : Prop := C = A ∨ C = B ∨ IsLieuInt X A B C

/-- The side `U_{A,C}` of `A` in `X ∖ C`: the points of `X ∖ C` lying in every part open and
closed in `X ∖ C` that contains `A` (for a lieu, the decomposition is unique, page 4). -/
def side (X C A : Set α) : Set α :=
  {x | x ∈ X \ C ∧ ∀ P, RelOpen (X \ C) P → RelClosed (X \ C) P → A ⊆ P → x ∈ P}

/-- `X_{A,C} = closure(U_{A,C}) ∪ C` (page 5), closure taken in `X`. -/
def xSide (X C A : Set α) : Set α := (X ∩ closure (side X C A)) ∪ C

namespace IsSplit

variable {UA UB : Set α}

theorem symm (h : IsSplit X A B C UA UB) : IsSplit X B A C UB UA :=
  ⟨(union_comm _ _).trans h.union_eq, h.disj.symm, h.relOpen_right, h.relOpen_left,
    h.subset_right, h.subset_left, h.conn_right, h.conn_left⟩

theorem left_sub (h : IsSplit X A B C UA UB) : UA ⊆ X \ C := h.union_eq ▸ subset_union_left

theorem relClosed_left (h : IsSplit X A B C UA UB) : RelClosed (X \ C) UA :=
  relClosed_iff_relOpen_compl.2 <| h.relOpen_right.congr fun x hx => by
    rw [← h.union_eq] at hx
    rcases hx with hx | hx
    · exact ⟨fun hB => absurd hx (h.disj.ne_of_mem · hB rfl), fun hA => absurd hx hA⟩
    · exact ⟨fun _ hA => h.disj.ne_of_mem hA hx rfl, fun _ => hx⟩

/-- The decomposition of Li a) is unique: its first part is the side of `A`. -/
theorem side_eq_left (h : IsSplit X A B C UA UB) : side X C A = UA := by
  ext x
  constructor
  · rintro ⟨-, hx⟩
    exact hx UA h.relOpen_left h.relClosed_left h.subset_left
  · intro hx
    refine ⟨h.left_sub hx, fun P hPo hPc hAP => ?_⟩
    exact h.conn_left.2 P (hPo.mono h.left_sub) (hPc.mono h.left_sub) hAP hx

theorem side_eq_right (h : IsSplit X A B C UA UB) : side X C B = UB := h.symm.side_eq_left

end IsSplit

namespace IsLieuInt

theorem split (h : IsLieuInt X A B C) : IsSplit X A B C (side X C A) (side X C B) := by
  obtain ⟨-, -, UA, UB, hs⟩ := h
  rw [hs.side_eq_left, hs.side_eq_right]
  exact hs

theorem symm (h : IsLieuInt X A B C) : IsLieuInt X B A C :=
  let ⟨h1, h2, UA, UB, hs⟩ := h
  ⟨h1, h2, UB, UA, hs.symm⟩

theorem mem_cases (h : IsLieuInt X A B C) {x : α} (hx : x ∈ X) :
    x ∈ C ∨ x ∈ side X C A ∨ x ∈ side X C B := by
  by_cases hC : x ∈ C
  · exact Or.inl hC
  · have : x ∈ X \ C := ⟨hx, hC⟩
    rw [← h.split.union_eq] at this
    exact Or.inr this

theorem side_left_sub (h : IsLieuInt X A B C) : side X C A ⊆ X \ C := h.split.left_sub

theorem side_right_sub (h : IsLieuInt X A B C) : side X C B ⊆ X \ C := h.split.symm.left_sub

theorem disj_sides (h : IsLieuInt X A B C) {x : α} (h1 : x ∈ side X C A)
    (h2 : x ∈ side X C B) : False := h.split.disj.ne_of_mem h1 h2 rfl

theorem relOpen_X (h : IsLieuInt X A B C) : RelOpen X (X \ C) :=
  (relClosed_iff_relOpen_compl.1 h.2.1).congr fun _ hx => ⟨fun h' => ⟨hx, h'⟩, fun h' => h'.2⟩

theorem relOpen_side_left (h : IsLieuInt X A B C) : RelOpen X (side X C A) :=
  h.split.relOpen_left.trans h.relOpen_X h.side_left_sub

theorem relOpen_side_right (h : IsLieuInt X A B C) : RelOpen X (side X C B) :=
  h.symm.relOpen_side_left

/-- `X_{A,C} = U_{A,C} ∪ C`: the closure on page 5 adds nothing but points of `C`. -/
theorem xSide_eq (h : IsLieuInt X A B C) : xSide X C A = side X C A ∪ C := by
  obtain ⟨K, hK, hKs⟩ := h.split.relClosed_left
  have hsub : side X C A ⊆ K := fun y hy => (hKs y (h.side_left_sub hy)).2 hy
  ext x
  constructor
  · rintro (⟨hxX, hxc⟩ | hxC)
    · by_cases hxC : x ∈ C
      · exact Or.inr hxC
      · exact Or.inl ((hKs x ⟨hxX, hxC⟩).1 (closure_minimal hsub hK hxc))
    · exact Or.inr hxC
  · rintro (hx | hx)
    · exact Or.inl ⟨(h.side_left_sub hx).1, subset_closure hx⟩
    · exact Or.inr hx

theorem xSide_eq_compl (h : IsLieuInt X A B C) {x : α} (hx : x ∈ X) :
    x ∈ xSide X C A ↔ x ∉ side X C B := by
  rw [h.xSide_eq]
  rcases h.mem_cases hx with h1 | h1 | h1
  · exact ⟨fun _ h2 => (h.side_right_sub h2).2 h1, fun _ => Or.inr h1⟩
  · exact ⟨fun _ h2 => h.disj_sides h1 h2, fun _ => Or.inl h1⟩
  · refine ⟨fun h2 => ?_, fun h2 => absurd h1 h2⟩
    rcases h2 with h2 | h2
    · exact absurd h1 (fun h3 => h.disj_sides h2 h3)
    · exact absurd h2 (h.side_right_sub h1).2

theorem xSide_sub (h : IsLieuInt X A B C) : xSide X C A ⊆ X := by
  rw [h.xSide_eq]
  exact union_subset (fun _ hx => (h.side_left_sub hx).1) h.1

theorem relClosed_xSide (h : IsLieuInt X A B C) : RelClosed X (xSide X C A) :=
  relClosed_iff_relOpen_compl.2 (h.relOpen_side_right.congr fun x hx => by
    rw [mem_compl_iff, h.xSide_eq_compl hx, not_not])

theorem nonempty (hF : FailleABC X A B) (h : IsLieuInt X A B C) : C.Nonempty := by
  by_contra hC
  rw [not_nonempty_iff_eq_empty] at hC
  subst hC
  have hs := h.split
  have hsub : X \ B ⊆ side X ∅ A := hF.absorb (hs.relOpen_left.mono (by simp))
    (hs.relClosed_left.mono (by simp)) hs.subset_left
  apply hF.fi_a.2.2.2
  refine h.relOpen_side_right.congr fun y hy => ⟨fun hyB => ?_, fun hyB => hs.subset_right hyB⟩
  by_contra hyn
  exact h.disj_sides (hsub ⟨hy, hyn⟩) hyB

end IsLieuInt


/-! ### Proposition of page 5 -/

theorem prop_p5_left (hF : FailleABC X A B) (hC : IsLieuInt X A B C) :
    FailleABC (xSide X C A) A C := by
  have hs := hC.split
  have hne := hC.nonempty hF
  have hY : xSide X C A = side X C A ∪ C := hC.xSide_eq
  have hYX : xSide X C A ⊆ X := hC.xSide_sub
  have hYc : RelClosed X (xSide X C A) := hC.relClosed_xSide
  have hAs : A ⊆ side X C A := hs.subset_left
  have hsY : side X C A ⊆ xSide X C A := hY ▸ subset_union_left
  have hCY : C ⊆ xSide X C A := hY ▸ subset_union_right
  have hsX : RelOpen X (side X C A) := hC.relOpen_side_left
  have hCs : ∀ x ∈ C, x ∉ side X C A := fun x hx h => (hC.side_left_sub h).2 hx
  have hBs : ∀ x ∈ B, x ∉ side X C A := fun _ hx h => hC.disj_sides h (hs.subset_right hx)
  have hCB : ∀ x ∈ C, x ∉ B := fun x hx hB => (hC.side_right_sub (hs.subset_right hB)).2 hx
  refine ⟨hAs.trans hsY, hCY, ⟨hF.fi_a.1.mono hYX, hC.2.1.mono hYX, fun hA => ?_, fun hCo => ?_⟩,
    disjoint_left.2 fun x hxA hxC => hCs x hxC (hAs hxA), ⟨?_, ?_⟩⟩
  · -- `a` is not isolated in `X_{a,c}`: `A` open in `X_{A,C}` would be open in `X`
    exact hF.fi_a.2.2.1 ((hA.mono hsY).trans hsX hAs)
  · -- `c` is not isolated in `X_{a,c}`: else `U_{A,C}` is open and closed in `X`
    have h1 : RelClosed (xSide X C A) (side X C A) :=
      (relOpen_compl_iff.2 hCo).congr fun x hx => by
        rw [hY] at hx
        rcases hx with hx | hx
        · exact ⟨fun _ => hx, fun _ h => hCs x h hx⟩
        · exact ⟨fun h => absurd hx h, fun h => absurd h (hCs x hx)⟩
    have h3 := hF.absorb hsX (h1.trans hYc hsY) hAs
    obtain ⟨c, hc⟩ := hne
    exact hCs c hc (h3 ⟨hC.1 hc, hCB c hc⟩)
  · -- `(X_{A,C} ∖ A)/C` is connected: the argument of page 5, b)
    refine ⟨hne, fun P hPo hPc hCP x hx => ?_⟩
    by_contra hxP
    obtain ⟨O1, hO1, h1⟩ := hsX
    obtain ⟨O2, hO2, h2⟩ := relClosed_iff_relOpen_compl.1 hPc
    obtain ⟨K1, hK1, k1⟩ := hYc
    obtain ⟨K2, hK2, k2⟩ := relOpen_compl_iff.2 hPo
    have hQo : RelOpen (X \ A) (side X C A \ P) := ⟨O1 ∩ O2, hO1.inter hO2, fun y hy =>
      ⟨fun ⟨hy1, hy2⟩ => by
        have hys : y ∈ side X C A := (h1 y hy.1).1 hy1
        exact ⟨hys, (h2 y ⟨hsY hys, hy.2⟩).1 hy2⟩,
      fun ⟨hys, hyP⟩ => ⟨(h1 y hy.1).2 hys, (h2 y ⟨hsY hys, hy.2⟩).2 hyP⟩⟩⟩
    have hQc : RelClosed (X \ A) (side X C A \ P) := ⟨K1 ∩ K2, hK1.inter hK2, fun y hy =>
      ⟨fun ⟨hy1, hy2⟩ => by
        have hyY : y ∈ xSide X C A := (k1 y hy.1).1 hy1
        have hyP : y ∉ P := (k2 y ⟨hyY, hy.2⟩).1 hy2
        rw [hY] at hyY
        rcases hyY with hyY | hyY
        · exact ⟨hyY, hyP⟩
        · exact absurd (hCP hyY) hyP,
      fun ⟨hys, hyP⟩ => ⟨(k1 y hy.1).2 (hsY hys), (k2 y ⟨hsY hys, hy.2⟩).2 hyP⟩⟩⟩
    refine hF.fi_c.1.eq_empty hQo hQc (disjoint_left.2 fun y hy hyB => hBs y hyB hy.1) x
      ⟨hYX hx.1, hx.2⟩ ⟨?_, hxP⟩
    have hxY := hx.1
    rw [hY] at hxY
    rcases hxY with h | h
    · exact h
    · exact absurd (hCP h) hxP
  · -- `(X_{A,C} ∖ C)/A = U_{A,C}/A` is connected by Li a)
    have : xSide X C A \ C = side X C A := by
      rw [hY]
      ext y
      exact ⟨fun ⟨hy, hyC⟩ => hy.resolve_right hyC, fun hy => ⟨Or.inl hy, fun h => hCs y h hy⟩⟩
    rw [this]
    exact hs.conn_left

/-- **Proposition (page 5).** For a lieu `C` of `(X, {A, B})` distinct from the ends,
`(X_{A,C}, {A, C})` and `(X_{B,C}, {B, C})` satisfy conditions a), b), c) of failles. -/
@[montpellier "156-2, 5"]
theorem prop_p5 (hF : FailleABC X A B) (hC : IsLieuInt X A B C) :
    FailleABC (xSide X C A) A C ∧ FailleABC (xSide X C B) B C :=
  ⟨prop_p5_left hF hC, prop_p5_left hF.symm hC.symm⟩

end Failles

/-! ### Lemme of page 6 -/

section Lemme6

open unitInterval

variable {Z : Type u} [TopologicalSpace Z] {Z' Z'' : Set Z} {c : Z}

/-- Sufficiency in the Lemme of page 6: the cones glue, `C(S') ∨ C(S'') = C(S' ⊔ S'')`. -/
theorem hasConeNbhd_glue (hZ : Z' ∪ Z'' = univ) (h' : IsClosed Z') (h'' : IsClosed Z'')
    (hc : Z' ∩ Z'' = {c}) (H' : HasConeNbhd Z' c) (H'' : HasConeNbhd Z'' c) :
    HasConeNbhd univ c := by
  classical
  obtain ⟨V', hV'Z, hV'cl, hV'n, S', _, _, e', hc', he'c, hV'int⟩ := H'
  obtain ⟨V'', hV''Z, hV''cl, hV''n, S'', _, _, e'', hc'', he''c, hV''int⟩ := H''
  have hV'c : IsClosed V' := hV'cl.isClosed h' hV'Z
  have hV''c : IsClosed V'' := hV''cl.isClosed h'' hV''Z
  have hmeet : ∀ z, z ∈ V' → z ∈ V'' → z = c := fun z h1 h2 => by
    have : z ∈ Z' ∩ Z'' := ⟨hV'Z h1, hV''Z h2⟩
    rwa [hc] at this
  have e'c : e'.symm Cone.apex = ⟨c, hc'⟩ := e'.symm_apply_eq.2 he'c.symm
  have e''c : e''.symm Cone.apex = ⟨c, hc''⟩ := e''.symm_apply_eq.2 he''c.symm
  -- the map `V' ∪ V'' → C(S' ⊔ S'')`
  let F : Z → Cone (S' ⊕ S'') := fun z =>
    if hz : z ∈ V' then Cone.map Sum.inl (e' ⟨z, hz⟩)
    else if hz' : z ∈ V'' then Cone.map Sum.inr (e'' ⟨z, hz'⟩) else Cone.apex
  have F1 : ∀ z (hz : z ∈ V'), F z = Cone.map Sum.inl (e' ⟨z, hz⟩) := fun z hz => dite_eq_left hz
  have Fc : F c = Cone.apex := by rw [F1 c hc', he'c]; rfl
  have F2 : ∀ z (hz : z ∈ V''), F z = Cone.map Sum.inr (e'' ⟨z, hz⟩) := fun z hz => by
    by_cases h1 : z ∈ V'
    · obtain rfl := hmeet z h1 hz
      rw [Fc, he''c]
      rfl
    · simp only [F, dite_eq_right h1, dite_eq_left hz]
  -- the inverse
  let g1 : S' × I → Z := fun p => (e'.symm (Cone.pt p.1 p.2)).val
  let g2 : S'' × I → Z := fun p => (e''.symm (Cone.pt p.1 p.2)).val
  have hg1 : Continuous g1 :=
    continuous_subtypeVal.comp (e'.symm.continuous.comp Cone.continuous_pt)
  have hg2 : Continuous g2 :=
    continuous_subtypeVal.comp (e''.symm.continuous.comp Cone.continuous_pt)
  let g0 : (S' ⊕ S'') × I → Z := Sum.elim g1 g2 ∘ Homeomorph.sumProdDistrib
  have hg0 : Continuous g0 := (hg1.sumElim hg2).comp (Homeomorph.continuous _)
  let g : ((S' ⊕ S'') × I) ⊕ Unit → Z := Sum.elim g0 fun _ => c
  have hg : Continuous g := hg0.sumElim continuous_const
  have g_bot : ∀ x, coneBot (S' ⊕ S'') x → g x = c := by
    rintro (⟨s | s, t⟩ | ⟨⟩) hx
    · change (e'.symm (Cone.pt s t)).val = c
      rw [show t = 0 from hx, Cone.pt_zero, e'c]
    · change (e''.symm (Cone.pt s t)).val = c
      rw [show t = 0 from hx, Cone.pt_zero, e''c]
    · rfl
  have hgr : ∀ x y, coneRel (S' ⊕ S'') x y → g x = g y := by
    rintro x y (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [g_bot x hx, g_bot y hy]
  let G : Cone (S' ⊕ S'') → Z := Quot.lift g hgr
  have hG : Continuous G := continuous_quot_lift hgr hg
  have G1 : ∀ p, G (Cone.map Sum.inl p) = (e'.symm p).val := by
    intro p
    rcases Cone.cases p with rfl | ⟨s, t, rfl⟩
    · change c = _
      rw [e'c]
    · rfl
  have G2 : ∀ p, G (Cone.map Sum.inr p) = (e''.symm p).val := by
    intro p
    rcases Cone.cases p with rfl | ⟨s, t, rfl⟩
    · change c = _
      rw [e''c]
    · rfl
  have Gmem : ∀ p, G p ∈ V' ∪ V'' := by
    intro p
    rcases Cone.cases p with rfl | ⟨s | s, t, rfl⟩
    · exact Or.inl hc'
    · exact Or.inl (e'.symm (Cone.pt s t)).property
    · exact Or.inr (e''.symm (Cone.pt s t)).property
  have hFc' : ContinuousOn F V' := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : V'.domRestrict F = Cone.map Sum.inl ∘ e' := funext fun z => F1 z.val z.property
    rw [this]
    exact (Cone.continuous_map continuous_inl).comp e'.continuous
  have hFc'' : ContinuousOn F V'' := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : V''.domRestrict F = Cone.map Sum.inr ∘ e'' := funext fun z => F2 z.val z.property
    rw [this]
    exact (Cone.continuous_map continuous_inr).comp e''.continuous
  have hFc : ContinuousOn F (V' ∪ V'') := hFc'.union_of_isClosed hFc'' hV'c hV''c
  let h : ↥(V' ∪ V'') ≃ₜ Cone (S' ⊕ S'') :=
    { toFun := fun z => F z.val
      invFun := fun p => ⟨G p, Gmem p⟩
      left_inv := by
        rintro ⟨z, hz | hz⟩
        · apply Subtype.ext
          change G (F z) = z
          rw [F1 z hz, G1, Homeomorph.symm_apply_apply]
        · apply Subtype.ext
          change G (F z) = z
          rw [F2 z hz, G2, Homeomorph.symm_apply_apply]
      right_inv := by
        intro p
        change F (G p) = p
        rcases Cone.cases p with rfl | ⟨s | s, t, rfl⟩
        · exact Fc
        · change F (e'.symm (Cone.pt s t)).val = _
          rw [F1 _ (e'.symm (Cone.pt s t)).property, Subtype.coe_eta, Homeomorph.apply_symm_apply]
          rfl
        · change F (e''.symm (Cone.pt s t)).val = _
          rw [F2 _ (e''.symm (Cone.pt s t)).property, Subtype.coe_eta, Homeomorph.apply_symm_apply]
          rfl
      continuous_toFun := continuousOn_iff_continuous_domRestrict.1 hFc
      continuous_invFun := hG.subtype_mk _ }
  have hint : ∀ z (hz : z ∈ V' ∪ V''), h ⟨z, hz⟩ ∉ Cone.base ↔
      (∃ hz' : z ∈ V', e' ⟨z, hz'⟩ ∉ Cone.base) ∨
        (∃ hz'' : z ∈ V'', e'' ⟨z, hz''⟩ ∉ Cone.base) := by
    intro z hz
    change F z ∉ Cone.base ↔ _
    rcases hz with hz | hz
    · rw [F1 z hz, Cone.map_mem_base]
      refine ⟨fun h1 => Or.inl ⟨hz, h1⟩, ?_⟩
      rintro (⟨_, h1⟩ | ⟨hz2, h1⟩)
      · exact h1
      · obtain rfl := hmeet z hz hz2
        rw [he'c]
        exact Cone.apex_notMem_base
    · rw [F2 z hz, Cone.map_mem_base]
      refine ⟨fun h1 => Or.inr ⟨hz, h1⟩, ?_⟩
      rintro (⟨hz1, h1⟩ | ⟨_, h1⟩)
      · obtain rfl := hmeet z hz1 hz
        rw [he''c]
        exact Cone.apex_notMem_base
      · exact h1
  obtain ⟨O', hO', hO'i⟩ := hV'int
  obtain ⟨O'', hO'', hO''i⟩ := hV''int
  have cZ' : c ∈ Z' := hV'Z hc'
  have cZ'' : c ∈ Z'' := hV''Z hc''
  have cO' : c ∈ O' := (hO'i c cZ').2 ⟨hc', by rw [he'c]; exact Cone.apex_notMem_base⟩
  have cO'' : c ∈ O'' := (hO''i c cZ'').2 ⟨hc'', by rw [he''c]; exact Cone.apex_notMem_base⟩
  refine ⟨V' ∪ V'', subset_univ _, relClosed_of_isClosed (hV'c.union hV''c), ?_,
    S' ⊕ S'', inferInstance, inferInstance, h, Or.inl hc', Fc, ?_⟩
  · rw [nhdsWithin_univ, ← nhdsWithin_univ, ← hZ, nhdsWithin_union]
    exact union_mem_sup hV'n hV''n
  · refine relOpen_of_isOpen ?_
    convert ((hO'.inter h''.isOpen_compl).union (hO''.inter h'.isOpen_compl)).union
      (hO'.inter hO'') using 1
    ext z
    have hzZ : z ∈ Z' ∨ z ∈ Z'' := by
      have : z ∈ Z' ∪ Z'' := hZ ▸ mem_univ z
      exact this
    constructor
    · rintro ⟨hz, hzi⟩
      rcases (hint z hz).1 hzi with ⟨hz1, h1⟩ | ⟨hz2, h1⟩
      · have hzO : z ∈ O' := (hO'i z (hV'Z hz1)).2 ⟨hz1, h1⟩
        by_cases hz2 : z ∈ Z''
        · have : z = c := by
            have : z ∈ Z' ∩ Z'' := ⟨hV'Z hz1, hz2⟩
            rwa [hc] at this
          subst this
          exact Or.inr ⟨hzO, cO''⟩
        · exact Or.inl (Or.inl ⟨hzO, hz2⟩)
      · have hzO : z ∈ O'' := (hO''i z (hV''Z hz2)).2 ⟨hz2, h1⟩
        by_cases hz1 : z ∈ Z'
        · have : z = c := by
            have : z ∈ Z' ∩ Z'' := ⟨hz1, hV''Z hz2⟩
            rwa [hc] at this
          subst this
          exact Or.inr ⟨cO', hzO⟩
        · exact Or.inl (Or.inr ⟨hzO, hz1⟩)
    · intro hz
      have key1 : z ∈ Z' → z ∈ O' → z ∈ {z | ∃ hz : z ∈ V' ∪ V'', h ⟨z, hz⟩ ∉ Cone.base} :=
        fun hz1 hzO => by
          obtain ⟨hzV, hzb⟩ := (hO'i z hz1).1 hzO
          exact ⟨Or.inl hzV, (hint z (Or.inl hzV)).2 (Or.inl ⟨hzV, hzb⟩)⟩
      have key2 : z ∈ Z'' → z ∈ O'' → z ∈ {z | ∃ hz : z ∈ V' ∪ V'', h ⟨z, hz⟩ ∉ Cone.base} :=
        fun hz2 hzO => by
          obtain ⟨hzV, hzb⟩ := (hO''i z hz2).1 hzO
          exact ⟨Or.inr hzV, (hint z (Or.inr hzV)).2 (Or.inr ⟨hzV, hzb⟩)⟩
      rcases hz with (⟨hzO, hz2⟩ | ⟨hzO, hz1⟩) | ⟨hzO', hzO''⟩
      · exact key1 (hzZ.resolve_right hz2) hzO
      · exact key2 (hzZ.resolve_left hz1) hzO
      · rcases hzZ with hz1 | hz2
        · exact key1 hz1 hzO'
        · exact key2 hz2 hzO''

/-- Necessity in the Lemme of page 6: the trace of `Z'` on a conical neighbourhood is the cone on
a part `T` of the base, open and closed, along which the segments stay on one side. -/
theorem hasConeNbhd_restrict (hZ : Z' ∪ Z'' = univ) (h' : IsClosed Z') (h'' : IsClosed Z'')
    (hc : Z' ∩ Z'' = {c}) (H : HasConeNbhd univ c) : HasConeNbhd Z' c := by
  obtain ⟨V, -, hVcl, hVn, S, _, _, e, hcV, hec, hint⟩ := H
  have hVc : IsClosed V := relClosed_univ_iff.1 hVcl
  have ec : e.symm Cone.apex = ⟨c, hcV⟩ := e.symm_apply_eq.2 hec.symm
  have cZ' : c ∈ Z' := by
    have : c ∈ Z' ∩ Z'' := hc ▸ rfl
    exact this.1
  let φ : S → I → Z := fun s t => (e.symm (Cone.pt s t)).val
  have hφ : ∀ s, Continuous (φ s) := fun s => continuous_subtypeVal.comp
    (e.symm.continuous.comp (Cone.continuous_pt.comp (continuous_const.prodMk continuous_id)))
  have hφ1 : Continuous fun s => φ s 1 := continuous_subtypeVal.comp
    (e.symm.continuous.comp (Cone.continuous_pt.comp (continuous_id.prodMk continuous_const)))
  have φ_ne : ∀ s t, t ≠ 0 → φ s t ≠ c := by
    intro s t ht h
    have : e.symm (Cone.pt s t) = e.symm Cone.apex := by rw [ec]; exact Subtype.ext h
    exact ht (Cone.pt_eq_apex.1 (e.symm.injective this))
  have hdisj : Disjoint Z''ᶜ Z'ᶜ := disjoint_left.2 fun x h1 h2 => by
    have : x ∈ Z' ∪ Z'' := hZ ▸ mem_univ x
    rcases this with h | h
    · exact h2 h
    · exact h1 h
  -- the segments `{s} × ]0,1]` stay on one side
  have seg : ∀ s t, t ≠ 0 → (φ s t ∈ Z' ↔ φ s 1 ∈ Z') := by
    intro s t ht
    let γ : ℝ → Z := fun u => φ s (projIcc 0 1 zero_le_one u)
    have hγ : Continuous γ := (hφ s).comp continuous_projIcc
    have himg : γ '' Ioc 0 1 ⊆ Z''ᶜ ∪ Z'ᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      have hu0 : projIcc (0 : ℝ) 1 zero_le_one u ≠ 0 := by
        intro h0
        have := congrArg Subtype.val h0
        rw [projIcc_of_mem _ ⟨hu.1.le, hu.2⟩] at this
        exact hu.1.ne' this
      by_contra hcon
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hcon
      have : γ u ∈ Z' ∩ Z'' := ⟨hcon.2, hcon.1⟩
      rw [hc] at this
      exact φ_ne s _ hu0 this
    have ht' : (t : ℝ) ∈ Ioc 0 1 :=
      ⟨lt_of_le_of_ne t.property.1 fun h => ht (Subtype.ext h.symm), t.property.2⟩
    have hγt : γ t = φ s t := by simp only [γ, projIcc_val]
    have hγ1 : γ 1 = φ s 1 := by
      simp only [γ, projIcc_right]
      rfl
    rcases (isPreconnected_Ioc.image γ hγ.continuousOn).subset_or_subset h''.isOpen_compl
      h'.isOpen_compl hdisj himg with hs | hs
    · have a1 : γ t ∉ Z'' := hs ⟨t, ht', rfl⟩
      have a2 : γ 1 ∉ Z'' := hs ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
      rw [← hγt, ← hγ1]
      have b1 : γ t ∈ Z' ∪ Z'' := hZ ▸ mem_univ _
      have b2 : γ 1 ∈ Z' ∪ Z'' := hZ ▸ mem_univ _
      exact ⟨fun _ => b2.resolve_right a2, fun _ => b1.resolve_right a1⟩
    · have a1 : γ t ∉ Z' := hs ⟨t, ht', rfl⟩
      have a2 : γ 1 ∉ Z' := hs ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
      rw [← hγt, ← hγ1]
      exact ⟨fun h => absurd h a1, fun h => absurd h a2⟩
  let T : Set S := {s | φ s 1 ∈ Z'}
  have hT : IsClosed T := h'.preimage hφ1
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  let ι : Cone T → Cone S := Cone.map Subtype.val
  have hι : IsClosedEmbedding ι := Cone.isClosedEmbedding_map hT.isClosedEmbedding_subtypeVal
  let eι := hι.isEmbedding.toHomeomorph
  have hιe : ∀ y, ι (eι.symm y) = y.val := fun y => by
    rw [← hι.isEmbedding.toHomeomorph_apply_coe, Homeomorph.apply_symm_apply]
  have hzc : ∀ z : V, e z = Cone.apex → z = ⟨c, hcV⟩ := fun z h0 => by
    rw [← e.symm_apply_apply z, h0, ec]
  have memZ' : ∀ z : V, z.val ∈ Z' ↔ e z ∈ range ι := by
    intro z
    rcases Cone.cases (e z) with h0 | ⟨s, t, hst⟩
    · rw [h0, hzc z h0]
      exact ⟨fun _ => ⟨Cone.apex, rfl⟩, fun _ => cZ'⟩
    · by_cases ht : t = 0
      · have h0 : e z = Cone.apex := by rw [hst, ht, Cone.pt_zero]
        rw [h0, hzc z h0]
        exact ⟨fun _ => ⟨Cone.apex, rfl⟩, fun _ => cZ'⟩
      · have hzφ : z.val = φ s t := by
          change z.val = (e.symm (Cone.pt s t)).val
          rw [← hst, Homeomorph.symm_apply_apply]
        rw [hzφ, seg s t ht, hst]
        constructor
        · intro hs
          exact ⟨Cone.pt ⟨s, hs⟩ t, rfl⟩
        · rintro ⟨q, hq⟩
          rcases Cone.cases q with rfl | ⟨⟨s', hs'⟩, t', rfl⟩
          · exact absurd (Cone.pt_eq_apex.1 hq.symm) ht
          · rcases Cone.pt_eq_pt.1 hq with ⟨h1, -⟩ | ⟨-, h2⟩
            · exact h1 ▸ hs'
            · exact absurd h2 ht
  let h : ↥(V ∩ Z') ≃ₜ Cone T :=
    { toFun := fun z => eι.symm ⟨e ⟨z.val, z.property.1⟩, (memZ' _).1 z.property.2⟩
      invFun := fun p => ⟨(e.symm (ι p)).val, (e.symm (ι p)).property,
        (memZ' _).2 (by rw [Homeomorph.apply_symm_apply]; exact ⟨p, rfl⟩)⟩
      left_inv := by
        rintro ⟨z, hzV, hzZ⟩
        apply Subtype.ext
        change (e.symm (ι (eι.symm _))).val = z
        rw [hιe]
        simp only [Homeomorph.symm_apply_apply]
      right_inv := by
        intro p
        change eι.symm ⟨e ⟨(e.symm (ι p)).val, _⟩, _⟩ = p
        rw [eι.symm_apply_eq]
        apply Subtype.ext
        rw [hι.isEmbedding.toHomeomorph_apply_coe]
        simp only [Subtype.coe_eta, Homeomorph.apply_symm_apply]
      continuous_toFun := eι.symm.continuous.comp ((e.continuous.comp
        (continuous_subtypeVal.subtype_mk _)).subtype_mk _)
      continuous_invFun :=
        (continuous_subtypeVal.comp (e.symm.continuous.comp hι.continuous)).subtype_mk _ }
  have key : ∀ z (hz : z ∈ V ∩ Z'), h ⟨z, hz⟩ ∈ Cone.base ↔ e ⟨z, hz.1⟩ ∈ Cone.base :=
    fun z hz => by
      rw [← Cone.map_mem_base Subtype.val]
      change ι (eι.symm _) ∈ Cone.base ↔ _
      rw [hιe]
  rw [nhdsWithin_univ] at hVn
  obtain ⟨O, hO, hOi⟩ := hint
  refine ⟨V ∩ Z', inter_subset_right, ⟨V, hVc, fun z _ => ⟨fun h => ⟨h, ‹_›⟩, fun h => h.1⟩⟩,
    by rw [inter_comm]; exact inter_mem_nhdsWithin Z' hVn, T, inferInstance, inferInstance, h,
    ⟨hcV, cZ'⟩, ?_, O, hO, fun z hz => (hOi z (mem_univ z)).trans
      ⟨fun ⟨hzV, hb⟩ => ⟨⟨hzV, hz⟩, (key z ⟨hzV, hz⟩).not.2 hb⟩,
        fun ⟨hzV, hb⟩ => ⟨hzV.1, (key z hzV).not.1 hb⟩⟩⟩
  change eι.symm ⟨e ⟨c, hcV⟩, _⟩ = Cone.apex
  rw [eι.symm_apply_eq]
  apply Subtype.ext
  rw [hι.isEmbedding.toHomeomorph_apply_coe]
  exact hec

/-- **Lemme (page 6), corrected.** If `Z` is the union of two closed parts `Z'`, `Z''` with
`Z' ∩ Z'' = {c}`, then `c` has a conical neighbourhood in `Z` iff it has one in `Z'` and one in
`Z''`. The hypothesis `Z = Z' ∪ Z''` is not on the page (`lemmeP6Page_false`). -/
theorem lemme_p6 (hZ : Z' ∪ Z'' = univ) (h' : IsClosed Z') (h'' : IsClosed Z'')
    (hc : Z' ∩ Z'' = {c}) :
    HasConeNbhd univ c ↔ HasConeNbhd Z' c ∧ HasConeNbhd Z'' c :=
  ⟨fun H => ⟨hasConeNbhd_restrict hZ h' h'' hc H,
      hasConeNbhd_restrict ((union_comm _ _).trans hZ) h'' h' ((inter_comm _ _).trans hc) H⟩,
    fun ⟨H', H''⟩ => hasConeNbhd_glue hZ h' h'' hc H' H''⟩

/-- A point has a conical neighbourhood in itself: the cone on the empty space. -/
theorem hasConeNbhd_singleton (c : Z) : HasConeNbhd ({c} : Set Z) c := by
  let _ : Unique (Cone PEmpty.{u + 1}) :=
    { default := Cone.apex
      uniq := fun p => (Cone.cases p).resolve_right fun ⟨s, _, _⟩ => s.elim }
  let e : ↥({c} : Set Z) ≃ₜ Cone PEmpty.{u + 1} := Homeomorph.homeomorphOfUnique _ _
  refine ⟨{c}, subset_rfl, ⟨univ, isClosed_univ, fun x hx => ⟨fun _ => hx, fun _ => trivial⟩⟩,
    self_mem_nhdsWithin, PEmpty, inferInstance, inferInstance, e, rfl, Subsingleton.elim _ _,
    univ, isOpen_univ, fun x hx => ⟨fun _ => ⟨hx, ?_⟩, fun _ => trivial⟩⟩
  rw [Subsingleton.elim (e ⟨x, hx⟩) Cone.apex]
  exact Cone.apex_notMem_base

end Lemme6

/-- `0` has no conical neighbourhood in `ℚ`: a cone on a non-empty space contains a segment, and
the cone on the empty space is a point, which is not a neighbourhood of `0`. -/
theorem not_hasConeNbhd_rat : ¬ HasConeNbhd (univ : Set ℚ) 0 := by
  rintro ⟨V, -, -, hVn, S, _, _, e, hc, hec, -⟩
  rw [nhdsWithin_univ] at hVn
  have ec : e.symm Cone.apex = ⟨0, hc⟩ := e.symm_apply_eq.2 hec.symm
  by_cases hS : Nonempty S
  · obtain ⟨s⟩ := hS
    let γ : ℝ → ℚ := fun u => (e.symm (Cone.pt s (projIcc 0 1 zero_le_one u))).val
    have hγ : Continuous γ := continuous_subtypeVal.comp (e.symm.continuous.comp
      (Cone.continuous_pt.comp (continuous_const.prodMk
        (continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))))))
    have hsub := ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ hγ.continuousOn).subsingleton
    have h0 : γ 0 = 0 := by
      simp only [γ, projIcc_left]
      rw [show (⟨0, _⟩ : unitInterval) = 0 from rfl, Cone.pt_zero, ec]
    have h1 : γ 1 ≠ 0 := by
      intro h
      simp only [γ, projIcc_right] at h
      have : e.symm (Cone.pt s 1) = e.symm Cone.apex := by rw [ec]; exact Subtype.ext h
      exact one_ne_zero (congrArg Subtype.val (Cone.pt_eq_apex.1 (e.symm.injective this)))
    exact h1 ((hsub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩).trans h0)
  · rw [not_nonempty_iff] at hS
    have hV : V ⊆ {0} := fun z hz => by
      have h0 : e ⟨z, hz⟩ = Cone.apex :=
        (Cone.cases (e ⟨z, hz⟩)).resolve_right fun ⟨s, _, _⟩ => hS.elim s
      have := congrArg Subtype.val ((e.symm_apply_eq.2 h0.symm).symm.trans ec)
      exact this
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_of_superset hVn hV)
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
    have : (q : ℚ) ∈ Metric.ball (0 : ℚ) ε := by
      rw [Metric.mem_ball, Rat.dist_eq]
      simpa [abs_of_pos hq0] using hqε
    have hq := hball this
    rw [mem_singleton_iff] at hq
    rw [hq] at hq0
    simp at hq0

/-- **Lemme (page 6), as on the page**, without `Z = Z' ∪ Z''`. -/
@[montpellier "156-2, 6"]
def LemmeP6Page : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (Z' Z'' : Set Z) (c : Z), IsClosed Z' → IsClosed Z'' →
    Z' ∩ Z'' = {c} → (HasConeNbhd univ c ↔ HasConeNbhd Z' c ∧ HasConeNbhd Z'' c)

/-- **The Lemme of page 6 is false as written.** With `Z = ℚ` and `Z' = Z'' = {0}`, the point `0`
has a conical neighbourhood (a point) in `Z'` and in `Z''`, but none in `ℚ`. -/
theorem lemmeP6Page_false : ¬ LemmeP6Page := fun h =>
  not_hasConeNbhd_rat ((h ℚ {0} {0} 0 isClosed_singleton isClosed_singleton (inter_self _)).2
    ⟨hasConeNbhd_singleton 0, hasConeNbhd_singleton 0⟩)

/-! ### Locality of regular immersion (page 2, NB (1)) -/

section Locality

open unitInterval

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]

/-- The map of cones induced by `g : S × [0,1] → T × [0,1]` sending the bottom `S × {0}`
exactly into the bottom `T × {0}`. -/
def Cone.lift (g : S × I → T × I) (hg : ∀ x, (g x).2 = 0 ↔ x.2 = 0) : Cone S → Cone T :=
  Quot.map (Sum.map g id) fun x y h => by
    rcases h with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · rcases x with x | ⟨⟩
        · exact (hg x).2 h1
        · trivial
      · rcases y with y | ⟨⟩
        · exact (hg y).2 h2
        · trivial

omit [TopologicalSpace S] [TopologicalSpace T] in
theorem Cone.lift_pt {g : S × I → T × I} (hg : ∀ x, (g x).2 = 0 ↔ x.2 = 0) (s : S) (t : I) :
    Cone.lift g hg (Cone.pt s t) = Cone.pt (g (s, t)).1 (g (s, t)).2 := rfl

omit [TopologicalSpace S] [TopologicalSpace T] in
theorem Cone.lift_apex {g : S × I → T × I} (hg : ∀ x, (g x).2 = 0 ↔ x.2 = 0) :
    Cone.lift g hg Cone.apex = Cone.apex := rfl

/-- The map of cones induced by a closed embedding `S × [0,1] → T × [0,1]` that respects the
bottoms is a closed embedding (as `Cone.isClosedEmbedding_map`). -/
theorem Cone.isClosedEmbedding_lift {g : S × I → T × I} (hg : ∀ x, (g x).2 = 0 ↔ x.2 = 0)
    (hge : IsClosedEmbedding g) : IsClosedEmbedding (Cone.lift g hg) := by
  refine .of_continuous_injective_isClosedMap
    (continuous_quot_lift _ (continuous_quot_mk.comp (hge.continuous.sumMap continuous_id))) ?_ ?_
  · intro p q h
    rcases Cone.cases p with rfl | ⟨s, t, rfl⟩ <;> rcases Cone.cases q with rfl | ⟨s', t', rfl⟩
    · rfl
    · rw [Cone.lift_apex, Cone.lift_pt, eq_comm, Cone.pt_eq_apex, hg] at h
      rw [show t' = 0 from h, Cone.pt_zero]
    · rw [Cone.lift_apex, Cone.lift_pt, Cone.pt_eq_apex, hg] at h
      rw [show t = 0 from h, Cone.pt_zero]
    · rw [Cone.lift_pt, Cone.lift_pt, Cone.pt_eq_pt] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hge.injective (Prod.ext h1 h2)
        rw [Prod.mk.injEq] at this
        rw [this.1, this.2]
      · rw [show t = 0 from (hg _).1 h1, show t' = 0 from (hg _).1 h2, Cone.pt_zero, Cone.pt_zero]
  · intro K hK
    let J : (S × I) ⊕ Unit → (T × I) ⊕ Unit := Sum.map g id
    have hbot : ∀ y, coneBot T (J y) ↔ coneBot S y := by
      rintro (y | ⟨⟩)
      · exact hg y
      · exact Iff.rfl
    have hpre : Quot.mk (coneRel T) ⁻¹' (Cone.lift g hg '' K) =
        J '' (Quot.mk (coneRel S) ⁻¹' K) ∪ {x | coneBot T x ∧ Cone.apex ∈ K} := by
      ext x
      constructor
      · rintro ⟨k, hk, hkx⟩
        induction k using Quot.ind with
        | mk y =>
          have h' : coneRel T (J y) x := Cone.mk_eq_mk.1 hkx
          rcases h' with h' | ⟨h1, h2⟩
          · exact Or.inl ⟨y, hk, h'⟩
          · refine Or.inr ⟨h2, ?_⟩
            have : Quot.mk (coneRel S) y = Cone.apex := by
              unfold Cone.apex
              rw [Cone.mk_eq_mk]
              exact Or.inr ⟨(hbot y).1 h1, trivial⟩
            exact this ▸ hk
      · rintro (⟨y, hy, rfl⟩ | ⟨h1, h2⟩)
        · exact ⟨_, hy, rfl⟩
        · refine ⟨Cone.apex, h2, ?_⟩
          change Quot.mk _ (Sum.inr ()) = Quot.mk _ x
          rw [Cone.mk_eq_mk]
          exact Or.inr ⟨trivial, h1⟩
    refine isClosed_coinduced.2 ?_
    rw [hpre]
    have hJ : IsClosedMap J := by
      intro F hF
      rw [isClosed_sum_iff] at hF ⊢
      constructor
      · have : Sum.inl ⁻¹' (J '' F) = g '' (Sum.inl ⁻¹' F) := by
          ext x
          constructor
          · rintro ⟨y, hy, hyx⟩
            rcases y with y | y
            · exact ⟨y, hy, Sum.inl_injective hyx⟩
            · exact absurd hyx (by simp [J])
          · rintro ⟨y, hy, rfl⟩
            exact ⟨Sum.inl y, hy, rfl⟩
        rw [this]
        exact hge.isClosedMap _ hF.1
      · exact isClosed_discrete _
    refine (hJ _ (hK.preimage continuous_quot_mk)).union ?_
    by_cases hK0 : (Cone.apex : Cone S) ∈ K
    · simp only [hK0, and_true]
      rw [isClosed_sum_iff]
      refine ⟨?_, isClosed_discrete _⟩
      have : Sum.inl ⁻¹' {x : (T × I) ⊕ Unit | coneBot T x} = {p | p.2 = 0} := rfl
      rw [this]
      exact isClosed_eq continuous_snd continuous_const
    · simp only [hK0, and_false, ofPred_false, isClosed_empty]

/-- The multiplication by `t > 0` on `[0,1]`. -/
def mulI (t : I) (u : I) : I := ⟨t * u, mul_mem t.property u.property⟩

theorem mulI_eq_zero {t : I} (ht : (0 : ℝ) < t) (u : I) : mulI t u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h' : (t : ℝ) * u = 0 := congrArg Subtype.val h
    exact Subtype.ext ((mul_eq_zero.1 h').resolve_left ht.ne')
  · rintro rfl
    exact Subtype.ext (mul_zero (t : ℝ))

theorem isClosedEmbedding_mulI {t : I} (ht : (0 : ℝ) < t) : IsClosedEmbedding (mulI t) := by
  refine Continuous.isClosedEmbedding ?_ fun u v h => ?_
  · exact (continuous_const.mul continuous_subtypeVal).subtype_mk _
  · exact Subtype.ext (mul_left_cancel₀ ht.ne' (congrArg Subtype.val h))

/-- **The homothety `V → V_t = tV` (page 1)**: `(s, u) ↦ (s, t u)` on the cone. -/
def Cone.scale {t : I} (ht : (0 : ℝ) < t) : Cone S → Cone S :=
  Cone.lift (Prod.map id (mulI t)) fun x => mulI_eq_zero ht x.2

theorem Cone.isClosedEmbedding_scale {t : I} (ht : (0 : ℝ) < t) :
    IsClosedEmbedding (Cone.scale (S := S) ht) :=
  Cone.isClosedEmbedding_lift _ (IsClosedEmbedding.id.prodMap (isClosedEmbedding_mulI ht))

omit [TopologicalSpace S] in
theorem Cone.scale_mem_level {t : I} (ht : (0 : ℝ) < t) (p : Cone S) :
    Cone.scale ht p ∈ Cone.level t := by
  rcases Cone.cases p with rfl | ⟨s, u, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨s, mulI t u, ?_, rfl⟩
    exact mul_le_of_le_one_right t.property.1 u.property.2

/-- The image under `scale t` of the complement of the base, `{(s, u) | u < t}`, is open. -/
theorem Cone.isOpen_scale_compl_base {t : I} (ht : (0 : ℝ) < t) :
    IsOpen (Cone.scale (S := S) ht '' Cone.baseᶜ) := by
  have key : ∀ (s : S) (u : I), Cone.pt s u ∈ Cone.scale ht '' Cone.baseᶜ ↔ (u : ℝ) < t := by
    intro s u
    constructor
    · rintro ⟨p, hp, hpu⟩
      rcases Cone.cases p with rfl | ⟨s', u', rfl⟩
      · change Cone.apex = Cone.pt s u at hpu
        rw [eq_comm, Cone.pt_eq_apex] at hpu
        rw [hpu, Icc.coe_zero]
        exact ht
      · have hu' : u' ≠ 1 := fun h => hp (Cone.pt_mem_base.2 h)
        have hu'1 : (u' : ℝ) < 1 := lt_of_le_of_ne u'.property.2 fun h => hu' (Subtype.ext h)
        change Cone.pt s' (mulI t u') = Cone.pt s u at hpu
        rcases Cone.pt_eq_pt.1 hpu with ⟨-, h⟩ | ⟨-, h⟩
        · rw [← h]
          change (t : ℝ) * u' < t
          nlinarith
        · rw [h, Icc.coe_zero]
          exact ht
    · intro hu
      have h0 : (0 : ℝ) ≤ u / t := div_nonneg u.property.1 ht.le
      have h1 : (u : ℝ) / t < 1 := (div_lt_one ht).2 hu
      refine ⟨Cone.pt s ⟨u / t, h0, h1.le⟩, fun h => ?_, ?_⟩
      · exact h1.ne (congrArg Subtype.val (Cone.pt_mem_base.1 h))
      · change Cone.pt s (mulI t ⟨u / t, h0, h1.le⟩) = Cone.pt s u
        congr 1
        exact Subtype.ext (mul_div_cancel₀ _ ht.ne')
  have hap : (Cone.apex : Cone S) ∈ Cone.scale ht '' Cone.baseᶜ :=
    ⟨Cone.apex, Cone.apex_notMem_base, rfl⟩
  refine isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨?_, isOpen_discrete _⟩)
  have : Sum.inl ⁻¹' (Quot.mk (coneRel S) ⁻¹' (Cone.scale ht '' Cone.baseᶜ)) =
      {x : S × I | (x.2 : ℝ) < t} := by
    ext x
    exact key x.1 x.2
  rw [this]
  exact isOpen_lt (continuous_subtypeVal.comp continuous_snd) continuous_const

variable {Z Z' : Type u} [TopologicalSpace Z] [TopologicalSpace Z']

/-- **A conical neighbourhood in the whole space, as an embedding of a cone.** `c` has a conical
neighbourhood in `Z` iff some `φ : Cône(S) → Z`, `S` compact, is an embedding with closed image,
a neighbourhood of `c = φ(o)`, and sends the complement of the base onto an open part. -/
theorem hasConeNbhd_univ_iff {c : Z} :
    HasConeNbhd (univ : Set Z) c ↔ ∃ (S : Type u) (_ : TopologicalSpace S) (_ : CompactSpace S)
      (φ : Cone S → Z), IsEmbedding φ ∧ IsClosed (range φ) ∧ range φ ∈ 𝓝 c ∧
        φ Cone.apex = c ∧ IsOpen (φ '' Cone.baseᶜ) := by
  constructor
  · rintro ⟨V, -, hVc, hVn, S, _, _, h, hc, hca, hVo⟩
    have hsymm : h.symm Cone.apex = ⟨c, hc⟩ := h.symm_apply_eq.2 hca.symm
    have hrange : range (Subtype.val ∘ h.symm) = V := by
      rw [range_comp, h.symm.surjective.range_eq, image_univ, Subtype.range_coe]
    refine ⟨S, inferInstance, inferInstance, Subtype.val ∘ h.symm,
      IsEmbedding.subtypeVal.comp h.symm.isEmbedding, ?_, ?_, ?_, ?_⟩
    · rw [hrange]
      exact (relClosed_univ_iff).1 hVc
    · rw [hrange, ← nhdsWithin_univ]
      exact hVn
    · simp only [Function.comp_apply, hsymm]
    · convert relOpen_univ_iff.1 hVo using 1
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨(h.symm p).property, ?_⟩
        simpa using hp
      · rintro ⟨hz, hzb⟩
        exact ⟨h ⟨z, hz⟩, hzb, by simp⟩
  · rintro ⟨S, _, _, φ, hφ, hcl, hn, hφa, ho⟩
    let h := hφ.toHomeomorph.symm
    have hc : c ∈ range φ := ⟨Cone.apex, hφa⟩
    have hh : ∀ p, h ⟨φ p, mem_range_self p⟩ = p := fun p => by
      change hφ.toHomeomorph.symm _ = p
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext rfl
    refine ⟨range φ, subset_univ _, relClosed_of_isClosed hcl, by rwa [nhdsWithin_univ], S,
      inferInstance, inferInstance, h, hc, ?_, ?_⟩
    · have := hh Cone.apex
      simp only [hφa] at this
      exact this
    · refine (relOpen_of_isOpen ho).congr fun z _ => ?_
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨mem_range_self p, by rwa [hh]⟩
      · rintro ⟨⟨p, rfl⟩, hz⟩
        rw [hh] at hz
        exact ⟨p, hz, rfl⟩

/-- **Pushing a conical neighbourhood along an open embedding** `e : Z' → Z`, `Z` Hausdorff: the
image of a conical neighbourhood is compact, hence closed in `Z`. -/
theorem hasConeNbhd_map [T2Space Z] {e : Z' → Z} (he : IsOpenEmbedding e) {c : Z'}
    (h : HasConeNbhd (univ : Set Z') c) : HasConeNbhd (univ : Set Z) (e c) := by
  obtain ⟨S, _, _, φ, hφ, -, hn, hφa, ho⟩ := hasConeNbhd_univ_iff.1 h
  refine hasConeNbhd_univ_iff.2 ⟨S, inferInstance, inferInstance, e ∘ φ,
    he.isEmbedding.comp hφ, (isCompact_range (he.continuous.comp hφ.continuous)).isClosed, ?_,
    by rw [Function.comp_apply, hφa], ?_⟩
  · rw [range_comp]
    exact he.isOpenMap.image_mem_nhds hn
  · rw [image_comp]
    exact he.isOpenMap _ ho

/-- **Pulling a conical neighbourhood back along an open embedding** `e : Z' → Z`, keeping track
of the closedness in `Z`: the cone `ψ` found in `Z'` (`hasConeNbhd_of_map`) has an image closed in
`Z`, not only in `Z'`. -/
theorem hasConeNbhd_of_map_closed {e : Z' → Z} (he : IsOpenEmbedding e) {c : Z'}
    (h : HasConeNbhd (univ : Set Z) (e c)) : ∃ (S : Type u) (_ : TopologicalSpace S)
      (_ : CompactSpace S) (ψ : Cone S → Z'), IsEmbedding ψ ∧ IsClosed (range (e ∘ ψ)) ∧
        range ψ ∈ 𝓝 c ∧ ψ Cone.apex = c ∧ IsOpen (ψ '' Cone.baseᶜ) := by
  obtain ⟨S, _, _, φ, hφ, hcl, -, hφa, ho⟩ := hasConeNbhd_univ_iff.1 h
  have hO : φ ⁻¹' range e ∈ 𝓝 (Cone.apex : Cone S) :=
    (he.isOpen_range.preimage hφ.continuous).mem_nhds ⟨c, hφa.symm⟩
  obtain ⟨t, ht, hlev⟩ := Cone.exists_level_subset hO
  let t' : I := ⟨min t (1 / 2), le_min ht.le (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  have ht' : (0 : ℝ) < t' := lt_min ht (by norm_num)
  have ht'1 : (t' : ℝ) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let f : Cone S → Cone S := Cone.scale ht'
  have hf : IsClosedEmbedding f := Cone.isClosedEmbedding_scale ht'
  have hfe : ∀ p, φ (f p) ∈ range e := fun p => hlev (by
    rcases Cone.scale_mem_level ht' p with h | ⟨s, u, hu, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, u, hu.trans (min_le_left _ _), h⟩)
  have : Nonempty Z' := ⟨c⟩
  let ψ : Cone S → Z' := fun p => Function.invFun e (φ (f p))
  have heψ : e ∘ ψ = φ ∘ f := funext fun p => Function.invFun_eq (hfe p)
  have himg : ∀ s : Set (Cone S), ψ '' s = e ⁻¹' ((φ ∘ f) '' s) := fun s => by
    rw [← heψ, image_comp, preimage_image_eq _ he.injective]
  have hψa : ψ Cone.apex = c := he.injective (by
    rw [← Function.comp_apply (f := e), heψ, Function.comp_apply]
    exact hφa)
  have hφc : IsClosedEmbedding φ := ⟨hφ, hcl⟩
  -- the image of the open part `{u < t'}` of the cone
  have hopen : IsOpen ((φ ∘ f) '' Cone.baseᶜ) := by
    obtain ⟨G, hG, hGf⟩ := hφ.isInducing.isOpen_iff.1 (Cone.isOpen_scale_compl_base (S := S) ht')
    have hsub : f '' Cone.baseᶜ ⊆ Cone.baseᶜ := by
      rintro _ ⟨p, -, rfl⟩ hb
      obtain ⟨s, hs⟩ := hb
      have hm : f p ∈ Cone.level t' := Cone.scale_mem_level ht' p
      rw [← hs] at hm
      rcases hm with h | ⟨s', u, hu, h⟩
      · exact one_ne_zero (congrArg Subtype.val (Cone.pt_eq_apex.1 h))
      · rcases Cone.pt_eq_pt.1 h with ⟨-, h⟩ | ⟨h, -⟩
        · rw [← h, Icc.coe_one] at hu
          linarith
        · exact one_ne_zero h
    have heq : (φ ∘ f) '' Cone.baseᶜ = G ∩ φ '' Cone.baseᶜ := by
      rw [image_comp]
      ext z
      constructor
      · intro hz
        refine ⟨?_, image_mono hsub hz⟩
        obtain ⟨p, hp, rfl⟩ := hz
        rw [← hGf] at hp
        exact hp
      · rintro ⟨hzG, p, -, rfl⟩
        refine ⟨p, ?_, rfl⟩
        rw [← hGf]
        exact hzG
    rw [heq]
    exact hG.inter ho
  have hψo : IsOpen (ψ '' Cone.baseᶜ) := by
    rw [himg]
    exact hopen.preimage he.continuous
  refine ⟨S, inferInstance, inferInstance, ψ,
    (he.isEmbedding.of_comp_iff).1 (heψ ▸ hφ.comp hf.isEmbedding), ?_, ?_, hψa, hψo⟩
  · rw [heψ, ← image_univ]
    exact (hφc.comp hf).isClosedMap _ isClosed_univ
  · rw [← hψa]
    exact mem_of_superset (hψo.mem_nhds ⟨Cone.apex, Cone.apex_notMem_base, rfl⟩)
      (image_subset_range _ _)

/-- **Pulling a conical neighbourhood back along an open embedding** `e : Z' → Z`: a small level
`V_t` lies in the image of `e` (the `V_t` form a fundamental system, `Cone.exists_level_subset`),
and it is a conical neighbourhood, through the homothety `Cone.scale`. No separation is needed. -/
theorem hasConeNbhd_of_map {e : Z' → Z} (he : IsOpenEmbedding e) {c : Z'}
    (h : HasConeNbhd (univ : Set Z) (e c)) : HasConeNbhd (univ : Set Z') c := by
  obtain ⟨S, _, _, ψ, hψ, hcl, hn, hψa, hψo⟩ := hasConeNbhd_of_map_closed he h
  refine hasConeNbhd_univ_iff.2 ⟨S, inferInstance, inferInstance, ψ, hψ, ?_, hn, hψa, hψo⟩
  rw [← preimage_image_eq (range ψ) he.injective, ← range_comp]
  exact hcl.preimage he.continuous

end Locality

section LocalityContract

variable {α : Type u} [TopologicalSpace α] {X X' A : Set α}

omit [TopologicalSpace α] in
theorem Contract.mk_eq_mk {p q : X} :
    (Quot.mk _ p : Contract X A) = Quot.mk _ q ↔ p = q ∨ (p.val ∈ A ∧ q.val ∈ A) := by
  have he : Equivalence fun p q : X => p = q ∨ (p.val ∈ A ∧ q.val ∈ A) :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2, h.1⟩
      trans := by
        rintro x y z (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩ }
  exact ⟨fun h => he.eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-- `X'/A → X/A` for `X' ⊆ X` (page 1). -/
def Contract.incl (h : X' ⊆ X) : Contract X' A → Contract X A :=
  Quot.map (inclusion h) fun _ _ hpq => hpq.elim (fun e => Or.inl (congrArg _ e)) Or.inr

theorem Contract.continuous_incl (h : X' ⊆ X) : Continuous (Contract.incl (A := A) h) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (continuous_inclusion h))

omit [TopologicalSpace α] in
theorem Contract.incl_injective (h : X' ⊆ X) :
    Function.Injective (Contract.incl (A := A) h) := by
  intro p q hpq
  induction p using Quot.ind with
  | mk p =>
  induction q using Quot.ind with
  | mk q =>
  rcases Contract.mk_eq_mk.1 hpq with e | e
  · rw [inclusion_injective h e]
  · exact Contract.mk_eq_mk.2 (Or.inr e)

/-- **`X'/A` is an open subspace of `X/A`** when `X'` is open in `X` and contains `A` (page 1:
« `X'/A ↪ X/A` identifie `X'/A` à un sous-espace », here for `X'` open). -/
theorem Contract.isOpenEmbedding_incl (h : X' ⊆ X) (hA : A ⊆ X') (hO : RelOpen X X') :
    IsOpenEmbedding (Contract.incl (A := A) h) := by
  refine .of_continuous_injective_isOpenMap (Contract.continuous_incl h)
    (Contract.incl_injective h) fun W hW => ?_
  have hinc : IsOpenEmbedding (inclusion h) := by
    refine ⟨IsEmbedding.inclusion h, ?_⟩
    rw [range_inclusion]
    obtain ⟨O, hOo, hOX⟩ := hO
    have : {x : X | x.val ∈ X'} = Subtype.val ⁻¹' O := by
      ext x
      exact (hOX x x.property).symm
    rw [this]
    exact hOo.preimage continuous_subtypeVal
  have hpre : Quot.mk _ ⁻¹' (Contract.incl (A := A) h '' W) =
      inclusion h '' (Quot.mk _ ⁻¹' W) := by
    ext x
    constructor
    · rintro ⟨w, hw, hwx⟩
      induction w using Quot.ind with
      | mk y =>
      rcases Contract.mk_eq_mk.1 hwx with e | ⟨hy, hx⟩
      · exact ⟨y, hw, e⟩
      · refine ⟨⟨x.val, hA hx⟩, ?_, rfl⟩
        have e : (Quot.mk _ (⟨x.val, hA hx⟩ : X') : Contract X' A) = Quot.mk _ y :=
          Contract.mk_eq_mk.2 (Or.inr ⟨hx, hy⟩)
        change Quot.mk _ _ ∈ W
        rw [e]
        exact hw
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, rfl⟩
  exact isOpen_coinduced.2 (hpre ▸ hinc.isOpenMap _ hW)

/-- Regular immersion passes from `X` to an open part `X' ⊇ A` of `X` (page 2, NB (1), one
direction, for `X'` open in `X`); no separation is needed. -/
theorem regImm_of_relOpen (h : X' ⊆ X) (hA : A ⊆ X') (hO : RelOpen X X') (hR : RegImm X A) :
    RegImm X' A := by
  obtain ⟨a, ha, hc⟩ := hR
  exact ⟨⟨a.val, hA ha⟩, ha, hasConeNbhd_of_map (Contract.isOpenEmbedding_incl h hA hO) hc⟩

/-- **Regular immersion passes from `X` to any `Y ⊆ X` containing a part `O ⊇ A` open in `X`**
(page 2, NB (1), for `Y` between an open neighbourhood of `A` and `X`); no separation is needed:
the small conical neighbourhood found in `O/A` (`hasConeNbhd_of_map_closed`) is closed in `X/A`,
hence in `Y/A`. -/
theorem regImm_of_relOpen_subset {Y O : Set α} (hYX : Y ⊆ X) (hO : RelOpen X O) (hAO : A ⊆ O)
    (hOY : O ⊆ Y) (hR : RegImm X A) : RegImm Y A := by
  obtain ⟨a, ha, hc⟩ := hR
  have hOX : O ⊆ X := hOY.trans hYX
  have he1 := Contract.isOpenEmbedding_incl (A := A) hOX hAO hO
  have hO' : RelOpen Y O := by
    obtain ⟨U, hU, hUO⟩ := hO
    exact ⟨U, hU, fun x hx => hUO x (hYX hx)⟩
  have he2 := Contract.isOpenEmbedding_incl (A := A) hOY hAO hO'
  obtain ⟨S, _, _, ψ, hψ, hcl, hn, hψa, ho⟩ :=
    hasConeNbhd_of_map_closed he1 (c := Quot.mk _ ⟨a.val, hAO ha⟩) hc
  have hrange : range (Contract.incl hOY ∘ ψ) =
      Contract.incl hYX ⁻¹' range (Contract.incl hOX ∘ ψ) := by
    ext z
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      change Contract.incl hOX (ψ c) = Contract.incl hYX (Contract.incl hOY (ψ c))
      obtain ⟨o, ho'⟩ := Quot.exists_rep (ψ c)
      rw [← ho']
      rfl
    · rintro ⟨c, hc⟩
      induction z using Quot.ind with
      | mk y =>
      obtain ⟨o, ho'⟩ := Quot.exists_rep (ψ c)
      change Contract.incl hOX (ψ c) = Quot.mk _ ⟨y.val, hYX y.property⟩ at hc
      rw [← ho'] at hc
      have hyO : y.val ∈ O := by
        rcases Contract.mk_eq_mk.1 hc with h | ⟨-, h⟩
        · rw [← congrArg Subtype.val h]
          exact o.property
        · exact hAO h
      have he : (Quot.mk _ o : Contract O A) = Quot.mk _ ⟨y.val, hyO⟩ := he1.injective hc
      refine ⟨c, ?_⟩
      change Contract.incl hOY (ψ c) = Quot.mk _ y
      rw [← ho', he]
      rfl
  refine ⟨⟨a.val, hOY (hAO ha)⟩, ha, hasConeNbhd_univ_iff.2 ⟨S, inferInstance, inferInstance,
    Contract.incl hOY ∘ ψ, he2.isEmbedding.comp hψ, ?_, ?_, by rw [Function.comp_apply, hψa]; rfl,
    ?_⟩⟩
  · rw [hrange]
    exact hcl.preimage (Contract.continuous_incl hYX)
  · rw [range_comp]
    exact he2.isOpenMap.image_mem_nhds hn
  · rw [image_comp]
    exact he2.isOpenMap _ ho

/-- Regular immersion passes from an open part `X' ⊇ A` of `X` to `X` (page 2, NB (1), the other
direction, for `X'` open in `X`), when `X/A` is Hausdorff: the conical neighbourhood found in
`X'/A` is compact, hence closed in `X/A`. -/
theorem regImm_of_relOpen' [T2Space (Contract X A)] (h : X' ⊆ X) (hA : A ⊆ X')
    (hO : RelOpen X X') (hR : RegImm X' A) : RegImm X A := by
  obtain ⟨a, ha, hc⟩ := hR
  exact ⟨inclusion h a, ha, hasConeNbhd_map (Contract.isOpenEmbedding_incl h hA hO) hc⟩

/-- **The locality of regular immersion (page 2, NB (1)).** For a neighbourhood `X'` of `A` in
`X`, `A` is regularly immersed in `X` iff it is in `X'`, when `X/A` is Hausdorff. The page states
no separation hypothesis; it is used once, to see that a conical neighbourhood in `X'/A` stays
closed in `X/A` (from `X` to an open `X'` none is needed, `regImm_of_relOpen`). Some separation is
needed for the statement as given, for arbitrary spaces: without it the passage from `X'` to `X`
fails (`regImm_local_fails_sierpinski`, the Sierpiński space, `A` open); the page's setting is not
settled (a sketch, not formalised, with `A` not open: a segment whose end `1 = A` is doubled by
a point `p`, where `A` is regularly immersed in `X' = ]1/2, 1]` but every closed neighbourhood of
`1` in `X` contains `p`; there `X` is not separated). For `X'` not open, `X'/A` is reached
through the open `X' ∩ O`. -/
@[montpellier "156-2, 2"]
theorem regImm_local [T2Space (Contract X A)] (h : X' ⊆ X) (hA : A ⊆ X')
    (hN : ∃ O, IsOpen O ∧ A ⊆ O ∧ X ∩ O ⊆ X') : RegImm X A ↔ RegImm X' A := by
  obtain ⟨O, hO, hAO, hOX'⟩ := hN
  have hAX : A ⊆ X := hA.trans h
  have h1 : X ∩ O ⊆ X := inter_subset_left
  have hA1 : A ⊆ X ∩ O := fun x hx => ⟨hAX hx, hAO hx⟩
  have hr : RelOpen X (X ∩ O) := ⟨O, hO, fun x hx => ⟨fun hxO => ⟨hx, hxO⟩, fun hxO => hxO.2⟩⟩
  have hr' : RelOpen X' (X ∩ O) :=
    ⟨O, hO, fun x hx => ⟨fun hxO => ⟨h hx, hxO⟩, fun hxO => hxO.2⟩⟩
  have : T2Space (Contract X' A) :=
    T2Space.of_injective_continuous (Contract.incl_injective h) (Contract.continuous_incl h)
  exact ⟨fun hR => regImm_of_relOpen' hOX' hA1 hr' (regImm_of_relOpen h1 hA1 hr hR),
    fun hR => regImm_of_relOpen' h1 hA1 hr (regImm_of_relOpen hOX' hA1 hr' hR)⟩


end LocalityContract

section Lieux

variable {α : Type u} [TopologicalSpace α]

variable {X A B C D E : Set α}

/-- **Lieu (pages 4 and 6)**: a lieu in the sense of page 4 with the condition of page 6,
« `C ∈ {A, B}` or `C` regularly immersed in `X` » (our transcription; the second reads
« regularly immersed in `U` »). -/
def IsLieuReg (X A B C : Set α) : Prop := IsLieu X A B C ∧ (C = A ∨ C = B ∨ RegImm X C)

/-! ### Lieux of `F_{A,D}` -/

theorem IsLieuInt.ne_left (hF : FailleABC X A B) (hC : IsLieuInt X A B C) : C ≠ A := by
  rintro rfl
  obtain ⟨a, ha⟩ := hF.nonempty_left
  exact (hC.side_left_sub (hC.split.subset_left ha)).2 ha

theorem IsLieuInt.ne_right (hF : FailleABC X A B) (hC : IsLieuInt X A B C) : C ≠ B :=
  hC.symm.ne_left hF.symm

/-- **The lieux of `F_{A,D}` that are lieux of `F`.** For `C`, `D` lieux of `F` distinct from the
ends, `C` is a lieu of `F_{A,D}` distinct from its ends iff `C ⊆ U_{A,D}` and
`U_{A,C} ⊆ U_{A,D}`. -/
theorem lieuInt_xSide_iff (hF : FailleABC X A B) (hC : IsLieuInt X A B C)
    (hD : IsLieuInt X A B D) :
    IsLieuInt (xSide X D A) A D C ↔ C ⊆ side X D A ∧ side X C A ⊆ side X D A := by
  have hY := hD.xSide_eq
  constructor
  · rintro ⟨hCY, -, WA, WD, hw⟩
    have hDW : ∀ x ∈ D, x ∈ WD := fun x hx => hw.subset_right hx
    have hWAD : ∀ x ∈ WA, x ∉ D := fun x hx hxD => hw.disj.ne_of_mem hx (hDW x hxD) rfl
    have hWAs : WA ⊆ side X D A := fun x hx => by
      have h1 := (hw.left_sub hx).1
      rw [hY] at h1
      exact h1.resolve_right (hWAD x hx)
    refine ⟨fun x hx => ?_, fun x hx => hWAs (hx.2 WA ?_ ?_ hw.subset_left)⟩
    · have h1 := hCY hx
      rw [hY] at h1
      exact h1.resolve_right fun h => (hw.symm.left_sub (hDW x h)).2 hx
    · obtain ⟨O1, hO1, h1⟩ := hw.relOpen_left
      obtain ⟨O2, hO2, h2⟩ := hD.relOpen_side_left
      refine ⟨O1 ∩ O2, hO1.inter hO2, fun y hy => ⟨fun ⟨hy1, hy2⟩ => ?_, fun hyW => ?_⟩⟩
      · have hys : y ∈ side X D A := (h2 y hy.1).1 hy2
        exact (h1 y ⟨by rw [hY]; exact Or.inl hys, hy.2⟩).1 hy1
      · exact ⟨(h1 y (hw.left_sub hyW)).2 hyW, (h2 y hy.1).2 (hWAs hyW)⟩
    · obtain ⟨K1, hK1, k1⟩ := hw.relClosed_left
      obtain ⟨K2, hK2, k2⟩ := hD.relClosed_xSide
      refine ⟨K1 ∩ K2, hK1.inter hK2, fun y hy => ⟨fun ⟨hy1, hy2⟩ => ?_, fun hyW => ?_⟩⟩
      · exact (k1 y ⟨(k2 y hy.1).1 hy2, hy.2⟩).1 hy1
      · exact ⟨(k1 y (hw.left_sub hyW)).2 hyW, (k2 y hy.1).2 (hw.left_sub hyW).1⟩
  · rintro ⟨hCs, hss⟩
    have hsC := hC.split
    have hCY : C ⊆ xSide X D A := fun x hx => by rw [hY]; exact Or.inl (hCs hx)
    have hDsB : ∀ x ∈ D, x ∈ side X C B := fun x hx => by
      rcases hC.mem_cases (hD.1 hx) with h | h | h
      · exact absurd hx (hD.side_left_sub (hCs h)).2
      · exact absurd hx (hD.side_left_sub (hss h)).2
      · exact h
    have hsBD : side X D B ⊆ side X C B := fun x hx => by
      rcases hC.mem_cases (hD.side_right_sub hx).1 with h | h | h
      · exact absurd hx fun h' => hD.disj_sides (hCs h) h'
      · exact absurd hx fun h' => hD.disj_sides (hss h) h'
      · exact h
    refine ⟨hCY, hC.2.1.mono hD.xSide_sub, side X C A, side X C B ∩ xSide X D A,
      ⟨?_, ?_, ?_, ?_, hsC.subset_left, fun x hx => ⟨hDsB x hx, by rw [hY]; exact Or.inr hx⟩,
        hsC.conn_left, ?_⟩⟩
    · ext x
      constructor
      · rintro (hx | ⟨hx1, hx2⟩)
        · exact ⟨by rw [hY]; exact Or.inl (hss hx), (hC.side_left_sub hx).2⟩
        · exact ⟨hx2, (hC.side_right_sub hx1).2⟩
      · rintro ⟨hx1, hx2⟩
        rcases hC.mem_cases (hD.xSide_sub hx1) with h | h | h
        · exact absurd h hx2
        · exact Or.inl h
        · exact Or.inr ⟨h, hx1⟩
    · exact disjoint_left.2 fun x h1 h2 => hC.disj_sides h1 h2.1
    · exact hsC.relOpen_left.mono (sdiff_subset_sdiff_left hD.xSide_sub)
    · exact (hsC.relOpen_right.mono (sdiff_subset_sdiff_left hD.xSide_sub)).congr fun x hx =>
        ⟨fun h => ⟨h, hx.1⟩, fun h => h.1⟩
    · refine ⟨hD.nonempty hF, fun P hPo hPc hDP => ?_⟩
      obtain ⟨O1, hO1, h1⟩ := hPo
      obtain ⟨O2, hO2, h2⟩ := hD.relOpen_side_right
      obtain ⟨K1, hK1, k1⟩ := hPc
      obtain ⟨K2, hK2, k2⟩ := hD.symm.relClosed_xSide
      have hsub := hsC.conn_right.2 (P ∪ side X D B)
        ⟨O1 ∪ O2, hO1.union hO2, fun y hy => by
          have yX := (hC.side_right_sub hy).1
          rw [mem_union, mem_union, h2 y yX]
          by_cases hyY : y ∈ xSide X D A
          · rw [h1 y ⟨hy, hyY⟩]
          · have : y ∈ side X D B := by
              by_contra h'
              exact hyY ((hD.xSide_eq_compl yX).2 h')
            tauto⟩
        ⟨K1 ∪ K2, hK1.union hK2, fun y hy => by
          have yX := (hC.side_right_sub hy).1
          rw [mem_union, mem_union, k2 y yX, hD.symm.xSide_eq_compl yX]
          by_cases hyA : y ∈ side X D A
          · have hyY : y ∈ xSide X D A := by rw [hY]; exact Or.inl hyA
            rw [k1 y ⟨hy, hyY⟩]
            have : y ∉ side X D B := fun h' => hD.disj_sides hyA h'
            tauto
          · rcases hD.mem_cases yX with h | h | h
            · have := hDP h
              tauto
            · exact absurd h hyA
            · tauto⟩
        (fun x hx => Or.inr (hD.symm.split.subset_left hx))
      intro x hx
      rcases hsub hx.1 with h | h
      · exact h
      · exact absurd h ((hD.xSide_eq_compl (hD.xSide_sub hx.2)).1 hx.2)

/-! ### Lemme of page 7 -/

theorem lieu_xSide_iff (hF : FailleABC X A B) (hC : IsLieuInt X A B C) (hD : IsLieuInt X A B D)
    (hCD : C ≠ D) :
    IsLieu (xSide X D A) A D C ↔ C ⊆ side X D A ∧ side X C A ⊆ side X D A := by
  rw [← lieuInt_xSide_iff hF hC hD]
  exact ⟨fun h => (h.resolve_left (hC.ne_left hF)).resolve_left hCD, fun h => Or.inr (Or.inr h)⟩

theorem swap_aux (hC : IsLieuInt X A B C) (hD : IsLieuInt X A B D)
    (h1 : D ⊆ side X C B) (h2 : side X D B ⊆ side X C B) :
    C ⊆ side X D A ∧ side X C A ⊆ side X D A := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases hD.mem_cases (hC.1 hx) with h | h | h
    · exact absurd hx (hC.side_right_sub (h1 h)).2
    · exact h
    · exact absurd hx (hC.side_right_sub (h2 h)).2
  · rcases hD.mem_cases (hC.side_left_sub hx).1 with h | h | h
    · exact absurd (h1 h) fun h' => hC.disj_sides hx h'
    · exact h
    · exact absurd (h2 h) fun h' => hC.disj_sides hx h'

/-- **Lemme (page 7).** For `C ≠ D` lieux of `F` distinct from the ends, `D` is a lieu of
`F_{B,C}` iff `C` is a lieu of `F_{A,D}`; and, exchanging `A` and `B`, `D` is a lieu of `F_{A,C}`
iff `C` is a lieu of `F_{B,D}`. -/
@[montpellier "156-2, 7"]
theorem lemme_p7 (hF : FailleABC X A B) (hC : IsLieuInt X A B C) (hD : IsLieuInt X A B D)
    (hCD : C ≠ D) :
    (IsLieu (xSide X C B) B C D ↔ IsLieu (xSide X D A) A D C) ∧
      (IsLieu (xSide X C A) A C D ↔ IsLieu (xSide X D B) B D C) := by
  have key : ∀ {A B : Set α}, FailleABC X A B → IsLieuInt X A B C → IsLieuInt X A B D →
      (IsLieu (xSide X C B) B C D ↔ IsLieu (xSide X D A) A D C) := by
    intro A B hF hC hD
    rw [lieu_xSide_iff hF.symm hD.symm hC.symm hCD.symm, lieu_xSide_iff hF hC hD hCD]
    exact ⟨fun ⟨h1, h2⟩ => swap_aux hC hD h1 h2,
      fun ⟨h1, h2⟩ => swap_aux hD.symm hC.symm h1 h2⟩
  exact ⟨key hF hC hD, key hF.symm hC.symm hD.symm⟩

/-- **Page 7, as on the page**: every lieu of a component faille `F_{A,D}` is a lieu of `F`. -/
@[montpellier "156-2, 7"]
def LieuComposantePage (X A B : Set α) : Prop :=
  ∀ D, IsLieuInt X A B D → ∀ C, IsLieu (xSide X D A) A D C → IsLieu X A B C

/-! ### The order of page 8 -/

open Classical in
/-- `𝓕_C` (page 8), for the faille oriented from `A` to `B`: the lieux of `F_{A,C}` if `C` is
not an end, `{A}` if `C = A`, and all the lieux if `C = B` (the second transcription; ours
cannot read this value). -/
@[montpellier "156-2, 8"]
noncomputable def lieuxF (X A B D : Set α) : Set (Set α) :=
  if D = A then {A} else if D = B then {C | IsLieu X A B C} else {C | IsLieu (xSide X D A) A D C}

/-- `C ≤ D` (page 8): `C ∈ 𝓕_D`, the second of his two definitions. -/
def LieuLe (X A B C D : Set α) : Prop := C ∈ lieuxF X A B D

theorem not_isLieuInt_right (hF : FailleABC X A B) (hD : IsLieuInt X A B D) :
    ¬ IsLieuInt (xSide X D A) A D B := by
  rintro ⟨hBY, -⟩
  obtain ⟨b, hb⟩ := hF.nonempty_right
  have := hBY hb
  rw [hD.xSide_eq_compl (hF.subset_right hb)] at this
  exact this (hD.split.subset_right hb)

/-- The order of page 8 on the lieux of `F`, made explicit. -/
theorem lieuLe_iff (hF : FailleABC X A B) (hC : IsLieu X A B C) (hD : IsLieu X A B D) :
    LieuLe X A B C D ↔ C = A ∨ D = B ∨ C = D ∨ (IsLieuInt X A B C ∧ IsLieuInt X A B D ∧
      C ⊆ side X D A ∧ side X C A ⊆ side X D A) := by
  unfold LieuLe lieuxF
  rcases hD with rfl | rfl | hD'
  · rw [ite_eq_left rfl, mem_singleton_iff]
    refine ⟨Or.inl, ?_⟩
    rintro (h | h | h | ⟨-, h, -⟩)
    · exact h
    · exact absurd h hF.ne
    · exact h
    · exact absurd rfl (h.ne_left hF)
  · rw [ite_eq_right hF.ne.symm, ite_eq_left rfl]
    exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hC⟩
  · rw [ite_eq_right (hD'.ne_left hF), ite_eq_right (hD'.ne_right hF), mem_ofPred_eq]
    unfold IsLieu
    rcases hC with rfl | rfl | hC'
    · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    · refine ⟨?_, ?_⟩
      · rintro (h | h | h)
        · exact absurd h hF.ne.symm
        · exact absurd h.symm (hD'.ne_right hF)
        · exact absurd h (not_isLieuInt_right hF hD')
      · rintro (h | h | h | ⟨h, -⟩)
        · exact absurd h hF.ne.symm
        · exact absurd h (hD'.ne_right hF)
        · exact absurd h.symm (hD'.ne_right hF)
        · exact absurd rfl (h.ne_right hF)
    · rw [lieuInt_xSide_iff hF hC' hD']
      refine ⟨?_, ?_⟩
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨hC', hD', h⟩))
      · rintro (h | h | h | ⟨-, -, h⟩)
        · exact Or.inl h
        · exact absurd h (hD'.ne_right hF)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

theorem lieuLe_refl (hF : FailleABC X A B) (hC : IsLieu X A B C) : LieuLe X A B C C :=
  (lieuLe_iff hF hC hC).2 (Or.inr (Or.inr (Or.inl rfl)))

theorem lieuLe_antisymm (hF : FailleABC X A B) (hC : IsLieu X A B C) (hD : IsLieu X A B D)
    (h1 : LieuLe X A B C D) (h2 : LieuLe X A B D C) : C = D := by
  rw [lieuLe_iff hF hC hD] at h1
  rw [lieuLe_iff hF hD hC] at h2
  rcases h1 with h1 | h1 | h1 | ⟨hC', hD', h1, h1'⟩
  · rcases h2 with h2 | h2 | h2 | ⟨-, h2, -⟩
    · exact h1.trans h2.symm
    · exact absurd (h1.symm.trans h2) hF.ne
    · exact h2.symm
    · exact absurd h1 (h2.ne_left hF)
  · rcases h2 with h2 | h2 | h2 | ⟨h2, -⟩
    · exact absurd (h2.symm.trans h1) hF.ne
    · exact h2.trans h1.symm
    · exact h2.symm
    · exact absurd h1 (h2.ne_right hF)
  · exact h1
  · rcases h2 with h2 | h2 | h2 | ⟨-, -, h2, -⟩
    · exact absurd h2 (hD'.ne_left hF)
    · exact absurd h2 (hC'.ne_right hF)
    · exact h2.symm
    · exfalso
      obtain ⟨d, hd⟩ := hD'.nonempty hF
      exact (hD'.side_left_sub (h1' (h2 hd))).2 hd

theorem lieuLe_trans (hF : FailleABC X A B) (hC : IsLieu X A B C) (hD : IsLieu X A B D)
    (hE : IsLieu X A B E) (h1 : LieuLe X A B C D) (h2 : LieuLe X A B D E) : LieuLe X A B C E := by
  rw [lieuLe_iff hF hC hD] at h1
  rw [lieuLe_iff hF hD hE] at h2
  rw [lieuLe_iff hF hC hE]
  rcases h1 with h1 | rfl | rfl | ⟨hC', hD', h1, h1'⟩
  · exact Or.inl h1
  · rcases h2 with h2 | h2 | rfl | ⟨h2, -⟩
    · exact absurd h2.symm hF.ne
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inl rfl)
    · exact absurd rfl (h2.ne_right hF)
  · exact h2
  · rcases h2 with h2 | h2 | rfl | ⟨-, hE', h2, h2'⟩
    · exact absurd h2 (hD'.ne_left hF)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr ⟨hC', hD', h1, h1'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hC', hE', h1.trans h2', h1'.trans h2'⟩))

/-- **Page 8, as on the page**: `C ≤ D` iff `𝓕_C ⊆ 𝓕_D`, « which simply means » `C ∈ 𝓕_D`. -/
@[montpellier "156-2, 8"]
def OrdreP8Page (X A B : Set α) : Prop :=
  ∀ C D, IsLieu X A B C → IsLieu X A B D → (lieuxF X A B C ⊆ lieuxF X A B D ↔ LieuLe X A B C D)

/-- **The order of page 8 through the sets `𝓕`.** For lieux `C`, `D` of `F`, `C ≤ D` iff the
lieux of `F` in `𝓕_C` are in `𝓕_D`: the first definition of page 8 holds once `𝓕` is cut down to
lieux of `F` (for `𝓕` itself it fails, `ordreP8Page_false`). -/
theorem lieuLe_iff_subset (hF : FailleABC X A B) (hC : IsLieu X A B C) (hD : IsLieu X A B D) :
    LieuLe X A B C D ↔
      lieuxF X A B C ∩ {E | IsLieu X A B E} ⊆ lieuxF X A B D ∩ {E | IsLieu X A B E} :=
  ⟨fun h _ ⟨hE1, hE2⟩ => ⟨lieuLe_trans hF hE2 hC hD hE1 h, hE2⟩,
    fun h => (h ⟨lieuLe_refl hF hC, hC⟩).1⟩

open Classical in
/-- « Disjoints » (page 8): distinct when one is an end; otherwise distinct and `D` a lieu of
`F_{A,C}` or of `F_{B,C}`. -/
def LieuxDisj (X A B C D : Set α) : Prop :=
  if C = A ∨ C = B ∨ D = A ∨ D = B then C ≠ D
  else C ≠ D ∧ (IsLieu (xSide X C A) A C D ∨ IsLieu (xSide X C B) B C D)

/-! ### Proposition of page 9 -/

/-- **The ends of the lieux, page 9 a)**: `A` is the least lieu, `B` the greatest, and they are
distinct. -/
theorem prop_p9_a (hF : FailleABC X A B) :
    IsLieu X A B A ∧ IsLieu X A B B ∧ A ≠ B ∧
      ∀ C, IsLieu X A B C → LieuLe X A B A C ∧ LieuLe X A B C B := by
  have hA : IsLieu X A B A := Or.inl rfl
  have hB : IsLieu X A B B := Or.inr (Or.inl rfl)
  exact ⟨hA, hB, hF.ne, fun C hC =>
    ⟨(lieuLe_iff hF hA hC).2 (Or.inl rfl), (lieuLe_iff hF hC hB).2 (Or.inr (Or.inl rfl))⟩⟩

/-- **NB (1) of page 9.** Two lieux are disjoint iff `x < y` or `y < x`. -/
@[montpellier "156-2, 9"]
theorem nb1_p9 (hF : FailleABC X A B) (hC : IsLieu X A B C) (hD : IsLieu X A B D) :
    LieuxDisj X A B C D ↔ C ≠ D ∧ (LieuLe X A B C D ∨ LieuLe X A B D C) := by
  unfold LieuxDisj
  by_cases hend : C = A ∨ C = B ∨ D = A ∨ D = B
  · rw [ite_eq_left hend]
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    rcases hend with rfl | rfl | rfl | rfl
    · exact Or.inl ((lieuLe_iff hF hC hD).2 (Or.inl rfl))
    · exact Or.inr ((lieuLe_iff hF hD hC).2 (Or.inr (Or.inl rfl)))
    · exact Or.inr ((lieuLe_iff hF hD hC).2 (Or.inl rfl))
    · exact Or.inl ((lieuLe_iff hF hC hD).2 (Or.inr (Or.inl rfl)))
  · rw [ite_eq_right hend]
    have hC' : IsLieuInt X A B C := (hC.resolve_left fun h => hend (Or.inl h)).resolve_left
      fun h => hend (Or.inr (Or.inl h))
    have hD' : IsLieuInt X A B D := (hD.resolve_left fun h => hend (Or.inr (Or.inr (Or.inl h))))
      |>.resolve_left fun h => hend (Or.inr (Or.inr (Or.inr h)))
    have e1 : LieuLe X A B D C ↔ IsLieu (xSide X C A) A C D := by
      unfold LieuLe lieuxF
      rw [ite_eq_right (hC'.ne_left hF), ite_eq_right (hC'.ne_right hF), mem_ofPred_eq]
    have e2 : LieuLe X A B C D ↔ IsLieu (xSide X D A) A D C := by
      unfold LieuLe lieuxF
      rw [ite_eq_right (hD'.ne_left hF), ite_eq_right (hD'.ne_right hF), mem_ofPred_eq]
    refine ⟨fun ⟨hne, h⟩ => ⟨hne, ?_⟩, fun ⟨hne, h⟩ => ⟨hne, ?_⟩⟩
    · rcases h with h | h
      · exact Or.inr (e1.2 h)
      · exact Or.inl (e2.2 ((lemme_p7 hF hC' hD' hne).1.1 h))
    · rcases h with h | h
      · exact Or.inr ((lemme_p7 hF hC' hD' hne).1.2 (e2.1 h))
      · exact Or.inl (e1.1 h)

open Classical in
/-- `𝓕_D` (page 8) for the lieux of page 6. -/
noncomputable def lieuxFReg (X A B D : Set α) : Set (Set α) :=
  if D = A then {A} else if D = B then {C | IsLieuReg X A B C}
  else {C | IsLieuReg (xSide X D A) A D C}

/-- `C ≤ D` (page 8) for the lieux of page 6. -/
def LieuLeReg (X A B C D : Set α) : Prop := C ∈ lieuxFReg X A B D

/-- **Proposition (page 9), the conclusion for one faille.** The lieux of an oriented faille,
ordered by `≤`, form an ordered set (reflexive, antisymmetric, transitive) with a) distinct least
and greatest elements, b) for `x ≠ β` the elements `> x` filtering downwards, b') for `x ≠ α` the
elements `< x` filtering upwards, c) density. « Filtrant » includes non-emptiness, automatic here
(`β > x`). The statement with its hypothesis is `PropP9`. -/
@[montpellier "156-2, 9"]
def PropP9Page (X A B : Set α) : Prop :=
  let L := {C | IsLieuReg X A B C}
  let le := LieuLeReg X A B
  let lt := fun C D => le C D ∧ C ≠ D
  ((∀ C ∈ L, le C C) ∧ (∀ C ∈ L, ∀ D ∈ L, le C D → le D C → C = D) ∧
    (∀ C ∈ L, ∀ D ∈ L, ∀ E ∈ L, le C D → le D E → le C E)) ∧
  (A ∈ L ∧ B ∈ L ∧ A ≠ B ∧ ∀ C ∈ L, le A C ∧ le C B) ∧
  (∀ x ∈ L, x ≠ B → ∀ y ∈ L, ∀ z ∈ L, lt x y → lt x z → ∃ w ∈ L, lt x w ∧ le w y ∧ le w z) ∧
  (∀ x ∈ L, x ≠ A → ∀ y ∈ L, ∀ z ∈ L, lt y x → lt z x → ∃ w ∈ L, lt w x ∧ le y w ∧ le z w) ∧
  (∀ x ∈ L, ∀ y ∈ L, lt x y → ∃ z ∈ L, lt x z ∧ lt z y)

variable (α) in
/-- **Proposition (page 9), as on the page, with its hypothesis**: for every faille `(X, {A, B})`
oriented from `A` to `B`, its lieux (page 6) form an ordered set satisfying a), b), b′), c)
(`PropP9Page`). The order axioms and a) are `prop_p9_refl_antisymm_a` except transitivity, which
is proved for the lieux of page 4 (`lieuLe_trans`) and of page 6 (`prop_p9_order_a`). b) and b′)
fail: for the lieux of page 4 `not_filtrantP9b_box`; for this statement `propP9_false` (the frame
with a tail, a finite graph). c) fails as well (`propP9Page_cross_false`, a cross); b) and b′)
hold at the ends (`filtrantP9b_left_reg`, `filtrantP9b'_right_reg`). -/
@[montpellier "156-2, 9"]
def PropP9 : Prop := ∀ X A B : Set α, Faille X A B → PropP9Page X A B

theorem lieuLeReg_lieuLe (h : LieuLeReg X A B C D) : LieuLe X A B C D := by
  unfold LieuLeReg lieuxFReg at h
  unfold LieuLe lieuxF
  split_ifs at h ⊢ with h1 h2
  · exact h
  · exact h.1
  · exact h.1

/-- **Page 9, the part proved**: `≤` is reflexive and antisymmetric on the lieux of page 6, and a)
holds. Transitivity is proved for the lieux of page 4 (`lieuLe_trans`) and of page 6
(`lieuLeReg_trans`, `prop_p9_order_a`). -/
@[montpellier "156-2, 9"]
theorem prop_p9_refl_antisymm_a (hF : Faille X A B) :
    (∀ C, IsLieuReg X A B C → LieuLeReg X A B C C) ∧
    (∀ C D, IsLieuReg X A B C → IsLieuReg X A B D → LieuLeReg X A B C D →
      LieuLeReg X A B D C → C = D) ∧
    (IsLieuReg X A B A ∧ IsLieuReg X A B B ∧ A ≠ B ∧
      ∀ C, IsLieuReg X A B C → LieuLeReg X A B A C ∧ LieuLeReg X A B C B) := by
  have hne := hF.ne
  refine ⟨fun C hC => ?_, fun C D hC hD h1 h2 => lieuLe_antisymm hF.toFailleABC hC.1 hD.1
    (lieuLeReg_lieuLe h1) (lieuLeReg_lieuLe h2), ⟨Or.inl rfl, Or.inl rfl⟩,
    ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩, hne, fun C hC => ⟨?_, ?_⟩⟩
  · unfold LieuLeReg lieuxFReg
    split_ifs with h1 h2
    · exact h1
    · exact hC
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
  · unfold LieuLeReg lieuxFReg
    split_ifs with h1 h2
    · exact rfl
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
  · unfold LieuLeReg lieuxFReg
    rw [ite_eq_right hne.symm, ite_eq_left rfl]
    exact hC

/-! ### The lieux of page 6 in the component failles (page 2, NB (1)) -/

/-- A part `C ⊆ U_{A,D}` regularly immersed in `X` is regularly immersed in `X_{A,D}`, which
contains the open neighbourhood `U_{A,D}` of `C` in `X` (downward locality,
`regImm_of_relOpen_subset`; no separation hypothesis). -/
theorem IsLieuInt.regImm_xSide (hD : IsLieuInt X A B D) (hC : C ⊆ side X D A)
    (hR : RegImm X C) : RegImm (xSide X D A) C := by
  have hs : side X D A ⊆ xSide X D A := by
    rw [hD.xSide_eq]
    exact subset_union_left
  exact regImm_of_relOpen_subset hD.xSide_sub hD.relOpen_side_left hC hs hR

/-- For lieux `C ≠ D` of `F` distinct from the ends, `C` regularly immersed in `X`, `C` is a lieu
of `F_{A,D}` in the sense of page 6 iff it is one in the sense of page 4. -/
theorem isLieuReg_xSide_iff (hF : FailleABC X A B) (hC : IsLieuInt X A B C)
    (hD : IsLieuInt X A B D) (hCD : C ≠ D) (hR : RegImm X C) :
    IsLieuReg (xSide X D A) A D C ↔ IsLieu (xSide X D A) A D C :=
  ⟨fun h => h.1, fun h =>
    ⟨h, Or.inr (Or.inr (hD.regImm_xSide ((lieu_xSide_iff hF hC hD hCD).1 h).1 hR))⟩⟩

/-- **Lemme (page 7) for the lieux of page 6.** For `C ≠ D` lieux of page 6 of `F` distinct from
the ends, `D` is a lieu of `F_{B,C}` iff `C` is a lieu of `F_{A,D}`, and the same with `A`, `B`
exchanged, all in the sense of page 6. No separation hypothesis: the regular immersion of `C`
in `X_{A,D}` comes down from `X` (`regImm_of_relOpen_subset`). -/
@[montpellier "156-2, 7"]
theorem lemme_p7_reg (hF : FailleABC X A B) (hC : IsLieuInt X A B C) (hD : IsLieuInt X A B D)
    (hCD : C ≠ D) (hRC : RegImm X C) (hRD : RegImm X D) :
    (IsLieuReg (xSide X C B) B C D ↔ IsLieuReg (xSide X D A) A D C) ∧
      (IsLieuReg (xSide X C A) A C D ↔ IsLieuReg (xSide X D B) B D C) := by
  rw [isLieuReg_xSide_iff hF.symm hD.symm hC.symm hCD.symm hRD,
    isLieuReg_xSide_iff hF hC hD hCD hRC, isLieuReg_xSide_iff hF hD hC hCD.symm hRD,
    isLieuReg_xSide_iff hF.symm hC.symm hD.symm hCD hRC]
  exact lemme_p7 hF hC hD hCD

/-- On the lieux of page 6, the order of page 8 is that of the lieux of page 4. -/
theorem lieuLeReg_iff (hF : FailleABC X A B) (hC : IsLieuReg X A B C) (hD : IsLieuReg X A B D) :
    LieuLeReg X A B C D ↔ LieuLe X A B C D := by
  refine ⟨lieuLeReg_lieuLe, fun h => ?_⟩
  unfold LieuLe lieuxF at h
  unfold LieuLeReg lieuxFReg
  split_ifs at h ⊢ with h1 h2
  · exact h
  · exact hC
  · refine ⟨h, ?_⟩
    have hD' : IsLieuInt X A B D := (hD.1.resolve_left h1).resolve_left h2
    have hCB : C ≠ B := by
      rintro rfl
      rcases h with h | h | h
      · exact hF.ne h.symm
      · exact h2 h.symm
      · exact not_isLieuInt_right hF hD' h
    by_cases hCA : C = A
    · exact Or.inl hCA
    by_cases hCD : C = D
    · exact Or.inr (Or.inl hCD)
    have hC' : IsLieuInt X A B C := (hC.1.resolve_left hCA).resolve_left hCB
    have hR : RegImm X C := (hC.2.resolve_left hCA).resolve_left hCB
    exact Or.inr (Or.inr (hD'.regImm_xSide ((lieu_xSide_iff hF hC' hD' hCD).1 h).1 hR))

/-- **Transitivity of `≤` on the lieux of page 6.** -/
theorem lieuLeReg_trans (hF : FailleABC X A B) (hC : IsLieuReg X A B C)
    (hD : IsLieuReg X A B D) (hE : IsLieuReg X A B E)
    (h1 : LieuLeReg X A B C D) (h2 : LieuLeReg X A B D E) : LieuLeReg X A B C E :=
  (lieuLeReg_iff hF hC hE).2
    (lieuLe_trans hF hC.1 hD.1 hE.1 (lieuLeReg_lieuLe h1) (lieuLeReg_lieuLe h2))

/-- **Page 9, the order and a)**: for a faille, `≤` is an order on the lieux of page 6 and a)
holds — the first two parts of `PropP9Page`. No separation hypothesis. -/
@[montpellier "156-2, 9"]
theorem prop_p9_order_a (hF : Faille X A B) :
    let L := {C | IsLieuReg X A B C}
    let le := LieuLeReg X A B
    ((∀ C ∈ L, le C C) ∧ (∀ C ∈ L, ∀ D ∈ L, le C D → le D C → C = D) ∧
      (∀ C ∈ L, ∀ D ∈ L, ∀ E ∈ L, le C D → le D E → le C E)) ∧
    (A ∈ L ∧ B ∈ L ∧ A ≠ B ∧ ∀ C ∈ L, le A C ∧ le C B) := by
  obtain ⟨hrefl, hanti, ha⟩ := prop_p9_refl_antisymm_a hF
  refine ⟨⟨hrefl, fun C hC D hD => hanti C D hC hD, fun C hC D hD E hE h1 h2 => ?_⟩, ha⟩
  exact lieuLeReg_trans hF.toFailleABC hC hD hE h1 h2

end Lieux

section Example

variable {α : Type u} [TopologicalSpace α]

/-- No lieu decomposition exists when `X ∖ C` has a non-empty part, open and closed in it, that
misses both ends. -/
theorem not_split_of_piece {X A B C Q : Set α} (hQo : RelOpen (X \ C) Q)
    (hQc : RelClosed (X \ C) Q) (hQA : Disjoint Q A) (hQB : Disjoint Q B) {x : α}
    (hx : x ∈ X \ C) (hxQ : x ∈ Q) : ¬ ∃ UA UB, IsSplit X A B C UA UB := by
  rintro ⟨UA, UB, hs⟩
  rw [← hs.union_eq] at hx
  rcases hx with hx | hx
  · exact hs.conn_left.eq_empty (hQo.mono hs.left_sub) (hQc.mono hs.left_sub) hQA x hx hxQ
  · exact hs.conn_right.eq_empty (hQo.mono hs.symm.left_sub) (hQc.mono hs.symm.left_sub) hQB x
      hx hxQ

theorem not_relOpen_singleton {X : Set α} {x : α} (hx : x ∈ X) (hcl : x ∈ closure (X \ {x})) :
    ¬ RelOpen X {x} := by
  rintro ⟨O, hO, h⟩
  obtain ⟨y, hyO, hyX, hyx⟩ := mem_closure_iff.1 hcl O hO ((h x hx).2 rfl)
  exact hyx ((h y hyX).1 hyO)

end Example

section Tee

/-- The space of the counterexample of pages 7–8: the segment `[0,5] × {0}` with a branch
`{1} × [0,2]` (a « T »). -/
abbrev teeX : Set (ℝ × ℝ) := Icc 0 5 ×ˢ {0} ∪ {1} ×ˢ Icc 0 2

/-- The origin `A = {(0,0)}`. -/
abbrev teeA : Set (ℝ × ℝ) := {(0, 0)}

/-- The end `B = {(5,0)}`. -/
abbrev teeB : Set (ℝ × ℝ) := {(5, 0)}

/-- The lieu `D = {(1,2), (3,0)}`: the tip of the branch and a point of the segment. -/
abbrev teeD : Set (ℝ × ℝ) := {(1, 2), (3, 0)}

/-- The lieu `E = {(4,0)}`. -/
abbrev teeE : Set (ℝ × ℝ) := {(4, 0)}

/-- `C = {(2,0), (1,1)}`: a lieu of `F_{A,D}` that is not a lieu of `F`. -/
abbrev teeC : Set (ℝ × ℝ) := {(2, 0), (1, 1)}

/-- The side of `A` for `D`. -/
abbrev teeUAD : Set (ℝ × ℝ) := (teeX \ teeD) ∩ {p | p.1 < 3}

/-- The side of `B` for `D`. -/
abbrev teeUBD : Set (ℝ × ℝ) := (teeX \ teeD) ∩ {p | 3 < p.1}

/-- The side of `A` for `E`. -/
abbrev teeUAE : Set (ℝ × ℝ) := (teeX \ teeE) ∩ {p | p.1 < 4}

/-- The side of `B` for `E`. -/
abbrev teeUBE : Set (ℝ × ℝ) := (teeX \ teeE) ∩ {p | 4 < p.1}

theorem tee_fst {x y a b : ℝ} (e : (x, y) = (a, b)) : x = a := congrArg Prod.fst e

theorem tee_snd {x y a b : ℝ} (e : (x, y) = (a, b)) : y = b := congrArg Prod.snd e

theorem tee_conn {J K : Set ℝ} (hJ : IsPreconnected J) (hK : IsPreconnected K) (h1 : (1 : ℝ) ∈ J)
    (h0 : (0 : ℝ) ∈ K) : IsPreconnected (J ×ˢ {(0 : ℝ)} ∪ {(1 : ℝ)} ×ˢ K) :=
  (hJ.prod isPreconnected_singleton).union (1, 0) (mk_mem_prod h1 rfl) (mk_mem_prod rfl h0)
    (isPreconnected_singleton.prod hK)

theorem connMod_of_piece {α : Type u} [TopologicalSpace α] {Y B Y₁ : Set α} (hB : B.Nonempty)
    (hY : Y ⊆ Y₁) (h₁ : Y₁ ⊆ Y) (c₁ : IsPreconnected Y₁) (m₁ : (Y₁ ∩ B).Nonempty) :
    ConnMod Y B :=
  connMod_of_pieces hB (hY.trans subset_union_left) h₁ h₁ c₁ c₁ m₁ m₁

theorem tee_faille : FailleABC teeX teeA teeB := by
  have hA : ((0 : ℝ), (0 : ℝ)) ∈ teeX := Or.inl ⟨⟨le_rfl, by norm_num⟩, rfl⟩
  have hB : ((5 : ℝ), (0 : ℝ)) ∈ teeX := Or.inl ⟨⟨by norm_num, le_rfl⟩, rfl⟩
  refine ⟨singleton_subset_iff.2 hA, singleton_subset_iff.2 hB,
    ⟨relClosed_of_isClosed isClosed_singleton, relClosed_of_isClosed isClosed_singleton,
      not_relOpen_singleton hA ?_, not_relOpen_singleton hB ?_⟩,
    disjoint_singleton.2 fun e => by norm_num [Prod.ext_iff] at e, ⟨?_, ?_⟩⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hm : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
    refine ⟨(min (ε / 2) 1, 0), ⟨Or.inl ⟨⟨hm.le, by linarith [min_le_right (ε / 2) 1]⟩, rfl⟩,
      fun e => hm.ne' (tee_fst e)⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, zero_sub, abs_neg,
      abs_of_pos hm, max_eq_left hm.le]
    linarith [min_le_left (ε / 2) 1]
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hm : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
    refine ⟨(5 - min (ε / 2) 1, 0), ⟨Or.inl ⟨⟨by linarith [min_le_right (ε / 2) 1],
      by linarith⟩, rfl⟩, fun e => by linarith [tee_fst e]⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_sub_cancel,
      abs_of_pos hm, max_eq_left hm.le]
    linarith [min_le_left (ε / 2) 1]
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ioc 0 5 ×ˢ {0} ∪ {1} ×ˢ Icc 0 2)
      ?_ ?_ (tee_conn isPreconnected_Ioc isPreconnected_Icc ⟨by norm_num, by norm_num⟩
        ⟨le_rfl, by norm_num⟩) ⟨(5, 0), Or.inl ⟨⟨by norm_num, le_rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨x, y⟩ ⟨⟨⟨h1, h2⟩, hy⟩ | ⟨hx, h1, h2⟩, hA⟩
      · exact Or.inl ⟨⟨lt_of_le_of_ne h1 fun e => hA (Prod.ext e.symm hy), h2⟩, hy⟩
      · exact Or.inr ⟨hx, h1, h2⟩
    · rintro ⟨x, y⟩ (⟨⟨h1, h2⟩, hy⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨Or.inl ⟨⟨h1.le, h2⟩, hy⟩, fun e => h1.ne' (tee_fst e)⟩
      · exact ⟨Or.inr ⟨hx, h1, h2⟩, fun e => by linarith [tee_fst e, show x = 1 from hx]⟩
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ico 0 5 ×ˢ {0} ∪ {1} ×ˢ Icc 0 2)
      ?_ ?_ (tee_conn isPreconnected_Ico isPreconnected_Icc ⟨by norm_num, by norm_num⟩
        ⟨le_rfl, by norm_num⟩) ⟨(0, 0), Or.inl ⟨⟨le_rfl, by norm_num⟩, rfl⟩, rfl⟩
    · rintro ⟨x, y⟩ ⟨⟨⟨h1, h2⟩, hy⟩ | ⟨hx, h1, h2⟩, hB⟩
      · exact Or.inl ⟨⟨h1, lt_of_le_of_ne h2 fun e => hB (Prod.ext e hy)⟩, hy⟩
      · exact Or.inr ⟨hx, h1, h2⟩
    · rintro ⟨x, y⟩ (⟨⟨h1, h2⟩, hy⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨Or.inl ⟨⟨h1, h2.le⟩, hy⟩, fun e => h2.ne (tee_fst e)⟩
      · exact ⟨Or.inr ⟨hx, h1, h2⟩, fun e => by linarith [tee_fst e, show x = 1 from hx]⟩

theorem tee_split_D : IsSplit teeX teeA teeB teeD teeUAD teeUBD := by
  refine ⟨?_, disjoint_left.2 fun p h1 h2 =>
      lt_asymm (show p.1 < 3 from h1.2) (show 3 < p.1 from h2.2),
    ⟨{p | p.1 < 3}, isOpen_lt continuous_fst continuous_const,
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩,
    ⟨{p | 3 < p.1}, isOpen_lt continuous_const continuous_fst,
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩, ?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · rintro ⟨h, hD⟩
      rcases lt_trichotomy x 3 with h3 | h3 | h3
      · exact Or.inl ⟨⟨h, hD⟩, h3⟩
      · exfalso
        rcases h with ⟨-, hy⟩ | ⟨hx, -⟩
        · exact hD (Or.inr (Prod.ext h3 hy))
        · linarith [show x = 1 from hx]
      · exact Or.inr ⟨⟨h, hD⟩, h3⟩
  · rintro p rfl
    refine ⟨⟨Or.inl ⟨⟨le_rfl, by norm_num⟩, rfl⟩, ?_⟩, show (0 : ℝ) < 3 by norm_num⟩
    rintro (e | e) <;> norm_num [Prod.ext_iff] at e
  · rintro p rfl
    refine ⟨⟨Or.inl ⟨⟨by norm_num, le_rfl⟩, rfl⟩, ?_⟩, show (3 : ℝ) < 5 by norm_num⟩
    rintro (e | e) <;> norm_num [Prod.ext_iff] at e
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ico 0 3 ×ˢ {0} ∪ {1} ×ˢ Ico 0 2)
      ?_ ?_ (tee_conn isPreconnected_Ico isPreconnected_Ico ⟨by norm_num, by norm_num⟩
        ⟨le_rfl, by norm_num⟩) ⟨(0, 0), Or.inl ⟨⟨le_rfl, by norm_num⟩, rfl⟩, rfl⟩
    · rintro ⟨x, y⟩ ⟨⟨⟨⟨h1, -⟩, hy⟩ | ⟨hx, h1, h2⟩, hD⟩, h3⟩
      · exact Or.inl ⟨⟨h1, h3⟩, hy⟩
      · exact Or.inr ⟨hx, h1, lt_of_le_of_ne h2 fun e => hD (Or.inl (Prod.ext hx e))⟩
    · rintro ⟨x, y⟩ (⟨⟨h1, h2⟩, hy⟩ | ⟨hx, h1, h2⟩)
      · refine ⟨⟨Or.inl ⟨⟨h1, by linarith⟩, hy⟩, ?_⟩, h2⟩
        rintro (e | e)
        · linarith [tee_snd e, show y = 0 from hy]
        · linarith [tee_fst e]
      · refine ⟨⟨Or.inr ⟨hx, h1, h2.le⟩, ?_⟩, show x < 3 by linarith [show x = 1 from hx]⟩
        rintro (e | e)
        · linarith [tee_snd e]
        · linarith [tee_fst e, show x = 1 from hx]
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ioc 3 5 ×ˢ {0})
      ?_ ?_ (isPreconnected_Ioc.prod isPreconnected_singleton)
      ⟨(5, 0), ⟨⟨by norm_num, le_rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨x, y⟩ ⟨⟨⟨⟨-, h2⟩, hy⟩ | ⟨hx, -⟩, -⟩, h3⟩
      · exact ⟨⟨h3, h2⟩, hy⟩
      · exfalso
        linarith [show x = 1 from hx, show 3 < x from h3]
    · rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, hy⟩
      refine ⟨⟨Or.inl ⟨⟨by linarith, h2⟩, hy⟩, ?_⟩, h1⟩
      rintro (e | e)
      · linarith [tee_snd e, show y = 0 from hy]
      · linarith [tee_fst e]

theorem tee_D_lieu : IsLieuInt teeX teeA teeB teeD :=
  ⟨by
    rintro p (rfl | rfl)
    · exact Or.inr ⟨rfl, by norm_num, le_rfl⟩
    · exact Or.inl ⟨⟨by norm_num, by norm_num⟩, rfl⟩,
    relClosed_of_isClosed (toFinite _).isClosed, _, _, tee_split_D⟩

theorem tee_split_E : IsSplit teeX teeA teeB teeE teeUAE teeUBE := by
  refine ⟨?_, disjoint_left.2 fun p h1 h2 =>
      lt_asymm (show p.1 < 4 from h1.2) (show 4 < p.1 from h2.2),
    ⟨{p | p.1 < 4}, isOpen_lt continuous_fst continuous_const,
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩,
    ⟨{p | 4 < p.1}, isOpen_lt continuous_const continuous_fst,
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩, ?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · rintro ⟨h, hE⟩
      rcases lt_trichotomy x 4 with h4 | h4 | h4
      · exact Or.inl ⟨⟨h, hE⟩, h4⟩
      · exfalso
        rcases h with ⟨-, hy⟩ | ⟨hx, -⟩
        · exact hE (Prod.ext h4 hy)
        · linarith [show x = 1 from hx]
      · exact Or.inr ⟨⟨h, hE⟩, h4⟩
  · rintro p rfl
    exact ⟨⟨Or.inl ⟨⟨le_rfl, by norm_num⟩, rfl⟩, fun e => by norm_num [Prod.ext_iff] at e⟩,
      show (0 : ℝ) < 4 by norm_num⟩
  · rintro p rfl
    exact ⟨⟨Or.inl ⟨⟨by norm_num, le_rfl⟩, rfl⟩, fun e => by norm_num [Prod.ext_iff] at e⟩,
      show (4 : ℝ) < 5 by norm_num⟩
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ico 0 4 ×ˢ {0} ∪ {1} ×ˢ Icc 0 2)
      ?_ ?_ (tee_conn isPreconnected_Ico isPreconnected_Icc ⟨by norm_num, by norm_num⟩
        ⟨le_rfl, by norm_num⟩) ⟨(0, 0), Or.inl ⟨⟨le_rfl, by norm_num⟩, rfl⟩, rfl⟩
    · rintro ⟨x, y⟩ ⟨⟨⟨⟨h1, -⟩, hy⟩ | ⟨hx, h1, h2⟩, -⟩, h4⟩
      · exact Or.inl ⟨⟨h1, h4⟩, hy⟩
      · exact Or.inr ⟨hx, h1, h2⟩
    · rintro ⟨x, y⟩ (⟨⟨h1, h2⟩, hy⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨⟨Or.inl ⟨⟨h1, by linarith⟩, hy⟩, fun e => by linarith [tee_fst e]⟩, h2⟩
      · exact ⟨⟨Or.inr ⟨hx, h1, h2⟩, fun e => by linarith [tee_fst e, show x = 1 from hx]⟩,
          show x < 4 by linarith [show x = 1 from hx]⟩
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ioc 4 5 ×ˢ {0})
      ?_ ?_ (isPreconnected_Ioc.prod isPreconnected_singleton)
      ⟨(5, 0), ⟨⟨by norm_num, le_rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨x, y⟩ ⟨⟨⟨⟨-, h2⟩, hy⟩ | ⟨hx, -⟩, -⟩, h4⟩
      · exact ⟨⟨h4, h2⟩, hy⟩
      · exfalso
        linarith [show x = 1 from hx, show 4 < x from h4]
    · rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, hy⟩
      exact ⟨⟨Or.inl ⟨⟨by linarith, h2⟩, hy⟩, fun e => by linarith [tee_fst e]⟩, h1⟩

theorem tee_E_lieu : IsLieuInt teeX teeA teeB teeE :=
  ⟨by
    rintro p rfl
    exact Or.inl ⟨⟨by norm_num, by norm_num⟩, rfl⟩,
    relClosed_of_isClosed isClosed_singleton, _, _, tee_split_E⟩

theorem tee_xSide_D : xSide teeX teeD teeA = teeUAD ∪ teeD := by
  rw [tee_D_lieu.xSide_eq, tee_split_D.side_eq_left]

theorem tee_xSide_E : xSide teeX teeE teeA = teeUAE ∪ teeE := by
  rw [tee_E_lieu.xSide_eq, tee_split_E.side_eq_left]

/-- `C` is a lieu of `F_{A,D}`: `X_{A,D} ∖ C` is the side `[0,2) × {0} ∪ {1} × [0,1)` of `A` and
the side `(2,3] × {0} ⊔ {1} × (1,2]` of `D`, connected once `D` is contracted. -/
theorem tee_C_lieu_D : IsLieuInt (xSide teeX teeD teeA) teeA teeD teeC := by
  rw [tee_xSide_D]
  refine ⟨?_, relClosed_of_isClosed (toFinite _).isClosed,
    ((teeUAD ∪ teeD) \ teeC) ∩ {p | p.1 < 2 ∧ p.2 < 1},
    ((teeUAD ∪ teeD) \ teeC) ∩ {p | 2 < p.1 ∨ 1 < p.2}, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro p (rfl | rfl)
    · refine Or.inl ⟨⟨Or.inl ⟨⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩, show (2 : ℝ) < 3 by norm_num⟩
      rintro (e | e) <;> norm_num [Prod.ext_iff] at e
    · refine Or.inl ⟨⟨Or.inr ⟨rfl, by norm_num, by norm_num⟩, ?_⟩, show (1 : ℝ) < 3 by norm_num⟩
      rintro (e | e) <;> norm_num [Prod.ext_iff] at e
  · ext ⟨x, y⟩
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · rintro ⟨h, hC⟩
      by_cases hw : x < 2 ∧ y < 1
      · exact Or.inl ⟨⟨h, hC⟩, hw⟩
      · refine Or.inr ⟨⟨h, hC⟩, ?_⟩
        rcases h with ⟨⟨⟨⟨-, -⟩, hy⟩ | ⟨hx, h1, -⟩, -⟩, -⟩ | (e | e)
        · left
          rcases lt_or_ge x 2 with hx2 | hx2
          · exact absurd ⟨hx2, by linarith [show y = 0 from hy]⟩ hw
          · exact lt_of_le_of_ne hx2 fun e => hC (Or.inl (Prod.ext e.symm hy))
        · right
          rcases lt_or_ge y 1 with hy1 | hy1
          · exact absurd ⟨by linarith [show x = 1 from hx], hy1⟩ hw
          · exact lt_of_le_of_ne hy1 fun e => hC (Or.inr (Prod.ext hx e.symm))
        · right
          linarith [tee_snd e]
        · left
          linarith [tee_fst e]
  · exact disjoint_left.2 fun p h1 h2 => by
      rcases h2.2 with h | h
      · linarith [h1.2.1]
      · linarith [h1.2.2]
  · exact ⟨{p | p.1 < 2} ∩ {p | p.2 < 1},
      (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const),
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩
  · exact ⟨{p | 2 < p.1} ∪ {p | 1 < p.2},
      (isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_const continuous_snd),
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩
  · rintro p rfl
    refine ⟨⟨Or.inl ⟨⟨Or.inl ⟨⟨le_rfl, by norm_num⟩, rfl⟩, ?_⟩, show (0 : ℝ) < 3 by norm_num⟩,
      ?_⟩, show (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 by norm_num⟩
    · rintro (e | e) <;> norm_num [Prod.ext_iff] at e
    · rintro (e | e) <;> norm_num [Prod.ext_iff] at e
  · rintro p (rfl | rfl)
    · refine ⟨⟨Or.inr (Or.inl rfl), ?_⟩, Or.inr (show (1 : ℝ) < 2 by norm_num)⟩
      rintro (e | e) <;> norm_num [Prod.ext_iff] at e
    · refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, Or.inl (show (2 : ℝ) < 3 by norm_num)⟩
      rintro (e | e) <;> norm_num [Prod.ext_iff] at e
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ico 0 2 ×ˢ {0} ∪ {1} ×ˢ Ico 0 1)
      ?_ ?_ (tee_conn isPreconnected_Ico isPreconnected_Ico ⟨by norm_num, by norm_num⟩
        ⟨le_rfl, by norm_num⟩) ⟨(0, 0), Or.inl ⟨⟨le_rfl, by norm_num⟩, rfl⟩, rfl⟩
    · rintro ⟨x, y⟩ ⟨⟨h, -⟩, h1, h2⟩
      rcases h with ⟨⟨⟨⟨a1, -⟩, hy⟩ | ⟨hx, a1, -⟩, -⟩, -⟩ | (e | e)
      · exact Or.inl ⟨⟨a1, h1⟩, hy⟩
      · exact Or.inr ⟨hx, a1, h2⟩
      · linarith [tee_snd e]
      · linarith [tee_fst e]
    · rintro ⟨x, y⟩ (⟨⟨a1, a2⟩, hy⟩ | ⟨hx, a1, a2⟩)
      · have hy' : y = 0 := hy
        refine ⟨⟨Or.inl ⟨⟨Or.inl ⟨⟨a1, by linarith⟩, hy⟩, ?_⟩, show x < 3 by linarith⟩, ?_⟩,
          a2, by linarith⟩
        · rintro (e | e)
          · linarith [tee_snd e]
          · linarith [tee_fst e]
        · rintro (e | e)
          · linarith [tee_fst e]
          · linarith [tee_snd e]
      · have hx' : x = 1 := hx
        refine ⟨⟨Or.inl ⟨⟨Or.inr ⟨hx, a1, by linarith⟩, ?_⟩, show x < 3 by linarith⟩, ?_⟩,
          by linarith, a2⟩
        · rintro (e | e)
          · linarith [tee_snd e]
          · linarith [tee_fst e]
        · rintro (e | e)
          · linarith [tee_fst e]
          · linarith [tee_snd e]
  · refine connMod_of_pieces ⟨(1, 2), Or.inl rfl⟩ (Y₁ := Ioc 2 3 ×ˢ {0})
      (Y₂ := {1} ×ˢ Ioc 1 2) ?_ ?_ ?_ (isPreconnected_Ioc.prod isPreconnected_singleton)
      (isPreconnected_singleton.prod isPreconnected_Ioc)
      ⟨(3, 0), ⟨⟨by norm_num, le_rfl⟩, rfl⟩, Or.inr rfl⟩
      ⟨(1, 2), ⟨rfl, by norm_num, le_rfl⟩, Or.inl rfl⟩
    · rintro ⟨x, y⟩ ⟨⟨h, -⟩, h12⟩
      rcases h with ⟨⟨⟨⟨-, -⟩, hy⟩ | ⟨hx, -, a2⟩, -⟩, h3⟩ | (e | e)
      · have hy' : y = 0 := hy
        exact Or.inl ⟨⟨h12.resolve_right (by linarith), le_of_lt h3⟩, hy⟩
      · have hx' : x = 1 := hx
        exact Or.inr ⟨hx, h12.resolve_left (by linarith), a2⟩
      · exact Or.inr ⟨tee_fst e, by linarith [tee_snd e], by linarith [tee_snd e]⟩
      · exact Or.inl ⟨⟨by linarith [tee_fst e], by linarith [tee_fst e]⟩, tee_snd e⟩
    · rintro ⟨x, y⟩ ⟨⟨a1, a2⟩, hy⟩
      have hy' : y = 0 := hy
      have hC : (x, y) ∉ teeC := by
        rintro (e | e)
        · linarith [tee_fst e]
        · linarith [tee_snd e]
      rcases a2.lt_or_eq with a3 | a3
      · refine ⟨⟨Or.inl ⟨⟨Or.inl ⟨⟨by linarith, by linarith⟩, hy⟩, ?_⟩, a3⟩, hC⟩, Or.inl a1⟩
        rintro (e | e)
        · linarith [tee_snd e]
        · linarith [tee_fst e]
      · exact ⟨⟨Or.inr (Or.inr (Prod.ext a3 hy)), hC⟩, Or.inl a1⟩
    · rintro ⟨x, y⟩ ⟨hx, a1, a2⟩
      have hx' : x = 1 := hx
      have hC : (x, y) ∉ teeC := by
        rintro (e | e)
        · linarith [tee_fst e]
        · linarith [tee_snd e]
      rcases a2.lt_or_eq with a3 | a3
      · refine ⟨⟨Or.inl ⟨⟨Or.inr ⟨hx, by linarith, a2⟩, ?_⟩, show x < 3 by linarith⟩, hC⟩,
          Or.inr a1⟩
        rintro (e | e)
        · linarith [tee_snd e]
        · linarith [tee_fst e]
      · exact ⟨⟨Or.inr (Or.inl (Prod.ext hx a3)), hC⟩, Or.inr a1⟩

/-- The branch `{1} × (1,2]` above `C` is open and closed in `Y ∖ C` and misses both ends. -/
theorem tee_branch {Y : Set (ℝ × ℝ)} {A B : Set (ℝ × ℝ)} (hY : Y ⊆ teeX ∪ teeE)
    (hA : ∀ p ∈ A, p.2 = 0) (hB : ∀ p ∈ B, p.2 = 0) (h12 : ((1 : ℝ), (2 : ℝ)) ∈ Y) :
    ¬ ∃ UA UB, IsSplit Y A B teeC UA UB := by
  refine not_split_of_piece (Q := {p | 1 < p.2})
    (relOpen_of_isOpen (isOpen_lt continuous_const continuous_snd))
    ⟨{p | 1 ≤ p.2}, isClosed_le continuous_const continuous_snd, ?_⟩
    (disjoint_left.2 fun p hp hpA => by linarith [hA p hpA, show 1 < p.2 from hp])
    (disjoint_left.2 fun p hp hpB => by linarith [hB p hpB, show 1 < p.2 from hp])
    (x := (1, 2)) ⟨h12, ?_⟩ (show (1 : ℝ) < 2 by norm_num)
  · rintro ⟨x, y⟩ ⟨hp, hC⟩
    refine ⟨fun h1 => show (1 : ℝ) < y from lt_of_le_of_ne (show (1 : ℝ) ≤ y from h1) fun e => ?_,
      fun h1 => le_of_lt (show (1 : ℝ) < y from h1)⟩
    rcases hY hp with (⟨-, hy⟩ | ⟨hx, -⟩) | e
    · linarith [show y = 0 from hy]
    · exact hC (Or.inr (Prod.ext hx e.symm))
    · linarith [tee_snd e]
  · rintro (e | e) <;> norm_num [Prod.ext_iff] at e

theorem tee_C_not_lieu : ¬ IsLieu teeX teeA teeB teeC := by
  rintro (h | h | ⟨-, -, h⟩)
  · have h2 : ((2 : ℝ), (0 : ℝ)) ∈ _ := h.subset (Or.inl rfl)
    have : ((2 : ℝ), (0 : ℝ)) = (0, 0) := h2
    norm_num [Prod.ext_iff] at this
  · have h2 : ((2 : ℝ), (0 : ℝ)) ∈ _ := h.subset (Or.inl rfl)
    have : ((2 : ℝ), (0 : ℝ)) = (5, 0) := h2
    norm_num [Prod.ext_iff] at this
  · exact tee_branch subset_union_left (fun p hp => by rw [show p = (0, 0) from hp])
      (fun p hp => by rw [show p = (5, 0) from hp]) (Or.inr ⟨rfl, by norm_num, le_rfl⟩) h

theorem tee_C_not_lieu_E : ¬ IsLieu (xSide teeX teeE teeA) teeA teeE teeC := by
  rw [tee_xSide_E]
  rintro (h | h | ⟨-, -, h⟩)
  · have h2 : ((2 : ℝ), (0 : ℝ)) ∈ _ := h.subset (Or.inl rfl)
    have : ((2 : ℝ), (0 : ℝ)) = (0, 0) := h2
    norm_num [Prod.ext_iff] at this
  · have h2 : ((2 : ℝ), (0 : ℝ)) ∈ _ := h.subset (Or.inl rfl)
    have : ((2 : ℝ), (0 : ℝ)) = (4, 0) := h2
    norm_num [Prod.ext_iff] at this
  · refine tee_branch (fun p hp => ?_) (fun p hp => by rw [show p = (0, 0) from hp])
      (fun p hp => by rw [show p = (4, 0) from hp])
      (Or.inl ⟨⟨Or.inr ⟨rfl, by norm_num, le_rfl⟩, fun e => by norm_num [Prod.ext_iff] at e⟩,
        show (1 : ℝ) < 4 by norm_num⟩) h
    rcases hp with ⟨⟨hp, -⟩, -⟩ | hp
    · exact Or.inl hp
    · exact Or.inr hp

theorem tee_D_le_E : LieuLe teeX teeA teeB teeD teeE := by
  rw [lieuLe_iff tee_faille (Or.inr (Or.inr tee_D_lieu)) (Or.inr (Or.inr tee_E_lieu)),
    tee_split_E.side_eq_left, tee_split_D.side_eq_left]
  refine Or.inr (Or.inr (Or.inr ⟨tee_D_lieu, tee_E_lieu, ?_, ?_⟩))
  · rintro p (rfl | rfl)
    · exact ⟨⟨Or.inr ⟨rfl, by norm_num, le_rfl⟩, fun e => by norm_num [Prod.ext_iff] at e⟩,
        show (1 : ℝ) < 4 by norm_num⟩
    · exact ⟨⟨Or.inl ⟨⟨by norm_num, by norm_num⟩, rfl⟩, fun e => by norm_num [Prod.ext_iff] at e⟩,
        show (3 : ℝ) < 4 by norm_num⟩
  · rintro ⟨x, y⟩ ⟨⟨hX, -⟩, h3⟩
    exact ⟨⟨hX, fun e => by linarith [tee_fst e, show x < 3 from h3]⟩,
      show x < 4 by linarith [show x < 3 from h3]⟩

theorem tee_C_mem_D : teeC ∈ lieuxF teeX teeA teeB teeD := by
  unfold lieuxF
  rw [ite_eq_right (tee_D_lieu.ne_left tee_faille), ite_eq_right (tee_D_lieu.ne_right tee_faille)]
  exact Or.inr (Or.inr tee_C_lieu_D)

theorem tee_C_not_mem_E : teeC ∉ lieuxF teeX teeA teeB teeE := by
  unfold lieuxF
  rw [ite_eq_right (tee_E_lieu.ne_left tee_faille), ite_eq_right (tee_E_lieu.ne_right tee_faille)]
  exact tee_C_not_lieu_E

end Tee

/-! ### The claims of pages 7 and 8 -/

/-- **The claim of page 7 is false.** In the « T » (`teeX`, ends `(0,0)` and `(5,0)`), the lieu
`D = {(1,2), (3,0)}` cuts off `F_{A,D}`, of which `C = {(2,0), (1,1)}` is a lieu; but in `X ∖ C`
the piece `{1} × (1,2]` reaches neither end, so `C` is not a lieu of `F`. -/
theorem lieuComposantePage_false :
    FailleABC teeX teeA teeB ∧ ¬ LieuComposantePage teeX teeA teeB :=
  ⟨tee_faille, fun h => tee_C_not_lieu (h teeD tee_D_lieu teeC (Or.inr (Or.inr tee_C_lieu_D)))⟩

/-- **The two definitions of page 8 differ.** In the « T », `D ≤ E` (`D ∈ 𝓕_E`), but `C ∈ 𝓕_D`
and `C ∉ 𝓕_E`. -/
theorem ordreP8Page_false : ¬ OrdreP8Page teeX teeA teeB := fun h =>
  tee_C_not_mem_E (((h teeD teeE (Or.inr (Or.inr tee_D_lieu)) (Or.inr (Or.inr tee_E_lieu))).2
    tee_D_le_E) tee_C_mem_D)


/-! ### Page 9, b) and b′): a counterexample -/

section Box

section General

variable {α : Type u} [TopologicalSpace α] {X A B C D : Set α}

theorem not_relOpen_of_mem_closure {x : α} (hx : x ∈ B) (hxX : x ∈ X)
    (hcl : x ∈ closure (X \ B)) : ¬ RelOpen X B := by
  rintro ⟨O, hO, h⟩
  obtain ⟨y, hyO, hyX, hyB⟩ := mem_closure_iff.1 hcl O hO ((h x hxX).2 hx)
  exact hyB ((h y hyX).1 hyO)

theorem IsLieu.symm (h : IsLieu X A B C) : IsLieu X B A C := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

/-- **Changing the orientation reverses the order (page 9, NB (2)).** -/
theorem lieuLe_swap_iff (hF : FailleABC X A B) (hC : IsLieu X A B C) (hD : IsLieu X A B D) :
    LieuLe X B A C D ↔ LieuLe X A B D C := by
  rw [lieuLe_iff hF.symm hC.symm hD.symm, lieuLe_iff hF hD hC]
  constructor
  · rintro (h | h | h | ⟨hC', hD', h1, h2⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr ⟨hD'.symm, hC'.symm, swap_aux hD'.symm hC'.symm h1 h2⟩))
  · rintro (h | h | h | ⟨hD', hC', h1, h2⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr ⟨hC'.symm, hD'.symm, swap_aux hC'.symm hD'.symm h1 h2⟩))

/-- **Page 9, b)**, for the lieux of page 4 and the order `LieuLe`: for a lieu `x ≠ β`, the lieux
`> x` are filtering downwards. -/
@[montpellier "156-2, 9"]
def FiltrantP9b (X A B : Set α) : Prop :=
  ∀ x, IsLieu X A B x → x ≠ B → ∀ y z, IsLieu X A B y → IsLieu X A B z →
    LieuLe X A B x y → x ≠ y → LieuLe X A B x z → x ≠ z →
    ∃ w, IsLieu X A B w ∧ LieuLe X A B x w ∧ x ≠ w ∧ LieuLe X A B w y ∧ LieuLe X A B w z

/-- **Page 9, b′)**, for the lieux of page 4 and the order `LieuLe`: for a lieu `x ≠ α`, the
lieux `< x` are filtering upwards. -/
@[montpellier "156-2, 9"]
def FiltrantP9b' (X A B : Set α) : Prop :=
  ∀ x, IsLieu X A B x → x ≠ A → ∀ y z, IsLieu X A B y → IsLieu X A B z →
    LieuLe X A B y x → y ≠ x → LieuLe X A B z x → z ≠ x →
    ∃ w, IsLieu X A B w ∧ LieuLe X A B w x ∧ w ≠ x ∧ LieuLe X A B y w ∧ LieuLe X A B z w

/-- b′) for the faille oriented from `B` to `A` is b) for the faille oriented from `A` to `B`
(page 9, NB (2)). -/
theorem FiltrantP9b'.swap (hF : FailleABC X A B) (h : FiltrantP9b' X B A) :
    FiltrantP9b X A B := by
  intro x hx hxB y z hy hz hxy hxy' hxz hxz'
  obtain ⟨w, hw, h1, h2, h3, h4⟩ := h x hx.symm hxB y z hy.symm hz.symm
    ((lieuLe_swap_iff hF hy hx).2 hxy) (Ne.symm hxy') ((lieuLe_swap_iff hF hz hx).2 hxz)
    (Ne.symm hxz')
  have hw' : IsLieu X A B w := hw.symm
  exact ⟨w, hw', (lieuLe_swap_iff hF hw' hx).1 h1, Ne.symm h2, (lieuLe_swap_iff hF hy hw').1 h3,
    (lieuLe_swap_iff hF hz hw').1 h4⟩

end General

/-- The space of the counterexample of page 9, a frame with a tail: the segment `[0,1] × {0}`
(from `A`), the vertical sides `{1, 3} × [-1,1]` and the horizontal sides `[1,4] × {-1, 1}`. -/
abbrev boxX : Set (ℝ × ℝ) :=
  {p | (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0) ∨ ((p.1 = 1 ∨ p.1 = 3) ∧ -1 ≤ p.2 ∧ p.2 ≤ 1) ∨
    (1 ≤ p.1 ∧ p.1 ≤ 4 ∧ (p.2 = -1 ∨ p.2 = 1))}

/-- The origin `A = {(0,0)}`, the tip of the tail. -/
abbrev boxA : Set (ℝ × ℝ) := {(0, 0)}

/-- The end `B = {(4,1), (4,-1)}`, the right ends of the horizontal sides. -/
abbrev boxB : Set (ℝ × ℝ) := {(4, 1), (4, -1)}

/-- The lieu `x = {(1,0), (3,0)}`: the foot of the tail and the middle of the right side, which
reaches `A` only through `B`'s side. -/
abbrev boxP : Set (ℝ × ℝ) := {(1, 0), (3, 0)}

/-- The lieu `y = {(1,-1/2), (3,-1/2), (7/2,1)}`: `x` joins `A` through the upper side. -/
noncomputable abbrev boxY : Set (ℝ × ℝ) := {(1, -1 / 2), (3, -1 / 2), (7 / 2, 1)}

/-- The lieu `z = {(1,1/2), (3,1/2), (7/2,-1)}`: `x` joins `A` through the lower side. -/
noncomputable abbrev boxZ : Set (ℝ × ℝ) := {(1, 1 / 2), (3, 1 / 2), (7 / 2, -1)}

/-- The side of `A` for `x`. -/
abbrev boxUAP : Set (ℝ × ℝ) := (boxX \ boxP) ∩ {p | p.1 < 1}

/-- The side of `B` for `x`. -/
abbrev boxUBP : Set (ℝ × ℝ) := (boxX \ boxP) ∩ ({p | 1 < p.1} ∪ {p | p.2 ≠ 0})

/-- The side of `A` for `y`. -/
noncomputable abbrev boxUAY : Set (ℝ × ℝ) := (boxX \ boxY) ∩ {p | -1 / 2 < p.2 ∧ p.1 < 7 / 2}

/-- The side of `B` for `y`. -/
noncomputable abbrev boxUBY : Set (ℝ × ℝ) :=
  (boxX \ boxY) ∩ ({p | p.2 < -1 / 2} ∪ {p | 7 / 2 < p.1})

/-- The side of `A` for `z`. -/
noncomputable abbrev boxUAZ : Set (ℝ × ℝ) := (boxX \ boxZ) ∩ {p | p.2 < 1 / 2 ∧ p.1 < 7 / 2}

/-- The side of `B` for `z`. -/
noncomputable abbrev boxUBZ : Set (ℝ × ℝ) := (boxX \ boxZ) ∩ ({p | 1 / 2 < p.2} ∪ {p | 7 / 2 < p.1})

/-- A « U »: two vertical segments at `1` and `3` joined by a horizontal one. -/
theorem box_U {K₁ K₂ J : Set ℝ} {c : ℝ} (h1 : IsPreconnected K₁) (h2 : IsPreconnected K₂)
    (hJ : IsPreconnected J) (c1 : c ∈ K₁) (c2 : c ∈ K₂) (j1 : (1 : ℝ) ∈ J) (j3 : (3 : ℝ) ∈ J) :
    IsPreconnected ({(1 : ℝ)} ×ˢ K₁ ∪ J ×ˢ {c} ∪ {(3 : ℝ)} ×ˢ K₂) :=
  ((isPreconnected_singleton.prod h1).union (1, c) (mk_mem_prod rfl c1) (mk_mem_prod j1 rfl)
    (hJ.prod isPreconnected_singleton)).union (3, c) (Or.inr (mk_mem_prod j3 rfl))
    (mk_mem_prod rfl c2) (isPreconnected_singleton.prod h2)

theorem box_faille : FailleABC boxX boxA boxB := by
  have hA : ((0 : ℝ), (0 : ℝ)) ∈ boxX := Or.inl ⟨le_rfl, zero_le_one, rfl⟩
  have hB1 : ((4 : ℝ), (1 : ℝ)) ∈ boxX := Or.inr (Or.inr ⟨by norm_num, le_rfl, Or.inr rfl⟩)
  have hB2 : ((4 : ℝ), (-1 : ℝ)) ∈ boxX := Or.inr (Or.inr ⟨by norm_num, le_rfl, Or.inl rfl⟩)
  refine ⟨singleton_subset_iff.2 hA, ?_, ⟨relClosed_of_isClosed isClosed_singleton,
      relClosed_of_isClosed (toFinite _).isClosed, not_relOpen_singleton hA ?_,
      not_relOpen_of_mem_closure (Or.inl rfl) hB1 ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · rintro p (rfl | rfl)
    · exact hB1
    · exact hB2
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hm : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
    refine ⟨(min (ε / 2) 1, 0), ⟨Or.inl ⟨hm.le, min_le_right _ _, rfl⟩,
      fun e => hm.ne' (tee_fst e)⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, zero_sub, abs_neg,
      abs_of_pos hm, max_eq_left hm.le]
    linarith [min_le_left (ε / 2) 1]
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hm : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
    refine ⟨(4 - min (ε / 2) 1, 1), ⟨Or.inr (Or.inr ⟨by linarith [min_le_right (ε / 2) 1],
      by linarith, Or.inr rfl⟩), ?_⟩, ?_⟩
    · rintro (e | e)
      · linarith [tee_fst e]
      · linarith [tee_snd e]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_sub_cancel,
      abs_of_pos hm, max_eq_left hm.le]
    linarith [min_le_left (ε / 2) 1]
  · rw [disjoint_singleton_left]
    rintro (e | e) <;> norm_num [Prod.ext_iff] at e
  · refine connMod_of_piece ⟨(4, 1), Or.inl rfl⟩ (Y₁ := Ioc 0 1 ×ˢ {0} ∪
      ({1} ×ˢ Icc (-1) 1 ∪ Icc 1 4 ×ˢ {1} ∪ {3} ×ˢ Icc (-1) 1) ∪ Icc 1 4 ×ˢ {-1}) ?_ ?_
      (((isPreconnected_Ioc.prod isPreconnected_singleton).union (1, 0)
        (mk_mem_prod (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) rfl)
        (Or.inl (Or.inl ⟨rfl, by norm_num, by norm_num⟩))
        (box_U isPreconnected_Icc isPreconnected_Icc isPreconnected_Icc ⟨by norm_num, le_rfl⟩
          ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩)).union
        (1, -1) (Or.inr (Or.inl (Or.inl ⟨rfl, le_rfl, by norm_num⟩)))
        ⟨⟨le_rfl, by norm_num⟩, rfl⟩ (isPreconnected_Icc.prod isPreconnected_singleton))
      ⟨(4, 1), Or.inl (Or.inr (Or.inl (Or.inr ⟨⟨by norm_num, le_rfl⟩, rfl⟩))), Or.inl rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h0, h1, hb⟩ | ⟨ha | ha, hb1, hb2⟩ | ⟨ha1, ha2, hb | hb⟩, hA⟩
      · exact Or.inl (Or.inl ⟨⟨lt_of_le_of_ne h0 fun e => hA (Prod.ext e.symm hb), h1⟩, hb⟩)
      · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨ha, hb1, hb2⟩)))
      · exact Or.inl (Or.inr (Or.inr ⟨ha, hb1, hb2⟩))
      · exact Or.inr ⟨⟨ha1, ha2⟩, hb⟩
      · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨⟨ha1, ha2⟩, hb⟩)))
    · rintro ⟨a, b⟩ ((⟨⟨h0, h1⟩, hb⟩ | ((⟨ha, hb1, hb2⟩ | ⟨⟨ha1, ha2⟩, hb⟩) |
        ⟨ha, hb1, hb2⟩)) | ⟨⟨ha1, ha2⟩, hb⟩)
      · exact ⟨Or.inl ⟨h0.le, h1, hb⟩, fun e => h0.ne' (tee_fst e)⟩
      · exact ⟨Or.inr (Or.inl ⟨Or.inl ha, hb1, hb2⟩), fun e => by
          linarith [tee_fst e, show a = 1 from ha]⟩
      · exact ⟨Or.inr (Or.inr ⟨ha1, ha2, Or.inr hb⟩), fun e => by
          linarith [tee_snd e, show b = 1 from hb]⟩
      · exact ⟨Or.inr (Or.inl ⟨Or.inr ha, hb1, hb2⟩), fun e => by
          linarith [tee_fst e, show a = 3 from ha]⟩
      · exact ⟨Or.inr (Or.inr ⟨ha1, ha2, Or.inl hb⟩), fun e => by
          linarith [tee_snd e, show b = -1 from hb]⟩
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Icc 0 1 ×ˢ {0} ∪
      ({1} ×ˢ Icc (-1) 1 ∪ Ico 1 4 ×ˢ {1} ∪ {3} ×ˢ Icc (-1) 1) ∪ Ico 1 4 ×ˢ {-1}) ?_ ?_
      (((isPreconnected_Icc.prod isPreconnected_singleton).union (1, 0)
        (mk_mem_prod (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) rfl)
        (Or.inl (Or.inl ⟨rfl, by norm_num, by norm_num⟩))
        (box_U isPreconnected_Icc isPreconnected_Icc isPreconnected_Ico ⟨by norm_num, le_rfl⟩
          ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩)).union
        (1, -1) (Or.inr (Or.inl (Or.inl ⟨rfl, le_rfl, by norm_num⟩)))
        ⟨⟨le_rfl, by norm_num⟩, rfl⟩ (isPreconnected_Ico.prod isPreconnected_singleton))
      ⟨(0, 0), Or.inl (Or.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩), rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h0, h1, hb⟩ | ⟨ha | ha, hb1, hb2⟩ | ⟨ha1, ha2, hb | hb⟩, hB⟩
      · exact Or.inl (Or.inl ⟨⟨h0, h1⟩, hb⟩)
      · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨ha, hb1, hb2⟩)))
      · exact Or.inl (Or.inr (Or.inr ⟨ha, hb1, hb2⟩))
      · exact Or.inr ⟨⟨ha1, lt_of_le_of_ne ha2 fun e => hB (Or.inr (Prod.ext e hb))⟩, hb⟩
      · exact Or.inl (Or.inr (Or.inl (Or.inr
          ⟨⟨ha1, lt_of_le_of_ne ha2 fun e => hB (Or.inl (Prod.ext e hb))⟩, hb⟩)))
    · rintro ⟨a, b⟩ ((⟨⟨h0, h1⟩, hb⟩ | ((⟨ha, hb1, hb2⟩ | ⟨⟨ha1, ha2⟩, hb⟩) |
        ⟨ha, hb1, hb2⟩)) | ⟨⟨ha1, ha2⟩, hb⟩)
      · exact ⟨Or.inl ⟨h0, h1, hb⟩, by rintro (e | e) <;> linarith [tee_fst e]⟩
      · exact ⟨Or.inr (Or.inl ⟨Or.inl ha, hb1, hb2⟩), by
          rintro (e | e) <;> linarith [tee_fst e, show a = 1 from ha]⟩
      · exact ⟨Or.inr (Or.inr ⟨ha1, ha2.le, Or.inr hb⟩), by rintro (e | e) <;> linarith [tee_fst e]⟩
      · exact ⟨Or.inr (Or.inl ⟨Or.inr ha, hb1, hb2⟩), by
          rintro (e | e) <;> linarith [tee_fst e, show a = 3 from ha]⟩
      · exact ⟨Or.inr (Or.inr ⟨ha1, ha2.le, Or.inl hb⟩), by rintro (e | e) <;> linarith [tee_fst e]⟩

theorem box_split_P : IsSplit boxX boxA boxB boxP boxUAP boxUBP := by
  refine ⟨?_, ?_, ⟨{p | p.1 < 1}, isOpen_lt continuous_fst continuous_const,
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩,
    ⟨{p | 1 < p.1} ∪ {p | p.2 ≠ 0},
      (isOpen_lt continuous_const continuous_fst).union
        (isOpen_ne_fun continuous_snd continuous_const),
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩, ?_, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · rintro ⟨h, hP⟩
      rcases lt_or_ge a 1 with ha | ha
      · exact Or.inl ⟨⟨h, hP⟩, ha⟩
      refine Or.inr ⟨⟨h, hP⟩, ?_⟩
      by_cases hb : b = 0
      · left
        rcases h with ⟨-, h1, -⟩ | ⟨h1 | h1, -⟩ | ⟨-, -, h1 | h1⟩
        · exact absurd (Or.inl (Prod.ext (le_antisymm h1 ha) hb)) hP
        · exact absurd (Or.inl (Prod.ext h1 hb)) hP
        · change 1 < a
          linarith
        · change 1 < a
          linarith
        · change 1 < a
          linarith
      · exact Or.inr hb
  · rw [disjoint_left]
    rintro ⟨a, b⟩ ⟨⟨h, -⟩, ha⟩ ⟨-, hb⟩
    have ha' : a < 1 := ha
    rcases hb with hb | hb
    · exact absurd (show 1 < a from hb) (by linarith)
    · rcases h with ⟨-, -, h0⟩ | ⟨h1 | h1, -⟩ | ⟨h1, -⟩
      · exact hb h0
      · linarith
      · linarith
      · linarith
  · rintro p rfl
    exact ⟨⟨Or.inl ⟨le_rfl, zero_le_one, rfl⟩, by rintro (e | e) <;> norm_num [Prod.ext_iff] at e⟩,
      show (0 : ℝ) < 1 by norm_num⟩
  · rintro p (rfl | rfl)
    · exact ⟨⟨Or.inr (Or.inr ⟨by norm_num, le_rfl, Or.inr rfl⟩), by
        rintro (e | e) <;> norm_num [Prod.ext_iff] at e⟩, Or.inl (show (1 : ℝ) < 4 by norm_num)⟩
    · exact ⟨⟨Or.inr (Or.inr ⟨by norm_num, le_rfl, Or.inl rfl⟩), by
        rintro (e | e) <;> norm_num [Prod.ext_iff] at e⟩, Or.inl (show (1 : ℝ) < 4 by norm_num)⟩
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ico 0 1 ×ˢ {0}) ?_ ?_
      (isPreconnected_Ico.prod isPreconnected_singleton)
      ⟨(0, 0), ⟨⟨le_rfl, zero_lt_one⟩, rfl⟩, rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h, -⟩, ha⟩
      have ha' : a < 1 := ha
      rcases h with ⟨h0, -, hb⟩ | ⟨h1 | h1, -⟩ | ⟨h1, -⟩
      · exact ⟨⟨h0, ha'⟩, hb⟩
      · linarith
      · linarith
      · linarith
    · rintro ⟨a, b⟩ ⟨⟨h0, h1⟩, hb⟩
      exact ⟨⟨Or.inl ⟨h0, h1.le, hb⟩, by rintro (e | e) <;> linarith [tee_fst e]⟩, h1⟩
  · refine connMod_of_pieces ⟨(4, 1), Or.inl rfl⟩
      (Y₁ := {1} ×ˢ Ioc 0 1 ∪ Icc 1 4 ×ˢ {1} ∪ {3} ×ˢ Ioc 0 1)
      (Y₂ := {1} ×ˢ Ico (-1) 0 ∪ Icc 1 4 ×ˢ {-1} ∪ {3} ×ˢ Ico (-1) 0) ?_ ?_ ?_
      (box_U isPreconnected_Ioc isPreconnected_Ioc isPreconnected_Icc ⟨zero_lt_one, le_rfl⟩
        ⟨zero_lt_one, le_rfl⟩ ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
      (box_U isPreconnected_Ico isPreconnected_Ico isPreconnected_Icc ⟨le_rfl, by norm_num⟩
        ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
      ⟨(4, 1), Or.inl (Or.inr ⟨⟨by norm_num, le_rfl⟩, rfl⟩), Or.inl rfl⟩
      ⟨(4, -1), Or.inl (Or.inr ⟨⟨by norm_num, le_rfl⟩, rfl⟩), Or.inr rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h, hP⟩, hab⟩
      change 1 < a ∨ b ≠ 0 at hab
      rcases h with ⟨-, h1, hb⟩ | ⟨ha | ha, hb1, hb2⟩ | ⟨ha1, ha2, hb | hb⟩
      · exfalso
        rcases hab with h | h
        · linarith
        · exact h hb
      · rcases lt_trichotomy b 0 with hb | hb | hb
        · exact Or.inr (Or.inl (Or.inl ⟨ha, hb1, hb⟩))
        · exact absurd (Or.inl (Prod.ext ha hb)) hP
        · exact Or.inl (Or.inl (Or.inl ⟨ha, hb, hb2⟩))
      · rcases lt_trichotomy b 0 with hb | hb | hb
        · exact Or.inr (Or.inr ⟨ha, hb1, hb⟩)
        · exact absurd (Or.inr (Prod.ext ha hb)) hP
        · exact Or.inl (Or.inr ⟨ha, hb, hb2⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨⟨ha1, ha2⟩, hb⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨ha1, ha2⟩, hb⟩))
    · rintro ⟨a, b⟩ ((⟨ha, hb1, hb2⟩ | ⟨⟨ha1, ha2⟩, hb⟩) | ⟨ha, hb1, hb2⟩)
      · exact ⟨⟨Or.inr (Or.inl ⟨Or.inl ha, by linarith, hb2⟩), by
          rintro (e | e) <;> linarith [tee_snd e]⟩, Or.inr (show b ≠ 0 from hb1.ne')⟩
      · exact ⟨⟨Or.inr (Or.inr ⟨ha1, ha2, Or.inr hb⟩), by
          rintro (e | e) <;> linarith [tee_snd e, show b = 1 from hb]⟩,
          Or.inr (show b ≠ 0 by rw [show b = 1 from hb]; norm_num)⟩
      · exact ⟨⟨Or.inr (Or.inl ⟨Or.inr ha, by linarith, hb2⟩), by
          rintro (e | e) <;> linarith [tee_snd e]⟩, Or.inr (show b ≠ 0 from hb1.ne')⟩
    · rintro ⟨a, b⟩ ((⟨ha, hb1, hb2⟩ | ⟨⟨ha1, ha2⟩, hb⟩) | ⟨ha, hb1, hb2⟩)
      · exact ⟨⟨Or.inr (Or.inl ⟨Or.inl ha, hb1, by linarith⟩), by
          rintro (e | e) <;> linarith [tee_snd e]⟩, Or.inr (show b ≠ 0 from hb2.ne)⟩
      · exact ⟨⟨Or.inr (Or.inr ⟨ha1, ha2, Or.inl hb⟩), by
          rintro (e | e) <;> linarith [tee_snd e, show b = -1 from hb]⟩,
          Or.inr (show b ≠ 0 by rw [show b = -1 from hb]; norm_num)⟩
      · exact ⟨⟨Or.inr (Or.inl ⟨Or.inr ha, hb1, by linarith⟩), by
          rintro (e | e) <;> linarith [tee_snd e]⟩, Or.inr (show b ≠ 0 from hb2.ne)⟩

theorem box_P_lieu : IsLieuInt boxX boxA boxB boxP :=
  ⟨by
    rintro p (rfl | rfl)
    · exact Or.inl ⟨zero_le_one, le_rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨Or.inr rfl, by norm_num, by norm_num⟩),
    relClosed_of_isClosed (toFinite _).isClosed, _, _, box_split_P⟩

theorem box_split_Y : IsSplit boxX boxA boxB boxY boxUAY boxUBY := by
  refine ⟨?_, ?_, ⟨{p | -1 / 2 < p.2} ∩ {p | p.1 < 7 / 2},
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_fst continuous_const),
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩,
    ⟨{p | p.2 < -1 / 2} ∪ {p | 7 / 2 < p.1},
      (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_fst),
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩, ?_, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · rintro ⟨h, hY⟩
      by_cases hw : -1 / 2 < b ∧ a < 7 / 2
      · exact Or.inl ⟨⟨h, hY⟩, hw⟩
      refine Or.inr ⟨⟨h, hY⟩, ?_⟩
      change b < -1 / 2 ∨ 7 / 2 < a
      rcases lt_trichotomy b (-1 / 2) with hb | hb | hb
      · exact Or.inl hb
      · exfalso
        rcases h with ⟨-, -, h0⟩ | ⟨h1 | h1, -⟩ | ⟨-, -, h1 | h1⟩
        · linarith
        · exact hY (Or.inl (Prod.ext h1 hb))
        · exact hY (Or.inr (Or.inl (Prod.ext h1 hb)))
        · linarith
        · linarith
      · have ha : 7 / 2 ≤ a := by
          by_contra ha
          exact hw ⟨hb, by linarith⟩
        rcases ha.lt_or_eq with ha | ha
        · exact Or.inr ha
        · exfalso
          rcases h with ⟨-, h1, -⟩ | ⟨h1 | h1, -⟩ | ⟨-, -, h1 | h1⟩
          · linarith
          · linarith
          · linarith
          · linarith
          · exact hY (Or.inr (Or.inr (Prod.ext ha.symm h1)))
  · rw [disjoint_left]
    rintro ⟨a, b⟩ ⟨-, h1, h2⟩ ⟨-, h | h⟩
    · exact absurd (show b < -1 / 2 from h) (by linarith)
    · exact absurd (show 7 / 2 < a from h) (by linarith)
  · rintro p rfl
    exact ⟨⟨Or.inl ⟨le_rfl, zero_le_one, rfl⟩, by
      rintro (e | e | e) <;> norm_num [Prod.ext_iff] at e⟩, by norm_num, by norm_num⟩
  · rintro p (rfl | rfl)
    · exact ⟨⟨Or.inr (Or.inr ⟨by norm_num, le_rfl, Or.inr rfl⟩), by
        rintro (e | e | e) <;> norm_num [Prod.ext_iff] at e⟩,
        Or.inr (show (7 / 2 : ℝ) < 4 by norm_num)⟩
    · exact ⟨⟨Or.inr (Or.inr ⟨by norm_num, le_rfl, Or.inl rfl⟩), by
        rintro (e | e | e) <;> norm_num [Prod.ext_iff] at e⟩,
        Or.inl (show (-1 : ℝ) < -1 / 2 by norm_num)⟩
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Icc 0 1 ×ˢ {0} ∪
      ({1} ×ˢ Ioc (-1 / 2) 1 ∪ Ico 1 (7 / 2) ×ˢ {1} ∪ {3} ×ˢ Ioc (-1 / 2) 1)) ?_ ?_
      ((isPreconnected_Icc.prod isPreconnected_singleton).union (1, 0)
        (mk_mem_prod (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) rfl)
        (Or.inl (Or.inl ⟨rfl, by norm_num, by norm_num⟩))
        (box_U isPreconnected_Ioc isPreconnected_Ioc isPreconnected_Ico ⟨by norm_num, le_rfl⟩
          ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩))
      ⟨(0, 0), Or.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h, -⟩, hb', ha'⟩
      rcases h with ⟨h0, h1, hb⟩ | ⟨ha | ha, -, hb2⟩ | ⟨ha1, -, hb | hb⟩
      · exact Or.inl ⟨⟨h0, h1⟩, hb⟩
      · exact Or.inr (Or.inl (Or.inl ⟨ha, hb', hb2⟩))
      · exact Or.inr (Or.inr ⟨ha, hb', hb2⟩)
      · exact absurd hb' (by rw [hb]; norm_num)
      · exact Or.inr (Or.inl (Or.inr ⟨⟨ha1, ha'⟩, hb⟩))
    · rintro ⟨a, b⟩ (⟨⟨h0, h1⟩, hb⟩ | ((⟨ha, hb1, hb2⟩ | ⟨⟨ha1, ha2⟩, hb⟩) | ⟨ha, hb1, hb2⟩))
      · have hb' : b = 0 := hb
        exact ⟨⟨Or.inl ⟨h0, h1, hb⟩, by rintro (e | e | e) <;> linarith [tee_snd e]⟩,
          by linarith, by linarith⟩
      · have ha' : a = 1 := ha
        exact ⟨⟨Or.inr (Or.inl ⟨Or.inl ha, by linarith, hb2⟩), by
          rintro (e | e | e) <;> linarith [tee_fst e, tee_snd e]⟩, hb1, by linarith⟩
      · have hb' : b = 1 := hb
        exact ⟨⟨Or.inr (Or.inr ⟨ha1, by linarith, Or.inr hb⟩), by
          rintro (e | e | e) <;> linarith [tee_fst e, tee_snd e]⟩, by linarith, ha2⟩
      · have ha' : a = 3 := ha
        exact ⟨⟨Or.inr (Or.inl ⟨Or.inr ha, by linarith, hb2⟩), by
          rintro (e | e | e) <;> linarith [tee_fst e, tee_snd e]⟩, hb1, by linarith⟩
  · refine connMod_of_pieces ⟨(4, 1), Or.inl rfl⟩ (Y₁ := Ioc (7 / 2) 4 ×ˢ {1})
      (Y₂ := {1} ×ˢ Ico (-1) (-1 / 2) ∪ Icc 1 4 ×ˢ {-1} ∪ {3} ×ˢ Ico (-1) (-1 / 2)) ?_ ?_ ?_
      (isPreconnected_Ioc.prod isPreconnected_singleton)
      (box_U isPreconnected_Ico isPreconnected_Ico isPreconnected_Icc ⟨le_rfl, by norm_num⟩
        ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
      ⟨(4, 1), ⟨⟨by norm_num, le_rfl⟩, rfl⟩, Or.inl rfl⟩
      ⟨(4, -1), Or.inl (Or.inr ⟨⟨by norm_num, le_rfl⟩, rfl⟩), Or.inr rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h, hY⟩, hab⟩
      change b < -1 / 2 ∨ 7 / 2 < a at hab
      rcases h with ⟨-, h1, hb⟩ | ⟨ha | ha, hb1, hb2⟩ | ⟨ha1, ha2, hb | hb⟩
      · exfalso
        rcases hab with h | h <;> linarith
      · have hb : b < -1 / 2 := hab.resolve_right (by linarith)
        exact Or.inr (Or.inl (Or.inl ⟨ha, hb1, hb⟩))
      · have hb : b < -1 / 2 := hab.resolve_right (by linarith)
        exact Or.inr (Or.inr ⟨ha, hb1, hb⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨⟨ha1, ha2⟩, hb⟩))
      · have ha : 7 / 2 < a := hab.resolve_left (by linarith)
        exact Or.inl ⟨⟨ha, ha2⟩, hb⟩
    · rintro ⟨a, b⟩ ⟨⟨h1, h2⟩, hb⟩
      have hb' : b = 1 := hb
      exact ⟨⟨Or.inr (Or.inr ⟨by linarith, h2, Or.inr hb⟩), by
        rintro (e | e | e) <;> linarith [tee_fst e, tee_snd e]⟩, Or.inr h1⟩
    · rintro ⟨a, b⟩ ((⟨ha, hb1, hb2⟩ | ⟨⟨ha1, ha2⟩, hb⟩) | ⟨ha, hb1, hb2⟩)
      · exact ⟨⟨Or.inr (Or.inl ⟨Or.inl ha, hb1, by linarith⟩), by
          rintro (e | e | e) <;> linarith [tee_snd e]⟩, Or.inl hb2⟩
      · have hb' : b = -1 := hb
        exact ⟨⟨Or.inr (Or.inr ⟨ha1, ha2, Or.inl hb⟩), by
          rintro (e | e | e) <;> linarith [tee_snd e]⟩, Or.inl (show b < -1 / 2 by linarith)⟩
      · exact ⟨⟨Or.inr (Or.inl ⟨Or.inr ha, hb1, by linarith⟩), by
          rintro (e | e | e) <;> linarith [tee_snd e]⟩, Or.inl hb2⟩

theorem box_Y_lieu : IsLieuInt boxX boxA boxB boxY :=
  ⟨by
    rintro p (rfl | rfl | rfl)
    · exact Or.inr (Or.inl ⟨Or.inl rfl, by norm_num, by norm_num⟩)
    · exact Or.inr (Or.inl ⟨Or.inr rfl, by norm_num, by norm_num⟩)
    · exact Or.inr (Or.inr ⟨by norm_num, by norm_num, Or.inr rfl⟩),
    relClosed_of_isClosed (toFinite _).isClosed, _, _, box_split_Y⟩

theorem box_split_Z : IsSplit boxX boxA boxB boxZ boxUAZ boxUBZ := by
  refine ⟨?_, ?_, ⟨{p | p.2 < 1 / 2} ∩ {p | p.1 < 7 / 2},
      (isOpen_lt continuous_snd continuous_const).inter (isOpen_lt continuous_fst continuous_const),
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩,
    ⟨{p | 1 / 2 < p.2} ∪ {p | 7 / 2 < p.1},
      (isOpen_lt continuous_const continuous_snd).union (isOpen_lt continuous_const continuous_fst),
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩, ?_, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · rintro ⟨h, hZ⟩
      by_cases hw : b < 1 / 2 ∧ a < 7 / 2
      · exact Or.inl ⟨⟨h, hZ⟩, hw⟩
      refine Or.inr ⟨⟨h, hZ⟩, ?_⟩
      change 1 / 2 < b ∨ 7 / 2 < a
      rcases lt_trichotomy b (1 / 2) with hb | hb | hb
      · have ha : 7 / 2 ≤ a := by
          by_contra ha
          exact hw ⟨hb, by linarith⟩
        rcases ha.lt_or_eq with ha | ha
        · exact Or.inr ha
        · exfalso
          rcases h with ⟨-, h1, -⟩ | ⟨h1 | h1, -⟩ | ⟨-, -, h1 | h1⟩
          · linarith
          · linarith
          · linarith
          · exact hZ (Or.inr (Or.inr (Prod.ext ha.symm h1)))
          · linarith
      · exfalso
        rcases h with ⟨-, -, h0⟩ | ⟨h1 | h1, -⟩ | ⟨-, -, h1 | h1⟩
        · linarith
        · exact hZ (Or.inl (Prod.ext h1 hb))
        · exact hZ (Or.inr (Or.inl (Prod.ext h1 hb)))
        · linarith
        · linarith
      · exact Or.inl hb
  · rw [disjoint_left]
    rintro ⟨a, b⟩ ⟨-, h1, h2⟩ ⟨-, h | h⟩
    · exact absurd (show 1 / 2 < b from h) (by linarith)
    · exact absurd (show 7 / 2 < a from h) (by linarith)
  · rintro p rfl
    exact ⟨⟨Or.inl ⟨le_rfl, zero_le_one, rfl⟩, by
      rintro (e | e | e) <;> norm_num [Prod.ext_iff] at e⟩, by norm_num, by norm_num⟩
  · rintro p (rfl | rfl)
    · exact ⟨⟨Or.inr (Or.inr ⟨by norm_num, le_rfl, Or.inr rfl⟩), by
        rintro (e | e | e) <;> norm_num [Prod.ext_iff] at e⟩,
        Or.inl (show (1 / 2 : ℝ) < 1 by norm_num)⟩
    · exact ⟨⟨Or.inr (Or.inr ⟨by norm_num, le_rfl, Or.inl rfl⟩), by
        rintro (e | e | e) <;> norm_num [Prod.ext_iff] at e⟩,
        Or.inr (show (7 / 2 : ℝ) < 4 by norm_num)⟩
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Icc 0 1 ×ˢ {0} ∪
      ({1} ×ˢ Ico (-1) (1 / 2) ∪ Ico 1 (7 / 2) ×ˢ {-1} ∪ {3} ×ˢ Ico (-1) (1 / 2))) ?_ ?_
      ((isPreconnected_Icc.prod isPreconnected_singleton).union (1, 0)
        (mk_mem_prod (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) rfl)
        (Or.inl (Or.inl ⟨rfl, by norm_num, by norm_num⟩))
        (box_U isPreconnected_Ico isPreconnected_Ico isPreconnected_Ico ⟨le_rfl, by norm_num⟩
          ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩))
      ⟨(0, 0), Or.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h, -⟩, hb', ha'⟩
      rcases h with ⟨h0, h1, hb⟩ | ⟨ha | ha, hb1, -⟩ | ⟨ha1, -, hb | hb⟩
      · exact Or.inl ⟨⟨h0, h1⟩, hb⟩
      · exact Or.inr (Or.inl (Or.inl ⟨ha, hb1, hb'⟩))
      · exact Or.inr (Or.inr ⟨ha, hb1, hb'⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨⟨ha1, ha'⟩, hb⟩))
      · exact absurd hb' (by rw [hb]; norm_num)
    · rintro ⟨a, b⟩ (⟨⟨h0, h1⟩, hb⟩ | ((⟨ha, hb1, hb2⟩ | ⟨⟨ha1, ha2⟩, hb⟩) | ⟨ha, hb1, hb2⟩))
      · have hb' : b = 0 := hb
        exact ⟨⟨Or.inl ⟨h0, h1, hb⟩, by rintro (e | e | e) <;> linarith [tee_snd e]⟩,
          by linarith, by linarith⟩
      · have ha' : a = 1 := ha
        exact ⟨⟨Or.inr (Or.inl ⟨Or.inl ha, hb1, by linarith⟩), by
          rintro (e | e | e) <;> linarith [tee_fst e, tee_snd e]⟩, hb2, by linarith⟩
      · have hb' : b = -1 := hb
        exact ⟨⟨Or.inr (Or.inr ⟨ha1, by linarith, Or.inl hb⟩), by
          rintro (e | e | e) <;> linarith [tee_fst e, tee_snd e]⟩, by linarith, ha2⟩
      · have ha' : a = 3 := ha
        exact ⟨⟨Or.inr (Or.inl ⟨Or.inr ha, hb1, by linarith⟩), by
          rintro (e | e | e) <;> linarith [tee_fst e, tee_snd e]⟩, hb2, by linarith⟩
  · refine connMod_of_pieces ⟨(4, 1), Or.inl rfl⟩ (Y₁ := Ioc (7 / 2) 4 ×ˢ {-1})
      (Y₂ := {1} ×ˢ Ioc (1 / 2) 1 ∪ Icc 1 4 ×ˢ {1} ∪ {3} ×ˢ Ioc (1 / 2) 1) ?_ ?_ ?_
      (isPreconnected_Ioc.prod isPreconnected_singleton)
      (box_U isPreconnected_Ioc isPreconnected_Ioc isPreconnected_Icc ⟨by norm_num, le_rfl⟩
        ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
      ⟨(4, -1), ⟨⟨by norm_num, le_rfl⟩, rfl⟩, Or.inr rfl⟩
      ⟨(4, 1), Or.inl (Or.inr ⟨⟨by norm_num, le_rfl⟩, rfl⟩), Or.inl rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h, hZ⟩, hab⟩
      change 1 / 2 < b ∨ 7 / 2 < a at hab
      rcases h with ⟨-, h1, hb⟩ | ⟨ha | ha, hb1, hb2⟩ | ⟨ha1, ha2, hb | hb⟩
      · exfalso
        rcases hab with h | h <;> linarith
      · have hb : 1 / 2 < b := hab.resolve_right (by linarith)
        exact Or.inr (Or.inl (Or.inl ⟨ha, hb, hb2⟩))
      · have hb : 1 / 2 < b := hab.resolve_right (by linarith)
        exact Or.inr (Or.inr ⟨ha, hb, hb2⟩)
      · have ha : 7 / 2 < a := hab.resolve_left (by linarith)
        exact Or.inl ⟨⟨ha, ha2⟩, hb⟩
      · exact Or.inr (Or.inl (Or.inr ⟨⟨ha1, ha2⟩, hb⟩))
    · rintro ⟨a, b⟩ ⟨⟨h1, h2⟩, hb⟩
      have hb' : b = -1 := hb
      exact ⟨⟨Or.inr (Or.inr ⟨by linarith, h2, Or.inl hb⟩), by
        rintro (e | e | e) <;> linarith [tee_fst e, tee_snd e]⟩, Or.inr h1⟩
    · rintro ⟨a, b⟩ ((⟨ha, hb1, hb2⟩ | ⟨⟨ha1, ha2⟩, hb⟩) | ⟨ha, hb1, hb2⟩)
      · exact ⟨⟨Or.inr (Or.inl ⟨Or.inl ha, by linarith, hb2⟩), by
          rintro (e | e | e) <;> linarith [tee_snd e]⟩, Or.inl hb1⟩
      · have hb' : b = 1 := hb
        exact ⟨⟨Or.inr (Or.inr ⟨ha1, ha2, Or.inr hb⟩), by
          rintro (e | e | e) <;> linarith [tee_snd e]⟩, Or.inl (show 1 / 2 < b by linarith)⟩
      · exact ⟨⟨Or.inr (Or.inl ⟨Or.inr ha, by linarith, hb2⟩), by
          rintro (e | e | e) <;> linarith [tee_snd e]⟩, Or.inl hb1⟩

theorem box_Z_lieu : IsLieuInt boxX boxA boxB boxZ :=
  ⟨by
    rintro p (rfl | rfl | rfl)
    · exact Or.inr (Or.inl ⟨Or.inl rfl, by norm_num, by norm_num⟩)
    · exact Or.inr (Or.inl ⟨Or.inr rfl, by norm_num, by norm_num⟩)
    · exact Or.inr (Or.inr ⟨by norm_num, by norm_num, Or.inl rfl⟩),
    relClosed_of_isClosed (toFinite _).isClosed, _, _, box_split_Z⟩

theorem box_P_le_Y : LieuLe boxX boxA boxB boxP boxY := by
  rw [lieuLe_iff box_faille (Or.inr (Or.inr box_P_lieu)) (Or.inr (Or.inr box_Y_lieu)),
    box_split_Y.side_eq_left, box_split_P.side_eq_left]
  refine Or.inr (Or.inr (Or.inr ⟨box_P_lieu, box_Y_lieu, ?_, ?_⟩))
  · rintro p (rfl | rfl)
    · exact ⟨⟨Or.inl ⟨zero_le_one, le_rfl, rfl⟩, by
        rintro (e | e | e) <;> norm_num [Prod.ext_iff] at e⟩, by norm_num, by norm_num⟩
    · exact ⟨⟨Or.inr (Or.inl ⟨Or.inr rfl, by norm_num, by norm_num⟩), by
        rintro (e | e | e) <;> norm_num [Prod.ext_iff] at e⟩, by norm_num, by norm_num⟩
  · rintro ⟨a, b⟩ ⟨⟨h, -⟩, ha⟩
    have ha' : a < 1 := ha
    have hb : b = 0 := by
      rcases h with ⟨-, -, hb⟩ | ⟨h1 | h1, -⟩ | ⟨h1, -⟩
      · exact hb
      all_goals exfalso; linarith
    exact ⟨⟨h, by rintro (e | e | e) <;> linarith [tee_fst e]⟩,
      show -1 / 2 < b by linarith, show a < 7 / 2 by linarith⟩

theorem box_P_le_Z : LieuLe boxX boxA boxB boxP boxZ := by
  rw [lieuLe_iff box_faille (Or.inr (Or.inr box_P_lieu)) (Or.inr (Or.inr box_Z_lieu)),
    box_split_Z.side_eq_left, box_split_P.side_eq_left]
  refine Or.inr (Or.inr (Or.inr ⟨box_P_lieu, box_Z_lieu, ?_, ?_⟩))
  · rintro p (rfl | rfl)
    · exact ⟨⟨Or.inl ⟨zero_le_one, le_rfl, rfl⟩, by
        rintro (e | e | e) <;> norm_num [Prod.ext_iff] at e⟩, by norm_num, by norm_num⟩
    · exact ⟨⟨Or.inr (Or.inl ⟨Or.inr rfl, by norm_num, by norm_num⟩), by
        rintro (e | e | e) <;> norm_num [Prod.ext_iff] at e⟩, by norm_num, by norm_num⟩
  · rintro ⟨a, b⟩ ⟨⟨h, -⟩, ha⟩
    have ha' : a < 1 := ha
    have hb : b = 0 := by
      rcases h with ⟨-, -, hb⟩ | ⟨h1 | h1, -⟩ | ⟨h1, -⟩
      · exact hb
      all_goals exfalso; linarith
    exact ⟨⟨h, by rintro (e | e | e) <;> linarith [tee_fst e]⟩,
      show b < 1 / 2 by linarith, show a < 7 / 2 by linarith⟩

theorem box_P_ne_Y : boxP ≠ boxY := fun e => by
  have : ((1 : ℝ), (0 : ℝ)) ∈ boxY := e ▸ (Or.inl rfl : ((1 : ℝ), (0 : ℝ)) ∈ boxP)
  rcases this with e | e | e <;> norm_num [Prod.ext_iff] at e

theorem box_P_ne_Z : boxP ≠ boxZ := fun e => by
  have : ((1 : ℝ), (0 : ℝ)) ∈ boxZ := e ▸ (Or.inl rfl : ((1 : ℝ), (0 : ℝ)) ∈ boxP)
  rcases this with e | e | e <;> norm_num [Prod.ext_iff] at e

/-- **No lieu lies strictly above `x` and below both `y` and `z`.** Such a `w` would have
`(3,0)` (a point of `x`) on its side `U_{A,w}`, inside `U_{A,y} ∩ U_{A,z}`, where the right side
`{3} × (-1/2, 1/2)` is cut off from `A`. -/
theorem box_no_common {W : Set (ℝ × ℝ)} (hW : IsLieu boxX boxA boxB W)
    (h1 : LieuLe boxX boxA boxB boxP W) (h1' : boxP ≠ W) (h2 : LieuLe boxX boxA boxB W boxY)
    (h3 : LieuLe boxX boxA boxB W boxZ) : False := by
  have hF := box_faille
  have hP : IsLieu boxX boxA boxB boxP := Or.inr (Or.inr box_P_lieu)
  rw [lieuLe_iff hF hP hW] at h1
  rw [lieuLe_iff hF hW (Or.inr (Or.inr box_Y_lieu)), box_split_Y.side_eq_left] at h2
  rw [lieuLe_iff hF hW (Or.inr (Or.inr box_Z_lieu)), box_split_Z.side_eq_left] at h3
  rcases h1 with h1 | rfl | h1 | ⟨-, hW', hPW, -⟩
  · exact box_P_lieu.ne_left hF h1
  · rcases h2 with h2 | h2 | h2 | ⟨h2, -⟩
    · exact hF.ne.symm h2
    · exact box_Y_lieu.ne_right hF h2
    · exact box_Y_lieu.ne_right hF h2.symm
    · exact h2.ne_right hF rfl
  · exact h1' h1
  rcases h2 with h2 | h2 | rfl | ⟨-, -, hWY, hWY'⟩
  · exact hW'.ne_left hF h2
  · exact box_Y_lieu.ne_right hF h2
  · rcases h3 with h3 | h3 | h3 | ⟨-, -, h3, -⟩
    · exact hW'.ne_left hF h3
    · exact box_Z_lieu.ne_right hF h3
    · have : ((7 / 2 : ℝ), (1 : ℝ)) ∈ boxZ :=
        h3 ▸ (Or.inr (Or.inr rfl) : ((7 / 2 : ℝ), (1 : ℝ)) ∈ boxY)
      rcases this with e | e | e <;> norm_num [Prod.ext_iff] at e
    · have := (h3 (Or.inr (Or.inr rfl))).2.1
      norm_num at this
  rcases h3 with h3 | h3 | rfl | ⟨-, -, -, hWZ'⟩
  · exact hW'.ne_left hF h3
  · exact box_Z_lieu.ne_right hF h3
  · have := (hWY (Or.inr (Or.inr rfl))).2.1
    norm_num at this
  have h30 : ((3 : ℝ), (0 : ℝ)) ∈ side boxX W boxA := hPW (Or.inr rfl)
  refine hW'.split.conn_left.eq_empty (Q := {p : ℝ × ℝ | 2 < p.1})
    (relOpen_of_isOpen (isOpen_lt continuous_const continuous_fst))
    ⟨{p : ℝ × ℝ | 2 ≤ p.1}, isClosed_le continuous_const continuous_fst,
      fun p hp => ⟨fun h => show 2 < p.1 from lt_of_le_of_ne h fun e => ?_,
        fun h => show 2 ≤ p.1 from le_of_lt h⟩⟩
    (disjoint_left.2 fun p hp hpA => ?_) _ h30 (show (2 : ℝ) < 3 by norm_num)
  · obtain ⟨⟨hX, -⟩, hb1, -⟩ := hWY' hp
    obtain ⟨-, hb2, -⟩ := hWZ' hp
    rcases hX with ⟨-, h1, -⟩ | ⟨h1 | h1, -⟩ | ⟨-, -, h1 | h1⟩ <;> linarith
  · rw [show p = (0, 0) from hpA] at hp
    norm_num at hp

/-- **Page 9, b) is false** (lieux of page 4). In the frame with a tail (`boxX`, ends
`A = {(0,0)}` and `B = {(4,1), (4,-1)}`), the lieux `y` and `z` lie above `x = {(1,0), (3,0)}`,
but no lieu lies strictly above `x` and below both: in `U_{A,y}` the point `(3,0)` of `x` joins
`A` through the upper side only, in `U_{A,z}` through the lower side only. -/
@[montpellier "156-2, 9"]
theorem not_filtrantP9b_box : FailleABC boxX boxA boxB ∧ ¬ FiltrantP9b boxX boxA boxB :=
  ⟨box_faille, fun h => by
    obtain ⟨w, hw, h1, h2, h3, h4⟩ := h boxP (Or.inr (Or.inr box_P_lieu))
      (box_P_lieu.ne_right box_faille) boxY boxZ (Or.inr (Or.inr box_Y_lieu))
      (Or.inr (Or.inr box_Z_lieu)) box_P_le_Y box_P_ne_Y box_P_le_Z box_P_ne_Z
    exact box_no_common hw h1 h2 h3 h4⟩

/-- **Page 9, b′) is false** (lieux of page 4): the same frame, oriented from `B` to `A`. -/
@[montpellier "156-2, 9"]
theorem not_filtrantP9b'_box : FailleABC boxX boxB boxA ∧ ¬ FiltrantP9b' boxX boxB boxA :=
  ⟨box_faille.symm, fun h => not_filtrantP9b_box.2 (h.swap box_faille)⟩

/-- **Page 9, b) fails for the lieux of page 6 too**, granted the regular immersion of the finite
sets `x`, `y`, `z` in `X` and of `x` in `X_{A,y}` and `X_{A,z}`: their points have conical
neighbourhoods, cones on finitely many points. These are proved below (`box_regImm_P`, …), and
the unconditional statement is `propP9Page_box_false`. -/
theorem not_propP9Page_box (hP : RegImm boxX boxP) (hY : RegImm boxX boxY)
    (hZ : RegImm boxX boxZ) (hPY : RegImm (xSide boxX boxY boxA) boxP)
    (hPZ : RegImm (xSide boxX boxZ boxA) boxP) : ¬ PropP9Page boxX boxA boxB := by
  intro h
  obtain ⟨-, -, hb, -⟩ := h
  have hF := box_faille
  have reg : ∀ {D}, IsLieuInt boxX boxA boxB D → LieuLe boxX boxA boxB boxP D →
      RegImm (xSide boxX D boxA) boxP → LieuLeReg boxX boxA boxB boxP D := by
    intro D hD hle hR
    unfold LieuLe lieuxF at hle
    unfold LieuLeReg lieuxFReg
    rw [ite_eq_right (hD.ne_left hF), ite_eq_right (hD.ne_right hF)] at hle ⊢
    exact ⟨hle, Or.inr (Or.inr hR)⟩
  obtain ⟨w, hw, ⟨h1, h1'⟩, h2, h3⟩ := hb boxP ⟨Or.inr (Or.inr box_P_lieu), Or.inr (Or.inr hP)⟩
    (box_P_lieu.ne_right hF) boxY ⟨Or.inr (Or.inr box_Y_lieu), Or.inr (Or.inr hY)⟩
    boxZ ⟨Or.inr (Or.inr box_Z_lieu), Or.inr (Or.inr hZ)⟩
    ⟨reg box_Y_lieu box_P_le_Y hPY, box_P_ne_Y⟩ ⟨reg box_Z_lieu box_P_le_Z hPZ, box_P_ne_Z⟩
  exact box_no_common hw.1 (lieuLeReg_lieuLe h1) h1' (lieuLeReg_lieuLe h2) (lieuLeReg_lieuLe h3)

/-- **The Proposition of page 9 is false**, granted the regular immersion of finite sets in the
frame (`not_propP9Page_box`; with `A`, `B` regularly immersed the frame is a faille). The
unconditional statement is `propP9_false`. -/
@[montpellier "156-2, 9"]
theorem not_propP9_of_regImm (hA : RegImm boxX boxA) (hB : RegImm boxX boxB)
    (hP : RegImm boxX boxP) (hY : RegImm boxX boxY) (hZ : RegImm boxX boxZ)
    (hPY : RegImm (xSide boxX boxY boxA) boxP) (hPZ : RegImm (xSide boxX boxZ boxA) boxP) :
    ¬ PropP9 (ℝ × ℝ) := fun h =>
  not_propP9Page_box hP hY hZ hPY hPZ (h boxX boxA boxB ⟨box_faille, hA, hB⟩)

end Box

/-! ### Regular immersion of finite sets in a finite graph -/

section Star

open unitInterval Metric

/-- `X/C` is Hausdorff for `C` closed and non-empty in a metric space: the classes are separated
by `p ↦ d(p, C)` and by `r ↦ min (d(r, p), d(r, C))`. -/
theorem Contract.t2Space_of_metric {β : Type u} [MetricSpace β] {X C : Set β} (hC : IsClosed C)
    (hne : C.Nonempty) : T2Space (Contract X C) := by
  let g : Contract X C → ℝ := Quot.lift (fun p : X => infDist p.val C) fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · rw [infDist_zero_of_mem hp, infDist_zero_of_mem hq]
  have hg : Continuous g :=
    continuous_quot_lift _ ((continuous_infDist_pt C).comp continuous_subtypeVal)
  refine ⟨fun u v huv => ?_⟩
  induction u using Quot.ind with
  | mk p =>
  induction v using Quot.ind with
  | mk q =>
  by_cases hp : p.val ∈ C <;> by_cases hq : q.val ∈ C
  · exact absurd (Contract.mk_eq_mk.2 (Or.inr ⟨hp, hq⟩)) huv
  · refine separated_by_continuous hg ?_
    change infDist p.val C ≠ infDist q.val C
    rw [infDist_zero_of_mem hp]
    exact ((hC.notMem_iff_infDist_pos hne).1 hq).ne
  · refine separated_by_continuous hg ?_
    change infDist p.val C ≠ infDist q.val C
    rw [infDist_zero_of_mem hq]
    exact ((hC.notMem_iff_infDist_pos hne).1 hp).ne'
  · let k : Contract X C → ℝ :=
      Quot.lift (fun r : X => min (dist r.val p.val) (infDist r.val C)) fun r s h => by
        rcases h with rfl | ⟨hr, hs⟩
        · rfl
        · rw [infDist_zero_of_mem hr, infDist_zero_of_mem hs, min_eq_right dist_nonneg,
            min_eq_right dist_nonneg]
    have hk : Continuous k := continuous_quot_lift _
      ((continuous_subtypeVal.dist continuous_const).min
        ((continuous_infDist_pt C).comp continuous_subtypeVal))
    refine separated_by_continuous hk ?_
    change min (dist p.val p.val) (infDist p.val C) ≠ min (dist q.val p.val) (infDist q.val C)
    rw [dist_self, min_eq_left infDist_nonneg]
    have h1 : 0 < dist q.val p.val := dist_pos.2 fun e => huv (congrArg _ (Subtype.ext e.symm))
    exact (lt_min h1 ((hC.notMem_iff_infDist_pos hne).1 hq)).ne

/-- **A finite star is a cone.** If, near the closed set `C`, the part `X` of the plane is the
union of `C` and of `n` arcs `γ_i(]0, ε[)` starting from points `γ_i(0)` of `C`, then `C` is
regularly immersed in `X`: the point of `X/C` has a neighbourhood that is the cone on `n` points.
The arcs are asked to be injective together, to leave `C` at once, and to move at speed `≤ 1`. -/
theorem regImm_of_star {X C : Set (ℝ × ℝ)} {n : ℕ} (γ : Fin n → ℝ → ℝ × ℝ) {ε : ℝ}
    (hε : 0 < ε) {c₀ : ℝ × ℝ} (hc₀ : c₀ ∈ C) (hCX : C ⊆ X) (hC : IsClosed C)
    (hγc : ∀ i, Continuous (γ i)) (hγ0 : ∀ i, γ i 0 ∈ C)
    (hγd : ∀ i t, 0 ≤ t → dist (γ i t) (γ i 0) ≤ t)
    (hX : ∀ i t, 0 ≤ t → t ≤ ε → γ i t ∈ X)
    (hinj : ∀ i j t s, 0 < t → t ≤ ε → 0 < s → s ≤ ε → γ i t = γ j s → i = j ∧ t = s)
    (hnC : ∀ i t, 0 < t → t ≤ ε → γ i t ∉ C)
    (hcov : ∀ p ∈ X, p ∉ C → infDist p C < ε → ∃ i t, 0 < t ∧ t < ε ∧ p = γ i t) :
    RegImm X C := by
  have hne : C.Nonempty := ⟨c₀, hc₀⟩
  have := Contract.t2Space_of_metric (X := X) hC hne
  let a : X := ⟨c₀, hCX hc₀⟩
  let e : I → ℝ := fun u => ε * u
  have he0 : ∀ u : I, 0 ≤ e u := fun u => mul_nonneg hε.le u.property.1
  have he1 : ∀ u : I, e u ≤ ε := fun u => mul_le_of_le_one_right hε.le u.property.2
  have hb0 : ∀ i, γ i (e 0) ∈ C := fun i => by
    simpa [e] using hγ0 i
  have hpos : ∀ u : I, u ≠ 0 → 0 < e u := fun u hu =>
    mul_pos hε (lt_of_le_of_ne u.property.1 fun h => hu (Subtype.ext h.symm))
  have hz : ∀ j (v : I), γ j (e v) ∈ C → v = 0 := fun j v h => by
    by_contra hv
    exact hnC j _ (hpos v hv) (he1 v) h
  let f : (Fin n × I) ⊕ Unit → Contract X C := Sum.elim
    (fun x => Quot.mk _ ⟨γ x.1 (e x.2), hX _ _ (he0 _) (he1 _)⟩)
    (fun _ => Quot.mk _ a)
  have hf : ∀ x y, coneRel (Fin n) x y → f x = f y := by
    have key : ∀ z, coneBot (Fin n) z → f z = Quot.mk _ a := by
      rintro (⟨i, u⟩ | ⟨⟩) hz'
      · change u = 0 at hz'
        subst hz'
        exact Quot.sound (Or.inr ⟨hb0 i, hc₀⟩)
      · rfl
    rintro x y (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [key x hx, key y hy]
  let φ : Cone (Fin n) → Contract X C := Quot.lift f hf
  have hfc : Continuous f := by
    refine continuous_sum_dom.2 ⟨?_, continuous_const⟩
    have h1 : Continuous fun x : Fin n × I => γ x.1 (e x.2) :=
      continuous_prod_of_discrete_left.2 fun i =>
        (hγc i).comp (continuous_const.mul continuous_subtypeVal)
    exact continuous_quot_mk.comp (Continuous.subtype_mk h1 _)
  have hφc : Continuous φ := continuous_quot_lift _ hfc
  have hφinj : Function.Injective φ := by
    intro p q h
    rcases Cone.cases p with rfl | ⟨i, u, rfl⟩ <;> rcases Cone.cases q with rfl | ⟨j, v, rfl⟩
    · rfl
    · have hv : v = 0 := by
        rcases Contract.mk_eq_mk.1 h with h' | ⟨-, h'⟩
        · have e' : c₀ = γ j (e v) := congrArg Subtype.val h'
          exact hz j v (e' ▸ hc₀)
        · exact hz j v h'
      rw [hv, Cone.pt_zero]
    · have hu : u = 0 := by
        rcases Contract.mk_eq_mk.1 h with h' | ⟨h', -⟩
        · have e' : γ i (e u) = c₀ := congrArg Subtype.val h'
          exact hz i u (by rw [e']; exact hc₀)
        · exact hz i u h'
      rw [hu, Cone.pt_zero]
    · by_cases hu : u = 0
      · subst hu
        have hv : v = 0 := by
          rcases Contract.mk_eq_mk.1 h with h' | ⟨-, h'⟩
          · have e' : γ i (e 0) = γ j (e v) := congrArg Subtype.val h'
            exact hz j v (e' ▸ hb0 i)
          · exact hz j v h'
        rw [hv, Cone.pt_zero, Cone.pt_zero]
      · rcases Contract.mk_eq_mk.1 h with h' | ⟨h', -⟩
        · have h'' : γ i (e u) = γ j (e v) := congrArg Subtype.val h'
          by_cases hv : v = 0
          · subst hv
            exact absurd (hz i u (by rw [h'']; exact hb0 j)) hu
          · obtain ⟨rfl, hts⟩ := hinj i j _ _ (hpos u hu) (he1 u) (hpos v hv) (he1 v) h''
            have : u = v := Subtype.ext (mul_left_cancel₀ hε.ne' hts)
            rw [this]
        · exact absurd (hz i u h') hu
  have hφe : IsClosedEmbedding φ := hφc.isClosedEmbedding hφinj
  have hopen : IsOpen (φ '' Cone.baseᶜ) := by
    refine isOpen_coinduced.2 ?_
    have : Quot.mk _ ⁻¹' (φ '' Cone.baseᶜ) = {p : X | infDist p.val C < ε} := by
      ext p
      constructor
      · rintro ⟨q, hq, hqp⟩
        rcases Cone.cases q with rfl | ⟨i, u, rfl⟩
        · have hpC : p.val ∈ C := by
            rcases Contract.mk_eq_mk.1 hqp with h' | ⟨-, h'⟩
            · exact congrArg Subtype.val h' ▸ hc₀
            · exact h'
          change infDist p.val C < ε
          rw [infDist_zero_of_mem hpC]
          exact hε
        · change infDist p.val C < ε
          rcases Contract.mk_eq_mk.1 hqp with h' | ⟨-, h'⟩
          · rw [← congrArg Subtype.val h']
            have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 fun h1 =>
              hq (Cone.pt_mem_base.2 (Subtype.ext h1))
            calc infDist (γ i (e u)) C ≤ dist (γ i (e u)) (γ i 0) :=
                  infDist_le_dist_of_mem (hγ0 i)
              _ ≤ e u := hγd i _ (he0 u)
              _ < ε := by
                change ε * u < ε
                nlinarith
          · rw [infDist_zero_of_mem h']
            exact hε
      · intro hp
        change infDist p.val C < ε at hp
        by_cases hpC : p.val ∈ C
        · exact ⟨Cone.apex, Cone.apex_notMem_base, Quot.sound (Or.inr ⟨hc₀, hpC⟩)⟩
        obtain ⟨i, t, ht0, htε, hpt⟩ := hcov p.val p.property hpC hp
        have h0 : 0 ≤ t / ε := div_nonneg ht0.le hε.le
        have h1 : t / ε < 1 := (div_lt_one hε).2 htε
        refine ⟨Cone.pt i ⟨t / ε, h0, h1.le⟩, fun h => h1.ne
          (congrArg Subtype.val (Cone.pt_mem_base.1 h)), congrArg _ (Subtype.ext ?_)⟩
        change γ i (ε * (t / ε)) = p.val
        rw [mul_div_cancel₀ t hε.ne', hpt]
    rw [this]
    exact isOpen_lt ((continuous_infDist_pt C).comp continuous_subtypeVal) continuous_const
  refine ⟨a, hc₀, hasConeNbhd_univ_iff.2 ⟨Fin n, inferInstance, inferInstance, φ,
    hφe.isEmbedding, hφe.isClosed_range, ?_, rfl, hopen⟩⟩
  exact mem_of_superset (hopen.mem_nhds ⟨Cone.apex, Cone.apex_notMem_base, rfl⟩)
    (image_subset_range _ _)

/-- In the plane (distance of the maximum), `|a - x| < r` and `|b - y| < r` when
`d((a, b), (x, y)) < r`. -/
theorem abs_lt_of_dist_lt {a b x y r : ℝ} (h : dist (a, b) (x, y) < r) :
    (x - r < a ∧ a < x + r) ∧ (y - r < b ∧ b < y + r) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt] at h
  exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

/-- The point at parameter `t` on the half-line from `c` in the direction `d`. -/
def brPt (c d : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (c.1 + t * d.1, c.2 + t * d.2)

/-- `regImm_of_star` with straight arcs `t ↦ c_i + t d_i`, `|d_i| ≤ 1`. -/
theorem regImm_of_segments {X C : Set (ℝ × ℝ)} {n : ℕ} (c d : Fin n → ℝ × ℝ) {ε : ℝ}
    (hε : 0 < ε) {c₀ : ℝ × ℝ} (hc₀ : c₀ ∈ C) (hCX : C ⊆ X) (hC : IsClosed C)
    (hcC : ∀ i, c i ∈ C) (hd : ∀ i, |(d i).1| ≤ 1 ∧ |(d i).2| ≤ 1)
    (hX : ∀ i t, 0 ≤ t → t ≤ ε → brPt (c i) (d i) t ∈ X)
    (hinj : ∀ i j t s, 0 < t → t ≤ ε → 0 < s → s ≤ ε →
      brPt (c i) (d i) t = brPt (c j) (d j) s → i = j ∧ t = s)
    (hnC : ∀ i t, 0 < t → t ≤ ε → brPt (c i) (d i) t ∉ C)
    (hcov : ∀ p ∈ X, p ∉ C → infDist p C < ε →
      ∃ i t, 0 < t ∧ t < ε ∧ p = brPt (c i) (d i) t) :
    RegImm X C := by
  have h0 : ∀ i, brPt (c i) (d i) 0 = c i := fun i => by
    simp [brPt]
  refine regImm_of_star (fun i => brPt (c i) (d i)) hε hc₀ hCX hC (fun i => ?_)
    (fun i => (h0 i).symm ▸ hcC i) (fun i t ht => ?_) hX hinj hnC hcov
  · exact (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  · rw [h0 i, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [brPt, add_sub_cancel_left, abs_mul, abs_of_nonneg ht]
    exact max_le (mul_le_of_le_one_right ht (hd i).1) (mul_le_of_le_one_right ht (hd i).2)

theorem box_regImm_A : RegImm boxX boxA := by
  refine regImm_of_segments ![(0, 0)] ![(1, 0)] (ε := 1 / 4) (by norm_num) (c₀ := (0, 0)) rfl
    (fun p hp => by rw [show p = (0, 0) from hp]; exact Or.inl ⟨le_rfl, zero_le_one, rfl⟩)
    isClosed_singleton ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    rfl
  · intro i
    fin_cases i
    norm_num
  · intro i t ht0 ht1
    fin_cases i
    exact Or.inl ⟨by simpa [brPt] using ht0, by simp [brPt]; linarith, by simp [brPt]⟩
  · intro i j t s ht0 ht1 hs0 hs1 h
    fin_cases i
    fin_cases j
    simp [brPt, Prod.ext_iff] at h ⊢
    linarith
  · intro i t ht0 ht1 h
    fin_cases i
    simp [brPt, Prod.ext_iff] at h
    linarith
  · rintro ⟨a, b⟩ hp hpA hd
    obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨(0, 0), rfl⟩).1 hd
    rw [show q = (0, 0) from hq] at hdq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq
    rcases hp with ⟨h0, -, hb⟩ | ⟨ha | ha, -⟩ | ⟨ha, -, hb | hb⟩
    · refine ⟨0, a, lt_of_le_of_ne h0 fun e => hpA (Prod.ext e.symm hb), by linarith, ?_⟩
      simp [brPt, show b = 0 from hb]
    all_goals exfalso; linarith

theorem box_regImm_B : RegImm boxX boxB := by
  refine regImm_of_segments ![(4, 1), (4, -1)] ![(-1, 0), (-1, 0)] (ε := 1 / 4) (by norm_num)
    (c₀ := (4, 1)) (Or.inl rfl) (box_faille.subset_right) (toFinite _).isClosed ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro i
    fin_cases i <;> norm_num
  · intro i t ht0 ht1
    fin_cases i
    · exact Or.inr (Or.inr ⟨by simp [brPt]; linarith, by simp [brPt]; linarith,
        Or.inr (by simp [brPt])⟩)
    · exact Or.inr (Or.inr ⟨by simp [brPt]; linarith, by simp [brPt]; linarith,
        Or.inl (by simp [brPt])⟩)
  · intro i j t s ht0 ht1 hs0 hs1 h
    fin_cases i <;> fin_cases j <;> simp [brPt, Prod.ext_iff] at h ⊢ <;> linarith
  · intro i t ht0 ht1 h
    fin_cases i <;> rcases h with e | e <;> simp [brPt, Prod.ext_iff] at e <;> linarith
  · rintro ⟨a, b⟩ hp hpB hd
    obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨(4, 1), Or.inl rfl⟩).1 hd
    rcases hq with rfl | rfl
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq
      rcases hp with ⟨h0, h5, hb⟩ | ⟨ha | ha, -⟩ | ⟨-, ha, hb | hb⟩
      · exfalso
        linarith
      · exfalso
        linarith
      · exfalso
        linarith
      · exfalso
        linarith [show b = -1 from hb]
      · refine ⟨0, 4 - a, ?_, by linarith, ?_⟩
        · have : a ≠ 4 := fun e => hpB (Or.inl (Prod.ext e hb))
          have : a < 4 := lt_of_le_of_ne ha this
          linarith
        · simp [brPt, show b = 1 from hb]
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq
      rcases hp with ⟨h0, h5, hb⟩ | ⟨ha | ha, -⟩ | ⟨-, ha, hb | hb⟩
      · exfalso
        linarith
      · exfalso
        linarith
      · exfalso
        linarith
      · refine ⟨1, 4 - a, ?_, by linarith, ?_⟩
        · have : a ≠ 4 := fun e => hpB (Or.inr (Prod.ext e hb))
          have : a < 4 := lt_of_le_of_ne ha this
          linarith
        · simp [brPt, show b = -1 from hb]
      · exfalso
        linarith [show b = 1 from hb]

/-- The five arcs from `x = {(1,0), (3,0)}`: the tail, up and down at `(1,0)`, up and down at
`(3,0)`. -/
abbrev boxcP : Fin 5 → ℝ × ℝ := ![(1, 0), (1, 0), (1, 0), (3, 0), (3, 0)]

abbrev boxdP : Fin 5 → ℝ × ℝ := ![(-1, 0), (0, 1), (0, -1), (0, 1), (0, -1)]

theorem box_P_inj : ∀ i j t s, 0 < t → t ≤ 1 / 4 → 0 < s → s ≤ 1 / 4 →
    brPt (boxcP i) (boxdP i) t = brPt (boxcP j) (boxdP j) s → i = j ∧ t = s := by
  intro i j t s ht0 ht1 hs0 hs1 h
  fin_cases i <;> fin_cases j <;> simp [brPt, Prod.ext_iff] at h ⊢ <;> linarith

theorem box_P_notMem : ∀ i t, 0 < t → t ≤ 1 / 4 → brPt (boxcP i) (boxdP i) t ∉ boxP := by
  intro i t ht0 ht1 h
  fin_cases i <;> rcases h with e | e <;> simp [brPt, Prod.ext_iff] at e <;> linarith

theorem box_P_X : ∀ i t, 0 ≤ t → t ≤ 1 / 4 → brPt (boxcP i) (boxdP i) t ∈ boxX := by
  intro i t ht0 ht1
  fin_cases i
  · exact Or.inl ⟨by simp [brPt]; linarith, by simp [brPt]; linarith, by simp [brPt]⟩
  · exact Or.inr (Or.inl ⟨Or.inl (by simp [brPt]), by simp [brPt]; linarith,
      by simp [brPt]; linarith⟩)
  · exact Or.inr (Or.inl ⟨Or.inl (by simp [brPt]), by simp [brPt]; linarith,
      by simp [brPt]; linarith⟩)
  · exact Or.inr (Or.inl ⟨Or.inr (by simp [brPt]), by simp [brPt]; linarith,
      by simp [brPt]; linarith⟩)
  · exact Or.inr (Or.inl ⟨Or.inr (by simp [brPt]), by simp [brPt]; linarith,
      by simp [brPt]; linarith⟩)

theorem box_P_cov : ∀ p ∈ boxX, p ∉ boxP → infDist p boxP < 1 / 4 →
    ∃ i t, 0 < t ∧ t < 1 / 4 ∧ p = brPt (boxcP i) (boxdP i) t := by
  rintro ⟨a, b⟩ hp hpP hd
  obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨(1, 0), Or.inl rfl⟩).1 hd
  rcases hq with rfl | rfl
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq
    rcases hp with ⟨h0, h5, hb⟩ | ⟨ha | ha, -⟩ | ⟨-, -, hb | hb⟩
    · have : a ≠ 1 := fun e => hpP (Or.inl (Prod.ext e hb))
      have : a < 1 := lt_of_le_of_ne h5 this
      exact ⟨0, 1 - a, by linarith, by linarith, by simp [brPt, show b = 0 from hb]⟩
    · rcases lt_trichotomy b 0 with hb | hb | hb
      · exact ⟨2, -b, by linarith, by linarith, by simp [brPt, show a = 1 from ha]⟩
      · exact absurd (Or.inl (Prod.ext ha hb)) hpP
      · exact ⟨1, b, hb, by linarith, by simp [brPt, show a = 1 from ha]⟩
    · exfalso
      linarith [show a = 3 from ha]
    · exfalso
      linarith [show b = -1 from hb]
    · exfalso
      linarith [show b = 1 from hb]
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq
    rcases hp with ⟨h0, h5, hb⟩ | ⟨ha | ha, -⟩ | ⟨-, -, hb | hb⟩
    · exfalso
      linarith
    · exfalso
      linarith [show a = 1 from ha]
    · rcases lt_trichotomy b 0 with hb | hb | hb
      · exact ⟨4, -b, by linarith, by linarith, by simp [brPt, show a = 3 from ha]⟩
      · exact absurd (Or.inr (Prod.ext ha hb)) hpP
      · exact ⟨3, b, hb, by linarith, by simp [brPt, show a = 3 from ha]⟩
    · exfalso
      linarith [show b = -1 from hb]
    · exfalso
      linarith [show b = 1 from hb]

theorem box_regImm_P : RegImm boxX boxP :=
  regImm_of_segments boxcP boxdP (by norm_num : (0 : ℝ) < 1 / 4) (Or.inl rfl)
    box_P_lieu.1 (toFinite _).isClosed
    (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (fun i => by fin_cases i <;> norm_num) box_P_X box_P_inj box_P_notMem box_P_cov

noncomputable abbrev boxcY : Fin 6 → ℝ × ℝ :=
  ![(1, -1 / 2), (1, -1 / 2), (3, -1 / 2), (3, -1 / 2), (7 / 2, 1), (7 / 2, 1)]

abbrev boxdY : Fin 6 → ℝ × ℝ := ![(0, 1), (0, -1), (0, 1), (0, -1), (-1, 0), (1, 0)]

theorem box_Y_X : ∀ i t, 0 ≤ t → t ≤ 1 / 4 → brPt (boxcY i) (boxdY i) t ∈ boxX := by
  intro i t ht0 ht1
  fin_cases i
  · exact Or.inr (Or.inl ⟨Or.inl (by simp [brPt]), by simp [brPt]; linarith,
      by simp [brPt]; linarith⟩)
  · exact Or.inr (Or.inl ⟨Or.inl (by simp [brPt]), by simp [brPt]; linarith,
      by simp [brPt]; linarith⟩)
  · exact Or.inr (Or.inl ⟨Or.inr (by simp [brPt]), by simp [brPt]; linarith,
      by simp [brPt]; linarith⟩)
  · exact Or.inr (Or.inl ⟨Or.inr (by simp [brPt]), by simp [brPt]; linarith,
      by simp [brPt]; linarith⟩)
  · exact Or.inr (Or.inr ⟨by simp [brPt]; linarith, by simp [brPt]; linarith,
      Or.inr (by simp [brPt])⟩)
  · exact Or.inr (Or.inr ⟨by simp [brPt]; linarith, by simp [brPt]; linarith,
      Or.inr (by simp [brPt])⟩)

theorem box_Y_inj : ∀ i j t s, 0 < t → t ≤ 1 / 4 → 0 < s → s ≤ 1 / 4 →
    brPt (boxcY i) (boxdY i) t = brPt (boxcY j) (boxdY j) s → i = j ∧ t = s := by
  intro i j t s ht0 ht1 hs0 hs1 h
  fin_cases i <;> fin_cases j <;> simp [brPt, Prod.ext_iff] at h ⊢ <;> linarith

theorem box_Y_notMem : ∀ i t, 0 < t → t ≤ 1 / 4 → brPt (boxcY i) (boxdY i) t ∉ boxY := by
  intro i t ht0 ht1 h
  fin_cases i <;> rcases h with e | e | e <;> simp [brPt, Prod.ext_iff] at e <;> linarith

theorem box_Y_cov : ∀ p ∈ boxX, p ∉ boxY → infDist p boxY < 1 / 4 →
    ∃ i t, 0 < t ∧ t < 1 / 4 ∧ p = brPt (boxcY i) (boxdY i) t := by
  rintro ⟨a, b⟩ hp hpC hd
  obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨_, Or.inl rfl⟩).1 hd
  rcases hq with rfl | rfl | rfl <;> obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq <;>
    rcases hp with ⟨h0, h5, hb⟩ | ⟨ha | ha, -⟩ | ⟨-, -, hb | hb⟩
  -- the point (1, -1 / 2)
  · exfalso
    linarith [show b = 0 from hb]
  · rcases lt_trichotomy b (-1 / 2) with hb | hb | hb
    · exact ⟨1, -1 / 2 - b, by linarith, by linarith, by simp [brPt, show a = 1 from ha]⟩
    · exact absurd (Or.inl (Prod.ext ha hb)) hpC
    · exact ⟨0, b - (-1 / 2), by linarith, by linarith, by simp [brPt, show a = 1 from ha]⟩
  · exfalso
    linarith [show a = 3 from ha]
  · exfalso
    linarith [show b = -1 from hb]
  · exfalso
    linarith [show b = 1 from hb]
  -- the point (3, -1 / 2)
  · exfalso
    linarith [show b = 0 from hb]
  · exfalso
    linarith [show a = 1 from ha]
  · rcases lt_trichotomy b (-1 / 2) with hb | hb | hb
    · exact ⟨3, -1 / 2 - b, by linarith, by linarith, by simp [brPt, show a = 3 from ha]⟩
    · exact absurd (Or.inr (Or.inl (Prod.ext ha hb))) hpC
    · exact ⟨2, b - (-1 / 2), by linarith, by linarith, by simp [brPt, show a = 3 from ha]⟩
  · exfalso
    linarith [show b = -1 from hb]
  · exfalso
    linarith [show b = 1 from hb]
  -- the point (7/2, 1)
  · exfalso
    linarith
  · exfalso
    linarith [show a = 1 from ha]
  · exfalso
    linarith [show a = 3 from ha]
  · exfalso
    linarith [show b = -1 from hb]
  · rcases lt_trichotomy a (7 / 2) with ha | ha | ha
    · exact ⟨4, 7 / 2 - a, by linarith, by linarith, by simp [brPt, show b = 1 from hb]⟩
    · exact absurd (Or.inr (Or.inr (Prod.ext ha hb))) hpC
    · exact ⟨5, a - 7 / 2, by linarith, by linarith, by simp [brPt, show b = 1 from hb]⟩

theorem box_regImm_Y : RegImm boxX boxY :=
  regImm_of_segments boxcY boxdY (by norm_num : (0 : ℝ) < 1 / 4) (Or.inl rfl)
    box_Y_lieu.1 (toFinite _).isClosed
    (fun i => by
      fin_cases i <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    (fun i => by fin_cases i <;> norm_num) box_Y_X box_Y_inj box_Y_notMem box_Y_cov

noncomputable abbrev boxcZ : Fin 6 → ℝ × ℝ :=
  ![(1, 1 / 2), (1, 1 / 2), (3, 1 / 2), (3, 1 / 2), (7 / 2, -1), (7 / 2, -1)]

abbrev boxdZ : Fin 6 → ℝ × ℝ := ![(0, 1), (0, -1), (0, 1), (0, -1), (-1, 0), (1, 0)]

theorem box_Z_X : ∀ i t, 0 ≤ t → t ≤ 1 / 4 → brPt (boxcZ i) (boxdZ i) t ∈ boxX := by
  intro i t ht0 ht1
  fin_cases i
  · exact Or.inr (Or.inl ⟨Or.inl (by simp [brPt]), by simp [brPt]; linarith,
      by simp [brPt]; linarith⟩)
  · exact Or.inr (Or.inl ⟨Or.inl (by simp [brPt]), by simp [brPt]; linarith,
      by simp [brPt]; linarith⟩)
  · exact Or.inr (Or.inl ⟨Or.inr (by simp [brPt]), by simp [brPt]; linarith,
      by simp [brPt]; linarith⟩)
  · exact Or.inr (Or.inl ⟨Or.inr (by simp [brPt]), by simp [brPt]; linarith,
      by simp [brPt]; linarith⟩)
  · exact Or.inr (Or.inr ⟨by simp [brPt]; linarith, by simp [brPt]; linarith,
      Or.inl (by simp [brPt])⟩)
  · exact Or.inr (Or.inr ⟨by simp [brPt]; linarith, by simp [brPt]; linarith,
      Or.inl (by simp [brPt])⟩)

theorem box_Z_inj : ∀ i j t s, 0 < t → t ≤ 1 / 4 → 0 < s → s ≤ 1 / 4 →
    brPt (boxcZ i) (boxdZ i) t = brPt (boxcZ j) (boxdZ j) s → i = j ∧ t = s := by
  intro i j t s ht0 ht1 hs0 hs1 h
  fin_cases i <;> fin_cases j <;> simp [brPt, Prod.ext_iff] at h ⊢ <;> linarith

theorem box_Z_notMem : ∀ i t, 0 < t → t ≤ 1 / 4 → brPt (boxcZ i) (boxdZ i) t ∉ boxZ := by
  intro i t ht0 ht1 h
  fin_cases i <;> rcases h with e | e | e <;> simp [brPt, Prod.ext_iff] at e <;> linarith

theorem box_Z_cov : ∀ p ∈ boxX, p ∉ boxZ → infDist p boxZ < 1 / 4 →
    ∃ i t, 0 < t ∧ t < 1 / 4 ∧ p = brPt (boxcZ i) (boxdZ i) t := by
  rintro ⟨a, b⟩ hp hpC hd
  obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨_, Or.inl rfl⟩).1 hd
  rcases hq with rfl | rfl | rfl <;> obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq <;>
    rcases hp with ⟨h0, h5, hb⟩ | ⟨ha | ha, -⟩ | ⟨-, -, hb | hb⟩
  -- the point (1, 1 / 2)
  · exfalso
    linarith [show b = 0 from hb]
  · rcases lt_trichotomy b (1 / 2) with hb | hb | hb
    · exact ⟨1, 1 / 2 - b, by linarith, by linarith, by simp [brPt, show a = 1 from ha]⟩
    · exact absurd (Or.inl (Prod.ext ha hb)) hpC
    · exact ⟨0, b - (1 / 2), by linarith, by linarith, by simp [brPt, show a = 1 from ha]⟩
  · exfalso
    linarith [show a = 3 from ha]
  · exfalso
    linarith [show b = -1 from hb]
  · exfalso
    linarith [show b = 1 from hb]
  -- the point (3, 1 / 2)
  · exfalso
    linarith [show b = 0 from hb]
  · exfalso
    linarith [show a = 1 from ha]
  · rcases lt_trichotomy b (1 / 2) with hb | hb | hb
    · exact ⟨3, 1 / 2 - b, by linarith, by linarith, by simp [brPt, show a = 3 from ha]⟩
    · exact absurd (Or.inr (Or.inl (Prod.ext ha hb))) hpC
    · exact ⟨2, b - (1 / 2), by linarith, by linarith, by simp [brPt, show a = 3 from ha]⟩
  · exfalso
    linarith [show b = -1 from hb]
  · exfalso
    linarith [show b = 1 from hb]
  -- the point (7/2, -1)
  · exfalso
    linarith
  · exfalso
    linarith [show a = 1 from ha]
  · exfalso
    linarith [show a = 3 from ha]
  · rcases lt_trichotomy a (7 / 2) with ha | ha | ha
    · exact ⟨4, 7 / 2 - a, by linarith, by linarith, by simp [brPt, show b = -1 from hb]⟩
    · exact absurd (Or.inr (Or.inr (Prod.ext ha hb))) hpC
    · exact ⟨5, a - 7 / 2, by linarith, by linarith, by simp [brPt, show b = -1 from hb]⟩
  · exfalso
    linarith [show b = 1 from hb]

theorem box_regImm_Z : RegImm boxX boxZ :=
  regImm_of_segments boxcZ boxdZ (by norm_num : (0 : ℝ) < 1 / 4) (Or.inl rfl)
    box_Z_lieu.1 (toFinite _).isClosed
    (fun i => by
      fin_cases i <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    (fun i => by fin_cases i <;> norm_num) box_Z_X box_Z_inj box_Z_notMem box_Z_cov

theorem box_regImm_P_Y : RegImm (xSide boxX boxY boxA) boxP := by
  rw [box_Y_lieu.xSide_eq, box_split_Y.side_eq_left]
  have hnY : ∀ i t, 0 ≤ t → t ≤ 1 / 4 → brPt (boxcP i) (boxdP i) t ∉ boxY := by
    intro i t ht0 ht1 h
    fin_cases i <;> rcases h with e | e | e <;> simp [brPt, Prod.ext_iff] at e <;> linarith
  have hbY : ∀ i t, 0 ≤ t → t ≤ 1 / 4 → brPt (boxcP i) (boxdP i) t ∈ boxUAY := by
    intro i t ht0 ht1
    refine ⟨⟨box_P_X i t ht0 ht1, hnY i t ht0 ht1⟩, ?_, ?_⟩ <;> fin_cases i <;> simp [brPt] <;>
      linarith
  refine regImm_of_segments boxcP boxdP (by norm_num : (0 : ℝ) < 1 / 4) (Or.inl rfl) ?_
    (toFinite _).isClosed
    (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (fun i => by fin_cases i <;> norm_num) (fun i t h0 h1 => Or.inl (hbY i t h0 h1))
    box_P_inj box_P_notMem ?_
  · rintro p (rfl | rfl)
    · exact Or.inl (by simpa [brPt] using hbY 0 0 le_rfl (by norm_num))
    · exact Or.inl (by simpa [brPt] using hbY 3 0 le_rfl (by norm_num))
  · rintro p (⟨⟨hpX, -⟩, -⟩ | hpY) hpP hd
    · exact box_P_cov p hpX hpP hd
    · exfalso
      obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨(1, 0), Or.inl rfl⟩).1 hd
      rcases hpY with rfl | rfl | rfl <;> rcases hq with rfl | rfl <;>
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq <;> linarith

theorem box_regImm_P_Z : RegImm (xSide boxX boxZ boxA) boxP := by
  rw [box_Z_lieu.xSide_eq, box_split_Z.side_eq_left]
  have hnZ : ∀ i t, 0 ≤ t → t ≤ 1 / 4 → brPt (boxcP i) (boxdP i) t ∉ boxZ := by
    intro i t ht0 ht1 h
    fin_cases i <;> rcases h with e | e | e <;> simp [brPt, Prod.ext_iff] at e <;> linarith
  have hbZ : ∀ i t, 0 ≤ t → t ≤ 1 / 4 → brPt (boxcP i) (boxdP i) t ∈ boxUAZ := by
    intro i t ht0 ht1
    refine ⟨⟨box_P_X i t ht0 ht1, hnZ i t ht0 ht1⟩, ?_, ?_⟩ <;> fin_cases i <;> simp [brPt] <;>
      linarith
  refine regImm_of_segments boxcP boxdP (by norm_num : (0 : ℝ) < 1 / 4) (Or.inl rfl) ?_
    (toFinite _).isClosed
    (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (fun i => by fin_cases i <;> norm_num) (fun i t h0 h1 => Or.inl (hbZ i t h0 h1))
    box_P_inj box_P_notMem ?_
  · rintro p (rfl | rfl)
    · exact Or.inl (by simpa [brPt] using hbZ 0 0 le_rfl (by norm_num))
    · exact Or.inl (by simpa [brPt] using hbZ 3 0 le_rfl (by norm_num))
  · rintro p (⟨⟨hpX, -⟩, -⟩ | hpZ) hpP hd
    · exact box_P_cov p hpX hpP hd
    · exfalso
      obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨(1, 0), Or.inl rfl⟩).1 hd
      rcases hpZ with rfl | rfl | rfl <;> rcases hq with rfl | rfl <;>
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq <;> linarith

theorem box_regImm_Y_P : RegImm (xSide boxX boxP boxB) boxY := by
  rw [box_P_lieu.symm.xSide_eq, box_split_P.side_eq_right]
  have hb : ∀ i t, 0 ≤ t → t ≤ 1 / 4 → brPt (boxcY i) (boxdY i) t ∈ boxUBP := by
    intro i t ht0 ht1
    refine ⟨⟨box_Y_X i t ht0 ht1, ?_⟩, Or.inr fun e => ?_⟩
    · fin_cases i <;> rintro (e | e) <;> simp [brPt, Prod.ext_iff] at e <;> linarith
    · fin_cases i <;> simp [brPt] at e <;> linarith
  refine regImm_of_segments boxcY boxdY (by norm_num : (0 : ℝ) < 1 / 4) (Or.inl rfl) ?_
    (toFinite _).isClosed
    (fun i => by
      fin_cases i <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    (fun i => by fin_cases i <;> norm_num) (fun i t h0 h1 => Or.inl (hb i t h0 h1))
    box_Y_inj box_Y_notMem ?_
  · rintro p (rfl | rfl | rfl)
    · exact Or.inl (by simpa [brPt] using hb 0 0 le_rfl (by norm_num))
    · exact Or.inl (by simpa [brPt] using hb 2 0 le_rfl (by norm_num))
    · exact Or.inl (by simpa [brPt] using hb 4 0 le_rfl (by norm_num))
  · rintro p (⟨⟨hpX, -⟩, -⟩ | hpP) hpY hd
    · exact box_Y_cov p hpX hpY hd
    · exfalso
      obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨_, Or.inl rfl⟩).1 hd
      rcases hpP with rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq <;> linarith

theorem box_regImm_Z_P : RegImm (xSide boxX boxP boxB) boxZ := by
  rw [box_P_lieu.symm.xSide_eq, box_split_P.side_eq_right]
  have hb : ∀ i t, 0 ≤ t → t ≤ 1 / 4 → brPt (boxcZ i) (boxdZ i) t ∈ boxUBP := by
    intro i t ht0 ht1
    refine ⟨⟨box_Z_X i t ht0 ht1, ?_⟩, Or.inr fun e => ?_⟩
    · fin_cases i <;> rintro (e | e) <;> simp [brPt, Prod.ext_iff] at e <;> linarith
    · fin_cases i <;> simp [brPt] at e <;> linarith
  refine regImm_of_segments boxcZ boxdZ (by norm_num : (0 : ℝ) < 1 / 4) (Or.inl rfl) ?_
    (toFinite _).isClosed
    (fun i => by
      fin_cases i <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    (fun i => by fin_cases i <;> norm_num) (fun i t h0 h1 => Or.inl (hb i t h0 h1))
    box_Z_inj box_Z_notMem ?_
  · rintro p (rfl | rfl | rfl)
    · exact Or.inl (by simpa [brPt] using hb 0 0 le_rfl (by norm_num))
    · exact Or.inl (by simpa [brPt] using hb 2 0 le_rfl (by norm_num))
    · exact Or.inl (by simpa [brPt] using hb 4 0 le_rfl (by norm_num))
  · rintro p (⟨⟨hpX, -⟩, -⟩ | hpP) hpZ hd
    · exact box_Z_cov p hpX hpZ hd
    · exfalso
      obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨_, Or.inl rfl⟩).1 hd
      rcases hpP with rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq <;> linarith

/-- The frame with a tail is a faille: its ends are regularly immersed. -/
theorem box_faille_reg : Faille boxX boxA boxB := ⟨box_faille, box_regImm_A, box_regImm_B⟩

/-- **Page 9, b) is false, for the lieux of page 6** (those of the page): in the frame with a
tail, a faille, the lieux `y` and `z` lie above `x`, and no lieu lies strictly above `x` and below
both. The regular immersions that `not_propP9Page_box` assumed are proved here
(`regImm_of_segments`). -/
@[montpellier "156-2, 9"]
theorem propP9Page_box_false : Faille boxX boxA boxB ∧ ¬ PropP9Page boxX boxA boxB :=
  ⟨box_faille_reg, not_propP9Page_box box_regImm_P box_regImm_Y box_regImm_Z box_regImm_P_Y
    box_regImm_P_Z⟩

/-- **Page 9, b′) is false, for the lieux of page 6**: the frame with a tail oriented from `B` to
`A`, where the lieux `y` and `z` lie below `x` and no lieu lies strictly below `x` and above
both. -/
@[montpellier "156-2, 9"]
theorem propP9Page_box_swap_false : Faille boxX boxB boxA ∧ ¬ PropP9Page boxX boxB boxA := by
  have hF := box_faille
  refine ⟨⟨hF.symm, box_regImm_B, box_regImm_A⟩, fun h => ?_⟩
  obtain ⟨-, -, -, hb', -⟩ := h
  have hP : IsLieu boxX boxA boxB boxP := Or.inr (Or.inr box_P_lieu)
  have reg : ∀ {D}, IsLieuInt boxX boxA boxB D → LieuLe boxX boxA boxB boxP D →
      RegImm (xSide boxX boxP boxB) D → LieuLeReg boxX boxB boxA D boxP := by
    intro D hD hle hR
    have hle' := (lieuLe_swap_iff hF (Or.inr (Or.inr hD)) hP).2 hle
    unfold LieuLe lieuxF at hle'
    unfold LieuLeReg lieuxFReg
    rw [ite_eq_right (box_P_lieu.ne_right hF), ite_eq_right (box_P_lieu.ne_left hF)] at hle' ⊢
    exact ⟨hle', Or.inr (Or.inr hR)⟩
  obtain ⟨w, hw, ⟨h1, h1'⟩, h2, h3⟩ := hb' boxP
    ⟨IsLieu.symm hP, Or.inr (Or.inr box_regImm_P)⟩ (box_P_lieu.ne_right hF)
    boxY ⟨IsLieu.symm (Or.inr (Or.inr box_Y_lieu) : IsLieu boxX boxA boxB boxY),
      Or.inr (Or.inr box_regImm_Y)⟩
    boxZ ⟨IsLieu.symm (Or.inr (Or.inr box_Z_lieu) : IsLieu boxX boxA boxB boxZ),
      Or.inr (Or.inr box_regImm_Z)⟩
    ⟨reg box_Y_lieu box_P_le_Y box_regImm_Y_P, Ne.symm box_P_ne_Y⟩
    ⟨reg box_Z_lieu box_P_le_Z box_regImm_Z_P, Ne.symm box_P_ne_Z⟩
  have hw' : IsLieu boxX boxA boxB w := IsLieu.symm hw.1
  exact box_no_common hw' ((lieuLe_swap_iff hF hw' hP).1 (lieuLeReg_lieuLe h1)) (Ne.symm h1')
    ((lieuLe_swap_iff hF (Or.inr (Or.inr box_Y_lieu)) hw').1 (lieuLeReg_lieuLe h2))
    ((lieuLe_swap_iff hF (Or.inr (Or.inr box_Z_lieu)) hw').1 (lieuLeReg_lieuLe h3))

/-- **The Proposition of page 9 is false**: the frame with a tail is a faille whose lieux do not
satisfy b) (`propP9Page_box_false`). -/
@[montpellier "156-2, 9"]
theorem propP9_false : ¬ PropP9 (ℝ × ℝ) := fun h =>
  propP9Page_box_false.2 (h boxX boxA boxB box_faille_reg)

end Star

section Cross

open Metric

/-! ### Page 9, c) (density) fails: a cross

The cross `crsX = [-2,2] × {0} ∪ {0} × [-1,1]`, ends `A = {(-2,0)}`, `B = {(2,0)}`. The lieu
`x = {(-1,0), (0,1)}` holds the free end `(0,1)` of the upper branch, the lieu
`y = {(0,-1), (1,0)}` the free end `(0,-1)` of the lower one, and `x < y`. A lieu `z` with
`x < z < y` would have `(0,1)` on its side of `A` and `(0,-1)` off it; it would then meet the
vertical branch, and cut off a piece of it that reaches neither end. -/

/-- The cross. -/
abbrev crsX : Set (ℝ × ℝ) :=
  {p | (-2 ≤ p.1 ∧ p.1 ≤ 2 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1)}

/-- The end `A = {(-2,0)}`. -/
abbrev crsA : Set (ℝ × ℝ) := {(-2, 0)}

/-- The end `B = {(2,0)}`. -/
abbrev crsB : Set (ℝ × ℝ) := {(2, 0)}

/-- The lieu `x = {(-1,0), (0,1)}`. -/
abbrev crsP : Set (ℝ × ℝ) := {(-1, 0), (0, 1)}

/-- The lieu `y = {(0,-1), (1,0)}`. -/
abbrev crsY : Set (ℝ × ℝ) := {(0, -1), (1, 0)}

/-- The side of `A` for `x`. -/
abbrev crsUAP : Set (ℝ × ℝ) := (crsX \ crsP) ∩ {p | p.1 < -1}

/-- The side of `B` for `x`. -/
abbrev crsUBP : Set (ℝ × ℝ) := (crsX \ crsP) ∩ {p | -1 < p.1}

/-- The side of `A` for `y`. -/
abbrev crsUAY : Set (ℝ × ℝ) := (crsX \ crsY) ∩ {p | p.1 < 1 ∧ -1 < p.2}

/-- The side of `B` for `y`. -/
abbrev crsUBY : Set (ℝ × ℝ) := (crsX \ crsY) ∩ {p | 1 < p.1}

/-- The cross is preconnected around `(0,0)`. -/
theorem crs_conn {I J : Set ℝ} (hI : IsPreconnected I) (hJ : IsPreconnected J) (hI0 : (0 : ℝ) ∈ I)
    (hJ0 : (0 : ℝ) ∈ J) : IsPreconnected (I ×ˢ {(0 : ℝ)} ∪ {(0 : ℝ)} ×ˢ J) :=
  (hI.prod isPreconnected_singleton).union (0, 0) (mk_mem_prod hI0 rfl) (mk_mem_prod rfl hJ0)
    (isPreconnected_singleton.prod hJ)

theorem crs_faille : FailleABC crsX crsA crsB := by
  have hA : ((-2 : ℝ), (0 : ℝ)) ∈ crsX := Or.inl ⟨le_rfl, by norm_num, rfl⟩
  have hB : ((2 : ℝ), (0 : ℝ)) ∈ crsX := Or.inl ⟨by norm_num, le_rfl, rfl⟩
  refine ⟨singleton_subset_iff.2 hA, singleton_subset_iff.2 hB,
    ⟨relClosed_of_isClosed isClosed_singleton, relClosed_of_isClosed isClosed_singleton,
      not_relOpen_singleton hA ?_, not_relOpen_singleton hB ?_⟩,
    disjoint_singleton.2 fun e => by norm_num [Prod.ext_iff] at e, ⟨?_, ?_⟩⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hm : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
    refine ⟨(-2 + min (ε / 2) 1, 0), ⟨Or.inl ⟨by linarith, by linarith [min_le_right (ε / 2) 1],
      rfl⟩, fun e => hm.ne' (by linarith [tee_fst e])⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, show (-2 : ℝ) -
      (-2 + min (ε / 2) 1) = -min (ε / 2) 1 by ring, abs_neg, abs_of_pos hm, max_eq_left hm.le]
    linarith [min_le_left (ε / 2) 1]
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hm : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
    refine ⟨(2 - min (ε / 2) 1, 0), ⟨Or.inl ⟨by linarith [min_le_right (ε / 2) 1], by linarith,
      rfl⟩, fun e => hm.ne' (by linarith [tee_fst e])⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_sub_cancel,
      abs_of_pos hm, max_eq_left hm.le]
    linarith [min_le_left (ε / 2) 1]
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ioc (-2) 2 ×ˢ {0} ∪ {0} ×ˢ Icc (-1) 1)
      ?_ ?_ (crs_conn isPreconnected_Ioc isPreconnected_Icc ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩) ⟨(2, 0), Or.inl ⟨⟨by norm_num, le_rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h0, h1, hb⟩ | ⟨ha, hb1, hb2⟩, hA'⟩
      · exact Or.inl ⟨⟨lt_of_le_of_ne h0 fun e => hA' (Prod.ext e.symm hb), h1⟩, hb⟩
      · exact Or.inr ⟨ha, hb1, hb2⟩
    · rintro ⟨a, b⟩ (⟨⟨h0, h1⟩, hb⟩ | ⟨ha, hb1, hb2⟩)
      · exact ⟨Or.inl ⟨h0.le, h1, hb⟩, fun e => h0.ne' (tee_fst e)⟩
      · exact ⟨Or.inr ⟨ha, hb1, hb2⟩, fun e => by
          linarith [tee_fst e, show a = 0 from ha]⟩
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ico (-2) 2 ×ˢ {0} ∪ {0} ×ˢ Icc (-1) 1)
      ?_ ?_ (crs_conn isPreconnected_Ico isPreconnected_Icc ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩) ⟨(-2, 0), Or.inl ⟨⟨le_rfl, by norm_num⟩, rfl⟩, rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h0, h1, hb⟩ | ⟨ha, hb1, hb2⟩, hB'⟩
      · exact Or.inl ⟨⟨h0, lt_of_le_of_ne h1 fun e => hB' (Prod.ext e hb)⟩, hb⟩
      · exact Or.inr ⟨ha, hb1, hb2⟩
    · rintro ⟨a, b⟩ (⟨⟨h0, h1⟩, hb⟩ | ⟨ha, hb1, hb2⟩)
      · exact ⟨Or.inl ⟨h0, h1.le, hb⟩, fun e => h1.ne (tee_fst e)⟩
      · exact ⟨Or.inr ⟨ha, hb1, hb2⟩, fun e => by
          linarith [tee_fst e, show a = 0 from ha]⟩

theorem crs_split_P : IsSplit crsX crsA crsB crsP crsUAP crsUBP := by
  refine ⟨?_, ?_, ⟨{p | p.1 < -1}, isOpen_lt continuous_fst continuous_const,
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩,
    ⟨{p | -1 < p.1}, isOpen_lt continuous_const continuous_fst,
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩, ?_, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · rintro ⟨h, hP⟩
      rcases lt_trichotomy a (-1) with ha | ha | ha
      · exact Or.inl ⟨⟨h, hP⟩, ha⟩
      · exfalso
        rcases h with ⟨-, -, hb⟩ | ⟨h0, -⟩
        · exact hP (Or.inl (Prod.ext ha hb))
        · linarith [show a = 0 from h0]
      · exact Or.inr ⟨⟨h, hP⟩, ha⟩
  · rw [disjoint_left]
    rintro ⟨a, b⟩ ⟨-, ha⟩ ⟨-, hb⟩
    exact absurd (lt_trans (show -1 < a from hb) (show a < -1 from ha)) (lt_irrefl _)
  · rintro p rfl
    exact ⟨⟨Or.inl ⟨le_rfl, by norm_num, rfl⟩, by
      rintro (e | e) <;> norm_num [Prod.ext_iff] at e⟩, show (-2 : ℝ) < -1 by norm_num⟩
  · rintro p rfl
    exact ⟨⟨Or.inl ⟨by norm_num, le_rfl, rfl⟩, by
      rintro (e | e) <;> norm_num [Prod.ext_iff] at e⟩, show (-1 : ℝ) < 2 by norm_num⟩
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ico (-2) (-1) ×ˢ {0}) ?_ ?_
      (isPreconnected_Ico.prod isPreconnected_singleton)
      ⟨(-2, 0), ⟨⟨le_rfl, by norm_num⟩, rfl⟩, rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h, -⟩, ha⟩
      have ha' : a < -1 := ha
      rcases h with ⟨h0, -, hb⟩ | ⟨h1, -⟩
      · exact ⟨⟨h0, ha'⟩, hb⟩
      · linarith [show a = 0 from h1]
    · rintro ⟨a, b⟩ ⟨⟨h0, h1⟩, hb⟩
      exact ⟨⟨Or.inl ⟨h0, by linarith, hb⟩, by rintro (e | e) <;> linarith [tee_fst e]⟩, h1⟩
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ioc (-1) 2 ×ˢ {0} ∪ {0} ×ˢ Ico (-1) 1)
      ?_ ?_ (crs_conn isPreconnected_Ioc isPreconnected_Ico ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩) ⟨(2, 0), Or.inl ⟨⟨by norm_num, le_rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h, hP⟩, ha⟩
      have ha' : -1 < a := ha
      rcases h with ⟨-, h1, hb⟩ | ⟨h0, hb1, hb2⟩
      · exact Or.inl ⟨⟨ha', h1⟩, hb⟩
      · exact Or.inr ⟨h0, hb1, lt_of_le_of_ne hb2 fun e => hP (Or.inr (Prod.ext h0 e))⟩
    · rintro ⟨a, b⟩ (⟨⟨h0, h1⟩, hb⟩ | ⟨ha, hb1, hb2⟩)
      · exact ⟨⟨Or.inl ⟨by linarith, h1, hb⟩, by
          rintro (e | e) <;> linarith [tee_fst e, tee_snd e, show b = 0 from hb]⟩, h0⟩
      · refine ⟨⟨Or.inr ⟨ha, hb1, hb2.le⟩, by
          rintro (e | e) <;> linarith [tee_fst e, tee_snd e, show a = 0 from ha]⟩, ?_⟩
        change -1 < a
        rw [show a = 0 from ha]
        norm_num

theorem crs_P_lieu : IsLieuInt crsX crsA crsB crsP :=
  ⟨by
    rintro p (rfl | rfl)
    · exact Or.inl ⟨by norm_num, by norm_num, rfl⟩
    · exact Or.inr ⟨rfl, by norm_num, le_rfl⟩,
    relClosed_of_isClosed (toFinite _).isClosed, _, _, crs_split_P⟩

theorem crs_split_Y : IsSplit crsX crsA crsB crsY crsUAY crsUBY := by
  refine ⟨?_, ?_, ⟨{p | p.1 < 1} ∩ {p | -1 < p.2},
      (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd),
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩,
    ⟨{p | 1 < p.1}, isOpen_lt continuous_const continuous_fst,
      fun p hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩, ?_, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · rintro ⟨h, hY⟩
      rcases lt_trichotomy a 1 with ha | ha | ha
      · refine Or.inl ⟨⟨h, hY⟩, ha, ?_⟩
        change -1 < b
        rcases h with ⟨-, -, hb⟩ | ⟨h0, hb1, -⟩
        · rw [show b = 0 from hb]
          norm_num
        · exact lt_of_le_of_ne hb1 fun e => hY (Or.inl (Prod.ext h0 e.symm))
      · exfalso
        rcases h with ⟨-, -, hb⟩ | ⟨h0, -⟩
        · exact hY (Or.inr (Prod.ext ha hb))
        · linarith [show a = 0 from h0]
      · exact Or.inr ⟨⟨h, hY⟩, ha⟩
  · rw [disjoint_left]
    rintro ⟨a, b⟩ ⟨-, ha, -⟩ ⟨-, hb⟩
    exact absurd (lt_trans (show 1 < a from hb) (show a < 1 from ha)) (lt_irrefl _)
  · rintro p rfl
    exact ⟨⟨Or.inl ⟨le_rfl, by norm_num, rfl⟩, by
      rintro (e | e) <;> norm_num [Prod.ext_iff] at e⟩, show (-2 : ℝ) < 1 by norm_num,
      show (-1 : ℝ) < 0 by norm_num⟩
  · rintro p rfl
    exact ⟨⟨Or.inl ⟨by norm_num, le_rfl, rfl⟩, by
      rintro (e | e) <;> norm_num [Prod.ext_iff] at e⟩, show (1 : ℝ) < 2 by norm_num⟩
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ico (-2) 1 ×ˢ {0} ∪ {0} ×ˢ Ioc (-1) 1)
      ?_ ?_ (crs_conn isPreconnected_Ico isPreconnected_Ioc ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩) ⟨(-2, 0), Or.inl ⟨⟨le_rfl, by norm_num⟩, rfl⟩, rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h, -⟩, ha, hb'⟩
      have ha' : a < 1 := ha
      have hb'' : -1 < b := hb'
      rcases h with ⟨h0, -, hb⟩ | ⟨h0, -, hb2⟩
      · exact Or.inl ⟨⟨h0, ha'⟩, hb⟩
      · exact Or.inr ⟨h0, hb'', hb2⟩
    · rintro ⟨a, b⟩ (⟨⟨h0, h1⟩, hb⟩ | ⟨ha, hb1, hb2⟩)
      · exact ⟨⟨Or.inl ⟨h0, by linarith, hb⟩, by
          rintro (e | e) <;> linarith [tee_fst e, tee_snd e, show b = 0 from hb]⟩, h1,
          show -1 < b by rw [show b = 0 from hb]; norm_num⟩
      · refine ⟨⟨Or.inr ⟨ha, hb1.le, hb2⟩, by
          rintro (e | e) <;> linarith [tee_fst e, tee_snd e, show a = 0 from ha]⟩, ?_, hb1⟩
        change a < 1
        rw [show a = 0 from ha]
        norm_num
  · refine connMod_of_piece (singleton_nonempty _) (Y₁ := Ioc 1 2 ×ˢ {0}) ?_ ?_
      (isPreconnected_Ioc.prod isPreconnected_singleton)
      ⟨(2, 0), ⟨⟨by norm_num, le_rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨a, b⟩ ⟨⟨h, -⟩, ha⟩
      have ha' : 1 < a := ha
      rcases h with ⟨-, h1, hb⟩ | ⟨h0, -⟩
      · exact ⟨⟨ha', h1⟩, hb⟩
      · linarith [show a = 0 from h0]
    · rintro ⟨a, b⟩ ⟨⟨h0, h1⟩, hb⟩
      exact ⟨⟨Or.inl ⟨by linarith, h1, hb⟩, by rintro (e | e) <;> linarith [tee_fst e]⟩, h0⟩

theorem crs_Y_lieu : IsLieuInt crsX crsA crsB crsY :=
  ⟨by
    rintro p (rfl | rfl)
    · exact Or.inr ⟨rfl, le_rfl, by norm_num⟩
    · exact Or.inl ⟨by norm_num, by norm_num, rfl⟩,
    relClosed_of_isClosed (toFinite _).isClosed, _, _, crs_split_Y⟩

theorem crs_P_le_Y : LieuLe crsX crsA crsB crsP crsY := by
  rw [lieuLe_iff crs_faille (Or.inr (Or.inr crs_P_lieu)) (Or.inr (Or.inr crs_Y_lieu)),
    crs_split_Y.side_eq_left, crs_split_P.side_eq_left]
  refine Or.inr (Or.inr (Or.inr ⟨crs_P_lieu, crs_Y_lieu, ?_, ?_⟩))
  · rintro p (rfl | rfl)
    · exact ⟨⟨Or.inl ⟨by norm_num, by norm_num, rfl⟩, by
        rintro (e | e) <;> norm_num [Prod.ext_iff] at e⟩, by norm_num, by norm_num⟩
    · exact ⟨⟨Or.inr ⟨rfl, by norm_num, le_rfl⟩, by
        rintro (e | e) <;> norm_num [Prod.ext_iff] at e⟩, by norm_num, by norm_num⟩
  · rintro ⟨a, b⟩ ⟨⟨h, -⟩, ha⟩
    have ha' : a < -1 := ha
    have hb : b = 0 := by
      rcases h with ⟨-, -, hb⟩ | ⟨h1, -⟩
      · exact hb
      · exfalso
        linarith [show a = 0 from h1]
    exact ⟨⟨h, by rintro (e | e) <;> linarith [tee_fst e]⟩,
      show a < 1 by linarith, show -1 < b by linarith⟩

theorem crs_P_ne_Y : crsP ≠ crsY := fun e => by
  have : ((-1 : ℝ), (0 : ℝ)) ∈ crsY := e ▸ (Or.inl rfl : ((-1 : ℝ), (0 : ℝ)) ∈ crsP)
  rcases this with e | e <;> norm_num [Prod.ext_iff] at e

/-- **No lieu lies strictly between `x` and `y`.** Such a `w` has `(0,1)` (a point of `x`) on its
side of `A` and `(0,-1)` (a point of `y`) off it. If `w` met the upper branch, the part above
its highest point there would be open and closed in `X ∖ w` and reach neither end; likewise below
the lowest point on the lower branch. So `w` misses `{0} × [-1,1]`, which then lies on its side
of `A`, with `(0,-1)`. -/
theorem crs_no_between {W : Set (ℝ × ℝ)} (hW : IsLieu crsX crsA crsB W)
    (h1 : LieuLe crsX crsA crsB crsP W) (h1' : crsP ≠ W) (h2 : LieuLe crsX crsA crsB W crsY)
    (h2' : W ≠ crsY) : False := by
  have hF := crs_faille
  have hP : IsLieu crsX crsA crsB crsP := Or.inr (Or.inr crs_P_lieu)
  rw [lieuLe_iff hF hP hW] at h1
  rw [lieuLe_iff hF hW (Or.inr (Or.inr crs_Y_lieu)), crs_split_Y.side_eq_left] at h2
  rcases h1 with h1 | rfl | h1 | ⟨-, hW', hPW, -⟩
  · exact crs_P_lieu.ne_left hF h1
  · rcases h2 with h2 | h2 | h2 | ⟨h2, -⟩
    · exact hF.ne.symm h2
    · exact crs_Y_lieu.ne_right hF h2
    · exact crs_Y_lieu.ne_right hF h2.symm
    · exact h2.ne_right hF rfl
  · exact h1' h1
  rcases h2 with h2 | h2 | h2 | ⟨-, -, hWY, hWY'⟩
  · exact hW'.ne_left hF h2
  · exact crs_Y_lieu.ne_right hF h2
  · exact h2' h2
  have ha : ((0 : ℝ), (1 : ℝ)) ∈ side crsX W crsA := hPW (Or.inr rfl)
  have haW : ((0 : ℝ), (1 : ℝ)) ∉ W := (hW'.side_left_sub ha).2
  have hqW : ((0 : ℝ), (-1 : ℝ)) ∉ W := fun h => (hWY h).1.2 (Or.inl rfl)
  obtain ⟨K, hK, hKW⟩ := hW'.2.1
  have hv : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → (((0 : ℝ), t) ∈ K ↔ ((0 : ℝ), t) ∈ W) :=
    fun t h1 h2 => hKW _ (Or.inr ⟨rfl, h1, h2⟩)
  have hc : Continuous fun t : ℝ => ((0 : ℝ), t) := continuous_const.prodMk continuous_id
  have hnosplit := hW'.2.2
  have hup : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ((0 : ℝ), t) ∉ W := by
    intro t ht0 ht1 htW
    set T := Icc (0 : ℝ) 1 ∩ (fun t : ℝ => ((0 : ℝ), t)) ⁻¹' K with hT
    have hTc : IsClosed T := isClosed_Icc.inter (hK.preimage hc)
    have hTne : T.Nonempty := ⟨t, ⟨ht0, ht1⟩, (hv t (by linarith) ht1).2 htW⟩
    have hTb : BddAbove T := bddAbove_Icc.mono inter_subset_left
    obtain ⟨⟨hs0, hs1⟩, hsK⟩ := hTc.csSup_mem hTne hTb
    set s := sSup T
    have hsW : ((0 : ℝ), s) ∈ W := (hv s (by linarith) hs1).1 hsK
    have hs1' : s < 1 := lt_of_le_of_ne hs1 fun e => haW (e ▸ hsW)
    refine not_split_of_piece (Q := {p : ℝ × ℝ | p.1 = 0 ∧ s < p.2})
      ⟨{p : ℝ × ℝ | s < p.2}, isOpen_lt continuous_const continuous_snd, fun p hp => ?_⟩
      ⟨{p : ℝ × ℝ | p.1 = 0 ∧ s ≤ p.2},
        (isClosed_eq continuous_fst continuous_const).inter
          (isClosed_le continuous_const continuous_snd), fun p hp => ?_⟩
      ?_ ?_ (x := ((0 : ℝ), (1 : ℝ))) ⟨Or.inr ⟨rfl, by norm_num, le_rfl⟩, haW⟩ ⟨rfl, hs1'⟩
      hnosplit
    · constructor
      · intro h
        refine ⟨?_, h⟩
        rcases hp.1 with ⟨-, -, hb⟩ | ⟨h0, -⟩
        · exfalso
          have : s < p.2 := h
          linarith
        · exact h0
      · exact fun h => h.2
    · constructor
      · rintro ⟨h0, h⟩
        refine ⟨h0, lt_of_le_of_ne h fun e => hp.2 ?_⟩
        rw [show p = ((0 : ℝ), s) from Prod.ext h0 e.symm]
        exact hsW
      · exact fun h => ⟨h.1, h.2.le⟩
    · rw [disjoint_singleton_right]
      intro h
      norm_num at h
    · rw [disjoint_singleton_right]
      intro h
      norm_num at h
  have hlo : ∀ t : ℝ, -1 ≤ t → t ≤ 0 → ((0 : ℝ), t) ∉ W := by
    intro t ht0 ht1 htW
    set T := Icc (-1 : ℝ) 0 ∩ (fun t : ℝ => ((0 : ℝ), t)) ⁻¹' K with hT
    have hTc : IsClosed T := isClosed_Icc.inter (hK.preimage hc)
    have hTne : T.Nonempty := ⟨t, ⟨ht0, ht1⟩, (hv t ht0 (by linarith)).2 htW⟩
    have hTb : BddBelow T := bddBelow_Icc.mono inter_subset_left
    obtain ⟨⟨hs0, hs1⟩, hsK⟩ := hTc.csInf_mem hTne hTb
    set s := sInf T
    have hsW : ((0 : ℝ), s) ∈ W := (hv s hs0 (by linarith)).1 hsK
    have hs0' : -1 < s := lt_of_le_of_ne hs0 fun e => hqW (e ▸ hsW)
    refine not_split_of_piece (Q := {p : ℝ × ℝ | p.1 = 0 ∧ p.2 < s})
      ⟨{p : ℝ × ℝ | p.2 < s}, isOpen_lt continuous_snd continuous_const, fun p hp => ?_⟩
      ⟨{p : ℝ × ℝ | p.1 = 0 ∧ p.2 ≤ s},
        (isClosed_eq continuous_fst continuous_const).inter
          (isClosed_le continuous_snd continuous_const), fun p hp => ?_⟩
      ?_ ?_ (x := ((0 : ℝ), (-1 : ℝ))) ⟨Or.inr ⟨rfl, le_rfl, by norm_num⟩, hqW⟩ ⟨rfl, hs0'⟩
      hnosplit
    · constructor
      · intro h
        refine ⟨?_, h⟩
        rcases hp.1 with ⟨-, -, hb⟩ | ⟨h0, -⟩
        · exfalso
          have : p.2 < s := h
          linarith
        · exact h0
      · exact fun h => h.2
    · constructor
      · rintro ⟨h0, h⟩
        refine ⟨h0, lt_of_le_of_ne h fun e => hp.2 ?_⟩
        rw [show p = ((0 : ℝ), s) from Prod.ext h0 e]
        exact hsW
      · exact fun h => ⟨h.1, h.2.le⟩
    · rw [disjoint_singleton_right]
      intro h
      norm_num at h
    · rw [disjoint_singleton_right]
      intro h
      norm_num at h
  have hS : ({(0 : ℝ)} ×ˢ Icc (-1 : ℝ) 1) ⊆ crsX \ W := by
    rintro ⟨a, b⟩ ⟨ha0, hb1, hb2⟩
    have ha0' : a = 0 := ha0
    subst ha0'
    refine ⟨Or.inr ⟨rfl, hb1, hb2⟩, ?_⟩
    rcases le_total 0 b with hb | hb
    · exact hup b hb hb2
    · exact hlo b hb1 hb
  have := subset_of_relClopen (isPreconnected_singleton.prod isPreconnected_Icc) hS
    hW'.split.relOpen_left hW'.split.relClosed_left
    ⟨((0 : ℝ), (1 : ℝ)), ⟨rfl, by norm_num, le_rfl⟩, ha⟩
    (show ((0 : ℝ), (-1 : ℝ)) ∈ ({(0 : ℝ)} ×ˢ Icc (-1 : ℝ) 1) from ⟨rfl, le_rfl, by norm_num⟩)
  exact (hWY' this).1.2 (Or.inl rfl)

/-- **Page 9, c)**, for the lieux of page 4 and the order `LieuLe`: between two lieux `x < y`
there is a third. -/
@[montpellier "156-2, 9"]
def DenseP9c {α : Type u} [TopologicalSpace α] (X A B : Set α) : Prop :=
  ∀ x y, IsLieu X A B x → IsLieu X A B y → LieuLe X A B x y → x ≠ y →
    ∃ z, IsLieu X A B z ∧ LieuLe X A B x z ∧ x ≠ z ∧ LieuLe X A B z y ∧ z ≠ y

/-- **Page 9, c) is false** (lieux of page 4). In the cross (`crsX`, ends `A = {(-2,0)}`,
`B = {(2,0)}`), `x = {(-1,0), (0,1)}` lies below `y = {(0,-1), (1,0)}`, and no lieu lies
strictly between them (`crs_no_between`). -/
@[montpellier "156-2, 9"]
theorem not_denseP9c_cross : FailleABC crsX crsA crsB ∧ ¬ DenseP9c crsX crsA crsB :=
  ⟨crs_faille, fun h => by
    obtain ⟨w, hw, h1, h1', h2, h2'⟩ := h crsP crsY (Or.inr (Or.inr crs_P_lieu))
      (Or.inr (Or.inr crs_Y_lieu)) crs_P_le_Y crs_P_ne_Y
    exact crs_no_between hw h1 h1' h2 h2'⟩

theorem crs_regImm_A : RegImm crsX crsA :=
  regImm_of_segments ![(-2, 0)] ![(1, 0)] (by norm_num : (0 : ℝ) < 1 / 4) rfl
    (singleton_subset_iff.2 (Or.inl ⟨le_rfl, by norm_num, rfl⟩)) isClosed_singleton
    (fun i => by fin_cases i; rfl) (fun i => by fin_cases i; norm_num)
    (fun i t ht0 ht1 => by
      fin_cases i
      exact Or.inl ⟨by simp [brPt]; linarith, by simp [brPt]; linarith, by simp [brPt]⟩)
    (fun i j t s _ _ _ _ h => by
      fin_cases i; fin_cases j; simp [brPt, Prod.ext_iff] at h ⊢; linarith)
    (fun i t ht0 _ h => by
      fin_cases i; simp [brPt, Prod.ext_iff] at h; linarith)
    (by
      rintro ⟨a, b⟩ hp hpA hd
      obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨(-2, 0), rfl⟩).1 hd
      rw [show q = (-2, 0) from hq] at hdq
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq
      rcases hp with ⟨h0, -, hb⟩ | ⟨ha, -⟩
      · refine ⟨0, a + 2, ?_, by linarith, ?_⟩
        · have : a ≠ -2 := fun e => hpA (Prod.ext e hb)
          have : -2 < a := lt_of_le_of_ne h0 this.symm
          linarith
        · simp [brPt, show b = 0 from hb]
      · exfalso
        linarith [show a = 0 from ha])

theorem crs_regImm_B : RegImm crsX crsB :=
  regImm_of_segments ![(2, 0)] ![(-1, 0)] (by norm_num : (0 : ℝ) < 1 / 4) rfl
    (singleton_subset_iff.2 (Or.inl ⟨by norm_num, le_rfl, rfl⟩)) isClosed_singleton
    (fun i => by fin_cases i; rfl) (fun i => by fin_cases i; norm_num)
    (fun i t ht0 ht1 => by
      fin_cases i
      exact Or.inl ⟨by simp [brPt]; linarith, by simp [brPt]; linarith, by simp [brPt]⟩)
    (fun i j t s _ _ _ _ h => by
      fin_cases i; fin_cases j; simp [brPt, Prod.ext_iff] at h ⊢; linarith)
    (fun i t ht0 _ h => by
      fin_cases i; simp [brPt, Prod.ext_iff] at h; linarith)
    (by
      rintro ⟨a, b⟩ hp hpB hd
      obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨(2, 0), rfl⟩).1 hd
      rw [show q = (2, 0) from hq] at hdq
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq
      rcases hp with ⟨-, h0, hb⟩ | ⟨ha, -⟩
      · refine ⟨0, 2 - a, ?_, by linarith, ?_⟩
        · have : a ≠ 2 := fun e => hpB (Prod.ext e hb)
          have : a < 2 := lt_of_le_of_ne h0 this
          linarith
        · simp [brPt, show b = 0 from hb]
      · exfalso
        linarith [show a = 0 from ha])

/-- The three arcs from `x`: both ways at `(-1,0)`, down from `(0,1)`. -/
abbrev crscP : Fin 3 → ℝ × ℝ := ![(-1, 0), (-1, 0), (0, 1)]

abbrev crsdP : Fin 3 → ℝ × ℝ := ![(-1, 0), (1, 0), (0, -1)]

theorem crs_P_inj : ∀ i j t s, 0 < t → t ≤ 1 / 4 → 0 < s → s ≤ 1 / 4 →
    brPt (crscP i) (crsdP i) t = brPt (crscP j) (crsdP j) s → i = j ∧ t = s := by
  intro i j t s ht0 ht1 hs0 hs1 h
  fin_cases i <;> fin_cases j <;> simp [brPt, Prod.ext_iff] at h ⊢ <;> linarith

theorem crs_P_notMem : ∀ i t, 0 < t → t ≤ 1 / 4 → brPt (crscP i) (crsdP i) t ∉ crsP := by
  intro i t ht0 ht1 h
  fin_cases i <;> rcases h with e | e <;> simp [brPt, Prod.ext_iff] at e <;> linarith

theorem crs_P_UAY : ∀ i t, 0 ≤ t → t ≤ 1 / 4 → brPt (crscP i) (crsdP i) t ∈ crsUAY := by
  intro i t ht0 ht1
  fin_cases i
  · exact ⟨⟨Or.inl ⟨by simp [brPt]; linarith, by simp [brPt]; linarith, by simp [brPt]⟩,
      by rintro (e | e) <;> simp [brPt, Prod.ext_iff] at e; linarith⟩,
      by simp [brPt]; linarith, by simp [brPt]⟩
  · exact ⟨⟨Or.inl ⟨by simp [brPt]; linarith, by simp [brPt]; linarith, by simp [brPt]⟩,
      by rintro (e | e) <;> simp [brPt, Prod.ext_iff] at e; linarith⟩,
      by simp [brPt]; linarith, by simp [brPt]⟩
  · exact ⟨⟨Or.inr ⟨by simp [brPt], by simp [brPt]; linarith, by simp [brPt]; linarith⟩,
      by rintro (e | e) <;> simp [brPt, Prod.ext_iff] at e; linarith⟩,
      by simp [brPt], by simp [brPt]; linarith⟩

theorem crs_P_cov : ∀ p ∈ crsX, p ∉ crsP → infDist p crsP < 1 / 4 →
    ∃ i t, 0 < t ∧ t < 1 / 4 ∧ p = brPt (crscP i) (crsdP i) t := by
  rintro ⟨a, b⟩ hp hpP hd
  obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨(-1, 0), Or.inl rfl⟩).1 hd
  rcases hq with rfl | rfl
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq
    rcases hp with ⟨-, -, hb⟩ | ⟨ha, -⟩
    · rcases lt_trichotomy a (-1) with ha | ha | ha
      · exact ⟨0, -1 - a, by linarith, by linarith, by simp [brPt, show b = 0 from hb]⟩
      · exact absurd (Or.inl (Prod.ext ha hb)) hpP
      · exact ⟨1, a + 1, by linarith, by linarith, by simp [brPt, show b = 0 from hb]⟩
    · exfalso
      linarith [show a = 0 from ha]
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq
    rcases hp with ⟨-, -, hb⟩ | ⟨ha, -, hb2⟩
    · exfalso
      linarith [show b = 0 from hb]
    · have : b ≠ 1 := fun e => hpP (Or.inr (Prod.ext ha e))
      have : b < 1 := lt_of_le_of_ne hb2 this
      exact ⟨2, 1 - b, by linarith, by linarith, by simp [brPt, show a = 0 from ha]⟩

theorem crs_regImm_P : RegImm crsX crsP :=
  regImm_of_segments crscP crsdP (by norm_num : (0 : ℝ) < 1 / 4) (Or.inl rfl)
    crs_P_lieu.1 (toFinite _).isClosed
    (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (fun i => by fin_cases i <;> norm_num) (fun i t h0 h1 => (crs_P_UAY i t h0 h1).1.1)
    crs_P_inj crs_P_notMem crs_P_cov

theorem crs_regImm_Y : RegImm crsX crsY := by
  refine regImm_of_segments ![(0, -1), (1, 0), (1, 0)] ![(0, 1), (-1, 0), (1, 0)]
    (by norm_num : (0 : ℝ) < 1 / 4) (Or.inl rfl) crs_Y_lieu.1 (toFinite _).isClosed
    (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (fun i => by fin_cases i <;> norm_num) ?_ ?_ ?_ ?_
  · intro i t ht0 ht1
    fin_cases i
    · exact Or.inr ⟨by simp [brPt], by simp [brPt]; linarith, by simp [brPt]; linarith⟩
    · exact Or.inl ⟨by simp [brPt]; linarith, by simp [brPt]; linarith, by simp [brPt]⟩
    · exact Or.inl ⟨by simp [brPt]; linarith, by simp [brPt]; linarith, by simp [brPt]⟩
  · intro i j t s ht0 ht1 hs0 hs1 h
    fin_cases i <;> fin_cases j <;> simp [brPt, Prod.ext_iff] at h ⊢ <;> linarith
  · intro i t ht0 ht1 h
    fin_cases i <;> rcases h with e | e <;> simp [brPt, Prod.ext_iff] at e <;> linarith
  · rintro ⟨a, b⟩ hp hpY hd
    obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨(0, -1), Or.inl rfl⟩).1 hd
    rcases hq with rfl | rfl
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq
      rcases hp with ⟨-, -, hb⟩ | ⟨ha, hb1, -⟩
      · exfalso
        linarith [show b = 0 from hb]
      · have : b ≠ -1 := fun e => hpY (Or.inl (Prod.ext ha e))
        have : -1 < b := lt_of_le_of_ne hb1 this.symm
        exact ⟨0, b + 1, by linarith, by linarith, by simp [brPt, show a = 0 from ha]⟩
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq
      rcases hp with ⟨-, -, hb⟩ | ⟨ha, -⟩
      · rcases lt_trichotomy a 1 with ha | ha | ha
        · exact ⟨1, 1 - a, by linarith, by linarith, by simp [brPt, show b = 0 from hb]⟩
        · exact absurd (Or.inr (Prod.ext ha hb)) hpY
        · exact ⟨2, a - 1, by linarith, by linarith, by simp [brPt, show b = 0 from hb]⟩
      · exfalso
        linarith [show a = 0 from ha]

theorem crs_regImm_P_Y : RegImm (xSide crsX crsY crsA) crsP := by
  rw [crs_Y_lieu.xSide_eq, crs_split_Y.side_eq_left]
  refine regImm_of_segments crscP crsdP (by norm_num : (0 : ℝ) < 1 / 4) (Or.inl rfl) ?_
    (toFinite _).isClosed
    (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (fun i => by fin_cases i <;> norm_num) (fun i t h0 h1 => Or.inl (crs_P_UAY i t h0 h1))
    crs_P_inj crs_P_notMem ?_
  · rintro p (rfl | rfl)
    · exact Or.inl (by simpa [brPt] using crs_P_UAY 0 0 le_rfl (by norm_num))
    · exact Or.inl (by simpa [brPt] using crs_P_UAY 2 0 le_rfl (by norm_num))
  · rintro p (⟨⟨hpX, -⟩, -⟩ | hpY) hpP hd
    · exact crs_P_cov p hpX hpP hd
    · exfalso
      obtain ⟨q, hq, hdq⟩ := (infDist_lt_iff ⟨(-1, 0), Or.inl rfl⟩).1 hd
      rcases hpY with rfl | rfl <;> rcases hq with rfl | rfl <;>
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt_of_dist_lt hdq <;> linarith

/-- **Page 9, c) is false, for the lieux of page 6** (those of the page): the cross is a faille,
`x < y` for the order of page 8 on the lieux of page 6, and no lieu lies strictly between them.
The lieu `x` holds the free end `(0,1)` of a branch, `y` the free end `(0,-1)`: Li a) of page 4
allows it. -/
@[montpellier "156-2, 9"]
theorem propP9Page_cross_false : Faille crsX crsA crsB ∧ ¬ PropP9Page crsX crsA crsB := by
  refine ⟨⟨crs_faille, crs_regImm_A, crs_regImm_B⟩, fun h => ?_⟩
  obtain ⟨-, -, -, -, hc⟩ := h
  have hF := crs_faille
  have hle : LieuLeReg crsX crsA crsB crsP crsY := by
    have hle := crs_P_le_Y
    unfold LieuLe lieuxF at hle
    unfold LieuLeReg lieuxFReg
    rw [ite_eq_right (crs_Y_lieu.ne_left hF), ite_eq_right (crs_Y_lieu.ne_right hF)] at hle ⊢
    exact ⟨hle, Or.inr (Or.inr crs_regImm_P_Y)⟩
  obtain ⟨w, hw, ⟨h1, h1'⟩, h2, h2'⟩ := hc crsP
    ⟨Or.inr (Or.inr crs_P_lieu), Or.inr (Or.inr crs_regImm_P)⟩ crsY
    ⟨Or.inr (Or.inr crs_Y_lieu), Or.inr (Or.inr crs_regImm_Y)⟩ ⟨hle, crs_P_ne_Y⟩
  exact crs_no_between hw.1 (lieuLeReg_lieuLe h1) h1' (lieuLeReg_lieuLe h2) h2'

end Cross


section Ends

/-! ### Page 9, b) at the end `x = A`, lieux of pages 4 and 6

The Example of page 6: the boundary of a small conical neighbourhood of `A` is a lieu, regularly
immersed. With
`φ : Cône(S) → X/A` a conical neighbourhood of the point `a`, the lieu is the preimage in `X` of
`φ(S × {t})`, `t` small; its side of `A` is the preimage of `φ` of the levels `< t`. That the side
of `B` is connected modulo `B` is the collar argument: an open and closed part `P` of it containing
`B` extends, along the rays of the cone whose end lies in `P`, to an open and closed part of
`X ∖ A` containing `B`, which by c) is all of `X ∖ A`. Its regular immersion: the band of the
cone around the level `t`, the level contracted, is a cone on `S ⊔ S` (`Cone.fold`,
`Cone.unfold`). -/

open unitInterval

variable {α : Type u} [TopologicalSpace α] {S : Type u}

/-- The level of a point of the cone: `u` at `(s, u)`, `0` at the vertex. -/
def Cone.lev : Cone S → ℝ :=
  Quot.lift (Sum.elim (fun x : S × I => (x.2 : ℝ)) fun _ => 0) (by
    have key : ∀ x, coneBot S x → Sum.elim (fun x : S × I => (x.2 : ℝ)) (fun _ => 0) x = 0 := by
      rintro (⟨s, u⟩ | ⟨⟩) h
      · change u = 0 at h
        change (u : ℝ) = 0
        rw [h, Icc.coe_zero]
      · rfl
    rintro x y (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [key x hx, key y hy])

theorem Cone.lev_pt (s : S) (u : I) : Cone.lev (Cone.pt s u) = u := rfl

theorem Cone.lev_apex : Cone.lev (Cone.apex : Cone S) = 0 := rfl

theorem Cone.continuous_lev [TopologicalSpace S] : Continuous (Cone.lev (S := S)) :=
  continuous_quot_lift _
    (continuous_sum_dom.2 ⟨continuous_subtypeVal.comp continuous_snd, continuous_const⟩)

/-- A point of the cone of level `> 0` is some `(s, u)` with `u > 0`. -/
theorem Cone.eq_pt_of_lev_pos {c : Cone S} (h : 0 < Cone.lev c) :
    ∃ (s : S) (u : I), 0 < (u : ℝ) ∧ c = Cone.pt s u := by
  rcases Cone.cases c with rfl | ⟨s, u, rfl⟩
  · exact absurd h (lt_irrefl _)
  · exact ⟨s, u, h, rfl⟩

theorem Cone.eq_apex_of_lev {c : Cone S} (h : Cone.lev c ≤ 0) : c = Cone.apex := by
  rcases Cone.cases c with rfl | ⟨s, u, rfl⟩
  · rfl
  · have : (u : ℝ) = 0 := le_antisymm h u.property.1
    rw [show u = 0 from Subtype.ext this, Cone.pt_zero]

theorem Cone.notMem_base_of_lev {c : Cone S} (h : Cone.lev c < 1) : c ∉ Cone.base := by
  rintro ⟨s, rfl⟩
  exact lt_irrefl _ h

/-- The levels `< t` of the cone form a preconnected part: the rays through the vertex. -/
theorem Cone.isPreconnected_lev_lt [TopologicalSpace S] (t : ℝ) :
    IsPreconnected {c : Cone S | Cone.lev c < t} := by
  refine isPreconnected_of_forall Cone.apex fun y hy => ?_
  rcases Cone.cases y with rfl | ⟨s, u, rfl⟩
  · exact ⟨{Cone.apex}, by simpa using hy, rfl, rfl, isPreconnected_singleton⟩
  refine ⟨(fun v : I => Cone.pt s v) '' {v : I | (v : ℝ) ≤ u}, ?_, ⟨0, u.property.1,
    Cone.pt_zero s⟩, ⟨u, show (u : ℝ) ≤ u from le_rfl, rfl⟩, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact show Cone.lev (Cone.pt s v) < t from lt_of_le_of_lt (show (v : ℝ) ≤ u from hv)
      (show (u : ℝ) < t from hy)
  · refine IsPreconnected.image ?_ _ (Cone.continuous_pt.comp
      (continuous_const.prodMk continuous_id)).continuousOn
    exact OrdConnected.isPreconnected ⟨fun a _ b hb v hv =>
      show (v : ℝ) ≤ u from le_trans (show (v : ℝ) ≤ b from hv.2) hb⟩

/-- A segment `{(s, v) | v ≥ u}` of a ray is preconnected. -/
theorem Cone.isPreconnected_ray [TopologicalSpace S] (s : S) (u : ℝ) :
    IsPreconnected ((fun v : I => Cone.pt s v) '' {v : I | u ≤ (v : ℝ)}) := by
  refine IsPreconnected.image ?_ _ (Cone.continuous_pt.comp
    (continuous_const.prodMk continuous_id)).continuousOn
  exact OrdConnected.isPreconnected ⟨fun a ha b _ v hv =>
    show u ≤ (v : ℝ) from le_trans ha (show (a : ℝ) ≤ v from hv.1)⟩

/-- A band `{(s, u) | s ∈ G, a < u < b}` over an open `G`, `a ≥ 0`, is open in the cone. -/
theorem Cone.isOpen_band [TopologicalSpace S] {G : Set S} (hG : IsOpen G) {a b : ℝ}
    (ha : 0 ≤ a) :
    IsOpen {c : Cone S | ∃ s ∈ G, ∃ u : I, a < u ∧ (u : ℝ) < b ∧ c = Cone.pt s u} := by
  refine isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨?_, isOpen_discrete _⟩)
  have : Sum.inl ⁻¹' (Quot.mk (coneRel S) ⁻¹'
      {c : Cone S | ∃ s ∈ G, ∃ u : I, a < u ∧ (u : ℝ) < b ∧ c = Cone.pt s u}) =
      {x : S × I | x.1 ∈ G ∧ a < x.2 ∧ (x.2 : ℝ) < b} := by
    ext ⟨s', u'⟩
    constructor
    · rintro ⟨s, hs, u, hau, hub, h⟩
      rcases Cone.pt_eq_pt.1 h with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨hs, hau, hub⟩
      · exact absurd (lt_of_le_of_lt ha hau) (lt_irrefl _)
    · rintro ⟨hs, hau, hub⟩
      exact ⟨s', hs, u', hau, hub, rfl⟩
  rw [this]
  exact (hG.preimage continuous_fst).inter ((isOpen_lt continuous_const
    (continuous_subtypeVal.comp continuous_snd)).inter
    (isOpen_lt (continuous_subtypeVal.comp continuous_snd) continuous_const))

/-- A continuous map out of a quotient, on an open part: it suffices to check the continuity of
its composite with the quotient map on the preimage. -/
theorem continuousOn_quot {β γ : Type*} [TopologicalSpace β] [TopologicalSpace γ]
    {r : β → β → Prop} {f : Quot r → γ} {O : Set (Quot r)} (hO : IsOpen O)
    (hf : ContinuousOn (f ∘ Quot.mk r) (Quot.mk r ⁻¹' O)) : ContinuousOn f O := by
  rw [continuousOn_open_iff hO]
  intro V hV
  exact isOpen_coinduced.2 (hf.isOpen_inter_preimage (hO.preimage continuous_quot_mk) hV)

theorem Cone.lev_lt_one_of_notMem_base {c : Cone S} (h : c ∉ Cone.base) : Cone.lev c < 1 := by
  rcases Cone.cases c with rfl | ⟨s, u, rfl⟩
  · rw [Cone.lev_apex]
    exact one_pos
  · exact lt_of_le_of_ne u.property.2 fun hu => h (Cone.pt_mem_base.2 (Subtype.ext hu))

/-- The fold of a band of the cone around the level `t` onto the cone on `S ⊔ S`, on `S × [0,1]`:
`(s, u)` goes to `(s, (t - u)/(t/2))` in the first copy for `u ≤ t`, to `(s, (u - t)/(t/2))` in
the second for `u > t`, clamped to `[0, 1]`. -/
noncomputable def Cone.foldAux (t : ℝ) (x : S × I) : Cone (S ⊕ S) :=
  if (x.2 : ℝ) ≤ t then Cone.pt (Sum.inl x.1) (projIcc 0 1 zero_le_one ((t - x.2) / (t / 2)))
  else Cone.pt (Sum.inr x.1) (projIcc 0 1 zero_le_one ((x.2 - t) / (t / 2)))

/-- The fold of the band `t/2 ≤ u ≤ 3t/2` of the cone onto the cone on `S ⊔ S`, the level `t`
going to the vertex (`Cone.foldAux`; the vertex of the cone goes to the vertex). -/
noncomputable def Cone.fold (t : ℝ) : Cone S → Cone (S ⊕ S) :=
  Quot.lift (Sum.elim (fun x : S × I => if (x.2 : ℝ) = 0 then Cone.apex else Cone.foldAux t x)
    fun _ => Cone.apex) (by
    have key : ∀ x, coneBot S x → Sum.elim (fun x : S × I => if (x.2 : ℝ) = 0 then Cone.apex
        else Cone.foldAux t x) (fun _ => Cone.apex) x = Cone.apex := by
      rintro (⟨s, u⟩ | ⟨⟩) h
      · change u = 0 at h
        change (if (u : ℝ) = 0 then Cone.apex else Cone.foldAux t (s, u)) = Cone.apex
        rw [ite_eq_left (by rw [h, Icc.coe_zero])]
      · rfl
    rintro x y (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [key x hx, key y hy])

/-- The inverse of `Cone.fold` on the band: `(s, v)` in the first copy goes to the point
`(s, t - v t/2)`, in the second to `(s, t + v t/2)`. -/
noncomputable def Cone.unfold (t : ℝ) (e : (S ⊕ S) × I) : Cone S :=
  Cone.pt (Sum.elim id id e.1)
    (projIcc 0 1 zero_le_one (t + Sum.elim (fun _ => (-1 : ℝ)) (fun _ => 1) e.1 * e.2 * (t / 2)))

theorem Cone.fold_pt {t : ℝ} {s : S} {u : I} (hu : 0 < (u : ℝ)) :
    Cone.fold t (Cone.pt s u) = Cone.foldAux t (s, u) := by
  change (if (u : ℝ) = 0 then Cone.apex else Cone.foldAux t (s, u)) = _
  rw [ite_eq_right hu.ne']

theorem Cone.foldAux_le {t : ℝ} {s : S} {u : I} (hu : (u : ℝ) ≤ t) :
    Cone.foldAux t (s, u) = Cone.pt (Sum.inl s) (projIcc 0 1 zero_le_one ((t - u) / (t / 2))) :=
  ite_eq_left hu

theorem Cone.foldAux_gt {t : ℝ} {s : S} {u : I} (hu : t < (u : ℝ)) :
    Cone.foldAux t (s, u) = Cone.pt (Sum.inr s) (projIcc 0 1 zero_le_one ((u - t) / (t / 2))) :=
  ite_eq_right (not_le.2 hu)

theorem Cone.fold_of_lev_eq {t : ℝ} (ht : 0 < t) {c : Cone S} (hc : Cone.lev c = t) :
    Cone.fold t c = Cone.apex := by
  obtain ⟨s, u, hu, rfl⟩ := Cone.eq_pt_of_lev_pos (show 0 < Cone.lev c by rw [hc]; exact ht)
  have hut : (u : ℝ) = t := hc
  rw [Cone.fold_pt hu, Cone.foldAux_le hut.le, hut, sub_self, zero_div, projIcc_left]
  exact Cone.pt_eq_apex.2 rfl

theorem Cone.continuous_foldAux [TopologicalSpace S] (t : ℝ) :
    Continuous (Cone.foldAux (S := S) t) := by
  have hu : Continuous fun x : S × I => (x.2 : ℝ) := continuous_subtypeVal.comp continuous_snd
  change Continuous fun x : S × I => if (x.2 : ℝ) ≤ t then
    Cone.pt (Sum.inl x.1) (projIcc 0 1 zero_le_one ((t - x.2) / (t / 2)))
    else Cone.pt (Sum.inr x.1) (projIcc 0 1 zero_le_one ((x.2 - t) / (t / 2)))
  refine Continuous.if_le ?_ ?_ hu continuous_const ?_
  · exact Cone.continuous_pt.comp ((continuous_inl.comp continuous_fst).prodMk
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
        ((continuous_const.sub hu).div_const _)))
  · exact Cone.continuous_pt.comp ((continuous_inr.comp continuous_fst).prodMk
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
        ((hu.sub continuous_const).div_const _)))
  · intro x hx
    change (x.2 : ℝ) = t at hx
    rw [hx, sub_self, zero_div, projIcc_left]
    exact Cone.pt_eq_pt.2 (Or.inr ⟨rfl, rfl⟩)

theorem Cone.continuousOn_fold [TopologicalSpace S] (t : ℝ) :
    ContinuousOn (Cone.fold (S := S) t) {c | 0 < Cone.lev c} := by
  refine continuousOn_quot (isOpen_lt continuous_const Cone.continuous_lev)
    (((Cone.continuous_foldAux t).sumElim
      (continuous_const : Continuous fun _ : Unit => (Cone.apex : Cone (S ⊕ S)))).continuousOn.congr
        ?_)
  rintro (x | ⟨⟩) hx
  · change 0 < (x.2 : ℝ) at hx
    change (if (x.2 : ℝ) = 0 then Cone.apex else Cone.foldAux t x) = Cone.foldAux t x
    rw [ite_eq_right hx.ne']
  · exact absurd hx (lt_irrefl (0 : ℝ))

theorem Cone.continuous_unfold [TopologicalSpace S] (t : ℝ) :
    Continuous (Cone.unfold (S := S) t) := by
  have hk : Continuous fun e : (S ⊕ S) × I => Sum.elim (fun _ => (-1 : ℝ)) (fun _ => 1) e.1 :=
    (continuous_sumElim.2 ⟨continuous_const, continuous_const⟩).comp continuous_fst
  exact Cone.continuous_pt.comp
    (((continuous_sumElim.2 ⟨continuous_id, continuous_id⟩).comp continuous_fst).prodMk
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp (continuous_const.add
        ((hk.mul (continuous_subtypeVal.comp continuous_snd)).mul continuous_const))))

theorem Cone.unfold_inl (t : ℝ) (s : S) (v : I) :
    Cone.unfold t (Sum.inl s, v) = Cone.pt s (projIcc 0 1 zero_le_one (t - v * (t / 2))) := by
  unfold Cone.unfold
  congr 2
  change t + -1 * (v : ℝ) * (t / 2) = _
  ring

theorem Cone.unfold_inr (t : ℝ) (s : S) (v : I) :
    Cone.unfold t (Sum.inr s, v) = Cone.pt s (projIcc 0 1 zero_le_one (t + v * (t / 2))) := by
  unfold Cone.unfold
  congr 2
  change t + 1 * (v : ℝ) * (t / 2) = _
  ring

theorem Cone.lev_unfold {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (k : S ⊕ S) (v : I) :
    |Cone.lev (Cone.unfold t (k, v)) - t| = v * (t / 2) := by
  have h0 := v.property.1
  have h1 := v.property.2
  have hm1 : t - (v : ℝ) * (t / 2) ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hm2 : t + (v : ℝ) * (t / 2) ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  rcases k with s | s
  · rw [Cone.unfold_inl, Cone.lev_pt, projIcc_of_mem _ hm1]
    change |t - v * (t / 2) - t| = _
    rw [show t - v * (t / 2) - t = -(v * (t / 2)) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  · rw [Cone.unfold_inr, Cone.lev_pt, projIcc_of_mem _ hm2]
    change |t + v * (t / 2) - t| = _
    rw [show t + v * (t / 2) - t = v * (t / 2) by ring, abs_of_nonneg (by positivity)]

theorem Cone.fold_unfold {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (k : S ⊕ S) (v : I) :
    Cone.fold t (Cone.unfold t (k, v)) = Cone.pt k v := by
  have h0 := v.property.1
  have h1 := v.property.2
  have hm1 : t - (v : ℝ) * (t / 2) ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hm2 : t + (v : ℝ) * (t / 2) ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hc : (t - (t - v * (t / 2))) / (t / 2) = v := by
    rw [sub_sub_cancel, mul_div_assoc, div_self (by positivity), mul_one]
  have hc' : (t + v * (t / 2) - t) / (t / 2) = v := by
    rw [add_sub_cancel_left, mul_div_assoc, div_self (by positivity), mul_one]
  rcases k with s | s
  · rw [Cone.unfold_inl, projIcc_of_mem _ hm1,
      Cone.fold_pt (u := ⟨_, hm1⟩) (by exact (show (0 : ℝ) < t - v * (t / 2) by nlinarith)),
      Cone.foldAux_le (u := ⟨_, hm1⟩) (by exact (show t - v * (t / 2) ≤ t by nlinarith))]
    change Cone.pt (Sum.inl s) (projIcc 0 1 zero_le_one ((t - (t - v * (t / 2))) / (t / 2))) = _
    rw [hc, projIcc_val]
  · rw [Cone.unfold_inr, projIcc_of_mem _ hm2,
      Cone.fold_pt (u := ⟨_, hm2⟩) (by exact (show (0 : ℝ) < t + v * (t / 2) by nlinarith))]
    rcases eq_or_lt_of_le h0 with hv | hv
    · rw [Cone.foldAux_le (u := ⟨_, hm2⟩)
        (by exact (show t + v * (t / 2) ≤ t by rw [← hv]; linarith))]
      change Cone.pt (Sum.inl s) (projIcc 0 1 zero_le_one ((t - (t + v * (t / 2))) / (t / 2))) = _
      rw [← hv, zero_mul, add_zero, sub_self, zero_div, projIcc_left,
        show v = 0 from Subtype.ext hv.symm]
      exact Cone.pt_eq_pt.2 (Or.inr ⟨rfl, rfl⟩)
    · rw [Cone.foldAux_gt (u := ⟨_, hm2⟩)
        (by exact (show t < t + v * (t / 2) by nlinarith))]
      change Cone.pt (Sum.inr s) (projIcc 0 1 zero_le_one ((t + v * (t / 2) - t) / (t / 2))) = _
      rw [hc', projIcc_val]

/-- A point of the band `t/2 ≤ u ≤ 3t/2` of the cone is `Cone.unfold t (k, v)`, with `v < 1` when
it is inside the open band. -/
theorem Cone.exists_unfold {t : ℝ} (ht0 : 0 < t) {c : Cone S}
    (h1 : t / 2 ≤ Cone.lev c) (h2 : Cone.lev c ≤ 3 * t / 2) : ∃ k v, Cone.unfold t (k, v) = c ∧
      (t / 2 < Cone.lev c → Cone.lev c < 3 * t / 2 → (v : ℝ) < 1) := by
  obtain ⟨s, u, hu, rfl⟩ := Cone.eq_pt_of_lev_pos (show 0 < Cone.lev c by linarith)
  change t / 2 ≤ (u : ℝ) at h1
  change (u : ℝ) ≤ 3 * t / 2 at h2
  rcases le_or_gt (u : ℝ) t with hut | hut
  · have hm : (t - u) / (t / 2) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).2 (by linarith)⟩
    refine ⟨Sum.inl s, projIcc 0 1 zero_le_one ((t - u) / (t / 2)), ?_, fun h3 _ => ?_⟩
    · have hv : t - (t - u) / (t / 2) * (t / 2) = u := by
        rw [div_mul_cancel₀ _ (by positivity)]
        ring
      rw [Cone.unfold_inl, projIcc_of_mem _ hm]
      congr 1
      change projIcc 0 1 zero_le_one (t - (t - u) / (t / 2) * (t / 2)) = u
      rw [hv, projIcc_val]
    · rw [projIcc_of_mem _ hm]
      exact (div_lt_one (by positivity)).2 (by change t / 2 < (u : ℝ) at h3; linarith)
  · have hm : (u - t) / (t / 2) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).2 (by linarith)⟩
    refine ⟨Sum.inr s, projIcc 0 1 zero_le_one ((u - t) / (t / 2)), ?_, fun _ h4 => ?_⟩
    · have hv : t + (u - t) / (t / 2) * (t / 2) = u := by
        rw [div_mul_cancel₀ _ (by positivity)]
        ring
      rw [Cone.unfold_inr, projIcc_of_mem _ hm]
      congr 1
      change projIcc 0 1 zero_le_one (t + (u - t) / (t / 2) * (t / 2)) = u
      rw [hv, projIcc_val]
    · rw [projIcc_of_mem _ hm]
      exact (div_lt_one (by positivity)).2 (by change (u : ℝ) < 3 * t / 2 at h4; linarith)


/-- In the Sierpiński space `Prop`, an open part of `univ` containing `False` contains `True`. -/
theorem sierpinski_true_mem {P : Set (univ : Set Prop)} (hP : IsOpen P)
    (hF : (⟨False, trivial⟩ : (univ : Set Prop)) ∈ P) :
    (⟨True, trivial⟩ : (univ : Set Prop)) ∈ P := by
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hP
  have : U ∈ 𝓝 False := hU.mem_nhds hF
  rw [nhds_false, Filter.mem_top] at this
  change True ∈ U
  rw [this]
  trivial

/-- **The locality of regular immersion (page 2, NB (1)), as stated for arbitrary spaces, fails
without separation.** In the
Sierpiński space `Prop` (open parts `∅`, `{True}`, `univ`), `A = {True}` is regularly immersed in
its open neighbourhood `X' = A` (`X'/A` is a point, the cone on the empty space), but not in
`X = univ`: every closed neighbourhood of the point `a` of `X/A` contains the point `False`, every
neighbourhood of which contains `a`, while in a cone the vertex and any other point have disjoint
neighbourhoods (the level). Here `X/A` is not Hausdorff and `A` is open in `X`, which the ends of
a faille are not (`FailleABC.fi_a`); the page's setting is not settled. Alias:
`regImm_local_fails_sierpinski`. -/
@[montpellier "156-2, 2"]
theorem regImm_local_false : ¬ ∀ X X' A : Set Prop, X' ⊆ X → A ⊆ X' →
    (∃ O, IsOpen O ∧ A ⊆ O ∧ X ∩ O ⊆ X') → (RegImm X A ↔ RegImm X' A) := by
  intro h
  have hiff := h univ {True} {True} (subset_univ _) subset_rfl
    ⟨{True}, isOpen_singleton_true, subset_rfl, inter_subset_right⟩
  -- `A` is regularly immersed in `X' = A`
  have hR' : RegImm ({True} : Set Prop) {True} := by
    have hsub : Subsingleton (Contract ({True} : Set Prop) {True}) := ⟨fun p q => by
      induction p using Quot.ind with
      | mk p =>
      induction q using Quot.ind with
      | mk q =>
      exact Quot.sound (Or.inr ⟨p.property, q.property⟩)⟩
    have hsubc : Subsingleton (Cone (PEmpty : Type)) := ⟨fun p q => by
      rcases Cone.cases p with rfl | ⟨s, -, -⟩
      · rcases Cone.cases q with rfl | ⟨s, -, -⟩
        · rfl
        · exact s.elim
      · exact s.elim⟩
    let a : ({True} : Set Prop) := ⟨True, rfl⟩
    refine ⟨a, rfl, hasConeNbhd_univ_iff.2 ⟨PEmpty, inferInstance, inferInstance,
      fun _ => Quot.mk _ a, IsEmbedding.of_subsingleton _, ?_, ?_, rfl, ?_⟩⟩
    · rw [(range_nonempty _).eq_univ]
      exact isClosed_univ
    · rw [(range_nonempty _).eq_univ]
      exact univ_mem
    · have hu : ((fun _ => Quot.mk _ a) '' Cone.baseᶜ :
          Set (Contract ({True} : Set Prop) {True})) = univ :=
        Set.Nonempty.eq_univ ⟨_, (Cone.apex : Cone (PEmpty : Type)), Cone.apex_notMem_base, rfl⟩
      rw [hu]
      exact isOpen_univ
  -- but not in `X = univ`
  obtain ⟨a, ha, hc⟩ := hiff.2 hR'
  obtain ⟨S, _, _, φ, hφ, hcl, hn, hφa, -⟩ := hasConeNbhd_univ_iff.1 hc
  have haT : a = ⟨True, trivial⟩ := Subtype.ext ha
  -- an open part of `X/A` containing the point `False` contains `a`
  have key : ∀ G : Set (Contract (univ : Set Prop) {True}), IsOpen G →
      Quot.mk _ ⟨False, trivial⟩ ∈ G → Quot.mk _ a ∈ G := by
    intro G hG hFG
    rw [haT]
    exact sierpinski_true_mem (P := Quot.mk _ ⁻¹' G) (hG.preimage continuous_quot_mk) hFG
  have hFr : Quot.mk _ ⟨False, trivial⟩ ∈ range φ := by
    by_contra hF
    exact key _ hcl.isOpen_compl hF ⟨Cone.apex, hφa⟩
  obtain ⟨c, hc'⟩ := hFr
  have hc0 : 0 < Cone.lev c := by
    by_contra hle
    have := Cone.eq_apex_of_lev (not_lt.1 hle)
    rw [this, hφa] at hc'
    rcases Contract.mk_eq_mk.1 hc' with e | ⟨-, e⟩
    · have h1 : (a : Prop) = False := congrArg Subtype.val e
      have h2 : (a : Prop) = True := ha
      exact (h1.symm.trans h2).mpr trivial
    · exact (e : False = True).mpr trivial
  obtain ⟨G, hG, hGφ⟩ := hφ.isInducing.isOpen_iff.1
    (isOpen_lt continuous_const Cone.continuous_lev :
      IsOpen {d : Cone S | Cone.lev c / 2 < Cone.lev d})
  have hcG : φ c ∈ G := by
    change c ∈ φ ⁻¹' G
    rw [hGφ]
    change Cone.lev c / 2 < Cone.lev c
    linarith
  have haG := key G hG (hc' ▸ hcG)
  rw [← hφa] at haG
  have : Cone.apex ∈ φ ⁻¹' G := haG
  rw [hGφ] at this
  change Cone.lev c / 2 < 0 at this
  linarith

/-- **Locality as stated fails without separation, in the Sierpiński space, `A` open** (the same
statement as `regImm_local_false`): `A = X' = {True}` is regularly immersed in `X'`, not in
`X = univ`. The page's setting (separated spaces, `A` not open) is not settled. -/
@[montpellier "156-2, 2"]
theorem regImm_local_fails_sierpinski : ¬ ∀ X X' A : Set Prop, X' ⊆ X → A ⊆ X' →
    (∃ O, IsOpen O ∧ A ⊆ O ∧ X ∩ O ⊆ X') → (RegImm X A ↔ RegImm X' A) :=
  regImm_local_false

variable {Z : Type u} [TopologicalSpace Z]

/-- The image by an embedding of the cone of an open part missing the base is open, when the
complement of the base goes onto an open part. -/
theorem Cone.isOpen_image_of_embedding [TopologicalSpace S] {φ : Cone S → Z} (hφ : IsEmbedding φ)
    (ho : IsOpen (φ '' Cone.baseᶜ)) {U : Set (Cone S)} (hU : IsOpen U) (hUb : U ⊆ Cone.baseᶜ) :
    IsOpen (φ '' U) := by
  obtain ⟨O, hO, hOU⟩ := hφ.isInducing.isOpen_iff.1 hU
  have : φ '' U = O ∩ φ '' Cone.baseᶜ := by
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨show c ∈ φ ⁻¹' O from hOU ▸ hc, c, hUb hc, rfl⟩
    · rintro ⟨hz, c, -, rfl⟩
      exact ⟨c, hOU ▸ hz, rfl⟩
  rw [this]
  exact hO.inter ho

variable {X A B : Set α}

/-- The image in `X / A` of a part `Q` of `X`. -/
def Contract.img (X A Q : Set α) : Set (Contract X A) := Quot.mk _ '' {p : X | p.val ∈ Q}

omit [TopologicalSpace α] in
/-- For `Q` containing `A` or missing it, a point of `X / A` is in the image of `Q` iff its
representative is in `Q`. -/
theorem Contract.mem_img {Q : Set α} (hQ : ∀ x ∈ A, ∀ y ∈ A, x ∈ Q → y ∈ Q) {p : X} :
    (Quot.mk _ p : Contract X A) ∈ Contract.img X A Q ↔ p.val ∈ Q := by
  constructor
  · rintro ⟨q, hq, e⟩
    rcases Contract.mk_eq_mk.1 e with rfl | ⟨h1, h2⟩
    · exact hq
    · exact hQ _ h1 _ h2 hq
  · intro h
    exact ⟨p, h, rfl⟩

/-- The image in `X / A` of a part open in `X` that contains `A` or misses it is open. -/
theorem Contract.isOpen_img {Q : Set α} (hQo : RelOpen X Q)
    (hQ : ∀ x ∈ A, ∀ y ∈ A, x ∈ Q → y ∈ Q) : IsOpen (Contract.img X A Q) := by
  refine isOpen_coinduced.2 ?_
  have : Quot.mk _ ⁻¹' Contract.img X A Q = {p : X | p.val ∈ Q} := by
    ext p
    exact Contract.mem_img hQ
  change IsOpen (Quot.mk _ ⁻¹' Contract.img X A Q)
  rw [this]
  obtain ⟨O, hO, h⟩ := hQo
  have : {p : X | p.val ∈ Q} = Subtype.val ⁻¹' O := by
    ext p
    exact (h p p.property).symm
  rw [this]
  exact hO.preimage continuous_subtypeVal

/-- The points of `X` going into an open part of `X / A` form a part open in `X`. -/
theorem Contract.relOpen_preimage {V : Set (Contract X A)} (hV : IsOpen V) :
    RelOpen X {x | ∃ h : x ∈ X, (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈ V} := by
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 (hV.preimage continuous_quot_mk)
  refine ⟨O, hO, fun x hx => ?_⟩
  have := congrArg (fun T : Set X => (⟨x, hx⟩ : X) ∈ T) hOV
  simp only [eq_iff_iff] at this
  exact this.trans ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩

/-- The points of `X` going into a closed part of `X / A` form a part closed in `X`. -/
theorem Contract.relClosed_preimage {V : Set (Contract X A)} (hV : IsClosed V) :
    RelClosed X {x | ∃ h : x ∈ X, (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈ V} := by
  obtain ⟨O, hO, hOV⟩ := isClosed_induced_iff.1 (hV.preimage continuous_quot_mk)
  refine ⟨O, hO, fun x hx => ?_⟩
  have := congrArg (fun T : Set X => (⟨x, hx⟩ : X) ∈ T) hOV
  simp only [eq_iff_iff] at this
  exact this.trans ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩

theorem RelOpen.inter' {Y P Q : Set α} (hP : RelOpen Y P) (hQ : RelOpen Y Q) :
    RelOpen Y (P ∩ Q) := by
  obtain ⟨O, hO, h⟩ := hP
  obtain ⟨O', hO', h'⟩ := hQ
  exact ⟨O ∩ O', hO.inter hO', fun x hx => by rw [mem_inter_iff, mem_inter_iff, h x hx, h' x hx]⟩

set_option linter.longDeclaration false in
/-- **The level `t` of a conical neighbourhood of `A` splits the faille (page 6, Exemple), lieux
of page 4.** With `φ : Cône(S) → X/A` a conical neighbourhood of `a` and `0 < t < 1`, if the
preimage of the levels `≤ t` misses `B`, the preimage `w` of the level `t` is a lieu, with sides
the preimages of the levels `< t` and `> t`. That the side of `B` is connected modulo `B` is the
collar argument described above. -/
theorem isSplit_cone_level [TopologicalSpace S] (hF : FailleABC X A B) {a₀ : X} (ha₀ : a₀.val ∈ A)
    {φ : Cone S → Contract X A} (hφ : IsEmbedding φ) (hcl : IsClosed (range φ))
    (hφa : φ Cone.apex = Quot.mk _ a₀) (ho : IsOpen (φ '' Cone.baseᶜ)) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (hB : ∀ x (h : x ∈ X), x ∈ B →
      (Quot.mk _ ⟨x, h⟩ : Contract X A) ∉ φ '' {c | Cone.lev c ≤ t}) :
    IsSplit X A B {x | ∃ h : x ∈ X, (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈
        φ '' {c | Cone.lev c ≤ t} ∩ (φ '' {c | Cone.lev c < t})ᶜ}
      {x | ∃ h : x ∈ X, (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈ φ '' {c | Cone.lev c < t}}
      {x | ∃ h : x ∈ X, (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈ (φ '' {c | Cone.lev c ≤ t})ᶜ} := by
  set Oz := φ '' {c | Cone.lev c < t} with hOz
  set Kz := φ '' {c | Cone.lev c ≤ t} with hKz
  have hOzo : IsOpen Oz := Cone.isOpen_image_of_embedding hφ ho
    (isOpen_lt Cone.continuous_lev continuous_const)
    (fun c hc' => Cone.notMem_base_of_lev (lt_trans hc' ht1))
  have hφc : IsClosedEmbedding φ := ⟨hφ, hcl⟩
  have hKzc : IsClosed Kz := hφc.isClosedMap _ (isClosed_le Cone.continuous_lev continuous_const)
  have hOK : Oz ⊆ Kz := image_mono fun c (hc' : Cone.lev c < t) => hc'.le
  have hinj := hφ.injective
  have hA : ∀ x (hx : x ∈ X), x ∈ A → (Quot.mk _ ⟨x, hx⟩ : Contract X A) = φ Cone.apex := by
    intro x hx hxA
    rw [hφa]
    exact Quot.sound (Or.inr ⟨hxA, ha₀⟩)
  have hA' : ∀ p : X, (Quot.mk _ p : Contract X A) = φ Cone.apex → p.val ∈ A := by
    intro p hp
    rw [hφa] at hp
    rcases Contract.mk_eq_mk.1 hp with rfl | ⟨h1, -⟩
    · exact ha₀
    · exact h1
  set UA := {x | ∃ h : x ∈ X, (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈ Oz} with hUA
  set UB := {x | ∃ h : x ∈ X, (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈ Kzᶜ} with hUB
  set w := {x | ∃ h : x ∈ X, (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈ Kz ∩ Ozᶜ} with hw
  have hAUA : A ⊆ UA := fun x hxA => ⟨hF.subset_left hxA, by
    rw [hA x _ hxA]
    exact ⟨Cone.apex, show Cone.lev Cone.apex < t from ht0, rfl⟩⟩
  have hUAB : ∀ x ∈ UB, x ∉ A := fun x ⟨_, hx⟩ hxA => hx (hOK (hAUA hxA).2)
  have hBUB : B ⊆ UB := fun x hxB => ⟨hF.subset_right hxB, hB x _ hxB⟩
  have hsplit : IsSplit X A B w UA UB := by
    refine ⟨?_, ?_, (Contract.relOpen_preimage hOzo).mono sdiff_subset,
      (Contract.relOpen_preimage hKzc.isOpen_compl).mono sdiff_subset, hAUA, hBUB, ?_, ?_⟩
    · ext x
      constructor
      · rintro (⟨h, hx⟩ | ⟨h, hx⟩)
        · exact ⟨h, fun ⟨_, hw'⟩ => hw'.2 hx⟩
        · exact ⟨h, fun ⟨_, hw'⟩ => hx hw'.1⟩
      · rintro ⟨h, hxw⟩
        by_cases h1 : (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈ Oz
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, fun h2 => hxw ⟨h, h2, h1⟩⟩
    · rw [disjoint_left]
      rintro x ⟨_, hx⟩ ⟨_, hx'⟩
      exact hx' (hOK hx)
    · refine ⟨⟨a₀.val, ha₀⟩, fun P hPo hPc hAP => ?_⟩
      have hUAo : RelOpen X UA := Contract.relOpen_preimage hOzo
      have h1o : RelOpen X (UA ∩ P) := (hPo.congr (Q := UA ∩ P) fun x hx =>
        ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩).trans hUAo inter_subset_left
      have h2o : RelOpen X (UA ∩ Pᶜ) := ((relClosed_iff_relOpen_compl.1 hPc).congr
        (Q := UA ∩ Pᶜ) fun x hx =>
        ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩).trans hUAo inter_subset_left
      have s1 : ∀ x ∈ A, ∀ y ∈ A, x ∈ UA ∩ P → y ∈ UA ∩ P :=
        fun _ _ y hy _ => ⟨hAUA hy, hAP hy⟩
      have s2 : ∀ x ∈ A, ∀ y ∈ A, x ∈ UA ∩ Pᶜ → y ∈ UA ∩ Pᶜ :=
        fun x hx _ _ h => absurd (hAP hx) h.2
      have hcov : Oz ⊆ Contract.img X A (UA ∩ P) ∪ Contract.img X A (UA ∩ Pᶜ) := by
        intro z hz
        obtain ⟨p, rfl⟩ := Quot.exists_rep z
        have hp : p.val ∈ UA := ⟨p.property, hz⟩
        by_cases hpP : p.val ∈ P
        · exact Or.inl ⟨p, ⟨hp, hpP⟩, rfl⟩
        · exact Or.inr ⟨p, ⟨hp, hpP⟩, rfl⟩
      have hdis : Disjoint (Contract.img X A (UA ∩ P)) (Contract.img X A (UA ∩ Pᶜ)) := by
        rw [disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ hq
        exact ((Contract.mem_img s2).1 hq).2 hp.2
      have hsub := ((Cone.isPreconnected_lev_lt t).image φ
        hφ.continuous.continuousOn).subset_left_of_subset_union (Contract.isOpen_img h1o s1)
        (Contract.isOpen_img h2o s2) hdis hcov
        ⟨φ Cone.apex, ⟨Cone.apex, show Cone.lev Cone.apex < t from ht0, rfl⟩,
          ⟨a₀, ⟨hAUA ha₀, hAP ha₀⟩, hφa.symm⟩⟩
      rintro x ⟨h, hxO⟩
      exact ((Contract.mem_img s1).1 (hsub hxO)).2
    · refine ⟨hF.nonempty_right, fun P hPo hPc hBP => ?_⟩
      have hUBo : RelOpen X UB := Contract.relOpen_preimage hKzc.isOpen_compl
      have h1o : RelOpen X (UB ∩ P) := (hPo.congr (Q := UB ∩ P) fun x hx =>
        ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩).trans hUBo inter_subset_left
      have h2o : RelOpen X (UB ∩ Pᶜ) := ((relClosed_iff_relOpen_compl.1 hPc).congr
        (Q := UB ∩ Pᶜ) fun x hx =>
        ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩).trans hUBo inter_subset_left
      have s1 : ∀ x ∈ A, ∀ y ∈ A, x ∈ UB ∩ P → y ∈ UB ∩ P :=
        fun x hx _ _ h => absurd hx (hUAB x h.1)
      have s2 : ∀ x ∈ A, ∀ y ∈ A, x ∈ UB ∩ Pᶜ → y ∈ UB ∩ Pᶜ :=
        fun x hx _ _ h => absurd hx (hUAB x h.1)
      set V1 := Contract.img X A (UB ∩ P) with hV1d
      set V2 := Contract.img X A (UB ∩ Pᶜ) with hV2d
      have hV1 : IsOpen V1 := Contract.isOpen_img h1o s1
      have hV2 : IsOpen V2 := Contract.isOpen_img h2o s2
      have hdis : Disjoint V1 V2 := by
        rw [disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ hq
        exact ((Contract.mem_img s2).1 hq).2 hp.2
      have hV1K : V1 ⊆ Kzᶜ := by
        rintro _ ⟨p, hp, rfl⟩
        exact hp.1.2
      have hV2K : V2 ⊆ Kzᶜ := by
        rintro _ ⟨p, hp, rfl⟩
        exact hp.1.2
      have hcov : Kzᶜ ⊆ V1 ∪ V2 := by
        intro z hz
        obtain ⟨p, rfl⟩ := Quot.exists_rep z
        have hp : p.val ∈ UB := ⟨p.property, hz⟩
        by_cases hpP : p.val ∈ P
        · exact Or.inl ⟨p, ⟨hp, hpP⟩, rfl⟩
        · exact Or.inr ⟨p, ⟨hp, hpP⟩, rfl⟩
      have hlevK : ∀ c, t < Cone.lev c → φ c ∈ Kzᶜ := by
        rintro c hc' ⟨c', hc'', e⟩
        rw [hinj e] at hc''
        exact absurd (lt_of_lt_of_le hc' hc'') (lt_irrefl _)
      set G := {s : S | φ (Cone.pt s 1) ∈ V1} with hGd
      set H := {s : S | φ (Cone.pt s 1) ∈ V2} with hHd
      have hβ : Continuous fun s : S => φ (Cone.pt s 1) :=
        hφ.continuous.comp (Cone.continuous_pt.comp (continuous_id.prodMk continuous_const))
      have hGo : IsOpen G := hV1.preimage hβ
      have hHo : IsOpen H := hV2.preimage hβ
      have hGH : ∀ s, s ∈ G ∨ s ∈ H := fun s =>
        hcov (hlevK _ (by rw [Cone.lev_pt, Icc.coe_one]; exact ht1))
      have hray : ∀ s (u : I), t < u →
          (s ∈ G → φ (Cone.pt s u) ∈ V1) ∧ (s ∈ H → φ (Cone.pt s u) ∈ V2) := by
        intro s u hu
        have hR := (Cone.isPreconnected_ray s u).image φ hφ.continuous.continuousOn
        have hRK : φ '' ((fun v : I => Cone.pt s v) '' {v : I | (u : ℝ) ≤ v}) ⊆ V1 ∪ V2 := by
          rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          exact hcov (hlevK _ (lt_of_lt_of_le hu hv))
        have hu1 : φ (Cone.pt s u) ∈ φ '' ((fun v : I => Cone.pt s v) '' {v : I | (u : ℝ) ≤ v}) :=
          ⟨_, ⟨u, show (u : ℝ) ≤ u from le_rfl, rfl⟩, rfl⟩
        have h1 : φ (Cone.pt s 1) ∈ φ '' ((fun v : I => Cone.pt s v) '' {v : I | (u : ℝ) ≤ v}) :=
          ⟨_, ⟨1, by rw [mem_ofPred_eq, Icc.coe_one]; exact u.property.2, rfl⟩, rfl⟩
        exact ⟨fun hs => hR.subset_left_of_subset_union hV1 hV2 hdis hRK ⟨_, h1, hs⟩ hu1,
          fun hs => hR.subset_right_of_subset_union hV1 hV2 hdis hRK ⟨_, h1, hs⟩ hu1⟩
      have hbase : ∀ G' : Set S, {c : Cone S | ∃ s ∈ G', ∃ u : I, (0 : ℝ) < u ∧ (u : ℝ) < 1 ∧
          c = Cone.pt s u} ⊆ Cone.baseᶜ := by
        rintro G' _ ⟨s, -, u, -, hu, rfl⟩
        exact Cone.notMem_base_of_lev hu
      set W1 := V1 ∪ φ '' {c : Cone S | ∃ s ∈ G, ∃ u : I, (0 : ℝ) < u ∧ (u : ℝ) < 1 ∧
        c = Cone.pt s u} with hW1d
      set W2 := V2 ∪ φ '' {c : Cone S | ∃ s ∈ H, ∃ u : I, (0 : ℝ) < u ∧ (u : ℝ) < 1 ∧
        c = Cone.pt s u} with hW2d
      have hW1 : IsOpen W1 := hV1.union (Cone.isOpen_image_of_embedding hφ ho
        (Cone.isOpen_band hGo le_rfl) (hbase G))
      have hW2 : IsOpen W2 := hV2.union (Cone.isOpen_image_of_embedding hφ ho
        (Cone.isOpen_band hHo le_rfl) (hbase H))
      have hWdis : ∀ z, z ∈ W1 → z ∈ W2 → False := by
        intro z hz1 hz2
        rcases hz1 with hz1 | ⟨c, ⟨s, hs, u, hu0, hu1, rfl⟩, rfl⟩ <;>
          rcases hz2 with hz2 | ⟨c', ⟨s', hs', u', hu0', hu1', rfl⟩, e⟩
        · exact disjoint_left.1 hdis hz1 hz2
        · rw [← e] at hz1
          rcases lt_or_ge t u' with h | h
          · exact disjoint_left.1 hdis hz1 ((hray s' u' h).2 hs')
          · exact hV1K hz1 ⟨_, show Cone.lev (Cone.pt s' u') ≤ t from h, rfl⟩
        · rcases lt_or_ge t u with h | h
          · exact disjoint_left.1 hdis ((hray s u h).1 hs) hz2
          · exact hV2K hz2 ⟨_, show Cone.lev (Cone.pt s u) ≤ t from h, rfl⟩
        · rcases Cone.pt_eq_pt.1 (hinj e) with ⟨rfl, -⟩ | ⟨h0, -⟩
          · exact disjoint_left.1 hdis hs hs'
          · rw [h0, Icc.coe_zero] at hu0'
            exact lt_irrefl _ hu0'
      have hW : ∀ x (h : x ∈ X), x ∉ A → (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈ W1 ∨
          (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈ W2 := by
        intro x h hxA
        by_cases hK : (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈ Kz
        · obtain ⟨c, hc', e⟩ := hK
          rcases le_or_gt (Cone.lev c) 0 with hn | hc0
          · rw [Cone.eq_apex_of_lev hn] at e
            exact absurd (hA' ⟨x, h⟩ e.symm) hxA
          obtain ⟨s, u, hu0, rfl⟩ := Cone.eq_pt_of_lev_pos hc0
          have hu1 : (u : ℝ) < 1 := lt_of_le_of_lt hc' ht1
          rcases hGH s with hs | hs
          · exact Or.inl (Or.inr ⟨_, ⟨s, hs, u, hu0, hu1, rfl⟩, e⟩)
          · exact Or.inr (Or.inr ⟨_, ⟨s, hs, u, hu0, hu1, rfl⟩, e⟩)
        · rcases hcov hK with h1 | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl h2)
      set P' := {x | ∃ h : x ∈ X, (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈ W1} with hP'd
      have hP'o : RelOpen (X \ A) P' := (Contract.relOpen_preimage hW1).mono sdiff_subset
      have hP'c : RelClosed (X \ A) P' := by
        rw [relClosed_iff_relOpen_compl]
        refine ((Contract.relOpen_preimage hW2).mono sdiff_subset).congr fun x hx => ?_
        constructor
        · rintro ⟨_, h2⟩ ⟨_, h1⟩
          exact hWdis _ h1 h2
        · intro hx'
          rcases hW x hx.1 hx.2 with h1 | h2
          · exact absurd ⟨hx.1, h1⟩ hx'
          · exact ⟨hx.1, h2⟩
      have hBP' : B ⊆ P' := fun x hxB =>
        ⟨(hBUB hxB).1, Or.inl ⟨⟨x, (hBUB hxB).1⟩, ⟨hBUB hxB, hBP hxB⟩, rfl⟩⟩
      have hall := hF.fi_c.1.2 P' hP'o hP'c hBP'
      rintro x ⟨h, hxK⟩
      obtain ⟨_, hx1⟩ := hall ⟨h, hUAB x ⟨h, hxK⟩⟩
      rcases hx1 with hx1 | ⟨c, ⟨s, hs, u, hu0, hu1, rfl⟩, e⟩
      · exact ((Contract.mem_img s1).1 hx1).2
      · rcases lt_or_ge t u with htu | htu
        · exact ((Contract.mem_img s1).1 (e ▸ (hray s u htu).1 hs)).2
        · have : φ (Cone.pt s u) ∈ Kz := ⟨_, show Cone.lev (Cone.pt s u) ≤ t from htu, rfl⟩
          exact absurd (e ▸ this) hxK
  exact hsplit

set_option linter.longDeclaration false in
/-- **The boundary of a small conical neighbourhood of `A` is regularly immersed (page 6,
Exemple).** With `φ : Cône(S) → X/A` a conical neighbourhood of `a`, `S` non-empty, and
`0 < t ≤ 1/2`, the preimage `w` in `X` of the level `t` is regularly immersed in `X`: the band
`t/2 ≤ u ≤ 3t/2` of the cone, its level `t` contracted, is a cone on `S ⊔ S` around the point `w`
of `X/w`. No separation is assumed: the topologies of `X/A` and `X/w` are compared on the band by
hand, through the fold of the band (`Cone.fold`), continuous on the open band, which is a left
inverse of the cone map. -/
theorem regImm_cone_level [TopologicalSpace S] [CompactSpace S] (hS : Nonempty S) {a₀ : X}
    (ha₀ : a₀.val ∈ A) {φ : Cone S → Contract X A} (hφ : IsEmbedding φ)
    (hcl : IsClosed (range φ)) (hφa : φ Cone.apex = Quot.mk _ a₀)
    (ho : IsOpen (φ '' Cone.baseᶜ)) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    RegImm X {x | ∃ h : x ∈ X, (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈
      φ '' {c | Cone.lev c ≤ t} ∩ (φ '' {c | Cone.lev c < t})ᶜ} := by
  obtain ⟨s₀⟩ := hS
  set w := {x | ∃ h : x ∈ X, (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈
      φ '' {c | Cone.lev c ≤ t} ∩ (φ '' {c | Cone.lev c < t})ᶜ} with hw_def
  have hinj := hφ.injective
  have hw : ∀ p : X, p.val ∈ w ↔ ∃ c, Cone.lev c = t ∧ φ c = Quot.mk _ p := by
    intro p
    constructor
    · rintro ⟨_, ⟨c, hc, e⟩, hn⟩
      exact ⟨c, le_antisymm hc (not_lt.1 fun h => hn ⟨c, h, e⟩), e⟩
    · rintro ⟨c, hc, e⟩
      refine ⟨p.property, ⟨c, le_of_eq hc, e⟩, ?_⟩
      rintro ⟨c', hc', e'⟩
      have hlt : Cone.lev c' < t := hc'
      rw [hinj (e'.trans e.symm), hc] at hlt
      exact lt_irrefl _ hlt
  have hnA : ∀ (p : X) c, 0 < Cone.lev c → φ c = Quot.mk _ p → p.val ∉ A := by
    intro p c hc e hpA
    have : φ c = φ Cone.apex := by
      rw [e, hφa]
      exact Quot.sound (Or.inr ⟨hpA, ha₀⟩)
    rw [hinj this, Cone.lev_apex] at hc
    exact lt_irrefl _ hc
  have hout : ∀ p : X, p.val ∉ A → Quot.out (Quot.mk _ p : Contract X A) = p := by
    intro p hp
    rcases Contract.mk_eq_mk.1 (Quot.out_eq (Quot.mk _ p : Contract X A)) with h | ⟨-, h⟩
    · exact h
    · exact absurd h hp
  have hφout : ∀ c, (Quot.mk _ (Quot.out (φ c)) : Contract X A) = φ c := fun c => Quot.out_eq _
  -- the levels of the points `Cone.unfold t e`
  have hband : ∀ e : (S ⊕ S) × I, t / 2 ≤ Cone.lev (Cone.unfold t e) ∧
      Cone.lev (Cone.unfold t e) ≤ 3 * t / 2 ∧ ((e.2 : ℝ) < 1 →
        t / 2 < Cone.lev (Cone.unfold t e) ∧ Cone.lev (Cone.unfold t e) < 3 * t / 2) := by
    rintro ⟨k, v⟩
    have h := abs_le.1 (le_of_eq (Cone.lev_unfold ht0 ht1 k v))
    have h1 := v.property.2
    refine ⟨by nlinarith, by nlinarith, fun hv => ⟨?_, ?_⟩⟩
    · change (v : ℝ) < 1 at hv
      nlinarith
    · change (v : ℝ) < 1 at hv
      nlinarith
  have hband0 : ∀ k : S ⊕ S, Cone.lev (Cone.unfold t (k, 0)) = t := by
    intro k
    have h := Cone.lev_unfold ht0 ht1 k 0
    rw [Icc.coe_zero, zero_mul, abs_eq_zero, sub_eq_zero] at h
    exact h
  have hU1 : IsOpen {c : Cone S | 0 < Cone.lev c ∧ Cone.lev c < 1} :=
    (isOpen_lt continuous_const Cone.continuous_lev).inter
      (isOpen_lt Cone.continuous_lev continuous_const)
  have hO1 : IsOpen (φ '' {c : Cone S | 0 < Cone.lev c ∧ Cone.lev c < 1}) :=
    Cone.isOpen_image_of_embedding hφ ho hU1 fun c hc => Cone.notMem_base_of_lev hc.2
  have hU1u : ∀ e, Cone.unfold t e ∈ {c : Cone S | 0 < Cone.lev c ∧ Cone.lev c < 1} := fun e =>
    ⟨by linarith [(hband e).1], by linarith [(hband e).2.1]⟩
  have hw_out : ∀ k, (Quot.out (φ (Cone.unfold t (k, 0)))).val ∈ w := fun k =>
    (hw _).2 ⟨_, hband0 k, (hφout _).symm⟩
  -- the cone map `ψ : Cône(S ⊔ S) → X/w`
  have hcont_out : ContinuousOn (fun z : Contract X A => Quot.out z)
      (φ '' {c : Cone S | 0 < Cone.lev c ∧ Cone.lev c < 1}) := by
    refine continuousOn_quot hO1 (continuous_id.continuousOn.congr ?_)
    rintro p ⟨c, hc, e⟩
    exact hout p (hnA p c hc.1 e)
  let ψ : Cone (S ⊕ S) → Contract X w := Quot.lift (Sum.elim
    (fun e => (Quot.mk _ (Quot.out (φ (Cone.unfold t e))) : Contract X w))
    fun _ => Quot.mk _ (Quot.out (φ (Cone.unfold t (Sum.inl s₀, 0))))) (by
      have key : ∀ x, coneBot (S ⊕ S) x → Sum.elim
          (fun e => (Quot.mk _ (Quot.out (φ (Cone.unfold t e))) : Contract X w))
          (fun _ => Quot.mk _ (Quot.out (φ (Cone.unfold t (Sum.inl s₀, 0))))) x =
            Quot.mk _ (Quot.out (φ (Cone.unfold t (Sum.inl s₀, 0)))) := by
        rintro (⟨k, v⟩ | ⟨⟩) h
        · change v = 0 at h
          subst h
          exact Quot.sound (Or.inr ⟨hw_out k, hw_out (Sum.inl s₀)⟩)
        · rfl
      rintro x y (rfl | ⟨hx, hy⟩)
      · rfl
      · rw [key x hx, key y hy])
  have hψc : Continuous ψ := by
    refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨?_, continuous_const⟩)
    exact continuous_quot_mk.comp (hcont_out.comp_continuous
      (hφ.continuous.comp (Cone.continuous_unfold t)) fun e => ⟨_, hU1u e, rfl⟩)
  have hψform : ∀ c, ∃ e : (S ⊕ S) × I,
      ψ c = Quot.mk _ (Quot.out (φ (Cone.unfold t e))) ∧ (Cone.lev c < 1 → (e.2 : ℝ) < 1) := by
    intro c
    rcases Cone.cases c with rfl | ⟨k, v, rfl⟩
    · exact ⟨(Sum.inl s₀, 0), rfl, fun _ => by
        change ((0 : I) : ℝ) < 1
        rw [Icc.coe_zero]
        exact one_pos⟩
    · exact ⟨(k, v), rfl, fun h => h⟩
  -- the fold `ρ : X/w → Cône(S ⊔ S)`, a left inverse of `ψ`, continuous on the open band
  have : Nonempty (Cone S) := ⟨Cone.apex⟩
  let ρ : Contract X w → Cone (S ⊕ S) :=
    Quot.lift (fun p : X => Cone.fold t (Function.invFun φ (Quot.mk _ p))) (by
      rintro p q (rfl | ⟨hp, hq⟩)
      · rfl
      · obtain ⟨c, hc, e⟩ := (hw p).1 hp
        obtain ⟨c', hc', e'⟩ := (hw q).1 hq
        rw [← e, ← e', Function.leftInverse_invFun hinj c, Function.leftInverse_invFun hinj c',
          Cone.fold_of_lev_eq ht0 hc, Cone.fold_of_lev_eq ht0 hc'])
  set Om : Set (Contract X w) :=
    Quot.mk _ '' {p : X | (Quot.mk _ p : Contract X A) ∈
      φ '' {c : Cone S | 0 < Cone.lev c ∧ Cone.lev c < 1}} with hOm_def
  have hOm_pre : Quot.mk _ ⁻¹' Om = {p : X | (Quot.mk _ p : Contract X A) ∈
      φ '' {c : Cone S | 0 < Cone.lev c ∧ Cone.lev c < 1}} := by
    ext p
    constructor
    · rintro ⟨q, hq, e⟩
      rcases Contract.mk_eq_mk.1 e with rfl | ⟨-, hp'⟩
      · exact hq
      · obtain ⟨c, hc, e'⟩ := (hw p).1 hp'
        exact ⟨c, ⟨by rw [hc]; exact ht0, by rw [hc]; linarith⟩, e'⟩
    · intro hp
      exact ⟨p, hp, rfl⟩
  have hOm : IsOpen Om := by
    refine isOpen_coinduced.2 ?_
    change IsOpen (Quot.mk _ ⁻¹' Om)
    rw [hOm_pre]
    exact hO1.preimage continuous_quot_mk
  have hκ : ContinuousOn (fun z => Cone.fold t (Function.invFun φ z))
      (φ '' {c : Cone S | 0 < Cone.lev c ∧ Cone.lev c < 1}) := by
    rw [continuousOn_open_iff hO1]
    intro V hV
    have : φ '' {c : Cone S | 0 < Cone.lev c ∧ Cone.lev c < 1} ∩
        (fun z => Cone.fold t (Function.invFun φ z)) ⁻¹' V =
        φ '' ({c : Cone S | 0 < Cone.lev c ∧ Cone.lev c < 1} ∩ Cone.fold t ⁻¹' V) := by
      ext z
      constructor
      · rintro ⟨⟨c, hc, rfl⟩, hz⟩
        change Cone.fold t (Function.invFun φ (φ c)) ∈ V at hz
        rw [Function.leftInverse_invFun hinj c] at hz
        exact ⟨c, ⟨hc, hz⟩, rfl⟩
      · rintro ⟨c, ⟨hc, hcV⟩, rfl⟩
        refine ⟨⟨c, hc, rfl⟩, ?_⟩
        change Cone.fold t (Function.invFun φ (φ c)) ∈ V
        rw [Function.leftInverse_invFun hinj c]
        exact hcV
    rw [this]
    exact Cone.isOpen_image_of_embedding hφ ho
      (((Cone.continuousOn_fold t).mono (fun _ hc => hc.1 :
        {c : Cone S | 0 < Cone.lev c ∧ Cone.lev c < 1} ⊆ {c | 0 < Cone.lev c}))
        |>.isOpen_inter_preimage hU1 hV)
      (fun c hc => Cone.notMem_base_of_lev hc.1.2)
  have hρ : ContinuousOn ρ Om := by
    refine continuousOn_quot hOm ?_
    rw [hOm_pre]
    exact hκ.comp continuous_quot_mk.continuousOn fun p hp => hp
  have hρψ : ∀ c, ρ (ψ c) = c := by
    intro c
    rcases Cone.cases c with rfl | ⟨k, v, rfl⟩
    · change Cone.fold t (Function.invFun φ
        (Quot.mk _ (Quot.out (φ (Cone.unfold t (Sum.inl s₀, 0)))))) = Cone.apex
      rw [hφout, Function.leftInverse_invFun hinj]
      exact Cone.fold_of_lev_eq ht0 (hband0 _)
    · change Cone.fold t (Function.invFun φ
        (Quot.mk _ (Quot.out (φ (Cone.unfold t (k, v)))))) = Cone.pt k v
      rw [hφout, Function.leftInverse_invFun hinj]
      exact Cone.fold_unfold ht0 ht1 k v
  have hψOm : ∀ c, ψ c ∈ Om := by
    intro c
    obtain ⟨e, he, -⟩ := hψform c
    rw [he]
    exact ⟨_, ⟨_, hU1u e, (hφout _).symm⟩, rfl⟩
  have hψi : IsInducing ψ := by
    refine ⟨le_antisymm (continuous_iff_le_induced.1 hψc)
      (TopologicalSpace.le_def.2 fun U hU => ?_)⟩
    refine isOpen_induced_iff.2 ⟨Om ∩ ρ ⁻¹' U, hρ.isOpen_inter_preimage hOm hU, ?_⟩
    ext c
    constructor
    · intro h
      have h2 : ρ (ψ c) ∈ U := h.2
      rwa [hρψ] at h2
    · intro h
      refine ⟨hψOm c, ?_⟩
      change ρ (ψ c) ∈ U
      rwa [hρψ]
  -- the points of `X` over the image of `ψ`
  have hpre_sub : ∀ (p : X) c, (Quot.mk _ p : Contract X w) = ψ c → ∃ c',
      φ c' = Quot.mk _ p ∧ t / 2 ≤ Cone.lev c' ∧ Cone.lev c' ≤ 3 * t / 2 ∧
        (Cone.lev c < 1 → t / 2 < Cone.lev c' ∧ Cone.lev c' < 3 * t / 2) := by
    intro p c h
    obtain ⟨e, he, he1⟩ := hψform c
    rw [he] at h
    rcases Contract.mk_eq_mk.1 h with rfl | ⟨hp, -⟩
    · exact ⟨_, (hφout _).symm, (hband e).1, (hband e).2.1, fun h => (hband e).2.2 (he1 h)⟩
    · obtain ⟨c', hc', e'⟩ := (hw p).1 hp
      refine ⟨c', e', by rw [hc']; linarith, by rw [hc']; linarith, fun _ => ⟨?_, ?_⟩⟩
      · rw [hc']
        linarith
      · rw [hc']
        linarith
  have hsec : ∀ (p : X) c, φ c = Quot.mk _ p → t / 2 ≤ Cone.lev c → Cone.lev c ≤ 3 * t / 2 →
      ∃ c₁, ψ c₁ = Quot.mk _ p ∧
        (t / 2 < Cone.lev c → Cone.lev c < 3 * t / 2 → c₁ ∉ Cone.base) := by
    intro p c e h1 h2
    obtain ⟨k, v, hu, hv⟩ := Cone.exists_unfold ht0 h1 h2
    refine ⟨Cone.pt k v, ?_, fun a b hb => ?_⟩
    · change Quot.mk _ (Quot.out (φ (Cone.unfold t (k, v)))) = Quot.mk _ p
      rw [hu, e, hout p (hnA p c (by linarith) e)]
    · have := hv a b
      rw [Cone.pt_mem_base.1 hb, Icc.coe_one] at this
      exact lt_irrefl _ this
  have hcl' : IsClosed (range ψ) := by
    have hK : IsClosed (φ '' {c : Cone S | t / 2 ≤ Cone.lev c ∧ Cone.lev c ≤ 3 * t / 2}) :=
      (⟨hφ, hcl⟩ : IsClosedEmbedding φ).isClosedMap _
        ((isClosed_le continuous_const Cone.continuous_lev).inter
          (isClosed_le Cone.continuous_lev continuous_const))
    refine isClosed_coinduced.2 ?_
    have : Quot.mk _ ⁻¹' range ψ = {p : X | (Quot.mk _ p : Contract X A) ∈
        φ '' {c : Cone S | t / 2 ≤ Cone.lev c ∧ Cone.lev c ≤ 3 * t / 2}} := by
      ext p
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨c', e', h1, h2, -⟩ := hpre_sub p c hc.symm
        exact ⟨c', ⟨h1, h2⟩, e'⟩
      · rintro ⟨c, ⟨h1, h2⟩, e⟩
        obtain ⟨c₁, hc₁, -⟩ := hsec p c e h1 h2
        exact ⟨c₁, hc₁⟩
    change IsClosed (Quot.mk _ ⁻¹' range ψ)
    rw [this]
    exact hK.preimage continuous_quot_mk
  have hopen : IsOpen (ψ '' Cone.baseᶜ) := by
    have hUo : IsOpen (φ '' {c : Cone S | t / 2 < Cone.lev c ∧ Cone.lev c < 3 * t / 2}) :=
      Cone.isOpen_image_of_embedding hφ ho
        ((isOpen_lt continuous_const Cone.continuous_lev).inter
          (isOpen_lt Cone.continuous_lev continuous_const))
        fun c hc => Cone.notMem_base_of_lev (by linarith [hc.2])
    refine isOpen_coinduced.2 ?_
    have : Quot.mk _ ⁻¹' (ψ '' Cone.baseᶜ) = {p : X | (Quot.mk _ p : Contract X A) ∈
        φ '' {c : Cone S | t / 2 < Cone.lev c ∧ Cone.lev c < 3 * t / 2}} := by
      ext p
      constructor
      · rintro ⟨c, hc, e⟩
        obtain ⟨c', e', -, -, h⟩ := hpre_sub p c e.symm
        exact ⟨c', h (Cone.lev_lt_one_of_notMem_base hc), e'⟩
      · rintro ⟨c, ⟨h1, h2⟩, e⟩
        obtain ⟨c₁, hc₁, hb⟩ := hsec p c e h1.le h2.le
        exact ⟨c₁, hb h1 h2, hc₁⟩
    change IsOpen (Quot.mk _ ⁻¹' (ψ '' Cone.baseᶜ))
    rw [this]
    exact hUo.preimage continuous_quot_mk
  refine ⟨Quot.out (φ (Cone.unfold t (Sum.inl s₀, 0))), hw_out _,
    hasConeNbhd_univ_iff.2 ⟨S ⊕ S, inferInstance, inferInstance, ψ,
      ⟨hψi, Function.LeftInverse.injective hρψ⟩, hcl',
      mem_of_superset (hopen.mem_nhds ⟨Cone.apex, Cone.apex_notMem_base, rfl⟩)
        (image_subset_range _ _), rfl, hopen⟩⟩

/-- **The boundary of a small conical neighbourhood of `A` is a lieu of page 6 (page 6,
Exemple).** If `A` is regularly immersed in `X` and `N ⊇ A` is open in `X` and misses `B`, there
is a lieu `w` of the faille, regularly immersed in `X`, with `w` and its side `U_{A,w}` inside
`N`: the preimage of the level `t` of a conical neighbourhood of `a ∈ X/A`, for `t` small
(`isSplit_cone_level`, `regImm_cone_level`). -/
theorem exists_lieu_near_left_reg (hF : FailleABC X A B) (hR : RegImm X A) {N : Set α}
    (hN : RelOpen X N) (hAN : A ⊆ N) (hNB : Disjoint N B) :
    ∃ w, IsLieuInt X A B w ∧ w ⊆ N ∧ side X w A ⊆ N ∧ RegImm X w := by
  obtain ⟨a₀, ha₀, hc⟩ := hR
  obtain ⟨S, _, _, φ, hφ, hcl, hn, hφa, ho⟩ := hasConeNbhd_univ_iff.1 hc
  have hsN : ∀ x ∈ A, ∀ y ∈ A, x ∈ N → y ∈ N := fun _ _ y hy _ => hAN hy
  have hNo : IsOpen (Contract.img X A N) := Contract.isOpen_img hN hsN
  have hmemN : ∀ p : X, (Quot.mk _ p : Contract X A) ∈ Contract.img X A N → p.val ∈ N :=
    fun p h => (Contract.mem_img hsN).1 h
  have hO : φ ⁻¹' Contract.img X A N ∈ 𝓝 (Cone.apex : Cone S) :=
    hφ.continuous.continuousAt.preimage_mem_nhds
      (hNo.mem_nhds (by rw [hφa]; exact ⟨a₀, hAN ha₀, rfl⟩))
  obtain ⟨t₀, ht₀, hlev⟩ := Cone.exists_level_subset hO
  set t : ℝ := min (t₀ / 2) (1 / 2) with ht_def
  have ht0 : 0 < t := lt_min (half_pos ht₀) (by norm_num)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htt : t ≤ t₀ := le_trans (min_le_left _ _) (by linarith)
  have hKN : ∀ c, Cone.lev c ≤ t → φ c ∈ Contract.img X A N := by
    intro c hc'
    apply hlev
    rcases Cone.cases c with rfl | ⟨s, u, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨s, u, le_trans hc' htt, rfl⟩
  have ht2 : t ≤ 1 / 2 := min_le_right _ _
  have hA : ∀ x (hx : x ∈ X), x ∈ A ↔ (Quot.mk _ ⟨x, hx⟩ : Contract X A) = φ Cone.apex := by
    intro x hx
    rw [hφa]
    constructor
    · intro hxA
      exact Quot.sound (Or.inr ⟨hxA, ha₀⟩)
    · intro e
      rcases Contract.mk_eq_mk.1 e with h | ⟨h, -⟩
      · have hx' : x = a₀.val := congrArg Subtype.val h
        rw [hx']
        exact ha₀
      · exact h
  have hS : Nonempty S := by
    by_contra hS
    rw [not_nonempty_iff] at hS
    apply hF.fi_a.2.2.1
    have hr : range φ = {φ Cone.apex} := by
      ext z
      constructor
      · rintro ⟨c, rfl⟩
        rcases Cone.cases c with rfl | ⟨s, -, -⟩
        · rfl
        · exact isEmptyElim s
      · rintro rfl
        exact ⟨_, rfl⟩
    obtain ⟨U, hU, hUo, haU⟩ := mem_nhds_iff.1 hn
    rw [hr] at hU
    have hU' : U = {φ Cone.apex} :=
      Subset.antisymm hU (singleton_subset_iff.2 (by rw [hφa]; exact haU))
    rw [hU'] at hUo
    exact (Contract.relOpen_preimage hUo).congr fun x hx =>
      ⟨fun ⟨h, e⟩ => (hA x h).2 e, fun hxA => ⟨hx, (hA x hx).1 hxA⟩⟩
  have hOzo : IsOpen (φ '' {c | Cone.lev c < t}) := Cone.isOpen_image_of_embedding hφ ho
    (isOpen_lt Cone.continuous_lev continuous_const)
    (fun c hc' => Cone.notMem_base_of_lev (lt_trans hc' ht1))
  have hKzc : IsClosed (φ '' {c | Cone.lev c ≤ t}) := (⟨hφ, hcl⟩ : IsClosedEmbedding φ).isClosedMap
    _ (isClosed_le Cone.continuous_lev continuous_const)
  have hsplit := isSplit_cone_level hF ha₀ hφ hcl hφa ho ht0 ht1 fun x h hxB ⟨c, hc', e⟩ =>
    hNB.ne_of_mem (hmemN ⟨x, h⟩ (e ▸ hKN c hc')) hxB rfl
  refine ⟨{x | ∃ h : x ∈ X, (Quot.mk _ ⟨x, h⟩ : Contract X A) ∈
      φ '' {c | Cone.lev c ≤ t} ∩ (φ '' {c | Cone.lev c < t})ᶜ},
    ⟨fun x ⟨h, _⟩ => h, Contract.relClosed_preimage (hKzc.inter hOzo.isClosed_compl),
    _, _, hsplit⟩, ?_, ?_, regImm_cone_level hS ha₀ hφ hcl hφa ho ht0 ht2⟩
  · rintro x ⟨h, ⟨c, hc', e⟩, -⟩
    exact hmemN ⟨x, h⟩ (e ▸ hKN c hc')
  · rw [hsplit.side_eq_left]
    rintro x ⟨h, ⟨c, hc', e⟩⟩
    exact hmemN ⟨x, h⟩ (e ▸ hKN c (le_of_lt hc'))

/-- **The boundary of a small conical neighbourhood of `A` is a lieu (page 6, Exemple), lieux of
page 4.** If `A` is regularly immersed in `X` and `N ⊇ A` is open in `X` and misses `B`, there
is a lieu `w` of the faille with `w` and its side `U_{A,w}` inside `N`: the preimage of the level
`t` of a conical neighbourhood of `a ∈ X/A`, for `t` small. -/
theorem exists_lieu_near_left (hF : FailleABC X A B) (hR : RegImm X A) {N : Set α}
    (hN : RelOpen X N) (hAN : A ⊆ N) (hNB : Disjoint N B) :
    ∃ w, IsLieuInt X A B w ∧ w ⊆ N ∧ side X w A ⊆ N := by
  obtain ⟨w, h1, h2, h3, -⟩ := exists_lieu_near_left_reg hF hR hN hAN hNB
  exact ⟨w, h1, h2, h3⟩

/-- For a lieu `y ≠ A`, an open part `N ⊇ A` of `X` missing `B` such that every lieu `w` with `w`
and `U_{A,w}` inside `N` lies below `y` (`N = U_{A,y}`, or `X ∖ B` if `y = B`). -/
theorem exists_nbhd_below (hF : FailleABC X A B) {y : Set α} (hy : IsLieu X A B y)
    (hyA : y ≠ A) : ∃ N, RelOpen X N ∧ A ⊆ N ∧ Disjoint N B ∧ ∀ w, IsLieuInt X A B w →
      w ⊆ N → side X w A ⊆ N → LieuLe X A B w y := by
  rcases hy with h | h | hy
  · exact absurd h hyA
  · refine ⟨X \ B, ?_, fun x hx => ⟨hF.subset_left hx, fun hxB => hF.fi_b.ne_of_mem hx hxB rfl⟩,
      disjoint_sdiff_left, fun w hw _ _ => ?_⟩
    · exact (relClosed_iff_relOpen_compl.1 hF.fi_a.2.1).congr fun x hx =>
        ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    · rw [h]
      exact (lieuLe_iff hF (Or.inr (Or.inr hw)) (Or.inr (Or.inl rfl))).2 (Or.inr (Or.inl rfl))
  · refine ⟨side X y A, hy.relOpen_side_left, hy.split.subset_left,
      disjoint_of_subset_right hy.split.subset_right hy.split.disj, fun w hw h1 h2 => ?_⟩
    exact (lieuLe_iff hF (Or.inr (Or.inr hw)) (Or.inr (Or.inr hy))).2
      (Or.inr (Or.inr (Or.inr ⟨hw, hy, h1, h2⟩)))

/-- **Page 9, b) at the end `x = A`** (lieux of page 4, the order `LieuLe`): in a faille, two
lieux `y, z ≠ A` (both `> A`) have a common lower bound `w > A`, the boundary of a small conical
neighbourhood of `A` (the Example of page 6). With `not_filtrantP9b_box`, b) holds at `A` and
fails at an interior `x`. -/
@[montpellier "156-2, 9"]
theorem filtrantP9b_left (hF : Faille X A B) {y z : Set α} (hy : IsLieu X A B y)
    (hz : IsLieu X A B z) (hyA : A ≠ y) (hzA : A ≠ z) :
    ∃ w, IsLieu X A B w ∧ LieuLe X A B A w ∧ A ≠ w ∧ LieuLe X A B w y ∧ LieuLe X A B w z := by
  have hF' := hF.toFailleABC
  obtain ⟨Ny, hNyo, hANy, hNyB, hy'⟩ := exists_nbhd_below hF' hy (Ne.symm hyA)
  obtain ⟨Nz, hNzo, hANz, hNzB, hz'⟩ := exists_nbhd_below hF' hz (Ne.symm hzA)
  obtain ⟨w, hw, hwN, hsN⟩ := exists_lieu_near_left hF' hF.fi_d.1 (hNyo.inter' hNzo)
    (subset_inter hANy hANz) (disjoint_of_subset_left inter_subset_left hNyB)
  refine ⟨w, Or.inr (Or.inr hw), (lieuLe_iff hF' (Or.inl rfl) (Or.inr (Or.inr hw))).2
    (Or.inl rfl), fun h => hw.ne_left hF' h.symm,
    hy' w hw (hwN.trans inter_subset_left) (hsN.trans inter_subset_left),
    hz' w hw (hwN.trans inter_subset_right) (hsN.trans inter_subset_right)⟩

/-- **Page 9, b′) at the end `x = B`** (lieux of page 4): two lieux `y, z ≠ B` have a common upper
bound `w < B` (`filtrantP9b_left` for the faille oriented from `B`, NB (2), `lieuLe_swap_iff`). -/
@[montpellier "156-2, 9"]
theorem filtrantP9b'_right (hF : Faille X A B) {y z : Set α} (hy : IsLieu X A B y)
    (hz : IsLieu X A B z) (hyB : B ≠ y) (hzB : B ≠ z) :
    ∃ w, IsLieu X A B w ∧ LieuLe X A B w B ∧ w ≠ B ∧ LieuLe X A B y w ∧ LieuLe X A B z w := by
  have hF' := hF.toFailleABC
  obtain ⟨w, hw, -, h1, h2, h3⟩ := filtrantP9b_left (X := X) (A := B) (B := A)
    ⟨hF'.symm, hF.fi_d.2, hF.fi_d.1⟩ hy.symm hz.symm hyB hzB
  have hw' : IsLieu X A B w := hw.symm
  exact ⟨w, hw', (lieuLe_iff hF' hw' (Or.inr (Or.inl rfl))).2 (Or.inr (Or.inl rfl)),
    Ne.symm h1, (lieuLe_swap_iff hF' hw' hy).1 h2, (lieuLe_swap_iff hF' hw' hz).1 h3⟩

/-- In a faille with regularly immersed ends, every lieu of page 6 is regularly immersed in `X`.
-/
theorem IsLieuReg.regImm (hF : Faille X A B) {C : Set α} (hC : IsLieuReg X A B C) :
    RegImm X C := by
  rcases hC.2 with rfl | rfl | h
  · exact hF.fi_d.1
  · exact hF.fi_d.2
  · exact h

/-- **From `≤` of page 4 to `≤` of page 6**, for a lower lieu `C` regularly immersed in `X`: when
`C ≤ D` with `D` not an end, `C` lies in the side `U_{A,D}`, open in `X` and contained in
`X_{A,D}`, so `C` is regularly immersed in `X_{A,D}` (`regImm_of_relOpen_subset`). -/
theorem lieuLeReg_of_regImm (hF : FailleABC X A B) {C D : Set α} (hC : IsLieu X A B C)
    (hD : IsLieu X A B D) (hCr : RegImm X C) (hle : LieuLe X A B C D) : LieuLeReg X A B C D := by
  have key := (lieuLe_iff hF hC hD).1 hle
  unfold LieuLe lieuxF at hle
  unfold LieuLeReg lieuxFReg
  split_ifs at hle ⊢ with h1 h2
  · exact hle
  · exact ⟨hC, Or.inr (Or.inr hCr)⟩
  · refine ⟨hle, ?_⟩
    rcases key with h | h | h | ⟨-, hD', hCs, -⟩
    · exact Or.inl h
    · exact absurd h h2
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (regImm_of_relOpen_subset
        (union_subset inter_subset_left hD'.1) hD'.relOpen_side_left hCs ?_ hCr))
      intro x hx
      exact Or.inl ⟨hx.1.1, subset_closure hx⟩

/-- `filtrantP9b_left` with moreover the common lower bound `w` regularly immersed in `X`. -/
theorem filtrantP9b_left_regImm (hF : Faille X A B) {y z : Set α} (hy : IsLieu X A B y)
    (hz : IsLieu X A B z) (hyA : A ≠ y) (hzA : A ≠ z) :
    ∃ w, IsLieu X A B w ∧ LieuLe X A B A w ∧ A ≠ w ∧ LieuLe X A B w y ∧ LieuLe X A B w z ∧
      RegImm X w := by
  have hF' := hF.toFailleABC
  obtain ⟨Ny, hNyo, hANy, hNyB, hy'⟩ := exists_nbhd_below hF' hy (Ne.symm hyA)
  obtain ⟨Nz, hNzo, hANz, hNzB, hz'⟩ := exists_nbhd_below hF' hz (Ne.symm hzA)
  obtain ⟨w, hw, hwN, hsN, hwr⟩ := exists_lieu_near_left_reg hF' hF.fi_d.1 (hNyo.inter' hNzo)
    (subset_inter hANy hANz) (disjoint_of_subset_left inter_subset_left hNyB)
  exact ⟨w, Or.inr (Or.inr hw), (lieuLe_iff hF' (Or.inl rfl) (Or.inr (Or.inr hw))).2
    (Or.inl rfl), fun h => hw.ne_left hF' h.symm,
    hy' w hw (hwN.trans inter_subset_left) (hsN.trans inter_subset_left),
    hz' w hw (hwN.trans inter_subset_right) (hsN.trans inter_subset_right), hwr⟩

/-- **Page 9, b) at the end `x = A`, for the lieux of page 6** (the order `LieuLeReg`, as in
`PropP9Page`): in a faille, two lieux `y, z > A` have a common lower bound `w > A`, the boundary
of a small conical neighbourhood of `A`, which is regularly immersed in `X` (`regImm_cone_level`)
and in the `X_{A,y}` (`regImm_of_relOpen_subset`). No separation hypothesis. -/
@[montpellier "156-2, 9"]
theorem filtrantP9b_left_reg (hF : Faille X A B) {y z : Set α} (hy : IsLieuReg X A B y)
    (hz : IsLieuReg X A B z) (hyA : A ≠ y) (hzA : A ≠ z) :
    ∃ w, IsLieuReg X A B w ∧ LieuLeReg X A B A w ∧ A ≠ w ∧ LieuLeReg X A B w y ∧
      LieuLeReg X A B w z := by
  have hF' := hF.toFailleABC
  obtain ⟨w, hw, h1, h2, h3, h4, hwr⟩ := filtrantP9b_left_regImm hF hy.1 hz.1 hyA hzA
  exact ⟨w, ⟨hw, Or.inr (Or.inr hwr)⟩,
    lieuLeReg_of_regImm hF' (Or.inl rfl) hw hF.fi_d.1 h1, h2,
    lieuLeReg_of_regImm hF' hw hy.1 hwr h3, lieuLeReg_of_regImm hF' hw hz.1 hwr h4⟩

/-- **Page 9, b′) at the end `x = B`, for the lieux of page 6**: two lieux `y, z < B` have a
common upper bound `w < B` (`filtrantP9b_left_reg` for the faille oriented from `B`, NB (2)).
No separation hypothesis. -/
@[montpellier "156-2, 9"]
theorem filtrantP9b'_right_reg (hF : Faille X A B) {y z : Set α} (hy : IsLieuReg X A B y)
    (hz : IsLieuReg X A B z) (hyB : B ≠ y) (hzB : B ≠ z) :
    ∃ w, IsLieuReg X A B w ∧ LieuLeReg X A B w B ∧ w ≠ B ∧ LieuLeReg X A B y w ∧
      LieuLeReg X A B z w := by
  have hF' := hF.toFailleABC
  obtain ⟨w, hw, -, h1, h2, h3, hwr⟩ := filtrantP9b_left_regImm (X := X) (A := B) (B := A)
    ⟨hF'.symm, hF.fi_d.2, hF.fi_d.1⟩ hy.1.symm hz.1.symm hyB hzB
  have hw' : IsLieu X A B w := hw.symm
  exact ⟨w, ⟨hw', Or.inr (Or.inr hwr)⟩,
    lieuLeReg_of_regImm hF' hw' (Or.inr (Or.inl rfl)) hwr
      ((lieuLe_iff hF' hw' (Or.inr (Or.inl rfl))).2 (Or.inr (Or.inl rfl))), Ne.symm h1,
    lieuLeReg_of_regImm hF' hy.1 hw' (hy.regImm hF) ((lieuLe_swap_iff hF' hw' hy.1).1 h2),
    lieuLeReg_of_regImm hF' hz.1 hw' (hz.regImm hF) ((lieuLe_swap_iff hF' hw' hz.1).1 h3)⟩

end Ends

end Grothendieck.Folder156_2
