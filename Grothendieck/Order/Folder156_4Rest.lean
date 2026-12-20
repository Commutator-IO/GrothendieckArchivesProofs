/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_4Axioms
public import Mathlib.Order.WellFounded
public import Mathlib.Data.Fin.VecNotation
import Grothendieck.Attr

/-!
# Folder 156-4, pages 76–88: the induced refinement, the smallest stratum, the multishadow

The fifth start of folder 156-4 (`Depart5.Contree`, file `Folder156_4Axioms.lean`) develops,
pages 75 to 80, the *raffinement induit*: for `G ≪ F` and `F' ≤ F`, the largest sub-figure `G'`
of `G` refining `F'` (Proposition of page 76), which the page claims is the infimum of `G` and
`F'` for `≪`; it reduces this to Lemme 1 (page 77, proved in `Folder156_4Axioms.lean`) and
Lemme 2 (page 78), and abandons the latter. It then states that a multistrate `X ≪ F` refines a
smallest stratum of `F` (Proposition, pages 78–79, whose proof of b) uses « les propriétés
fonctorielles des Inf pour `≪` »), and draws two corollaries (pages 80–82). The folder ends on
page 88 with a Proposition on the multishadow, stated without proof. The numbers 4.x are those
of the inventory `docs/review/folder-156-inventory.md`.

**What the formalisation finds.** The infimum property is not a consequence of the axioms
C 1–C 8 of the fifth start, C 5 included: Lemme 2 (4.15), the infimum half of the Proposition of
page 76 (4.13), part b) of the Proposition of pages 78–79 (4.16) and the Corollaire of page 80
(4.17) all fail in an eight-figure model (`TwoCells`), which also has sup-prime multistrates, so
the hypothesis the reading adds up to page 68 does not save them either. The margin of page 78
asserts the missing ingredient: the induced subdivision commutes with infima (`InfComm`); under
it, the page's plan goes through. The Corollaire of pages 80–82 (4.18) is true, and immediate
from C 6 (b) applied to the trivial subdivision `F ≼ F`. The Proposition of page 88 (4.20) is
false: the closed segment (`Segment`) is a model of C 1–C 8 whose top multistrate has an open
shadow that is empty.

## Main results

* 4.18, `cor_p80_82`: for `G ≤ F`, a stratum of `F` refining `G` is a stratum of `G` — C 6 (b)
  with `F' = F`, `G' = G`. The page's longer route through inverse images and C 8 (0)
  (pages 80–82) needs Lemme 2 for a multistrate, which fails; it is not followed.
* `TwoCells`: points `a < d < p, q` (two cells `A = ↓p`, `B = ↓q` glued along `D = ↓d`) and
  `a < d' < x`; the figures are the closed parts `∅, {a}, D, A, B, A ∪ B` and `P_D = ↓d'`,
  `X = ↓x`, with `P_D ≼ D` and `X ≼ A, B, A ∪ B`. `TwoCells.contree`: C 1 to C 8 hold (C 5
  because every non-empty figure contains `a`); `TwoCells.supPrime`: the multistrates are
  sup-prime. There `X ≪ A`, `X ≪ B`, `A ∧ B = D`, and `X` does not refine `D`:
  `not_lemma2_p78` (4.15), `not_propP76Inf` (4.13, the infimum half), `not_prop_p78_b` (4.16 b):
  `X` refines the strata `A` and `B` of `A ∪ B` and no smaller one), `not_cor_p80` (4.17: the
  map `φ` is not defined).
* `cor_p80_of_propP78b`: 4.17 follows from 4.16 b) by the page's argument (« trivial »).
* Under `InfComm` (margin of page 78): `lemma2_p78_of_infComm` (4.15),
  `prop_p76_inf_of_infComm` (4.13, by Lemme 1 and Lemme 2 as on page 77), and, with sup-prime
  multistrates and well-founded `<` (the page's « dimension combinatoire finie »),
  `prop_p78_b_of_infComm` (4.16 b), by the page's minimality argument of page 79) and
  `cor_p80_of_infComm` (4.17).
* 4.20, `not_prop_p88`: in `Segment` (the closed parts of `a, b < c`, with `≼` the equality,
  so that C 5–C 8 hold by `eq_axioms`), the lieux are `{a}` and `{b}`, the shadow of `↓c` is the
  union of those of `{a}` and `{b}`, and condition a) of page 88 (`A° ≠ ∅`) fails.

## Not formalised

The C 8 (0) route of pages 80–82; the Remarque (ii), (iii) of pages 84–85, which assert an
infimum property in the abstract setting of a), b), c).

## The two transcriptions

The second transcription (Book V) and ours agree on the statements of pages 76–78, 80 and 88.
They differ on part b) of the Proposition of page 78: ours reads that the smallest stratum is
« caractérisé par » the induced sub-figure of `X` being `≠ X`, Book V reads in its place an
insertion citing « C12 », with doubt; the statement formalised (a smallest stratum exists) is
common to both. In the margin of page 88, ours reads only « on utilise », Book V « on a utilisé
axiome d'invention ». As recorded in `Folder156_4Axioms.lean`, they differ on the page cited in
the Corollaire of page 82 (« p. 76 » against « p. 78 » read with doubt).

## Cross-check with Book V

Book V, *Tame topology and finite figures*, working version of 15 December 2026 (AI-produced,
no human review), does not treat Lemme 2 of page 78; its chapters `06e_primitive_subdivision`
and `06l_modern_c` add support and disjunction axioms of their own. The model `TwoCells` and the
proofs here are ours.

## References

* A. Grothendieck, Folder 156-4, pp. 75–88 (reading `transcripts/156-4/156-4.modern.tex`,
  §§ XV–XVII)
-/

@[expose] public section


namespace Grothendieck.Folder156_4.Depart5

/-! ### General lemmas on finite models -/

section General

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- A figure is irreducible iff it is not the supremum of the figures strictly below it. -/
theorem irred_iff_not_isLUB_Iio (F : 𝔉) : Irred F ↔ ¬ IsLUB {G | G < F} F := by
  constructor
  · intro h hl
    exact lt_irrefl F (h _ hl)
  · intro h S hS
    by_contra hF
    apply h
    refine ⟨fun G hG => le_of_lt hG, fun b hb => hS.2 fun G hG => hb ?_⟩
    exact lt_of_le_of_ne (hS.1 hG) fun e => hF (e ▸ hG)

theorem isGLB_pair_iff {a b c : 𝔉} :
    IsGLB ({a, b} : Set 𝔉) c ↔ (c ≤ a ∧ c ≤ b) ∧ ∀ d, d ≤ a → d ≤ b → d ≤ c := by
  simp [IsGLB, IsGreatest, upperBounds, lowerBounds]

/-- On a finite ordered set with a least element, C 1 holds as soon as every bounded pair has a
supremum. -/
theorem c1_of_pair [Finite 𝔉] (hbot : ∃ b : 𝔉, ∀ x, b ≤ x)
    (hpair : ∀ a b c : 𝔉, a ≤ c → b ≤ c → ∃ d, IsLUB {a, b} d) : C1 𝔉 := by
  classical
  obtain ⟨b₀, hb₀⟩ := hbot
  refine ⟨⟨b₀⟩, ?_⟩
  rw [forall_set_iff_finset (P := fun S => BddAbove S → ∃ F, IsLUB S F)]
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨b₀, by rw [Finset.coe_empty, isLUB_empty_iff]; exact hb₀⟩
  | insert a s _ ih =>
    rintro ⟨c, hc⟩
    rw [Finset.coe_insert] at hc ⊢
    obtain ⟨L, hL⟩ := ih ⟨c, fun x hx => hc (Set.mem_insert_of_mem _ hx)⟩
    obtain ⟨d, hd⟩ := hpair a L c (hc (Set.mem_insert _ _))
      (hL.2 fun x hx => hc (Set.mem_insert_of_mem _ hx))
    refine ⟨d, ?_, fun e he => hd.2 ?_⟩
    · rintro x (rfl | hx)
      · exact hd.1 (Set.mem_insert _ _)
      · exact (hL.1 hx).trans (hd.1 (Set.mem_insert_of_mem _ rfl))
    · rintro x (rfl | rfl)
      · exact he (Set.mem_insert _ _)
      · exact hL.2 fun y hy => he (Set.mem_insert_of_mem _ hy)

end General

/-! ### The statements of pages 76–80 -/

section Statements

variable {𝔉 : Type*} [PartialOrder 𝔉] (sd : 𝔉 → 𝔉 → Prop)

/-- **Proposition** (page 76), its second half as stated (4.13): if `G ≪ F`, `F' ≤ F` and `G'` is
the largest sub-figure of `G` refining `F'`, then `G'` is an infimum of `G` and `F'` for `≪`:
every `K` refining `G` and `F'` refines `G'`. -/
@[montpellier "156-4, 76"]
def PropP76Inf : Prop :=
  ∀ G F F' G' : 𝔉, Raff sd G F → F' ≤ F → G' ≤ G → Raff sd G' F' →
    (∀ H, H ≤ G → Raff sd H F' → H ≤ G') → ∀ K, Raff sd K G → Raff sd K F' → Raff sd K G'

/-- **Lemme 2** (page 78), as stated (4.15): for `G ≤ F`, `F' ≤ F` and `G' = G ∩ F'` (their
infimum for `≤`), every `K` refining `G` and `F'` refines `G'`. -/
@[montpellier "156-4, 78"]
def Lemma2P78 : Prop :=
  ∀ F G F' G' : 𝔉, G ≤ F → F' ≤ F → IsGLB {G, F'} G' →
    ∀ K, Raff sd K G → Raff sd K F' → Raff sd K G'

/-- **Proposition b)** (pages 78–79), as stated (4.16): a multistrate `X ≪ F` refines a smallest
stratum of `F`. -/
@[montpellier "156-4, 78–79"]
def PropP78b : Prop :=
  ∀ X F : 𝔉, Irred X → Raff sd X F →
    ∃ Y ∈ strates F, Raff sd X Y ∧ ∀ Y' ∈ strates F, Raff sd X Y' → Y ≤ Y'

/-- **Corollaire** (page 80), as stated (4.17): for `F ≪ G`, `φ(X)`, the smallest stratum of `G`
refined by the stratum `X` of `F`, is defined, and `φ : F̄ → Ḡ` is increasing. -/
@[montpellier "156-4, 80"]
def CorP80 : Prop :=
  ∀ F G : 𝔉, Raff sd F G → ∃ φ : 𝔉 → 𝔉,
    (∀ X ∈ strates F, φ X ∈ strates G ∧ Raff sd X (φ X) ∧
      ∀ Y ∈ strates G, Raff sd X Y → φ X ≤ Y) ∧
    ∀ X ∈ strates F, ∀ X' ∈ strates F, X ≤ X' → φ X ≤ φ X'

/-- The NB in the margin of page 78, for infima of two figures: for a fixed `P ≼ F`, the map
`A ↦ A'` (sub-figures of `F` to sub-figures of `P`, by C 6) sends `A ∧ B` to `A' ∧ B'`.
This is a reading. Both transcriptions have « `F' ↦ G'`, sous-fig `F` → sous-fig `G`, commute aux
Sup quelconques et aux Inf quelconques ». Read in the letters of Lemme 1 (`G ≼ F` fixed, `G'`
induced on `F' ≤ F`), it says that induction commutes with suprema (C 6 (c)) and with infima:
this definition. Read in the letters of Lemme 2, beside which it stands (`G' = G ∧ F'`), it says
that `F' ↦ G ∧ F'` commutes with suprema, a distributivity that the eight-figure model
`TwoCells` satisfies (it is sup-prime), so that reading does not repair Lemme 2. The first is
kept: its Sup half is C 6 (c), and the Inf half would be trivial in the second. -/
@[montpellier "156-4, 78"]
def InfComm : Prop :=
  ∀ P F A B D A' B' D' : 𝔉, sd P F → A ≤ F → B ≤ F → IsGLB {A, B} D →
    sd A' A → A' ≤ P → sd B' B → B' ≤ P → sd D' D → D' ≤ P → IsGLB {A', B'} D'

end Statements

/-! ### What holds -/

section Holds

variable {𝔉 : Type*} [PartialOrder 𝔉] {sd : 𝔉 → 𝔉 → Prop}

/-- **Corollaire** (pages 80–82) (4.18): if `G ≤ F`, every stratum of `F` that refines `G` is a
stratum of `G`. This is C 6 (b) for the subdivision `F ≼ F` and the sub-figure `G`, whose
induced subdivision is `G` itself. -/
@[montpellier "156-4, 80–82"]
theorem cor_p80_82 (hrefl : ∀ F, sd F F) (h6b : C6b sd) {F G X : 𝔉} (hGF : G ≤ F)
    (hX : X ∈ strates F) (hXG : Raff sd X G) : X ∈ strates G :=
  (h6b F F G G (hrefl F) hGF (hrefl G) hGF X).2 ⟨hX, hXG⟩

/-- The map `φ` of page 80 is increasing (« trivial »), wherever it is defined: if `Y` is the
smallest stratum of `G` refined by `X`, and `X ≤ X' ≪ Y'` with `Y'` a stratum of `G`, then
`Y ≤ Y'`. -/
@[montpellier "156-4, 80"]
theorem cor_p80_mono {G X X' Y Y' : 𝔉} (hY : ∀ Z ∈ strates G, Raff sd X Z → Y ≤ Z)
    (hXX' : X ≤ X') (hY' : Y' ∈ strates G) (hX'Y' : Raff sd X' Y') : Y ≤ Y' :=
  hY Y' hY' (hX'Y'.of_le hXX')

/-- 4.17 follows from 4.16 b), by the page's argument. -/
theorem cor_p80_of_propP78b (h : PropP78b sd) : CorP80 sd := by
  intro F G hFG
  have key : ∀ X, ∃ Y, X ∈ strates F → Y ∈ strates G ∧ Raff sd X Y ∧
      ∀ Y' ∈ strates G, Raff sd X Y' → Y ≤ Y' := by
    intro X
    by_cases hX : X ∈ strates F
    · obtain ⟨Y, hY⟩ := h X G hX.1 (hFG.of_le hX.2)
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨X, fun h' => absurd h' hX⟩
  choose φ hφ using key
  exact ⟨φ, hφ, fun X hX X' hX' hXX' =>
    cor_p80_mono (hφ X hX).2.2 hXX' (hφ X' hX').1 (hφ X' hX').2.1⟩

/-- Conversely, 4.17 gives 4.16 b): apply it to `X ≪ F`, `X` being a stratum of itself. -/
theorem propP78b_of_corP80 (h : CorP80 sd) : PropP78b sd := by
  intro X F hX hXF
  obtain ⟨φ, hφ, -⟩ := h X F hXF
  exact ⟨φ X, hφ X ⟨hX, le_rfl⟩⟩

/-- **Lemme 2** (page 78) under the NB of the margin (`InfComm`). With `K ≤ Ḡ ≼ G` as on the
page, C 7₀ gives `F̄ ≼ F` inducing `Ḡ`; every stratum `X` of `K` lies under `Ḡ` and, by
C 6 (b), under the subdivision `F̄'` induced on `F'`, hence under their infimum, which is the
subdivision induced on `G ∧ F'`. -/
theorem lemma2_p78_of_infComm (h2 : C2 𝔉) (h6 : C6a sd) (h6b : C6b sd) (h7 : C7₀ sd)
    (hinf : InfComm sd) : Lemma2P78 sd := by
  intro F G F' G' hGF hF'F hG' K hKG hKF'
  obtain ⟨Gb, hKGb, hGbG⟩ := hKG
  obtain ⟨Fb, hFbF, hGbFb⟩ := h7 F G Gb hGF hGbG
  have hG'F : G' ≤ F := (hG'.1 (Set.mem_insert _ _)).trans hGF
  obtain ⟨Fb', ⟨hFb'F', hFb'Fb⟩, -⟩ := h6 Fb F F' hFbF hF'F
  obtain ⟨Gb', ⟨hGb'G', hGb'Fb⟩, -⟩ := h6 Fb F G' hFbF hG'F
  have hglb := hinf Fb F G F' G' Gb Fb' Gb' hFbF hGF hF'F hG' hGbG hGbFb hFb'F' hFb'Fb
    hGb'G' hGb'Fb
  refine ⟨Gb', (h2 K).2 fun X hX => ?_, hGb'G'⟩
  have hXGb : X ≤ Gb := hX.2.trans hKGb
  have hXFb' : X ≤ Fb' :=
    ((h6b Fb F F' Fb' hFbF hF'F hFb'F' hFb'Fb X).2
      ⟨⟨hX.1, hXGb.trans hGbFb⟩, hKF'.of_le hX.2⟩).2
  exact hglb.2 (by rintro _ (rfl | rfl); exacts [hXGb, hXFb'])

/-- **Proposition** (page 76), the infimum half, under `InfComm`. As on page 77: with
`G ≤ F̄ ≼ F` and `F̄'` induced by `F̄` on `F'`, Lemme 1 gives `K ≪ F̄'`, Lemme 2 applied in `F̄`
gives `K ≪ G ∧ F̄'`, and `G ∧ F̄'` lies under the largest sub-figure `G'`. -/
theorem prop_p76_inf_of_infComm (h1 : C1 𝔉) (h2 : C2 𝔉) (ho : IsOrder sd) (h6 : C6a sd)
    (h6b : C6b sd) (h7 : C7₀ sd) (hinf : InfComm sd) : PropP76Inf sd := by
  intro G F F' G' hGF hF'F _ _ hmax K hKG hKF'
  obtain ⟨Fb, hGFb, hFbF⟩ := hGF
  obtain ⟨Fb', ⟨hFb'F', hFb'Fb⟩, -⟩ := h6 Fb F F' hFbF hF'F
  have hKFb : Raff sd K Fb := raff_trans ho.2.1 h7 hKG (raff_of_le ho.1 hGFb)
  have hKFb' : Raff sd K Fb' := lemma1_p77 ho.2.1 h2 h6 h6b hFbF hF'F hFb'F' hFb'Fb hKFb hKF'
  obtain ⟨D, hD, -⟩ := prop_p56_b h1 (S := {G, Fb'}) ⟨G, Set.mem_insert _ _⟩
  have hKD := lemma2_p78_of_infComm h2 h6 h6b h7 hinf Fb G Fb' D hGFb hFb'Fb hD K hKG hKFb'
  have hDG' : D ≤ G' := hmax D (hD.1 (Set.mem_insert _ _))
    ⟨Fb', hD.1 (Set.mem_insert_of_mem _ rfl), hFb'F'⟩
  exact raff_trans ho.2.1 h7 hKD (raff_of_le ho.1 hDG')

/-- **Proposition b)** (pages 78–79) under `InfComm`, sup-prime multistrates and well-founded
`<`, by the page's argument: take `Y` minimal among the strata of `F` refined by `X` (they exist
by a)); for another such `Y'`, Lemme 2 gives `X ≪ Y ∧ Y'`, so by a) `X` refines a stratum `Z`
of `Y ∧ Y'`, and `Z = Y` by minimality, whence `Y ≤ Y'`. -/
theorem prop_p78_b_of_infComm [WellFoundedLT 𝔉] (h1 : C1 𝔉) (h2 : C2 𝔉) (h6 : C6a sd)
    (h6b : C6b sd) (h6c : C6c sd) (h7 : C7₀ sd) (hinf : InfComm sd) (hp : SupPrime 𝔉) :
    PropP78b sd := by
  intro X F hX hXF
  have hne : {Y | Y ∈ strates F ∧ Raff sd X Y}.Nonempty := by
    obtain ⟨Y, hY, hXY⟩ := prop_p78_a h2 h6c hp hX hXF
    exact ⟨Y, hY, hXY⟩
  obtain ⟨Y, ⟨hY, hXY⟩, hmin⟩ := wellFounded_lt.has_min _ hne
  refine ⟨Y, hY, hXY, fun Y' hY' hXY' => ?_⟩
  obtain ⟨D, hD, -⟩ := prop_p56_b h1 (S := {Y, Y'}) ⟨Y, Set.mem_insert _ _⟩
  have hXD : Raff sd X D :=
    lemma2_p78_of_infComm h2 h6 h6b h7 hinf F Y Y' D hY.2 hY'.2 hD X hXY hXY'
  obtain ⟨Z, hZ, hXZ⟩ := prop_p78_a h2 h6c hp hX hXD
  have hZY : Z ≤ Y := hZ.2.trans (hD.1 (Set.mem_insert _ _))
  have hZeq : Z = Y := by
    by_contra hne'
    exact hmin Z ⟨⟨hZ.1, hZY.trans hY.2⟩, hXZ⟩ (lt_of_le_of_ne hZY hne')
  calc Y = Z := hZeq.symm
    _ ≤ D := hZ.2
    _ ≤ Y' := hD.1 (Set.mem_insert_of_mem _ rfl)

/-- **Corollaire** (page 80) under the same hypotheses. -/
theorem cor_p80_of_infComm [WellFoundedLT 𝔉] (h1 : C1 𝔉) (h2 : C2 𝔉) (h6 : C6a sd)
    (h6b : C6b sd) (h6c : C6c sd) (h7 : C7₀ sd) (hinf : InfComm sd) (hp : SupPrime 𝔉) :
    CorP80 sd :=
  cor_p80_of_propP78b (prop_p78_b_of_infComm h1 h2 h6 h6b h6c h7 hinf hp)

end Holds

/-! ### The model `TwoCells`: C 1 to C 8 without the infimum property -/

/-- Eight figures, closed parts of the points `a, d, p, q, d', x` (bits `0` to `5`), ordered by
`a < d < p, q` and `a < d' < x`: `0 = ∅`, `1 = {a}`, `2 = D = ↓d`, `3 = A = ↓p`, `4 = B = ↓q`,
`5 = A ∪ B`, `6 = P_D = ↓d'`, `7 = X = ↓x`. -/
def TwoCells : Type := Fin 8

namespace TwoCells

instance : DecidableEq TwoCells := inferInstanceAs (DecidableEq (Fin 8))
instance : Fintype TwoCells := inferInstanceAs (Fintype (Fin 8))

/-- The index of a figure. -/
def toFin (i : TwoCells) : Fin 8 := i

/-- The figure of an index. -/
def ofFin (i : Fin 8) : TwoCells := i

/-- The points of each figure, as a bit mask. -/
def mask : Fin 8 → ℕ := ![0, 1, 3, 7, 11, 15, 17, 49]

/-- Inclusion of the point sets. -/
def le (i j : Fin 8) : Prop := mask i &&& mask j = mask i

instance (i j : Fin 8) : Decidable (le i j) := inferInstanceAs (Decidable (_ = _))

instance : PartialOrder TwoCells where
  le := le
  le_refl := by
    change ∀ a : Fin 8, le a a
    decide
  le_trans := by
    change ∀ a b c : Fin 8, le a b → le b c → le a c
    decide
  le_antisymm := by
    change ∀ a b : Fin 8, le a b → le b a → a = b
    decide

instance : DecidableRel (α := TwoCells) (· ≤ ·) :=
  fun (a b : Fin 8) => (inferInstance : Decidable (le a b))

instance : DecidableRel (α := TwoCells) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

/-- The subdivisions: `P_D ≼ D`, and `X ≼ A`, `X ≼ B`, `X ≼ A ∪ B`. -/
def sd (i j : TwoCells) : Prop :=
  i = j ∨ (toFin i = 6 ∧ toFin j = 2) ∨
    (toFin i = 7 ∧ (toFin j = 3 ∨ toFin j = 4 ∨ toFin j = 5))

instance : DecidableRel sd := fun i j => by unfold sd; infer_instance

instance (G F : TwoCells) : Decidable (Raff sd G F) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- The figure `{a}`. -/
def one : TwoCells := ofFin 1
/-- The figure `D = ↓d`. -/
def dD : TwoCells := ofFin 2
/-- The figure `A = ↓p`. -/
def aA : TwoCells := ofFin 3
/-- The figure `B = ↓q`. -/
def bB : TwoCells := ofFin 4
/-- The figure `A ∪ B`. -/
def top : TwoCells := ofFin 5
/-- The figure `X = ↓x`. -/
def xX : TwoCells := ofFin 7

theorem irred_iff (X : TwoCells) :
    Irred X ↔ toFin X ∈ ({1, 2, 3, 4, 6, 7} : Finset (Fin 8)) := by
  rw [irred_iff_not_isLUB_Iio]
  simp only [IsLUB, IsLeast, upperBounds, lowerBounds, Set.mem_ofPred_eq]
  revert X
  decide

theorem mem_strates (X F : TwoCells) :
    X ∈ strates F ↔ toFin X ∈ ({1, 2, 3, 4, 6, 7} : Finset (Fin 8)) ∧ X ≤ F := by
  simp only [strates, Set.mem_ofPred_eq, irred_iff]

theorem strates_eq (F : TwoCells) : strates F = ((Finset.univ.filter fun X : TwoCells =>
    toFin X ∈ ({1, 2, 3, 4, 6, 7} : Finset (Fin 8)) ∧ X ≤ F : Finset TwoCells) :
      Set TwoCells) := by
  ext X
  simp [mem_strates]

theorem c1 : C1 TwoCells :=
  c1_of_pair ⟨ofFin 0, by decide⟩ (by simp only [isLUB_pair_iff]; decide)

theorem c2 : C2 TwoCells := by
  intro F
  rw [strates_eq, isLUB_coe_iff]
  revert F
  decide

theorem c3 : C3 TwoCells := by
  intro F G h
  simp only [compat_iff, mem_strates] at h ⊢
  revert h
  revert F G
  decide

theorem one_le_of_irred : ∀ Z : TwoCells, Irred Z → one ≤ Z := by
  intro Z hZ
  rw [irred_iff] at hZ
  revert Z
  decide

/-- C 4 is vacuous: every multistrate lies over `{a}`, so `𝓜` is connected. -/
theorem c4 : C4 TwoCells := by
  intro X Y hX hY h
  exfalso
  apply h
  have hA : Irred one := (irred_iff _).2 (by decide)
  have k : ∀ Z : TwoCells, Irred Z → SameComp Z one := fun Z hZ =>
    Relation.EqvGen.rel _ _ ⟨hZ, hA, Or.inr (one_le_of_irred Z hZ)⟩
  exact Relation.EqvGen.trans _ _ _ (k X hX) (Relation.EqvGen.symm _ _ (k Y hY))

theorem isOrder : IsOrder sd := ⟨by decide, by decide, by decide⟩

/-- C 5 holds: two non-empty figures both contain `a`, so only `∅` is disjoint from anything,
and a subdivision of a non-empty figure is non-empty. -/
theorem c5 : C5 sd := by
  simp only [C5, Disj, compat_iff]
  decide

theorem c6a : C6a sd := by
  simp only [C6a, ExistsUnique]
  decide

theorem c6b : C6b sd := by
  simp only [C6b, mem_strates]
  decide

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
theorem c6c_aux : ∀ F' F : TwoCells, sd F' F → ∀ s : Finset TwoCells, (∀ H ∈ s, H ≤ F) →
    ∀ G G' : TwoCells, IsLUB (s : Set TwoCells) G → sd G' G → G' ≤ F' →
      (∀ H', (∃ H ∈ s, sd H' H ∧ H' ≤ F') → H' ≤ G') ∧
        ∀ b, (∀ H', (∃ H ∈ s, sd H' H ∧ H' ≤ F') → H' ≤ b) → G' ≤ b := by
  simp only [isLUB_coe_iff]
  decide +kernel

theorem c6c : C6c sd := by
  intro F' F S G G' hF hS hG hG' hG'F
  obtain ⟨s, rfl⟩ : ∃ s : Finset TwoCells, (s : Set TwoCells) = S :=
    ⟨S.toFinite.toFinset, by simp⟩
  obtain ⟨h1, h2⟩ := c6c_aux F' F hF s (fun H hH => hS H hH) G G' hG hG' hG'F
  exact ⟨fun H' hH' => h1 H' hH', fun b hb => h2 b fun H' hH' => hb hH'⟩

theorem c7₀ : C7₀ sd := by
  simp only [C7₀]
  decide

/-- The other choice of subdivision, where there is one. -/
def alt (H : TwoCells) : TwoCells := ofFin ((![0, 1, 6, 7, 7, 7, 6, 7] : Fin 8 → Fin 8) (toFin H))

theorem sd_iff (y H : TwoCells) : sd y H ↔ y = H ∨ y = alt H := by
  revert y H
  decide

theorem alt_eq : ∀ H : TwoCells, toFin H ∉ ({2, 3, 4, 5} : Finset (Fin 8)) → alt H = H := by
  decide

/-- A choice of subdivisions: `alt` on `u`, the identity elsewhere. -/
def gsub (u : Finset (Fin 8)) (H : TwoCells) : TwoCells := if toFin H ∈ u then alt H else H

-- The decidability instance of this finite statement is deeply nested.
set_option synthInstance.maxSize 2048 in
theorem c8_aux : ∀ s : Finset TwoCells, ∀ F : TwoCells, IsLUB (s : Set TwoCells) F →
    ∀ u ∈ ({2, 3, 4, 5} : Finset (Fin 8)).powerset,
      (∀ H ∈ s, ∀ H' ∈ s, ∀ K : TwoCells, IsGLB ({H, H'} : Set TwoCells) K →
        ∀ K', (sd K' K ∧ K' ≤ gsub u H) ↔ (sd K' K ∧ K' ≤ gsub u H')) →
      ∃ F' : TwoCells, IsLUB ((s.image (gsub u) : Finset TwoCells) : Set TwoCells) F' ∧
        sd F' F := by
  simp only [isLUB_coe_iff, isGLB_pair_iff]
  decide +kernel

theorem c8 : C8 sd := by
  classical
  intro S sub F hF hsub hag
  obtain ⟨s, rfl⟩ : ∃ s : Finset TwoCells, (s : Set TwoCells) = S :=
    ⟨S.toFinite.toFinset, by simp⟩
  let u : Finset (Fin 8) :=
    ({2, 3, 4, 5} : Finset (Fin 8)).filter fun H => sub (ofFin H) ≠ ofFin H
  have hg : ∀ H ∈ s, sub H = gsub u H := by
    intro H hH
    unfold gsub
    split_ifs with hu
    · rcases (sd_iff _ _).1 (hsub H hH) with h | h
      · exact absurd h (Finset.mem_filter.1 hu).2
      · exact h
    · by_cases h2 : sub H = H
      · exact h2
      · rcases (sd_iff _ _).1 (hsub H hH) with h | h
        · exact absurd h h2
        · exact h.trans (alt_eq H fun hm => hu (Finset.mem_filter.2 ⟨hm, h2⟩))
  have himg : sub '' (s : Set TwoCells) =
      ((s.image (gsub u) : Finset TwoCells) : Set TwoCells) := by
    ext y
    simp only [Set.mem_image, Finset.coe_image, Finset.mem_coe]
    constructor
    · rintro ⟨H, hH, rfl⟩
      exact ⟨H, hH, (hg H hH).symm⟩
    · rintro ⟨H, hH, rfl⟩
      exact ⟨H, hH, hg H hH⟩
  obtain ⟨F', hF', hF'F⟩ := c8_aux s F hF u (Finset.mem_powerset.2 (Finset.filter_subset _ _))
    (fun H hH H' hH' K hK K' => by
      rw [← hg H hH, ← hg H' hH']
      exact hag H hH H' hH' K hK K')
  exact ⟨F', himg ▸ hF', hF'F⟩

/-- `TwoCells` with `P_D ≼ D` and `X ≼ A, B, A ∪ B` is a contrée of the fifth start. -/
def contree : Contree TwoCells where
  sd := sd
  isOrder := isOrder
  c1 := c1
  c2 := c2
  c3 := c3
  c4 := c4
  c5 := c5
  c6a := c6a
  c6b := c6b
  c6c := c6c
  c7₀ := c7₀
  c8₀ := c8₀_of_c6a c6a isOrder.1
  c8 := c8

theorem supPrime_aux : ∀ s : Finset TwoCells, ∀ F : TwoCells, IsLUB (s : Set TwoCells) F →
    ∀ X : TwoCells, toFin X ∈ ({1, 2, 3, 4, 6, 7} : Finset (Fin 8)) → X ≤ F →
      ∃ G ∈ s, X ≤ G := by
  simp only [isLUB_coe_iff]
  decide +kernel

/-- The multistrates of `TwoCells` are sup-prime: the hypothesis added by the reading up to
page 68 holds there. -/
theorem supPrime : SupPrime TwoCells := by
  intro S F hF X hX
  obtain ⟨s, rfl⟩ : ∃ s : Finset TwoCells, (s : Set TwoCells) = S :=
    ⟨S.toFinite.toFinset, by simp⟩
  rw [mem_strates] at hX
  exact supPrime_aux s F hF X hX.1 hX.2

end TwoCells

open TwoCells in
/-- **Lemme 2 of page 78 is false** (4.15): in `TwoCells`, `X` refines `A` and `B`, both
sub-figures of `A ∪ B`, and not their infimum `D`. -/
@[montpellier "156-4, 78"]
theorem not_lemma2_p78 : ¬ Lemma2P78 TwoCells.sd := by
  intro h
  have := h top aA bB dD (by decide) (by decide) (by rw [isGLB_pair_iff]; decide) xX
    (by decide) (by decide)
  revert this
  decide

open TwoCells in
/-- **The infimum half of the Proposition of page 76 is false** (4.13): `A ≪ A ∪ B`, `B ≤ A ∪ B`,
the largest sub-figure of `A` refining `B` is `D`, and `X` refines `A` and `B` but not `D`. -/
@[montpellier "156-4, 76"]
theorem not_propP76Inf : ¬ PropP76Inf TwoCells.sd := by
  intro h
  have := h aA top bB dD (by decide) (by decide) (by decide) (by decide) (by decide) xX
    (by decide) (by decide)
  revert this
  decide

open TwoCells in
/-- **Part b) of the Proposition of pages 78–79 is false** (4.16): the multistrate `X` refines
`A ∪ B`; among its strata `{a}, D, A, B`, it refines `A` and `B` only, and there is no smallest
one. -/
@[montpellier "156-4, 78–79"]
theorem not_prop_p78_b : ¬ PropP78b TwoCells.sd := by
  intro h
  obtain ⟨Y, hY, hXY, hle⟩ := h xX top ((irred_iff _).2 (by decide)) (by decide)
  have h3 := hle aA ((mem_strates _ _).2 (by decide)) (by decide)
  have h4 := hle bB ((mem_strates _ _).2 (by decide)) (by decide)
  rw [mem_strates] at hY
  clear hle
  revert hY hXY h3 h4
  revert Y
  decide

/-- **The Corollaire of page 80 is false** (4.17): the smallest stratum `φ(X)` need not exist. -/
@[montpellier "156-4, 80"]
theorem not_cor_p80 : ¬ CorP80 TwoCells.sd :=
  fun h => not_prop_p78_b (propP78b_of_corP80 h)

/-! ### Page 88: lieux, shadows and the multishadow -/

section Lieux

variable {𝔉 : Type*} [PartialOrder 𝔉] (sd : 𝔉 → 𝔉 → Prop)

/-- A *lieu* (page 87): a figure other than the empty one (the least figure), minimal for `≪`
among those. -/
@[montpellier "156-4, 87"]
def IsLieu (x : 𝔉) : Prop :=
  (¬ ∀ y, x ≤ y) ∧ ∀ y, Raff sd y x → (¬ ∀ z, y ≤ z) → y = x

/-- The shadow `|F|` (page 87): the lieux refining `F`. -/
@[montpellier "156-4, 87"]
def ombre (F : 𝔉) : Set 𝔉 := {x | IsLieu sd x ∧ Raff sd x F}

/-- The multishadow `F̂ = {|X| : X ∈ F̄}` (page 88). -/
@[montpellier "156-4, 88"]
def multiombre (F : 𝔉) : Set (Set 𝔉) := {A | ∃ X ∈ strates F, A = ombre sd X}

/-- **Proposition** (page 88), as stated (4.20): the multishadow is an admissible family —
a) every member `A` has `∂A ≠ A`, where `∂A` is the union of the members strictly inside `A`;
b) the intersection of two members is the union of the members it contains. -/
@[montpellier "156-4, 88"]
def PropP88 : Prop :=
  ∀ F : 𝔉, (∀ A ∈ multiombre sd F, ⋃₀ {B ∈ multiombre sd F | B ⊂ A} ≠ A) ∧
    ∀ A ∈ multiombre sd F, ∀ B ∈ multiombre sd F,
      A ∩ B = ⋃₀ {C ∈ multiombre sd F | C ⊆ A ∩ B}

end Lieux

/-- The closed segment: the closed parts `∅, {a}, {b}, {a, b}, {a, b, c}` of `a, b < c`
(bits `0, 1, 2`), with `≼` the equality. -/
def Segment : Type := Fin 5

namespace Segment

instance : DecidableEq Segment := inferInstanceAs (DecidableEq (Fin 5))
instance : Fintype Segment := inferInstanceAs (Fintype (Fin 5))

/-- The index of a figure. -/
def toFin (i : Segment) : Fin 5 := i

/-- The figure of an index. -/
def ofFin (i : Fin 5) : Segment := i

/-- The points of each figure, as a bit mask. -/
def mask : Fin 5 → ℕ := ![0, 1, 2, 3, 7]

/-- Inclusion of the point sets. -/
def le (i j : Fin 5) : Prop := mask i &&& mask j = mask i

instance (i j : Fin 5) : Decidable (le i j) := inferInstanceAs (Decidable (_ = _))

instance : PartialOrder Segment where
  le := le
  le_refl := by
    change ∀ a : Fin 5, le a a
    decide
  le_trans := by
    change ∀ a b c : Fin 5, le a b → le b c → le a c
    decide
  le_antisymm := by
    change ∀ a b : Fin 5, le a b → le b a → a = b
    decide

instance : DecidableRel (α := Segment) (· ≤ ·) :=
  fun (a b : Fin 5) => (inferInstance : Decidable (le a b))

instance : DecidableRel (α := Segment) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

theorem irred_iff (X : Segment) : Irred X ↔ toFin X ∈ ({1, 2, 4} : Finset (Fin 5)) := by
  rw [irred_iff_not_isLUB_Iio]
  simp only [IsLUB, IsLeast, upperBounds, lowerBounds, Set.mem_ofPred_eq]
  revert X
  decide

theorem mem_strates (X F : Segment) :
    X ∈ strates F ↔ toFin X ∈ ({1, 2, 4} : Finset (Fin 5)) ∧ X ≤ F := by
  simp only [strates, Set.mem_ofPred_eq, irred_iff]

/-- The segment satisfies C 1 to C 4. -/
theorem axioms : C1 Segment ∧ C2 Segment ∧ C3 Segment ∧ C4 Segment := by
  have hc : ∀ X Y : Segment, Compat X Y := fun X Y =>
    compat_iff.2 ⟨ofFin 4, by revert X Y; decide⟩
  refine ⟨c1_of_pair ⟨ofFin 0, by decide⟩ (by simp only [isLUB_pair_iff]; decide),
    fun F => ?_, fun F G _ => hc F G, fun X Y _ _ _ => hc X Y⟩
  have : strates F = ((Finset.univ.filter fun X : Segment =>
      toFin X ∈ ({1, 2, 4} : Finset (Fin 5)) ∧ X ≤ F : Finset Segment) : Set Segment) := by
    ext X
    simp [mem_strates]
  rw [this, isLUB_coe_iff]
  clear this
  revert F
  decide

theorem raff_eq_iff (G F : Segment) : Raff (· = ·) G F ↔ G ≤ F :=
  ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨F, h, rfl⟩⟩

theorem isLieu_iff (x : Segment) : IsLieu (· = ·) x ↔ toFin x ∈ ({1, 2} : Finset (Fin 5)) := by
  simp only [IsLieu, raff_eq_iff]
  revert x
  decide

theorem ombre_eq (X : Segment) : ombre (· = ·) X =
    {x | toFin x ∈ ({1, 2} : Finset (Fin 5)) ∧ x ≤ X} := by
  ext x
  simp only [ombre, Set.mem_ofPred_eq, isLieu_iff, raff_eq_iff]

end Segment

open Segment in
/-- **The Proposition of page 88 is false** (4.20): in the closed segment, with `≼` the equality
(a model of C 1 to C 8: `Segment.axioms`, `eq_axioms`), the lieux are `{a}` and `{b}`; the shadow
`{{a}, {b}}` of the multistrate `↓c` is the union of the shadows of `{a}` and `{b}`, members of
the multishadow of `↓c` strictly inside it, so its open shadow is empty. -/
@[montpellier "156-4, 88"]
theorem not_prop_p88 : ¬ PropP88 (· = · : Segment → Segment → Prop) := by
  intro h
  have hmem : ∀ X : Segment, toFin X ∈ ({1, 2, 4} : Finset (Fin 5)) →
      ombre (· = ·) X ∈ multiombre (· = ·) (ofFin 4) := fun X hX =>
    ⟨X, (mem_strates _ _).2 ⟨hX, by revert X; decide⟩, rfl⟩
  have hssub : ∀ x : Segment, toFin x ∈ ({1, 2} : Finset (Fin 5)) →
      ombre (· = ·) x ⊂ ombre (· = ·) (ofFin 4) := by
    intro x hx
    rw [ombre_eq, ombre_eq, Set.ssubset_def, Set.ofPred_subset_ofPred, Set.ofPred_subset_ofPred]
    revert x
    decide
  have h12 : ∀ x : Segment, toFin x ∈ ({1, 2} : Finset (Fin 5)) →
      toFin x ∈ ({1, 2, 4} : Finset (Fin 5)) := by
    decide
  apply (h (ofFin 4)).1 _ (hmem (ofFin 4) (by decide))
  refine Set.Subset.antisymm (Set.sUnion_subset fun B hB => subset_of_ssubset hB.2) ?_
  intro x hx
  have hx1 : toFin x ∈ ({1, 2} : Finset (Fin 5)) := by
    rw [ombre_eq] at hx
    exact hx.1
  refine ⟨ombre (· = ·) x, ⟨hmem x (h12 x hx1), hssub x hx1⟩, ?_⟩
  rw [ombre_eq]
  exact ⟨hx1, le_rfl⟩

end Grothendieck.Folder156_4.Depart5
