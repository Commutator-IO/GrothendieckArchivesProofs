/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_7Atelier
public import Mathlib.Tactic.DeriveFintype
import Grothendieck.Attr

/-!
# Folder 156-7: the remaining statements (pp. 8, 37, 42, 75–78, 93–104)

The modernised reading `transcripts/156-7/156-7.modern.tex` (chapter VII, « Analysis situs
(troisième mouture) », 23–26 June 1986). This file takes the labelled statements of the folder
left open by `Folder156_7ML.lean` and `Folder156_7Atelier.lean`, in page order, on the
structures `Atelier` (the third mouture) and `ML` of those files, the supports `cosupp`,
`supp`, `img` of `Folder156_7.lean`, and a new structure `MagSpec` for the « magasin spécial »
of pages 101–104.

## Main results, in page order (inventory numbers)

* 7.1, p. 8, Proposition 1 (`F ≬ G`, `L = F ∩ G`, `F' ≪ F`, `G' ≪ G`:
  `F' ≬ G' ⟺ F'_L ≬ G'_L`): `Atelier.prop1_8`. `⇒` holds in every atelier
  (`Atelier.prop1_8_mp`). `⇐` is « wished for » on the page and then posed as the axiom At CD 1
  (the old At 12 of 156-6), with a margin saying it fails in the simplicial case; it is proved
  here under At L 3 and At CL (spéc) of pages 19–20, which the page does not assume
  (`Atelier.prop1_8_mpr`). Whether At 1 to At 7 alone give it is not settled. The key step is
  an induced refinement for sub-figures (`Atelier.ll_of_intLl_of_ll`). The same implication
  (At L 3 and At CL (spéc) give the relative compatibility) is in Book V, *Tame topology and
  finite figures*, working version of 15 December 2026, chapter
  `06o_optional_implications.tex` (AI-produced, no human review), used as a cross-check.
* p. 37 (an axiom, not in the count): ML 6, `ML.ML6`; the data of an atelier with At L 1 to
  At L 3 satisfy it (`Atelier.toML_ml6`, which is At L 2). ML 0 pol is not formalised.
* 7.15, p. 42, Proposition (MΛ 0 to MΛ 5, « propriétés caractéristiques »): `MLambda`,
  `Atelier.prop42`. Only necessity: the multistrates of any atelier (At 1 to At 7) with a dense
  part `Λ` satisfy MΛ 0 to MΛ 5; density is used for MΛ 2 only, and MΛ 5 follows from At 6
  alone. Sufficiency (that such a system comes from an atelier) is not proved on the page,
  whose pages 43–44 and 47–49 end with « Non » and « on tourne en rond »; it is not formalised.
  MΛ 1 is taken with `X' ≤ X` (page 39, and Book V's reading of page 42); our transcription of
  page 42 reads `X' ≪ X`.
* 7.16, p. 76, Lemme: `lemme76` (under (iii)_𝓜 alone, `|A| ⊂ |B| ⇒ supp A ⊂ supp B`),
  `lemme76_converse` (the converse when `B` is a support), `supp_subset_supp_iff_subset` (the
  parenthesis `⟺ A ⊂ supp B`). The converse fails without « `B` support »
  (`lemme76_converse_false`, the « contre-exemple typique » promised on page 75, not on the page).
* 7.17, p. 76, Corollaire: `cor76`, `cor76_injective`.
* 7.18, p. 78, Lemme 2: `lemme2_78`, with `Hyp77` (the Hyp of page 77) and `hyp77_iff` (page 78:
  under (iii)_𝓜, Hyp is `|cosupp A| = P ∖ |A|`). The condition (vi a)_𝓜 is not needed.
  `img_cosupp_subset` is the inclusion of pages 76–77.
* 7.23 (d), p. 93, for ateliers: `Atelier.thm93_d_atelier` (At L 2, At L 3, At D): `S_{G̃}` is
  the support of `G`, and equals `Supp_𝓜 G̃`; his proof, through the corollary of Lemme 1 of
  page 89 (`Atelier.disj_iff_interior`). For ateliers, (a), (b) for suprema and (d) now hold,
  while (b) for infima and (c) are false (`Folder156_7Atelier.lean`).
* 7.26, pp. 97–98, Lemme 3: page 98 supposes the formula should hold « du moins sous
  l'hypothèse de divisibilité At L1 ». It does not: `lemme3_97_false_atelier` (the clique
  atelier of the path of page 98 satisfies At L 1 to At L 3, At CL (spéc), At D, and the
  orthomodular law fails in its supports), through `lemme3_false_of_graph`.
* 7.27, p. 99, Lemme, and 7.28, p. 100, Corollaire: **false** for ateliers with At L 1 to At L 3,
  At CL (spéc), At D, with either definition of `X°` (`Supp omb(X)°` of page 99, or the `X°` of
  page 89): `lemme99_false` refutes `Atelier.Lemme99`, `Atelier.Lemme99Int` and
  `Atelier.Cor100` in the atelier `Φ` of an ML datum on nine elements (`N9`, `D9`). There a
  subdivision `F = P̃ ≼ X̃` has `F̃° = {P̃}`, and a lieu `z` disjoint from the interior lieu of
  `P` meets an interior lieu `y` of `X` that no strate of `F` covers; `supp F = supp X` holds
  because both cosupports are empty. The page proves `⊃` and, for `⊂`, reduces to lieux and
  then to a realisation by points, where it stops: the version with Supp¹_P, Supp²_P holds
  (`Atelier.lemme99_points`, `Atelier.cor100_points`, `Folder156_7Points.lean`).
* 7.29, p. 103, Proposition 1: `MagSpec.prop1_103` (« tautologique »; antireflexivity of `|∘|`
  is used).
* 7.30, pp. 103–104, Proposition 2 (?): `⇒` is `MagSpec.prop2_103_mp` (his proof, Mag 1'', 2'',
  5''); `⇐` is **false**, even with divisibility (`prop2_103_mpr_false`, the magasin `N6`, `G6`).
* 7.31, p. 104, Lemme: `MagSpec.lemme104`, his proof (with Mag 3''), for all lieux `x ≪ X'`, not
  only interior ones.
* 7.32, p. 104, Proposition (?): `⇒` is `MagSpec.prop104_mp` (page 105, by Mag 5''); `⇐` is
  **false**, even with divisibility (`prop104_mpr_false`, the same magasin). Page 105 then
  *defines* `|∘|` by the lieux for a magasin coming from an atelier with At L 1 to At L 3.
* Unlabelled, pp. 102–103: compatibility in a magasin spécial is hereditary
  (`MagSpec.compat_of_le`), its corollary `MagSpec.io_of_compat`, and Mag 6 from Mag 5''
  (`MagSpec.mag6`), each by his proof.

## The structure `MagSpec`

Primitives `≤`, `≪`, `|∘|` (page 102). The page names Mag 1'', 2'', 3'' as the variants of
Mag 𝓜 1, 3, 4 (Prat Λ 1, 3, 4 of page 51 with `Λ = 𝓜`) without writing them: they are taken
as `X ≤ Y ⇒ X ≪ Y`, the minimal strate (`Z ≪ X ⇒ Z ≪̊ X'` for some `X' ≤ X`), and the induced
refinements in the form of ML 1 (with `X' ≤ X`). Mag 4'' and Mag 5'' are as on pages 102–103,
Mag 5'' with the conclusion `X' |∘| Y'` that the page writes `X |∘| Y`. `≪` is an order.
Compatibility and disjunction are defined from `|∘|` (page 102, `MagSpec.Compat`,
`MagSpec.Par`); `X'_L = ∅` is `MagSpec.RestrEmpty`, condition C is `MagSpec.CondC`.

## Not formalised here

7.15 sufficiency; the realisation-by-points version of 7.27–7.28 is in `Folder156_7Points.lean`;
ML 0 pol (page 37); whether 7.1 `⇐` follows from At 1 to At 7 alone.

## Where the two transcriptions differ

Page 42, MΛ 1: ours reads `X' ≪ X` (a vertical `≪`), the second transcription (Book V) `X' ≤ X`
(a rotated `≤`), as page 39 has it; `≤` is used. Page 76: « Lemme ! » (ours), « Lemme 1|! »
(Book V). Page 99: ours reads « dans le cas quasi-ensembliste, on n'a pas en général », Book V
« dans le cas non quasi-ensembliste »; the counterexample `lemme99_false` is not quasi-set.
Page 103: « ⇒ semble toujours vrai » (ours), « sûrement toujours vrai » (Book V). Page 104,
margin: « At L2 (?) » (ours), « At L2⁺ » (Book V).

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VII, « Analysis situs (troisième
  mouture) » (23–26 June 1986), Folder 156-7, pp. 8, 37–42, 51, 75–80, 89–105 (reading
  `transcripts/156-7/156-7.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_7

/-! ### Page 8: Proposition 1 -/

namespace Atelier

open Grothendieck.Folder156_6.Atelier (IsMult depl Compat Disj IntLl mem_depl
  not_isMult_of_isBot mem_depl_self compat_of_le le_of_compat)

variable {𝔉 : Type*} [PartialOrder 𝔉] {A : Atelier 𝔉}

/-- Page 8, Proposition 1, direct sense: `F' ≬ G' ⇒ F'_L ≬ G'_L` (the restrictions are
sub-figures). -/
@[montpellier "156-7, 8"]
theorem prop1_8_mp {F' G' L R S : 𝔉} (hR : A.IsRestr F' L R) (hS : A.IsRestr G' L S)
    (h : Compat F' G') : Compat R S := by
  obtain ⟨H, hF, hG⟩ := le_of_compat h
  exact compat_of_le (hR.1.trans hF) (hS.1.trans hG)

/-- Induced refinement for a sub-figure: if `X₀ ≪ F` is a multistrate with `x ≪̊ X₀` and `x`
refines a sub-figure `L ≤ F`, then `X₀ ≪ L` (At 0, At 4, At 6, At 7). -/
theorem ll_of_intLl_of_ll {F L X₀ x : 𝔉} (hLF : L ≤ F) (hX₀ : IsMult X₀) (hX₀F : A.ll X₀ F)
    (hx : IsMult x) (hxX₀ : IntLl A.ll x X₀) (hxL : A.ll x L) : A.ll X₀ L := by
  obtain ⟨L₁, hL₁, hxL₁⟩ := (A.at4 x L).1 hxL x (mem_depl_self hx)
  obtain ⟨F₁, hF₁, hX₀F₁⟩ := (A.at4 X₀ F).1 hX₀F X₀ (mem_depl_self hX₀)
  have hxF₁ : A.ll x F₁ := A.ll_trans _ _ _ hxX₀.1 hX₀F₁
  obtain ⟨F₀, hF₀, hxF₀, hF₀min⟩ :=
    A.exists_least_strate hx (A.ll_trans _ _ _ hxF₁ (A.at0 _ _ (mem_depl.1 hF₁).2))
  have hF₀L₁ : F₀ ≤ L₁ :=
    hF₀min L₁ (mem_depl.2 ⟨(mem_depl.1 hL₁).1, (mem_depl.1 hL₁).2.trans hLF⟩) hxL₁
  have hF₀F₁ : F₀ ≤ F₁ := hF₀min F₁ hF₁ hxF₁
  obtain ⟨W, hW, hX₀W, -⟩ := A.exists_least_strate hX₀ hX₀F₁
  obtain ⟨T, hT, hxT, hTmin⟩ := A.exists_least_strate hx hxF₁
  have hxW : IntLl A.ll x W := A.at7 _ _ _ hx hX₀ (mem_depl.1 hW).1 hxX₀ hX₀W
  have hTW : T = W := hxW.2 T (mem_depl.1 hT).1 hxT.1 (hTmin W hW hxW.1)
  have hTF₀ : T ≤ F₀ := hTmin F₀ (mem_depl.2 ⟨(mem_depl.1 hF₀).1, hF₀F₁⟩) hxF₀.1
  rw [hTW] at hTF₀
  exact A.ll_trans _ _ _ hX₀W.1 (A.at0 _ _ (hTF₀.trans (hF₀L₁.trans (mem_depl.1 hL₁).2)))

/-- Under At L 3, two lieux `x ≪ F`, `y ≪ G` of compatible figures are disjoint as soon as one
of them does not refine `L = F ∩ G`. -/
theorem disj_of_not_ll (hL3 : A.AtL3) {F G L x y : 𝔉} (hc : Compat F G) (hL : IsGLB {F, G} L)
    (hx : A.IsLieu x) (hy : A.IsLieu y) (hxF : A.ll x F) (hyG : A.ll y G)
    (h : ¬ A.ll x L ∨ ¬ A.ll y L) : Disj x y := by
  obtain ⟨Fx, hFx, hxFx, -⟩ := A.exists_least_strate (A.isMult_of_isLieu hx) hxF
  obtain ⟨Gy, hGy, hyGy, -⟩ := A.exists_least_strate (A.isMult_of_isLieu hy) hyG
  obtain ⟨H, hFH, hGH⟩ := le_of_compat hc
  have hne : Fx ≠ Gy := by
    intro he
    have hFxL : Fx ≤ L := hL.2 (by
      rintro _ (rfl | rfl)
      exacts [(mem_depl.1 hFx).2, he ▸ (mem_depl.1 hGy).2])
    rcases h with h | h
    · exact h (A.ll_trans _ _ _ hxFx.1 (A.at0 _ _ hFxL))
    · exact h (A.ll_trans _ _ _ hyGy.1 (A.at0 _ _ (he ▸ hFxL)))
  exact hL3 Fx Gy (mem_depl.1 hFx).1 (mem_depl.1 hGy).1
    (compat_of_le ((mem_depl.1 hFx).2.trans hFH) ((mem_depl.1 hGy).2.trans hGH)) hne x
    ⟨hx, hxFx⟩ y ⟨hy, hyGy⟩

/-- Page 8, Proposition 1, converse sense (« wished for » on the page, then posed as the axiom
At CD 1, the old At 12): for `F ≬ G`, `L = F ∩ G`, `F' ≪ F`, `G' ≪ G`,
`F'_L ≬ G'_L ⇒ F' ≬ G'`. It holds under At L 3 and At CL (spéc) of pages 19–20, which the page
does not assume. -/
@[montpellier "156-7, 8"]
theorem prop1_8_mpr (hL3 : A.AtL3) (hCL : A.AtCL) {F G F' G' L R S : 𝔉} (hc : Compat F G)
    (hL : IsGLB {F, G} L) (hF' : A.ll F' F) (hG' : A.ll G' G) (hR : A.IsRestr F' L R)
    (hS : A.IsRestr G' L S) (h : Compat R S) : Compat F' G' := by
  have hLF : L ≤ F := hL.1 (Set.mem_insert _ _)
  have hLG : L ≤ G := hL.1 (Set.mem_insert_of_mem _ rfl)
  obtain ⟨H, hRH, hSH⟩ := le_of_compat h
  refine A.at3 F' G' fun X' hX' Y' hY' => ?_
  obtain ⟨L', hL'⟩ := A.exists_isGLB X' Y'
  refine hCL X' Y' L' (mem_depl.1 hX').1 (mem_depl.1 hY').1 hL' fun x hx hxL' y hy hyL' => ?_
  have hxF : A.ll x F :=
    A.ll_trans _ _ _ hx.2 (A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hX').2) hF')
  have hyG : A.ll y G :=
    A.ll_trans _ _ _ hy.2 (A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hY').2) hG')
  by_cases hxyL : A.ll x L ∧ A.ll y L
  swap
  · exact disj_of_not_ll hL3 hc hL hx.1 hy.1 hxF hyG (not_and_or.1 hxyL)
  obtain ⟨X₀, hX₀, hxX₀, -⟩ := A.exists_least_strate (A.isMult_of_isLieu hx.1) hx.2
  obtain ⟨Y₀, hY₀, hyY₀, -⟩ := A.exists_least_strate (A.isMult_of_isLieu hy.1) hy.2
  have hX₀F' : X₀ ≤ F' := (mem_depl.1 hX₀).2.trans (mem_depl.1 hX').2
  have hY₀G' : Y₀ ≤ G' := (mem_depl.1 hY₀).2.trans (mem_depl.1 hY').2
  have hX₀L : A.ll X₀ L := ll_of_intLl_of_ll hLF (mem_depl.1 hX₀).1
    (A.ll_trans _ _ _ (A.at0 _ _ hX₀F') hF') (A.isMult_of_isLieu hx.1) hxX₀ hxyL.1
  have hY₀L : A.ll Y₀ L := ll_of_intLl_of_ll hLG (mem_depl.1 hY₀).1
    (A.ll_trans _ _ _ (A.at0 _ _ hY₀G') hG') (A.isMult_of_isLieu hy.1) hyY₀ hxyL.2
  have hX₀R : X₀ ∈ depl R := by
    rw [hR.2]
    exact ⟨mem_depl.2 ⟨(mem_depl.1 hX₀).1, hX₀F'⟩, hX₀L⟩
  have hY₀S : Y₀ ∈ depl S := by
    rw [hS.2]
    exact ⟨mem_depl.2 ⟨(mem_depl.1 hY₀).1, hY₀G'⟩, hY₀L⟩
  have hne : X₀ ≠ Y₀ := by
    intro he
    refine hxL' ⟨hx.1, A.ll_trans _ _ _ hxX₀.1 (A.at0 _ _ (hL'.2 ?_))⟩
    rintro _ (rfl | rfl)
    exacts [(mem_depl.1 hX₀).2, he ▸ (mem_depl.1 hY₀).2]
  exact hL3 X₀ Y₀ (mem_depl.1 hX₀).1 (mem_depl.1 hY₀).1
    (compat_of_le ((mem_depl.1 hX₀R).2.trans hRH) ((mem_depl.1 hY₀S).2.trans hSH)) hne x
    ⟨hx.1, hxX₀⟩ y ⟨hy.1, hyY₀⟩

/-- Page 8, **Proposition 1**: for `F ≬ G`, `L = F ∩ G`, `F' ≪ F`, `G' ≪ G`,
`F' ≬ G' ⟺ F'_L ≬ G'_L`, under At L 3 and At CL (spéc) (used for `⇐` only). -/
@[montpellier "156-7, 8"]
theorem prop1_8 (hL3 : A.AtL3) (hCL : A.AtCL) {F G F' G' L R S : 𝔉} (hc : Compat F G)
    (hL : IsGLB {F, G} L) (hF' : A.ll F' F) (hG' : A.ll G' G) (hR : A.IsRestr F' L R)
    (hS : A.IsRestr G' L S) : Compat F' G' ↔ Compat R S :=
  ⟨prop1_8_mp hR hS, prop1_8_mpr hL3 hCL hc hL hF' hG' hR hS⟩

end Atelier

/-! ### Page 37: ML 6 -/

/-- Page 37, **ML 6**, the axiom to add when `∥` is given on all of `𝓜`: `X ∥ Y` iff every
lieu of `X` is `∥` to every lieu of `Y`. -/
@[montpellier "156-7, 37"]
def ML.ML6 {M : Type*} [PartialOrder M] (D : ML M) : Prop :=
  ∀ X Y, D.par X Y ↔ ∀ x ∈ D.omb X, ∀ y ∈ D.omb Y, D.par x y

namespace Atelier

open Grothendieck.Folder156_6.Atelier (IsMult Disj)

variable {𝔉 : Type*} [PartialOrder 𝔉] {A : Atelier 𝔉}

/-- Page 37: the data of an atelier with At L 1 to At L 3, with the disjunction on all
multistrates, satisfy ML 6 (this is At L 2). -/
theorem toML_ml6 (hL1 : A.AtL1) (hL2 : A.AtL2) (hL3 : A.AtL3) : (A.toML hL1 hL3).ML6 := by
  intro X Y
  change Disj X.val Y.val ↔ _
  rw [hL2 X.val Y.val X.property Y.property]
  have hlieu : ∀ {z : 𝔉} (hz : A.IsLieu z),
      (A.toML hL1 hL3).IsLieu (⟨z, A.isMult_of_isLieu hz⟩ : Mult 𝔉) := fun hz w hw =>
    Subtype.ext ((A.isLieu_iff (A.isMult_of_isLieu hz)).1 hz w.val w.property hw)
  constructor
  · intro h x hx y hy
    exact h x.val ⟨isLieu_of_mult hx.1, hx.2⟩ y.val ⟨isLieu_of_mult hy.1, hy.2⟩
  · intro h x hx y hy
    exact h ⟨x, A.isMult_of_isLieu hx.1⟩ ⟨hlieu hx.1, hx.2⟩ ⟨y, A.isMult_of_isLieu hy.1⟩
      ⟨hlieu hy.1, hy.2⟩

end Atelier

/-! ### Page 42: the Proposition on a dense part `Λ` -/

/-- The interior refinement `Z ≪̊ X` for data `(𝓜, ≤, ≪)`: `Z ≪ X`, and `Z ≪ X' ≤ X` forces
`X' = X` (page 25). -/
def IntLlD {M : Type*} [PartialOrder M] (ll : M → M → Prop) (Z X : M) : Prop :=
  ll Z X ∧ ∀ X', X' ≤ X → ll Z X' → X' = X

/-- Page 42, the properties MΛ 0 to MΛ 5 of a system `(𝓜, ≤, ≪, ≬, Λ ⊂ 𝓜)`. MΛ 1 is taken with
`X' ≤ X`, as page 39 and the second transcription (Book V) of page 42 read it; our transcription
of page 42 reads `X' ≪ X`. -/
@[montpellier "156-7, 42"]
structure MLambda (M : Type*) [PartialOrder M] (ll compat : M → M → Prop) (Λ : Set M) : Prop where
  /-- MΛ 0, « axiome trivial ». -/
  mΛ0 : ∀ X Y, X ≤ Y → ll X Y
  /-- MΛ 1, « axiome des raffinements induits ». -/
  mΛ1 : ∀ Y X X' Z, ll Y X → X' ≤ X → Z ∈ Λ → ll Z Y → ll Z X' →
    (∃ Y', Y' ≤ Y ∧ ll Y' X' ∧ ll Z Y') ∧ (Y ≤ X → ∃ Y', Y' ≤ Y ∧ Y' ≤ X' ∧ ll Z Y')
  /-- MΛ 2, « axiome de densité de `Λ` ». -/
  mΛ2 : ∀ X, ∃ Z ∈ Λ, IntLlD ll Z X
  /-- MΛ 3, « axiome des strates minimales ». -/
  mΛ3 : ∀ X Z, Z ∈ Λ → ll Z X → ∃ X', X' ≤ X ∧ IntLlD ll Z X'
  /-- MΛ 4: `≬` is reflexive, symmetric and hereditary. -/
  mΛ4 : (∀ X, compat X X) ∧ (∀ X Y, compat X Y → compat Y X) ∧
    ∀ X Y X' Y', compat X Y → X' ≤ X → Y' ≤ Y → compat X' Y'
  /-- MΛ 5: `Z ∈ Λ` refining `X ≬ Y` refines a common strate. -/
  mΛ5 : ∀ X Y Z, compat X Y → Z ∈ Λ → ll Z X → ll Z Y → ∃ Z', ll Z Z' ∧ Z' ≤ X ∧ Z' ≤ Y

namespace Atelier

open Grothendieck.Folder156_6.Atelier (IsMult depl Compat IntLl mem_depl compat_of_le
  le_of_compat)

variable {𝔉 : Type*} [PartialOrder 𝔉] {A : Atelier 𝔉}

/-- Page 42, **Proposition**, necessity: the multistrates of an atelier (At 1 to At 7), with
`≤`, `≪`, the compatibility `≬`, and a dense part `Λ` (every multistrate has an interior
refinement in `Λ`), satisfy MΛ 0 to MΛ 5. Density is used for MΛ 2 only; no axiom beyond At 1
to At 7 is needed. -/
@[montpellier "156-7, 42"]
theorem prop42 (Λ : Set (Mult 𝔉)) (hd : ∀ X : Mult 𝔉, ∃ Z ∈ Λ, IntLl A.ll Z.val X.val) :
    MLambda (Mult 𝔉) (fun X Y => A.ll X.val Y.val) (fun X Y => Compat X.val Y.val) Λ where
  mΛ0 _ _ h := A.at0 _ _ h
  mΛ1 Y X X' Z hYX hX' _ hZY hZX' := by
    obtain ⟨Z₀, hZ₀, hZZ₀, -⟩ := A.exists_least_strate Z.property hZY
    obtain ⟨X₀, hX₀, hZ₀X₀, -⟩ := A.exists_least_strate (mem_depl.1 hZ₀).1
      (A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hZ₀).2) hYX)
    have hZX₀ : IntLl A.ll Z.val X₀ :=
      A.at7 _ _ _ Z.property (mem_depl.1 hZ₀).1 (mem_depl.1 hX₀).1 hZZ₀ hZ₀X₀
    obtain ⟨X₁, hX₁, hZX₁, hX₁min⟩ :=
      A.exists_least_strate Z.property (A.ll_trans _ _ _ hZX' (A.at0 _ _ hX'))
    have h1 : X₁ ≤ X'.val := hX₁min X'.val (mem_depl.2 ⟨X'.property, hX'⟩) hZX'
    have h2 : X₁ = X₀ := hZX₀.2 X₁ (mem_depl.1 hX₁).1 hZX₁.1 (hX₁min X₀ hX₀ hZX₀.1)
    have hX₀X' : X₀ ≤ X'.val := h2 ▸ h1
    refine ⟨⟨⟨Z₀, (mem_depl.1 hZ₀).1⟩, (mem_depl.1 hZ₀).2,
      A.ll_trans _ _ _ hZ₀X₀.1 (A.at0 _ _ hX₀X'), hZZ₀.1⟩, fun hYX' => ?_⟩
    refine ⟨⟨Z₀, (mem_depl.1 hZ₀).1⟩, (mem_depl.1 hZ₀).2, ?_, hZZ₀.1⟩
    have hc : Compat Z₀ X₀ :=
      compat_of_le ((mem_depl.1 hZ₀).2.trans hYX') (mem_depl.1 hX₀).2
    exact (A.at5 _ _ (mem_depl.1 hZ₀).1 (mem_depl.1 hX₀).1 hc hZ₀X₀.1).trans hX₀X'
  mΛ2 X := by
    obtain ⟨Z, hZ, h⟩ := hd X
    exact ⟨Z, hZ, h.1, fun X' hle hll => Subtype.ext (h.2 X'.val X'.property hll hle)⟩
  mΛ3 X Z _ hZX := by
    obtain ⟨X', hX', hZX', hmin⟩ := A.exists_least_strate Z.property hZX
    refine ⟨⟨X', (mem_depl.1 hX').1⟩, (mem_depl.1 hX').2, hZX'.1, fun X'' h1 h2 =>
      Subtype.ext (le_antisymm h1 (hmin X''.val ?_ h2))⟩
    exact mem_depl.2 ⟨X''.property, h1.trans (mem_depl.1 hX').2⟩
  mΛ4 := by
    refine ⟨fun X => compat_of_le le_rfl le_rfl, fun X Y h => ?_, fun X Y X' Y' h hX hY => ?_⟩
    · obtain ⟨H, h1, h2⟩ := le_of_compat h
      exact compat_of_le h2 h1
    · obtain ⟨H, h1, h2⟩ := le_of_compat h
      exact compat_of_le ((show X'.val ≤ X.val from hX).trans h1)
        ((show Y'.val ≤ Y.val from hY).trans h2)
  mΛ5 X Y Z hc _ hZX hZY := by
    obtain ⟨H, hXH, hYH⟩ := le_of_compat hc
    obtain ⟨T, hT, hZT, hTmin⟩ :=
      A.exists_least_strate Z.property (A.ll_trans _ _ _ hZX (A.at0 _ _ hXH))
    exact ⟨⟨T, (mem_depl.1 hT).1⟩, hZT.1, hTmin X.val (mem_depl.2 ⟨X.property, hXH⟩) hZX,
      hTmin Y.val (mem_depl.2 ⟨Y.property, hYH⟩) hZY⟩

end Atelier

/-! ### Pages 75–78: realisation by points -/

section PointSupports

variable {M P : Type*} {r : M → M → Prop} {f : M → Set P}

theorem img_mono {A B : Set M} (h : A ⊆ B) : img f A ⊆ img f B := fun _ hp => by
  obtain ⟨X, hX, hpX⟩ := mem_img.1 hp
  exact mem_img.2 ⟨X, h hX, hpX⟩

/-- Condition (iii)_𝓜 (`Supp¹_P`) makes `∥` symmetric. -/
theorem symm_of_supp1 (h1 : ∀ X Y, r X Y ↔ f X ∩ f Y = ∅) : ∀ X Y, r X Y → r Y X :=
  fun X Y h => (h1 Y X).2 (by rw [Set.inter_comm]; exact (h1 X Y).1 h)

/-- For a symmetric relation, `supp A ⊂ supp B ⟺ A ⊂ supp B` (page 76, the parenthesis of the
Lemme). -/
@[montpellier "156-7, 76"]
theorem supp_subset_supp_iff_subset (hs : ∀ X Y, r X Y → r Y X) {A B : Set M} :
    supp r A ⊆ supp r B ↔ A ⊆ supp r B :=
  ⟨fun h => (subset_supp hs A).trans h, fun h => (supp_mono h).trans (supp_supp hs B).le⟩

/-- Page 76, **Lemme**, under (iii)_𝓜 alone: `|A| ⊂ |B| ⇒ supp A ⊂ supp B`. -/
@[montpellier "156-7, 76"]
theorem lemme76 (h1 : ∀ X Y, r X Y ↔ f X ∩ f Y = ∅) {A B : Set M} (h : img f A ⊆ img f B) :
    supp r A ⊆ supp r B := by
  intro X hX W hW
  refine hX W ((mem_cosupp_iff h1).2 ?_)
  exact Set.eq_empty_of_subset_empty
    ((Set.inter_subset_inter_right _ h).trans ((mem_cosupp_iff h1).1 hW).le)

/-- Page 76, **Lemme**, the converse when `B` is a support. -/
@[montpellier "156-7, 76"]
theorem lemme76_converse (h1 : ∀ X Y, r X Y ↔ f X ∩ f Y = ∅) {A B : Set M} (hB : IsSupp r B)
    (h : supp r A ⊆ supp r B) : img f A ⊆ img f B := by
  intro p hp
  obtain ⟨X, hX, hpX⟩ := mem_img.1 hp
  have hXB : X ∈ supp r B := h (subset_supp (symm_of_supp1 h1) A hX)
  rw [hB] at hXB
  exact mem_img.2 ⟨X, hXB, hpX⟩

/-- Page 76, **Corollaire**: on the supports, `A ↦ |A|` induces inclusion. -/
@[montpellier "156-7, 76"]
theorem cor76 (h1 : ∀ X Y, r X Y ↔ f X ∩ f Y = ∅) {A B : Set M} (hA : IsSupp r A)
    (hB : IsSupp r B) : A ⊆ B ↔ img f A ⊆ img f B := by
  refine ⟨img_mono, fun h => ?_⟩
  have := lemme76 h1 h
  rwa [hA, hB] at this

/-- Page 76, **Corollaire**: `Σ_𝓜 → 𝔓(P)`, `A ↦ |A|`, is injective. -/
@[montpellier "156-7, 76"]
theorem cor76_injective (h1 : ∀ X Y, r X Y ↔ f X ∩ f Y = ∅) :
    Function.Injective fun A : {A : Set M // IsSupp r A} => img f A.val := fun A B h =>
  Subtype.ext (Set.Subset.antisymm ((cor76 h1 A.property B.property).2 h.le)
    ((cor76 h1 B.property A.property).2 h.ge))

/-- Pages 76–77: `|cosupp A| ⊂ P ∖ |A|`, under (iii)_𝓜. -/
theorem img_cosupp_subset (h1 : ∀ X Y, r X Y ↔ f X ∩ f Y = ∅) (A : Set M) :
    img f (cosupp r A) ⊆ (img f A)ᶜ := by
  intro p hp hpA
  obtain ⟨X, hX, hpX⟩ := mem_img.1 hp
  exact ((mem_cosupp_iff h1).1 hX).subset ⟨hpX, hpA⟩

/-- The point realisation of page 75 for which the converse of the Lemme fails: two elements
`0`, `1` with `|0| = {0}` and `|1| = {0, 1}`. -/
def fEx (X : Fin 2) : Set (Fin 2) := if X = 0 then {0} else Set.univ

/-- Page 75: without « `B` is a support », the converse of the Lemme of page 76 fails, already
under (iii)_𝓜 (here `∥` is defined by it): `supp {1} ⊂ supp {0}` but `|{1}| ⊄ |{0}|`. -/
theorem lemme76_converse_false :
    supp (fun X Y => fEx X ∩ fEx Y = ∅) {1} ⊆ supp (fun X Y => fEx X ∩ fEx Y = ∅) {0} ∧
      ¬ img fEx {1} ⊆ img fEx {0} := by
  have h0 : ∀ X, (0 : Fin 2) ∈ fEx X := by
    intro X
    unfold fEx
    split <;> simp
  refine ⟨fun X _ W hW => absurd (hW 0 rfl) ?_, fun h => ?_⟩
  · intro hW0
    exact (Set.eq_empty_iff_forall_notMem.1 hW0) 0 ⟨h0 W, h0 0⟩
  · have h1 : (1 : Fin 2) ∈ img fEx {1} := mem_img.2 ⟨1, rfl, by simp [fEx]⟩
    obtain ⟨X, hX, h1X⟩ := mem_img.1 (h h1)
    rw [Set.mem_singleton_iff] at hX
    subst hX
    simp [fEx] at h1X

/-- Page 77, **Hyp**: every point outside `|A|` lies in some `|X|` with `X ∥ A`. -/
@[montpellier "156-7, 77"]
def Hyp77 (r : M → M → Prop) (f : M → Set P) : Prop :=
  ∀ A : Set M, ∀ p ∉ img f A, ∃ X ∈ cosupp r A, p ∈ f X

/-- Page 78: under (iii)_𝓜, Hyp says exactly `|cosupp A| = P ∖ |A|` for all `A`. -/
@[montpellier "156-7, 78"]
theorem hyp77_iff (h1 : ∀ X Y, r X Y ↔ f X ∩ f Y = ∅) :
    Hyp77 r f ↔ ∀ A, img f (cosupp r A) = (img f A)ᶜ := by
  constructor
  · intro h A
    refine Set.Subset.antisymm (img_cosupp_subset h1 A) fun p hp => ?_
    obtain ⟨X, hX, hpX⟩ := h A p hp
    exact mem_img.2 ⟨X, hX, hpX⟩
  · intro h A p hp
    have : p ∈ img f (cosupp r A) := by rw [h A]; exact hp
    obtain ⟨X, hX, hpX⟩ := mem_img.1 this
    exact ⟨X, hX, hpX⟩

/-- Page 78, **Lemme 2**: under (iii)_𝓜 and Hyp (in the form `|cosupp A| = P ∖ |A|`),
`|A| = |supp A|`, and `supp A ⊂ supp B`, `|A| ⊂ |B|`, `A ⊂ supp B`, `cosupp B ⊂ cosupp A` are
equivalent. The condition (vi a)_𝓜 of the page is not needed. -/
@[montpellier "156-7, 78"]
theorem lemme2_78 (h1 : ∀ X Y, r X Y ↔ f X ∩ f Y = ∅)
    (hyp : ∀ A, img f (cosupp r A) = (img f A)ᶜ) :
    (∀ A, img f (supp r A) = img f A) ∧ ∀ A B : Set M,
      (supp r A ⊆ supp r B ↔ img f A ⊆ img f B) ∧ (A ⊆ supp r B ↔ img f A ⊆ img f B) ∧
      (cosupp r B ⊆ cosupp r A ↔ img f A ⊆ img f B) := by
  have hs := symm_of_supp1 h1
  have himg : ∀ A, img f (supp r A) = img f A := fun A => by
    rw [supp, hyp, hyp, compl_compl]
  have hmain : ∀ A B : Set M, supp r A ⊆ supp r B ↔ img f A ⊆ img f B := fun A B =>
    ⟨fun h => (himg A).symm.le.trans ((img_mono h).trans (himg B).le), lemme76 h1⟩
  refine ⟨himg, fun A B => ⟨hmain A B, (supp_subset_supp_iff_subset hs).symm.trans (hmain A B),
    ?_⟩⟩
  rw [← hmain]
  constructor
  · intro h
    exact cosupp_anti h
  · intro h
    rw [← cosupp_supp hs A, ← cosupp_supp hs B]
    exact cosupp_anti h

end PointSupports

/-! ### Page 93: Théorème (d) for ateliers -/

namespace Atelier

open Grothendieck.Folder156_6.Atelier (IsMult depl Disj mem_depl)

variable {𝔉 : Type*} [PartialOrder 𝔉] {A : Atelier 𝔉}

/-- The corollary of Lemme 1 of page 89, as page 94 uses it: a multistrate `W` is disjoint
from a figure `G` iff `W ∥ X°` for every strate `X` of `G` (At L 2, At L 3, At D). -/
@[montpellier "156-7, 89, 94"]
theorem disj_iff_interior (hL2 : A.AtL2) (hL3 : A.AtL3) (hD : A.AtD) {G : 𝔉} (W : Mult 𝔉) :
    Disj W.val G ↔ ∀ X ∈ deplM G, ∀ U ∈ A.interior X.val, parM W U := by
  constructor
  · intro h X hX U hU
    have hWX : Disj W.val X.val := disj_comm (disj_of_le (disj_comm h) hX)
    exact disj_of_ll hD W.property X.property W.property U.property hWX (A.ll_refl _) hU.1
  · intro h
    refine A.disj_of_strates fun W' hW' Y hY => disj_of_le ?_ (mem_depl.1 hW').2
    refine (lemme1_89 hL2 hL3 hD W.property (mem_depl.1 hY).1).2
      fun W₁ hW₁ Y₁ hY₁ U hU V hV => ?_
    have hY₁G : (⟨Y₁, (mem_depl.1 hY₁).1⟩ : Mult 𝔉) ∈ deplM G :=
      (mem_depl.1 hY₁).2.trans (mem_depl.1 hY).2
    exact disj_of_ll hD W.property V.property U.property V.property (h _ hY₁G V hV)
      (A.ll_trans _ _ _ hU.1 (A.at0 _ _ (mem_depl.1 hW₁).2)) (A.ll_refl _)

/-- The cosupport of the strates of a figure `G` is the set of multistrates disjoint from `G`
(At 2, At 3). -/
theorem cosupp_deplM (A : Atelier 𝔉) (G : 𝔉) :
    cosupp parM (deplM G) = {W : Mult 𝔉 | Disj W.val G} := by
  ext W
  constructor
  · intro h
    exact A.disj_of_strates fun W' hW' Y hY =>
      disj_of_le (h ⟨Y, (mem_depl.1 hY).1⟩ (mem_depl.1 hY).2) (mem_depl.1 hW').2
  · intro h X hX
    exact disj_comm (disj_of_le (disj_comm h) hX)

/-- Page 93, **Théorème (d)**, for ateliers (At L 2, At L 3, At D): for a closed part `G̃` of
`F̃` (`G` a sub-figure), `S_{G̃}` is the support of `G`, the multistrates disjoint from every
multistrate disjoint from `G`; equivalently, the support `Supp_𝓜 G̃` of its strates. His proof
(page 94): it reduces to the corollary of Lemme 1 of page 89 (`disj_iff_interior`). -/
@[montpellier "156-7, 93–94"]
theorem thm93_d_atelier (hL2 : A.AtL2) (hL3 : A.AtL3) (hD : A.AtD) (G : 𝔉) :
    A.SA (deplM G) = {Z : Mult 𝔉 | ∀ W : Mult 𝔉, Disj W.val G → parM Z W} ∧
      A.SA (deplM G) = supp parM (deplM G) := by
  have h : A.SA (deplM G) = {Z : Mult 𝔉 | ∀ W : Mult 𝔉, Disj W.val G → parM Z W} :=
    thm93_d (r := parM) (A := fun X : Mult 𝔉 => A.interior X.val) (J := deplM G)
      (d := fun W => Disj W.val G) fun Z => disj_iff_interior hL2 hL3 hD Z
  refine ⟨h, ?_⟩
  rw [h, supp, A.cosupp_deplM G]
  rfl

end Atelier

/-! ### Pages 97–98: Lemme 3 under At L 1 -/

/-- The support on a finite graph, computed. -/
theorem supp_edge_coe {n : ℕ} (E : Finset (ℕ × ℕ)) (s : Finset (Fin n)) :
    supp (edgeRel E) (s : Set (Fin n)) = (cosuppF E (cosuppF E s) : Set (Fin n)) := by
  rw [supp, ← coe_cosuppF, ← coe_cosuppF]

/-- Transfer of a failure of the Lemme 3 of page 97 from a graph to its clique atelier, whose
multistrates are the points with the disjunction of the graph. -/
theorem lemme3_false_of_graph {α : Type} [PartialOrder α] (hle : ∀ x y : α, x ≤ y → x = y)
    (par : α → α → Prop) (hpar : ∀ x y, par x y → par y x ∧ x ≠ y) (S S' : Set α)
    (h1 : IsSupp par S) (h2 : IsSupp par S') (h3 : S ⊆ cosupp par S')
    (h4 : supp par (S ∪ S') ∩ cosupp par S ≠ S') :
    ∃ (𝔉 : Type) (_ : PartialOrder 𝔉) (A : Atelier 𝔉) (S S' : Set (Mult 𝔉)),
      A.AtL1 ∧ A.AtL2 ∧ A.AtL3 ∧ A.AtCL ∧ A.AtD ∧ IsSupp parM S ∧ IsSupp parM S' ∧
      S ⊆ cosupp parM S' ∧ supp parM (S ∪ S') ∩ cosupp parM S ≠ S' := by
  have hbij := ptM_bijective hle par hpar
  have hr := parM_pt hle par hpar
  obtain ⟨a1, a2, a3, a4, a5⟩ := cliqueAtelier_axioms hle par hpar
  refine ⟨_, inferInstance, cliqueAtelier hle par hpar, ptM hle par hpar '' S,
    ptM hle par hpar '' S', a1, a2, a3, a4, a5, ?_, ?_, ?_, ?_⟩
  · change supp parM _ = _
    rw [supp_image hbij hr, h1]
  · change supp parM _ = _
    rw [supp_image hbij hr, h2]
  · rw [cosupp_image hbij hr]
    exact Set.image_mono h3
  · rw [← Set.image_union, supp_image hbij hr, cosupp_image hbij hr, ← Set.image_inter hbij.1]
    intro h
    exact h4 (hbij.1.image_injective h)

/-- Pages 97–98, **Lemme 3 stays false under At L 1**: page 98 supposes the difference formula
should hold « du moins sous l'hypothèse de divisibilité At L1 ». The clique atelier of the
path `A' — A — B — B'` satisfies At 1 to At 7, At L 1 to At L 3, At CL (spéc) and At D, and in
its multistrates `S = {A}`, `S' = {B}` are disjoint supports with
`(S ∨ S') ∩ ∁ S = {A', B} ≠ S'`. -/
@[montpellier "156-7, 97–98"]
theorem lemme3_97_false_atelier :
    ∃ (𝔉 : Type) (_ : PartialOrder 𝔉) (A : Atelier 𝔉) (S S' : Set (Mult 𝔉)),
      A.AtL1 ∧ A.AtL2 ∧ A.AtL3 ∧ A.AtCL ∧ A.AtD ∧ IsSupp parM S ∧ IsSupp parM S' ∧
      S ⊆ cosupp parM S' ∧ supp parM (S ∪ S') ∩ cosupp parM S ≠ S' := by
  have F1 : cosuppF E4 (cosuppF E4 ({1} : Finset (Fin 4))) = {1} := by decide +kernel
  have F2 : cosuppF E4 (cosuppF E4 ({2} : Finset (Fin 4))) = {2} := by decide +kernel
  have F3 : ({1} : Finset (Fin 4)) ⊆ cosuppF E4 {2} := by decide +kernel
  have F4 : cosuppF E4 (cosuppF E4 ({1} ∪ {2} : Finset (Fin 4))) ∩ cosuppF E4 {1} = {0, 2} := by
    decide +kernel
  have F5 : ({0, 2} : Finset (Fin 4)) ≠ {2} := by decide +kernel
  have G1 : IsSupp (edgeRel E4) ((({1} : Finset (Fin 4))) : Set (Fin 4)) := by
    unfold IsSupp
    rw [supp_edge_coe, F1]
  have G2 : IsSupp (edgeRel E4) ((({2} : Finset (Fin 4))) : Set (Fin 4)) := by
    unfold IsSupp
    rw [supp_edge_coe, F2]
  have G3 : ((({1} : Finset (Fin 4))) : Set (Fin 4)) ⊆
      cosupp (edgeRel E4) ((({2} : Finset (Fin 4))) : Set (Fin 4)) := by
    rw [← coe_cosuppF]
    exact Finset.coe_subset.2 F3
  have G4 : supp (edgeRel E4) (((({1} : Finset (Fin 4))) : Set (Fin 4)) ∪
      ((({2} : Finset (Fin 4))) : Set (Fin 4))) ∩
        cosupp (edgeRel E4) ((({1} : Finset (Fin 4))) : Set (Fin 4)) ≠
      ((({2} : Finset (Fin 4))) : Set (Fin 4)) := by
    rw [← Finset.coe_union, supp_edge_coe, ← coe_cosuppF, ← Finset.coe_inter, F4]
    exact fun h => F5 (Finset.coe_inj.1 h)
  exact lemme3_false_of_graph (α := Pt 4) (fun _ _ h => h) (edgeRel E4)
    (par_of_graph E4 (by decide) (by decide)) _ _ G1 G2 G3 G4

/-! ### Pages 99–100: the Lemme and its Corollaire -/

namespace Atelier

open Grothendieck.Folder156_6.Atelier (IsMult IntLl)

variable {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉)

/-- Page 100: `F ≼ X`, `F` is a subdivision of the multistrate `X`: `F ≪ X` and
`supp F = supp X` (supports of the strates of `F`, and of `{X}`). -/
@[montpellier "156-7, 100"]
def Subdiv (F : 𝔉) (X : Mult 𝔉) : Prop :=
  A.ll F X.val ∧ supp parM (deplM F) = supp parM {X}

/-- Page 99: `F̃° = φ⁻¹({X}) = {X' ∈ F̃ | X' ≪̊ X}`. -/
@[montpellier "156-7, 99"]
def interiorStrates (F : 𝔉) (X : Mult 𝔉) : Set (Mult 𝔉) :=
  {X' | X' ∈ deplM F ∧ IntLl A.ll X'.val X.val}

/-- `omb(X)°`, the lieux `x ≪̊ X`, as multistrates. -/
def ombIntM (X : 𝔉) : Set (Mult 𝔉) := {V | A.IsLieu V.val ∧ IntLl A.ll V.val X}

/-- Page 99, **Lemme**, with the definition `X° = Supp omb(X)°` of page 99: for `F ≼ X`,
`X° = Sup_{X' ∈ F̃°} X'°` in the supports. -/
@[montpellier "156-7, 99"]
def Lemme99 : Prop :=
  ∀ (X : Mult 𝔉) (F : 𝔉), A.Subdiv F X →
    supp parM (A.ombIntM X.val) = supp parM (⋃ X' ∈ A.interiorStrates F X, A.ombIntM X'.val)

/-- Page 99, **Lemme**, with the `X°` of page 89 (`Atelier.interior`), which page 99 says is
the same under At L 1 to At L 3 (with the corollary of page 86). -/
@[montpellier "156-7, 99"]
def Lemme99Int : Prop :=
  ∀ (X : Mult 𝔉) (F : 𝔉), A.Subdiv F X →
    supp parM (A.interior X.val) = supp parM (⋃ X' ∈ A.interiorStrates F X, A.interior X'.val)

/-- Page 100, **Corollaire**: for `F ≼ X`, a `Z` disjoint from `omb(X')°` for all `X' ∈ F̃°` is
disjoint from `omb(X)°`. -/
@[montpellier "156-7, 100"]
def Cor100 : Prop :=
  ∀ (X : Mult 𝔉) (F : 𝔉), A.Subdiv F X → ∀ Z : Mult 𝔉,
    (∀ X' ∈ A.interiorStrates F X, ∀ V ∈ A.ombIntM X'.val, parM Z V) →
      ∀ V ∈ A.ombIntM X.val, parM Z V

end Atelier

/-- The nine elements of the data refuting the Lemme of page 99: two multistrates `X₁ < X`, two
`Q < P` with `P ≪ X`, `Q ≪ X₁`, and five lieux `y`, `u`, `p`, `q`, `z`. -/
inductive N9
  /-- The multistrate `X`. -/
  | X
  /-- Its proper strate `X₁`. -/
  | X₁
  /-- The multistrate `P ≪ X` (the figure `F = P̃` subdivides `X`). -/
  | P
  /-- Its proper strate `Q ≪ X₁`. -/
  | Q
  /-- A lieu interior to `X`. -/
  | y
  /-- A lieu interior to `X₁`. -/
  | u
  /-- A lieu interior to `P`. -/
  | p
  /-- A lieu interior to `Q`. -/
  | q
  /-- A lieu outside, disjoint from `p` only. -/
  | z
  deriving DecidableEq, Fintype

namespace N9

/-- The order: `X₁ ≤ X`, `Q ≤ P`. -/
def le (a b : N9) : Prop := a = b ∨ (a = X₁ ∧ b = X) ∨ (a = Q ∧ b = P)

instance : DecidableRel le := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem le_trans' : ∀ a b c : N9, le a b → le b c → le a c := by decide +kernel

theorem le_antisymm' : ∀ a b : N9, le a b → le b a → a = b := by decide +kernel

instance : PartialOrder N9 where
  le := le
  le_refl _ := Or.inl rfl
  le_trans := le_trans'
  le_antisymm := le_antisymm'

instance (a b : N9) : Decidable (a ≤ b) := inferInstanceAs (Decidable (le a b))

/-- The refinements besides `≤`. -/
def llList : List (N9 × N9) :=
  [(P, X), (Q, X₁), (Q, X), (p, P), (p, X), (q, Q), (q, P), (q, X₁), (q, X), (y, X), (u, X₁),
    (u, X)]

/-- The refinement `≪`. -/
def ll (a b : N9) : Prop := le a b ∨ (a, b) ∈ llList

instance : DecidableRel ll := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The disjunction of lieux: `u ∥ y`, `u ∥ p`, `q ∥ y`, `q ∥ p` (forced by ML 5) and
`z ∥ p`. -/
def parList : List (N9 × N9) :=
  [(u, y), (y, u), (u, p), (p, u), (q, y), (y, q), (q, p), (p, q), (z, p), (p, z)]

/-- `∥`. -/
def par (a b : N9) : Prop := (a, b) ∈ parList

instance : DecidableRel par := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

end N9

/-- The data `N9` satisfy ML 0 to ML 5. -/
def D9 : ML N9 where
  ll := N9.ll
  ll_refl _ := Or.inl (Or.inl rfl)
  ll_trans := by decide +kernel
  ll_antisymm := by decide +kernel
  par := N9.par
  ml0 _ _ h := Or.inl h
  ml1 := by decide +kernel
  ml2 := by decide +kernel
  ml3 := by decide +kernel
  ml4 := by decide +kernel
  ml5 := by decide +kernel

namespace D9

instance : DecidableRel D9.ll := inferInstanceAs (DecidableRel N9.ll)

instance : DecidableRel D9.par := inferInstanceAs (DecidableRel N9.par)

instance (x : N9) : Decidable (D9.IsLieu x) :=
  inferInstanceAs (Decidable (∀ w, D9.ll w x → w = x))

instance (x a : N9) : Decidable (x ∈ D9.omb a) :=
  inferInstanceAs (Decidable (D9.IsLieu x ∧ D9.ll x a))

instance (a b : N9) : Decidable (D9.IntLl a b) :=
  inferInstanceAs (Decidable (D9.ll a b ∧ ∀ X', X' ≤ b → D9.ll a X' → X' = b))

/-- The sous-atelier `Φ` of the data. -/
theorem h : D9.IsSousAtelier D9.phi := ML.isSousAtelier_phi D9

/-- The multistrate `ã` of `Φ`. -/
def t (a : N9) : Mult D9.phi := ⟨ML.tilde h a, ML.isMult_tilde h a⟩

theorem exists_t (V : Mult D9.phi) : ∃ v, V = t v := by
  obtain ⟨v, -, hv⟩ := ML.exists_eq_tilde h V.property
  exact ⟨v, Subtype.ext hv⟩

theorem parM_t (a b : N9) :
    parM (t a) (t b) ↔ ∀ x ∈ D9.omb a, ∀ w ∈ D9.omb b, D9.par x w :=
  (ML.disj_tilde h).trans ML.lemme8

theorem ll_t (a b : N9) : (ML.atelier h).ll (t a).val (t b).val ↔ D9.ll a b :=
  ML.figLl_tilde h

theorem intLl_t (a b : N9) :
    Grothendieck.Folder156_6.Atelier.IntLl (ML.atelier h).ll (t a).val (t b).val ↔
      D9.IntLl a b :=
  ML.intLl_tilde h

theorem isLieu_t (a : N9) : (ML.atelier h).IsLieu (t a).val ↔ D9.IsLieu a := by
  rw [ML.isLieu_atelier h]
  constructor
  · rintro ⟨x, hx, he⟩
    rwa [ML.tilde_injective h he]
  · intro ha
    exact ⟨a, ha, rfl⟩

theorem t_le_tilde (a b : N9) : (t a).val ≤ ML.tilde h b ↔ a ≤ b := ML.tilde_le_tilde h

end D9

open D9 in
/-- Pages 99–100, **the Lemme of page 99 and its Corollaire are false**, with either definition
of `X°`. In the atelier `Φ` of the data `N9` (ML 0 to ML 5), which satisfies At 1 to At 7, At L 1
to At L 3, At CL (spéc) and At D, the figure `F = P̃` subdivides `X̃` (both have empty cosupport);
`F̃° = {P̃}`, `P̃°` and `omb(P̃)°` are `{p̃}`, while `ỹ ∈ X̃°`; the lieu `z̃` is disjoint from `p̃`
and not from `ỹ`. -/
@[montpellier "156-7, 99–100"]
theorem lemme99_false :
    ∃ (𝔉 : Type) (_ : PartialOrder 𝔉) (A : Atelier 𝔉), A.AtL1 ∧ A.AtL2 ∧ A.AtL3 ∧ A.AtCL ∧
      A.AtD ∧ ¬ A.Lemme99 ∧ ¬ A.Lemme99Int ∧ ¬ A.Cor100 := by
  set A := ML.atelier h with hA
  -- `F = P̃ ≼ X̃`
  have hempty : ∀ S : Set (Mult D9.phi), t N9.P ∈ S ∨ t N9.X ∈ S → cosupp parM S = ∅ := by
    intro S hS
    refine Set.eq_empty_iff_forall_notMem.2 fun W hW => ?_
    obtain ⟨w, rfl⟩ := exists_t W
    have key : ∀ w : N9, ¬ (∀ x ∈ D9.omb w, ∀ v ∈ D9.omb N9.P, D9.par x v) ∧
        ¬ (∀ x ∈ D9.omb w, ∀ v ∈ D9.omb N9.X, D9.par x v) := by decide +kernel
    rcases hS with hS | hS
    · exact (key w).1 ((parM_t w N9.P).1 (hW _ hS))
    · exact (key w).2 ((parM_t w N9.X).1 (hW _ hS))
  have hsub : A.Subdiv (ML.tilde h N9.P) (t N9.X) := by
    refine ⟨(ll_t N9.P N9.X).2 (by decide +kernel), ?_⟩
    rw [supp, supp, hempty (deplM (ML.tilde h N9.P))
      (Or.inl (show (t N9.P).val ≤ ML.tilde h N9.P from le_rfl)), hempty {t N9.X} (Or.inr rfl)]
  -- `F̃° = {P̃}`
  have hF : ∀ X' ∈ A.interiorStrates (ML.tilde h N9.P) (t N9.X), X' = t N9.P := by
    rintro X' ⟨hX'F, hX'X⟩
    obtain ⟨w, rfl⟩ := exists_t X'
    have k : ∀ w : N9, w ≤ N9.P → D9.IntLl w N9.X → w = N9.P := by decide +kernel
    rw [k w ((t_le_tilde w N9.P).1 hX'F) ((intLl_t w N9.X).1 hX'X)]
  -- `omb(P̃)° = {p̃}`
  have hP : ∀ V ∈ A.ombIntM (t N9.P).val, V = t N9.p := by
    rintro V ⟨hV1, hV2⟩
    obtain ⟨v, rfl⟩ := exists_t V
    have k : ∀ v : N9, D9.IsLieu v → D9.IntLl v N9.P → v = N9.p := by decide +kernel
    rw [k v ((isLieu_t v).1 hV1) ((intLl_t v N9.P).1 hV2)]
  -- `P̃° = {p̃}`
  have hQP : ML.tilde h N9.Q < ML.tilde h N9.P :=
    lt_of_le_of_ne ((ML.tilde_le_tilde h).2 (by decide +kernel)) fun he =>
      absurd (ML.tilde_injective h he) (by decide +kernel)
  have hPi : ∀ V ∈ A.interior (t N9.P).val, V = t N9.p := by
    rintro V ⟨hV1, hV2⟩
    obtain ⟨v, rfl⟩ := exists_t V
    have hd := hV2 (ML.tilde h N9.Q) ⟨ML.isMult_tilde h N9.Q, hQP⟩
    have k : ∀ v : N9, D9.ll v N9.P → (∀ x ∈ D9.omb v, ∀ w ∈ D9.omb N9.Q, D9.par x w) →
        v = N9.p := by decide +kernel
    rw [k v ((ll_t v N9.P).1 hV1) ((parM_t v N9.Q).1 hd)]
  -- `ỹ ∈ omb(X̃)°` and `ỹ ∈ X̃°`
  have hyo : t N9.y ∈ A.ombIntM (t N9.X).val :=
    ⟨(isLieu_t N9.y).2 (by decide +kernel), (intLl_t N9.y N9.X).2 (by decide +kernel)⟩
  have hyi : t N9.y ∈ A.interior (t N9.X).val := by
    refine ⟨(ll_t N9.y N9.X).2 (by decide +kernel), fun W hW => ?_⟩
    obtain ⟨w, -, rfl⟩ := ML.exists_eq_tilde h hW.1
    have hw : w ≤ N9.X ∧ w ≠ N9.X :=
      ⟨(ML.tilde_le_tilde h).1 hW.2.le, fun he => hW.2.ne (congrArg (ML.tilde h) he)⟩
    have k : ∀ w : N9, w ≤ N9.X → w ≠ N9.X →
        ∀ x ∈ D9.omb N9.y, ∀ v ∈ D9.omb w, D9.par x v := by decide +kernel
    exact (parM_t N9.y w).2 (k w hw.1 hw.2)
  have hzp : parM (t N9.z) (t N9.p) := (parM_t _ _).2 (by decide +kernel)
  have hzy : ¬ parM (t N9.z) (t N9.y) := fun hp => absurd ((parM_t _ _).1 hp) (by decide +kernel)
  have hco : t N9.z ∈ cosupp parM
      (⋃ X' ∈ A.interiorStrates (ML.tilde h N9.P) (t N9.X), A.ombIntM X'.val) := by
    intro V hV
    simp only [Set.mem_iUnion, exists_prop] at hV
    obtain ⟨X', hX', hV⟩ := hV
    rw [hF X' hX'] at hV
    rw [hP V hV]
    exact hzp
  have hcoi : t N9.z ∈ cosupp parM
      (⋃ X' ∈ A.interiorStrates (ML.tilde h N9.P) (t N9.X), A.interior X'.val) := by
    intro V hV
    simp only [Set.mem_iUnion, exists_prop] at hV
    obtain ⟨X', hX', hV⟩ := hV
    rw [hF X' hX'] at hV
    rw [hPi V hV]
    exact hzp
  refine ⟨_, inferInstance, A, ML.atL1 h, ML.atL2 h, ML.atL3 h, ML.atCL h, ML.atD h, ?_, ?_, ?_⟩
  · intro hL
    have he := congrArg (cosupp parM) (hL (t N9.X) _ hsub)
    rw [cosupp_supp Atelier.parM_symm, cosupp_supp Atelier.parM_symm] at he
    rw [← he] at hco
    exact hzy (hco _ hyo)
  · intro hL
    have he := congrArg (cosupp parM) (hL (t N9.X) _ hsub)
    rw [cosupp_supp Atelier.parM_symm, cosupp_supp Atelier.parM_symm] at he
    rw [← he] at hcoi
    exact hzy (hcoi _ hyi)
  · intro hC
    refine hzy (hC (t N9.X) _ hsub (t N9.z) (fun X' hX' V hV => ?_) _ hyo)
    rw [hF X' hX'] at hV
    rw [hP V hV]
    exact hzp

/-! ### Pages 101–104: the « magasin spécial » -/

/-- Pages 101–103: a *magasin spécial* `(𝓜, ≤, ≪, |∘|)`, `X |∘| Y` read « `X` and `Y` are
interiorly disjoint » (heuristically `X° ∥ Y°`). The axioms Mag 1'', 2'', 3'' are the variants,
for `Λ = 𝓜`, of Prat Λ 1, Prat Λ 3, Prat Λ 4 of page 51 (Mag 𝓜 1, 3, 4); Mag 4'' is on page 102,
Mag 5'' on page 103 (its conclusion `X' |∘| Y'`, the page writes `X |∘| Y`). In Mag 3'' the
condition on `X'` is `X' ≤ X`, as in ML 1 and MΛ 1. -/
@[montpellier "156-7, 101–103"]
structure MagSpec (M : Type*) [PartialOrder M] where
  /-- The refinement `≪`. -/
  ll : M → M → Prop
  /-- `≪` is reflexive. -/
  ll_refl : ∀ X : M, ll X X
  /-- `≪` is transitive. -/
  ll_trans : ∀ X Y Z : M, ll X Y → ll Y Z → ll X Z
  /-- `≪` is antisymmetric. -/
  ll_antisymm : ∀ X Y : M, ll X Y → ll Y X → X = Y
  /-- `X |∘| Y`. -/
  io : M → M → Prop
  /-- Mag 1'': `X ≤ Y ⇒ X ≪ Y`. -/
  mag1 : ∀ X Y, X ≤ Y → ll X Y
  /-- Mag 2'' (minimal strate): `Z ≪ X ⇒ ∃ X' ≤ X, Z ≪̊ X'`. -/
  mag2 : ∀ Z X, ll Z X → ∃ X', X' ≤ X ∧ IntLlD ll Z X'
  /-- Mag 3'' (induced refinements). -/
  mag3 : ∀ Y X X' Z, ll Y X → X' ≤ X → ll Z Y → ll Z X' →
    (∃ Y', Y' ≤ Y ∧ ll Y' X' ∧ ll Z Y') ∧ (Y ≤ X → ∃ Y', Y' ≤ Y ∧ Y' ≤ X' ∧ ll Z Y')
  /-- Mag 4'': two distinct strates of one multistrate are interiorly disjoint. -/
  mag4 : ∀ X Y Z, Y ≤ X → Z ≤ X → Y ≠ Z → io Y Z
  /-- Mag 5'', first part: `|∘|` is symmetric and antireflexive. -/
  mag5 : ∀ X Y, io X Y → io Y X ∧ X ≠ Y
  /-- Mag 5'', second part: `|∘|` passes to interior refinements. -/
  mag5' : ∀ X Y X' Y', io X Y → IntLlD ll X' X → IntLlD ll Y' Y → io X' Y'

namespace MagSpec

variable {M : Type*} [PartialOrder M] (G : MagSpec M)

/-- Page 102: `X ≬ Y` iff `X' |∘| Y'` for all `X' ∈ X̃ ∖ L`, `Y' ∈ Ỹ ∖ L`, `L = X̃ ∩ Ỹ`. -/
@[montpellier "156-7, 102"]
def Compat (X Y : M) : Prop :=
  ∀ X', X' ≤ X → ¬ X' ≤ Y → ∀ Y', Y' ≤ Y → ¬ Y' ≤ X → G.io X' Y'

/-- `X ∥ Y`: `X ≬ Y` and `X̃ ∩ Ỹ = ∅`. -/
def Par (X Y : M) : Prop := G.Compat X Y ∧ ∀ Z, Z ≤ X → Z ≤ Y → False

/-- `X'_L = ∅` for `L = X̃ ∩ Ỹ`: no strate of `X'` refines a common strate of `X` and `Y`. -/
def RestrEmpty (X' X Y : M) : Prop := ∀ X'', X'' ≤ X' → ∀ Z, Z ≤ X → Z ≤ Y → ¬ G.ll X'' Z

/-- Page 103: the condition C on `(X, Y)`: `X' ∥ Y'` for all `X' ≪ X`, `Y' ≪ Y` with
`X'_L = Y'_L = ∅`. -/
@[montpellier "156-7, 103"]
def CondC (X Y : M) : Prop :=
  ∀ X' Y', G.ll X' X → G.ll Y' Y → G.RestrEmpty X' X Y → G.RestrEmpty Y' X Y → G.Par X' Y'

/-- A lieu: minimal for `≪`. -/
def IsLieu (x : M) : Prop := ∀ y, G.ll y x → y = x

/-- `omb(X)°`, the lieux `x ≪̊ X`. -/
def ombInt (X : M) : Set M := {x | G.IsLieu x ∧ IntLlD G.ll x X}

variable {G}

/-- Page 102: compatibility is hereditary (his proof, by Mag 4''). -/
@[montpellier "156-7, 102"]
theorem compat_of_le {X Y X' Y' : M} (h : G.Compat X Y) (hX : X' ≤ X) (hY : Y' ≤ Y) :
    G.Compat X' Y' := by
  intro X'' hX'' hX''Y' Y'' hY'' hY''X'
  by_cases h1 : X'' ≤ Y
  · refine G.mag4 Y X'' Y'' h1 (hY''.trans hY) fun he => hX''Y' (he ▸ hY'')
  by_cases h2 : Y'' ≤ X
  · exact G.mag4 X X'' Y'' (hX''.trans hX) h2 fun he => hY''X' (he ▸ hX'')
  exact h X'' (hX''.trans hX) h1 Y'' (hY''.trans hY) h2

/-- Page 102, **Corollaire de Mag 4''**: `X ≬ Y`, `X ≠ Y ⇒ X |∘| Y`. -/
@[montpellier "156-7, 102"]
theorem io_of_compat {X Y : M} (h : G.Compat X Y) (hne : X ≠ Y) : G.io X Y := by
  by_cases h1 : X ≤ Y
  · exact G.mag4 Y X Y h1 le_rfl hne
  by_cases h2 : Y ≤ X
  · exact G.mag4 X X Y le_rfl h2 hne
  exact h X le_rfl h1 Y le_rfl h2

/-- Page 103, Mag 6 follows from Mag 5'' (his proof): `X ≬ Y`, `Z ≪ X`, `Z ≪ Y` give a common
strate `Z'` with `Z ≪ Z'`. -/
@[montpellier "156-7, 103"]
theorem mag6 {X Y Z : M} (h : G.Compat X Y) (hZX : G.ll Z X) (hZY : G.ll Z Y) :
    ∃ Z', G.ll Z Z' ∧ Z' ≤ X ∧ Z' ≤ Y := by
  obtain ⟨X', hX', hZX'⟩ := G.mag2 Z X hZX
  obtain ⟨Y', hY', hZY'⟩ := G.mag2 Z Y hZY
  by_cases he : X' = Y'
  · subst he
    exact ⟨X', hZX'.1, hX', hY'⟩
  exact absurd rfl (G.mag5 Z Z (G.mag5' X' Y' Z Z
    (io_of_compat (compat_of_le h hX' hY') he) hZX' hZY')).2

/-- Page 103, **Proposition 1** (« tautologique »): `X ∥ Y` iff `X' |∘| Y'` for all `X' ≤ X`,
`Y' ≤ Y`. -/
@[montpellier "156-7, 103"]
theorem prop1_103 {X Y : M} : G.Par X Y ↔ ∀ X', X' ≤ X → ∀ Y', Y' ≤ Y → G.io X' Y' := by
  constructor
  · rintro ⟨hc, hL⟩ X' hX' Y' hY'
    exact hc X' hX' (fun h => hL X' hX' h) Y' hY' (fun h => hL Y' h hY')
  · intro h
    exact ⟨fun X' hX' _ Y' hY' _ => h X' hX' Y' hY',
      fun Z hZX hZY => (G.mag5 Z Z (h Z hZX Z hZY)).2 rfl⟩

/-- Page 103, **Proposition 2 (?)**, direct sense (proved on page 104): `X ≬ Y` implies the
condition C. His proof (Mag 1'', 2'', 5''). -/
@[montpellier "156-7, 103–104"]
theorem prop2_103_mp {X Y : M} (h : G.Compat X Y) : G.CondC X Y := by
  intro X' Y' hX' hY' hX'L hY'L
  refine prop1_103.2 fun X'' hX'' Y'' hY'' => ?_
  have hX''X : G.ll X'' X := G.ll_trans _ _ _ (G.mag1 _ _ hX'') hX'
  have hY''Y : G.ll Y'' Y := G.ll_trans _ _ _ (G.mag1 _ _ hY'') hY'
  obtain ⟨X₁, hX₁, hX''X₁⟩ := G.mag2 X'' X hX''X
  obtain ⟨Y₁, hY₁, hY''Y₁⟩ := G.mag2 Y'' Y hY''Y
  have h1 : ¬ X₁ ≤ Y := fun hX₁Y => hX'L X'' hX'' X₁ hX₁ hX₁Y hX''X₁.1
  have h2 : ¬ Y₁ ≤ X := fun hY₁X => hY'L Y'' hY'' Y₁ hY₁X hY₁ hY''Y₁.1
  exact G.mag5' X₁ Y₁ X'' Y'' (h X₁ hX₁ h1 Y₁ hY₁ h2) hX''X₁ hY''Y₁

/-- Page 104, **Lemme**: the condition C on `(X, Y)` gives `x ∥ y` for the lieux `x ≪ X'`,
`y ≪ Y'` of any `X'`, `Y'` as in C (the page takes `x`, `y` interior, which is not needed).
His proof: `x_L = ∅`, else Mag 3'' (induced refinements) gives a strate of `X'` in `X'_L`. -/
@[montpellier "156-7, 104"]
theorem lemme104 {X Y X' Y' : M} (hC : G.CondC X Y) (hX' : G.ll X' X) (hY' : G.ll Y' Y)
    (hX'L : G.RestrEmpty X' X Y) (hY'L : G.RestrEmpty Y' X Y) {x y : M} (hx : G.IsLieu x)
    (hy : G.IsLieu y) (hxX' : G.ll x X') (hyY' : G.ll y Y') : G.Par x y := by
  have hxL : G.RestrEmpty x X Y := by
    intro x'' hx'' Z hZX hZY hxZ
    rw [hx x'' (G.mag1 _ _ hx'')] at hxZ
    obtain ⟨⟨W, hW, hWZ, -⟩, -⟩ := G.mag3 X' X Z x hX' hZX hxX' hxZ
    exact hX'L W hW Z hZX hZY hWZ
  have hyL : G.RestrEmpty y X Y := by
    intro y'' hy'' Z hZX hZY hyZ
    rw [hy y'' (G.mag1 _ _ hy'')] at hyZ
    obtain ⟨⟨W, hW, hWZ, -⟩, -⟩ := G.mag3 Y' Y Z y hY' hZY hyY' hyZ
    exact hY'L W hW Z hZX hZY hWZ
  exact hC x y (G.ll_trans _ _ _ hxX' hX') (G.ll_trans _ _ _ hyY' hY') hxL hyL

/-- Page 104, **Proposition (?)**, direct sense (page 105, « à cause de Mag 5'' »):
`X |∘| Y ⇒ x ∥ y` for all `x ∈ omb(X)°`, `y ∈ omb(Y)°`. -/
@[montpellier "156-7, 104–105"]
theorem prop104_mp {X Y : M} (h : G.io X Y) : ∀ x ∈ G.ombInt X, ∀ y ∈ G.ombInt Y, G.Par x y := by
  intro x hx y hy
  refine prop1_103.2 fun x' hx' y' hy' => ?_
  rw [hx.1 x' (G.mag1 _ _ hx'), hy.1 y' (G.mag1 _ _ hy')]
  exact G.mag5' X Y x y h hx.2 hy.2

end MagSpec

/-- The six elements of the magasin refuting the converses of pages 103–104: `K < X`, `K < Y`,
and one interior lieu for each. -/
inductive N6
  /-- The multistrate `X`. -/
  | X
  /-- The multistrate `Y`. -/
  | Y
  /-- Their common strate `K`. -/
  | K
  /-- The lieu interior to `X`. -/
  | x
  /-- The lieu interior to `Y`. -/
  | y
  /-- The lieu interior to `K`. -/
  | k
  deriving DecidableEq, Fintype

namespace N6

/-- The order: `K ≤ X`, `K ≤ Y`. -/
def le (a b : N6) : Prop := a = b ∨ (a = K ∧ (b = X ∨ b = Y))

instance : DecidableRel le := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem le_trans' : ∀ a b c : N6, le a b → le b c → le a c := by decide +kernel

theorem le_antisymm' : ∀ a b : N6, le a b → le b a → a = b := by decide +kernel

instance : PartialOrder N6 where
  le := le
  le_refl _ := Or.inl rfl
  le_trans := le_trans'
  le_antisymm := le_antisymm'

instance (a b : N6) : Decidable (a ≤ b) := inferInstanceAs (Decidable (le a b))

/-- The refinement `≪`: `≤`, and `x ≪ X`, `y ≪ Y`, `k ≪ K, X, Y`. -/
def ll (a b : N6) : Prop := le a b ∨ (a, b) ∈ [(x, X), (y, Y), (k, K), (k, X), (k, Y)]

instance : DecidableRel ll := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The pairs `|∘|`, one way. -/
def ioList : List (N6 × N6) :=
  [(X, K), (Y, K), (x, K), (X, k), (x, k), (y, K), (Y, k), (y, k), (x, y)]

/-- `|∘|`: everything Mag 4'' and Mag 5'' force, and `x |∘| y`; not `X |∘| Y`. -/
def io (a b : N6) : Prop := (a, b) ∈ ioList ∨ (b, a) ∈ ioList

instance : DecidableRel io := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

instance (a b : N6) : Decidable (IntLlD ll a b) :=
  inferInstanceAs (Decidable (ll a b ∧ ∀ X', X' ≤ b → ll a X' → X' = b))

end N6

/-- The magasin `N6`: Mag 1'' to Mag 5''. -/
def G6 : MagSpec N6 where
  ll := N6.ll
  ll_refl _ := Or.inl (Or.inl rfl)
  ll_trans := by decide +kernel
  ll_antisymm := by decide +kernel
  io := N6.io
  mag1 _ _ h := Or.inl h
  mag2 := by decide +kernel
  mag3 := by decide +kernel
  mag4 := by decide +kernel
  mag5 := by decide +kernel
  mag5' := by decide +kernel

instance : DecidableRel G6.ll := inferInstanceAs (DecidableRel N6.ll)

instance : DecidableRel G6.io := inferInstanceAs (DecidableRel N6.io)

instance (a b : N6) : Decidable (IntLlD G6.ll a b) := inferInstanceAs (Decidable (IntLlD N6.ll a b))

instance (a b c : N6) : Decidable (G6.RestrEmpty a b c) :=
  inferInstanceAs (Decidable (∀ a', a' ≤ a → ∀ d, d ≤ b → d ≤ c → ¬ G6.ll a' d))

instance (a : N6) : Decidable (G6.IsLieu a) := inferInstanceAs (Decidable (∀ b, G6.ll b a → b = a))

/-- Pages 103–104, **the converse of Proposition 2 (?) is false**, even with divisibility (every
element has an interior lieu, the « axiome genre At L1 » the page asks for): in the magasin `N6`,
the condition C holds for `(X, Y)` but `X ≬ Y` fails. -/
@[montpellier "156-7, 103–104"]
theorem prop2_103_mpr_false :
    ∃ (M : Type) (_ : PartialOrder M) (G : MagSpec M),
      (∀ X, ∃ x, G.IsLieu x ∧ IntLlD G.ll x X) ∧ ∃ X Y, G.CondC X Y ∧ ¬ G.Compat X Y := by
  refine ⟨N6, inferInstance, G6, ?_, N6.X, N6.Y, ?_, ?_⟩
  · unfold MagSpec.IsLieu IntLlD
    decide +kernel
  · have k : ∀ X' Y' : N6, G6.ll X' N6.X → G6.ll Y' N6.Y → G6.RestrEmpty X' N6.X N6.Y →
        G6.RestrEmpty Y' N6.X N6.Y → ∀ X'', X'' ≤ X' → ∀ Y'', Y'' ≤ Y' → G6.io X'' Y'' := by
      decide +kernel
    exact fun X' Y' h1 h2 h3 h4 => MagSpec.prop1_103.2 (k X' Y' h1 h2 h3 h4)
  · unfold MagSpec.Compat
    decide +kernel

/-- Page 104, **the converse of the Proposition (?) is false**, even with divisibility: in the
magasin `N6`, the interior lieux `x` of `X` and `y` of `Y` are disjoint, but not `X |∘| Y`. -/
@[montpellier "156-7, 104–105"]
theorem prop104_mpr_false :
    ∃ (M : Type) (_ : PartialOrder M) (G : MagSpec M),
      (∀ X, ∃ x, G.IsLieu x ∧ IntLlD G.ll x X) ∧
        ∃ X Y, (∀ x ∈ G.ombInt X, ∀ y ∈ G.ombInt Y, G.Par x y) ∧ ¬ G.io X Y := by
  refine ⟨N6, inferInstance, G6, ?_, N6.X, N6.Y, ?_, ?_⟩
  · unfold MagSpec.IsLieu IntLlD
    decide +kernel
  · have k : ∀ a b : N6, G6.IsLieu a → IntLlD G6.ll a N6.X → G6.IsLieu b →
        IntLlD G6.ll b N6.Y → ∀ a', a' ≤ a → ∀ b', b' ≤ b → G6.io a' b' := by
      decide +kernel
    exact fun a ha b hb => MagSpec.prop1_103.2 (k a b ha.1 ha.2 hb.1 hb.2)
  · decide +kernel

end Grothendieck.Folder156_7
