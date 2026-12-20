/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00472: coset gradings and the odd-order corollary

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.00472,
version 5 (18 December 2026, https://hexagonmath.org/2612.00472v5), *Cyclic convolution
gradings of coset complements exist exactly under a quotient parity condition*, read in the TeX
source posted on Hexagon: Definition 1.1, Theorem A, Lemma 2.1, Example 2.2, Corollary 3.1 and
Remark 3.2. The file was first written on version 3 (https://hexagonmath.org/2612.00472v3,
*Sharp two-point concentration bounds for convolutions of finite sets in groups, with all
equality cases*; versions 1–2: *Grothendieck's convolution programme: coset gradings, torsion
lifts, and sharp two-point concentration*), where these statements are Definition 1.2,
Theorem A, Lemma 3.5, Example 4.1 and Corollary 1.3; version 4 keeps only this part, with the
numbers of version 5. Below, the version 3 number comes first and the version 4–5 number in
parentheses; equation numbers are those of versions 4–5. Version 5 changes two hypotheses and
no proof: Theorem A (i) assumes `aʳ = e` instead of « `a` has order `r` », and the new
Remark 3.2 says that the last assertion of Corollary 3.1 needs only a bijection
`T(G) ≅ ker ρ`. Version 5 adopts the weaker hypotheses of this file (« Discrepancies »).

Montpellier folder 68, pages 14–21, in the reading of Commutator-IO/grothendieck-project
(`transcripts/68/batch-01.fr.tex`, `batch-02.fr.tex`, `68.modern.tex` § IV): the paper's
« folio 16 and folios 18–21 » (« scans 17 and 19–22 ») are pages 16 and 18–21 of the edition.
Page 16 sets the axioms: families `𝒜(g̃)` of finite subsets indexed by a group `G̃ → G`,
a) totally ordered, b) `A = g * Ǎ`, c) `A * B ∈ C(g̃h̃)`, the cone `C(g̃)`, d) `𝒜(i(u)g̃) =
u * 𝒜(g̃)` and the second d) (alignment). Pages 18–21 define the superlevel sets `E_α(f)`,
the couples prétassés and tassés and « condition K » (a set of every cardinality in `S`). No
finding row of `src/content/findings.ts` covers these pages: the rows of folder 68
(`68-orientation-stokes-axioms`, `68-games-redactions-order`, `68-epousailles-typescript`) are
not concerned. `Grothendieck/AlgebraicTopology/Folder68.lean` (pages 49, 51: theories of
orientation) defines none of these notions, so nothing is imported from it.

## Definitions (Definition 1.2 (1.1))

For a finite group `G`: `conv f g x = ∑_y f(y) g(y⁻¹x)`; `cone 𝒜` = the functions
`∑_{A ∈ F} c_A 𝟙_A`, `F ⊆ 𝒜` finite, `c_A ≥ 0`; `ChainGrading L G` (labels in a group `L`,
the paper's `G̃`): chains `𝒜_a` with `𝒞_a * 𝒞_b ⊆ 𝒞_{ab}`; `ChainGrading.Aligned`;
`CoreSystem` (`ρ : G̃ →* G`, `A = ρ(a)A⁻¹`, aligned); `ChainGrading.CardComplete`;
`CoreSystem.TwoTorsionData` (`T(G)` a subgroup, `i : T(G) ≅ ker ρ`, `𝒜_{i(t)a} = t𝒜_a`). The
paper's definition allows an infinite `G`; every statement checked here is about finite `G`.
`coset K g = gK` and `cosetCompl K g = G ∖ gK`.

## Main results

* `superlevel_mem` (Lemma 3.5 (2.1)): a nonempty superlevel set `{t ≤ f}`, `t > 0`, of
  `f ∈ 𝒞_a` belongs to `𝒜_a`.
* `convPow_cosetCompl`, `top_level_mem` ((2.2)–(2.3) (§ 2.1)): `f^{*n} = a_n J + (−1)ⁿ
  s^{n−1} 𝟙_{vⁿK}` for `f = 𝟙_{G ∖ vK}`; its highest level is `vⁿK` (`n` even) or `G ∖ vⁿK`
  (`n` odd) and lies in `𝒜_{aⁿ}`.
* `theoremA_i` (Theorem A (i), as version 5 states it): in any chain grading, if
  `𝟙_{G ∖ vK} ∈ 𝒞_a` and `aʳ = e`, then `q = vK ∈ N_G(K)/K` satisfies `qʳ = K` (`r` even),
  `q²ʳ = K ≠ qʳ` (`r` odd). `parity_of_mem_cone` is the same statement with the condition
  written on `v`: `vʳ ∈ K`, `v²ʳ ∈ K`, `vʳ ∉ K` (`Parity`); `parity_iff_quotient` translates
  between the two. `theoremA_i_orderOf` is the statement of versions 3–4 (`a` of order `r`).
* `theoremA_ii`, `theoremA_ii_construction` (Theorem A (ii)): a `C_r`-grading with
  `𝟙_{G ∖ vK} ∈ 𝒞_1` exists iff the parity condition holds; it can be chosen aligned, with `G`
  and at most two other sets in each family (the constructions (2.4) and (2.6)).
* `theoremA_iii`, `theoremA_iii_construction` (Theorem A (iii)): a core system exists iff the
  parity condition holds and some `h ∈ v²K` has `hʳ = e`; any such `h` can be `ρ(1)`.
  `lift_of_bot`: for `K = {e}`, `h = v²`.
* `example_C9` (Example 4.1 (2.2)): `G = C₉`, `K = {0, 3, 6}`, `v = 1`, `r = 6`: a grading
  exists, every `h ∈ 2 + K` has `6h = 3`, and no core system exists.
* `corollary_odd_index`, `corollary_injective`, `corollary_even_kernel`,
  `corollary_no_twoTorsion` (Corollary 1.3 (3.1)): for `|G| = N ≥ 3` odd, a chain grading whose
  indexing group is finite of odd order, or embeds in `G`, contains no indicator of cardinality
  `N − 1` (no co-singleton); a cardinality-complete chain grading with finite indexing group and
  a homomorphism `ρ` into `G` has `|ker ρ|` even; a cardinality-complete core system has no
  exact two-torsion data.
* `corollary_no_bijection` (Remark 3.2): the last assertion of the corollary with only a
  bijection `{t | t² = e} ≃ ker ρ`, for any cardinality-complete chain grading with a
  homomorphism `ρ : G̃ →* G` (a core system is one); `corollary_no_twoTorsion` follows from it.

## Discrepancies

None in version 5: every statement listed above holds as version 5 states it. Versions 3–4
assumed in Theorem A (i) that `a` has order `r`, and stated the last assertion of the corollary
only with exact two-torsion data; this file proved both under the weaker hypotheses
(`parity_of_mem_cone`, `corollary_no_bijection`), which version 5 adopts (Theorem A (i) with
`aʳ = e`, Remark 3.2). Neither needs `G̃` finite, and Remark 3.2 needs neither reflection nor
alignment: a cardinality-complete chain grading with a homomorphism `ρ` suffices.

## Not formalised

The last sentence of Corollary 1.3 in version 3 (« For cyclic odd `G`, a kernel of size two is
attainable », by the doubled-midpoint systems of § 9), dropped in version 4; Theorems B and C
and the rest of version 3 (rearrangement, the couples prétassés and tassés themselves).
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00472

open Finset

variable {G : Type*} [Group G] [Fintype G]

/-! ### Convolution, cones, chain gradings (Definition 1.2 (1.1)) -/

/-- Convolution on the finite group `G`: `(f * g)(x) = ∑_y f(y) g(y⁻¹x)`. -/
def conv (f g : G → ℝ) : G → ℝ := fun x => ∑ y, f y * g (y⁻¹ * x)

theorem conv_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ conv f g x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (hg _)

theorem conv_add_left (f f' g : G → ℝ) : conv (f + f') g = conv f g + conv f' g := by
  ext x; simp [conv, add_mul, Finset.sum_add_distrib]

theorem conv_add_right (f g g' : G → ℝ) : conv f (g + g') = conv f g + conv f g' := by
  ext x; simp [conv, mul_add, Finset.sum_add_distrib]

theorem conv_smul_left (c : ℝ) (f g : G → ℝ) : conv (c • f) g = c • conv f g := by
  ext x; simp [conv, Finset.mul_sum, mul_assoc]

theorem conv_smul_right (c : ℝ) (f g : G → ℝ) : conv f (c • g) = c • conv f g := by
  ext x; simp only [conv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem conv_sub_left (f f' g : G → ℝ) : conv (f - f') g = conv f g - conv f' g := by
  ext x; simp [conv, sub_mul, Finset.sum_sub_distrib]

theorem conv_sub_right (f g g' : G → ℝ) : conv f (g - g') = conv f g - conv f g' := by
  ext x; simp [conv, mul_sub, Finset.sum_sub_distrib]

theorem conv_sum_left {ι : Type*} (s : Finset ι) (f : ι → G → ℝ) (g : G → ℝ) :
    conv (∑ i ∈ s, f i) g = ∑ i ∈ s, conv (f i) g := by
  ext x; simp only [conv, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

theorem conv_sum_right {ι : Type*} (s : Finset ι) (f : G → ℝ) (g : ι → G → ℝ) :
    conv f (∑ i ∈ s, g i) = ∑ i ∈ s, conv f (g i) := by
  ext x; simp only [conv, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

variable [DecidableEq G]

/-- The indicator `𝟙_A` of a subset `A` of `G`. -/
def ind (A : Finset G) : G → ℝ := fun x => if x ∈ A then 1 else 0

omit [Group G] [Fintype G] in
theorem ind_nonneg (A : Finset G) (x : G) : 0 ≤ ind A x := by
  unfold ind; split_ifs <;> norm_num

/-- The cone `𝒞` of a family `𝒜` of subsets: the functions `∑_{A ∈ F} c_A 𝟙_A` with `F ⊆ 𝒜`
finite and `c_A ≥ 0` (Definition 1.2 (1.1)). -/
def cone (𝒜 : Set (Finset G)) : Set (G → ℝ) :=
  {f | ∃ F : Finset (Finset G), (F : Set (Finset G)) ⊆ 𝒜 ∧
    ∃ c : Finset G → ℝ, (∀ A ∈ F, 0 ≤ c A) ∧ f = ∑ A ∈ F, c A • ind A}

/-- A *chain grading* indexed by the group `L` (the paper's `G̃`): for each label `a`, a family
`𝒜_a` of subsets of `G` linearly ordered by inclusion, with `𝒞_a * 𝒞_b ⊆ 𝒞_{ab}`
(Definition 1.2 (1.1); axioms a) and c) of page 16). -/
@[montpellier "68, 16"]
structure ChainGrading (L : Type*) [Group L] (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] where
  /-- The family `𝒜_a`. -/
  fam : L → Set (Finset G)
  /-- `𝒜_a` is linearly ordered by inclusion. -/
  isChain : ∀ a, IsChain (· ⊆ ·) (fam a)
  /-- `𝒞_a * 𝒞_b ⊆ 𝒞_{ab}`. -/
  conv_mem : ∀ a b, ∀ f ∈ cone (fam a), ∀ g ∈ cone (fam b), conv f g ∈ cone (fam (a * b))

variable {L : Type*} [Group L]

/-- The alignment property: for all labels `a, b` some `t ∈ G` makes `𝒜_a ∪ t𝒜_b` a chain
(Definition 1.2 (1.1); the second axiom d) of page 16). -/
def ChainGrading.Aligned (𝒢 : ChainGrading L G) : Prop :=
  ∀ a b, ∃ t : G, IsChain (· ⊆ ·) (𝒢.fam a ∪ (fun B => B.image (t * ·)) '' 𝒢.fam b)

/-- A *core system*: an aligned chain grading with a homomorphism `ρ : G̃ → G` such that
`A = ρ(a)A⁻¹` for `A ∈ 𝒜_a` (Definition 1.2 (1.1); axiom b) of page 16). -/
@[montpellier "68, 16"]
structure CoreSystem (L : Type*) [Group L] (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    extends ChainGrading L G where
  /-- The homomorphism `ρ`. -/
  ρ : L →* G
  /-- `A = ρ(a) A⁻¹` for `A ∈ 𝒜_a`. -/
  reflect : ∀ a, ∀ A ∈ fam a, A = (A.image (·⁻¹)).image (ρ a * ·)
  /-- The alignment property. -/
  aligned : toChainGrading.Aligned

/-- *Cardinality complete*: `S = ⋃_a 𝒞_a` contains the indicator of a set of every positive
cardinality at most `|G|` (Definition 1.2 (1.1)). -/
@[montpellier "68, 20"]
def ChainGrading.CardComplete (𝒢 : ChainGrading L G) : Prop :=
  ∀ n, 1 ≤ n → n ≤ Fintype.card G → ∃ a, ∃ A : Finset G, A.card = n ∧ ind A ∈ cone (𝒢.fam a)

/-- *Exact two-torsion data* on a core system: `T(G) = {t | t² = e}` is a subgroup `T`,
`i : T(G) ≅ ker ρ`, and `𝒜_{i(t)a} = t𝒜_a` (the paper's (1.1); axiom d) of page 16). -/
structure CoreSystem.TwoTorsionData (𝒮 : CoreSystem L G) where
  /-- The subgroup `T(G)`. -/
  T : Subgroup G
  mem_T : ∀ t, t ∈ T ↔ t ^ 2 = 1
  /-- The isomorphism `i`. -/
  i : T ≃* 𝒮.ρ.ker
  covariance : ∀ (t : T) (a : L),
    𝒮.fam ((i t : L) * a) = (fun A => A.image ((t : G) * ·)) '' 𝒮.fam a

/-! ### The cone as an additive submonoid -/

/-- The cone, written with coefficients on all subsets (supported in `𝒜`). -/
def coneSub (𝒜 : Set (Finset G)) : AddSubmonoid (G → ℝ) where
  carrier := {f | ∃ c : Finset G → ℝ, (∀ A, 0 ≤ c A) ∧ (∀ A, c A ≠ 0 → A ∈ 𝒜) ∧
    f = ∑ A, c A • ind A}
  zero_mem' := ⟨0, fun _ => le_rfl, fun _ h => absurd rfl h, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c, hc, hc', rfl⟩ ⟨d, hd, hd', rfl⟩
    refine ⟨c + d, fun A => add_nonneg (hc A) (hd A), fun A h => ?_, ?_⟩
    · by_cases hA : c A = 0
      · exact hd' A (by simpa [hA] using h)
      · exact hc' A hA
    · simp [add_smul, Finset.sum_add_distrib]

omit [Group G] in
theorem cone_eq (𝒜 : Set (Finset G)) : cone 𝒜 = coneSub 𝒜 := by
  ext f
  constructor
  · rintro ⟨F, hF, c, hc, rfl⟩
    refine ⟨fun A => if A ∈ F then c A else 0, fun A => ?_, fun A h => ?_, ?_⟩
    · dsimp only; split_ifs with h
      · exact hc A h
      · exact le_rfl
    · by_cases hA : A ∈ F
      · exact hF hA
      · simp [hA] at h
    · simp [ite_smul, Finset.sum_ite_mem]
  · rintro ⟨c, hc, hc', rfl⟩
    refine ⟨Finset.univ.filter (fun A => c A ≠ 0), fun A hA => hc' A (by simpa using hA), c,
      fun A _ => hc A, ?_⟩
    refine (Finset.sum_filter_of_ne fun A _ h => ?_).symm
    intro h'; exact h (by simp [h'])

omit [Group G] [Fintype G] in
theorem zero_mem_cone {𝒜 : Set (Finset G)} : (0 : G → ℝ) ∈ cone 𝒜 :=
  ⟨∅, by simp, fun _ => 0, by simp, by simp⟩

omit [Group G] [Fintype G] in
theorem smul_mem_cone {𝒜 : Set (Finset G)} {t : ℝ} (ht : 0 ≤ t) {f : G → ℝ}
    (hf : f ∈ cone 𝒜) : t • f ∈ cone 𝒜 := by
  obtain ⟨F, hF, c, hc, rfl⟩ := hf
  exact ⟨F, hF, t • c, fun A hA => mul_nonneg ht (hc A hA), by
    rw [Finset.smul_sum]; simp only [Pi.smul_apply, smul_eq_mul, smul_smul]⟩

omit [Group G] [Fintype G] in
theorem add_mem_cone {𝒜 : Set (Finset G)} {f g : G → ℝ} (hf : f ∈ cone 𝒜) (hg : g ∈ cone 𝒜) :
    f + g ∈ cone 𝒜 := by
  obtain ⟨F, hF, c, hc, rfl⟩ := hf
  obtain ⟨F', hF', d, hd, rfl⟩ := hg
  refine ⟨F ∪ F', by simpa using Set.union_subset hF hF',
    fun A => (if A ∈ F then c A else 0) + (if A ∈ F' then d A else 0), fun A _ => ?_, ?_⟩
  · refine add_nonneg ?_ ?_ <;> split_ifs with h <;> first | exact le_rfl | exact hc A h |
      exact hd A h
  · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

omit [Group G] [Fintype G] in
theorem ind_mem_cone {𝒜 : Set (Finset G)} {A : Finset G} (hA : A ∈ 𝒜) : ind A ∈ cone 𝒜 :=
  ⟨{A}, by simpa using hA, fun _ => 1, by simp, by simp⟩

omit [Group G] [Fintype G] in
theorem sum_mem_cone {𝒜 : Set (Finset G)} {ι : Type*} (s : Finset ι) {f : ι → G → ℝ}
    (hf : ∀ i ∈ s, f i ∈ cone 𝒜) : ∑ i ∈ s, f i ∈ cone 𝒜 :=
  Finset.sum_induction f (· ∈ cone 𝒜) (fun _ _ => add_mem_cone) zero_mem_cone hf

/-- A chain grading is determined by the generator products: if the families are chains and
`𝟙_A * 𝟙_B ∈ 𝒞_{ab}` for `A ∈ 𝒜_a`, `B ∈ 𝒜_b`, then `𝒞_a * 𝒞_b ⊆ 𝒞_{ab}` (« Equivalently,
every product of two generating indicators lies in the indicated output cone »). -/
def ChainGrading.ofGenerators (fam : L → Set (Finset G)) (hchain : ∀ a, IsChain (· ⊆ ·) (fam a))
    (hgen : ∀ a b, ∀ A ∈ fam a, ∀ B ∈ fam b, conv (ind A) (ind B) ∈ cone (fam (a * b))) :
    ChainGrading L G where
  fam := fam
  isChain := hchain
  conv_mem a b f hf g hg := by
    rw [cone_eq] at hf hg
    obtain ⟨c, hc, hc', rfl⟩ := hf
    obtain ⟨d, hd, hd', rfl⟩ := hg
    rw [conv_sum_left]
    refine sum_mem_cone _ fun A _ => ?_
    rw [conv_sum_right]
    refine sum_mem_cone _ fun B _ => ?_
    rw [conv_smul_left, conv_smul_right, smul_smul]
    by_cases hA : c A = 0
    · simpa [hA] using zero_mem_cone
    by_cases hB : d B = 0
    · simpa [hB] using zero_mem_cone
    exact smul_mem_cone (mul_nonneg (hc A) (hd B)) (hgen a b A (hc' A hA) B (hd' B hB))

/-! ### Lemma 3.5 (2.1): levels in a chain cone -/

omit [Group G] [Fintype G] [DecidableEq G] in
theorem subset_of_card_le {𝒜 : Set (Finset G)} (h𝒜 : IsChain (· ⊆ ·) 𝒜) {A B : Finset G}
    (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) (hc : A.card ≤ B.card) : A ⊆ B := by
  by_cases hAB : A = B
  · exact hAB ▸ subset_rfl
  rcases h𝒜 hA hB hAB with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h hc).symm ▸ subset_rfl

omit [Group G] in
/-- **Lemma 3.5 (2.1).** Every nonempty positive superlevel set `{x | t ≤ f x}`, `t > 0`, of a
function `f ∈ 𝒞_a` belongs to `𝒜_a`. -/
@[montpellier "68, 18"]
theorem superlevel_mem {𝒜 : Set (Finset G)} (h𝒜 : IsChain (· ⊆ ·) 𝒜) {f : G → ℝ}
    (hf : f ∈ cone 𝒜) {t : ℝ} (ht : 0 < t) (hne : ∃ x, t ≤ f x) :
    Finset.univ.filter (fun x => t ≤ f x) ∈ 𝒜 := by
  rw [cone_eq] at hf
  obtain ⟨c, hc, hc', rfl⟩ := hf
  set F := Finset.univ.filter (fun A : Finset G => c A ≠ 0)
  have hF : ∀ A ∈ F, A ∈ 𝒜 := fun A hA => hc' A (by simpa [F] using hA)
  -- the value at `x` is the sum of the coefficients of the members containing `x`
  have hval : ∀ x, (∑ A, c A • ind A) x = ∑ A ∈ F.filter (x ∈ ·), c A := by
    intro x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine (Finset.sum_subset (fun A hA => ?_) fun A hA hA' => ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢; exact hA.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hA'
      by_contra h; exact hA' ⟨h, hA⟩
  set φ : Finset G → ℝ := fun A => ∑ B ∈ F.filter (A ⊆ ·), c B
  -- (1) `x ∈ A` gives `φ A ≤ f x`
  have h1 : ∀ x, ∀ A : Finset G, x ∈ A → φ A ≤ (∑ A, c A • ind A) x := by
    intro x A hx
    rw [hval]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun B hB => ?_) fun B _ _ => hc B
    simp only [Finset.mem_filter] at hB ⊢; exact ⟨hB.1, hB.2 hx⟩
  -- (2) a positive value is reached on a member `A ∋ x` with `f x ≤ φ A`
  have h2 : ∀ x, 0 < (∑ A, c A • ind A) x →
      ∃ A ∈ F, x ∈ A ∧ (∑ A, c A • ind A) x ≤ φ A := by
    intro x hx
    rw [hval] at hx
    have hne : (F.filter (x ∈ ·)).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hx
    obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image _ Finset.card hne
    simp only [Finset.mem_filter] at hA
    refine ⟨A, hA.1, hA.2, ?_⟩
    rw [hval]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun B hB => ?_) fun B _ _ => hc B
    simp only [Finset.mem_filter] at hB ⊢
    exact ⟨hB.1, subset_of_card_le h𝒜 (hF A hA.1) (hF B hB.1) (hmin B (by simpa using hB))⟩
  -- (3) the superlevel set is the largest member with `t ≤ φ`
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨A₀, hA₀, hxA₀, hle₀⟩ := h2 x₀ (lt_of_lt_of_le ht hx₀)
  set F' := F.filter (fun A => t ≤ φ A)
  have hne' : F'.Nonempty := ⟨A₀, by simp [F', hA₀, hx₀.trans hle₀]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image _ Finset.card hne'
  simp only [Finset.mem_filter, F'] at hM
  convert hF M hM.1 using 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    obtain ⟨A, hA, hxA, hle⟩ := h2 x (lt_of_lt_of_le ht hx)
    have hAM : A ⊆ M := subset_of_card_le h𝒜 (hF A hA) (hF M hM.1)
      (hmax A (by simp [F', hA, hx.trans hle]))
    exact hAM hxA
  · intro hx; exact hM.2.trans (h1 x M hx)

/-! ### Cosets of a subgroup and their products -/

variable (K : Subgroup G) [DecidablePred (· ∈ K)]

/-- The left coset `gK`, as a finite set. -/
def coset (g : G) : Finset G := Finset.univ.filter (fun x => g⁻¹ * x ∈ K)

/-- The complement `G ∖ gK`. -/
def cosetCompl (g : G) : Finset G := Finset.univ.filter (fun x => g⁻¹ * x ∉ K)

/-- `J = 𝟙_G`. -/
def J : G → ℝ := fun _ => 1

variable {K}

omit [DecidableEq G] in
@[simp] theorem mem_coset {g x : G} : x ∈ coset K g ↔ g⁻¹ * x ∈ K := by simp [coset]

omit [DecidableEq G] in
@[simp] theorem mem_cosetCompl {g x : G} : x ∈ cosetCompl K g ↔ g⁻¹ * x ∉ K := by
  simp [cosetCompl]

omit [Group G] in
theorem ind_univ : ind (Finset.univ : Finset G) = J := by ext; simp [ind, J]

theorem ind_cosetCompl (g : G) : ind (cosetCompl K g) = J - ind (coset K g) := by
  ext x; by_cases h : g⁻¹ * x ∈ K <;> simp [ind, J, h]

omit [DecidableEq G] in
theorem coset_eq_of {g h : G} (hgh : g⁻¹ * h ∈ K) : coset K g = coset K h := by
  ext x
  simp only [mem_coset]
  constructor
  · intro hx
    have := K.mul_mem (K.inv_mem hgh) hx
    convert this using 1; group
  · intro hx
    have := K.mul_mem hgh hx
    convert this using 1; group

omit [DecidableEq G] in
theorem cosetCompl_eq_of {g h : G} (hgh : g⁻¹ * h ∈ K) : cosetCompl K g = cosetCompl K h := by
  have := coset_eq_of hgh
  ext x
  have hx := congrArg (x ∈ ·) this
  simp only [mem_coset, eq_iff_iff] at hx
  simp [hx]

omit [DecidableEq G] in
theorem mem_of_coset_eq {g h : G} (hgh : coset K g = coset K h) : g⁻¹ * h ∈ K := by
  have : h ∈ coset K g := hgh ▸ (by simp : h ∈ coset K h)
  simpa using this

omit [DecidableEq G] in
theorem mem_of_cosetCompl_eq {g h : G} (hgh : cosetCompl K g = cosetCompl K h) :
    g⁻¹ * h ∈ K := by
  have : h ∉ cosetCompl K g := hgh ▸ (by simp : h ∉ cosetCompl K h)
  simpa using this

theorem sum_ind_coset (g : G) : ∑ y, ind (coset K g) y = Nat.card K := by
  have : ∀ y, ind (coset K g) y = ind (coset K 1) (g⁻¹ * y) := fun y => by simp [ind]
  simp_rw [this]
  rw [Fintype.sum_equiv (Equiv.mulLeft g⁻¹) (fun x => ind (coset K 1) (g⁻¹ * x)) _
    (fun _ => rfl)]
  simp only [ind, Finset.sum_boole, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  simp [coset]

theorem sum_ind_coset_inv_mul (h x : G) :
    ∑ y, ind (coset K h) (y⁻¹ * x) = Nat.card K := by
  rw [← sum_ind_coset h]
  refine Fintype.sum_equiv ⟨fun y => y⁻¹ * x, fun z => x * z⁻¹, fun y => by simp,
    fun z => by simp⟩ _ _ (fun _ => rfl)

omit [DecidableEq G] in
theorem card_coset (g : G) : (coset K g).card = Nat.card K := by
  classical
  have := sum_ind_coset (K := K) g
  simp only [ind, Finset.sum_boole] at this
  rw [coset]; simpa using this

omit [DecidableEq G] in
theorem card_cosetCompl (g : G) :
    (cosetCompl K g).card = Fintype.card G - Nat.card K := by
  classical
  rw [← card_coset g, coset, cosetCompl, Finset.filter_not, Finset.card_sdiff_of_subset
    (Finset.filter_subset _ _), Finset.card_univ]

omit [DecidableEq G] in
/-- `J * J = N J`. -/
theorem conv_J_J : conv (J : G → ℝ) J = (Fintype.card G : ℝ) • J := by
  ext x; simp [conv, J]

/-- `J * U = s J`. -/
theorem conv_J_coset (h : G) : conv J (ind (coset K h)) = (Nat.card K : ℝ) • J := by
  ext x; simp only [conv, J, one_mul, Pi.smul_apply, smul_eq_mul, mul_one]
  exact sum_ind_coset_inv_mul h x

/-- `U * J = s J`. -/
theorem conv_coset_J (g : G) : conv (ind (coset K g)) J = (Nat.card K : ℝ) • J := by
  ext x; simp only [conv, J, mul_one, Pi.smul_apply, smul_eq_mul]
  exact sum_ind_coset g

/-- `𝟙_{gK} * 𝟙_{hK} = s 𝟙_{ghK}` when `h` normalises `K` (the paper's (2.1)). -/
theorem conv_coset_coset (g : G) {h : G} (hh : h ∈ Subgroup.normalizer (K : Set G)) :
    conv (ind (coset K g)) (ind (coset K h)) = (Nat.card K : ℝ) • ind (coset K (g * h)) := by
  ext x
  simp only [conv, Pi.smul_apply, smul_eq_mul]
  have key : ∀ y, ind (coset K g) y * ind (coset K h) (y⁻¹ * x) =
      ind (coset K g) y * ind (coset K (g * h)) x := by
    intro y
    by_cases hy : g⁻¹ * y ∈ K
    · congr 1
      simp only [ind, mem_coset]
      congr 1
      apply propext
      have hm : h⁻¹ * (y⁻¹ * g) * h ∈ K :=
        (Subgroup.mem_normalizer_iff''.mp hh _).mp (by simpa using K.inv_mem hy)
      constructor
      · intro hx
        have := K.mul_mem (K.inv_mem hm) hx
        convert this using 1; group
      · intro hx
        have := K.mul_mem hm hx
        convert this using 1; group
    · simp [ind, hy]
  simp_rw [key, ← Finset.sum_mul, sum_ind_coset]

theorem conv_coset_cosetCompl (g : G) {h : G} (hh : h ∈ Subgroup.normalizer (K : Set G)) :
    conv (ind (coset K g)) (ind (cosetCompl K h)) =
      (Nat.card K : ℝ) • ind (cosetCompl K (g * h)) := by
  rw [ind_cosetCompl, conv_sub_right, conv_coset_J, conv_coset_coset g hh, ind_cosetCompl,
    smul_sub]

theorem conv_cosetCompl_coset (g : G) {h : G} (hh : h ∈ Subgroup.normalizer (K : Set G)) :
    conv (ind (cosetCompl K g)) (ind (coset K h)) =
      (Nat.card K : ℝ) • ind (cosetCompl K (g * h)) := by
  rw [ind_cosetCompl, conv_sub_left, conv_J_coset, conv_coset_coset g hh, ind_cosetCompl,
    smul_sub]

theorem conv_cosetCompl_cosetCompl (g : G) {h : G} (hh : h ∈ Subgroup.normalizer (K : Set G)) :
    conv (ind (cosetCompl K g)) (ind (cosetCompl K h)) =
      ((Fintype.card G : ℝ) - 2 * Nat.card K) • J + (Nat.card K : ℝ) • ind (coset K (g * h)) := by
  rw [ind_cosetCompl, ind_cosetCompl, conv_sub_left, conv_sub_right, conv_sub_right, conv_J_J,
    conv_J_coset, conv_coset_J, conv_coset_coset g hh]
  ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

omit [DecidableEq G] [DecidablePred (· ∈ K)] in
theorem card_le_of_ne_top (hK : K ≠ ⊤) : 2 * Nat.card K ≤ Fintype.card G := by
  have h := K.card_mul_index
  rw [Nat.card_eq_fintype_card (α := G)] at h
  have h1 : K.index ≠ 1 := fun h => hK (Subgroup.index_eq_one.mp h)
  have h0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  calc 2 * Nat.card K ≤ K.index * Nat.card K := Nat.mul_le_mul_right _ (by omega)
    _ = Fintype.card G := by rw [mul_comm]; exact h

omit [Fintype G] [DecidableEq G] [DecidablePred (· ∈ K)] in
theorem exists_not_mem (hK : K ≠ ⊤) : ∃ w, w ∉ K := by
  by_contra h; push Not at h; exact hK (eq_top_iff.mpr fun x _ => h x)

/-! ### Powers of the coset complement (the paper's (2.2)–(2.3)) -/

/-- The convolution powers `f^{*n}`, `n ≥ 1`, indexed by `n + 1`. -/
def convPow (f : G → ℝ) : ℕ → G → ℝ
  | 0 => f
  | n + 1 => conv (convPow f n) f

theorem convPow_mem (𝒢 : ChainGrading L G) {a : L} {f : G → ℝ} (hf : f ∈ cone (𝒢.fam a))
    (n : ℕ) : convPow f n ∈ cone (𝒢.fam (a ^ (n + 1))) := by
  induction n with
  | zero => simpa [convPow] using hf
  | succ n ih => rw [pow_succ]; exact 𝒢.conv_mem _ _ _ ih _ hf

omit [DecidableEq G] in
theorem convPow_nonneg {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : G) :
    0 ≤ convPow f n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact conv_nonneg ih hf x

/-- The paper's (2.2): `f^{*n} = a_n J + (−1)ⁿ s^{n−1} 𝟙_{vⁿK}` for `f = 𝟙_{G ∖ vK}`. -/
theorem convPow_cosetCompl {v : G} (hv : v ∈ Subgroup.normalizer (K : Set G)) (n : ℕ) :
    ∃ α : ℝ, convPow (ind (cosetCompl K v)) n =
      α • J + ((-1) ^ (n + 1) * (Nat.card K : ℝ) ^ n) • ind (coset K (v ^ (n + 1))) := by
  induction n with
  | zero => exact ⟨1, by simp [convPow, ind_cosetCompl, sub_eq_add_neg]⟩
  | succ n ih =>
    obtain ⟨α, hα⟩ := ih
    refine ⟨(Fintype.card G - Nat.card K) * α + (-1) ^ (n + 1) * (Nat.card K : ℝ) ^ (n + 1),
      ?_⟩
    rw [convPow, hα, ind_cosetCompl, conv_add_left, conv_sub_right, conv_sub_right]
    simp only [conv_smul_left, conv_J_J, conv_J_coset, conv_coset_J, conv_coset_coset _ hv,
      ← pow_succ]
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, J]
    ring

/-- The highest superlevel set of `f^{*n}`: `vⁿK` for `n` even, `G ∖ vⁿK` for `n` odd (the
paper's (2.3)); it lies in `𝒜_{aⁿ}`. -/
theorem top_level_mem (𝒢 : ChainGrading L G) (hK : K ≠ ⊤) {v : G}
    (hv : v ∈ Subgroup.normalizer (K : Set G)) {a : L}
    (hf : ind (cosetCompl K v) ∈ cone (𝒢.fam a)) (n : ℕ) :
    (Even (n + 1) → coset K (v ^ (n + 1)) ∈ 𝒢.fam (a ^ (n + 1))) ∧
      (Odd (n + 1) → cosetCompl K (v ^ (n + 1)) ∈ 𝒢.fam (a ^ (n + 1))) := by
  obtain ⟨α, hα⟩ := convPow_cosetCompl hv n
  set β : ℝ := (-1) ^ (n + 1) * (Nat.card K : ℝ) ^ n
  have hs : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
  have hmem := convPow_mem 𝒢 hf n
  have hnn := convPow_nonneg (ind_nonneg (cosetCompl K v)) n
  have hval : ∀ x, convPow (ind (cosetCompl K v)) n x =
      α + if (v ^ (n + 1))⁻¹ * x ∈ K then β else 0 := by
    intro x; rw [hα]; simp [J, ind]
  obtain ⟨w, hw⟩ := exists_not_mem hK
  -- values on and off the coset
  have hon : 0 ≤ α + β := by
    have := hnn (v ^ (n + 1)); rw [hval] at this; simpa using this
  have hoff : 0 ≤ α := by
    have := hnn (v ^ (n + 1) * w); rw [hval] at this; simpa [hw] using this
  constructor
  · intro he
    have hβ : 0 < β := by
      simp only [β, he.neg_one_pow, one_mul]; positivity
    have := superlevel_mem (𝒢.isChain _) hmem (t := α + β) (by linarith)
      ⟨v ^ (n + 1), by rw [hval]; simp⟩
    convert this using 1
    ext x
    simp only [mem_coset, Finset.mem_filter, Finset.mem_univ, true_and, hval]
    split_ifs with h
    · simp [h]
    · simp only [h, false_iff, add_zero, not_le]; linarith
  · intro ho
    have hβ : β < 0 := by
      simp only [β, ho.neg_one_pow, neg_one_mul, neg_neg_iff_pos]; positivity
    have := superlevel_mem (𝒢.isChain _) hmem (t := α) (by linarith)
      ⟨v ^ (n + 1) * w, by rw [hval]; simp [hw]⟩
    convert this using 1
    ext x
    simp only [mem_cosetCompl, Finset.mem_filter, Finset.mem_univ, true_and, hval]
    split_ifs with h
    · simp only [h, not_true_eq_false, false_iff, not_le]; linarith
    · simp [h]

/-! ### Theorem A (i): the parity condition is necessary -/

/-- **Theorem A (i)**, in the form proved: if `𝟙_{G ∖ vK} ∈ 𝒞_a` and `aʳ = e`, then `vʳ ∈ K`
when `r` is even, and `v²ʳ ∈ K`, `vʳ ∉ K` when `r` is odd. Neither reflection nor alignment is
used. (Versions 3–4 assume that `a` has order `r`; version 5 assumes `aʳ = e`, as here.) -/
@[montpellier "68, 16"]
theorem parity_of_mem_cone (𝒢 : ChainGrading L G) (hK : K ≠ ⊤) {v : G}
    (hv : v ∈ Subgroup.normalizer (K : Set G)) {a : L}
    (hf : ind (cosetCompl K v) ∈ cone (𝒢.fam a)) {r : ℕ} (hr : a ^ r = 1) :
    (Even r → v ^ r ∈ K) ∧ (Odd r → v ^ (2 * r) ∈ K ∧ v ^ r ∉ K) := by
  have ha1 : a ^ (r + 1) = a := by rw [pow_succ, hr, one_mul]
  have ha2 : a ^ (2 * r + 1) = a := by rw [pow_succ, pow_mul', hr, one_pow, one_mul]
  have h1 : cosetCompl K v ∈ 𝒢.fam a := by
    simpa using (top_level_mem 𝒢 hK hv hf 0).2 (by decide)
  -- two complements of cosets in the same chain are equal
  have hcompl : ∀ e, cosetCompl K (v ^ e) ∈ 𝒢.fam a → v⁻¹ * v ^ e ∈ K := by
    intro e he
    apply mem_of_cosetCompl_eq
    have hc : (cosetCompl K v).card = (cosetCompl K (v ^ e)).card := by
      rw [card_cosetCompl, card_cosetCompl]
    exact Finset.Subset.antisymm (subset_of_card_le (𝒢.isChain a) h1 he hc.le)
      (subset_of_card_le (𝒢.isChain a) he h1 hc.ge)
  have hshift : ∀ e, v⁻¹ * v ^ (e + 1) = v ^ e := fun e => by rw [pow_succ', inv_mul_cancel_left]
  constructor
  · intro he
    have := (top_level_mem 𝒢 hK hv hf r).2 (he.add_one)
    rw [ha1] at this
    simpa [hshift] using hcompl _ this
  · intro ho
    refine ⟨?_, fun hvr => ?_⟩
    · have := (top_level_mem 𝒢 hK hv hf (2 * r)).2 (by simp)
      rw [ha2] at this
      simpa [hshift] using hcompl _ this
    · have := (top_level_mem 𝒢 hK hv hf r).1 ho.add_one
      rw [ha1] at this
      have heq : coset K (v ^ (r + 1)) = coset K v := by
        refine coset_eq_of ?_
        rw [pow_succ', mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact K.inv_mem hvr
      rw [heq] at this
      obtain ⟨w, hw⟩ := exists_not_mem hK
      rcases (𝒢.isChain a).total this h1 with h | h
      · exact absurd (h (by simp : v ∈ coset K v)) (by simp)
      · exact absurd (h (by simpa using hw : v * w ∈ cosetCompl K v)) (by simpa using hw)

/-! ### Signed cosets: the generic construction -/

/-- The parity condition (2) of Theorem A, stated on `v` (see `parity_iff_quotient` for the
paper's form in `N_G(K)/K`). -/
def Parity (K : Subgroup G) (v : G) (r : ℕ) : Prop :=
  (Even r → v ^ r ∈ K) ∧ (Odd r → v ^ (2 * r) ∈ K ∧ v ^ r ∉ K)

variable (K) in
/-- `gK` (sign `false`) or `G ∖ gK` (sign `true`). -/
def signed (p : G × Bool) : Finset G := if p.2 then cosetCompl K p.1 else coset K p.1

variable (K) in
/-- The family `{G} ∪ {signed cosets of Φ(a)}`. -/
def famOf (Φ : L → Set (G × Bool)) (a : L) : Set (Finset G) := insert Finset.univ (signed K '' Φ a)

theorem conv_J_cosetCompl (h : G) :
    conv J (ind (cosetCompl K h)) = ((Fintype.card G : ℝ) - Nat.card K) • J := by
  rw [ind_cosetCompl, conv_sub_right, conv_J_J, conv_J_coset, sub_smul]

theorem conv_cosetCompl_J (g : G) :
    conv (ind (cosetCompl K g)) J = ((Fintype.card G : ℝ) - Nat.card K) • J := by
  rw [ind_cosetCompl, conv_sub_left, conv_J_J, conv_coset_J, sub_smul]

theorem conv_J_signed (p : G × Bool) (hK : K ≠ ⊤) :
    ∃ c : ℝ, 0 ≤ c ∧ conv J (ind (signed K p)) = c • J ∧ conv (ind (signed K p)) J = c • J := by
  have h2 : (2 * Nat.card K : ℝ) ≤ Fintype.card G := by exact_mod_cast card_le_of_ne_top hK
  rcases p with ⟨g, _ | _⟩
  · exact ⟨_, by positivity, conv_J_coset g, conv_coset_J g⟩
  · exact ⟨_, by linarith [(Nat.cast_nonneg (Nat.card K) : (0 : ℝ) ≤ _)],
      conv_J_cosetCompl g, conv_cosetCompl_J g⟩

omit [DecidableEq G] in
theorem signed_eq_of {g h : G} (σ : Bool) (hgh : g⁻¹ * h ∈ K) :
    signed K (g, σ) = signed K (h, σ) := by
  cases σ
  · exact coset_eq_of hgh
  · exact cosetCompl_eq_of hgh

/-- The generator products of signed cosets (the paper's (2.5)). -/
theorem conv_signed_mem {𝒜 : Set (Finset G)} (hK : K ≠ ⊤) (huniv : Finset.univ ∈ 𝒜)
    (g : G) {h : G} (hh : h ∈ Subgroup.normalizer (K : Set G)) (σ τ : Bool)
    (hmem : signed K (g * h, xor σ τ) ∈ 𝒜) :
    conv (ind (signed K (g, σ))) (ind (signed K (h, τ))) ∈ cone 𝒜 := by
  have hJ : J ∈ cone 𝒜 := ind_univ (G := G) ▸ ind_mem_cone huniv
  have hs : (0 : ℝ) ≤ Nat.card K := by positivity
  have h2 : (2 * Nat.card K : ℝ) ≤ Fintype.card G := by exact_mod_cast card_le_of_ne_top hK
  cases σ <;> cases τ <;> simp only [signed, Bool.false_eq_true, ↓reduceIte, Bool.xor_false,
    Bool.xor_true, Bool.not_false, Bool.not_true] at hmem ⊢
  · rw [conv_coset_coset g hh]; exact smul_mem_cone hs (ind_mem_cone hmem)
  · rw [conv_coset_cosetCompl g hh]; exact smul_mem_cone hs (ind_mem_cone hmem)
  · rw [conv_cosetCompl_coset g hh]; exact smul_mem_cone hs (ind_mem_cone hmem)
  · rw [conv_cosetCompl_cosetCompl g hh]
    exact add_mem_cone (smul_mem_cone (by linarith) hJ) (smul_mem_cone hs (ind_mem_cone hmem))

theorem conv_famOf_mem (hK : K ≠ ⊤) (Φ : L → Set (G × Bool))
    (hN : ∀ a, ∀ p ∈ Φ a, p.1 ∈ Subgroup.normalizer (K : Set G))
    (hmul : ∀ a b, ∀ p ∈ Φ a, ∀ p' ∈ Φ b, ∃ p'' ∈ Φ (a * b),
      (p.1 * p'.1)⁻¹ * p''.1 ∈ K ∧ p''.2 = xor p.2 p'.2) (a b : L) :
    ∀ A ∈ famOf K Φ a, ∀ B ∈ famOf K Φ b, conv (ind A) (ind B) ∈ cone (famOf K Φ (a * b)) := by
  have huniv : Finset.univ ∈ famOf K Φ (a * b) := Set.mem_insert _ _
  have hJ : J ∈ cone (famOf K Φ (a * b)) := ind_univ (G := G) ▸ ind_mem_cone huniv
  rintro A (rfl | ⟨p, hp, rfl⟩) B (rfl | ⟨p', hp', rfl⟩)
  · rw [ind_univ, conv_J_J]; exact smul_mem_cone (by positivity) hJ
  · obtain ⟨c, hc, h1, -⟩ := conv_J_signed p' hK
    rw [ind_univ, h1]; exact smul_mem_cone hc hJ
  · obtain ⟨c, hc, -, h2⟩ := conv_J_signed p hK
    rw [ind_univ, h2]; exact smul_mem_cone hc hJ
  · obtain ⟨p'', hp'', hk, hσ⟩ := hmul a b p hp p' hp'
    refine conv_signed_mem hK huniv p.1 (hN b p' hp') p.2 p'.2 ?_
    rw [signed_eq_of _ hk, ← hσ]
    exact Set.mem_insert_of_mem _ ⟨p'', hp'', rfl⟩

omit [DecidableEq G] in
theorem isChain_famOf {Φ : Set (G × Bool)} (h : IsChain (· ⊆ ·) (signed K '' Φ)) :
    IsChain (· ⊆ ·) (insert Finset.univ (signed K '' Φ)) :=
  h.insert fun _ _ _ => Or.inr (Finset.subset_univ _)

/-- The chain grading built from signed cosets. -/
def gradingOf (hK : K ≠ ⊤) (Φ : L → Set (G × Bool))
    (hN : ∀ a, ∀ p ∈ Φ a, p.1 ∈ Subgroup.normalizer (K : Set G))
    (hmul : ∀ a b, ∀ p ∈ Φ a, ∀ p' ∈ Φ b, ∃ p'' ∈ Φ (a * b),
      (p.1 * p'.1)⁻¹ * p''.1 ∈ K ∧ p''.2 = xor p.2 p'.2)
    (hchain : ∀ a, IsChain (· ⊆ ·) (signed K '' Φ a)) : ChainGrading L G :=
  ChainGrading.ofGenerators (famOf K Φ) (fun a => isChain_famOf (hchain a))
    (conv_famOf_mem hK Φ hN hmul)

/-! ### Translations and reflections of cosets -/

theorem image_coset (t g : G) : (coset K g).image (t * ·) = coset K (t * g) := by
  ext x
  simp only [Finset.mem_image, mem_coset]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
  · intro hx; exact ⟨t⁻¹ * x, by simpa [mul_assoc] using hx, by simp⟩

theorem image_cosetCompl (t g : G) :
    (cosetCompl K g).image (t * ·) = cosetCompl K (t * g) := by
  ext x
  simp only [Finset.mem_image, mem_cosetCompl]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
  · intro hx; exact ⟨t⁻¹ * x, by simpa [mul_assoc] using hx, by simp⟩

omit [Fintype G] in
theorem image_univ_mul [Fintype G] (t : G) : (Finset.univ : Finset G).image (t * ·) = univ := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  exact ⟨t⁻¹ * x, by simp⟩

theorem image_signed (t : G) (p : G × Bool) :
    (signed K p).image (t * ·) = signed K (t * p.1, p.2) := by
  rcases p with ⟨g, _ | _⟩
  · exact image_coset t g
  · exact image_cosetCompl t g

theorem image_famOf (t : G) (Φ : Set (G × Bool)) :
    (fun B => B.image (t * ·)) '' insert Finset.univ (signed K '' Φ) =
      insert Finset.univ (signed K '' ((fun p => (t * p.1, p.2)) '' Φ)) := by
  rw [Set.image_insert_eq, image_univ_mul, Set.image_image, Set.image_image]
  simp_rw [image_signed]

omit [DecidableEq G] in
theorem isChain_union_famOf {Φ Ψ : Set (G × Bool)}
    (h : IsChain (· ⊆ ·) (signed K '' (Φ ∪ Ψ))) :
    IsChain (· ⊆ ·) (insert Finset.univ (signed K '' Φ) ∪ insert Finset.univ (signed K '' Ψ)) := by
  have : insert Finset.univ (signed K '' Φ) ∪ insert Finset.univ (signed K '' Ψ) =
      insert Finset.univ (signed K '' (Φ ∪ Ψ)) := by
    rw [Set.image_union, Set.insert_union, Set.union_insert, Set.insert_idem]
  rw [this]; exact isChain_famOf h

omit [Group L] in
/-- Alignment from the signed cosets: `𝒜_i ∪ t𝒜_j` is a chain when the signed cosets of
`Φ(i)` and of `tΦ(j)` together form one. -/
theorem chain_translate (Φ : L → Set (G × Bool)) (i j : L) (t : G)
    (h : IsChain (· ⊆ ·) (signed K '' (Φ i ∪ (fun p => (t * p.1, p.2)) '' Φ j))) :
    IsChain (· ⊆ ·) (famOf K Φ i ∪ (fun B => B.image (t * ·)) '' famOf K Φ j) := by
  change IsChain _ (insert Finset.univ (signed K '' Φ i) ∪
    (fun B => B.image (t * ·)) '' insert Finset.univ (signed K '' Φ j))
  rw [image_famOf]; exact isChain_union_famOf h

omit [DecidableEq G] in
theorem coset_subset_cosetCompl {g h : G} (hgh : g⁻¹ * h ∉ K) : coset K g ⊆ cosetCompl K h := by
  intro x hx
  simp only [mem_coset, mem_cosetCompl] at hx ⊢
  intro hx'
  apply hgh
  convert K.mul_mem hx (K.inv_mem hx') using 1
  group

omit [DecidableEq G] in
/-- A coset and the complement of a different coset are comparable. -/
theorem signed_comparable {g h : G} (hgh : g⁻¹ * h ∉ K) {σ τ : Bool} (hστ : σ ≠ τ) :
    signed K (g, σ) ⊆ signed K (h, τ) ∨ signed K (h, τ) ⊆ signed K (g, σ) := by
  cases σ <;> cases τ <;> simp only [ne_eq, not_true_eq_false] at hστ
  · exact Or.inl (coset_subset_cosetCompl hgh)
  · refine Or.inr (coset_subset_cosetCompl ?_)
    intro h'; exact hgh (by simpa using K.inv_mem h')

omit [Fintype G] [DecidableEq G] in
theorem mem_reflect [DecidableEq G] (A : Finset G) (k x : G) :
    x ∈ (A.image (·⁻¹)).image (k * ·) ↔ x⁻¹ * k ∈ A := by
  simp only [Finset.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro hx; exact ⟨x⁻¹ * k, hx, by group⟩

/-- `gK = k(gK)⁻¹` when `g` normalises `K` and `k ∈ g²K`; likewise for `G ∖ gK`. -/
theorem reflect_signed {g k : G} (hg : g ∈ Subgroup.normalizer (K : Set G))
    (hk : (g * g)⁻¹ * k ∈ K) (σ : Bool) :
    signed K (g, σ) = ((signed K (g, σ)).image (·⁻¹)).image (k * ·) := by
  have key : ∀ x, g⁻¹ * (x⁻¹ * k) ∈ K ↔ g⁻¹ * x ∈ K := by
    intro x
    have he : g⁻¹ * (x⁻¹ * k) = (g⁻¹ * (x⁻¹ * g) * g) * ((g * g)⁻¹ * k) := by group
    rw [he, Subgroup.mul_mem_cancel_right _ hk, ← Subgroup.mem_normalizer_iff''.mp hg,
      ← K.inv_mem_iff]
    simp
  ext x
  rw [mem_reflect]
  cases σ <;> simp [signed, key]

theorem reflect_univ (k : G) :
    (Finset.univ : Finset G) = ((Finset.univ : Finset G).image (·⁻¹)).image (k * ·) := by
  ext x; rw [mem_reflect]; simp

/-! ### Powers of `v` -/

omit [Fintype G] [DecidableEq G] [DecidablePred (· ∈ K)] in
theorem pow_rel {v : G} {d : ℕ} (hd : v ^ d ∈ K) {e e' : ℕ} (h : e % d = e' % d) :
    (v ^ e)⁻¹ * v ^ e' ∈ K := by
  have he : (v ^ e)⁻¹ * v ^ e' = ((v ^ d) ^ (e / d))⁻¹ * (v ^ d) ^ (e' / d) := by
    conv_lhs => rw [← Nat.mod_add_div e d, ← Nat.mod_add_div e' d, h, pow_add, pow_add,
      pow_mul, pow_mul]
    group
  rw [he]; exact K.mul_mem (K.inv_mem (K.pow_mem hd _)) (K.pow_mem hd _)

omit [Fintype G] [DecidableEq G] [DecidablePred (· ∈ K)] in
theorem pow_mem_normalizer {v : G} (hv : v ∈ Subgroup.normalizer (K : Set G)) (n : ℕ) :
    v ^ n ∈ Subgroup.normalizer (K : Set G) := Subgroup.pow_mem _ hv n

omit [Fintype G] [DecidableEq G] [DecidablePred (· ∈ K)] in
/-- `h ∈ v²K` gives `hⁿ ∈ v²ⁿK`. -/
theorem pow_lift {v h : G} (hv : v ∈ Subgroup.normalizer (K : Set G)) (hh : (v ^ 2)⁻¹ * h ∈ K)
    (n : ℕ) : (v ^ (2 * n))⁻¹ * h ^ n ∈ K := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (v ^ (2 * (n + 1)))⁻¹ * h ^ (n + 1) =
        ((v ^ 2)⁻¹ * ((v ^ (2 * n))⁻¹ * h ^ n) * v ^ 2) * ((v ^ 2)⁻¹ * h) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, pow_succ]; group
    rw [he]
    exact K.mul_mem ((Subgroup.mem_normalizer_iff''.mp (pow_mem_normalizer hv 2) _).mp ih) hh

/-! ### Theorem A (ii): the constructions -/

open Multiplicative

/-- The even construction (2.4): `𝒜_j = {T_j, G}`, `T_j = vʲK` or `G ∖ vʲK` by the parity
of `j`. -/
def ΦEven (v : G) (r : ℕ) (j : Multiplicative (ZMod r)) : Set (G × Bool) :=
  {(v ^ (toAdd j).val, Nat.bodd (toAdd j).val)}

/-- The odd construction (2.6): `𝒜_j = {E_j, G ∖ O_j, G}`, `E_j = v^{(r+1)j}K`,
`O_j = v^{(r+1)j+r}K`. -/
def ΦOdd (v : G) (r : ℕ) (j : Multiplicative (ZMod r)) : Set (G × Bool) :=
  {(v ^ ((r + 1) * (toAdd j).val), false), (v ^ ((r + 1) * (toAdd j).val + r), true)}

theorem bodd_mod_of_even {r : ℕ} (hr : Even r) (x : ℕ) : Nat.bodd (x % r) = Nat.bodd x := by
  have h2 : x % r % 2 = x % 2 := Nat.mod_mod_of_dvd x (even_iff_two_dvd.mp hr)
  have h3 := Nat.mod_two_of_bodd (x % r)
  have h4 := Nat.mod_two_of_bodd x
  cases h5 : Nat.bodd (x % r) <;> cases h6 : Nat.bodd x <;> simp_all

theorem odd_key {r : ℕ} (hr : Odd r) (x : ℕ) :
    (r + 1) * x % (2 * r) = (r + 1) * (x % r) % (2 * r) := by
  obtain ⟨m, rfl⟩ := hr
  conv_lhs => rw [← Nat.mod_add_div x (2 * m + 1)]
  rw [show (2 * m + 1 + 1) * (x % (2 * m + 1) + (2 * m + 1) * (x / (2 * m + 1))) =
    (2 * m + 1 + 1) * (x % (2 * m + 1)) + 2 * (2 * m + 1) * ((m + 1) * (x / (2 * m + 1))) by ring,
    Nat.add_mul_mod_self_left]

omit [Fintype G] [DecidableEq G] [DecidablePred (· ∈ K)] in
theorem even_mul_ΦEven {v : G} {r : ℕ} [NeZero r] (hr : Even r) (hvr : v ^ r ∈ K)
    (a b : Multiplicative (ZMod r)) :
    ∀ p ∈ ΦEven v r a, ∀ p' ∈ ΦEven v r b, ∃ p'' ∈ ΦEven v r (a * b),
      (p.1 * p'.1)⁻¹ * p''.1 ∈ K ∧ p''.2 = xor p.2 p'.2 := by
  rintro p rfl p' rfl
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [← pow_add, toAdd_mul, ZMod.val_add]; exact pow_rel hvr (Nat.mod_mod _ _).symm
  · rw [toAdd_mul, ZMod.val_add, bodd_mod_of_even hr, Nat.bodd_add]

omit [Fintype G] [DecidableEq G] [DecidablePred (· ∈ K)] in
theorem odd_mul_ΦOdd {v : G} {r : ℕ} [NeZero r] (hr : Odd r) (hv2 : v ^ (2 * r) ∈ K)
    (a b : Multiplicative (ZMod r)) :
    ∀ p ∈ ΦOdd v r a, ∀ p' ∈ ΦOdd v r b, ∃ p'' ∈ ΦOdd v r (a * b),
      (p.1 * p'.1)⁻¹ * p''.1 ∈ K ∧ p''.2 = xor p.2 p'.2 := by
  have hk := odd_key hr ((toAdd a).val + (toAdd b).val)
  set x := (toAdd a).val
  set y := (toAdd b).val
  have hc : (toAdd (a * b)).val = (x + y) % r := by rw [toAdd_mul, ZMod.val_add]
  rintro p (rfl | rfl) p' (rfl | rfl)
  · refine ⟨_, Or.inl rfl, ?_, rfl⟩
    rw [← pow_add, hc]; apply pow_rel hv2; rw [← mul_add]; exact hk
  · refine ⟨_, Or.inr rfl, ?_, rfl⟩
    rw [← pow_add, hc]; apply pow_rel hv2
    rw [← add_assoc, ← mul_add]; exact Nat.ModEq.add_right r hk
  · refine ⟨_, Or.inr rfl, ?_, rfl⟩
    rw [← pow_add, hc]; apply pow_rel hv2
    rw [add_right_comm, ← mul_add]; exact Nat.ModEq.add_right r hk
  · refine ⟨_, Or.inl rfl, ?_, rfl⟩
    rw [← pow_add, hc]; apply pow_rel hv2
    rw [show (r + 1) * x + r + ((r + 1) * y + r) = (r + 1) * (x + y) + 2 * r * 1 by ring,
      Nat.add_mul_mod_self_left]
    exact hk

omit [DecidableEq G] in
theorem chain_ΦEven (v : G) (r : ℕ) (j : Multiplicative (ZMod r)) :
    IsChain (· ⊆ ·) (signed K '' ΦEven v r j) := by
  rw [ΦEven, Set.image_singleton]; exact Set.subsingleton_singleton.isChain

omit [DecidableEq G] in
theorem chain_ΦOdd {v : G} {r : ℕ} (hvr : v ^ r ∉ K) (j : Multiplicative (ZMod r)) :
    IsChain (· ⊆ ·) (signed K '' ΦOdd v r j) := by
  rw [ΦOdd, Set.image_pair]
  refine Set.subsingleton_singleton.isChain.insert fun b hb _ => ?_
  rw [Set.mem_singleton_iff] at hb; subst hb
  refine signed_comparable ?_ (by decide)
  rwa [pow_add, inv_mul_cancel_left]

/-- The data of the constructions of Theorem A (ii)–(iii) under the parity condition. -/
theorem exists_Φ (hK : K ≠ ⊤) {v : G} (hv : v ∈ Subgroup.normalizer (K : Set G)) {r : ℕ}
    [NeZero r] (hp : Parity K v r) :
    ∃ Φ : Multiplicative (ZMod r) → Set (G × Bool),
      (∀ a, ∀ p ∈ Φ a, p.1 ∈ Subgroup.normalizer (K : Set G)) ∧
      (∀ a b, ∀ p ∈ Φ a, ∀ p' ∈ Φ b, ∃ p'' ∈ Φ (a * b),
        (p.1 * p'.1)⁻¹ * p''.1 ∈ K ∧ p''.2 = xor p.2 p'.2) ∧
      (∀ a, IsChain (· ⊆ ·) (signed K '' Φ a)) ∧
      (∀ a b, ∃ t : G, IsChain (· ⊆ ·)
        (famOf K Φ a ∪ (fun B => B.image (t * ·)) '' famOf K Φ b)) ∧
      cosetCompl K v ∈ famOf K Φ (ofAdd 1) ∧
      (∀ a, ∃ A B : Finset G, famOf K Φ a ⊆ {Finset.univ, A, B}) ∧
      (∀ a, ∀ p ∈ Φ a, (p.1 * p.1)⁻¹ * v ^ (2 * (toAdd a).val) ∈ K) := by
  rcases Nat.even_or_odd r with hr | hr
  · have hvr := hp.1 hr
    have hr2 : 1 < r := by
      obtain ⟨m, hm⟩ := hr; have := NeZero.ne r; omega
    refine ⟨ΦEven v r, ?_, even_mul_ΦEven hr hvr, chain_ΦEven v r, ?_, ?_, ?_, ?_⟩
    · rintro a p rfl; exact pow_mem_normalizer hv _
    · intro i j
      obtain ⟨w, hw⟩ := exists_not_mem hK
      set x := (toAdd i).val
      set y := (toAdd j).val
      by_cases hxy : Nat.bodd x = Nat.bodd y
      · refine ⟨v ^ x * (v ^ y)⁻¹, chain_translate _ i j _ ?_⟩
        rw [ΦEven, ΦEven, Set.image_singleton, inv_mul_cancel_right, ← hxy, Set.union_self,
          Set.image_singleton]
        exact Set.subsingleton_singleton.isChain
      · refine ⟨v ^ x * w * (v ^ y)⁻¹, chain_translate _ i j _ ?_⟩
        rw [ΦEven, ΦEven, Set.image_singleton, inv_mul_cancel_right, Set.singleton_union,
          Set.image_pair]
        refine Set.subsingleton_singleton.isChain.insert fun b hb _ => ?_
        rw [Set.mem_singleton_iff] at hb; subst hb
        exact signed_comparable (by rwa [inv_mul_cancel_left]) hxy
    · have h1 : (1 : ZMod r).val = 1 := by
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr2]
      refine Set.mem_insert_of_mem _ ⟨_, rfl, ?_⟩
      simp [signed, h1]
    · intro a
      exact ⟨signed K (v ^ (toAdd a).val, Nat.bodd (toAdd a).val), ∅, by
        rw [famOf, ΦEven, Set.image_singleton]; intro A hA; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hA; rcases hA with rfl | rfl <;> simp⟩
    · rintro a p rfl
      rw [← pow_add, ← two_mul, inv_mul_cancel]; exact K.one_mem
  · obtain ⟨hv2, hvr⟩ := hp.2 hr
    refine ⟨ΦOdd v r, ?_, odd_mul_ΦOdd hr hv2, chain_ΦOdd hvr, ?_, ?_, ?_, ?_⟩
    · rintro a p (rfl | rfl) <;> exact pow_mem_normalizer hv _
    · intro i j
      refine ⟨v ^ ((r + 1) * (toAdd i).val) * (v ^ ((r + 1) * (toAdd j).val))⁻¹,
        chain_translate _ i j _ ?_⟩
      have ht : (fun p => (v ^ ((r + 1) * (toAdd i).val) * (v ^ ((r + 1) * (toAdd j).val))⁻¹ *
          p.1, p.2)) '' ΦOdd v r j = ΦOdd v r i := by
        rw [ΦOdd, ΦOdd, Set.image_pair]
        simp only [pow_add, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
      rw [ht, Set.union_self]; exact chain_ΦOdd hvr i
    · have h1 : ((r + 1) * (1 % r) + r) % (2 * r) = 1 % (2 * r) := by
        refine (Nat.ModEq.add_right r (odd_key hr 1).symm).trans ?_
        change ((r + 1) * 1 + r) % (2 * r) = 1 % (2 * r)
        rw [show (r + 1) * 1 + r = 1 + 2 * r * 1 by ring, Nat.add_mul_mod_self_left]
      refine Set.mem_insert_of_mem _ ⟨_, Or.inr rfl, ?_⟩
      simp only [signed, ↓reduceIte, toAdd_ofAdd, ZMod.val_one_eq_one_mod]
      rw [cosetCompl_eq_of (pow_rel hv2 h1), pow_one]
    · intro a
      exact ⟨signed K (v ^ ((r + 1) * (toAdd a).val), false),
        signed K (v ^ ((r + 1) * (toAdd a).val + r), true), by
          rw [famOf, ΦOdd, Set.image_pair]⟩
    · rintro a p (rfl | rfl) <;> rw [← pow_add] <;> apply pow_rel hv2
      · rw [show (r + 1) * (toAdd a).val + (r + 1) * (toAdd a).val =
          2 * (toAdd a).val + 2 * r * (toAdd a).val by ring, Nat.add_mul_mod_self_left]
      · rw [show (r + 1) * (toAdd a).val + r + ((r + 1) * (toAdd a).val + r) =
          2 * (toAdd a).val + 2 * r * ((toAdd a).val + 1) by ring, Nat.add_mul_mod_self_left]

/-- **Theorem A (ii)**, construction: under the parity condition, a chain grading indexed by
`C_r` with `𝟙_{G ∖ vK} ∈ 𝒞_1`, with at most three sets in each family, `G` in every family,
and the alignment property. -/
@[montpellier "68, 16"]
theorem theoremA_ii_construction (hK : K ≠ ⊤) {v : G} (hv : v ∈ Subgroup.normalizer (K : Set G))
    {r : ℕ} [NeZero r] (hp : Parity K v r) :
    ∃ 𝒢 : ChainGrading (Multiplicative (ZMod r)) G,
      ind (cosetCompl K v) ∈ cone (𝒢.fam (ofAdd 1)) ∧ 𝒢.Aligned ∧
      ∀ j, Finset.univ ∈ 𝒢.fam j ∧ ∃ A B : Finset G, 𝒢.fam j ⊆ {Finset.univ, A, B} := by
  obtain ⟨Φ, hN, hmul, hchain, halign, hone, hsmall, -⟩ := exists_Φ hK hv hp
  exact ⟨gradingOf hK Φ hN hmul hchain, ind_mem_cone hone, halign,
    fun j => ⟨Set.mem_insert _ _, hsmall j⟩⟩

theorem ofAdd_one_pow (r : ℕ) : (ofAdd (1 : ZMod r)) ^ r = 1 := by
  rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]

/-- **Theorem A (ii)**: a chain grading indexed by `C_r` with `𝟙_{G ∖ vK} ∈ 𝒞_1` exists if and
only if the parity condition holds. -/
@[montpellier "68, 16"]
theorem theoremA_ii (hK : K ≠ ⊤) {v : G} (hv : v ∈ Subgroup.normalizer (K : Set G))
    {r : ℕ} [NeZero r] :
    (∃ 𝒢 : ChainGrading (Multiplicative (ZMod r)) G,
      ind (cosetCompl K v) ∈ cone (𝒢.fam (ofAdd 1))) ↔ Parity K v r := by
  constructor
  · rintro ⟨𝒢, hf⟩; exact parity_of_mem_cone 𝒢 hK hv hf (ofAdd_one_pow r)
  · intro hp
    obtain ⟨𝒢, hf, -⟩ := theoremA_ii_construction hK hv hp
    exact ⟨𝒢, hf⟩

/-- `j ↦ hʲ`, a homomorphism `C_r → G` when `hʳ = e`. -/
def zpowHom {h : G} {r : ℕ} [NeZero r] (hh : h ^ r = 1) : Multiplicative (ZMod r) →* G where
  toFun j := h ^ (toAdd j).val
  map_one' := by simp
  map_mul' i j := by rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hh, pow_add]

/-- **Theorem A (iii)**, construction: under the parity condition, for every `h ∈ v²K` with
`hʳ = e` there is a core system indexed by `C_r` with `ρ(1) = h`, `𝟙_{G ∖ vK} ∈ 𝒞_1`, at most
three sets in each family and `G` in every family. -/
@[montpellier "68, 16"]
theorem theoremA_iii_construction (hK : K ≠ ⊤) {v : G}
    (hv : v ∈ Subgroup.normalizer (K : Set G)) {r : ℕ} [NeZero r] (hp : Parity K v r) {h : G}
    (hh : (v ^ 2)⁻¹ * h ∈ K) (hhr : h ^ r = 1) :
    ∃ 𝒮 : CoreSystem (Multiplicative (ZMod r)) G,
      ind (cosetCompl K v) ∈ cone (𝒮.fam (ofAdd 1)) ∧ 𝒮.ρ (ofAdd 1) = h ∧
      ∀ j, Finset.univ ∈ 𝒮.fam j ∧ ∃ A B : Finset G, 𝒮.fam j ⊆ {Finset.univ, A, B} := by
  obtain ⟨Φ, hN, hmul, hchain, halign, hone, hsmall, hrefl⟩ := exists_Φ hK hv hp
  refine ⟨{ toChainGrading := gradingOf hK Φ hN hmul hchain
            ρ := zpowHom hhr
            reflect := ?_
            aligned := halign }, ind_mem_cone hone, ?_, fun j => ⟨Set.mem_insert _ _, hsmall j⟩⟩
  · rintro a A (rfl | ⟨p, hp, rfl⟩)
    · exact reflect_univ _
    · refine reflect_signed (hN a p hp) ?_ p.2
      have he : (p.1 * p.1)⁻¹ * (zpowHom hhr a) =
          ((p.1 * p.1)⁻¹ * v ^ (2 * (toAdd a).val)) *
            ((v ^ (2 * (toAdd a).val))⁻¹ * h ^ (toAdd a).val) := by
        simp [zpowHom, mul_assoc]
      rw [he]; exact K.mul_mem (hrefl a p hp) (pow_lift hv hh _)
  · change h ^ (toAdd (ofAdd (1 : ZMod r))).val = h
    rw [toAdd_ofAdd, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hhr, pow_one]

/-- **Theorem A (iii)**: a core system indexed by `C_r` with `𝟙_{G ∖ vK} ∈ 𝒞_1` exists if and
only if the parity condition holds and some `h ∈ v²K` satisfies `hʳ = e`. -/
@[montpellier "68, 16"]
theorem theoremA_iii (hK : K ≠ ⊤) {v : G} (hv : v ∈ Subgroup.normalizer (K : Set G))
    {r : ℕ} [NeZero r] :
    (∃ 𝒮 : CoreSystem (Multiplicative (ZMod r)) G,
      ind (cosetCompl K v) ∈ cone (𝒮.fam (ofAdd 1))) ↔
      Parity K v r ∧ ∃ h, (v ^ 2)⁻¹ * h ∈ K ∧ h ^ r = 1 := by
  constructor
  · rintro ⟨𝒮, hf⟩
    refine ⟨parity_of_mem_cone 𝒮.toChainGrading hK hv hf (ofAdd_one_pow r),
      𝒮.ρ (ofAdd 1), ?_, by rw [← map_pow, ofAdd_one_pow, map_one]⟩
    have hmem : cosetCompl K v ∈ 𝒮.fam (ofAdd 1) := by
      simpa using (top_level_mem 𝒮.toChainGrading hK hv hf 0).2 (by decide)
    have hr := congrArg (v ∈ ·) (𝒮.reflect _ _ hmem)
    simp only [mem_reflect, mem_cosetCompl, inv_mul_cancel, K.one_mem, not_true_eq_false,
      eq_iff_iff, false_iff, not_not] at hr
    rwa [pow_two, mul_inv_rev, mul_assoc]
  · rintro ⟨hp, h, hh, hhr⟩
    obtain ⟨𝒮, hf, -⟩ := theoremA_iii_construction hK hv hp hh hhr
    exact ⟨𝒮, hf⟩

omit [Fintype G] [DecidableEq G] in
/-- For `K = {e}` the lift is automatic: `h = v²`. -/
theorem lift_of_bot {v : G} {r : ℕ} (hp : Parity ⊥ v r) :
    ∃ h, (v ^ 2)⁻¹ * h ∈ (⊥ : Subgroup G) ∧ h ^ r = 1 := by
  refine ⟨v ^ 2, by simp, ?_⟩
  rw [← pow_mul]
  rcases Nat.even_or_odd r with hr | hr
  · rw [mul_comm, pow_mul, Subgroup.mem_bot.mp (hp.1 hr), one_pow]
  · exact Subgroup.mem_bot.mp (hp.2 hr).1

/-! ### The parity condition in `N_G(K)/K` -/

variable (K) in
/-- The quotient `N_G(K)/K`. -/
abbrev NQ := Subgroup.normalizer (K : Set G) ⧸ K.subgroupOf (Subgroup.normalizer (K : Set G))

omit [Fintype G] [DecidableEq G] [DecidablePred (· ∈ K)] in
theorem q_pow_eq_one_iff (v : Subgroup.normalizer (K : Set G)) (n : ℕ) :
    (v : NQ K) ^ n = 1 ↔ (v : G) ^ n ∈ K := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
    Subgroup.coe_pow]

omit [Fintype G] [DecidableEq G] [DecidablePred (· ∈ K)] in
/-- The parity condition (2) as the paper writes it, for `q = vK ∈ N_G(K)/K`. -/
theorem parity_iff_quotient (v : Subgroup.normalizer (K : Set G)) (r : ℕ) :
    ((Even r → (v : NQ K) ^ r = 1) ∧
      (Odd r → (v : NQ K) ^ (2 * r) = 1 ∧ (v : NQ K) ^ r ≠ 1)) ↔ Parity K (v : G) r := by
  simp only [Parity, ne_eq, q_pow_eq_one_iff]

/-- **Theorem A (i)** as version 5 states it: in any chain grading, if `𝟙_{G ∖ vK} ∈ 𝒞_a` and
`aʳ = e`, then `q = vK ∈ N_G(K)/K` satisfies `qʳ = K` for `r` even, `q²ʳ = K ≠ qʳ` for `r`
odd. -/
@[montpellier "68, 16"]
theorem theoremA_i (𝒢 : ChainGrading L G) (hK : K ≠ ⊤) (v : Subgroup.normalizer (K : Set G))
    {a : L} (hf : ind (cosetCompl K v) ∈ cone (𝒢.fam a)) {r : ℕ} (hr : a ^ r = 1) :
    (Even r → (v : NQ K) ^ r = 1) ∧
      (Odd r → (v : NQ K) ^ (2 * r) = 1 ∧ (v : NQ K) ^ r ≠ 1) :=
  (parity_iff_quotient v r).mpr (parity_of_mem_cone 𝒢 hK v.property hf hr)

/-- **Theorem A (i)** as versions 3–4 state it, with `a` of order `r`: a special case of
`theoremA_i`. -/
theorem theoremA_i_orderOf (𝒢 : ChainGrading L G) (hK : K ≠ ⊤)
    (v : Subgroup.normalizer (K : Set G)) {a : L} (hf : ind (cosetCompl K v) ∈ cone (𝒢.fam a))
    {r : ℕ} (hr : orderOf a = r) :
    (Even r → (v : NQ K) ^ r = 1) ∧
      (Odd r → (v : NQ K) ^ (2 * r) = 1 ∧ (v : NQ K) ^ r ≠ 1) :=
  theoremA_i 𝒢 hK v hf (hr ▸ pow_orderOf_eq_one a)

/-! ### Example 4.1 (2.2): the quotient condition without a lift, on `C₉` -/

/-- `K = {0, 3, 6} ≤ C₉`. -/
def K9 : Subgroup (Multiplicative (ZMod 9)) where
  carrier := {x | (toAdd x).val % 3 = 0}
  one_mem' := by decide
  mul_mem' {a b} := by
    have : ∀ a b : ZMod 9, a.val % 3 = 0 → b.val % 3 = 0 → (a + b).val % 3 = 0 := by decide
    exact this (toAdd a) (toAdd b)
  inv_mem' {a} := by
    have : ∀ a : ZMod 9, a.val % 3 = 0 → (-a).val % 3 = 0 := by decide
    exact this (toAdd a)

instance : DecidablePred (· ∈ K9) := fun x => decidable_of_iff ((toAdd x).val % 3 = 0) Iff.rfl

/-- **Example 4.1 (2.2).** For `G = C₉`, `K = {0, 3, 6}`, `v = 1` and `r = 6`, a `C₆`-grading with
`𝟙_{G ∖ (1 + K)} ∈ 𝒞_1` exists, but no core system: every `h ∈ 2 + K` has `6h = 3`. -/
@[montpellier "68, 16"]
theorem example_C9 :
    (∃ 𝒢 : ChainGrading (Multiplicative (ZMod 6)) (Multiplicative (ZMod 9)),
      ind (cosetCompl K9 (ofAdd 1)) ∈ cone (𝒢.fam (ofAdd 1))) ∧
    (∀ h : ZMod 9, (h - 2).val % 3 = 0 → 6 * h = 3) ∧
    ¬ ∃ 𝒮 : CoreSystem (Multiplicative (ZMod 6)) (Multiplicative (ZMod 9)),
      ind (cosetCompl K9 (ofAdd 1)) ∈ cone (𝒮.fam (ofAdd 1)) := by
  have hK : K9 ≠ ⊤ := fun h => by
    have : ofAdd (1 : ZMod 9) ∈ K9 := h ▸ Subgroup.mem_top _
    revert this; decide
  have hv : ofAdd (1 : ZMod 9) ∈ Subgroup.normalizer (K9 : Set (Multiplicative (ZMod 9))) :=
    Subgroup.mem_normalizer_iff.mpr fun x => by rw [mul_comm _ x, mul_inv_cancel_right]
  have hp : Parity K9 (ofAdd (1 : ZMod 9)) 6 :=
    ⟨fun _ => by decide, fun h => absurd h (by decide)⟩
  refine ⟨(theoremA_ii hK hv).mpr hp, by decide, fun h => ?_⟩
  obtain ⟨-, h, hh, hhr⟩ := (theoremA_iii hK hv).mp h
  revert h; decide

/-! ### Corollary 1.3 (3.1): odd-order groups -/

section Corollary

omit [Fintype G] [DecidableEq G] in
theorem mem_normalizer_bot (v : G) : v ∈ Subgroup.normalizer ((⊥ : Subgroup G) : Set G) :=
  Subgroup.mem_normalizer_iff.mpr fun h => by simp

omit [DecidableEq G] in
/-- A set with `N − 1` elements is a co-singleton `G ∖ v{e}`. -/
theorem eq_cosetCompl_bot [DecidablePred (· ∈ (⊥ : Subgroup G))] {A : Finset G}
    (hA : A.card = Fintype.card G - 1) : ∃ v, A = cosetCompl ⊥ v := by
  classical
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hc : Aᶜ.card = 1 := by rw [Finset.card_compl, hA]; omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
  refine ⟨v, ?_⟩
  ext x
  rw [mem_cosetCompl, Subgroup.mem_bot, inv_mul_eq_one, ← Finset.notMem_compl, hv,
    Finset.mem_singleton, eq_comm]

/-- The core of the corollary: in a nontrivial group of odd order, no indicator of cardinality
`N − 1` lies in the cone of a label of odd finite order. -/
theorem not_mem_cone_of_odd (hG : Odd (Fintype.card G)) (hG1 : 1 < Fintype.card G)
    (𝒢 : ChainGrading L G) {a : L} {r : ℕ} (hr : Odd r) (har : a ^ r = 1) (A : Finset G)
    (hA : A.card = Fintype.card G - 1) : ind A ∉ cone (𝒢.fam a) := by
  intro hf
  classical
  obtain ⟨v, rfl⟩ := eq_cosetCompl_bot hA
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hG1
  obtain ⟨hv2, hvr⟩ := (parity_of_mem_cone 𝒢 bot_ne_top (mem_normalizer_bot v) hf har).2 hr
  rw [Subgroup.mem_bot] at hv2 hvr
  have h2 : orderOf (v ^ r) = 2 := orderOf_eq_prime (by rw [← pow_mul, mul_comm, hv2]) hvr
  have := orderOf_dvd_natCard (v ^ r)
  rw [h2, Nat.card_eq_fintype_card] at this
  exact (Nat.not_even_iff_odd.mpr hG) (even_iff_two_dvd.mpr this)

/-- **Corollary 1.3 (3.1)**, first assertion: if `|G| = N ≥ 3` is odd, a chain grading with a finite
odd-order indexing group contains no indicator of cardinality `N − 1`. -/
@[montpellier "68, 16"]
theorem corollary_odd_index (hG : Odd (Fintype.card G)) (hG1 : 1 < Fintype.card G)
    [Finite L] (hL : Odd (Nat.card L)) (𝒢 : ChainGrading L G) (a : L) (A : Finset G)
    (hA : A.card = Fintype.card G - 1) : ind A ∉ cone (𝒢.fam a) :=
  not_mem_cone_of_odd hG hG1 𝒢 (hL.of_dvd_nat (orderOf_dvd_natCard a))
    (pow_orderOf_eq_one a) A hA

/-- **Corollary 1.3 (3.1)**, second assertion: the same when the indexing group admits an injective
homomorphism into `G` (no finiteness assumed on `G̃`). -/
@[montpellier "68, 16"]
theorem corollary_injective (hG : Odd (Fintype.card G)) (hG1 : 1 < Fintype.card G)
    (𝒢 : ChainGrading L G) (ρ : L →* G) (hρ : Function.Injective ρ) (a : L) (A : Finset G)
    (hA : A.card = Fintype.card G - 1) : ind A ∉ cone (𝒢.fam a) := by
  have hdvd : orderOf a ∣ Fintype.card G := by
    rw [← orderOf_injective ρ hρ a, ← Nat.card_eq_fintype_card]; exact orderOf_dvd_natCard _
  exact not_mem_cone_of_odd hG hG1 𝒢 (hG.of_dvd_nat hdvd) (pow_orderOf_eq_one a) A hA

/-- **Corollary 1.3 (3.1)**, third assertion: a cardinality-complete chain grading with finite
indexing group and a homomorphism `ρ : G̃ → G` has `|ker ρ|` even. -/
@[montpellier "68, 16"]
theorem corollary_even_kernel (hG : Odd (Fintype.card G)) (hG1 : 1 < Fintype.card G)
    [Finite L] (𝒢 : ChainGrading L G) (h𝒢 : 𝒢.CardComplete) (ρ : L →* G) :
    Even (Nat.card ρ.ker) := by
  obtain ⟨a, A, hA, hf⟩ := h𝒢 (Fintype.card G - 1) (by omega) (by omega)
  have hord : Even (orderOf a) := by
    by_contra h
    exact not_mem_cone_of_odd hG hG1 𝒢 (Nat.not_even_iff_odd.mp h) (pow_orderOf_eq_one a) A hA hf
  have hL : Even (Nat.card L) := (even_iff_two_dvd.mp hord).trans (orderOf_dvd_natCard a)
    |> even_iff_two_dvd.mpr
  rw [← ρ.ker.card_mul_index, Subgroup.index_ker] at hL
  have hodd : Odd (Nat.card ρ.range) := hG.of_dvd_nat (by
    rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card _)
  exact (Nat.even_mul.mp hL).resolve_right (Nat.not_even_iff_odd.mpr hodd)

omit [DecidableEq G] in
/-- In a group of odd order, `e` is the only element with `t² = e`. -/
theorem eq_one_of_sq_eq_one (hG : Odd (Fintype.card G)) {t : G} (ht : t ^ 2 = 1) : t = 1 := by
  have h2 : orderOf t ∣ 2 := orderOf_dvd_of_pow_eq_one ht
  have hN : orderOf t ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]; exact orderOf_dvd_natCard t
  have h1 : orderOf t = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
    · exact h
    · rw [h] at hN; exact absurd (even_iff_two_dvd.mpr hN) (Nat.not_even_iff_odd.mpr hG)
  exact orderOf_eq_one_iff.mp h1

/-- **Remark 3.2**: the last assertion of Corollary 3.1 needs only a bijection between
`T(G) = {t | t² = e}` and `ker ρ`, neither a homomorphism nor the covariance `𝒜_{i(t)a} = t𝒜_a`.
Stated for any cardinality-complete chain grading with a homomorphism `ρ : G̃ →* G` on a group
of odd order `N ≥ 3`; neither reflection, alignment nor finiteness of `G̃` is used. -/
@[montpellier "68, 16"]
theorem corollary_no_bijection (hG : Odd (Fintype.card G)) (hG1 : 1 < Fintype.card G)
    (𝒢 : ChainGrading L G) (h𝒢 : 𝒢.CardComplete) (ρ : L →* G) :
    IsEmpty ({t : G // t ^ 2 = 1} ≃ ρ.ker) := by
  refine ⟨fun e => ?_⟩
  have : Subsingleton ρ.ker := by
    refine ⟨fun x y => e.symm.injective ?_⟩
    ext
    rw [eq_one_of_sq_eq_one hG (e.symm x).property, eq_one_of_sq_eq_one hG (e.symm y).property]
  have hker : ρ.ker = ⊥ := Subgroup.eq_bot_of_subsingleton _
  obtain ⟨a, A, hA, hf⟩ := h𝒢 (Fintype.card G - 1) (by omega) (by omega)
  exact corollary_injective hG hG1 𝒢 ρ ((MonoidHom.ker_eq_bot_iff _).mp hker) a A hA hf

/-- **Corollary 1.3 (3.1)**, last assertion: a cardinality-complete core system on a group of odd
order `N ≥ 3` cannot have exact two-torsion data (no finiteness assumed on `G̃`). A special case
of `corollary_no_bijection`. -/
@[montpellier "68, 16"]
theorem corollary_no_twoTorsion (hG : Odd (Fintype.card G)) (hG1 : 1 < Fintype.card G)
    (𝒮 : CoreSystem L G) (h𝒮 : 𝒮.CardComplete) : IsEmpty 𝒮.TwoTorsionData := by
  refine ⟨fun D => (corollary_no_bijection hG hG1 𝒮.toChainGrading h𝒮 𝒮.ρ).false ?_⟩
  exact ((Equiv.subtypeEquivRight fun t => (D.mem_T t).symm).trans D.i.toEquiv)


end Corollary

end Grothendieck.Alderliefste2612_00472
