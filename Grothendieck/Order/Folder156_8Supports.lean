/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_8Figures
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.Minimal
public import Mathlib.Data.Int.Order.Basic
import Grothendieck.Attr

/-!
# Folder 156-8, pages 45–86: indexed families of sets, support functions, interior supports

Chapter VIII of *Vers une géométrie des formes* (« Analysis situs, quatrième mouture »,
26 June – 4 July 1986). Pages 45–53 take up, for a family `(X_i)_{i ∈ I}` of parts of a set
indexed by an ordered set, the proposition of chapter V on « figures ensemblistes »; pages
66–72 describe the homomorphisms of a magasin `𝓜` into the elementary set figures of a set `P`
by *exact support functions* `X ↦ |X|`; pages 73–77 introduce the interior supports
`supp°(A) = cosupp°(cosupp°(A))` (the closure of the polarity of `|∘|`) and compare them with
the supports on the lieux; pages 81–86 show that a *fully faithful* support function computes the
constructible supports. The magasin is `IsMagasin le ref dis` (Mag 1 – Mag 4, `Folder156_8`).

**What the formalisation finds.** Every statement treated holds, with one hypothesis made
explicit and one statement found slightly stronger than written.

* The Proposition of page 45 needs the hypothesis `i ≤ j ⇒ X_i ⊂ X_j`, which the page puts in a
  margin (and asks about on page 47): without it (i) does not give (iii) b)
  (`famCondI_not_condIII_without_mono`, on `false < true`). With it, (i) ⇔ (ii) ⇔ (iii) ⇔ (iv)
  hold as written, (ii) and (iii) ⇒ (i) even without it.
* The two counterexamples of pages 52–53 are correct, with the family ordered by inclusion as
  the page says: α), γ) without β) (`ex52_spec`); α), β) without γ) (`ex53_spec`). For `I`
  finite, β) and γ) do follow from α), as the margin of page 46 says
  (`famCondIV_of_alpha_of_finite`).
* The Théorème of page 69 holds: exact support functions are the homomorphisms `𝓜 → Figél(P)`
  (`theoreme_p69`), by his argument (Mag 4, Mag 3, (ii), (iv): « on a gagné ! »).
* Pages 76–77: the « vérification » the page leaves (« il faudra bien que je me tape la
  vérification ! ») goes through as the « formel » statement of page 77 suggests, for any
  symmetric relation `∥` on a set `𝓛` and any map `o : 𝓜 → 𝔓(𝓛)` with `o(x) = {x}` on `𝓛`
  (`sigmaIsoO`); a strictly divisible magasin (Mag L 2) is an instance (`sigmaIsoLieux`).
* Page 86, Corollary 1: the difference formula `supp°(Ψ ∖ Φ) = supp° Ψ ∩ ∁ supp° Φ` holds for any
  two parts `Φ`, `Ψ` of `F`, not only for `Φ ⊂ Ψ` (`suppM_sdiff`); this is what makes the
  constructible supports subordinate to `F` stable under `A ∩ ∁B` (Corollary 2).

## Main results

* **8.13**, pages 45–50: `famBd`, `famInt`, `famSupp`, `famIdx`, `mem_famInt_iff` (`x ∈ X_i°` iff
  `i` is minimal in `I^x`); conditions `FamCondI` … `FamCondIV` (`FamAlpha`, `FamBeta`,
  `FamGamma`); `famCondI_iff_condII`, `famCondI_iff_condIII`, `famCondI_iff_condIV`;
  `monotone_of_condII`; `famCondI_not_condIII_without_mono`; the margins « automat. si `I`
  fini »: `famCondIII_b_of_finite`, `famCondIV_of_alpha_of_finite`. Pages 52–53: `ex52`,
  `ex52_spec`, `ex53`, `ex53_spec`.
* **8.14**, page 47: `fam_cor1`. **8.15**, page 48: `fam_cor2`, `famEmbedding`.
* **8.16**, pages 66–69: `suppBd`, `suppInt`, `IsExactSupport` ((i)–(iv) of page 67),
  `IsFigElHom`, `suppInt_subset_of_intLe` (pages 68–69), `theoreme_p69`, `figElHom_faces`;
  page 70: `IsNormalisedSupport`, `IsFaithfulSupport`; page 72, Example 3:
  `trivial_exactSupport`.
* Pages 73–75 (not in the count): `cosuppM`, `suppM`, `IsSupportM`, `cosuppM_iUnion`,
  `cosuppM_empty`, `cosuppM_univ`, `isSupportM_iInter`, `suppM_iUnion_suppM`,
  `IsSupportM.intLe_mem` (a support is closed under `≪̊`), `par_iff_dis_of_isLieu`.
* **8.17**, pages 76–77: the formal statement `ombO`, `phiO`, `cosuppM_ombO`,
  `preimage_cosuppM`, `suppM_image_eq_phiO`, `sigmaIsoO`, `phiO_cosuppM`; for a strictly
  divisible magasin `sigmaIsoLieux`, `prop_p76`.
* **8.18**, page 77: `sigmaIsoQuasi` (`Σ_𝓜 ≃ 𝔓(𝓛)`), `preimage_suppM_quasi`
  (`supp°(A) ∩ 𝓛 = Omb°(A)`).
* **8.19**, page 85: `suppIntSet` (`|A|° = φ(A)`), `IsFullyFaithfulFor`, `prop_p85`; page 79:
  `mem_iff_suppInt_subset`.
* **8.20**, page 86: Corollary 1 `suppM_iInter`, `suppM_iUnion`, `suppM_sdiff`; Corollary 2
  `cor2_p86_sup`, `cor2_p86_inf`, `cor2_p86_sdiff`.

## What differs from the page

* Page 45: the monotonicity hypothesis is in the margin of our transcription and in the body
  (an insertion) of the second transcription (Book V); it is a hypothesis of the theorems that
  need it (`hmono`), and its necessity is proved.
* Pages 66–69: `Figél(P)`, the magasin of elementary set figures of `P`, is not defined on these
  pages. `IsFigElHom` encodes a homomorphism through the map `X ↦ |X|` that determines it
  (formula (α) of page 66) and the translations the page makes of the relations of `Figél(P)`:
  `f(X)` is a figure of sets indexed by `X̃` (increasing, condition (i) of page 45, non-empty open
  cells), `f(X) |∘| f(Y)` is `|X|° ∩ |Y|° = ∅`, `f(X) ≪̊ f(Y)` is `|X|° ⊂ |Y|°` (page 68).
  Condition d) of a morphism (`X̃ ≃ f(X)`) is then `figElHom_faces`. The « correspondance 1-1 »
  is formula (α).
* Page 67: condition (i) is written `|X| ≤ |Y|`, read as inclusion.
* Pages 76–77: strict divisibility is Mag L 2 (`MagL2`) with Mag 3, i.e. `X |∘| Y` iff the lieux
  interior to `X` are disjoint from those interior to `Y`; `Σ_𝓛` is taken for `|∘|` on the lieux,
  which is `∥` there (`par_iff_dis_of_isLieu`). The page writes `cosupp°_𝓛(Omb(A))` where the
  line before has `Omb°(A)`; the second transcription has the same; `Omb°` is meant.
* Page 85: the definition of a fully faithful function reads `X ∖ |F|`, the margin corrects it to
  `P ∖ |F|`, which is what is formalised, for one figure `F` (`IsFullyFaithfulFor`). The
  Proposition uses only (ii) and (iv) of an exact support function, not faithfulness;
  Corollaries 1 and 2 use faithfulness through the remark of page 79.
* Page 86: Corollary 1's difference formula is proved without `Φ ⊂ Ψ` (see above); Sup is the
  Sup of `Σ_𝓜`, `supp°` of the union, and holds in every magasin (`suppM_iUnion`).

## Where the two transcriptions differ

* Page 45: the monotonicity hypothesis is a margin note in ours, an insertion in the body in
  Book V (with a margin doubting it is used).
* Page 46: the margin's question and answer on α), β), γ) are mostly illegible in ours; Book V
  reads « non, cf page 44 » (his pagination, our page 52) for β) and « non plus, voir deuxième
  exemple » for γ), in agreement with `ex52_spec`, `ex53_spec`.
* Page 47: ours reads « Cor. Main 1 » (doubtful), Book V « Corollaire 1 », with the hypothesis
  `X_j° ≠ ∅` inserted.
* Page 53: both read `A_i^∘ = A_i − A_{i−1}`; the sequence decreasing, `A_i ∖ A_{i+1}` is meant,
  as on page 52 (formalised with `i + 1`).
* Page 69: both read « Figures(P)* » in the Théorème, with an unexplained asterisk; page 66 has
  « Figél(P) ».

## Not formalised

Corollary 3 of page 50 (partly struck, its proof on page 51 entirely struck); the « supp° X »
computations of pages 81–84 under the hypothesis of page 82; the Scholie of pages 86–87, the
Question and the Axiom supp 1 of page 87; Examples 1 and 2 of pages 71–72.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VIII, « Analysis situs (quatrième
  mouture) » (26 June – 4 July 1986), Folder 156-8, pp. 45–86 (reading
  `transcripts/156-8/156-8.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_8

/-! ## Indexed families of parts (pages 45 to 53) -/

section IndexedSets

variable {I X : Type*} [PartialOrder I] (Xf : I → Set X)

/-- `∂X_i = ⋃_{j < i} X_j` (page 45). -/
@[montpellier "156-8, 45"]
def famBd (i : I) : Set X := ⋃ (j) (_ : j < i), Xf j

/-- The open cell `X_i° = X_i ∖ ∂X_i` (page 45). -/
@[montpellier "156-8, 45"]
def famInt (i : I) : Set X := Xf i \ famBd Xf i

/-- `|Φ| = ⋃_i X_i` (page 45). -/
@[montpellier "156-8, 45"]
def famSupp : Set X := ⋃ i, Xf i

/-- `I^x = {i | x ∈ X_i}` (page 45). -/
@[montpellier "156-8, 45"]
def famIdx (x : X) : Set I := {i | x ∈ Xf i}

variable {Xf}

theorem mem_famBd {i : I} {x : X} : x ∈ famBd Xf i ↔ ∃ j, j < i ∧ x ∈ Xf j := by
  simp [famBd]

omit [PartialOrder I] in
theorem mem_famSupp {x : X} : x ∈ famSupp Xf ↔ ∃ i, x ∈ Xf i := Set.mem_iUnion

theorem famInt_subset (i : I) : famInt Xf i ⊆ Xf i := Set.sdiff_subset

/-- Page 45: `x ∈ X_i°` iff `i` is a minimal element of `I^x`. -/
@[montpellier "156-8, 45"]
theorem mem_famInt_iff {i : I} {x : X} : x ∈ famInt Xf i ↔ Minimal (· ∈ famIdx Xf x) i := by
  rw [minimal_iff_forall_lt]
  simp only [famInt, Set.mem_sdiff, mem_famBd, famIdx, Set.mem_ofPred_eq, not_exists, not_and]

variable (Xf)

/-- Condition (i) of the Proposition of page 45: for `x ∈ |Φ|`, `I^x` has a least element. -/
@[montpellier "156-8, 45"]
def FamCondI : Prop := ∀ x ∈ famSupp Xf, ∃ i, IsLeast (famIdx Xf x) i

/-- Condition (ii) of page 45: `I^x` has a minimal element for `x ∈ |Φ|`, and
`X_i ∩ X_j = ⋃_{k ≤ i, j} X_k`. -/
@[montpellier "156-8, 45"]
def FamCondII : Prop :=
  (∀ x ∈ famSupp Xf, ∃ i, Minimal (· ∈ famIdx Xf x) i) ∧
    ∀ i j, Xf i ∩ Xf j = ⋃ (k) (_ : k ≤ i ∧ k ≤ j), Xf k

/-- Condition (iii) of page 45: a) the `X_i°` are pairwise disjoint; b) `X_i = ⋃_{j ≤ i} X_j°`. -/
@[montpellier "156-8, 45"]
def FamCondIII : Prop :=
  (∀ i j, i ≠ j → Disjoint (famInt Xf i) (famInt Xf j)) ∧
    ∀ i, Xf i = ⋃ (j) (_ : j ≤ i), famInt Xf j

/-- Condition (iv) α) (page 45): the non-empty `X_i°` form a partition of `|Φ|`. -/
@[montpellier "156-8, 45"]
def FamAlpha : Prop :=
  (∀ i j, (famInt Xf i).Nonempty → (famInt Xf j).Nonempty → i ≠ j →
      Disjoint (famInt Xf i) (famInt Xf j)) ∧
    famSupp Xf = ⋃ (i) (_ : (famInt Xf i).Nonempty), famInt Xf i

/-- Condition (iv) β) (page 46): every `X_i` is saturated for that partition. -/
@[montpellier "156-8, 46"]
def FamBeta : Prop := ∀ i j, (famInt Xf j ∩ Xf i).Nonempty → famInt Xf j ⊆ Xf i

/-- Condition (iv) γ) (page 46): `X_j° ≠ ∅` and `X_j° ⊂ X_i` imply `j ≤ i`. -/
@[montpellier "156-8, 46"]
def FamGamma : Prop := ∀ i j, (famInt Xf j).Nonempty → famInt Xf j ⊆ Xf i → j ≤ i

/-- Condition (iv) of pages 45–46: α), β), γ). -/
@[montpellier "156-8, 45–46"]
def FamCondIV : Prop := FamAlpha Xf ∧ FamBeta Xf ∧ FamGamma Xf

variable {Xf}

theorem minimal_eq_of_isLeast {x : X} {i l : I} (hi : Minimal (· ∈ famIdx Xf x) i)
    (hl : IsLeast (famIdx Xf x) l) : i = l :=
  le_antisymm (hi.2 hl.1 (hl.2 hi.1)) (hl.2 hi.1)

/-- (i) ⇒ (iii), page 46. -/
theorem famCondIII_of_condI (hmono : Monotone Xf) (h : FamCondI Xf) : FamCondIII Xf := by
  refine ⟨fun i j hij => Set.disjoint_left.2 fun x hi hj => hij ?_, fun i => ?_⟩
  · obtain ⟨l, hl⟩ := h x (mem_famSupp.2 ⟨i, famInt_subset i hi⟩)
    exact (minimal_eq_of_isLeast (mem_famInt_iff.1 hi) hl).trans
      (minimal_eq_of_isLeast (mem_famInt_iff.1 hj) hl).symm
  · ext x
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun hx => ?_, fun ⟨j, hji, hx⟩ => hmono hji (famInt_subset j hx)⟩
    obtain ⟨l, hl⟩ := h x (mem_famSupp.2 ⟨i, hx⟩)
    exact ⟨l, hl.2 hx, mem_famInt_iff.2 ⟨hl.1, fun j hj _ => hl.2 hj⟩⟩

/-- (iii) ⇒ (i), page 46 (no monotonicity needed). -/
theorem famCondI_of_condIII (h : FamCondIII Xf) : FamCondI Xf := by
  intro x hx
  obtain ⟨i₀, hi₀⟩ := mem_famSupp.1 hx
  have hcov : ∀ i, x ∈ Xf i → ∃ j ≤ i, x ∈ famInt Xf j := fun i hi => by
    have := h.2 i ▸ hi
    simpa only [Set.mem_iUnion, exists_prop] using this
  obtain ⟨j, -, hj⟩ := hcov i₀ hi₀
  refine ⟨j, famInt_subset j hj, fun i hi => ?_⟩
  obtain ⟨k, hki, hk⟩ := hcov i hi
  by_cases hkj : k = j
  · exact hkj ▸ hki
  · exact (Set.disjoint_left.1 (h.1 k j hkj) hk hj).elim

/-- **Proposition** (pages 45–46), (i) ⇔ (iii), under the margin's hypothesis that
`i ≤ j ⇒ X_i ⊂ X_j`. -/
@[montpellier "156-8, 45–46"]
theorem famCondI_iff_condIII (hmono : Monotone Xf) : FamCondI Xf ↔ FamCondIII Xf :=
  ⟨famCondIII_of_condI hmono, famCondI_of_condIII⟩

/-- **Corollary 1** (page 47): under (i), if `X_j° ≠ ∅`, then `j ≤ i ⇔ X_j ⊂ X_i ⇔ X_j° ⊂ X_i
⇔ X_j° ∩ X_i ≠ ∅`. -/
@[montpellier "156-8, 47"]
theorem fam_cor1 (hmono : Monotone Xf) (h : FamCondI Xf) {i j : I}
    (hj : (famInt Xf j).Nonempty) :
    (j ≤ i ↔ Xf j ⊆ Xf i) ∧ (Xf j ⊆ Xf i ↔ famInt Xf j ⊆ Xf i) ∧
      (famInt Xf j ⊆ Xf i ↔ (famInt Xf j ∩ Xf i).Nonempty) := by
  have key : (famInt Xf j ∩ Xf i).Nonempty → j ≤ i := fun ⟨x, hxj, hxi⟩ => by
    obtain ⟨l, hl⟩ := h x (mem_famSupp.2 ⟨i, hxi⟩)
    exact minimal_eq_of_isLeast (mem_famInt_iff.1 hxj) hl ▸ hl.2 hxi
  have h1 : j ≤ i → Xf j ⊆ Xf i := fun hji => hmono hji
  have h2 : Xf j ⊆ Xf i → famInt Xf j ⊆ Xf i := fun hs => (famInt_subset j).trans hs
  have h3 : famInt Xf j ⊆ Xf i → (famInt Xf j ∩ Xf i).Nonempty := fun hs =>
    let ⟨x, hx⟩ := hj; ⟨x, hx, hs hx⟩
  exact ⟨⟨h1, fun hs => key (h3 (h2 hs))⟩, ⟨h2, fun hs => h1 (key (h3 hs))⟩,
    ⟨h3, fun hn => h2 (h1 (key hn))⟩⟩

/-- **Corollary 2** (page 48): under (i), if every `X_i°` is non-empty, `i ↦ X_i` is an
embedding of ordered sets. -/
@[montpellier "156-8, 48"]
theorem fam_cor2 (hmono : Monotone Xf) (h : FamCondI Xf) (hne : ∀ i, (famInt Xf i).Nonempty)
    (i j : I) : Xf i ⊆ Xf j ↔ i ≤ j :=
  ((fam_cor1 hmono h (hne i)).1).symm

/-- Corollary 2 as an order embedding `I ↪o 𝔓(X)`. -/
def famEmbedding (hmono : Monotone Xf) (h : FamCondI Xf) (hne : ∀ i, (famInt Xf i).Nonempty) :
    I ↪o Set X :=
  OrderEmbedding.ofMapLEIff Xf (fam_cor2 hmono h hne)

/-- (i) ⇒ (iv), pages 46–48: α), β) from (iii), γ) by Corollary 1. -/
theorem famCondIV_of_condI (hmono : Monotone Xf) (h : FamCondI Xf) : FamCondIV Xf := by
  have h3 := famCondIII_of_condI hmono h
  refine ⟨⟨fun i j _ _ hij => h3.1 i j hij, ?_⟩, fun i j hn => ?_, fun i j hj hs => ?_⟩
  · ext x
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun hx => ?_, fun ⟨i, _, hx⟩ => mem_famSupp.2 ⟨i, famInt_subset i hx⟩⟩
    obtain ⟨l, hl⟩ := h x hx
    have hxl : x ∈ famInt Xf l := mem_famInt_iff.2 ⟨hl.1, fun j hj _ => hl.2 hj⟩
    exact ⟨l, ⟨x, hxl⟩, hxl⟩
  · exact (fam_cor1 hmono h (hn.mono Set.inter_subset_left)).2.2.2 hn
  · exact (fam_cor1 hmono h hj).2.1.2 hs |> (fam_cor1 hmono h hj).1.2

/-- (iv) ⇒ (i), page 47. -/
theorem famCondI_of_condIV (h : FamCondIV Xf) : FamCondI Xf := by
  obtain ⟨⟨_, hcov⟩, hβ, hγ⟩ := h
  intro x hx
  rw [hcov] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨j, hjne, hxj⟩ := hx
  exact ⟨j, famInt_subset j hxj, fun i hi => hγ i j hjne (hβ i j ⟨x, hxj, hi⟩)⟩

/-- **Proposition** (pages 45–48), (i) ⇔ (iv). -/
@[montpellier "156-8, 45–48"]
theorem famCondI_iff_condIV (hmono : Monotone Xf) : FamCondI Xf ↔ FamCondIV Xf :=
  ⟨famCondIV_of_condI hmono, famCondI_of_condIV⟩

/-- (i) ⇒ (ii), page 49, by his argument: `X_i ∩ X_j = ⋃ X_{i'}° ∩ X_{j'}°` and the disjointness
of the open cells. -/
theorem famCondII_of_condI (hmono : Monotone Xf) (h : FamCondI Xf) : FamCondII Xf := by
  have h3 := famCondIII_of_condI hmono h
  refine ⟨fun x hx => ?_, fun i j => ?_⟩
  · obtain ⟨l, hl⟩ := h x hx
    exact ⟨l, hl.1, fun j hj _ => hl.2 hj⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨hi, hj⟩ => ?_, fun ⟨k, ⟨hki, hkj⟩, hk⟩ => ⟨hmono hki hk, hmono hkj hk⟩⟩
    have hi' := h3.2 i ▸ hi
    have hj' := h3.2 j ▸ hj
    simp only [Set.mem_iUnion, exists_prop] at hi' hj'
    obtain ⟨i', hi'i, hxi'⟩ := hi'
    obtain ⟨j', hj'j, hxj'⟩ := hj'
    have he : i' = j' := by
      by_contra hne
      exact Set.disjoint_left.1 (h3.1 i' j' hne) hxi' hxj'
    exact ⟨i', ⟨hi'i, he ▸ hj'j⟩, famInt_subset i' hxi'⟩

/-- (ii) ⇒ (i), pages 49–50: the Lemma — a minimal element of `I^x` is least, since
`X_j° ∩ X_i ⊂ ⋃_{k ≤ i, j} X_k` and `j ≰ i` would put it in `∂X_j`. -/
theorem famCondI_of_condII (h : FamCondII Xf) : FamCondI Xf := by
  intro x hx
  obtain ⟨m, hm⟩ := h.1 x hx
  refine ⟨m, hm.1, fun i hi => ?_⟩
  have hxi : x ∈ Xf m ∩ Xf i := ⟨hm.1, hi⟩
  rw [h.2 m i] at hxi
  simp only [Set.mem_iUnion, exists_prop] at hxi
  obtain ⟨k, ⟨hkm, hki⟩, hk⟩ := hxi
  exact (hm.2 hk hkm).trans hki

/-- **Proposition** (pages 45–50), (i) ⇔ (ii). -/
@[montpellier "156-8, 45–50"]
theorem famCondI_iff_condII (hmono : Monotone Xf) : FamCondI Xf ↔ FamCondII Xf :=
  ⟨famCondII_of_condI hmono, famCondI_of_condII⟩

/-- The intersection formula of (ii) makes the family increasing (`i = j`). -/
theorem monotone_of_condII (h : FamCondII Xf) : Monotone Xf := fun i j hij x hx => by
  have : x ∈ Xf j ∩ Xf j := by
    rw [h.2 j j]
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨i, ⟨hij, hij⟩, hx⟩
  exact this.1

/-- The margin's hypothesis `i ≤ j ⇒ X_i ⊂ X_j` cannot be dropped: on `false < true` with
`X_false = {*}`, `X_true = ∅`, (i) holds and (iii) b) fails. -/
theorem famCondI_not_condIII_without_mono :
    FamCondI (fun b : Bool => if b then (∅ : Set Unit) else Set.univ) ∧
      ¬ FamCondIII (fun b : Bool => if b then (∅ : Set Unit) else Set.univ) := by
  refine ⟨fun x _ => ⟨false, by simp [famIdx], fun i hi => Bool.false_le i⟩, fun h => ?_⟩
  have h2 := h.2 true
  have hx : () ∈ ⋃ (j : Bool) (_ : j ≤ true), famInt
      (fun b : Bool => if b then (∅ : Set Unit) else Set.univ) j := by
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨false, Bool.false_le _, by simp, ?_⟩
    simp only [mem_famBd, not_exists, not_and]
    intro j hj
    exact absurd hj (by simp)
  rw [← h2] at hx
  simp at hx

/-- The margin of page 45 (« automat. si `I` fini »): for `I` finite, `I^x` has a minimal element
and (iii) b) holds. -/
@[montpellier "156-8, 45"]
theorem famCondIII_b_of_finite [Finite I] (hmono : Monotone Xf) (i : I) :
    Xf i = ⋃ (j) (_ : j ≤ i), famInt Xf j := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun hx => ?_, fun ⟨j, hji, hx⟩ => hmono hji (famInt_subset j hx)⟩
  obtain ⟨m, hm⟩ := (Set.toFinite {k | k ∈ famIdx Xf x ∧ k ≤ i}).exists_minimal ⟨i, hx, le_rfl⟩
  refine ⟨m, hm.1.2, mem_famInt_iff.2 ⟨hm.1.1, fun k hk hkm => hm.2 ⟨hk, hkm.trans hm.1.2⟩ hkm⟩⟩

/-- The margin of page 46 (« Oui si `I` fini »): for `I` finite, β) and γ) follow from α). -/
@[montpellier "156-8, 46"]
theorem famCondIV_of_alpha_of_finite [Finite I] (hmono : Monotone Xf) (hα : FamAlpha Xf) :
    FamCondIV Xf := by
  have hcov : ∀ i x, x ∈ Xf i → ∃ k ≤ i, x ∈ famInt Xf k := fun i x hx => by
    have := famCondIII_b_of_finite hmono i ▸ hx
    simpa only [Set.mem_iUnion, exists_prop] using this
  have heq : ∀ k j x, x ∈ famInt Xf k → x ∈ famInt Xf j → k = j := fun k j x hk hj => by
    by_contra hne
    exact Set.disjoint_left.1 (hα.1 k j ⟨x, hk⟩ ⟨x, hj⟩ hne) hk hj
  refine ⟨hα, fun i j ⟨x, hxj, hxi⟩ => ?_, fun i j ⟨x, hxj⟩ hs => ?_⟩
  · obtain ⟨k, hki, hxk⟩ := hcov i x hxi
    exact (famInt_subset j).trans (hmono (heq k j x hxk hxj ▸ hki))
  · obtain ⟨k, hki, hxk⟩ := hcov i x (hs hxj)
    exact heq k j x hxk hxj ▸ hki


/-! ### The two counterexamples of pages 52 and 53 -/

section Counterexamples

/-- `A_n = N ∪ [n, ∞[` in `ℤ`, with `N = {-1} = ⋂ A_n` (page 52). -/
def seqA (n : ℕ) : Set ℤ := {k | k = -1 ∨ (n : ℤ) ≤ k}

/-- `A_∞ = {-1, -2}`, with `A_∞ ∩ A_0 = N` and `A_∞ ≠ N` (page 52). -/
def seqAinf : Set ℤ := {k | k = -1 ∨ k = -2}

/-- The family of page 52, indexed by the `A_n` (`ℕᵒᵈ`, so that `n ≤ m` means `A_n ⊂ A_m`) and an
isolated index `∞`. -/
def ex52 : ℕᵒᵈ ⊕ Unit → Set ℤ
  | .inl n => seqA n.ofDual
  | .inr _ => seqAinf

/-- The family of page 53: the same, with `A = A_∞ ∖ N = {-2}` added under `A_∞`
(`false < true` in `Bool`). -/
def ex53 : ℕᵒᵈ ⊕ Bool → Set ℤ
  | .inl n => seqA n.ofDual
  | .inr true => seqAinf
  | .inr false => {-2}

theorem lt_inl_iff {β : Type*} [PartialOrder β] {j : ℕᵒᵈ ⊕ β} {n : ℕᵒᵈ} :
    j < Sum.inl n ↔ ∃ m : ℕ, j = Sum.inl (OrderDual.toDual m) ∧ n.ofDual < m := by
  rcases j with m | b
  · simp only [Sum.inl_lt_inl_iff, Sum.inl.injEq]
    exact ⟨fun h => ⟨m.ofDual, rfl, h⟩, fun ⟨k, hk, h⟩ => hk ▸ h⟩
  · simp [Sum.not_inr_lt_inl]

theorem famInt_ex52_inl (n : ℕᵒᵈ) : famInt ex52 (Sum.inl n) = {(n.ofDual : ℤ)} := by
  ext x
  simp only [famInt, Set.mem_sdiff, mem_famBd, lt_inl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hn⟩
    simp only [ex52, seqA, Set.mem_ofPred_eq] at hx
    by_contra hne
    refine hn ⟨Sum.inl (OrderDual.toDual (n.ofDual + 1)), ⟨_, rfl, Nat.lt_succ_self _⟩, ?_⟩
    simp only [ex52, seqA, OrderDual.ofDual_toDual, Set.mem_ofPred_eq]
    push_cast
    omega
  · rintro rfl
    refine ⟨Or.inr le_rfl, ?_⟩
    rintro ⟨j, ⟨m, rfl, hm⟩, hx⟩
    simp only [ex52, seqA, OrderDual.ofDual_toDual, Set.mem_ofPred_eq] at hx
    omega

theorem famInt_ex52_inr (u : Unit) : famInt ex52 (Sum.inr u) = seqAinf := by
  ext x
  simp only [famInt, Set.mem_sdiff, mem_famBd]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rintro ⟨j, hj, -⟩
  rcases j with m | v
  · exact Sum.not_inl_lt_inr hj
  · exact lt_irrefl u (Subsingleton.elim v u ▸ Sum.inr_lt_inr_iff.1 hj)

theorem ex52_le_iff (i j : ℕᵒᵈ ⊕ Unit) : i ≤ j ↔ ex52 i ⊆ ex52 j := by
  rcases i with n | u <;> rcases j with m | v
  · simp only [Sum.inl_le_inl_iff, ex52, seqA, Set.ofPred_subset_ofPred]
    refine ⟨fun h k hk => ?_, fun h => ?_⟩
    · have : m.ofDual ≤ n.ofDual := h
      omega
    · have := h n.ofDual (Or.inr le_rfl)
      change m.ofDual ≤ n.ofDual
      omega
  · simp only [Sum.not_inl_le_inr, false_iff, ex52, seqA, seqAinf, Set.ofPred_subset_ofPred]
    intro h
    have := h n.ofDual (Or.inr le_rfl)
    omega
  · simp only [Sum.not_inr_le_inl, false_iff, ex52, seqA, seqAinf, Set.ofPred_subset_ofPred]
    intro h
    have := h (-2) (Or.inr rfl)
    omega
  · exact ⟨fun _ => le_rfl, fun _ => Sum.inr_le_inr_iff.2 (le_of_eq (Subsingleton.elim u v))⟩

/-- **Example** (page 52): `I` ordered by inclusion (`∞` isolated), every `X_i°` non-empty,
α) and γ) hold, β) fails, and so does (i) — a point of `N` lies in no least member. -/
@[montpellier "156-8, 52"]
theorem ex52_spec :
    (∀ i j, i ≤ j ↔ ex52 i ⊆ ex52 j) ∧ (∀ i, (famInt ex52 i).Nonempty) ∧ FamAlpha ex52 ∧
      FamGamma ex52 ∧ ¬ FamBeta ex52 ∧ ¬ FamCondI ex52 := by
  have hint : ∀ i, (famInt ex52 i).Nonempty := by
    rintro (n | u)
    · rw [famInt_ex52_inl]; exact Set.singleton_nonempty _
    · rw [famInt_ex52_inr]; exact ⟨-1, Or.inl rfl⟩
  have hβ : ¬ FamBeta ex52 := by
    intro h
    have := h (Sum.inl (OrderDual.toDual 0)) (Sum.inr ())
      ⟨-1, by rw [famInt_ex52_inr]; exact Or.inl rfl, Or.inl rfl⟩
    rw [famInt_ex52_inr] at this
    have h2 := this (Or.inr rfl : (-2 : ℤ) ∈ seqAinf)
    simp only [ex52, seqA, OrderDual.ofDual_toDual, Set.mem_ofPred_eq] at h2
    omega
  refine ⟨ex52_le_iff, hint, ⟨fun i j _ _ hij => ?_, ?_⟩, fun i j _ hs => ?_, hβ, fun h => hβ ?_⟩
  · rcases i with n | u <;> rcases j with m | v <;>
      simp only [famInt_ex52_inl, famInt_ex52_inr, Set.disjoint_singleton_left,
        Set.disjoint_singleton_right, Set.mem_singleton_iff, seqAinf, Set.mem_ofPred_eq]
    · intro he
      exact hij (congrArg Sum.inl (OrderDual.ofDual.injective (by omega)))
    · omega
    · omega
    · exact (hij (congrArg Sum.inr (Subsingleton.elim u v))).elim
  · ext x
    simp only [famSupp, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨i, hx⟩ => ?_, fun ⟨i, _, hx⟩ => ⟨i, famInt_subset i hx⟩⟩
    rcases i with n | u
    · simp only [ex52, seqA, Set.mem_ofPred_eq] at hx
      rcases hx with rfl | hx
      · exact ⟨Sum.inr (), hint _, by rw [famInt_ex52_inr]; exact Or.inl rfl⟩
      · refine ⟨Sum.inl (OrderDual.toDual x.toNat), hint _, ?_⟩
        rw [famInt_ex52_inl, OrderDual.ofDual_toDual, Set.mem_singleton_iff]
        omega
    · exact ⟨Sum.inr u, hint _, by rw [famInt_ex52_inr]; exact hx⟩
  · rcases j with m | v
    · rw [famInt_ex52_inl, Set.singleton_subset_iff] at hs
      rcases i with n | u
      · simp only [ex52, seqA, Set.mem_ofPred_eq] at hs
        exact Sum.inl_le_inl_iff.2 (show n.ofDual ≤ m.ofDual by omega)
      · simp only [ex52, seqAinf, Set.mem_ofPred_eq] at hs
        omega
    · rw [famInt_ex52_inr] at hs
      exact (ex52_le_iff _ _).2 hs
  · exact (famCondIV_of_condI (fun i j hij => (ex52_le_iff i j).1 hij) h).2.1

theorem famInt_ex53_inl (n : ℕᵒᵈ) : famInt ex53 (Sum.inl n) = {(n.ofDual : ℤ)} := by
  ext x
  simp only [famInt, Set.mem_sdiff, mem_famBd, lt_inl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hn⟩
    simp only [ex53, seqA, Set.mem_ofPred_eq] at hx
    by_contra hne
    refine hn ⟨Sum.inl (OrderDual.toDual (n.ofDual + 1)), ⟨_, rfl, Nat.lt_succ_self _⟩, ?_⟩
    simp only [ex53, seqA, OrderDual.ofDual_toDual, Set.mem_ofPred_eq]
    push_cast
    omega
  · rintro rfl
    refine ⟨Or.inr le_rfl, ?_⟩
    rintro ⟨j, ⟨m, rfl, hm⟩, hx⟩
    simp only [ex53, seqA, OrderDual.ofDual_toDual, Set.mem_ofPred_eq] at hx
    omega

theorem famInt_ex53_false : famInt ex53 (Sum.inr false) = {-2} := by
  ext x
  simp only [famInt, Set.mem_sdiff, mem_famBd]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rintro ⟨j, hj, -⟩
  rcases j with m | v
  · exact Sum.not_inl_lt_inr hj
  · exact absurd (Sum.inr_lt_inr_iff.1 hj) (by cases v <;> decide)

theorem famInt_ex53_true : famInt ex53 (Sum.inr true) = {-1} := by
  ext x
  simp only [famInt, Set.mem_sdiff, mem_famBd, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hn⟩
    simp only [ex53, seqAinf, Set.mem_ofPred_eq] at hx
    rcases hx with hx | hx
    · exact hx
    · exact (hn ⟨Sum.inr false, Sum.inr_lt_inr_iff.2 Bool.false_lt_true, hx⟩).elim
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rintro ⟨j, hj, hx⟩
    rcases j with m | v
    · exact Sum.not_inl_lt_inr hj
    · have hv : v = false := by
        have := Sum.inr_lt_inr_iff.1 hj
        revert this; cases v <;> decide
      subst hv
      simp [ex53] at hx

theorem ex53_le_iff (i j : ℕᵒᵈ ⊕ Bool) : i ≤ j ↔ ex53 i ⊆ ex53 j := by
  rcases i with n | u <;> rcases j with m | v
  · simp only [Sum.inl_le_inl_iff, ex53, seqA, Set.ofPred_subset_ofPred]
    refine ⟨fun h k hk => ?_, fun h => ?_⟩
    · have : m.ofDual ≤ n.ofDual := h
      omega
    · have := h n.ofDual (Or.inr le_rfl)
      change m.ofDual ≤ n.ofDual
      omega
  · simp only [Sum.not_inl_le_inr, false_iff]
    intro h
    have := h (Or.inr le_rfl : ((n.ofDual : ℕ) : ℤ) ∈ seqA n.ofDual)
    cases v <;> simp [ex53, seqAinf] at this
  · simp only [Sum.not_inr_le_inl, false_iff]
    intro h
    have h2 : (-2 : ℤ) ∈ ex53 (Sum.inr u) := by cases u <;> simp [ex53, seqAinf]
    have := h h2
    simp only [ex53, seqA, Set.mem_ofPred_eq] at this
    omega
  · rw [Sum.inr_le_inr_iff]
    cases u <;> cases v <;> simp [ex53, seqAinf]

/-- **Example** (page 53), « moins idiot »: `I` ordered by inclusion, every `X_i°` non-empty,
α) and β) hold, γ) fails: `A_∞° = N ⊂ A_0` but `A_∞ ⊄ A_0`. -/
@[montpellier "156-8, 53"]
theorem ex53_spec :
    (∀ i j, i ≤ j ↔ ex53 i ⊆ ex53 j) ∧ (∀ i, (famInt ex53 i).Nonempty) ∧ FamAlpha ex53 ∧
      FamBeta ex53 ∧ ¬ FamGamma ex53 := by
  have hint : ∀ i, ∃ p, famInt ex53 i = {p} := by
    rintro (n | (_ | _))
    · exact ⟨_, famInt_ex53_inl n⟩
    · exact ⟨_, famInt_ex53_false⟩
    · exact ⟨_, famInt_ex53_true⟩
  refine ⟨ex53_le_iff, fun i => ?_, ⟨fun i j _ _ hij => ?_, ?_⟩, fun i j hn => ?_, fun h => ?_⟩
  · obtain ⟨p, hp⟩ := hint i
    exact hp ▸ Set.singleton_nonempty p
  · rcases i with n | (_ | _) <;> rcases j with m | (_ | _) <;>
      simp only [famInt_ex53_inl, famInt_ex53_true, famInt_ex53_false,
        Set.disjoint_singleton] <;> try omega
    · intro he
      exact hij (congrArg Sum.inl (OrderDual.ofDual.injective (by omega)))
    all_goals exact (hij rfl).elim
  · ext x
    simp only [famSupp, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨i, hx⟩ => ?_, fun ⟨i, _, hx⟩ => ⟨i, famInt_subset i hx⟩⟩
    have hne : ∀ i, (famInt ex53 i).Nonempty := fun i =>
      let ⟨p, hp⟩ := hint i; hp ▸ Set.singleton_nonempty p
    rcases i with n | (_ | _)
    · simp only [ex53, seqA, Set.mem_ofPred_eq] at hx
      rcases hx with rfl | hx
      · exact ⟨Sum.inr true, hne _, by rw [famInt_ex53_true]; rfl⟩
      · refine ⟨Sum.inl (OrderDual.toDual x.toNat), hne _, ?_⟩
        rw [famInt_ex53_inl, OrderDual.ofDual_toDual, Set.mem_singleton_iff]
        omega
    · exact ⟨Sum.inr false, hne _, by rw [famInt_ex53_false]; exact hx⟩
    · simp only [ex53, seqAinf, Set.mem_ofPred_eq] at hx
      rcases hx with rfl | rfl
      · exact ⟨Sum.inr true, hne _, by rw [famInt_ex53_true]; rfl⟩
      · exact ⟨Sum.inr false, hne _, by rw [famInt_ex53_false]; rfl⟩
  · obtain ⟨p, hp⟩ := hint j
    rw [hp] at hn ⊢
    obtain ⟨x, hx1, hx2⟩ := hn
    rw [Set.mem_singleton_iff] at hx1
    exact Set.singleton_subset_iff.2 (hx1 ▸ hx2)
  · have := h (Sum.inl (OrderDual.toDual 0)) (Sum.inr true)
      (by rw [famInt_ex53_true]; exact Set.singleton_nonempty _)
      (by rw [famInt_ex53_true, Set.singleton_subset_iff]; exact Or.inl rfl)
    exact Sum.not_inr_le_inl this

end Counterexamples

end IndexedSets

/-! ## Exact support functions (pages 66 to 72) -/

section SupportFunction

variable {M P : Type*} {le ref dis : M → M → Prop}

/-- `|∂X| = ⋃_{Y < X} |Y|` (page 67). -/
@[montpellier "156-8, 67"]
def suppBd (le : M → M → Prop) (s : M → Set P) (X : M) : Set P :=
  ⋃ (Y) (_ : le Y X ∧ Y ≠ X), s Y

/-- `|X|° = |X| ∖ |∂X|` (page 67). -/
@[montpellier "156-8, 67"]
def suppInt (le : M → M → Prop) (s : M → Set P) (X : M) : Set P := s X \ suppBd le s X

/-- An *exact support function* (pages 67 and 69–70): conditions (i)–(iv) of page 67. -/
@[montpellier "156-8, 67"]
structure IsExactSupport (le ref dis : M → M → Prop) (s : M → Set P) : Prop where
  /-- (i) `X ≪ Y ⇒ |X| ⊂ |Y|` (written `|X| ≤ |Y|` on the page). -/
  i_ref : ∀ X Y, ref X Y → s X ⊆ s Y
  /-- (ii) `X |∘| Y ⇒ |X|° ∩ |Y|° = ∅`. -/
  ii_dis : ∀ X Y, dis X Y → Disjoint (suppInt le s X) (suppInt le s Y)
  /-- (iii) `|X|° ≠ ∅`. -/
  iii_nonempty : ∀ X, (suppInt le s X).Nonempty
  /-- (iv) `|X| = ⋃_{Y ≤ X} |Y|°`. -/
  iv_cover : ∀ X, s X = ⋃ (Y) (_ : le Y X), suppInt le s Y

/-- The faces `X̃ = {Y | Y ≤ X}` of `X`, ordered by `≤`. -/
abbrev facesOrder (h : IsMagasin le ref dis) (X : M) : PartialOrder {Y // le Y X} where
  le A B := le A.val B.val
  le_refl A := h.le_refl _
  le_trans _ _ _ := h.le_trans _ _ _
  le_antisymm _ _ h1 h2 := Subtype.ext (h.le_antisymm _ _ h1 h2)

/-- The open cell of `|Y|` in the family `(|Z|)_{Z ∈ X̃}` is `|Y|°` (page 68). -/
theorem famInt_faces (h : IsMagasin le ref dis) (s : M → Set P) (X : M) (Y : {Y // le Y X}) :
    letI := facesOrder h X
    famInt (fun Z : {Y // le Y X} => s Z.val) Y = suppInt le s Y.val := by
  let := facesOrder h X
  ext x
  simp only [famInt, suppInt, Set.mem_sdiff, mem_famBd, suppBd, Set.mem_iUnion, exists_prop,
    and_congr_right_iff]
  intro _
  refine not_congr ⟨fun ⟨Z, hZ, hx⟩ => ⟨Z.val, ⟨hZ.le, fun he => hZ.ne (Subtype.ext he)⟩, hx⟩,
    fun ⟨Z, ⟨hZY, hne⟩, hx⟩ => ⟨⟨Z, h.le_trans _ _ _ hZY Y.property⟩,
      lt_of_le_of_ne hZY fun he => hne (congrArg Subtype.val he), hx⟩⟩

/-- A *homomorphism of magasins* `𝓜 → Figél(P)` (pages 66–68), through the map `X ↦ |X|` that
determines it (`f(X) = {|Y| | Y ∈ X̃}`, formula (α) of page 66), with the relations of
`Figél(P)` as the page translates them: `f(X)` is a figure of sets indexed by `X̃` (increasing,
condition (i) of page 45, non-empty open cells, Corollary 2 of page 48), `f` preserves
`|∘|` (disjoint open cells) and `≪̊` (`|X|° ⊂ |Y|°`, page 68). -/
structure IsFigElHom (h : IsMagasin le ref dis) (s : M → Set P) : Prop where
  /-- `Y ≤ X ⇒ |Y| ⊂ |X|`, so that `f` is increasing and `f(X)` is an increasing family. -/
  mono : ∀ X Y, le X Y → s X ⊆ s Y
  /-- Condition (i) of page 45 for the family `(|Y|)_{Y ∈ X̃}`. -/
  fig : ∀ X, letI := facesOrder h X; FamCondI (fun Y : {Y // le Y X} => s Y.val)
  /-- Non-empty open cells. -/
  int_nonempty : ∀ X, (suppInt le s X).Nonempty
  /-- `X ≪̊ Y ⇒ f(X) ≪̊ f(Y)`, i.e. `|X|° ⊂ |Y|°` (page 68). -/
  b_intLe : ∀ X Y, IntLe le ref X Y → suppInt le s X ⊆ suppInt le s Y
  /-- `X |∘| Y ⇒ f(X) |∘| f(Y)`, i.e. `|X|° ∩ |Y|° = ∅`. -/
  c_dis : ∀ X Y, dis X Y → Disjoint (suppInt le s X) (suppInt le s Y)

theorem condIII_faces_iff (h : IsMagasin le ref dis) (s : M → Set P) (X : M) :
    (letI := facesOrder h X; FamCondIII (fun Y : {Y // le Y X} => s Y.val)) ↔
      (∀ Y Z, le Y X → le Z X → Y ≠ Z → Disjoint (suppInt le s Y) (suppInt le s Z)) ∧
        ∀ Y, le Y X → s Y = ⋃ (Z) (_ : le Z Y), suppInt le s Z := by
  let := facesOrder h X
  simp only [FamCondIII, famInt_faces]
  refine and_congr
    ⟨fun H Y Z hY hZ hne => H ⟨Y, hY⟩ ⟨Z, hZ⟩ fun he => hne (congrArg Subtype.val he),
    fun H A B hne => H A.val B.val A.property B.property fun he => hne (Subtype.ext he)⟩
    ⟨fun H Y hY => ?_, fun H A => ?_⟩
  · rw [H ⟨Y, hY⟩]
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨Z, hZ, hx⟩ => ⟨Z.val, hZ, hx⟩,
      fun ⟨Z, hZ, hx⟩ => ⟨⟨Z, h.le_trans _ _ _ hZ hY⟩, hZ, hx⟩⟩
  · rw [H A.val A.property]
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨Z, hZ, hx⟩ => ⟨⟨Z, h.le_trans _ _ _ hZ A.property⟩, hZ, hx⟩,
      fun ⟨Z, hZ, hx⟩ => ⟨Z.val, hZ, hx⟩⟩

/-- Page 68–69: under (i), (ii), (iv), `X ≪̊ Y ⇒ |X|° ⊂ |Y|°` — « on a gagné ! ». -/
@[montpellier "156-8, 68–69"]
theorem suppInt_subset_of_intLe (h : IsMagasin le ref dis) {s : M → Set P}
    (hs : IsExactSupport le ref dis s) {X Y : M} (hXY : IntLe le ref X Y) :
    suppInt le s X ⊆ suppInt le s Y := by
  intro x hx
  refine ⟨hs.i_ref X Y hXY.1 hx.1, ?_⟩
  simp only [suppBd, Set.mem_iUnion, exists_prop, not_exists, not_and]
  intro Z ⟨hZY, hne⟩ hxZ
  rw [hs.iv_cover Z] at hxZ
  simp only [Set.mem_iUnion, exists_prop] at hxZ
  obtain ⟨W, hWZ, hxW⟩ := hxZ
  have hWY : le W Y := h.le_trans _ _ _ hWZ hZY
  have hWne : W ≠ Y := fun he => hne (h.le_antisymm _ _ hZY (he ▸ hWZ))
  have hdis : dis W X := h.mag3 W Y W X (h.mag4 Y W Y hWY (h.le_refl Y) hWne)
    (intLe_refl h W) hXY
  exact Set.disjoint_left.1 (hs.ii_dis W X hdis) hxW hx

/-- **Théorème** (page 69): the homomorphisms `𝓜 → Figél(P)` correspond to the exact support
functions, the maps `X ↦ |X|` satisfying (i)–(iv) of page 67. -/
@[montpellier "156-8, 69"]
theorem theoreme_p69 (h : IsMagasin le ref dis) (s : M → Set P) :
    IsExactSupport le ref dis s ↔ IsFigElHom h s := by
  constructor
  · intro hs
    refine ⟨fun X Y hXY => hs.i_ref X Y (h.le_ref X Y hXY), fun X => ?_, hs.iii_nonempty,
      fun X Y hXY => suppInt_subset_of_intLe h hs hXY, hs.ii_dis⟩
    let := facesOrder h X
    refine famCondI_of_condIII ((condIII_faces_iff h s X).2 ⟨fun Y Z hY hZ hne => ?_,
      fun Y _ => hs.iv_cover Y⟩)
    exact hs.ii_dis Y Z (h.mag4 X Y Z hY hZ hne)
  · intro hf
    have hcov : ∀ X, s X = ⋃ (Y) (_ : le Y X), suppInt le s Y := fun X => by
      let := facesOrder h X
      have hmono : Monotone (fun Y : {Y // le Y X} => s Y.val) := fun A B hAB =>
        hf.mono A.val B.val hAB
      exact ((condIII_faces_iff h s X).1 (famCondIII_of_condI hmono (hf.fig X))).2 X
        (h.le_refl X)
    refine ⟨fun X Y hXY => ?_, hf.c_dis, hf.int_nonempty, hcov⟩
    rw [hcov X]
    simp only [Set.iUnion_subset_iff]
    intro Z hZX
    obtain ⟨Y', hY'Y, hZY'⟩ := exists_intLe h (h.ref_trans _ _ _ (h.le_ref _ _ hZX) hXY)
    exact (hf.b_intLe Z Y' hZY').trans (Set.sdiff_subset.trans (hf.mono Y' Y hY'Y))

/-- Page 68: a homomorphism induces an isomorphism of `X̃` onto `f(X)` (Corollary 2 of page 48):
for faces `Y`, `Z` of `X`, `|Y| ⊂ |Z| ⇔ Y ≤ Z`. -/
@[montpellier "156-8, 68"]
theorem figElHom_faces (h : IsMagasin le ref dis) {s : M → Set P} (hf : IsFigElHom h s)
    {X Y Z : M} (hY : le Y X) (hZ : le Z X) : s Y ⊆ s Z ↔ le Y Z := by
  let := facesOrder h X
  have hmono : Monotone (fun Y : {Y // le Y X} => s Y.val) := fun A B hAB =>
    hf.mono A.val B.val hAB
  exact fam_cor2 hmono (hf.fig X) (fun A => by rw [famInt_faces]; exact hf.int_nonempty _)
    ⟨Y, hY⟩ ⟨Z, hZ⟩

/-- A *normalised* support function (page 70): the `|X|` cover `P` and separate its points. -/
@[montpellier "156-8, 70"]
def IsNormalisedSupport (s : M → Set P) : Prop :=
  (⋃ X, s X) = Set.univ ∧ ∀ p q, (∀ X, p ∈ s X ↔ q ∈ s X) → p = q

/-- A *faithful* support function (page 70), (ii fid): `X |∘| Y ⇔ |X|° ∩ |Y|° = ∅`. -/
@[montpellier "156-8, 70"]
def IsFaithfulSupport (le dis : M → M → Prop) (s : M → Set P) : Prop :=
  ∀ X Y, dis X Y ↔ Disjoint (suppInt le s X) (suppInt le s Y)

/-- **Example 3** (page 72): in a trivial magasin, `|X| = X̃` is a faithful exact support
function, with `|X|° = {X}`. -/
@[montpellier "156-8, 72"]
theorem trivial_exactSupport {N : Type*} [PartialOrder N] :
    IsExactSupport (· ≤ ·) (· ≤ ·) (· ≠ ·) (fun X : N => Set.Iic X) ∧
      IsFaithfulSupport (· ≤ ·) (· ≠ ·) (fun X : N => Set.Iic X) ∧
      ∀ X : N, suppInt (· ≤ ·) (fun X : N => Set.Iic X) X = {X} := by
  have hint : ∀ X : N, suppInt (· ≤ ·) (fun X : N => Set.Iic X) X = {X} := fun X => by
    ext Y
    simp only [suppInt, suppBd, Set.mem_sdiff, Set.mem_Iic, Set.mem_iUnion, exists_prop,
      not_exists, not_and, Set.mem_singleton_iff]
    refine ⟨fun ⟨hYX, hn⟩ => by_contra fun hne => hn Y ⟨hYX, hne⟩ le_rfl, ?_⟩
    rintro rfl
    exact ⟨le_rfl, fun Z ⟨hZ, hne⟩ hYZ => hne (le_antisymm hZ hYZ)⟩
  refine ⟨⟨fun X Y hXY => Set.Iic_subset_Iic.2 hXY, fun X Y hne => ?_, fun X => ?_,
    fun X => ?_⟩, fun X Y => ?_, hint⟩
  · rw [hint, hint]; exact Set.disjoint_singleton.2 hne
  · rw [hint]; exact Set.singleton_nonempty X
  · ext Y
    simp only [hint, Set.mem_Iic, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      exists_eq_right']
  · rw [hint, hint, Set.disjoint_singleton]

end SupportFunction

/-! ## Interior supports (pages 73 to 77) -/

section InteriorSupports

variable {M : Type*} (dis : M → M → Prop)

/-- `cosupp°(A) = {Y | A |∘| Y}` (page 73). -/
@[montpellier "156-8, 73"]
def cosuppM (A : Set M) : Set M := {Y | ∀ X ∈ A, dis X Y}

/-- `supp°(A) = cosupp°(cosupp°(A))` (page 73). -/
@[montpellier "156-8, 73"]
def suppM (A : Set M) : Set M := cosuppM dis (cosuppM dis A)

/-- A `|∘|`-support (page 73): `A = supp°(A)`; `Σ_𝓜` is the set of them (page 75). -/
@[montpellier "156-8, 73"]
def IsSupportM (A : Set M) : Prop := suppM dis A = A

variable {dis}

theorem cosuppM_antitone {A B : Set M} (h : A ⊆ B) : cosuppM dis B ⊆ cosuppM dis A :=
  fun _ hY X hX => hY X (h hX)

theorem suppM_mono {A B : Set M} (h : A ⊆ B) : suppM dis A ⊆ suppM dis B :=
  cosuppM_antitone (cosuppM_antitone h)

theorem subset_suppM (hsymm : ∀ X Y, dis X Y → dis Y X) (A : Set M) : A ⊆ suppM dis A :=
  fun X hX _ hY => hsymm _ _ (hY X hX)

theorem cosuppM_suppM (hsymm : ∀ X Y, dis X Y → dis Y X) (A : Set M) :
    cosuppM dis (suppM dis A) = cosuppM dis A :=
  Set.Subset.antisymm (cosuppM_antitone (subset_suppM hsymm A)) (subset_suppM hsymm _)

theorem isSupportM_suppM (hsymm : ∀ X Y, dis X Y → dis Y X) (A : Set M) :
    IsSupportM dis (suppM dis A) := by
  rw [IsSupportM, suppM, cosuppM_suppM hsymm]
  rfl

theorem isSupportM_cosuppM (hsymm : ∀ X Y, dis X Y → dis Y X) (A : Set M) :
    IsSupportM dis (cosuppM dis A) := by
  exact cosuppM_suppM hsymm A

/-- Page 73: `cosupp°(⋃ A_i) = ⋂ cosupp°(A_i)`, `cosupp°(∅) = 𝓜`, `cosupp°(𝓜) = ∅`. -/
@[montpellier "156-8, 73"]
theorem cosuppM_iUnion {ι : Sort*} (A : ι → Set M) :
    cosuppM dis (⋃ i, A i) = ⋂ i, cosuppM dis (A i) := by
  ext Y
  simp only [cosuppM, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun h i X hX => h X ⟨i, hX⟩, fun h X ⟨i, hX⟩ => h i X hX⟩

@[montpellier "156-8, 73"]
theorem cosuppM_empty : cosuppM dis (∅ : Set M) = Set.univ :=
  Set.eq_univ_of_forall fun _ _ h => h.elim

@[montpellier "156-8, 73"]
theorem cosuppM_univ (hirr : ∀ X, ¬ dis X X) : cosuppM dis (Set.univ : Set M) = ∅ :=
  Set.eq_empty_of_forall_notMem fun Y hY => hirr Y (hY Y trivial)

/-- Page 75: the supports are stable under arbitrary intersections (Inf in `Σ_𝓜`). -/
@[montpellier "156-8, 75"]
theorem isSupportM_iInter (hsymm : ∀ X Y, dis X Y → dis Y X) {ι : Sort*} {S : ι → Set M}
    (hS : ∀ i, IsSupportM dis (S i)) : IsSupportM dis (⋂ i, S i) := by
  refine Set.Subset.antisymm (fun X hX => Set.mem_iInter.2 fun i => ?_) (subset_suppM hsymm _)
  rw [← hS i]
  exact suppM_mono (Set.iInter_subset _ i) hX

/-- Page 75: `Sup S_i = supp°(⋃ S_i)`; in particular `supp°(⋃ A_i) = supp°(⋃ supp°(A_i))`. -/
@[montpellier "156-8, 75"]
theorem suppM_iUnion_suppM (hsymm : ∀ X Y, dis X Y → dis Y X) {ι : Sort*} (A : ι → Set M) :
    suppM dis (⋃ i, A i) = suppM dis (⋃ i, suppM dis (A i)) := by
  change cosuppM dis (cosuppM dis _) = cosuppM dis (cosuppM dis _)
  rw [cosuppM_iUnion, cosuppM_iUnion]
  simp_rw [cosuppM_suppM hsymm]

/-- Page 75: `S ↦ cosupp°(S)` is an involution of `Σ_𝓜`. -/
@[montpellier "156-8, 75"]
theorem cosuppM_cosuppM_of_isSupportM {S : Set M} (hS : IsSupportM dis S) :
    cosuppM dis (cosuppM dis S) = S := hS

/-- Page 73: a support is closed under `≪̊` (by Mag 3). -/
@[montpellier "156-8, 73"]
theorem IsSupportM.intLe_mem {le ref : M → M → Prop} (h : IsMagasin le ref dis) {S : Set M}
    (hS : IsSupportM dis S) {X X' : M} (hX : X ∈ S) (hX' : IntLe le ref X' X) : X' ∈ S := by
  rw [← hS] at hX ⊢
  exact fun Z hZ => h.mag3 Z X Z X' (hX Z hZ) (intLe_refl h Z) hX'

/-! ### The formal statement of page 77 -/

variable {L : Type*} {R : L → L → Prop} {o : M → Set L} {ι : L → M}

/-- `Omb°(A) = ⋃_{X ∈ A} o(X)` (page 76). -/
@[montpellier "156-8, 76"]
def ombO (o : M → Set L) (A : Set M) : Set L := ⋃ X ∈ A, o X

/-- `φ(A) = {X | o(X) ⊂ A}` (page 77). -/
@[montpellier "156-8, 77"]
def phiO (o : M → Set L) (A : Set L) : Set M := {X | o X ⊆ A}

theorem cosuppM_eq_phiO (hdis : ∀ X Y, dis X Y ↔ ∀ x ∈ o X, ∀ y ∈ o Y, R x y) (A : Set M) :
    cosuppM dis A = phiO o (cosuppM R (ombO o A)) := by
  ext Y
  simp only [cosuppM, phiO, ombO, hdis, Set.mem_ofPred_eq, Set.subset_def, Set.mem_iUnion,
    exists_prop]
  exact ⟨fun h y hy x ⟨X, hX, hx⟩ => h X hX x hx y hy, fun h X hX x hx y hy => h y hy x ⟨X, hX, hx⟩⟩

theorem preimage_phiO (hι : ∀ x, o (ι x) = {x}) (A : Set L) : ι ⁻¹' phiO o A = A := by
  ext x
  simp [phiO, hι]

theorem ombO_phiO (hι : ∀ x, o (ι x) = {x}) (A : Set L) : ombO o (phiO o A) = A := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · simp only [ombO, phiO, Set.iUnion_subset_iff]
    exact fun _ h => h
  · simp only [ombO, phiO, Set.mem_iUnion, exists_prop]
    exact ⟨ι x, by rw [Set.mem_ofPred_eq, hι]; exact Set.singleton_subset_iff.2 hx,
      by rw [hι]; rfl⟩

theorem ombO_image (hι : ∀ x, o (ι x) = {x}) (A : Set L) : ombO o (ι '' A) = A := by
  ext x
  simp [ombO, hι]

theorem suppM_eq_phiO (hdis : ∀ X Y, dis X Y ↔ ∀ x ∈ o X, ∀ y ∈ o Y, R x y)
    (hι : ∀ x, o (ι x) = {x}) (A : Set M) :
    suppM dis A = phiO o (suppM R (ombO o A)) := by
  rw [suppM, cosuppM_eq_phiO hdis (cosuppM dis A), cosuppM_eq_phiO hdis A, ombO_phiO hι]
  rfl

/-- Page 76: `cosupp°_𝓜(A) = cosupp°_𝓜(Omb°(A))`. -/
@[montpellier "156-8, 76"]
theorem cosuppM_ombO (hdis : ∀ X Y, dis X Y ↔ ∀ x ∈ o X, ∀ y ∈ o Y, R x y)
    (hι : ∀ x, o (ι x) = {x}) (A : Set M) :
    cosuppM dis A = cosuppM dis (ι '' ombO o A) := by
  rw [cosuppM_eq_phiO hdis, cosuppM_eq_phiO hdis, ombO_image hι]

/-- Page 76: `cosupp°_𝓜(A) ∩ 𝓛 = cosupp°_𝓛(Omb°(A))` (the page writes `Omb`, the line before
`Omb°`). -/
@[montpellier "156-8, 76"]
theorem preimage_cosuppM (hdis : ∀ X Y, dis X Y ↔ ∀ x ∈ o X, ∀ y ∈ o Y, R x y)
    (hι : ∀ x, o (ι x) = {x}) (A : Set M) :
    ι ⁻¹' cosuppM dis A = cosuppM R (ombO o A) := by
  rw [cosuppM_eq_phiO hdis, preimage_phiO hι]

/-- `supp°_𝓜(A) ∩ 𝓛 = supp°_𝓛(Omb°(A))`. -/
theorem preimage_suppM (hdis : ∀ X Y, dis X Y ↔ ∀ x ∈ o X, ∀ y ∈ o Y, R x y)
    (hι : ∀ x, o (ι x) = {x}) (A : Set M) :
    ι ⁻¹' suppM dis A = suppM R (ombO o A) := by
  rw [suppM_eq_phiO hdis hι, preimage_phiO hι]

/-- Page 76, the conjectured formula « `supp°_𝓜(A) =? {X | Omb° X ⊂ A}` », for `A ∈ Σ_𝓛`. -/
@[montpellier "156-8, 76"]
theorem suppM_image_eq_phiO (hdis : ∀ X Y, dis X Y ↔ ∀ x ∈ o X, ∀ y ∈ o Y, R x y)
    (hι : ∀ x, o (ι x) = {x}) {A : Set L} (hA : IsSupportM R A) :
    suppM dis (ι '' A) = phiO o A := by
  rw [suppM_eq_phiO hdis hι, ombO_image hι, hA]

theorem isSupportM_phiO (hdis : ∀ X Y, dis X Y ↔ ∀ x ∈ o X, ∀ y ∈ o Y, R x y)
    (hι : ∀ x, o (ι x) = {x}) {A : Set L} (hA : IsSupportM R A) :
    IsSupportM dis (phiO o A) := by
  rw [IsSupportM, suppM_eq_phiO hdis hι, ombO_phiO hι, hA]

theorem isSupportM_preimage (hR : ∀ x y, R x y → R y x)
    (hdis : ∀ X Y, dis X Y ↔ ∀ x ∈ o X, ∀ y ∈ o Y, R x y)
    (hι : ∀ x, o (ι x) = {x}) {S : Set M} (hS : IsSupportM dis S) :
    IsSupportM R (ι ⁻¹' S) ∧ phiO o (ι ⁻¹' S) = S := by
  have h1 : ι ⁻¹' S = suppM R (ombO o S) := by
    conv_lhs => rw [← hS]
    exact preimage_suppM hdis hι S
  refine ⟨h1 ▸ isSupportM_suppM hR _, ?_⟩
  rw [h1, ← suppM_eq_phiO hdis hι, hS]

/-- The formal statement of page 77: `A ↦ φ(A) = {X | o(X) ⊂ A}` and `S ↦ S ∩ 𝓛` are inverse
isomorphisms of ordered sets `Σ_𝓛 ≃ Σ_𝓜`, … -/
@[montpellier "156-8, 77"]
def sigmaIsoO (hR : ∀ x y, R x y → R y x) (hdis : ∀ X Y, dis X Y ↔ ∀ x ∈ o X, ∀ y ∈ o Y, R x y)
    (hι : ∀ x, o (ι x) = {x}) :
    {A : Set L // IsSupportM R A} ≃o {S : Set M // IsSupportM dis S} where
  toFun A := ⟨phiO o A.val, isSupportM_phiO hdis hι A.property⟩
  invFun S := ⟨ι ⁻¹' S.val, (isSupportM_preimage hR hdis hι S.property).1⟩
  left_inv A := Subtype.ext (preimage_phiO hι A.val)
  right_inv S := Subtype.ext (isSupportM_preimage hR hdis hι S.property).2
  map_rel_iff' {A B} := by
    change phiO o A.val ⊆ phiO o B.val ↔ A.val ⊆ B.val
    refine ⟨fun h => ?_, fun h _ hX => (hX.trans h : _)⟩
    rw [← preimage_phiO hι A.val, ← preimage_phiO hι B.val]
    exact Set.preimage_mono h

/-- … which exchange the complements `cosupp°` (page 77). -/
@[montpellier "156-8, 77"]
theorem phiO_cosuppM (hdis : ∀ X Y, dis X Y ↔ ∀ x ∈ o X, ∀ y ∈ o Y, R x y)
    (hι : ∀ x, o (ι x) = {x}) (A : Set L) :
    phiO o (cosuppM R A) = cosuppM dis (phiO o A) := by
  rw [cosuppM_eq_phiO hdis, ombO_phiO hι]

end InteriorSupports

/-! ### Supports and lieux (pages 75 to 77) -/

section Lieux

variable {M : Type*} {le ref dis : M → M → Prop}

/-- The lieux interior to `X`, `Omb°(X) ∩ 𝓛` (page 76). -/
def lieuxInt (le ref : M → M → Prop) (X : M) : Set {x // IsLieu ref x} :=
  {x | IntLe le ref x.val X}

/-- The relation `|∘|` restricted to the lieux. -/
def disL (dis : M → M → Prop) (x y : {x // IsLieu ref x}) : Prop := dis x.val y.val

theorem lieuxInt_lieu (h : IsMagasin le ref dis) (x : {x // IsLieu ref x}) :
    lieuxInt le ref x.val = {x} := by
  ext y
  simp only [lieuxInt, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun hy => Subtype.ext (x.property y.val hy.1), fun hy => hy ▸ intLe_refl h _⟩

/-- Strict divisibility (Mag L 2) with Mag 3: `X |∘| Y` iff every lieu interior to `X` is
disjoint from every lieu interior to `Y`. -/
theorem dis_iff_lieuxInt (h : IsMagasin le ref dis) (h2 : MagL2 le ref dis) (X Y : M) :
    dis X Y ↔ ∀ x ∈ lieuxInt le ref X, ∀ y ∈ lieuxInt le ref Y, disL dis x y :=
  ⟨fun hXY x hx y hy => h.mag3 X Y x.val y.val hXY hx hy,
    fun H => h2 X Y fun x y hx hxX hy hyY => H ⟨x, hx⟩ hxX ⟨y, hy⟩ hyY⟩

/-- Page 75: on the lieux, `∥` is `|∘|`. -/
@[montpellier "156-8, 75"]
theorem par_iff_dis_of_isLieu (h : IsMagasin le ref dis) {x y : M} (hx : IsLieu ref x)
    (hy : IsLieu ref y) : Par le dis x y ↔ dis x y :=
  ⟨fun H => H x y (h.le_refl x) (h.le_refl y), fun H x' y' hx' hy' => by
    rw [hx x' (h.le_ref _ _ hx'), hy y' (h.le_ref _ _ hy')]
    exact H⟩

/-- **Proposition** (pages 76–77): for `𝓜` strictly divisible (Mag L 2), `S ↦ S ∩ 𝓛` and
`A ↦ {X | Omb°(X) ⊂ A}` are inverse isomorphisms of ordered sets `Σ_𝓜 ≃ Σ_𝓛`. -/
@[montpellier "156-8, 76–77"]
def sigmaIsoLieux (h : IsMagasin le ref dis) (h2 : MagL2 le ref dis) :
    {A : Set {x // IsLieu ref x} // IsSupportM (disL dis) A} ≃o {S : Set M // IsSupportM dis S} :=
  sigmaIsoO (fun _ _ hxy => h.dis_symm _ _ hxy) (dis_iff_lieuxInt h h2) (lieuxInt_lieu h)

/-- The Proposition of pages 76–77, as formulas: for every part `A` of `𝓜`,
`cosupp°_𝓜(A) = cosupp°_𝓜(Omb°(A))` and `cosupp°_𝓜(A) ∩ 𝓛 = cosupp°_𝓛(Omb°(A))`; for
`A ∈ Σ_𝓛`, `supp°_𝓜(A) = {X | Omb°(X) ⊂ A}`; and the bijection exchanges the complements. -/
@[montpellier "156-8, 76–77"]
theorem prop_p76 (h : IsMagasin le ref dis) (h2 : MagL2 le ref dis) :
    (∀ A : Set M, cosuppM dis A = cosuppM dis (Subtype.val '' ombO (lieuxInt le ref) A)) ∧
    (∀ A : Set M, Subtype.val ⁻¹' cosuppM dis A = cosuppM (disL dis) (ombO (lieuxInt le ref) A)) ∧
    (∀ A, IsSupportM (disL dis) A →
      suppM dis (Subtype.val '' A) = {X | lieuxInt le ref X ⊆ A}) ∧
    (∀ A, IsSupportM (disL dis) A →
      {X | lieuxInt le ref X ⊆ cosuppM (disL dis) A} = cosuppM dis {X | lieuxInt le ref X ⊆ A}) :=
  ⟨cosuppM_ombO (dis_iff_lieuxInt h h2) (lieuxInt_lieu h),
    preimage_cosuppM (dis_iff_lieuxInt h h2) (lieuxInt_lieu h),
    fun _ hA => suppM_image_eq_phiO (dis_iff_lieuxInt h h2) (lieuxInt_lieu h) hA,
    fun A _ => phiO_cosuppM (dis_iff_lieuxInt h h2) (lieuxInt_lieu h) A⟩

/-- In the quasi-ensembliste case every part of `𝓛` is a support of `𝓛`. -/
theorem isSupportM_of_quasi (h : IsMagasin le ref dis)
    (hq : ∀ x y : {x // IsLieu ref x}, x ≠ y → disL dis x y) (A : Set {x // IsLieu ref x}) :
    IsSupportM (disL dis) A := by
  have hc : ∀ B, cosuppM (disL dis) B = Bᶜ := fun B => by
    ext y
    simp only [cosuppM, Set.mem_ofPred_eq, Set.mem_compl_iff]
    exact ⟨fun H hy => h.dis_irrefl _ (H y hy), fun hy x hx => hq x y fun he => hy (he ▸ hx)⟩
  rw [IsSupportM, suppM, hc, hc, compl_compl]

/-- **Corollary** (page 77): in the quasi-ensembliste case (`∥` is `≠` on `𝓛`),
`Σ_𝓜 ≃ 𝔓(𝓛)`, … -/
@[montpellier "156-8, 77"]
def sigmaIsoQuasi (h : IsMagasin le ref dis) (h2 : MagL2 le ref dis)
    (hq : ∀ x y : {x // IsLieu ref x}, x ≠ y → disL dis x y) :
    Set {x // IsLieu ref x} ≃o {S : Set M // IsSupportM dis S} :=
  ({ toFun := fun A => ⟨A, isSupportM_of_quasi h hq A⟩
     invFun := Subtype.val
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_rel_iff' := Iff.rfl } : Set {x // IsLieu ref x} ≃o
      {A : Set {x // IsLieu ref x} // IsSupportM (disL dis) A}).trans (sigmaIsoLieux h h2)

/-- … and `supp°(A)` is identified with `Omb°(A)`: `supp°(A) ∩ 𝓛 = Omb°(A)` (page 77). -/
@[montpellier "156-8, 77"]
theorem preimage_suppM_quasi (h : IsMagasin le ref dis) (h2 : MagL2 le ref dis)
    (hq : ∀ x y : {x // IsLieu ref x}, x ≠ y → disL dis x y) (A : Set M) :
    Subtype.val ⁻¹' suppM dis A = ombO (lieuxInt le ref) A := by
  rw [preimage_suppM (dis_iff_lieuxInt h h2) (lieuxInt_lieu h)]
  exact isSupportM_of_quasi h hq _

end Lieux

/-! ## Constructible supports and full faithfulness (pages 81 to 86) -/

section FullyFaithful

variable {M P : Type*} {le ref dis : M → M → Prop} {s : M → Set P}

/-- `|A|° = φ(A) = ⋃_{X ∈ A} |X|°` (pages 79 and 85). -/
@[montpellier "156-8, 79"]
def suppIntSet (le : M → M → Prop) (s : M → Set P) (A : Set M) : Set P :=
  ⋃ X ∈ A, suppInt le s X

/-- A *fully faithful* support function for a figure `F` (pages 84–85):
`φ(cosupp°(F)) = P ∖ |F|`, with `P` for the page's `X` as the margin corrects. -/
@[montpellier "156-8, 85"]
def IsFullyFaithfulFor (le dis : M → M → Prop) (s : M → Set P) (F : Set M) : Prop :=
  suppIntSet le s (cosuppM dis F) = (⋃ X ∈ F, s X)ᶜ

theorem mem_suppIntSet {A : Set M} {p : P} :
    p ∈ suppIntSet le s A ↔ ∃ X ∈ A, p ∈ suppInt le s X := by
  simp [suppIntSet]

theorem suppIntSet_mono {A B : Set M} (h : A ⊆ B) : suppIntSet le s A ⊆ suppIntSet le s B :=
  fun _ hx => let ⟨X, hX, hx⟩ := mem_suppIntSet.1 hx; mem_suppIntSet.2 ⟨X, h hX, hx⟩

theorem suppIntSet_iUnion {ι : Type*} (Φ : ι → Set M) :
    suppIntSet le s (⋃ i, Φ i) = ⋃ i, suppIntSet le s (Φ i) := by
  ext x
  simp only [mem_suppIntSet, Set.mem_iUnion]
  exact ⟨fun ⟨X, ⟨i, hX⟩, hx⟩ => ⟨i, X, hX, hx⟩, fun ⟨i, X, hX, hx⟩ => ⟨X, ⟨i, hX⟩, hx⟩⟩

/-- Two distinct elements of a figure have disjoint open cells (Proposition 2 of page 9 and
(ii)). -/
theorem disjoint_suppInt_of_mem (h : IsMagasin le ref dis) (hs : IsExactSupport le ref dis s)
    {F : Set M} (hF : IsFigure le dis F) {X Y : M} (hX : X ∈ F) (hY : Y ∈ F) (hne : X ≠ Y) :
    Disjoint (suppInt le s X) (suppInt le s Y) :=
  hs.ii_dis X Y (dis_of_compat h hne (hF.2 X hX Y hY))

/-- For a non-empty family of parts of a figure, `|⋂ Φ_i|° = ⋂ |Φ_i|°`. -/
theorem suppIntSet_iInter (h : IsMagasin le ref dis) (hs : IsExactSupport le ref dis s)
    {F : Set M} (hF : IsFigure le dis F) {ι : Type*} [Nonempty ι] {Φ : ι → Set M}
    (hΦ : ∀ i, Φ i ⊆ F) : suppIntSet le s (⋂ i, Φ i) = ⋂ i, suppIntSet le s (Φ i) := by
  refine Set.Subset.antisymm
    (Set.subset_iInter fun i => suppIntSet_mono (Set.iInter_subset _ i)) fun x hx => ?_
  have hi : ∀ i, ∃ V ∈ Φ i, x ∈ suppInt le s V := fun i => mem_suppIntSet.1 (Set.mem_iInter.1 hx i)
  obtain ⟨V, hV, hxV⟩ := hi (Classical.arbitrary ι)
  refine mem_suppIntSet.2 ⟨V, Set.mem_iInter.2 fun i => ?_, hxV⟩
  obtain ⟨V', hV', hxV'⟩ := hi i
  by_cases he : V' = V
  · exact he ▸ hV'
  · exact (Set.disjoint_left.1 (disjoint_suppInt_of_mem h hs hF (hΦ i hV')
      (hΦ _ hV) he) hxV' hxV).elim

/-- For parts of a figure, `|Ψ ∖ Φ|° = |Ψ|° ∖ |Φ|°`. -/
theorem suppIntSet_sdiff (h : IsMagasin le ref dis) (hs : IsExactSupport le ref dis s)
    {F : Set M} (hF : IsFigure le dis F) {Φ Ψ : Set M} (hΦ : Φ ⊆ F) (hΨ : Ψ ⊆ F) :
    suppIntSet le s (Ψ \ Φ) = suppIntSet le s Ψ \ suppIntSet le s Φ := by
  ext x
  simp only [Set.mem_sdiff, mem_suppIntSet]
  refine ⟨fun ⟨W, ⟨hWΨ, hWΦ⟩, hx⟩ => ⟨⟨W, hWΨ, hx⟩, fun ⟨V, hV, hxV⟩ => ?_⟩,
    fun ⟨⟨W, hW, hx⟩, hn⟩ => ⟨W, ⟨hW, fun hWΦ => hn ⟨W, hWΦ, hx⟩⟩, hx⟩⟩
  exact Set.disjoint_left.1 (disjoint_suppInt_of_mem h hs hF (hΨ hWΨ) (hΦ hV)
    fun he => hWΦ (he ▸ hV)) hx hxV

/-- **Proposition** (page 85): for a support function fully faithful for the figure `F` and
`Φ ⊂ F`, `φ(supp°(Φ)) = |Φ|°`. Only (ii) and (iv) of the exact support function are used. -/
@[montpellier "156-8, 85"]
theorem prop_p85 (h : IsMagasin le ref dis) (hs : IsExactSupport le ref dis s) {F Φ : Set M}
    (hF : IsFigure le dis F) (hfull : IsFullyFaithfulFor le dis s F) (hΦ : Φ ⊆ F) :
    suppIntSet le s (suppM dis Φ) = suppIntSet le s Φ := by
  refine Set.Subset.antisymm (fun x hx => ?_) (suppIntSet_mono (subset_suppM h.dis_symm Φ))
  obtain ⟨Y, hY, hxY⟩ := mem_suppIntSet.1 hx
  by_contra hxΦ
  by_cases hxF : x ∈ ⋃ X ∈ F, s X
  · -- case (i): `x ∈ |F| ∖ |Φ|° = |F ∖ Φ|°`
    simp only [Set.mem_iUnion, exists_prop] at hxF
    obtain ⟨X, hXF, hxX⟩ := hxF
    rw [hs.iv_cover X] at hxX
    simp only [Set.mem_iUnion, exists_prop] at hxX
    obtain ⟨W, hWX, hxW⟩ := hxX
    have hWF : W ∈ F := hF.1 X hXF W hWX
    have hWΦ : W ∉ Φ := fun hW => hxΦ (mem_suppIntSet.2 ⟨W, hW, hxW⟩)
    have hWc : W ∈ cosuppM dis Φ := fun V hV =>
      dis_of_compat h (fun he => hWΦ (he ▸ hV)) (hF.2 V (hΦ hV) W hWF)
    exact Set.disjoint_left.1 (hs.ii_dis W Y (hY W hWc)) hxW hxY
  · -- case (ii): `x ∉ |F|`, full faithfulness
    have hxc : x ∈ suppIntSet le s (cosuppM dis F) := by rw [hfull]; exact hxF
    obtain ⟨Z, hZ, hxZ⟩ := mem_suppIntSet.1 hxc
    exact Set.disjoint_left.1 (hs.ii_dis Z Y (hY Z (cosuppM_antitone hΦ hZ))) hxZ hxY

/-- Page 79: for a faithful support function and a support `S`, `X ∈ S ⇔ |X|° ⊂ φ(S)`. -/
@[montpellier "156-8, 79"]
theorem mem_iff_suppInt_subset (hfid : IsFaithfulSupport le dis s)
    {S : Set M} (hS : IsSupportM dis S) {X : M} :
    X ∈ S ↔ suppInt le s X ⊆ suppIntSet le s S := by
  refine ⟨fun hX => fun x hx => mem_suppIntSet.2 ⟨X, hX, hx⟩, fun hsub => ?_⟩
  rw [← hS]
  intro W hW
  refine (hfid W X).2 (Set.disjoint_left.2 fun x hxW hxX => ?_)
  obtain ⟨V, hV, hxV⟩ := mem_suppIntSet.1 (hsub hxX)
  exact Set.disjoint_left.1 ((hfid V W).1 (hW V hV)) hxV hxW

/-- **Corollary 1** (page 86), Inf: `supp°(⋂ Φ_i) = ⋂ supp°(Φ_i)` for a non-empty family of parts
of `F`. -/
@[montpellier "156-8, 86"]
theorem suppM_iInter (h : IsMagasin le ref dis) (hs : IsExactSupport le ref dis s)
    (hfid : IsFaithfulSupport le dis s) {F : Set M} (hF : IsFigure le dis F)
    (hfull : IsFullyFaithfulFor le dis s F) {ι : Type*} [Nonempty ι] {Φ : ι → Set M}
    (hΦ : ∀ i, Φ i ⊆ F) : suppM dis (⋂ i, Φ i) = ⋂ i, suppM dis (Φ i) := by
  refine Set.Subset.antisymm (Set.subset_iInter fun i => suppM_mono (Set.iInter_subset _ i))
    fun X hX => ?_
  have hsub : (⋂ i, Φ i) ⊆ F := (Set.iInter_subset _ (Classical.arbitrary ι)).trans (hΦ _)
  refine (mem_iff_suppInt_subset hfid (isSupportM_suppM h.dis_symm _)).2 ?_
  rw [prop_p85 h hs hF hfull hsub, suppIntSet_iInter h hs hF hΦ]
  refine Set.subset_iInter fun i => ?_
  rw [← prop_p85 h hs hF hfull (hΦ i)]
  exact (mem_iff_suppInt_subset hfid (isSupportM_suppM h.dis_symm _)).1 (Set.mem_iInter.1 hX i)

/-- **Corollary 1** (page 86), Sup: `supp°(⋃ Φ_i) = Sup_i supp°(Φ_i)`, the Sup of `Σ_𝓜`. -/
@[montpellier "156-8, 86"]
theorem suppM_iUnion (h : IsMagasin le ref dis) {ι : Type*} (Φ : ι → Set M) :
    suppM dis (⋃ i, Φ i) = suppM dis (⋃ i, suppM dis (Φ i)) :=
  suppM_iUnion_suppM h.dis_symm Φ

/-- **Corollary 1** (page 86), difference: `supp°(Ψ ∖ Φ) = supp°(Ψ) ∩ ∁ supp°(Φ)`, `∁` being
`cosupp°`. The page asks `Φ ⊂ Ψ`; any two parts `Φ`, `Ψ` of `F` will do. -/
@[montpellier "156-8, 86"]
theorem suppM_sdiff (h : IsMagasin le ref dis) (hs : IsExactSupport le ref dis s)
    (hfid : IsFaithfulSupport le dis s) {F : Set M} (hF : IsFigure le dis F)
    (hfull : IsFullyFaithfulFor le dis s F) {Φ Ψ : Set M} (hΦ : Φ ⊆ F) (hΨ : Ψ ⊆ F) :
    suppM dis (Ψ \ Φ) = suppM dis Ψ ∩ cosuppM dis (suppM dis Φ) := by
  have hsym := h.dis_symm
  rw [cosuppM_suppM hsym]
  refine Set.Subset.antisymm (Set.subset_inter (suppM_mono Set.sdiff_subset) ?_)
    fun X ⟨hXΨ, hXΦ⟩ => ?_
  · have hsub : Ψ \ Φ ⊆ cosuppM dis Φ := fun W hW V hV =>
      dis_of_compat h (fun he => hW.2 (he ▸ hV)) (hF.2 V (hΦ hV) W (hΨ hW.1))
    exact (suppM_mono hsub).trans (isSupportM_cosuppM hsym Φ).le
  · refine (mem_iff_suppInt_subset hfid (isSupportM_suppM hsym _)).2 ?_
    rw [prop_p85 h hs hF hfull (Set.sdiff_subset.trans hΨ), suppIntSet_sdiff h hs hF hΦ hΨ]
    intro x hx
    have hxΨ := (mem_iff_suppInt_subset hfid (isSupportM_suppM hsym _)).1 hXΨ hx
    rw [prop_p85 h hs hF hfull hΨ] at hxΨ
    refine ⟨hxΨ, fun hxΦ => ?_⟩
    obtain ⟨V, hV, hxV⟩ := mem_suppIntSet.1 hxΦ
    exact Set.disjoint_left.1 (hs.ii_dis V X (hXΦ V hV)) hxV hx

/-- **Corollary 2** (page 86), Sup: on the constructible supports subordinate to `F`,
`A ↦ |A|°` commutes with Sup. -/
@[montpellier "156-8, 86"]
theorem cor2_p86_sup (h : IsMagasin le ref dis) (hs : IsExactSupport le ref dis s)
    {F : Set M} (hF : IsFigure le dis F) (hfull : IsFullyFaithfulFor le dis s F) {ι : Type*}
    {Φ : ι → Set M} (hΦ : ∀ i, Φ i ⊆ F) :
    suppIntSet le s (suppM dis (⋃ i, Φ i)) = ⋃ i, suppIntSet le s (suppM dis (Φ i)) := by
  rw [prop_p85 h hs hF hfull (Set.iUnion_subset hΦ), suppIntSet_iUnion]
  exact Set.iUnion_congr fun i => (prop_p85 h hs hF hfull (hΦ i)).symm

/-- **Corollary 2** (page 86), Inf (non-empty families): `A ↦ |A|°` commutes with Inf. -/
@[montpellier "156-8, 86"]
theorem cor2_p86_inf (h : IsMagasin le ref dis) (hs : IsExactSupport le ref dis s)
    (hfid : IsFaithfulSupport le dis s) {F : Set M} (hF : IsFigure le dis F)
    (hfull : IsFullyFaithfulFor le dis s F) {ι : Type*} [Nonempty ι] {Φ : ι → Set M}
    (hΦ : ∀ i, Φ i ⊆ F) :
    suppIntSet le s (⋂ i, suppM dis (Φ i)) = ⋂ i, suppIntSet le s (suppM dis (Φ i)) := by
  have hsub : (⋂ i, Φ i) ⊆ F := (Set.iInter_subset _ (Classical.arbitrary ι)).trans (hΦ _)
  rw [← suppM_iInter h hs hfid hF hfull hΦ, prop_p85 h hs hF hfull hsub,
    suppIntSet_iInter h hs hF hΦ]
  exact Set.iInter_congr fun i => (prop_p85 h hs hF hfull (hΦ i)).symm

/-- **Corollary 2** (page 86), relative complement: the constructible supports subordinate to
`F` are stable under `A ∩ ∁B`, and `A ↦ |A|°` takes it to `|A|° ∖ |B|°`. -/
@[montpellier "156-8, 86"]
theorem cor2_p86_sdiff (h : IsMagasin le ref dis) (hs : IsExactSupport le ref dis s)
    (hfid : IsFaithfulSupport le dis s) {F : Set M} (hF : IsFigure le dis F)
    (hfull : IsFullyFaithfulFor le dis s F) {Φ Ψ : Set M} (hΦ : Φ ⊆ F) (hΨ : Ψ ⊆ F) :
    suppM dis Ψ ∩ cosuppM dis (suppM dis Φ) = suppM dis (Ψ \ Φ) ∧
      suppIntSet le s (suppM dis Ψ ∩ cosuppM dis (suppM dis Φ)) =
        suppIntSet le s (suppM dis Ψ) \ suppIntSet le s (suppM dis Φ) := by
  rw [← suppM_sdiff h hs hfid hF hfull hΦ hΨ, prop_p85 h hs hF hfull (Set.sdiff_subset.trans hΨ),
    suppIntSet_sdiff h hs hF hΦ hΨ, prop_p85 h hs hF hfull hΨ, prop_p85 h hs hF hfull hΦ]
  exact ⟨rfl, rfl⟩

end FullyFaithful

end Grothendieck.Folder156_8
