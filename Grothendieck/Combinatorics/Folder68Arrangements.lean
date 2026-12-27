/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Order.Monotone.MonovaryOrder
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Algebra.Group.Support
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Grothendieck.Attr

/-!
# Folder 68: the pairing `|f, g|`, weak majorisation, couples (pré)tassés (pages 18–21)

The first two sections of the arrangements of folder 68 (« (1) `|f, g|` », « (2) `f' ≺ f` »,
pp. 18–19). Two functions `f, f' : G → ℝ` are equivalent (« éparpillement », `f ∼ f'`) if
`f' = f ∘ σ` for a permutation `σ` of `G`, and `|f, g| = sup_{f' ∼ f} ⟨f', g⟩`; `f' ≺ f` if
`|f', g| ≤ |f, g|` for every `g`.

## Main results

* (p. 20) the parentheses of c), c'): `sup_{h' ∼ h} (k * h')(0) = sup_{h' ∼ h} ‖k * h'‖_∞`
  (`page20_paren`); the variant « (ou `f'_1 * ⋯ * f'_n(0)`) » of condition K is equivalent to it
  (`ConditionK0`, `conditionK_iff_conditionK0`).

* (p. 16) in `ℤ/(2m+1)`, with `E_i = [-i, i]` and `F_j = [m - j, m + 1 + j]`, the convolutions
  `F_i * F_j`, `E_i * E_j` are combinations of the `E_k`, and `E_i * F_j` of the `F_k`, with
  coefficients in `ℕ` (`Page16.page16`): a symmetric function decreasing along the levels is
  such a combination (`Page16.decomp`), and a convolution by an arc decreases along them
  (`Page16.conv_shift`).

For `G` finite (`pair`, a maximum over the finite group of permutations):

* (p. 18) `|f, g|` is also `sup_{g' ∼ g} ⟨f, g'⟩` and `sup_{f' ∼ f, g' ∼ g} ⟨f', g'⟩`
  (`page18_pair`); NB: it depends only on the classes of `f` and `g` (`page18_nb`); margin:
  `|f, g| = ‖f‖₂²` if `f ∼ g` (`page18_margin`).
* (p. 18, Proposition, label struck) for `f, g ≥ 0`, `⟨f, g⟩` attains `|f, g|` iff all the
  level sets `E_α(f)`, `E_β(g)` (`α, β > 0`) are comparable for inclusion, iff a total order
  on `G` makes `f` and `g` both decreasing (`page18_prop`): the equality case of the
  rearrangement inequality (Mathlib's `Monovary.sum_comp_perm_smul_le_sum_smul`).

For `G` any set and `f, g ∈ ℝ[G]⁺` finitely supported, as on the page (`pairSupp`, a
supremum of finite sums `∑ᶠ`):

* the same statements: `page18_pair_supp`, `page18_nb_supp`, `page18_margin_supp`,
  `page18_prop_supp` (reduced to the finite support by `exists_perm_finite`);
* (p. 18, Prop. of (2)) a) ⇔ b): `|f', g| ≤ |f, g|` for all `g` iff for all finite `A ⊂ G`
  (`page18_prec_ab`), by peeling off the smallest level of `g` (`prec_of_indicator`);
* (p. 18) the third form of `f ∼ f'`, equal images of the counting measure: fibres of the same
  cardinal (`page18_rearr_iff_fibre`);
* (p. 18) the decreasing rearrangement `A(f)` (`decRearr`, through the largest sums `topSum`);
  `f ∼ f'` iff `A(f) = A(f')` (`page18_rearr_iff_decRearr`); `f' ∼ f` iff `|f', g| = |f, g|`
  for all `g`, iff for all finite `A` (`page18_rearr_iff`, by induction on the support, removing
  a largest value); a) ⇔ c) of the Proposition of (2) (`page18_prec_ac`);
* (p. 19) NB: `≺` is a preorder coarser than `∼` (`page19_preorder`), and its equivalence is
  `∼` (`page19_equiv`); NB: the sup of `⟨f', g⟩` over `f' ≺ f` is `|f, g|`, attained at some
  `f' ∼ f` (`page19_nb`); Cor: `f' ≺ f` iff `|f', g'| ≤ |f, g|` whenever `g' ≺ g`
  (`page19_cor`).

For `G` a group (« 3. Couples prétassés », p. 19), with the convolution `(f * g)(s) =
Σ_t f(t) g(t⁻¹ s)` (`conv`) and `‖h‖_∞ = sup h` (`supNorm`):

* Prop.: a) `‖f' * g'‖_∞ ≤ ‖f * g‖_∞` for `f' ≺ f`, `g' ≺ g`, b) `(f' * g')(0) ≤ ‖f * g‖_∞`,
  c) `|f, g| = ‖f * g‖_∞` and d) « prétassé » (`Pretasse`: the level sets of `f` and of
  `ε_s * ǧ` are nested for some `s`) are equivalent (`page19_prop`), because
  `(f * g)(s) = ⟨f, ε_s * ǧ⟩` and `ε_s * ǧ ∼ g`;
* Cor.: `(f, f)` is prétassé iff `f̌ = ε_s * f` for some `s`, iff `f̌ = f * ε_s`
  (`page19_cor_pretasse`);
* NB e): for `g` symmetric up to translation, prétassé means that the level sets of `f` and of
  some `ε_s * g` are nested (`page19_nb_e`); p. 20: for `f`, `g` both symmetric up to
  translation, prétassé is symmetric (`page20_symm`); margin: invariance under translations
  and under `(f, g) ↦ (ǧ, f̌)` (`page20_margin`).

« 4. Couples tassés » (p. 20): `(f, g)` is tassé (`Tasse`) if `f' ≺ f`, `g' ≺ g` imply
`f' * g' ≺ f * g`. Prop.: a) tassé, b) the same for `f' ∼ f`, `g' ∼ g`, c) `(f' * g' * h')(0) ≤
sup_{h' ∼ h} (f * g * h')(0)` and c') its case `h = 1_A` are equivalent, and they imply
prétassé (`page20_prop`). The step b) ⟹ a) moves `≺` across `⟨f' * g', h⟩ = ⟨f', h * ǧ'⟩ =
⟨g', f̌' * h⟩` (`inner_conv_left`, `inner_conv_right`, `inner_conv_le`); c) uses
`sup_{h' ∼ h} (k * h')(0) = |k, h|` (`iSup_conv_one`).

Cor. (p. 20): for `S ⊂ ℝ[G]⁺` stable under `*`, every couple of `S × S` is tassé iff
`f'_1 * ⋯ * f'_n ≺ f_1 * ⋯ * f_n` for `f_i ∈ S`, `f'_i ≺ f_i` (`PrecProd`), and, when `S`
contains indicators of every cardinal, iff « condition K » `‖f'_1 * ⋯ * f'_n‖_∞ ≤
‖f_1 * ⋯ * f_n‖_∞` (`ConditionK`, `page20_cor`). P. 21, the same for finite sets of `S`:
d) `(A, B)` tassé and e) `‖A' * B' * C'‖_∞ ≤ ‖A * B * C‖_∞`; a) ⟹ d), K ⟹ e), and e) ⟹ d)
(`page21_de`).

## Implementation notes

The page writes the proposition of (1) for `f'`, `g'` in the classes of `f`, `g`; by the NB it
is stated for `f`, `g`. `|f, A|` is `|f, 1_A|`. Condition c) is written `Σ_0^n`, `n ∈ ℕ*`; the
inequality for `n = 0` is needed (`(2, 0)` and `(1, 1)` agree from `n = 1` on) and is read in.

## Not formalised

The variants a'), b') of the Proposition of p. 19 (left incomplete on the page); the
marginal NB of p. 19; on p. 21, the marginal equivalence of d) with K and the « Conclut » part (the
class `S̃`, which breaks off).

## References

* A. Grothendieck, folder 68, pp. 18–21; modernised reading `transcripts/68/68.modern.tex`,
  section IV
-/

@[expose] public section

namespace Grothendieck.Folder68Arrangements

open Finset Equiv

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- **Page 18.** `f'` is an « éparpillement » of `f` (`f ∼ f'`): `f' = f ∘ σ` for a
permutation `σ` of `G`. -/
@[montpellier "68, 18"]
def Rearr (f f' : G → ℝ) : Prop := ∃ σ : Perm G, f' = f ∘ σ

/-- **Page 18.** `|f, g| = sup_{f' ∼ f} ⟨f', g⟩`. -/
@[montpellier "68, 18"]
noncomputable def pair (f g : G → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun σ : Perm G => ∑ i, f (σ i) * g i

omit [Fintype G] [DecidableEq G] in
theorem Rearr.refl (f : G → ℝ) : Rearr f f := ⟨1, rfl⟩

/-- `E_α(f) = {s | f(s) ≥ α}` (p. 18, NB). -/
def E (α : ℝ) (f : G → ℝ) : Set G := {s | α ≤ f s}

theorem le_pair (f g : G → ℝ) (σ : Perm G) : ∑ i, f (σ i) * g i ≤ pair f g :=
  le_sup' (fun σ : Perm G => ∑ i, f (σ i) * g i) (mem_univ σ)

theorem pair_le {f g : G → ℝ} {c : ℝ} (h : ∀ σ : Perm G, ∑ i, f (σ i) * g i ≤ c) :
    pair f g ≤ c :=
  sup'_le _ _ fun σ _ => h σ

omit [DecidableEq G] in
/-- Reindexing a sum by `τ`. -/
theorem sum_perm (f g : G → ℝ) (σ τ : Perm G) :
    ∑ i, f (σ i) * g (τ i) = ∑ i, f (σ (τ.symm i)) * g i := by
  rw [← Equiv.sum_comp τ (fun i => f (σ (τ.symm i)) * g i)]
  simp only [symm_apply_apply]

/-- **Page 18.** `|f, g| = sup_{g' ∼ g} ⟨f, g'⟩ = sup_{f' ∼ f, g' ∼ g} ⟨f', g'⟩`. -/
@[montpellier "68, 18"]
theorem page18_pair (f g : G → ℝ) :
    pair f g = univ.sup' univ_nonempty (fun τ : Perm G => ∑ i, f i * g (τ i)) ∧
      pair f g = univ.sup' univ_nonempty
        (fun p : Perm G × Perm G => ∑ i, f (p.1 i) * g (p.2 i)) := by
  refine ⟨le_antisymm (pair_le fun σ => ?_) (sup'_le _ _ fun τ _ => ?_),
    le_antisymm (pair_le fun σ => ?_) (sup'_le _ _ fun p _ => ?_)⟩
  · refine le_trans (le_of_eq ?_) (le_sup' (fun τ : Perm G => ∑ i, f i * g (τ i))
      (mem_univ σ.symm))
    rw [← Equiv.sum_comp σ.symm (fun i => f (σ i) * g i)]
    simp only [apply_symm_apply]
  · have := le_pair f g τ.symm
    rw [← Equiv.sum_comp τ (fun i => f (τ.symm i) * g i)] at this
    simpa only [symm_apply_apply] using this
  · exact le_trans (le_of_eq (by simp only [Perm.coe_one, id_eq]))
      (le_sup' (fun p : Perm G × Perm G => ∑ i, f (p.1 i) * g (p.2 i)) (mem_univ (σ, 1)))
  · rw [sum_perm]
    exact le_pair f g (p.2.symm.trans p.1)

/-- **Page 18, NB.** `|f', g'| = |f, g|` if `f' ∼ f` and `g' ∼ g`. -/
@[montpellier "68, 18"]
theorem page18_nb {f f' g g' : G → ℝ} (hf : Rearr f f') (hg : Rearr g g') :
    pair f' g' = pair f g := by
  obtain ⟨σ, rfl⟩ := hf
  obtain ⟨τ, rfl⟩ := hg
  refine le_antisymm (pair_le fun ρ => ?_) (pair_le fun ρ => ?_)
  · have := le_pair f g (τ.symm.trans (ρ.trans σ))
    rw [← Equiv.sum_comp τ] at this
    simpa only [Function.comp_apply, coe_trans, symm_apply_apply] using this
  · have := le_pair (f ∘ σ) (g ∘ τ) (τ.trans (ρ.trans σ.symm))
    rw [← Equiv.sum_comp τ.symm] at this
    simpa only [Function.comp_apply, coe_trans, apply_symm_apply] using this

/-- **Page 18, margin.** If `f ∼ g`, then `|f, g| = ‖f‖₂²` (the margin is partly cut off). -/
@[montpellier "68, 18"]
theorem page18_margin {f g : G → ℝ} (h : Rearr f g) : pair f g = ∑ i, f i ^ 2 := by
  rw [page18_nb (Rearr.refl f) h]
  refine le_antisymm (pair_le fun σ => ?_) ?_
  · have := (monovary_self f).sum_comp_perm_smul_le_sum_smul (σ := σ)
    simpa only [smul_eq_mul, sq] using this
  · have := le_pair f f 1
    simpa only [Perm.coe_one, id_eq, sq] using this

/-- **Page 18, Proposition** (its label is struck). For `f, g ≥ 0`: `⟨f, g⟩` attains `|f, g|`
iff for all `α, β > 0` the sets `E_α(f)` and `E_β(g)` are comparable for inclusion, iff there is
a total order on `G` for which `f` and `g` are both decreasing. The page writes `E_α(g')` for
`E_β(g')`, and `f`, `g` for `f'`, `g'` at the end. -/
@[montpellier "68, 18"]
theorem page18_prop {f g : G → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (∑ i, f i * g i = pair f g ↔
      ∀ α β : ℝ, 0 < α → 0 < β → E α f ⊆ E β g ∨ E β g ⊆ E α f) ∧
    (∑ i, f i * g i = pair f g ↔ ∃ _ : LinearOrder G, Antitone f ∧ Antitone g) := by
  have hmon : Monovary f g ↔ ∀ α β : ℝ, 0 < α → 0 < β → E α f ⊆ E β g ∨ E β g ⊆ E α f := by
    refine ⟨fun h α β _ _ => ?_, fun h i j hij => ?_⟩
    · by_contra hc
      obtain ⟨i, hi, hi'⟩ := Set.not_subset.1 (not_or.1 hc).1
      obtain ⟨j, hj, hj'⟩ := Set.not_subset.1 (not_or.1 hc).2
      have hgi : g i < g j := lt_of_lt_of_le (not_le.1 hi') hj
      exact hj' (le_trans hi (h hgi))
    · by_contra hc
      have hlt : f j < f i := not_le.1 hc
      rcases h (f i) (g j) (lt_of_le_of_lt (hf j) hlt) (lt_of_le_of_lt (hg i) hij) with h' | h'
      · exact not_le.2 hij (h' (show f i ≤ f i from le_rfl))
      · exact not_le.2 hlt (h' (show g j ≤ g j from le_rfl))
  have hsum : ∑ i, f i * g i = pair f g ↔ Monovary f g := by
    refine ⟨fun h i j hij => ?_, fun h => le_antisymm ?_ (pair_le fun σ => ?_)⟩
    · by_contra hc
      have hlt : f j < f i := not_le.1 hc
      have hji : j ≠ i := fun e => (lt_irrefl _ (e ▸ hij))
      have hsplit : ∀ F : G → ℝ, ∑ k, F k = ∑ k ∈ (univ.erase i).erase j, F k + F j + F i := by
        intro F
        rw [sum_erase_add _ _ (mem_erase.2 ⟨hji, mem_univ j⟩), sum_erase_add _ _ (mem_univ i)]
      have hle := le_pair f g (swap i j)
      rw [← h, hsplit, hsplit (fun k => f k * g k), swap_apply_left, swap_apply_right] at hle
      have hrest : ∑ k ∈ (univ.erase i).erase j, f (swap i j k) * g k =
          ∑ k ∈ (univ.erase i).erase j, f k * g k := by
        refine sum_congr rfl fun k hk => ?_
        rw [mem_erase, mem_erase] at hk
        rw [swap_apply_of_ne_of_ne hk.2.1 hk.1]
      rw [hrest] at hle
      nlinarith
    · simpa only [Perm.coe_one, id_eq] using le_pair f g 1
    · simpa only [smul_eq_mul] using h.sum_comp_perm_smul_le_sum_smul (σ := σ)
  exact ⟨hsum.trans hmon, hsum.trans monovary_iff_exists_antitone⟩

/-! ## `G` arbitrary, `f`, `g` finitely supported -/

section Supp

variable {H : Type*}

/-- **Page 18.** `|f, g| = sup_{f' ∼ f} ⟨f', g⟩` for `f, g ∈ ℝ[G]⁺`, `G` any set; the sum
`⟨f', g⟩ = Σ f'(s) g(s)` is finite. -/
@[montpellier "68, 18"]
noncomputable def pairSupp (f g : H → ℝ) : ℝ := ⨆ σ : Perm H, ∑ᶠ i, f (σ i) * g i

/-- A permutation agrees, on a finite set `F`, with a permutation moving only the points of a
finite set containing `F`. -/
theorem exists_perm_finite (σ : Perm H) (F : Finset H) :
    ∃ (s : Finset H) (τ : Perm H), F ⊆ s ∧ (∀ x ∉ s, τ x = x) ∧ ∀ i ∈ F, τ i = σ i := by
  classical
  let s : Finset H := F ∪ F.image σ
  obtain ⟨ρ, hρ⟩ := Perm.exists_extending_pair (α := F) (β := s)
    (fun i => ⟨i, mem_union_left _ i.property⟩)
    (fun i => ⟨σ i, mem_union_right _ (mem_image_of_mem σ i.property)⟩)
    (fun a b h => Subtype.ext (congrArg Subtype.val h :))
    (fun a b h => Subtype.ext (σ.injective (congrArg Subtype.val h :)))
  refine ⟨s, Perm.ofSubtype ρ, subset_union_left, fun x hx => Perm.ofSubtype_apply_of_not_mem ρ hx,
    fun i hi => ?_⟩
  rw [Perm.ofSubtype_apply_of_mem ρ (mem_union_left _ hi)]
  exact congrArg Subtype.val (hρ ⟨i, hi⟩)

/-- `f(σ i) g(i) ≤ (Σ f) g(i)`: the values `⟨f ∘ σ, g⟩` are bounded. -/
theorem bddAbove_pairSupp {f g : H → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    BddAbove (Set.range fun σ : Perm H => ∑ᶠ i, f (σ i) * g i) := by
  classical
  refine ⟨(∑ j ∈ hf.toFinset, f j) * ∑ i ∈ hg.toFinset, g i, ?_⟩
  rintro _ ⟨σ, rfl⟩
  have hs : Function.support (fun i => f (σ i) * g i) ⊆ hg.toFinset := fun i hi => by
    rw [Set.Finite.coe_toFinset]
    exact fun h => hi (by simp only [h, mul_zero])
  change ∑ᶠ i, f (σ i) * g i ≤ _
  rw [finsum_eq_sum_of_support_subset _ hs, mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hg0 i)
  by_cases h : f (σ i) = 0
  · rw [h]; exact sum_nonneg fun j _ => hf0 j
  · exact single_le_sum (fun j _ => hf0 j) (by rw [Set.Finite.mem_toFinset]; exact h)

theorem le_pairSupp {f g : H → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) (σ : Perm H) : ∑ᶠ i, f (σ i) * g i ≤ pairSupp f g :=
  le_ciSup (f := fun σ : Perm H => ∑ᶠ i, f (σ i) * g i) (bddAbove_pairSupp hf0 hg0 hf hg) σ

/-- `⟨f, g⟩` attains `|f, g|` iff it bounds every `⟨f ∘ σ, g⟩`. -/
theorem inner_eq_pairSupp_iff {f g : H → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    ∑ᶠ i, f i * g i = pairSupp f g ↔ ∀ σ : Perm H, ∑ᶠ i, f (σ i) * g i ≤ ∑ᶠ i, f i * g i := by
  refine ⟨fun h σ => h ▸ le_pairSupp hf0 hg0 hf hg σ, fun h => le_antisymm ?_
    (ciSup_le (f := fun σ : Perm H => ∑ᶠ i, f (σ i) * g i) h)⟩
  simpa only [Perm.coe_one, id_eq] using le_pairSupp hf0 hg0 hf hg 1

/-- The rearrangement inequality for finitely supported functions on any set. -/
theorem finsum_comp_perm_le_of_monovary {f g : H → ℝ} (h : Monovary f g)
    (hg : (Function.support g).Finite) (σ : Perm H) :
    ∑ᶠ i, f (σ i) * g i ≤ ∑ᶠ i, f i * g i := by
  classical
  obtain ⟨s, τ, hFs, hτ, hτσ⟩ := exists_perm_finite σ hg.toFinset
  have hsupp : ∀ φ : H → ℝ, Function.support (fun i => φ i * g i) ⊆ s := fun φ i hi =>
    hFs (by rw [Set.Finite.mem_toFinset]; exact fun h => hi (by simp only [h, mul_zero]))
  have he : ∑ᶠ i, f (σ i) * g i = ∑ i ∈ s, f (τ i) * g i := by
    rw [finsum_eq_sum_of_support_subset _ (hsupp fun i => f (σ i))]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : g i = 0
    · rw [hi, mul_zero, mul_zero]
    · rw [hτσ i (by rw [Set.Finite.mem_toFinset]; exact hi)]
  rw [he, finsum_eq_sum_of_support_subset _ (hsupp f)]
  simpa only [smul_eq_mul] using (h.monovaryOn (s : Set H)).sum_comp_perm_smul_le_sum_smul
    (σ := τ) fun x hx => by_contra fun hxs => hx (hτ x hxs)

/-- Conversely, if `⟨f, g⟩` bounds every `⟨f ∘ σ, g⟩`, then `f` and `g` monovary (exchange two
values). -/
theorem monovary_of_finsum_le {f g : H → ℝ} (hg : (Function.support g).Finite)
    (h : ∀ σ : Perm H, ∑ᶠ i, f (σ i) * g i ≤ ∑ᶠ i, f i * g i) : Monovary f g := by
  classical
  intro i j hij
  by_contra hc
  have hlt : f j < f i := not_le.1 hc
  have hji : j ≠ i := fun e => lt_irrefl _ (e ▸ hij)
  let s : Finset H := insert i (insert j hg.toFinset)
  have hsupp : ∀ φ : H → ℝ, Function.support (fun k => φ k * g k) ⊆ s := fun φ k hk =>
    mem_insert_of_mem (mem_insert_of_mem (by
      rw [Set.Finite.mem_toFinset]; exact fun h => hk (by simp only [h, mul_zero])))
  have hle := h (swap i j)
  rw [finsum_eq_sum_of_support_subset _ (hsupp (fun k => f (swap i j k))),
    finsum_eq_sum_of_support_subset _ (hsupp f)] at hle
  have hsplit : ∀ F : H → ℝ, ∑ k ∈ s, F k = ∑ k ∈ (s.erase i).erase j, F k + F j + F i := by
    intro F
    rw [sum_erase_add _ _ (mem_erase.2 ⟨hji, mem_insert_of_mem (mem_insert_self j _)⟩),
      sum_erase_add _ _ (mem_insert_self i _)]
  rw [hsplit, hsplit (fun k => f k * g k), swap_apply_left, swap_apply_right] at hle
  have hrest : ∑ k ∈ (s.erase i).erase j, f (swap i j k) * g k =
      ∑ k ∈ (s.erase i).erase j, f k * g k := by
    refine sum_congr rfl fun k hk => ?_
    rw [mem_erase, mem_erase] at hk
    rw [swap_apply_of_ne_of_ne hk.2.1 hk.1]
  rw [hrest] at hle
  nlinarith

omit [Fintype G] [DecidableEq G] in
theorem nested_iff_monovary {f g : G → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    Monovary f g ↔ ∀ α β : ℝ, 0 < α → 0 < β → E α f ⊆ E β g ∨ E β g ⊆ E α f := by
  refine ⟨fun h α β _ _ => ?_, fun h i j hij => ?_⟩
  · by_contra hc
    obtain ⟨i, hi, hi'⟩ := Set.not_subset.1 (not_or.1 hc).1
    obtain ⟨j, hj, hj'⟩ := Set.not_subset.1 (not_or.1 hc).2
    have hgi : g i < g j := lt_of_lt_of_le (not_le.1 hi') hj
    exact hj' (le_trans hi (h hgi))
  · by_contra hc
    have hlt : f j < f i := not_le.1 hc
    rcases h (f i) (g j) (lt_of_le_of_lt (hf j) hlt) (lt_of_le_of_lt (hg i) hij) with h' | h'
    · exact not_le.2 hij (h' (show f i ≤ f i from le_rfl))
    · exact not_le.2 hlt (h' (show g j ≤ g j from le_rfl))

/-- **Page 18, Proposition** (label struck), as on the page: `G` any set, `f, g ∈ ℝ[G]⁺`
finitely supported. `⟨f, g⟩` attains `|f, g|` iff the level sets `E_α(f)`, `E_β(g)`
(`α, β > 0`) are comparable for inclusion, iff a total order on `G` makes `f` and `g` both
decreasing. -/
@[montpellier "68, 18"]
theorem page18_prop_supp {f g : H → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    (∑ᶠ i, f i * g i = pairSupp f g ↔
      ∀ α β : ℝ, 0 < α → 0 < β → E α f ⊆ E β g ∨ E β g ⊆ E α f) ∧
    (∑ᶠ i, f i * g i = pairSupp f g ↔ ∃ _ : LinearOrder H, Antitone f ∧ Antitone g) := by
  have hsum : ∑ᶠ i, f i * g i = pairSupp f g ↔ Monovary f g :=
    (inner_eq_pairSupp_iff hf0 hg0 hf hg).trans
      ⟨monovary_of_finsum_le hg, fun h σ => finsum_comp_perm_le_of_monovary h hg σ⟩
  exact ⟨hsum.trans (nested_iff_monovary hf0 hg0), hsum.trans monovary_iff_exists_antitone⟩

theorem support_mul_subset (φ : H → ℝ) {g : H → ℝ} (hg : (Function.support g).Finite) :
    Function.support (fun i => φ i * g i) ⊆ hg.toFinset := fun i hi => by
  rw [Set.Finite.coe_toFinset]
  exact fun h => hi (by simp only [h, mul_zero])

theorem finite_support_mul (φ : H → ℝ) {g : H → ℝ} (hg : (Function.support g).Finite) :
    (Function.support (fun i => φ i * g i)).Finite :=
  hg.toFinset.finite_toSet.subset (support_mul_subset φ hg)

/-- Two suprema over sets of the same values agree. -/
theorem iSup_eq_of_forall {ι ι' : Type*} {F : ι → ℝ} {F' : ι' → ℝ} (h₁ : ∀ i, ∃ j, F' j = F i)
    (h₂ : ∀ j, ∃ i, F i = F' j) : ⨆ i, F i = ⨆ j, F' j := by
  have : Set.range F = Set.range F' := Set.ext fun x =>
    ⟨fun ⟨i, hi⟩ => let ⟨j, hj⟩ := h₁ i; ⟨j, hj.trans hi⟩,
      fun ⟨j, hj⟩ => let ⟨i, hi⟩ := h₂ j; ⟨i, hi.trans hj⟩⟩
  unfold iSup
  rw [this]

/-- Reindexing by `τ`: `⟨f ∘ σ, g ∘ τ⟩ = ⟨f ∘ σ τ⁻¹, g⟩`. -/
theorem finsum_perm (f g : H → ℝ) (σ τ : Perm H) :
    ∑ᶠ i, f (σ i) * g (τ i) = ∑ᶠ i, f ((σ * τ⁻¹) i) * g i :=
  calc ∑ᶠ i, f (σ i) * g (τ i) = ∑ᶠ i, f (σ (τ⁻¹ i)) * g (τ (τ⁻¹ i)) :=
        (finsum_comp_equiv (τ⁻¹ : Perm H) (f := fun i => f (σ i) * g (τ i))).symm
    _ = _ := by simp only [Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply]

theorem finsum_swap (f g : H → ℝ) (σ : Perm H) :
    ∑ᶠ i, f (σ i) * g i = ∑ᶠ i, g (σ⁻¹ i) * f i := by
  have := finsum_perm g f 1 σ
  simp only [Perm.one_apply, one_mul] at this
  rw [← this]
  exact finsum_congr fun i => mul_comm _ _

/-- `|f, g| = |g, f|`. -/
theorem pairSupp_comm (f g : H → ℝ) : pairSupp f g = pairSupp g f :=
  iSup_eq_of_forall (fun σ => ⟨σ⁻¹, (finsum_swap f g σ).symm⟩)
    fun ρ => ⟨ρ⁻¹, (finsum_swap f g ρ⁻¹).trans (by rw [inv_inv])⟩

/-- **Page 18.** For `G` any set, `|f, g| = sup_{g' ∼ g} ⟨f, g'⟩ = sup_{f' ∼ f, g' ∼ g}
⟨f', g'⟩`. -/
@[montpellier "68, 18"]
theorem page18_pair_supp (f g : H → ℝ) :
    pairSupp f g = (⨆ τ : Perm H, ∑ᶠ i, f i * g (τ i)) ∧
      pairSupp f g = ⨆ p : Perm H × Perm H, ∑ᶠ i, f (p.1 i) * g (p.2 i) := by
  have key1 : ∀ τ : Perm H, ∑ᶠ i, f i * g (τ i) = ∑ᶠ i, f (τ⁻¹ i) * g i := fun τ => by
    simpa only [Perm.one_apply, one_mul] using finsum_perm f g 1 τ
  refine ⟨iSup_eq_of_forall (fun σ => ⟨σ⁻¹, by rw [key1, inv_inv]⟩)
    (fun τ => ⟨τ⁻¹, (key1 τ).symm⟩), iSup_eq_of_forall (fun σ => ⟨(σ, 1), ?_⟩)
    (fun p => ⟨p.1 * p.2⁻¹, (finsum_perm f g p.1 p.2).symm⟩)⟩
  simpa only [inv_one, mul_one] using finsum_perm f g σ 1

/-- **Page 18, NB.** For `G` any set, `|f, g|` depends only on the classes of `f` and `g`. -/
@[montpellier "68, 18"]
theorem page18_nb_supp {f f' g g' : H → ℝ} (hf : Rearr f f') (hg : Rearr g g') :
    pairSupp f' g' = pairSupp f g := by
  obtain ⟨σ, rfl⟩ := hf
  obtain ⟨τ, rfl⟩ := hg
  refine iSup_eq_of_forall (fun ρ => ⟨σ * ρ * τ⁻¹, (finsum_perm f g (σ * ρ) τ).symm⟩)
    fun ρ => ⟨σ⁻¹ * ρ * τ, ?_⟩
  have h := finsum_perm f g (σ * (σ⁻¹ * ρ * τ)) τ
  rw [show σ * (σ⁻¹ * ρ * τ) * τ⁻¹ = ρ by
    simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]] at h
  exact h

/-- The sums `⟨f ∘ σ, g⟩` take finitely many values (`f`, `g` finitely supported). -/
theorem finite_range_pair {f g : H → ℝ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) :
    (Set.range fun σ : Perm H => ∑ᶠ i, f (σ i) * g i).Finite := by
  classical
  have hr : (Set.range f).Finite := ((hf.image f).union (Set.finite_singleton 0)).subset (by
    rintro _ ⟨i, rfl⟩
    by_cases h : f i = 0
    · exact Or.inr h
    · exact Or.inl ⟨i, h, rfl⟩)
  have : Finite (Set.range f) := hr.to_subtype
  let Φ : (hg.toFinset → Set.range f) → ℝ := fun φ => ∑ i : hg.toFinset, (φ i : ℝ) * g i
  refine (Set.finite_range Φ).subset ?_
  rintro _ ⟨σ, rfl⟩
  refine ⟨fun i => ⟨f (σ i), Set.mem_range_self _⟩, ?_⟩
  change ∑ i : hg.toFinset, f (σ i) * g i = ∑ᶠ i, f (σ i) * g i
  rw [Finset.sum_coe_sort hg.toFinset (fun i => f (σ i) * g i),
    finsum_eq_sum_of_support_subset _ (support_mul_subset (fun i => f (σ i)) hg)]

/-- `|f, g|` is attained (`f, g ∈ ℝ[G]⁺`): the sums `⟨f ∘ σ, g⟩` take finitely many values. -/
theorem exists_eq_pairSupp {f g : H → ℝ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) : ∃ σ : Perm H, ∑ᶠ i, f (σ i) * g i = pairSupp f g :=
  Set.Nonempty.csSup_mem (Set.range_nonempty _) (finite_range_pair hf hg)

/-- If `f ∘ σ` and `g` vary together, `⟨f ∘ σ, g⟩ = |f, g|`. -/
theorem pairSupp_eq_of_monovary {f g : H → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) (σ : Perm H)
    (h : Monovary (f ∘ σ) g) : pairSupp f g = ∑ᶠ i, f (σ i) * g i := by
  refine le_antisymm (ciSup_le (f := fun ρ : Perm H => ∑ᶠ i, f (ρ i) * g i) fun ρ => ?_)
    (le_pairSupp hf0 hg0 hf hg σ)
  simpa only [Function.comp_apply, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply] using
    finsum_comp_perm_le_of_monovary h hg (σ⁻¹ * ρ)

theorem pairSupp_zero_right (f : H → ℝ) : pairSupp f 0 = 0 := by
  unfold pairSupp
  simp only [Pi.zero_apply, mul_zero, finsum_zero, ciSup_const]

theorem pairSupp_mul_right (f g : H → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    pairSupp f (fun i => c * g i) = c * pairSupp f g := by
  unfold pairSupp
  rw [Real.mul_iSup_of_nonneg hc]
  refine iSup_congr fun σ => ?_
  rw [mul_finsum]
  exact finsum_congr fun i => mul_left_comm _ _ _

theorem pairSupp_add_le {f a b : H → ℝ} (hf0 : 0 ≤ f) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hf : (Function.support f).Finite) (ha : (Function.support a).Finite)
    (hb : (Function.support b).Finite) : pairSupp f (a + b) ≤ pairSupp f a + pairSupp f b := by
  refine ciSup_le (f := fun σ : Perm H => ∑ᶠ i, f (σ i) * (a + b) i) fun σ => ?_
  change ∑ᶠ i, f (σ i) * (a + b) i ≤ _
  simp only [Pi.add_apply, mul_add]
  rw [finsum_add_distrib (finite_support_mul _ ha) (finite_support_mul _ hb)]
  exact add_le_add (le_pairSupp hf0 ha0 hf ha σ) (le_pairSupp hf0 hb0 hf hb σ)

/-- `|f, a + b| = |f, a| + |f, b|` when `a` and `b` vary together. -/
theorem pairSupp_add {f a b : H → ℝ} (hf0 : 0 ≤ f) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hf : (Function.support f).Finite) (ha : (Function.support a).Finite)
    (hb : (Function.support b).Finite) (hab : ∀ i j, a i < a j → b i ≤ b j)
    (hba : ∀ i j, b i < b j → a i ≤ a j) :
    pairSupp f (a + b) = pairSupp f a + pairSupp f b := by
  have hs0 : 0 ≤ a + b := fun i => add_nonneg (ha0 i) (hb0 i)
  have hs : (Function.support (a + b)).Finite := (ha.union hb).subset (Function.support_add a b)
  obtain ⟨σ, hσ⟩ := exists_eq_pairSupp hf hs
  have hmono : Monovary (f ∘ σ) (a + b) := by
    refine monovary_of_finsum_le hs fun ρ => ?_
    have := le_pairSupp hf0 hs0 hf hs (σ * ρ)
    rw [← hσ] at this
    simpa only [Function.comp_apply, Perm.mul_apply] using this
  have hma : Monovary (f ∘ σ) a := fun i j h => hmono (add_lt_add_of_lt_of_le h (hab i j h))
  have hmb : Monovary (f ∘ σ) b := fun i j h => hmono (add_lt_add_of_le_of_lt (hba i j h) h)
  rw [pairSupp_eq_of_monovary hf0 ha0 hf ha σ hma, pairSupp_eq_of_monovary hf0 hb0 hf hb σ hmb,
    ← hσ]
  simp only [Pi.add_apply, mul_add]
  exact finsum_add_distrib (finite_support_mul _ ha) (finite_support_mul _ hb)

/-- **Page 18, margin.** For `G` any set and `f ∈ ℝ[G]⁺`: if `f ∼ g` then `|f, g| = ‖f‖₂²`. -/
@[montpellier "68, 18"]
theorem page18_margin_supp {f g : H → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite)
    (h : Rearr f g) : pairSupp f g = ∑ᶠ i, f i ^ 2 := by
  rw [page18_nb_supp (Rearr.refl f) h, ← (inner_eq_pairSupp_iff hf0 hf0 hf hf).2
    fun ρ => finsum_comp_perm_le_of_monovary (monovary_self f) hf ρ]
  exact finsum_congr fun i => (sq (f i)).symm

/-- **Page 18.** `f' ≺ f`: `|f', g| ≤ |f, g|` for every `g ∈ ℝ[G]⁺` (condition a) of the
Proposition). -/
@[montpellier "68, 18"]
def Prec (f' f : H → ℝ) : Prop :=
  ∀ g : H → ℝ, 0 ≤ g → (Function.support g).Finite → pairSupp f' g ≤ pairSupp f g

theorem prec_of_indicator {f f' : H → ℝ} (hf0 : 0 ≤ f) (hf'0 : 0 ≤ f')
    (hf : (Function.support f).Finite) (hf' : (Function.support f').Finite)
    (h : ∀ A : Finset H,
      pairSupp f' ((A : Set H).indicator 1) ≤ pairSupp f ((A : Set H).indicator 1))
    (n : ℕ) : ∀ g : H → ℝ, 0 ≤ g → ∀ hg : (Function.support g).Finite, hg.toFinset.card = n →
      pairSupp f' g ≤ pairSupp f g := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hg0 hg hn
  rcases hg.toFinset.eq_empty_or_nonempty with hE | hE
  · have hg' : g = 0 := funext fun i => by
      by_contra hi
      have hi' : i ∈ hg.toFinset := (Set.Finite.mem_toFinset hg).2 hi
      rw [hE] at hi'
      exact Finset.notMem_empty i hi'
    rw [hg', pairSupp_zero_right, pairSupp_zero_right]
  obtain ⟨i₀, hi₀, hmin⟩ := hg.toFinset.exists_min_image g hE
  have hmem : ∀ i, i ∈ hg.toFinset ↔ g i ≠ 0 := fun i => Set.Finite.mem_toFinset hg
  have hm : 0 ≤ g i₀ := hg0 i₀
  let a : H → ℝ := fun i => g i₀ * (hg.toFinset : Set H).indicator 1 i
  let b : H → ℝ := g - a
  have ha_in : ∀ i ∈ hg.toFinset, a i = g i₀ := fun i hi => by
    simp only [a, Set.indicator_of_mem (Finset.mem_coe.2 hi), Pi.one_apply, mul_one]
  have ha_out : ∀ i ∉ hg.toFinset, a i = 0 := fun i hi => by
    simp only [a, Set.indicator_of_notMem (fun h => hi (Finset.mem_coe.1 h)), mul_zero]
  have hgab : g = a + b := (add_sub_cancel a g).symm
  have ha0 : 0 ≤ a := fun i => show (0 : ℝ) ≤ a i by
    by_cases hi : i ∈ hg.toFinset
    · rw [ha_in i hi]; exact hm
    · rw [ha_out i hi]
  have hb0 : 0 ≤ b := fun i => show (0 : ℝ) ≤ b i by
    by_cases hi : i ∈ hg.toFinset
    · simp only [b, Pi.sub_apply, ha_in i hi, sub_nonneg]; exact hmin i hi
    · simp only [b, Pi.sub_apply, ha_out i hi, sub_zero]; exact hg0 i
  have hb_supp : Function.support b ⊆ (hg.toFinset.erase i₀ : Set H) := fun i hi => by
    have hin : i ∈ hg.toFinset := by
      by_contra hc
      exact hi (by simp only [b, Pi.sub_apply, ha_out i hc, not_not.1 ((hmem i).not.1 hc),
        sub_zero])
    refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hi ?_, hin⟩)
    change g i - a i = 0
    rw [ha_in i hin, h, sub_self]
  have ha : (Function.support a).Finite := hg.toFinset.finite_toSet.subset fun i hi => by
    by_contra hc
    exact hi (ha_out i hc)
  have hb : (Function.support b).Finite := (hg.toFinset.erase i₀).finite_toSet.subset hb_supp
  have hcard : hb.toFinset.card < n := by
    have hsub : hb.toFinset ⊆ hg.toFinset.erase i₀ := fun i hi =>
      Finset.mem_coe.1 (hb_supp ((Set.Finite.mem_toFinset hb).1 hi))
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hi₀, hn] at this
    have : 0 < n := hn ▸ Finset.card_pos.2 hE
    omega
  have hab : ∀ i j, a i < a j → b i ≤ b j := fun i j h => by
    have hi : i ∉ hg.toFinset := fun hi => by
      by_cases hj : j ∈ hg.toFinset
      · rw [ha_in i hi, ha_in j hj] at h; exact lt_irrefl _ h
      · rw [ha_in i hi, ha_out j hj] at h; exact not_le.2 h hm
    have hbi : b i = 0 := by
      simp only [b, Pi.sub_apply, ha_out i hi, (not_not.1 ((hmem i).not.1 hi)), sub_zero]
    rw [hbi]; exact hb0 j
  have hba : ∀ i j, b i < b j → a i ≤ a j := fun i j h => by
    have hj : j ∈ hg.toFinset := by
      by_contra hc
      have : b j = 0 := by
        simp only [b, Pi.sub_apply, ha_out j hc, (not_not.1 ((hmem j).not.1 hc)), sub_zero]
      exact not_le.2 h (this ▸ hb0 i)
    rw [ha_in j hj]
    by_cases hi : i ∈ hg.toFinset
    · rw [ha_in i hi]
    · rw [ha_out i hi]; exact hm
  have hA := h hg.toFinset
  rw [hgab]
  calc pairSupp f' (a + b) ≤ pairSupp f' a + pairSupp f' b :=
        pairSupp_add_le hf'0 ha0 hb0 hf' ha hb
    _ ≤ pairSupp f a + pairSupp f b := by
        refine add_le_add ?_ (ih _ hcard b hb0 hb rfl)
        rw [pairSupp_mul_right _ _ hm, pairSupp_mul_right _ _ hm]
        exact mul_le_mul_of_nonneg_left hA hm
    _ = pairSupp f (a + b) := (pairSupp_add hf0 ha0 hb0 hf ha hb hab hba).symm

/-- **Page 18, Proposition, a) ⇔ b).** For `G` any set and `f, f' ∈ ℝ[G]⁺`:
`|f', g| ≤ |f, g|` for all `g ∈ ℝ[G]⁺` iff `|f', A| ≤ |f, A|` for all finite `A ⊂ G`. -/
@[montpellier "68, 18"]
theorem page18_prec_ab {f f' : H → ℝ} (hf0 : 0 ≤ f) (hf'0 : 0 ≤ f')
    (hf : (Function.support f).Finite) (hf' : (Function.support f').Finite) :
    Prec f' f ↔ ∀ A : Finset H,
      pairSupp f' ((A : Set H).indicator 1) ≤ pairSupp f ((A : Set H).indicator 1) :=
  ⟨fun h A => h _ (fun x => by by_cases hx : x ∈ (A : Set H) <;> simp [hx])
      (A.finite_toSet.subset fun x hx => by_contra fun h => hx (Set.indicator_of_notMem h _)),
    fun h g hg0 hg => prec_of_indicator hf0 hf'0 hf hf' h _ g hg0 hg rfl⟩

theorem Prec.refl (f : H → ℝ) : Prec f f := fun _ _ _ => le_rfl

theorem Prec.trans {f f' f'' : H → ℝ} (h₁ : Prec f'' f') (h₂ : Prec f' f) : Prec f'' f :=
  fun g hg0 hg => (h₁ g hg0 hg).trans (h₂ g hg0 hg)

/-- **Page 19, NB.** `≺` is a preorder, and `f' ∼ f` implies `f' ≺ f` and `f ≺ f'`; that the
associated equivalence is exactly `∼` is `page19_equiv`. -/
@[montpellier "68, 19"]
theorem page19_preorder {f f' : H → ℝ} :
    Prec f f ∧ (∀ f'' : H → ℝ, Prec f'' f' → Prec f' f → Prec f'' f) ∧
      (Rearr f f' → Prec f' f ∧ Prec f f') :=
  ⟨Prec.refl f, fun _ h₁ h₂ => h₁.trans h₂, fun h =>
    ⟨fun g _ _ => (page18_nb_supp h (Rearr.refl g)).le,
      fun g _ _ => (page18_nb_supp h (Rearr.refl g)).ge⟩⟩

/-- **Page 19, NB.** For `f, g ∈ ℝ[G]⁺`, the sup of `⟨f', g⟩` over `f' ≺ f` is `|f, g|`, and it
is attained at some `f' ∼ f`. -/
@[montpellier "68, 19"]
theorem page19_nb {f g : H → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) :
    IsGreatest {x | ∃ f' : H → ℝ, 0 ≤ f' ∧ (Function.support f').Finite ∧ Prec f' f ∧
      x = ∑ᶠ i, f' i * g i} (pairSupp f g) ∧
      ∃ σ : Perm H, ∑ᶠ i, f (σ i) * g i = pairSupp f g := by
  obtain ⟨σ, hσ⟩ := exists_eq_pairSupp hf hg
  refine ⟨⟨⟨f ∘ σ, fun i => hf0 (σ i), ?_, ?_, hσ.symm⟩, ?_⟩, σ, hσ⟩
  · refine (hf.preimage σ.injective.injOn).subset fun i hi => hi
  · exact (page19_preorder (f := f) (f' := f ∘ σ)).2.2 ⟨σ, rfl⟩ |>.1
  · rintro _ ⟨f', hf'0, hf', hp, rfl⟩
    have := le_pairSupp hf'0 hg0 hf' hg 1
    simp only [Perm.one_apply] at this
    exact this.trans (hp g hg0 hg)

/-- **Page 19, Cor.** For `f, f' ∈ ℝ[G]⁺`: `f' ≺ f` iff `|f', g'| ≤ |f, g|` whenever
`g' ≺ g` in `ℝ[G]⁺`. -/
@[montpellier "68, 19"]
theorem page19_cor {f f' : H → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite) :
    Prec f' f ↔ ∀ g g' : H → ℝ, 0 ≤ g' → (Function.support g').Finite → Prec g' g →
      pairSupp f' g' ≤ pairSupp f g := by
  refine ⟨fun h g g' hg'0 hg' hp => ?_, fun h g hg0 hg => h g g hg0 hg (Prec.refl g)⟩
  calc pairSupp f' g' ≤ pairSupp f g' := h g' hg'0 hg'
    _ = pairSupp g' f := pairSupp_comm f g'
    _ ≤ pairSupp g f := hp f hf0 hf
    _ = pairSupp f g := pairSupp_comm g f

/-! ### The decreasing rearrangement `A(f)` -/

instance (n : ℕ) : Nonempty {B : Finset H // B.card ≤ n} := ⟨⟨∅, by simp⟩⟩

/-- The largest sum of `f` over at most `n` points of `G`. -/
noncomputable def topSum (f : H → ℝ) (n : ℕ) : ℝ :=
  ⨆ B : {B : Finset H // B.card ≤ n}, ∑ s ∈ B.val, f s

/-- **Page 18, margin** (« Notation `A(f)` »). The decreasing rearrangement `A(f)` of `f`:
`A(f)_n = topSum f (n + 1) - topSum f n`, so that `A(f)_0 + ⋯ + A(f)_{n-1}` is the largest sum
of `f` over `n` points (`sum_decRearr`). For `f ∈ ℝ[G]⁺` it is decreasing and `≥ 0`
(`decRearr_antitone`, `decRearr_nonneg`), and it determines `f` up to `∼`
(`page18_rearr_iff_decRearr`): it is the sequence of the values of `f` in decreasing order. -/
@[montpellier "68, 18"]
noncomputable def decRearr (f : H → ℝ) (n : ℕ) : ℝ := topSum f (n + 1) - topSum f n

theorem sum_le_sum_support {f : H → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite)
    (B : Finset H) : ∑ s ∈ B, f s ≤ ∑ s ∈ hf.toFinset, f s := by
  classical
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => hf0 s
  rw [Set.Finite.mem_toFinset]
  exact (Finset.mem_filter.1 hs).2

theorem le_topSum {f : H → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite) {n : ℕ}
    (B : Finset H) (hB : B.card ≤ n) : ∑ s ∈ B, f s ≤ topSum f n :=
  le_ciSup (f := fun B : {B : Finset H // B.card ≤ n} => ∑ s ∈ B.val, f s)
    ⟨_, by rintro _ ⟨C, rfl⟩; exact sum_le_sum_support hf0 hf C.val⟩ ⟨B, hB⟩

theorem topSum_le {f : H → ℝ} {n : ℕ} {c : ℝ}
    (h : ∀ B : Finset H, B.card ≤ n → ∑ s ∈ B, f s ≤ c) : topSum f n ≤ c :=
  ciSup_le fun B => h B.val B.property

theorem topSum_zero {f : H → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite) :
    topSum f 0 = 0 := by
  refine le_antisymm (topSum_le fun B hB => ?_) ?_
  · rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hB), Finset.sum_empty]
  · simpa only [Finset.sum_empty] using le_topSum hf0 hf (n := 0) ∅ (by simp)

theorem topSum_mono {f : H → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite) {m n : ℕ}
    (h : m ≤ n) : topSum f m ≤ topSum f n :=
  topSum_le fun B hB => le_topSum hf0 hf B (hB.trans h)

/-- `topSum f` is concave. -/
theorem topSum_add_le {f : H → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite) (n : ℕ) :
    topSum f (n + 2) + topSum f n ≤ 2 * topSum f (n + 1) := by
  classical
  have key : ∀ B C : Finset H, B.card ≤ n + 2 → C.card ≤ n →
      ∑ s ∈ B, f s + ∑ s ∈ C, f s ≤ 2 * topSum f (n + 1) := by
    intro B C hB hC
    by_cases hB' : B.card ≤ n + 1
    · have h1 := le_topSum hf0 hf B hB'
      have h2 := le_topSum hf0 hf C (n := n + 1) (by omega)
      linarith
    · obtain ⟨x, hxB, hxC⟩ : ∃ x ∈ B, x ∉ C := by
        by_contra hc
        have hsub : B ⊆ C := fun x hx => by_contra fun h => hc ⟨x, hx, h⟩
        have := Finset.card_le_card hsub
        omega
      have h1 := le_topSum hf0 hf (B.erase x) (n := n + 1)
        (by rw [Finset.card_erase_of_mem hxB]; omega)
      have h2 := le_topSum hf0 hf (insert x C) (n := n + 1)
        (by rw [Finset.card_insert_of_notMem hxC]; omega)
      rw [Finset.sum_insert hxC] at h2
      have h3 := Finset.add_sum_erase B f hxB
      linarith
  have hC : ∀ B : Finset H, B.card ≤ n + 2 →
      topSum f n ≤ 2 * topSum f (n + 1) - ∑ s ∈ B, f s := fun B hB =>
    topSum_le fun C hC => by linarith [key B C hB hC]
  have hB : topSum f (n + 2) ≤ 2 * topSum f (n + 1) - topSum f n :=
    topSum_le fun B hB => by linarith [hC B hB]
  linarith

theorem decRearr_nonneg {f : H → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite) (n : ℕ) :
    0 ≤ decRearr f n :=
  sub_nonneg.2 (topSum_mono hf0 hf (Nat.le_succ n))

theorem decRearr_antitone {f : H → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite) :
    Antitone (decRearr f) :=
  antitone_nat_of_succ_le fun n => by
    unfold decRearr
    linarith [topSum_add_le hf0 hf n]

/-- `A(f)_0 + ⋯ + A(f)_n` is the largest sum of `f` over `n + 1` points. -/
theorem sum_decRearr {f : H → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite) (n : ℕ) :
    ∑ i ∈ range n, decRearr f i = topSum f n := by
  exact (Finset.sum_range_sub (fun k => topSum f k) n).trans (by rw [topSum_zero hf0 hf, sub_zero])

theorem finsum_mul_indicator (φ : H → ℝ) (A : Finset H) :
    ∑ᶠ i, φ i * (A : Set H).indicator 1 i = ∑ i ∈ A, φ i := by
  rw [finsum_eq_sum_of_support_subset _ (s := A) fun i hi =>
    by_contra fun h => hi (by simp only [Set.indicator_of_notMem h, mul_zero])]
  exact Finset.sum_congr rfl fun i hi => by
    simp only [Set.indicator_of_mem (Finset.mem_coe.2 hi), Pi.one_apply, mul_one]

theorem indicator_nonneg' (A : Finset H) : 0 ≤ (A : Set H).indicator (1 : H → ℝ) :=
  fun x => by by_cases hx : x ∈ (A : Set H) <;> simp [hx]

theorem finite_support_indicator (A : Finset H) :
    (Function.support ((A : Set H).indicator (1 : H → ℝ))).Finite :=
  A.finite_toSet.subset fun _ hx => by_contra fun h => hx (Set.indicator_of_notMem h _)

/-- `|f, A|` is the largest sum of `f` over `card A` points. -/
theorem pairSupp_indicator {f : H → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite)
    (A : Finset H) : pairSupp f ((A : Set H).indicator 1) = topSum f A.card := by
  classical
  refine le_antisymm (ciSup_le fun σ => ?_) (topSum_le fun B hB => ?_)
  · change ∑ᶠ i, f (σ i) * (A : Set H).indicator 1 i ≤ _
    rw [finsum_mul_indicator, show ∑ i ∈ A, f (σ i) = ∑ s ∈ A.map σ.toEmbedding, f s from
      (Finset.sum_map A σ.toEmbedding f).symm]
    exact le_topSum hf0 hf _ (Finset.card_map _).le
  · obtain ⟨u, hBu, hu, hcard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_union_left (s₂ := A)) hB (Finset.card_le_card Finset.subset_union_right)
    obtain ⟨σ, hσ⟩ := Perm.exists_map_finset_eq A u hcard.symm
    have := le_pairSupp hf0 (indicator_nonneg' A) hf (finite_support_indicator A) σ
    rw [finsum_mul_indicator, show ∑ i ∈ A, f (σ i) = ∑ s ∈ A.map σ.toEmbedding, f s from
      (Finset.sum_map A σ.toEmbedding f).symm, hσ] at this
    exact (Finset.sum_le_sum_of_subset_of_nonneg hBu fun s _ _ => hf0 s).trans this

/-- Some finite set `A` has the largest cardinal `≤ n`. -/
theorem exists_card (n : ℕ) :
    ∃ A : Finset H, A.card ≤ n ∧ ∀ B : Finset H, B.card ≤ n → B.card ≤ A.card := by
  classical
  rcases finite_or_infinite H with hH | hH
  · have := Fintype.ofFinite H
    by_cases hn : n ≤ (Finset.univ : Finset H).card
    · obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq hn
      exact ⟨A, hA.le, fun B hB => by omega⟩
    · exact ⟨Finset.univ, (not_le.1 hn).le, fun B _ => Finset.card_le_univ B⟩
  · obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq H n
    exact ⟨A, hA.le, fun B hB => by omega⟩

theorem topSum_eq_pairSupp {f : H → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite)
    {n : ℕ} {A : Finset H} (hA : A.card ≤ n)
    (hmax : ∀ B : Finset H, B.card ≤ n → B.card ≤ A.card) :
    topSum f n = pairSupp f ((A : Set H).indicator 1) := by
  rw [pairSupp_indicator hf0 hf]
  exact le_antisymm (topSum_le fun B hB => le_topSum hf0 hf B (hmax B hB)) (topSum_mono hf0 hf hA)

/-- If `|f', A| = |f, A|` for every finite `A`, then `f` and `f'` have the same `topSum`. -/
theorem topSum_eq_of_indicator {f f' : H → ℝ} (hf0 : 0 ≤ f) (hf'0 : 0 ≤ f')
    (hf : (Function.support f).Finite) (hf' : (Function.support f').Finite)
    (h : ∀ A : Finset H,
      pairSupp f' ((A : Set H).indicator 1) = pairSupp f ((A : Set H).indicator 1)) (n : ℕ) :
    topSum f' n = topSum f n := by
  obtain ⟨A, hA, hmax⟩ := exists_card (H := H) n
  rw [topSum_eq_pairSupp hf0 hf hA hmax, topSum_eq_pairSupp hf'0 hf' hA hmax, h]

/-- **Page 18, Proposition, a) ⇔ c).** For `G` any set and `f, f' ∈ ℝ[G]⁺`: `f' ≺ f` iff
`Σ_0^n A(f')_i ≤ Σ_0^n A(f)_i` for every `n`. The page writes `n ∈ ℕ*`; the inequality for
`n = 0` (the largest values) is needed and is read in. -/
@[montpellier "68, 18"]
theorem page18_prec_ac {f f' : H → ℝ} (hf0 : 0 ≤ f) (hf'0 : 0 ≤ f')
    (hf : (Function.support f).Finite) (hf' : (Function.support f').Finite) :
    Prec f' f ↔
      ∀ n : ℕ, ∑ i ∈ range (n + 1), decRearr f' i ≤ ∑ i ∈ range (n + 1), decRearr f i := by
  simp only [sum_decRearr hf0 hf, sum_decRearr hf'0 hf']
  rw [page18_prec_ab hf0 hf'0 hf hf']
  refine ⟨fun h n => ?_, fun h A => ?_⟩
  · obtain ⟨A, hA, hmax⟩ := exists_card (H := H) (n + 1)
    rw [topSum_eq_pairSupp hf0 hf hA hmax, topSum_eq_pairSupp hf'0 hf' hA hmax]
    exact h A
  · rw [pairSupp_indicator hf0 hf, pairSupp_indicator hf'0 hf']
    generalize A.card = k
    cases k with
    | zero => rw [topSum_zero hf0 hf, topSum_zero hf'0 hf']
    | succ n => exact h n

theorem update_nonneg [DecidableEq H] {f : H → ℝ} (hf0 : 0 ≤ f) (s : H) :
    0 ≤ Function.update f s 0 := fun t => show (0 : ℝ) ≤ Function.update f s 0 t by
  by_cases ht : t = s
  · rw [ht, Function.update_self]
  · rw [Function.update_of_ne ht]; exact hf0 t

theorem finite_support_update [DecidableEq H] {f : H → ℝ} (hf : (Function.support f).Finite)
    (s : H) : (Function.support (Function.update f s 0)).Finite :=
  hf.subset fun t ht => by
    by_cases hts : t = s
    · exact absurd (by rw [hts, Function.update_self]) ht
    · rwa [Function.mem_support, Function.update_of_ne hts] at ht

/-- Removing a largest value: `topSum f (n + 1) = f s + topSum f₁ n`, `f₁ = f` but `f₁ s = 0`. -/
theorem topSum_update [DecidableEq H] {f : H → ℝ} (hf0 : 0 ≤ f)
    (hf : (Function.support f).Finite) {s : H} (hs : ∀ t, f t ≤ f s) (n : ℕ) :
    topSum f (n + 1) = f s + topSum (Function.update f s 0) n := by
  have h10 := update_nonneg hf0 s
  have h1 := finite_support_update hf s
  have heq : ∀ B : Finset H, s ∉ B → ∑ t ∈ B, Function.update f s 0 t = ∑ t ∈ B, f t :=
    fun B hB => Finset.sum_congr rfl fun t ht =>
      Function.update_of_ne (fun h => hB (by rwa [h] at ht)) _ _
  have hT0 : 0 ≤ topSum (Function.update f s 0) n := by
    simpa only [Finset.sum_empty] using le_topSum h10 h1 (n := n) ∅ (by simp)
  refine le_antisymm (topSum_le fun B hB => ?_) ?_
  · by_cases hsB : s ∈ B
    · have hc := Finset.card_erase_of_mem hsB
      rw [← Finset.add_sum_erase B f hsB, ← heq _ (Finset.notMem_erase s B)]
      exact add_le_add le_rfl (le_topSum h10 h1 (n := n) (B.erase s) (by omega))
    · rcases B.eq_empty_or_nonempty with hB0 | ⟨b, hb⟩
      · rw [hB0, Finset.sum_empty]
        exact add_nonneg (hf0 s) hT0
      · have hc := Finset.card_erase_of_mem hb
        rw [← Finset.add_sum_erase B f hb, ← heq _ fun h => hsB (Finset.mem_of_mem_erase h)]
        exact add_le_add (hs b) (le_topSum h10 h1 (n := n) (B.erase b) (by omega))
  · suffices topSum (Function.update f s 0) n ≤ topSum f (n + 1) - f s by linarith
    refine topSum_le fun C hC => ?_
    rw [← Finset.sum_erase C (Function.update_self s 0 f), heq _ (Finset.notMem_erase s C)]
    have hc := Finset.card_erase_le (s := C) (a := s)
    have := le_topSum hf0 hf (insert s (C.erase s)) (n := n + 1) (by
      rw [Finset.card_insert_of_notMem (Finset.notMem_erase s C)]
      omega)
    rw [Finset.sum_insert (Finset.notMem_erase s C)] at this
    linarith

theorem topSum_one {f : H → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite)
    {s : H} (hs : ∀ t, f t ≤ f s) : topSum f 1 = f s := by
  classical
  rw [topSum_update hf0 hf hs 0,
    topSum_zero (update_nonneg hf0 s) (finite_support_update hf s), add_zero]

/-- Equal `topSum` give equivalent functions: induction on the support, removing a largest
value. -/
theorem rearr_of_topSum (n : ℕ) : ∀ f f' : H → ℝ, 0 ≤ f → 0 ≤ f' →
    ∀ hf : (Function.support f).Finite, (Function.support f').Finite →
      hf.toFinset.card = n → (∀ k, topSum f k = topSum f' k) → Rearr f f' := by
  classical
  induction n with
  | zero =>
    intro f f' hf0 hf'0 hf hf' hn h
    have hf00 : f = 0 := funext fun t => by
      by_contra ht
      have : t ∈ hf.toFinset := (Set.Finite.mem_toFinset hf).2 ht
      rw [Finset.card_eq_zero.1 hn] at this
      exact Finset.notMem_empty t this
    have h1 : topSum f' 1 = 0 := by
      rw [← h 1, hf00]
      exact le_antisymm (topSum_le fun B _ => by simp) (by
        simpa only [Finset.sum_empty] using le_topSum (le_refl (0 : H → ℝ))
          (by simp) (n := 1) ∅ (by simp))
    have hf'00 : f' = 0 := funext fun t => le_antisymm (by
      have := le_topSum hf'0 hf' {t} (n := 1) (by simp)
      rw [Finset.sum_singleton, h1] at this
      exact this) (hf'0 t)
    rw [hf00, hf'00]
    exact Rearr.refl 0
  | succ n ih =>
    intro f f' hf0 hf'0 hf hf' hn h
    have hne : hf.toFinset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨s, hsS, hsmax⟩ := hf.toFinset.exists_max_image f hne
    have hs : ∀ t, f t ≤ f s := fun t => by
      by_cases ht : f t = 0
      · rw [ht]; exact hf0 s
      · exact hsmax t ((Set.Finite.mem_toFinset hf).2 ht)
    have hfs : f s ≠ 0 := (Set.Finite.mem_toFinset hf).1 hsS
    have hf'ne : hf'.toFinset.Nonempty := by
      by_contra hc
      have hz : ∀ t, f' t = 0 := fun t => by
        by_contra ht
        exact hc ⟨t, (Set.Finite.mem_toFinset hf').2 ht⟩
      have := h 1
      rw [topSum_one hf0 hf hs] at this
      have h0 := le_topSum hf'0 hf' (n := 1) ∅ (by simp)
      refine hfs (le_antisymm ?_ (hf0 s))
      rw [this]
      exact topSum_le fun B _ => by simp only [hz, Finset.sum_const_zero, le_refl]
    obtain ⟨s', hsS', hsmax'⟩ := hf'.toFinset.exists_max_image f' hf'ne
    have hs' : ∀ t, f' t ≤ f' s' := fun t => by
      by_cases ht : f' t = 0
      · rw [ht]; exact hf'0 s'
      · exact hsmax' t ((Set.Finite.mem_toFinset hf').2 ht)
    have hss' : f s = f' s' := by rw [← topSum_one hf0 hf hs, ← topSum_one hf'0 hf' hs', h 1]
    obtain ⟨f₁, hf₁⟩ : ∃ g, g = Function.update f s 0 := ⟨_, rfl⟩
    obtain ⟨f'₁, hf'₁⟩ : ∃ g, g = Function.update f' s' 0 := ⟨_, rfl⟩
    have h10 : 0 ≤ f₁ := hf₁ ▸ update_nonneg hf0 s
    have h'10 : 0 ≤ f'₁ := hf'₁ ▸ update_nonneg hf'0 s'
    have hsupp : ∀ t, f₁ t ≠ 0 ↔ t ≠ s ∧ f t ≠ 0 := fun t => by
      by_cases ht : t = s
      · simp only [hf₁, ht, Function.update_self, ne_eq, not_true_eq_false, false_and]
      · simp only [hf₁, Function.update_of_ne ht, ne_eq, ht, not_false_eq_true, true_and]
    have h1 : (Function.support f₁).Finite :=
      hf.subset fun t ht => ((hsupp t).1 ht).2
    have h'1 : (Function.support f'₁).Finite := hf'₁ ▸ finite_support_update hf' s'
    have hcard : h1.toFinset.card = n := by
      have : h1.toFinset = hf.toFinset.erase s := Finset.ext fun t => by
        rw [Set.Finite.mem_toFinset, Finset.mem_erase, Set.Finite.mem_toFinset]
        exact hsupp t
      rw [this, Finset.card_erase_of_mem hsS, hn, Nat.add_sub_cancel]
    obtain ⟨σ₁, hσ₁⟩ := ih f₁ f'₁ h10 h'10 h1 h'1 hcard fun k => by
      have e1 := topSum_update hf0 hf hs k
      have e2 := topSum_update hf'0 hf' hs' k
      rw [h (k + 1), e2, ← hss', ← hf₁, ← hf'₁] at e1
      linarith
    refine ⟨swap s (σ₁ s') * σ₁, funext fun x => ?_⟩
    simp only [Function.comp_apply, Perm.mul_apply]
    by_cases hx : x = s'
    · rw [hx, swap_apply_right, ← hss']
    · have hy : σ₁ x ≠ σ₁ s' := fun e => hx (σ₁.injective e)
      have h'x : f' x = f₁ (σ₁ x) := by
        rw [← Function.update_of_ne hx 0 f', ← hf'₁, hσ₁, Function.comp_apply]
      rw [h'x]
      by_cases hys : σ₁ x = s
      · have hts : σ₁ s' ≠ s := fun e => hy (hys.trans e.symm)
        rw [hys, swap_apply_left]
        have e1 : f₁ (σ₁ s') = 0 := by
          rw [← Function.comp_apply (f := f₁), ← hσ₁, hf'₁, Function.update_self]
        rw [hf₁, Function.update_of_ne hts] at e1
        rw [e1, hf₁, Function.update_self]
      · rw [swap_apply_of_ne_of_ne hys hy, hf₁, Function.update_of_ne hys]

/-- **Page 18, Proposition** (label struck). For `G` any set and `f, f' ∈ ℝ[G]⁺`: `f' ∼ f` iff
`|f', g| = |f, g|` for all `g ∈ ℝ[G]⁺`, iff `|f', A| = |f, A|` for all finite `A ⊂ G`. -/
@[montpellier "68, 18"]
theorem page18_rearr_iff {f f' : H → ℝ} (hf0 : 0 ≤ f) (hf'0 : 0 ≤ f')
    (hf : (Function.support f).Finite) (hf' : (Function.support f').Finite) :
    (Rearr f f' ↔ ∀ g : H → ℝ, 0 ≤ g → (Function.support g).Finite →
      pairSupp f' g = pairSupp f g) ∧
    (Rearr f f' ↔ ∀ A : Finset H,
      pairSupp f' ((A : Set H).indicator 1) = pairSupp f ((A : Set H).indicator 1)) := by
  have h₁ : Rearr f f' → ∀ g : H → ℝ, 0 ≤ g → (Function.support g).Finite →
      pairSupp f' g = pairSupp f g := fun h g _ _ => page18_nb_supp h (Rearr.refl g)
  have h₂ : (∀ A : Finset H,
      pairSupp f' ((A : Set H).indicator 1) = pairSupp f ((A : Set H).indicator 1)) →
      Rearr f f' := fun h =>
    rearr_of_topSum _ f f' hf0 hf'0 hf hf' rfl fun k =>
      (topSum_eq_of_indicator hf0 hf'0 hf hf' h k).symm
  exact ⟨⟨h₁, fun h => h₂ fun A => h _ (indicator_nonneg' A) (finite_support_indicator A)⟩,
    ⟨fun h A => h₁ h _ (indicator_nonneg' A) (finite_support_indicator A), h₂⟩⟩

/-- **Page 18** (the second form of `f ∼ f'`, and the margin « `A(f) = A(f')` »). For
`f, f' ∈ ℝ[G]⁺`, `f ∼ f'` iff the decreasing sequences of their values agree. -/
@[montpellier "68, 18"]
theorem page18_rearr_iff_decRearr {f f' : H → ℝ} (hf0 : 0 ≤ f) (hf'0 : 0 ≤ f')
    (hf : (Function.support f).Finite) (hf' : (Function.support f').Finite) :
    Rearr f f' ↔ decRearr f = decRearr f' := by
  refine ⟨fun h => ?_, fun h => rearr_of_topSum _ f f' hf0 hf'0 hf hf' rfl fun k => ?_⟩
  · have := (page18_rearr_iff hf0 hf'0 hf hf').2.1 h
    funext n
    unfold decRearr
    rw [topSum_eq_of_indicator hf0 hf'0 hf hf' this,
      topSum_eq_of_indicator hf0 hf'0 hf hf' this]
  · rw [← sum_decRearr hf0 hf, ← sum_decRearr hf'0 hf', h]

/-- **Page 18** (the third form of `f ∼ f'`, « `f(μ) = f'(μ)` »). For `G` any set and `f, f'`
finitely supported, `f ∼ f'` iff every value `v` has fibres `f⁻¹(v)`, `f'⁻¹(v)` of the same
cardinal (in `ℕ∞`): the images of the counting measure of `G` agree on points, which determine
them. -/
@[montpellier "68, 18"]
theorem page18_rearr_iff_fibre {f f' : H → ℝ} (hf : (Function.support f).Finite)
    (hf' : (Function.support f').Finite) :
    Rearr f f' ↔ ∀ v : ℝ, (f ⁻¹' {v}).encard = (f' ⁻¹' {v}).encard := by
  classical
  refine ⟨fun ⟨σ, hσ⟩ v => ?_, fun h => ?_⟩
  · rw [hσ]
    exact (Set.encard_preimage_of_bijective σ.bijective _).symm
  have : Finite (Function.support f') := hf'.to_subtype
  have : Finite (Function.support f) := hf.to_subtype
  let g' : Function.support f' → ℝ := fun x => f' x
  let g : Function.support f → ℝ := fun x => f x
  have hE : ∀ v, Nonempty ({x // g' x = v} ≃ {x // g x = v}) := fun v => by
    by_cases hv : v = 0
    · have : IsEmpty {x // g' x = v} := ⟨fun x => x.val.property (x.property.trans hv)⟩
      have : IsEmpty {x // g x = v} := ⟨fun x => x.val.property (x.property.trans hv)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
    · have e' : {x // g' x = v} ≃ ↥(f' ⁻¹' {v}) :=
        Equiv.subtypeSubtypeEquivSubtype (p := fun x => f' x ≠ 0) (q := fun x => f' x = v)
          fun hx => by rw [hx]; exact hv
      have e : {x // g x = v} ≃ ↥(f ⁻¹' {v}) :=
        Equiv.subtypeSubtypeEquivSubtype (p := fun x => f x ≠ 0) (q := fun x => f x = v)
          fun hx => by rw [hx]; exact hv
      refine Finite.card_eq.1 ?_
      rw [Nat.card_congr e', Nat.card_congr e]
      exact congrArg ENat.toNat (h v).symm
  let e : Function.support f' ≃ Function.support f :=
    (Equiv.sigmaFiberEquiv g').symm.trans
      ((Equiv.sigmaCongrRight fun v => (hE v).some).trans (Equiv.sigmaFiberEquiv g))
  have he : ∀ x, f (e x) = f' x := fun x => by
    have h1 : f (e x) = ((Equiv.sigmaFiberEquiv g').symm x).fst :=
      (Equiv.sigmaCongrRight (fun v => (hE v).some)
        ((Equiv.sigmaFiberEquiv g').symm x)).snd.property
    have h2 : g' (Equiv.sigmaFiberEquiv g' ((Equiv.sigmaFiberEquiv g').symm x)) =
        ((Equiv.sigmaFiberEquiv g').symm x).fst :=
      ((Equiv.sigmaFiberEquiv g').symm x).snd.property
    rw [Equiv.apply_symm_apply] at h2
    exact h1.trans h2.symm
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair (fun x : Function.support f' => (x : H))
    (fun x => (e x : H)) Subtype.val_injective (Subtype.val_injective.comp e.injective)
  refine ⟨σ, funext fun x => ?_⟩
  by_cases hx : f' x = 0
  · rw [hx, Function.comp_apply]
    by_contra hfx
    let y := e.symm ⟨σ x, Ne.symm hfx⟩
    have hy : σ y = σ x := by
      rw [hσ y]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    exact y.property (σ.injective hy ▸ hx)
  · rw [Function.comp_apply, hσ ⟨x, hx⟩, he]

/-- **Page 19, NB.** The equivalence associated with the preorder `≺` is `∼`. -/
@[montpellier "68, 19"]
theorem page19_equiv {f f' : H → ℝ} (hf0 : 0 ≤ f) (hf'0 : 0 ≤ f')
    (hf : (Function.support f).Finite) (hf' : (Function.support f').Finite) :
    Prec f' f ∧ Prec f f' ↔ Rearr f f' :=
  ⟨fun h => (page18_rearr_iff hf0 hf'0 hf hf').1.2 fun g hg0 hg =>
      le_antisymm (h.1 g hg0 hg) (h.2 g hg0 hg),
    (page19_preorder (f := f) (f' := f')).2.2⟩

end Supp

/-! ### Couples prétassés (page 19) -/

section Group

variable {K : Type*} [Group K]

/-- The convolution `(f * g)(s) = Σ_t f(t) g(t⁻¹ s)` on `ℝ[G]`, `G` a group. -/
noncomputable def conv (f g : K → ℝ) (s : K) : ℝ := ∑ᶠ t, f t * g (t⁻¹ * s)

/-- `‖h‖_∞ = sup_s h(s)` (for `h ≥ 0`). -/
noncomputable def supNorm (h : K → ℝ) : ℝ := ⨆ s, h s

/-- The permutation `t ↦ t⁻¹ s`: `(f * g)(s) = ⟨f, g ∘ ρ_s⟩`, and `g ∘ ρ_s = ε_s * ǧ`. -/
def rho (s : K) : Perm K := (Equiv.inv K).trans (Equiv.mulRight s)

theorem conv_eq (f g : K → ℝ) (s : K) : conv f g s = ∑ᶠ t, f ((rho s)⁻¹ t) * g t := by
  have := finsum_perm f g 1 (rho s)
  simp only [Perm.one_apply, one_mul] at this
  exact this

theorem conv_le_pairSupp {f g : K → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) (s : K) :
    conv f g s ≤ pairSupp f g := by
  rw [conv_eq]
  exact le_pairSupp hf0 hg0 hf hg _

theorem supNorm_conv_le {f g : K → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    supNorm (conv f g) ≤ pairSupp f g :=
  ciSup_le (conv_le_pairSupp hf0 hg0 hf hg)

theorem le_supNorm_conv {f g : K → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) (s : K) :
    conv f g s ≤ supNorm (conv f g) :=
  le_ciSup ⟨pairSupp f g, by rintro _ ⟨t, rfl⟩; exact conv_le_pairSupp hf0 hg0 hf hg t⟩ s

theorem exists_eq_supNorm_conv {f g : K → ℝ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) : ∃ s, conv f g s = supNorm (conv f g) :=
  Set.Nonempty.csSup_mem (Set.range_nonempty _) ((finite_range_pair hf hg).subset (by
    rintro _ ⟨s, rfl⟩
    exact ⟨(rho s)⁻¹, (conv_eq f g s).symm⟩))

/-- **Page 19, Déf.** The couple `(f, g)` is *prétassé*: for some `s ∈ G`, the level sets of `f`
and of `ε_s * ǧ : t ↦ g(t⁻¹ s)` are totally ordered by inclusion (condition d) of the
Proposition). -/
@[montpellier "68, 19"]
def Pretasse (f g : K → ℝ) : Prop :=
  ∃ s : K, ∀ α β : ℝ, 0 < α → 0 < β →
    E α f ⊆ E β (fun t => g (t⁻¹ * s)) ∨ E β (fun t => g (t⁻¹ * s)) ⊆ E α f

/-- **Page 19, Proposition.** For `G` a group and `f, g ∈ ℝ[G]⁺`, the following are equivalent:
a) `‖f' * g'‖_∞ ≤ ‖f * g‖_∞` whenever `f' ≺ f`, `g' ≺ g`; b) `(f' * g')(0) ≤ sup_s (f * g)(s)`
whenever `f' ≺ f`, `g' ≺ g`; c) `|f, g| = ‖f * g‖_∞`; d) `(f, g)` is prétassé. -/
@[montpellier "68, 19"]
theorem page19_prop {f g : K → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    ((∀ f' g' : K → ℝ, 0 ≤ f' → 0 ≤ g' → (Function.support f').Finite →
        (Function.support g').Finite → Prec f' f → Prec g' g →
        supNorm (conv f' g') ≤ supNorm (conv f g)) ↔ pairSupp f g = supNorm (conv f g)) ∧
    ((∀ f' g' : K → ℝ, 0 ≤ f' → 0 ≤ g' → (Function.support f').Finite →
        (Function.support g').Finite → Prec f' f → Prec g' g →
        conv f' g' 1 ≤ supNorm (conv f g)) ↔ pairSupp f g = supNorm (conv f g)) ∧
    (Pretasse f g ↔ pairSupp f g = supNorm (conv f g)) := by
  have hb : (∀ f' g' : K → ℝ, 0 ≤ f' → 0 ≤ g' → (Function.support f').Finite →
      (Function.support g').Finite → Prec f' f → Prec g' g →
      conv f' g' 1 ≤ supNorm (conv f g)) → pairSupp f g = supNorm (conv f g) := by
    intro h
    obtain ⟨σ, hσ⟩ := exists_eq_pairSupp hf hg
    refine le_antisymm ?_ (supNorm_conv_le hf0 hg0 hf hg)
    have := h (f ∘ σ) (fun t => g t⁻¹) (fun i => hf0 (σ i)) (fun t => hg0 t⁻¹)
      ((hf.preimage σ.injective.injOn).subset fun i hi => hi)
      ((hg.preimage inv_injective.injOn).subset fun i hi => hi)
      ((page19_preorder (f := f) (f' := f ∘ σ)).2.2 ⟨σ, rfl⟩).1
      ((page19_preorder (f := g) (f' := fun t => g t⁻¹)).2.2 ⟨Equiv.inv K, rfl⟩).1
    have e : conv (f ∘ σ) (fun t => g t⁻¹) 1 = ∑ᶠ i, f (σ i) * g i := by
      unfold conv
      simp only [Function.comp_apply, mul_one, inv_inv]
    rw [← hσ, ← e]
    exact this
  have hc : pairSupp f g = supNorm (conv f g) → ∀ f' g' : K → ℝ, 0 ≤ f' → 0 ≤ g' →
      (Function.support f').Finite → (Function.support g').Finite → Prec f' f → Prec g' g →
      supNorm (conv f' g') ≤ supNorm (conv f g) := by
    intro h f' g' hf'0 hg'0 hf' hg' hpf hpg
    rw [← h]
    exact (supNorm_conv_le hf'0 hg'0 hf' hg').trans
      ((page19_cor hf0 hf).1 hpf g g' hg'0 hg' hpg)
  have ha : (∀ f' g' : K → ℝ, 0 ≤ f' → 0 ≤ g' → (Function.support f').Finite →
      (Function.support g').Finite → Prec f' f → Prec g' g →
      supNorm (conv f' g') ≤ supNorm (conv f g)) → ∀ f' g' : K → ℝ, 0 ≤ f' → 0 ≤ g' →
      (Function.support f').Finite → (Function.support g').Finite → Prec f' f → Prec g' g →
      conv f' g' 1 ≤ supNorm (conv f g) := fun h f' g' hf'0 hg'0 hf' hg' hpf hpg =>
    (le_supNorm_conv hf'0 hg'0 hf' hg' 1).trans (h f' g' hf'0 hg'0 hf' hg' hpf hpg)
  have key : ∀ s : K, conv f g s = pairSupp f g ↔ ∀ α β : ℝ, 0 < α → 0 < β →
      E α f ⊆ E β (fun t => g (t⁻¹ * s)) ∨ E β (fun t => g (t⁻¹ * s)) ⊆ E α f := fun s => by
    have hh0 : 0 ≤ fun t => g (t⁻¹ * s) := fun t => hg0 (t⁻¹ * s)
    have hh : (Function.support fun t => g (t⁻¹ * s)).Finite :=
      (hg.preimage (rho s).injective.injOn).subset fun i hi => hi
    have hp : pairSupp f (fun t => g (t⁻¹ * s)) = pairSupp f g :=
      page18_nb_supp (Rearr.refl f) ⟨rho s, rfl⟩
    rw [← hp]
    exact (page18_prop_supp hf0 hh0 hf hh).1
  refine ⟨⟨fun h => hb (ha h), hc⟩, ⟨hb, fun h => ha (hc h)⟩, ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨s, hs⟩
    have e := (key s).2 hs
    exact le_antisymm (e ▸ le_supNorm_conv hf0 hg0 hf hg s) (supNorm_conv_le hf0 hg0 hf hg)
  · obtain ⟨s, hs⟩ := exists_eq_supNorm_conv hf hg
    exact ⟨s, (key s).1 (hs.trans h.symm)⟩

omit [Group K] in
/-- Two functions of `ℝ[G]⁺` that are rearrangements of each other and whose level sets are
nested are equal. -/
theorem eq_of_rearr_of_nested {f h : K → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite)
    (σ : Perm K) (hh : h = f ∘ σ)
    (hn : ∀ α : ℝ, 0 < α → E α f ⊆ E α h ∨ E α h ⊆ E α f) : f = h := by
  have hfin : ∀ α : ℝ, 0 < α → (E α f).Finite := fun α hα =>
    hf.subset fun x hx => (lt_of_lt_of_le hα hx).ne'
  have hpre : ∀ α, E α h = σ ⁻¹' E α f := fun α => by rw [hh]; rfl
  have hcard : ∀ α, (E α h).ncard = (E α f).ncard := fun α => by
    rw [hpre]
    exact Set.ncard_preimage_of_injective_subset_range σ.injective
      fun x _ => ⟨σ.symm x, σ.apply_symm_apply x⟩
  have hfinh : ∀ α : ℝ, 0 < α → (E α h).Finite := fun α hα => by
    rw [hpre]
    exact (hfin α hα).preimage σ.injective.injOn
  have heq : ∀ α : ℝ, 0 < α → E α f = E α h := fun α hα => by
    rcases hn α hα with h1 | h1
    · exact Set.eq_of_subset_of_ncard_le h1 (hcard α).le (hfinh α hα)
    · exact (Set.eq_of_subset_of_ncard_le h1 (hcard α).ge (hfin α hα)).symm
  have hh0 : 0 ≤ h := fun t => by rw [hh]; exact hf0 (σ t)
  funext t
  rcases lt_trichotomy (f t) (h t) with hlt | heq' | hgt
  · have hα : 0 < h t := lt_of_le_of_lt (hf0 t) hlt
    have : t ∈ E (h t) f := (heq _ hα).symm ▸ (show h t ≤ h t from le_rfl)
    exact absurd this (not_le.2 hlt)
  · exact heq'
  · have hα : 0 < f t := lt_of_le_of_lt (hh0 t) hgt
    have : t ∈ E (f t) h := heq _ hα ▸ (show f t ≤ f t from le_rfl)
    exact absurd this (not_le.2 hgt)

/-- **Page 19, Cor.** For `f ∈ ℝ[G]⁺`, `(f, f)` is prétassé iff `f̌ = ε_s * f` for some `s`
(`(ε_s * f)(t) = f(s⁻¹ t)`, so: `f(t⁻¹) = f(s t)` for all `t`, for some `s`), iff
`f̌ = f * ε_s` for some `s` (`f(t⁻¹) = f(t s)`). -/
@[montpellier "68, 19"]
theorem page19_cor_pretasse {f : K → ℝ} (hf0 : 0 ≤ f) (hf : (Function.support f).Finite) :
    (Pretasse f f ↔ ∃ s : K, ∀ t, f t⁻¹ = f (s * t)) ∧
      ((∃ s : K, ∀ t, f t⁻¹ = f (s * t)) ↔ ∃ s : K, ∀ t, f t⁻¹ = f (t * s)) := by
  -- `Q s`: `f = ε_s * f̌`, i.e. `f t = f (t⁻¹ s)`
  have hQ : Pretasse f f ↔ ∃ s : K, ∀ t, f t = f (t⁻¹ * s) := by
    constructor
    · rintro ⟨s, hs⟩
      have := eq_of_rearr_of_nested hf0 hf (rho s) rfl fun α hα => hs α α hα hα
      exact ⟨s, fun t => congrFun this t⟩
    · rintro ⟨s, hs⟩
      have e : (fun t => f (t⁻¹ * s)) = f := funext fun t => (hs t).symm
      refine ⟨s, fun α β _ _ => ?_⟩
      rw [e]
      rcases le_total α β with hab | hab
      · exact Or.inr fun x hx => le_trans hab hx
      · exact Or.inl fun x hx => le_trans hab hx
  have hRQ : (∃ s : K, ∀ t, f t = f (t⁻¹ * s)) ↔ ∃ s : K, ∀ t, f t⁻¹ = f (t * s) :=
    ⟨fun ⟨s, hs⟩ => ⟨s, fun t => by rw [hs t⁻¹, inv_inv]⟩,
      fun ⟨s, hs⟩ => ⟨s, fun t => by rw [← hs t⁻¹, inv_inv]⟩⟩
  have hLR : (∃ s : K, ∀ t, f t⁻¹ = f (s * t)) ↔ ∃ s : K, ∀ t, f t⁻¹ = f (t * s) := by
    constructor
    · rintro ⟨s, hs⟩
      have hc : ∀ y, f y = f (s * y * s⁻¹) := fun y => by
        have h1 := hs y⁻¹
        have h2 := hs (s * y⁻¹)⁻¹
        rw [inv_inv] at h1 h2
        rw [h1, h2, show s * (s * y⁻¹)⁻¹ = s * y * s⁻¹ by group]
      exact ⟨s, fun t => by rw [hs t, hc (t * s), show s * (t * s) * s⁻¹ = s * t by group]⟩
    · rintro ⟨s, hs⟩
      have hc : ∀ y, f y = f (s⁻¹ * y * s) := fun y => by
        have h1 := hs y⁻¹
        have h2 := hs (y⁻¹ * s)⁻¹
        rw [inv_inv] at h1 h2
        rw [h1, h2, show (y⁻¹ * s)⁻¹ * s = s⁻¹ * y * s by group]
      exact ⟨s, fun t => by rw [hs t, hc (s * t), show s⁻¹ * (s * t) * s = t * s by group]⟩
  exact ⟨hQ.trans (hRQ.trans hLR.symm), hLR⟩

/-- The level sets of `A` and of `B` (`α, β > 0`) are totally ordered by inclusion. -/
def Nested (A B : K → ℝ) : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β → E α A ⊆ E β B ∨ E β B ⊆ E α A

theorem pretasse_iff {f g : K → ℝ} : Pretasse f g ↔ ∃ s, Nested f (fun t => g (t⁻¹ * s)) :=
  Iff.rfl

omit [Group K] in
theorem nested_comm {A B : K → ℝ} : Nested A B ↔ Nested B A :=
  ⟨fun h α β hα hβ => (h β α hβ hα).symm, fun h α β hα hβ => (h β α hβ hα).symm⟩

omit [Group K] in
/-- Nested level sets are kept by composing both functions with a permutation. -/
theorem nested_comp {A B A' B' : K → ℝ} (φ : Perm K) (hA : A' = A ∘ φ) (hB : B' = B ∘ φ) :
    Nested A' B' ↔ Nested A B := by
  subst hA hB
  have hr : ∀ s : Set K, s ⊆ Set.range φ := fun _ x _ => ⟨φ.symm x, φ.apply_symm_apply x⟩
  have key : ∀ (C D : K → ℝ) (α β : ℝ), E α (C ∘ φ) ⊆ E β (D ∘ φ) ↔ E α C ⊆ E β D :=
    fun C D α β => Set.preimage_subset_preimage_iff (t := E β D) (hr (E α C))
  simp only [Nested, key]

/-- **Page 19, NB e).** If `g` is symmetric up to translation (`ǧ = ε_t * g`), `(f, g)` is
prétassé iff for some `s` the level sets of `f` and of `ε_s * g : x ↦ g(s⁻¹ x)` are totally
ordered by inclusion. -/
@[montpellier "68, 19"]
theorem page19_nb_e {f g : K → ℝ} (hg : ∃ t : K, ∀ y, g y⁻¹ = g (t * y)) :
    Pretasse f g ↔ ∃ u : K, Nested f (fun x => g (u⁻¹ * x)) := by
  obtain ⟨t, ht⟩ := hg
  have key : ∀ s : K, (fun x => g (x⁻¹ * s)) = fun x => g ((s * t⁻¹)⁻¹ * x) := fun s =>
    funext fun x => by
      rw [show x⁻¹ * s = (s⁻¹ * x)⁻¹ by group, ht, show t * (s⁻¹ * x) = (s * t⁻¹)⁻¹ * x by group]
  refine ⟨fun ⟨s, hs⟩ => ⟨s * t⁻¹, ?_⟩, fun ⟨u, hu⟩ => ⟨u * t, ?_⟩⟩
  · have h : Nested f (fun x => g (x⁻¹ * s)) := hs
    rwa [key] at h
  · change Nested f (fun x => g (x⁻¹ * (u * t)))
    rwa [key, show u * t * t⁻¹ = u by group]

/-- **Page 20.** If `f` and `g` are symmetric up to translation, « `(f, g)` prétassé » is
symmetric in `f` and `g`. -/
@[montpellier "68, 20"]
theorem page20_symm {f g : K → ℝ} (hf : ∃ t : K, ∀ y, f y⁻¹ = f (t * y))
    (hg : ∃ t : K, ∀ y, g y⁻¹ = g (t * y)) : Pretasse f g ↔ Pretasse g f := by
  rw [page19_nb_e hg, page19_nb_e hf]
  have h : ∀ u : K, Nested (fun x => f (u * x)) g ↔ Nested f (fun x => g (u⁻¹ * x)) :=
    fun u => nested_comp (Equiv.mulLeft u) (funext fun _ => rfl) (funext fun x => by
      simp only [Function.comp_apply, Equiv.coe_mulLeft, inv_mul_cancel_left])
  refine ⟨fun ⟨u, hu⟩ => ⟨u⁻¹, ?_⟩, fun ⟨u, hu⟩ => ⟨u⁻¹, ?_⟩⟩
  · rw [inv_inv]
    exact nested_comm.1 ((h u).2 hu)
  · exact (h u⁻¹).1 (nested_comm.1 hu)

/-- **Page 20, margin.** « prétassé » is invariant under translations (of `f` on the left, of
`g` on the right), and `(f, g)` is prétassé iff `(ǧ, f̌)` is. -/
@[montpellier "68, 20"]
theorem page20_margin {f g : K → ℝ} (a : K) :
    (Pretasse (fun x => f (a⁻¹ * x)) g ↔ Pretasse f g) ∧
      (Pretasse f (fun x => g (x * a)) ↔ Pretasse f g) ∧
      (Pretasse f g ↔ Pretasse (fun x => g x⁻¹) (fun x => f x⁻¹)) := by
  have tr : ∀ s : K, Nested (fun x => f (a⁻¹ * x)) (fun x => g (x⁻¹ * (a * s))) ↔
      Nested f (fun x => g (x⁻¹ * s)) := fun s =>
    nested_comp (Equiv.mulLeft a⁻¹) (funext fun _ => rfl) (funext fun x => by
      simp only [Function.comp_apply, Equiv.coe_mulLeft]
      congr 1
      group)
  have tr2 : ∀ s : K, Nested (fun y => g (y⁻¹ * s⁻¹)) f ↔
      Nested (fun x => g x⁻¹) (fun x => f (x⁻¹ * s)⁻¹) := fun s =>
    nested_comp (Equiv.mulLeft s) (funext fun y => by
      simp only [Function.comp_apply, Equiv.coe_mulLeft]
      congr 1
      group) (funext fun y => by
      simp only [Function.comp_apply, Equiv.coe_mulLeft]
      congr 1
      group)
  refine ⟨⟨fun ⟨s, h⟩ => ⟨a⁻¹ * s, (tr _).1 ?_⟩, fun ⟨s, h⟩ => ⟨a * s, (tr s).2 h⟩⟩,
    ⟨fun ⟨s, h⟩ => ⟨s * a, ?_⟩, fun ⟨s, h⟩ => ⟨s * a⁻¹, ?_⟩⟩,
    ⟨fun ⟨s, h⟩ => ⟨s⁻¹, (tr2 s⁻¹).1 ?_⟩, fun ⟨s, h⟩ => ⟨s⁻¹, nested_comm.1 ((tr2 s).2 h)⟩⟩⟩
  · rw [mul_inv_cancel_left]
    exact h
  · change Nested f (fun x => g (x⁻¹ * s * a)) at h
    simpa only [Nested, mul_assoc] using h
  · change Nested f (fun x => g (x⁻¹ * (s * a⁻¹) * a))
    simpa only [Nested, mul_assoc, inv_mul_cancel, mul_one] using h
  · rw [inv_inv]
    exact nested_comm.1 h

/-! ### Couples tassés (page 20) -/

omit [Group K] in
theorem finsum_comm' {L : Type*} (F : K → L → ℝ)
    (h : (Function.support fun p : K × L => F p.1 p.2).Finite) :
    ∑ᶠ a, ∑ᶠ b, F a b = ∑ᶠ b, ∑ᶠ a, F a b := by
  have h' : (Function.support fun q : L × K => F q.2 q.1).Finite :=
    (h.preimage (Equiv.prodComm L K).injective.injOn).subset fun _ hq => hq
  have e1 : ∑ᶠ a, ∑ᶠ b, F a b = ∑ᶠ p : K × L, F p.1 p.2 :=
    (finsum_curry (fun p : K × L => F p.1 p.2) h).symm
  have e2 : ∑ᶠ b, ∑ᶠ a, F a b = ∑ᶠ q : L × K, F q.2 q.1 :=
    (finsum_curry (fun q : L × K => F q.2 q.1) h').symm
  rw [e1, e2]
  exact finsum_comp_equiv (Equiv.prodComm K L) (f := fun q : L × K => F q.2 q.1)

omit [Group K] in
theorem finite_support_mul_left {f : K → ℝ} (φ : K → ℝ) (hf : (Function.support f).Finite) :
    (Function.support fun i => f i * φ i).Finite :=
  hf.subset fun i hi h => hi (by simp only [h, zero_mul])

theorem conv_nonneg {f g : K → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) : 0 ≤ conv f g := fun _ =>
  finsum_nonneg fun t => mul_nonneg (hf0 t) (hg0 _)

theorem finite_support_conv {f g : K → ℝ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) : (Function.support (conv f g)).Finite := by
  refine ((hf.prod hg).image fun p => p.1 * p.2).subset fun s hs => ?_
  by_contra hc
  refine hs (finsum_eq_zero_of_forall_eq_zero fun t => ?_)
  by_contra ht
  refine hc ⟨(t, t⁻¹ * s), ⟨fun h => ht (by simp only [h, zero_mul]),
    fun h => ht (by simp only [h, mul_zero])⟩, mul_inv_cancel_left t s⟩

omit [Group K] in
theorem nonneg_comp {f : K → ℝ} (hf0 : 0 ≤ f) (σ : Perm K) : 0 ≤ f ∘ σ := fun i => hf0 (σ i)

omit [Group K] in
theorem finite_support_comp {f : K → ℝ} (hf : (Function.support f).Finite) (σ : Perm K) :
    (Function.support (f ∘ σ)).Finite :=
  (hf.preimage σ.injective.injOn).subset fun _ hi => hi

theorem finite_support_check {f : K → ℝ} (hf : (Function.support f).Finite) :
    (Function.support fun x => f x⁻¹).Finite :=
  finite_support_comp hf (Equiv.inv K)

omit [Group K] in
theorem prec_of_rearr {f f' : K → ℝ} (h : Rearr f f') : Prec f' f :=
  ((page19_preorder (f := f) (f' := f')).2.2 h).1

/-- `⟨f * g, h⟩ = ⟨f, h * ǧ⟩`. -/
theorem inner_conv_left {f g h : K → ℝ} (hf : (Function.support f).Finite)
    (hh : (Function.support h).Finite) :
    ∑ᶠ u, conv f g u * h u = ∑ᶠ t, f t * conv h (fun x => g x⁻¹) t := by
  have e1 : ∀ u, conv f g u * h u = ∑ᶠ t, f t * g (t⁻¹ * u) * h u := fun u =>
    finsum_mul' _ _ (finite_support_mul_left _ hf)
  have hfin : (Function.support fun p : K × K => f p.2 * g (p.2⁻¹ * p.1) * h p.1).Finite :=
    (hh.prod hf).subset fun p hp =>
      ⟨fun h0 => hp (by simp only [h0, mul_zero]), fun h0 => hp (by simp only [h0, zero_mul])⟩
  rw [finsum_congr e1, finsum_comm' (fun u t => f t * g (t⁻¹ * u) * h u) hfin]
  refine finsum_congr fun t => ?_
  unfold conv
  rw [mul_finsum' _ _ (finite_support_mul_left _ hh)]
  refine finsum_congr fun u => ?_
  change f t * g (t⁻¹ * u) * h u = f t * (h u * g (u⁻¹ * t)⁻¹)
  rw [mul_inv_rev, inv_inv]
  ring

/-- `⟨f * g, h⟩ = ⟨g, f̌ * h⟩`. -/
theorem inner_conv_right {f g h : K → ℝ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) (hh : (Function.support h).Finite) :
    ∑ᶠ u, conv f g u * h u = ∑ᶠ w, g w * conv (fun x => f x⁻¹) h w := by
  have e1 : ∀ u, conv f g u * h u = ∑ᶠ t, f t * g (t⁻¹ * u) * h u := fun u =>
    finsum_mul' _ _ (finite_support_mul_left _ hf)
  have hfin : (Function.support fun p : K × K => f p.2 * g (p.2⁻¹ * p.1) * h p.1).Finite :=
    (hh.prod hf).subset fun p hp =>
      ⟨fun h0 => hp (by simp only [h0, mul_zero]), fun h0 => hp (by simp only [h0, zero_mul])⟩
  have hfin2 : (Function.support fun p : K × K => f p.1 * g p.2 * h (p.1 * p.2)).Finite :=
    (hf.prod hg).subset fun p hp =>
      ⟨fun h0 => hp (by simp only [h0, zero_mul]), fun h0 => hp (by simp only [h0, zero_mul,
        mul_zero])⟩
  rw [finsum_congr e1, finsum_comm' (fun u t => f t * g (t⁻¹ * u) * h u) hfin]
  have e2 : ∀ t, ∑ᶠ u, f t * g (t⁻¹ * u) * h u = ∑ᶠ w, f t * g w * h (t * w) := fun t => by
    rw [← finsum_comp_equiv (Equiv.mulLeft t) (f := fun u => f t * g (t⁻¹ * u) * h u)]
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  rw [finsum_congr e2, finsum_comm' (fun t w => f t * g w * h (t * w)) hfin2]
  refine finsum_congr fun w => ?_
  unfold conv
  rw [← finsum_comp_equiv (Equiv.inv K) (f := fun x => f x⁻¹ * h (x⁻¹ * w))]
  simp only [Equiv.inv_apply, inv_inv]
  rw [mul_finsum' _ _ (finite_support_mul_left _ hf)]
  exact finsum_congr fun t => by ring

/-- `(k * h)(0) ≤ |k, ȟ|`, and `sup_{h' ∼ h} (k * h')(0) = |k, h|`. -/
theorem iSup_conv_one {k h : K → ℝ} (hk0 : 0 ≤ k) (hh0 : 0 ≤ h)
    (hk : (Function.support k).Finite) (hh : (Function.support h).Finite) :
    (∀ ρ : Perm K, conv k (h ∘ ρ) 1 ≤ pairSupp k h) ∧
      ⨆ ρ : Perm K, conv k (h ∘ ρ) 1 = pairSupp k h := by
  have e : ∀ ρ : Perm K, conv k (h ∘ ρ) 1 = ∑ᶠ t, k t * h (((Equiv.inv K).trans ρ) t) :=
    fun ρ => by
      unfold conv
      simp only [Function.comp_apply, mul_one, Equiv.trans_apply, Equiv.inv_apply]
  have hτ := (page18_pair_supp k h).1
  refine ⟨fun ρ => ?_, ?_⟩
  · rw [e, hτ]
    exact le_ciSup (f := fun τ : Perm K => ∑ᶠ i, k i * h (τ i))
      ⟨pairSupp k h, by
        rintro _ ⟨τ, rfl⟩
        rw [hτ]
        exact le_ciSup (f := fun τ : Perm K => ∑ᶠ i, k i * h (τ i)) (by
          refine ⟨pairSupp k h, ?_⟩
          rintro _ ⟨τ', rfl⟩
          have := finsum_perm k h 1 τ'
          simp only [Perm.one_apply, one_mul] at this
          change ∑ᶠ i, k i * h (τ' i) ≤ _
          rw [this]
          exact le_pairSupp hk0 hh0 hk hh _) τ⟩ _
  · rw [hτ]
    refine iSup_eq_of_forall (fun ρ => ⟨(Equiv.inv K).trans ρ, (e ρ).symm⟩)
      fun τ => ⟨(Equiv.inv K).trans τ, ?_⟩
    rw [e]
    refine finsum_congr fun t => ?_
    simp only [Equiv.trans_apply, Equiv.inv_apply, inv_inv]

omit [Group K] in
theorem inner_le_pairSupp {k h : K → ℝ} (hk0 : 0 ≤ k) (hh0 : 0 ≤ h)
    (hk : (Function.support k).Finite) (hh : (Function.support h).Finite) :
    ∑ᶠ i, k i * h i ≤ pairSupp k h :=
  le_pairSupp hk0 hh0 hk hh 1

omit [Group K] in
/-- `h' ≺ h ⟹ |k, h'| ≤ |k, h|`. -/
theorem pairSupp_le_of_prec_right {k h h' : K → ℝ} (hk0 : 0 ≤ k)
    (hk : (Function.support k).Finite) (hp : Prec h' h) : pairSupp k h' ≤ pairSupp k h := by
  rw [pairSupp_comm, pairSupp_comm k h]
  exact hp k hk0 hk

omit [Group K] in
/-- `⟨k ∘ σ, h⟩ = ⟨k, h ∘ σ⁻¹⟩`. -/
theorem finsum_comp_perm_mul (k h : K → ℝ) (σ : Perm K) :
    ∑ᶠ i, k (σ i) * h i = ∑ᶠ u, k u * h (σ.symm u) := by
  have e := finsum_comp_equiv σ (f := fun u => k u * h (σ.symm u))
  simp only [Equiv.symm_apply_apply] at e
  exact e

/-- `‖k'‖_∞ ≤ ‖k‖_∞` when `k' ≺ k`. -/
theorem supNorm_le_of_prec {k k' : K → ℝ} (hk0 : 0 ≤ k) (hk'0 : 0 ≤ k')
    (hk : (Function.support k).Finite) (hk' : (Function.support k').Finite)
    (hb : ∀ s, k s ≤ supNorm k) (h : Prec k' k) : supNorm k' ≤ supNorm k := by
  classical
  refine ciSup_le fun s => ?_
  have h1 : k' s ≤ topSum k' ({s} : Finset K).card := by
    have := le_topSum hk'0 hk' {s} le_rfl
    rwa [Finset.sum_singleton] at this
  rw [← pairSupp_indicator hk'0 hk'] at h1
  refine (h1.trans (h _ (indicator_nonneg' _) (finite_support_indicator _))).trans ?_
  rw [pairSupp_indicator hk0 hk]
  refine topSum_le fun B hB => ?_
  rcases B.eq_empty_or_nonempty with hB0 | ⟨x, hx⟩
  · rw [hB0, Finset.sum_empty]
    exact (hk0 s).trans (hb s)
  · rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => Finset.card_le_one.1
      (hB.trans (Finset.card_singleton s).le) y hy x hx⟩, Finset.sum_singleton]
    exact hb x

/-- **Page 20, « Couples tassés ».** The couple `(f, g)` is *tassé*: `f' ≺ f`, `g' ≺ g` imply
`f' * g' ≺ f * g` (condition a) of the Proposition). -/
@[montpellier "68, 20"]
def Tasse (f g : K → ℝ) : Prop :=
  ∀ f' g' : K → ℝ, 0 ≤ f' → 0 ≤ g' → (Function.support f').Finite →
    (Function.support g').Finite → Prec f' f → Prec g' g → Prec (conv f' g') (conv f g)

/-- The key step of b) ⟹ a): if `(f ∘ σ) * (g ∘ τ) ≺ f * g` for all `σ, τ`, then
`⟨f' * g', h⟩ ≤ |f * g, h|` for `f' ≺ f`, `g' ≺ g`. -/
theorem inner_conv_le {f g f' g' h : K → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hf'0 : 0 ≤ f')
    (hg'0 : 0 ≤ g') (hh0 : 0 ≤ h) (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) (hf' : (Function.support f').Finite)
    (hg' : (Function.support g').Finite) (hh : (Function.support h).Finite)
    (hb : ∀ σ τ : Perm K, Prec (conv (f ∘ σ) (g ∘ τ)) (conv f g))
    (hpf : Prec f' f) (hpg : Prec g' g) :
    ∑ᶠ u, conv f' g' u * h u ≤ pairSupp (conv f g) h := by
  have hg'c0 : 0 ≤ fun x => g' x⁻¹ := fun x => hg'0 x⁻¹
  have hg'c := finite_support_check hg'
  rw [inner_conv_left hf' hh]
  refine (inner_le_pairSupp hf'0 (conv_nonneg hh0 hg'c0) hf'
    (finite_support_conv hh hg'c)).trans ((hpf _ (conv_nonneg hh0 hg'c0)
    (finite_support_conv hh hg'c)).trans (ciSup_le fun σ => ?_))
  have hf₁0 := nonneg_comp hf0 σ
  have hf₁ := finite_support_comp hf σ
  have hf₁c0 : 0 ≤ fun x => (f ∘ σ) x⁻¹ := fun x => hf₁0 x⁻¹
  have hf₁c := finite_support_check hf₁
  change ∑ᶠ t, (f ∘ σ) t * conv h (fun x => g' x⁻¹) t ≤ _
  rw [← inner_conv_left hf₁ hh, inner_conv_right hf₁ hg' hh]
  refine (inner_le_pairSupp hg'0 (conv_nonneg hf₁c0 hh0) hg'
    (finite_support_conv hf₁c hh)).trans ((hpg _ (conv_nonneg hf₁c0 hh0)
    (finite_support_conv hf₁c hh)).trans (ciSup_le fun τ => ?_))
  change ∑ᶠ w, (g ∘ τ) w * conv (fun x => (f ∘ σ) x⁻¹) h w ≤ _
  rw [← inner_conv_right hf₁ (finite_support_comp hg τ) hh]
  exact (inner_le_pairSupp (conv_nonneg hf₁0 (nonneg_comp hg0 τ)) hh0
    (finite_support_conv hf₁ (finite_support_comp hg τ)) hh).trans (hb σ τ h hh0 hh)

/-- **Page 20, Proposition.** For `G` a group and `f, g ∈ ℝ[G]⁺`, the following are equivalent:
a) `(f, g)` is tassé; b) `f' ∼ f`, `g' ∼ g` imply `f' * g' ≺ f * g`; c) for every `h ∈ ℝ[G]⁺`,
`(f' * g' * h')(0) ≤ sup_{h' ∼ h} (f * g * h')(0)` whenever `f' ≺ f`, `g' ≺ g`, `h' ≺ h`;
c') the same for `h` the indicator of `A ∈ 𝔓_f(G)` and `f' ∼ f`, `g' ∼ g`, `A' ∼ A`.
« Cela implique que » `(f, g)` is prétassé. The unit of `G` is written `1`, the page's `0`. -/
@[montpellier "68, 20"]
theorem page20_prop {f g : K → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    (Tasse f g ↔ ∀ f' g' : K → ℝ, Rearr f f' → Rearr g g' → Prec (conv f' g') (conv f g)) ∧
    (Tasse f g ↔ ∀ h f' g' h' : K → ℝ, 0 ≤ h → (Function.support h).Finite →
      0 ≤ f' → 0 ≤ g' → 0 ≤ h' → (Function.support f').Finite →
      (Function.support g').Finite → (Function.support h').Finite →
      Prec f' f → Prec g' g → Prec h' h →
      conv (conv f' g') h' 1 ≤ ⨆ ρ : Perm K, conv (conv f g) (h ∘ ρ) 1) ∧
    (Tasse f g ↔ ∀ (A : Finset K) (A' f' g' : K → ℝ), Rearr ((A : Set K).indicator 1) A' →
      Rearr f f' → Rearr g g' →
      conv (conv f' g') A' 1 ≤ ⨆ ρ : Perm K, conv (conv f g) ((A : Set K).indicator 1 ∘ ρ) 1) ∧
    (Tasse f g → Pretasse f g) := by
  have hF0 := conv_nonneg hf0 hg0
  have hF := finite_support_conv hf hg
  -- a ⟹ c
  have ac : Tasse f g → ∀ h f' g' h' : K → ℝ, 0 ≤ h → (Function.support h).Finite →
      0 ≤ f' → 0 ≤ g' → 0 ≤ h' → (Function.support f').Finite →
      (Function.support g').Finite → (Function.support h').Finite →
      Prec f' f → Prec g' g → Prec h' h →
      conv (conv f' g') h' 1 ≤ ⨆ ρ : Perm K, conv (conv f g) (h ∘ ρ) 1 := by
    intro ha h f' g' h' hh0 hh hf'0 hg'0 hh'0 hf' hg' hh' hpf hpg hph
    rw [(iSup_conv_one hF0 hh0 hF hh).2]
    have hk0 := conv_nonneg hf'0 hg'0
    have hk := finite_support_conv hf' hg'
    exact ((conv_le_pairSupp hk0 hh'0 hk hh' 1).trans
      (pairSupp_le_of_prec_right hk0 hk hph)).trans
      (ha f' g' hf'0 hg'0 hf' hg' hpf hpg h hh0 hh)
  -- c ⟹ a
  have ca : (∀ h f' g' h' : K → ℝ, 0 ≤ h → (Function.support h).Finite →
      0 ≤ f' → 0 ≤ g' → 0 ≤ h' → (Function.support f').Finite →
      (Function.support g').Finite → (Function.support h').Finite →
      Prec f' f → Prec g' g → Prec h' h →
      conv (conv f' g') h' 1 ≤ ⨆ ρ : Perm K, conv (conv f g) (h ∘ ρ) 1) → Tasse f g := by
    intro hc f' g' hf'0 hg'0 hf' hg' hpf hpg h hh0 hh
    have hk0 := conv_nonneg hf'0 hg'0
    have hk := finite_support_conv hf' hg'
    rw [← (iSup_conv_one hk0 hh0 hk hh).2, ← (iSup_conv_one hF0 hh0 hF hh).2]
    exact ciSup_le fun ρ => hc h f' g' (h ∘ ρ) hh0 hh hf'0 hg'0 (nonneg_comp hh0 ρ) hf' hg'
      (finite_support_comp hh ρ) hpf hpg (prec_of_rearr ⟨ρ, rfl⟩)
  -- c ⟹ c'
  have cc' : (∀ h f' g' h' : K → ℝ, 0 ≤ h → (Function.support h).Finite →
      0 ≤ f' → 0 ≤ g' → 0 ≤ h' → (Function.support f').Finite →
      (Function.support g').Finite → (Function.support h').Finite →
      Prec f' f → Prec g' g → Prec h' h →
      conv (conv f' g') h' 1 ≤ ⨆ ρ : Perm K, conv (conv f g) (h ∘ ρ) 1) →
      ∀ (A : Finset K) (A' f' g' : K → ℝ), Rearr ((A : Set K).indicator 1) A' →
      Rearr f f' → Rearr g g' →
      conv (conv f' g') A' 1 ≤
        ⨆ ρ : Perm K, conv (conv f g) ((A : Set K).indicator 1 ∘ ρ) 1 := by
    rintro hc A A' f' g' ⟨α, rfl⟩ ⟨σ, rfl⟩ ⟨τ, rfl⟩
    exact hc _ _ _ _ (indicator_nonneg' A) (finite_support_indicator A) (nonneg_comp hf0 σ)
      (nonneg_comp hg0 τ) (nonneg_comp (indicator_nonneg' A) α) (finite_support_comp hf σ)
      (finite_support_comp hg τ) (finite_support_comp (finite_support_indicator A) α)
      (prec_of_rearr ⟨σ, rfl⟩) (prec_of_rearr ⟨τ, rfl⟩) (prec_of_rearr ⟨α, rfl⟩)
  -- c' ⟹ b
  have c'b : (∀ (A : Finset K) (A' f' g' : K → ℝ), Rearr ((A : Set K).indicator 1) A' →
      Rearr f f' → Rearr g g' →
      conv (conv f' g') A' 1 ≤
        ⨆ ρ : Perm K, conv (conv f g) ((A : Set K).indicator 1 ∘ ρ) 1) →
      ∀ f' g' : K → ℝ, Rearr f f' → Rearr g g' → Prec (conv f' g') (conv f g) := by
    rintro hc' f' g' ⟨σ, rfl⟩ ⟨τ, rfl⟩
    have hk0 := conv_nonneg (nonneg_comp hf0 σ) (nonneg_comp hg0 τ)
    have hk := finite_support_conv (finite_support_comp hf σ) (finite_support_comp hg τ)
    refine (page18_prec_ab hF0 hk0 hF hk).2 fun A => ?_
    rw [← (iSup_conv_one hk0 (indicator_nonneg' A) hk (finite_support_indicator A)).2,
      ← (iSup_conv_one hF0 (indicator_nonneg' A) hF (finite_support_indicator A)).2]
    exact ciSup_le fun ρ => hc' A _ _ _ ⟨ρ, rfl⟩ ⟨σ, rfl⟩ ⟨τ, rfl⟩
  -- b ⟹ a
  have ba : (∀ f' g' : K → ℝ, Rearr f f' → Rearr g g' → Prec (conv f' g') (conv f g)) →
      Tasse f g := by
    intro hb f' g' hf'0 hg'0 hf' hg' hpf hpg h hh0 hh
    refine ciSup_le fun σ => ?_
    rw [finsum_comp_perm_mul]
    have hh₁0 := nonneg_comp hh0 σ.symm
    have hh₁ := finite_support_comp hh σ.symm
    rw [← page18_nb_supp (Rearr.refl (conv f g)) (⟨σ.symm, rfl⟩ : Rearr h (h ∘ σ.symm))]
    exact inner_conv_le hf0 hg0 hf'0 hg'0 hh₁0 hf hg hf' hg' hh₁
      (fun σ' τ => hb _ _ ⟨σ', rfl⟩ ⟨τ, rfl⟩) hpf hpg
  have ab : Tasse f g →
      ∀ f' g' : K → ℝ, Rearr f f' → Rearr g g' → Prec (conv f' g') (conv f g) := by
    rintro ha f' g' ⟨σ, rfl⟩ ⟨τ, rfl⟩
    exact ha _ _ (nonneg_comp hf0 σ) (nonneg_comp hg0 τ) (finite_support_comp hf σ)
      (finite_support_comp hg τ) (prec_of_rearr ⟨σ, rfl⟩) (prec_of_rearr ⟨τ, rfl⟩)
  refine ⟨⟨ab, ba⟩, ⟨ac, ca⟩, ⟨fun ha => cc' (ac ha), fun hc' => ba (c'b hc')⟩, fun ha => ?_⟩
  have P := page19_prop hf0 hg0 hf hg
  refine P.2.2.2 (P.1.1 fun f' g' hf'0 hg'0 hf' hg' hpf hpg => ?_)
  exact supNorm_le_of_prec hF0 (conv_nonneg hf'0 hg'0) hF (finite_support_conv hf' hg')
    (le_supNorm_conv hf0 hg0 hf hg) (ha f' g' hf'0 hg'0 hf' hg' hpf hpg)

/-! ### Condition K (page 20, Cor.) -/

/-- The hypotheses of `b)` and `c)` of the Cor. on `f'_1, …, f'_n` and `f_1, …, f_n`:
`f'_i ∈ ℝ[G]⁺` finitely supported and `f'_i ≺ f_i`. -/
def PrecData (a b : K → ℝ) : Prop := 0 ≤ a ∧ (Function.support a).Finite ∧ Prec a b

/-- **Page 20, Cor., b).** `f'_1 * ⋯ * f'_n ≺ f_1 * ⋯ * f_n` whenever `f_i ∈ S`, `f'_i ≺ f_i`;
the product `f_1 * ⋯ * f_n` is `List.foldl conv f_1 [f_2, …, f_n]`. -/
@[montpellier "68, 20"]
def PrecProd (S : Set (K → ℝ)) : Prop :=
  ∀ (f₁ f₁' : K → ℝ) (l l' : List (K → ℝ)), f₁ ∈ S → (∀ x ∈ l, x ∈ S) → PrecData f₁' f₁ →
    List.Forall₂ PrecData l' l → Prec (l'.foldl conv f₁') (l.foldl conv f₁)

/-- **Page 20, Cor., c), « condition K ».** `‖f'_1 * ⋯ * f'_n‖_∞ ≤ ‖f_1 * ⋯ * f_n‖_∞` whenever
`f_i ∈ S`, `f'_i ≺ f_i`. -/
@[montpellier "68, 20"]
def ConditionK (S : Set (K → ℝ)) : Prop :=
  ∀ (f₁ f₁' : K → ℝ) (l l' : List (K → ℝ)), f₁ ∈ S → (∀ x ∈ l, x ∈ S) → PrecData f₁' f₁ →
    List.Forall₂ PrecData l' l → supNorm (l'.foldl conv f₁') ≤ supNorm (l.foldl conv f₁)

theorem foldl_conv_mem {S : Set (K → ℝ)} (hS : ∀ f ∈ S, ∀ g ∈ S, conv f g ∈ S) :
    ∀ (l : List (K → ℝ)) (f₁ : K → ℝ), f₁ ∈ S → (∀ x ∈ l, x ∈ S) → l.foldl conv f₁ ∈ S
  | [], _, h₁, _ => h₁
  | a :: l, f₁, h₁, hl =>
    foldl_conv_mem hS l (conv f₁ a) (hS f₁ h₁ a (hl a List.mem_cons_self))
      fun x hx => hl x (List.mem_cons_of_mem a hx)

theorem foldl_conv_data {l l' : List (K → ℝ)} (h : List.Forall₂ PrecData l' l) :
    ∀ f₁' : K → ℝ, 0 ≤ f₁' → (Function.support f₁').Finite →
      0 ≤ l'.foldl conv f₁' ∧ (Function.support (l'.foldl conv f₁')).Finite := by
  induction h with
  | nil => exact fun f₁' h0 hf => ⟨h0, hf⟩
  | cons hab _ ih =>
    exact fun f₁' h0 hf => ih _ (conv_nonneg h0 hab.1) (finite_support_conv hf hab.2.1)

omit [Group K] in
theorem le_supNorm {k : K → ℝ} (hk : (Function.support k).Finite) (s : K) : k s ≤ supNorm k :=
  le_ciSup (((hk.image k).union (Set.finite_singleton 0)).subset (by
    rintro _ ⟨x, rfl⟩
    by_cases hx : k x = 0
    · exact Or.inr hx
    · exact Or.inl ⟨x, hx, rfl⟩)).bddAbove s

omit [Group K] in
/-- Two finite sets of the same cardinal: `1_A ≺ 1_B`. -/
theorem prec_indicator_of_card {A B : Finset K} (h : A.card = B.card) :
    Prec ((A : Set K).indicator 1) ((B : Set K).indicator 1) :=
  (page18_prec_ab (indicator_nonneg' B) (indicator_nonneg' A) (finite_support_indicator B)
    (finite_support_indicator A)).2 fun C => by
      rw [pairSupp_comm ((A : Set K).indicator 1),
        pairSupp_indicator (indicator_nonneg' C) (finite_support_indicator C),
        pairSupp_comm ((B : Set K).indicator 1),
        pairSupp_indicator (indicator_nonneg' C) (finite_support_indicator C), h]

/-- **Page 20, Cor.** Let `S ⊂ ℝ[G]⁺` (finitely supported functions) be stable under `*`. Then
a) every couple of `S × S` is tassé iff b) `f'_1 * ⋯ * f'_n ≺ f_1 * ⋯ * f_n` for `f_i ∈ S`,
`f'_i ≺ f_i`; and if `S` contains the indicator of a set of every cardinal `n ≥ 1` that `G`
allows (the hypothesis, in blue ink « `n ≤ card G` »), a) iff c), « condition K ». In b) and c)
the page has `n ≥ 2`; `n = 1` (an empty list `l`) is included, where b) is `f'_1 ≺ f_1`. -/
@[montpellier "68, 20"]
theorem page20_cor {S : Set (K → ℝ)} (hS0 : ∀ f ∈ S, 0 ≤ f ∧ (Function.support f).Finite)
    (hS : ∀ f ∈ S, ∀ g ∈ S, conv f g ∈ S) :
    ((∀ f ∈ S, ∀ g ∈ S, Tasse f g) ↔ PrecProd S) ∧
    ((∀ B : Finset K, B.Nonempty →
        ∃ A : Finset K, A.card = B.card ∧ (A : Set K).indicator 1 ∈ S) →
      ((∀ f ∈ S, ∀ g ∈ S, Tasse f g) ↔ ConditionK S)) := by
  -- a ⟹ b
  have ab : (∀ f ∈ S, ∀ g ∈ S, Tasse f g) → PrecProd S := by
    intro ha f₁ f₁' l l' h₁ hl hp hll
    induction hll generalizing f₁ f₁' with
    | nil => exact hp.2.2
    | @cons a b l₂' l₂ hab _ ih =>
      have hb : b ∈ S := hl b List.mem_cons_self
      exact ih (conv f₁ b) (conv f₁' a) (hS f₁ h₁ b hb)
        (fun x hx => hl x (List.mem_cons_of_mem b hx))
        ⟨conv_nonneg hp.1 hab.1, finite_support_conv hp.2.1 hab.2.1,
          ha f₁ h₁ b hb f₁' a hp.1 hab.1 hp.2.1 hab.2.1 hp.2.2 hab.2.2⟩
  -- b ⟹ a
  have ba : PrecProd S → ∀ f ∈ S, ∀ g ∈ S, Tasse f g :=
    fun hb f hf g hg f' g' hf'0 hg'0 hf' hg' hpf hpg =>
      hb f f' [g] [g'] hf (fun x hx => by rw [List.mem_singleton.1 hx]; exact hg)
        ⟨hf'0, hf', hpf⟩ (.cons ⟨hg'0, hg', hpg⟩ .nil)
  refine ⟨⟨ab, ba⟩, fun hcard => ⟨fun ha => ?_, fun hK => ?_⟩⟩
  · -- b ⟹ c
    intro f₁ f₁' l l' h₁ hl hp hll
    have hF := hS0 _ (foldl_conv_mem hS l f₁ h₁ hl)
    have hF' := foldl_conv_data hll f₁' hp.1 hp.2.1
    exact supNorm_le_of_prec hF.1 hF'.1 hF.2 hF'.2 (le_supNorm hF.2)
      (ab ha f₁ f₁' l l' h₁ hl hp hll)
  · -- c ⟹ a, through c') of `page20_prop`
    intro f hf g hg
    obtain ⟨hf0, hfs⟩ := hS0 f hf
    obtain ⟨hg0, hgs⟩ := hS0 g hg
    have hF0 := conv_nonneg hf0 hg0
    have hF := finite_support_conv hfs hgs
    refine (page20_prop hf0 hg0 hfs hgs).2.2.1.2 ?_
    rintro A A' f' g' ⟨α, rfl⟩ ⟨σ, rfl⟩ ⟨τ, rfl⟩
    have hk0 := conv_nonneg (nonneg_comp hf0 σ) (nonneg_comp hg0 τ)
    have hk := finite_support_conv (finite_support_comp hfs σ) (finite_support_comp hgs τ)
    have hA'0 := nonneg_comp (indicator_nonneg' A) α
    have hA' := finite_support_comp (finite_support_indicator A) α
    rw [(iSup_conv_one hF0 (indicator_nonneg' A) hF (finite_support_indicator A)).2]
    rcases A.eq_empty_or_nonempty with hA | hA
    · subst hA
      have e : conv (conv (f ∘ σ) (g ∘ τ)) (((∅ : Finset K) : Set K).indicator 1 ∘ α) 1 = 0 := by
        unfold conv
        simp only [Finset.coe_empty, Set.indicator_empty, Function.comp_apply, mul_zero,
          finsum_zero]
      rw [e]
      exact (finsum_nonneg fun i => mul_nonneg (hF0 i) (indicator_nonneg' _ i)).trans
        (inner_le_pairSupp hF0 (indicator_nonneg' _) hF (finite_support_indicator _))
    obtain ⟨A₀, hA₀, hA₀S⟩ := hcard A hA
    have hK := hK f (f ∘ σ) [g, (A₀ : Set K).indicator 1] [g ∘ τ, (A : Set K).indicator 1 ∘ α]
      hf (fun x hx => by
        obtain rfl | hx := List.mem_cons.1 hx
        · exact hg
        · rw [List.mem_singleton.1 hx]
          exact hA₀S)
      ⟨nonneg_comp hf0 σ, finite_support_comp hfs σ, prec_of_rearr ⟨σ, rfl⟩⟩
      (.cons ⟨nonneg_comp hg0 τ, finite_support_comp hgs τ, prec_of_rearr ⟨τ, rfl⟩⟩
        (.cons ⟨hA'0, hA', (prec_of_rearr ⟨α, rfl⟩).trans
          (prec_indicator_of_card hA₀.symm)⟩ .nil))
    refine (le_supNorm_conv hk0 hA'0 hk hA' 1).trans (hK.trans ?_)
    refine (supNorm_conv_le hF0 (indicator_nonneg' A₀) hF (finite_support_indicator A₀)).trans ?_
    rw [pairSupp_indicator hF0 hF, pairSupp_indicator hF0 hF, hA₀]

omit [Group K] in
theorem indicator_comp_of_map {A B : Finset K} {σ : Perm K} (hσ : A.map σ.toEmbedding = B) :
    (B : Set K).indicator (1 : K → ℝ) ∘ σ = (A : Set K).indicator 1 := by
  subst hσ
  funext x
  by_cases hx : x ∈ A
  · rw [Function.comp_apply, Set.indicator_of_mem (a := σ x)
      (Finset.mem_coe.2 ((Finset.mem_map' σ.toEmbedding).2 hx)),
      Set.indicator_of_mem (Finset.mem_coe.2 hx), Pi.one_apply, Pi.one_apply]
  · rw [Function.comp_apply, Set.indicator_of_notMem (a := σ x)
      (fun h => hx ((Finset.mem_map' σ.toEmbedding).1 (Finset.mem_coe.1 h))),
      Set.indicator_of_notMem (fun h => hx (Finset.mem_coe.1 h))]

omit [Group K] in
/-- Two finite sets of the same cardinal: `1_A ∼ 1_B`. -/
theorem rearr_indicator_of_card {A B : Finset K} (h : A.card = B.card) :
    Rearr ((B : Set K).indicator 1) ((A : Set K).indicator 1) :=
  let ⟨σ, hσ⟩ := Perm.exists_map_finset_eq A B h
  ⟨σ, (indicator_comp_of_map hσ).symm⟩

/-- **Page 21, d) and e).** For `S` and the finite sets `A, B, C ∈ 𝔓_f(G) ∩ S`, the conditions
d) `A' * B' ≺ A * B` for `A' ∼ A`, `B' ∼ B` (« `(A, B)` tassé ») and e) `‖A' * B' * C'‖_∞ ≤
‖A * B * C‖_∞` for `A' ∼ A`, `B' ∼ B`, `C' ∼ C`: a) of the Cor. of p. 20 implies d), condition K
implies e), and e) implies d) when `S` contains indicators of every cardinal. -/
@[montpellier "68, 21"]
theorem page21_de (S : Set (K → ℝ)) :
    ((∀ f ∈ S, ∀ g ∈ S, Tasse f g) →
      ∀ (A B : Finset K) (A' B' : K → ℝ), (A : Set K).indicator 1 ∈ S →
        (B : Set K).indicator 1 ∈ S → Rearr ((A : Set K).indicator 1) A' →
        Rearr ((B : Set K).indicator 1) B' →
        Prec (conv A' B') (conv ((A : Set K).indicator 1) ((B : Set K).indicator 1))) ∧
    (ConditionK S →
      ∀ (A B C : Finset K) (A' B' C' : K → ℝ), (A : Set K).indicator 1 ∈ S →
        (B : Set K).indicator 1 ∈ S → (C : Set K).indicator 1 ∈ S →
        Rearr ((A : Set K).indicator 1) A' → Rearr ((B : Set K).indicator 1) B' →
        Rearr ((C : Set K).indicator 1) C' →
        supNorm (conv (conv A' B') C') ≤ supNorm (conv (conv ((A : Set K).indicator 1)
          ((B : Set K).indicator 1)) ((C : Set K).indicator 1))) ∧
    ((∀ B : Finset K, B.Nonempty →
        ∃ A : Finset K, A.card = B.card ∧ (A : Set K).indicator 1 ∈ S) →
      (∀ (A B C : Finset K) (A' B' C' : K → ℝ), (A : Set K).indicator 1 ∈ S →
        (B : Set K).indicator 1 ∈ S → (C : Set K).indicator 1 ∈ S →
        Rearr ((A : Set K).indicator 1) A' → Rearr ((B : Set K).indicator 1) B' →
        Rearr ((C : Set K).indicator 1) C' →
        supNorm (conv (conv A' B') C') ≤ supNorm (conv (conv ((A : Set K).indicator 1)
          ((B : Set K).indicator 1)) ((C : Set K).indicator 1))) →
      ∀ (A B : Finset K) (A' B' : K → ℝ), (A : Set K).indicator 1 ∈ S →
        (B : Set K).indicator 1 ∈ S → Rearr ((A : Set K).indicator 1) A' →
        Rearr ((B : Set K).indicator 1) B' →
        Prec (conv A' B') (conv ((A : Set K).indicator 1) ((B : Set K).indicator 1))) := by
  have i0 := fun A : Finset K => indicator_nonneg' A
  have i1 := fun A : Finset K => finite_support_indicator A
  refine ⟨fun ha A B A' B' hA hB hA' hB' =>
    (page20_prop (i0 A) (i0 B) (i1 A) (i1 B)).1.1 (ha _ hA _ hB) A' B' hA' hB', ?_, ?_⟩
  · rintro hK A B C A' B' C' hA hB hC ⟨α, rfl⟩ ⟨β, rfl⟩ ⟨γ, rfl⟩
    exact hK _ _ [(B : Set K).indicator 1, (C : Set K).indicator 1]
      [(B : Set K).indicator 1 ∘ β, (C : Set K).indicator 1 ∘ γ] hA
      (fun x hx => by
        obtain rfl | hx := List.mem_cons.1 hx
        · exact hB
        · rw [List.mem_singleton.1 hx]
          exact hC)
      ⟨nonneg_comp (i0 A) α, finite_support_comp (i1 A) α, prec_of_rearr ⟨α, rfl⟩⟩
      (.cons ⟨nonneg_comp (i0 B) β, finite_support_comp (i1 B) β, prec_of_rearr ⟨β, rfl⟩⟩
        (.cons ⟨nonneg_comp (i0 C) γ, finite_support_comp (i1 C) γ,
          prec_of_rearr ⟨γ, rfl⟩⟩ .nil))
  · intro hcard he A B A' B' hA hB hA' hB'
    have hF0 := conv_nonneg (i0 A) (i0 B)
    have hF := finite_support_conv (i1 A) (i1 B)
    refine (page20_prop (i0 A) (i0 B) (i1 A) (i1 B)).1.1 ((page20_prop (i0 A) (i0 B) (i1 A)
      (i1 B)).2.2.1.2 ?_) A' B' hA' hB'
    rintro C C' f' g' ⟨γ, rfl⟩ ⟨σ, rfl⟩ ⟨τ, rfl⟩
    have hk0 := conv_nonneg (nonneg_comp (i0 A) σ) (nonneg_comp (i0 B) τ)
    have hk := finite_support_conv (finite_support_comp (i1 A) σ) (finite_support_comp (i1 B) τ)
    rw [(iSup_conv_one hF0 (i0 C) hF (i1 C)).2]
    rcases C.eq_empty_or_nonempty with hC | hC
    · subst hC
      have e : conv (conv ((A : Set K).indicator 1 ∘ σ) ((B : Set K).indicator 1 ∘ τ))
          (((∅ : Finset K) : Set K).indicator 1 ∘ γ) 1 = 0 := by
        unfold conv
        simp only [Finset.coe_empty, Set.indicator_empty, Function.comp_apply, mul_zero,
          finsum_zero]
      rw [e]
      exact (finsum_nonneg fun i => mul_nonneg (hF0 i) (i0 _ i)).trans
        (inner_le_pairSupp hF0 (i0 _) hF (i1 _))
    obtain ⟨C₀, hC₀, hC₀S⟩ := hcard C hC
    obtain ⟨δ, hδ⟩ := rearr_indicator_of_card hC₀.symm
    have hle := he A B C₀ _ _ ((C : Set K).indicator 1 ∘ γ) hA hB hC₀S ⟨σ, rfl⟩ ⟨τ, rfl⟩
      ⟨γ.trans δ, by rw [hδ]; rfl⟩
    refine (le_supNorm_conv hk0 (nonneg_comp (i0 C) γ) hk (finite_support_comp (i1 C) γ)
      1).trans (hle.trans ?_)
    refine (supNorm_conv_le hF0 (i0 C₀) hF (i1 C₀)).trans ?_
    rw [pairSupp_indicator hF0 hF, pairSupp_indicator hF0 hF, hC₀]

/-! ### The parentheses of c), c') (page 20) and the variant `(0)` of condition K -/

/-- Right translation of the second factor: `(k * (h ∘ (· s)))(1) = (k * h)(s)`. -/
theorem conv_comp_mulRight_one (k h : K → ℝ) (s : K) :
    conv k (h ∘ Equiv.mulRight s) 1 = conv k h s := by
  unfold conv
  refine finsum_congr fun t => ?_
  simp only [Function.comp_apply, Equiv.coe_mulRight, mul_one]

/-- Left translation of the first factor: `((k ∘ (a ·)) * h)(s) = (k * h)(a s)`. -/
theorem conv_comp_mulLeft (k h : K → ℝ) (a s : K) :
    conv (k ∘ Equiv.mulLeft a) h s = conv k h (a * s) := by
  unfold conv
  have e := finsum_comp_equiv (Equiv.mulLeft a) (f := fun u => k u * h (u⁻¹ * (a * s)))
  rw [← e]
  refine finsum_congr fun t => ?_
  simp only [Function.comp_apply, Equiv.coe_mulLeft, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]

theorem foldl_conv_comp_mulLeft (a : K) :
    ∀ (l : List (K → ℝ)) (k : K → ℝ),
      l.foldl conv (k ∘ Equiv.mulLeft a) = (l.foldl conv k) ∘ Equiv.mulLeft a
  | [], _ => rfl
  | x :: l, k => by
    have e : conv (k ∘ Equiv.mulLeft a) x = conv k x ∘ Equiv.mulLeft a :=
      funext fun s => conv_comp_mulLeft k x a s
    rw [List.foldl_cons, List.foldl_cons, e, foldl_conv_comp_mulLeft a l]

/-- **Page 20, Prop., the parentheses of c) and c').** For `k, h ∈ ℝ[G]⁺` (with `k = f * g`):
`sup_{h' ∼ h} (k * h')(0) = sup_{h' ∼ h} ‖k * h'‖_∞`; both are `|k, h|`. For c') take for `h`
the indicator of `A`. The unit of `G` is written `1`, the page's `0`. -/
@[montpellier "68, 20"]
theorem page20_paren {k h : K → ℝ} (hk0 : 0 ≤ k) (hh0 : 0 ≤ h)
    (hk : (Function.support k).Finite) (hh : (Function.support h).Finite) :
    ⨆ ρ : Perm K, conv k (h ∘ ρ) 1 = ⨆ ρ : Perm K, supNorm (conv k (h ∘ ρ)) := by
  have hI := iSup_conv_one hk0 hh0 hk hh
  have hle : ∀ ρ : Perm K, supNorm (conv k (h ∘ ρ)) ≤ pairSupp k h := fun ρ =>
    ciSup_le fun s => by
      rw [← conv_comp_mulRight_one]
      exact hI.1 ((Equiv.mulRight s).trans ρ)
  rw [hI.2]
  refine le_antisymm ?_ (ciSup_le hle)
  rw [← hI.2]
  exact ciSup_mono ⟨pairSupp k h, by rintro _ ⟨ρ, rfl⟩; exact hle ρ⟩ fun ρ =>
    le_supNorm_conv hk0 (nonneg_comp hh0 ρ) hk (finite_support_comp hh ρ) 1

/-- **Page 20, Cor., c), the variant « (ou `f'_1 * ⋯ * f'_n(0)`) » of condition K:**
`(f'_1 * ⋯ * f'_n)(0) ≤ ‖f_1 * ⋯ * f_n‖_∞` whenever `f_i ∈ S`, `f'_i ≺ f_i`. -/
@[montpellier "68, 20"]
def ConditionK0 (S : Set (K → ℝ)) : Prop :=
  ∀ (f₁ f₁' : K → ℝ) (l l' : List (K → ℝ)), f₁ ∈ S → (∀ x ∈ l, x ∈ S) → PrecData f₁' f₁ →
    List.Forall₂ PrecData l' l → l'.foldl conv f₁' 1 ≤ supNorm (l.foldl conv f₁)

/-- **Page 20, Cor., c).** The variant at `0` is equivalent to condition K. -/
@[montpellier "68, 20"]
theorem conditionK_iff_conditionK0 (S : Set (K → ℝ)) : ConditionK S ↔ ConditionK0 S := by
  refine ⟨fun hK f₁ f₁' l l' h₁ hl hp hll => ?_, fun hK f₁ f₁' l l' h₁ hl hp hll => ?_⟩
  · have hd := foldl_conv_data hll f₁' hp.1 hp.2.1
    exact (le_supNorm hd.2 1).trans (hK f₁ f₁' l l' h₁ hl hp hll)
  · refine ciSup_le fun s => ?_
    have hp' : PrecData (f₁' ∘ Equiv.mulLeft s) f₁ :=
      ⟨nonneg_comp hp.1 _, finite_support_comp hp.2.1 _,
        (prec_of_rearr ⟨Equiv.mulLeft s, rfl⟩).trans hp.2.2⟩
    have := hK f₁ (f₁' ∘ Equiv.mulLeft s) l l' h₁ hl hp' hll
    rw [foldl_conv_comp_mulLeft, Function.comp_apply, Equiv.coe_mulLeft] at this
    simpa only [mul_one] using this

end Group

/-! ## Page 16: convolutions of intervals in `ℤ/(2m+1)` -/

namespace Page16

variable {m : ℕ}

/-- The representative in `[0, 2m+1)` of an integer of `[-2(2m+1), 3(2m+1))`. -/
def rep (m : ℕ) (d : ℤ) : ℤ :=
  if d < -(2 * m + 1) then d + 2 * (2 * m + 1) else if d < 0 then d + (2 * m + 1)
  else if d < 2 * m + 1 then d else if d < 2 * (2 * m + 1) then d - (2 * m + 1)
  else d - 2 * (2 * m + 1)

theorem val_cast (d : ℤ) (h1 : -(2 * (2 * m + 1) : ℤ) ≤ d) (h2 : d < 3 * (2 * m + 1)) :
    (((d : ZMod (2 * m + 1)).val : ℕ) : ℤ) = rep m d := by
  rw [ZMod.val_intCast]
  push_cast
  have hn : (0 : ℤ) < 2 * m + 1 := by omega
  unfold rep
  split_ifs with h3 h4 h5 h6
  · rw [← Int.add_mul_emod_self_left d (2 * m + 1) 2,
      Int.emod_eq_of_lt (a := d + (2 * m + 1) * 2) (by omega) (by omega)]
    ring
  · rw [← Int.add_mul_emod_self_left d (2 * m + 1) 1,
      Int.emod_eq_of_lt (a := d + (2 * m + 1) * 1) (by omega) (by omega)]
    ring
  · apply Int.emod_eq_of_lt <;> omega
  · rw [← Int.add_mul_emod_self_left d (2 * m + 1) (-1),
      Int.emod_eq_of_lt (a := d + (2 * m + 1) * (-1)) (by omega) (by omega)]
    ring
  · rw [← Int.add_mul_emod_self_left d (2 * m + 1) (-2),
      Int.emod_eq_of_lt (a := d + (2 * m + 1) * (-2)) (by omega) (by omega)]
    ring

theorem cast_eq_iff {d d' : ℤ} (h1 : -(2 * (2 * m + 1) : ℤ) ≤ d) (h2 : d < 3 * (2 * m + 1))
    (h1' : -(2 * (2 * m + 1) : ℤ) ≤ d') (h2' : d' < 3 * (2 * m + 1)) :
    (d : ZMod (2 * m + 1)) = d' ↔ rep m d = rep m d' := by
  rw [← (ZMod.val_injective _).eq_iff, ← val_cast d h1 h2, ← val_cast d' h1' h2']
  exact Nat.cast_inj.symm

/-- The indicator of the arc `[s, s + L)` of `ℤ/(2m+1)`. -/
def arc (s : ZMod (2 * m + 1)) (L : ℕ) (x : ZMod (2 * m + 1)) : ℕ :=
  if (x - s).val < L then 1 else 0

theorem arc_of_eq {s y : ZMod (2 * m + 1)} {L : ℕ} (d : ℤ) (h : y - s = d)
    (h1 : -(2 * (2 * m + 1) : ℤ) ≤ d) (h2 : d < 3 * (2 * m + 1)) :
    arc s L y = if rep m d < L then 1 else 0 := by
  have key := val_cast d h1 h2
  rw [← h] at key
  unfold arc
  split_ifs <;> omega

theorem eq_cast_val (x : ZMod (2 * m + 1)) : x = ((x.val : ℤ) : ZMod (2 * m + 1)) := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem exists_cast (x : ZMod (2 * m + 1)) :
    ∃ v : ℕ, v < 2 * m + 1 ∧ x = ((v : ℤ) : ZMod (2 * m + 1)) :=
  ⟨x.val, ZMod.val_lt x, eq_cast_val x⟩

theorem rep_facts (m : ℕ) (d : ℤ) (h1 : -(2 * (2 * m + 1) : ℤ) ≤ d)
    (h2 : d < 3 * (2 * m + 1)) :
    0 ≤ rep m d ∧ rep m d < 2 * m + 1 ∧ (rep m d = d + 2 * (2 * m + 1) ∨
      rep m d = d + (2 * m + 1) ∨ rep m d = d ∨ rep m d = d - (2 * m + 1) ∨
      rep m d = d - 2 * (2 * m + 1)) := by
  unfold rep
  split_ifs <;> omega

theorem rep_of_lt {d : ℤ} (h0 : 0 ≤ d) (h : d < 2 * m + 1) : rep m d = d := by
  unfold rep
  split_ifs <;> omega

theorem rep_of_neg {d : ℤ} (h0 : -(2 * m + 1 : ℤ) ≤ d) (h : d < 0) : rep m d = d + (2 * m + 1) := by
  unfold rep
  split_ifs <;> omega

theorem rep_of_ge {d : ℤ} (h0 : 2 * m + 1 ≤ d) (h : d < 2 * (2 * m + 1)) :
    rep m d = d - (2 * m + 1) := by
  unfold rep
  split_ifs <;> omega

/-- `E_i = [-i, i]`. -/
@[montpellier "68, 16"]
def E (m i : ℕ) : ZMod (2 * m + 1) → ℕ := arc ((-(i : ℤ) : ℤ) : ZMod (2 * m + 1)) (2 * i + 1)

/-- `F_j = [m - j, m + 1 + j]` for `j < m`, and `F_m = G`. -/
@[montpellier "68, 16"]
def F (m j : ℕ) : ZMod (2 * m + 1) → ℕ :=
  arc ((((m : ℤ) - j : ℤ)) : ZMod (2 * m + 1)) (min (2 * j + 2) (2 * m + 1))

/-- The convolution of `ℕ`-valued functions on `ℤ/(2m+1)`. -/
def conv (f g : ZMod (2 * m + 1) → ℕ) (x : ZMod (2 * m + 1)) : ℕ := ∑ a, f a * g (x - a)

theorem conv_comm (f g : ZMod (2 * m + 1) → ℕ) : conv f g = conv g f := funext fun x =>
  Fintype.sum_equiv (Equiv.subLeft x) _ _ fun a => by
    rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

theorem conv_neg {f g : ZMod (2 * m + 1) → ℕ} (hf : ∀ x, f (-x) = f x) (hg : ∀ x, g (-x) = g x)
    (x : ZMod (2 * m + 1)) : conv f g (-x) = conv f g x :=
  Fintype.sum_equiv (Equiv.neg _) _ _ fun a => by
    rw [Equiv.neg_apply, hf, ← hg (x - -a)]
    congr 2
    ring

theorem arc_shift (s : ZMod (2 * m + 1)) {L : ℕ} (hL1 : 1 ≤ L) (hL : L ≤ 2 * m + 1)
    (b : ZMod (2 * m + 1)) :
    arc s L (b + 1) + (if b = s + (((L : ℤ) - 1 : ℤ) : ZMod (2 * m + 1)) then 1 else 0) =
      arc s L b + (if b = s + ((-1 : ℤ) : ZMod (2 * m + 1)) then 1 else 0) := by
  obtain ⟨v, hv, hz⟩ := exists_cast (b - s)
  have hv1 : (v : ℤ) < 2 * m + 1 := by exact_mod_cast hv
  have hv0 : (0 : ℤ) ≤ v := Int.natCast_nonneg v
  rw [arc_of_eq ((v : ℤ) + 1) (by rw [add_sub_right_comm, hz]; push_cast; ring) (by omega)
      (by omega), arc_of_eq (v : ℤ) hz (by omega) (by omega)]
  have e1 : b = s + (((L : ℤ) - 1 : ℤ) : ZMod (2 * m + 1)) ↔ rep m v = rep m ((L : ℤ) - 1) := by
    rw [← sub_eq_iff_eq_add', hz]
    exact cast_eq_iff (by omega) (by omega) (by omega) (by omega)
  have e2 : b = s + ((-1 : ℤ) : ZMod (2 * m + 1)) ↔ rep m v = rep m (-1) := by
    rw [← sub_eq_iff_eq_add', hz]
    exact cast_eq_iff (by omega) (by omega) (by omega) (by omega)
  have r1 := rep_facts m ((v : ℤ) + 1) (by omega) (by omega)
  simp only [e1, e2, rep_of_lt hv0 hv1, rep_of_lt (by omega : (0 : ℤ) ≤ (L : ℤ) - 1)
    (by omega : (L : ℤ) - 1 < 2 * m + 1), rep_of_neg (by omega : -(2 * m + 1 : ℤ) ≤ -1)
    (by omega : (-1 : ℤ) < 0)]
  split_ifs <;> omega

theorem conv_shift (A : ZMod (2 * m + 1) → ℕ) (s : ZMod (2 * m + 1)) {L : ℕ} (hL1 : 1 ≤ L)
    (hL : L ≤ 2 * m + 1) (x : ZMod (2 * m + 1)) :
    conv (arc s L) A (x + 1) + A (x - (s + (((L : ℤ) - 1 : ℤ) : ZMod (2 * m + 1)))) =
      conv (arc s L) A x + A (x - (s + ((-1 : ℤ) : ZMod (2 * m + 1)))) := by
  have hs : ∀ P, A (x - P) = ∑ c, (if c = P then 1 else 0) * A (x - c) := fun P => by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h1 : conv (arc s L) A (x + 1) = ∑ c, arc s L (c + 1) * A (x - c) :=
    (Fintype.sum_equiv (Equiv.addRight 1) _ _ fun c => by
      rw [Equiv.coe_addRight, add_sub_add_right_eq_sub]).symm
  rw [hs, hs, h1, conv, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← add_mul, ← add_mul, arc_shift s hL1 hL c]

/-- A telescoping sum. -/
theorem telescope (g : ℕ → ℕ) (hg : ∀ k < m, g (k + 1) ≤ g k) {k : ℕ} (hk : k ≤ m) :
    ∑ l ∈ Finset.range (m + 1),
      (if l < m then g l - g (l + 1) else g m) * (if k ≤ l then 1 else 0) = g k := by
  have h : ∀ d k, k + d = m → ∑ l ∈ Finset.Ico k (m + 1),
      (if l < m then g l - g (l + 1) else g m) = g k := by
    intro d
    induction d with
    | zero =>
      intro k hk
      subst hk
      simp
    | succ d ih =>
      intro k hk
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), ih (k + 1) (by omega),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      have := hg k (by omega)
      omega
  rw [← h (m - k) k (by omega), Finset.range_eq_Ico]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

/-- A symmetric function, decreasing along the levels `p 0, p 1, …, p m`, is a combination with
coefficients in `ℕ` of the level sets `S l = {p 0, …, p l} ∪ -{p 0, …, p l}`. -/
theorem decomp (f : ZMod (2 * m + 1) → ℕ) (S : ℕ → ZMod (2 * m + 1) → ℕ)
    (p : ℕ → ZMod (2 * m + 1)) (hcover : ∀ x, ∃ k ≤ m, x = p k ∨ x = -p k)
    (hS : ∀ k ≤ m, ∀ l ≤ m, S l (p k) = if k ≤ l then 1 else 0)
    (hSn : ∀ l ≤ m, ∀ x, S l (-x) = S l x) (hf : ∀ x, f (-x) = f x)
    (hmono : ∀ k < m, f (p (k + 1)) ≤ f (p k)) :
    ∃ c : ℕ → ℕ, ∀ x, f x = ∑ l ∈ Finset.range (m + 1), c l * S l x := by
  refine ⟨fun l => if l < m then f (p l) - f (p (l + 1)) else f (p m), fun x => ?_⟩
  obtain ⟨k, hk, hx⟩ := hcover x
  have hx' : f x = f (p k) ∧ ∀ l ≤ m, S l x = S l (p k) := by
    rcases hx with rfl | rfl
    · exact ⟨rfl, fun _ _ => rfl⟩
    · exact ⟨hf _, fun l hl => hSn l hl _⟩
  rw [hx'.1, ← telescope (fun k => f (p k)) hmono hk]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  rw [hx'.2 l hl', hS k hk l hl']

theorem E_neg (i : ℕ) (hi : i ≤ m) (x : ZMod (2 * m + 1)) : E m i (-x) = E m i x := by
  obtain ⟨v, hv, rfl⟩ := exists_cast x
  have hv1 : (v : ℤ) < 2 * m + 1 := by exact_mod_cast hv
  have hv0 : (0 : ℤ) ≤ v := Int.natCast_nonneg _
  unfold E
  rw [arc_of_eq ((i : ℤ) - v) (by push_cast; ring) (by omega) (by omega),
    arc_of_eq ((v : ℤ) + i) (by push_cast; ring) (by omega) (by omega)]
  simp only [rep]
  split_ifs <;> omega

theorem F_neg (j : ℕ) (hj : j ≤ m) (x : ZMod (2 * m + 1)) : F m j (-x) = F m j x := by
  obtain ⟨v, hv, rfl⟩ := exists_cast x
  have hv1 : (v : ℤ) < 2 * m + 1 := by exact_mod_cast hv
  have hv0 : (0 : ℤ) ≤ v := Int.natCast_nonneg _
  unfold F
  rw [arc_of_eq (-(v : ℤ) - (m - j)) (by push_cast; ring) (by omega) (by omega),
    arc_of_eq ((v : ℤ) - (m - j)) (by push_cast; ring) (by omega) (by omega)]
  simp only [rep]
  push_cast
  split_ifs <;> omega

theorem coverE (x : ZMod (2 * m + 1)) :
    ∃ k ≤ m, x = ((k : ℤ) : ZMod (2 * m + 1)) ∨ x = -((k : ℤ) : ZMod (2 * m + 1)) := by
  obtain ⟨v, hv, rfl⟩ := exists_cast x
  have hv1 : (v : ℤ) < 2 * m + 1 := by exact_mod_cast hv
  have hv0 : (0 : ℤ) ≤ v := Int.natCast_nonneg _
  by_cases h : v ≤ m
  · exact ⟨v, h, Or.inl rfl⟩
  · refine ⟨2 * m + 1 - v, by omega, Or.inr ?_⟩
    rw [← Int.cast_neg, cast_eq_iff (by omega) (by omega) (by omega)
      (by omega)]
    simp only [rep]
    split_ifs <;> omega

theorem coverF (x : ZMod (2 * m + 1)) : ∃ k ≤ m, x = (((m : ℤ) + 1 + k : ℤ) : ZMod (2 * m + 1)) ∨
    x = -(((m : ℤ) + 1 + k : ℤ) : ZMod (2 * m + 1)) := by
  obtain ⟨v, hv, rfl⟩ := exists_cast x
  have hv1 : (v : ℤ) < 2 * m + 1 := by exact_mod_cast hv
  have hv0 : (0 : ℤ) ≤ v := Int.natCast_nonneg _
  by_cases h : m + 1 ≤ v
  · refine ⟨v - (m + 1), by omega, Or.inl ?_⟩
    rw [cast_eq_iff (by omega) (by omega) (by omega) (by omega)]
    simp only [rep]
    split_ifs <;> omega
  · refine ⟨m - v, by omega, Or.inr ?_⟩
    rw [← Int.cast_neg, cast_eq_iff (by omega) (by omega) (by omega)
      (by omega)]
    simp only [rep]
    split_ifs <;> omega

theorem E_level {k l : ℕ} (hk : k ≤ m) (hl : l ≤ m) :
    E m l ((k : ℤ) : ZMod (2 * m + 1)) = if k ≤ l then 1 else 0 := by
  unfold E
  rw [arc_of_eq ((k : ℤ) + l) (by push_cast; ring) (by omega) (by omega)]
  simp only [rep]
  split_ifs <;> omega

theorem F_level {k l : ℕ} (hk : k ≤ m) (hl : l ≤ m) :
    F m l (((m : ℤ) + 1 + k : ℤ) : ZMod (2 * m + 1)) = if k ≤ l then 1 else 0 := by
  unfold F
  rw [arc_of_eq (1 + (k : ℤ) + l) (by push_cast; ring) (by omega) (by omega)]
  simp only [rep]
  push_cast
  split_ifs <;> omega

theorem mono_step (A : ZMod (2 * m + 1) → ℕ) (s : ZMod (2 * m + 1)) {L : ℕ} (hL1 : 1 ≤ L)
    (hL : L ≤ 2 * m + 1) (x : ZMod (2 * m + 1))
    (h : A (x - (s + ((-1 : ℤ) : ZMod (2 * m + 1)))) ≤
      A (x - (s + (((L : ℤ) - 1 : ℤ) : ZMod (2 * m + 1))))) :
    conv (arc s L) A (x + 1) ≤ conv (arc s L) A x := by
  have := conv_shift A s hL1 hL x
  omega

/-- **Page 16.** In `G = ℤ/(2m+1)`, with `E_i = [-i, i]` (`0 ≤ i ≤ m`, `E_m = G`) and
`F_j = [m - j, m + 1 + j]` (`0 ≤ j ≤ m - 1`, `F_m = G`), the convolutions (of indicator
functions) decompose with nonnegative (integer) coefficients: `F_i * F_j = Σ β^k E_k`,
`E_i * E_j = Σ α^k E_k`, `E_i * F_j = Σ γ^k F_k`. The page writes `E₁ = ε` where `E₀ = {0}` is
meant. -/
@[montpellier "68, 16"]
theorem page16 {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    (∃ β : ℕ → ℕ, ∀ x, conv (F m i) (F m j) x = ∑ k ∈ Finset.range (m + 1), β k * E m k x) ∧
    (∃ α : ℕ → ℕ, ∀ x, conv (E m i) (E m j) x = ∑ k ∈ Finset.range (m + 1), α k * E m k x) ∧
    (∃ γ : ℕ → ℕ, ∀ x, conv (E m i) (F m j) x = ∑ k ∈ Finset.range (m + 1), γ k * F m k x) := by
  have hLF : 1 ≤ min (2 * j + 2) (2 * m + 1) := by omega
  have hLF' : min (2 * j + 2) (2 * m + 1) ≤ 2 * m + 1 := min_le_right _ _
  have hLF'' : (((min (2 * j + 2) (2 * m + 1) : ℕ) : ℤ)) ≤ 2 * m + 1 := by omega
  have hLF''' : 1 ≤ (((min (2 * j + 2) (2 * m + 1) : ℕ) : ℤ)) := by omega
  refine ⟨decomp _ _ _ coverE (fun k hk l hl => E_level hk hl) (fun l hl x => E_neg l hl x)
      (conv_neg (F_neg i hi) (F_neg j hj)) fun k hk => ?_,
    decomp _ _ _ coverE (fun k hk l hl => E_level hk hl) (fun l hl x => E_neg l hl x)
      (conv_neg (E_neg i hi) (E_neg j hj)) fun k hk => ?_,
    decomp _ _ _ coverF (fun k hk l hl => F_level hk hl) (fun l hl x => F_neg l hl x)
      (conv_neg (E_neg i hi) (F_neg j hj)) fun k hk => ?_⟩
  · have hp : (((k + 1 : ℕ) : ℤ) : ZMod (2 * m + 1)) = ((k : ℤ) : ZMod (2 * m + 1)) + 1 := by
      push_cast
      ring
    rw [conv_comm, hp]
    refine mono_step (F m i) (((m : ℤ) - j : ℤ) : ZMod (2 * m + 1)) hLF hLF' _ ?_
    change arc _ _ _ ≤ arc _ _ _
    rw [arc_of_eq ((k : ℤ) - (m - j) + 1 - (m - i)) (by push_cast; ring) (by omega) (by omega),
      arc_of_eq ((k : ℤ) - (m - j) - (((min (2 * j + 2) (2 * m + 1) : ℕ) : ℤ) - 1) - (m - i))
        (by push_cast; ring) (by omega) (by omega)]
    have r1 := rep_facts m ((k : ℤ) - (m - j) + 1 - (m - i)) (by omega) (by omega)
    have r2 := rep_facts m ((k : ℤ) - (m - j) - (((min (2 * j + 2) (2 * m + 1) : ℕ) : ℤ) - 1) -
      (m - i)) (by omega) (by omega)
    push_cast at r2 ⊢
    split_ifs <;> omega
  · have hp : (((k + 1 : ℕ) : ℤ) : ZMod (2 * m + 1)) = ((k : ℤ) : ZMod (2 * m + 1)) + 1 := by
      push_cast
      ring
    rw [conv_comm, hp]
    refine mono_step (E m i) ((-(j : ℤ) : ℤ) : ZMod (2 * m + 1)) (by omega) (by omega) _ ?_
    change arc _ _ _ ≤ arc _ _ _
    rw [arc_of_eq ((k : ℤ) + j + 1 + i) (by push_cast; ring) (by omega) (by omega),
      arc_of_eq ((k : ℤ) - j + i) (by push_cast; ring) (by omega) (by omega)]
    have r1 := rep_facts m ((k : ℤ) + j + 1 + i) (by omega) (by omega)
    have r2 := rep_facts m ((k : ℤ) - j + i) (by omega) (by omega)
    split_ifs <;> omega
  · have hp : (((m : ℤ) + 1 + ((k + 1 : ℕ) : ℤ) : ℤ) : ZMod (2 * m + 1)) =
        (((m : ℤ) + 1 + k : ℤ) : ZMod (2 * m + 1)) + 1 := by
      push_cast
      ring
    rw [conv_comm, hp]
    refine mono_step (E m i) (((m : ℤ) - j : ℤ) : ZMod (2 * m + 1)) hLF hLF' _ ?_
    change arc _ _ _ ≤ arc _ _ _
    rw [arc_of_eq ((k : ℤ) + j + i + 2) (by push_cast; ring) (by omega) (by omega),
      arc_of_eq ((k : ℤ) + j + i + 2 - ((min (2 * j + 2) (2 * m + 1) : ℕ) : ℤ))
        (by push_cast; ring) (by omega) (by omega)]
    have r1 := rep_facts m ((k : ℤ) + j + i + 2) (by omega) (by omega)
    have r2 := rep_facts m ((k : ℤ) + j + i + 2 - ((min (2 * j + 2) (2 * m + 1) : ℕ) : ℤ))
      (by omega) (by omega)
    push_cast at r2 ⊢
    split_ifs <;> omega

end Page16

end Grothendieck.Folder68Arrangements
