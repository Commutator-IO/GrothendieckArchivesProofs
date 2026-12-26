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
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Algebra.Group.Support
public import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Linarith
import Grothendieck.Attr

/-!
# Folder 68: the pairing `|f, g|` and weak majorisation (pages 18–19)

The first two sections of the arrangements of folder 68 (« (1) `|f, g|` », « (2) `f' ≺ f` »,
pp. 18–19). Two functions `f, f' : G → ℝ` are equivalent (« éparpillement », `f ∼ f'`) if
`f' = f ∘ σ` for a permutation `σ` of `G`, and `|f, g| = sup_{f' ∼ f} ⟨f', g⟩`; `f' ≺ f` if
`|f', g| ≤ |f, g|` for every `g`.

## Main results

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
* (p. 19) NB: `≺` is a preorder coarser than `∼` (`page19_preorder`); NB: the sup of
  `⟨f', g⟩` over `f' ≺ f` is `|f, g|`, attained at some `f' ∼ f` (`page19_nb`); Cor:
  `f' ≺ f` iff `|f', g'| ≤ |f, g|` whenever `g' ≺ g` (`page19_cor`).

## Implementation notes

The page writes the proposition of (1) for `f'`, `g'` in the classes of `f`, `g`; by the NB it
is stated for `f`, `g`. `|f, A|` is `|f, 1_A|`.

## Not formalised

The three equivalent forms of `f ∼ f'` (same decreasing sequence of nonzero values; same image
measure); `f' ∼ f` iff `|f', g| = |f, g|` for all `g` (or all finite `A`); condition c) of the
Proposition of (2), through the decreasing rearrangement `A(f)`, and that the equivalence
associated with `≺` is `∼`; the convolution conditions « prétassé », « tassé » and
« condition K » on a group (pp. 19–21).

## References

* A. Grothendieck, folder 68, pp. 18–19; modernised reading `transcripts/68/68.modern.tex`,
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

/-- `|f, g|` is attained (`f, g ∈ ℝ[G]⁺`): the sums `⟨f ∘ σ, g⟩` take finitely many values. -/
theorem exists_eq_pairSupp {f g : H → ℝ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) : ∃ σ : Perm H, ∑ᶠ i, f (σ i) * g i = pairSupp f g := by
  classical
  let F : Perm H → ℝ := fun σ => ∑ᶠ i, f (σ i) * g i
  have hr : (Set.range f).Finite := ((hf.image f).union (Set.finite_singleton 0)).subset (by
    rintro _ ⟨i, rfl⟩
    by_cases h : f i = 0
    · exact Or.inr h
    · exact Or.inl ⟨i, h, rfl⟩)
  have : Finite (Set.range f) := hr.to_subtype
  let Φ : (hg.toFinset → Set.range f) → ℝ := fun φ => ∑ i : hg.toFinset, (φ i : ℝ) * g i
  have hfin : (Set.range F).Finite := (Set.finite_range Φ).subset (by
    rintro _ ⟨σ, rfl⟩
    refine ⟨fun i => ⟨f (σ i), Set.mem_range_self _⟩, ?_⟩
    change ∑ i : hg.toFinset, f (σ i) * g i = ∑ᶠ i, f (σ i) * g i
    rw [Finset.sum_coe_sort hg.toFinset (fun i => f (σ i) * g i),
      finsum_eq_sum_of_support_subset _ (support_mul_subset (fun i => f (σ i)) hg)])
  obtain ⟨σ, hσ⟩ := Set.Nonempty.csSup_mem (Set.range_nonempty F) hfin
  exact ⟨σ, hσ⟩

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

/-- **Page 19, NB.** `≺` is a preorder, and `f' ∼ f` implies `f' ≺ f` and `f ≺ f'` (that the
associated equivalence is exactly `∼` is not formalised). -/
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

end Supp

end Grothendieck.Folder68Arrangements
