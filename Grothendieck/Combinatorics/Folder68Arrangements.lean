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
import Mathlib.Tactic.Linarith
import Grothendieck.Attr

/-!
# Folder 68: the pairing `|f, g|` of rearrangements (page 18)

The first section of the arrangements of folder 68 (« (1) `|f, g|` », p. 18), for a finite set
`G`. Two functions `f, f' : G → ℝ` are equivalent (« éparpillement », `f ∼ f'`) if
`f' = f ∘ σ` for a permutation `σ` of `G`, and `|f, g| = sup_{f' ∼ f} ⟨f', g⟩`.

## Main results

* (p. 18) `|f, g|` is also `sup_{g' ∼ g} ⟨f, g'⟩` and `sup_{f' ∼ f, g' ∼ g} ⟨f', g'⟩`
  (`page18_pair`); NB: it depends only on the classes of `f` and `g` (`page18_nb`); margin:
  `|f, g| = ‖f‖₂²` if `f ∼ g` (`page18_margin`).
* (p. 18, Proposition, label struck) for `f, g ≥ 0`, `⟨f, g⟩` attains `|f, g|` iff all the
  level sets `E_α(f)`, `E_β(g)` (`α, β > 0`) are comparable for inclusion, iff a total order
  on `G` makes `f` and `g` both decreasing (`page18_prop`): the equality case of the
  rearrangement inequality (Mathlib's `Monovary.sum_comp_perm_smul_le_sum_smul`).

## Implementation notes

The page takes `G` any set and `f, g` finitely supported, `≥ 0` (`ℝ[G]⁺`); here `G` is finite
and the pairing, a supremum over the finite group of permutations, is a maximum. The page
writes the proposition for `f'`, `g'` in the classes of `f`, `g`; by the NB it is stated for
`f`, `g`.

## Not formalised

The rest of pp. 18–21: `f' ∼ f` iff `|f', g| = |f, g|` for all `g` (or all finite `A`); weak
majorisation `f' ≺ f` and the equivalence of a)–c) (the decreasing rearrangement `A(f)` is not
in Mathlib); the convolution conditions « prétassé », « tassé » and « condition K » on a group.

## References

* A. Grothendieck, folder 68, p. 18; modernised reading `transcripts/68/68.modern.tex`,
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

end Grothendieck.Folder68Arrangements
