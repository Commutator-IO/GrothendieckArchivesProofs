/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.Geometry.Folder72
import Grothendieck.Attr

/-!
# Folder 72: the two chains of invariant subspaces (pages 79–81)

Folder 72 of the Montpellier fonds (« Polyèdres réguliers et hyperpolyèdres réguliers (Calculs en
dimension quelconque) », transcription `transcripts/72/batch-04.fr.tex`, modernised reading
`transcripts/72/72.modern.tex`). This file continues the section « Invariant subspaces » of
`Grothendieck.Folder72`, in the same coordinates: `Z'ᵢ = H₀ ∩ ⋯ ∩ Hᵢ` (`Zp i`),
`Z*ᵢ = Lin(h_{i+1}, …, hₙ)` (`Zs i`), `C` the hyperplane `π = 0` (`Vh`). Page numbers are ours
(the archive's).

To index the two chains from `−1` as the page does, `Zpm j = Z'_{j−1}` and `Zsm j = Z*_{j−1}`
(`Zpm 0 = Z'₋₁ = X`, `Zsm 0 = Z*₋₁ = C`).

## Main results

* `Zpm_lt`, `Zsm_lt`, `Zpm_eq_sup`, `Zsm_eq_sup` (p. 79): the chains
  `Z*ₙ = 0 ⊂ ⋯ ⊂ Z*₋₁ = C` and `Z'ₙ = K c̃ ⊂ ⋯ ⊂ Z'₋₁ = X` (`Zsm_top`, `Zpm_top`), with no
  hypothesis on the `βᵢ`: each inclusion is strict and adds one line, over any nonzero
  commutative ring; `finrank_Zpm`, `finrank_Zsm`: the dimensions over a field.
* `Zpm_succ_eq_Zsm_iff` (pp. 79–80): `Z'ᵢ = Z*_{i−1}` iff `μᵢ = 0` and `βᵢ = β_{i−1} = 0`, the
  first condition on `β` dropped for `i = n`, the second for `i = 0`, over any commutative ring;
  `Zpm_succ_ne_Zsm_of_ρ` (margin of p. 79): `ρ ≠ 0` separates them; `Zl_injective_iff`: the
  `2(n + 2)` spaces are distinct iff these coincidences do not happen; `Zl_injective_of_ρ`.
* `ncard_invariant_le`, `ncard_invariant_eq_iff` (p. 80, Cor (b)): at most `2(n + 2)` invariant
  subspaces, exactly `2(n + 2)` iff all `βᵢ = 0` and all `μᵢ ≠ 0`.
* `Zp_one_le_Vh_iff`, `no_invariant_hyperplane_iff`, `no_invariant_hyperplane_iff'` (p. 81,
  Remarque): for `n ≥ 2`, `C` has no invariant hyperplane iff `β₀ ≠ 0` and not (`β₁ = 0` and
  `H₀ ∩ H₁ ⊂ C`), i.e. not (`β₁ = 0` and `μ₁μ₀ − β₀ = 0`).

## References

* A. Grothendieck, folder 72, pp. 79–81; modernised reading `transcripts/72/72.modern.tex`,
  section XIV.
-/

@[expose] public section

open Module

namespace Grothendieck.Folder72

universe u

variable {R : Type u} [CommRing R] {n : ℕ} {μ β : ℕ → R}

/-! ### The two chains, indexed from `−1` -/

/-- `Zpm j = Z'_{j−1}`: `X` for `j = 0`, `H₀ ∩ ⋯ ∩ H_{j−1}` after. -/
def Zpm (n : ℕ) (μ β : ℕ → R) : ℕ → Submodule R (Fin (n + 2) → R)
  | 0 => ⊤
  | j + 1 => Zp n μ β j

/-- `Zsm j = Z*_{j−1}`: `C` for `j = 0`, `Lin(h_j, …, hₙ)` after. -/
def Zsm (n : ℕ) : ℕ → Submodule R (Fin (n + 2) → R)
  | 0 => Vh n
  | j + 1 => Zs n j

lemma mem_Zpm {j : ℕ} {x : Fin (n + 2) → R} : x ∈ Zpm n μ β j ↔ ∀ k < j, F n μ β k x = 0 := by
  cases j with
  | zero => simp [Zpm]
  | succ j => exact ⟨fun h k hk => h k (by omega), fun h k hk => h k (by omega)⟩

lemma mem_Zsm {j : ℕ} {x : Fin (n + 2) → R} : x ∈ Zsm n j ↔ ∀ k ≤ j, co n k x = 0 := by
  cases j with
  | zero =>
    change co n 0 x = 0 ↔ _
    exact ⟨fun h k hk => by rwa [show k = 0 by omega], fun h => h 0 le_rfl⟩
  | succ j => rfl

lemma Zpm_succ_le (j : ℕ) : Zpm n μ β (j + 1) ≤ Zpm n μ β j :=
  fun _ hx => mem_Zpm.2 fun k hk => mem_Zpm.1 hx k (by omega)

lemma Zsm_succ_le (j : ℕ) : Zsm (R := R) n (j + 1) ≤ Zsm n j :=
  fun _ hx => mem_Zsm.2 fun k hk => mem_Zsm.1 hx k (by omega)

lemma F_vec_self {j : ℕ} (hj : j ≤ n) : F n μ β j (vec μ β j) = 1 := by
  rw [F_apply, co_vec (by omega), co_vec (by omega), co_vec (by omega), y_top,
    y_of_lt (by omega), y_of_lt (by omega)]
  ring

lemma vec_mem_Zpm {j : ℕ} (hj : j ≤ n + 1) : vec μ β j ∈ Zpm n μ β j :=
  mem_Zpm.2 fun _ hk => F_vec hj hk

/-- **Page 79.** `Z'_{j−1} = Z'_j + K ṽ_j`, `ṽ_j` the back-substituted vector of top `j`. -/
@[montpellier "72, 79"]
theorem Zpm_eq_sup {j : ℕ} (hj : j ≤ n) :
    Zpm n μ β j = Zpm n μ β (j + 1) ⊔ R ∙ vec μ β j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (Zpm_succ_le j)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (vec_mem_Zpm (by omega))))
  refine Submodule.mem_sup.2 ⟨x - F n μ β j x • vec μ β j, ?_, F n μ β j x • vec μ β j,
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), sub_add_cancel _ _⟩
  refine mem_Zpm.2 fun k hk => ?_
  rw [map_sub, map_smul, smul_eq_mul]
  rcases (show k < j ∨ k = j by omega) with h | rfl
  · rw [mem_Zpm.1 hx k h, F_vec (by omega) h, mul_zero, sub_zero]
  · rw [F_vec_self hj, mul_one, sub_self]

/-- **Page 79.** `Z*_{j−1} = Z*_j + K h_j`. -/
@[montpellier "72, 79"]
theorem Zsm_eq_sup {j : ℕ} (hj : j ≤ n) :
    Zsm n j = Zsm n (j + 1) ⊔ R ∙ (e n (j + 1) : Fin (n + 2) → R) := by
  refine le_antisymm (fun x hx => ?_) (sup_le (Zsm_succ_le j)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_Zsm.2 fun k hk => co_e_ne (by omega))))
  refine Submodule.mem_sup.2 ⟨x - co n (j + 1) x • e n (j + 1), ?_, co n (j + 1) x • e n (j + 1),
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), sub_add_cancel _ _⟩
  refine mem_Zsm.2 fun k hk => ?_
  rw [map_sub, map_smul, smul_eq_mul]
  rcases (show k ≤ j ∨ k = j + 1 by omega) with h | rfl
  · rw [mem_Zsm.1 hx k h, co_e_ne (by omega), mul_zero, sub_zero]
  · rw [co_e_self _ (by omega), mul_one, sub_self]

/-- **Page 79.** The chain `Z'ₙ ⊂ ⋯ ⊂ Z'₋₁` is strict (any nonzero commutative ring). -/
@[montpellier "72, 79"]
theorem Zpm_lt [Nontrivial R] {j : ℕ} (hj : j ≤ n) : Zpm n μ β (j + 1) < Zpm n μ β j := by
  refine lt_of_le_of_ne (Zpm_succ_le j) fun h => ?_
  have hm : vec μ β j ∈ Zpm n μ β (j + 1) := by rw [h]; exact vec_mem_Zpm (by omega)
  have := mem_Zpm.1 hm j (by omega)
  rw [F_vec_self hj] at this
  exact one_ne_zero this

/-- **Page 79.** The chain `Z*ₙ ⊂ ⋯ ⊂ Z*₋₁` is strict (any nonzero commutative ring). -/
@[montpellier "72, 79"]
theorem Zsm_lt [Nontrivial R] {j : ℕ} (hj : j ≤ n) : Zsm (R := R) n (j + 1) < Zsm n j := by
  refine lt_of_le_of_ne (Zsm_succ_le j) fun h => ?_
  have hm : (e n (j + 1) : Fin (n + 2) → R) ∈ Zsm n j := mem_Zsm.2 fun k hk => co_e_ne (by omega)
  have := mem_Zsm.1 (h ▸ hm) (j + 1) le_rfl
  rw [co_e_self _ (by omega)] at this
  exact one_ne_zero this

/-- `Z'ₙ = H₀ ∩ ⋯ ∩ Hₙ = K c̃`. -/
theorem Zpm_top : Zpm n μ β (n + 1) = R ∙ ct n μ β := by
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    (vec_mem_Zpm le_rfl))
  rw [eq_smul_vec le_rfl x (fun k hk => co_of_le (by omega) x) (mem_Zpm.1 hx)]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- `Z*ₙ = 0`. -/
theorem Zsm_top : Zsm (R := R) n (n + 1) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => funext fun j => ?_
  have := mem_Zsm.1 hx j (by omega)
  rwa [co_of_lt j.isLt] at this

/-! ### Dimensions over a field -/

section Field

variable {K : Type u} [Field K] {μ' β' : ℕ → K}

lemma finrank_sup_span {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {W : Submodule K V} {v : V} (hv : v ∉ W) : finrank K ↥(W ⊔ K ∙ v) = finrank K W + 1 := by
  have h0 : v ≠ 0 := fun h => hv (h ▸ W.zero_mem)
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (K ∙ v)
  rw [((Submodule.disjoint_span_singleton' h0).2 hv).eq_bot, finrank_bot, add_zero,
    finrank_span_singleton h0] at h
  exact h

/-- **Page 79.** `dim Z'_{j−1} = n + 2 − j` (vector dimension; projective `n + 1 − j`). -/
@[montpellier "72, 79"]
theorem finrank_Zpm {j : ℕ} (hj : j ≤ n + 1) : finrank K (Zpm n μ' β' j) = n + 2 - j := by
  induction h : n + 1 - j generalizing j with
  | zero =>
    rw [show j = n + 1 by omega, Zpm_top, finrank_span_singleton ct_ne_zero]
    omega
  | succ m ih =>
    have hv : vec μ' β' j ∉ Zpm n μ' β' (j + 1) := fun hm => by
      have := mem_Zpm.1 hm j (by omega)
      rw [F_vec_self (by omega)] at this
      exact one_ne_zero this
    rw [Zpm_eq_sup (by omega), finrank_sup_span hv, ih (by omega) (by omega)]
    omega

/-- **Page 79.** `dim Z*_{j−1} = n + 1 − j` (vector dimension; projective `n − j`). -/
@[montpellier "72, 79"]
theorem finrank_Zsm {j : ℕ} (hj : j ≤ n + 1) : finrank K (Zsm (R := K) n j) = n + 1 - j := by
  induction h : n + 1 - j generalizing j with
  | zero => rw [show j = n + 1 by omega, Zsm_top, finrank_bot]
  | succ m ih =>
    have hv : (e n (j + 1) : Fin (n + 2) → K) ∉ Zsm n (j + 1) := fun hm => by
      have := mem_Zsm.1 hm (j + 1) le_rfl
      rw [co_e_self _ (by omega)] at this
      exact one_ne_zero this
    rw [Zsm_eq_sup (by omega), finrank_sup_span hv, ih (by omega) (by omega)]

end Field

/-! ### The coincidences `Z'ᵢ = Z*_{i−1}` (pp. 79–80) -/

/-- **Pages 79–80.** For `0 ≤ i ≤ n`, `Z'ᵢ = Z*_{i−1}` iff `μᵢ = 0` and `βᵢ = β_{i−1} = 0`,
the condition `βᵢ = 0` dropped for `i = n` and `β_{i−1} = 0` for `i = 0` (any commutative
ring). -/
@[montpellier "72, 79–80"]
theorem Zpm_succ_eq_Zsm_iff {i : ℕ} (hi : i ≤ n) :
    Zpm n μ β (i + 1) = Zsm n i ↔ μ i = 0 ∧ (i < n → β i = 0) ∧ (0 < i → β (i - 1) = 0) := by
  constructor
  · intro h
    have hmem : ∀ m, i < m → (e n m : Fin (n + 2) → R) ∈ Zpm n μ β (i + 1) := fun m hm =>
      h ▸ mem_Zsm.2 fun k hk => co_e_ne (by omega)
    refine ⟨?_, fun hin => ?_, fun hi0 => ?_⟩
    · have := mem_Zpm.1 (hmem (i + 1) (by omega)) i (by omega)
      rwa [F_apply, co_e_ne (by omega), co_e_self _ (by omega), co_e_ne (by omega), mul_one,
        mul_zero, zero_add, add_zero] at this
    · have := mem_Zpm.1 (hmem (i + 2) (by omega)) i (by omega)
      rw [F_e_succ_succ] at this
      simpa [show i + 2 < n + 2 by omega] using this
    · have := mem_Zpm.1 (hmem (i + 1) (by omega)) (i - 1) (by omega)
      rw [show i + 1 = i - 1 + 2 by omega, F_e_succ_succ] at this
      simpa [show i - 1 + 2 < n + 2 by omega] using this
  · rintro ⟨hμ, hβ, hβ'⟩
    -- the term `βᵢ xᵢ₊₂` of `Fᵢ` vanishes
    have hlast : ∀ x : Fin (n + 2) → R, β i * co n (i + 2) x = 0 := fun x => by
      rcases (show i < n ∨ i = n by omega) with h | rfl
      · rw [hβ h, zero_mul]
      · rw [co_of_le (by omega), mul_zero]
    ext x
    rw [mem_Zpm, mem_Zsm]
    constructor
    · intro hF
      have key : ∀ m k, k + m = i → co n k x = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro k hk
          have h := hF k (by omega)
          rw [F_apply] at h
          rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm
          · rw [show k = i by omega, hμ, zero_mul, hlast, add_zero, add_zero] at h
            rwa [show k = i by omega]
          · rw [ih 0 (by omega) (k + 1) (by omega), mul_zero, add_zero,
              show k + 2 = i + 1 by omega, show k = i - 1 by omega, hβ' (by omega), zero_mul,
              add_zero] at h
            rwa [show k = i - 1 by omega]
          · rw [ih (m - 1) (by omega) (k + 1) (by omega), ih (m - 2) (by omega) (k + 2) (by omega),
              mul_zero, mul_zero, add_zero, add_zero] at h
            exact h
      exact fun k hk => key (i - k) k (by omega)
    · intro hc k hk
      rw [F_apply, hc k (by omega)]
      rcases (show k + 2 ≤ i ∨ k + 1 = i ∨ k = i by omega) with h | h | rfl
      · rw [hc (k + 1) (by omega), hc (k + 2) h]; ring
      · rw [hc (k + 1) (by omega), show k + 2 = i + 1 by omega, show k = i - 1 by omega,
          hβ' (by omega)]
        ring
      · rw [hμ, hlast]; ring

/-- **Margin of p. 79.** If `ρ ≠ 0` (`c ∉ C`), then `Z'ᵢ ≠ Z*_{i−1}`: `c̃` lies in `Z'ᵢ`, not
in `C`. -/
@[montpellier "72, 79"]
theorem Zpm_succ_ne_Zsm_of_ρ (hρ : ρ n μ β ≠ 0) {i : ℕ} (hi : i ≤ n) :
    Zpm n μ β (i + 1) ≠ Zsm n i := by
  intro h
  have hm : ct n μ β ∈ Zpm n μ β (i + 1) := mem_Zpm.2 fun k hk => F_ct (by omega)
  rw [h] at hm
  have := mem_Zsm.1 hm 0 (by omega)
  rw [co_ct_zero] at this
  exact hρ this

/-- The `2(n + 2)` spaces `Z'_{j−1}` (`false`) and `Z*_{j−1}` (`true`), `0 ≤ j ≤ n + 1`. -/
def Zl (n : ℕ) (μ β : ℕ → R) : Bool × Fin (n + 2) → Submodule R (Fin (n + 2) → R)
  | (false, j) => Zpm n μ β j
  | (true, j) => Zsm n j

section Field

variable {K : Type u} [Field K] {μ' β' : ℕ → K}

/-- **Page 79.** The `2(n + 2)` spaces `Z*ᵢ`, `Z'ᵢ` are distinct iff `Z'ᵢ ≠ Z*_{i−1}` for
`0 ≤ i ≤ n` (the only two of the same dimension). -/
@[montpellier "72, 79"]
theorem Zl_injective_iff :
    Function.Injective (Zl n μ' β') ↔ ∀ i ≤ n, Zpm n μ' β' (i + 1) ≠ Zsm n i := by
  constructor
  · intro h i hi heq
    have := @h (false, ⟨i + 1, by omega⟩) (true, ⟨i, by omega⟩) heq
    simp at this
  · intro h
    rintro ⟨_ | _, ⟨j, hj⟩⟩ ⟨_ | _, ⟨j', hj'⟩⟩ heq <;> simp only [Zl] at heq
    · have := congrArg (fun W : Submodule K (Fin (n + 2) → K) => finrank K W) heq
      simp only [finrank_Zpm (show j ≤ n + 1 by omega),
        finrank_Zpm (show j' ≤ n + 1 by omega)] at this
      simp only [Prod.mk.injEq, Fin.mk.injEq, true_and]; omega
    · have := congrArg (fun W : Submodule K (Fin (n + 2) → K) => finrank K W) heq
      simp only [finrank_Zpm (show j ≤ n + 1 by omega),
        finrank_Zsm (show j' ≤ n + 1 by omega)] at this
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact absurd (show j' = i by omega ▸ heq) (h i (by omega))
    · have := congrArg (fun W : Submodule K (Fin (n + 2) → K) => finrank K W) heq
      simp only [finrank_Zsm (show j ≤ n + 1 by omega),
        finrank_Zpm (show j' ≤ n + 1 by omega)] at this
      obtain ⟨i, rfl⟩ : ∃ i, j' = i + 1 := ⟨j' - 1, by omega⟩
      exact absurd (show j = i by omega ▸ heq.symm) (h i (by omega))
    · have := congrArg (fun W : Submodule K (Fin (n + 2) → K) => finrank K W) heq
      simp only [finrank_Zsm (show j ≤ n + 1 by omega),
        finrank_Zsm (show j' ≤ n + 1 by omega)] at this
      simp only [Prod.mk.injEq, Fin.mk.injEq, true_and]; omega

/-- **Margin of p. 79.** If `ρ ≠ 0`, the `Z*ᵢ`, `Z'ᵢ` are all distinct. -/
@[montpellier "72, 79"]
theorem Zl_injective_of_ρ (hρ : ρ n μ' β' ≠ 0) : Function.Injective (Zl n μ' β') :=
  Zl_injective_iff.2 fun _ hi => Zpm_succ_ne_Zsm_of_ρ hρ hi

/-! ### Counting the invariant subspaces (p. 80, Cor (b)) -/

/-- The indices `j` for which `Z'_{j−1}` and `Z*_{j−1}` are invariant. -/
def Allowed (n : ℕ) (β : ℕ → K) (j : ℕ) : Prop := j = 0 ∨ j = n + 1 ∨ β (j - 1) = 0

lemma invariant_iff_exists_Zl (W : Submodule K (Fin (n + 2) → K)) :
    Invariant n μ' β' W ↔ ∃ p : Bool × Fin (n + 2), Allowed n β' p.2 ∧ Zl n μ' β' p = W := by
  rw [invariant_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | ⟨i, hi, hβ, rfl | rfl⟩)
    · exact ⟨(true, Fin.last _), Or.inr (Or.inl rfl), Zsm_top⟩
    · exact ⟨(false, 0), Or.inl rfl, rfl⟩
    · exact ⟨(false, Fin.last _), Or.inr (Or.inl rfl), Zpm_top⟩
    · exact ⟨(true, 0), Or.inl rfl, rfl⟩
    · exact ⟨(false, ⟨i + 1, by omega⟩), Or.inr (Or.inr hβ), rfl⟩
    · exact ⟨(true, ⟨i + 1, by omega⟩), Or.inr (Or.inr hβ), rfl⟩
  · rintro ⟨⟨b, ⟨j, hj⟩⟩, hA, rfl⟩
    rcases j with _ | i
    · cases b
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rcases (show i < n ∨ i = n by omega) with hi | rfl
      · have hβ : β' i = 0 := by
          rcases hA with h | h | h
          · simp at h
          · simp at h; omega
          · simpa using h
        cases b
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, hβ, Or.inl rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, hβ, Or.inr rfl⟩)))
      · cases b
        · exact Or.inr (Or.inr (Or.inl Zpm_top))
        · exact Or.inl Zsm_top

lemma invariant_eq_image [DecidablePred (Allowed n β')] :
    {W | Invariant n μ' β' W} =
      ↑((Finset.univ.filter fun p : Bool × Fin (n + 2) => Allowed n β' p.2).image
        (Zl n μ' β')) := by
  classical
  ext W
  simp [invariant_iff_exists_Zl]

/-- **Page 80, Cor (b).** There are at most `2(n + 2)` invariant subspaces. -/
@[montpellier "72, 80"]
theorem ncard_invariant_le : {W | Invariant n μ' β' W}.ncard ≤ 2 * (n + 2) := by
  classical
  rw [invariant_eq_image, Set.ncard_coe_finset]
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  simp [Finset.card_univ]

/-- **Page 80, Cor (b).** There are exactly `2(n + 2)` invariant subspaces iff `βᵢ = 0`
(`0 ≤ i ≤ n − 1`) and `μᵢ ≠ 0` (`0 ≤ i ≤ n`). -/
@[montpellier "72, 80"]
theorem ncard_invariant_eq_iff :
    {W | Invariant n μ' β' W}.ncard = 2 * (n + 2) ↔
      (∀ i < n, β' i = 0) ∧ ∀ i ≤ n, μ' i ≠ 0 := by
  classical
  have hcard : (Finset.univ : Finset (Bool × Fin (n + 2))).card = 2 * (n + 2) := by
    simp [Finset.card_univ]
  rw [invariant_eq_image, Set.ncard_coe_finset]
  set s := Finset.univ.filter fun p : Bool × Fin (n + 2) => Allowed n β' p.2
  constructor
  · intro h
    have h1 : s.card = 2 * (n + 2) :=
      le_antisymm (hcard ▸ Finset.card_filter_le _ _) (h ▸ Finset.card_image_le)
    have hs : s = Finset.univ := Finset.eq_univ_of_card _ (h1.trans hcard.symm)
    have hall : ∀ p : Bool × Fin (n + 2), Allowed n β' p.2 := fun p => by
      have : p ∈ s := hs ▸ Finset.mem_univ p
      simpa [s] using this
    have hβ : ∀ i < n, β' i = 0 := by
      intro i hi
      rcases hall (false, ⟨i + 1, by omega⟩) with h0 | h0 | h0
      · simp at h0
      · simp at h0; omega
      · simpa using h0
    refine ⟨hβ, fun i hi hμ => ?_⟩
    have hinj : Function.Injective (Zl n μ' β') := by
      have := Finset.card_image_iff.1 (h.trans h1.symm)
      rw [hs, Finset.coe_univ] at this
      exact Set.injOn_univ.1 this
    refine Zl_injective_iff.1 hinj i hi ((Zpm_succ_eq_Zsm_iff hi).2 ⟨hμ, hβ i, fun hi0 => ?_⟩)
    exact hβ (i - 1) (by omega)
  · rintro ⟨hβ, hμ⟩
    have hs : s = Finset.univ := Finset.eq_univ_iff_forall.2 fun p => by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨b, ⟨j, hj⟩⟩ := p
      change j = 0 ∨ j = n + 1 ∨ β' (j - 1) = 0
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · exact Or.inl h0
      · rcases (show j = n + 1 ∨ j - 1 < n by omega) with h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (hβ _ h1))
    have hinj : Function.Injective (Zl n μ' β') :=
      Zl_injective_iff.2 fun i hi heq => hμ i hi ((Zpm_succ_eq_Zsm_iff hi).1 heq).1
    rw [hs, Finset.card_image_of_injective _ hinj, hcard]

end Field

/-! ### The Remarque of p. 81 -/

/-- **Page 81.** For `n ≥ 2` and `β₁ = 0`, `H₀ ∩ H₁ ⊂ C` iff `μ₁μ₀ − β₀ = 0` (any commutative
ring). -/
@[montpellier "72, 81"]
theorem Zp_one_le_Vh_iff (hn : 2 ≤ n) (hβ : β 1 = 0) :
    Zp n μ β 1 ≤ Vh n ↔ μ 1 * μ 0 - β 0 = 0 := by
  constructor
  · intro h
    have hm : vec μ β 2 ∈ Zp n μ β 1 := fun k hk => F_vec (by omega) (by omega)
    have h0 : co n 0 (vec μ β 2) = 0 := h hm
    rw [co_vec (by omega), y_rec (by omega), y_rec (by omega), y_top, y_of_lt (by omega)] at h0
    linear_combination h0
  · intro h x hx
    change co n 0 x = 0
    have h0 := hx 0 (by omega)
    have h1 := hx 1 le_rfl
    rw [F_apply] at h0 h1
    rw [hβ, zero_mul, add_zero] at h1
    linear_combination h0 - μ 0 * h1 + co n 2 x * h

section Field

variable {K : Type u} [Field K] {μ' β' : ℕ → K}

/-- **Page 81, Remarque.** For `n ≥ 2`, `C` has no invariant hyperplane iff `β₀ ≠ 0` and not
(`β₁ = 0` and `H₀ ∩ H₁ ⊂ C`). -/
@[montpellier "72, 81"]
theorem no_invariant_hyperplane_iff (hn : 2 ≤ n) :
    (¬ ∃ W : Submodule K (Fin (n + 2) → K), Invariant n μ' β' W ∧ W ≤ Vh n ∧ finrank K W = n) ↔
      β' 0 ≠ 0 ∧ ¬ (β' 1 = 0 ∧ Zp n μ' β' 1 ≤ Vh n) := by
  have hZs : finrank K (Zs (R := K) n 0) = n + 1 - 1 := finrank_Zsm (j := 1) (by omega)
  have hZp : finrank K (Zp n μ' β' 1) = n + 2 - 2 := finrank_Zpm (j := 2) (by omega)
  constructor
  · intro h
    refine ⟨fun h0 => h ⟨Zs n 0, Zs_invariant h0, Zs_le_Vh 0, by omega⟩, fun ⟨h1, hle⟩ =>
      h ⟨Zp n μ' β' 1, Zp_invariant (by omega) h1, hle, by omega⟩⟩
  · rintro ⟨h0, h1⟩ ⟨W, hW, hle, hdim⟩
    rcases (invariant_le_Vh_iff W).1 ⟨hW, hle⟩ with
      rfl | rfl | ⟨-, rfl⟩ | ⟨i, hi, hβ, rfl | ⟨rfl, hle'⟩⟩
    · rw [finrank_bot] at hdim; omega
    · have : finrank K (Vh n : Submodule K (Fin (n + 2) → K)) = n + 1 - 0 :=
        finrank_Zsm (j := 0) (by omega)
      omega
    · rw [finrank_span_singleton ct_ne_zero] at hdim; omega
    · have : finrank K (Zs (R := K) n i) = n + 1 - (i + 1) :=
        finrank_Zsm (j := i + 1) (by omega)
      obtain rfl : i = 0 := by omega
      exact h0 hβ
    · have : finrank K (Zp n μ' β' i) = n + 2 - (i + 1) :=
        finrank_Zpm (j := i + 1) (by omega)
      obtain rfl : i = 1 := by omega
      exact h1 ⟨hβ, hle'⟩

/-- **Page 81, Remarque**, the form below the brace: for `n ≥ 2`, `C` has no invariant
hyperplane iff `β₀ ≠ 0` and not (`β₁ = 0` and `μ₁μ₀ − β₀ = 0`). -/
@[montpellier "72, 81"]
theorem no_invariant_hyperplane_iff' (hn : 2 ≤ n) :
    (¬ ∃ W : Submodule K (Fin (n + 2) → K), Invariant n μ' β' W ∧ W ≤ Vh n ∧ finrank K W = n) ↔
      β' 0 ≠ 0 ∧ ¬ (β' 1 = 0 ∧ μ' 1 * μ' 0 - β' 0 = 0) := by
  rw [no_invariant_hyperplane_iff hn]
  refine and_congr_right fun _ => not_congr ⟨fun ⟨h1, h⟩ => ⟨h1, (Zp_one_le_Vh_iff hn h1).1 h⟩,
    fun ⟨h1, h⟩ => ⟨h1, (Zp_one_le_Vh_iff hn h1).2 h⟩⟩

end Field

end Grothendieck.Folder72
