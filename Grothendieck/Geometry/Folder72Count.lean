/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Geometry.Folder72Subspaces
import Grothendieck.Attr

/-!
# Folder 72: the number of invariant subspaces (complement to pages 79–80)

Page 80 gives an upper bound `2(n + 2)` for the number of the subspaces invariant under
`τ₀, …, τₙ`, and the case of equality (`Folder72.ncard_invariant_le`, `ncard_invariant_eq_iff`).
Here is the exact number, over any field, for all values of `μᵢ` and `βᵢ`.

## Main results

* `ncard_invariant_add`: `N + d = 4 + 2z`, where `z` is the number of the `i < n` with `βᵢ = 0` and
  `d` the number of the `m ≤ n` with `μₘ = 0` and `β_{m−1} = β_m = 0` (the condition on `β_{m−1}` is
  dropped for `m = 0`, that on `β_m` for `m = n`), i.e. the number of the coincidences
  `Z'ₘ = Z*_{m−1}` of `Folder72.Zpm_succ_eq_Zsm_iff`.
* `ncard_invariant_eq_four_iff`: for `n ≥ 2`, there are exactly four invariant subspaces if and only
  if no `βᵢ` is zero.
* `ncard_invariant_eq_four_iff_one`: for `n = 1`, if and only if `β₀ ≠ 0` or `β₀ = μ₀ = μ₁ = 0`.

These statements are not on the pages; they carry no tag.

## Sources

The three statements are Theorem 41.10 and Proposition 41.11 of Book IV of the text
aiXiv 261217.000002, produced by an AI and checked by no person. The proofs here are ours, from the
results of `Folder72Subspaces`; the hypothesis `1 + μᵢ ≠ 0` of the book is not used.

## References

* A. Grothendieck, folder 72, pp. 79–80
-/

@[expose] public section

open Module

namespace Grothendieck.Folder72

universe u

variable {K : Type u} [Field K] {n : ℕ} {μ' β' : ℕ → K}

/-- The coincidence `Z'ₘ = Z*_{m−1}`: `μₘ = 0` and the adjacent `β` are zero. -/
def Coin (n : ℕ) (μ β : ℕ → K) (m : ℕ) : Prop :=
  μ m = 0 ∧ (m < n → β m = 0) ∧ (0 < m → β (m - 1) = 0)

theorem Zsm_inj {j j' : ℕ} (hj : j ≤ n + 1) (hj' : j' ≤ n + 1)
    (h : Zsm (R := K) n j = Zsm n j') : j = j' := by
  have := congrArg (fun W : Submodule K (Fin (n + 2) → K) => finrank K W) h
  simp only [finrank_Zsm hj, finrank_Zsm hj'] at this
  omega

theorem Zpm_inj {j j' : ℕ} (hj : j ≤ n + 1) (hj' : j' ≤ n + 1)
    (h : Zpm n μ' β' j = Zpm n μ' β' j') : j = j' := by
  have := congrArg (fun W : Submodule K (Fin (n + 2) → K) => finrank K W) h
  simp only [finrank_Zpm hj, finrank_Zpm hj'] at this
  omega

theorem Zpm_eq_Zsm {j j' : ℕ} (hj : j ≤ n + 1) (hj' : j' ≤ n + 1)
    (h : Zpm n μ' β' j = Zsm n j') : j = j' + 1 := by
  have := congrArg (fun W : Submodule K (Fin (n + 2) → K) => finrank K W) h
  simp only [finrank_Zpm hj, finrank_Zsm hj'] at this
  omega

open Classical in
/-- The indices `j ≤ n + 1` for which `Z'_{j−1}` and `Z*_{j−1}` are invariant. -/
noncomputable def allowed (n : ℕ) (β : ℕ → K) : Finset ℕ :=
  (Finset.range (n + 2)).filter (Allowed n β)

open Classical in
theorem card_allowed :
    (allowed n β').card = 2 + ((Finset.range n).filter fun i => β' i = 0).card := by
  have h : allowed n β' =
      insert 0 (insert (n + 1) (((Finset.range n).filter fun i => β' i = 0).image (· + 1))) := by
    ext j
    simp only [allowed, Allowed, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · rintro ⟨hj, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · by_cases h0 : j = 0
        · exact Or.inl h0
        by_cases h1 : j = n + 1
        · exact Or.inr (Or.inl h1)
        exact Or.inr (Or.inr ⟨j - 1, ⟨by omega, h⟩, by omega⟩)
    · rintro (rfl | rfl | ⟨i, ⟨hi, h⟩, rfl⟩)
      · exact ⟨by omega, Or.inl rfl⟩
      · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
      · exact ⟨by omega, Or.inr (Or.inr h)⟩
  rw [h, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (add_left_injective 1)]
  · omega
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, not_exists, not_and]
    omega
  · simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨by omega, fun i _ => by omega⟩

open Classical in
/-- The exact number of the invariant subspaces: `N + d = 4 + 2z`, `z` the number of the `i < n`
with `βᵢ = 0`, `d` the number of the coincidences. The statement is that of the AI-produced text
quoted in the header; the proof is ours. -/
theorem ncard_invariant_add :
    {W | Invariant n μ' β' W}.ncard + ((Finset.range (n + 1)).filter (Coin n μ' β')).card =
      4 + 2 * ((Finset.range n).filter fun i => β' i = 0).card := by
  have hle {j : ℕ} (hj : j ∈ allowed n β') : j ≤ n + 1 := by
    have := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    omega
  have h1 : {W | Invariant n μ' β' W} =
      (((allowed n β').image (Zpm n μ' β') ∪ (allowed n β').image (Zsm n) :
        Finset (Submodule K (Fin (n + 2) → K))) : Set _) := by
    ext W
    rw [Set.mem_ofPred_eq, invariant_iff_exists_Zl, Finset.mem_coe, Finset.mem_union,
      Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨_ | _, j⟩, hA, h⟩
      · exact Or.inl ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 j.isLt, hA⟩, h⟩
      · exact Or.inr ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 j.isLt, hA⟩, h⟩
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨(false, ⟨j, Finset.mem_range.1 (Finset.mem_filter.1 hj).1⟩),
          (Finset.mem_filter.1 hj).2, h⟩
      · exact ⟨(true, ⟨j, Finset.mem_range.1 (Finset.mem_filter.1 hj).1⟩),
          (Finset.mem_filter.1 hj).2, h⟩
  have h2 : (allowed n β').image (Zpm n μ' β') ∩ (allowed n β').image (Zsm n) =
      ((Finset.range (n + 1)).filter (Coin n μ' β')).image (Zsm n) := by
    ext W
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, ⟨m, hm, h⟩⟩
      obtain rfl := Zpm_eq_Zsm (hle hj) (hle hm) h.symm
      have hmn : m ≤ n := by have := hle hj; omega
      exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
        (Zpm_succ_eq_Zsm_iff hmn).1 h.symm⟩, h⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨hmn, hc⟩ := Finset.mem_filter.1 hm
      have hmn : m ≤ n := by have := Finset.mem_range.1 hmn; omega
      refine ⟨⟨m + 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩,
        (Zpm_succ_eq_Zsm_iff hmn).2 hc⟩, ⟨m, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
          ?_⟩, rfl⟩⟩
      · rcases Nat.lt_or_ge m n with h | h
        · exact Or.inr (Or.inr (hc.2.1 h))
        · exact Or.inr (Or.inl (by omega))
      · rcases Nat.eq_zero_or_pos m with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (hc.2.2 h))
  have h3 := Finset.card_union_add_card_inter ((allowed n β').image (Zpm n μ' β'))
    ((allowed n β').image (Zsm n))
  rw [h2, Finset.card_image_of_injOn (fun a ha b hb h => Zpm_inj (hle ha) (hle hb) h),
    Finset.card_image_of_injOn (s := allowed n β') (fun a ha b hb h => Zsm_inj (hle ha) (hle hb) h),
    Finset.card_image_of_injOn (fun a ha b hb h => by
      have ha := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
      have hb := Finset.mem_range.1 (Finset.mem_filter.1 hb).1
      exact Zsm_inj (by omega) (by omega) h), card_allowed] at h3
  rw [h1, Set.ncard_coe_finset, h3]
  ring

/-- For `n ≥ 2` there are exactly four invariant subspaces if and only if no `βᵢ`, `i < n`, is
zero. The statement is that of the AI-produced text quoted in the header; the proof is ours. -/
theorem ncard_invariant_eq_four_iff (hn : 2 ≤ n) :
    {W | Invariant n μ' β' W}.ncard = 4 ↔ ∀ i < n, β' i ≠ 0 := by
  classical
  have h := ncard_invariant_add (n := n) (μ' := μ') (β' := β')
  set D := (Finset.range (n + 1)).filter (Coin n μ' β') with hD
  set Z := (Finset.range n).filter fun i => β' i = 0 with hZ
  have mD {m : ℕ} (hm : m ∈ D) : m ≤ n ∧ (m < n → m ∈ Z) ∧ (0 < m → m - 1 ∈ Z) := by
    obtain ⟨h1, -, h2, h3⟩ := Finset.mem_filter.1 hm
    have h1 := Finset.mem_range.1 h1
    exact ⟨by omega, fun h => Finset.mem_filter.2 ⟨Finset.mem_range.2 h, h2 h⟩,
      fun h => Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h3 h⟩⟩
  constructor
  · intro h4 i hi hβ
    rw [h4] at h
    have hdz : D.card = 2 * Z.card := by omega
    have hiZ : i ∈ Z := Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hβ⟩
    have h5 : D ⊆ insert n Z := fun m hm => by
      rcases Nat.lt_or_ge m n with h | h
      · exact Finset.mem_insert_of_mem ((mD hm).2.1 h)
      · exact Finset.mem_insert.2 (Or.inl (by have := (mD hm).1; omega))
    have h6 := (Finset.card_le_card h5).trans (Finset.card_insert_le _ _)
    have h7 : 0 < Z.card := Finset.card_pos.2 ⟨i, hiZ⟩
    have h8 : Z.card = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h8
    have hD2 : D.card = 2 := by omega
    obtain ⟨x, y, hxy, hDxy⟩ := Finset.card_eq_two.1 hD2
    have hx := mD (hDxy ▸ Finset.mem_insert_self x {y})
    have hy := mD (hDxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    simp only [ha, Finset.mem_singleton] at hx hy
    omega
  · intro hβ
    have hZ0 : Z = ∅ := Finset.filter_eq_empty_iff.2 fun i hi => hβ i (Finset.mem_range.1 hi)
    have hD0 : D = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun m hm => by
      obtain ⟨h1, h2, h3⟩ := mD hm
      rw [hZ0] at h2 h3
      rcases Nat.lt_or_ge m n with h4 | h4
      · exact Finset.notMem_empty _ (h2 h4)
      · exact Finset.notMem_empty _ (h3 (by omega))
    rw [hZ0, hD0, Finset.card_empty] at h
    exact h

/-- For `n = 1` there are exactly four invariant subspaces if and only if `β₀ ≠ 0` or
`β₀ = μ₀ = μ₁ = 0`. The statement is that of the AI-produced text quoted in the header; the proof
is ours. -/
theorem ncard_invariant_eq_four_iff_one :
    {W | Invariant 1 μ' β' W}.ncard = 4 ↔ β' 0 ≠ 0 ∨ (β' 0 = 0 ∧ μ' 0 = 0 ∧ μ' 1 = 0) := by
  classical
  have h := ncard_invariant_add (n := 1) (μ' := μ') (β' := β')
  have c0 : Coin 1 μ' β' 0 ↔ μ' 0 = 0 ∧ β' 0 = 0 :=
    ⟨fun h => ⟨h.1, h.2.1 one_pos⟩, fun h => ⟨h.1, fun _ => h.2, fun h => (lt_irrefl _ h).elim⟩⟩
  have c1 : Coin 1 μ' β' 1 ↔ μ' 1 = 0 ∧ β' 0 = 0 :=
    ⟨fun h => ⟨h.1, h.2.2 one_pos⟩, fun h => ⟨h.1, fun h => (lt_irrefl _ h).elim, fun _ => h.2⟩⟩
  rw [show Finset.range (1 + 1) = {0, 1} from rfl, show Finset.range 1 = {0} from rfl,
    Finset.filter_insert, Finset.filter_singleton, Finset.filter_singleton] at h
  simp only [c0, c1] at h
  by_cases hb : β' 0 = 0 <;> by_cases h0 : μ' 0 = 0 <;> by_cases h1 : μ' 1 = 0 <;>
    simp [hb, h0, h1] at h ⊢ <;> omega

end Grothendieck.Folder72
