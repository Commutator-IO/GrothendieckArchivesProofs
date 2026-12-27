/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.Geometry.Folder72Continuants
import Grothendieck.Attr

/-!
# Folder 72: the expansion of the continuants, the halves `L'`, and the centre `c̃`

Folder 72 of the Montpellier fonds (« Polyèdres réguliers et hyperpolyèdres réguliers (Calculs en
dimension quelconque) », transcription `transcripts/72/batch-03.fr.tex`, modernised reading
`transcripts/72/72.modern.tex`). This file continues `Grothendieck.Folder72Continuants` with
three computations of pages 48–53 left open there. Page numbers are ours (the archive's).

## Main results

* `K_expand`: a tridiagonal determinant is the sum, over the sets `J` of pairwise disjoint pairs
  `{j, j + 1}`, of `(−1)^{|J|}` times the product of the diagonal entries they leave and of the
  products `uⱼlⱼ` of the pairs (`adm k`: the first elements `j`, no two consecutive).
* `Δ_expand`, `L_expand`: the two expansions of p. 48,
  `Δₙ = Σ_p (−1)^p 2^{n−2p} Σ ∏_{J'} Cᵢ ∏_{J''} Cⱼ²` and
  `Lₙ(B₁, …) = Σ_p (−1)^p 2^{n−2p} Σ_J B_J` over the sets without two consecutive integers
  (written there for `L_{n−1}`, the index slip noted in the register).
* `L'`: his halves (pp. 48–50), `Lₖ` for `k` even and `½Lₖ` for `k` odd, defined over any
  commutative ring by the expansion (`two_mul_L'_odd`); `L'_one` (p. 49), the two relations
  `L'_even_rec`, `L'_odd_rec` of p. 51, and the congruence `L'_odd_mod_two` of p. 50.
* `delta'_even_mod_two`, `delta'_odd_bordered_mod_two`, `delta'_odd_mod_two`,
  `delta_even_bordered_mod_two`: the four congruences modulo `2` of p. 50 for the halves `δ'`
  and for `δ_{2m+2}(1, B₀, …)`, two of them squares (`Bf_even_mul`).
* `fE`: the form `f` of p. 47 on `E` (basis `s₀ = a₋₁, a₀, …, aₙ`); `two_mul_fE`: its polar
  form has the Gram matrix `gramE` of p. 45.
* `psi_ct`: `ψ(c̃) = −σπ` (p. 52); `fE_ct`: `f(c̃) = −½σρ = −σ'ρ'` (p. 52), over any
  commutative ring; `fE_c'`: `f(c') = −σ'/ρ'` for `n` even; `fE_plane`: the form on the plane
  `⟨s₀, c̃⟩`, `g(λ, μ) = −σλμ − σ'ρ'μ²` (p. 53).

## Not formalised

What follows `g` on pp. 53–54 (the cases `n` even and `2` invertible or characteristic `2`, the
étale double cover `Q_X ∩ D₀`), and the smoothness criteria of p. 52 through
half-discriminants (Mathlib has no half-discriminant). The halves `δ'ₙ` of the determinants are
not defined: they enter only through the products `B · L'` of p. 50. The remark « pas de
cancellation » of p. 48 (the monomials of the expansion are distinct) is not stated.

## References

* A. Grothendieck, folder 72, pp. 45–53; modernised reading `transcripts/72/72.modern.tex`,
  section X.
-/

@[expose] public section

namespace Grothendieck.Folder72Continuants

open Finset
open scoped Matrix

variable {R : Type*} [CommRing R]

/-! ### Sets of non-consecutive indices (p. 48) -/

/-- `i ↦ i + 1`. -/
def shiftEmb : ℕ ↪ ℕ := ⟨fun i => i + 1, add_left_injective 1⟩

@[simp] lemma shiftEmb_apply (i : ℕ) : shiftEmb i = i + 1 := rfl

lemma range_succ_eq (k : ℕ) : range (k + 1) = insert 0 ((range k).map shiftEmb) :=
  range_add_one' k

@[simp] lemma zero_not_mem_map (t : Finset ℕ) : 0 ∉ t.map shiftEmb := by simp

@[simp] lemma succ_mem_map (t : Finset ℕ) (i : ℕ) : i + 1 ∈ t.map shiftEmb ↔ i ∈ t :=
  mem_map' shiftEmb

/-- `J ⊆ [0, k − 2]` has no two consecutive elements. -/
def Adm (k : ℕ) (J : Finset ℕ) : Prop := ∀ i ∈ J, i + 1 < k ∧ i + 1 ∉ J

instance (k : ℕ) (J : Finset ℕ) : Decidable (Adm k J) := by unfold Adm; infer_instance

/-- The sets of non-consecutive indices. -/
def adm (k : ℕ) : Finset (Finset ℕ) := (range k).powerset.filter (Adm k)

lemma adm_zero : adm 0 = {∅} := by decide
lemma adm_one : adm 1 = {∅} := by decide

lemma Adm_map (k : ℕ) (t : Finset ℕ) : Adm (k + 1) (t.map shiftEmb) ↔ Adm k t := by
  simp only [Adm, forall_mem_map, shiftEmb_apply, succ_mem_map]
  exact forall₂_congr fun i _ => and_congr (by omega) Iff.rfl

lemma mem_map_shift (t : Finset ℕ) (x : ℕ) : x ∈ t.map shiftEmb ↔ 1 ≤ x ∧ x - 1 ∈ t := by
  simp only [mem_map, shiftEmb_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · rintro ⟨h, h'⟩
    exact ⟨x - 1, h', by omega⟩

lemma mem_insert_map_map (s : Finset ℕ) (x : ℕ) :
    x ∈ insert 0 ((s.map shiftEmb).map shiftEmb) ↔ x = 0 ∨ 2 ≤ x ∧ x - 2 ∈ s := by
  rw [mem_insert, mem_map_shift, mem_map_shift, Nat.sub_sub]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h3⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega, h2⟩

lemma Adm_insert (k : ℕ) (s : Finset ℕ) :
    Adm (k + 2) (insert 0 ((s.map shiftEmb).map shiftEmb)) ↔ Adm k s := by
  constructor
  · intro h i hi
    have h1 := h (i + 2) ((mem_insert_map_map s _).2 (Or.inr ⟨by omega, by simpa using hi⟩))
    refine ⟨by omega, fun hs => h1.2 ((mem_insert_map_map s _).2 (Or.inr ⟨by omega, ?_⟩))⟩
    simpa using hs
  · intro h x hx
    rw [mem_insert_map_map] at hx
    rcases hx with rfl | ⟨h2, hs⟩
    · refine ⟨by omega, fun h1 => ?_⟩
      rw [mem_insert_map_map] at h1
      omega
    · have := h _ hs
      refine ⟨by omega, fun h1 => ?_⟩
      rw [mem_insert_map_map] at h1
      rcases h1 with h1 | ⟨_, h1⟩
      · omega
      · exact this.2 (by rwa [show x - 2 + 1 = x + 1 - 2 by omega])

lemma not_Adm_insert (k : ℕ) (s : Finset ℕ) :
    ¬ Adm (k + 2) (insert 0 ((insert 0 (s.map shiftEmb)).map shiftEmb)) := by
  intro h
  have := (h 0 (mem_insert_self _ _)).2
  simp at this

lemma powerset_map_shift (s : Finset ℕ) :
    (s.map shiftEmb).powerset = s.powerset.map (mapEmbedding shiftEmb).toEmbedding := by
  ext t
  simp only [mem_powerset, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    subset_map_iff]
  exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩

lemma sum_adm (k : ℕ) (f : Finset ℕ → R) :
    ∑ J ∈ adm (k + 2), f J = ∑ t ∈ adm (k + 1), f (t.map shiftEmb) +
      ∑ s ∈ adm k, f (insert 0 ((s.map shiftEmb).map shiftEmb)) := by
  have hA : ∑ t ∈ (range (k + 1)).powerset,
      (if Adm (k + 2) (t.map shiftEmb) then f (t.map shiftEmb) else 0) =
      ∑ t ∈ adm (k + 1), f (t.map shiftEmb) := by
    rw [adm, sum_filter]
    exact sum_congr rfl fun t _ => by simp only [Adm_map]
  have hB : ∑ t ∈ (range (k + 1)).powerset,
      (if Adm (k + 2) (insert 0 (t.map shiftEmb)) then f (insert 0 (t.map shiftEmb)) else 0) =
      ∑ s ∈ adm k, f (insert 0 ((s.map shiftEmb).map shiftEmb)) := by
    rw [range_succ_eq k, sum_powerset_insert (zero_not_mem_map _), powerset_map_shift, sum_map,
      sum_map, adm, sum_filter]
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, Adm_insert, not_Adm_insert,
      ite_false, sum_const_zero,
      add_zero]
  rw [adm, sum_filter, range_succ_eq (k + 1), sum_powerset_insert (zero_not_mem_map _),
    powerset_map_shift, sum_map, sum_map]
  exact congrArg₂ (· + ·) hA hB

/-- The indices covered by the pairs `{j, j + 1}`, `j ∈ J`. -/
def cov (J : Finset ℕ) : Finset ℕ := J ∪ J.map shiftEmb

/-- The term of `J`: the pairs `{j, j + 1}` take `−uⱼlⱼ`, the other indices `dᵢ`. -/
def contTerm (k : ℕ) (d u l : ℕ → R) (J : Finset ℕ) : R :=
  (-1) ^ #J * (∏ i ∈ range k \ cov J, d i) * ∏ j ∈ J, (u j * l j)

lemma contTerm_map (k : ℕ) (d u l : ℕ → R) (t : Finset ℕ) :
    contTerm (k + 1) d u l (t.map shiftEmb) = d 0 * contTerm k (sh d) (sh u) (sh l) t := by
  have hs : range (k + 1) \ cov (t.map shiftEmb) = insert 0 ((range k \ cov t).map shiftEmb) := by
    rw [range_succ_eq, cov, cov, ← map_union, insert_sdiff_of_notMem _ (zero_not_mem_map _),
      Finset.map_sdiff]
  rw [contTerm, contTerm, hs, prod_insert (zero_not_mem_map _), prod_map, prod_map, card_map]
  simp only [shiftEmb_apply, sh]
  ring

lemma contTerm_insert (k : ℕ) (d u l : ℕ → R) (s : Finset ℕ) :
    contTerm (k + 2) d u l (insert 0 ((s.map shiftEmb).map shiftEmb)) =
      -(u 0 * l 0) * contTerm k (sh (sh d)) (sh (sh u)) (sh (sh l)) s := by
  have hs : range (k + 2) \ cov (insert 0 ((s.map shiftEmb).map shiftEmb)) =
      ((range k \ cov s).map shiftEmb).map shiftEmb := by
    ext x
    match x with
    | 0 => simp [cov]
    | 1 => simp [cov]
    | x + 2 =>
      simp only [cov, mem_sdiff, mem_range, mem_union, mem_map_shift, mem_insert_map_map]
      simp
  rw [contTerm, contTerm, hs, prod_map, prod_map, prod_insert (zero_not_mem_map _), prod_map,
    prod_map, card_insert_of_notMem (zero_not_mem_map _), card_map, card_map]
  simp only [shiftEmb_apply, sh]
  ring

/-- The expansion of the continuant over the sets of non-consecutive indices. -/
theorem K_expand : ∀ (k : ℕ) (d u l : ℕ → R), K k d u l = ∑ J ∈ adm k, contTerm k d u l J
  | 0, d, u, l => by simp [adm_zero, K, contTerm]
  | 1, d, u, l => by simp [adm_one, K, contTerm, cov]
  | k + 2, d, u, l => by
    rw [sum_adm, K, K_expand (k + 1), K_expand k, mul_sum, mul_sum, sub_eq_add_neg,
      ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun t _ => (contTerm_map _ _ _ _ _).symm
    · exact sum_congr rfl fun s _ => by rw [contTerm_insert]; ring


lemma disjoint_of_mem_adm {k : ℕ} {J : Finset ℕ} (hJ : J ∈ adm k) :
    Disjoint J (J.map shiftEmb) := by
  rw [disjoint_left]
  intro i hi hi'
  rw [mem_map_shift] at hi'
  have := ((mem_filter.1 hJ).2 (i - 1) hi'.2).2
  rw [show i - 1 + 1 = i by omega] at this
  exact this hi

lemma cov_subset {k : ℕ} {J : Finset ℕ} (hJ : J ∈ adm k) : cov J ⊆ range k := by
  intro x hx
  rw [cov, mem_union, mem_map_shift] at hx
  have h := (mem_filter.1 hJ).2
  rw [mem_range]
  rcases hx with hx | ⟨h1, hx⟩
  · have := (h x hx).1; omega
  · have := (h _ hx).1; omega

lemma card_cov {k : ℕ} {J : Finset ℕ} (hJ : J ∈ adm k) : #(cov J) = 2 * #J := by
  rw [cov, card_union_of_disjoint (disjoint_of_mem_adm hJ), card_map]; ring

/-- `J` and its pairs leave `k − 2|J|` indices. -/
lemma card_compl {k : ℕ} {J : Finset ℕ} (hJ : J ∈ adm k) :
    #(range k \ cov J) = k - 2 * #J := by
  rw [card_sdiff_of_subset (cov_subset hJ), card_range, card_cov hJ]

lemma two_mul_card_le {k : ℕ} {J : Finset ℕ} (hJ : J ∈ adm k) : 2 * #J ≤ k := by
  rw [← card_cov hJ, ← card_range k]
  exact card_le_card (cov_subset hJ)

/-- The expansion of p. 48,
`Δₙ(C₀, …, C_{n−1}) = Σ_p (−1)^p 2^{n−2p} Σ ∏_{i ∈ J'} Cᵢ ∏_{j ∈ J''} Cⱼ²`, the inner sum over
the `p` disjoint pairs `{j, j + 1}` of `[0, n − 1]` (here `J` is the set of their first
elements, `J' = [0, n − 1] ∖ ⋃ {j, j + 1}` the indices they leave, `J'' = J + 1` their last
elements). -/
@[montpellier "72, 48"]
theorem Δ_expand (k : ℕ) (C : ℕ → R) :
    Δ k C = ∑ J ∈ adm k, (-1) ^ #J * 2 ^ (k - 2 * #J) *
      (∏ i ∈ range k \ cov J, C i) * ∏ j ∈ J.map shiftEmb, C j ^ 2 := by
  rw [Δ, K_expand]
  refine sum_congr rfl fun J hJ => ?_
  rw [contTerm, prod_mul_distrib, prod_const, card_compl hJ, prod_map]
  have h : ∀ j, -C (j + 1) * -C (j + 1) = C (shiftEmb j) ^ 2 := fun j => by
    rw [shiftEmb_apply]; ring
  simp only [h]
  ring

/-- The expansion of p. 48 (written there for `L_{n−1}`, the `Lₙ` of pp. 50–51):
`Lₙ(B₁, …, B_{n−1}) = Σ_p (−1)^p 2^{n−2p} Σ_J B_J`, over the sets `J` of `p` indices of
`[1, n − 1]` containing no two consecutive integers (here `B₁ = B 0`). -/
@[montpellier "72, 48"]
theorem L_expand (k : ℕ) (B : ℕ → R) :
    L k B = ∑ J ∈ adm k, (-1) ^ #J * 2 ^ (k - 2 * #J) * ∏ j ∈ J, B j := by
  rw [L, K_expand]
  refine sum_congr rfl fun J hJ => ?_
  rw [contTerm, prod_const, card_compl hJ]
  simp only [one_mul]

/-! ### The halves `L'` (pp. 48–51) -/

/-- `½Lₖ` for `k` odd: the expansion of `Lₖ` with every power of `2` lowered by one. -/
def Lh (k : ℕ) (B : ℕ → R) : R :=
  ∑ J ∈ adm k, (-1) ^ #J * 2 ^ (k - 2 * #J - 1) * ∏ j ∈ J, B j

/-- His `L'ₖ` (pp. 48–50): `Lₖ` for `k` even, `½Lₖ` for `k` odd (defined over any commutative
ring, since every term of `L_{2m+1}` is even). -/
def L' (k : ℕ) (B : ℕ → R) : R := if Even k then L k B else Lh k B

lemma L'_even (m : ℕ) (B : ℕ → R) : L' (2 * m) B = L (2 * m) B := by
  simp [L']

lemma L'_odd (m : ℕ) (B : ℕ → R) : L' (2 * m + 1) B = Lh (2 * m + 1) B := by
  simp [L']

/-- `2 L'_{2m+1} = L_{2m+1}`. -/
theorem two_mul_L'_odd (m : ℕ) (B : ℕ → R) : 2 * L' (2 * m + 1) B = L (2 * m + 1) B := by
  rw [L'_odd, Lh, L_expand, mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have := two_mul_card_le hJ
  obtain ⟨e, he⟩ : ∃ e, 2 * m + 1 - 2 * #J = e + 1 := ⟨2 * m - 2 * #J, by omega⟩
  rw [he, Nat.add_sub_cancel, pow_succ]
  ring

/-- `L'₁ = 1` (p. 49). -/
@[montpellier "72, 49"]
theorem L'_one (B : ℕ → R) : L' 1 B = 1 := by
  rw [show 1 = 2 * 0 + 1 from rfl, L'_odd, Lh, adm_one]
  simp

/-- The first relation of p. 51, `L'_{2m}(B₁, …) = 4L'_{2m−1}(B₂, …) − B₁L_{2m−2}(B₃, …)`. -/
@[montpellier "72, 51"]
theorem L'_even_rec (m : ℕ) (B : ℕ → R) :
    L' (2 * m + 2) B = 4 * L' (2 * m + 1) (sh B) - B 0 * L (2 * m) (sh (sh B)) := by
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, L'_even, show 2 * (m + 1) = 2 * m + 2 by ring,
    L_succ_succ, ← two_mul_L'_odd]
  ring

/-- The second relation of p. 51, `L'_{2m+1}(B₁, …) = L_{2m}(B₂, …) − B₁L'_{2m−1}(B₃, …)`. -/
@[montpellier "72, 51"]
theorem L'_odd_rec (m : ℕ) (B : ℕ → R) :
    L' (2 * m + 3) B = L (2 * m + 2) (sh B) - B 0 * L' (2 * m + 1) (sh (sh B)) := by
  rw [show 2 * m + 3 = 2 * (m + 1) + 1 by ring, L'_odd, L'_odd, Lh, Lh,
    show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, sum_adm, L_expand, mul_sum, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    rw [card_map, prod_map, show 2 * m + 1 + 2 - 2 * #t - 1 = 2 * m + 2 - 2 * #t by omega]
    rfl
  · refine sum_congr rfl fun s _ => ?_
    rw [card_insert_of_notMem (zero_not_mem_map _), card_map, card_map,
      prod_insert (zero_not_mem_map _), prod_map, prod_map,
      show 2 * m + 1 + 2 - 2 * (#s + 1) - 1 = 2 * m + 1 - 2 * #s - 1 by omega]
    simp only [shiftEmb_apply, sh]
    ring

/-- The congruence of p. 50, modulo `2`: `L'_{2m+1}(B₁, …, B_{2m}) ≡ B₂B₄⋯B_{2m} + B₁B₃⋯B_{2m−1}
+ Σ_{1 ≤ i ≤ m−1} (B₁⋯B_{2i−1})(B_{2i+2}⋯B_{2m})`, the products running over every other
index (here `B₁ = B 0`; the term `i = 0` of the sum is `B₂B₄⋯B_{2m}`, the term `i = m` is
`B₁B₃⋯B_{2m−1}`). -/
@[montpellier "72, 50"]
theorem L'_odd_mod_two (m : ℕ) (B : ℕ → R) :
    ∃ c : R, L' (2 * m + 1) B =
      ∑ i ∈ range (m + 1), (∏ j ∈ range i, B (2 * j)) * ∏ j ∈ Ico i m, B (2 * j + 1) + 2 * c := by
  induction m generalizing B with
  | zero => exact ⟨0, by rw [L'_one]; simp⟩
  | succ m ih =>
    obtain ⟨c₁, h₁⟩ := L_even_mod_two (m + 1) (sh B)
    obtain ⟨c₂, h₂⟩ := ih (sh (sh B))
    have hT : ∑ i ∈ range (m + 2), (∏ j ∈ range i, B (2 * j)) *
          ∏ j ∈ Ico i (m + 1), B (2 * j + 1) =
        B 0 * ∑ i ∈ range (m + 1), (∏ j ∈ range i, sh (sh B) (2 * j)) *
          ∏ j ∈ Ico i m, sh (sh B) (2 * j + 1) + ∏ j ∈ range (m + 1), sh B (2 * j) := by
      rw [sum_range_succ', mul_sum, prod_range_zero, one_mul, ← range_eq_Ico]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [prod_range_succ', ← prod_Ico_add' (fun x => B (2 * x + 1)) i m 1]
      simp only [sh, mul_add, mul_one, mul_zero, add_assoc, Nat.reduceAdd]
      ring
    refine ⟨c₁ - B 0 * c₂ - B 0 * ∑ i ∈ range (m + 1), (∏ j ∈ range i, sh (sh B) (2 * j)) *
      ∏ j ∈ Ico i m, sh (sh B) (2 * j + 1), ?_⟩
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, L'_odd_rec,
      show 2 * m + 2 = 2 * (m + 1) by ring, h₁, h₂, show m + 1 + 1 = m + 2 by ring, hT]
    ring

/-! ### The halves `δ'` modulo `2` (p. 50)

The top of p. 50 writes his halves through the factorisation by `B`:
`δ'ₙ(B₀, …, B_{n−1}) = B₀ⁿB₁ⁿ⁻¹⋯B_{n−1} L'ₙ(B₁, …, B_{n−1})` and
`δ'_{n+1}(1, B₀, …, B_{n−1}) = B₀ⁿ⋯B_{n−1} L'_{n+1}(B₀, …, B_{n−1})`, as for `δ` (`Δ_cprod`,
`Δ_bordered`). The congruences of the page are stated on these products. -/

/-- `B₀^{2m}B₁^{2m−1}⋯B_{2m−1} · B₁B₃⋯B_{2m−1}` is the square of
`(B₀B₁)^m(B₂B₃)^{m−1}⋯(B_{2m−2}B_{2m−1})`. -/
lemma Bf_even_mul (m : ℕ) (B : ℕ → R) :
    Bf (2 * m) B * ∏ j ∈ range m, B (2 * j + 1) =
      (∏ j ∈ range m, (B (2 * j) * B (2 * j + 1)) ^ (m - j)) ^ 2 := by
  induction m generalizing B with
  | zero => simp [Bf]
  | succ m ih =>
    have h := ih (sh (sh B))
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Bf_succ, Bf_succ, prod_range_succ',
      prod_range_succ']
    simp only [sh] at h ⊢
    simp only [Nat.add_sub_add_right, Nat.sub_zero, mul_zero, zero_add]
    have e2 : ∀ j, 2 * (j + 1) = 2 * j + 1 + 1 := fun j => by ring
    simp only [e2]
    rw [mul_pow, ← h]
    ring

/-- **Page 50.** `δ'_{2m}(B₀, …, B_{2m−1}) ≡ [(B₀B₁)^m(B₂B₃)^{m−1}⋯(B_{2m−2}B_{2m−1})]² mod 2`,
with `δ'_{2m} = B₀^{2m}⋯B_{2m−1} L'_{2m}(B₁, …, B_{2m−1})`. -/
@[montpellier "72, 50"]
theorem delta'_even_mod_two (m : ℕ) (B : ℕ → R) :
    ∃ c : R, Bf (2 * m) B * L' (2 * m) (sh B) =
      (∏ j ∈ range m, (B (2 * j) * B (2 * j + 1)) ^ (m - j)) ^ 2 + 2 * c := by
  obtain ⟨c, hc⟩ := L_even_mod_two m (sh B)
  refine ⟨Bf (2 * m) B * c, ?_⟩
  rw [L'_even, hc, ← Bf_even_mul]
  simp only [sh]
  ring

/-- **Page 50.** `δ'_{2m+1}(1, B₀, …, B_{2m−1}) = B₀^{2m}⋯B_{2m−1} L'_{2m+1}(B₀, …, B_{2m−1})
≡ B₀^{2m}⋯B_{2m−1} [B₀B₂⋯B_{2m−2} + B₁B₃⋯B_{2m−1} + Σ_{1 ≤ i ≤ m−1} (B₀B₂⋯B_{2i−2})
(B_{2i+1}B_{2i+3}⋯B_{2m−1})] mod 2` (the page writes the arguments `(B₀, …, B_{2m−1})`). -/
@[montpellier "72, 50"]
theorem delta'_odd_bordered_mod_two (m : ℕ) (B : ℕ → R) :
    ∃ c : R, Bf (2 * m) B * L' (2 * m + 1) B = Bf (2 * m) B *
      ∑ i ∈ range (m + 1), (∏ j ∈ range i, B (2 * j)) * ∏ j ∈ Ico i m, B (2 * j + 1) +
        2 * c := by
  obtain ⟨c, hc⟩ := L'_odd_mod_two m B
  exact ⟨Bf (2 * m) B * c, by rw [hc]; ring⟩

/-- **Page 50.** `δ'_{2m+1}(B₀, …, B_{2m}) = B₀^{2m+1}⋯B_{2m} L'_{2m+1}(B₁, …, B_{2m}) ≡
B₀^{2m+1}⋯B_{2m} [B₂B₄⋯B_{2m} + B₁B₃⋯B_{2m−1} + Σ_{1 ≤ i ≤ m−1} (B₁B₃⋯B_{2i−1})
(B_{2i+2}B_{2i+4}⋯B_{2m})] mod 2`; the page writes `B_{2i+1}` for the `B_{2i+2}` of its line
`L'_{2m+1}` above. -/
@[montpellier "72, 50"]
theorem delta'_odd_mod_two (m : ℕ) (B : ℕ → R) :
    ∃ c : R, Bf (2 * m + 1) B * L' (2 * m + 1) (sh B) = Bf (2 * m + 1) B *
      ∑ i ∈ range (m + 1), (∏ j ∈ range i, B (2 * j + 1)) * ∏ j ∈ Ico i m, B (2 * j + 2) +
        2 * c := by
  obtain ⟨c, hc⟩ := L'_odd_mod_two m (sh B)
  exact ⟨Bf (2 * m + 1) B * c, by rw [hc]; simp only [sh]; ring⟩

/-- **Page 50.** `δ_{2m+2}(1, B₀, …, B_{2m}) ≡ [B₀^{m+1}(B₁B₂)^m⋯(B_{2m−1}B_{2m})]² mod 2`. -/
@[montpellier "72, 50"]
theorem delta_even_bordered_mod_two (m : ℕ) (B : ℕ → R) :
    ∃ c : R, Δ (2 * m + 2) (cprod (cons1 B)) =
      (B 0 ^ (m + 1) * ∏ j ∈ range m, (B (2 * j + 1) * B (2 * j + 2)) ^ (m - j)) ^ 2 +
        2 * c := by
  obtain ⟨c, hc⟩ := L_even_mod_two (m + 1) B
  refine ⟨Bf (2 * m + 1) B * c, ?_⟩
  have h := Bf_even_mul m (sh B)
  simp only [sh] at h
  rw [Δ_bordered, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, hc, Bf_succ, prod_range_succ']
  simp only [mul_zero]
  have e : ∀ j, 2 * (j + 1) = 2 * j + 1 + 1 := fun j => by ring
  have e' : ∀ j, 2 * j + 2 = 2 * j + 1 + 1 := fun j => by ring
  simp only [e, e']
  rw [mul_pow, ← h]
  ring

/-! ### The centre `c̃` (pp. 52–53) -/

/-- Row `i` of a tridiagonal matrix applied to a vector. -/
lemma tri_mulVec (d u l : ℕ → R) (m : ℕ) (x : ℕ → R) (i : Fin m) :
    (tri d u l m *ᵥ fun j => x j) i = (match (i : ℕ) with | 0 => 0 | k + 1 => l k * x k) +
      d i * x i + if (i : ℕ) + 1 < m then u i * x (i + 1) else 0 := by
  obtain ⟨i, hi⟩ := i
  simp only [Matrix.mulVec, dotProduct, tri]
  rw [Fin.sum_univ_eq_sum_range (fun j => (if j = i then d i else if j = i + 1 then u i else
    if i = j + 1 then l j else 0) * x j) m]
  have split : ∀ j, (if j = i then d i else if j = i + 1 then u i else
      if i = j + 1 then l j else 0) * x j = ((if j = i then d i * x j else 0) +
      (if j = i + 1 then u i * x j else 0)) + if i = j + 1 then l j * x j else 0 := by
    intro j
    split_ifs <;> first | omega | ring
  simp only [split, sum_add_distrib, sum_ite_eq', mem_range, hi, ↓reduceIte]
  rcases i with _ | k
  · simp
  · simp only [Nat.add_right_cancel_iff, sum_ite_eq, mem_range, show k < m by omega,
      ↓reduceIte]
    ring

/-- The form `f` of p. 47 on `E`, in the coordinates `x₀ = ξ₋₁` (on `s₀ = a₋₁`) and
`x_{k+1} = ξₖ` (on `aₖ`): `f(aₖ) = cₖ`, `f(s₀) = 0`, and `−cₖ` before `ξ_{k−1}ξₖ`
(`φ(s₀, a₀) = −1`). -/
def fE (n : ℕ) (β : ℕ → R) (x : ℕ → R) : R :=
  ∑ k ∈ range (n + 1), c β k * x (k + 1) ^ 2 - ∑ k ∈ range (n + 1), c β k * x k * x (k + 1)

/-- `gramE` (p. 45) is the matrix of the polar form `φ` of `fE`: `2f(x) = ⟨x, ψ(x)⟩`. -/
theorem two_mul_fE (n : ℕ) (β x : ℕ → R) :
    2 * fE n β x = ∑ i : Fin (n + 2), x i * (gramE n β *ᵥ fun j => x j) i := by
  let g : ℕ → R := fun i => x i * ((match i with | 0 => 0 | k + 1 => -c β k * x k) +
    (if i = 0 then 0 else 2 * c β (i - 1)) * x i + if i + 1 < n + 2 then -c β i * x (i + 1)
      else 0)
  have hg : ∀ i : Fin (n + 2), x i * (gramE n β *ᵥ fun j => x j) i = g i := fun i => by
    rw [gramE, tri_mulVec]
  simp only [hg]
  rw [Fin.sum_univ_eq_sum_range g, sum_range_succ']
  have hB : ∑ k ∈ range (n + 1), (if k + 1 + 1 < n + 2 then x (k + 1) * (-c β (k + 1) *
      x (k + 1 + 1)) else 0) = -∑ k ∈ range n, c β (k + 1) * x (k + 1) * x (k + 1 + 1) := by
    rw [sum_range_succ, ← sum_neg_distrib]
    simp only [show ¬ n + 1 + 1 < n + 2 by omega, ↓reduceIte, add_zero]
    refine sum_congr rfl fun k hk => ?_
    simp only [show k + 1 + 1 < n + 2 by rw [mem_range] at hk; omega, ↓reduceIte]
    ring
  have hg' : ∀ k, g (k + 1) = (x (k + 1) * (-c β k * x k) + 2 * c β k * x (k + 1) ^ 2) +
      if k + 1 + 1 < n + 2 then x (k + 1) * (-c β (k + 1) * x (k + 1 + 1)) else 0 := by
    intro k
    simp only [g, Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte]
    split_ifs <;> ring
  have h0 : g 0 = -(x 0 * x 1) := by simp [g, c]
  have hA : ∑ k ∈ range (n + 1), x (k + 1) * (-c β k * x k) =
      -(∑ k ∈ range n, c β (k + 1) * x (k + 1) * x (k + 1 + 1) + c β 0 * x 0 * x 1) := by
    rw [← sum_range_succ' (fun k => c β k * x k * x (k + 1)), ← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hD : ∑ k ∈ range (n + 1), 2 * c β k * x (k + 1) ^ 2 =
      2 * ∑ k ∈ range (n + 1), c β k * x (k + 1) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hc0 : c β 0 = 1 := by simp [c]
  simp only [hg', sum_add_distrib, hB, h0, hA, hD]
  rw [fE, sum_range_succ' (fun k => c β k * x k * x (k + 1)), hc0]
  ring

open Grothendieck.Folder72 in
/-- `ψ(c̃) = −σπ` (p. 52, already p. 47): `φ(aᵢ, c̃) = 0` for `0 ≤ i ≤ n` (the equations
`⟨c̃, a'ᵢ⟩ = 0` of p. 51) and `φ(s₀, c̃) = −σ`, `σ = Lₙ(β₁, …, β_{n−1})`. -/
@[montpellier "72, 47, 52"]
theorem psi_ct (n : ℕ) (β : ℕ → R) (i : Fin (n + 2)) :
    (gramE n β *ᵥ ct n (fun _ => -2) β) i = if (i : ℕ) = 0 then -L n (sh β) else 0 := by
  have hct : ct n (fun _ => -2) β = fun j : Fin (n + 2) => y (fun _ => -2) β (n + 1) j := rfl
  rw [hct, gramE, tri_mulVec]
  obtain ⟨i, hi⟩ := i
  rcases i with _ | k
  · simp [c, ← σ_eq_L]
  · have hrec := y_rec (μ := fun _ => -2) (β := β) (show k < n + 1 by omega)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, c_succ]
    split_ifs with h
    · linear_combination (-c β k) * hrec
    · rw [y_of_lt (show n + 1 < k + 2 by omega)] at hrec
      linear_combination (-c β k) * hrec

open Grothendieck.Folder72 in
/-- `2f(c̃) = ⟨c̃, ψ(c̃)⟩ = −σρ` (p. 52). -/
theorem two_mul_fE_ct (n : ℕ) (β : ℕ → R) :
    2 * fE n β (y (fun _ => -2) β (n + 1)) = -(L n (sh β) * L (n + 1) β) := by
  rw [two_mul_fE, show (fun j : Fin (n + 2) => y (fun _ => -2) β (n + 1) j) =
    ct n (fun _ => -2) β from rfl]
  simp only [psi_ct, Fin.sum_univ_succ, Fin.val_zero, ↓reduceIte, Fin.val_succ,
    Nat.add_one_ne_zero, mul_zero, sum_const_zero, add_zero]
  rw [← ρ_eq_L]
  change ρ n (fun _ => -2) β * _ = _
  ring

lemma map_K {S : Type*} [CommRing S] (φ : R →+* S) :
    ∀ (k : ℕ) (d u l : ℕ → R), φ (K k d u l) = K k (φ ∘ d) (φ ∘ u) (φ ∘ l)
  | 0, d, u, l => by simp [K]
  | 1, d, u, l => by simp [K]
  | k + 2, d, u, l => by
    rw [K, K, map_sub, map_mul, map_mul, map_mul, map_K φ (k + 1), map_K φ k]
    rfl

lemma map_L {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) (B : ℕ → R) :
    φ (L k B) = L k (φ ∘ B) := by
  rw [L, L, map_K]
  congr 1 <;> funext i <;> simp [map_ofNat]

lemma map_L' {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) (B : ℕ → R) :
    φ (L' k B) = L' k (φ ∘ B) := by
  unfold L'
  split_ifs
  · exact map_L φ k B
  · simp [Lh, map_sum, map_prod, map_ofNat]

lemma map_fE {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (β x : ℕ → R) :
    φ (fE n β x) = fE n (φ ∘ β) (φ ∘ x) := by
  simp [fE, c, map_sum, map_prod]

lemma fE_congr {n : ℕ} {β x x' : ℕ → R} (h : ∀ k ≤ n + 1, x k = x' k) :
    fE n β x = fE n β x' := by
  unfold fE
  congr 1 <;> refine sum_congr rfl fun k hk => ?_ <;> rw [mem_range] at hk
  · rw [h (k + 1) (by omega)]
  · rw [h k (by omega), h (k + 1) (by omega)]

open Grothendieck.Folder72 in
lemma fE_y (n : ℕ) (β : ℕ → R) :
    fE n β (y (fun _ => -2) β (n + 1)) = fE n β (fun k => L (n + 1 - k) (fun j => β (n - 1 - j))) :=
  fE_congr fun k hk => by
    have := ξ_eq_L n β (n + 1 - k) (by omega)
    rwa [show n + 1 - (n + 1 - k) = k by omega] at this

/-- `2σ'ρ' = σρ`: of `n` and `n + 1`, exactly one is odd. -/
lemma two_mul_L'_mul (n : ℕ) (B : ℕ → R) :
    2 * (L' n (sh B) * L' (n + 1) B) = L n (sh B) * L (n + 1) B := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [L'_even, ← two_mul_L'_odd m B]
    ring
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, L'_even, ← two_mul_L'_odd m (sh B)]
    ring

open Grothendieck.Folder72 in
/-- `f(c̃) = −½σρ = −σ'ρ'` (p. 52), over any commutative ring (the division by `2` is done in
`ℤ[β]`). -/
@[montpellier "72, 52"]
theorem fE_ct (n : ℕ) (β : ℕ → R) :
    fE n β (y (fun _ => -2) β (n + 1)) = -(L' n (sh β) * L' (n + 1) β) := by
  let X : ℕ → MvPolynomial ℕ ℤ := MvPolynomial.X
  have hX : fE n X (fun k => L (n + 1 - k) (fun j => X (n - 1 - j))) =
      -(L' n (sh X) * L' (n + 1) X) := by
    have h := two_mul_fE_ct n X
    rw [fE_y] at h
    refine mul_left_cancel₀ (two_ne_zero : (2 : MvPolynomial ℕ ℤ) ≠ 0) ?_
    rw [h, mul_neg, two_mul_L'_mul]
  set φ := MvPolynomial.eval₂Hom (Int.castRingHom R) β
  have h := congrArg φ hX
  have e1 : φ ∘ X = β := funext fun i => by simp [φ, X]
  have e2 : φ ∘ sh X = sh β := funext fun i => by simp [φ, X, sh]
  have e3 : (φ ∘ fun k => L (n + 1 - k) (fun j => X (n - 1 - j))) =
      fun k => L (n + 1 - k) (fun j => β (n - 1 - j)) := funext fun k => by
    rw [Function.comp_apply, map_L]
    exact congrArg _ (funext fun j => by simp [φ, X])
  rw [map_fE, map_neg, map_mul, map_L', map_L', e1, e2, e3] at h
  rw [fE_y, h]

lemma fE_smul (n : ℕ) (β x : ℕ → R) (a : R) :
    fE n β (fun k => a * x k) = a ^ 2 * fE n β x := by
  simp only [fE, mul_sub, mul_sum]
  congr 1 <;> refine sum_congr rfl fun k _ => ?_ <;> ring

open Grothendieck.Folder72 in
/-- `f(c') = f(c̃/ρ') = −σ'/ρ'` for `n` even (p. 52), over a field, `ρ' ≠ 0`. -/
@[montpellier "72, 52"]
theorem fE_c' {K : Type*} [Field K] (m : ℕ) (β : ℕ → K) (h : L' (2 * m + 1) β ≠ 0) :
    fE (2 * m) β (fun k => y (fun _ => -2) β (2 * m + 1) k / L' (2 * m + 1) β) =
      -(L' (2 * m) (sh β) / L' (2 * m + 1) β) := by
  simp only [div_eq_inv_mul]
  rw [fE_smul, fE_ct]
  field_simp

lemma fE_add_s0 (n : ℕ) (β x : ℕ → R) (a : R) :
    fE n β (fun k => (if k = 0 then a else 0) + x k) = fE n β x - a * x 1 := by
  simp only [fE, Nat.add_one_ne_zero, ↓reduceIte, zero_add]
  rw [sum_range_succ' (fun k => c β k * ((if k = 0 then a else 0) + x k) * _),
    sum_range_succ' (fun k => c β k * x k * x (k + 1))]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add, c, prod_range_zero]
  ring

open Grothendieck.Folder72 in
/-- The plane `⟨s₀, c̃⟩` (p. 53): `g(λ, μ) = f(λs₀ + μc̃) = −σλμ − σ'ρ'μ²`. -/
@[montpellier "72, 53"]
theorem fE_plane (n : ℕ) (β : ℕ → R) (l m : R) :
    fE n β (fun k => (if k = 0 then l else 0) + m * y (fun _ => -2) β (n + 1) k) =
      -(L n (sh β) * l * m) - L' n (sh β) * L' (n + 1) β * m ^ 2 := by
  rw [fE_add_s0, fE_smul, fE_ct, σ_eq_L]
  ring

end Folder72Continuants

end Grothendieck
