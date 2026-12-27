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
# Folder 72: the flag `ℰ₀ ⊂ ℰ₁ ⊂ ⋯` of the theorem of pages 96–100

Folder 72 of the Montpellier fonds (« Polyèdres réguliers et hyperpolyèdres réguliers (Calculs en
dimension quelconque) », transcription `transcripts/72/batch-05.fr.tex`, modernised reading
`transcripts/72/72.modern.tex`). This file continues the section « Pinned realisations over a
ring » of `Grothendieck.Folder72`: `τᵢ = id + a'ᵢ ⊗ aᵢ` (`ps`), `s_{i+1} = τᵢ sᵢ` (`sv`), the
family `(s₀, a₀, a₁, …)` (`av`), `νᵢ = ⟨s₀, a'₀⟩⟨a₀, a'₁⟩⋯⟨a_{i−1}, a'ᵢ⟩` (`ν`, his `λᵢ` of
(4)). Page numbers are ours (the archive's).

## Main results

* `Ef`: the submodules (3) `ℰᵢ = k(s₀, a₀, …, a_{i−1})`; `sv_mem_Ef`: (5) `sᵢ ∈ ℰᵢ`.
* `condA'_iff_condB'` (the Corollaire of p. 97): (A′) « `hᵢ ⊂ Hⱼ` for `−1 ≤ i < j`,
  `j ≠ i + 1`, and `(s₀, …, s_{n+1})` free (a basis) » iff (B′) (`CondB'`): (17), (18), (19).
* `Ef_eq_span_sv`: under (B′), (14) `ℰᵢ = k(s₀, …, sᵢ)` for `0 ≤ i ≤ n + 1` (the page writes
  `k(s₀, …, s_{i−1})`, an index slip).
* `map_ps_Ef_of_lt`, `map_ps_Ef_le_of_gt`, `map_ps_Ef_of_gt`: (15) `τⱼℰᵢ = ℰᵢ` for `j ≠ i`
  (for `j < i`, `τⱼ` invertible, as a pseudo-reflection of the page is); `map_ps_Ef_self_ne`:
  (16) `τᵢℰᵢ ≠ ℰᵢ` if `k ≠ 0`; `map_ps_Ef_succ_self`, `map_ps_Ef_zero`: the computation of
  p. 100, `τᵢℰᵢ = ℰ_{i−1} + k τᵢa_{i−1}`.
* `ker_ps_sub_one`, `range_ps_sub_one`: (21) `ℰ^{τᵢ} = Ker a'ᵢ`, `Im(τᵢ − id) = k aᵢ`;
  `Ef_le_ker`: (22) `ℰᵢ ⊂ Hⱼ` for `i < j`; `Ef_inf_ker_succ`, `Ef_zero_inf_ker`: (23)
  `ℰᵢ ∩ Hᵢ = ℰ_{i−1}` (`ℰ₋₁ = 0`); `isUnit_pair'`, `span_av_not_le_ker`: (25) under (B′) and
  (25′) `hᵢ ⊄ H_{i+1}`.

## References

* A. Grothendieck, folder 72, pp. 96–100; modernised reading `transcripts/72/72.modern.tex`,
  sections XV–XVI.
-/

@[expose] public section

open Module

namespace Grothendieck.Folder72

section Flags

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M]
  {a : ℕ → M} {a' : ℕ → Module.Dual k M} {s0 : M} {n : ℕ}

variable (k) in
/-- (3) `ℰ₀ = k s₀`, `ℰ_{i+1} = ℰᵢ + k aᵢ`, i.e. `ℰᵢ = k(s₀, a₀, …, a_{i−1})`. -/
def Ef (a : ℕ → M) (s0 : M) : ℕ → Submodule k M
  | 0 => k ∙ s0
  | i + 1 => Ef a s0 i ⊔ k ∙ a i

lemma Ef_succ (i : ℕ) : Ef k a s0 (i + 1) = Ef k a s0 i ⊔ k ∙ a i := rfl

lemma av_mem_Ef {m i : ℕ} (h : m ≤ i) : av a s0 m ∈ Ef k a s0 i := by
  induction i with
  | zero => obtain rfl : m = 0 := by omega
            exact Submodule.mem_span_singleton_self _
  | succ i ih =>
    rcases (show m ≤ i ∨ m = i + 1 by omega) with h' | rfl
    · exact Submodule.mem_sup_left (ih h')
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

lemma Ef_le_iff {W : Submodule k M} {i : ℕ} : Ef k a s0 i ≤ W ↔ ∀ m ≤ i, av a s0 m ∈ W := by
  refine ⟨fun h m hm => h (av_mem_Ef hm), fun h => ?_⟩
  induction i with
  | zero => exact (Submodule.span_singleton_le_iff_mem _ _).2 (h 0 le_rfl)
  | succ i ih =>
    exact sup_le (ih fun m hm => h m (by omega))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (h (i + 1) le_rfl))

lemma Ef_mono {i j : ℕ} (h : i ≤ j) : Ef k a s0 i ≤ Ef k a s0 j :=
  Ef_le_iff.2 fun _ hm => av_mem_Ef (hm.trans h)

/-- (5) `sᵢ ∈ ℰᵢ`, hence `sᵢ ∈ ℰⱼ` for `i ≤ j` (no hypothesis). -/
@[montpellier "72, 96–97"]
theorem sv_mem_Ef (i : ℕ) : sv a a' s0 i ∈ Ef k a s0 i := by
  induction i with
  | zero => exact Submodule.mem_span_singleton_self _
  | succ i ih =>
    rw [sv_succ, Ef_succ]
    exact Submodule.add_mem_sup ih (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-! ### The Corollaire of p. 97: (A′) ⇔ (B′) -/

/-- Conditions (A′) of p. 97: (15) `hᵢ ⊂ Hⱼ` for `−1 ≤ i < j ≤ n`, `j ≠ i + 1` (with
`h₋₁ = k s₀`), and (15′) `(s₀, …, s_{n+1})` free, read as a basis as in (Ā). -/
def CondA' (n : ℕ) (a : ℕ → M) (a' : ℕ → Module.Dual k M) (s0 : M) : Prop :=
  (∀ i j, i + 2 ≤ j → j ≤ n → a' j (a i) = 0) ∧ (∀ i, 1 ≤ i → i ≤ n → a' i s0 = 0) ∧
    IsBasisFam k (fun j : Fin (n + 2) => sv a a' s0 j)

/-- (B′) ⇒ (A′). -/
theorem condA'_of_condB' (hB : CondB' n a a' s0) : CondA' n a a' s0 := by
  obtain ⟨h10, h11, hbas, hν⟩ := hB
  have hd := d_eq_ν h10 h11
  refine ⟨h10, h11, ?_⟩
  set b := bas hbas
  have hra : ∀ i (hi : i ≤ n), b.repr (a i) = Finsupp.single ⟨i + 1, by omega⟩ 1 :=
    fun i hi => bas_repr hbas ⟨i + 1, by omega⟩
  have hlow : ∀ j (hj : j < n + 2) (i : Fin (n + 2)), j < (i : ℕ) →
      b.repr (sv a a' s0 j) i = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      rw [show sv a a' s0 0 = av a s0 ((⟨0, by omega⟩ : Fin (n + 2)) : ℕ) from rfl,
        bas_repr hbas, single_apply_fin]
      simp only [ite_eq_right_iff]; omega
    | succ j ih =>
      intro hj i hi
      rw [sv_succ, map_add, map_smul, hra j (by omega), Finsupp.add_apply,
        ih (by omega) i (by omega), Finsupp.smul_apply, single_apply_fin]
      split_ifs with h
      · simp at h; omega
      · simp
  refine isBasisFam_of_tri b _ (fun i j h => hlow j j.isLt i h) (fun j => ?_)
  obtain ⟨j, hj⟩ := j
  rcases j with _ | j
  · rw [show sv a a' s0 ((⟨0, hj⟩ : Fin (n + 2)) : ℕ) = av a s0 ((⟨0, hj⟩ : Fin (n + 2)) : ℕ)
      from rfl, bas_repr hbas]
    simp
  · simp only
    rw [sv_succ, map_add, map_smul, hra j (by omega), Finsupp.add_apply,
      hlow j (by omega) ⟨j + 1, hj⟩ (by simp), Finsupp.smul_apply, Finsupp.single_eq_same,
      zero_add, smul_eq_mul, mul_one, hd j (by omega)]
    exact isUnit_ν_of_le hν j (by omega)

/-- (A′) ⇒ (B′). -/
theorem condB'_of_condA' (hA : CondA' n a a' s0) : CondB' n a a' s0 := by
  obtain ⟨h10, h11, hbas⟩ := hA
  set b := bas hbas
  have hsv : ∀ j (hj : j < n + 2), b.repr (sv a a' s0 j) = Finsupp.single ⟨j, hj⟩ 1 :=
    fun j hj => bas_repr hbas ⟨j, hj⟩
  have hda : ∀ i (hi : i ≤ n) (l : Fin (n + 2)), a' i (sv a a' s0 i) * b.repr (a i) l =
      (if (l : ℕ) = i + 1 then 1 else 0) - (if (l : ℕ) = i then 1 else 0) := by
    intro i hi l
    have h := congrArg (fun x => b.repr x l) (show a' i (sv a a' s0 i) • a i =
      sv a a' s0 (i + 1) - sv a a' s0 i by rw [sv_succ]; abel)
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_sub, Finsupp.sub_apply,
      hsv (i + 1) (by omega), hsv i (by omega), single_apply_fin] at h
    rw [h]; simp [eq_comm]
  have hdu : ∀ i ≤ n, IsUnit (a' i (sv a a' s0 i)) := by
    intro i hi
    have := hda i hi ⟨i + 1, by omega⟩
    simp only [↓reduceIte, show i + 1 ≠ i by omega, sub_zero] at this
    exact IsUnit.of_mul_eq_one _ this
  have hdiag : ∀ i (hi : i ≤ n), IsUnit (b.repr (a i) ⟨i + 1, by omega⟩) := by
    intro i hi
    have := hda i hi ⟨i + 1, by omega⟩
    simp only [↓reduceIte, show i + 1 ≠ i by omega, sub_zero] at this
    exact IsUnit.of_mul_eq_one_right _ this
  have hoff : ∀ i (hi : i ≤ n) (l : Fin (n + 2)), (l : ℕ) ≠ i → (l : ℕ) ≠ i + 1 →
      b.repr (a i) l = 0 := by
    intro i hi l h1 h2
    have := hda i hi l
    simp only [h1, h2, ↓reduceIte, sub_zero] at this
    exact (hdu i hi).mul_right_eq_zero.1 this
  have hd := d_eq_ν h10 h11
  refine ⟨h10, h11, ?_, by rw [← hd n le_rfl]; exact hdu n le_rfl⟩
  refine isBasisFam_of_tri b _ (fun l j hjl => ?_) (fun j => ?_)
  · obtain ⟨j, hj⟩ := j
    rcases j with _ | j
    · change b.repr (sv a a' s0 0) l = 0
      rw [hsv 0 hj, single_apply_fin]
      simp only [ite_eq_right_iff]
      intro h; exact absurd hjl (by rw [Fin.lt_def]; simp; omega)
    · change b.repr (a j) l = 0
      rw [Fin.lt_def] at hjl
      exact hoff j (by omega) l (by simp at hjl; omega) (by simp at hjl; omega)
  · obtain ⟨j, hj⟩ := j
    rcases j with _ | j
    · change IsUnit (b.repr (sv a a' s0 0) ⟨0, hj⟩)
      rw [hsv 0 hj]; simp
    · exact hdiag j (by omega)

/-- **Page 97, Corollaire.** (A′) ⇔ (B′). -/
@[montpellier "72, 97"]
theorem condA'_iff_condB' : CondA' n a a' s0 ↔ CondB' n a a' s0 :=
  ⟨condB'_of_condA', condA'_of_condB'⟩

/-- **Pages 96–97**, (14): under (B′), `ℰᵢ = k(s₀, …, sᵢ)` for `0 ≤ i ≤ n + 1` (the page writes
`k(s₀, …, s_{i−1})`). -/
@[montpellier "72, 96–97"]
theorem Ef_eq_span_sv (hB : CondB' n a a' s0) {i : ℕ} (hi : i ≤ n + 1) :
    Ef k a s0 i = Submodule.span k (sv a a' s0 '' Set.Iic i) := by
  obtain ⟨h10, h11, -, hν⟩ := hB
  refine le_antisymm (Ef_le_iff.2 fun m hm => ?_) (Submodule.span_le.2 ?_)
  · rcases m with _ | l
    · exact Submodule.subset_span ⟨0, Set.mem_Iic.2 (Nat.zero_le _), rfl⟩
    · obtain ⟨c, hc⟩ := (isUnit_ν_of_le hν l (by omega)).exists_left_inv
      have hd : sv a a' s0 (l + 1) - sv a a' s0 l = ν a a' s0 l • a l := by
        rw [sv_succ, d_eq_ν h10 h11 l (by omega), add_sub_cancel_left]
      have ha : a l = c • (sv a a' s0 (l + 1) - sv a a' s0 l) := by
        rw [hd, smul_smul, hc, one_smul]
      change a l ∈ _
      rw [ha]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨l + 1, Set.mem_Iic.2 hm, rfl⟩)
        (Submodule.subset_span ⟨l, Set.mem_Iic.2 (by omega), rfl⟩))
  · rintro _ ⟨m, hm, rfl⟩
    exact Ef_mono (Set.mem_Iic.1 hm) (sv_mem_Ef m)

/-! ### (15), (16) and Corollaire 2 (p. 100) -/

/-- **Page 100**, (22): under (B′), `ℰᵢ ⊂ Hⱼ = Ker a'ⱼ` for `0 ≤ i < j ≤ n`. -/
@[montpellier "72, 100"]
theorem Ef_le_ker (hB : CondB' n a a' s0) {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    Ef k a s0 i ≤ LinearMap.ker (a' j) := by
  refine Ef_le_iff.2 fun m hm => LinearMap.mem_ker.2 ?_
  rcases m with _ | l
  · exact hB.2.1 j (by omega) hj
  · exact hB.1 l j (by omega) hj

/-- **Pages 96, 100**, (15) for `j > i`: `τⱼ` is the identity on `ℰᵢ`, so `τⱼℰᵢ = ℰᵢ`. -/
@[montpellier "72, 96, 100"]
theorem map_ps_Ef_of_lt (hB : CondB' n a a' s0) {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    (Ef k a s0 i).map (ps a a' j) = Ef k a s0 i := by
  have hfix : ∀ x ∈ Ef k a s0 i, ps a a' j x = x := fun x hx => by
    rw [ps_apply, LinearMap.mem_ker.1 (Ef_le_ker hB hij hj hx), zero_smul, add_zero]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hfix y hy]; exact hy
  · exact fun hx => ⟨x, hx, hfix x hx⟩

/-- **Pages 96, 100**, (15) for `j < i`: `τⱼℰᵢ ⊂ ℰᵢ`, since `aⱼ ∈ ℰᵢ` (no hypothesis). -/
@[montpellier "72, 96, 100"]
theorem map_ps_Ef_le_of_gt {i j : ℕ} (hji : j < i) :
    (Ef k a s0 i).map (ps a a' j) ≤ Ef k a s0 i := by
  rintro _ ⟨x, hx, rfl⟩
  rw [ps_apply]
  exact Submodule.add_mem _ hx (Submodule.smul_mem _ _ (av_mem_Ef (i := i) (m := j + 1) hji))

/-- **Pages 96, 100**, (15) for `j < i`: `τⱼℰᵢ = ℰᵢ` when `τⱼ` is invertible
(`1 + ⟨aⱼ, a'ⱼ⟩` a unit), as the pseudo-reflections of the theorem are. Without it the
equality fails: `μⱼ = −1` makes `τⱼaⱼ = 0`. -/
@[montpellier "72, 96, 100"]
theorem map_ps_Ef_of_gt {i j : ℕ} (hji : j < i) (hu : IsUnit (1 + a' j (a j))) :
    (Ef k a s0 i).map (ps a a' j) = Ef k a s0 i := by
  refine le_antisymm (map_ps_Ef_le_of_gt hji) fun x hx => ?_
  obtain ⟨c, hc⟩ := hu.exists_left_inv
  have haj : a j ∈ Ef k a s0 i := av_mem_Ef (m := j + 1) hji
  refine ⟨x - (c * a' j x) • a j, Submodule.sub_mem _ hx (Submodule.smul_mem _ _ haj), ?_⟩
  rw [ps_apply, map_sub, map_smul, smul_eq_mul, sub_add_eq_add_sub, add_sub_assoc,
    ← sub_smul]
  have : a' j x - c * a' j x * a' j (a j) - c * a' j x = a' j x * (1 - c * (1 + a' j (a j))) :=
    by ring
  rw [this, hc, sub_self, mul_zero, zero_smul, add_zero]

/-- The unit `⟨a_{i−1}, a'ᵢ⟩` (`a₋₁ = s₀`) under (B′). -/
lemma isUnit_pair' (hB : CondB' n a a' s0) {i : ℕ} (hi : i ≤ n) : IsUnit (a' i (av a s0 i)) := by
  have h := isUnit_ν_of_le hB.2.2.2 i hi
  cases i with
  | zero => exact h
  | succ i => rw [ν] at h; exact isUnit_of_mul_isUnit_right h

/-- **Page 100**, (25′): under (B′), `h_{i−1} ⊄ Hᵢ` for `0 ≤ i ≤ n` (`h₋₁ = k s₀`) if `k ≠ 0`,
since `⟨a_{i−1}, a'ᵢ⟩` is a unit (25). -/
@[montpellier "72, 100"]
theorem span_av_not_le_ker [Nontrivial k] (hB : CondB' n a a' s0) {i : ℕ} (hi : i ≤ n) :
    ¬ (k ∙ av a s0 i ≤ LinearMap.ker (a' i)) := fun h =>
  (isUnit_pair' hB hi).ne_zero (LinearMap.mem_ker.1 (h (Submodule.mem_span_singleton_self _)))

lemma av_notMem_Ef [Nontrivial k] (hbas : IsBasisFam k (fun j : Fin (n + 2) => av a s0 j))
    {i m : ℕ} (hm : m ≤ n + 1) (him : i < m) : av a s0 m ∉ Ef k a s0 i := by
  intro h
  have hle : Ef k a s0 i ≤ Submodule.span k
      ((fun j : Fin (n + 2) => av a s0 j) '' {j | (j : ℕ) ≤ i}) :=
    Ef_le_iff.2 fun m' hm' => Submodule.subset_span ⟨⟨m', by omega⟩, hm', rfl⟩
  exact hbas.1.notMem_span_image (x := ⟨m, by omega⟩) (s := {j | (j : ℕ) ≤ i})
    (by simp; omega) (hle h)

/-- **Pages 96, 100**, (16): under (B′), `τᵢℰᵢ ≠ ℰᵢ` if `k ≠ 0`. -/
@[montpellier "72, 96, 100"]
theorem map_ps_Ef_self_ne [Nontrivial k] (hB : CondB' n a a' s0) {i : ℕ} (hi : i ≤ n) :
    (Ef k a s0 i).map (ps a a' i) ≠ Ef k a s0 i := by
  intro h
  have h1 : ps a a' i (av a s0 i) ∈ Ef k a s0 i := h ▸ ⟨_, av_mem_Ef le_rfl, rfl⟩
  have h2 : a' i (av a s0 i) • a i ∈ Ef k a s0 i := by
    have := Submodule.sub_mem _ h1 (av_mem_Ef (k := k) (a := a) (s0 := s0) le_rfl)
    rwa [ps_apply, add_sub_cancel_left] at this
  obtain ⟨c, hc⟩ := (isUnit_pair' hB hi).exists_left_inv
  have h3 : a i ∈ Ef k a s0 i := by
    have := Submodule.smul_mem _ c h2
    rwa [smul_smul, hc, one_smul] at this
  exact av_notMem_Ef hB.2.2.1 (m := i + 1) (by omega) (by omega) h3

/-- **Page 100**, the computation for (16), `i = 0`: `τ₀ℰ₀ = k τ₀s₀`. -/
@[montpellier "72, 100"]
theorem map_ps_Ef_zero : (Ef k a s0 0).map (ps a a' 0) = k ∙ ps a a' 0 s0 := by
  rw [Ef, Submodule.map_span, Set.image_singleton]

/-- **Page 100**, the computation for (16): under (B′), `τᵢℰᵢ = ℰ_{i−1} + k τᵢa_{i−1}` for
`1 ≤ i ≤ n`, where `τᵢa_{i−1} = a_{i−1} + ⟨a_{i−1}, a'ᵢ⟩aᵢ` (the page drops the term
`a_{i−1}` and writes `ℰ_{i−1} + k aᵢ`; the conclusion `τᵢℰᵢ ≠ ℰᵢ` is the same). -/
@[montpellier "72, 100"]
theorem map_ps_Ef_succ_self (hB : CondB' n a a' s0) {i : ℕ} (hi : i + 1 ≤ n) :
    (Ef k a s0 (i + 1)).map (ps a a' (i + 1)) = Ef k a s0 i ⊔ k ∙ ps a a' (i + 1) (a i) := by
  rw [Ef_succ, Submodule.map_sup, map_ps_Ef_of_lt hB (by omega) hi, Submodule.map_span,
    Set.image_singleton]

lemma smul_a_eq_zero (hbas : IsBasisFam k (fun j : Fin (n + 2) => av a s0 j)) {i : ℕ}
    (hi : i ≤ n) {c : k} (h : c • a i = 0) : c = 0 := by
  have hr : (bas hbas).repr (a i) = Finsupp.single ⟨i + 1, by omega⟩ 1 :=
    bas_repr hbas ⟨i + 1, by omega⟩
  have := congrArg (fun x => (bas hbas).repr x ⟨i + 1, by omega⟩) h
  simpa [hr] using this

lemma ps_sub_one_apply (i : ℕ) (x : M) : (ps a a' i - 1) x = a' i x • a i := by
  simp [ps]

/-- **Page 100**, (21): under (B′), `ℰ^{τᵢ} = Ker(τᵢ − id) = Ker a'ᵢ (= Hᵢ)`. -/
@[montpellier "72, 100"]
theorem ker_ps_sub_one (hB : CondB' n a a' s0) {i : ℕ} (hi : i ≤ n) :
    LinearMap.ker (ps a a' i - 1) = LinearMap.ker (a' i) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ps_sub_one_apply]
  exact ⟨smul_a_eq_zero hB.2.2.1 hi, fun h => by rw [h, zero_smul]⟩

/-- **Page 100**, (21): under (B′), `Im(τᵢ − id) = k aᵢ (= hᵢ)`, `a'ᵢ` being surjective. -/
@[montpellier "72, 100"]
theorem range_ps_sub_one (hB : CondB' n a a' s0) {i : ℕ} (hi : i ≤ n) :
    LinearMap.range (ps a a' i - 1) = k ∙ a i := by
  obtain ⟨c, hc⟩ := (isUnit_pair' hB hi).exists_left_inv
  ext x
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨a' i y, (ps_sub_one_apply i y).symm⟩
  · rintro ⟨d, rfl⟩
    refine ⟨(d * c) • av a s0 i, ?_⟩
    rw [ps_sub_one_apply, map_smul, smul_eq_mul, mul_assoc, hc, mul_one]

/-- **Page 100**, (23) for `i = 0`: under (B′), `ℰ₀ ∩ H₀ = ℰ₋₁ = 0`. -/
@[montpellier "72, 100"]
theorem Ef_zero_inf_ker (hB : CondB' n a a' s0) : Ef k a s0 0 ⊓ LinearMap.ker (a' 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x ⟨hx, hk⟩ => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, smul_eq_mul] at hk
  rw [(isUnit_pair' hB (Nat.zero_le n)).mul_left_eq_zero.1 hk, zero_smul]

/-- **Page 100**, (23): under (B′), `ℰᵢ ∩ Hᵢ = ℰ_{i−1}` for `1 ≤ i ≤ n`. -/
@[montpellier "72, 100"]
theorem Ef_inf_ker_succ (hB : CondB' n a a' s0) {i : ℕ} (hi : i + 1 ≤ n) :
    Ef k a s0 (i + 1) ⊓ LinearMap.ker (a' (i + 1)) = Ef k a s0 i := by
  refine le_antisymm (fun x ⟨hx, hk⟩ => ?_) (le_inf (Ef_mono (by omega))
    (Ef_le_ker hB (by omega) hi))
  rw [Ef_succ] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul,
    LinearMap.mem_ker.1 (Ef_le_ker hB (by omega) hi hy), zero_add, smul_eq_mul] at hk
  have hu : IsUnit (a' (i + 1) (a i)) := isUnit_pair' hB hi
  rw [hu.mul_left_eq_zero.1 hk, zero_smul, add_zero]
  exact hy

end Flags

end Grothendieck.Folder72
