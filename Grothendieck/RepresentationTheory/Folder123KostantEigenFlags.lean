/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# Folder 123: stable flags of a regular semisimple matrix, and their position against coordinates

Linear algebra for Kostant's question with both Borels varying in types `B₂` and `G₂`
(`Grothendieck/RepresentationTheory/Folder123KostantB2.lean`,
`Grothendieck/RepresentationTheory/Folder123KostantG2.lean`). A square matrix `E` over `ℂ` is
diagonalised by an explicit eigenbasis: `P` has the eigenvectors as columns, `Q = P⁻¹`, the
eigenvalues `μ` are distinct (`EigenData`). Then:

* `pcol_mem`: an `E`-stable subspace `V` contains the eigenvector `P_i` as soon as some vector of
  `V` has a nonzero `i`-th coordinate in the eigenbasis (no polynomial calculus: subtract
  `μ_j • v` from `E v` to kill the `j`-th coordinate, and induct on the number of nonzero ones);
* `finrank_eq_card`: `dim V` is the number of eigenvectors in `V`;
* `exists_flag_order`: an `E`-stable complete flag `V₀ ⊂ ⋯ ⊂ V_N` is the flag of an ordering `τ` of
  the eigenvectors: `V_k` is spanned by `P_{τ 0}, …, P_{τ (k-1)}`;
* `opposite_of_det_P`, `opposite_of_det_Q`: `V_k` meets a coordinate subspace of codimension `k`
  in `0` when a `k × k` minor of `P` is nonzero (rows: the vanishing coordinates; columns: the
  eigenvectors in `V_k`), or, equivalently, when the complementary `(N - k) × (N - k)` minor of `Q`
  is nonzero (rows: the eigenvectors not in `V_k`; columns: the free coordinates). The second form
  keeps every minor used in dimension `7` of size at most `3`;
* `scaleEquiv`: the diagonal change of coordinates `x ↦ d ⊙ x`, used to move a cyclic element with
  arbitrary nonzero coefficients to a fixed one.

Nothing here is specific to Kostant's question.
-/

@[expose] public section

namespace Grothendieck.Folder123KostantEigenFlags

open Matrix Module

variable {N : ℕ}

/-- The `i`-th column of a square matrix. -/
def pcol (P : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) : Fin N → ℂ := fun r => P r i

/-- An explicit diagonalisation of `E`: the columns of `P` are eigenvectors, `Q` is the inverse of
`P`, and the eigenvalues `μ` are pairwise distinct. -/
structure EigenData (E P Q : Matrix (Fin N) (Fin N) ℂ) (μ : Fin N → ℂ) : Prop where
  /-- `Q` is a left inverse of `P`. -/
  QP : Q * P = 1
  /-- `Q` is a right inverse of `P`. -/
  PQ : P * Q = 1
  /-- `Q E = diag(μ) Q`: the rows of `Q` are left eigenvectors. -/
  QE : Q * E = diagonal μ * Q
  /-- The eigenvalues are distinct. -/
  inj : Function.Injective μ

variable {E P Q : Matrix (Fin N) (Fin N) ℂ} {μ : Fin N → ℂ}

theorem mulVec_eq_sum_col (P : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ) :
    P *ᵥ c = ∑ j, c j • pcol P j := by
  funext r
  simp [mulVec, dotProduct, pcol, Finset.sum_apply, mul_comm]

theorem EigenData.eq_sum (h : EigenData E P Q μ) (v : Fin N → ℂ) :
    v = ∑ j, (Q *ᵥ v) j • pcol P j := by
  rw [← mulVec_eq_sum_col, mulVec_mulVec, h.PQ, one_mulVec]

theorem EigenData.coord_mulVec (h : EigenData E P Q μ) (v : Fin N → ℂ) (j : Fin N) :
    (Q *ᵥ (E *ᵥ v)) j = μ j * (Q *ᵥ v) j := by
  rw [mulVec_mulVec, h.QE, ← mulVec_mulVec, mulVec_diagonal]

/-- **Eigenvectors in a stable subspace.** If `V` is `E`-stable and `v ∈ V` has a nonzero `i`-th
coordinate in the eigenbasis, the `i`-th eigenvector lies in `V`. -/
theorem pcol_mem (h : EigenData E P Q μ) (V : Submodule ℂ (Fin N → ℂ))
    (hV : ∀ v ∈ V, E *ᵥ v ∈ V) : ∀ v ∈ V, ∀ i, (Q *ᵥ v) i ≠ 0 → pcol P i ∈ V := by
  suffices H : ∀ n, ∀ v ∈ V, (Finset.univ.filter fun j => (Q *ᵥ v) j ≠ 0).card ≤ n →
      ∀ i, (Q *ᵥ v) i ≠ 0 → pcol P i ∈ V from
    fun v hv i hi => H _ v hv le_rfl i hi
  intro n
  induction n with
  | zero =>
    intro v _ hn i hi
    have hmem : i ∈ Finset.univ.filter fun j => (Q *ᵥ v) j ≠ 0 := by simpa using hi
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hn)] at hmem
    simp at hmem
  | succ n ih =>
    intro v hv hn i hi
    by_cases hj : ∃ j, j ≠ i ∧ (Q *ᵥ v) j ≠ 0
    · obtain ⟨j, hji, hjv⟩ := hj
      have hw : E *ᵥ v - μ j • v ∈ V := V.sub_mem (hV v hv) (V.smul_mem _ hv)
      have hQw : ∀ l, (Q *ᵥ (E *ᵥ v - μ j • v)) l = (μ l - μ j) * (Q *ᵥ v) l := by
        intro l
        rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, h.coord_mulVec, smul_eq_mul]
        ring
      refine ih _ hw ?_ i ?_
      · have hsub : (Finset.univ.filter fun l => (Q *ᵥ (E *ᵥ v - μ j • v)) l ≠ 0) ⊆
            (Finset.univ.filter fun l => (Q *ᵥ v) l ≠ 0).erase j := by
          intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hQw] at hl ⊢
          refine ⟨?_, right_ne_zero_of_mul hl⟩
          rintro rfl
          simp at hl
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (by simpa using hjv)] at hcard
        omega
      · rw [hQw]
        exact mul_ne_zero (sub_ne_zero.mpr (h.inj.ne hji.symm)) hi
    · push Not at hj
      have hv' : v = (Q *ᵥ v) i • pcol P i := by
        conv_lhs => rw [h.eq_sum v]
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji, zero_smul]) (by simp)]
      have key : ((Q *ᵥ v) i)⁻¹ • v = pcol P i := by
        calc ((Q *ᵥ v) i)⁻¹ • v = ((Q *ᵥ v) i)⁻¹ • ((Q *ᵥ v) i • pcol P i) := by rw [← hv']
          _ = pcol P i := by rw [smul_smul, inv_mul_cancel₀ hi, one_smul]
      rw [← key]
      exact V.smul_mem _ hv

theorem EigenData.linearIndependent (h : EigenData E P Q μ) : LinearIndependent ℂ (pcol P) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hP : P *ᵥ g = 0 := by rw [mulVec_eq_sum_col]; exact hg
  have hg' : g = Q *ᵥ (P *ᵥ g) := by rw [mulVec_mulVec, h.QP, one_mulVec]
  intro i
  rw [hg', hP, mulVec_zero, Pi.zero_apply]

/-- The eigenvectors contained in `V`. -/
noncomputable def supp (P : Matrix (Fin N) (Fin N) ℂ) (V : Submodule ℂ (Fin N → ℂ)) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun i => pcol P i ∈ V

theorem mem_supp {P : Matrix (Fin N) (Fin N) ℂ} {V : Submodule ℂ (Fin N → ℂ)} {i : Fin N} :
    i ∈ supp P V ↔ pcol P i ∈ V := by
  classical
  simp [supp]

/-- **Dimension of a stable subspace**: the number of eigenvectors it contains. -/
theorem finrank_eq_card (h : EigenData E P Q μ) (V : Submodule ℂ (Fin N → ℂ))
    (hV : ∀ v ∈ V, E *ᵥ v ∈ V) : finrank ℂ V = (supp P V).card := by
  have hspan : Submodule.span ℂ (Set.range fun i : supp P V => pcol P i) = V := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact mem_supp.mp i.property
    · intro v hv
      rw [h.eq_sum v]
      refine Submodule.sum_mem _ (fun j _ => ?_)
      by_cases hj : (Q *ᵥ v) j = 0
      · rw [hj, zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨j, mem_supp.mpr (pcol_mem h V hV v hv j hj)⟩, rfl⟩)
  have hli : LinearIndependent ℂ (fun i : supp P V => pcol P i) :=
    h.linearIndependent.comp _ Subtype.val_injective
  have hrank := finrank_span_eq_card hli
  rw [hspan] at hrank
  rw [hrank, Fintype.card_coe]

/-- **A stable complete flag is the flag of an ordering of the eigenvectors**: there is an
injective `τ` with `P_{τ j} ∈ V_{j+1}`, and every eigenvector of `V_k` is some `P_{τ j}`,
`j < k`. -/
theorem exists_flag_order (h : EigenData E P Q μ) (V : Fin (N + 1) → Submodule ℂ (Fin N → ℂ))
    (hmono : Monotone V) (hdim : ∀ k, finrank ℂ (V k) = k) (hst : ∀ k, ∀ v ∈ V k, E *ᵥ v ∈ V k) :
    ∃ τ : Fin N → Fin N, Function.Injective τ ∧ (∀ j : Fin N, pcol P (τ j) ∈ V j.succ) ∧
      ∀ k : Fin (N + 1), ∀ i, pcol P i ∈ V k →
        ∃ j : Fin N, (j : ℕ) < k ∧ τ j = i := by
  have hcard : ∀ k, (supp P (V k)).card = k := fun k => by
    rw [← finrank_eq_card h (V k) (hst k), hdim k]
  have hsub : ∀ k l, k ≤ l → supp P (V k) ⊆ supp P (V l) := fun k l hkl i hi =>
    mem_supp.mpr (hmono hkl (mem_supp.mp hi))
  have hex : ∀ j : Fin N, ∃ i, i ∈ supp P (V j.succ) ∧ i ∉ supp P (V j.castSucc) := by
    intro j
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [hcard, hcard]
    simp
  choose τ hτ1 hτ2 using hex
  have hlt : ∀ j j' : Fin N, j < j' → τ j ≠ τ j' := by
    intro j j' hjj' heq
    apply hτ2 j'
    rw [← heq]
    exact hsub _ _ (by simpa [Fin.le_def] using hjj') (hτ1 j)
  have hinj : Function.Injective τ := by
    intro j j' heq
    rcases lt_trichotomy j j' with hjj | hjj | hjj
    · exact absurd heq (hlt _ _ hjj)
    · exact hjj
    · exact absurd heq.symm (hlt _ _ hjj)
  refine ⟨τ, hinj, fun j => mem_supp.mp (hτ1 j), ?_⟩
  intro k i hi
  classical
  set T := (Finset.univ.filter fun j : Fin N => (j : ℕ) < k).image τ with hT
  have hTS : T ⊆ supp P (V k) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hsub _ _ (by rw [Fin.le_def]; simp; omega) (hτ1 j)
  have hTcard : T.card = k := by
    rw [hT, Finset.card_image_of_injective _ hinj]
    have hk := k.isLt
    have : (Finset.univ.filter fun j : Fin N => (j : ℕ) < k) =
        (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb (by omega)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      constructor
      · intro hj
        exact ⟨⟨j, hj⟩, by ext; simp⟩
      · rintro ⟨b, rfl⟩
        simp
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hTeq : T = supp P (V k) :=
    Finset.eq_of_subset_of_card_le hTS (by rw [hcard, hTcard])
  have hiT : i ∈ T := by rw [hTeq]; exact mem_supp.mpr hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hiT
  exact ⟨j, by simpa using hj, rfl⟩

/-- **A nonzero minor forces a zero vector.** If the minor of `M` on the rows `ρ` and columns `σ`
is nonzero, a vector supported on the columns `σ` whose image under `M` vanishes on the rows `ρ`
is zero. -/
theorem eq_zero_of_det_ne_zero {k : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (ρ σ : Fin k → Fin N)
    (hdet : (Matrix.of fun a b => M (ρ a) (σ b)).det ≠ 0) (x : Fin N → ℂ)
    (hx : ∀ j, j ∉ Set.range σ → x j = 0) (hM : ∀ a, (M *ᵥ x) (ρ a) = 0) : x = 0 := by
  have hσ : Function.Injective σ := by
    intro b b' hbb'
    by_contra hne
    exact hdet (det_zero_of_column_eq hne (fun a => by simp [hbb']))
  have hA : (Matrix.of fun a b => M (ρ a) (σ b)) *ᵥ (x ∘ σ) = 0 := by
    funext a
    rw [Pi.zero_apply, ← hM a]
    simp only [mulVec, dotProduct, of_apply, Function.comp_apply]
    exact Fintype.sum_of_injective σ hσ _ _ (fun j hj => by rw [hx j hj, mul_zero])
      (fun b => rfl)
  have h0 := eq_zero_of_mulVec_eq_zero hdet hA
  funext j
  by_cases hj : j ∈ Set.range σ
  · obtain ⟨b, rfl⟩ := hj
    exact congrFun h0 b
  · exact hx j hj

/-- **Opposition through a minor of `P`.** If every eigenvector of the stable subspace `V` is
among the columns `σ`, and the minor of `P` on the rows `ρ` and the columns `σ` is nonzero, a
vector of `V` vanishing on the coordinates `ρ` is zero. -/
theorem opposite_of_det_P (h : EigenData E P Q μ) (V : Submodule ℂ (Fin N → ℂ))
    (hV : ∀ v ∈ V, E *ᵥ v ∈ V) {k : ℕ} (ρ σ : Fin k → Fin N)
    (hS : ∀ i, pcol P i ∈ V → i ∈ Set.range σ)
    (hdet : (Matrix.of fun a b => P (ρ a) (σ b)).det ≠ 0)
    (v : Fin N → ℂ) (hv : v ∈ V) (h0 : ∀ a, v (ρ a) = 0) : v = 0 := by
  have hx := eq_zero_of_det_ne_zero P ρ σ hdet (Q *ᵥ v)
    (fun j hj => by
      by_contra hne
      exact hj (hS j (pcol_mem h V hV v hv j hne)))
    (fun a => by rw [mulVec_mulVec, h.PQ, one_mulVec]; exact h0 a)
  rw [← one_mulVec v, ← h.PQ, ← mulVec_mulVec, hx, mulVec_zero]

/-- **Opposition through a minor of `Q`.** If the eigenvectors `ρ` are not in the stable subspace
`V`, and the minor of `Q` on the rows `ρ` and the columns `σ` is nonzero, a vector of `V`
supported on the coordinates `σ` is zero. -/
theorem opposite_of_det_Q (h : EigenData E P Q μ) (V : Submodule ℂ (Fin N → ℂ))
    (hV : ∀ v ∈ V, E *ᵥ v ∈ V) {m : ℕ} (ρ σ : Fin m → Fin N) (hS : ∀ a, pcol P (ρ a) ∉ V)
    (hdet : (Matrix.of fun a b => Q (ρ a) (σ b)).det ≠ 0)
    (v : Fin N → ℂ) (hv : v ∈ V) (h0 : ∀ j, j ∉ Set.range σ → v j = 0) : v = 0 :=
  eq_zero_of_det_ne_zero Q ρ σ hdet v h0 (fun a => by
    by_contra hne
    exact hS a (pcol_mem h V hV v hv _ hne))

/-- The diagonal change of coordinates `x ↦ d ⊙ x`, for `d` with nonzero entries. -/
noncomputable def scaleEquiv (d : Fin N → ℂ) (hd : ∀ i, d i ≠ 0) :
    (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) where
  toFun x i := d i * x i
  invFun x i := (d i)⁻¹ * x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp; ring
  left_inv x := by funext i; simp [← mul_assoc, inv_mul_cancel₀ (hd i)]
  right_inv x := by funext i; simp [← mul_assoc, mul_inv_cancel₀ (hd i)]

theorem scaleEquiv_apply (d : Fin N → ℂ) (hd : ∀ i, d i ≠ 0) (x : Fin N → ℂ) (i : Fin N) :
    scaleEquiv d hd x i = d i * x i := rfl

/-- The pull-back of a subspace by `x ↦ d ⊙ x`. -/
noncomputable def pullback (d : Fin N → ℂ) (hd : ∀ i, d i ≠ 0) (V : Submodule ℂ (Fin N → ℂ)) :
    Submodule ℂ (Fin N → ℂ) :=
  V.comap (scaleEquiv d hd : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ))

theorem mem_pullback {d : Fin N → ℂ} {hd : ∀ i, d i ≠ 0} {V : Submodule ℂ (Fin N → ℂ)}
    {x : Fin N → ℂ} : x ∈ pullback d hd V ↔ (fun i => d i * x i) ∈ V := Iff.rfl

theorem finrank_pullback (d : Fin N → ℂ) (hd : ∀ i, d i ≠ 0) (V : Submodule ℂ (Fin N → ℂ)) :
    finrank ℂ (pullback d hd V) = finrank ℂ V := by
  rw [pullback, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

/-- **Moving the cyclic element.** If `E_{ij} d_j = λ d_i E'_{ij}` with `λ ≠ 0`, the pull-back
by `x ↦ d ⊙ x` of an `E`-stable subspace is `E'`-stable. -/
theorem pullback_stable {E E' : Matrix (Fin N) (Fin N) ℂ} {d : Fin N → ℂ} (hd : ∀ i, d i ≠ 0)
    {lam : ℂ} (hlam : lam ≠ 0) (hrel : ∀ i j, E i j * d j = lam * d i * E' i j)
    (V : Submodule ℂ (Fin N → ℂ)) (hV : ∀ v ∈ V, E *ᵥ v ∈ V) :
    ∀ x ∈ pullback d hd V, E' *ᵥ x ∈ pullback d hd V := by
  intro x hx
  rw [mem_pullback] at hx ⊢
  have hE := V.smul_mem lam⁻¹ (hV _ hx)
  convert hE using 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have := hrel i j
  field_simp
  linear_combination (-(x j)) * this

/-- A form `x ⬝ F y` whose matrix is supported where `d_i d_j = 1` is invariant under
`x ↦ d ⊙ x`. -/
theorem form_scale (F : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ)
    (hF : ∀ i j, F i j ≠ 0 → d i * d j = 1) (x y : Fin N → ℂ) :
    (fun i => d i * x i) ⬝ᵥ (F *ᵥ fun i => d i * y i) = x ⬝ᵥ (F *ᵥ y) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : F i j = 0
  · simp [hij]
  · linear_combination (x i * F i j * y j) * hF i j hij

/-- **Self-orthogonal flags are isotropic in pairs**: if `V_{N-k} = V_k^⊥` for the form of matrix
`F`, then `V_k` and `V_l` are orthogonal when `k + l ≤ N`. -/
theorem orth_of_selfOrth (F : Matrix (Fin N) (Fin N) ℂ) (V : Fin (N + 1) → Submodule ℂ (Fin N → ℂ))
    (hmono : Monotone V) (hso : ∀ k, V k.rev = (Matrix.toBilin' F).orthogonal (V k)) :
    ∀ k l : Fin (N + 1), (k : ℕ) + l ≤ N → ∀ x ∈ V k, ∀ y ∈ V l, x ⬝ᵥ (F *ᵥ y) = 0 := by
  intro k l hkl x hx y hy
  have hy' : y ∈ V k.rev := hmono (by rw [Fin.le_def, Fin.val_rev]; omega) hy
  rw [hso k, LinearMap.BilinForm.mem_orthogonal_iff] at hy'
  have := hy' x hx
  rwa [Matrix.toBilin'_apply'] at this

/-- The vector `w` vanishes off the first `m` coordinates of the ordering `π` when it vanishes on
the others: a support condition in the form `opposite_of_det_Q` takes. -/
theorem zero_of_not_mem_range {m : ℕ} (π : Equiv.Perm (Fin N)) (w : Fin N → ℂ) (hm : m ≤ N)
    (h0 : ∀ j : Fin N, m ≤ (j : ℕ) → w (π j) = 0) (σ : Fin m → Fin N)
    (hσ : ∀ b : Fin m, σ b = π (Fin.castLE hm b)) : ∀ j, j ∉ Set.range σ → w j = 0 := by
  intro j hj
  have := h0 (π.symm j) (by
    by_contra hlt
    push Not at hlt
    exact hj ⟨⟨π.symm j, hlt⟩, by rw [hσ]; simp [Fin.castLE]⟩)
  simpa using this

end Grothendieck.Folder123KostantEigenFlags
