/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import OpenProblems.AbelianVarieties
public import Grothendieck.RepresentationTheory.Folder123KostantEigenFlags
import Grothendieck.Attr

/-!
# Folder 123: Kostant's question with both Borels varying, type `B₂ = C₂`

The letter to Kostant of 22 October 1969 (folder 123, pp. 21–22) asks, for maximal tori `T, T'`
in apposition and Borel subgroups `B ⊇ T`, `B' ⊇ T'`, whether `B` and `B'` are in general position
« for some or for all » such quadruples. This file answers the « for all » question in type
`B₂ = C₂`: yes. The statement is `OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeB2`,
for `G = Sp₄(ℂ)` (the adjoint groups of types `B₂` and `C₂` coincide), `T` the diagonal torus,
`T'` the centraliser of Kostant's cyclic element `E' = cyclicElementC 2 a` (any coefficients
`aᵢ ≠ 0`), the Borels through `T` the stabilisers of the 8 coordinate flags `F^π`, `π` in the
Weyl group (the permutations commuting with `j ↦ 3 - j`), and the Borels through `T'` the
stabilisers of the `E'`-stable self-orthogonal complete flags `V` (8 of them).

## Main results

* `kostantAllPairsOppositeTypeB2`: `KostantAllPairsOppositeTypeB2`.
* `core`: for `a = (1, 1, -1)`, every `E'`-stable flag `V` whose steps `V_k, V_l` are orthogonal
  when `k + l ≤ 4` is opposite to the coordinate flag `F^π` of *every* permutation `π` (24, not
  only the 8 of the Weyl group).

## Method

A concrete computation, with no appeal to a general theory of reductive groups.
* For `a = (1, 1, -1)`, `E' = cyclicElement 4 (1, 1, -1, -1)` and `E'⁴ = 1`; its eigenvalues are
  `1, i, -1, -i`, and an eigenbasis `PK` and `QK = 4 PK⁻¹` have entries in `ℤ[i]`
  (`Zsqrtd (-1)`, with decidable equality). `eigenData` checks `QK PK = PK QK = 4`,
  `QK E' = diag(μ) QK` by `decide +kernel` and transports them to `ℂ` by the injective ring map
  `toC : ℤ[i] → ℂ`.
* An `E'`-stable complete flag is the flag of an ordering `τ` of the eigenvectors
  (`Folder123KostantEigenFlags.exists_flag_order`). Self-orthogonality gives
  `ω(P_{τ 0}, P_{τ 1}) = ω(P_{τ 0}, P_{τ 2}) = 0`, which leaves 8 orderings, the 8 Borels through
  `T'`. For each of them `b2_check` (`decide +kernel` over `ℤ[i]`) checks that every entry of
  `P_{·, τ 0}`, every `2 × 2` minor of the columns `τ 0, τ 1` and every entry of the row `τ 3` of
  `Q` is nonzero; `Folder123KostantEigenFlags.opposite_of_det_P` and `opposite_of_det_Q` turn
  these into `V_k ∩ F^π_{4-k} = 0` for `k = 1, 2, 3`.
* An arbitrary `a` is reduced to `(1, 1, -1)` by a diagonal symplectic change of coordinates
  `d = (d₀, d₁, d₁⁻¹, d₀⁻¹)` and a scalar `λ`, `λ⁴ = -a₀² a₁ a₂`: `E'_a = λ D E'_{(1,1,-1)} D⁻¹`.
  The coordinate flags are fixed by `D`, and `D` preserves the symplectic form.

The minors are those of the proof of the proposition « Symplectic opposition » of
hexagon:2612.01515 (AI-produced, unchecked), in rank 2; the computation here is independent of
it.

## Not formalised

That two Borel subgroups are in general position exactly when their flags are opposite, and that
the Borels through `T` and `T'` are the stabilisers of the coordinate flags `F^π` (`π` in the Weyl
group) and of the `E'`-stable self-orthogonal flags: these are used in the statement, not proved
(Mathlib has no Borel subgroups or Bruhat decomposition).

## References

* A. Grothendieck, letter to Kostant of 22 October 1969, folder 123, pp. 21–22
* Alderliefste, hexagon:2612.01515v1, Theorem A and the proposition « Symplectic opposition »
  (AI-produced, checked by no person)
-/

@[expose] public section

namespace Grothendieck.Folder123KostantB2

open Matrix Module OpenProblems.AbelianVarieties Grothendieck.Folder123KostantEigenFlags

/-- The Gaussian integers `ℤ[i]`, where the computations are made. -/
abbrev K := Zsqrtd (-1)

/-- The embedding `ℤ[i] → ℂ`, `√-1 ↦ i`. -/
noncomputable def toC : K →+* ℂ := Zsqrtd.lift ⟨Complex.I, by simp⟩

theorem toC_injective : Function.Injective toC :=
  Zsqrtd.lift_injective _ (fun n h => by nlinarith [mul_self_nonneg n])

/-- Kostant's cyclic element for `a = (1, 1, -1)` over `ℤ[i]`: `cyclicElement 4 (1, 1, -1, -1)`. -/
def EK : Matrix (Fin 4) (Fin 4) K :=
  !![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
    ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]

/-- An eigenbasis of `EK`: the column `j` is an eigenvector for `μK j`. -/
def PK : Matrix (Fin 4) (Fin 4) K :=
  !![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
    ⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩;
    ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
    ⟨-1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩]

/-- Four times the inverse of `PK`. -/
def QK : Matrix (Fin 4) (Fin 4) K :=
  !![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
    ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩;
    ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
    ⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩]

/-- The eigenvalues `1, i, -1, -i`. -/
def μK : Fin 4 → K := ![⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩]

theorem QK_mul_PK : QK * PK = diagonal fun _ => (⟨4, 0⟩ : K) := by decide +kernel

theorem PK_mul_QK : PK * QK = diagonal fun _ => (⟨4, 0⟩ : K) := by decide +kernel

theorem QK_mul_EK : QK * EK = diagonal μK * QK := by decide +kernel

theorem μK_injective : Function.Injective μK := by decide +kernel

/-- The symplectic form of `ℂ⁴` (or `ℤ[i]⁴`), `ω(x, y) = x₀y₃ + x₁y₂ - x₂y₁ - x₃y₀`. -/
def sympPair {R : Type*} [CommRing R] (x y : Fin 4 → R) : R :=
  x 0 * y 3 + x 1 * y 2 - x 2 * y 1 - x 3 * y 0

theorem sympForm_eq (x y : Fin (2 * 2) → ℂ) : x ⬝ᵥ (sympForm 2 *ᵥ y) = sympPair x y := by
  simp [sympPair, sympForm, dotProduct, mulVec, Fin.sum_univ_four]
  ring

/-- The `j`-th eigenvector over `ℤ[i]`. -/
def colK (j : Fin 4) : Fin 4 → K := fun r => PK r j

/-- The orderings `t` of the eigenvectors allowed by a self-orthogonal flag: distinct, with
`ω(P_{t 0}, P_{t 1}) = ω(P_{t 0}, P_{t 2}) = 0`. -/
def Adm (t₀ t₁ t₂ t₃ : Fin 4) : Prop :=
  t₁ ≠ t₀ ∧ t₂ ≠ t₀ ∧ t₂ ≠ t₁ ∧ t₃ ≠ t₀ ∧ t₃ ≠ t₁ ∧ t₃ ≠ t₂ ∧
    sympPair (colK t₀) (colK t₁) = 0 ∧ sympPair (colK t₀) (colK t₂) = 0

instance (t₀ t₁ t₂ t₃ : Fin 4) : Decidable (Adm t₀ t₁ t₂ t₃) := by unfold Adm; infer_instance

/-- The minors deciding opposition, for every coordinate flag: the entries of the column `t₀` of
`PK`, the `2 × 2` minors of its columns `t₀, t₁`, the entries of the row `t₃` of `QK`. -/
def Good (t₀ t₁ t₃ : Fin 4) : Prop :=
  (∀ r, PK r t₀ ≠ 0) ∧ (∀ r₀ r₁, r₀ ≠ r₁ → PK r₀ t₀ * PK r₁ t₁ - PK r₀ t₁ * PK r₁ t₀ ≠ 0) ∧
    ∀ r, QK t₃ r ≠ 0

instance (t₀ t₁ t₃ : Fin 4) : Decidable (Good t₀ t₁ t₃) := by unfold Good; infer_instance

/-- **The finite check**: for every ordering allowed by a self-orthogonal flag (8 of them, the
flags of the Borels through `T'`), all the minors are nonzero. -/
theorem b2_check : ∀ t₀ t₁ t₂ t₃ : Fin 4, Adm t₀ t₁ t₂ t₃ → Good t₀ t₁ t₃ := by
  decide +kernel

/-- The eigenbasis over `ℂ`. -/
noncomputable def Pc : Matrix (Fin 4) (Fin 4) ℂ := PK.map toC

/-- The inverse of the eigenbasis over `ℂ`. -/
noncomputable def Qc : Matrix (Fin 4) (Fin 4) ℂ := (4⁻¹ : ℂ) • QK.map toC

/-- The eigenvalues over `ℂ`. -/
noncomputable def μc : Fin 4 → ℂ := fun j => toC (μK j)

theorem EK_map : EK.map toC = cyclicElementC 2 ![1, 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [EK, cyclicElementC, cyclicElement, coeffC, kostantCoeff, toC]

theorem diag_four : (diagonal fun _ : Fin 4 => (⟨4, 0⟩ : K)).map toC = (4 : ℂ) • 1 := by
  ext i j
  by_cases hij : i = j <;> simp [hij, toC]

theorem eigenData : EigenData (cyclicElementC 2 ![1, 1, -1]) Pc Qc μc where
  QP := by
    rw [Qc, Pc, Matrix.smul_mul, ← Matrix.map_mul, QK_mul_PK, diag_four, smul_smul]
    norm_num
  PQ := by
    rw [Qc, Pc, Matrix.mul_smul, ← Matrix.map_mul, PK_mul_QK, diag_four, smul_smul]
    norm_num
  QE := by
    rw [Qc, ← EK_map, Matrix.smul_mul, ← Matrix.map_mul, QK_mul_EK, Matrix.map_mul,
      Matrix.mul_smul, Matrix.diagonal_map (map_zero _)]
    rfl
  inj := toC_injective.comp μK_injective

theorem pcol_Pc (j : Fin 4) : pcol Pc j = fun r => toC (colK j r) := rfl

theorem sympPair_map (x y : Fin 4 → K) :
    sympPair (fun r => toC (x r)) (fun r => toC (y r)) = toC (sympPair x y) := by
  simp [sympPair]

theorem ne_zero_map {x : K} (hx : x ≠ 0) : toC x ≠ 0 := by
  rwa [ne_eq, ← map_zero toC, toC_injective.eq_iff]

/-- **The core computation, `a = (1, 1, -1)`.** An `E'`-stable complete flag whose steps `V_k`,
`V_l` are orthogonal for `ω` when `k + l ≤ 4` is opposite to every coordinate flag `F^π`. -/
theorem core (W : Fin 5 → Submodule ℂ (Fin 4 → ℂ)) (hmono : Monotone W)
    (hdim : ∀ k, finrank ℂ (W k) = k)
    (hst : ∀ k, ∀ v ∈ W k, cyclicElementC 2 ![1, 1, -1] *ᵥ v ∈ W k)
    (hiso : ∀ k l : Fin 5, (k : ℕ) + l ≤ 4 → ∀ x ∈ W k, ∀ y ∈ W l, sympPair x y = 0)
    (π : Equiv.Perm (Fin 4)) (k : Fin 5) (w : Fin 4 → ℂ) (hw : w ∈ W k)
    (h0 : ∀ j : Fin 4, 4 - (k : ℕ) ≤ (j : ℕ) → w (π j) = 0) : w = 0 := by
  obtain ⟨τ, hτinj, hτmem, hτS⟩ := exists_flag_order eigenData W hmono hdim hst
  have hK : ∀ j l : Fin 4, (j : ℕ) + l ≤ 2 → sympPair (colK (τ j)) (colK (τ l)) = 0 := by
    intro j l hjl
    apply toC_injective
    rw [← sympPair_map, map_zero, ← pcol_Pc, ← pcol_Pc]
    exact hiso j.succ l.succ (by simp; omega) _ (hτmem j) _ (hτmem l)
  obtain ⟨hc1, hc2, hc3⟩ := b2_check (τ 0) (τ 1) (τ 2) (τ 3)
    ⟨hτinj.ne (by decide), hτinj.ne (by decide), hτinj.ne (by decide), hτinj.ne (by decide),
      hτinj.ne (by decide), hτinj.ne (by decide), hK 0 1 (by decide), hK 0 2 (by decide)⟩
  have hnot : ∀ (k : Fin 5) (j : Fin 4), (k : ℕ) ≤ j → pcol Pc (τ j) ∉ W k := by
    intro k j hkj hmem
    obtain ⟨j', hj', hjj'⟩ := hτS k _ hmem
    have := hτinj hjj'
    subst this
    omega
  obtain ⟨k, hk⟩ := k
  interval_cases k
  · have h0' : W ⟨0, hk⟩ = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using hdim ⟨0, hk⟩)
    rw [h0'] at hw
    exact (Submodule.mem_bot ℂ).mp hw
  · refine opposite_of_det_P eigenData (W 1) (hst 1) ![π 3] ![τ 0] ?_ ?_ w hw ?_
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := hτS 1 i hi
      fin_cases j
      · exact ⟨0, rfl⟩
      all_goals simp at hj
    · rw [det_fin_one]
      simpa [Pc] using ne_zero_map (hc1 (π 3))
    · intro a
      fin_cases a
      exact h0 3 (by simp)
  · refine opposite_of_det_P eigenData (W 2) (hst 2) ![π 2, π 3] ![τ 0, τ 1] ?_ ?_ w hw ?_
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := hτS 2 i hi
      fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      all_goals simp at hj
    · rw [det_fin_two]
      simpa [Pc] using ne_zero_map (hc2 (π 2) (π 3) (π.injective.ne (by decide)))
    · intro a
      fin_cases a
      · exact h0 2 (by simp)
      · exact h0 3 (by simp)
  · refine opposite_of_det_Q eigenData (W 3) (hst 3) ![τ 3] ![π 0]
      (fun a => by fin_cases a; exact hnot 3 3 (by simp)) ?_ w hw
      (zero_of_not_mem_range π w (by norm_num) (fun j hj => h0 j (by simpa using hj)) _
        (fun b => by fin_cases b; rfl))
    rw [det_fin_one]
    simpa [Qc] using ne_zero_map (hc3 (π 0))
  · funext j
    simpa using h0 (π.symm j) (by simp)

/-- The diagonal symplectic change of coordinates moving `cyclicElementC 2 a` to a multiple of
`cyclicElementC 2 (1, 1, -1)`. -/
noncomputable def dvec (d₀ d₁ : ℂ) : Fin 4 → ℂ := ![d₀, d₁, d₁⁻¹, d₀⁻¹]

theorem sympPair_scale {d₀ d₁ : ℂ} (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) (x y : Fin 4 → ℂ) :
    sympPair (fun i => dvec d₀ d₁ i * x i) (fun i => dvec d₀ d₁ i * y i) = sympPair x y := by
  simp [sympPair, dvec]
  field_simp

/-- **p:kostant in type `B₂ = C₂`, both Borels varying** (folder 123, pp. 21–22): for
`G = Sp₄(ℂ)`, every Borel through the diagonal torus and every Borel through the centraliser of
Kostant's cyclic element are opposite. -/
@[montpellier "123, 21–22"]
theorem kostantAllPairsOppositeTypeB2 : KostantAllPairsOppositeTypeB2 := by
  intro a ha π _ V hmono hdim hst hso k v hv h0
  have ha0 := ha 0
  have ha1 := ha 1
  have ha2 := ha 2
  obtain ⟨lam, hlam⟩ :=
    IsAlgClosed.exists_pow_nat_eq (-(a 0 ^ 2 * a 1 * a 2)) (by norm_num : 0 < 4)
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    have : a 0 ^ 2 * a 1 * a 2 ≠ 0 := by simp [ha0, ha1, ha2]
    exact this (by linear_combination hlam)
  obtain ⟨d₁, hd₁⟩ := IsAlgClosed.exists_pow_nat_eq (a 1 / lam) (by norm_num : 0 < 2)
  have hd₁0 : d₁ ≠ 0 := by
    rintro rfl
    exact (div_ne_zero ha1 hlam0) (by simpa using hd₁.symm)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ * lam = a 0 * d₁ := ⟨a 0 * d₁ / lam, by field_simp⟩
  have hd₀0 : d₀ ≠ 0 := by
    rintro rfl
    exact mul_ne_zero ha0 hd₁0 (by simpa using hd₀.symm)
  have hd : ∀ i, dvec d₀ d₁ i ≠ 0 := by
    intro i
    fin_cases i <;> simp [dvec, hd₀0, hd₁0]
  have hd₁' : d₁ ^ 2 * lam = a 1 := by rw [hd₁]; field_simp
  have h3 : a 2 * d₀ ^ 2 = -lam := by
    have : a 0 ^ 2 * a 1 * (a 2 * d₀ ^ 2 + lam) = 0 := by
      linear_combination d₀ ^ 2 * hlam - lam ^ 2 * (d₀ * lam + a 0 * d₁) * hd₀ -
        a 0 ^ 2 * lam * hd₁'
    have hne : a 0 ^ 2 * a 1 ≠ 0 := by simp [ha0, ha1]
    linear_combination (mul_eq_zero.mp this).resolve_left hne
  have hrel : ∀ i j, cyclicElementC 2 a i j * dvec d₀ d₁ j =
      lam * dvec d₀ d₁ i * cyclicElementC 2 ![1, 1, -1] i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [cyclicElementC, cyclicElement, coeffC, kostantCoeff, dvec] <;>
      field_simp <;>
      first | linear_combination -hd₀ | linear_combination -hd₁' | exact h3
  have hw := core (fun k => pullback (dvec d₀ d₁) hd (V k)) (fun k l hkl x hx => hmono hkl hx)
    (fun k => (finrank_pullback _ hd (V k)).trans (hdim k))
    (fun k => pullback_stable hd hlam0 hrel (V k) (hst k))
    (fun k l hkl x hx y hy => by
      rw [← sympPair_scale hd₀0 hd₁0, ← sympForm_eq]
      exact orth_of_selfOrth (sympForm 2) V hmono hso k l hkl _ hx _ hy)
    π k (fun i => (dvec d₀ d₁ i)⁻¹ * v i)
    (by
      rw [mem_pullback]
      convert hv using 1
      funext i
      rw [← mul_assoc, mul_inv_cancel₀ (hd i), one_mul])
    (fun j hj => by simp [h0 j hj])
  funext i
  have := congrFun hw i
  exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (hd i))

end Grothendieck.Folder123KostantB2
