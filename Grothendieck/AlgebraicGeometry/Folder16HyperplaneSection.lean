/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder16Lefschetz
import Mathlib.Tactic
import Grothendieck.Attr

/-!
# Folder 16, pages 32–45: `L` and `Λ` along a hyperplane section, from the data alone

Issue #353, part A (A1–A3). The « Formulaire de `L`, `Λ` » of pages 32–39 (an annotated
typescript, then manuscript pages) and the formulas that pages 41 and 45 quote, for the
cohomology `M = H*(X)` of a polarised variety of dimension `n = m + 1` and `N = H*(Y)` of a smooth
hyperplane section, `φ : Y → X`. `Folder16Formulaire.lean` proved several of them with the
geometry as hypotheses named after the page; here they all follow from three hypotheses on
the linear algebra (`SectionHyperplane`): (H1) `L_X`, `L_Y` are Lefschetz (as `Systeme`s),
(H2) `φ_*φ^* = L_X`, `φ^*φ_* = L_Y`, (H3) `φ^* : Mᵃ → Nᵃ` bijective for `a ≤ n - 2`.

The route is the one issue 353 gives: `φ_* : Nᵃ → M^{a+2}` is bijective for `a ≥ n`; `φ^*` kills
the tops and the bases kill `Im φ_*`; then `Λ_Y := φ^*Λ_X²φ_*`, `p_E := 1 - φ^*Λ_Xφ_*` and
`p^Y_{j,β} := φ^*p^X_{j,β}Λ_Xφ_*` (plus `p_E` at `(n - 1, 0)`) form a `Systeme` for
`(N, L_Y, n - 1)` (`systeme_section`), and `Systeme.unique` identifies them with the given ones.

The page's `p^X_i` (`0 ≤ i ≤ 2n`) is `p i 0` for `i ≤ n` (the primitive part `Pⁱ`) and
`p (2n-i) (i-n)` for `i ≥ n` (the top of a chain), as in `Folder16Formulaire.lean`.

## Main results

* A1: `φl_bijOn` (page 33), `noyaux_images` (`Ker φ^* = Ker L_X = Im s_X`,
  `Im φ_* = Im L_X = Ker b_X`, pages 32–35), `decomposition_milieu`
  (`N^{n-1} = φ^*M^{n-1} ⊕ E`, pages 33–35), `projE_spec` (`N = Im φ^* ⊕ Ker φ_*`),
  `primitifs_section` (the primitive parts of `N`, pages 33–35); `injOn_φs`: the injectivity in
  (H3) is redundant.
* A2: `lambda_eq` (the boxed `Λ_Y = φ^*Λ_X²φ_*`, page 39), `formule_cinq_section`, `formule_q`
  (`φ_*Λ_Yφ^* = q`, pages 32 and 39), `formule_pow` (`φ_*Λ_Y^{k+1}φ^* = qΛ_X^kq`, page 39),
  `formule_T`, `formule_sept_section` (page 32), `lambda'_comp_φs`, `φl_comp_lambda'`,
  `lambda'_projE` (page 37), `formule_projE` (page 39), `formule_page_41_section`,
  `formule_marge_page_45_section` (pages 41, 45), `compose_page_45` (page 45).
* A3: `section_projecteur`, `section_projecteur_lambda`, `projecteur_milieu`, and the page's
  formula with `Λ_Y` inserted, `section_projecteur_page`, `section_projecteur_page_sommet`.

## Where the Lean differs from the page

* Over any commutative ring, without finiteness; the geometry is replaced by (H1)–(H3).
* Page 39 writes `φ_*p^{i,j}_Yφ^* = p^{i,j+1}_X`, with an insertion mark and a pencilled « `L` ? »
  in the margin. As written, the left side is `L_Xp^{i,j}_X` (`section_projecteur`, the form issue
  353 gives, untagged); with `Λ_Y` inserted before `φ^*` it is `p^{i,j+1}_X` for
  `i + j < n - 1` and `0` for `i + j = n - 1` (`section_projecteur_page`,
  `section_projecteur_page_sommet`, untagged).
* Page 33 writes `E^{n-1}` as the cokernel of `φ^* : H^{n-1}(X) → H^{n-1}(Y)`, identified with
  `Ker φ_*`; here `E` is that kernel.

## Not formalised

* That a smooth hyperplane section satisfies (H1)–(H3) (hard and weak Lefschetz, the projection
  formula): no Weil cohomology in Mathlib.
* Page 35, `p^X_jφ_* = φ_*p^Y_{j-2}`; page 37, `φ^*Λ_Xp^j_X = p^{j-2}_Yφ^*Λ_X` and
  `p^i_XΛ_Xφ^* = Λ_Xφ^*p^i_Y`; the corollaries on algebraic cycles (`C(X) ⇒ C(Y)` is
  `C_X_implique_C_Y` in `Folder16Formulaire.lean`).

## References

* A. Grothendieck, Folder 16, pp. 32–45 (transcription `transcripts/16/batch-02.fr.tex`,
  `batch-03.fr.tex`; reading `transcripts/16/16.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder16.Lefschetz

open Finset

section Aides

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {π : ℤ → Module.End R M}
  {n : ℕ} {L Λ : Module.End R M} {p : ℕ → ℕ → Module.End R M}

namespace Systeme

variable (S : Systeme π n L Λ p)
include S

theorem Λ_L_apply (x : M) : Λ (L x) = x - ∑ j ∈ range (n + 1), p j (n - j) x := by
  have := LinearMap.congr_fun S.Λ_mul x
  rwa [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
    LinearMap.sum_apply] at this

theorem L_Λ_apply (x : M) : L (Λ x) = x - ∑ j ∈ range (n + 1), p j 0 x := by
  have := LinearMap.congr_fun S.L_mul x
  rwa [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
    LinearMap.sum_apply] at this

theorem p_proj_apply {j β : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (a : ℤ) (x : M) :
    p j β (π a x) = if a = (j : ℤ) + 2 * β then p j β x else 0 := by
  rw [← mul_apply_eq_comp, S.dec.right j hj β hβ a]
  split_ifs <;> rfl

theorem proj_p_apply {j β : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (a : ℤ) (x : M) :
    π a (p j β x) = if a = (j : ℤ) + 2 * β then p j β x else 0 := by
  rw [← mul_apply_eq_comp, S.dec.left j hj β hβ a]
  split_ifs <;> rfl

theorem p_p_apply {j β : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (x : M) : p j β (p j β x) = p j β x := by
  rw [← mul_apply_eq_comp, S.dec.idem j hj β hβ]

theorem p_p_apply_of_ne {j β k γ : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hk : k ≤ n)
    (hγ : γ ≤ n - k) (h : (j, β) ≠ (k, γ)) (x : M) : p j β (p k γ x) = 0 := by
  rw [← mul_apply_eq_comp, S.dec.orth j hj β hβ k hk γ hγ h, LinearMap.zero_apply]

theorem bas_L_apply {j : ℕ} (hj : j ≤ n) (x : M) : p j 0 (L x) = 0 := by
  rw [← mul_apply_eq_comp, S.dec.bas_mul_L hj, LinearMap.zero_apply]

theorem L_sommet_apply {j : ℕ} (hj : j ≤ n) (x : M) : L (p j (n - j) x) = 0 := by
  rw [← mul_apply_eq_comp, S.dec.top j hj, LinearMap.zero_apply]

theorem Λ_bas_apply {j : ℕ} (hj : j ≤ n) (x : M) : Λ (p j 0 x) = 0 := by
  rw [← mul_apply_eq_comp, S.dec.lambda_mul_bas S.grad S.degΛ S.L_mul S.Λ_mul hj,
    LinearMap.zero_apply]

theorem sommet_Λ_apply {j : ℕ} (hj : j ≤ n) (x : M) : p j (n - j) (Λ x) = 0 := by
  rw [← mul_apply_eq_comp, S.dec.haut_mul_lambda S.grad S.degΛ S.L_mul S.Λ_mul hj,
    LinearMap.zero_apply]

theorem L_p_apply {j β : ℕ} (hj : j ≤ n) (hβ : β < n - j) (x : M) :
    L (p j β x) = p j (β + 1) (L x) := by
  rw [← mul_apply_eq_comp, S.dec.comm j hj β hβ, mul_apply_eq_comp]

/-- A block that is not a top is killed by the tops. -/
theorem p_sommets_apply {j β : ℕ} (hj : j ≤ n) (hβ : β < n - j) (x : M) :
    p j β (∑ k ∈ range (n + 1), p k (n - k) x) = 0 := by
  rw [map_sum]
  exact sum_eq_zero fun k hk => S.p_p_apply_of_ne hj hβ.le (by have := mem_range.1 hk; omega)
    le_rfl (fun e => by simp only [Prod.mk.injEq] at e; omega) x

/-- A block that is not a base is killed by the bases. -/
theorem p_bases_apply {j β : ℕ} (hj : j ≤ n) (hβ : 1 ≤ β) (hβ' : β ≤ n - j) (x : M) :
    p j β (∑ k ∈ range (n + 1), p k 0 x) = 0 := by
  rw [map_sum]
  exact sum_eq_zero fun k hk => S.p_p_apply_of_ne hj hβ' (by have := mem_range.1 hk; omega)
    (Nat.zero_le _) (fun e => by simp only [Prod.mk.injEq] at e; omega) x

/-- `Λ p_{j,β+1} = p_{j,β} Λ`. -/
theorem Λ_p_succ {j β : ℕ} (hj : j ≤ n) (hβ : β < n - j) : Λ * p j (β + 1) = p j β * Λ := by
  obtain ⟨u, -, hΛ, -, h⟩ := S.exists_units
  rw [← h j hj (β + 1) (by omega), ← h j hj β (by omega), ← hΛ,
    u.Λ_mul hj (by omega) (by omega), u.mul_Λ hj (by omega) (by omega), ite_eq_left (by omega),
    ite_eq_left hβ, Nat.add_sub_cancel]

/-- `Λ` moves the degree by `-2`. -/
theorem Λ_proj_apply (a : ℤ) (x : M) : Λ (π (a + 2) x) = π a (Λ x) := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
    S.grad.comm S.degΛ (a := a + 2) (b := a) (by ring)]

theorem Λ_proj_apply' (a : ℤ) (x : M) : Λ (π a x) = π (a - 2) (Λ x) := by
  have := S.Λ_proj_apply (a - 2) x
  rwa [sub_add_cancel] at this

theorem Λ_pow_proj_apply (k : ℕ) (a : ℤ) (x : M) :
    (Λ ^ k) (π (a + 2 * k) x) = π a ((Λ ^ k) x) := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
    S.grad.comm (S.grad.homogene_pow' S.degΛ k) (a := a + 2 * k) (b := a) (by ring)]

theorem L_pow_proj_apply (k : ℕ) (a : ℤ) (x : M) :
    (L ^ k) (π a x) = π (a + 2 * k) ((L ^ k) x) := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
    S.grad.comm (S.grad.homogene_pow' S.degL k) (a := a) (b := a + 2 * k) (by ring)]

theorem proj_proj_apply (a : ℤ) (x : M) : π a (π a x) = π a x := by
  rw [← mul_apply_eq_comp, S.grad.idem]

theorem proj_proj_apply_of_ne {a b : ℤ} (h : a ≠ b) (x : M) : π a (π b x) = 0 := by
  rw [← mul_apply_eq_comp, S.grad.orth a b h, LinearMap.zero_apply]

/-- In degree `< n`, `L` is injective. -/
theorem eq_zero_of_L {a : ℤ} (ha : a < n) {x : M} (hx : π a x = x) (h : L x = 0) : x = 0 := by
  have e := S.Λ_L_apply x
  rw [h, map_zero, eq_comm, sub_eq_zero, ← hx] at e
  rw [← hx, e]
  exact sum_eq_zero fun j hj => by
    have hj' := mem_range.1 hj
    rw [S.p_proj_apply (by omega) le_rfl, ite_eq_right (by omega)]

/-- Every `x` of degree `a` is a sum of its component in degree `a`. -/
theorem proj_apply_eq_self_iff {a : ℤ} (x : M) :
    π a x = x ↔ ∀ b ≠ a, π b x = 0 := by
  constructor
  · intro hx b hb
    rw [← hx, S.proj_proj_apply_of_ne hb]
  · intro h
    have e := LinearMap.congr_fun S.grad.sum x
    rw [LinearMap.sum_apply, one_apply_eq_self] at e
    by_cases ha : a ∈ Icc (0 : ℤ) (2 * n)
    · rwa [sum_eq_single a (fun b _ hb => h b hb) (fun h' => absurd ha h')] at e
    · rw [S.grad.supp a ha, LinearMap.zero_apply, ← e]
      exact (sum_eq_zero fun b hb => h b (fun e' => ha (e' ▸ hb))).symm

end Systeme

namespace Systeme

section Successeur

variable {m : ℕ} (S : Systeme π (m + 1) L Λ p)
include S

/-- The blocks that are not tops, and the tops, make up the whole. -/
theorem somme_sans_sommets : (∑ j ∈ range (m + 1), ∑ β ∈ range (m - j + 1), p j β) +
    ∑ j ∈ range (m + 1 + 1), p j (m + 1 - j) = 1 := by
  rw [← S.dec.sum, sum_range_succ _ (m + 1), sum_range_succ _ (m + 1), Nat.sub_self, zero_add,
    sum_range_one, ← add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [sum_range_succ _ (m + 1 - j), show m + 1 - j = m - j + 1 by omega]

theorem somme_sans_sommets_apply (x : M) :
    ∑ j ∈ range (m + 1), ∑ β ∈ range (m - j + 1), p j β x =
      x - ∑ j ∈ range (m + 1 + 1), p j (m + 1 - j) x := by
  have := LinearMap.congr_fun S.somme_sans_sommets x
  simp only [LinearMap.add_apply, LinearMap.sum_apply, one_apply_eq_self] at this
  exact eq_sub_of_add_eq this

/-- `Λ s_X = ∑_{j ≤ n-1} p_{j,n-1-j} Λ`. -/
theorem Λ_sommets_apply (x : M) :
    Λ (∑ j ∈ range (m + 1 + 1), p j (m + 1 - j) x) = ∑ j ∈ range (m + 1), p j (m - j) (Λ x) := by
  rw [map_sum, sum_range_succ _ (m + 1), Nat.sub_self, S.Λ_bas_apply le_rfl, add_zero]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [show m + 1 - j = m - j + 1 by omega, ← mul_apply_eq_comp, S.Λ_p_succ (by omega) (by omega),
    mul_apply_eq_comp]

theorem sommets_p_apply {j β : ℕ} (hj : j ≤ m + 1) (hβ : β < m + 1 - j) (x : M) :
    ∑ k ∈ range (m + 1 + 1), p k (m + 1 - k) (p j β x) = 0 :=
  sum_eq_zero fun k hk => S.p_p_apply_of_ne (by have := mem_range.1 hk; omega) le_rfl hj hβ.le
    (fun e => by simp only [Prod.mk.injEq] at e; omega) x

theorem bases_p_apply {j β : ℕ} (hj : j ≤ m + 1) (hβ1 : 1 ≤ β) (hβ : β ≤ m + 1 - j) (x : M) :
    ∑ k ∈ range (m + 1 + 1), p k 0 (p j β x) = 0 :=
  sum_eq_zero fun k hk => S.p_p_apply_of_ne (by have := mem_range.1 hk; omega) (Nat.zero_le _)
    hj hβ (fun e => by simp only [Prod.mk.injEq] at e; omega) x

theorem sommets_Λ_apply (x : M) : ∑ j ∈ range (m + 1 + 1), p j (m + 1 - j) (Λ x) = 0 :=
  sum_eq_zero fun j hj => S.sommet_Λ_apply (by have := mem_range.1 hj; omega) x

/-- `b_X s_X = p_n`. -/
theorem bases_sommets_apply (x : M) :
    ∑ j ∈ range (m + 1 + 1), p j 0 (∑ k ∈ range (m + 1 + 1), p k (m + 1 - k) x) =
      p (m + 1) 0 x := by
  have h0 : ∀ j ∈ range (m + 1 + 1), j ≠ m + 1 →
      p j 0 (∑ k ∈ range (m + 1 + 1), p k (m + 1 - k) x) = 0 := fun j hj hjn =>
    S.p_sommets_apply (by have := mem_range.1 hj; omega) (by have := mem_range.1 hj; omega) x
  have h1 : ∀ k ∈ range (m + 1 + 1), k ≠ m + 1 → p (m + 1) 0 (p k (m + 1 - k) x) = 0 :=
    fun k hk hkn => S.p_p_apply_of_ne le_rfl (Nat.zero_le _) (by have := mem_range.1 hk; omega)
      le_rfl (fun e => by simp only [Prod.mk.injEq] at e; omega) x
  rw [sum_eq_single_of_mem (m + 1) (mem_range.2 (by omega)) h0, map_sum,
    sum_eq_single_of_mem (m + 1) (mem_range.2 (by omega)) h1, Nat.sub_self,
    S.p_p_apply le_rfl (Nat.zero_le _)]

theorem sommet_sommets_apply {j : ℕ} (hj : j ≤ m + 1) (x : M) :
    p j (m + 1 - j) (∑ k ∈ range (m + 1 + 1), p k (m + 1 - k) x) = p j (m + 1 - j) x := by
  have h1 : ∀ k ∈ range (m + 1 + 1), k ≠ j → p j (m + 1 - j) (p k (m + 1 - k) x) = 0 :=
    fun k hk hkj => S.p_p_apply_of_ne hj le_rfl (by have := mem_range.1 hk; omega) le_rfl
      (fun e => by simp only [Prod.mk.injEq] at e; omega) x
  rw [map_sum, sum_eq_single_of_mem j (mem_range.2 (by omega)) h1, S.p_p_apply hj le_rfl]

/-- A vector of a block that is not a top and killed by `L` is zero. -/
theorem eq_zero_of_p_L {j β : ℕ} (hj : j ≤ m + 1) (hβ : β < m + 1 - j) {x : M}
    (hx : p j β x = x) (h0 : L x = 0) : x = 0 := by
  have e := S.Λ_L_apply x
  have hs := S.sommets_p_apply hj hβ x
  rw [hx] at hs
  rw [h0, map_zero, hs, sub_zero] at e
  exact e.symm

theorem L_injOn_p {j β : ℕ} (hj : j ≤ m + 1) (hβ : β < m + 1 - j) :
    Set.InjOn L (LinearMap.range (p j β)) := by
  rintro _ ⟨x1, rfl⟩ _ ⟨x2, rfl⟩ heq
  have hz : p j β (p j β x1 - p j β x2) = p j β x1 - p j β x2 := by
    rw [map_sub, S.p_p_apply hj hβ.le, S.p_p_apply hj hβ.le]
  exact sub_eq_zero.1 (S.eq_zero_of_p_L hj hβ hz (by rw [map_sub, heq, sub_self]))

end Successeur

end Systeme

end Aides

section Section

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Pages 32–35, the hyperplane section as data.** `M = H*(X)` with the grading `π`, zero
outside `[0, 2n]` (`n = m + 1`), `N = H*(Y)` with `π'`, zero outside `[0, 2n - 2]`;
`φs = φ^* : M → N` of degree `0`, `φl = φ_* : N → M` of degree `2`, and

* (H1) `L = L_X` is Lefschetz for `n`, `L' = L_Y` for `n - 1 = m`, with their pseudo-inverses
  and projectors (`Systeme`; by `Systeme.unique` these are determined by `L`);
* (H2) `φ_*φ^* = L_X`, `φ^*φ_* = L_Y` (page 35, « formules de projection »);
* (H3) `φ^* : Mᵃ → Nᵃ` is bijective for `a ≤ n - 2` (weak Lefschetz, page 33).

Over any commutative ring; no finiteness is needed. The injectivity in (H3) follows from (H1) and
(H2) (`SectionHyperplane.injOn_φs`). -/
structure SectionHyperplane (π : ℤ → Module.End R M) (m : ℕ) (L Λ : Module.End R M)
    (p : ℕ → ℕ → Module.End R M) (π' : ℤ → Module.End R N) (L' Λ' : Module.End R N)
    (p' : ℕ → ℕ → Module.End R N) (φs : M →ₗ[R] N) (φl : N →ₗ[R] M) : Prop where
  X : Systeme π (m + 1) L Λ p
  Y : Systeme π' m L' Λ' p'
  deg_φs : ∀ a, φs ∘ₗ π a = π' a ∘ₗ φs
  deg_φl : ∀ a, φl ∘ₗ π' a = π (a + 2) ∘ₗ φl
  φl_φs : φl ∘ₗ φs = L
  φs_φl : φs ∘ₗ φl = L'
  faible : ∀ a : ℤ, a ≤ (m : ℤ) - 1 →
    Set.BijOn φs (LinearMap.range (π a)) (LinearMap.range (π' a))

/-- The projector `p_E = 1 - φ^*Λ_Xφ_*` of page 39, onto `E = Ker φ_*` along `Im φ^*`. -/
def projE (Λ : Module.End R M) (φs : M →ₗ[R] N) (φl : N →ₗ[R] M) : Module.End R N :=
  1 - φs ∘ₗ Λ ∘ₗ φl

theorem projE_apply (Λ : Module.End R M) (φs : M →ₗ[R] N) (φl : N →ₗ[R] M) (y : N) :
    projE Λ φs φl y = y - φs (Λ (φl y)) := rfl

/-- The pseudo-inverse of page 39, `Λ_Y = φ^*Λ_X²φ_*`. -/
def lambdaSection (Λ : Module.End R M) (φs : M →ₗ[R] N) (φl : N →ₗ[R] M) : Module.End R N :=
  φs ∘ₗ (Λ * Λ) ∘ₗ φl

theorem lambdaSection_apply (Λ : Module.End R M) (φs : M →ₗ[R] N) (φl : N →ₗ[R] M) (y : N) :
    lambdaSection Λ φs φl y = φs (Λ (Λ (φl y))) := rfl

/-- The projectors of `N` (route of issue 353): `φ^*p_{j,β}Λ_Xφ_*`, plus `p_E` at `(n - 1, 0)`. -/
def projSection (m : ℕ) (Λ : Module.End R M) (p : ℕ → ℕ → Module.End R M) (φs : M →ₗ[R] N)
    (φl : N →ₗ[R] M) (j β : ℕ) : Module.End R N :=
  φs ∘ₗ (p j β * Λ) ∘ₗ φl + if j = m ∧ β = 0 then projE Λ φs φl else 0

theorem projSection_apply (m : ℕ) (Λ : Module.End R M) (p : ℕ → ℕ → Module.End R M)
    (φs : M →ₗ[R] N) (φl : N →ₗ[R] M) (j β : ℕ) (y : N) :
    projSection m Λ p φs φl j β y =
      φs (p j β (Λ (φl y))) + if j = m ∧ β = 0 then projE Λ φs φl y else 0 := by
  unfold projSection
  split_ifs <;> rfl

namespace SectionHyperplane

variable {m : ℕ} {π : ℤ → Module.End R M} {L Λ : Module.End R M} {p : ℕ → ℕ → Module.End R M}
  {π' : ℤ → Module.End R N} {L' Λ' : Module.End R N} {p' : ℕ → ℕ → Module.End R N}
  {φs : M →ₗ[R] N} {φl : N →ₗ[R] M} (h : SectionHyperplane π m L Λ p π' L' Λ' p' φs φl)
include h

theorem φl_φs_apply (x : M) : φl (φs x) = L x := LinearMap.congr_fun h.φl_φs x

theorem φs_φl_apply (y : N) : φs (φl y) = L' y := LinearMap.congr_fun h.φs_φl y

theorem φs_proj_apply (a : ℤ) (x : M) : φs (π a x) = π' a (φs x) :=
  LinearMap.congr_fun (h.deg_φs a) x

theorem φl_proj_apply (a : ℤ) (y : N) : φl (π' a y) = π (a + 2) (φl y) :=
  LinearMap.congr_fun (h.deg_φl a) y

theorem φs_L_apply (x : M) : φs (L x) = L' (φs x) := by
  rw [← h.φl_φs_apply, h.φs_φl_apply]

theorem L_φl_apply (y : N) : L (φl y) = φl (L' y) := by
  rw [← h.φs_φl_apply, h.φl_φs_apply]

theorem φs_L_pow_apply (k : ℕ) (x : M) : φs ((L ^ k) x) = (L' ^ k) (φs x) := by
  have : L' ∘ₗ φs = φs ∘ₗ L := LinearMap.ext fun x => (h.φs_L_apply x).symm
  exact (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute this k) x).symm

theorem φl_L_pow_apply (k : ℕ) (y : N) : φl ((L' ^ k) y) = (L ^ k) (φl y) := by
  have : L ∘ₗ φl = φl ∘ₗ L' := LinearMap.ext fun y => h.L_φl_apply y
  exact (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute this k) y).symm

/-- `φ^*` is surjective in degree `a ≤ n - 2` (H3). -/
theorem exists_φs {a : ℤ} (ha : a ≤ (m : ℤ) - 1) {y : N} (hy : π' a y = y) :
    ∃ x, π a x = x ∧ φs x = y := by
  obtain ⟨x, ⟨x', rfl⟩, hx⟩ :=
    (h.faible a ha).surjOn (show y ∈ LinearMap.range (π' a) from ⟨y, hy⟩)
  exact ⟨π a x', h.X.proj_proj_apply a x', hx⟩

/-- The kernel of `φ_*` in degree `a ≥ n` is zero. -/
theorem eq_zero_of_φl {a : ℤ} (ha : (m : ℤ) + 1 ≤ a) {z : N} (hz : π' a z = z) (h0 : φl z = 0) :
    z = 0 := by
  by_cases ha' : a ≤ 2 * m
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, a = 2 * m - i := ⟨(2 * m - a).toNat, by omega⟩
    have hi : i ≤ m := by omega
    have key := LinearMap.congr_fun (h.Y.powers hi).2 z
    simp only [mul_apply_eq_comp] at key
    rw [hz] at key
    -- `u = Λ'^{m-i} z` lies in degree `i ≤ m - 1`
    have hu : π' i ((Λ' ^ (m - i)) z) = (Λ' ^ (m - i)) z := by
      rw [← h.Y.Λ_pow_proj_apply, show (i : ℤ) + 2 * ((m - i : ℕ) : ℤ) = 2 * m - i by omega, hz]
    obtain ⟨x, hx, hxu⟩ := h.exists_φs (by omega) hu
    have hzx : z = φs ((L ^ (m - i)) x) := by
      rw [h.φs_L_pow_apply, hxu, key]
    have hLx : (L ^ (m + 1 - i)) x = 0 := by
      rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ', mul_apply_eq_comp,
        ← h.φl_φs_apply, ← hzx, h0]
    have hX := LinearMap.congr_fun (h.X.powers (i := i) (by omega)).1 x
    simp only [mul_apply_eq_comp] at hX
    rw [hx, hLx, map_zero] at hX
    rw [hzx, ← hX, map_zero, map_zero]
  · rw [← hz, h.Y.grad.supp a (by simp only [mem_Icc]; omega), LinearMap.zero_apply]

/-- The injectivity in (H3) is a consequence of (H1), (H2): `φ_*φ^* = L_X` is injective in
degree `< n`. -/
theorem injOn_φs {a : ℤ} (ha : a ≤ (m : ℤ)) : Set.InjOn φs (LinearMap.range (π a)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ hxx'
  have hd : π a (π a x - π a x') = π a x - π a x' := by
    rw [map_sub, h.X.proj_proj_apply, h.X.proj_proj_apply]
  have h0 : L (π a x - π a x') = 0 := by
    rw [← h.φl_φs_apply, map_sub, hxx', sub_self, map_zero]
  exact sub_eq_zero.1 (h.X.eq_zero_of_L (by omega) hd h0)

/-- `φ_*` is surjective from `Nᵃ` onto `M^{a+2}` for `a ≥ n`. -/
theorem exists_φl {a : ℤ} (ha : (m : ℤ) + 1 ≤ a) {z : M} (hz : π (a + 2) z = z) :
    ∃ y, π' a y = y ∧ φl y = z := by
  by_cases ha' : a ≤ 2 * m
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, a = 2 * m - i := ⟨(2 * m - a).toNat, by omega⟩
    have hz' : π (2 * ((m + 1 : ℕ) : ℤ) - i) z = z := by
      convert hz using 3; push_cast; ring
    have hX := LinearMap.congr_fun (h.X.powers (i := i) (by omega)).2 z
    simp only [mul_apply_eq_comp] at hX
    rw [hz'] at hX
    obtain ⟨w, hwdef⟩ : ∃ w, w = (Λ ^ (m + 1 - i)) z := ⟨_, rfl⟩
    rw [← hwdef] at hX
    have hw : π i w = w := by
      rw [hwdef, ← h.X.Λ_pow_proj_apply,
        show (i : ℤ) + 2 * ((m + 1 - i : ℕ) : ℤ) = 2 * m - i + 2 by omega, hz]
    refine ⟨(L' ^ (m - i)) (φs w), ?_, ?_⟩
    · conv_rhs => rw [← hw, h.φs_proj_apply, h.Y.L_pow_proj_apply]
      rw [show (i : ℤ) + 2 * ((m - i : ℕ) : ℤ) = 2 * m - i by omega]
    · rw [h.φl_L_pow_apply, h.φl_φs_apply, ← mul_apply_eq_comp, ← pow_succ,
        show m - i + 1 = m + 1 - i by omega, hX]
  · refine ⟨0, map_zero _, ?_⟩
    rw [map_zero, ← hz, h.X.grad.supp _ (by simp only [mem_Icc]; omega), LinearMap.zero_apply]

/-- **Page 33.** `φ_* : Nᵃ → M^{a+2}` is bijective for `a ≥ n` (the diagram « `j ≥ n` »,
`H^j(Y) ≃ H^{j+2}(X)`). -/
@[montpellier "16, 33"]
theorem φl_bijOn {a : ℤ} (ha : (m : ℤ) + 1 ≤ a) :
    Set.BijOn φl (LinearMap.range (π' a)) (LinearMap.range (π (a + 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨φl (π' a y), by rw [h.φl_proj_apply, h.X.proj_proj_apply]⟩
  · rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ hyy'
    have hd : π' a (π' a y - π' a y') = π' a y - π' a y' := by
      rw [map_sub, h.Y.proj_proj_apply, h.Y.proj_proj_apply]
    exact sub_eq_zero.1 (h.eq_zero_of_φl ha hd (by rw [map_sub, hyy', sub_self]))
  · rintro _ ⟨z, rfl⟩
    obtain ⟨y, hy, hyz⟩ := h.exists_φl ha (h.X.proj_proj_apply _ z)
    exact ⟨y, ⟨y, hy⟩, hyz⟩

/-- `Ker φ_*` lies in degree `n - 1`. -/
theorem proj_apply_of_φl_eq_zero {y : N} (hy : φl y = 0) {a : ℤ} (ha : a ≠ m) :
    π' a y = 0 := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · obtain ⟨x, hx, hxy⟩ := h.exists_φs (by omega) (h.Y.proj_proj_apply a y)
    have hL : L x = 0 := by rw [← h.φl_φs_apply, hxy, h.φl_proj_apply, hy, map_zero]
    rw [← hxy, h.X.eq_zero_of_L (by omega) hx hL, map_zero]
  · exact h.eq_zero_of_φl (by omega) (h.Y.proj_proj_apply a y)
      (by rw [h.φl_proj_apply, hy, map_zero])

theorem proj_m_apply_of_φl_eq_zero {y : N} (hy : φl y = 0) : π' m y = y :=
  (h.Y.proj_apply_eq_self_iff y).2 fun _ hb => h.proj_apply_of_φl_eq_zero hy hb

/-- The bases kill the image of `φ_*`: `b_Xφ_* = 0`. -/
theorem bas_φl_apply {j : ℕ} (hj : j ≤ m + 1) (y : N) : p j 0 (φl y) = 0 := by
  have e : p j 0 (φl y) = p j 0 (φl (π' ((j : ℤ) - 2) y)) := by
    rw [h.φl_proj_apply, sub_add_cancel, h.X.p_proj_apply hj (Nat.zero_le _),
      ite_eq_left (by simp only [Nat.cast_zero, mul_zero, add_zero])]
  obtain ⟨x, -, hxy⟩ := h.exists_φs (a := (j : ℤ) - 2) (by omega) (h.Y.proj_proj_apply _ y)
  rw [e, ← hxy, h.φl_φs_apply, h.X.bas_L_apply hj]

theorem bases_φl_apply (y : N) : ∑ j ∈ range (m + 1 + 1), p j 0 (φl y) = 0 :=
  sum_eq_zero fun j hj => h.bas_φl_apply (by have := mem_range.1 hj; omega) y

/-- `φ^*` kills the tops: `φ^*s_X = 0`. -/
theorem φs_sommet_apply {j : ℕ} (hj : j ≤ m + 1) (x : M) : φs (p j (m + 1 - j) x) = 0 := by
  refine h.eq_zero_of_φl (a := (j : ℤ) + 2 * ((m + 1 - j : ℕ) : ℤ)) (by omega) ?_ ?_
  · rw [← h.φs_proj_apply, h.X.proj_p_apply hj le_rfl, ite_eq_left rfl]
  · rw [h.φl_φs_apply, h.X.L_sommet_apply hj]

theorem φs_sommets_apply (x : M) : φs (∑ j ∈ range (m + 1 + 1), p j (m + 1 - j) x) = 0 := by
  rw [map_sum]
  exact sum_eq_zero fun j hj => h.φs_sommet_apply (by have := mem_range.1 hj; omega) x

/-- **Pages 32–35 (A1 (b) of issue 353).** `Ker φ^* = Ker L_X = Im s_X` and
`Im φ_* = Im L_X = Ker b_X`, `s_X = ∑ p_{j,n-j}` the projector on the tops (the page's
`∑_{n ≤ i ≤ 2n} p^X_i`), `b_X = ∑ p_{j,0}` on the bases (`∑_{0 ≤ i ≤ n} p^X_i`). Page 32
gives `Ker L_X` and `Im L_X` (formula `(1)`), page 33 `Pⁱ(X) = Ker φ^i` for `i ≥ n` (the tops),
page 35 `Im φ_* = Im φ_*φ^* = Im L_X = ⋂_{0 ≤ i ≤ n} Ker p^X_i`. -/
@[montpellier "16, 32–35"]
theorem noyaux_images :
    LinearMap.ker φs = LinearMap.ker L ∧
    LinearMap.ker L = LinearMap.range (∑ j ∈ range (m + 1 + 1), p j (m + 1 - j)) ∧
    LinearMap.range φl = LinearMap.range L ∧
    LinearMap.range L = LinearMap.ker (∑ j ∈ range (m + 1 + 1), p j 0) := by
  have hs : ∀ x, L x = 0 → x = ∑ j ∈ range (m + 1 + 1), p j (m + 1 - j) x := fun x hx => by
    have e := h.X.Λ_L_apply x
    rwa [hx, map_zero, eq_comm, sub_eq_zero] at e
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      rw [← h.φl_φs_apply, hx, map_zero]
    · intro hx
      rw [hs x hx]
      exact h.φs_sommets_apply x
  · ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      exact ⟨x, by rw [LinearMap.sum_apply]; exact (hs x hx).symm⟩
    · rintro ⟨y, rfl⟩
      rw [LinearMap.sum_apply, map_sum]
      exact sum_eq_zero fun j hj => h.X.L_sommet_apply (by have := mem_range.1 hj; omega) y
  · ext x
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨Λ (φl y), ?_⟩
      rw [h.X.L_Λ_apply, h.bases_φl_apply, sub_zero]
    · rintro ⟨x, rfl⟩
      exact ⟨φs x, h.φl_φs_apply x⟩
  · ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.sum_apply]
    constructor
    · rintro ⟨y, rfl⟩
      exact sum_eq_zero fun j hj => h.X.bas_L_apply (by have := mem_range.1 hj; omega) y
    · intro hx
      exact ⟨Λ x, by rw [h.X.L_Λ_apply, hx, sub_zero]⟩

theorem φl_projE_apply (y : N) : φl (projE Λ φs φl y) = 0 := by
  rw [projE_apply, map_sub, h.φl_φs_apply, h.X.L_Λ_apply, h.bases_φl_apply, sub_zero, sub_self]

theorem projE_φs_apply (x : M) : projE Λ φs φl (φs x) = 0 := by
  rw [projE_apply, h.φl_φs_apply, h.X.Λ_L_apply, map_sub, sub_sub_cancel, h.φs_sommets_apply]

theorem projE_projE_apply (y : N) : projE Λ φs φl (projE Λ φs φl y) = projE Λ φs φl y := by
  rw [projE_apply (y := projE Λ φs φl y), h.φl_projE_apply, map_zero, map_zero, sub_zero]

/-- **Page 39.** `p_E` is the projector onto `E = Ker φ_*` along `Im φ^*`, and
`N = Im φ^* ⊕ Ker φ_*`. -/
theorem projE_spec :
    projE Λ φs φl * projE Λ φs φl = projE Λ φs φl ∧
    LinearMap.range (projE Λ φs φl) = LinearMap.ker φl ∧
    LinearMap.ker (projE Λ φs φl) = LinearMap.range φs ∧
    IsCompl (LinearMap.range φs) (LinearMap.ker φl) := by
  have hr : LinearMap.range (projE Λ φs φl) = LinearMap.ker φl := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨z, rfl⟩
      exact h.φl_projE_apply z
    · intro hy
      exact ⟨y, by rw [projE_apply, hy, map_zero, map_zero, sub_zero]⟩
  have hk : LinearMap.ker (projE Λ φs φl) = LinearMap.range φs := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · intro hy
      exact ⟨Λ (φl y), (sub_eq_zero.1 ((projE_apply Λ φs φl y).symm.trans hy)).symm⟩
    · rintro ⟨x, rfl⟩
      exact h.projE_φs_apply x
  refine ⟨LinearMap.ext h.projE_projE_apply, hr, hk, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro y ⟨x, rfl⟩ hy
    have := h.projE_φs_apply x
    rwa [projE_apply, LinearMap.mem_ker.1 hy, map_zero, map_zero, sub_zero] at this
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    refine Submodule.mem_sup.2 ⟨φs (Λ (φl y)), ⟨_, rfl⟩, projE Λ φs φl y,
      LinearMap.mem_ker.2 (h.φl_projE_apply y), ?_⟩
    rw [projE_apply, add_sub_cancel]

/-- **Pages 33–35 (A1 (c) of issue 353).** With `E = Ker(φ_* | N^{n-1})`:
`N^{n-1} = φ^*M^{n-1} ⊕ E`, and `E` is the whole kernel of `φ_*`. The page writes `E^{n-1}` as
the cokernel `H^{n-1}(Y)/Im H^{n-1}(X)`, `≃ Ker(φ_* : H^{n-1}(Y) → H^{n+1}(X))`; here it is
the kernel itself, the complement of `Im φ^*` in degree `n - 1`. -/
@[montpellier "16, 33–35"]
theorem decomposition_milieu :
    LinearMap.ker φl ⊓ LinearMap.range (π' m) = LinearMap.ker φl ∧
    (LinearMap.range (π m)).map φs ⊔ (LinearMap.ker φl ⊓ LinearMap.range (π' m)) =
      LinearMap.range (π' m) ∧
    Disjoint ((LinearMap.range (π m)).map φs) (LinearMap.ker φl ⊓ LinearMap.range (π' m)) := by
  have hE : LinearMap.ker φl ⊓ LinearMap.range (π' m) = LinearMap.ker φl :=
    inf_eq_left.2 fun y hy => ⟨y, h.proj_m_apply_of_φl_eq_zero hy⟩
  refine ⟨hE, le_antisymm (sup_le ?_ inf_le_right) ?_, ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨φs x, (h.φs_proj_apply m x).symm⟩
  · rintro _ ⟨y, rfl⟩
    have hΛ : π m (Λ (φl (π' m y))) = Λ (φl (π' m y)) := by
      rw [← h.X.Λ_proj_apply, ← h.φl_proj_apply, h.Y.proj_proj_apply]
    refine Submodule.mem_sup.2 ⟨φs (Λ (φl (π' m y))), ⟨_, ⟨_, hΛ⟩, rfl⟩,
      projE Λ φs φl (π' m y), ?_, by rw [projE_apply, add_sub_cancel]⟩
    rw [hE]
    exact LinearMap.mem_ker.2 (h.φl_projE_apply _)
  · rw [hE, Submodule.disjoint_def]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ hy
    have hL : L (π m x) = 0 := by rw [← h.φl_φs_apply]; exact LinearMap.mem_ker.1 hy
    rw [h.X.eq_zero_of_L (by omega) (h.X.proj_proj_apply m x) hL, map_zero]

theorem φl_projSection_apply (j β : ℕ) (y : N) :
    φl (projSection m Λ p φs φl j β y) = L (p j β (Λ (φl y))) := by
  rw [projSection_apply, map_add, h.φl_φs_apply]
  split_ifs
  · rw [h.φl_projE_apply, add_zero]
  · rw [map_zero, add_zero]

theorem projE_projSection_apply (j β : ℕ) (y : N) :
    projE Λ φs φl (projSection m Λ p φs φl j β y) =
      if j = m ∧ β = 0 then projE Λ φs φl y else 0 := by
  rw [projSection_apply, map_add, h.projE_φs_apply, zero_add]
  split_ifs
  · exact h.projE_projE_apply y
  · exact map_zero _

theorem projSection_φs_apply {j β : ℕ} (hj : j ≤ m) (hβ : β ≤ m - j) (x : M) :
    projSection m Λ p φs φl j β (φs x) = φs (p j β x) := by
  rw [projSection_apply, h.φl_φs_apply, h.X.Λ_L_apply, map_sub,
    h.X.p_sommets_apply (by omega) (by omega), sub_zero, h.projE_φs_apply, ite_self, add_zero]

theorem projSection_mul_apply {j β k γ : ℕ} (hj : j ≤ m) (hβ : β ≤ m - j) (y : N) :
    projSection m Λ p φs φl j β (projSection m Λ p φs φl k γ y) =
      φs (p j β (p k γ (Λ (φl y)))) +
        if (j = m ∧ β = 0) ∧ (k = m ∧ γ = 0) then projE Λ φs φl y else 0 := by
  rw [projSection_apply, h.φl_projSection_apply, h.X.Λ_L_apply, map_sub,
    h.X.p_sommets_apply (by omega) (by omega), sub_zero, h.projE_projSection_apply, ← ite_and]

theorem proj_projE_apply (a : ℤ) (y : N) :
    π' a (projE Λ φs φl y) = if a = m then projE Λ φs φl y else 0 := by
  split_ifs with ha
  · rw [ha]
    exact h.proj_m_apply_of_φl_eq_zero (h.φl_projE_apply y)
  · exact h.proj_apply_of_φl_eq_zero (h.φl_projE_apply y) ha

theorem projE_proj_apply (a : ℤ) (y : N) :
    projE Λ φs φl (π' a y) = π' a (projE Λ φs φl y) := by
  rw [projE_apply, projE_apply, map_sub, h.φl_proj_apply, h.X.Λ_proj_apply, h.φs_proj_apply]

theorem proj_projSection_apply {j β : ℕ} (hj : j ≤ m) (hβ : β ≤ m - j) (a : ℤ) (y : N) :
    π' a (projSection m Λ p φs φl j β y) =
      if a = (j : ℤ) + 2 * β then projSection m Λ p φs φl j β y else 0 := by
  rw [projSection_apply, map_add, ← h.φs_proj_apply,
    h.X.proj_p_apply (by omega) (by omega)]
  by_cases hc : j = m ∧ β = 0
  · have h1 := hc.1
    have h2 := hc.2
    simp only [ite_eq_left hc]
    rw [h.proj_projE_apply]
    split_ifs <;> first | rfl | (exfalso; omega) | rw [map_zero, add_zero]
  · simp only [ite_eq_right hc]
    rw [map_zero, add_zero, add_zero]
    split_ifs
    · rfl
    · exact map_zero _

theorem projSection_proj_apply {j β : ℕ} (hj : j ≤ m) (hβ : β ≤ m - j) (a : ℤ) (y : N) :
    projSection m Λ p φs φl j β (π' a y) =
      if a = (j : ℤ) + 2 * β then projSection m Λ p φs φl j β y else 0 := by
  rw [projSection_apply, projSection_apply, h.φl_proj_apply, h.X.Λ_proj_apply,
    h.X.p_proj_apply (by omega) (by omega), h.projE_proj_apply]
  by_cases hc : j = m ∧ β = 0
  · have h1 := hc.1
    have h2 := hc.2
    simp only [ite_eq_left hc]
    rw [h.proj_projE_apply]
    split_ifs <;> first | rfl | (exfalso; omega) | rw [map_zero, add_zero]
  · simp only [ite_eq_right hc]
    rw [add_zero, add_zero]
    split_ifs
    · rfl
    · exact map_zero _

omit h in
theorem somme_ite_projE (y : N) (c : ℕ → ℕ → Prop) [∀ j β, Decidable (c j β)]
    (hc : ∀ j ≤ m, ∀ β ≤ m - j, (c j β ↔ j = m ∧ β = 0)) :
    ∑ j ∈ range (m + 1), ∑ β ∈ range (m - j + 1), (if c j β then projE Λ φs φl y else 0) =
      projE Λ φs φl y := by
  have h0 : ∀ j ∈ range (m + 1), j ≠ m →
      ∑ β ∈ range (m - j + 1), (if c j β then projE Λ φs φl y else 0) = 0 :=
    fun j hj hjm => sum_eq_zero fun β hβ => ite_eq_right fun e =>
      hjm ((hc j (by have := mem_range.1 hj; omega) β (by have := mem_range.1 hβ; omega)).1 e).1
  have h1 : ∀ β ∈ range (m - m + 1), β ≠ 0 → (if c m β then projE Λ φs φl y else 0) = 0 :=
    fun β hβ hβ0 =>
      ite_eq_right fun e => hβ0 ((hc m le_rfl β (by have := mem_range.1 hβ; omega)).1 e).2
  rw [sum_eq_single_of_mem m (mem_range.2 (by omega)) h0,
    sum_eq_single_of_mem 0 (mem_range.2 (by omega)) h1,
    ite_eq_left ((hc m le_rfl 0 (Nat.zero_le _)).2 ⟨rfl, rfl⟩)]

/-- **Route of issue 353.** `Λ_Y := φ^*Λ_X²φ_*` and the projectors `φ^*p_{j,β}Λ_Xφ_*` (plus `p_E`
at `(n - 1, 0)`) form a `Systeme` for `(N, L_Y, n - 1)`. -/
theorem systeme_section :
    Systeme π' m L' (lambdaSection Λ φs φl) (projSection m Λ p φs φl) where
  grad := h.Y.grad
  degL := h.Y.degL
  degΛ := fun a b hab => LinearMap.ext fun y => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, lambdaSection_apply, h.φl_proj_apply,
      h.X.Λ_proj_apply, h.X.Λ_proj_apply', ← h.φs_proj_apply,
      h.X.proj_proj_apply_of_ne (by omega), map_zero, LinearMap.zero_apply]
  dec :=
    { idem := fun j hj β hβ => LinearMap.ext fun y => by
        rw [mul_apply_eq_comp, h.projSection_mul_apply hj hβ, h.X.p_p_apply (by omega) (by omega),
          projSection_apply]
        simp only [and_self]
      orth := fun j hj β hβ k hk γ hγ hne => LinearMap.ext fun y => by
        rw [mul_apply_eq_comp, h.projSection_mul_apply hj hβ,
          h.X.p_p_apply_of_ne (by omega) (by omega) (by omega) (by omega) hne, map_zero, zero_add,
          ite_eq_right fun e => hne (by rw [e.1.1, e.1.2, e.2.1, e.2.2]), LinearMap.zero_apply]
      sum := LinearMap.ext fun y => by
        simp only [LinearMap.sum_apply, projSection_apply, sum_add_distrib]
        rw [somme_ite_projE y (fun j β => j = m ∧ β = 0) fun _ _ _ _ => Iff.rfl]
        simp only [← map_sum]
        rw [h.X.somme_sans_sommets_apply, map_sub, h.φs_sommets_apply, sub_zero, projE_apply,
          add_sub_cancel, one_apply_eq_self]
      left := fun j hj β hβ a => LinearMap.ext fun y => by
        rw [mul_apply_eq_comp, h.proj_projSection_apply hj hβ]
        split_ifs <;> rfl
      right := fun j hj β hβ a => LinearMap.ext fun y => by
        rw [mul_apply_eq_comp, h.projSection_proj_apply hj hβ]
        split_ifs <;> rfl
      comm := fun j hj β hβ => LinearMap.ext fun y => by
        have hc : ¬ (j = m ∧ β = 0) := fun e => by omega
        have hc' : ¬ (j = m ∧ β + 1 = 0) := fun e => by omega
        rw [mul_apply_eq_comp, mul_apply_eq_comp, projSection_apply, projSection_apply,
          ite_eq_right hc, ite_eq_right hc', add_zero, add_zero, ← h.φs_φl_apply, h.φl_φs_apply,
          h.X.L_p_apply (by omega) (by omega), h.X.L_Λ_apply, h.bases_φl_apply, sub_zero,
          ← h.L_φl_apply, h.X.Λ_L_apply, map_sub, h.X.p_sommets_apply (by omega) (by omega),
          sub_zero]
      top := fun j hj => LinearMap.ext fun y => by
        rw [mul_apply_eq_comp, projSection_apply, map_add, ← h.φs_φl_apply, h.φl_φs_apply,
          h.X.L_p_apply (by omega) (by omega), show m - j + 1 = m + 1 - j by omega,
          h.φs_sommet_apply (by omega), zero_add, LinearMap.zero_apply]
        split_ifs
        · rw [← h.φs_φl_apply, h.φl_projE_apply, map_zero]
        · exact map_zero _
      image := fun j hj β hβ => by
        rcases Nat.eq_zero_or_pos β with rfl | hβ0
        · exact ⟨1, by rw [pow_zero, one_mul, mul_one]⟩
        obtain ⟨z, hz⟩ := h.X.dec.image j (by omega) β (by omega)
        refine ⟨φs ∘ₗ (z * Λ) ∘ₗ φl, LinearMap.ext fun y => ?_⟩
        have hc : ¬ (j = m ∧ β = 0) := fun e => by omega
        rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
          h.projSection_φs_apply hj (Nat.zero_le _), ← h.φs_L_pow_apply, projSection_apply,
          ite_eq_right hc, add_zero, hz]
        rfl }
  L_mul := LinearMap.ext fun y => by
    have hn := h.φs_sommet_apply (j := m + 1) le_rfl (Λ (φl y))
    rw [Nat.sub_self] at hn
    have hite : ∑ j ∈ range (m + 1), (if j = m ∧ True then projE Λ φs φl y else 0) =
        projE Λ φs φl y := by
      rw [sum_eq_single m (fun j _ hj => ite_eq_right fun e => hj e.1)
        (fun h0 => absurd (mem_range.2 (by omega)) h0), ite_eq_left ⟨rfl, trivial⟩]
    rw [mul_apply_eq_comp, lambdaSection_apply, ← h.φs_φl_apply, h.φl_φs_apply, h.X.L_Λ_apply,
      sum_range_succ _ (m + 1), map_sub, map_add, hn, add_zero, LinearMap.sub_apply,
      one_apply_eq_self, LinearMap.sum_apply]
    simp only [projSection_apply, sum_add_distrib]
    rw [hite, ← map_sum, projE_apply]
    abel
  Λ_mul := LinearMap.ext fun y => by
    have hite : ∑ j ∈ range (m + 1), (if j = m ∧ m - j = 0 then projE Λ φs φl y else 0) =
        projE Λ φs φl y := by
      rw [sum_eq_single m (fun j _ hj => ite_eq_right fun e => hj e.1)
        (fun h0 => absurd (mem_range.2 (by omega)) h0), ite_eq_left ⟨rfl, Nat.sub_self m⟩]
    rw [mul_apply_eq_comp, lambdaSection_apply, ← h.L_φl_apply, h.X.Λ_L_apply, map_sub,
      h.X.Λ_sommets_apply, LinearMap.sub_apply, one_apply_eq_self, LinearMap.sum_apply]
    simp only [projSection_apply, sum_add_distrib]
    rw [hite, ← map_sum, map_sub, projE_apply]
    abel

/-- **Page 39, the boxed formula `Λ_Y = φ^*Λ_X²φ_*`**, now a consequence of (H1)–(H3). -/
@[montpellier "16, 39"]
theorem lambda_eq : Λ' = φs ∘ₗ (Λ * Λ) ∘ₗ φl := (h.Y.unique h.systeme_section).1

/-- The projectors of `N` from those of `M`: `p^Y_{j,β} = φ^*p^X_{j,β}Λ_Xφ_*`, plus `p_E` at
`(n - 1, 0)`. -/
theorem p'_eq {j β : ℕ} (hj : j ≤ m) (hβ : β ≤ m - j) :
    p' j β = projSection m Λ p φs φl j β := (h.Y.unique h.systeme_section).2 j hj β hβ

theorem lambda'_apply (y : N) : Λ' y = φs (Λ (Λ (φl y))) := by
  rw [h.lambda_eq]
  rfl

theorem lambda'_φs_apply (x : M) :
    Λ' (φs x) = φs (Λ (x - ∑ j ∈ range (m + 1 + 1), p j (m + 1 - j) x)) := by
  rw [h.lambda'_apply, h.φl_φs_apply, h.X.Λ_L_apply]

theorem lambda'_pow_φs_Λ_apply (k : ℕ) (x : M) :
    (Λ' ^ k) (φs (Λ x)) = φs ((Λ ^ (k + 1)) x) := by
  induction k with
  | zero => rw [pow_zero, one_apply_eq_self, zero_add, pow_one]
  | succ k ih =>
    have hz : (Λ ^ (k + 1)) x = Λ ((Λ ^ k) x) := by rw [pow_succ', mul_apply_eq_comp]
    rw [pow_succ', mul_apply_eq_comp, ih, h.lambda'_φs_apply, hz, h.X.sommets_Λ_apply, sub_zero,
      pow_succ' Λ (k + 1), mul_apply_eq_comp, hz]

/-- **Page 37 A).** `Λ_Y` vanishes on `E` (and `L_Y` too). -/
@[montpellier "16, 37"]
theorem lambda'_projE : Λ' * projE Λ φs φl = 0 ∧ L' * projE Λ φs φl = 0 := by
  refine ⟨LinearMap.ext fun y => ?_, LinearMap.ext fun y => ?_⟩
  · rw [mul_apply_eq_comp, h.lambda'_apply, h.φl_projE_apply, map_zero, map_zero, map_zero,
      LinearMap.zero_apply]
  · rw [mul_apply_eq_comp, ← h.φs_φl_apply, h.φl_projE_apply, map_zero, LinearMap.zero_apply]

/-- **Page 37.** `Λ_Yφ^* = φ^*Λ_X(id - ∑_{n+1 ≤ j ≤ 2n} p^j_X)`; the sum runs over the tops other
than `p^X_n` (issue 353 writes it `φ^*Λ_X(1 - s_X + p_n)`). -/
@[montpellier "16, 37"]
theorem lambda'_comp_φs :
    Λ' ∘ₗ φs = φs ∘ₗ (Λ * (1 - ∑ j ∈ range (m + 1), p j (m + 1 - j))) := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h.lambda'_φs_apply, mul_apply_eq_comp,
    LinearMap.sub_apply, one_apply_eq_self, LinearMap.sum_apply,
    sum_range_succ (fun j => p j (m + 1 - j) x) (m + 1), Nat.sub_self, ← sub_sub, map_sub Λ,
    h.X.Λ_bas_apply le_rfl, sub_zero]

/-- **Page 37.** `φ_*Λ_Y = (id - ∑_{0 ≤ i ≤ n-1} p^i_X)Λ_Xφ_*` (issue 353:
`(1 - b_X + p_n)Λ_Xφ_*`). -/
@[montpellier "16, 37"]
theorem φl_comp_lambda' : φl ∘ₗ Λ' = ((1 - ∑ j ∈ range (m + 1), p j 0) * Λ) ∘ₗ φl := by
  refine LinearMap.ext fun y => ?_
  have hP : p (m + 1) 0 (Λ (φl y)) = 0 := by
    have := h.X.sommet_Λ_apply (j := m + 1) le_rfl (φl y)
    rwa [Nat.sub_self] at this
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h.lambda'_apply, h.φl_φs_apply, h.X.L_Λ_apply,
    sum_range_succ (fun j => p j 0 (Λ (φl y))) (m + 1), hP, add_zero, mul_apply_eq_comp,
    LinearMap.sub_apply, one_apply_eq_self, LinearMap.sum_apply]

/-- **Page 32, formula `(5)`, and page 39, first line:** `φ_*Λ_Yφ^* = id - ∑_{0 ≤ i ≤ 2n} p^X_i`,
now from (H1)–(H3) (in `Folder16Formulaire` it rested on the formulas of page 37, taken as
hypotheses). -/
@[montpellier "16, 32, 39"]
theorem formule_cinq_section : φl ∘ₗ Λ' ∘ₗ φs = 1 - sommeExtremites (m + 1) p := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h.lambda'_φs_apply, h.φl_φs_apply,
    h.X.L_Λ_apply]
  simp only [map_sub, sum_sub_distrib]
  rw [h.X.bases_sommets_apply, LinearMap.sub_apply, one_apply_eq_self, sommeExtremites,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    sum_range_succ (fun j => p j (m + 1 - j) x) (m + 1), Nat.sub_self]
  abel

/-- The same in the notation of issue 353: `φ_*Λ_Yφ^* = q = 1 - b_X - s_X + p_n`. -/
theorem formule_q : φl ∘ₗ Λ' ∘ₗ φs = 1 - ∑ j ∈ range (m + 1 + 1), p j 0 -
    ∑ j ∈ range (m + 1 + 1), p j (m + 1 - j) + p (m + 1) 0 := by
  rw [h.formule_cinq_section, sommeExtremites, sum_range_succ (fun j => p j (m + 1 - j)) (m + 1),
    Nat.sub_self]
  abel

theorem formule_pow_aux (k : ℕ) :
    φl ∘ₗ (Λ' ^ (k + 1)) ∘ₗ φs = (1 - ∑ j ∈ range (m + 1 + 1), p j 0) * Λ ^ k *
      (1 - ∑ j ∈ range (m + 1 + 1), p j (m + 1 - j)) := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pow_succ, mul_apply_eq_comp,
    h.lambda'_φs_apply, h.lambda'_pow_φs_Λ_apply, h.φl_φs_apply, pow_succ', mul_apply_eq_comp,
    h.X.L_Λ_apply]
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.sum_apply]

/-- **Page 39, « Plus gén. »:** `φ_*Λ_Y^{k+1}φ^* = qΛ_X^kq`, `q = id - ∑_{0 ≤ i ≤ 2n} p^X_i`. -/
@[montpellier "16, 39"]
theorem formule_pow (k : ℕ) :
    φl ∘ₗ (Λ' ^ (k + 1)) ∘ₗ φs =
      (1 - sommeExtremites (m + 1) p) * Λ ^ k * (1 - sommeExtremites (m + 1) p) := by
  rcases k with _ | k
  · rw [zero_add, pow_one, pow_zero, mul_one, ← h.formule_cinq_section]
    refine LinearMap.ext fun x => ?_
    simp only [mul_apply_eq_comp, LinearMap.comp_apply]
    rw [h.φs_φl_apply, ← mul_apply_eq_comp Λ' L', ← mul_apply_eq_comp (Λ' * L') Λ',
      h.Y.Λ_L_Λ]
  · rw [h.formule_pow_aux]
    set B := ∑ j ∈ range (m + 1 + 1), p j 0 with hB
    set S' := ∑ j ∈ range (m + 1), p j (m + 1 - j) with hS'
    have hs : ∑ j ∈ range (m + 1 + 1), p j (m + 1 - j) = S' + p (m + 1) 0 := by
      rw [sum_range_succ (fun j => p j (m + 1 - j)) (m + 1), Nat.sub_self]
    have hE : sommeExtremites (m + 1) p = B + S' := rfl
    have hΛB : Λ * B = 0 := by
      rw [hB, mul_sum]
      exact sum_eq_zero fun j hj => h.X.dec.lambda_mul_bas h.X.grad h.X.degΛ h.X.L_mul h.X.Λ_mul
        (by have := mem_range.1 hj; omega)
    have hS'Λ : S' * Λ = 0 := by
      rw [hS', sum_mul]
      exact sum_eq_zero fun j hj => h.X.dec.haut_mul_lambda h.X.grad h.X.degΛ h.X.L_mul
        h.X.Λ_mul (by have := mem_range.1 hj; omega)
    have hΛP : Λ * p (m + 1) 0 = 0 :=
      h.X.dec.lambda_mul_bas h.X.grad h.X.degΛ h.X.L_mul h.X.Λ_mul le_rfl
    have e1 : (1 - sommeExtremites (m + 1) p) * Λ ^ (k + 1) = (1 - B) * Λ ^ (k + 1) := by
      rw [hE, pow_succ', sub_mul, add_mul, ← mul_assoc S', hS'Λ, zero_mul, add_zero, ← sub_mul]
    have e2 : Λ ^ (k + 1) * (1 - sommeExtremites (m + 1) p) =
        Λ ^ (k + 1) * (1 - ∑ j ∈ range (m + 1 + 1), p j (m + 1 - j)) := by
      rw [hE, hs, pow_succ, mul_sub, mul_sub, mul_add, mul_add, mul_assoc (Λ ^ k) Λ B,
        mul_assoc (Λ ^ k) Λ (p (m + 1) 0), hΛB, hΛP, mul_zero, zero_add, add_zero]
    rw [e1, mul_assoc, mul_assoc, e2]

/-- **Page 32, margin of `(5)`:** `Λ_XL_X + L_XΛ_X = T_X - p^X_n`, with
`T_X = id + φ_*Λ_Yφ^*` (`(6)`). -/
@[montpellier "16, 32"]
theorem formule_T : Λ * L + L * Λ = (1 + φl ∘ₗ Λ' ∘ₗ φs) - p (m + 1) 0 := by
  rw [h.formule_cinq_section, Grothendieck.Folder16.formule_cinq h.X.L_mul h.X.Λ_mul]
  abel

/-- **Page 32, `(7)`:** `L_X²Λ_X + 2L_XΛ_XL_X + Λ_XL_X² = L_XT_X + T_XL_X`. -/
@[montpellier "16, 32"]
theorem formule_sept_section :
    L ^ 2 * Λ + 2 * (L * Λ * L) + Λ * L ^ 2 =
      L * (1 + φl ∘ₗ Λ' ∘ₗ φs) + (1 + φl ∘ₗ Λ' ∘ₗ φs) * L :=
  formule_sept h.X.dec h.X.L_mul h.X.Λ_mul h.formule_cinq_section

/-- **Page 41 and page 45:** `(Λ_Xφ_*)L_Y + L_X(Λ_Xφ_*) = T_Xφ_*`, `T_X = φ_*Λ_Yφ^* + id_X`. -/
@[montpellier "16, 41, 45"]
theorem formule_page_41_section :
    (Λ ∘ₗ φl) ∘ₗ L' + L ∘ₗ (Λ ∘ₗ φl) = (φl ∘ₗ Λ' ∘ₗ φs + 1) ∘ₗ φl :=
  formule_page_41 h.X.L_mul h.X.Λ_mul h.formule_cinq_section (LinearMap.ext h.L_φl_apply)
    (LinearMap.ext fun y => h.bas_φl_apply le_rfl y)

/-- **Page 45, margin N.B.:** `(φ^*Λ_X)L_X + L_Y(φ^*Λ_X) = φ^*T_X`. -/
@[montpellier "16, 45"]
theorem formule_marge_page_45_section :
    (φs ∘ₗ Λ) ∘ₗ L + L' ∘ₗ (φs ∘ₗ Λ) = φs ∘ₗ (φl ∘ₗ Λ' ∘ₗ φs + 1) :=
  formule_marge_page_45 h.X.L_mul h.X.Λ_mul h.formule_cinq_section
    (LinearMap.ext h.φs_L_apply) (LinearMap.ext fun x => by
      have := h.φs_sommet_apply (j := m + 1) le_rfl x
      rwa [Nat.sub_self] at this)

/-- **Page 39:** `φ^*Λ_Xφ_* = id_Y - p_E`, `p_E` the projector onto `E` along `Im φ^*`
(`projE_spec`). -/
@[montpellier "16, 39"]
theorem formule_projE :
    φs ∘ₗ Λ ∘ₗ φl = 1 - projE Λ φs φl ∧ projE Λ φs φl * projE Λ φs φl = projE Λ φs φl ∧
    LinearMap.range (projE Λ φs φl) = LinearMap.ker φl ∧
    LinearMap.ker (projE Λ φs φl) = LinearMap.range φs :=
  ⟨(sub_sub_cancel _ _).symm, h.projE_spec.1, h.projE_spec.2.1, h.projE_spec.2.2.1⟩

theorem compose_apply (k : ℕ) (x : M) : Λ (φl ((Λ' ^ k) (φs (Λ x)))) = (Λ ^ (k + 1)) x := by
  rw [h.lambda'_pow_φs_Λ_apply, h.φl_φs_apply, h.X.Λ_L_apply, pow_succ', mul_apply_eq_comp,
    h.X.sommets_Λ_apply, sub_zero]

/-- **Page 45:** `H^{2n-i}(X) → Hⁱ(X)`, the inverse `Λ_X^{n-i}` of `L_X^{n-i}`, is the composite
`H^{2n-i}(X) → H^{2n-i-2}(Y) → Hⁱ(Y) → Hⁱ(X)` of `φ^*Λ_X`, `Λ_Y^{n-1-i}` and `Λ_Xφ_*`
(`0 ≤ i ≤ n - 1`). -/
@[montpellier "16, 45"]
theorem compose_page_45 {i : ℕ} (hi : i ≤ m) :
    (Λ ∘ₗ φl) ∘ₗ (Λ' ^ (m - i)) ∘ₗ (φs ∘ₗ Λ) ∘ₗ π (2 * ((m + 1 : ℕ) : ℤ) - i) =
      Λ ^ (m + 1 - i) * π (2 * ((m + 1 : ℕ) : ℤ) - i) := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, mul_apply_eq_comp]
  rw [h.compose_apply, show m - i + 1 = m + 1 - i by omega]

/-- **Page 39, the projectors, as issue 353 states them (A3).** For `j ≤ n - 1`,
`β ≤ n - 1 - j`: `φ_*p^Y_{j,β}φ^* = L_Xp^X_{j,β}`. Not the page's formula: there the left side,
`φ_*p^{i,j}_Yφ^*`, is set equal to `p^{i,j+1}_X`, with an insertion mark and « `L` ? » in the
margin; as written it equals `L_Xp^{i,j}_X`, which is this statement. -/
theorem section_projecteur {j β : ℕ} (hj : j ≤ m) (hβ : β ≤ m - j) :
    φl ∘ₗ p' j β ∘ₗ φs = L * p j β := LinearMap.ext fun x => by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h.p'_eq hj hβ, h.projSection_φs_apply hj hβ,
    h.φl_φs_apply, mul_apply_eq_comp]

/-- **A3, second formula:** `φ_*Λ_Yp^Y_{j,β}φ^* = p^X_{j,β}` for `β ≥ 1`. -/
theorem section_projecteur_lambda {j β : ℕ} (hj : j ≤ m) (hβ : β ≤ m - j) (hβ1 : 1 ≤ β) :
    φl ∘ₗ Λ' ∘ₗ p' j β ∘ₗ φs = p j β := LinearMap.ext fun x => by
  simp only [LinearMap.comp_apply]
  rw [h.p'_eq hj hβ, h.projSection_φs_apply hj hβ, h.lambda'_φs_apply,
    h.X.sommets_p_apply (by omega) (by omega), sub_zero, h.φl_φs_apply, h.X.L_Λ_apply,
    h.X.bases_p_apply (by omega) hβ1 (by omega), sub_zero]

/-- **The page's formula with `Λ_Y` inserted** (the insertion mark of page 39):
`φ_*p^Y_{j,β}Λ_Yφ^* = p^X_{j,β+1}` when `(j, β + 1)` is not a top, i.e. `j + β < n - 1` in the
page's indices `i + j`. -/
theorem section_projecteur_page {j β : ℕ} (hj : j ≤ m) (hβ : β + 1 ≤ m - j) :
    φl ∘ₗ p' j β ∘ₗ Λ' ∘ₗ φs = p j (β + 1) := LinearMap.ext fun x => by
  simp only [LinearMap.comp_apply]
  rw [h.lambda'_φs_apply, h.p'_eq hj (by omega), h.projSection_φs_apply hj (by omega),
    h.φl_φs_apply, h.X.L_p_apply (by omega) (by omega), h.X.L_Λ_apply, map_sub,
    h.X.p_bases_apply (by omega) (by omega) (by omega), sub_zero, map_sub,
    h.X.p_sommets_apply (by omega) (by omega), sub_zero]

/-- With `Λ_Y` inserted, at the top of a chain of `N` (`i + j = n - 1` in the page's indices) the
left side is `0`. -/
theorem section_projecteur_page_sommet {j : ℕ} (hj : j ≤ m) :
    φl ∘ₗ p' j (m - j) ∘ₗ Λ' ∘ₗ φs = 0 := LinearMap.ext fun x => by
  simp only [LinearMap.comp_apply]
  rw [h.lambda'_φs_apply, h.p'_eq hj le_rfl, h.projSection_φs_apply hj le_rfl,
    h.φl_φs_apply, h.X.L_p_apply (by omega) (by omega), h.X.L_Λ_apply, map_sub,
    h.X.p_bases_apply (by omega) (by omega) (by omega), sub_zero,
    show m - j + 1 = m + 1 - j by omega, map_sub, h.X.sommet_sommets_apply (by omega), sub_self,
    LinearMap.zero_apply]

theorem p'_milieu_apply (y : N) :
    (p' m 0 - projE Λ φs φl) y = φs (p m 0 (Λ (φl y))) := by
  rw [LinearMap.sub_apply, h.p'_eq le_rfl (Nat.zero_le _), projSection_apply,
    ite_eq_left ⟨rfl, rfl⟩, add_sub_cancel_right]

/-- **A3, `j = n - 1`:** `p^Y_{n-1,0} - p_E` is the projector onto `φ^*P^{n-1}(M)` that kills
`E`, and `φ_*(p^Y_{n-1,0} - p_E)φ^* = L_Xp^X_{n-1,0}`. -/
theorem projecteur_milieu :
    (p' m 0 - projE Λ φs φl) * (p' m 0 - projE Λ φs φl) = p' m 0 - projE Λ φs φl ∧
    (p' m 0 - projE Λ φs φl) * projE Λ φs φl = 0 ∧
    LinearMap.range (p' m 0 - projE Λ φs φl) = (primitif π (m + 1) L m).map φs ∧
    φl ∘ₗ (p' m 0 - projE Λ φs φl) ∘ₗ φs = L * p m 0 := by
  have hφ : ∀ x, (p' m 0 - projE Λ φs φl) (φs x) = φs (p m 0 x) := fun x => by
    rw [h.p'_milieu_apply, h.φl_φs_apply, h.X.Λ_L_apply, map_sub,
      h.X.p_sommets_apply (by omega) (by omega), sub_zero]
  refine ⟨LinearMap.ext fun y => ?_, LinearMap.ext fun y => ?_, ?_, LinearMap.ext fun x => ?_⟩
  · rw [mul_apply_eq_comp, h.p'_milieu_apply y, hφ, h.X.p_p_apply (by omega) (Nat.zero_le _)]
  · rw [mul_apply_eq_comp, h.p'_milieu_apply, h.φl_projE_apply, map_zero, map_zero, map_zero,
      LinearMap.zero_apply]
  · rw [← h.X.range_p_zero (by omega)]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨p m 0 (Λ (φl z)), ⟨_, rfl⟩, (h.p'_milieu_apply z).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨φs x, by rw [hφ]⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ, h.φl_φs_apply, mul_apply_eq_comp]

theorem range_projSection {j β : ℕ} (hj : j ≤ m) (hβ : β ≤ m - j) (hne : ¬ (j = m ∧ β = 0)) :
    LinearMap.range (projSection m Λ p φs φl j β) = (LinearMap.range (p j β)).map φs := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨p j β (Λ (φl z)), ⟨_, rfl⟩, by rw [projSection_apply, ite_eq_right hne, add_zero]⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨φs x, h.projSection_φs_apply hj hβ x⟩

/-- **Pages 33–35 (A1 (d) of issue 353): the primitive parts of `N`.** `P^j(N) = φ^*P^j(M)` for
`j ≤ n - 2`; `P^{n-1}(N) = φ^*P^{n-1}(M) ⊕ E`; for `j ≤ n - 1`, `β ≤ n - 1 - j`, `φ^*` maps
`L_X^βP^j(M)` isomorphically onto `L_Y^βφ^*P^j(M)`, and `φ_*` maps that isomorphically onto
`L_X^{β+1}P^j(M)`. Page 33 states the first two (`Pⁱ(X) ≃ Pⁱ(Y)`, `P^{n-1}(X) ↪ P^{n-1}(Y)`),
page 35 the decomposition (b) of `H*(Y)` and `φ_*` acting as `L_X`. -/
@[montpellier "16, 33–35"]
theorem primitifs_section :
    (∀ j, j + 1 ≤ m → primitif π' m L' j = (primitif π (m + 1) L j).map φs) ∧
    primitif π' m L' m = (primitif π (m + 1) L m).map φs ⊔ LinearMap.ker φl ∧
    Disjoint ((primitif π (m + 1) L m).map φs) (LinearMap.ker φl) ∧
    ∀ j β, j ≤ m → β ≤ m - j →
      Set.InjOn φs ((primitif π (m + 1) L j).map (L ^ β)) ∧
      ((primitif π (m + 1) L j).map (L ^ β)).map φs =
        ((primitif π (m + 1) L j).map φs).map (L' ^ β) ∧
      Set.InjOn φl (((primitif π (m + 1) L j).map (L ^ β)).map φs) ∧
      (((primitif π (m + 1) L j).map (L ^ β)).map φs).map φl =
        (primitif π (m + 1) L j).map (L ^ (β + 1)) := by
  refine ⟨fun j hj => ?_, ?_, ?_, fun j β hj hβ => ?_⟩
  · rw [← h.Y.range_p_zero (by omega), h.p'_eq (by omega) (Nat.zero_le _),
      h.range_projSection (by omega) (Nat.zero_le _) (fun e => by omega),
      h.X.range_p_zero (by omega)]
  · rw [← h.Y.range_p_zero le_rfl, h.p'_eq le_rfl (Nat.zero_le _), ← h.X.range_p_zero (by omega)]
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨y, rfl⟩
      rw [projSection_apply, ite_eq_left ⟨rfl, rfl⟩]
      exact Submodule.add_mem_sup ⟨p m 0 (Λ (φl y)), ⟨Λ (φl y), rfl⟩, rfl⟩
        (LinearMap.mem_ker.2 (h.φl_projE_apply y))
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨φs x, h.projSection_φs_apply le_rfl (Nat.zero_le _) x⟩
    · intro e he
      refine ⟨e, ?_⟩
      rw [projSection_apply, LinearMap.mem_ker.1 he, map_zero, map_zero, map_zero, zero_add,
        ite_eq_left ⟨rfl, rfl⟩, projE_apply, LinearMap.mem_ker.1 he, map_zero, map_zero, sub_zero]
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x, hx, rfl⟩ hk
    obtain ⟨x', rfl⟩ := hx.1
    have hL : L (π m x') = 0 := by rw [← h.φl_φs_apply]; exact LinearMap.mem_ker.1 hk
    rw [h.X.eq_zero_of_L (by omega) (h.X.proj_proj_apply m x') hL, map_zero]
  · have hQ : (primitif π (m + 1) L j).map (L ^ β) = LinearMap.range (p j β) :=
      (h.X.range_p (by omega) (by omega)).symm
    have hinj := h.X.L_injOn_p (j := j) (β := β) (by omega) (by omega)
    have hc : L' ∘ₗ φs = φs ∘ₗ L := LinearMap.ext fun x => (h.φs_L_apply x).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hQ]
      intro x1 hx1 x2 hx2 heq
      exact hinj hx1 hx2 (by rw [← h.φl_φs_apply, heq, h.φl_φs_apply])
    · rw [← Submodule.map_comp, ← Submodule.map_comp,
        (Module.End.commute_pow_left_of_commute hc β).symm]
    · rw [hQ]
      rintro _ ⟨x1, hx1, rfl⟩ _ ⟨x2, hx2, rfl⟩ heq
      rw [h.φl_φs_apply, h.φl_φs_apply] at heq
      rw [hinj hx1 hx2 heq]
    · rw [← Submodule.map_comp, ← Submodule.map_comp, h.φl_φs, pow_succ', Module.End.mul_eq_comp]

end SectionHyperplane

end Section

end Grothendieck.Folder16.Lefschetz
