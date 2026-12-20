/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder93Connections
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Derivation
import Grothendieck.Attr

/-!
# Folder 93: exponents at a logarithmic pole, and the `p`-curvature of an extension

Two complements to the `p`-curvature of `Folder93.lean` and `Folder93Connections.lean`.

## What pages 191–197 say (read on the transcription, 19 December 2026)

Pages 191–192 treat invertible modules with integrable stratification: in characteristic `0` a
connection on `𝒪_X` is a closed form `ω`, it is trivial iff `ω` is a logarithmic differential, and
integrable iff some `nω` is one. Page 193 asks the `p`-curvature question; page 194 splits its
rank-one case into a) (torsion in `Pic`) and b): if the `ω_s` are locally logarithmic
differentials for almost all `s` of characteristic `p > 0`, is a multiple of `ω_η` a logarithmic
differential? The margin of b) reads this through Cartier, `C̃ω_s = ω_s`. Pages 195–197 are about
**group schemes**, not extensions of connections: a section `ω` of a group scheme `E` whose
reductions lie in subgroups of a given kind (unipotent rank zero, affine, unipotent; Chevalley),
the universal vector extension of the dual abelian scheme (question c), question d), and e) on
lifting through Verschiebung. « Fin 1ère partie » closes page 197.

Question d) in the semi-abelian case (an extension `E` of an abelian scheme by a torus over `S`
integral, of finite type and dominant over `Spec ℤ`; if `ω(s)` lies in a connected subgroup proper
over `k(s)` for almost all closed `s`, does a positive multiple of `ω(η)` lie in an abelian
subvariety?) is answered yes in hexagon:2612.04460v2 (Theorem 1, AI-produced, checked by no
person), through a density theorem for the orders of `ω(s)` modulo the largest abelian subvariety
of `E_s`. Its Corollaries 5 and 6 extend this to smooth commutative `E` with connected fibres and
generic abelian quotient of dimension at most one. None of this is formalised here.

## Exponents (the model case of question b) of page 194, and its higher-rank complement)

For `ω = a dx/x` the connection `d + ω`, written along `D = x d/dx`, is `D + a`. In characteristic
`p`, `Dᵖ = D` (`xDx_iterate_p` on `𝔽_p[x]`), so the `p`-curvature is `ψ = ∇ᵖ - ∇` (`∇_{Dᵖ} = ∇_D`).

* `logPCurv_scalar_iff` (page 194, b), case `ω = a dx/x`): `ψ = 0` iff the residue `a` lies in
  `𝔽_p`, which is when `ω = d(xᵃ)/xᵃ` is locally logarithmic;
* `pow_eq_self_iff`: in a domain of characteristic `p`, `λᵖ = λ` iff `λ` lies in the prime field.

The edition's complement, not on the pages (Katz, *Nilpotent connections*, 13.0): for
`∇ = D + Γ` with `Γ` a matrix of constants,

* `curvMat_const`, `logPCurv_apply`, `logPCurv_eq_zero_iff`: `ψ = Γᵖ - Γ`;
* `eigenvalue_mem_primeField`: if `ψ` is nilpotent, every eigenvalue of `Γ` lies in `𝔽_p`.

Not formalised: the passage from « `a ∈ 𝔽_p` for almost all `p` » to « `a ∈ ℚ` », which would
answer b) in this model case and needs reduction modulo almost all `p`.

## Extensions (the edition's complement, not on the pages)

Pages 195–197 do not treat extensions of connections. The nearest point is page 193's remark that
the question can be asked for torsors under any group scheme `G`; a torsor under `𝐆_a` with
connection is an extension of `𝒪` by `𝒪`. For `∇ = D + Γ` on `A²` with `Γ = [[α, f], [0, β]]`,
the line `A × 0` is stable, with the connection `D + α`, and the quotient carries `D + β`:

* `curvMat_triangular`, `curvMat_triangular_char`: `ψ` is upper triangular, with diagonal the
  rank-one `p`-curvatures `αᵖ + D^{p-1} α` of the sub-object and `βᵖ + D^{p-1} β` of the quotient;
* `pCurv_of_extension_eq_zero`: so `ψ = 0` forces both to vanish. The converse fails:
  `Folder93.lean`, `curvMat_unipotent_char` and `not_horizontal_unipotent_X_pow`.

On an arbitrary module, for a subgroup `S` stable under `∇` and `∇'` (a sub-object when it is an
`A`-submodule):

* `pCurv_mem`, `pCurv_restrict`, `pCurv_mapQ`: `ψ` preserves `S`, and induces on `S` and on
  `M ⧸ S` the `p`-curvatures of the induced connections.

## References

* A. Grothendieck, Folder 93
* N. Katz, « Nilpotent connections and the monodromy theorem », Publ. IHÉS 39 (1970), 13.0
* hexagon:2612.04460v2, *Reduction detects containment up to a multiple in an abelian subvariety
  of a semiabelian variety*, by Gemini 4 Neon and GPT-6.3 Astra, coordinated by F. Alderliefste
  (AI-produced, checked by no person), Theorem 1 and Corollaries 5–6 (question d)
-/

@[expose] public section

namespace Grothendieck.Folder93.Exponents

open Finset Polynomial PCurvature

section PrimeField

variable {A : Type*} [CommRing A] [IsDomain A] (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- **In a domain of characteristic `p`, `λᵖ = λ` iff `λ ∈ 𝔽_p`**: the `p` elements of the prime
field are roots of `Xᵖ - X`, which has degree `p`. -/
theorem pow_eq_self_iff (a : A) :
    a ^ p = a ↔ a ∈ Set.range (ZMod.castHom (dvd_refl p) A) := by
  classical
  refine ⟨fun ha => ?_, ?_⟩
  · by_contra hne
    let φ := ZMod.castHom (dvd_refl p) A
    have hφ : Function.Injective φ := φ.injective
    have hp1 : 1 < p := hp.out.one_lt
    have hdeg : (X ^ p - X : A[X]).natDegree = p := by
      rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp1]
    have hne0 : (X ^ p - X : A[X]) ≠ 0 := fun h => by
      rw [h, natDegree_zero] at hdeg; exact hp.out.ne_zero hdeg.symm
    have hroot : ∀ b : A, b ^ p = b → b ∈ (X ^ p - X : A[X]).roots.toFinset := fun b hb => by
      simp [mem_roots hne0, hb]
    have hsub : insert a (univ.image φ) ⊆ (X ^ p - X : A[X]).roots.toFinset := by
      refine Finset.insert_subset (hroot a ha) fun b hb => ?_
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb
      exact hroot _ (by rw [← map_pow, ZMod.pow_card])
    have hcard := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))
    rw [hdeg, Finset.card_insert_of_notMem (fun h => hne (by
      obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h; exact ⟨c, hc⟩)),
      Finset.card_image_of_injective _ hφ, Finset.card_univ, ZMod.card] at hcard
    omega
  · rintro ⟨c, rfl⟩
    rw [← map_pow, ZMod.pow_card]

end PrimeField

section Constant

variable {A : Type*} [CommRing A] (D : Derivation ℤ A A) {n : ℕ}

/-- The powers of a matrix of constants are constants. -/
theorem map_D_pow (Γ : Matrix (Fin n) (Fin n) A) (hΓ : ∀ i j, D (Γ i j) = 0) (k : ℕ) :
    (Γ ^ k).map D = 0 := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih =>
    have h' : ∀ l j, D ((Γ ^ k) l j) = 0 := fun l j => congrFun (congrFun ih l) j
    ext i j
    simp [pow_succ', Matrix.mul_apply, map_sum, Derivation.leibniz, hΓ, h']

/-- **For a matrix of constants, `Γ_k = Γᵏ`.** -/
theorem curvMat_const (Γ : Matrix (Fin n) (Fin n) A) (hΓ : ∀ i j, D (Γ i j) = 0) (k : ℕ) :
    curvMat D Γ k = Γ ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [curvMat, ih, map_D_pow D Γ hΓ, zero_add, pow_succ']

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- **The `p`-curvature at a logarithmic pole.** If `Dᵖ = D` (as `x d/dx` in characteristic `p`)
and `Γ` is constant, `ψ = ∇ᵖ - ∇_{Dᵖ} = ∇ᵖ - ∇` is the matrix `Γᵖ - Γ`. -/
theorem logPCurv_apply (hD : ∀ y, D^[p] y = D y) (Γ : Matrix (Fin n) (Fin n) A)
    (hΓ : ∀ i j, D (Γ i j) = 0) (v : Fin n → A) :
    (nabla D Γ ^ p) v - nabla D Γ v = (Γ ^ p - Γ).mulVec v := by
  have h := pCurvature_apply D p Γ v
  rw [curvMat_const D Γ hΓ p, pCurvature, LinearMap.sub_apply, nabla_zero_pow] at h
  funext i
  have hi := congrFun h i
  simp only [Pi.sub_apply, hD] at hi
  have hn : nabla D Γ v i = D (v i) + Γ.mulVec v i := rfl
  rw [Pi.sub_apply, hn, Matrix.sub_mulVec, Pi.sub_apply]
  linear_combination hi

/-- `ψ = 0` iff `Γᵖ = Γ`. -/
theorem logPCurv_eq_zero_iff (hD : ∀ y, D^[p] y = D y) (Γ : Matrix (Fin n) (Fin n) A)
    (hΓ : ∀ i j, D (Γ i j) = 0) :
    (∀ v, (nabla D Γ ^ p) v = nabla D Γ v) ↔ Γ ^ p = Γ := by
  refine ⟨fun h => ?_, fun h v => ?_⟩
  · rw [← sub_eq_zero]
    ext i j
    have := congrFun (logPCurv_apply D p hD Γ hΓ (Pi.single j 1)) i
    rw [h, sub_self, Matrix.mulVec_single_one] at this
    simpa using this.symm
  · rw [← sub_eq_zero, logPCurv_apply D p hD Γ hΓ, h, sub_self, Matrix.zero_mulVec]

omit [CharP A p] hp in
lemma pow_mulVec_eigen (Γ : Matrix (Fin n) (Fin n) A) (l : A) (v : Fin n → A)
    (hv : Γ.mulVec v = l • v) (k : ℕ) : (Γ ^ k).mulVec v = l ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul]
    congr 1; ring

/-- **Rational exponents in characteristic `p`.** If `ψ = Γᵖ - Γ` is nilpotent, every eigenvalue of
the residue `Γ` lies in the prime field. -/
theorem eigenvalue_mem_primeField [IsDomain A] (Γ : Matrix (Fin n) (Fin n) A) (m : ℕ)
    (hψ : (Γ ^ p - Γ) ^ m = 0) (l : A) (v : Fin n → A) (hv0 : v ≠ 0)
    (hv : Γ.mulVec v = l • v) : l ∈ Set.range (ZMod.castHom (dvd_refl p) A) := by
  have h1 : (Γ ^ p - Γ).mulVec v = (l ^ p - l) • v := by
    rw [Matrix.sub_mulVec, pow_mulVec_eigen Γ l v hv, hv, sub_smul]
  have hm : ((Γ ^ p - Γ) ^ m).mulVec v = (l ^ p - l) ^ m • v :=
    pow_mulVec_eigen _ _ v h1 m
  rw [hψ, Matrix.zero_mulVec] at hm
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  have := congrFun hm i
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
  have h0 : (l ^ p - l) ^ m = 0 := (mul_eq_zero.1 this.symm).resolve_right hi
  exact (pow_eq_self_iff p l).1 (sub_eq_zero.1 (IsNilpotent.eq_zero ⟨m, h0⟩))

/-- **Rank one (page 194, question b), case `ω = a dx/x`).** For `∇ = x d/dx + a` with `a`
constant, `ψ = 0` iff the residue `a` lies in `𝔽_p`. -/
@[montpellier "93, 194"]
theorem logPCurv_scalar_iff [IsDomain A] (hD : ∀ y, D^[p] y = D y) (a : A) (ha : D a = 0) :
    (∀ v, (nabla D (Matrix.diagonal fun _ : Fin 1 => a) ^ p) v =
      nabla D (Matrix.diagonal fun _ : Fin 1 => a) v) ↔
      a ∈ Set.range (ZMod.castHom (dvd_refl p) A) := by
  rw [logPCurv_eq_zero_iff D p hD _ (fun i j => by by_cases h : i = j <;> simp [h, ha]),
    Matrix.diagonal_pow, Matrix.diagonal_eq_diagonal_iff, ← pow_eq_self_iff p a]
  exact ⟨fun h => h 0, fun h _ => by simpa using h⟩

end Constant

section Euler

variable (p : ℕ) [hp : Fact p.Prime]

/-- The Euler derivation `x d/dx` on `𝔽_p[x]`. -/
noncomputable def xDx : Derivation ℤ (ZMod p)[X] (ZMod p)[X] :=
  ((X : (ZMod p)[X]) • derivative').restrictScalars ℤ

theorem coeff_xDx (f : (ZMod p)[X]) (k : ℕ) : (xDx p f).coeff k = k * f.coeff k := by
  simp only [xDx, Derivation.coe_restrictScalars, FunLike.coe_smul, Pi.smul_apply,
    derivative'_apply, smul_eq_mul]
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem coeff_xDx_iterate (f : (ZMod p)[X]) (j k : ℕ) :
    ((xDx p)^[j] f).coeff k = (k : ZMod p) ^ j * f.coeff k := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', coeff_xDx, ih, pow_succ]; ring

/-- **`(x d/dx)ᵖ = x d/dx` on `𝔽_p[x]`**: it multiplies `xᵏ` by `k`, and `kᵖ = k` in `𝔽_p`. -/
theorem xDx_iterate_p (f : (ZMod p)[X]) : (xDx p)^[p] f = xDx p f := by
  ext k
  rw [coeff_xDx_iterate, coeff_xDx, ZMod.pow_card]

end Euler

section Extension

variable {A : Type*} [CommRing A] (D : Derivation ℤ A A)

local notation "μ" => LinearMap.mulLeft ℤ

/-- **`ψ` of an extension is triangular.** For `Γ = [[α, f], [0, β]]`, `Γ_k` is upper triangular,
with diagonal the iterates of the rank-one connections `D + α` and `D + β`. -/
theorem curvMat_triangular (α β f : A) (k : ℕ) :
    curvMat D !![α, f; 0, β] k 1 0 = 0 ∧
      curvMat D !![α, f; 0, β] k 0 0 = (((D : Module.End ℤ A) + μ α) ^ k) 1 ∧
      curvMat D !![α, f; 0, β] k 1 1 = (((D : Module.End ℤ A) + μ β) ^ k) 1 := by
  induction k with
  | zero => simp [curvMat]
  | succ k ih =>
    obtain ⟨h10, h00, h11⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [curvMat, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h10, h00,
        h11, pow_succ', mul_apply_eq_comp]

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- **`ψ` of an extension, at `p`**: upper triangular, with diagonal the rank-one
`p`-curvatures `αᵖ + D^{p-1} α` (the sub-object) and `βᵖ + D^{p-1} β` (the quotient). -/
theorem curvMat_triangular_char (α β f : A) :
    curvMat D !![α, f; 0, β] p 1 0 = 0 ∧
      curvMat D !![α, f; 0, β] p 0 0 = α ^ p + D^[p - 1] α ∧
      curvMat D !![α, f; 0, β] p 1 1 = β ^ p + D^[p - 1] β := by
  obtain ⟨h10, h00, h11⟩ := curvMat_triangular D α β f p
  refine ⟨h10, ?_, ?_⟩
  · rw [h00]; simp [jacobson, pow_apply_eq_iterate, iterate_one]
  · rw [h11]; simp [jacobson, pow_apply_eq_iterate, iterate_one]

/-- If an extension has `ψ = 0`, so have its sub-object and its quotient. -/
theorem pCurv_of_extension_eq_zero (α β f : A) (h : curvMat D !![α, f; 0, β] p = 0) :
    α ^ p + D^[p - 1] α = 0 ∧ β ^ p + D^[p - 1] β = 0 := by
  obtain ⟨-, h00, h11⟩ := curvMat_triangular_char D p α β f
  rw [h] at h00 h11
  exact ⟨h00.symm, h11.symm⟩

end Extension

section Module

open Grothendieck.Folder93.Connection

variable {M : Type*} [AddCommGroup M] (p : ℕ)
  {N N' : Module.End ℤ M} (S : Submodule ℤ M) (hN : ∀ x ∈ S, N x ∈ S) (hN' : ∀ x ∈ S, N' x ∈ S)

include hN hN' in
/-- `ψ` preserves a sub-object stable under `∇` and `∇'`. -/
theorem pCurv_mem {x : M} (hx : x ∈ S) : pCurv p N N' x ∈ S := by
  have hpow : ∀ k : ℕ, ∀ y ∈ S, (N ^ k) y ∈ S := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun y hy => by rw [pow_succ', mul_apply_eq_comp]; exact hN _ (ih y hy)
  exact S.sub_mem (hpow p x hx) (hN' x hx)

include hN hN' in
/-- On a stable sub-object, `ψ` restricts to the `p`-curvature of the induced connections. -/
theorem pCurv_restrict (x : S) :
    (pCurv p N N').restrict (fun _ hy => pCurv_mem p S hN hN' hy) x =
      pCurv p (N.restrict hN) (N'.restrict hN') x := by
  have hk : ∀ (k : ℕ) (y : S), (((N.restrict hN) ^ k) y : M) = (N ^ k) y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
      rfl
  ext
  change (N ^ p) x - N' x = ((((N.restrict hN) ^ p) x - (N'.restrict hN') x : S) : M)
  rw [Submodule.coe_sub, hk]
  rfl

include hN hN' in
/-- On the quotient by a stable sub-object, `ψ` induces the `p`-curvature of the induced
connections. -/
theorem pCurv_mapQ :
    S.mapQ S (pCurv p N N') (fun _ hx => pCurv_mem p S hN hN' hx) =
      pCurv p (S.mapQ S N hN) (S.mapQ S N' hN') := by
  unfold pCurv
  rw [← Submodule.mapQ_pow S hN p]
  ext x
  change (Submodule.Quotient.mk ((N ^ p - N') x) : M ⧸ S) =
    Submodule.Quotient.mk ((N ^ p) x) - Submodule.Quotient.mk (N' x)
  rw [LinearMap.sub_apply, Submodule.Quotient.mk_sub]

end Module

end Grothendieck.Folder93.Exponents
