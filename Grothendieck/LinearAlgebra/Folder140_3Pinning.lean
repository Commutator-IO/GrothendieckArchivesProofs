/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-3, pages 331–340: the « théorème d'épinglage modulaire »

A « triplet modulaire » of an Azumaya algebra `M` of rank `4` is a triple `(ρ, σ, ε₀)` with `−σ⁻¹ρ
= ε₀`, (52), `(ρ + σ)² = ρ + σ`, (53), `ε₀ = 1 + N₀` unipotent and regular, (54), `ε₀` and `ε₁ =
ρε₀ρ⁻¹` nowhere proportional, (55), and one of four conditions (56), among which `σ² + 1 = 0` and
`ρ² − ρ + 1 = 0`. The theorem of page 334 says that `φ ↦ (φ(ρ₀), φ(σ₀), φ(ε₀))` is a bijection from
the isomorphisms `M₂ ≃ M` to these triples, with `ρ₀ = (0 1; −1 1)`, `σ₀ = (0 −1; 1 0)`.

Page 336 asks whether the three relations (64), `σ² + 1 = ρ² − ρ + 1 = 0` and `(ρ + σ)² = ρ + σ`,
imply the others. Page 339 admits it for (68), after a computation that suggests it, and deduces
(55). The answer is yes, over any commutative ring `R`:

* `homEquiv`: for every `R`-algebra `A`, the morphisms `M₂(R) → A` are the pairs `(ρ, σ)` of `A`
  that satisfy (64);
* `isoEquiv`: if `A` is a free `R`-module of rank `4`, the isomorphisms `M₂(R) ≃ A` are these
  pairs;
* `traces_of_64`: in `M₂(R)`, (64) implies the values of the traces and the determinants, and `Tr
  σρ = 2`, (69); `independent_of_64`: (55), in any algebra;
* `tfae_56`: the four conditions (56) are equivalent, given (52), (53), (54);
* `relation53_of_75`: page 340, where the remark (75) is only presumed: over a field, `σ² + 1 = 0`,
  `ρ² − ρ + 1 = 0` and `ε₀` unipotent and regular imply (53).

For the lower line of (58), the triples of `PG` and the isomorphisms of `PGL(2)`:

* `exists_lift`: over a ring, a triple of the image of `GL(2, R)` in `PG` lifts to a triple of `G`;
* `mem_center_of_commute`: (59), `T_ρ ∩ T_σ = 𝔾_m`;
* `mem_center_iff`: (60), `N'_ρ ∩ N'_σ = 𝔾_m`, holds on the points over `R` if and only if there is
  no `c ≠ 0` in `R` with `c² = 2c = 0`: it holds over a reduced ring, or if `2` is not a zero
  divisor, but not over `ℤ/4` (`not_center_zmod_four`). So (60), and with it the injectivity of the
  lower arrow of (58), need such a hypothesis on the base; the upper arrow needs none.

The isomorphisms `Isom(GL(2), G)` of the page are read as the isomorphisms of algebras.

Not formalised: the forms over a base scheme (the statements above are over an affine base, for an
`M` that is free as a module, and the page's statement is local on the base); the question of page
335 on the generators of `PGL(2)` as a sheaf for the topology fppf.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 331–340; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3.Pinning

open Matrix
open scoped TensorProduct

variable {R : Type*} [CommRing R]

section Algebra

variable {A : Type*} [Ring A] [Algebra R A]

/-- Page 336: the relations (64). -/
@[montpellier "140-3, 336"]
structure Rel64 (r s : A) : Prop where
  /-- `σ² + 1 = 0` -/
  s_sq : s * s + 1 = 0
  /-- `ρ² − ρ + 1 = 0` -/
  r_sq : r * r - r + 1 = 0
  /-- `(ρ + σ)² = ρ + σ` -/
  idem : (r + s) * (r + s) = r + s

namespace Rel64

variable {r s : A} (h : Rel64 r s)
include h

lemma ss : s * s = -1 := eq_neg_of_add_eq_zero_left h.s_sq

/-- `Nσ + σN = σ`, `N = ρ + σ`: the relation from which everything follows. -/
lemma add_eq : (r + s) * s + s * (r + s) = s := by
  have h1 : r * r = r - 1 := by rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h.r_sq]; abel
  have h2 := h.idem
  have h3 := h.ss
  rw [add_mul, mul_add, mul_add, h1, h3] at h2
  have h4 : r * s + s * r = s + 2 := by
    calc r * s + s * r = (r - 1 + r * s + (s * r + -1)) - r + 2 := by
          rw [← one_add_one_eq_two]; abel
      _ = _ := by rw [h2]; abel
  rw [add_mul, mul_add, h3]
  calc r * s + -1 + (s * r + -1) = (r * s + s * r) - 2 := by rw [← one_add_one_eq_two]; abel
    _ = s := by rw [h4]; abel

lemma sN : s * (r + s) = (1 - (r + s)) * s := by
  rw [sub_mul, one_mul, eq_sub_iff_add_eq, add_comm, h.add_eq]

lemma NsN : (r + s) * s * (r + s) = 0 := by
  rw [mul_assoc, h.sN, ← mul_assoc, mul_sub, mul_one, h.idem, sub_self, zero_mul]

lemma sNs : s * (r + s) * s = (r + s) - 1 := by
  rw [h.sN, mul_assoc, h.ss, mul_neg, mul_one, neg_sub]

end Rel64

/-- The linear map `M₂(R) → A` that sends `(0 0; 0 1)` to `N = ρ + σ` and `σ₀` to `σ`. -/
def pinLin (r s : A) : Matrix (Fin 2) (Fin 2) R →ₗ[R] A where
  toFun M := M 0 0 • (1 - (r + s)) - M 0 1 • (s * (r + s)) + M 1 0 • ((r + s) * s) +
    M 1 1 • (r + s)
  map_add' M N := by
    simp only [Matrix.add_apply]
    module
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

/-- The morphism of algebras `M₂(R) → A` attached to a pair that satisfies (64). -/
@[montpellier "140-3, 334"]
def pinHom {r s : A} (h : Rel64 r s) : Matrix (Fin 2) (Fin 2) R →ₐ[R] A :=
  AlgHom.ofLinearMap (pinLin r s) (by simp [pinLin]) (by
    intro M N
    have h1 := h.idem
    have h2 := h.NsN
    have h3 := h.sNs
    have h4 := h.ss
    generalize hP : r + s = P at h1 h2 h3
    have e1 : P * (s * P) = 0 := by rw [← mul_assoc, h2]
    have e2 : s * P * (P * s) = P - 1 := by
      rw [mul_assoc, ← mul_assoc P, h1, ← mul_assoc, h3]
    have e3 : P * s * (s * P) = -P := by
      rw [mul_assoc, ← mul_assoc s, h4, neg_mul, one_mul, mul_neg, h1]
    have e4 : s * P * (s * P) = 0 := by rw [mul_assoc, e1, mul_zero]
    have e5 : P * s * (P * s) = 0 := by rw [← mul_assoc, h2, zero_mul]
    have e6 : P * (P * s) = P * s := by rw [← mul_assoc, h1]
    have e7 : s * P * P = s * P := by rw [mul_assoc, h1]
    simp only [pinLin, LinearMap.coe_mk, AddHom.coe_mk, hP, Matrix.mul_apply, Fin.sum_univ_two,
      add_mul, mul_add, sub_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, h1, h2, e1, e2, e3,
      e4, e5, e6, e7]
    module)

lemma pinHom_apply {r s : A} (h : Rel64 r s) (M : Matrix (Fin 2) (Fin 2) R) :
    pinHom h M = M 0 0 • (1 - (r + s)) - M 0 1 • (s * (r + s)) + M 1 0 • ((r + s) * s) +
      M 1 1 • (r + s) := rfl

variable (R) in
/-- `ρ₀ = (0 1; −1 1)`. -/
@[montpellier "140-3, 333"]
def r0 : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 1]

variable (R) in
/-- `σ₀ = (0 −1; 1 0)`. -/
@[montpellier "140-3, 333"]
def s0 : Matrix (Fin 2) (Fin 2) R := !![0, -1; 1, 0]

lemma rel64_std : Rel64 (r0 R) (s0 R) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [r0, s0, Matrix.mul_apply, Fin.sum_univ_two]

lemma pinHom_s0 {r s : A} (h : Rel64 r s) : pinHom h (s0 R) = s := by
  have h1 := h.add_eq
  rw [pinHom_apply]
  simp only [s0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_smul, neg_smul, one_smul, zero_sub, neg_neg, add_zero]
  rw [add_comm]
  exact h1

lemma pinHom_r0 {r s : A} (h : Rel64 r s) : pinHom h (r0 R) = r := by
  have h1 : pinHom h (r0 R + s0 R) = r + s := by
    rw [pinHom_apply]
    simp [s0, r0]
  rw [map_add, pinHom_s0] at h1
  exact add_right_cancel h1

lemma Rel64.map {B : Type*} [Ring B] [Algebra R B] {r s : A} (h : Rel64 r s) (f : A →ₐ[R] B) :
    Rel64 (f r) (f s) where
  s_sq := by rw [← map_mul, ← map_one f, ← map_add, h.s_sq, map_zero]
  r_sq := by rw [← map_mul, ← map_sub, ← map_one f, ← map_add, h.r_sq, map_zero]
  idem := by rw [← map_add, ← map_mul, h.idem]

variable (R A) in
/-- **Page 334**, « théorème d'épinglage », and the question of page 336: for any `R`-algebra `A`,
`φ ↦ (φ(ρ₀), φ(σ₀))` is a bijection from the morphisms of algebras `M₂(R) → A` to the pairs that
satisfy the three relations (64). -/
@[montpellier "140-3, 334", montpellier "140-3, 336"]
def homEquiv : (Matrix (Fin 2) (Fin 2) R →ₐ[R] A) ≃ {p : A × A // Rel64 p.1 p.2} where
  toFun f := ⟨(f (r0 R), f (s0 R)), rel64_std.map f⟩
  invFun p := pinHom p.property
  left_inv f := by
    ext M
    change pinHom (rel64_std.map f) M = f M
    rw [pinHom_apply]
    simp only [← map_add, ← map_mul, ← map_one f, ← map_sub, ← map_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [r0, s0]
  right_inv p := Subtype.ext (Prod.ext (pinHom_r0 p.property) (pinHom_s0 p.property))

/-- A morphism from `M₂(R)` to an `R`-algebra that is free of rank `4` as a module is bijective. -/
theorem bijective_of_finrank [Nontrivial R] [Module.Free R A] [Module.Finite R A]
    (hA : Module.finrank R A = 4) (f : Matrix (Fin 2) (Fin 2) R →ₐ[R] A) :
    Function.Bijective f := by
  have hr : Module.finrank R A = Module.finrank R (Matrix (Fin 2) (Fin 2) R) := by
    rw [hA, Module.finrank_matrix]
    simp
  let e : A ≃ₗ[R] Matrix (Fin 2) (Fin 2) R := LinearEquiv.ofFinrankEq _ _ hr
  let g : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R := e.toLinearMap ∘ₗ f.toLinearMap
  suffices hg : IsUnit (LinearMap.det g) by
    have h1 : Function.Bijective g :=
      (Module.End.isUnit_iff g).1 ((LinearMap.isUnit_iff_isUnit_det g).2 hg)
    have h2 : (f : _ → A) = e.symm ∘ g := by
      funext M
      exact (e.symm_apply_apply _).symm
    rw [h2]
    exact e.symm.bijective.comp h1
  by_contra hg
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hg
  let k := R ⧸ m
  let _ : Field k := Ideal.Quotient.field m
  let fk : k ⊗[R] Matrix (Fin 2) (Fin 2) R →ₐ[k] k ⊗[R] A :=
    Algebra.TensorProduct.map (AlgHom.id k k) f
  have hnt : Nontrivial (k ⊗[R] A) := by
    apply Module.nontrivial_of_finrank_pos (R := k)
    rw [Module.finrank_baseChange, hA]
    exact Nat.succ_pos 3
  have hfk : Function.Injective fk := by
    let q := matrixEquivTensor (Fin 2) R k
    have h3 : Function.Injective (fk.toRingHom.comp q.toRingEquiv.toRingHom) :=
      RingHom.injective _
    intro x y hxy
    have h4 := @h3 (q.symm x) (q.symm y) (by
      change fk (q (q.symm x)) = fk (q (q.symm y))
      rw [q.apply_symm_apply, q.apply_symm_apply, hxy])
    exact q.symm.injective h4
  have hgk : g.baseChange k = (e.baseChange R k A _).toLinearMap ∘ₗ fk.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a M
    rfl
  have h5 : Function.Injective (g.baseChange k) := by
    rw [hgk]
    exact (e.baseChange R k A _).injective.comp hfk
  have h6 : IsUnit (LinearMap.det (g.baseChange k)) :=
    (LinearMap.isUnit_iff_isUnit_det _).1
      ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 h5))
  rw [LinearMap.det_baseChange] at h6
  exact h6.ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 hmem)

/-- **Page 334**, « théorème d'épinglage », upper arrow of (58): if the `R`-algebra `A` is free of
rank `4` as a module, `φ ↦ (φ(ρ₀), φ(σ₀))` is a bijection from the isomorphisms `M₂(R) ≃ A` to the
pairs that satisfy (64). In particular `A` is a matrix algebra as soon as it has such a pair. -/
@[montpellier "140-3, 334"]
noncomputable def isoEquiv [Nontrivial R] [Module.Free R A] [Module.Finite R A]
    (hA : Module.finrank R A = 4) :
    (Matrix (Fin 2) (Fin 2) R ≃ₐ[R] A) ≃ {p : A × A // Rel64 p.1 p.2} where
  toFun f := homEquiv R A f
  invFun p := AlgEquiv.ofBijective (pinHom p.property) (bijective_of_finrank hA _)
  left_inv f := AlgEquiv.ext fun M => DFunLike.congr_fun ((homEquiv R A).symm_apply_apply f) M
  right_inv p := (homEquiv R A).apply_symm_apply p

/-- (55) from (64), page 339: `N₀ = σN` and `N₁ = Nσ` are independent, `N = ρ + σ`: if `a N₀ + b N₁
= 0`, then `a N = b N = 0`. -/
@[montpellier "140-3, 339"]
theorem independent_of_64 {r s : A} (h : Rel64 r s) {a b : R}
    (hab : a • (s * (r + s)) + b • ((r + s) * s) = 0) : a • (r + s) = 0 ∧ b • (r + s) = 0 := by
  have h1 := h.idem
  have h2 := h.NsN
  have h4 := h.ss
  have hb : b • (r + s) = 0 := by
    generalize r + s = P at *
    have h5 := congrArg (fun x => P * x * s) hab
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul] at h5
    rw [← mul_assoc, h2, zero_mul, smul_zero, zero_add, ← mul_assoc, h1, mul_assoc, h4, mul_neg,
      mul_one, smul_neg, neg_eq_zero] at h5
    exact h5
  refine ⟨?_, hb⟩
  rw [← smul_mul_assoc b, hb, zero_mul, add_zero] at hab
  have h6 := congrArg (fun x => s * x) hab
  simp only [mul_smul_comm, mul_zero] at h6
  rw [← mul_assoc, h4, neg_mul, one_mul, smul_neg, neg_eq_zero] at h6
  exact h6

end Algebra

section Matrices

variable {r s : Matrix (Fin 2) (Fin 2) R}

/-- Cayley–Hamilton. -/
lemma mul_self_eq (M : Matrix (Fin 2) (Fin 2) R) : M * M = M.trace • M - M.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

lemma det_one_sub (M : Matrix (Fin 2) (Fin 2) R) : (1 - M).det = 1 - M.trace + M.det := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply_eq]
  simp
  ring

/-- **Pages 336–339.** The relations (64) imply `Tr N = 1`, `det N = 0`, `Tr σ = 0`, `det σ = 1`,
`Tr ρ = det ρ = 1` and (69), `Tr σρ = 2`. Page 336 has a margin on the regularity of `ρ` and `σ`;
it is not needed. -/
@[montpellier "140-3, 336", montpellier "140-3, 337", montpellier "140-3, 339"]
theorem traces_of_64 (h : Rel64 r s) :
    ((r + s).trace = 1 ∧ (r + s).det = 0) ∧ (s.trace = 0 ∧ s.det = 1) ∧
      (r.trace = 1 ∧ r.det = 1) ∧ (s * r).trace = 2 := by
  have hs : s.trace = 0 := by
    have h1 := congrArg Matrix.trace h.NsN
    rw [Matrix.trace_mul_comm, ← mul_assoc, h.idem, Matrix.trace_zero] at h1
    have h2 := congrArg Matrix.trace h.add_eq
    rw [Matrix.trace_add, Matrix.trace_mul_comm s, h1, add_zero] at h2
    exact h2.symm
  have hsd : s.det = 1 := by
    have h1 := h.ss
    rw [mul_self_eq, hs, zero_smul, zero_sub, neg_inj] at h1
    simpa using congrFun (congrFun h1 0) 0
  have hN : (r + s).det = 0 := by
    have h1 := congrArg Matrix.det h.sN
    rw [Matrix.det_mul, Matrix.det_mul, hsd, one_mul, mul_one] at h1
    have h2 : ((r + s) * (1 - (r + s))).det = 0 := by
      rw [mul_sub, mul_one, h.idem, sub_self, Matrix.det_zero]
    rw [Matrix.det_mul, ← h1, ← Matrix.det_mul, h.idem] at h2
    exact h2
  have hNt : (r + s).trace = 1 := by
    have h1 := congrArg Matrix.det h.sN
    rw [Matrix.det_mul, Matrix.det_mul, hsd, one_mul, mul_one, det_one_sub, hN, add_zero] at h1
    exact (sub_eq_zero.1 h1.symm).symm
  have hr : r.trace = 1 := by rw [Matrix.trace_add, hs, add_zero] at hNt; exact hNt
  have hrd : r.det = 1 := by
    have h1 := h.r_sq
    rw [mul_self_eq, hr, one_smul] at h1
    have h2 := congrFun (congrFun h1 0) 0
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.zero_apply, smul_eq_mul, mul_one] at h2
    linear_combination -h2
  refine ⟨⟨hNt, hN⟩, ⟨hs, hsd⟩, ⟨hr, hrd⟩, ?_⟩
  have h1 := congrArg Matrix.trace h.NsN
  rw [Matrix.trace_mul_comm, ← mul_assoc, h.idem, Matrix.trace_zero, Matrix.trace_mul_comm,
    mul_add, h.ss, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin] at h1
  push_cast at h1
  linear_combination h1

/-- (52) and (54): `ρ = −σε₀`, `σ` invertible, `ε₀ = 1 + N₀`, `Tr N₀ = det N₀ = 0`, `N₀` regular.
The page asks that `N₀` be nonzero in every fibre; only its consequence `a N₀ = 0 ⇒ a = 0` is used.
-/
@[montpellier "140-3, 333"]
structure IsUnip (r s n : Matrix (Fin 2) (Fin 2) R) : Prop where
  /-- `σ` is invertible. -/
  unit : IsUnit s.det
  /-- `−σ⁻¹ρ = 1 + N₀` -/
  eq : r = -(s * (1 + n))
  /-- `Tr N₀ = 0` -/
  trace : n.trace = 0
  /-- `det N₀ = 0` -/
  det : n.det = 0
  /-- `N₀` is regular. -/
  reg : ∀ a : R, a • n = 0 → a = 0

namespace IsUnip

variable {n : Matrix (Fin 2) (Fin 2) R} (h : IsUnip r s n)
include h

lemma nn : n * n = 0 := by rw [mul_self_eq, h.trace, h.det, zero_smul, zero_smul, sub_zero]

lemma add_eq : r + s = -(s * n) := by
  rw [h.eq, mul_add, mul_one]
  abel

lemma r_mul : r * n = r + s := by
  rw [h.add_eq, h.eq, neg_mul, mul_assoc, add_mul, one_mul, h.nn, add_zero]

lemma det_add : (r + s).det = 0 := by
  rw [h.add_eq, Matrix.det_neg, Matrix.det_mul, h.det, mul_zero, mul_zero]

lemma det_eq : r.det = s.det := by
  have h1 : (1 + n).det = 1 := by
    have := det_one_sub (-n)
    rw [sub_neg_eq_add, Matrix.trace_neg, h.trace, Matrix.det_neg, h.det] at this
    simpa using this
  rw [h.eq, Matrix.det_neg, Matrix.det_mul, h1]
  simp

lemma smul_eq_zero {a : R} (ha : a • (r + s) = 0) : a = 0 := by
  apply h.reg
  have h1 : s * (a • n) = 0 := by
    rw [mul_smul_comm, ← neg_eq_zero, ← smul_neg, ← h.add_eq, ha]
  have h2 := congrArg (fun x => s⁻¹ * x) h1
  simpa only [← mul_assoc, Matrix.nonsing_inv_mul s h.unit, one_mul, mul_zero] using h2

/-- If a multiple of `ρ` is scalar, `x ρ = y`, then `x Tr(ρ + σ) = 0`; the same for `σ`. -/
lemma r_scalar {x y : R} (hx : x • r = y • 1) : x * (r + s).trace = 0 := by
  have h1 := congrArg (fun M => (M * n).trace) hx
  simp only [smul_mul_assoc, one_mul, Matrix.trace_smul, h.trace, h.r_mul, smul_eq_mul,
    mul_zero] at h1
  exact h1

lemma s_scalar {x y : R} (hx : x • s = y • 1) : x * (r + s).trace = 0 := by
  have h1 := congrArg (fun M => (M * n).trace) hx
  have h2 : s * n = -(r + s) := by rw [h.add_eq, neg_neg]
  simp only [smul_mul_assoc, one_mul, Matrix.trace_smul, h.trace, h2, Matrix.trace_neg,
    smul_eq_mul, mul_zero, mul_neg, neg_eq_zero] at h1
  exact h1

lemma idem_iff : (r + s) * (r + s) = r + s ↔ (r + s).trace = 1 := by
  rw [mul_self_eq, h.det_add, zero_smul, sub_zero]
  constructor
  · intro h1
    have h2 : ((r + s).trace - 1) • (r + s) = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.1 (h.smul_eq_zero h2)
  · intro h1
    rw [h1, one_smul]

omit h in
lemma eq_of_smul_one {x : R} (hx : x • (1 : Matrix (Fin 2) (Fin 2) R) = 0) : x = 0 := by
  simpa using congrFun (congrFun hx 0) 0

end IsUnip

/-- **Page 333**, (56): under (52), (53) and (54), the four conditions `σ² + 1 = 0`, `ρ² − ρ + 1 =
0`, `Tr σ = 0` and `det σ = 1`, `Tr ρ = det ρ = 1` are equivalent. -/
@[montpellier "140-3, 333"]
theorem tfae_56 {n : Matrix (Fin 2) (Fin 2) R} (h : IsUnip r s n)
    (hi : (r + s) * (r + s) = r + s) :
    List.TFAE [s * s + 1 = 0, r * r - r + 1 = 0, s.trace = 0 ∧ s.det = 1,
      r.trace = 1 ∧ r.det = 1] := by
  have ht := h.idem_iff.1 hi
  have ht' : r.trace + s.trace = 1 := by rw [← Matrix.trace_add, ht]
  tfae_have 3 ↔ 4 := by
    rw [h.det_eq]
    refine and_congr_left fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · linear_combination ht' - h1
    · linear_combination ht' - h1
  tfae_have 1 → 3 := by
    intro h1
    rw [mul_self_eq] at h1
    have h2 : s.trace • s = (s.det - 1) • (1 : Matrix (Fin 2) (Fin 2) R) := by
      rw [sub_smul, one_smul, eq_sub_iff_add_eq, ← sub_eq_zero, ← h1]
      abel
    have h3 := h.s_scalar h2
    rw [ht, mul_one] at h3
    rw [h3, zero_smul] at h2
    exact ⟨h3, sub_eq_zero.1 (IsUnip.eq_of_smul_one h2.symm)⟩
  tfae_have 3 → 1 := by
    rintro ⟨h1, h2⟩
    rw [mul_self_eq, h1, h2, zero_smul, one_smul, zero_sub, neg_add_cancel]
  tfae_have 2 → 4 := by
    intro h1
    rw [mul_self_eq] at h1
    have h2 : (r.trace - 1) • r = (r.det - 1) • (1 : Matrix (Fin 2) (Fin 2) R) := by
      rw [sub_smul, sub_smul, one_smul, one_smul, eq_sub_iff_add_eq, ← sub_eq_zero, ← h1]
      abel
    have h3 := h.r_scalar h2
    rw [ht, mul_one] at h3
    rw [h3, zero_smul] at h2
    exact ⟨sub_eq_zero.1 h3, sub_eq_zero.1 (IsUnip.eq_of_smul_one h2.symm)⟩
  tfae_have 4 → 2 := by
    rintro ⟨h1, h2⟩
    rw [mul_self_eq, h1, h2, one_smul, one_smul]
    abel
  tfae_finish

/-- **Page 340**, the remark (75), presumed there: over a field, `σ² + 1 = ρ² − ρ + 1 = 0` and `ε₀
= −σ⁻¹ρ` unipotent and regular imply `(ρ + σ)² = ρ + σ`. -/
@[montpellier "140-3, 340"]
theorem relation53_of_75 {K : Type*} [Field K] {r s n : Matrix (Fin 2) (Fin 2) K}
    (h : IsUnip r s n) (hs : s * s + 1 = 0) (hr : r * r - r + 1 = 0) :
    (r + s) * (r + s) = r + s := by
  rw [h.idem_iff]
  rw [mul_self_eq] at hs hr
  have h1 : s.trace • s = (s.det - 1) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [sub_smul, one_smul, eq_sub_iff_add_eq, ← sub_eq_zero, ← hs]
    abel
  have h2 : (r.trace - 1) • r = (r.det - 1) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [sub_smul, sub_smul, one_smul, one_smul, eq_sub_iff_add_eq, ← sub_eq_zero, ← hr]
    abel
  have h3 := h.s_scalar h1
  have h4 := h.r_scalar h2
  by_cases h5 : (r + s).trace = 0
  · exfalso
    have hrs : r + s ≠ 0 := fun h0 => one_ne_zero (h.smul_eq_zero (a := (1 : K)) (by
      rw [h0, smul_zero]))
    rw [Matrix.trace_add] at h5
    have hne : ∀ {M : Matrix (Fin 2) (Fin 2) K}, M.det = s.det → M ≠ 0 := by
      rintro M hM rfl
      rw [Matrix.det_zero] at hM
      exact h.unit.ne_zero hM.symm
    have hrd := h.det_eq
    rw [hrd] at h2
    by_cases h6 : s.trace = 0
    · rw [h6, zero_smul] at h1
      have h7 := IsUnip.eq_of_smul_one h1.symm
      have h8 : r.trace = 0 := by linear_combination h5 - h6
      rw [h7, zero_smul, h8, zero_sub, neg_smul, one_smul, neg_eq_zero] at h2
      exact hne hrd h2
    by_cases h7 : r.trace - 1 = 0
    · rw [h7, zero_smul] at h2
      have h8 := IsUnip.eq_of_smul_one h2.symm
      rw [h8, zero_smul] at h1
      exact (smul_eq_zero.1 h1).elim h6 (hne rfl)
    · have e1 : s = (s.trace⁻¹ * (s.det - 1)) • (1 : Matrix (Fin 2) (Fin 2) K) := by
        rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ h6, one_smul]
      have e2 : r = ((r.trace - 1)⁻¹ * (s.det - 1)) • (1 : Matrix (Fin 2) (Fin 2) K) := by
        rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ h7, one_smul]
      have e3 : r + s = ((r.trace - 1)⁻¹ * (s.det - 1) + s.trace⁻¹ * (s.det - 1)) •
          (1 : Matrix (Fin 2) (Fin 2) K) := by
        rw [add_smul, ← e1, ← e2]
      have e4 := h.det_add
      rw [e3, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
        pow_eq_zero_iff two_ne_zero] at e4
      rw [e4, zero_smul] at e3
      exact hrs e3
  · have h6 := (mul_eq_zero.1 h3).resolve_right h5
    have h7 := (mul_eq_zero.1 h4).resolve_right h5
    rw [Matrix.trace_add]
    linear_combination h6 + h7

/-- Under (52), (53), (54), if `σ²` and `ρ³` are scalar, the four conditions (56) hold. -/
lemma rel64_of_scalar {n : Matrix (Fin 2) (Fin 2) R} {x y : R} (h : IsUnip r s n)
    (ht : (r + s).trace = 1) (hs : s * s = x • 1) (hr : r * r * r = y • 1) : Rel64 r s := by
  have hi := h.idem_iff.2 ht
  have h1 : s.trace = 0 := by
    rw [mul_self_eq, sub_eq_iff_eq_add, ← add_smul] at hs
    have := h.s_scalar hs
    rwa [ht, mul_one] at this
  have h2 : r.trace = 1 := by rw [Matrix.trace_add, h1, add_zero] at ht; exact ht
  have h3 : r.det = 1 := by
    rw [mul_self_eq, h2, one_smul, sub_mul, mul_self_eq, h2, one_smul, smul_mul_assoc,
      one_mul] at hr
    have h4 : (1 - r.det) • r = (y + r.det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
      rw [add_smul, ← hr, sub_smul, one_smul]
      abel
    have := h.r_scalar h4
    rw [ht, mul_one] at this
    exact (sub_eq_zero.1 this).symm
  have h4 := tfae_56 h hi
  have h5 : s * s + 1 = 0 ↔ r.trace = 1 ∧ r.det = 1 := h4.out 1 4
  have h6 : r * r - r + 1 = 0 ↔ r.trace = 1 ∧ r.det = 1 := h4.out 2 4
  exact ⟨h5.2 ⟨h2, h3⟩, h6.2 ⟨h2, h3⟩, hi⟩

/-- The lifting of page 331, (44), and the surjectivity of the vertical arrow of (58), for the
image of `GL(2, R)` in `PG`: if `σ²` and `ρ³` are scalar, `−c σ⁻¹ρ` unipotent and regular for a
unit `c`, and `Tr(ρN₀)` is invertible (which says, over a field, that `ε₀` and `ε₁` are not
proportional), there are units `λ`, `μ` such that `(λρ, μσ)` satisfies (64) and (52), (54). -/
@[montpellier "140-3, 331", montpellier "140-3, 334"]
theorem exists_lift {n : Matrix (Fin 2) (Fin 2) R} {c : Rˣ} {x y : R}
    (h : IsUnip ((c : R) • r) s n) (hs : s * s = x • 1) (hr : r * r * r = y • 1)
    (ht : IsUnit (r * n).trace) :
    ∃ a b : Rˣ, Rel64 ((a : R) • r) ((b : R) • s) ∧ IsUnip ((a : R) • r) ((b : R) • s) n := by
  obtain ⟨t, ht⟩ := ht
  have hQ : (((c : R) • r) + s).trace = c * t := by
    rw [← h.r_mul, smul_mul_assoc, Matrix.trace_smul, ← ht, smul_eq_mul]
  -- the new triple, before (56)
  have h' : IsUnip (((t⁻¹ : Rˣ) : R) • r) ((((c * t)⁻¹ : Rˣ) : R) • s) n := by
    refine ⟨?_, ?_, h.trace, h.det, h.reg⟩
    · rw [Matrix.det_smul]
      exact (((c * t)⁻¹ : Rˣ).isUnit.pow _).mul h.unit
    · rw [smul_mul_assoc, ← smul_neg, ← h.eq, smul_smul, mul_inv, mul_comm c⁻¹, Units.val_mul,
        Units.inv_mul_cancel_right]
  have htr : ((((t⁻¹ : Rˣ) : R) • r) + (((c * t)⁻¹ : Rˣ) : R) • s).trace = 1 := by
    rw [← h'.r_mul, smul_mul_assoc, Matrix.trace_smul, ← ht, smul_eq_mul, Units.inv_mul]
  refine ⟨t⁻¹, (c * t)⁻¹, rel64_of_scalar h' htr (x := ((c * t)⁻¹ : Rˣ) * ((c * t)⁻¹ : Rˣ) * x)
    (y := (t⁻¹ : Rˣ) * (t⁻¹ : Rˣ) * (t⁻¹ : Rˣ) * y) ?_ ?_, h'⟩
  · rw [smul_mul_smul_comm, hs, smul_smul]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, hr, smul_smul]

end Matrices

section Center

/-- **Page 334**, (59): a matrix that commutes with `ρ₀` and `σ₀` is scalar. -/
@[montpellier "140-3, 334"]
theorem mem_center_of_commute {g : Matrix (Fin 2) (Fin 2) R} (h1 : g * r0 R = r0 R * g)
    (h2 : g * s0 R = s0 R * g) : ∃ a : R, g = a • 1 := by
  have e (i j : Fin 2) := congrFun (congrFun h1 i) j
  have e' (i j : Fin 2) := congrFun (congrFun h2 i) j
  have e1 := e 0 0
  have e2 := e' 0 0
  have e3 := e' 0 1
  have e4 := e 0 1
  simp only [r0, s0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e1 e2 e3 e4
  refine ⟨g 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination e4 + e3
  · linear_combination e2 - e4 - e3
  · linear_combination e3

/-- The matrix `1 + cρ₀ = (1 c; −c 1+c)`. -/
lemma one_add_smul_r0 (c : R) : 1 + c • r0 R = !![1, c; -c, 1 + c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [r0]

/-- **Page 334**, (60), `N'_ρ ∩ N'_σ = 𝔾_m`, with the `N'` of page 335, (61), on the points over
`R`: every `g` of `GL(2, R)` with `g(ρ₀) = ερ₀`, `g(σ₀) = ε'σ₀` for units `ε`, `ε'` is scalar if
and only if `R` has no `c ≠ 0` with `c² = 0` and `2c = 0`. The condition is ours; the page states
(60) over any base. -/
@[montpellier "140-3, 334", montpellier "140-3, 335"]
theorem mem_center_iff :
    (∀ (g : GL (Fin 2) R) (e e' : R), g.val * r0 R = e • (r0 R * g.val) →
      g.val * s0 R = e' • (s0 R * g.val) → ∃ a : R, g.val = a • 1) ↔
    ∀ c : R, c ^ 2 = 0 → 2 * c = 0 → c = 0 := by
  constructor
  · intro H c hc h2
    have hd : (1 + c • r0 R).det = 1 + c := by
      rw [one_add_smul_r0, Matrix.det_fin_two_of]
      linear_combination hc
    have hu : IsUnit (1 + c • r0 R).det := by
      rw [hd]
      exact IsUnit.of_mul_eq_one (1 - c) (by linear_combination -hc)
    obtain ⟨a, ha⟩ := H (Matrix.GeneralLinearGroup.mk'' _ hu) 1 (1 + c)
      (by
        rw [one_smul]
        change (1 + c • r0 R) * r0 R = r0 R * (1 + c • r0 R)
        rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm])
      (by
        change (1 + c • r0 R) * s0 R = (1 + c) • (s0 R * (1 + c • r0 R))
        rw [one_add_smul_r0]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [s0, Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination -hc
        · linear_combination h2 + hc
        · linear_combination -hc)
    have h01 : (1 + c • r0 R) 0 1 = (a • (1 : Matrix (Fin 2) (Fin 2) R)) 0 1 :=
      congrFun (congrFun ha 0) 1
    rw [one_add_smul_r0] at h01
    simpa using h01
  · intro H g e e' h1 h2
    -- the traces give `ε = 1`
    have he : e = 1 := by
      have h3 : r0 R * (e • 1) = g.val * r0 R * g⁻¹.val := by
        rw [h1, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_smul_comm]
      have h4 := congrArg Matrix.trace h3
      rw [Matrix.trace_units_conj, mul_smul_comm, mul_one, Matrix.trace_smul] at h4
      simpa [r0, Matrix.trace_fin_two] using h4
    rw [he, one_smul] at h1
    have f (i j : Fin 2) := congrFun (congrFun h1 i) j
    have f' (i j : Fin 2) := congrFun (congrFun h2 i) j
    have f1 := f 0 0
    have f2 := f 0 1
    have k1 := f' 0 0
    have k2 := f' 0 1
    have k3 := f' 1 0
    simp only [r0, s0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.smul_apply,
      smul_eq_mul] at f1 f2 k1 k2 k3
    have hq : g.val 0 1 = 0 := by
      apply H
      · linear_combination g.val 0 1 * (f2 + k3) - g.val 0 0 * (k1 + e' * f1)
      · linear_combination k2 + e' * f2 + k3 + f2 + k1 + e' * f1
    refine ⟨g.val 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination hq
    · linear_combination -f1 - hq
    · linear_combination hq - f2

/-- (60) fails over `ℤ/4`: `1 + 2ρ₀` commutes with `ρ₀`, anticommutes with `σ₀`, and is not scalar.
-/
theorem not_center_zmod_four :
    ¬ ∀ (g : GL (Fin 2) (ZMod 4)) (e e' : ZMod 4), g.val * r0 _ = e • (r0 _ * g.val) →
      g.val * s0 _ = e' • (s0 _ * g.val) → ∃ a : ZMod 4, g.val = a • 1 := fun h =>
  absurd (mem_center_iff.1 h 2 (by decide) (by decide)) (by decide)

end Center

end Grothendieck.Folder140_3.Pinning
