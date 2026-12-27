/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart03a
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Grothendieck.Attr
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Buffalo, algebraic geometry, part 03 (d): the cohomology `H^i(A'/A, M)` in all degrees

For an `A`-algebra `A'` and an `A`-module `M`, the complex
`M ⊗ A' → M ⊗ A' ⊗ A' → M ⊗ A' ⊗ A' ⊗ A' → ⋯`, whose differentials are the alternating sums of
the insertions of `1` (`amitsurD_eq_sum`), and its cohomology `H^i(A'/A, M)`. We prove, in all
degrees:

* the exactness of `0 → M → M ⊗ A' → M ⊗ A' ⊗ A' → ⋯` when `A → A'` has a retraction
  (`prop_36474_all`) and when `A'` is faithfully flat over `A` (`thm_36802_all`);
* the compatibility with an arbitrary extension of scalars `A → B` of the complex
  (`prop_36607_complex`), and of its cohomology when `B` is flat (`prop_36737_homology`).

The module `M` is written as the last factor: the term of degree `n` is `A' ⊗ (A' ⊗ (⋯ ⊗ M))`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `51wmmpHand0`, 10:07:54–10:13:22, and
  video `_lTf_L0yvrU`, 4:59:18 (`docs/buffalo-ag/index.tex`)
* [Stacks Project](https://stacks.math.columbia.edu/tag/023M)
-/

@[expose] public section

open CategoryTheory TensorProduct

universe u

namespace Buffalo.AG.Part03

noncomputable section

section Amitsur

variable (A A' M : Type u) [CommRing A] [CommRing A'] [Algebra A A'] [AddCommGroup M] [Module A M]

/-- The module `A'^{⊗ n} ⊗ M`, that is, `A' ⊗ (A' ⊗ (⋯ ⊗ M))` with `n` factors `A'`. -/
@[reducible]
def AmitsurT : ℕ → ModuleCat.{u} A
  | 0 => ModuleCat.of A M
  | n + 1 => ModuleCat.of A (A' ⊗[A] AmitsurT n)

/-- The insertion `x ↦ 1 ⊗ x` of a `1` in the first place. -/
def insertOne (n : ℕ) : AmitsurT A A' M n →ₗ[A] AmitsurT A A' M (n + 1) :=
  TensorProduct.mk A A' (AmitsurT A A' M n) 1

/-- `id ⊗ f : A'^{⊗ (n + 1)} ⊗ M → A'^{⊗ (n' + 1)} ⊗ M`. -/
def tensorLeft {n n' : ℕ} (f : AmitsurT A A' M n →ₗ[A] AmitsurT A A' M n') :
    AmitsurT A A' M (n + 1) →ₗ[A] AmitsurT A A' M (n' + 1) :=
  LinearMap.lTensor A' f

/-- The insertion `A'^{⊗ n} ⊗ M → A'^{⊗ (n + 1)} ⊗ M` of a `1` in the place `i`, `0 ≤ i ≤ n`. -/
def insertAt : ∀ n : ℕ, Fin (n + 1) → (AmitsurT A A' M n →ₗ[A] AmitsurT A A' M (n + 1))
  | 0 => fun _ => insertOne A A' M 0
  | n + 1 => Fin.cases (insertOne A A' M (n + 1)) fun j => tensorLeft A A' M (insertAt n j)

/-- The differential `A'^{⊗ n} ⊗ M → A'^{⊗ (n + 1)} ⊗ M`; for `n = 0` it is the augmentation
`M → A' ⊗ M`. -/
def amitsurD : ∀ n : ℕ, AmitsurT A A' M n →ₗ[A] AmitsurT A A' M (n + 1)
  | 0 => insertOne A A' M 0
  | n + 1 => insertOne A A' M (n + 1) - tensorLeft A A' M (amitsurD n)

/-- The differential is the alternating sum of the insertions of `1`. -/
theorem amitsurD_eq_sum (n : ℕ) :
    amitsurD A A' M n = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • insertAt A A' M n i := by
  induction n with
  | zero => simp [amitsurD, insertAt]
  | succ n ih =>
    rw [Fin.sum_univ_succ, amitsurD, ih]
    have h : tensorLeft A A' M (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • insertAt A A' M n i) =
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • tensorLeft A A' M (insertAt A A' M n i) := by
      change LinearMap.lTensorHom A' _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _
    rw [h, Fin.val_zero, pow_zero, one_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    rfl

variable {A A' M}

theorem insertOne_apply {n : ℕ} (x : AmitsurT A A' M n) :
    insertOne A A' M n x = (1 : A') ⊗ₜ[A] x := rfl

theorem tensorLeft_tmul {n n' : ℕ} (f : AmitsurT A A' M n →ₗ[A] AmitsurT A A' M n')
    (a : A') (x : AmitsurT A A' M n) : tensorLeft A A' M f (a ⊗ₜ[A] x) = a ⊗ₜ[A] f x := rfl

theorem amitsurD_succ_tmul (n : ℕ) (a : A') (x : AmitsurT A A' M n) :
    amitsurD A A' M (n + 1) (a ⊗ₜ[A] x) =
      ((1 : A') ⊗ₜ[A] (a ⊗ₜ[A] x : AmitsurT A A' M (n + 1)) : AmitsurT A A' M (n + 2)) -
        (a ⊗ₜ[A] amitsurD A A' M n x : AmitsurT A A' M (n + 2)) := rfl

theorem amitsurD_succ_apply (n : ℕ) (x : AmitsurT A A' M (n + 1)) :
    amitsurD A A' M (n + 1) x =
      insertOne A A' M (n + 1) x - tensorLeft A A' M (amitsurD A A' M n) x := rfl

theorem amitsurD_comp (n : ℕ) : amitsurD A A' M (n + 1) ∘ₗ amitsurD A A' M n = 0 := by
  induction n with
  | zero =>
    ext m
    change (1 : A') ⊗ₜ[A] ((1 : A') ⊗ₜ[A] m) - (1 : A') ⊗ₜ[A] ((1 : A') ⊗ₜ[A] m) = 0
    exact sub_self _
  | succ n ih =>
    refine TensorProduct.ext' fun a x => ?_
    change amitsurD A A' M (n + 2) (amitsurD A A' M (n + 1) (a ⊗ₜ[A] x)) = 0
    rw [amitsurD_succ_tmul, map_sub]
    refine (congrArg₂ _ (amitsurD_succ_tmul (n + 1) 1 _) (amitsurD_succ_tmul (n + 1) a _)).trans ?_
    have h1 : amitsurD A A' M (n + 1) (amitsurD A A' M n x) = 0 := DFunLike.congr_fun ih x
    rw [h1, amitsurD_succ_tmul, tmul_sub, tmul_zero, sub_zero]
    exact sub_eq_zero.2 (sub_sub_cancel _ _)

/-- The contraction `r ⊗ id : A' ⊗ N → N` by a linear form `r` on `A'`. -/
def contract (r : A' →ₗ[A] A) (n : ℕ) : AmitsurT A A' M (n + 1) →ₗ[A] AmitsurT A A' M n :=
  (TensorProduct.lid A _).toLinearMap ∘ₗ LinearMap.rTensor _ r

theorem contract_tmul (r : A' →ₗ[A] A) (n : ℕ) (a : A') (x : AmitsurT A A' M n) :
    contract r n (a ⊗ₜ[A] x) = r a • x := rfl

theorem contract_insertOne (r : A' →ₗ[A] A) (hr : r 1 = 1) (n : ℕ) (x : AmitsurT A A' M n) :
    contract r n (insertOne A A' M n x) = x := by
  rw [insertOne_apply, contract_tmul, hr, one_smul]

theorem contract_tensorLeft (r : A' →ₗ[A] A) {n n' : ℕ}
    (f : AmitsurT A A' M n →ₗ[A] AmitsurT A A' M n') (x : AmitsurT A A' M (n + 1)) :
    contract r n' (tensorLeft A A' M f x) = f (contract r n x) := by
  have : contract r n' ∘ₗ tensorLeft A A' M f = f ∘ₗ contract r n :=
    TensorProduct.ext' fun a x => (map_smul f _ _).symm
  exact DFunLike.congr_fun this x

/-- 51wmmpHand0-36474 (10:07:54) [prop] If `A → A'` has a retraction `r : A' → A`, the sequence
`0 → M → A' ⊗ M → A' ⊗ A' ⊗ M → ⋯` is exact in all degrees. It is enough that `r` be linear with
`r(1) = 1`. -/
@[buffalo "51wmmpHand0-36474"]
theorem prop_36474_all (r : A' →ₗ[A] A) (hr : r 1 = 1) :
    Function.Injective (amitsurD A A' M 0) ∧
      ∀ n, Function.Exact (amitsurD A A' M n) (amitsurD A A' M (n + 1)) := by
  refine ⟨fun x y h => ?_, fun n x => ⟨fun hx => ⟨contract r n x, ?_⟩, ?_⟩⟩
  · rw [← contract_insertOne r hr 0 x, ← contract_insertOne r hr 0 y]
    exact congrArg _ h
  · have h := congrArg (contract r (n + 1)) hx
    rw [amitsurD_succ_apply, map_sub, contract_insertOne r hr, contract_tensorLeft,
      map_zero, sub_eq_zero] at h
    exact h.symm
  · rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun (amitsurD_comp n) y

/-- The multiplication `A' ⊗ (A' ⊗ N) → A' ⊗ N`. -/
def multL (n : ℕ) : A' ⊗[A] AmitsurT A A' M (n + 1) →ₗ[A] A' ⊗[A] AmitsurT A A' M n :=
  LinearMap.rTensor _ (LinearMap.mul' A A') ∘ₗ
    (TensorProduct.assoc A A' A' (AmitsurT A A' M n)).symm.toLinearMap

theorem multL_tmul (n : ℕ) (a b : A') (x : AmitsurT A A' M n) :
    multL n (a ⊗ₜ[A] (b ⊗ₜ[A] x : AmitsurT A A' M (n + 1))) = (a * b) ⊗ₜ[A] x := rfl

theorem multL_insertOne (n : ℕ) (x : A' ⊗[A] AmitsurT A A' M n) :
    multL n (LinearMap.lTensor A' (insertOne A A' M n) x) = x := by
  have : multL n ∘ₗ LinearMap.lTensor A' (insertOne A A' M n) = LinearMap.id :=
    TensorProduct.ext' fun a x => (multL_tmul n a 1 x).trans (by rw [mul_one]; rfl)
  exact DFunLike.congr_fun this x

theorem multL_tensorLeft {n n' : ℕ} (f : AmitsurT A A' M n →ₗ[A] AmitsurT A A' M n')
    (x : A' ⊗[A] AmitsurT A A' M (n + 1)) :
    multL n' (LinearMap.lTensor A' (tensorLeft A A' M f) x) =
      LinearMap.lTensor A' f (multL n x) := by
  have : multL n' ∘ₗ LinearMap.lTensor A' (tensorLeft A A' M f) =
      LinearMap.lTensor A' f ∘ₗ multL n := by
    refine TensorProduct.ext' fun a y => ?_
    change multL n' (a ⊗ₜ[A] tensorLeft A A' M f y) = LinearMap.lTensor A' f (multL n (a ⊗ₜ[A] y))
    induction y using TensorProduct.inductionOn with
    | tmul b z => rfl
    | add y z hy hz => rw [map_add, tmul_add, map_add, hy, hz, tmul_add, map_add, map_add]
  exact DFunLike.congr_fun this x

/-- 51wmmpHand0-36802 (10:13:22) [thm] If `A'` is faithfully flat over `A`, the sequence
`0 → M → A' ⊗ M → A' ⊗ A' ⊗ M → ⋯` is exact in all degrees: after extension of scalars to `A'`
the multiplication `A' ⊗ A' → A'` contracts it. -/
@[buffalo "51wmmpHand0-36802"]
theorem thm_36802_all [Module.FaithfullyFlat A A'] :
    Function.Injective (amitsurD A A' M 0) ∧
      ∀ n, Function.Exact (amitsurD A A' M n) (amitsurD A A' M (n + 1)) := by
  refine ⟨?_, fun n => ?_⟩
  · refine (Module.FaithfullyFlat.lTensor_injective_iff_injective A A' _).1 fun x y h => ?_
    rw [← multL_insertOne 0 x, ← multL_insertOne 0 y]
    exact congrArg _ h
  · refine (Module.FaithfullyFlat.lTensor_exact_iff_exact A A' _ _).1 fun x => ⟨fun hx => ?_, ?_⟩
    · refine ⟨multL n x, ?_⟩
      have h := congrArg (multL (n + 1)) hx
      have hd : amitsurD A A' M (n + 1) =
        insertOne A A' M (n + 1) - tensorLeft A A' M (amitsurD A A' M n) := rfl
      rw [hd, LinearMap.lTensor_sub, LinearMap.sub_apply, map_sub, multL_insertOne,
        multL_tensorLeft, map_zero, sub_eq_zero] at h
      exact h.symm
    · rintro ⟨y, rfl⟩
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, amitsurD_comp, LinearMap.lTensor_zero,
        LinearMap.zero_apply]

variable (A A' M)

theorem ofHom_amitsurD_comp (n : ℕ) : ModuleCat.ofHom (amitsurD A A' M n) ≫
    ModuleCat.ofHom (amitsurD A A' M (n + 1)) = 0 :=
  ModuleCat.hom_ext (amitsurD_comp n)

/-- The complex `A' ⊗ M → A' ⊗ A' ⊗ M → ⋯`, whose cohomology is `H^i(A'/A, M)`. -/
def amitsurComplex : CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (fun n => AmitsurT A A' M (n + 1))
    (fun n => ModuleCat.ofHom (amitsurD A A' M (n + 1)))
    fun n => ofHom_amitsurD_comp A A' M (n + 1)

/-- The cohomology `H^i(A'/A, M)`. -/
abbrev amitsurH (i : ℕ) : ModuleCat.{u} A := (amitsurComplex A A' M).homology i

theorem amitsurComplex_d (n : ℕ) :
    (amitsurComplex A A' M).d n (n + 1) = ModuleCat.ofHom (amitsurD A A' M (n + 1)) :=
  CochainComplex.of_d (fun n => ModuleCat.of A (AmitsurT A A' M (n + 1)))
    (fun n => ModuleCat.ofHom (amitsurD A A' M (n + 1))) n

/-- The map `M → H^0(A'/A, M)`. -/
def toAmitsurH : ModuleCat.of A M ⟶ amitsurH A A' M 0 :=
  (amitsurComplex A A' M).liftCycles (ModuleCat.ofHom (amitsurD A A' M 0)) 1 (by simp)
    ((congrArg _ (amitsurComplex_d A A' M 0)).trans (ofHom_amitsurD_comp A A' M 0)) ≫
    (amitsurComplex A A' M).homologyπ 0

variable {A A' M}

theorem amitsurH_of_exact (h : Function.Injective (amitsurD A A' M 0) ∧
    ∀ n, Function.Exact (amitsurD A A' M n) (amitsurD A A' M (n + 1))) :
    IsIso (toAmitsurH A A' M) ∧ ∀ i, 0 < i → Subsingleton (amitsurH A A' M i) := by
  constructor
  · have h1 : IsIso ((amitsurComplex A A' M).liftCycles
        (ModuleCat.ofHom (amitsurD A A' M 0)) 1 (by simp)
          ((congrArg _ (amitsurComplex_d A A' M 0)).trans (ofHom_amitsurD_comp A A' M 0))) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      have hi : Function.Injective ((amitsurComplex A A' M).iCycles 0) :=
        (ModuleCat.mono_iff_injective _).1 inferInstance
      have hc : ∀ x, (amitsurComplex A A' M).iCycles 0 ((amitsurComplex A A' M).liftCycles
          (ModuleCat.ofHom (amitsurD A A' M 0)) 1 (by simp)
            ((congrArg _ (amitsurComplex_d A A' M 0)).trans (ofHom_amitsurD_comp A A' M 0)) x) =
            amitsurD A A' M 0 x := fun x =>
        ConcreteCategory.congr_hom ((amitsurComplex A A' M).liftCycles_i _ _ _ _) x
      refine ⟨fun x y hxy => h.1 ?_, fun z => ?_⟩
      · rw [← hc, ← hc, hxy]
      · have hz : amitsurD A A' M 1 ((amitsurComplex A A' M).iCycles 0 z) = 0 := by
          have := ConcreteCategory.congr_hom ((amitsurComplex A A' M).iCycles_d 0 1) z
          rwa [amitsurComplex_d] at this
        obtain ⟨x, hx⟩ := (h.2 0 _).1 hz
        exact ⟨x, hi ((hc x).trans hx)⟩
    have h2 : IsIso ((amitsurComplex A A' M).homologyπ 0) :=
      (CochainComplex.isoHomologyπ₀ _).isIso_hom
    exact IsIso.comp_isIso
  · intro i hi
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have h1 : (amitsurComplex A A' M).ExactAt (n + 1) := by
      rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      intro x hx
      change (amitsurComplex A A' M).d (n + 1) (n + 2) x = 0 at hx
      rw [amitsurComplex_d] at hx
      obtain ⟨y, hy⟩ := (h.2 (n + 1) x).1 hx
      refine ⟨y, ?_⟩
      change (amitsurComplex A A' M).d n (n + 1) y = x
      rw [amitsurComplex_d]
      exact hy
    exact ModuleCat.subsingleton_of_isZero
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 h1)

/-- 51wmmpHand0-36474 (10:07:54) [prop] If `A → A'` has a retraction, then `M → H^0(A'/A, M)` is
an isomorphism and `H^i(A'/A, M) = 0` for `i > 0`. -/
@[buffalo "51wmmpHand0-36474"]
theorem prop_36474_homology (r : A' →ₐ[A] A) :
    IsIso (toAmitsurH A A' M) ∧ ∀ i, 0 < i → Subsingleton (amitsurH A A' M i) :=
  amitsurH_of_exact (prop_36474_all r.toLinearMap (map_one r))

/-- 51wmmpHand0-36802 (10:13:22) [thm] If `A'` is faithfully flat over `A`, then
`M → H^0(A'/A, M)` is an isomorphism and `H^i(A'/A, M) = 0` for `i > 0`. -/
@[buffalo "51wmmpHand0-36802"]
theorem thm_36802_homology [Module.FaithfullyFlat A A'] :
    IsIso (toAmitsurH A A' M) ∧ ∀ i, 0 < i → Subsingleton (amitsurH A A' M i) :=
  amitsurH_of_exact thm_36802_all

/-- _lTf_L0yvrU-17958 (4:59:18) [prop] For `A'` faithfully flat over `A`, the complex
`0 → M → M ⊗ A' → M ⊗ A' ⊗ A' → ⋯` is exact: `H^0(A'/A, M) = M` and `H^i(A'/A, M) = 0` for
`i > 0`. -/
@[buffalo "_lTf_L0yvrU-17958"]
theorem prop_17958_all [Module.FaithfullyFlat A A'] :
    (Function.Injective (amitsurD A A' M 0) ∧
      ∀ n, Function.Exact (amitsurD A A' M n) (amitsurD A A' M (n + 1))) ∧
      IsIso (toAmitsurH A A' M) ∧ ∀ i, 0 < i → Subsingleton (amitsurH A A' M i) :=
  ⟨thm_36802_all, thm_36802_homology⟩

/-! ### Extension of scalars -/

section BaseChange

variable (B : Type u) [CommRing B] [Algebra A B]

variable (A) in
/-- The extension of scalars `N ↦ B ⊗_A N`. -/
def extScalars : ModuleCat.{u} A ⥤ ModuleCat.{u} B where
  obj N := ModuleCat.of B (B ⊗[A] N)
  map f := ModuleCat.ofHom (f.hom.baseChange B)
  map_id _ := ModuleCat.hom_ext LinearMap.baseChange_id
  map_comp f g := ModuleCat.hom_ext (LinearMap.baseChange_comp f.hom g.hom)

instance : (extScalars A B).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.baseChange_add f.hom g.hom)

instance [Module.Flat A B] : (extScalars A B).PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact _ fun S hS => ?_
  rw [ShortComplex.moduleCat_exact_iff]
  have h1 : Function.Exact S.f.hom S.g.hom := by
    refine LinearMap.exact_iff.2 hS.moduleCat_range_eq_ker.symm
  exact fun x hx => (Module.Flat.lTensor_exact B h1 x).1 hx

variable (A A' M) in
/-- The isomorphism `B ⊗_A (A'^{⊗ n} ⊗_A M) ≃ (B ⊗_A A')^{⊗_B n} ⊗_B (B ⊗_A M)`. -/
def amitsurTBaseChange : ∀ n : ℕ,
    B ⊗[A] AmitsurT A A' M n ≃ₗ[B] AmitsurT B (B ⊗[A] A') (B ⊗[A] M) n
  | 0 => LinearEquiv.refl B _
  | n + 1 => (AlgebraTensorModule.distribBaseChange A B A' (AmitsurT A A' M n)).trans
      (TensorProduct.congr (LinearEquiv.refl B _) (amitsurTBaseChange n))

theorem amitsurTBaseChange_succ_tmul (n : ℕ) (b : B) (a : A') (x : AmitsurT A A' M n) :
    amitsurTBaseChange A A' M B (n + 1) (b ⊗ₜ[A] (a ⊗ₜ[A] x : AmitsurT A A' M (n + 1))) =
      (b ⊗ₜ[A] a) ⊗ₜ[B] amitsurTBaseChange A A' M B n (1 ⊗ₜ[A] x) := rfl

theorem amitsurTBaseChange_insertOne (n : ℕ) (b : B) (x : AmitsurT A A' M n) :
    amitsurTBaseChange A A' M B (n + 1) (b ⊗ₜ[A] ((1 : A') ⊗ₜ[A] x : AmitsurT A A' M (n + 1))) =
      (1 : B ⊗[A] A') ⊗ₜ[B] amitsurTBaseChange A A' M B n (b ⊗ₜ[A] x) := by
  have h1 : (b ⊗ₜ[A] (1 : A') : B ⊗[A] A') = b • 1 := by
    rw [Algebra.TensorProduct.one_def, smul_tmul', smul_eq_mul, mul_one]
  have h2 : (b ⊗ₜ[A] x : B ⊗[A] AmitsurT A A' M n) = b • (1 ⊗ₜ[A] x) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  rw [amitsurTBaseChange_succ_tmul, h1, h2, map_smul, smul_tmul]

/-- The isomorphisms `amitsurTBaseChange` commute with the differentials. -/
theorem amitsurTBaseChange_d (n : ℕ) (x : B ⊗[A] AmitsurT A A' M n) :
    amitsurTBaseChange A A' M B (n + 1) ((amitsurD A A' M n).baseChange B x) =
      amitsurD B (B ⊗[A] A') (B ⊗[A] M) n (amitsurTBaseChange A A' M B n x) := by
  induction n with
  | zero =>
    induction x using TensorProduct.inductionOn with
    | tmul b m => exact amitsurTBaseChange_insertOne B 0 b m
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | succ n ih =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul b y =>
      change AmitsurT A A' M (n + 1) at y
      rw [LinearMap.baseChange_tmul]
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, tmul_add, map_add, hx, hy, tmul_add, map_add, map_add]
      | tmul a y =>
        rw [amitsurD_succ_tmul, tmul_sub, map_sub, amitsurTBaseChange_insertOne,
          amitsurTBaseChange_succ_tmul, amitsurTBaseChange_succ_tmul]
        have h := ih (1 ⊗ₜ[A] y)
        rw [LinearMap.baseChange_tmul] at h
        rw [h]
        rfl

variable (A A' M) in
/-- 51wmmpHand0-36607 (10:10:07) [prop] For `B' = B ⊗_A A'` and `M_B = B ⊗_A M`, the complex of
`B'/B` with coefficients in `M_B` is that of `A'/A` with coefficients in `M`, tensored by `B`
over `A`. -/
@[buffalo "51wmmpHand0-36607"]
def prop_36607_complex :
    ((extScalars A B).mapHomologicalComplex _).obj (amitsurComplex A A' M) ≅
      amitsurComplex B (B ⊗[A] A') (B ⊗[A] M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (amitsurTBaseChange A A' M B (n + 1)).toModuleIso) (by
      rintro i _ rfl
      rw [amitsurComplex_d]
      change _ = (extScalars A B).map ((amitsurComplex A A' M).d i (i + 1)) ≫ _
      rw [amitsurComplex_d]
      ext x
      exact (amitsurTBaseChange_d B (i + 1) x).symm)

variable (A A' M) in
/-- 51wmmpHand0-36737 (10:12:17) [prop] If `B` is flat over `A`, then
`H^i(B'/B, M_B) ≃ H^i(A'/A, M) ⊗_A B` for all `i`, `B' = B ⊗_A A'`. -/
@[buffalo "51wmmpHand0-36737"]
def prop_36737_homology [Module.Flat A B] (i : ℕ) :
    B ⊗[A] amitsurH A A' M i ≃ₗ[B] amitsurH B (B ⊗[A] A') (B ⊗[A] M) i :=
  ((((amitsurComplex A A' M).sc i).mapHomologyIso (extScalars A B)).symm ≪≫
    (HomologicalComplex.homologyMapIso (prop_36607_complex A A' M B) i)).toLinearEquiv

variable (A A' M) in
/-- 51wmmpHand0-36737 (10:12:17) [prop] If `B` is faithfully flat over `A`, the exactness of
`0 → M → A' ⊗ M → A' ⊗ A' ⊗ M → ⋯` in all degrees is equivalent to that of the similar sequence
for `B' = B ⊗_A A'` over `B` and `M_B`. -/
@[buffalo "51wmmpHand0-36737"]
theorem prop_36737_faithfullyFlat [Module.FaithfullyFlat A B] :
    (Function.Injective (amitsurD A A' M 0) ∧
      ∀ n, Function.Exact (amitsurD A A' M n) (amitsurD A A' M (n + 1))) ↔
    (Function.Injective (amitsurD B (B ⊗[A] A') (B ⊗[A] M) 0) ∧
      ∀ n, Function.Exact (amitsurD B (B ⊗[A] A') (B ⊗[A] M) n)
        (amitsurD B (B ⊗[A] A') (B ⊗[A] M) (n + 1))) := by
  have key : ∀ n x, amitsurTBaseChange A A' M B (n + 1) ((amitsurD A A' M n).lTensor B x) =
      amitsurD B (B ⊗[A] A') (B ⊗[A] M) n (amitsurTBaseChange A A' M B n x) :=
    amitsurTBaseChange_d B
  refine and_congr ?_ (forall_congr' fun n => ?_)
  · rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective A B]
    have h : ⇑(amitsurD B (B ⊗[A] A') (B ⊗[A] M) 0) ∘ amitsurTBaseChange A A' M B 0 =
        amitsurTBaseChange A A' M B 1 ∘ (amitsurD A A' M 0).lTensor B :=
      funext fun x => (key 0 x).symm
    rw [← (amitsurTBaseChange A A' M B 1).injective.of_comp_iff, ← h]
    exact (amitsurTBaseChange A A' M B 0).toEquiv.injective_comp _
  · rw [← Module.FaithfullyFlat.lTensor_exact_iff_exact A B]
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := (amitsurTBaseChange A A' M B (n + 1)).surjective y
      rw [← key, LinearEquiv.map_eq_zero_iff, h x]
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨_, (key n z).symm⟩
      · rintro ⟨z, hz⟩
        obtain ⟨z, rfl⟩ := (amitsurTBaseChange A A' M B n).surjective z
        rw [← key] at hz
        exact ⟨z, (amitsurTBaseChange A A' M B (n + 1)).injective hz⟩
    · intro h x
      rw [← (amitsurTBaseChange A A' M B (n + 2)).map_eq_zero_iff, key, h]
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨z, rfl⟩ := (amitsurTBaseChange A A' M B n).surjective z
        rw [← key] at hz
        exact ⟨z, (amitsurTBaseChange A A' M B (n + 1)).injective hz⟩
      · rintro ⟨z, rfl⟩
        exact ⟨_, (key n z).symm⟩

end BaseChange

end Amitsur

end

end Buffalo.AG.Part03
