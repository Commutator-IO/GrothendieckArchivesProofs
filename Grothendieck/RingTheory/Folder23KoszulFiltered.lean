/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RingTheory.Folder23Koszul
public import StacksFrontier.RingTheory.Koszul.Quasiregular
import Grothendieck.Attr

/-!
# Folder 23, page 53: Koszul-regular sequences and filtered modules

Page 53 predicts that, in the revision of EGA 0_IV 15, one will be able to replace « partout »
the hypothesis « suite régulière » by « suite Koszul-régulière ». The statement tested here is
EGA 0_IV 15.1.19: let `M` be filtered with `F₀ M = M`, and let `f₁, …, fₙ` be a sequence that is
regular on `gr M`; if the quotient filtrations on `M/(f₁ M + … + fᵢ M)`, `i < n`, are separated,
then the sequence is regular on `M`.

## Main results

* `page53_prediction_fails`: with « Koszul-regular » in place of « regular », the statement is
  false. Over `A = k[t, s]` take `M = A/(s) ⊕ A`, `Fₙ M = tⁿ (A/(s)) ⊕ 0` for `n ≥ 1`, and
  `f = (s, 1 - t)`. The filtrations of `M` and of `M/sM` are separated, `f` is Koszul-regular on
  every piece of `gr M`, and not on `M`.
* `isKoszulRegularOn_of_gr`: the statement is true, for every ring, module and sequence, if the
  filtration of `M` is complete and separated. No separation of the quotients is needed.
* `isKoszulRegularOn_of_gr_of_finite`: in particular it is true for a finite filtration, the first
  of the two cases for which EGA states 15.1.19.
* `isKoszulRegularOn_iff_ker_le_range`, `isKoszulRegularOn_comp_perm`, `relation_coefficient_mem`:
  lemmas on Koszul-regular sequences on a module.

## Sources

The counterexample and the repaired statement are Theorem B of hexagon:2611.01482, a paper
produced by an AI and checked by no person; the Lean proofs are ours.
`isKoszulRegularOn_iff_ker_le_range`, `seqComplexTensorIso`, `isKoszulRegularOn_comp_perm` and
`relation_coefficient_mem` are adapted from private lemmas of the Stacks library
(`StacksFrontier/RingTheory/Koszul/Quasiregular.lean`, see `NOTICE`).

## Not formalised

The second case named by EGA (`A` Noetherian, the `J`-adic filtration of a finite module, `J` in
the radical), where Koszul-regular and regular sequences coincide; the description of `gr (M/fM)`;
the other statements of EGA 0_IV 15.
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder23

open CategoryTheory RingTheory.Sequence
open scoped TensorProduct ExteriorAlgebra Pointwise

universe u v

/-! ### Koszul-regularity on a module, by hand -/

section Koszul

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {r : ℕ}
  {f : Fin r → R}

/-- `f` is Koszul-regular on `M` when the Koszul complex with coefficients in `M` is exact in
every positive degree. -/
theorem isKoszulRegularOn_iff_ker_le_range :
    Koszul.IsKoszulRegularOn f M ↔ ∀ q,
      LinearMap.ker (LinearMap.rTensor M (Koszul.d (Koszul.seqDual f) q)) ≤
        LinearMap.range (LinearMap.rTensor M (Koszul.d (Koszul.seqDual f) (q + 1))) := by
  have key (q : ℕ) : Limits.IsZero ((Koszul.seqComplexTensor f M).homology (q + 1)) ↔
      LinearMap.ker (LinearMap.rTensor M (Koszul.d (Koszul.seqDual f) q)) ≤
        LinearMap.range (LinearMap.rTensor M (Koszul.d (Koszul.seqDual f) (q + 1))) := by
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' _ (q + 2) (q + 1) q (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff_ker_sub_range]
    dsimp only [HomologicalComplex.shortComplexFunctor'_obj_f,
      HomologicalComplex.shortComplexFunctor'_obj_g]
    rw [Koszul.seqComplexTensor_d, Koszul.seqComplexTensor_d]
    rfl
  constructor
  · exact fun h q ↦ (key q).1 (h _ q.succ_ne_zero)
  · rintro h (_ | q) hq
    · exact absurd rfl hq
    · exact (key q).2 (h q)

/-- An isomorphism of Koszul complexes stays one with coefficients in `M`. Adapted from the Stacks
library (`RingTheory/Koszul/Quasiregular.lean`, where it is private). -/
def seqComplexTensorIso (M : Type v) [AddCommGroup M] [Module R M] {f g : Fin r → R}
    (e : Koszul.seqComplex f ≅ Koszul.seqComplex g) :
    Koszul.seqComplexTensor f M ≅ Koszul.seqComplexTensor g M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (((HomologicalComplex.eval _ _ n).mapIso e).toLinearEquiv.rTensor M).toModuleIso) (by
      intro i j hij
      obtain rfl : j + 1 = i := hij
      rw [Koszul.seqComplexTensor_d, Koszul.seqComplexTensor_d]
      apply ModuleCat.hom_ext
      have h : Koszul.d (Koszul.seqDual g) j ∘ₗ (e.hom.f (j + 1)).hom =
          (e.hom.f j).hom ∘ₗ Koszul.d (Koszul.seqDual f) j := by
        have := congrArg ModuleCat.Hom.hom (e.hom.comm (j + 1) j)
        rwa [Koszul.seqComplex_d, Koszul.seqComplex_d] at this
      exact (LinearMap.rTensor_comp M _ _).symm.trans
        ((congrArg (LinearMap.rTensor M) h).trans (LinearMap.rTensor_comp M _ _)))

/-- Koszul-regularity on a module does not depend on the order of the sequence. Adapted from the
Stacks library (`isH1RegularOn_comp_perm`, private there and for `H₁` only). -/
theorem isKoszulRegularOn_comp_perm (hf : Koszul.IsKoszulRegularOn f M)
    (e : Equiv.Perm (Fin r)) : Koszul.IsKoszulRegularOn (f ∘ e) M := by
  have hu : IsUnit (e.permMatrix R) :=
    .of_mul_eq_one (e⁻¹.permMatrix R) (by rw [← Matrix.permMatrix_mul]; simp)
  obtain ⟨E⟩ := Koszul.seqComplex_mulVec_iso f (e.permMatrix R) hu
  rw [Matrix.permMatrix_mulVec] at E
  exact fun i hi ↦ (hf i hi).of_iso
    ((HomologicalComplex.homologyFunctor _ _ i).mapIso (seqComplexTensorIso M E)).symm

/-- A relation `∑ f_j a_j = 0` in `M` has its `i`-th coefficient in `I M`, for any ideal `I`
containing the `f_j` with `j ≠ i`, when `f` is Koszul-regular on `M`. Adapted from the Stacks
library (`relation_coefficient_mem`, private there). -/
theorem relation_coefficient_mem (hf : Koszul.IsKoszulRegularOn f M) (a : Fin r → M)
    (ha : ∑ j, f j • a j = 0) (i : Fin r) (I : Ideal R) (hI : ∀ j, j ≠ i → f j ∈ I) :
    a i ∈ I • (⊤ : Submodule R M) := by
  classical
  have hrel {b : Fin r → R} (hb : b ∈ Koszul.relSpan f) : b i ∈ I := by
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨⟨j, k⟩, rfl⟩ := hb
      by_cases hj : j = i <;> by_cases hk : k = i
      · subst j; subst k; simp [Koszul.trivRel]
      · subst j; simpa [Koszul.trivRel_apply, Ne.symm hk] using I.neg_mem (hI k hk)
      · subst k; simpa [Koszul.trivRel_apply, Ne.symm hj] using hI j hj
      · simp [Koszul.trivRel_apply, Ne.symm hj, Ne.symm hk]
    | zero => exact I.zero_mem
    | add b c _ _ hb hc => exact I.add_mem hb hc
    | smul c b _ hb => exact I.smul_mem c hb
  let e := exteriorPower.oneEquiv R (Fin r → R)
  let c : (⋀[R]^1 (Fin r → R)) ⊗[R] M →ₗ[R] M :=
    (TensorProduct.lid R M).toLinearMap ∘ₗ
      LinearMap.rTensor M ((LinearMap.proj i) ∘ₗ e.toLinearMap)
  let x : (⋀[R]^1 (Fin r → R)) ⊗[R] M :=
    ∑ j, e.symm (Pi.single j 1) ⊗ₜ[R] a j
  have hx : x ∈ LinearMap.ker (LinearMap.rTensor M (Koszul.d (Koszul.seqDual f) 0)) := by
    rw [LinearMap.mem_ker]
    apply ((exteriorPower.zeroEquiv R (Fin r → R)).rTensor M).injective
    apply (TensorProduct.lid R M).injective
    simpa [x, Koszul.zeroEquiv_d_zero, e, ← Finset.sum_smul] using ha
  obtain ⟨z, hz⟩ := isKoszulRegularOn_iff_ker_le_range.1 hf 0 hx
  have hcx : c x = a i := by
    simp [c, x, e, Pi.single_apply]
  rw [← hcx, ← hz]
  clear hz hx
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simpa only [map_add] using Submodule.add_mem _ hz hw
  | tmul z m =>
    change (e (Koszul.d (Koszul.seqDual f) 1 z)) i • m ∈ _
    apply Submodule.smul_mem_smul
    · apply hrel
      rw [← Koszul.map_range_d_one]
      exact ⟨_, ⟨z, rfl⟩, rfl⟩
    · exact Submodule.mem_top

/-- A weakly regular pair, in either order, is Koszul-regular. -/
theorem isKoszulRegularOn_pair_swap {a b : R} (h : IsWeaklyRegular M [b, a]) :
    Koszul.IsKoszulRegularOn ![a, b] M := by
  have h1 : Koszul.IsKoszulRegularOn ![b, a] M :=
    Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular.1 (by simpa using h)
  have h2 : ![b, a] ∘ Equiv.swap (0 : Fin 2) 1 = ![a, b] := by
    ext i
    fin_cases i <;> simp
  exact h2 ▸ isKoszulRegularOn_comp_perm h1 _

end Koszul

/-! ### The counterexample -/

section Counterexample

open Polynomial
open scoped Polynomial.Bivariate

variable (k : Type u) [Field k]

/-- `N = k[t, s]/(s)`. -/
abbrev LineModule : Type u := k[X][Y] ⧸ Ideal.span {(Y : k[X][Y])}

/-- `N = k[t, s]/(s) → k[t]`. -/
def toPoly : LineModule k →+* k[X] :=
  Ideal.Quotient.lift _ (evalRingHom 0) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp)

variable {k}

theorem toPoly_injective : Function.Injective (toPoly k) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_dvd_iff,
    coeff_zero_eq_eval_zero]
  exact ha

theorem toPoly_smul (p : k[X][Y]) (n : LineModule k) :
    toPoly k (p • n) = p.eval 0 * toPoly k n := by
  rw [Algebra.smul_def, map_mul]
  rfl

theorem Y_smul_line (n : LineModule k) : (Y : k[X][Y]) • n = 0 :=
  toPoly_injective (by rw [toPoly_smul, map_zero, eval_X, zero_mul])

variable (k)

/-- `M = N ⊕ A`, for `A = k[t, s]` and `N = A/(s)`. -/
abbrev FilteredModule : Type u := LineModule k × k[X][Y]

/-- The filtration `F₀ M = M`, `Fₙ M = tⁿ N ⊕ 0` for `n ≥ 1`. -/
def filt : ℕ → Submodule k[X][Y] (FilteredModule k)
  | 0 => ⊤
  | n + 1 => ((C X : k[X][Y]) ^ (n + 1) • (⊤ : Submodule k[X][Y] (LineModule k))).prod ⊥

variable {k}

theorem mem_filt_succ {n : ℕ} {m : FilteredModule k} :
    m ∈ filt k (n + 1) ↔ (∃ z, (C X : k[X][Y]) ^ (n + 1) • z = m.fst) ∧ m.snd = 0 := by
  rw [filt, Submodule.mem_prod, Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem filt_succ_le (n : ℕ) : filt k (n + 1) ≤ filt k n := by
  cases n with
  | zero => exact le_top
  | succ n =>
    intro m hm
    rw [mem_filt_succ] at hm ⊢
    obtain ⟨⟨z, hz⟩, h⟩ := hm
    exact ⟨⟨(C X : k[X][Y]) • z, by rw [← hz, smul_smul, pow_succ _ (n + 1)]⟩, h⟩

theorem filt_antitone : Antitone (filt k) := antitone_nat_of_succ_le filt_succ_le

theorem line_eq_zero {n : LineModule k} (h : ∀ i, ∃ z, (C X : k[X][Y]) ^ (i + 1) • z = n) :
    n = 0 := by
  apply toPoly_injective
  rw [map_zero]
  ext d
  obtain ⟨z, hz⟩ := h d
  rw [← hz, toPoly_smul, coeff_zero]
  simp [coeff_X_pow_mul']

/-- The filtration of `M` is separated. -/
theorem iInf_filt : ⨅ n, filt k n = ⊥ := by
  rw [eq_bot_iff]
  intro m hm
  rw [Submodule.mem_iInf] at hm
  exact Prod.ext (line_eq_zero fun i ↦ (mem_filt_succ.1 (hm (i + 1))).1)
    (mem_filt_succ.1 (hm 1)).2

/-- The filtration of `M/sM` is separated. -/
theorem iInf_filt_sup :
    ⨅ n, (filt k n ⊔ (Y : k[X][Y]) • ⊤) = (Y : k[X][Y]) • (⊤ : Submodule k[X][Y] _) := by
  apply le_antisymm
  · intro m hm
    rw [Submodule.mem_iInf] at hm
    have key (n : ℕ) : (∃ z, (C X : k[X][Y]) ^ (n + 1) • z = m.fst) ∧ ∃ p, Y * p = m.snd := by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hm (n + 1))
      obtain ⟨⟨z, hz⟩, h⟩ := mem_filt_succ.1 ha
      obtain ⟨c, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hb
      exact ⟨⟨z, by simpa [Y_smul_line] using hz⟩, c.snd, by simp [h]⟩
    obtain ⟨p, hp⟩ := (key 0).2
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨(0, p), Submodule.mem_top, Prod.ext (by
      simpa using (line_eq_zero fun i ↦ (key i).1).symm) hp⟩
  · exact le_iInf fun n ↦ le_sup_right

/-- `s p ∈ (1 - t) A` implies
`p ∈ (1 - t) A`. -/
theorem exists_of_Y_mul_eq {p q : k[X][Y]} (h : Y * p = (1 - C X) * q) :
    ∃ r, p = (1 - C X) * r := by
  have hC : (1 - C X : k[X][Y]) = C (1 - X) := by simp
  rw [hC] at h ⊢
  refine (C_dvd_iff_dvd_coeff _ p).2 fun i ↦ ⟨q.coeff (i + 1), ?_⟩
  have := congrArg (fun p ↦ p.coeff (i + 1)) h
  simpa only [coeff_X_mul, coeff_C_mul] using this

theorem one_sub_ne_zero : (1 - C X : k[X][Y]) ≠ 0 := by
  have hC : (1 - C X : k[X][Y]) = C (1 - X) := by simp
  rw [hC, Ne, C_eq_zero, sub_eq_zero]
  intro h
  simpa using congrArg (fun p ↦ p.coeff 0) h

/-- The pieces `Fₙ M/Fₙ₊₁ M` of the associated graded module. -/
abbrev Gr {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (n : ℕ) : Type _ :=
  F n ⧸ (F (n + 1)).submoduleOf (F n)

/-- `(s, 1 - t)` is Koszul-regular on every piece of the graded module. -/
theorem isKoszulRegularOn_gr (n : ℕ) :
    Koszul.IsKoszulRegularOn ![(Y : k[X][Y]), 1 - C X] (Gr (filt k) n) := by
  apply isKoszulRegularOn_pair_swap
  rw [isWeaklyRegular_pair_iff]
  have hmk (m : filt k n) : (Submodule.Quotient.mk m : Gr (filt k) n) = 0 ↔
      (m : FilteredModule k) ∈ filt k (n + 1) := by
    rw [Submodule.Quotient.mk_eq_zero]
    rfl
  cases n with
  | succ n =>
    have ht (q : Gr (filt k) (n + 1)) : (1 - C X : k[X][Y]) • q = q := by
      induction q using Submodule.Quotient.induction_on with
      | H m =>
        rw [sub_smul, one_smul, sub_eq_self, ← Submodule.Quotient.mk_smul, hmk, mem_filt_succ]
        obtain ⟨⟨z, hz⟩, h⟩ := mem_filt_succ.1 m.property
        exact ⟨⟨z, by simp [← hz, smul_smul, pow_succ']⟩, by simp [h]⟩
    exact ⟨fun m hm ↦ by rwa [ht] at hm, fun m _ _ ↦ ⟨m, (ht m).symm⟩⟩
  | zero =>
    constructor
    · intro q hq
      induction q using Submodule.Quotient.induction_on with
      | H m =>
        rw [← Submodule.Quotient.mk_smul, hmk, mem_filt_succ] at hq
        obtain ⟨⟨z, hz⟩, h⟩ := hq
        rw [hmk, mem_filt_succ]
        refine ⟨⟨z + (m : FilteredModule k).fst, ?_⟩, ?_⟩
        · rw [smul_add, hz]
          simp [sub_smul]
        · exact (mul_eq_zero.1 h).resolve_left one_sub_ne_zero
    · intro q q' e
      induction q using Submodule.Quotient.induction_on with
      | H m =>
      induction q' using Submodule.Quotient.induction_on with
      | H m' =>
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
          ← Submodule.Quotient.mk_sub, hmk, mem_filt_succ] at e
        obtain ⟨r, hr⟩ := exists_of_Y_mul_eq (sub_eq_zero.1 e.2)
        refine ⟨Submodule.Quotient.mk ⟨((m : FilteredModule k).fst, r), Submodule.mem_top⟩, ?_⟩
        rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, hmk,
          mem_filt_succ]
        exact ⟨⟨(m : FilteredModule k).fst, by simp [sub_smul]⟩, by simp [hr]⟩

/-- `(s, 1 - t)` is not Koszul-regular on `M`: `s` kills `(1, 0)`, which is not in `(1 - t) M`. -/
theorem not_isKoszulRegularOn_filteredModule :
    ¬ Koszul.IsKoszulRegularOn ![(Y : k[X][Y]), 1 - C X] (FilteredModule k) := by
  intro h
  have h0 := relation_coefficient_mem h ![(1, 0), 0]
    (by simp [Fin.sum_univ_two, Y_smul_line]) 0 (Ideal.span {1 - C X}) (by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact Ideal.mem_span_singleton_self _)
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h0
  obtain ⟨z, -, hz⟩ := h0
  have h1 := congrArg (fun m : FilteredModule k ↦ (toPoly k m.fst).eval 1) hz
  simp [toPoly_smul] at h1

/-- **Page 53.** « je prévois que l'on pourra également y remplacer partout les hypothèses
« suite régulière », par l'hypothèse plus faible et plus maniable « suite Koszul-régulière » ».
For EGA 0_IV 15.1.19 this fails, already for two elements: the hypotheses on the filtration are
those of EGA, `f` is Koszul-regular on the graded module and not on `M`. -/
@[montpellier "23, 53"]
theorem page53_prediction_fails (k : Type u) [Field k] :
    ∃ (A : Type u) (_ : CommRing A) (M : Type u) (_ : AddCommGroup M) (_ : Module A M)
      (F : ℕ → Submodule A M) (f₁ f₂ : A), Nonempty (k →+* A) ∧ Antitone F ∧ F 0 = ⊤ ∧
      ⨅ n, F n = ⊥ ∧ ⨅ n, (F n ⊔ f₁ • ⊤) = f₁ • (⊤ : Submodule A M) ∧
      (∀ n, Koszul.IsKoszulRegularOn ![f₁, f₂] (Gr F n)) ∧
      ¬ Koszul.IsKoszulRegularOn ![f₁, f₂] M :=
  ⟨k[X][Y], inferInstance, FilteredModule k, inferInstance, inferInstance, filt k, Y, 1 - C X,
    ⟨C.comp C⟩, filt_antitone, rfl, iInf_filt, iInf_filt_sup, isKoszulRegularOn_gr,
    not_isKoszulRegularOn_filteredModule⟩

end Counterexample

/-! ### The repair: complete filtrations -/

section Complete

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- A descending filtration `F` of `M` is complete and separated: `M → lim M/Fₙ M` is
bijective. -/
structure IsCompleteFiltration (F : ℕ → Submodule R M) : Prop where
  /-- The filtration is separated. -/
  separated : ⨅ n, F n = ⊥
  /-- A sequence that is Cauchy for the filtration has a limit. -/
  exists_limit (x : ℕ → M) : (∀ n, x (n + 1) - x n ∈ F n) → ∃ l, ∀ n, l - x n ∈ F n

variable (F : ℕ → Submodule R M) (K : Type*) [AddCommGroup K] [Module R K]

/-- The filtration of `K ⊗ M` induced by the filtration of `M`, for a free module `K`: the
elements all of whose coordinates are in `Fₙ M`. -/
def tensorFilt (n : ℕ) : Submodule R (K ⊗[R] M) where
  carrier := {z | ∀ φ : K →ₗ[R] R, TensorProduct.lid R M (φ.rTensor M z) ∈ F n}
  zero_mem' φ := by simp
  add_mem' ha hb φ := by simpa using add_mem (ha φ) (hb φ)
  smul_mem' c z hz φ := by simpa using (F n).smul_mem c (hz φ)

variable {F K}

theorem mem_tensorFilt {n : ℕ} {z : K ⊗[R] M} : z ∈ tensorFilt F K n ↔
    ∀ φ : K →ₗ[R] R, TensorProduct.lid R M (φ.rTensor M z) ∈ F n := Iff.rfl

theorem rTensor_mem_tensorFilt {L : Type*} [AddCommGroup L] [Module R L] (d : K →ₗ[R] L) {n : ℕ}
    {z : K ⊗[R] M} (hz : z ∈ tensorFilt F K n) : d.rTensor M z ∈ tensorFilt F L n := fun φ ↦ by
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  exact hz _

variable {ι : Type*} [Finite ι] (b : Module.Basis ι R K)

include b

omit [Finite ι] in
/-- An element of `K ⊗ M` is the sum of its coordinates. -/
theorem exists_eq_sum_tmul [Fintype ι] (z : K ⊗[R] M) :
    z = ∑ i, b i ⊗ₜ TensorProduct.lid R M ((b.coord i).rTensor M z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    conv_lhs => rw [hz, hw]
    simp [TensorProduct.tmul_add, Finset.sum_add_distrib]
  | tmul x m =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Module.Basis.coord_apply,
      ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]

theorem eq_zero_of_mem_tensorFilt (hF : ⨅ n, F n = ⊥) {z : K ⊗[R] M}
    (hz : ∀ n, z ∈ tensorFilt F K n) : z = 0 := by
  cases nonempty_fintype ι
  rw [exists_eq_sum_tmul b z]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have : TensorProduct.lid R M ((b.coord i).rTensor M z) ∈ ⨅ n, F n :=
    (Submodule.mem_iInf _).2 fun n ↦ hz n _
  rw [hF, Submodule.mem_bot] at this
  rw [this, TensorProduct.tmul_zero]

theorem exists_limit_tensorFilt (hF : IsCompleteFiltration F) (x : ℕ → K ⊗[R] M)
    (hx : ∀ n, x (n + 1) - x n ∈ tensorFilt F K n) :
    ∃ l, ∀ n, l - x n ∈ tensorFilt F K n := by
  cases nonempty_fintype ι
  have h (i : ι) := hF.exists_limit (fun n ↦ TensorProduct.lid R M ((b.coord i).rTensor M (x n)))
    fun n ↦ by simpa using hx n (b.coord i)
  choose l hl using h
  refine ⟨∑ i, b i ⊗ₜ l i, fun n φ ↦ ?_⟩
  have e : ∑ i, b i ⊗ₜ l i - x n =
      ∑ i, b i ⊗ₜ (l i - TensorProduct.lid R M ((b.coord i).rTensor M (x n))) := by
    conv_lhs => rw [exists_eq_sum_tmul b (x n)]
    simp only [TensorProduct.tmul_sub, Finset.sum_sub_distrib]
  rw [e]
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  exact Submodule.sum_mem _ fun i _ ↦ (F n).smul_mem _ (hl i n)

/-- An element of the `n`-th step of `K ⊗ M` comes from `K ⊗ Fₙ M`. -/
theorem exists_lift_of_mem_tensorFilt {n : ℕ} {z : K ⊗[R] M} (hz : z ∈ tensorFilt F K n) :
    ∃ w : K ⊗[R] F n, (F n).subtype.lTensor K w = z := by
  cases nonempty_fintype ι
  refine ⟨∑ i, b i ⊗ₜ ⟨_, hz (b.coord i)⟩, ?_⟩
  rw [map_sum]
  exact (exists_eq_sum_tmul b z).symm

omit b in
/-- If the image of `w ∈ K ⊗ Fₙ M` in `K ⊗ grₙ M` is zero, then `w` is in the next step. -/
theorem mem_tensorFilt_succ {n : ℕ} (w : K ⊗[R] F n)
    (hw : ((F (n + 1)).submoduleOf (F n)).mkQ.lTensor K w = 0) :
    (F n).subtype.lTensor K w ∈ tensorFilt F K (n + 1) := fun φ ↦ by
  have h1 {N : Type v} [AddCommGroup N] [Module R N] (g : F n →ₗ[R] N) :
      TensorProduct.lid R N (φ.rTensor N (g.lTensor K w)) =
        g (TensorProduct.lid R (F n) (φ.rTensor (F n) w)) := by
    clear hw
    induction w using TensorProduct.inductionOn with
    | add a b ha hb => simp [ha, hb]
    | tmul a b => simp
  rw [h1]
  have h2 := h1 ((F (n + 1)).submoduleOf (F n)).mkQ
  rw [hw, map_zero, map_zero, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
  exact h2

omit b in
/-- **The repaired statement of page 53.** If `M` has a complete and separated filtration and `f`
is Koszul-regular on every piece of the associated graded module, then `f` is Koszul-regular on
`M`. No hypothesis on the ring or on the sequence. -/
@[montpellier "23, 53"]
theorem isKoszulRegularOn_of_gr {F : ℕ → Submodule R M} (hF : IsCompleteFiltration F)
    (h0 : F 0 = ⊤) {r : ℕ} {f : Fin r → R} (h : ∀ n, Koszul.IsKoszulRegularOn f (Gr F n)) :
    Koszul.IsKoszulRegularOn f M := by
  rw [isKoszulRegularOn_iff_ker_le_range]
  intro q x hx
  rw [LinearMap.mem_ker] at hx
  let B (p : ℕ) := (Pi.basisFun R (Fin r)).exteriorPower p
  let d (p : ℕ) := Koszul.d (Koszul.seqDual f) p
  -- one step of the approximation
  have step (n : ℕ) (z : ⋀[R]^(q + 1) (Fin r → R) ⊗[R] M) (hz : z ∈ tensorFilt F _ n)
      (hdz : (d q).rTensor M z = 0) : ∃ y ∈ tensorFilt F (⋀[R]^(q + 1 + 1) (Fin r → R)) n,
      z - (d (q + 1)).rTensor M y ∈ tensorFilt F _ (n + 1) := by
    obtain ⟨w, rfl⟩ := exists_lift_of_mem_tensorFilt (B (q + 1)) hz
    have hw : (d q).rTensor (F n) w = 0 := by
      refine Module.Flat.lTensor_preserves_injective_linearMap (M := ⋀[R]^q (Fin r → R))
        (F n).subtype (F n).injective_subtype ?_
      rw [map_zero, ← hdz, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
    let π := ((F (n + 1)).submoduleOf (F n)).mkQ
    obtain ⟨y', hy'⟩ := isKoszulRegularOn_iff_ker_le_range.1 (h n) q
      (show π.lTensor _ w ∈ _ by
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
          ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
        exact (congrArg _ hw).trans (map_zero _))
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective _) y'
    refine ⟨(F n).subtype.lTensor _ y, fun φ ↦ ?_, ?_⟩
    · rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
      generalize φ.rTensor (F n) y = t
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simpa using add_mem ha hb
      | tmul a b => simpa using (F n).smul_mem a b.property
    · have e : (F n).subtype.lTensor _ w -
          (d (q + 1)).rTensor M ((F n).subtype.lTensor _ y) =
          (F n).subtype.lTensor _ (w - (d (q + 1)).rTensor (F n) y) := by
        rw [map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
          LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
      rw [e]
      refine mem_tensorFilt_succ _ ?_
      rw [map_sub, sub_eq_zero, ← LinearMap.comp_apply (LinearMap.lTensor _ _),
        LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
      exact hy'.symm
  have hd (y) : (d q).rTensor M ((d (q + 1)).rTensor M y) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, Koszul.d_comp_d,
      LinearMap.rTensor_zero, LinearMap.zero_apply]
  -- the successive approximations
  let P (n : ℕ) := {y : ⋀[R]^(q + 1 + 1) (Fin r → R) ⊗[R] M //
    x - (d (q + 1)).rTensor M y ∈ tensorFilt F _ n}
  have next (n : ℕ) (y : P n) : ∃ y' : P (n + 1), y'.val - y.val ∈ tensorFilt F _ n := by
    obtain ⟨z, hz, hz'⟩ := step n _ y.property (by rw [map_sub, hx, hd, sub_zero])
    exact ⟨⟨y.val + z, by rwa [map_add, ← sub_sub]⟩, by simpa using hz⟩
  choose g hg using next
  let s : (n : ℕ) → P n := fun n ↦ Nat.rec ⟨0, fun φ ↦ by rw [h0]; trivial⟩ g n
  obtain ⟨y, hy⟩ := exists_limit_tensorFilt (B (q + 1 + 1)) hF (fun n ↦ (s n).val)
    fun n ↦ hg n (s n)
  refine ⟨y, (sub_eq_zero.1 (eq_zero_of_mem_tensorFilt (B (q + 1)) hF.separated fun n ↦ ?_)).symm⟩
  have := sub_mem (s n).property (rTensor_mem_tensorFilt (d (q + 1)) (hy n))
  rwa [map_sub, sub_sub_sub_cancel_right] at this

omit b in
/-- A finite filtration is complete and separated. -/
theorem isCompleteFiltration_of_eq_bot {F : ℕ → Submodule R M} (hF : Antitone F) {N : ℕ}
    (hN : F N = ⊥) : IsCompleteFiltration F where
  separated := eq_bot_iff.2 ((iInf_le F N).trans hN.le)
  exists_limit x hx := by
    have h (n i : ℕ) : x (n + i) - x n ∈ F n := by
      induction i with
      | zero => simp
      | succ i ih => simpa [add_assoc] using add_mem (hF (Nat.le_add_right n i) (hx (n + i))) ih
    refine ⟨x N, fun n ↦ ?_⟩
    rcases le_total n N with hn | hn
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact h n i
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
      have := h N i
      rw [hN, Submodule.mem_bot, sub_eq_zero] at this
      simp [this]

omit b in
/-- EGA 0_IV 15.1.19 with « Koszul-regular » in place of « regular », for a finite filtration. -/
@[montpellier "23, 53"]
theorem isKoszulRegularOn_of_gr_of_finite {F : ℕ → Submodule R M} (hF : Antitone F) (h0 : F 0 = ⊤)
    {N : ℕ} (hN : F N = ⊥) {r : ℕ} {f : Fin r → R}
    (h : ∀ n, Koszul.IsKoszulRegularOn f (Gr F n)) : Koszul.IsKoszulRegularOn f M :=
  isKoszulRegularOn_of_gr (isCompleteFiltration_of_eq_bot hF hN) h0 h

end Complete
end Grothendieck.Folder23
