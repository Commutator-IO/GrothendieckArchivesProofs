/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder93
public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
import Grothendieck.Attr

/-!
# Folder 93, pages 193–194: the `p`-curvature modulo `p`, in characteristic `0`

`PCurvatureConjecture` (in `Folder93.lean`) states the Grothendieck–Katz conjecture on an open
subset of the affine line: `A = R[x][1/g]`, `R` a domain of finite type over `ℤ` of
characteristic `0`, `D = d/dx`, `∇ = D + Γ` on `Aⁿ`; the `p`-curvature at `p` is the reduction
modulo `p` of the matrix `Γ_p = curvMat D Γ p`. The results of `Folder93.lean` on the easy
direction and on Cartier's theorem live in characteristic `p`. This file passes from `A` to
`A/pA`, and proves, in characteristic `0` and for almost all `p`:

* `quotDeriv`, `curvMat_map`: a derivation `D` with `D(I) ⊆ I` descends to `A ⧸ I`, and `Γ_k`
  commutes with the reduction; `span_natCast_stable`: `pA` is always stable;
* `iterate_mem_span_of_isLocalization`: on `A = R[x][1/g]` with `D x = 1` and `D R = 0`,
  `Dᵖ a ∈ pA` for every `a` and every prime `p` (`Dᵖ` reduces to a derivation that kills
  `R[x]`, hence its localization);
* `curvMat_mem_span_of_horizontal` (**the easy direction modulo `p`**, rank `n`): if `Dᵖ ≡ 0`
  modulo `p` and an invertible `Y` over `A` is horizontal modulo `p`, then `Γ_p ≡ 0` modulo `p`;
  `pCurvatureVanishesAlmostAll_of_horizontal`: a basis of horizontal sections over `A` itself
  (rational solutions) gives vanishing `p`-curvature at every prime;
* rank one, question b) of page 194 (`∇ = D + a` on `A`, `ω = a dx`): if a multiple `m ω` is
  logarithmic, `D f + m a f = 0` with `f ∈ Aˣ`, then the `p`-curvature vanishes for every
  `p ∤ m` (`curvMat_mem_span_of_kummer`, `pCurvatureVanishesAlmostAll_of_kummer`);
  an algebraic solution `y` with `yᵐ = f ∈ Aˣ` in a differential field extension gives such an
  `f` (`kummer_of_solution`), and then a full set of algebraic solutions
  (`hasAlgebraicSolutions_of_kummer`): for these connections both sides of the conjecture hold;
* the punctured line, `a = c/x` with `D c = 0`: `ψ_p = (cᵖ - c)/xᵖ` in characteristic `p`
  (`pCurvature_const_div`), so `ψ_p ≡ 0` modulo `p` iff `cᵖ ≡ c` modulo `p`
  (`curvMat_const_div_mem_span_iff`), and `c = r/m` rational gives `ψ_p ≡ 0` for every `p ∤ m`
  (`pCurvatureVanishesAlmostAll_const_div`).

`PCurvatureVanishesAlmostAll` and `HasAlgebraicSolutions` are the hypothesis and the conclusion
of `PCurvatureConjecture`, named (`pCurvatureConjecture_iff`).

## Not formalised

* The easy direction for an arbitrary full set of algebraic solutions. The classical proof
  spreads the solutions out over a finite étale `A[1/N]`-algebra `B` stable under `D`, where
  `Dᵖ` still vanishes modulo `p` because a derivation of `B/pB` that kills `A/pA` is zero
  (`Ω_{B/A} = 0`). Given such a `B` the argument is `curvMat_mem_span_of_horizontal` applied over
  `B`; the extension of `D` to `B` and the vanishing of `Ω_{B/A}` are not formalised here.
* The converse in rank one on `ℙ¹ ∖ {points}`. For `a = c/x` it is the arithmetic statement
  « `cᵖ ≡ c` modulo `p` for almost all `p` forces `c ∈ ℚ` », for `c` in a domain of finite type
  over `ℤ` (a consequence of Chebotarev's density theorem), not done here. For general `a` with
  simple poles one needs the same statement for each residue, then that `a = -(1/m) f'/f`.
  Question a) of page 194 (torsion in the Picard group) is empty over the generic fibre, an open
  subset of the affine line over a field having trivial Picard group.
* The algebraic solution `x^{-c}` itself, for `c = r/m`: a field extension of `Frac A`
  containing an `m`-th root of `x^{-r}` to which `D` extends is not constructed here;
  `hasAlgebraicSolutions_of_kummer` takes the field and the extension of `D` as data.

## References

* A. Grothendieck, Folder 93, pages 193–194 (the remark and the question « La réciproque
  est-elle vraie ? », the rank-one questions a) and b)).
* N. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. 18 (1972).
-/

@[expose] public section

namespace Grothendieck.Folder93.GrothendieckKatz

open Grothendieck.Folder93.PCurvature Polynomial

section Quotient

variable {A : Type*} [CommRing A] (D : Derivation ℤ A A) (I : Ideal A)
  (hI : ∀ a ∈ I, D a ∈ I)

/-- The derivation induced by `D` on `A ⧸ I` when `D(I) ⊆ I`. -/
def quotDeriv :
    @Derivation ℤ (A ⧸ I) (A ⧸ I) _ _ _ (Ring.toIntAlgebra _) _ _ :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap (QuotientAddGroup.lift I.toAddSubgroup
      ((Ideal.Quotient.mk I).toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom)
      fun a ha => by simpa [Ideal.Quotient.eq_zero_iff_mem] using hI a ha))
    fun x y => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk I (D (a * b)) = _
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      rfl

theorem quotDeriv_mk (a : A) :
    quotDeriv D I hI (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (D a) := rfl

theorem quotDeriv_iterate_mk (k : ℕ) (a : A) :
    (quotDeriv D I hI)^[k] (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (D^[k] a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, quotDeriv_mk, ih]

/-- The matrices `Γ_k` commute with the reduction modulo `I`. -/
theorem curvMat_map {n : ℕ} (Γ : Matrix (Fin n) (Fin n) A) (k : ℕ) :
    (curvMat D Γ k).map (Ideal.Quotient.mk I) =
      curvMat (quotDeriv D I hI) (Γ.map (Ideal.Quotient.mk I)) k := by
  induction k with
  | zero => exact Matrix.map_one _ (map_zero _) (map_one _)
  | succ k ih =>
    simp only [curvMat]
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, ← ih, Matrix.map_map, Matrix.map_map]
    rfl

/-- The ideal `pA` is stable under every derivation. -/
theorem span_natCast_stable (p : ℕ) :
    ∀ a ∈ Ideal.span {(p : A)}, D a ∈ Ideal.span {(p : A)} := by
  intro a ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, zero_add, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end Quotient

section Reduction

variable {A : Type*} [CommRing A] (D : Derivation ℤ A A) (p : ℕ) [hp : Fact p.Prime]


/-- The derivation `D̄` of `A ⧸ pA`. -/
noncomputable abbrev redD :
    @Derivation ℤ (A ⧸ Ideal.span {(p : A)}) (A ⧸ Ideal.span {(p : A)}) _ _ _
      (Ring.toIntAlgebra _) _ _ :=
  quotDeriv D _ (span_natCast_stable D p)

omit hp in
theorem redD_mk (a : A) :
    redD D p (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (D a) := rfl

omit hp in
theorem redD_iterate_mk (k : ℕ) (a : A) :
    (redD D p)^[k] (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (D^[k] a) :=
  quotDeriv_iterate_mk D _ _ k a

/-- Either `p` is a unit of `A` (and `pA = A`), or `A ⧸ pA` has characteristic `p`. -/
theorem span_eq_top_or_charP :
    Ideal.span {(p : A)} = ⊤ ∨ CharP (A ⧸ Ideal.span {(p : A)}) p := by
  by_cases hu : IsUnit (p : A)
  · exact Or.inl (Ideal.span_singleton_eq_top.2 hu)
  · exact Or.inr (CharP.quotient A p (mem_nonunits_iff.2 hu))

/-- **The easy direction modulo `p`** (pages 193–194), in rank `n`: if `Dᵖ ≡ 0` and an invertible
matrix `Y` has columns horizontal modulo `p`, `D Y + Γ Y ≡ 0`, then `Γ_p ≡ 0` modulo `p`, i.e.
the `p`-curvature of the reduction vanishes. -/
@[montpellier "93, 193–194"]
theorem curvMat_mem_span_of_horizontal (hD : ∀ a, D^[p] a ∈ Ideal.span {(p : A)}) {n : ℕ}
    (Γ Y Z : Matrix (Fin n) (Fin n) A) (hYZ : Y * Z = 1)
    (hY : ∀ i j, (Y.map D + Γ * Y) i j ∈ Ideal.span {(p : A)}) :
    ∀ i j, curvMat D Γ p i j ∈ Ideal.span {(p : A)} := by
  rcases span_eq_top_or_charP p (A := A) with htop | hchar
  · intro i j; rw [htop]; exact Submodule.mem_top
  set π := Ideal.Quotient.mk (Ideal.span {(p : A)})
  have hD' : ∀ x, (redD D p)^[p] x = 0 := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [redD_iterate_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hD a
  have hYZ' : Y.map π * Z.map π = 1 := by
    rw [← Matrix.map_mul, hYZ, Matrix.map_one _ (map_zero _) (map_one _)]
  have hY' : (Y.map π).map (redD D p) + Γ.map π * Y.map π = 0 := by
    have : (Y.map D + Γ * Y).map π = 0 := by
      ext i j; exact Ideal.Quotient.eq_zero_iff_mem.2 (hY i j)
    rw [← this, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_map, Matrix.map_map]
    rfl
  have h0 := curvMat_eq_zero_of_horizontal (redD D p) p hD' _ _ _ hYZ' hY'
  rw [← curvMat_map] at h0
  intro i j
  exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (congrFun h0 i) j)

end Reduction

section Localization

/-- On `A = R[x][1/g]` with `D x = 1` and `D R = 0`, `Dᵖ ≡ 0` modulo `p` for every prime `p`. -/
theorem iterate_mem_span_of_isLocalization {R : Type*} [CommRing R] (g : R[X]) {A : Type*}
    [CommRing A] [Algebra R[X] A] [IsLocalization.Away g A] (D : Derivation ℤ A A)
    (hX : D (algebraMap R[X] A X) = 1)
    (hR : ∀ r : R, D (algebraMap R[X] A (C r)) = 0) (p : ℕ) [hp : Fact p.Prime] (a : A) :
    D^[p] a ∈ Ideal.span {(p : A)} := by
  rcases span_eq_top_or_charP p (A := A) with htop | hchar
  · rw [htop]; exact Submodule.mem_top
  set π := Ideal.Quotient.mk (Ideal.span {(p : A)})
  let δ := pDerivation (redD D p) p
  have hδ : ∀ b, δ (π b) = π (D^[p] b) := fun b => by
    simp only [δ, π]
    rw [pDerivation_apply, redD_iterate_mk]
  obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  have hiter : ∀ b, D b = 0 → D^[p] b = 0 := fun b hb => by
    rw [hm, Function.iterate_succ_apply, hb, Function.iterate_fixed (map_zero D)]
  have hXp : D^[p] (algebraMap R[X] A X) = 0 := by
    rw [hm, Function.iterate_succ_apply, hX, Function.iterate_succ_apply,
      Derivation.map_one_eq_zero, Function.iterate_fixed (map_zero D)]
  have hpol : ∀ q : R[X], δ (π (algebraMap R[X] A q)) = 0 := by
    intro q
    induction q using Polynomial.induction_on with
    | C r => rw [hδ, hiter _ (hR r), map_zero]
    | add q r hq hr => rw [map_add, map_add, map_add, hq, hr, add_zero]
    | monomial k r ih =>
      have hXδ : δ (π (algebraMap R[X] A X)) = 0 := by rw [hδ, hXp, map_zero]
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, Derivation.leibniz, ih, hXδ, smul_zero,
        smul_zero, add_zero]
  obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj g a
  have hu : IsUnit (π (algebraMap R[X] A (g ^ k))) := by
    rw [map_pow]; exact ((IsLocalization.Away.algebraMap_isUnit g).pow k).map π
  have h := congrArg (fun z => δ (π z)) hb
  simp only [map_mul, map_pow, Derivation.leibniz, hpol, smul_eq_mul] at h
  rw [← map_pow π, ← map_pow (algebraMap R[X] A) g k, hpol, mul_zero, zero_add] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hδ]
  exact (hu.mul_right_eq_zero).1 h

end Localization

section Predicates

variable {A : Type} [CommRing A] (D : Derivation ℤ A A) {n : ℕ}

/-- The `p`-curvature of `∇ = D + Γ` vanishes modulo `p` for all but finitely many primes `p`:
the entries of `Γ_p = curvMat D Γ p` lie in `pA` (the hypothesis of `PCurvatureConjecture`). -/
def PCurvatureVanishesAlmostAll (Γ : Matrix (Fin n) (Fin n) A) : Prop :=
  {p : ℕ | p.Prime ∧ ¬ ∀ i j, curvMat D Γ p i j ∈ Ideal.span {(p : A)}}.Finite

/-- `∇ = D + Γ` has a full set of algebraic solutions: a field `L ⊇ A` with a derivation
extending `D` and an invertible matrix `Y` of horizontal columns with entries algebraic over `A`
(the conclusion of `PCurvatureConjecture`). -/
def HasAlgebraicSolutions (Γ : Matrix (Fin n) (Fin n) A) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra A L),
    Function.Injective (algebraMap A L) ∧
    ∃ D' : Derivation ℤ L L, (∀ a, D' (algebraMap A L a) = algebraMap A L (D a)) ∧
      ∃ Y : Matrix (Fin n) (Fin n) L, IsUnit Y.det ∧ (∀ i j, IsAlgebraic A (Y i j)) ∧
        Y.map D' + Γ.map (algebraMap A L) * Y = 0

/-- `PCurvatureConjecture`, written with the two predicates. -/
theorem pCurvatureConjecture_iff : PCurvatureConjecture ↔
    ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R]
      (g : R[X]), g ≠ 0 →
      ∀ (A : Type) [CommRing A] [Algebra R[X] A] [IsLocalization.Away g A]
        (D : Derivation ℤ A A),
      D (algebraMap R[X] A X) = 1 → (∀ r : R, D (algebraMap R[X] A (C r)) = 0) →
      ∀ (n : ℕ) (Γ : Matrix (Fin n) (Fin n) A),
      PCurvatureVanishesAlmostAll D Γ → HasAlgebraicSolutions D Γ :=
  Iff.rfl

end Predicates

section Rational

/-- **Rational solutions** (pages 193–194): on `A = R[x][1/g]`, a basis of horizontal sections
over `A` itself makes the `p`-curvature vanish modulo every prime `p`. -/
@[montpellier "93, 193–194"]
theorem pCurvatureVanishesAlmostAll_of_horizontal {R : Type*} [CommRing R] (g : R[X])
    {A : Type} [CommRing A] [Algebra R[X] A] [IsLocalization.Away g A] (D : Derivation ℤ A A)
    (hX : D (algebraMap R[X] A X) = 1)
    (hR : ∀ r : R, D (algebraMap R[X] A (C r)) = 0) {n : ℕ} (Γ Y Z : Matrix (Fin n) (Fin n) A)
    (hYZ : Y * Z = 1) (hY : Y.map D + Γ * Y = 0) : PCurvatureVanishesAlmostAll D Γ := by
  refine Set.Finite.subset Set.finite_empty fun p ⟨hp, hne⟩ => hne ?_
  have : Fact p.Prime := ⟨hp⟩
  exact curvMat_mem_span_of_horizontal D p (iterate_mem_span_of_isLocalization g D hX hR p)
    Γ Y Z hYZ fun i j => by rw [hY]; exact Ideal.zero_mem _

end Rational

section RankOne

variable {A : Type*} [CommRing A] (D : Derivation ℤ A A)

/-- **Rank one, question b) of page 194, easy direction modulo `p`.** If `m ω` is logarithmic,
`D f + m a f = 0` with `f` a unit, and `Dᵖ ≡ 0` modulo `p`, then the `p`-curvature of `D + a`
vanishes modulo every `p ∤ m`: `f^k` with `k m ≡ 1` is horizontal modulo `p`. -/
@[montpellier "93, 194"]
theorem curvMat_mem_span_of_kummer (p : ℕ) [hp : Fact p.Prime]
    (hD : ∀ a, D^[p] a ∈ Ideal.span {(p : A)}) (a f f' : A) (hf : f * f' = 1) (m : ℕ)
    (hm : ¬ p ∣ m) (h : D f + m * a * f = 0) :
    ∀ i j, curvMat D !![a] p i j ∈ Ideal.span {(p : A)} := by
  obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hm)) hp.out.one_lt
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp at hk
    · omega⟩
  have hmk : ((m * (j + 1) : ℕ) : A) = p * ((m * (j + 1) / p : ℕ) : A) + 1 := by
    conv_lhs => rw [← Nat.div_add_mod (m * (j + 1)) p, hk]
    push_cast; ring
  refine curvMat_mem_span_of_horizontal D p hD !![a] !![f ^ (j + 1)] !![f' ^ (j + 1)]
    (by ext i l; fin_cases i; fin_cases l; simp [← mul_pow, hf])
    fun i l => ?_
  fin_cases i; fin_cases l
  have he : (Matrix.map !![f ^ (j + 1)] D + !![a] * !![f ^ (j + 1)]) 0 0 =
      D (f ^ (j + 1)) + a * f ^ (j + 1) := by simp
  simp only [Fin.zero_eta, Fin.isValue]
  rw [he]
  refine Ideal.mem_span_singleton'.2 ⟨-(a * f ^ (j + 1) * ((m * (j + 1) / p : ℕ) : A)), ?_⟩
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
  push_cast at hmk
  have hDf : D f = -(m * a * f) := eq_neg_of_add_eq_zero_left h
  rw [hDf]
  push_cast
  linear_combination (a * f ^ (j + 1)) * hmk

/-- **Rank one, question b) of page 194, the easy direction.** On `A = R[x][1/g]`, if a nonzero
multiple of `ω = a dx` is logarithmic, `m a = -Df/f` with `f ∈ Aˣ`, the `p`-curvature of `D + a`
vanishes for all `p ∤ m`. -/
@[montpellier "93, 194"]
theorem pCurvatureVanishesAlmostAll_of_kummer {R : Type*} [CommRing R] (g : R[X]) {A : Type}
    [CommRing A] [Algebra R[X] A] [IsLocalization.Away g A] (D : Derivation ℤ A A)
    (hX : D (algebraMap R[X] A X) = 1)
    (hR : ∀ r : R, D (algebraMap R[X] A (C r)) = 0) (a f f' : A) (hf : f * f' = 1) {m : ℕ}
    (hm : m ≠ 0) (h : D f + m * a * f = 0) : PCurvatureVanishesAlmostAll D !![a] := by
  refine (Nat.divisors m).finite_toSet.subset fun p ⟨hp, hne⟩ => ?_
  have : Fact p.Prime := ⟨hp⟩
  refine Nat.mem_divisors.2 ⟨by_contra fun hpm => hne ?_, hm⟩
  exact curvMat_mem_span_of_kummer D p (iterate_mem_span_of_isLocalization g D hX hR p)
    a f f' hf m hpm h

end RankOne

section Kummer

variable {A : Type} [CommRing A] (D : Derivation ℤ A A)

/-- An algebraic solution of Kummer type, `yᵐ = f`, of `D y + a y = 0` in a differential
extension gives `D f + m a f = 0`: `m ω = -df/f` is logarithmic. -/
theorem kummer_of_solution {L : Type} [Field L] [Algebra A L]
    (hinj : Function.Injective (algebraMap A L)) (D' : Derivation ℤ L L)
    (hD' : ∀ a, D' (algebraMap A L a) = algebraMap A L (D a)) (a f : A) (m : ℕ) (y : L)
    (hym : y ^ m = algebraMap A L f) (hy : D' y + algebraMap A L a * y = 0) :
    D f + m * a * f = 0 := by
  apply hinj
  rw [map_zero, map_add, map_mul, map_mul, map_natCast, ← hD', ← hym, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    linear_combination ((m + 1 : ℕ) * y ^ m) * hy

/-- For a connection with a solution of Kummer type, both sides of the conjecture hold: such a
`y` is a full set of algebraic solutions in rank one. -/
theorem hasAlgebraicSolutions_of_kummer {L : Type} [Field L] [Algebra A L]
    (hinj : Function.Injective (algebraMap A L)) (D' : Derivation ℤ L L)
    (hD' : ∀ a, D' (algebraMap A L a) = algebraMap A L (D a)) (a f : A) (hf : IsUnit f)
    {m : ℕ} (hm : m ≠ 0) (y : L) (hym : y ^ m = algebraMap A L f)
    (hy : D' y + algebraMap A L a * y = 0) : HasAlgebraicSolutions D !![a] := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hm] at hym
    exact (hf.map (algebraMap A L)).ne_zero hym.symm
  refine ⟨L, inferInstance, inferInstance, hinj, D', hD', !![y], ?_, fun i j => ?_, ?_⟩
  · simpa [Matrix.det_fin_one] using hy0
  · fin_cases i; fin_cases j
    have : Nontrivial A := (algebraMap A L).domain_nontrivial
    refine ⟨X ^ m - C f, X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) f, ?_⟩
    simp [hym]
  · ext i j; fin_cases i; fin_cases j; simpa [Matrix.mul_apply] using hy

end Kummer

section PuncturedLine

variable {B : Type*} [CommRing B] (D : Derivation ℤ B B)

theorem iterate_inv (x w : B) (hxw : x * w = 1) (hx : D x = 1) (k : ℕ) :
    D^[k] w = (-1) ^ k * (k.factorial : B) * w ^ (k + 1) := by
  have hw : D w = -w ^ 2 := by
    have h := congrArg D hxw
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hx, smul_eq_mul, smul_eq_mul] at h
    linear_combination w * h - D w * hxw
  have hc : ∀ j : ℕ, D ((-1) ^ j * (j.factorial : B)) = 0 := fun j => by
    rw [Derivation.leibniz, Derivation.map_natCast, Derivation.leibniz_pow, map_neg,
      Derivation.map_one_eq_zero]
    simp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hc, Derivation.leibniz_pow, hw,
      Nat.factorial_succ]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast; ring

theorem iterate_const_mul (c : B) (hc : D c = 0) (k : ℕ) (b : B) :
    D^[k] (c * b) = c * D^[k] b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz, hc,
      smul_zero, add_zero, smul_eq_mul, ih]

/-- **The `p`-curvature of `d + c/x`** in characteristic `p`, with `D x = 1`, `x w = 1` and
`D c = 0`: `(c w)ᵖ + D^{p-1}(c w) = (cᵖ - c) wᵖ`. -/
theorem pCurvature_const_div (p : ℕ) [hp : Fact p.Prime] [CharP B p] (x w c : B)
    (hxw : x * w = 1) (hx : D x = 1) (hc : D c = 0) :
    (c * w) ^ p + D^[p - 1] (c * w) = (c ^ p - c) * w ^ p := by
  have hwil : (((p - 1).factorial : ℕ) : B) = -1 := by
    have h := congrArg (ZMod.castHom (dvd_refl p) B) (ZMod.wilsons_lemma (p := p))
    rwa [map_natCast, map_neg, map_one] at h
  have hneg : (-1 : B) ^ (p - 1) = 1 := by
    have h := neg_one_pow_char B p
    rw [← Nat.sub_add_cancel hp.out.one_le, pow_succ] at h
    linear_combination -h
  rw [iterate_const_mul D c hc, iterate_inv D x w hxw hx, Nat.sub_add_cancel hp.out.one_le,
    hwil, hneg, mul_pow]
  ring

variable {A : Type*} [CommRing A] (D : Derivation ℤ A A)

/-- **The punctured line, `a = c/x`.** In characteristic `0`, with `D x = 1`, `x w = 1`,
`D c = 0`: the `p`-curvature of `D + c w` vanishes modulo `p` iff `cᵖ ≡ c` modulo `p`. -/
theorem curvMat_const_div_mem_span_iff (p : ℕ) [hp : Fact p.Prime] (x w c : A)
    (hxw : x * w = 1) (hx : D x = 1) (hc : D c = 0) :
    (∀ i j, curvMat D !![c * w] p i j ∈ Ideal.span {(p : A)}) ↔
      c ^ p - c ∈ Ideal.span {(p : A)} := by
  rcases span_eq_top_or_charP p (A := A) with htop | hchar
  · simp [htop]
  set π := Ideal.Quotient.mk (Ideal.span {(p : A)})
  have hdiag : (!![c * w] : Matrix (Fin 1) (Fin 1) A).map π =
      Matrix.diagonal fun _ => π (c * w) := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hψ : (curvMat D !![c * w] p).map π =
      Matrix.diagonal fun _ => π ((c ^ p - c) * w ^ p) := by
    rw [curvMat_map D _ (span_natCast_stable D p), hdiag, curvMat_diagonal_char, map_mul,
      pCurvature_const_div (redD D p) p (π x) (π w) (π c) (by rw [← map_mul, hxw, map_one])
        (by rw [redD_mk, hx, map_one]) (by rw [redD_mk, hc, map_zero])]
    simp
  have hwu : IsUnit (π w ^ p) := (IsUnit.of_mul_eq_one (π x) (by
    rw [← map_mul, mul_comm, hxw, map_one])).pow p
  constructor
  · intro h
    have h0 := congrFun (congrFun hψ 0) 0
    rw [Matrix.map_apply, Ideal.Quotient.eq_zero_iff_mem.2 (h 0 0)] at h0
    simp only [Matrix.diagonal_apply_eq, map_mul, map_pow] at h0
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hwu.mul_left_eq_zero]
    exact h0.symm
  · intro h i j
    fin_cases i; fin_cases j
    have h0 := congrFun (congrFun hψ 0) 0
    rw [Matrix.map_apply, Matrix.diagonal_apply_eq, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 h, zero_mul] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.1 h0

/-- A rational constant `c = r/m` satisfies `cᵖ ≡ c` modulo every prime `p ∤ m` (Fermat). -/
theorem pow_sub_mem_span_of_rat (p : ℕ) [hp : Fact p.Prime] (c : A) (m : ℕ) (r : ℤ)
    (hcm : (m : A) * c = r) (hm : ¬ p ∣ m) : c ^ p - c ∈ Ideal.span {(p : A)} := by
  rcases span_eq_top_or_charP p (A := A) with htop | hchar
  · rw [htop]; exact Submodule.mem_top
  set π := Ideal.Quotient.mk (Ideal.span {(p : A)})
  set φ := ZMod.castHom (dvd_refl p) (A ⧸ Ideal.span {(p : A)})
  have hmZ : (m : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hmu : IsUnit (π m) := by
    rw [map_natCast, ← map_natCast φ]
    exact (Ne.isUnit hmZ).map φ
  have hm1 : π m ^ (p - 1) = 1 := by
    rw [map_natCast, ← map_natCast φ, ← map_pow, ZMod.pow_card_sub_one_eq_one hmZ, map_one]
  have hr : π r ^ p = π r := by
    rw [map_intCast, ← map_intCast φ, ← map_pow, ZMod.pow_card]
  have hc := congrArg π hcm
  rw [map_mul] at hc
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← (hmu.pow p).mul_right_eq_zero, map_sub, map_pow]
  have hp1 : π m ^ p = π m ^ (p - 1) * π m := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  calc π m ^ p * (π c ^ p - π c) = (π m * π c) ^ p - π m ^ (p - 1) * (π m * π c) := by
        rw [mul_pow, hp1]; ring
    _ = 0 := by rw [hc, hr, hm1]; ring

/-- **The punctured line, `c ∈ ℚ`:** for `a = c/x` with `m c = r`, `m ≠ 0`, the `p`-curvature of
`D + a` vanishes modulo every `p ∤ m`, hence for almost all `p`. -/
theorem pCurvatureVanishesAlmostAll_const_div {A : Type} [CommRing A] (D : Derivation ℤ A A)
    (x w c : A) (hxw : x * w = 1) (hx : D x = 1) (hc : D c = 0) {m : ℕ} (hm : m ≠ 0) (r : ℤ)
    (hcm : (m : A) * c = r) : PCurvatureVanishesAlmostAll D !![c * w] := by
  refine (Nat.divisors m).finite_toSet.subset fun p ⟨hp, hne⟩ => ?_
  have : Fact p.Prime := ⟨hp⟩
  refine Nat.mem_divisors.2 ⟨by_contra fun hpm => hne ?_, hm⟩
  exact (curvMat_const_div_mem_span_iff D p x w c hxw hx hc).2
    (pow_sub_mem_span_of_rat p c m r hcm hpm)

end PuncturedLine

end Grothendieck.Folder93.GrothendieckKatz
