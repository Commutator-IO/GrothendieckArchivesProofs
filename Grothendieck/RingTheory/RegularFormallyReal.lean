/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import StacksFrontier.RingTheory.RegularLocalRing.Basic
public import StacksFrontier.RingTheory.RegularLocalRing.MaximalCohenMacaulay

/-!
# A regular local ring with a real residue field has a real fraction field

Let `A` be a regular local ring whose residue field `k` is orderable (formally real). Then the
fraction field `K` of `A` is orderable. This is the field-theoretic key lemma of the regular
refinement of the lower bound `cd_r(K) ≥ cd_r(k) + dim A` on p. 22 of Grothendieck's Montpellier
folder 31 (`OpenProblems.EtaleCohomology.LowerBoundRegular`): with `K` orderable,
`cd_2(K) = ∞` by Artin–Schreier, so the real-field exception (b) disappears for regular `A`. The
étale statement itself is not proved here: it needs, besides this lemma, the identification of
the étale cohomology of `Spec K` with Galois cohomology, `cd_2 = ∞` for orderable fields, and the
case of non-orderable `k` (SGA 4 X 2.4 and its refinements), none of which is formalised.

The source is Theorem 2.1(3) of the machine note HUA-Q02 (Kokuno, AI-produced, checked by no
person, not published), whose first proof lifts an ordering along a regular system of
parameters through the discrete valuation rings `(A ⧸ (t₁, …, tᵢ))_(tᵢ₊₁)` (the discrete case of
the Baer–Krull theorem). We follow the same induction on `dim A`, cutting by one regular
parameter `x ∈ 𝔪 ∖ 𝔪²` at a time, but we replace the lifting of orderings by a descent on sums
of squares that needs no localisation: if `A` is a noetherian domain, `f` is not a unit and
`A ⧸ (f)` is formally real, then a relation `a² + s = 0` (`s` a sum of squares) forces `f ∣ a`
and `f² ∣ s` with `s / f²` again a sum of squares, hence `a ∈ ⋂ₙ (fⁿ) = 0` by Krull's
intersection theorem. Formally real is Mathlib's `IsFormallyReal` (equivalent to orderable for
fields, by Artin–Schreier). All of this is the edition's complement; no statement here is
Grothendieck's.

## Main results

* `isFormallyReal_of_injective`: formal reality pulls back along an injective ring morphism.
* `isFormallyReal_of_isFractionRing`: a formally real domain has a formally real fraction field.
* `isFormallyReal_of_quotient_span_singleton`: a noetherian domain `A` with a non-unit `f` such
  that `A ⧸ (f)` is formally real is formally real.
* `isFormallyReal_fractionRing_of_isDiscreteValuationRing`: a discrete valuation ring with formally
  real residue field has a formally real fraction field (the discrete Baer–Krull lift).
* `isFormallyReal_of_isRegularLocalRing`: a regular local ring with formally real residue field is
  formally real.
* `isFormallyReal_fractionRing_of_isRegularLocalRing`: the note's Theorem 2.1(3), field part: its
  fraction field is formally real.
* `isSumSq_neg_one_of_henselianLocalRing`: the note's Lemma 3.1, in a henselian local ring whose
  residue field is not formally real, `-1` is a sum of squares.

## Not formalised

* The cohomological conclusion `cd_2(K) = ∞` of the note's Theorem 2.1(3), hence
  `LowerBoundRegular` itself (see above).
* The note's second proof, through the completion and Cohen's structure theorem.
* An ordering of `K` extending a given ordering of `k` (Baer–Krull proper): only the existence of
  an ordering, in the form of formal reality, is proved.

## References

* Kokuno, HUA-Q02 (unpublished machine note, AI-produced, checked by no person), Theorem 2.1(3)
  and Lemma 3.1
* M. Hua, hexagon:2612.00854, Problem 2, pp. 440–441
* R. Baer, *Über nicht-archimedisch geordnete Körper* (1927); W. Krull, *Allgemeine
  Bewertungstheorie* (1932)
* Stacks Project, Tags 00NP, 00NQ
-/

@[expose] public section

open IsLocalRing Polynomial

namespace Grothendieck.RegularFormallyReal

section General

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The image of a sum of squares by a ring morphism is a sum of squares. -/
theorem isSumSq_map (φ : R →+* S) {s : R} (hs : IsSumSq s) : IsSumSq (φ s) := by
  induction hs with
  | zero => simp
  | sq_add a _ ih => rw [map_add, map_mul]; exact .sq_add _ ih

/-- In a formally real ring, `a * a + s = 0` with `s` a sum of squares forces `a = 0`. -/
theorem eq_zero_of_mul_self_add_eq_zero [IsFormallyReal R] {a s : R} (hs : IsSumSq s)
    (h : a * a + s = 0) : a = 0 := by
  have h2 : a * a = 0 := IsFormallyReal.eq_zero_of_add_right (.mul_self a) hs h
  exact IsReduced.eq_zero a ⟨2, by rw [pow_two, h2]⟩

/-- Formal reality pulls back along an injective ring morphism. -/
theorem isFormallyReal_of_injective [IsFormallyReal S] (φ : R →+* S)
    (hφ : Function.Injective φ) : IsFormallyReal R :=
  IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add fun {s a} hs h ↦ by
    refine hφ ?_
    rw [map_zero]
    exact eq_zero_of_mul_self_add_eq_zero (isSumSq_map φ hs)
      (by rw [← map_mul, ← map_add, h, map_zero])

/-- A formally real domain has a formally real fraction field. -/
theorem isFormallyReal_of_isFractionRing (A K : Type*) [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [IsFormallyReal A] : IsFormallyReal K := by
  have key : ∀ s : K, IsSumSq s → ∃ d t : A, d ≠ 0 ∧ IsSumSq t ∧
      algebraMap A K t = algebraMap A K d * algebraMap A K d * s := by
    intro s hs
    induction hs with
    | zero => exact ⟨1, 0, one_ne_zero, .zero, by simp⟩
    | sq_add a _ ih =>
      obtain ⟨d, t, hd, ht, hdt⟩ := ih
      obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := A) a
      have hy' : algebraMap A K y ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
      refine ⟨y * d, x * d * (x * d) + y * y * t,
        mul_ne_zero (nonZeroDivisors.ne_zero hy) hd, .sq_add _ ((IsSumSq.mul_self y).mul ht), ?_⟩
      simp only [map_add, map_mul, hdt]
      field_simp
  refine IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add fun {s a} hs h ↦ ?_
  obtain ⟨d, t, hd, ht, hdt⟩ := key s hs
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := A) a
  have hy' : algebraMap A K y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have h1 : x * d * (x * d) + y * y * t = 0 := by
    apply IsFractionRing.injective A K
    have hs' : s = -(algebraMap A K x / algebraMap A K y * (algebraMap A K x / algebraMap A K y)) :=
      by linear_combination h
    simp only [map_add, map_mul, hdt, map_zero, hs']
    field_simp
    ring
  have hxd := eq_zero_of_mul_self_add_eq_zero ((IsSumSq.mul_self y).mul ht) h1
  have hx : x = 0 := (mul_eq_zero.mp hxd).resolve_right hd
  simp [hx]

end General

section Descent

variable {A : Type*} [CommRing A] (f : A) [IsFormallyReal (A ⧸ Ideal.span {f})]

/-- If `A ⧸ (f)` is formally real, a sum of squares of `A` vanishing modulo `f` is `f²` times a sum
of squares. -/
theorem exists_isSumSq_eq_mul_of_mk_eq_zero {s : A} (hs : IsSumSq s)
    (h0 : Ideal.Quotient.mk (Ideal.span {f}) s = 0) : ∃ t, IsSumSq t ∧ s = f * f * t := by
  revert h0
  induction hs with
  | zero => exact fun _ ↦ ⟨0, .zero, by rw [mul_zero]⟩
  | @sq_add a s hs ih =>
    intro h0
    rw [map_add, map_mul] at h0
    have ha := eq_zero_of_mul_self_add_eq_zero (isSumSq_map _ hs) h0
    rw [ha, mul_zero, zero_add] at h0
    obtain ⟨t, ht, rfl⟩ := ih h0
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    exact ⟨c * c + t, .sq_add c ht, by ring⟩

/-- If `A` is a domain and `A ⧸ (f)` is formally real, then `a * a + s = 0` with `s` a sum of
squares forces `fⁿ ∣ a` for every `n`. -/
theorem pow_dvd_of_mul_self_add_eq_zero [IsDomain A] (n : ℕ) :
    ∀ {a s : A}, IsSumSq s → a * a + s = 0 → f ^ n ∣ a := by
  induction n with
  | zero => exact fun _ _ ↦ by rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    intro a s hs h
    have hq := congrArg (Ideal.Quotient.mk (Ideal.span {f})) h
    rw [map_add, map_mul, map_zero] at hq
    have ha := eq_zero_of_mul_self_add_eq_zero (isSumSq_map _ hs) hq
    rw [ha, mul_zero, zero_add] at hq
    obtain ⟨t, ht, rfl⟩ := exists_isSumSq_eq_mul_of_mk_eq_zero f hs hq
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    rcases eq_or_ne f 0 with rfl | hf
    · rw [zero_mul]
      exact dvd_zero _
    · have h' : c * c + t = 0 := by
        have h2 : f * f * (c * c + t) = 0 := by rw [← h]; ring
        exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hf hf)
      rw [pow_succ']
      exact mul_dvd_mul_left f (ih ht h')

/-- **Descent of formal reality.** A noetherian domain `A` with a non-unit `f` such that
`A ⧸ (f)` is formally real is formally real. -/
theorem isFormallyReal_of_quotient_span_singleton [IsDomain A] [IsNoetherianRing A]
    (hf : Ideal.span {f} ≠ ⊤) : IsFormallyReal A :=
  IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add fun {s a} hs h ↦ by
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain _ hf, Ideal.mem_iInf]
    intro n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact pow_dvd_of_mul_self_add_eq_zero f n hs h

end Descent

/-- A local domain whose maximal ideal is principal, generated by `f`, and whose residue field is
formally real, is formally real when it is noetherian. -/
theorem isFormallyReal_of_maximalIdeal_eq_span {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] [IsFormallyReal (ResidueField A)] {f : A}
    (hm : maximalIdeal A = Ideal.span {f}) : IsFormallyReal A := by
  have : IsFormallyReal (A ⧸ Ideal.span {f}) := by
    rw [← hm]
    exact ‹IsFormallyReal (ResidueField A)›
  refine isFormallyReal_of_quotient_span_singleton f ?_
  rw [← hm]
  exact (maximalIdeal.isMaximal A).ne_top

/-- **The discrete Baer–Krull lift.** A discrete valuation ring whose residue field is formally
real has a formally real fraction field. -/
theorem isFormallyReal_fractionRing_of_isDiscreteValuationRing (V : Type*) [CommRing V]
    [IsDomain V] [IsDiscreteValuationRing V] [IsFormallyReal (ResidueField V)] :
    IsFormallyReal (FractionRing V) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have : IsFormallyReal V := isFormallyReal_of_maximalIdeal_eq_span hϖ.maximalIdeal_eq
  exact isFormallyReal_of_isFractionRing V (FractionRing V)

section Regular

universe u

/-- Formal reality of the residue field passes to the residue field of a quotient. -/
theorem isFormallyReal_residueField_quotient {A : Type*} [CommRing A] [IsLocalRing A]
    [IsFormallyReal (ResidueField A)] (I : Ideal A) [IsLocalRing (A ⧸ I)] :
    IsFormallyReal (ResidueField (A ⧸ I)) := by
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let φ := ResidueField.map (Ideal.Quotient.mk I)
  have hφ : Function.Bijective φ := by
    refine ⟨φ.injective, fun y ↦ ?_⟩
    obtain ⟨z, rfl⟩ := residue_surjective y
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨residue A w, ResidueField.map_residue _ w⟩
  exact isFormallyReal_of_injective (RingEquiv.ofBijective φ hφ).symm.toRingHom
    (RingEquiv.ofBijective φ hφ).symm.injective

/-- A regular local ring of dimension `n` with formally real residue field is formally real, by
induction on `n`, cutting by an element of `𝔪 ∖ 𝔪²`. -/
theorem isFormallyReal_of_isRegularLocalRing_of_ringKrullDim_eq (n : ℕ) :
    ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A], ringKrullDim A = n →
      IsFormallyReal (ResidueField A) → IsFormallyReal A := by
  induction n with
  | zero =>
    intro A _ _ hd hk
    have hm : maximalIdeal A = ⊥ := by
      have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
      rw [hd] at h
      exact (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp
        (by exact_mod_cast h)
    refine isFormallyReal_of_injective (residue A) ?_
    rw [RingHom.injective_iff_ker_eq_bot, ker_residue, hm]
  | succ n ih =>
    intro A _ _ hd hk
    have : IsDomain A := IsRegularLocalRing.isDomain A
    have hne : ringKrullDim A ≠ 0 := by
      rw [hd]
      exact_mod_cast n.succ_ne_zero
    obtain ⟨x, hx, hx2⟩ :=
      IsConcreteLE.exists_of_lt (IsLocalRing.maximalIdeal_sq_lt_of_ringKrullDim_ne_zero hne)
    obtain ⟨hreg, hdrop⟩ := quotient_isRegularLocalRing A x hx hx2
    have hdim : ringKrullDim (A ⧸ Ideal.span {x}) = n := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A ⧸ Ideal.span {x})] at hdrop ⊢
      rw [hd] at hdrop
      norm_cast at hdrop ⊢
      omega
    have hI : Ideal.span {x} ≠ ⊤ :=
      ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    have : IsFormallyReal (ResidueField (A ⧸ Ideal.span {x})) :=
      isFormallyReal_residueField_quotient _
    have : IsFormallyReal (A ⧸ Ideal.span {x}) := ih _ hdim this
    exact isFormallyReal_of_quotient_span_singleton x hI

/-- A regular local ring with formally real residue field is formally real. -/
theorem isFormallyReal_of_isRegularLocalRing (A : Type u) [CommRing A] [IsRegularLocalRing A]
    [IsFormallyReal (ResidueField A)] : IsFormallyReal A := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim A = n := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)]
    exact ⟨_, rfl⟩
  exact isFormallyReal_of_isRegularLocalRing_of_ringKrullDim_eq n A hn inferInstance

/-- **Theorem 2.1(3) of HUA-Q02, field part.** If `A` is a regular local ring whose residue field
is formally real (orderable), then its fraction field is formally real (orderable). -/
theorem isFormallyReal_fractionRing_of_isRegularLocalRing (A : Type u) [CommRing A]
    [IsRegularLocalRing A] [IsFormallyReal (ResidueField A)] :
    IsFormallyReal (FractionRing A) := by
  have : IsDomain A := IsRegularLocalRing.isDomain A
  have : IsFormallyReal A := isFormallyReal_of_isRegularLocalRing A
  exact isFormallyReal_of_isFractionRing A (FractionRing A)

end Regular

section Henselian

/-- In a field that is not formally real, `-1` is a sum of squares. -/
theorem isSumSq_neg_one_of_not_isFormallyReal {k : Type*} [Field k]
    (h : ¬ IsFormallyReal k) : IsSumSq (-1 : k) := by
  by_contra hneg
  refine h (IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add fun {s a} hs ha ↦ ?_)
  by_contra ha0
  refine hneg ?_
  have : (-1 : k) = s * (a⁻¹ * a⁻¹) := by
    have hs : s = -(a * a) := by linear_combination ha
    rw [hs]
    field_simp
  rw [this]
  exact hs.mul (.mul_self _)

/-- A sum of squares of the residue field lifts to a sum of squares of the ring. -/
theorem exists_isSumSq_residue_eq {B : Type*} [CommRing B] [IsLocalRing B]
    {y : ResidueField B} (hy : IsSumSq y) : ∃ x : B, IsSumSq x ∧ residue B x = y := by
  induction hy with
  | zero => exact ⟨0, .zero, map_zero _⟩
  | sq_add c _ ih =>
    obtain ⟨x, hx, rfl⟩ := ih
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨c * c + x, .sq_add c hx, by rw [map_add, map_mul]⟩

/-- **Lemma 3.1 of HUA-Q02.** In a henselian local ring whose residue field is not formally real,
`-1` is a sum of squares. -/
theorem isSumSq_neg_one_of_henselianLocalRing (B : Type*) [CommRing B] [HenselianLocalRing B]
    (hk : ¬ IsFormallyReal (ResidueField B)) : IsSumSq (-1 : B) := by
  by_cases h2 : (2 : B) ∈ maximalIdeal B
  · obtain ⟨z, hz, -⟩ := HenselianLocalRing.is_henselian (X ^ 2 + (X + C 2) : B[X])
      (monic_X_pow_add (by rw [degree_X_add_C]; exact_mod_cast one_lt_two)) 0
      (by simpa using h2) (by simp)
    have hz' : z ^ 2 + (z + 2) = 0 := by simpa using hz
    have : (-1 : B) = (2 * z + 1) * (2 * z + 1) + ((6 : ℕ) : B) := by
      push_cast
      linear_combination (-4) * hz'
    rw [this]
    exact (IsSumSq.mul_self _).add (.natCast 6)
  · obtain ⟨t, ht, hres⟩ := exists_isSumSq_residue_eq (isSumSq_neg_one_of_not_isFormallyReal hk)
    have h2u : IsUnit (2 : B) := by
      rw [← residue_ne_zero_iff_isUnit, ne_eq, residue_eq_zero_iff]
      exact h2
    have hev : (X ^ 2 + C (1 + 2 * t) : B[X]).eval 1 ∈ maximalIdeal B := by
      rw [← residue_eq_zero_iff]
      rw [eval_add, eval_pow, eval_X, eval_C, one_pow, map_add, map_add, map_one, map_mul, hres,
        map_ofNat]
      ring
    have hder : IsUnit ((derivative (X ^ 2 + C (1 + 2 * t) : B[X])).eval 1) := by
      convert h2u using 1
      simp [one_add_one_eq_two]
    obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian (X ^ 2 + C (1 + 2 * t) : B[X])
      (monic_X_pow_add_C _ two_ne_zero) 1 hev hder
    have ha' : a ^ 2 + (1 + 2 * t) = 0 := by simpa using ha
    have : (-1 : B) = a * a + (t + t) := by linear_combination (-1 : B) * ha'
    rw [this]
    exact .sq_add a (ht.add ht)

end Henselian

end Grothendieck.RegularFormallyReal
