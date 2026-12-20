/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder16Primitive
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Grothendieck.Attr

/-!
# Folder 16: the graded ring, `Λ`, the universal ring `Φ₀`, the Hodge algebras, the Lemme

Issue #235, step 2. The statements of « Sur certains anneaux gradués » (pages 2–17, his §§ 1–8),
of page 21, of the « Cas particulier » of page 26 and of the Lemme of pages 50–54 that
`Folder16.lean` and `Folder16Primitive.lean` leave open, in the same model: a ring `E` graded by
orthogonal idempotents `π_a` of sum `1`, zero outside `[0, 2n]` (`Graduation`), with
`Homogene π d x` for « `x` is homogeneous of degree `d` », and a Lefschetz element `L` with the
one-sided inverses `wᵢ` of `(6.3)` (`Lefschetz`).

## What the formalisation finds

* **False as stated** (page 9, Théorème (v)): the grading is *not* the only family of `ℰ`
  satisfying `(1.1)` and `(1.3)` (`seule_famille_fausse`, in `Φ₀` for `n = 1`); it is the only one
  for which `L` is Lefschetz (`unicite_lefschetz`), which is what the annihilator argument of § 3
  gives once `(3.1)`, `(3.2)` hold for both families (`unicite_projecteurs`). The same example
  answers « Non » to the question of page 16 (`question_non`) and shows the Cor. of page 16
  false as written: its first sentence repeats the uniqueness of (v) (`seule_famille_fausse`,
  `u = id`), and its criterion fails (`cor_page_16_tel_quel`).
* **True, his proof has a gap** (pages 50–54, Lemme): `lefschetz_of_transposition`,
  `lemme_page_50`. The proof here goes through no. 5 (homogeneous components and the
  transposition give one-sided inverses on both sides); the transposition stability of `A` is
  not needed.
* **True as stated**, in the ring form: §§ 1–4, `(6.1) + (6.2) ⟺ (6.3)` for `ℰ ⊂ End(M)`, the
  Remarque `(6.14)`/`(6.15)` (with the degree, `ΛLΛ = Λ` is not needed), the Proposition of
  pages 14–15 with `Φ₀` given by its basis and table (`HomPhi0`), the necessary conditions of
  no. 8 (all six are equivalent), the duality `L ↔ Λ`, page 21 (`αβ = 1`; the algebra of
  dimension `6`), and the Cas particulier of page 26.

## Main results

* §§ 1–2 (pages 2–3): `composante` (`pr_ν`), `composante_homogene`, `composante_of_homogene`,
  `composante_composante`, `sum_composante`, `homogene_iff_comm` (`(1.4)`), `eq_sum_blocs`.
* §§ 3–4 (pages 4–6): `Condition31`, `Condition32`, `unicite_projecteurs`,
  `condition_quatre_quatre`, `unicite_projecteurs_of_quatre_quatre`, `unicite_lefschetz`.
* No. 6 (pages 8–13): `lefschetz_module_iff`; `seule_famille_fausse`; `inverse_unique_sur_haut`,
  `pseudoInverse_unique_of_formules`, `pseudo_inverse_unique_degre`.
* No. 7 (pages 14–16): `HomPhi0`, `lefschetz_of_homPhi0`, `proposition_page_14`,
  `homPhi0_unique`, `question_non`, `cor_page_16_tel_quel`.
* No. 8 (page 17): `Lefschetz.conditions_necessaires`, `Lefschetz.dual`, `dualite`.
* Page 21: `Lefschetz.base_degre_max`, `Lefschetz.coeff_unique`, `Lefschetz.alpha_beta`,
  `Lefschetz.alpha_beta_eq_one`; `six_relations`, `six_base`, `six_lefschetz`,
  `six_pas_lefschetz` (and `six_non_gorenstein`, the edition's remark).
* Page 26: `exists_isotrope`, `cas_particulier`.
* Pages 50–54: `lefschetz_of_transposition`, `lemme_page_50`, `corollaire_page_50`,
  `corollaire_page_50_le` (the same with the range `i ≤ n`).

## Not formalised

The module conditions `(4.1)`–`(4.3)` of § 4; the ring `Φ₀` itself as a free module (a
homomorphism from it is given by the images of its basis, `HomPhi0`); the Question of page 13;
the interrupted sketch of page 28.

## References

* A. Grothendieck, Folder 16, pp. 2–28, 50–54 (transcription `transcripts/16/batch-01.fr.tex`,
  `batch-02.fr.tex`, `batch-03.fr.tex`; reading `transcripts/16/16.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder16

section Composantes

variable {E : Type*} [Ring E] {π : ℤ → E} {n : ℕ}

/-- **Page 2, `(1.3) b)`.** The homogeneous component of degree `ν`:
`pr_ν(u) = ∑ᵢ π_{i+ν} u πᵢ`. -/
def composante (π : ℤ → E) (n : ℕ) (ν : ℤ) (u : E) : E :=
  ∑ a ∈ Finset.Icc (0 : ℤ) (2 * n), π (a + ν) * u * π a

theorem Graduation.homogene_proj (G : Graduation π n) (a : ℤ) : Homogene π 0 (π a) := by
  intro c b hbc
  by_cases hb : b = a
  · subst hb; rw [G.idem, G.orth b c (by omega)]
  · rw [G.orth b a hb, zero_mul]

theorem homogene_sub {d : ℤ} {x y : E} (hx : Homogene π d x) (hy : Homogene π d y) :
    Homogene π d (x - y) := fun a b h => by rw [mul_sub, sub_mul, hx a b h, hy a b h, sub_zero]

theorem homogene_zero_elt (d : ℤ) : Homogene π d (0 : E) := fun a b _ => by simp

/-- **Page 3.** `pr_ν(u)` is homogeneous of degree `ν`. -/
@[montpellier "16, 3"]
theorem composante_homogene (G : Graduation π n) (ν : ℤ) (u : E) :
    Homogene π ν (composante π n ν u) := by
  intro c b hbc
  rw [composante, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a = c
  · subst ha
    rw [← mul_assoc, ← mul_assoc, G.orth b (a + ν) hbc, zero_mul, zero_mul, zero_mul]
  · simp only [mul_assoc, G.orth a c ha, mul_zero]

/-- **Page 3.** `pr_ν` is the identity on the elements of degree `ν`. -/
@[montpellier "16, 3"]
theorem composante_of_homogene (G : Graduation π n) {ν : ℤ} {u : E} (hu : Homogene π ν u) :
    composante π n ν u = u := by
  calc composante π n ν u = ∑ a ∈ Finset.Icc (0 : ℤ) (2 * n), u * π a :=
        Finset.sum_congr rfl fun a _ => by rw [G.mul_proj hu a, add_comm]
    _ = u := by rw [← Finset.mul_sum, G.sum, mul_one]

/-- **Page 3.** The `pr_ν` are pairwise orthogonal projectors. -/
@[montpellier "16, 3"]
theorem composante_composante (G : Graduation π n) (ν μ : ℤ) (u : E) :
    composante π n ν (composante π n μ u) = if ν = μ then composante π n μ u else 0 := by
  split_ifs with h
  · subst h; exact composante_of_homogene G (composante_homogene G ν u)
  · exact Finset.sum_eq_zero fun a _ =>
      composante_homogene G μ u a (a + ν) fun h' => h (by omega)

theorem Graduation.sum_shift (G : Graduation π n) {a : ℤ} (ha : a ∈ Finset.Icc (0 : ℤ) (2 * n)) :
    ∑ ν ∈ Finset.Icc (-(2 * n : ℤ)) (2 * n), π (a + ν) = 1 := by
  rw [Finset.mem_Icc] at ha
  have e : ∑ ν ∈ Finset.Icc (-(2 * n : ℤ)) (2 * n), π (a + ν) =
      ∑ b ∈ Finset.Icc (a - 2 * n) (a + 2 * n), π b := by
    refine Finset.sum_nbij' (fun ν => a + ν) (fun b => b - a) ?_ ?_ ?_ ?_ ?_ <;>
      intros <;> simp_all only [Finset.mem_Icc] <;> omega
  rw [e, ← G.sum]
  symm
  refine Finset.sum_subset (fun b hb => ?_) fun b _ hb => G.supp b hb
  simp only [Finset.mem_Icc] at hb ⊢; omega

/-- **Page 3.** The `pr_ν` have sum `1`: `u = ∑_ν pr_ν(u)`, `ν ∈ [-2n, 2n]`. -/
@[montpellier "16, 3"]
theorem sum_composante (G : Graduation π n) (u : E) :
    ∑ ν ∈ Finset.Icc (-(2 * n : ℤ)) (2 * n), composante π n ν u = u := by
  simp only [composante]
  rw [Finset.sum_comm]
  calc ∑ a ∈ Finset.Icc (0 : ℤ) (2 * n), ∑ ν ∈ Finset.Icc (-(2 * n : ℤ)) (2 * n),
        π (a + ν) * u * π a
      = ∑ a ∈ Finset.Icc (0 : ℤ) (2 * n), u * π a :=
        Finset.sum_congr rfl fun a ha => by
          rw [← Finset.sum_mul, ← Finset.sum_mul, G.sum_shift ha, one_mul]
    _ = u := by rw [← Finset.mul_sum, G.sum, mul_one]

/-- **Page 2, `(1.4)`.** `u ∈ ℰ^{(ν)} ⟺ u πᵢ = π_{i+ν} u` for all `i`. -/
@[montpellier "16, 2"]
theorem homogene_iff_comm (G : Graduation π n) (ν : ℤ) (u : E) :
    Homogene π ν u ↔ ∀ i, u * π i = π (i + ν) * u := by
  constructor
  · exact fun hu i => (G.comm hu rfl).symm
  · intro h a b hab
    rw [mul_assoc, h a, ← mul_assoc, G.orth b (a + ν) hab, zero_mul]

/-- **Page 3.** `ℰ = ⊕_{i,j} πⱼ ℰ πᵢ`: `u = ∑_{α,β} π_β u π_α`. -/
@[montpellier "16, 3"]
theorem eq_sum_blocs (G : Graduation π n) (u : E) :
    u = ∑ b ∈ Finset.Icc (0 : ℤ) (2 * n), ∑ a ∈ Finset.Icc (0 : ℤ) (2 * n), π b * u * π a := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, G.sum, one_mul, mul_one]

end Composantes

section Unicite

variable {E : Type*} [Ring E] {π π' : ℤ → E} {n : ℕ}

/-- `𝔷ℰ⁰`: the elements of degree `0` that commute with every element of degree `0`. -/
def CentreDegreZero (π : ℤ → E) (u : E) : Prop :=
  Homogene π 0 u ∧ ∀ y, Homogene π 0 y → u * y = y * u

/-- **Page 5, `(3.1)ᵢ`.** `u ∈ 𝔷ℰ⁰`, `ℰ^{2n-i}_i u = 0` ⟹ `πᵢ u = 0`. -/
def Condition31 (π : ℤ → E) (n i : ℕ) : Prop :=
  ∀ u, CentreDegreZero π u → (∀ x, π (2 * n - i) * x * π i * u = 0) → π i * u = 0

/-- **Page 5, `(3.2)ᵢ`.** `u ∈ 𝔷ℰ⁰`, `u ℰ^{2n-i}_i = 0` ⟹ `π_{2n-i} u = 0`. -/
def Condition32 (π : ℤ → E) (n i : ℕ) : Prop :=
  ∀ u, CentreDegreZero π u → (∀ x, u * (π (2 * n - i) * x * π i) = 0) → π (2 * n - i) * u = 0

/-- **Page 6, `(4.4)ᵢ ⟹ (3.1)ᵢ, (3.2)ᵢ`, « sans plus supposer que `ℰ*` se réalise à l'aide d'un
`M*` ».** His proof: `vu = 0` gives `wvπᵢu = 0`, i.e. `πᵢu = 0`; the same with the second
relation. -/
@[montpellier "16, 6"]
theorem condition_quatre_quatre (G : Graduation π n) {i : ℕ} {v w : E}
    (hv : Homogene π (2 * ((n : ℤ) - i)) v) (hw : Homogene π (-(2 * ((n : ℤ) - i))) w)
    (h₁ : w * v * π i = π i) (h₂ : v * w * π (2 * n - i) = π (2 * n - i)) :
    Condition31 π n i ∧ Condition32 π n i := by
  have hvπ : v * π i = π (2 * n - i) * v * π i := by
    rw [G.mul_proj hv i]; congr 3; ring
  have hwπ : w * π (2 * n - i) = π i * w * π (2 * n - i) := by
    rw [G.mul_proj hw (2 * n - i)]; congr 3; ring
  have e : v * w * π (2 * n - i) = v * π i * w * π (2 * n - i) := by
    rw [mul_assoc v w, hwπ]; simp only [mul_assoc]
  refine ⟨fun u _ hu => ?_, fun u hc hu => ?_⟩
  · calc π i * u = w * v * π i * u := by rw [h₁]
      _ = w * (v * π i * u) := by simp only [mul_assoc]
      _ = 0 := by rw [hvπ, hu v, mul_zero]
  · calc π (2 * n - i) * u = u * π (2 * n - i) :=
          (hc.2 _ (G.homogene_proj _)).symm
      _ = u * (v * w * π (2 * n - i)) := by rw [h₂]
      _ = u * (v * π i) * w * π (2 * n - i) := by rw [e]; simp only [mul_assoc]
      _ = u * (π (2 * n - i) * v * π i) * w * π (2 * n - i) := by rw [hvπ]
      _ = 0 := by rw [hu v, zero_mul, zero_mul]

/-- The part of the proof of page 4 that uses only the `π_α` with `α ∉ [i, 2n - i]`: the sets
`π_{2n-i} ℰ πᵢ` of two gradings with the same homogeneous elements coincide once the two gradings
agree outside `[i, 2n - i]`. -/
theorem bloc_eq (G : Graduation π n) (G' : Graduation π' n)
    (hH : ∀ d x, Homogene π d x ↔ Homogene π' d x) {i : ℕ} (hi : i ≤ n)
    (ih : ∀ a : ℤ, (a < i ∨ 2 * n - i < a) → π a = π' a) (x : E) :
    π (2 * n - i) * x * π i = π' (2 * n - i) * (π (2 * n - i) * x * π i) * π' i := by
  set z := π (2 * n - i) * x * π i
  have hz : Homogene π (2 * ((n : ℤ) - i)) z := by
    intro a b hab
    simp only [z]
    by_cases hb : b = 2 * n - i
    · have ha : a ≠ i := fun h => hab (by omega)
      simp only [mul_assoc, G.orth i a (Ne.symm ha), mul_zero]
    · simp only [← mul_assoc, G.orth b _ hb, zero_mul]
  set A := (Finset.Icc (0 : ℤ) (2 * n)).filter (fun a : ℤ => ¬ a < (i : ℤ))
  set B := (Finset.Icc (0 : ℤ) (2 * n)).filter (fun a : ℤ => ¬ (2 * n - i : ℤ) < a)
  have hsand : ∀ {ρ : ℤ → E}, Homogene ρ (2 * ((n : ℤ) - i)) z →
      (∑ b ∈ B, ρ b) * z * (∑ a ∈ A, ρ a) = ρ (2 * n - i) * z * ρ i := fun {ρ} h => by
    have := sandwich h A B (a₀ := i) (by simp [A]; omega) (by simp [B]; omega)
      (fun a ha hb => by simp [A, B] at ha hb; omega)
    rwa [show (i : ℤ) + 2 * ((n : ℤ) - i) = 2 * n - i by ring] at this
  have hA : ∑ a ∈ A, π a = ∑ a ∈ A, π' a := by
    rw [G.sum_filter_not, G'.sum_filter_not]
    congr 1
    exact Finset.sum_congr rfl fun a ha => ih a (Or.inl (Finset.mem_filter.1 ha).2)
  have hB : ∑ b ∈ B, π b = ∑ b ∈ B, π' b := by
    rw [G.sum_filter_not, G'.sum_filter_not]
    congr 1
    exact Finset.sum_congr rfl fun a ha => ih a (Or.inr (Finset.mem_filter.1 ha).2)
  have hzz : π (2 * n - i) * z * π i = z := by
    simp only [z, ← mul_assoc, G.idem]; rw [mul_assoc _ (π (i : ℤ)), G.idem]
  rw [← hsand ((hH _ _).1 hz), ← hB, ← hA, hsand hz, hzz]

theorem CentreDegreZero.of_proj (G' : Graduation π' n)
    (hH : ∀ d x, Homogene π d x ↔ Homogene π' d x) (a : ℤ) : CentreDegreZero π (π' a) :=
  ⟨(hH 0 _).2 (G'.homogene_proj a), fun y hy => G'.comm ((hH 0 y).1 hy) (a := a) (b := a)
    (by ring)⟩

theorem CentreDegreZero.one_sub (G' : Graduation π' n)
    (hH : ∀ d x, Homogene π d x ↔ Homogene π' d x) (a : ℤ) :
    CentreDegreZero π (1 - π' a) := by
  obtain ⟨h0, hc⟩ := CentreDegreZero.of_proj G' hH a
  refine ⟨homogene_sub (fun c b hbc => ?_) h0, fun y hy => by rw [sub_mul, mul_sub, hc y hy,
    one_mul, mul_one]⟩
  rw [(hH 0 1).2 (G'.homogene_one) c b hbc]

/-- One half of the step of page 5: `πᵢ ≤ π'ᵢ` and `π_{2n-i} ≤ π'_{2n-i}` from `(3.1)ᵢ`, `(3.2)ᵢ`
for `π`. -/
theorem demi_pas (G : Graduation π n) (G' : Graduation π' n)
    (hH : ∀ d x, Homogene π d x ↔ Homogene π' d x) {i : ℕ} (hi : i ≤ n)
    (ih : ∀ a : ℤ, (a < i ∨ 2 * n - i < a) → π a = π' a)
    (h31 : Condition31 π n i) (h32 : Condition32 π n i) :
    π i * (1 - π' i) = 0 ∧ π (2 * n - i) * (1 - π' (2 * n - i)) = 0 := by
  refine ⟨h31 _ (CentreDegreZero.one_sub G' hH _) fun x => ?_,
    h32 _ (CentreDegreZero.one_sub G' hH _) fun x => ?_⟩
  · rw [bloc_eq G G' hH hi ih x]; simp only [mul_sub, mul_one, mul_assoc, G'.idem, sub_self]
  · rw [bloc_eq G G' hH hi ih x]
    simp only [sub_mul, one_mul, ← mul_assoc, G'.idem, sub_self, zero_mul]

/-- **Pages 4–5 (§ 3): uniqueness of the grading projectors.** Two families `π`, `π'` satisfying
`(1.1)` and `(3.0)` and defining the same homogeneous elements, both satisfying `(3.1)ᵢ` and
`(3.2)ᵢ` for all `i ≤ n`, are equal. His proof: descending induction on `i`; the `π_α`,
`α ∉ [i, 2n - i]`, determine `ℰ^{2n-i}_i`, hence the annihilators of `πᵢ` and `π_{2n-i}` in the
commutative ring `𝔷ℰ⁰`, hence these idempotents. -/
@[montpellier "16, 4–5"]
theorem unicite_projecteurs (G : Graduation π n) (G' : Graduation π' n)
    (hH : ∀ d x, Homogene π d x ↔ Homogene π' d x)
    (h31 : ∀ i ≤ n, Condition31 π n i) (h32 : ∀ i ≤ n, Condition32 π n i)
    (h31' : ∀ i ≤ n, Condition31 π' n i) (h32' : ∀ i ≤ n, Condition32 π' n i) : π = π' := by
  have hH' : ∀ d x, Homogene π' d x ↔ Homogene π d x := fun d x => (hH d x).symm
  have idem_eq : ∀ a, π a * (1 - π' a) = 0 → π' a * (1 - π a) = 0 → π a = π' a := by
    intro a h h'
    have c : π a * π' a = π' a * π a :=
      (CentreDegreZero.of_proj G' hH a).2 _ (G.homogene_proj a) |>.symm
    rw [mul_sub, mul_one, sub_eq_zero] at h h'
    rw [h, c, ← h']
  have step : ∀ i : ℕ, i ≤ n + 1 → ∀ a : ℤ, (a < i ∨ 2 * n - i < a) → π a = π' a := by
    intro i
    induction i with
    | zero =>
      intro _ a ha
      rw [G.supp a (by simp only [Finset.mem_Icc]; omega),
        G'.supp a (by simp only [Finset.mem_Icc]; omega)]
    | succ i ih =>
      intro hi
      have hin : i ≤ n := by omega
      have ih := ih (by omega)
      have ih' : ∀ a : ℤ, (a < i ∨ 2 * n - i < a) → π' a = π a := fun a ha => (ih a ha).symm
      obtain ⟨d₁, d₂⟩ := demi_pas G G' hH hin ih (h31 i hin) (h32 i hin)
      obtain ⟨d₁', d₂'⟩ := demi_pas G' G hH' hin ih' (h31' i hin) (h32' i hin)
      intro a ha
      push_cast at ha
      rcases lt_trichotomy a i with h | h | h
      · exact ih a (Or.inl h)
      · exact h ▸ idem_eq _ d₁ d₁'
      · rcases lt_trichotomy a (2 * n - i) with h' | h' | h'
        · omega
        · exact h' ▸ idem_eq _ d₂ d₂'
        · exact ih a (Or.inr h')
  funext a
  exact step (n + 1) le_rfl a (by push_cast; omega)

/-- **Pages 4–6.** Uniqueness of the grading when `(4.4)ᵢ` holds for both families. -/
@[montpellier "16, 4–6"]
theorem unicite_projecteurs_of_quatre_quatre (G : Graduation π n) (G' : Graduation π' n)
    (hH : ∀ d x, Homogene π d x ↔ Homogene π' d x) (v w v' w' : ℕ → E)
    (hv : ∀ i ≤ n, Homogene π (2 * ((n : ℤ) - i)) (v i))
    (hw : ∀ i ≤ n, Homogene π (-(2 * ((n : ℤ) - i))) (w i))
    (h₁ : ∀ i ≤ n, w i * v i * π i = π i) (h₂ : ∀ i ≤ n, v i * w i * π (2 * n - i) = π (2 * n - i))
    (hv' : ∀ i ≤ n, Homogene π' (2 * ((n : ℤ) - i)) (v' i))
    (hw' : ∀ i ≤ n, Homogene π' (-(2 * ((n : ℤ) - i))) (w' i))
    (h₁' : ∀ i ≤ n, w' i * v' i * π' i = π' i)
    (h₂' : ∀ i ≤ n, v' i * w' i * π' (2 * n - i) = π' (2 * n - i)) : π = π' :=
  unicite_projecteurs G G' hH
    (fun i hi => (condition_quatre_quatre G (hv i hi) (hw i hi) (h₁ i hi) (h₂ i hi)).1)
    (fun i hi => (condition_quatre_quatre G (hv i hi) (hw i hi) (h₁ i hi) (h₂ i hi)).2)
    (fun i hi => (condition_quatre_quatre G' (hv' i hi) (hw' i hi) (h₁' i hi) (h₂' i hi)).1)
    (fun i hi => (condition_quatre_quatre G' (hv' i hi) (hw' i hi) (h₁' i hi) (h₂' i hi)).2)

/-- **Page 9, Théorème (v), corrected: the grading is the only one for which `L` is a Lefschetz
element.** If `L` satisfies `(6.3)` for two gradings with the same homogeneous elements, they are
equal. The page claims more, uniqueness among all families satisfying `(1.1)`, `(1.3)`, which is
false (`seule_famille_fausse`). -/
theorem unicite_lefschetz {L : E} {w w' : ℕ → E} (H : Lefschetz π n L w)
    (H' : Lefschetz π' n L w') (hH : ∀ d x, Homogene π d x ↔ Homogene π' d x) : π = π' :=
  unicite_projecteurs_of_quatre_quatre H.grad H'.grad hH (fun i => L ^ (n - i)) w
    (fun i => L ^ (n - i)) w'
    (fun i hi => homogene_congr (by omega) (H.grad.homogene_pow' H.hL (n - i))) H.hw H.gauche
    H.droite (fun i hi => homogene_congr (by omega) (H'.grad.homogene_pow' H'.hL (n - i))) H'.hw
    H'.gauche H'.droite

end Unicite

section ModuleForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {π : ℤ → Module.End R M}
  {n : ℕ}

theorem Graduation.mem_range_iff (G : Graduation π n) (a : ℤ) (y : M) :
    y ∈ LinearMap.range (π a) ↔ π a y = y := by
  constructor
  · rintro ⟨m, rfl⟩; rw [← mul_apply_eq_comp, G.idem]
  · exact fun h => ⟨y, h⟩

theorem Graduation.apply_proj (G : Graduation π n) {d : ℤ} {x : Module.End R M}
    (hx : Homogene π d x) (a : ℤ) (m : M) : x (π a m) = π (a + d) (x (π a m)) := by
  have := LinearMap.congr_fun (G.mul_proj hx a) m
  simpa only [mul_apply_eq_comp] using this

/-- **Page 8, `(6.1)ᵢ`.** `L^{n-i} | Mⁱ : Mⁱ → M^{2n-i}` is an isomorphism. -/
def Condition61 (π : ℤ → Module.End R M) (n : ℕ) (L : Module.End R M) (i : ℕ) : Prop :=
  Set.BijOn (L ^ (n - i)) (LinearMap.range (π i)) (LinearMap.range (π (2 * n - i)))

/-- **Page 8, `(6.2)ᵢ`.** The inverse of the isomorphism `(6.1)ᵢ` is induced by an element of
`ℰ^{-(2n-2i)}`. -/
def Condition62 (ℰ : Subring (Module.End R M)) (π : ℤ → Module.End R M) (n : ℕ)
    (L : Module.End R M) (i : ℕ) : Prop :=
  ∃ w ∈ ℰ, Homogene π (-(2 * ((n : ℤ) - i))) w ∧
    ∀ y ∈ LinearMap.range (π (2 * n - i)), (L ^ (n - i)) (w y) = y

/-- **Page 8: « L'ensemble des deux conditions (6.1) et (6.2) équivaut … à `(6.3)ᵢ` ».** For a
subring `ℰ` of `End(M)` graded by the projections `πₐ` and `L ∈ ℰ^{(2)}`: `(6.1)ᵢ` and `(6.2)ᵢ`
hold if and only if some `wᵢ ∈ ℰ^{-(2n-2i)}` satisfies `(wᵢL^{n-i} - 1)πᵢ = 0` and
`(L^{n-i}wᵢ - 1)π_{2n-i} = 0`. -/
@[montpellier "16, 8"]
theorem lefschetz_module_iff (ℰ : Subring (Module.End R M)) (G : Graduation π n)
    {L : Module.End R M} (hL : Homogene π 2 L) {i : ℕ} (hi : i ≤ n) :
    (Condition61 π n L i ∧ Condition62 ℰ π n L i) ↔
      ∃ w ∈ ℰ, Homogene π (-(2 * ((n : ℤ) - i))) w ∧ w * L ^ (n - i) * π i = π i ∧
        L ^ (n - i) * w * π (2 * n - i) = π (2 * n - i) := by
  have hLk : Homogene π (2 * ((n : ℤ) - i)) (L ^ (n - i)) :=
    homogene_congr (by omega) (G.homogene_pow' hL (n - i))
  have mapsL : ∀ m, π (2 * n - i) ((L ^ (n - i)) (π i m)) = (L ^ (n - i)) (π i m) := fun m => by
    rw [G.apply_proj hLk i m, show (i : ℤ) + 2 * ((n : ℤ) - i) = 2 * n - i by ring,
      ← mul_apply_eq_comp, G.idem]
  have mapsw : ∀ {w : Module.End R M}, Homogene π (-(2 * ((n : ℤ) - i))) w →
      ∀ m, π i (w (π (2 * n - i) m)) = w (π (2 * n - i) m) := fun hw m => by
    rw [G.apply_proj hw _ m, show 2 * (n : ℤ) - i + -(2 * ((n : ℤ) - i)) = i by ring,
      ← mul_apply_eq_comp, G.idem]
  constructor
  · rintro ⟨hbij, w, hwE, hw, hinv⟩
    refine ⟨w, hwE, hw, LinearMap.ext fun m => ?_, LinearMap.ext fun m => ?_⟩
    · simp only [mul_apply_eq_comp]
      have hy : (L ^ (n - i)) (π i m) ∈ LinearMap.range (π (2 * n - i)) :=
        (G.mem_range_iff _ _).2 (mapsL m)
      refine hbij.injOn ?_ ((G.mem_range_iff _ _).2 (by rw [← mul_apply_eq_comp, G.idem]))
        (hinv _ hy)
      rw [SetLike.mem_coe, G.mem_range_iff, ← mapsL m, mapsw hw]
    · simp only [mul_apply_eq_comp]
      exact hinv _ ⟨m, rfl⟩
  · rintro ⟨w, hwE, hw, h₁, h₂⟩
    have inv : ∀ y ∈ LinearMap.range (π (2 * n - i)), (L ^ (n - i)) (w y) = y := by
      rintro y ⟨m, rfl⟩
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, h₂]
    refine ⟨⟨fun x hx => ?_, fun x hx x' hx' hxx => ?_, fun y hy => ?_⟩, w, hwE, hw, inv⟩
    · rw [SetLike.mem_coe, G.mem_range_iff] at hx ⊢
      rw [← hx, mapsL]
    · rw [SetLike.mem_coe, G.mem_range_iff] at hx hx'
      have e : ∀ z, π i z = z → w ((L ^ (n - i)) z) = z := fun z hz => by
        conv_rhs => rw [← hz, ← h₁]
        simp only [mul_apply_eq_comp, hz]
      rw [← e x hx, ← e x' hx', hxx]
    · rw [SetLike.mem_coe, G.mem_range_iff] at hy
      refine ⟨w y, ?_, inv y ⟨y, hy⟩⟩
      rw [SetLike.mem_coe, G.mem_range_iff, ← hy, mapsw hw]

end ModuleForm

section Remarque

variable {E : Type*} [Ring E] {π : ℤ → E} {n : ℕ}

/-- **Pages 12–13, the key to the Remarque.** On `M^{2n-i}`, the inverse of `L^{n-i}` is unique:
a left inverse `w` on `Mⁱ` and a right inverse `w'` on `M^{2n-i}` (homogeneous) agree there. -/
theorem inverse_unique_sur_haut (G : Graduation π n) {L w w' : E} {i : ℕ}
    (hw' : Homogene π (-(2 * ((n : ℤ) - i))) w') (h₁ : w * L ^ (n - i) * π i = π i)
    (h₂' : L ^ (n - i) * w' * π (2 * n - i) = π (2 * n - i)) :
    w * π (2 * n - i) = w' * π (2 * n - i) := by
  have e : w' * π (2 * n - i) = π i * w' * π (2 * n - i) := by
    rw [G.mul_proj hw' (2 * n - i)]; congr 3; ring
  calc w * π (2 * n - i) = w * (L ^ (n - i) * w' * π (2 * n - i)) := by rw [h₂']
    _ = w * L ^ (n - i) * (w' * π (2 * n - i)) := by simp only [mul_assoc]
    _ = w * L ^ (n - i) * π i * w' * π (2 * n - i) := by rw [e]; simp only [mul_assoc]
    _ = w' * π (2 * n - i) := by rw [h₁, e]

namespace DecompositionPrimitive

variable {L : E} {p : ℕ → ℕ → E} (D : DecompositionPrimitive π n L p)
include D

theorem pow_mul_bloc_haut {j β : ℕ} (hj : j ≤ n) (hβ : β < n - j) :
    L ^ (n - j - (β + 1)) * p j (β + 1) =
      π (2 * n - j) * (L ^ (n - j - (β + 1)) * p j (β + 1)) := by
  rw [D.pow_mul_of_le hj (by omega : β + 1 + (n - j - (β + 1)) ≤ n - j),
    show β + 1 + (n - j - (β + 1)) = n - j by omega, ← mul_assoc,
    D.left j hj (n - j) le_rfl, ite_eq_left (by omega)]

/-- The pseudo-inverse of pages 11–12 depends on the `wⱼ` only through `wⱼπ_{2n-j}`, which
`inverse_unique_sur_haut` fixes: two families of inverses give the same `Λ`. -/
theorem pseudoInverse_congr (G : Graduation π n) {w w' : ℕ → E}
    (h₁ : ∀ i ≤ n, w i * L ^ (n - i) * π i = π i)
    (hw' : ∀ i ≤ n, Homogene π (-(2 * ((n : ℤ) - i))) (w' i))
    (h₂' : ∀ i ≤ n, L ^ (n - i) * w' i * π (2 * n - i) = π (2 * n - i)) :
    pseudoInverse n L w p = pseudoInverse n L w' p := by
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun β hβ => ?_
  rw [Finset.mem_range] at hj hβ
  have k := D.pow_mul_bloc_haut (by omega : j ≤ n) hβ
  have u := inverse_unique_sur_haut G (hw' j (by omega)) (h₁ j (by omega)) (h₂' j (by omega))
  have key : ∀ v : E, L ^ β * v * L ^ (n - j - (β + 1)) * p j (β + 1) =
      L ^ β * (v * π (2 * n - j)) * (L ^ (n - j - (β + 1)) * p j (β + 1)) := fun v => by
    conv_lhs => rw [mul_assoc _ (L ^ _), k]
    simp only [mul_assoc]
  rw [key, key, u]

/-- **Pages 12–13, Remarque: the formulas `(6.14)` determine `Λ` uniquely.** If `Λ` and `Λ'` of
degree `-2` both satisfy `(6.14)` 1–2, `(Λ^{n-i}L^{n-i} - 1)πᵢ = 0`,
`(L^{n-i}Λ^{n-i} - 1)π_{2n-i} = 0`, and `(6.14)` 5–8, read block by block as
`Λ = ∑ L^{β} Λ^{n-j} L^{n-j-β-1} p_{j,β+1}` (`pseudoInverse` with `wⱼ = Λ^{n-j}`), then
`Λ = Λ'`. The primitive projectors themselves are unique (`decomposition_primitive_unique`). -/
@[montpellier "16, 12–13"]
theorem pseudoInverse_unique_of_formules (G : Graduation π n) {Λ Λ' : E}
    (hΛ' : Homogene π (-2) Λ')
    (h₁ : ∀ i ≤ n, Λ ^ (n - i) * L ^ (n - i) * π i = π i)
    (h₂' : ∀ i ≤ n, L ^ (n - i) * Λ' ^ (n - i) * π (2 * n - i) = π (2 * n - i))
    (e : Λ = pseudoInverse n L (fun j => Λ ^ (n - j)) p)
    (e' : Λ' = pseudoInverse n L (fun j => Λ' ^ (n - j)) p) : Λ = Λ' := by
  rw [e, e']
  exact D.pseudoInverse_congr G h₁
    (fun i _ => homogene_congr (by omega) (G.homogene_pow' hΛ' (n - i))) h₂'

/-- **Page 13, `(6.15)`: the last four formulas of `(6.14)` may be replaced by
`LΛ = 1 - ∑_{i ≤ n} π_{i,0}`, `ΛL = 1 - ∑_{j ≥ n} π_{j,0}`.** Two elements of degree `-2`
satisfying `(6.15)` are equal: their difference `δ` has `Lδ = δL = 0`, so it kills the blocks
`L^β P^j` with `β ≥ 1`, its image lies in the tops of the chains, and a top `L^{n-k}P^k` (degree
`2n - k ≥ n`) is never the image of a bottom `P^j` (degree `j ≤ n`) under a map of degree `-2`.
Unlike `pseudo_inverse_unique`, no `ΛLΛ = Λ` is assumed; the degree does the work. -/
@[montpellier "16, 13"]
theorem pseudo_inverse_unique_degre (G : Graduation π n) {Λ Λ' : E}
    (hΛ : Homogene π (-2) Λ) (hΛ' : Homogene π (-2) Λ')
    (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j))
    (r₁' : L * Λ' = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂' : Λ' * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j)) : Λ = Λ' := by
  set δ := Λ - Λ' with hδdef
  have hLδ : L * δ = 0 := by rw [hδdef, mul_sub, r₁, r₁', sub_self]
  have hδL : δ * L = 0 := by rw [hδdef, sub_mul, r₂, r₂', sub_self]
  have hδ : Homogene π (-2) δ := homogene_sub hΛ hΛ'
  have term : ∀ k ≤ n, ∀ γ ≤ n - k, ∀ j ≤ n, ∀ β ≤ n - j, p k γ * δ * p j β = 0 := by
    intro k hk γ hγ j hj β hβ
    rcases Nat.eq_zero_or_pos β with rfl | hβ1
    · rcases Nat.lt_or_ge γ (n - k) with hγ' | hγ'
      · have : p k γ * δ = 0 := by
          rw [← D.lambda_L_bloc r₂ hk hγ', mul_assoc, mul_assoc, ← mul_assoc L,
            D.comm k hk γ hγ', mul_assoc, hLδ, mul_zero, mul_zero]
        rw [this, zero_mul]
      · have hγe : γ = n - k := by omega
        subst hγe
        have e1 : p k (n - k) = p k (n - k) * π (2 * n - k) := by
          rw [D.right k hk (n - k) le_rfl, ite_eq_left (by omega)]
        have e2 : δ * p j 0 = π (j + -2) * δ * π j * p j 0 := by
          rw [← G.mul_proj hδ, mul_assoc, D.left j hj 0 (Nat.zero_le _), ite_eq_left (by omega)]
        rw [mul_assoc, e2, e1]
        simp only [mul_assoc]
        rw [← mul_assoc (π (2 * (n : ℤ) - k)), G.orth _ _ (by omega), zero_mul, mul_zero]
    · obtain ⟨y, hy⟩ := D.image j hj β hβ
      have : δ * p j β = 0 := by
        rw [hy, show L ^ β = L * L ^ (β - 1) by rw [← pow_succ']; congr 1; omega]
        simp only [← mul_assoc]; rw [hδL]; simp only [zero_mul]
      rw [mul_assoc, this, mul_zero]
  have hzero : δ = 0 := by
    calc δ = (∑ k ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (n - k + 1), p k γ) * δ *
          (∑ j ∈ Finset.range (n + 1), ∑ β ∈ Finset.range (n - j + 1), p j β) := by
          rw [D.sum, one_mul, mul_one]
      _ = 0 := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun γ hγ =>
            Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun β hβ => ?_
          simp only [Finset.mem_range] at hk hγ hj hβ
          exact term k (by omega) γ (by omega) j (by omega) β (by omega)
  exact sub_eq_zero.1 hzero

end DecompositionPrimitive

end Remarque

section Necessaires

variable {E : Type*} [Ring E] {π : ℤ → E} {n : ℕ}

theorem Graduation.eq_mul_proj_zero (G : Graduation π n) {x : E}
    (hx : Homogene π (2 * n) x) : x = x * π 0 := by
  calc x = ∑ a ∈ Finset.Icc (0 : ℤ) (2 * n), x * π a := by rw [← Finset.mul_sum, G.sum, mul_one]
    _ = x * π 0 := by
      refine Finset.sum_eq_single 0 (fun a ha h0 => ?_) (fun h => absurd (by simp) h)
      rw [G.mul_proj hx a, G.supp (a + 2 * n) (by simp only [Finset.mem_Icc] at ha ⊢; omega),
        zero_mul, zero_mul]

theorem Graduation.eq_mul_proj_top (G : Graduation π n) {x : E}
    (hx : Homogene π (-(2 * n)) x) : x = x * π (2 * n) := by
  calc x = ∑ a ∈ Finset.Icc (0 : ℤ) (2 * n), x * π a := by rw [← Finset.mul_sum, G.sum, mul_one]
    _ = x * π (2 * n) := by
      refine Finset.sum_eq_single (2 * (n : ℤ)) (fun a ha h0 => ?_)
        (fun h => absurd (Finset.mem_Icc.2 ⟨by positivity, le_rfl⟩ :
          2 * (n : ℤ) ∈ Finset.Icc (0 : ℤ) (2 * n)) h)
      rw [G.mul_proj hx a, G.supp _ (by simp only [Finset.mem_Icc] at ha ⊢; omega),
        zero_mul, zero_mul]

theorem Graduation.eq_proj_top_mul (G : Graduation π n) {x : E}
    (hx : Homogene π (2 * n) x) : x = π (2 * n) * x := by
  calc x = ∑ b ∈ Finset.Icc (0 : ℤ) (2 * n), π b * x := by rw [← Finset.sum_mul, G.sum, one_mul]
    _ = π (2 * n) * x := by
      refine Finset.sum_eq_single (2 * (n : ℤ)) (fun b hb h0 => ?_)
        (fun h => absurd (Finset.mem_Icc.2 ⟨by positivity, le_rfl⟩ :
          2 * (n : ℤ) ∈ Finset.Icc (0 : ℤ) (2 * n)) h)
      rw [G.proj_mul hx b, G.supp (b - 2 * n) (by simp only [Finset.mem_Icc] at hb ⊢; omega),
        mul_zero]

namespace Lefschetz

variable {L : E} {w : ℕ → E} (H : Lefschetz π n L w)
include H

theorem gauche_zero : w 0 * L ^ n * π 0 = π 0 := by simpa using H.gauche 0 (Nat.zero_le _)

theorem droite_zero : L ^ n * w 0 * π (2 * n) = π (2 * n) := by
  simpa using H.droite 0 (Nat.zero_le _)

theorem homogene_pow_n : Homogene π (2 * n) (L ^ n) :=
  homogene_congr (by ring) (H.grad.homogene_pow' H.hL n)

theorem homogene_w_zero : Homogene π (-(2 * n)) (w 0) := by
  simpa using H.hw 0 (Nat.zero_le _)

/-- **Page 17 (no. 8), the necessary conditions.** For a Lefschetz element `L` (`(6.3)` for all
`i`, with inverses `wᵢ`; `w₀ = Λⁿ` when `Λ` exists, `lefschetz_of_pseudoInverse`), the six
conditions of the leaf are all equivalent: `ℰ^{(2n)} ≠ 0` (1), `ℰ^{(-2n)} ≠ 0` (1'), `π₀ ≠ 0`
(2), `π_{2n} ≠ 0` (2'), `Lⁿ ≠ 0` (3), `w₀ ≠ 0` (3'). The two transcriptions read different arrows
between them; every arrow read holds. -/
@[montpellier "16, 17"]
theorem conditions_necessaires :
    ((∃ x, Homogene π (2 * n) x ∧ x ≠ 0) ↔ π 0 ≠ 0) ∧
    ((∃ x, Homogene π (-(2 * n)) x ∧ x ≠ 0) ↔ π 0 ≠ 0) ∧
    (π (2 * n) ≠ 0 ↔ π 0 ≠ 0) ∧ (L ^ n ≠ 0 ↔ π 0 ≠ 0) ∧ (w 0 ≠ 0 ↔ π 0 ≠ 0) := by
  have G := H.grad
  have hLn := H.homogene_pow_n
  have hw0 := H.homogene_w_zero
  have top : π (2 * n) ≠ 0 ↔ π 0 ≠ 0 := by
    constructor
    · intro h h0
      apply h
      have e : w 0 * π (2 * n) = π 0 * w 0 * π (2 * n) := by
        rw [G.mul_proj hw0 (2 * n)]; congr 3; ring
      rw [← H.droite_zero, mul_assoc, e, h0]; simp
    · intro h h0
      apply h
      have e : L ^ n * π 0 = π (2 * n) * L ^ n * π 0 := by
        rw [G.mul_proj hLn 0]; congr 3; ring
      rw [← H.gauche_zero, mul_assoc, e, h0]; simp
  have pow : L ^ n ≠ 0 ↔ π 0 ≠ 0 := by
    constructor
    · intro h h0; apply h; rw [G.eq_mul_proj_zero hLn, h0, mul_zero]
    · intro h h0; apply h; rw [← H.gauche_zero, h0]; simp
  refine ⟨⟨?_, fun h => ⟨L ^ n, hLn, pow.2 h⟩⟩, ⟨?_, fun h => ⟨w 0, hw0, ?_⟩⟩, top, pow, ?_⟩
  · rintro ⟨x, hx, hx0⟩ h0; exact hx0 (by rw [G.eq_mul_proj_zero hx, h0, mul_zero])
  · rintro ⟨x, hx, hx0⟩
    exact top.1 fun h0 => hx0 (by rw [G.eq_mul_proj_top hx, h0, mul_zero])
  · intro h0; exact top.2 h (by rw [← H.droite_zero, h0]; simp)
  · constructor
    · intro h h0
      have h2 : π (2 * n) = 0 := by by_contra hc; exact top.1 hc h0
      exact h (by rw [G.eq_mul_proj_top hw0, h2, mul_zero])
    · intro h h0; apply h; rw [← H.gauche_zero, h0]; simp

end Lefschetz

end Necessaires

section Dualite

variable {E : Type*} [Ring E] {π : ℤ → E} {n : ℕ}

theorem Graduation.reverse (G : Graduation π n) : Graduation (fun a => π (2 * n - a)) n where
  idem a := G.idem _
  orth a b h := G.orth _ _ (by omega)
  supp a ha := G.supp _ (by simp only [Finset.mem_Icc] at ha ⊢; omega)
  sum := by
    rw [← G.sum]
    refine Finset.sum_nbij' (fun a => 2 * n - a) (fun a => 2 * n - a) ?_ ?_ ?_ ?_ ?_ <;>
      intros <;> simp_all only [Finset.mem_Icc] <;> omega

theorem homogene_reverse {d : ℤ} {x : E} (hx : Homogene π d x) :
    Homogene (fun a => π (2 * n - a)) (-d) x :=
  fun a b hab => hx _ _ (by omega)

/-- **Page 17, N.B.: « `L` se déduit de `Λ` comme `Λ` l'est de `L` ».** If `Λ` has degree `-2`
and satisfies `(6.14)` 1–2, then `Λ` is a Lefschetz element for the reversed grading
`π'ₐ = π_{2n-a}` (in which it has degree `2`), with the powers `L^{n-i}` as inverses. The page
proposes the opposite ring (transposition); reversing the degrees inside `ℰ` suffices. -/
@[montpellier "16, 17"]
theorem Lefschetz.dual {L : E} {w : ℕ → E} (H : Lefschetz π n L w) {Λ : E}
    (hΛ : Homogene π (-2) Λ) (h₁ : ∀ i ≤ n, Λ ^ (n - i) * L ^ (n - i) * π i = π i)
    (h₂ : ∀ i ≤ n, L ^ (n - i) * Λ ^ (n - i) * π (2 * n - i) = π (2 * n - i)) :
    Lefschetz (fun a => π (2 * n - a)) n Λ (fun i => L ^ (n - i)) where
  grad := H.grad.reverse
  hL := homogene_congr (by ring) (homogene_reverse hΛ)
  hw i _ := homogene_congr (by omega) (homogene_reverse (H.grad.homogene_pow' H.hL (n - i)))
  gauche i hi := h₂ i hi
  droite i hi := by
    show Λ ^ (n - i) * L ^ (n - i) * π (2 * n - (2 * n - i)) = π (2 * n - (2 * n - i))
    rw [show (2 * n - (2 * n - i) : ℤ) = i by ring]
    exact h₁ i hi

/-- **Page 17, N.B., with `Λ` given by `(6.7)`.** A pseudo-inverse `Λ` of degree `-2` of a
Lefschetz element is itself a Lefschetz element of the reversed grading. -/
@[montpellier "16, 17"]
theorem dualite {L : E} {w : ℕ → E} (H : Lefschetz π n L w) {p : ℕ → ℕ → E}
    (D : DecompositionPrimitive π n L p) {Λ : E} (hΛ : Homogene π (-2) Λ)
    (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j)) :
    Lefschetz (fun a => π (2 * n - a)) n Λ (fun i => L ^ (n - i)) :=
  have K := (lefschetz_of_pseudoInverse ⊤ H.grad (Subring.mem_top L) H.hL D (Subring.mem_top Λ)
    hΛ r₁ r₂).1
  H.dual hΛ (fun i hi => (K i hi).2.2.1) fun i hi => (K i hi).2.2.2

end Dualite

section Normalisation

variable {E : Type*} [Ring E] {π : ℤ → E} {n : ℕ}

namespace Lefschetz

variable {L : E} {w : ℕ → E} (H : Lefschetz π n L w)
include H

/-- **Page 21: `Lⁿ` generates `ℰ^{(2n)}`.** Every `x` of degree `2n` is `Lⁿ y` with
`y = w₀x ∈ π₀ℰπ₀`. -/
@[montpellier "16, 21"]
theorem base_degre_max {x : E} (hx : Homogene π (2 * n) x) :
    x = L ^ n * (w 0 * x) ∧ w 0 * x = π 0 * (w 0 * x) * π 0 := by
  have G := H.grad
  have e : w 0 * π (2 * n) = π 0 * w 0 * π (2 * n) := by
    rw [G.mul_proj H.homogene_w_zero (2 * n)]; congr 3; ring
  constructor
  · conv_lhs => rw [G.eq_proj_top_mul hx, ← H.droite_zero]
    rw [mul_assoc, mul_assoc, ← G.eq_proj_top_mul hx]
  · have hx0 : x = x * π 0 := G.eq_mul_proj_zero hx
    have hx2 : x = π (2 * n) * x := G.eq_proj_top_mul hx
    calc w 0 * x = w 0 * π (2 * n) * x := by rw [mul_assoc, ← hx2]
      _ = π 0 * w 0 * π (2 * n) * x := by rw [e]
      _ = π 0 * (w 0 * x) := by rw [mul_assoc (π 0 * w 0), ← hx2, mul_assoc]
      _ = π 0 * (w 0 * x) * π 0 := by conv_lhs => rw [hx0]
                                      simp only [mul_assoc]

/-- **Page 21: … and freely.** `Lⁿ y = 0` with `y ∈ π₀ℰ` forces `y = 0`. -/
@[montpellier "16, 21"]
theorem coeff_unique {y : E} (hy : y = π 0 * y) (h : L ^ n * y = 0) : y = 0 := by
  rw [hy, ← H.gauche_zero, mul_assoc, mul_assoc, ← hy, h, mul_zero]

/-- **Page 21, `αβ = 1`.** Over a commutative ring `k`, if `L` and `L'` are Lefschetz elements
with `L'ⁿ = αLⁿ` and `w'₀ = βw₀` (his `Λ'ⁿ = βΛ₀ⁿ`), then `αβπ₀ = π₀`; his computation
`Lⁿ = Lⁿπ₀ = LⁿΛ'ⁿL'ⁿπ₀ = αβLⁿ`, then `coeff_unique`. -/
@[montpellier "16, 21"]
theorem alpha_beta {k : Type*} [CommRing k] [Algebra k E] {L' : E} {w' : ℕ → E}
    (H' : Lefschetz π n L' w') {α β : k} (hα : L' ^ n = α • L ^ n) (hβ : w' 0 = β • w 0) :
    (α * β) • π 0 = π 0 := by
  have G := H.grad
  have e : L ^ n = (α * β) • L ^ n := by
    calc L ^ n = L ^ n * π 0 := G.eq_mul_proj_zero H.homogene_pow_n
      _ = L ^ n * (w' 0 * L' ^ n * π 0) := by rw [H'.gauche_zero]
      _ = (α * β) • (L ^ n * (w 0 * L ^ n * π 0)) := by
          rw [hα, hβ]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (α * β) • L ^ n := by rw [H.gauche_zero, ← G.eq_mul_proj_zero H.homogene_pow_n]
  have := H.coeff_unique (y := (α * β) • π 0 - π 0)
    (by rw [mul_sub, mul_smul_comm, G.idem]) (by
      rw [mul_sub, mul_smul_comm, ← G.eq_mul_proj_zero H.homogene_pow_n, ← e, sub_self])
  exact sub_eq_zero.1 this

/-- **Page 21: « `αβ = 1`, donc `α` et `β` sont des inversibles ».** When `kπ₀` is free. -/
@[montpellier "16, 21"]
theorem alpha_beta_eq_one {k : Type*} [CommRing k] [Algebra k E] {L' : E} {w' : ℕ → E}
    (H' : Lefschetz π n L' w') {α β : k} (hα : L' ^ n = α • L ^ n) (hβ : w' 0 = β • w 0)
    (hlibre : ∀ c : k, c • π 0 = 0 → c = 0) : α * β = 1 := by
  have := H.alpha_beta H' hα hβ
  exact sub_eq_zero.1 (hlibre _ (by rw [sub_smul, one_smul, this, sub_self]))

end Lefschetz

end Normalisation

section Exemples

variable {E : Type*} [Ring E] {π : ℤ → E} {n : ℕ}

/-- When the `πₐ` vanish outside a finite set `S`, homogeneity is checked on `S × S`. -/
theorem homogene_iff_of_supp {S : Finset ℤ} (hS : ∀ a ∉ S, π a = 0) (d : ℤ) (x : E) :
    Homogene π d x ↔ ∀ a ∈ S, ∀ b ∈ S, b ≠ a + d → π b * x * π a = 0 := by
  refine ⟨fun h a _ b _ hab => h a b hab, fun h a b hab => ?_⟩
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · exact h a ha b hb hab
    · rw [hS b hb, zero_mul, zero_mul]
  · rw [hS a ha, mul_zero]

/-- A ring homomorphism carries Lefschetz data to Lefschetz data. -/
theorem Lefschetz.map {F : Type*} [Ring F] (f : E →+* F) {L : E} {w : ℕ → E}
    (H : Lefschetz π n L w) : Lefschetz (fun a => f (π a)) n (f L) (fun i => f (w i)) := by
  have hom : ∀ {d : ℤ} {x : E}, Homogene π d x → Homogene (fun a => f (π a)) d (f x) :=
    fun hx a b hab => by rw [← map_mul, ← map_mul, hx a b hab, map_zero]
  exact
    { grad :=
        { idem := fun a => by rw [← map_mul, H.grad.idem]
          orth := fun a b h => by rw [← map_mul, H.grad.orth a b h, map_zero]
          supp := fun a ha => by rw [H.grad.supp a ha, map_zero]
          sum := by rw [← map_sum, H.grad.sum, map_one] }
      hL := hom H.hL
      hw := fun i hi => hom (H.hw i hi)
      gauche := fun i hi => by simp only [← map_pow, ← map_mul, H.gauche i hi]
      droite := fun i hi => by simp only [← map_pow, ← map_mul, H.droite i hi] }

open Matrix

/-- The ring `Φ₀` of no. 7 for `n = 1`, read on its basis `π₀, π₁, π₂, L, Λ` (page 16):
`M₂(ℤ) × ℤ`, the first factor acting on the chain `P⁰ ⊕ LP⁰` (degrees `0`, `2`), the second on
`P¹` (degree `1`). It is also the subring of `End(ℤ³)` of the matrices supported on the entries
`(0,0), (1,1), (2,2), (2,0), (0,2)`. -/
abbrev PhiUn := Matrix (Fin 2) (Fin 2) ℤ × ℤ

/-- The grading of `PhiUn`: `π₀ = (e₀₀, 0)`, `π₁ = (0, 1)`, `π₂ = (e₁₁, 0)`. -/
def πUn (a : ℤ) : PhiUn :=
  if a = 0 then (single 0 0 1, 0) else if a = 1 then (0, 1) else
    if a = 2 then (single 1 1 1, 0) else 0

/-- Another family: `π'₀ = (e₀₀, 1)`, `π'₁ = 0`, `π'₂ = (e₁₁, 0)`. -/
def πUn' (a : ℤ) : PhiUn :=
  if a = 0 then (single 0 0 1, 1) else if a = 2 then (single 1 1 1, 0) else 0

/-- `L = (e₁₀, 0)`, of degree `2`. -/
def LUn : PhiUn := (single 1 0 1, 0)

/-- `Λ = (e₀₁, 0)`, of degree `-2`. -/
def ΛUn : PhiUn := (single 0 1 1, 0)

/-- The inverses of `(6.3)`: `w₀ = Λ`, `w₁ = 1`. -/
def wUn (i : ℕ) : PhiUn := if i = 0 then ΛUn else 1

/-- The homogeneous elements of `PhiUn` of degree `d`, in coordinates. -/
def CoordHom (d : ℤ) (x : PhiUn) : Prop :=
  (d ≠ 0 → x.1 0 0 = 0 ∧ x.1 1 1 = 0 ∧ x.2 = 0) ∧ (d ≠ 2 → x.1 1 0 = 0) ∧
    (d ≠ -2 → x.1 0 1 = 0)

theorem single_eq_zero_iff' (i j : Fin 2) (c : ℤ) :
    (single i j c : Matrix (Fin 2) (Fin 2) ℤ) = 0 ↔ c = 0 := by
  constructor
  · intro h; simpa using congrFun (congrFun h i) j
  · rintro rfl; simp

theorem πUn_supp : ∀ a ∉ ({0, 1, 2} : Finset ℤ), πUn a = 0 := by
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  simp [πUn, ha.1, ha.2.1, ha.2.2]

theorem πUn'_supp : ∀ a ∉ ({0, 2} : Finset ℤ), πUn' a = 0 := by
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  simp [πUn', ha.1, ha.2]

theorem homogene_πUn_iff (d : ℤ) (x : PhiUn) : Homogene πUn d x ↔ CoordHom d x := by
  rw [homogene_iff_of_supp πUn_supp]
  obtain ⟨A, t⟩ := x
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, CoordHom]
  simp [πUn, single_mul_mul_single, single_eq_zero_iff']
  have e1 : (0 = d) ↔ d = 0 := eq_comm
  have e2 : (2 = d) ↔ d = 2 := eq_comm
  have e3 : (0 = 2 + d) ↔ d = -2 := by omega
  simp only [e1, e2, e3]
  tauto

theorem homogene_πUn'_iff (d : ℤ) (x : PhiUn) : Homogene πUn' d x ↔ CoordHom d x := by
  rw [homogene_iff_of_supp πUn'_supp]
  obtain ⟨A, t⟩ := x
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, CoordHom]
  simp [πUn', single_mul_mul_single, single_eq_zero_iff']
  have e1 : (0 = d) ↔ d = 0 := eq_comm
  have e2 : (2 = d) ↔ d = 2 := eq_comm
  have e3 : (0 = 2 + d) ↔ d = -2 := by omega
  simp only [e1, e2, e3]
  tauto

theorem graduation_πUn : Graduation πUn 1 where
  idem a := by unfold πUn; split_ifs <;> decide +kernel
  orth a b h := by unfold πUn; split_ifs <;> first | omega | decide +kernel
  supp a ha := by
    apply πUn_supp
    simp only [Finset.mem_Icc] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  sum := by
    rw [show Finset.Icc (0 : ℤ) (2 * ((1 : ℕ) : ℤ)) = {0, 1, 2} by decide +kernel]
    decide +kernel

theorem graduation_πUn' : Graduation πUn' 1 where
  idem a := by unfold πUn'; split_ifs <;> decide +kernel
  orth a b h := by unfold πUn'; split_ifs <;> first | omega | decide +kernel
  supp a ha := by
    apply πUn'_supp
    simp only [Finset.mem_Icc] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  sum := by
    rw [show Finset.Icc (0 : ℤ) (2 * ((1 : ℕ) : ℤ)) = {0, 1, 2} by decide +kernel]
    decide +kernel

theorem lefschetz_πUn : Lefschetz πUn 1 LUn wUn where
  grad := graduation_πUn
  hL := (homogene_iff_of_supp πUn_supp _ _).2 (by decide +kernel)
  hw i hi := by
    interval_cases i <;> exact (homogene_iff_of_supp πUn_supp _ _).2 (by decide +kernel)
  gauche i hi := by interval_cases i <;> decide +kernel
  droite i hi := by interval_cases i <;> decide +kernel

/-- **Page 9, Théorème (v): false as stated.** « Les `πᵢ ∈ ℰ`, et ils sont la seule famille
d'éléments de `ℰ` satisfaisant (1.1.) et (1.3) a) et b), ou (1.4) ». In the ring `Φ₀` of
`n = 1` (`PhiUn`), `L` satisfies the Lefschetz condition `(6.3)` for the grading `π`; the family
`π'₀ = π₀ + π₁`, `π'₁ = 0`, `π'₂ = π₂` also satisfies `(1.1)` and `(3.0)` and has exactly the same
homogeneous elements in every degree (so `(1.3)` and `(1.4)` hold for it), and `π' ≠ π`. What
holds is `unicite_lefschetz`: `π'` fails `(3.1)₀`, and `L` is not Lefschetz for `π'`. The same
witness, with `ℰ = Φ₀` and `u = id`, refutes the first sentence of the Cor. of page 16 (the `πᵢ`
determined by the graded ring structure through `(1.1)` and `(1.3)`). -/
@[montpellier "16, 9"]
theorem seule_famille_fausse :
    Lefschetz πUn 1 LUn wUn ∧ Graduation πUn' 1 ∧
      (∀ d x, Homogene πUn d x ↔ Homogene πUn' d x) ∧ πUn ≠ πUn' :=
  ⟨lefschetz_πUn, graduation_πUn', fun d x => by rw [homogene_πUn_iff, homogene_πUn'_iff],
    fun h => absurd (congrFun h 1) (by decide +kernel)⟩

/-- Conjugation by the unit `1 + L` of `PhiUn` (`L² = 0`). -/
def conjUn : PhiUn →+* PhiUn where
  toFun x := (1 + LUn) * x * (1 - LUn)
  map_one' := by decide +kernel
  map_mul' x y := by
    have h : (1 - LUn) * (1 + LUn) = 1 := by decide +kernel
    calc (1 + LUn) * (x * y) * (1 - LUn)
        = (1 + LUn) * x * ((1 - LUn) * (1 + LUn)) * y * (1 - LUn) := by
          rw [h, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]

/-- **Page 16, Question, « Non ».** Without the grading, a homomorphism `u : Φ₀ → ℰ` is not
determined by `u(L₀) = L`: in `Φ₀` for `n = 1`, where `ℤ[L] = ℤ + ℤL` (`L² = 0`), conjugation by
`1 + L` fixes `L`, moves `π₀`, and carries the Lefschetz data `(π, L, w)` to Lefschetz data for
another grading. « Il faut donc se donner en même temps `L` et les `πᵢ`. » -/
@[montpellier "16, 16"]
theorem question_non :
    LUn * LUn = 0 ∧ conjUn LUn = LUn ∧ conjUn (πUn 0) ≠ πUn 0 ∧
      Lefschetz (fun a => conjUn (πUn a)) 1 LUn (fun i => conjUn (wUn i)) := by
  have hL : conjUn LUn = LUn := by decide +kernel
  refine ⟨by decide +kernel, hL, by decide +kernel, ?_⟩
  have := lefschetz_πUn.map conjUn
  rwa [hL] at this

/-- **Page 16, Cor., as written: false.** The existence criterion reads
`(wᵢL^{n-i} - 1)π_{2n-i} = 0` (both transcriptions: `πᵢ` struck, `π_{2n-i}` written). In `Φ₀`
for `n = 1`, where `L` is a Lefschetz element, no `w₀` satisfies it, since `Lπ₂ = 0`. The two
conditions of `(6.3)ᵢ` are meant (`proposition_page_14`). -/
@[montpellier "16, 16"]
theorem cor_page_16_tel_quel :
    Lefschetz πUn 1 LUn wUn ∧ ∀ w : PhiUn, (w * LUn ^ (1 - 0) - 1) * πUn (2 * 1 - 0) ≠ 0 := by
  refine ⟨lefschetz_πUn, fun w => ?_⟩
  rw [sub_mul, one_mul, mul_assoc, show LUn ^ (1 - 0) * πUn (2 * 1 - 0) = 0 by decide +kernel,
    mul_zero, zero_sub, neg_ne_zero]
  decide +kernel

/-- The six-dimensional algebra of page 21, acting on itself in the basis
`1, L, L', L², LL', L³` (degrees `0, 2, 2, 4, 4, 6`): multiplication by `L`. -/
def L6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 1, 0]

/-- Multiplication by `L'` in the same basis. -/
def L6' : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0; 0, 1, 1, 0, 0, 0; 0, 0, 0, 1, 1, 0]

/-- The grading of the six-dimensional algebra, `n = 3`. -/
def π6 (a : ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  if a = 0 then diagonal ![1, 0, 0, 0, 0, 0] else if a = 2 then diagonal ![0, 1, 1, 0, 0, 0]
    else if a = 4 then diagonal ![0, 0, 0, 1, 1, 0] else if a = 6 then diagonal ![0, 0, 0, 0, 0, 1]
    else 0

/-- The inverses `wᵢ` of `L^{3-i}` (`w₀ : L³ ↦ 1`, `w₂ : L² ↦ L, LL' ↦ L'`). -/
def w6 (i : ℕ) : Matrix (Fin 6) (Fin 6) ℤ :=
  if i = 0 then single 0 5 1 else if i = 2 then single 1 3 1 + single 2 4 1
    else if i = 3 then 1 else 0

theorem π6_supp : ∀ a ∉ ({0, 2, 4, 6} : Finset ℤ), π6 a = 0 := by
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  simp [π6, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]

/-- **Page 21: the relations.** `L`, `L'` commute, `L⁴ = 0`, `L'² = LL'`, `L²L' = L³`,
`L³L' = 0`. -/
@[montpellier "16, 21"]
theorem six_relations :
    L6 * L6' = L6' * L6 ∧ L6 ^ 4 = 0 ∧ L6' ^ 2 = L6 * L6' ∧ L6 ^ 2 * L6' = L6 ^ 3 ∧
      L6 ^ 3 * L6' = 0 := by
  decide +kernel

/-- **Page 21: the basis `1 ‖ L, L' ‖ L², LL' ‖ L³`.** Applied to the unit `e₀`, the six
monomials give the six basis vectors (they are independent), and multiplication by `L` or `L'`
keeps their span: the algebra generated by `L`, `L'` is free of rank `6` on them. -/
@[montpellier "16, 21"]
theorem six_base :
    (1 : Matrix (Fin 6) (Fin 6) ℤ) *ᵥ Pi.single 0 1 = Pi.single 0 1 ∧
    L6 *ᵥ Pi.single 0 1 = Pi.single 1 1 ∧ L6' *ᵥ Pi.single 0 1 = Pi.single 2 1 ∧
    L6 ^ 2 *ᵥ Pi.single 0 1 = Pi.single 3 1 ∧ (L6 * L6') *ᵥ Pi.single 0 1 = Pi.single 4 1 ∧
    L6 ^ 3 *ᵥ Pi.single 0 1 = Pi.single 5 1 ∧
    L6 * L6 = L6 ^ 2 ∧ L6' * L6 = L6 * L6' ∧ L6' * L6' = L6 * L6' ∧ L6 * L6 ^ 2 = L6 ^ 3 ∧
    L6' * L6 ^ 2 = L6 ^ 3 ∧ L6 * (L6 * L6') = L6 ^ 3 ∧ L6' * (L6 * L6') = L6 ^ 3 ∧
    L6 * L6 ^ 3 = 0 ∧ L6' * L6 ^ 3 = 0 := by
  decide +kernel

/-- **Page 21: « `L` est lefschetzien ».** `L` satisfies `(6.3)` for the grading by degree. -/
@[montpellier "16, 21"]
theorem six_lefschetz : Lefschetz π6 3 L6 w6 where
  grad :=
    { idem := fun a => by unfold π6; split_ifs <;> decide +kernel
      orth := fun a b h => by unfold π6; split_ifs <;> first | omega | decide +kernel
      supp := fun a ha => by
        apply π6_supp
        simp only [Finset.mem_Icc] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      sum := by
        rw [← Finset.sum_subset (s₁ := ({0, 2, 4, 6} : Finset ℤ)) (by decide +kernel)
          fun a _ ha => π6_supp a ha]
        decide +kernel }
  hL := (homogene_iff_of_supp π6_supp _ _).2 (by decide +kernel)
  hw i hi := by
    interval_cases i <;> exact (homogene_iff_of_supp π6_supp _ _).2 (by decide +kernel)
  gauche i hi := by interval_cases i <;> decide +kernel
  droite i hi := by interval_cases i <;> decide +kernel

/-- **Page 21: « `L'` ne l'est pas, bien que `L'³ = L³` ! ».** `L'³ = L³ ≠ 0`, but
`L' : M² → M⁴` kills `L - L'`, so no `w` has `wL'π₂ = π₂`, and `L'` is not a Lefschetz element
for any inverses. -/
@[montpellier "16, 21"]
theorem six_pas_lefschetz :
    L6' ^ 3 = L6 ^ 3 ∧ L6 ^ 3 ≠ 0 ∧ (∀ w : Matrix (Fin 6) (Fin 6) ℤ, w * L6' * π6 2 ≠ π6 2) ∧
      ∀ w : ℕ → Matrix (Fin 6) (Fin 6) ℤ, ¬ Lefschetz π6 3 L6' w := by
  have key : ∀ w : Matrix (Fin 6) (Fin 6) ℤ, w * L6' * π6 2 ≠ π6 2 := by
    intro w h
    set v : Fin 6 → ℤ := ![0, 1, -1, 0, 0, 0]
    have h1 := congrArg (fun M => M *ᵥ v) h
    rw [mul_assoc, ← mulVec_mulVec, show (L6' * π6 2) *ᵥ v = 0 by decide +kernel, mulVec_zero,
      show π6 2 *ᵥ v = v by decide +kernel] at h1
    exact absurd h1.symm (by decide +kernel)
  refine ⟨by decide +kernel, by decide +kernel, key, fun w H => key (w 2) ?_⟩
  simpa using H.gauche 2 (by norm_num)

/-- The middle pairing `M² × M⁴ → M⁶` of the same algebra is degenerate (`L - L'` pairs to zero
with `L²` and `LL'`): the algebra is not Gorenstein (finding `16-page-21-not-gorenstein`; the
edition's remark, not on the page). -/
theorem six_non_gorenstein :
    (L6 - L6') * L6 ^ 2 = 0 ∧ (L6 - L6') * (L6 * L6') = 0 ∧ L6 - L6' ≠ 0 := by
  decide +kernel

end Exemples

section Lemme

variable {E : Type*} [Ring E] {π : ℤ → E} {n : ℕ}

theorem composante_mul_proj (G : Graduation π n) (d : ℤ) (x : E) {a : ℤ}
    (ha : a ∈ Finset.Icc (0 : ℤ) (2 * n)) : composante π n d x * π a = π (a + d) * x * π a := by
  rw [composante, Finset.sum_mul]
  refine (Finset.sum_eq_single a (fun b _ hb => ?_) fun h => absurd ha h).trans ?_
  · rw [mul_assoc, G.orth b a hb, mul_zero]
  · rw [mul_assoc, G.idem]

/-- **Pages 50–54, Lemme (corrected proof).** Let `A` be a subring of a graded ring `E`, stable
under homogeneous components (`pr_ν`), let `E` carry a transposition `τ` (an anti-automorphism
with `τ(πₐ) = π_{2n-a}`, `τ(ζ) = ζ`), and let `ζ` have degree `2`. The page also asks `A` to be
stable under `τ` and to contain `ζ`; neither is needed here. If for every `i < n` some
`uᵢ ∈ A` has `uᵢ ζ^{n-i} = id` on `Hⁱ` (`uᵢζ^{n-i}πᵢ = πᵢ`), then `ζ` is a Lefschetz element
with inverses in `A`. The page's induction through `T_k` has a gap (`ζ^{n-k}T_k` is not zero on
`H^α`, `k < α ≤ 2k`); the proof here follows no. 5 instead: the component of degree
`-(2n-2i)` of `uᵢ` is a left inverse, the component of `τ(uᵢ)` a right inverse on `H^{2n-i}`,
and the two agree there (`inverse_unique_sur_haut`). -/
@[montpellier "16, 50–54"]
theorem lefschetz_of_transposition (A : Subring E) (G : Graduation π n) (τ : E →+* Eᵐᵒᵖ)
    (hτπ : ∀ a, τ (π a) = MulOpposite.op (π (2 * n - a))) {ζ : E}
    (hτζ : τ ζ = MulOpposite.op ζ) (hpr : ∀ x ∈ A, ∀ ν, composante π n ν x ∈ A)
    (hζ : Homogene π 2 ζ) (u : ℕ → E) (huA : ∀ i < n, u i ∈ A)
    (hu : ∀ i < n, u i * ζ ^ (n - i) * π i = π i) :
    ∃ w : ℕ → E, Lefschetz π n ζ w ∧ ∀ i ≤ n, w i ∈ A := by
  set w : ℕ → E := fun i => if i < n then composante π n (-(2 * ((n : ℤ) - i))) (u i) else 1
  have hk : ∀ i ≤ n, Homogene π (2 * ((n : ℤ) - i)) (ζ ^ (n - i)) := fun i hi =>
    homogene_congr (by omega) (G.homogene_pow' hζ (n - i))
  have memT : ∀ i ≤ n, (2 * n - i : ℤ) ∈ Finset.Icc (0 : ℤ) (2 * n) := fun i hi => by
    simp only [Finset.mem_Icc]; omega
  have hw : ∀ i ≤ n, Homogene π (-(2 * ((n : ℤ) - i))) (w i) := by
    intro i hi
    by_cases h : i < n
    · simp only [w, h, ↓reduceIte]; exact composante_homogene G _ _
    · have hin : i = n := by omega
      subst hin; simpa [w] using G.homogene_one
  have e1 : ∀ i ≤ n, ζ ^ (n - i) * π i = π (2 * n - i) * (ζ ^ (n - i) * π i) := fun i hi => by
    have := G.mul_proj (hk i hi) i
    rw [show (i : ℤ) + 2 * ((n : ℤ) - i) = 2 * n - i by ring] at this
    rw [← mul_assoc]; exact this
  have hcomm : ∀ i ≤ n, ζ ^ (n - i) * π i = π (2 * n - i) * ζ ^ (n - i) := fun i hi =>
    (G.comm (hk i hi) (show 2 * (n : ℤ) - i = i + 2 * ((n : ℤ) - i) by ring)).symm
  have gauche : ∀ i ≤ n, w i * ζ ^ (n - i) * π i = π i := by
    intro i hi
    by_cases h : i < n
    · simp only [w, h, ↓reduceIte]
      set c := composante π n (-(2 * ((n : ℤ) - i))) (u i)
      calc c * ζ ^ (n - i) * π i = c * (π (2 * n - i) * (ζ ^ (n - i) * π i)) := by
            rw [mul_assoc c, ← e1 i hi]
        _ = c * π (2 * n - i) * (ζ ^ (n - i) * π i) := (mul_assoc _ _ _).symm
        _ = π i * u i * π (2 * n - i) * (ζ ^ (n - i) * π i) := by
            rw [composante_mul_proj G _ _ (memT i hi),
              show 2 * (n : ℤ) - i + -(2 * ((n : ℤ) - i)) = i by ring]
        _ = π i * (u i * (π (2 * n - i) * (ζ ^ (n - i) * π i))) := by simp only [mul_assoc]
        _ = π i * (u i * ζ ^ (n - i) * π i) := by rw [← e1 i hi]; simp only [mul_assoc]
        _ = π i := by rw [hu i h, G.idem]
    · have hin : i = n := by omega
      subst hin; simp [w]
  have droite : ∀ i ≤ n, ζ ^ (n - i) * w i * π (2 * n - i) = π (2 * n - i) := by
    intro i hi
    by_cases h : i < n
    · set u' := (τ (u i)).unop
      have hτ := congrArg MulOpposite.unop (congrArg τ (hu i h))
      simp only [map_mul, map_pow, hτπ, hτζ, MulOpposite.unop_mul, MulOpposite.unop_pow,
        MulOpposite.unop_op] at hτ
      have hτ' : π (2 * n - i) * ζ ^ (n - i) * u' = π (2 * n - i) :=
        (mul_assoc _ _ _).trans hτ
      set w' := composante π n (-(2 * ((n : ℤ) - i))) u'
      have hw' : Homogene π (-(2 * ((n : ℤ) - i))) w' := composante_homogene G _ _
      have d' : ζ ^ (n - i) * w' * π (2 * n - i) = π (2 * n - i) := by
        calc ζ ^ (n - i) * w' * π (2 * n - i) = ζ ^ (n - i) * (π i * u' * π (2 * n - i)) := by
              rw [mul_assoc, composante_mul_proj G _ _ (memT i hi),
                show 2 * (n : ℤ) - i + -(2 * ((n : ℤ) - i)) = i by ring]
          _ = ζ ^ (n - i) * π i * u' * π (2 * n - i) := by simp only [mul_assoc]
          _ = π (2 * n - i) * ζ ^ (n - i) * u' * π (2 * n - i) := by rw [hcomm i hi]
          _ = π (2 * n - i) := by rw [hτ', G.idem]
      have eq := inverse_unique_sur_haut G hw' (gauche i hi) d'
      rw [mul_assoc, eq, ← mul_assoc, d']
    · have hin : i = n := by omega
      subst hin; simp [w]
  refine ⟨w, ⟨G, hζ, hw, gauche, droite⟩, fun i hi => ?_⟩
  by_cases h : i < n
  · simp only [w, h, ↓reduceIte]; exact hpr _ (huA i h) _
  · simp only [w, h, ↓reduceIte]; exact A.one_mem

/-- **Pages 50–54, Lemme: « Alors `A` contient `L` [read `Λ`], et les projections sur les facteurs
élémentaires `ζʲPⁱ` ».** Under the hypotheses of `lefschetz_of_transposition`, `A` contains the
grading projectors, the projectors of the primitive decomposition of `ζ`, and its pseudo-inverse
`Λ` of degree `-2` (`(6.7)`). The statement is true; the page's proof has a gap. -/
@[montpellier "16, 50–54"]
theorem lemme_page_50 (A : Subring E) (G : Graduation π n) (τ : E →+* Eᵐᵒᵖ)
    (hτπ : ∀ a, τ (π a) = MulOpposite.op (π (2 * n - a))) {ζ : E}
    (hτζ : τ ζ = MulOpposite.op ζ)
    (hpr : ∀ x ∈ A, ∀ ν, composante π n ν x ∈ A) (hζA : ζ ∈ A) (hζ : Homogene π 2 ζ)
    (u : ℕ → E) (huA : ∀ i < n, u i ∈ A) (hu : ∀ i < n, u i * ζ ^ (n - i) * π i = π i) :
    ∃ p : ℕ → ℕ → E, DecompositionPrimitive π n ζ p ∧ (∀ a, π a ∈ A) ∧
      (∀ j ≤ n, ∀ β ≤ n - j, p j β ∈ A) ∧
      ∃ Λ ∈ A, Homogene π (-2) Λ ∧
        ζ * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0 ∧
        Λ * ζ = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j) := by
  obtain ⟨w, H, hwA⟩ := lefschetz_of_transposition A G τ hτπ hτζ hpr hζ u huA hu
  exact critere_lefschetz_decomposition A G hζA hζ hwA H.hw H.gauche H.droite

/-- **Page 50, Corollaire: (i) ⇔ (ii).** For `A` as in the Lemme: `A` contains a pseudo-inverse
`Λ` of `ζ` of degree `-2` (`(6.7)`, « `L` algébrique ») if and only if for every `i < n` some
element of `A` inverts `ζ^{n-i}` on `Hⁱ` (the page writes the operator inverted as `ζⁱ`, or
`Jⁱ` in the second transcription; `ζ^{n-i}` is meant); then the projections on the elementary
factors and on the `Hⁱ` lie in `A` (`lemme_page_50`). -/
@[montpellier "16, 50"]
theorem corollaire_page_50 (A : Subring E) (G : Graduation π n) (τ : E →+* Eᵐᵒᵖ)
    (hτπ : ∀ a, τ (π a) = MulOpposite.op (π (2 * n - a))) {ζ : E}
    (hτζ : τ ζ = MulOpposite.op ζ)
    (hpr : ∀ x ∈ A, ∀ ν, composante π n ν x ∈ A) (hζA : ζ ∈ A) (hζ : Homogene π 2 ζ)
    {p : ℕ → ℕ → E} (D : DecompositionPrimitive π n ζ p) :
    (∃ Λ ∈ A, Homogene π (-2) Λ ∧ ζ * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0 ∧
        Λ * ζ = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j)) ↔
      ∃ u : ℕ → E, ∀ i < n, u i ∈ A ∧ u i * ζ ^ (n - i) * π i = π i := by
  constructor
  · rintro ⟨Λ, hΛA, hΛ, r₁, r₂⟩
    have K := (lefschetz_of_pseudoInverse A G hζA hζ D hΛA hΛ r₁ r₂).1
    exact ⟨fun i => Λ ^ (n - i), fun i hi => ⟨(K i hi.le).1, (K i hi.le).2.2.1⟩⟩
  · rintro ⟨u, hu⟩
    obtain ⟨w, H, hwA⟩ := lefschetz_of_transposition A G τ hτπ hτζ hpr hζ u
      (fun i hi => (hu i hi).1) fun i hi => (hu i hi).2
    exact ((lefschetz_iff_pseudoInverse A G hζA hζ D).1
      ⟨w, fun i hi => ⟨hwA i hi, H.hw i hi, H.gauche i hi, H.droite i hi⟩⟩)

/-- **Page 50, Corollaire, with the range `i ≤ n`.** The page lets `i` run over `1 ≤ i ≤ n`;
`corollaire_page_50` takes `i < n` (degrees `0, …, n - 1`, with `ζ^{n-i}`). Adding `i = n` changes
nothing: `ζ⁰ = 1` on `Hⁿ` is inverted by `1 ∈ A`. -/
theorem corollaire_page_50_le (A : Subring E) (G : Graduation π n) (τ : E →+* Eᵐᵒᵖ)
    (hτπ : ∀ a, τ (π a) = MulOpposite.op (π (2 * n - a))) {ζ : E}
    (hτζ : τ ζ = MulOpposite.op ζ)
    (hpr : ∀ x ∈ A, ∀ ν, composante π n ν x ∈ A) (hζA : ζ ∈ A) (hζ : Homogene π 2 ζ)
    {p : ℕ → ℕ → E} (D : DecompositionPrimitive π n ζ p) :
    (∃ Λ ∈ A, Homogene π (-2) Λ ∧ ζ * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0 ∧
        Λ * ζ = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j)) ↔
      ∃ u : ℕ → E, ∀ i ≤ n, u i ∈ A ∧ u i * ζ ^ (n - i) * π i = π i := by
  rw [corollaire_page_50 A G τ hτπ hτζ hpr hζA hζ D]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun i => if i < n then u i else 1, fun i hi => ?_⟩
    by_cases h : i < n
    · simpa only [h, ↓reduceIte] using hu i h
    · obtain rfl : i = n := by omega
      simp [A.one_mem]
  · rintro ⟨u, hu⟩
    exact ⟨u, fun i hi => hu i hi.le⟩

end Lemme

section Universel

/-! ### No. 7 (pages 14–16): the universal ring `Φ₀`

The page defines `Φ₀` by a basis `φ^{β,α}_i` and the multiplication table
`φ^{β',α'}_{i'} φ^{β,α}_i = δ_{ii'} δ_{βα'} φ^{β',α}_i`; `φ^{β,α}_i` is the map
`L^αPⁱ → L^βPⁱ`. A ring homomorphism `Φ₀ → E` is therefore the same as a family of elements of
`E` indexed by the basis, satisfying the table and sending the sum of the `φ^{β,β}_i` to `1`
(`HomPhi0`). The indices run over `i ≤ n` and `α, β ≤ n - i` (a chain `Pⁱ, LPⁱ, …, L^{n-i}Pⁱ`);
the page's range `α, β ≤ 2n - i` would add elements that are zero
(`DecompositionPrimitive.primitif`: `L^β` kills `Pⁱ` for `β > n - i`). -/

variable {E : Type*} [Ring E] {π : ℤ → E} {n : ℕ}

/-- A ring homomorphism from `Φ₀` to `E`, given by the images `e j β α` of the basis elements
`φ^{β,α}_j` (`j ≤ n`, `α, β ≤ n - j`), subject to the multiplication table of page 14. -/
structure HomPhi0 (E : Type*) [Ring E] (n : ℕ) where
  /-- The image of `φ^{β,α}_j`. -/
  e : ℕ → ℕ → ℕ → E
  table : ∀ j ≤ n, ∀ β' ≤ n - j, ∀ α' ≤ n - j, ∀ k ≤ n, ∀ β ≤ n - k, ∀ α ≤ n - k,
    e j β' α' * e k β α = if j = k ∧ α' = β then e j β' α else 0
  unit : ∑ j ∈ Finset.range (n + 1), ∑ β ∈ Finset.range (n - j + 1), e j β β = 1

namespace HomPhi0

variable (φ : HomPhi0 E n)

/-- The image of `L₀ = ∑ φ^{β+1,β}_j`. -/
def L : E := ∑ j ∈ Finset.range (n + 1), ∑ β ∈ Finset.range (n - j), φ.e j (β + 1) β

/-- The image of `Λ₀ = ∑ φ^{β,β+1}_j`. -/
def Λ : E := ∑ j ∈ Finset.range (n + 1), ∑ β ∈ Finset.range (n - j), φ.e j β (β + 1)

/-- The image of `πₐ = ∑_{j + 2β = a} φ^{β,β}_j`. -/
def proj (a : ℤ) : E :=
  ∑ j ∈ Finset.range (n + 1), ∑ β ∈ Finset.range (n - j + 1),
    if a = (j : ℤ) + 2 * β then φ.e j β β else 0

theorem somme_ite {m : ℕ → ℕ} {j : ℕ} (hj : j ≤ n) (Q : ℕ → ℕ → Prop)
    [∀ k δ, Decidable (Q k δ)] (P : ℕ → Prop) [DecidablePred P]
    (hQ : ∀ k δ, Q k δ ↔ k = j ∧ P δ) (g : ℕ → ℕ → E) :
    ∑ k ∈ Finset.range (n + 1), ∑ δ ∈ Finset.range (m k), (if Q k δ then g k δ else 0) =
      ∑ δ ∈ Finset.range (m j), if P δ then g j δ else 0 := by
  rw [Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun δ _ => by simp only [hQ, true_and]
  · intro k _ hk; exact Finset.sum_eq_zero fun δ _ => by simp [hQ, hk]
  · intro h; simp at h; omega

/-- `L e^{γ,α}_j = e^{γ+1,α}_j` (`0` at the top of the chain). -/
theorem L_mul {j γ α : ℕ} (hj : j ≤ n) (hγ : γ ≤ n - j) (hα : α ≤ n - j) :
    φ.L * φ.e j γ α = if γ < n - j then φ.e j (γ + 1) α else 0 := by
  simp only [L, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun δ hδ =>
    φ.table k (by simp only [Finset.mem_range] at hk; omega) (δ + 1)
      (by simp only [Finset.mem_range] at hk hδ; omega) δ
      (by simp only [Finset.mem_range] at hk hδ; omega) j hj γ hγ α hα]
  refine (somme_ite (m := fun k => n - k) hj (fun k δ => k = j ∧ δ = γ) (fun δ => δ = γ)
    (fun _ _ => Iff.rfl) (fun k δ => φ.e k (δ + 1) α)).trans ?_
  rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]

/-- `Λ e^{γ,α}_j = e^{γ-1,α}_j` (`0` at the bottom of the chain). -/
theorem Λ_mul {j γ α : ℕ} (hj : j ≤ n) (hγ : γ ≤ n - j) (hα : α ≤ n - j) :
    φ.Λ * φ.e j γ α = if 1 ≤ γ then φ.e j (γ - 1) α else 0 := by
  simp only [Λ, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun δ hδ =>
    φ.table k (by simp only [Finset.mem_range] at hk; omega) δ
      (by simp only [Finset.mem_range] at hk hδ; omega) (δ + 1)
      (by simp only [Finset.mem_range] at hk hδ; omega) j hj γ hγ α hα]
  refine (somme_ite (m := fun k => n - k) hj (fun k δ => k = j ∧ δ + 1 = γ) (fun δ => δ + 1 = γ)
    (fun _ _ => Iff.rfl) (fun k δ => φ.e k δ α)).trans ?_
  rcases Nat.eq_zero_or_pos γ with h | h
  · subst h; simp
  · rw [Finset.sum_congr rfl fun δ _ => if_congr (show δ + 1 = γ ↔ δ = γ - 1 by omega) rfl rfl,
      Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    rw [ite_eq_left (by omega), ite_eq_left (by omega : 1 ≤ γ)]

/-- `e^{β,γ}_j L = e^{β,γ-1}_j`. -/
theorem mul_L {j β γ : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hγ : γ ≤ n - j) :
    φ.e j β γ * φ.L = if 1 ≤ γ then φ.e j β (γ - 1) else 0 := by
  simp only [L, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun δ hδ =>
    φ.table j hj β hβ γ hγ k (by simp only [Finset.mem_range] at hk; omega) (δ + 1)
      (by simp only [Finset.mem_range] at hk hδ; omega) δ
      (by simp only [Finset.mem_range] at hk hδ; omega)]
  refine (somme_ite (m := fun k => n - k) hj (fun k δ => j = k ∧ γ = δ + 1) (fun δ => δ + 1 = γ)
    (fun _ _ => by omega) (fun _ δ => φ.e j β δ)).trans ?_
  rcases Nat.eq_zero_or_pos γ with h | h
  · subst h; simp
  · rw [Finset.sum_congr rfl fun δ _ => if_congr (show δ + 1 = γ ↔ δ = γ - 1 by omega) rfl rfl,
      Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    rw [ite_eq_left (by omega), ite_eq_left (by omega : 1 ≤ γ)]

/-- `e^{β,γ}_j Λ = e^{β,γ+1}_j`. -/
theorem mul_Λ {j β γ : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hγ : γ ≤ n - j) :
    φ.e j β γ * φ.Λ = if γ < n - j then φ.e j β (γ + 1) else 0 := by
  simp only [Λ, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun δ hδ =>
    φ.table j hj β hβ γ hγ k (by simp only [Finset.mem_range] at hk; omega) δ
      (by simp only [Finset.mem_range] at hk hδ; omega) (δ + 1)
      (by simp only [Finset.mem_range] at hk hδ; omega)]
  refine (somme_ite (m := fun k => n - k) hj (fun k δ => j = k ∧ γ = δ) (fun δ => δ = γ)
    (fun _ _ => by omega) (fun _ δ => φ.e j β (δ + 1))).trans ?_
  rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]

theorem proj_mul {j β α : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hα : α ≤ n - j) (a : ℤ) :
    φ.proj a * φ.e j β α = if a = (j : ℤ) + 2 * β then φ.e j β α else 0 := by
  simp only [proj, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun δ hδ => by
    rw [φ.table k (by simp only [Finset.mem_range] at hk; omega) δ
      (by simp only [Finset.mem_range] at hk hδ; omega) δ
      (by simp only [Finset.mem_range] at hk hδ; omega) j hj β hβ α hα]]
  refine (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun δ _ => ?_).trans
    (somme_ite (m := fun k => n - k + 1) hj (fun k δ => k = j ∧ δ = β) (fun δ => δ = β)
      (fun _ _ => Iff.rfl) (fun k δ => if a = (k : ℤ) + 2 * δ then φ.e k δ α else 0)) |>.trans ?_
  · by_cases h : k = j ∧ δ = β
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h]; simp [h]
  · rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]; rw [ite_eq_left (by omega)]

theorem mul_proj {j β α : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hα : α ≤ n - j) (a : ℤ) :
    φ.e j β α * φ.proj a = if a = (j : ℤ) + 2 * α then φ.e j β α else 0 := by
  simp only [proj, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun δ hδ => by
    rw [φ.table j hj β hβ α hα k (by simp only [Finset.mem_range] at hk; omega) δ
      (by simp only [Finset.mem_range] at hk hδ; omega) δ
      (by simp only [Finset.mem_range] at hk hδ; omega)]]
  refine (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun δ _ => ?_).trans
    (somme_ite (m := fun k => n - k + 1) hj (fun k δ => k = j ∧ δ = α) (fun δ => δ = α)
      (fun _ _ => Iff.rfl) (fun k δ => if a = (k : ℤ) + 2 * δ then φ.e j β δ else 0)) |>.trans ?_
  · by_cases h : k = j ∧ δ = α
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h' : ¬ (j = k ∧ α = δ) := fun e => h ⟨e.1.symm, e.2.symm⟩
      rw [ite_eq_right h]; simp [h']
  · rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]; rw [ite_eq_left (by omega)]

theorem L_pow_mul {j α : ℕ} (hj : j ≤ n) (hα : α ≤ n - j) :
    ∀ m ≤ n - j, φ.L ^ m * φ.e j 0 α = φ.e j m α := by
  intro m
  induction m with
  | zero => intro _; rw [pow_zero, one_mul]
  | succ m ih =>
    intro hm
    rw [pow_succ', mul_assoc, ih (by omega), φ.L_mul hj (by omega) hα, ite_eq_left (by omega)]

theorem Λ_pow_mul {j α : ℕ} (hj : j ≤ n) (hα : α ≤ n - j) :
    ∀ m ≤ α, φ.Λ ^ m * φ.e j α α = φ.e j (α - m) α := by
  intro m
  induction m with
  | zero => intro _; rw [pow_zero, one_mul, Nat.sub_zero]
  | succ m ih =>
    intro hm
    rw [pow_succ', mul_assoc, ih (by omega), φ.Λ_mul hj (by omega) hα, ite_eq_left (by omega),
      show α - m - 1 = α - (m + 1) by omega]

/-- The images of the diagonal basis elements form a primitive decomposition of the image of
`L₀`, for the grading by the images of the `πₐ`. -/
theorem decomposition : DecompositionPrimitive φ.proj n φ.L (fun j β => φ.e j β β) where
  idem j hj β hβ := by rw [φ.table j hj β hβ β hβ j hj β hβ β hβ, ite_eq_left ⟨rfl, rfl⟩]
  orth j hj β hβ k hk γ hγ hne := by
    rw [φ.table j hj β hβ β hβ k hk γ hγ γ hγ, ite_eq_right]
    rintro ⟨rfl, rfl⟩; exact hne rfl
  sum := φ.unit
  left j hj β hβ a := φ.proj_mul hj hβ hβ a
  right j hj β hβ a := φ.mul_proj hj hβ hβ a
  comm j hj β hβ := by
    rw [φ.L_mul hj hβ.le hβ.le, ite_eq_left hβ, φ.mul_L hj (by omega) (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel]
  top j hj := by rw [φ.L_mul hj le_rfl (by omega), ite_eq_right (lt_irrefl _)]
  image j hj β hβ := ⟨φ.e j 0 β, by
    rw [φ.L_pow_mul hj (Nat.zero_le _) β hβ, φ.table j hj β hβ 0 (Nat.zero_le _) j hj 0
      (Nat.zero_le _) β hβ, ite_eq_left ⟨rfl, rfl⟩]⟩

theorem L_mul_Λ :
    φ.L * φ.Λ = 1 - ∑ j ∈ Finset.range (n + 1), φ.e j 0 0 := by
  rw [eq_sub_iff_add_eq, ← φ.unit, Λ, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [Finset.mul_sum, Finset.sum_range_succ']
  congr 1
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [Finset.mem_range] at hβ
  rw [φ.L_mul (by omega) (by omega) (by omega), ite_eq_left hβ]

theorem Λ_mul_L :
    φ.Λ * φ.L = 1 - ∑ j ∈ Finset.range (n + 1), φ.e j (n - j) (n - j) := by
  rw [eq_sub_iff_add_eq, ← φ.unit, Λ, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [Finset.sum_mul, Finset.sum_range_succ]
  congr 1
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [Finset.mem_range] at hβ
  rw [φ.mul_L (by omega) (by omega) (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]

theorem homogene_Λ : Homogene φ.proj (-2) φ.Λ := by
  refine homogene_sum _ fun j hj => homogene_sum _ fun β hβ => ?_
  rw [Finset.mem_range] at hj hβ
  intro a b hab
  rw [φ.proj_mul (by omega) (by omega) (by omega)]
  split_ifs with h
  · rw [φ.mul_proj (by omega) (by omega) (by omega), ite_eq_right (by push_cast at h ⊢; omega)]
  · rw [zero_mul]

end HomPhi0

/-- **Pages 14–15, Proposition, (ii) ⇒ (i).** If a homomorphism `Φ₀ → ℰ` sends `L₀` to `L` and
the `πₐ` to the `πₐ`, then `L` is a Lefschetz element in `ℰ`: the image of `Λ₀` is a
pseudo-inverse of degree `-2` (`(6.7)`), and `wᵢ = Λ^{n-i}` gives `(6.3)ᵢ` in `ℰ`. -/
@[montpellier "16, 14–15"]
theorem lefschetz_of_homPhi0 (ℰ : Subring E) (G : Graduation π n) {L : E} (hL : Homogene π 2 L)
    (φ : HomPhi0 E n) (hφE : ∀ j ≤ n, ∀ β ≤ n - j, ∀ α ≤ n - j, φ.e j β α ∈ ℰ)
    (hφL : φ.L = L) (hφπ : ∀ a, φ.proj a = π a) :
    (∀ i ≤ n, φ.Λ ^ (n - i) ∈ ℰ ∧ Homogene π (-(2 * ((n : ℤ) - i))) (φ.Λ ^ (n - i)) ∧
      φ.Λ ^ (n - i) * L ^ (n - i) * π i = π i ∧
      L ^ (n - i) * φ.Λ ^ (n - i) * π (2 * n - i) = π (2 * n - i)) ∧ ∀ a, π a ∈ ℰ := by
  have hπ : φ.proj = π := funext hφπ
  have D := φ.decomposition
  have hΛ := φ.homogene_Λ
  rw [hπ, hφL] at D
  rw [hπ] at hΛ
  have hLE : L ∈ ℰ := hφL ▸ ℰ.sum_mem fun j hj => ℰ.sum_mem fun β hβ => by
    simp only [Finset.mem_range] at hj hβ; exact hφE j (by omega) _ (by omega) _ (by omega)
  have hΛE : φ.Λ ∈ ℰ := ℰ.sum_mem fun j hj => ℰ.sum_mem fun β hβ => by
    simp only [Finset.mem_range] at hj hβ; exact hφE j (by omega) _ (by omega) _ (by omega)
  have r₁ := φ.L_mul_Λ
  have r₂ := φ.Λ_mul_L
  rw [hφL] at r₁ r₂
  exact lefschetz_of_pseudoInverse ℰ G hLE hL D hΛE hΛ r₁ r₂

/-- The family `e^{β,α}_j = L^β p_j w_j L^{n-j-α} π_{j+2α}` built from `(6.3)`: the map
`L^αP^j → P^j → L^βP^j`. On the diagonal it is the block projector `blocPrimitif`. -/
def Lefschetz.elem (π : ℤ → E) (n : ℕ) (L : E) (w : ℕ → E) (j β α : ℕ) : E :=
  L ^ β * projPrimitif π n L w j * (w j * L ^ (n - j - α) * π ((j : ℤ) + 2 * α))

namespace Lefschetz

variable {L : E} {w : ℕ → E} (H : Lefschetz π n L w)
include H

theorem elem_mul_elem {j β γ α : ℕ} (hj : j ≤ n) (hγ : γ ≤ n - j) :
    elem π n L w j β γ * elem π n L w j γ α = elem π n L w j β α := by
  simp only [elem]
  calc _ = L ^ β * projPrimitif π n L w j *
        ((w j * L ^ (n - j - γ) * π ((j : ℤ) + 2 * γ)) * (L ^ γ * projPrimitif π n L w j)) *
        (w j * L ^ (n - j - α) * π ((j : ℤ) + 2 * α)) := by simp only [mul_assoc]
    _ = _ := by rw [H.descente hj hγ, mul_assoc (L ^ β), H.projPrimitif_idem hj]

omit H in
theorem elem_diag (j β : ℕ) : elem π n L w j β β = blocPrimitif π n L w j β :=
  blocPrimitif_eq.symm

/-- **Pages 14–15, (i) ⇒ (ii): the homomorphism `Φ₀ → ℰ` exists.** -/
def homPhi0 : HomPhi0 E n where
  e := elem π n L w
  table j hj β' hβ' α' hα' k hk β hβ α hα := by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact H.elem_mul_elem hj hα'
    · calc elem π n L w j β' α' * elem π n L w k β α
          = elem π n L w j β' α' * (blocPrimitif π n L w j α' * blocPrimitif π n L w k β) *
            elem π n L w k β α := by
            rw [← elem_diag, ← elem_diag, ← mul_assoc, H.elem_mul_elem hj hα', mul_assoc,
              H.elem_mul_elem hk hβ]
        _ = 0 := by
            rw [H.blocPrimitif_orth hj hα' hk hβ (fun e => h (by
              simp only [Prod.mk.injEq] at e; exact ⟨e.1, e.2⟩)), mul_zero, zero_mul]
  unit := by simp_rw [elem_diag]; exact H.somme_blocs

end Lefschetz

/-- **Pages 14–15, Proposition: (i) ⟺ (ii).** For a graded `E`, `ℰ ⊂ E` a subring and
`L ∈ ℰ` of degree `2`: `L` satisfies the Lefschetz condition with inverses in `ℰ` if and only if
there is a homomorphism `Φ₀ → ℰ` (`HomPhi0` with values in `ℰ`) sending `L₀` to `L` and the
`πₐ` to the `πₐ`. -/
@[montpellier "16, 14–15"]
theorem proposition_page_14 (ℰ : Subring E) (G : Graduation π n) {L : E} (hLE : L ∈ ℰ)
    (hL : Homogene π 2 L) :
    (∃ w : ℕ → E, Lefschetz π n L w ∧ ∀ i ≤ n, w i ∈ ℰ) ↔
      ∃ φ : HomPhi0 E n, (∀ j ≤ n, ∀ β ≤ n - j, ∀ α ≤ n - j, φ.e j β α ∈ ℰ) ∧ φ.L = L ∧
        ∀ a, φ.proj a = π a := by
  constructor
  · rintro ⟨w, H, hwE⟩
    have hπE := projecteurs_mem_lefschetz ℰ G hLE hL w hwE H.hw H.gauche H.droite
    have D := H.decompositionPrimitive
    refine ⟨H.homPhi0, fun j hj β _ α _ => ?_, ?_, fun a => ?_⟩
    · have hp : projPrimitif π n L w j ∈ ℰ := by
        unfold projPrimitif
        split_ifs
        · exact ℰ.sub_mem (hπE _) (ℰ.mul_mem (ℰ.mul_mem (ℰ.mul_mem hLE (hwE _ (by omega)))
            (ℰ.pow_mem hLE _)) (hπE _))
        · exact hπE _
      exact ℰ.mul_mem (ℰ.mul_mem (ℰ.pow_mem hLE _) hp)
        (ℰ.mul_mem (ℰ.mul_mem (hwE j hj) (ℰ.pow_mem hLE _)) (hπE _))
    · change ∑ j ∈ Finset.range (n + 1), ∑ β ∈ Finset.range (n - j),
          Lefschetz.elem π n L w j (β + 1) β = L
      calc _ = ∑ j ∈ Finset.range (n + 1), ∑ β ∈ Finset.range (n - j + 1),
            L * blocPrimitif π n L w j β := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [Finset.sum_range_succ, H.L_mul_blocPrimitif_sommet (by omega), add_zero]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [← Lefschetz.elem_diag, Lefschetz.elem, Lefschetz.elem, pow_succ']
            simp only [mul_assoc]
        _ = L := by simp_rw [← Finset.mul_sum]; rw [H.somme_blocs, mul_one]
    · change ∑ j ∈ Finset.range (n + 1), ∑ β ∈ Finset.range (n - j + 1),
          (if a = (j : ℤ) + 2 * β then Lefschetz.elem π n L w j β β else 0) = π a
      simp_rw [Lefschetz.elem_diag]
      exact (D.proj_eq_sum a).symm
  · rintro ⟨φ, hφE, hφL, hφπ⟩
    have K := lefschetz_of_homPhi0 ℰ G hL φ hφE hφL hφπ
    exact ⟨fun i => φ.Λ ^ (n - i), ⟨G, hL, fun i hi => (K.1 i hi).2.1,
      fun i hi => (K.1 i hi).2.2.1, fun i hi => (K.1 i hi).2.2.2⟩, fun i hi => (K.1 i hi).1⟩

/-- **Pages 15–16: the homomorphism is unique** (« l'hom. dans (ii) est unique », and the Cor. of
page 16). Two homomorphisms `Φ₀ → E` sending `L₀` to `L` and the `πₐ` to the `πₐ` agree on
the basis: the diagonal is the primitive decomposition (unique), the image of `Λ₀` is the
pseudo-inverse of degree `-2` (unique, `pseudo_inverse_unique_degre`), and
`φ^{β,α} = L^{β-α}φ^{α,α}` or `Λ^{α-β}φ^{α,α}`. -/
@[montpellier "16, 15–16"]
theorem homPhi0_unique (G : Graduation π n) {L : E} (hL : Homogene π 2 L) (φ ψ : HomPhi0 E n)
    (hφL : φ.L = L) (hφπ : ∀ a, φ.proj a = π a) (hψL : ψ.L = L) (hψπ : ∀ a, ψ.proj a = π a) :
    ∀ j ≤ n, ∀ β ≤ n - j, ∀ α ≤ n - j, φ.e j β α = ψ.e j β α := by
  have Kφ := lefschetz_of_homPhi0 ⊤ G hL φ (fun _ _ _ _ _ _ => Subring.mem_top _) hφL hφπ
  have Dφ := φ.decomposition
  have Dψ := ψ.decomposition
  rw [funext hφπ, hφL] at Dφ
  rw [funext hψπ, hψL] at Dψ
  have hdiag := decomposition_primitive_unique (fun i hi => (Kφ.1 i hi).2.2.1)
    (fun i hi => (Kφ.1 i hi).2.2.2) Dφ Dψ
  have hΛφ := φ.homogene_Λ
  have hΛψ := ψ.homogene_Λ
  rw [funext hφπ] at hΛφ
  rw [funext hψπ] at hΛψ
  have r₁ := φ.L_mul_Λ
  have r₂ := φ.Λ_mul_L
  have r₁' := ψ.L_mul_Λ
  have r₂' := ψ.Λ_mul_L
  rw [hφL] at r₁ r₂
  rw [hψL] at r₁' r₂'
  have e₀ : ∀ j ≤ n, ψ.e j 0 0 = φ.e j 0 0 := fun j hj => (hdiag j hj 0 (Nat.zero_le _)).symm
  have e₁ : ∀ j ≤ n, ψ.e j (n - j) (n - j) = φ.e j (n - j) (n - j) := fun j hj =>
    (hdiag j hj (n - j) le_rfl).symm
  rw [Finset.sum_congr rfl fun j hj => e₀ j (by simp at hj; omega)] at r₁'
  rw [Finset.sum_congr rfl fun j hj => e₁ j (by simp at hj; omega)] at r₂'
  have hΛ := Dφ.pseudo_inverse_unique_degre G hΛφ hΛψ r₁ r₂ r₁' r₂'
  intro j hj β hβ α hα
  have ha : φ.e j β α = φ.L ^ β * φ.e j 0 0 * φ.e j 0 α := by
    rw [mul_assoc, φ.table j hj 0 (Nat.zero_le _) 0 (Nat.zero_le _) j hj 0 (Nat.zero_le _) α hα,
      ite_eq_left ⟨rfl, rfl⟩, φ.L_pow_mul hj hα β hβ]
  have hb : ψ.e j β α = ψ.L ^ β * ψ.e j 0 0 * ψ.e j 0 α := by
    rw [mul_assoc, ψ.table j hj 0 (Nat.zero_le _) 0 (Nat.zero_le _) j hj 0 (Nat.zero_le _) α hα,
      ite_eq_left ⟨rfl, rfl⟩, ψ.L_pow_mul hj hα β hβ]
  have h0α : φ.e j 0 α = ψ.e j 0 α := by
    have a := φ.Λ_pow_mul hj hα α le_rfl
    have b := ψ.Λ_pow_mul hj hα α le_rfl
    rw [Nat.sub_self] at a b
    rw [← a, ← b, hΛ, hdiag j hj α hα]
  rw [ha, hb, hφL, hψL, e₀ j hj, h0α]

end Universel

section CasParticulier

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- **Page 26, Cas particulier: « il existe (si `k` est alg. clos) une droite isotrope `D` dans
`kξ + W` qui n'est pas dans `W` ».** For `Q` symmetric non-degenerate on `W ≠ 0`, `k`
algebraically closed of characteristic `≠ 2`, some `w₀ ∈ W` has `Q(w₀, w₀) = -1`, so that
`ξ + w₀` is isotropic for `1 ⊕ Q` and not in `W`. -/
@[montpellier "16, 26"]
theorem exists_isotrope [IsAlgClosed k] [Invertible (2 : k)] [Nontrivial W]
    {Q : LinearMap.BilinForm k W} (hQs : LinearMap.IsSymm Q) (hQ : Q.Nondegenerate) :
    ∃ w₀ : W, Q w₀ w₀ = -1 := by
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  obtain ⟨w, hw⟩ := LinearMap.BilinForm.exists_bilinForm_self_ne_zero hQ0 hQs
  have hc : Q w w ≠ 0 := hw
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(Q w w)⁻¹) two_pos
  refine ⟨s • w, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, hs, neg_mul, inv_mul_cancel₀ hc]

/-- The data of the Cas particulier: `ψ(x, y) = φ(x, y) w₀`, i.e. `α(x ∧ y) = φ(x, y)(ξ + w₀)`
with values in the isotropic line. -/
def donneesIsotropes (φ : LinearMap.BilinForm k V) (hφ : ∀ x, φ x x = 0)
    (Q : LinearMap.BilinForm k W) (hQs : ∀ w w', Q w w' = Q w' w) (w₀ : W) :
    DonneesHodge k V W where
  φ := φ
  ψ := φ.compr₂ (LinearMap.toSpanSingleton k W w₀)
  Q := Q
  φ_alt := hφ
  ψ_alt x := by simp [hφ x]
  Q_symm := hQs

/-- **Page 26, Cas particulier: the example works.** With `Q(w₀, w₀) = -1`, all the products
`(xy)(zt)` of four elements of `H¹` vanish (`χ = 0`), the multiplication is associative, and the
Lefschetz and Poincaré conditions hold as soon as `φ` and `Q` are non-degenerate. -/
@[montpellier "16, 26"]
theorem cas_particulier [FiniteDimensional k V] (φ : LinearMap.BilinForm k V)
    (hφ : ∀ x, φ x x = 0) (Q : LinearMap.BilinForm k W) (hQs : ∀ w w', Q w w' = Q w' w)
    {w₀ : W} (hw₀ : Q w₀ w₀ = -1) (hφn : φ.Nondegenerate) (hQn : Q.Nondegenerate) :
    let D := donneesIsotropes φ hφ Q hQs w₀
    (∀ x y z t : V, D.chi x y z t = 0) ∧
      (∀ a b c : AlgHodge k V W, D.mul (D.mul a b) c = D.mul a (D.mul b c)) ∧
      D.Lefschetz ∧ D.Poincare := by
  intro D
  have hchi : ∀ x y z t : V, D.chi x y z t = 0 := fun x y z t => by
    simp only [DonneesHodge.chi, D, donneesIsotropes, LinearMap.compr₂_apply,
      LinearMap.toSpanSingleton_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hw₀]
    ring
  refine ⟨hchi, (D.assoc_iff).2 fun x y z t => ?_, (D.lefschetz_iff).2 hφn,
    (D.poincare_iff).2 hQn⟩
  have h1 := hchi x y t z
  have h2 := hchi t x y z
  simp only [DonneesHodge.chi] at h1 h2
  rw [h1, h2]

end CasParticulier

end Grothendieck.Folder16
