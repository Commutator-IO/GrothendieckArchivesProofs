/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Grothendieck.Attr

/-!
# Folder 13, pages 3–5: the Hodge group, on points

Pages 3 to 5 of folder 13 (« Groupe de Hodge », 1965; transcription
`transcripts/13/batch-01.fr.tex`, second transcription Book II, scans 004–006) describe a
functorial Hodge bigrading of `Rep(G)` as a homomorphism `j : 𝕊 → G_ℝ`, where `𝕊` is the Deligne
torus, `𝕊(ℝ) = ℂ*`, `λ` acting on `V^{p,q}` by `λ^p λ̄^q` (the page's N.B.). With a central
`i : 𝔾_m → G` (the weight) and `ε : G → 𝔾_m` (the Tate object `ℚ(-1)`), with `ε i(λ) = λ²`, he
imposes (a) `j|𝔾_m = i` and (b) `ε j = Norme`, studies polarisations, and notes that `G` is
recovered from `G' = Ker ε` and `η = i(-1)`.

Mathlib has no algebraic tori over `ℝ` and no real algebraic groups. What is proved here is the
algebraic core of each statement on the groups of points: `𝕊(ℝ) = ℂˣ`, `𝕌(ℝ)` the unit circle,
and the groups of points of `G` taken as an abstract group.

## Main results

* `weight_iff` (p. 3, condition (a)): `λ^p λ̄^q` restricted to `ℝ*` is `λ^n` iff `p + q = n`, i.e.
  `V^n_ℂ = ⊕_{p+q=n} V^{p,q}`.
* `star_iff_norm` (p. 4, « (*) i.e. (b) »): a homomorphism `χ : ℂˣ → ℂˣ` with `χ(λ) = λ²` on `ℝ*`
  and `χ = 1` on the unit circle is the norm `z ↦ z z̄`, and conversely.
  `bidegree_iff` (p. 4): the line on which `𝕊` acts by `λ^p λ̄^q` satisfies (*) iff
  `(p, q) = (1, 1)`.
* `polarisation_parity` (p. 5, the bracket « ceci implique que `φ` est alternée si `n` impair,
  symétrique si `n` pair »): from `C² = (-1)^n`, `φ(Cx, Cy) = φ(x, y)` and the symmetry of
  `φ(x, Cy)`, `φ(y, x) = (-1)^n φ(x, y)`. Positivity is not used.
  `not_parity_of_pos`: the symmetry of `φ(x, Cy)` is needed; `φ(x, Cx) > 0` alone does not give
  the bracket.
* `mulMap_surjective`, `mulMap_eq_one_iff`, `recover` (p. 5, margin, `G ≃ G' ×_{ℤ/2} 𝔾_m`): on
  points over a field in which every element is a square, `(g, λ) ↦ g i(λ)` maps `G' × K*` onto
  `G` with kernel `{(1, 1), (η, -1)}`.
* `hodgeEquiv` (p. 5, last line: `j` with a), b) « équivaut à la donnée d'un hom.
  `j' : 𝕌 → G'_ℝ` satisfaisant `j'(-1) = η` »): on real points, a bijection between the
  homomorphisms `j : ℂˣ → G` with a) and b) and the homomorphisms from the unit circle to
  `G' = Ker ε` sending `-1` to `η`.

## Readings

On p. 4 the two transcriptions differ on the word before « définie positive » in (**): struck in
ours, inserted (« symétrique ») in Book II. The facsimile leans to Book II: the word is written
above the line with a loop to « (définie », and the stroke at its foot looks like the underlining
of « définie positive sur », not a deletion. `polarisation_parity` uses the symmetric form (Book
II's reading, and the usual sense of a positive definite form); `not_parity_of_pos` shows that
without it the bracket of p. 5 would not follow. The page writes « `ℚ(1)` est de bidegré
`(1,1)` » for the object on which `G` acts by `ε`, which it has just called `ℚ(-1)` (both
transcriptions).

## Not formalised

Algebraic tori and real algebraic groups: the equivalence of functorial bigradings with
homomorphisms `𝕊 → G_ℝ` (13.1, 13.2), the characters of `𝕊` being the `λ^p λ̄^q`, the statements
as morphisms of group schemes rather than on points (13.5 needs fppf quotients), and the
Théorème of p. 5 (13.6).

## References

* A. Grothendieck, « Groupe de Hodge » (1965), folder 13, pp. 3–5
* P. Deligne, « Théorie de Hodge II », Publ. IHÉS 40 (1971), § 2.1 (the Deligne torus)
-/

@[expose] public section

open Complex

namespace Grothendieck.Folder13

/-! ### Page 3: the weight, condition (a) -/

/-- The character `λ ↦ λ^p λ̄^q` of `𝕊(ℝ) = ℂ*`, by which `λ` acts on `V^{p,q}` (p. 3, N.B.). -/
noncomputable def chi (p q : ℤ) (z : ℂ) : ℂ := z ^ p * (starRingEnd ℂ z) ^ q

theorem chi_ofReal (p q : ℤ) {r : ℝ} (hr : r ≠ 0) : chi p q r = (r : ℂ) ^ (p + q) := by
  have : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  rw [chi, conj_ofReal, zpow_add₀ this]

/-- **Page 3, condition (a).** The character `λ^p λ̄^q` restricted to `ℝ*` is `λ ↦ λ^n` iff
`p + q = n`: the bigrading refines the grading by the weight `i` exactly when
`V^n_ℂ = ⊕_{p+q=n} V^{p,q}`. -/
@[montpellier "13, 3"]
theorem weight_iff (p q n : ℤ) :
    (∀ r : ℝ, r ≠ 0 → chi p q r = (r : ℂ) ^ n) ↔ p + q = n := by
  constructor
  · intro h
    have h2 := h 2 two_ne_zero
    rw [chi_ofReal p q two_ne_zero] at h2
    have h2' : ((2 : ℝ) ^ (p + q) : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast h2
    exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h2'
  · rintro rfl r hr
    exact chi_ofReal p q hr

/-! ### Page 4: condition (b) -/

/-- **Page 4, « (*) i.e. (b) ».** A homomorphism `χ : ℂˣ → ℂˣ` (on points, `ε ∘ j`) satisfies
`χ(λ) = λ²` for real `λ` and `χ(u) = 1` on the unit circle iff it is the norm `z ↦ z z̄`. -/
@[montpellier "13, 4"]
theorem star_iff_norm (χ : ℂˣ →* ℂˣ) :
    ((∀ z : ℂˣ, (z : ℂ).im = 0 → (χ z : ℂ) = (z : ℂ) ^ 2) ∧
      (∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → χ z = 1)) ↔
      ∀ z : ℂˣ, (χ z : ℂ) = (z : ℂ) * starRingEnd ℂ z := by
  constructor
  · rintro ⟨hR, hU⟩ z
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    have hn : (‖(z : ℂ)‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    set r : ℂˣ := Units.mk0 (‖(z : ℂ)‖ : ℂ) hn
    set u : ℂˣ := Units.mk0 ((z : ℂ) / ‖(z : ℂ)‖) (div_ne_zero hz hn)
    have hzru : z = r * u := by
      ext; simp only [r, u, Units.val_mul, Units.val_mk0]; field_simp
    have hr : (χ r : ℂ) = (‖(z : ℂ)‖ : ℂ) ^ 2 := hR r (by simp [r])
    have hu : χ u = 1 := hU u (by
      simp only [u, Units.val_mk0, norm_div, norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.mpr hz))
    have hχ : (χ z : ℂ) = (‖(z : ℂ)‖ : ℂ) ^ 2 := by
      rw [show χ z = χ r * χ u by rw [← map_mul, ← hzru], hu, mul_one, hr]
    rw [hχ, mul_conj, normSq_eq_norm_sq]
    push_cast
    rfl
  · intro h
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [h, conj_eq_iff_im.mpr hz, sq]
    · ext
      rw [h, mul_conj, normSq_eq_norm_sq, hz]
      simp

/-- The norm character is `λ^1 λ̄^1`. -/
theorem chi_one_one (z : ℂ) : chi 1 1 z = z * starRingEnd ℂ z := by
  simp [chi]

/-- **Page 4.** The line on which `𝕊` acts by `λ^p λ̄^q` satisfies (*) (`λ²` on `ℝ*`, trivial on
the unit circle) iff it has bidegree `(1, 1)`. -/
@[montpellier "13, 4"]
theorem bidegree_iff (p q : ℤ) :
    ((∀ r : ℝ, r ≠ 0 → chi p q r = (r : ℂ) ^ (2 : ℤ)) ∧
      (∀ θ : ℝ, chi p q (exp (θ * I)) = 1)) ↔ p = 1 ∧ q = 1 := by
  constructor
  · rintro ⟨hR, hU⟩
    have hpq : p + q = 2 := (weight_iff p q 2).mp hR
    by_contra hne
    have hm : p - q ≠ 0 := by omega
    set u := exp (((Real.pi / (p - q : ℤ) : ℝ) : ℂ) * I) with hu_def
    have hu0 : u ≠ 0 := exp_ne_zero _
    have hconj : starRingEnd ℂ u = u⁻¹ := by
      rw [hu_def, ← exp_conj, map_mul, conj_ofReal, conj_I, ← exp_neg]
      ring_nf
    have hchi : chi p q u = u ^ (p - q) := by
      rw [chi, hconj, inv_zpow', zpow_neg, ← div_eq_mul_inv, ← zpow_sub₀ hu0]
    have hpi : u ^ (p - q) = -1 := by
      rw [hu_def, ← exp_intCast_mul]
      have : ((p - q : ℤ) : ℂ) * (((Real.pi / (p - q : ℤ) : ℝ) : ℂ) * I) = Real.pi * I := by
        have hm' : (p : ℂ) - q ≠ 0 := by exact_mod_cast hm
        push_cast
        field_simp
      rw [this, exp_pi_mul_I]
    have := hU (Real.pi / (p - q : ℤ))
    rw [← hu_def, hchi, hpi] at this
    norm_num at this
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun r hr => chi_ofReal 1 1 hr, fun θ => ?_⟩
    rw [chi_one_one, mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
    simp

/-! ### Pages 4–5: polarisations -/

/-- **Page 5, the bracket** (« ceci implique que `φ` est alternée si `n` impair, symétrique si `n`
pair »). Let `C = j(√-1)`. Condition (a) gives `C² = i(-1)`, which acts by `(-1)^n` on an object
of weight `n` (`hC`); condition (b) gives `ε(C) = Norme(√-1) = 1`, so a `G`-invariant form with
values in `ℚ(-n)` is `C`-invariant (`hφC`). If `φ(x, Cy)` is symmetric, as (**) asks, then
`φ(y, x) = (-1)^n φ(x, y)`. Positivity is not used. -/
@[montpellier "13, 5"]
theorem polarisation_parity {V : Type*} [AddCommGroup V] [Module ℝ V] (n : ℕ)
    (C : V →ₗ[ℝ] V) (φ : LinearMap.BilinForm ℝ V)
    (hC : ∀ x, C (C x) = ((-1 : ℝ) ^ n) • x)
    (hφC : ∀ x y, φ (C x) (C y) = φ x y)
    (hsymm : ∀ x y, φ x (C y) = φ y (C x)) (x y : V) :
    φ y x = (-1) ^ n * φ x y := by
  have h1 : ∀ a b, φ a (C b) = (-1) ^ n * φ (C b) a := by
    intro a b
    rw [hsymm, ← hφC b (C a), hC, map_smul, smul_eq_mul]
  have h2 := h1 x (C y)
  simp only [hC, map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
  have hs : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 : ℝ) * h2 - φ y x * hs

/-- The form `x₀y₀ + x₁y₁ + x₀y₁ - x₁y₀` on `ℝ²`. -/
noncomputable def skewForm : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x 0 * y 0 + x 1 * y 1 + x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- **The symmetry in (**) is needed** (p. 4, under a reading where « symétrique » is struck; the
facsimile leans to its being inserted, as in Book II). In
weight `n = 0`, with `C = id` (the Hodge structure of type `(0,0)` on `ℝ²`), the form
`x₀y₀ + x₁y₁ + x₀y₁ - x₁y₀` is `C`-invariant with `φ(x, Cx) > 0` for `x ≠ 0`, and is not
symmetric. So positivity of `φ(x, Cx)` alone does not give the bracket of p. 5. -/
theorem not_parity_of_pos :
    (∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < skewForm x x) ∧
      skewForm (Pi.single 1 1) (Pi.single 0 1) ≠ (-1) ^ 0 * skewForm (Pi.single 0 1)
        (Pi.single 1 1) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      simp only [not_or, ne_eq, not_not] at h
      exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    simp only [skewForm, LinearMap.mk₂_apply]
    rcases hx' with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0)]
  · simp [skewForm]
    norm_num

/-! ### Page 5, margin: `G ≃ G' ×_{ℤ/2} 𝔾_m` on points -/

section Recover

variable {G : Type*} [Group G] {K : Type*} [Field K]

/-- `(g, λ) ↦ g · i(λ)` from `G' × K*` to `G`, with `G' = Ker ε`; a homomorphism since `i` is
central. -/
def mulMap (i : Kˣ →* G) (hi : ∀ l g, i l * g = g * i l) (ε : G →* Kˣ) : ε.ker × Kˣ →* G where
  toFun x := (x.1 : G) * i x.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, hi x.2 (y.1 : G)]

variable (i : Kˣ →* G) (hi : ∀ l g, i l * g = g * i l) (ε : G →* Kˣ)
  (hεi : ∀ l, ε (i l) = l ^ 2)
include hεi

theorem neg_one_mem_ker : i (-1) ∈ ε.ker := by
  rw [MonoidHom.mem_ker, hεi, neg_one_sq]

/-- **Page 5, margin** (`G ≃ G' ×_{ℤ/2} 𝔾_m`), surjectivity: on points over a field in which every
nonzero element is a square (an algebraically closed field), every point of `G` is `g · i(λ)`
with `ε(g) = 1`. -/
@[montpellier "13, 5"]
theorem mulMap_surjective (hsq : ∀ m : Kˣ, ∃ l : Kˣ, l ^ 2 = m) :
    Function.Surjective (mulMap i hi ε) := by
  intro x
  obtain ⟨l, hl⟩ := hsq (ε x)
  refine ⟨(⟨x * (i l)⁻¹, ?_⟩, l), ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, hεi, hl, mul_inv_cancel]
  · simp [mulMap]

/-- **Page 5, margin**, the kernel: `g · i(λ) = 1` with `ε(g) = 1` iff `(g, λ)` is `(1, 1)` or
`(η, -1)`, `η = i(-1)` the point of order (at most) `2` of `G'` « induit par `i` ». -/
@[montpellier "13, 5"]
theorem mulMap_eq_one_iff (x : ε.ker × Kˣ) :
    mulMap i hi ε x = 1 ↔ x = 1 ∨ ((x.1 : G) = i (-1) ∧ x.2 = -1) := by
  obtain ⟨⟨a, ha⟩, l⟩ := x
  simp only [mulMap, MonoidHom.coe_mk, OneHom.coe_mk]
  constructor
  · intro h
    have ha' : a = (i l)⁻¹ := eq_inv_of_mul_eq_one_left h
    have hl : l ^ 2 = 1 := by
      rw [MonoidHom.mem_ker, ha', map_inv, hεi, inv_eq_one] at ha
      exact ha
    have hl' : l = 1 ∨ l = -1 := by
      have : (l : K) * l = 1 := by rw [← Units.val_mul, ← sq, hl, Units.val_one]
      rcases mul_self_eq_one_iff.mp this with h1 | h1
      · exact Or.inl (Units.ext h1)
      · exact Or.inr (Units.ext (by simpa using h1))
    rcases hl' with rfl | rfl
    · left
      simp only [map_one, inv_one] at ha'
      subst ha'
      rfl
    · right
      refine ⟨?_, rfl⟩
      rw [ha', ← map_inv, inv_neg, inv_one]
  · rintro (h | ⟨h1, rfl⟩)
    · simp only [Prod.mk_eq_one] at h
      obtain ⟨h1, rfl⟩ := h
      simp only [Subgroup.mk_eq_one] at h1
      simp [h1]
    · change a = i (-1) at h1
      rw [h1, ← map_mul, neg_one_mul, neg_neg, map_one]

/-- **Page 5, margin**: `G` « se récupère en connaissant `G'` et son point d'ordre 2
`i(-1) = η` », as the quotient of `G' × K*` by the kernel of `mulMap`. -/
@[montpellier "13, 5"]
noncomputable def recover (hsq : ∀ m : Kˣ, ∃ l : Kˣ, l ^ 2 = m) :
    (ε.ker × Kˣ) ⧸ (mulMap i hi ε).ker ≃* G :=
  QuotientGroup.quotientKerEquivOfSurjective _ (mulMap_surjective i hi ε hεi hsq)

end Recover

/-! ### Page 5, last line: `j` and `j'` on real points -/

section Restrict

/-- The unit circle `𝕌(ℝ) ⊂ ℂˣ`. -/
def circleU : Subgroup ℂˣ where
  carrier := {z | ‖(z : ℂ)‖ = 1}
  mul_mem' {a b} ha hb := by simp_all
  one_mem' := by simp
  inv_mem' {a} ha := by simp_all [norm_inv]

/-- The inclusion `ℝ* ⊂ ℂ*`. -/
noncomputable def ofRealU : ℝˣ →* ℂˣ := Units.map (algebraMap ℝ ℂ).toMonoidHom

/-- The absolute value `ℂ* → ℝ*`. -/
noncomputable def normU : ℂˣ →* ℝˣ := Units.map (normHom : ℂ →*₀ ℝ).toMonoidHom

/-- `z ↦ z / |z|`, from `ℂ*` to the unit circle. -/
noncomputable def dirU : ℂˣ →* circleU :=
  (MonoidHom.id ℂˣ * (ofRealU.comp normU)⁻¹).codRestrict circleU (fun z => by
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    simp [circleU, ofRealU, normU, norm_ne_zero_iff.mpr hz])

theorem ofRealU_normU_mul_dirU (z : ℂˣ) : ofRealU (normU z) * (dirU z : ℂˣ) = z := by
  simp [dirU]

theorem dirU_val (z : circleU) : dirU (z : ℂˣ) = z := by
  have h : ‖((z : ℂˣ) : ℂ)‖ = 1 := z.property
  ext
  simp [dirU, ofRealU, normU, h]

theorem normU_val (z : circleU) : normU (z : ℂˣ) = 1 := by
  have h : ‖((z : ℂˣ) : ℂ)‖ = 1 := z.property
  ext
  simp [normU, h]

theorem val_normU_ofRealU (r : ℝˣ) : ((normU (ofRealU r) : ℝˣ) : ℝ) = |(r : ℝ)| := by
  simp [normU, ofRealU]

variable {G : Type*} [Group G] (i : ℝˣ →* G) (hi : ∀ l g, i l * g = g * i l) (ε : G →* ℝˣ)
  (hεi : ∀ l, ε (i l) = l ^ 2)

/-- The homomorphisms `j : 𝕊(ℝ) = ℂ* → G` satisfying (a) `j|ℝ* = i` and (b) `ε ∘ j = Norme`. -/
def HodgeHom : Type _ :=
  {j : ℂˣ →* G // (∀ r : ℝˣ, j (ofRealU r) = i r) ∧
    ∀ z : ℂˣ, ((ε (j z) : ℝˣ) : ℝ) = ‖(z : ℂ)‖ ^ 2}

/-- The homomorphisms `j' : 𝕌(ℝ) → G' = Ker ε` with `j'(-1) = η = i(-1)`. -/
def CircleHom : Type _ :=
  {j' : circleU →* ε.ker // ((j' ⟨-1, by simp [circleU]⟩ : ε.ker) : G) = i (-1)}

include hi hεi

/-- **Page 5, last line** (« `j : 𝕊 → G_ℝ` satisfaisant a) et b) équivaut à la donnée d'un hom.
`j' : 𝕌 → G'_ℝ` satisfaisant `j'(-1) = η` »), on real points: restriction to the unit circle is a
bijection, with inverse `z ↦ i(|z|) j'(z/|z|)`. -/
@[montpellier "13, 5"]
noncomputable def hodgeEquiv : HodgeHom i ε ≃ CircleHom i ε where
  toFun j := ⟨(j.val.comp circleU.subtype).codRestrict ε.ker (fun z => by
      have h := j.property.2 z
      have hz : ‖((z : ℂˣ) : ℂ)‖ = 1 := z.property
      rw [hz, one_pow] at h
      exact Units.ext h), by
      have h := j.property.1 (-1)
      simp only [MonoidHom.codRestrict_apply, MonoidHom.comp_apply, Subgroup.subtype_apply]
      rw [← h]
      congr 1
      ext
      simp [ofRealU]⟩
  invFun j' := ⟨{
      toFun := fun z => i (normU z) * ((j'.val (dirU z) : ε.ker) : G)
      map_one' := by simp
      map_mul' := fun z w => by
        simp only [map_mul, Subgroup.coe_mul, mul_assoc]
        congr 1
        rw [← mul_assoc, ← mul_assoc, hi (normU w)] }, by
      constructor
      · intro r
        simp only [MonoidHom.coe_mk, OneHom.coe_mk]
        rcases lt_or_gt_of_ne (r.ne_zero) with hr | hr
        · have hd : dirU (ofRealU r) = ⟨-1, by simp [circleU]⟩ := by
            ext
            simp [dirU, ofRealU, normU, abs_of_neg hr]
          rw [hd, j'.property, ← map_mul]
          congr 1
          ext
          rw [Units.val_mul, val_normU_ofRealU, abs_of_neg hr]
          simp
        · have hd : dirU (ofRealU r) = 1 := by
            ext
            simp [dirU, ofRealU, normU, abs_of_pos hr]
          rw [hd, map_one]
          simp only [OneMemClass.coe_one, mul_one]
          congr 1
          ext
          rw [val_normU_ofRealU, abs_of_pos hr]
      · intro z
        have h1 : ε ((j'.val (dirU z) : ε.ker) : G) = 1 := (j'.val (dirU z)).property
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_mul, hεi, h1, mul_one]
        simp [normU]⟩
  left_inv j := by
    apply Subtype.ext
    ext z
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.codRestrict_apply,
      MonoidHom.comp_apply, Subgroup.subtype_apply]
    rw [← j.property.1, ← map_mul, ofRealU_normU_mul_dirU]
  right_inv j' := by
    apply Subtype.ext
    ext z
    simp only [MonoidHom.codRestrict_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
      MonoidHom.coe_mk, OneHom.coe_mk, normU_val, map_one, one_mul, dirU_val]

end Restrict

end Grothendieck.Folder13
