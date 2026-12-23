/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 84: the monoid of page 1, the table of page 3, cyclic vectors, `χ`-retractions

Folder 84 of the Montpellier archive (« [Formes quadratiques] »; transcription
`transcripts/84/batch-*.fr.tex`, modernised reading `transcripts/84/84.modern.tex`). This file
takes up statements of the folder that `Folder84.lean` and `Folder84Conjugation.lean` leave out.
It is standalone.

## Main results

* **Page 1**, abstract. `R₀`, `R₁` commutative monoids, `α : R₀ → R₁` a monoid homomorphism,
  `β : R₁ → R₀` a map; on `R₀ ⊔ R₁` the law `∧` of the page (`x ∧ y = xy` on `R₀`,
  `β(xy)` on `R₁`, `x α(y)` across), `wedge`. It is always commutative and unital
  (`wedge_comm`, `wedge_one_left`) and graded by `ℤ/2` (`parity_wedge`); it is associative iff
  (A) `β(α(x)u) = xβ(u)` and (B) `αβ(x) = xη`, `η = αβ(1)` (`wedge_assoc_iff`): the case check
  a)–d′) of the page, and its « Donc il faut vérifier ① ② » read as an equivalence (that the two
  conditions are also necessary is ours, by the cases b′) and a′) with units).
  `wedgeCommMonoid` is the monoid. From (A) and (B): `βα(x) = xζ` and
  `β(x)β(y) = ζβ(xy)`, `ζ = β(1)` (`beta_alpha`, `beta_mul_beta`). The concrete `R₀` (triples
  `(L, δ, T₀)`) and `R₁` (pairs `(L, δ)`) of the page, and his check of (A) and (B) on them,
  are not formalised.
* **Page 3**, in coordinates. `A` a commutative algebra with the basis of the page
  `1, u₁, u₂, u₃, u₂u₃, u₃u₁, u₁u₂, u₁u₂u₃`, `uᵢ² + eᵢ = 0`; `B₀ = (1, u₁u₂u₃)`,
  `B′₀ = (1, u₂u₃, u₃u₁, u₁u₂)`. The map `B₀ ⊗ B′₀ → A` is bijective iff the eight products
  of the two bases form a basis of `A`; this holds iff `e₁e₂e₃` is a unit
  (`B0_tensor_basis_iff`; the page: « si les `eᵢ` inv. »). `A₁ ⊗ A′₁ → A` is always bijective
  (`A1_tensor_basis`).
* **Pages 14–16**, a `2 × 2` matrix `u = [[a, b], [c, d]]` on `E = 𝒪²`, `A = 𝒪·1 + 𝒪·u`,
  `x = (l, m)`, `Q_u(x) = x ∧ u(x)` (page 17). The equivalences of page 16:
  a) `x` generates `E` over `A` (`generates_iff_isUnit`), a′) `A → E`, `v ↦ v x`, is bijective
  (`bijective_iff_isUnit`), b) `Q_u(x)` is a unit, b′) `Q_u(x)(s) ≠ 0` at every point
  (`isUnit_iff_forall_prime`), d) `x(s)` is nowhere an eigenvector of `u(s)`
  (`isUnit_iff_not_eigenvector`, from `Qu_ne_zero_iff` over a field). **Lemma 2** (page 15) over
  a field: `u` not a scalar iff `(1, u)` is free iff `E` is a monogenous, or free of rank one,
  `A`-module (`lemma2_field`).
* **Pages 141–157**, the `χ`-retractions. `π : E → L` with `π|_L = χ` (page 66): `π(π − χ) = 0`
  (`retraction_comp`, p. 149); for `χ = 2`, `x̄ = x − π(x)` is an involution, `−id` on `L`,
  `+id` on `E/L` (`bar_bar`, `bar_of_mem`, `bar_sub_mem`, p. 149), and the NB of page 141
  (giving `π` is giving such a `σ`), `retractionEquiv`. The operator of the box of page 141 for
  `χ = 2`, `γ = 1`: `2 id − (π′₁ + π′₂) + π′₁ ⊗ π′₂ = id + σ₁ ⊗ σ₂`, i.e.
  `x₁ ⊗ x₂ ↦ x₁ ⊗ x₂ + x̄₁ ⊗ x̄₂` (`F11_two`, pp. 141, 151, 155); the expansion of page 147
  (`id_add_sigma_tensor`, `id_add_sigma_tensor_general`); the identity « o.k.! » of page 151
  and the values `β = −1`, `α = χ` when `γχ = 2` (`identity151`).

Proving these statements says only that they hold as stated; whether they stand in the
literature is another question.
-/

@[expose] public section

namespace Grothendieck.Folder84Coordinates

/-! ### Page 1: the monoid `R₀ ⊔ R₁` -/

section Monoid

variable {R₀ R₁ : Type*} [CommMonoid R₀] [CommMonoid R₁]

/-- The law `∧` of page 1 on `R₀ ⊔ R₁`: `x ∧ y = x.y` for `x, y ∈ R₀`, `β(x.y)` for
`x, y ∈ R₁`, and `x ∧ y = y ∧ x = x α(y)` for `x ∈ R₁`, `y ∈ R₀`. -/
def wedge (α : R₀ →* R₁) (β : R₁ → R₀) : R₀ ⊕ R₁ → R₀ ⊕ R₁ → R₀ ⊕ R₁
  | .inl x, .inl y => .inl (x * y)
  | .inr x, .inr y => .inl (β (x * y))
  | .inr x, .inl y => .inr (x * α y)
  | .inl x, .inr y => .inr (α x * y)

/-- The grading `R_* → ℤ/2` of page 1. -/
def parity : R₀ ⊕ R₁ → Multiplicative (ZMod 2)
  | .inl _ => 1
  | .inr _ => Multiplicative.ofAdd 1

variable (α : R₀ →* R₁) (β : R₁ → R₀)

/-- **Page 1.** `∧` is commutative (« comm. »). -/
@[montpellier "84, 1"]
theorem wedge_comm (x y : R₀ ⊕ R₁) : wedge α β x y = wedge α β y x := by
  rcases x with x | x <;> rcases y with y | y <;> simp only [wedge, mul_comm]

/-- **Page 1.** `1 ∈ R₀` is a unit for `∧` (« unitaire »). -/
@[montpellier "84, 1"]
theorem wedge_one_left (x : R₀ ⊕ R₁) : wedge α β (.inl 1) x = x := by
  rcases x with x | x <;> simp only [wedge, one_mul, map_one]

/-- **Page 1.** `∧` is compatible with `R_* → ℤ/2`: `R₀R₀ ⊂ R₀`, `R₁R₁ ⊂ R₀`,
`R₁R₀ = R₀R₁ ⊂ R₁`. -/
@[montpellier "84, 1"]
theorem parity_wedge (x y : R₀ ⊕ R₁) :
    parity (wedge α β x y) = parity x * parity y := by
  rcases x with x | x <;> rcases y with y | y <;> simp only [wedge, parity] <;> decide

/-- **Page 1.** The case check a)–d′) of the page: `∧` is associative iff
(A) `β(α(x)u) = xβ(u)` and (B) `αβ(x) = xη` with `η = αβ(1)`. The page shows « il faut
vérifier » (A) and (B), and that they suffice; that they are also necessary is read off its
cases b′) and a′) at `1`. -/
@[montpellier "84, 1"]
theorem wedge_assoc_iff :
    (∀ x y z : R₀ ⊕ R₁, wedge α β (wedge α β x y) z = wedge α β x (wedge α β y z)) ↔
      (∀ x u, β (α x * u) = x * β u) ∧ (∀ x, α (β x) = x * α (β 1)) := by
  constructor
  · intro h
    refine ⟨fun x u => ?_, fun x => ?_⟩
    · have := h (.inl x) (.inr u) (.inr 1)
      simp only [wedge, mul_one, Sum.inl.injEq] at this
      exact this
    · have := h (.inr x) (.inr 1) (.inr 1)
      simp only [wedge, mul_one, Sum.inr.injEq] at this
      exact this
  · rintro ⟨hA, hB⟩ x y z
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · simp only [wedge, mul_assoc]
    · simp only [wedge, map_mul, mul_assoc]
    · simp only [wedge, mul_assoc]
    · simp only [wedge, mul_assoc, hA]
    · simp only [wedge, map_mul, mul_assoc]
    · simp only [wedge, mul_assoc]
    · simp only [wedge, Sum.inl.injEq]
      rw [show x * (y * α z) = α z * (x * y) by rw [mul_comm y, mul_left_comm], hA, mul_comm]
    · simp only [wedge, Sum.inr.injEq]
      rw [hB (x * y), hB (y * z)]
      ac_rfl

/-- **Page 1.** Under (A) and (B), `(R₀ ⊔ R₁, ∧)` is a commutative monoid. -/
@[reducible] def wedgeCommMonoid (hA : ∀ x u, β (α x * u) = x * β u)
    (hB : ∀ x, α (β x) = x * α (β 1)) : CommMonoid (R₀ ⊕ R₁) where
  mul := wedge α β
  one := .inl 1
  mul_assoc := (wedge_assoc_iff α β).2 ⟨hA, hB⟩
  one_mul := wedge_one_left α β
  mul_one x := (wedge_comm α β x (.inl 1)).trans (wedge_one_left α β x)
  mul_comm := wedge_comm α β

/-- **Page 1.** From (A): `βα(x) = xζ`, `ζ = β(1)` (« $\beta\alpha(x) = x\zeta$ OK »). -/
@[montpellier "84, 1"]
theorem beta_alpha (hA : ∀ x u, β (α x * u) = x * β u) (x : R₀) : β (α x) = x * β 1 := by
  simpa using hA x 1

/-- **Page 1.** From (A) and (B): `β(x)β(y) = ζβ(xy)`, by his chain
`β(αβ(x) y) = β(α(ζ) x y) = ζβ(xy)`. -/
@[montpellier "84, 1"]
theorem beta_mul_beta (hA : ∀ x u, β (α x * u) = x * β u)
    (hB : ∀ x, α (β x) = x * α (β 1)) (x y : R₁) : β x * β y = β 1 * β (x * y) := by
  rw [← hA (β x) y, hB, mul_comm x, mul_assoc, hA]

end Monoid

/-! ### Page 3: `B₀ ⊗ B′₀ → A` -/

section Triquadratic

variable {R ι ι' M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A family `k ↦ w k • b (σ k)`, `b` a basis and `σ` a bijection, spans only if every `w k` is
a unit. -/
lemma isUnit_of_span_scaled [Finite ι] (b : Module.Basis ι' R M) (σ : ι ≃ ι') (w : ι → R)
    (h : Submodule.span R (Set.range fun k => w k • b (σ k)) = ⊤) (k : ι) : IsUnit (w k) := by
  classical
  have := Fintype.ofFinite ι
  have hm : b (σ k) ∈ Submodule.span R (Set.range fun k => w k • b (σ k)) := h ▸ trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hm
  have key : ∀ i, b.coord (σ k) (c i • w i • b (σ i)) = if i = k then c i * w i else 0 := by
    intro i
    rw [map_smul, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases h : i = k
    · subst h
      simp
    · simp [h, σ.injective.ne h]
  have := congrArg (b.coord (σ k)) hc
  rw [map_sum, Finset.sum_congr rfl (fun i _ => key i)] at this
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same] at this
  exact IsUnit.of_mul_eq_one (c k) (by rw [mul_comm]; exact this)

/-- A family `k ↦ w k • b (σ k)` with every `w k` a unit is a basis. -/
lemma basis_of_scaled (b : Module.Basis ι' R M) (σ : ι ≃ ι') (w : ι → R)
    (hw : ∀ k, IsUnit (w k)) :
    LinearIndependent R (fun k => w k • b (σ k)) ∧
      Submodule.span R (Set.range fun k => w k • b (σ k)) = ⊤ := by
  let B := (b.reindex σ.symm).unitsSMul fun k => (hw k).unit
  have hB : ⇑B = fun k => w k • b (σ k) := by
    funext k
    simp [B, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply]
  exact ⟨hB ▸ B.linearIndependent, hB ▸ B.span_eq⟩

variable {A : Type*} [CommRing A] [Algebra R A]

/-- The basis of page 3, `1, u₁, u₂, u₃, u₂u₃, u₃u₁, u₁u₂, u₁u₂u₃` (`u 0, u 1, u 2` for
`u₁, u₂, u₃`). -/
def page3Basis (u : Fin 3 → A) : Fin 8 → A :=
  ![1, u 0, u 1, u 2, u 1 * u 2, u 2 * u 0, u 0 * u 1, u 0 * u 1 * u 2]

/-- The eight products `x y`, `x ∈ {1, u₁u₂u₃}` (the basis of `B₀`) and
`y ∈ {1, u₂u₃, u₃u₁, u₁u₂}` (the basis of `B′₀`): the image of the basis of `B₀ ⊗ B′₀`. -/
def B0Products (u : Fin 3 → A) : Fin 2 × Fin 4 → A := fun k =>
  ![1, u 0 * u 1 * u 2] k.1 * ![1, u 1 * u 2, u 2 * u 0, u 0 * u 1] k.2

/-- The four times two products `x y`, `x ∈ {1, u₁}` (the basis of `A₁`) and
`y ∈ {1, u₂, u₃, u₂u₃}` (the basis of `A′₁`). -/
def A1Products (u : Fin 3 → A) : Fin 2 × Fin 4 → A := fun k =>
  ![1, u 0] k.1 * ![1, u 1, u 2, u 1 * u 2] k.2

/-- Where the product of index `k` lands in the basis of page 3. -/
noncomputable def B0Index : Fin 2 × Fin 4 ≃ Fin 8 :=
  Equiv.ofBijective (fun k => ![![0, 4, 5, 6], ![7, 1, 2, 3]] k.1 k.2) (by decide)

/-- Where the product of index `k` of `A1Products` lands in the basis of page 3. -/
noncomputable def A1Index : Fin 2 × Fin 4 ≃ Fin 8 :=
  Equiv.ofBijective (fun k => ![![0, 2, 3, 4], ![1, 6, 5, 7]] k.1 k.2) (by decide)

/-- The scalars: `u₁u₂u₃ · u₂u₃ = e₂e₃ u₁` and so on. -/
def B0Scalar (e : Fin 3 → R) : Fin 2 × Fin 4 → R := fun k =>
  ![![1, 1, 1, 1], ![1, e 1 * e 2, e 2 * e 0, e 0 * e 1]] k.1 k.2

lemma B0Products_eq (u : Fin 3 → A) (e : Fin 3 → R)
    (hu : ∀ i, u i ^ 2 + algebraMap R A (e i) = 0) (b : Module.Basis (Fin 8) R A)
    (hb : ⇑b = page3Basis u) :
    B0Products u = fun k => B0Scalar e k • b (B0Index k) := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  funext k
  rw [hb]
  fin_cases k <;>
    simp only [B0Products, B0Scalar, B0Index, page3Basis, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val,
      Equiv.ofBijective_apply, Algebra.smul_def, map_one, map_mul, mul_one, one_mul] <;>
    first
    | linear_combination u 0 * u 2 ^ 2 * h1 - u 0 * algebraMap R A (e 1) * h2
    | linear_combination u 1 * u 2 ^ 2 * h0 - u 1 * algebraMap R A (e 0) * h2
    | linear_combination u 2 * u 1 ^ 2 * h0 - u 2 * algebraMap R A (e 0) * h1

/-- **Page 3** (« `B₀ ⊗ B′₀ ⥲ A`, si les `eᵢ` inv. »), in coordinates. `A` has the basis of the
page, `uᵢ² + eᵢ = 0`. The map `B₀ ⊗ B′₀ → A` is bijective iff the eight products of the bases
`(1, u₁u₂u₃)` of `B₀` and `(1, u₂u₃, u₃u₁, u₁u₂)` of `B′₀` form a basis of `A` (both are free on
these bases, being spanned by part of a basis of `A`); this holds iff `e₁e₂e₃` is a unit. The
page states the « if »; the « only if » is ours (`u₁u₂u₃ · u₂u₃ = e₂e₃ u₁`). The page writes
« i.e. les `Aᵢ` étales », which holds when `2` is invertible (see the register). -/
@[montpellier "84, 3"]
theorem B0_tensor_basis_iff (u : Fin 3 → A) (e : Fin 3 → R)
    (hu : ∀ i, u i ^ 2 + algebraMap R A (e i) = 0) (b : Module.Basis (Fin 8) R A)
    (hb : ⇑b = page3Basis u) :
    (LinearIndependent R (B0Products u) ∧ Submodule.span R (Set.range (B0Products u)) = ⊤) ↔
      IsUnit (e 0 * e 1 * e 2) := by
  rw [B0Products_eq u e hu b hb]
  constructor
  · rintro ⟨-, hs⟩
    have h1 : IsUnit (e 1 * e 2) := isUnit_of_span_scaled b B0Index _ hs (1, 1)
    have h2 : IsUnit (e 2 * e 0) := isUnit_of_span_scaled b B0Index _ hs (1, 2)
    rw [IsUnit.mul_iff] at h1 h2
    rw [IsUnit.mul_iff, IsUnit.mul_iff]
    exact ⟨⟨h2.2, h1.1⟩, h1.2⟩
  · intro h
    rw [IsUnit.mul_iff, IsUnit.mul_iff] at h
    obtain ⟨⟨u0, u1⟩, u2⟩ := h
    refine basis_of_scaled b B0Index _ fun k => ?_
    fin_cases k <;> simp [B0Scalar, u0, u1, u2]

/-- **Page 3** (« `Aᵢ ⊗ A′ᵢ ⥲ A` »), in coordinates, for `i = 1`: the products of the bases
`(1, u₁)` of `A₁` and `(1, u₂, u₃, u₂u₃)` of `A′₁` are the basis of `A`, so `A₁ ⊗ A′₁ → A` is
bijective, with no condition on the `eᵢ` (`i = 2, 3` by renumbering). -/
@[montpellier "84, 3"]
theorem A1_tensor_basis (u : Fin 3 → A) (b : Module.Basis (Fin 8) R A)
    (hb : ⇑b = page3Basis u) :
    LinearIndependent R (A1Products u) ∧ Submodule.span R (Set.range (A1Products u)) = ⊤ := by
  have : A1Products u = fun k => (1 : R) • b (A1Index k) := by
    funext k
    rw [hb]
    fin_cases k <;> simp [A1Products, A1Index, page3Basis] <;> ring1
  rw [this]
  exact basis_of_scaled b A1Index _ fun _ => isUnit_one

end Triquadratic

/-! ### Pages 14–16: cyclic vectors of a `2 × 2` matrix -/

section Cyclic

variable {R : Type*} [CommRing R]

open Matrix

/-- `Q_u(x) = x ∧ u(x)` for `u = [[a, b], [c, d]]` and `x = (l, m)` (page 17; the same form as
`Folder84Conjugation.Qu`). -/
def Qu (a b c d l m : R) : R := c * l ^ 2 + (d - a) * l * m - b * m ^ 2

/-- The ring of homotheties `A = 𝒪·1 + 𝒪·u` of Lemma 1 (page 14), inside `End(E)`, `E = 𝒪²`. -/
abbrev homotheties (a b c d : R) : Submodule R (Matrix (Fin 2) (Fin 2) R) :=
  Submodule.span R {1, !![a, b; c, d]}

lemma mulVec_pair (a b c d s t l m : R) :
    (s • (1 : Matrix (Fin 2) (Fin 2) R) + t • !![a, b; c, d]) *ᵥ ![l, m] =
      ![s * l + t * (a * l + b * m), s * m + t * (c * l + d * m)] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- **Page 16, a) ⟺ b).** `x` generates `E = 𝒪²` as an `A`-module (`A → E`, `v ↦ v x`, is
onto) iff `Q_u(x)` is a unit. In coordinates (`E = 𝒪²`, `Δ′ = 𝒪`, `Q = Q_u`): the page has a
locally free `E` of rank `2` and any `Q : E → Δ′`, and every `Q` is a `Q_u` (page 17). -/
@[montpellier "84, 16"]
theorem generates_iff_isUnit (a b c d l m : R) :
    (∀ y : Fin 2 → R, ∃ v ∈ homotheties a b c d, v *ᵥ ![l, m] = y) ↔
      IsUnit (Qu a b c d l m) := by
  constructor
  · intro h
    obtain ⟨v, hv, h1⟩ := h ![1, 0]
    obtain ⟨w, hw, h2⟩ := h ![0, 1]
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hv
    obtain ⟨s', t', rfl⟩ := Submodule.mem_span_pair.1 hw
    rw [mulVec_pair] at h1 h2
    have e1 := congrFun h1 0
    have e2 := congrFun h1 1
    have e3 := congrFun h2 0
    have e4 := congrFun h2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2 e3 e4
    refine IsUnit.of_mul_eq_one (s * t' - s' * t) ?_
    unfold Qu
    linear_combination (m * s' + (c * l + d * m) * t') * e1 + e4
      - (m * s + (c * l + d * m) * t) * e3
  · rintro hQ y
    obtain ⟨r, hr⟩ := hQ.exists_right_inv
    unfold Qu at hr
    refine ⟨(r * (y 0 * (c * l + d * m) - (a * l + b * m) * y 1)) • 1
      + (r * (l * y 1 - m * y 0)) • !![a, b; c, d],
      Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
    rw [mulVec_pair]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linear_combination y 0 * hr
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination y 1 * hr

/-- **Page 16, a′) ⟺ b).** `A → E`, `v ↦ v x`, is bijective (`x` is a basis of `E` over `A`)
iff `Q_u(x)` is a unit. In coordinates, as `generates_iff_isUnit`. -/
@[montpellier "84, 16"]
theorem bijective_iff_isUnit (a b c d l m : R) :
    Function.Bijective (fun v : homotheties a b c d => (v : Matrix (Fin 2) (Fin 2) R) *ᵥ ![l, m])
      ↔ IsUnit (Qu a b c d l m) := by
  constructor
  · intro h
    refine (generates_iff_isUnit a b c d l m).1 fun y => ?_
    obtain ⟨v, hv⟩ := h.2 y
    exact ⟨v, v.property, hv⟩
  · intro hQ
    refine ⟨fun v w hvw => ?_, fun y => ?_⟩
    · obtain ⟨v, hv⟩ := v
      obtain ⟨w, hw⟩ := w
      obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hv
      obtain ⟨s', t', rfl⟩ := Submodule.mem_span_pair.1 hw
      simp only [mulVec_pair] at hvw
      have e1 := congrFun hvw 0
      have e2 := congrFun hvw 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
      obtain ⟨r, hr⟩ := hQ.exists_right_inv
      unfold Qu at hr
      have hs : s = s' := by
        linear_combination r * (c * l + d * m) * e1 - r * (a * l + b * m) * e2 - (s - s') * hr
      have ht : t = t' := by
        linear_combination r * l * e2 - r * m * e1 - (t - t') * hr
      subst hs ht
      rfl
    · obtain ⟨v, hv, h⟩ := (generates_iff_isUnit a b c d l m).2 hQ y
      exact ⟨⟨v, hv⟩, h⟩

/-- **Page 16, b) ⟺ b′).** `Q_u(x)` is a unit iff it vanishes at no point `s` of `X = Spec 𝒪`
(« `∀ s ∈ X, Q(x)(s) ≠ 0` »). -/
@[montpellier "84, 16"]
theorem isUnit_iff_forall_prime (a b c d l m : R) :
    IsUnit (Qu a b c d l m) ↔
      ∀ (p : Ideal R) [p.IsPrime], algebraMap R p.ResidueField (Qu a b c d l m) ≠ 0 := by
  constructor
  · intro h p _
    exact (h.map _).ne_zero
  · intro h
    by_contra hn
    obtain ⟨p, hp, hmem⟩ := exists_max_ideal_of_mem_nonunits hn
    have := hp.isPrime
    exact h p (Ideal.algebraMap_residueField_eq_zero.2 hmem)

/-- `x = (l, m)` is nonzero and not an eigenvector of `u = [[a, b], [c, d]]`. -/
def NotEigenvector {K : Type*} [Field K] (a b c d l m : K) : Prop :=
  (l ≠ 0 ∨ m ≠ 0) ∧ ∀ t : K, ¬ (a * l + b * m = t * l ∧ c * l + d * m = t * m)

/-- **Page 16, b′) ⟺ d)** at a point: over a field, `Q_u(x) ≠ 0` iff `x` is not an
eigenvector of `u`. The zero vector counts as an eigenvector here (`x = 0` gives `Q_u(x) = 0`);
the page does not mention it. -/
@[montpellier "84, 16"]
theorem Qu_ne_zero_iff {K : Type*} [Field K] (a b c d l m : K) :
    Qu a b c d l m ≠ 0 ↔ NotEigenvector a b c d l m := by
  unfold Qu NotEigenvector
  constructor
  · intro hQ
    refine ⟨?_, fun t ⟨h1, h2⟩ => hQ ?_⟩
    · by_contra h0
      rw [not_or, not_not, not_not] at h0
      obtain ⟨rfl, rfl⟩ := h0
      exact hQ (by ring)
    · linear_combination l * h2 - m * h1
  · rintro ⟨hx, ht⟩ hQ
    by_cases hl : l = 0
    · subst hl
      have hm : m ≠ 0 := by simpa using hx
      have hb : b = 0 := by
        have : b * m ^ 2 = 0 := by linear_combination -hQ
        simpa [hm] using this
      exact ht d ⟨by rw [hb]; ring, by ring⟩
    · refine ht ((a * l + b * m) / l) ⟨by field_simp, ?_⟩
      field_simp
      linear_combination hQ

/-- **Page 16, b) ⟺ d).** `Q_u(x)` is a unit iff at every point `s` of `Spec 𝒪`, `x(s)` is not
an eigenvector of `u(s)` (« n'est pas vecteur propre »), in the residue field. -/
@[montpellier "84, 16"]
theorem isUnit_iff_not_eigenvector (a b c d l m : R) :
    IsUnit (Qu a b c d l m) ↔ ∀ (p : Ideal R) [p.IsPrime],
      NotEigenvector (algebraMap R p.ResidueField a) (algebraMap R p.ResidueField b)
        (algebraMap R p.ResidueField c) (algebraMap R p.ResidueField d)
        (algebraMap R p.ResidueField l) (algebraMap R p.ResidueField m) := by
  rw [isUnit_iff_forall_prime]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  rw [← Qu_ne_zero_iff]
  unfold Qu
  simp only [map_sub, map_add, map_mul, map_pow]

/-- `Q_u` vanishes identically when `u` is a scalar. -/
lemma Qu_scalar (a l m : R) : Qu a 0 0 a l m = 0 := by
  unfold Qu
  ring

/-- **Lemma 2 (page 15)** over a field, in coordinates (`E = K²`, `A = K·1 + K·u`):
b′) `u` is not a scalar ⟺ a), b) `A` is free of rank `2` (`1, u` independent) ⟺ c′) `E` is a
monogenous `A`-module ⟺ c) `E` is free of rank one over `A`. The conditions d), d′) on
`End(E)` as an `A`-module are not formalised; nor is the lemma over a base, where it is read
fibre by fibre. -/
@[montpellier "84, 15"]
theorem lemma2_field {K : Type*} [Field K] (a b c d : K) :
    List.TFAE [¬ (b = 0 ∧ c = 0 ∧ d = a),
      LinearIndependent K ![(1 : Matrix (Fin 2) (Fin 2) K), !![a, b; c, d]],
      ∃ l m : K, ∀ y : Fin 2 → K, ∃ v ∈ homotheties a b c d, v *ᵥ ![l, m] = y,
      ∃ l m : K, Function.Bijective
        (fun v : homotheties a b c d => (v : Matrix (Fin 2) (Fin 2) K) *ᵥ ![l, m])] := by
  tfae_have 1 → 4 := by
    intro h
    have : ∃ l m : K, Qu a b c d l m ≠ 0 := by
      by_cases hc : c = 0
      · by_cases hb : b = 0
        · refine ⟨1, 1, ?_⟩
          unfold Qu
          rw [hb, hc]
          intro h0
          exact h ⟨hb, hc, by linear_combination h0⟩
        · exact ⟨0, 1, by unfold Qu; simpa using hb⟩
      · exact ⟨1, 0, by unfold Qu; simpa using hc⟩
    obtain ⟨l, m, hQ⟩ := this
    exact ⟨l, m, (bijective_iff_isUnit a b c d l m).2 (isUnit_iff_ne_zero.2 hQ)⟩
  tfae_have 4 → 3 := by
    rintro ⟨l, m, h⟩
    refine ⟨l, m, fun y => ?_⟩
    obtain ⟨v, hv⟩ := h.2 y
    exact ⟨v, v.property, hv⟩
  tfae_have 3 → 1 := by
    rintro ⟨l, m, h⟩ ⟨rfl, rfl, rfl⟩
    have hQ := (generates_iff_isUnit _ _ _ _ l m).1 h
    rw [Qu_scalar] at hQ
    exact not_isUnit_zero hQ
  tfae_have 1 ↔ 2 := by
    rw [LinearIndependent.pair_iff]
    constructor
    · intro h s t hst
      have e00 := congrFun (congrFun hst 0) 0
      have e01 := congrFun (congrFun hst 0) 1
      have e10 := congrFun (congrFun hst 1) 0
      have e11 := congrFun (congrFun hst 1) 1
      simp only [smul_of, smul_cons, smul_eq_mul, smul_empty, Fin.isValue, Matrix.add_apply,
        Matrix.smul_apply, one_apply_eq, mul_one, of_apply, cons_val', cons_val_zero,
        cons_val_fin_one, Matrix.zero_apply, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne,
        mul_zero, cons_val_one, zero_add, mul_eq_zero, one_ne_zero] at e00 e01 e10 e11
      by_cases ht : t = 0
      · subst ht
        simpa using e00
      · exfalso
        refine h ⟨?_, ?_, ?_⟩
        · simpa [ht] using e01
        · simpa [ht] using e10
        · have : t * (d - a) = 0 := by linear_combination e11 - e00
          have := (mul_eq_zero.1 this).resolve_left ht
          linear_combination this
    · rintro h ⟨hb, hc, hd⟩
      have := h a (-1) (by
        rw [hb, hc, hd]
        ext i j
        fin_cases i <;> fin_cases j <;> simp)
      exact absurd this.2 (by simp)
  tfae_finish

end Cyclic

/-! ### Pages 141–157: `χ`-retractions and the operator `F₁₁` -/

section Retraction

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] (L : Submodule R E)

/-- **Page 149.** A `χ`-retraction `π : E → L` (`π|_L = χ`, page 66) satisfies
`π(π − χ) = 0` (« `π² − χπ = 0` »). -/
@[montpellier "84, 149"]
theorem retraction_comp (χ : R) (π : E →ₗ[R] L) (hπ : ∀ x : L, π x = χ • x) (x : E) :
    π (π x) = χ • π x :=
  hπ (π x)

/-- `x̄ = x − π(x)` (page 141, `χ = 2`). -/
def bar (π : E →ₗ[R] L) (x : E) : E := x - π x

variable {L}

/-- **Page 149** (`χ = 2`). `x ↦ x̄` is an involution (« `x̄̄₁ = x₁` »). -/
@[montpellier "84, 149"]
theorem bar_bar (π : E →ₗ[R] L) (hπ : ∀ x : L, π x = (2 : R) • x) (x : E) :
    bar L π (bar L π x) = x := by
  unfold bar
  rw [map_sub, Submodule.coe_sub, hπ (π x), Submodule.coe_smul, two_smul]
  abel

/-- **Page 149** (`χ = 2`). `x ↦ x̄` induces `−id` on `L`. -/
@[montpellier "84, 149"]
theorem bar_of_mem (π : E →ₗ[R] L) (hπ : ∀ x : L, π x = (2 : R) • x) {x : E} (hx : x ∈ L) :
    bar L π x = -x := by
  unfold bar
  have := congrArg ((↑) : L → E) (hπ ⟨x, hx⟩)
  rw [Submodule.coe_smul, two_smul] at this
  rw [this]
  abel

/-- **Page 149.** `x ↦ x̄` induces `+id` on `M = E/L`. -/
@[montpellier "84, 149"]
theorem bar_sub_mem (π : E →ₗ[R] L) (x : E) : bar L π x - x ∈ L := by
  unfold bar
  rw [sub_sub_cancel_left]
  exact L.neg_mem (π x).property

/-- **The NB of page 141** (`χ = 2`): giving a `2`-retraction `π : E → L` is giving an
endomorphism `σ` of `E` inducing `−id` on `L` and `+id` on `E/L`, by `σ = id − π`. -/
@[montpellier "84, 141"]
def retractionEquiv :
    {π : E →ₗ[R] L // ∀ x : L, π x = (2 : R) • x} ≃
      {σ : E →ₗ[R] E // (∀ x ∈ L, σ x = -x) ∧ ∀ x, σ x - x ∈ L} where
  toFun := fun ⟨π, hπ⟩ => ⟨LinearMap.id - L.subtype ∘ₗ π,
    fun x hx => bar_of_mem π hπ hx, fun x => bar_sub_mem π x⟩
  invFun := fun ⟨σ, hσ⟩ => ⟨LinearMap.codRestrict L (LinearMap.id - σ) fun x => by
      have := L.neg_mem (hσ.2 x)
      rwa [neg_sub] at this,
    fun x => by
      ext
      simp only [LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
        hσ.1 x x.property, two_smul, sub_neg_eq_add, Submodule.coe_add]⟩
  left_inv := fun ⟨π, hπ⟩ => by
    ext x
    simp
  right_inv := fun ⟨σ, hσ⟩ => by
    ext x
    simp

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]

open TensorProduct

/-- **The boxes of pages 141, 151 and 155** for `χ = 2`, `γ = 1`: with `π′ᵢ` endomorphisms of
`Eᵢ` (`π′ᵢ = αᵢπᵢ`, the retraction followed by the inclusion),
`2 id − (π′₁ ⊗ id + id ⊗ π′₂) + π′₁ ⊗ π′₂ = id + σ₁ ⊗ σ₂`, `σᵢ = id − π′ᵢ`, i.e.
`F₁₁(x₁ ⊗ x₂) = x₁ ⊗ x₂ + x̄₁ ⊗ x̄₂` (« o.k. »). -/
@[montpellier "84, 141, 151, 155"]
theorem F11_two (p₁ : E₁ →ₗ[R] E₁) (p₂ : E₂ →ₗ[R] E₂) :
    (2 : R) • LinearMap.id - (map p₁ LinearMap.id + map LinearMap.id p₂) + map p₁ p₂ =
      LinearMap.id + map (LinearMap.id - p₁) (LinearMap.id - p₂) := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_tmul, tmul_sub,
    sub_tmul, two_smul]
  abel

/-- **Page 147**, the expansion with `σᵢ = λ id + μπ′ᵢ`:
`id + σ₁ ⊗ σ₂ = (1 + λ²) id + λμ(π′₁ ⊗ id + id ⊗ π′₂) + μ² π′₁ ⊗ π′₂`. -/
@[montpellier "84, 147"]
theorem id_add_sigma_tensor_general (l μ : R) (p₁ : E₁ →ₗ[R] E₁) (p₂ : E₂ →ₗ[R] E₂) :
    LinearMap.id + map (l • LinearMap.id + μ • p₁) (l • LinearMap.id + μ • p₂) =
      (1 + l ^ 2) • LinearMap.id + (l * μ) • (map p₁ LinearMap.id + map LinearMap.id p₂)
        + μ ^ 2 • map p₁ p₂ := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_tmul,
    tmul_add, add_tmul, ← smul_tmul', tmul_smul, smul_add]
  module

/-- **Page 147**, the box with `σᵢ = id − γπ′ᵢ`:
`id + σ₁ ⊗ σ₂ = 2 id − γ(π′₁ ⊗ id + id ⊗ π′₂) + γ² π′₁ ⊗ π′₂`. -/
@[montpellier "84, 147"]
theorem id_add_sigma_tensor (γ : R) (p₁ : E₁ →ₗ[R] E₁) (p₂ : E₂ →ₗ[R] E₂) :
    LinearMap.id + map (LinearMap.id - γ • p₁) (LinearMap.id - γ • p₂) =
      (2 : R) • LinearMap.id - γ • (map p₁ LinearMap.id + map LinearMap.id p₂)
        + γ ^ 2 • map p₁ p₂ := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_tmul, tmul_sub, sub_tmul, ← smul_tmul', tmul_smul, smul_add, smul_sub]
  module

/-- The system of the box of page 147 (`λ² + 1 = χ`, `λμ = −1`, `μ² = γ`) together with
`γχ = 2` forces `γ = 1` and `χ = 2`: `γχ = μ²(λ² + 1) = (λμ)² + μ² = 1 + γ`. Ours; the page
writes the system and, on pages 141 and 151, « e.g. `χ = 2`, `γ = 1` », « ok si `χ = ±2` ». -/
theorem system147 (χ γ l μ : R) (h1 : l ^ 2 + 1 = χ) (h2 : l * μ = -1) (h3 : μ ^ 2 = γ)
    (h : γ * χ = 2) : γ = 1 ∧ χ = 2 := by
  have hγ : γ = 1 := by
    linear_combination h + γ * h1 + l ^ 2 * h3 - (l * μ - 1) * h2
  exact ⟨hγ, by linear_combination h - χ * hγ⟩

/-- **Page 151.** The identity « o.k.! », `−χ(1 − γχ) + 2(1 − γχ)χ + γχ² = χ`, and, when
`γχ = 2`, the values `β = 1 − γχ = −1` and `α = −χ(1 − γχ) = χ` (boxed on page 147). -/
@[montpellier "84, 147, 151"]
theorem identity151 (χ γ : R) :
    -χ * (1 - γ * χ) + 2 * (1 - γ * χ) * χ + γ * χ ^ 2 = χ ∧
      (γ * χ = 2 → 1 - γ * χ = -1 ∧ -χ * (1 - γ * χ) = χ) := by
  refine ⟨by ring, fun h => ⟨by rw [h]; ring, by rw [h]; ring⟩⟩

end Retraction

end Grothendieck.Folder84Coordinates

