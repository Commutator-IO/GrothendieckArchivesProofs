/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Contours
public import Grothendieck.NumberTheory.Folder78Realisations
import Grothendieck.Attr

/-!
# Folder 78, pages 74–80: from the data `(φ_G, φ_S, φ_A)` to the triples `(σ₀, σ₁, s₀)`

Pages 74–80 of folder 78 (transcription `transcripts/78/batch-04.fr.tex`) set out a programme
(pp. 74–76) and reformulate the regular geometric realisations of the infinite polygon `Π_∞` in
an affine plane `E`: a representation `φ_G : D_∞ → Aff(E)` (1), i.e. two involutions `σ₀`, `σ₁`
(2), and a flag `r = (s₀, a₀)` (3), which define `φ_S(s_n) = uⁿ s₀`, `φ_A(a_n) = uⁿ a₀`,
`u = σ₀ σ₁` (4), (5). These pass to the vertices and sides iff `σ₁ s₀ = s₀`, `σ₀ a₀ = a₀` (8).
The Lemme of p. 79 and the Proposition of p. 80 reduce everything to the triples
`(σ₀, σ₁, s₀)`, which `Folder78Realisations` takes as its definition (`IsRealisation`). This file
proves that reduction, the earlier form of it on pp. 29–30 (Prop 5), and two statements of
pp. 2–3 and 16–19 that the reduction makes available for every regular polygon: the notion of
reflection, and the commutants of Prop 3.

In `Folder78Contours`, `D_∞ = G1` has generators `σ = σ₁` (fixing a vertex) and `σ₀` (fixing a
side), the vertices of `Π_∞` are `G1/⟨σ⟩` and the sides `G1/⟨σ₀⟩`. Page numbers are those of
the archive (our transcription).

## Main results

* `homEquiv` (pp. 76–77, (1) ⟺ (2)): homomorphisms `D_∞ → G` are pairs of involutions.
* `vertex_passes_iff`, `side_passes_iff` (pp. 77–78, (8)).
* `lemma79` (p. 79, Lemme): with (2), (3), (8), the vertices span `E` ⟺ `s₀, s₁, s₋₁` are
  affinely independent ⟺ `φ_S` and `φ_A` are both non-constant; `side_eq_line` ((9)) and
  `side_eq` ((13)): `a_n = dr(s_n, s_{n+1})`.
* `prop80` (p. 80, Proposition): the data `(σ₀, σ₁, s₀, a₀)` of a regular realisation
  correspond 1-1 to the triples `IsRealisation σ₀ σ₁ s₀`.
* `equivariantEquiv`, `prop5` (pp. 29–30, Prop 5): an equivariant `φ_S` is a point `s₀` fixed
  by `σ_E`, and (19) « `S_E` not in a line » ⟺ (22) « `s₀, s₁, s₂` not aligned ».
* `piMap_quotient`, `vert_periodic_iff` (p. 75): `Π_n` is a quotient of `Π_m` for `n ∣ m`, and
  a realisation of `Π_∞` factors through `Π_n` iff `uⁿ = 1`.
* `prop3_centre`, `prop3_parallel`, `prop3_torsor` (pp. 17–19, Prop 3): for a unimodular
  realisation, the commutant `𝔊` of `⟨σ₀, σ₁⟩` is `k*` (homotheties of centre `c`, the only
  fixed point) if the lines of `σ₁` and `σ₀` meet (`α ≠ 2`), the translations `T ≅ k` along
  their direction if `α = 2`, and in both cases `𝔊` acts simply transitively on `D*_σ`.
* `IsReflection` (pp. 3, 16: the fixed points form a line), `isReflection_of_coords`,
  `σ₀_translation` (p. 86), `IsRegular.reflection` (pp. 2–3): for a finite regular polygon,
  `σ_s` is a reflection, and `σ_a` is a reflection iff the polygon is unimodular, except in
  characteristic `2` with `α = 0`, where `σ_a` is a translation.

## Not formalised

Steps a)–c) of the programme beyond the statements above; d) of Prop (7.) (p. 61).

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 2–3, 16–19, 29–30, 74–80, 86.
-/

@[expose] public section

namespace Grothendieck.Folder78Programme

open Folder78Contours Folder78Realisations

/-! ## `D_∞` is free on two involutions (pp. 76–77, (1) ⟺ (2)) -/

section Lift

variable {G : Type*} [Group G]

/-- The homomorphism `D_∞ → G` sending `σ = σ₁` to `A` and `σ₀` to `B`, for involutions `A`,
`B`: `ρ i ↦ (AB)ⁱ`, `τ i ↦ A (AB)ⁱ`. -/
def liftD (A B : G) (hA : A * A = 1) (hB : B * B = 1) : G1 →* G where
  toFun
    | DihedralGroup.r i => (A * B) ^ (show ℤ from i)
    | DihedralGroup.sr i => A * (A * B) ^ (show ℤ from i)
  map_one' := zpow_zero _
  map_mul' := by
    have hAi : A⁻¹ = A := inv_eq_of_mul_eq_one_right hA
    have key : ∀ i : ℤ, (A * B) ^ i * A = A * (A * B) ^ (-i) := fun i => by
      have h1 : A * (A * B) * A⁻¹ = (A * B)⁻¹ := by
        rw [hAi, ← mul_assoc, hA, one_mul, mul_inv_rev, hAi,
          inv_eq_of_mul_eq_one_right hB]
      have h2 := congrArg (· ^ (-i)) h1
      simp only [conj_zpow, inv_zpow', neg_neg] at h2
      rw [← h2, hAi]
      simp only [mul_assoc, hA, mul_one]
    intro g h
    rcases G1_cases g with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases G1_cases h with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [ρ_mul_ρ]
      exact zpow_add (A * B) i j
    · rw [ρ_mul_τ]
      change A * (A * B) ^ (j - i) = (A * B) ^ i * (A * (A * B) ^ j)
      rw [← mul_assoc, key, mul_assoc, ← zpow_add, neg_add_eq_sub]
    · rw [τ_mul_ρ]
      change A * (A * B) ^ (i + j) = A * (A * B) ^ i * (A * B) ^ j
      rw [mul_assoc, ← zpow_add]
    · rw [τ_mul_τ]
      change (A * B) ^ (j - i) = A * (A * B) ^ i * (A * (A * B) ^ j)
      rw [mul_assoc, ← mul_assoc ((A * B) ^ i), key, ← mul_assoc, ← mul_assoc, hA, one_mul,
        ← zpow_add, neg_add_eq_sub]

theorem liftD_ρ (A B : G) (hA : A * A = 1) (hB : B * B = 1) (i : ℤ) :
    liftD A B hA hB (ρ i) = (A * B) ^ i := rfl

theorem liftD_τ (A B : G) (hA : A * A = 1) (hB : B * B = 1) (i : ℤ) :
    liftD A B hA hB (τ i) = A * (A * B) ^ i := rfl

theorem liftD_σ (A B : G) (hA : A * A = 1) (hB : B * B = 1) : liftD A B hA hB σ = A := by
  rw [σ, liftD_τ, zpow_zero, mul_one]

theorem liftD_σ₀ (A B : G) (hA : A * A = 1) (hB : B * B = 1) : liftD A B hA hB σ₀ = B := by
  rw [σ₀, liftD_τ, zpow_one, ← mul_assoc, hA, one_mul]

theorem map_σ_mul_self (φ : G1 →* G) : φ σ * φ σ = 1 := by
  rw [← map_mul, σ_mul_σ, map_one]

theorem map_σ₀_mul_self (φ : G1 →* G) : φ σ₀ * φ σ₀ = 1 := by
  rw [← map_mul]; exact map_one φ

/-- A homomorphism from `D_∞` is determined by the images of `σ = σ₁` and `σ₀`. -/
theorem hom_eq_liftD (φ : G1 →* G) :
    φ = liftD (φ σ) (φ σ₀) (map_σ_mul_self φ) (map_σ₀_mul_self φ) := by
  have hu : φ (ρ 1) = φ σ * φ σ₀ := by rw [← map_mul]; rfl
  ext g
  rcases G1_cases g with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [liftD_ρ, ← hu, ← map_zpow, ρ_zpow, one_mul]
  · rw [liftD_τ, ← hu, ← map_zpow, ρ_zpow, one_mul, ← map_mul, σ, τ_mul_ρ, zero_add]

/-- **Pages 76–77, (1) ⟺ (2).** A representation `φ_G : D_∞ → G` is the same as two involutions
`φ_G(σ₀)`, `φ_G(σ₁)` (`σ₁` is `σ` here). -/
@[montpellier "78, 77"]
def homEquiv : (G1 →* G) ≃ {p : G × G // p.1 * p.1 = 1 ∧ p.2 * p.2 = 1} where
  toFun φ := ⟨(φ σ₀, φ σ), map_σ₀_mul_self φ, map_σ_mul_self φ⟩
  invFun p := liftD p.val.2 p.val.1 p.prop.2 p.prop.1
  left_inv φ := (hom_eq_liftD φ).symm
  right_inv _ := Subtype.ext (Prod.ext (liftD_σ₀ _ _ _ _) (liftD_σ _ _ _ _))

end Lift

/-! ## Passing to the quotients `S = R/σ₁`, `A = R/σ₀` (pp. 77–78, (8)) -/

section Quotient

/-- A map `G1 → X`, `g ↦ g·x`, passes to `G1/⟨t⟩` (`t` an involution) iff `t·x = x`. -/
theorem passes_iff {X : Type*} (act : G1 → X → X) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x)) {t : G1} (ht : t * t = 1) (x : X) :
    (∃ f : G1 ⧸ Subgroup.zpowers t → X, ∀ g : G1, f g = act g x) ↔ act t x = x := by
  constructor
  · rintro ⟨f, hf⟩
    have : ((t : G1) : G1 ⧸ Subgroup.zpowers t) = ((1 : G1) : G1 ⧸ Subgroup.zpowers t) := by
      rw [QuotientGroup.eq, mul_one]
      exact Subgroup.inv_mem _ (Subgroup.mem_zpowers t)
    rw [← hf, this, hf, hone]
  · intro h
    have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
    have hz : ∀ n : ℤ, act (t ^ n) x = x := fun n => by
      induction n using Int.induction_on with
      | zero => rw [zpow_zero, hone]
      | succ n ih => rw [zpow_add_one, hmul, h, ih]
      | pred n ih => rw [zpow_sub_one, hmul, hti, h, ih]
    refine ⟨fun q => Quotient.liftOn' q (fun g => act g x) fun a b hab => ?_, fun g => rfl⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.leftRel_apply.1 hab)
    rw [show b = a * t ^ n by rw [hn, mul_inv_cancel_left], hmul, hz]

variable {k : Type*} {V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- **Pages 77–78, (8), first half.** `φ_rep(g) = (g s₀, g a₀)`: its first projection passes to
the vertices `S(Π_∞) = Rep(Π_∞)/σ₁` iff `σ₁ s₀ = s₀`. -/
@[montpellier "78, 78"]
theorem vertex_passes_iff (φ : G1 →* P ≃ᵃ[k] P) (s₀ : P) :
    (∃ f : G1 ⧸ Subgroup.zpowers σ → P, ∀ g : G1, f g = φ g s₀) ↔ φ σ s₀ = s₀ :=
  passes_iff (fun g x => φ g x) (fun x => by rw [map_one]; rfl)
    (fun g h x => by rw [map_mul]; rfl) σ_mul_σ s₀

/-- **Pages 77–78, (8), second half.** The second projection of `φ_rep` passes to the sides
`A(Π_∞) = Rep(Π_∞)/σ₀` iff `σ₀ a₀ = a₀`. -/
@[montpellier "78, 78"]
theorem side_passes_iff (φ : G1 →* P ≃ᵃ[k] P) (a₀ : AffineSubspace k P) :
    (∃ f : G1 ⧸ Subgroup.zpowers σ₀ → AffineSubspace k P,
      ∀ g : G1, f g = a₀.map (φ g).toAffineMap) ↔ a₀.map (φ σ₀).toAffineMap = a₀ := by
  refine passes_iff (fun g a => a.map (φ g).toAffineMap) (fun a => ?_) (fun g h a => ?_)
    (show σ₀ * σ₀ = 1 from rfl) a₀
  · rw [map_one]; exact AffineSubspace.map_id a
  · rw [map_mul, AffineSubspace.map_map]; rfl

end Quotient

/-! ## The Lemma of p. 79 and the Proposition of p. 80 -/

section Lemma

variable {k : Type*} {V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- The vertices `s_n = uⁿ s₀`, `u = σ₀ σ₁` (4), (5). -/
def vert (σ₀ σ₁ : P ≃ᵃ[k] P) (s₀ : P) (n : ℤ) : P := ((σ₀ * σ₁) ^ n) s₀

/-- The sides `a_n = uⁿ a₀` (4). -/
def side (σ₀ σ₁ : P ≃ᵃ[k] P) (a₀ : AffineSubspace k P) (n : ℤ) : AffineSubspace k P :=
  a₀.map ((σ₀ * σ₁) ^ n).toAffineMap

/-- **Pages 76–78, (2), (3), (8).** The data of p. 77: two affine involutions `σ₀`, `σ₁`, a
flag `r = (s₀, a₀)` (a point on a line), with `σ₁ s₀ = s₀` and `σ₀ a₀ = a₀`. -/
structure IsData (σ₀ σ₁ : P ≃ᵃ[k] P) (s₀ : P) (a₀ : AffineSubspace k P) : Prop where
  invol₀ : ∀ x, σ₀ (σ₀ x) = x
  invol₁ : ∀ x, σ₁ (σ₁ x) = x
  mem : s₀ ∈ a₀
  line : Module.finrank k a₀.direction = 1
  fix₁ : σ₁ s₀ = s₀
  fix₀ : a₀.map σ₀.toAffineMap = a₀

/-- `g` preserves the subspace `L`. -/
def Stable (g : P ≃ᵃ[k] P) (L : AffineSubspace k P) : Prop := ∀ x, g x ∈ L ↔ x ∈ L

theorem Stable.mul {g h : P ≃ᵃ[k] P} {L : AffineSubspace k P} (hg : Stable g L)
    (hh : Stable h L) : Stable (g * h) L := fun x => by
  rw [AffineEquiv.coe_mul, Function.comp_apply, hg, hh]

theorem Stable.inv {g : P ≃ᵃ[k] P} {L : AffineSubspace k P} (hg : Stable g L) :
    Stable g⁻¹ L := fun x => by
  rw [← hg, show g (g⁻¹ x) = x from g.apply_symm_apply x]

theorem Stable.zpow {g : P ≃ᵃ[k] P} {L : AffineSubspace k P} (hg : Stable g L) (n : ℤ) :
    Stable (g ^ n) L := by
  induction n using Int.induction_on with
  | zero => intro x; rw [zpow_zero]; rfl
  | succ n ih => rw [zpow_add_one]; exact ih.mul hg
  | pred n ih => rw [zpow_sub_one]; exact ih.mul hg.inv

theorem Stable.map_eq {g : P ≃ᵃ[k] P} {L : AffineSubspace k P} (hg : Stable g L) :
    L.map g.toAffineMap = L := by
  ext x
  rw [AffineSubspace.mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ (hg y).2 hy, fun hx => ⟨g.symm x, ?_, g.apply_symm_apply x⟩⟩
  rw [← hg, AffineEquiv.apply_symm_apply]
  exact hx

theorem stable_of_map_eq {g : P ≃ᵃ[k] P} {L : AffineSubspace k P}
    (hg : ∀ x, g (g x) = x) (h : L.map g.toAffineMap = L) : Stable g L := by
  have h1 : ∀ x, x ∈ L → g x ∈ L := fun x hx => h ▸ AffineSubspace.mem_map.2 ⟨x, hx, rfl⟩
  exact fun x => ⟨fun hx => hg x ▸ h1 _ hx, h1 x⟩

theorem stable_pair {g : P ≃ᵃ[k] P} (hg : ∀ x, g (g x) = x) {a b : P}
    (ha : g a ∈ line[k, a, b]) (hb : g b ∈ line[k, a, b]) : Stable g line[k, a, b] := by
  have hle : (line[k, a, b]).map g.toAffineMap ≤ line[k, a, b] := by
    rw [AffineSubspace.map_span, Set.image_pair, affineSpan_le, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨ha, hb⟩
  have h1 : ∀ x, x ∈ line[k, a, b] → g x ∈ line[k, a, b] := fun x hx =>
    hle (AffineSubspace.mem_map.2 ⟨x, hx, rfl⟩)
  exact fun x => ⟨fun hx => hg x ▸ h1 _ hx, h1 x⟩

variable {σ₀ σ₁ : P ≃ᵃ[k] P} {s₀ : P}

theorem vert_zero : vert σ₀ σ₁ s₀ 0 = s₀ := by rw [vert, zpow_zero]; rfl

theorem vert_one (hs : σ₁ s₀ = s₀) : vert σ₀ σ₁ s₀ 1 = σ₀ s₀ := by
  rw [vert, zpow_one, AffineEquiv.coe_mul, Function.comp_apply, hs]

theorem vert_neg_one (h₀ : ∀ x, σ₀ (σ₀ x) = x) (h₁ : ∀ x, σ₁ (σ₁ x) = x) :
    vert σ₀ σ₁ s₀ (-1) = σ₁ (σ₀ s₀) := by
  rw [vert, zpow_neg_one]
  refine (σ₀ * σ₁).symm_apply_eq.2 ?_
  rw [AffineEquiv.coe_mul, Function.comp_apply, h₁, h₀]

theorem vert_add_one (n : ℤ) (hs : σ₁ s₀ = s₀) :
    vert σ₀ σ₁ s₀ (n + 1) = ((σ₀ * σ₁) ^ n) (σ₀ s₀) := by
  rw [vert, zpow_add_one, AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.coe_mul,
    Function.comp_apply, hs]

theorem mem_side {a₀ : AffineSubspace k P} (h : s₀ ∈ a₀) (n : ℤ) :
    vert σ₀ σ₁ s₀ n ∈ side σ₀ σ₁ a₀ n :=
  AffineSubspace.mem_map.2 ⟨s₀, h, rfl⟩

/-- The line `dr(s₀, s₁)` is stable under `u = σ₀ σ₁` as soon as it contains `s₋₁`
(p. 79, 2°). -/
theorem stable_line (h₀ : ∀ x, σ₀ (σ₀ x) = x) (h₁ : ∀ x, σ₁ (σ₁ x) = x) (hs : σ₁ s₀ = s₀)
    (hm : σ₁ (σ₀ s₀) ∈ line[k, s₀, σ₀ s₀]) :
    Stable σ₀ line[k, s₀, σ₀ s₀] ∧ Stable σ₁ line[k, s₀, σ₀ s₀] := by
  refine ⟨stable_pair h₀ (right_mem_affineSpan_pair k _ _) ?_, stable_pair h₁ ?_ hm⟩
  · rw [h₀]; exact left_mem_affineSpan_pair k _ _
  · rw [hs]; exact left_mem_affineSpan_pair k _ _

theorem vert_mem_line (h₀ : ∀ x, σ₀ (σ₀ x) = x) (h₁ : ∀ x, σ₁ (σ₁ x) = x) (hs : σ₁ s₀ = s₀)
    (hm : σ₁ (σ₀ s₀) ∈ line[k, s₀, σ₀ s₀]) (n : ℤ) :
    vert σ₀ σ₁ s₀ n ∈ line[k, s₀, σ₀ s₀] := by
  obtain ⟨t₀, t₁⟩ := stable_line h₀ h₁ hs hm
  exact ((t₀.mul t₁).zpow n s₀).2 (left_mem_affineSpan_pair k _ _)

theorem mem_line_of_collinear (hs : σ₁ s₀ = s₀)
    (hc : Collinear k {s₀, σ₀ s₀, σ₁ (σ₀ s₀)}) : σ₁ (σ₀ s₀) ∈ line[k, s₀, σ₀ s₀] := by
  by_cases h : s₀ = σ₀ s₀
  · rw [← h, hs]; exact left_mem_affineSpan_pair k _ _
  · exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h

theorem collinear_of_subset_line {a b : P} {s : Set P} (h : s ⊆ line[k, a, b]) :
    Collinear k s :=
  (Submodule.rank_mono ((vectorSpan_mono k h).trans_eq (by
    rw [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]))).trans
    (collinear_pair k a b)

theorem affineSpan_ne_top (hV : Module.finrank k V = 2) {s : Set P} (h : Collinear k s) :
    affineSpan k s ≠ ⊤ := by
  intro htop
  have hv : vectorSpan k s = ⊤ := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
  have : Module.finrank k (vectorSpan k s) ≤ 1 := by
    have : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
    exact (collinear_iff_finrank_le_one).1 h
  rw [hv, finrank_top, hV] at this
  omega

theorem affineIndependent_of_linearIndependent {a b c : P}
    (h : LinearIndependent k ![b -ᵥ a, c -ᵥ a]) : AffineIndependent k ![a, b, c] := by
  rw [affineIndependent_iff_linearIndependent_vsub k _ (0 : Fin 3)]
  refine (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))).1 ?_
  convert h using 1
  ext i
  fin_cases i <;> rfl

theorem affineSpan_eq_top (hV : Module.finrank k V = 2) (h₀ : ∀ x, σ₀ (σ₀ x) = x)
    (h₁ : ∀ x, σ₁ (σ₁ x) = x) (hs : σ₁ s₀ = s₀)
    (hb : AffineIndependent k ![s₀, σ₀ s₀, σ₁ (σ₀ s₀)]) :
    affineSpan k (Set.range (vert σ₀ σ₁ s₀)) = ⊤ := by
  have : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  rw [eq_top_iff, ← (hb.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by simp [hV])]
  refine affineSpan_mono k (Set.range_subset_iff.2 fun i => ?_)
  fin_cases i
  · exact ⟨0, vert_zero⟩
  · exact ⟨1, vert_one hs⟩
  · exact ⟨-1, vert_neg_one h₀ h₁⟩

/-- **Page 79, (9).** Under (8) and (b), the side `a₀` is the line `dr(s₀, s₁)`. -/
@[montpellier "78, 79"]
theorem side_eq_line {a₀ : AffineSubspace k P} (hd : IsData σ₀ σ₁ s₀ a₀)
    (hne : s₀ ≠ σ₀ s₀) : a₀ = line[k, s₀, σ₀ s₀] := by
  have h1 : σ₀ s₀ ∈ a₀ := ((stable_of_map_eq hd.invol₀ hd.fix₀) s₀).2 hd.mem
  have hle : line[k, s₀, σ₀ s₀] ≤ a₀ := by
    rw [affineSpan_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hd.mem, h1⟩
  have : FiniteDimensional k a₀.direction := Module.finite_of_finrank_pos (by rw [hd.line]; omega)
  refine (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
    ⟨s₀, left_mem_affineSpan_pair k _ _⟩ hle).symm
  refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
  rw [hd.line, direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.2 hne)]

/-- **Page 79, Lemme.** Given (2), (3) with (8), the following are equivalent: (a) the vertices
`s_n = uⁿ s₀` span the plane `E`; (b) `s₀`, `s₁ = σ₀ s₀`, `s₋₁ = σ₁ s₁` are affinely
independent; (c) `φ_S : n ↦ s_n` and `φ_A : n ↦ a_n` are both non-constant. -/
@[montpellier "78, 79"]
theorem lemma79 (hV : Module.finrank k V = 2) {a₀ : AffineSubspace k P}
    (hd : IsData σ₀ σ₁ s₀ a₀) :
    (affineSpan k (Set.range (vert σ₀ σ₁ s₀)) = ⊤ ↔
      AffineIndependent k ![s₀, σ₀ s₀, σ₁ (σ₀ s₀)]) ∧
    (AffineIndependent k ![s₀, σ₀ s₀, σ₁ (σ₀ s₀)] ↔
      (∃ n, vert σ₀ σ₁ s₀ n ≠ s₀) ∧ ∃ n, side σ₀ σ₁ a₀ n ≠ a₀) := by
  have ab : AffineIndependent k ![s₀, σ₀ s₀, σ₁ (σ₀ s₀)] →
      affineSpan k (Set.range (vert σ₀ σ₁ s₀)) = ⊤ :=
    affineSpan_eq_top hV hd.invol₀ hd.invol₁ hd.fix₁
  have hcol : ¬ AffineIndependent k ![s₀, σ₀ s₀, σ₁ (σ₀ s₀)] →
      ∀ n, vert σ₀ σ₁ s₀ n ∈ line[k, s₀, σ₀ s₀] := fun h => by
    rw [affineIndependent_iff_not_collinear_set, not_not] at h
    exact vert_mem_line hd.invol₀ hd.invol₁ hd.fix₁ (mem_line_of_collinear hd.fix₁ h)
  refine ⟨⟨fun htop => ?_, ab⟩, ⟨fun hb => ⟨?_, ?_⟩, fun ⟨hS, hA⟩ => ?_⟩⟩
  · by_contra hb
    refine affineSpan_ne_top hV (collinear_of_subset_line (a := s₀) (b := σ₀ s₀) ?_) htop
    rintro _ ⟨n, rfl⟩
    exact hcol hb n
  · by_contra! hS
    refine affineSpan_ne_top hV (s := Set.range (vert σ₀ σ₁ s₀)) ?_ (ab hb)
    refine (collinear_singleton k s₀).subset ?_
    rintro _ ⟨n, rfl⟩
    exact hS n
  · by_contra! hA
    have hle : affineSpan k (Set.range (vert σ₀ σ₁ s₀)) ≤ a₀ := by
      rw [affineSpan_le]
      rintro _ ⟨n, rfl⟩
      exact hA n ▸ mem_side hd.mem n
    have := hd.line
    rw [eq_top_iff.2 ((ab hb).symm.le.trans hle), AffineSubspace.direction_top, finrank_top,
      hV] at this
    omega
  · by_contra hb
    by_cases hne : s₀ = σ₀ s₀
    · obtain ⟨n, hn⟩ := hS
      have := hcol hb n
      rw [← hne, Set.pair_eq_singleton, AffineSubspace.mem_affineSpan_singleton] at this
      exact hn this
    · obtain ⟨n, hn⟩ := hA
      obtain ⟨t₀, t₁⟩ := stable_line hd.invol₀ hd.invol₁ hd.fix₁ (by
        rw [affineIndependent_iff_not_collinear_set, not_not] at hb
        exact mem_line_of_collinear hd.fix₁ hb)
      rw [side, side_eq_line hd hne, ((t₀.mul t₁).zpow n).map_eq] at hn
      exact hn rfl

/-- **Page 80, (13).** The sides are `a_n = dr(s_n, s_{n+1})`. -/
@[montpellier "78, 80"]
theorem side_eq {a₀ : AffineSubspace k P} (hd : IsData σ₀ σ₁ s₀ a₀) (hne : s₀ ≠ σ₀ s₀)
    (n : ℤ) : side σ₀ σ₁ a₀ n = line[k, vert σ₀ σ₁ s₀ n, vert σ₀ σ₁ s₀ (n + 1)] := by
  rw [side, side_eq_line hd hne, AffineSubspace.map_span, Set.image_pair, vert_add_one n hd.fix₁]
  rfl

/-- **Page 80, Proposition.** The regular realisations of `Π_∞` in the plane `E`, i.e. the data
(2), (3) with (8) and the equivalent conditions of the Lemme (p. 79), correspond 1-1 to the
triples `(σ₀, σ₁, s₀)` of `IsRealisation`: a triple determines the side `a₀ = dr(s₀, s₁)`, (9). -/
@[montpellier "78, 80"]
theorem prop80 (hV : Module.finrank k V = 2) :
    IsRealisation σ₀ σ₁ s₀ ↔
      ∃! a₀ : AffineSubspace k P, IsData σ₀ σ₁ s₀ a₀ ∧
        affineSpan k (Set.range (vert σ₀ σ₁ s₀)) = ⊤ := by
  constructor
  · intro h
    have hb := affineIndependent_of_linearIndependent h.frame
    have hne : s₀ ≠ σ₀ s₀ := fun e => by
      have := hb.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
      exact this e
    have hd : IsData σ₀ σ₁ s₀ line[k, s₀, σ₀ s₀] :=
      { invol₀ := h.invol₀
        invol₁ := h.invol₁
        mem := left_mem_affineSpan_pair k _ _
        line := by
          rw [direction_affineSpan, vectorSpan_pair,
            finrank_span_singleton (vsub_ne_zero.2 hne)]
        fix₁ := h.fix
        fix₀ := (stable_pair h.invol₀ (right_mem_affineSpan_pair k _ _)
          (by rw [h.invol₀]; exact left_mem_affineSpan_pair k _ _)).map_eq }
    refine ⟨_, ⟨hd, (lemma79 hV hd).1.2 hb⟩, fun a₀ ha => side_eq_line ha.1 hne⟩
  · rintro ⟨a₀, ⟨hd, hspan⟩, -⟩
    exact ⟨hV, hd.invol₀, hd.invol₁, hd.fix₁,
      linearIndependent_of_affineIndependent ((lemma79 hV hd).1.1 hspan)⟩

end Lemma

/-! ## Prop 5 (pp. 29–30): realisations of `Π₀(∞)` pinned at a vertex -/

section Prop5

variable {k : Type*} {V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- The map `S(Π_∞) = G1/⟨σ₁⟩ → E`, `g ↦ g s₀`, for `σ₁ s₀ = s₀`. -/
noncomputable def vertexMap (φ : G1 →* P ≃ᵃ[k] P) (s₀ : P) (h : φ σ s₀ = s₀) :
    G1 ⧸ Subgroup.zpowers σ → P :=
  Classical.choose ((vertex_passes_iff φ s₀).2 h)

theorem vertexMap_mk (φ : G1 →* P ≃ᵃ[k] P) (s₀ : P) (h : φ σ s₀ = s₀) (g : G1) :
    vertexMap φ s₀ h g = φ g s₀ :=
  Classical.choose_spec ((vertex_passes_iff φ s₀).2 h) g

theorem aff_mul_apply (g h : P ≃ᵃ[k] P) (x : P) : (g * h) x = g (h x) := by
  rw [AffineEquiv.coe_mul]; rfl

theorem mk_σ : ((σ : G1) : G1 ⧸ Subgroup.zpowers σ) = ((1 : G1) : G1 ⧸ Subgroup.zpowers σ) :=
  QuotientGroup.eq.2 (by rw [mul_one]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers σ))

theorem equivariant_mk {φ : G1 →* P ≃ᵃ[k] P} {f : G1 ⧸ Subgroup.zpowers σ → P}
    (hf : ∀ (g : G1) x, f (g • x) = φ g (f x)) (g : G1) : f g = φ g (f (1 : G1)) := by
  rw [← hf, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

/-- **Page 29, (18) b) ⟺ (21).** For `φ_Γ` given, a `Γ`-equivariant map `φ_S` from the vertices
`S = G1/⟨σ⟩` of `Π_∞` (`σ` the reflection fixing the vertex `i₀ = 1`) to `E` is the same as a
point `s₀ = φ_S(i₀)` with `σ_E s₀ = s₀`. -/
@[montpellier "78, 29"]
noncomputable def equivariantEquiv (φ : G1 →* P ≃ᵃ[k] P) :
    {f : G1 ⧸ Subgroup.zpowers σ → P // ∀ (g : G1) x, f (g • x) = φ g (f x)} ≃
      {s₀ : P // φ σ s₀ = s₀} where
  toFun f := ⟨f.val (1 : G1), by
    rw [← equivariant_mk f.prop, mk_σ]⟩
  invFun s := ⟨vertexMap φ s.val s.prop, fun g x => by
    induction x using QuotientGroup.induction_on with
    | H h => rw [MulAction.Quotient.smul_mk, vertexMap_mk, vertexMap_mk, smul_eq_mul, map_mul,
        AffineEquiv.coe_mul, Function.comp_apply]⟩
  left_inv f := Subtype.ext (funext fun x => by
    induction x using QuotientGroup.induction_on with
    | H g =>
      change vertexMap φ (f.val (1 : G1)) (by rw [← equivariant_mk f.prop, mk_σ]) g = f.val g
      rw [vertexMap_mk]
      exact (equivariant_mk f.prop g).symm)
  right_inv s := Subtype.ext ((vertexMap_mk φ s.val s.prop 1).trans (by rw [map_one]; rfl))

/-- Every `φ_Γ(g)` preserves the line `dr(s₀, s₁)` when it contains `s₂ = u² s₀`. -/
theorem stable_all {φ : G1 →* P ≃ᵃ[k] P} {s₀ : P} (hs : φ σ s₀ = s₀)
    (h2 : ((φ σ₀ * φ σ) ^ 2) s₀ ∈ line[k, s₀, φ σ₀ s₀]) (g : G1) :
    Stable (φ g) line[k, s₀, φ σ₀ s₀] := by
  have h₀ : ∀ x, φ σ₀ (φ σ₀ x) = x := fun x => by
    rw [← aff_mul_apply, map_σ₀_mul_self]; rfl
  have h₁ : ∀ x, φ σ (φ σ x) = x := fun x => by
    rw [← aff_mul_apply, map_σ_mul_self]; rfl
  have t₀ : Stable (φ σ₀) line[k, s₀, φ σ₀ s₀] := stable_pair h₀
    (right_mem_affineSpan_pair k _ _) (by rw [h₀]; exact left_mem_affineSpan_pair k _ _)
  have hm : φ σ (φ σ₀ s₀) ∈ line[k, s₀, φ σ₀ s₀] := by
    have := (t₀ _).2 h2
    rwa [pow_two, aff_mul_apply, aff_mul_apply, aff_mul_apply, hs,
      h₀] at this
  obtain ⟨-, t₁⟩ := stable_line h₀ h₁ hs hm
  have e : φ g = liftD (φ σ) (φ σ₀) (map_σ_mul_self φ) (map_σ₀_mul_self φ) g :=
    DFunLike.congr_fun (hom_eq_liftD φ) g
  rw [e]
  rcases G1_cases g with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (t₁.mul t₀).zpow i
  · exact t₁.mul ((t₁.mul t₀).zpow i)

/-- **Pages 29–30, Prop 5**, the passage (19) ⟺ (22). For a realisation `(φ_Γ, φ_S)` of
`Π₀(∞)` (an equivariant `φ_S`) and `s₀ = φ_S(i₀)`: `σ_E s₀ = s₀` (2°), and `S_E` is not contained
in a line (19) iff `s₀`, `s₁ = u_E s₀`, `s₂ = u_E² s₀` are not aligned (3°), where
`u_E = σ'_E σ_E`, `σ_E = φ_Γ(σ)`, `σ'_E = φ_Γ(σ₀)`. With `homEquiv` (`φ_Γ` is the pair
`(σ_E, σ'_E)` of involutions, 1°) and `equivariantEquiv` (`φ_S` is `s₀`), the realisations
correspond to the triples `(σ_E, σ'_E, s₀)`. -/
@[montpellier "78, 30"]
theorem prop5 {φ : G1 →* P ≃ᵃ[k] P} {f : G1 ⧸ Subgroup.zpowers σ → P}
    (hf : ∀ (g : G1) x, f (g • x) = φ g (f x)) {s₀ : P} (h1 : f (1 : G1) = s₀) :
    φ σ s₀ = s₀ ∧ (¬ Collinear k (Set.range f) ↔
      ¬ Collinear k {s₀, (φ σ₀ * φ σ) s₀, ((φ σ₀ * φ σ) ^ 2) s₀}) := by
  have hs : φ σ s₀ = s₀ := by
    rw [← h1, ← equivariant_mk hf, mk_σ]
  have hfg : ∀ g : G1, f g = φ g s₀ := fun g => by rw [equivariant_mk hf, h1]
  refine ⟨hs, not_congr ⟨fun h => h.subset ?_, fun h => ?_⟩⟩
  · rintro _ (rfl | rfl | rfl)
    · exact ⟨(1 : G1), by rw [hfg, map_one]; rfl⟩
    · exact ⟨(σ₀ * σ : G1), by rw [hfg, map_mul]⟩
    · exact ⟨((σ₀ * σ) ^ 2 : G1), by rw [hfg, map_pow, map_mul]⟩
  · have hu : (φ σ₀ * φ σ) s₀ = φ σ₀ s₀ := by rw [aff_mul_apply, hs]
    have h2 : ((φ σ₀ * φ σ) ^ 2) s₀ ∈ line[k, s₀, φ σ₀ s₀] := by
      by_cases hne : s₀ = φ σ₀ s₀
      · have : (φ σ₀ * φ σ) s₀ = s₀ := by rw [hu, ← hne]
        rw [pow_two, aff_mul_apply, this, this]
        exact left_mem_affineSpan_pair k _ _
      · rw [hu] at h
        exact h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
    refine collinear_of_subset_line (a := s₀) (b := φ σ₀ s₀) ?_
    rintro _ ⟨x, rfl⟩
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [hfg]
      exact (stable_all hs h2 g s₀).2 (left_mem_affineSpan_pair k _ _)

end Prop5

/-! ## The programme of pp. 74–76 -/

section Programme

/-- **Page 75.** If `n ∣ m`, `Π_n` is a quotient of `Π_m` (`m = 0` for `Π_∞`): the map
`D_∞/⟨uᵐ⟩ → D_∞/⟨uⁿ⟩`. -/
def piMap {m n : ℕ} (h : n ∣ m) : Pi m → Pi n :=
  Subgroup.quotientMapOfLE
    (Subgroup.zpowers_le.2 (mem_zpowers_ρ.2 (Int.natCast_dvd_natCast.2 h)))

/-- **Page 75.** `Π_m → Π_n` is a surjective morphism of `D_∞`-sets. -/
@[montpellier "78, 75"]
theorem piMap_quotient {m n : ℕ} (h : n ∣ m) :
    Function.Surjective (piMap h) ∧ ∀ (g : G1) (x : Pi m), piMap h (g • x) = g • piMap h x := by
  refine ⟨fun y => ?_, fun g x => ?_⟩
  · induction y using QuotientGroup.induction_on with
    | H g => exact ⟨g, rfl⟩
  · induction x using QuotientGroup.induction_on with
    | H a => rfl

variable {k : Type*} {V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  {σ₀ σ₁ : P ≃ᵃ[k] P} {s₀ : P}

/-- **Page 75, step b).** A realisation of `Π_∞` factors through `Π_n` (its vertices are
`n`-periodic) iff `uⁿ = 1`. -/
@[montpellier "78, 75"]
theorem vert_periodic_iff (h : IsRealisation σ₀ σ₁ s₀) (n : ℤ) :
    (∀ j, vert σ₀ σ₁ s₀ (j + n) = vert σ₀ σ₁ s₀ j) ↔ (σ₀ * σ₁) ^ n = 1 := by
  refine ⟨fun hp => (h.zpow_eq_one_iff n).2 ?_, fun hn j => ?_⟩
  · have := hp 0
    rwa [zero_add, vert_zero] at this
  · rw [vert, vert, zpow_add, aff_mul_apply, hn]
    rfl

end Programme

/-! ## The commutants of Prop 3 (pp. 18–19) -/

section Commutant

open Folder78Polygons

variable {k : Type*} [Field k]

/-- In the coordinates of type `(α, 0)`, the affinities commuting with `σ₀` and `σ₁` are the
`q ↦ a q + (c, c)` with `a − 1 = (α − 2) c`. -/
theorem commute_coords_iff (α : k) (f : (k × k) ≃ᵃ[k] (k × k)) :
    ((∀ q, f (σ0 α 0 q) = σ0 α 0 (f q)) ∧ ∀ q, f (σ1 q) = σ1 (f q)) ↔
      ∃ a c : k, a - 1 = (α - 2) * c ∧ ∀ q, f q = (a * q.1 + c, a * q.2 + c) := by
  constructor
  · rintro ⟨h0, h1⟩
    have e1 := congrArg Prod.fst (h1 (0, 0))
    change (f (0, 0)).1 = (f (0, 0)).2 at e1
    have e2 : f (0, 1) = ((f (1, 0)).2, (f (1, 0)).1) := h1 (1, 0)
    have e3 := h0 (0, 0)
    rw [show σ0 α 0 ((0 : k), (0 : k)) = (1, 0) by simp [σ0]] at e3
    refine ⟨(f (1, 0)).1 - (f (0, 0)).1, (f (0, 0)).1, ?_, fun q => ?_⟩
    · rw [e3]
      simp only [σ0]
      linear_combination (-α) * e1
    · have hq := affine_apply f.toAffineMap q
      simp only [AffineEquiv.coe_toAffineMap] at hq
      rw [hq, e2, e3]
      ext
      · simp only [σ0, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        linear_combination (-q.2) * e1
      · simp only [σ0, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        linear_combination (q.2 - 1) * e1
  · rintro ⟨a, c, hac, hf⟩
    refine ⟨fun q => ?_, fun q => ?_⟩
    · rw [hf, hf]
      simp only [σ0, Prod.mk.injEq]
      constructor
      · linear_combination hac
      · ring
    · rw [hf, hf]
      rfl

variable {V P : Type*} [AddCommGroup V] [Module k V] [AddTorsor V P]

theorem lin_vsub (e : P ≃ᵃ[k] k × k) (p₁ p₂ : P) : e.linear (p₁ -ᵥ p₂) = e p₁ - e p₂ := by
  have := e.map_vadd p₂ (p₁ -ᵥ p₂)
  rw [vsub_vadd] at this
  rw [this, vadd_eq_add, add_sub_cancel_right]

/-- `f` commutes with `σ₀` and `σ₁`: an element of the commutant `𝔊` of `Γ = ⟨σ₀, σ₁⟩`. -/
def Commutes (f σ₀ σ₁ : P ≃ᵃ[k] P) : Prop :=
  (∀ x, f (σ₀ x) = σ₀ (f x)) ∧ ∀ x, f (σ₁ x) = σ₁ (f x)

theorem conj_commute (e : P ≃ᵃ[k] k × k) {σ : P ≃ᵃ[k] P} {τ : k × k → k × k}
    (hσ : ∀ x, e (σ x) = τ (e x)) (f : P ≃ᵃ[k] P) :
    (∀ x, f (σ x) = σ (f x)) ↔ ∀ q, ((e.symm.trans f).trans e) (τ q) =
      τ (((e.symm.trans f).trans e) q) := by
  have hs : ∀ q, e.symm (τ q) = σ (e.symm q) := fun q => by
    rw [e.symm_apply_eq, hσ, e.apply_symm_apply]
  simp only [AffineEquiv.trans_apply]
  constructor
  · intro h q
    rw [hs, h, hσ]
  · intro h x
    apply e.injective
    have := h (e x)
    rwa [hs, e.symm_apply_apply, ← hσ] at this

variable {σ₀ σ₁ : P ≃ᵃ[k] P} {s₀ : P} {α : k} {e : P ≃ᵃ[k] k × k}

theorem commutes_iff (h0 : ∀ x, e (σ₀ x) = σ0 α 0 (e x)) (h1 : ∀ x, e (σ₁ x) = σ1 (e x))
    (f : P ≃ᵃ[k] P) : Commutes f σ₀ σ₁ ↔
      ∃ a c : k, a - 1 = (α - 2) * c ∧ ∀ x, e (f x) = (a * (e x).1 + c, a * (e x).2 + c) := by
  rw [Commutes, conj_commute e h0, conj_commute e h1, commute_coords_iff]
  refine exists_congr fun a => exists_congr fun c => and_congr_right fun _ => ⟨fun h x => ?_,
    fun h q => ?_⟩
  · have := h (e x)
    rwa [AffineEquiv.trans_apply, AffineEquiv.trans_apply, e.symm_apply_apply] at this
  · rw [AffineEquiv.trans_apply, AffineEquiv.trans_apply, h, e.apply_symm_apply]

theorem ne_zero_of_commutes {a c : k} {f : P ≃ᵃ[k] P}
    (hf : ∀ x, e (f x) = (a * (e x).1 + c, a * (e x).2 + c)) : a ≠ 0 := by
  rintro rfl
  have h1 := hf (e.symm (1, 0))
  have h0 := hf (e.symm (0, 0))
  simp only [zero_mul, zero_add] at h1 h0
  have := e.symm.injective (f.injective (e.injective (h1.trans h0.symm)))
  exact one_ne_zero (congrArg Prod.fst this)

/-- **Pages 18–19, Prop 3, 1°).** For a unimodular realisation (coordinates of type `(α, 0)`)
whose reflection lines meet (`α ≠ 2`, p. 87): their common point `c` is the only point fixed by
`σ₀` and `σ₁`, and the commutant `𝔊` of `Γ` is the group `k*` of homotheties of centre `c`. -/
@[montpellier "78, 18"]
theorem prop3_centre (he : HasCoords σ₀ σ₁ s₀ α 0) (hα : α ≠ 2) :
    ∃ c : P, (∀ x, σ₀ x = x ∧ σ₁ x = x ↔ x = c) ∧ ∀ f : P ≃ᵃ[k] P,
      Commutes f σ₀ σ₁ ↔ ∃ r : k, r ≠ 0 ∧ ∀ x, f x = AffineMap.homothety c r x := by
  obtain ⟨e, -, h0, h1⟩ := he
  have h2 : (2 : k) - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
  set z := ((2 : k) - α)⁻¹
  have hz : (2 - α) * z = 1 := mul_inv_cancel₀ h2
  have hc : e (e.symm (z, z)) = (z, z) := e.apply_symm_apply _
  have hom : ∀ r x, e (AffineMap.homothety (e.symm (z, z)) r x) =
      (r * (e x).1 + (1 - r) * z, r * (e x).2 + (1 - r) * z) := fun r x => by
    rw [AffineMap.homothety_apply, e.map_vadd, map_smul, lin_vsub, hc, vadd_eq_add]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] <;> ring
  refine ⟨e.symm (z, z), fun x => ?_, fun f => ?_⟩
  · rw [← e.injective.eq_iff, h0, ← e.injective.eq_iff, h1, ← e.injective.eq_iff (b := e.symm _),
      hc, fixed_σ0_σ1_iff_fixed_u, fixed_u_iff, Prod.ext_iff]
    constructor
    · rintro ⟨h12, h1⟩
      have : (e x).1 = z := by
        rw [← one_mul (e x).1, ← hz, mul_comm (2 - α), mul_assoc, h1, mul_one]
      exact ⟨this, h12 ▸ this⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans h2.symm, by rw [h1, hz]⟩
  · rw [commutes_iff h0 h1]
    constructor
    · rintro ⟨a, c, hac, hf⟩
      refine ⟨a, ne_zero_of_commutes hf, fun x => e.injective ?_⟩
      rw [hf, hom]
      have : c = (1 - a) * z := by linear_combination z * hac - c * hz
      rw [this]
    · rintro ⟨r, -, hf⟩
      refine ⟨r, (1 - r) * z, by linear_combination (1 - r) * hz, fun x => ?_⟩
      rw [hf, hom]

theorem lin_σ1 (h1 : ∀ x, e (σ₁ x) = σ1 (e x)) (v : V) :
    e.linear (σ₁.linear v) = σ1 (e.linear v) := by
  obtain ⟨p⟩ : Nonempty P := inferInstance
  have h := h1 (v +ᵥ p)
  rw [σ₁.map_vadd, e.map_vadd, e.map_vadd, h1, vadd_eq_add, vadd_eq_add] at h
  have : σ1 (e.linear v + e p) = σ1 (e.linear v) + σ1 (e p) := rfl
  rw [this] at h
  exact add_right_cancel h

/-- **Pages 18–19, Prop 3, 2°).** For a unimodular realisation whose reflection lines are
parallel (`α = 2`): the commutant `𝔊` is the group `T ≅ k` of translations by the vectors of the
common direction, the vectors fixed by the linear part of `σ₁`. -/
@[montpellier "78, 19"]
theorem prop3_parallel (he : HasCoords σ₀ σ₁ s₀ α 0) (hα : α = 2) (f : P ≃ᵃ[k] P) :
    Commutes f σ₀ σ₁ ↔ ∃ v : V, σ₁.linear v = v ∧ ∀ x, f x = v +ᵥ x := by
  obtain ⟨e, -, h0, h1⟩ := he
  rw [commutes_iff h0 h1]
  constructor
  · rintro ⟨a, c, hac, hf⟩
    rw [hα, sub_self, zero_mul, sub_eq_zero] at hac
    subst hac
    refine ⟨e.linear.symm (c, c), e.linear.injective ?_, fun x => e.injective ?_⟩
    · rw [lin_σ1 h1, LinearEquiv.apply_symm_apply]
      rfl
    · rw [hf, e.map_vadd, LinearEquiv.apply_symm_apply, vadd_eq_add]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, one_mul] <;> ring
  · rintro ⟨v, hv, hf⟩
    have hw : σ1 (e.linear v) = e.linear v := by rw [← lin_σ1 h1, hv]
    refine ⟨1, (e.linear v).1, by rw [hα]; ring, fun x => ?_⟩
    rw [hf, e.map_vadd, vadd_eq_add]
    have h2 : (e.linear v).2 = (e.linear v).1 := congrArg Prod.fst hw
    ext
    · simp only [Prod.fst_add, one_mul]; ring
    · simp only [Prod.snd_add, one_mul, h2]; ring

/-- **Pages 17–19, Prop 3, the torsor.** For a unimodular realisation, `𝔊` acts simply
transitively on `D*_σ = D_σ − D_σ'`, the points of the line `D_σ` fixed by `σ = σ₁` that are not
fixed by `σ' = σ₀` (`D_σ` minus the centre if the lines meet, all of `D_σ` if parallel). -/
@[montpellier "78, 19"]
theorem prop3_torsor (he : HasCoords σ₀ σ₁ s₀ α 0) {x y : P} (hx : σ₁ x = x) (hy : σ₁ y = y)
    (hx' : σ₀ x ≠ x) (hy' : σ₀ y ≠ y) : ∃! f : P ≃ᵃ[k] P, Commutes f σ₀ σ₁ ∧ f x = y := by
  obtain ⟨e, -, h0, h1⟩ := he
  have fx : (e x).2 = (e x).1 := by
    have := congrArg Prod.fst (h1 x); rw [hx] at this; exact this.symm
  have fy : (e y).2 = (e y).1 := by
    have := congrArg Prod.fst (h1 y); rw [hy] at this; exact this.symm
  set t := (e x).1
  set t' := (e y).1
  have nx : 1 + (α - 2) * t ≠ 0 := fun h => hx' (e.injective (by
    rw [h0]; ext
    · simp only [σ0]; rw [fx]; linear_combination h
    · simp only [σ0]; ring))
  have ny : 1 + (α - 2) * t' ≠ 0 := fun h => hy' (e.injective (by
    rw [h0]; ext
    · simp only [σ0]; rw [fy]; linear_combination h
    · simp only [σ0]; ring))
  have key : ∀ {a c : k} {f : P ≃ᵃ[k] P}, a - 1 = (α - 2) * c →
      (∀ z, e (f z) = (a * (e z).1 + c, a * (e z).2 + c)) → f x = y →
      a = (1 + (α - 2) * t') / (1 + (α - 2) * t) ∧ c = t' - a * t := fun {a c f} hac hf hfx => by
    have := congrArg Prod.fst (hf x)
    rw [hfx] at this
    have hc : c = t' - a * t := by
      have h' : t' = a * t + c := this
      rw [h']; ring
    refine ⟨?_, hc⟩
    rw [eq_div_iff nx]
    rw [hc] at hac
    linear_combination hac
  set a := (1 + (α - 2) * t') / (1 + (α - 2) * t)
  have ha : a ≠ 0 := div_ne_zero ny nx
  let g : (k × k) ≃ᵃ[k] (k × k) := (AffineEquiv.homothetyUnitsMulHom (0 : k × k)
    (Units.mk0 a ha)).trans (AffineEquiv.constVAdd k (k × k) (t' - a * t, t' - a * t))
  have hg : ∀ q, g q = (a * q.1 + (t' - a * t), a * q.2 + (t' - a * t)) := fun q => by
    simp only [g, AffineEquiv.trans_apply, AffineEquiv.coe_homothetyUnitsMulHom_apply,
      Units.val_mk0, AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add,
      AffineEquiv.constVAdd_apply]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      add_zero] <;> ring
  have hf : ∀ z, e (((e.trans g).trans e.symm) z) =
      (a * (e z).1 + (t' - a * t), a * (e z).2 + (t' - a * t)) := fun z => by
    rw [AffineEquiv.trans_apply, AffineEquiv.apply_symm_apply, AffineEquiv.trans_apply, hg]
  have hac : a - 1 = (α - 2) * (t' - a * t) := by
    have : a * (1 + (α - 2) * t) = 1 + (α - 2) * t' := div_mul_cancel₀ _ nx
    linear_combination this
  refine ⟨(e.trans g).trans e.symm, ⟨(commutes_iff h0 h1 _).2 ⟨a, _, hac, hf⟩, e.injective ?_⟩,
    fun f' ⟨hc', hx'⟩ => ?_⟩
  · rw [hf, Prod.ext_iff]
    exact ⟨by ring, by rw [fx, fy]; ring⟩
  · obtain ⟨a', c', hac', hf'⟩ := (commutes_iff h0 h1 f').1 hc'
    obtain ⟨rfl, rfl⟩ := key hac' hf' hx'
    exact AffineEquiv.ext fun z => e.injective (by rw [hf, hf'])

end Commutant

/-! ## Reflections (pp. 2–3, 16) -/

section Reflection

open Folder78Polygons

variable {k : Type*} [Field k] {V P : Type*} [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- **Pages 3 and 16.** `f` is a reflection: its fixed points `E^f` form a line `p + k v`. -/
def IsReflection (f : P ≃ᵃ[k] P) : Prop :=
  ∃ (p : P) (v : V), v ≠ 0 ∧ ∀ x, f x = x ↔ ∃ t : k, x = t • v +ᵥ p

theorem isReflection_iff (e : P ≃ᵃ[k] k × k) {f : P ≃ᵃ[k] P} {τ : k × k → k × k}
    (hf : ∀ x, e (f x) = τ (e x)) :
    IsReflection f ↔ ∃ (p w : k × k), w ≠ 0 ∧ ∀ q, τ q = q ↔ ∃ t : k, q = t • w + p := by
  have fix : ∀ q, τ q = q ↔ f (e.symm q) = e.symm q := fun q => by
    rw [← e.injective.eq_iff, hf, e.apply_symm_apply]
  constructor
  · rintro ⟨p, v, hv, h⟩
    refine ⟨e p, e.linear v, fun h0 => hv (e.linear.injective (h0.trans (map_zero _).symm)),
      fun q => ?_⟩
    rw [fix, h]
    refine exists_congr fun t => ?_
    rw [e.symm_apply_eq, e.map_vadd, map_smul, vadd_eq_add]
  · rintro ⟨p, w, hw, h⟩
    refine ⟨e.symm p, e.linear.symm w, fun h0 => hw (e.linear.symm.injective
      (h0.trans (map_zero _).symm)), fun x => ?_⟩
    have := fix (e x)
    rw [e.symm_apply_apply] at this
    rw [← this, h]
    refine exists_congr fun t => ?_
    rw [← e.injective.eq_iff, e.map_vadd, map_smul, LinearEquiv.apply_symm_apply,
      e.apply_symm_apply, vadd_eq_add]

theorem two_eq_zero_iff : (2 : k) = 0 ↔ ringChar k = 2 := by
  have := ringChar.spec k 2
  rw [Nat.cast_ofNat] at this
  rw [this, Nat.dvd_prime Nat.prime_two]
  exact or_iff_right (CharP.ringChar_ne_one)

/-- In the coordinates (21), `σ₁` is the reflection in the diagonal. -/
theorem isReflection_σ1 : ∃ (p w : k × k), w ≠ 0 ∧ ∀ q, σ1 q = q ↔ ∃ t : k, q = t • w + p := by
  refine ⟨0, (1, 1), fun h => one_ne_zero (congrArg Prod.fst h), fun q => ?_⟩
  rw [fixed_σ1_iff]
  constructor
  · intro h
    exact ⟨q.1, by ext <;> simp [h]⟩
  · rintro ⟨t, rfl⟩
    simp

/-- In the coordinates (18) with (22), `σ₀` is a reflection iff `β = 0` and not
(`p = 2` and `α = 0`). -/
theorem isReflection_σ0 {α β : k} (h22 : α * β = 0 ∧ β * (β + 2) = 0) :
    (∃ (p w : k × k), w ≠ 0 ∧ ∀ q, σ0 α β q = q ↔ ∃ t : k, q = t • w + p) ↔
      β = 0 ∧ ¬ (ringChar k = 2 ∧ α = 0) := by
  rw [← two_eq_zero_iff]
  constructor
  · rintro ⟨p, w, hw, h⟩
    have hp : σ0 α β p = p := (h p).2 ⟨0, by rw [zero_smul, zero_add]⟩
    have hwp : σ0 α β (w + p) = w + p := (h _).2 ⟨1, by rw [one_smul]⟩
    by_cases hβ : β = 0
    · refine ⟨hβ, fun ⟨h2, hα⟩ => ?_⟩
      subst hβ hα
      have := congrArg Prod.fst hp
      simp only [σ0, zero_mul, add_zero] at this
      have h1 : (1 : k) = 0 := by linear_combination this + p.1 * h2
      exact one_ne_zero h1
    · have hb : β + 2 = 0 := (mul_eq_zero.1 h22.2).resolve_left hβ
      have hα : α = 0 := (mul_eq_zero.1 h22.1).resolve_right hβ
      have h2 : (2 : k) ≠ 0 := fun h => hβ (by linear_combination hb - h)
      have pin : ∀ q, σ0 α β q = q → q = (2⁻¹, 0) := fun q hq => by
        have e1 := congrArg Prod.fst hq
        have e2 := congrArg Prod.snd hq
        simp only [σ0, hα, zero_mul, add_zero] at e1 e2
        have hq2 : β * q.2 = 0 := by linear_combination e2
        ext
        · exact eq_inv_of_mul_eq_one_left (by linear_combination -e1)
        · exact (mul_eq_zero.1 hq2).resolve_left hβ
      have := (pin _ hwp).trans (pin _ hp).symm
      exact absurd (add_eq_right.1 this) hw
  · rintro ⟨rfl, hα⟩
    by_cases h2 : (2 : k) = 0
    · have hα' : α ≠ 0 := fun h => hα ⟨h2, h⟩
      refine ⟨(0, -α⁻¹), (1, 0), fun h => one_ne_zero (congrArg Prod.fst h), fun q => ?_⟩
      rw [fixed_σ0_iff]
      constructor
      · intro h
        refine ⟨q.1, ?_⟩
        ext
        · simp
        · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
          rw [eq_neg_iff_add_eq_zero, ← mul_right_inj' hα', mul_add, mul_inv_cancel₀ hα',
            mul_zero]
          linear_combination -h + q.1 * h2
      · rintro ⟨t, rfl⟩
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, add_zero, Prod.snd_add,
          Prod.smul_snd, mul_zero, zero_add, mul_neg, mul_inv_cancel₀ hα']
        linear_combination t * h2
    · refine ⟨(2⁻¹, 0), (α, 2), fun h => h2 (congrArg Prod.snd h), fun q => ?_⟩
      rw [fixed_σ0_iff]
      constructor
      · intro h
        refine ⟨2⁻¹ * q.2, ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp
          linear_combination h
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_zero]
          field_simp
      · rintro ⟨t, rfl⟩
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd,
          add_zero]
        field_simp
        ring

variable {σ₀ σ₁ : P ≃ᵃ[k] P} {s₀ : P}

/-- **Pages 3 and 16–17.** In a realisation with coordinates of type `(α, β)` satisfying (22),
`σ₁` (the symmetry in a vertex) is always a reflection, and `σ₀` (the symmetry in a side) is a
reflection iff `β = 0`, except in characteristic `2` with `α = 0`. -/
@[montpellier "78, 3"]
theorem isReflection_of_coords {α β : k} (h22 : α * β = 0 ∧ β * (β + 2) = 0)
    (he : HasCoords σ₀ σ₁ s₀ α β) :
    IsReflection σ₁ ∧ (IsReflection σ₀ ↔ β = 0 ∧ ¬ (ringChar k = 2 ∧ α = 0)) := by
  obtain ⟨e, -, h0, h1⟩ := he
  exact ⟨(isReflection_iff e h1).2 isReflection_σ1,
    (isReflection_iff e h0).trans (isReflection_σ0 h22)⟩

/-- **Page 86, the exception of p. 3.** In characteristic `2` with `α = 0` (the square), the
symmetry `σ₀` in a side is the translation by `s₁ − s₀`; it has no fixed point. -/
@[montpellier "78, 86"]
theorem σ₀_translation {β : k} (h22 : β * (β + 2) = 0) (he : HasCoords σ₀ σ₁ s₀ 0 β)
    (h2 : ringChar k = 2) : (∀ x, σ₀ x = (σ₀ s₀ -ᵥ s₀) +ᵥ x) ∧ ∀ x, σ₀ x ≠ x := by
  obtain ⟨e, hs, h0, -⟩ := he
  have h2' : (2 : k) = 0 := two_eq_zero_iff.2 h2
  have hβ : β = 0 := by
    have : β * β = 0 := by linear_combination h22 - β * h2'
    exact mul_self_eq_zero.1 this
  subst hβ
  have ht : ∀ x, σ₀ x = (σ₀ s₀ -ᵥ s₀) +ᵥ x := fun x => e.injective (by
    rw [e.map_vadd, lin_vsub, h0, h0, hs, vadd_eq_add]
    ext
    · simp only [σ0, Prod.fst_add, Prod.fst_sub]
      linear_combination (-(e x).1) * h2'
    · simp only [σ0, Prod.snd_add, Prod.snd_sub]
      ring)
  refine ⟨ht, fun x hx => ?_⟩
  have := congrArg Prod.fst (congrArg e hx)
  rw [h0] at this
  simp only [σ0, zero_mul, add_zero] at this
  exact one_ne_zero (by linear_combination this + (e x).1 * h2')

end Reflection

/-! ## Regular polygons (pp. 2–3) -/

section Polygon

open Equiv Folder78Flags

variable {k : Type*} [Field k] {V P : Type*} [AddCommGroup V] [Module k V] [AddTorsor V P]
  {S : Type*} {φ : S → P} {u : Perm S}

/-- **Pages 2–3**, the notion of reflection for an arbitrary finite regular polygon. At a vertex
`s`, let `σ₁` and `σ₀` be the affinities extending the symmetries in `s` and in the side
`{s, u s}` (`σ₀ σ₁` extends `u`), of type `(α, β)` (p. 83). Then the polygon is unimodular iff
`β = 0`; `σ₁ = σ_s` is a reflection; and `σ₀ = σ_a` is a reflection iff the polygon is
unimodular, except in characteristic `2` with `α = 0`, where `σ₀` is a translation
(`σ₀_translation`). For a unimodular polygon, `HasCoords σ₀ σ₁ (φ s) α 0` is the hypothesis of
`prop3_centre`, `prop3_parallel` and `prop3_torsor`. -/
@[montpellier "78, 2"]
theorem IsRegular.reflection [Finite S] (hP : IsRegular k φ u) (s : S) :
    ∃ (σ₀ σ₁ : P ≃ᵃ[k] P) (α β : k), IsRealisation σ₀ σ₁ (φ s) ∧
      (∀ t, σ₀ (σ₁ (φ t)) = φ (u t)) ∧ σ₀ (φ s) = φ (u s) ∧ σ₁ (φ s) = φ s ∧
      HasCoords σ₀ σ₁ (φ s) α β ∧ (IsUnimodular k φ u ↔ β = 0) ∧ IsReflection σ₁ ∧
      (IsReflection σ₀ ↔ IsUnimodular k φ u ∧ ¬ (ringChar k = 2 ∧ α = 0)) := by
  obtain ⟨σ₀, σ₁, hR, hu, hs1, -⟩ := Folder78Realisations.IsRegular.isRealisation hP s
  obtain ⟨⟨α, β⟩, ⟨h22, e, h0, h1, h2⟩, -⟩ := prop83 hR
  have hext : ∀ A : P ≃ᵃ[k] P, (∀ t, A (φ t) = φ (u t)) → A = σ₀ * σ₁ := fun A hA =>
    (hP.extends_unique u (by rw [mul_inv_cancel_right]; exact mem_omega.2 (Or.inl rfl))).unique
      hA fun t => hu t
  have hdet : ∀ A : P ≃ᵃ[k] P, (∀ t, A (φ t) = φ (u t)) →
      LinearMap.det (A.linear : V →ₗ[k] V) = 1 + β := fun A hA =>
    det_of_conj e A α β fun x => by rw [hext A hA, aff_mul_apply, h1, h2]
  have hU : IsUnimodular k φ u ↔ β = 0 := by
    refine ⟨fun hU => ?_, fun hβ A hA => by rw [hdet A hA, hβ, add_zero]⟩
    have := hdet (σ₀ * σ₁) fun t => hu t
    rw [hU (σ₀ * σ₁) fun t => hu t] at this
    linear_combination -this
  obtain ⟨r1, r0⟩ := isReflection_of_coords h22 ⟨e, h0, h1, h2⟩
  exact ⟨σ₀, σ₁, α, β, hR, hu, hs1, hR.fix, ⟨e, h0, h1, h2⟩, hU, r1,
    r0.trans (and_congr_left' hU.symm)⟩

end Polygon

end Grothendieck.Folder78Programme
