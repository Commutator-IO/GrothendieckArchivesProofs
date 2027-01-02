/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.LinearAlgebra.Folder140_3LoopParam
import Grothendieck.Attr

/-!
# Folder 140-3, pages 580–660: the subgroup `Z_{ρ,σ}` and the normalisers of `ℳ^!_0`

Sections V and VI of these pages define, for a quotient `𝔊` of the profinite completion of
`GL(2, ℤ)`, with its elements `ρ`, `σ`, `τ`, a group `Z_{ρ,σ}` of automorphisms `u` of `𝔊⁺`, with a
multiplier `μ` and two signs `ε₂`, `ε₃`. In the universal case the groups are inside a group `ℳ`,
an extension of `Γ̃_ℚ` by `𝔊⁺`.

## Setting

The groups `ℳ`, `ℳ(0)` and `Γ̃_ℚ` of the pages are not constructed here. The statements are about
abstract groups, and the properties that the pages use are hypotheses, listed in the structures
`Datum`, `StarDatum` and `SecDatum`. So they are the group theory of the pages and nothing on
`Γ̃_ℚ`.

## Results

* `Datum.Zrs` (page 652): the Proposition, `Z_{ρ,σ}` is a subgroup;
* `glDatum` (ours): the data exist for `GL(2, ℤ)`;
* `Datum.eq_7`, `Datum.eq_10` (pages 653, 654): the element `α''` for a product;
* `Datum.eq_25bis`, `Datum.tauZ_mem` (page 658): (25 bis) and (26);
* `Datum.mem_image_iff`, `Datum.mem_kernel_iff` (page 660): the Proposition, the image (39) and the
  kernel (40);
* `stable_Pi` (page 580): the automorphisms considered in (37) send `Π̂` into itself;
* `SecDatum.commute_of_mem`, `SecDatum.inj`, `SecDatum.exists_section` (page 617): the Proposition
  on `N^{*!}_{ρ0} → γ_{ρ,σ}` and its Corollaire;
* `StarDatum.lemme`, `StarDatum.normalizes_iff`, `StarDatum.normalizes_ker` (pages 638, 639): the
  Lemme and its Corollaires 1 and 2;
* `StarDatum.eq_42`, `StarDatum.eq_43`, `StarDatum.not_normalized`, `StarDatum.normalized`
  (page 640): (42), (43) and the Corollaire.

The Corollaire of page 581, `G_{ρ,σ} ≃ ℳ = 𝒩^∼_{1,1}`, the isomorphism `Z^!_{ρ,σ} ≃ ℳ^![0]` of the
same page and the Proposition (46) of page 642 need the group `ℳ` itself, which is not constructed.
Abstract forms, with the properties of `ℳ` as hypotheses, are in `Folder140_3GRhoSigma` for the
Corollaire and in `Folder140_3SectionGroup` for (46).

## Where the pages differ from the computation

* Page 640, (42): for `x` in `ℳ^!_0`, the page writes the condition `τ'(x) ≡ x` modulo `Π₀` as
  equivalent to `ε₂(x) = 1`. By (41), just above, it is `τ'(x) ≡ τ(x)`: `τ(x) ≡ x` says that the
  image of `x` in `ℳ^!_0/Π₀ ≃ Γ̃_ℚ` commutes with that of `τ`, which is not so in general. The
  second condition, `τ'(x) ∈ ℳ^!_0`, is right (`eq_42`). The line that follows concludes that
  `ℳ''^!_0` is normalised by `τ`; what is meant is `τ'`, as in the Corollaire.
* Page 646, (50): the group `N^?_ρ = Z^!_ρ·μ_{τ'}` is said to be in `N*_σ`; it is in `N*_ρ`.
* Page 647: with `ℳ^♮ = N^?_ρ ×_γ Z^!_{σ0} ×_γ G`, the intersection of `ℳ^♮` with `μ × μ × μ` is
  written `1 × μ × μ`. By (51), `N^?_ρ` contains `μ` and `Z^!_{σ0}` meets it in `{1}`; so it is
  `μ × 1 × μ`, and the factor `μ_ρ` of (55) is the first.
* Page 648: a quotient by `μ_σ` is written for the quotient by `μ_ρ`; page 649 has `ℳ_{ρ,σ}` for
  `ℳ_{ρ,σ}/μ_ρ` as the target of the homomorphism (56).
* Page 652, (4) d): the second half of the condition, that `u` induces the identity on a quotient of
  `𝔊⁺/𝔊^♮`, is crossed out by the author together with the marginal notes on it, and a margin of
  page 658 gives a reason for not asking that `u` be trivial on `𝔊⁺/𝔊^♮`. It is not imposed here.
* Page 653: the sentence before the computation announces that `u'u` satisfies (b); it is (a) that
  is proved.
* Page 660, (39) a) and b): conjugation is under `𝔊^♮_τ`, with an index `τ` that is overwritten. It
  must be under `𝔊^♮`, as in the margin of page 658: `𝔊^♮_τ` contains `τ`, so that conjugation under
  it does not determine the signs.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').
-/

@[expose] public section

namespace Grothendieck.Folder140_3.ZSubgroup

/-! ## The group `Z_{ρ,σ}` -/

/-- The data of pages 650 and 651, for the algebra only: a group `𝔊` with a sign `ε_𝔊` of kernel
`𝔊⁺`, elements `ρ`, `σ` of `𝔊⁺` and `τ` of sign `−1`, with the relations used, an invariant subgroup
`𝔊^♮` contained in `𝔊⁺`, and the `ε₀^λ`, for `λ` in a commutative ring `Λ` (`ℤ̂` on the pages). The
element `−1` of the pages is `σ²`. Topologies are not considered. -/
structure Datum (A Λ : Type*) [Group A] [CommRing Λ] where
  /-- The sign `ε_𝔊`. -/
  sg : A →* ℤˣ
  /-- `ρ`. -/
  r : sg.ker
  /-- `σ`. -/
  s : sg.ker
  /-- `τ`. -/
  t : A
  /-- `𝔊^♮`. -/
  H : Subgroup A
  H_le : H ≤ sg.ker
  H_normal : H.Normal
  sg_t : sg t = -1
  t_sq : t * t = 1
  t_s : t * s * t⁻¹ = (s : A)⁻¹
  t_r : t * r * t⁻¹ = (s : A)⁻¹ * (r : A)⁻¹ * s
  s_sq : ∀ x : A, (s : A) ^ 2 * x = x * (s : A) ^ 2
  s_four : (s : A) ^ 4 = 1
  /-- `λ ↦ ε₀^λ`. -/
  e : Multiplicative Λ →* sg.ker
  t_e : ∀ l : Λ, t * e (.ofAdd l) * t⁻¹ = (e (.ofAdd (-l)) : A)

namespace Datum

variable {A Λ : Type*} [Group A] [CommRing Λ] (D : Datum A Λ)

/-- `𝔊^♮_τ = {1, τ}·𝔊^♮`, (3) of page 651. -/
@[montpellier "140-3, 652"]
def Ht : Set A := {a | a ∈ D.H ∨ ∃ h ∈ D.H, a = h * D.t}

/-- `𝔊^♮` as a subgroup of `𝔊⁺`. -/
def Hp : Subgroup D.sg.ker := D.H.subgroupOf D.sg.ker

instance : D.Hp.Normal := by
  have := D.H_normal
  exact Subgroup.normal_subgroupOf

/-- `ρ` if `ε = 1`, `τρτ⁻¹ = σ⁻¹ρ⁻¹σ` if `ε = −1`: the element `ε[τ](ρ)` of page 658. -/
def rr (e : ℤˣ) : D.sg.ker := if e = 1 then D.r else D.s⁻¹ * D.r⁻¹ * D.s

/-- `σ` if `ε = 1`, `τστ⁻¹ = σ⁻¹` if `ε = −1`: the element `ε[τ](σ)` of page 658. -/
def ss (e : ℤˣ) : D.sg.ker := if e = 1 then D.s else D.s⁻¹

lemma rr_one : D.rr 1 = D.r := by simp [rr]

lemma rr_neg : D.rr (-1) = D.s⁻¹ * D.r⁻¹ * D.s := by simp [rr]

lemma ss_one : D.ss 1 = D.s := by simp [ss]

lemma ss_neg : D.ss (-1) = D.s⁻¹ := by simp [ss]

lemma one_ne : (-1 : ℤˣ) ≠ 1 := by decide

/-- The conjugates of `x` in `𝔊⁺` by the elements of `𝔊^♮_τ` of sign `ε`. -/
lemma conj_iff (x : D.sg.ker) (y : D.sg.ker) (hy : D.t * x * D.t⁻¹ = (y : A)) (z : D.sg.ker)
    (e : ℤˣ) : (∃ a ∈ D.Ht, D.sg a = e ∧ z = MulAut.conjNormal a x) ↔
      ∃ h ∈ D.Hp, z = h * (if e = 1 then x else y) * h⁻¹ := by
  constructor
  · rintro ⟨a, ha | ⟨h, hh, rfl⟩, rfl, rfl⟩
    · refine ⟨⟨a, D.H_le ha⟩, ha, ?_⟩
      rw [show D.sg a = 1 from D.H_le ha]
      simp only [↓reduceIte]
      exact Subtype.ext (MulAut.conjNormal_apply _ _)
    · refine ⟨⟨h, D.H_le hh⟩, hh, ?_⟩
      have : D.sg (h * D.t) = -1 := by
        rw [map_mul, D.sg_t, show D.sg h = 1 from D.H_le hh, one_mul]
      simp only [this, one_ne, ↓reduceIte]
      refine Subtype.ext ((MulAut.conjNormal_apply _ _).trans ?_)
      change h * D.t * x * (h * D.t)⁻¹ = h * y * h⁻¹
      rw [← hy]
      group
  · rintro ⟨h, hh, rfl⟩
    obtain rfl | rfl := Int.units_eq_one_or e
    · refine ⟨h, .inl hh, h.property, ?_⟩
      simp only [↓reduceIte]
      exact Subtype.ext (MulAut.conjNormal_apply _ _).symm
    · refine ⟨h * D.t, .inr ⟨h, hh, rfl⟩, ?_, ?_⟩
      · rw [map_mul, D.sg_t, show D.sg h = 1 from h.property, one_mul]
      · simp only [one_ne, ↓reduceIte]
        refine Subtype.ext (Eq.trans ?_ (MulAut.conjNormal_apply _ _).symm)
        change (h * y * (h : A)⁻¹ : A) = h * D.t * x * (h * D.t)⁻¹
        rw [← hy]
        group

/-- Conditions a) to d) of (4), page 652, for `(u, μ, ε₂, ε₃)`: `u(ρ) = α(ρ)` with `α` in `𝔊^♮_τ` of
sign `ε₃`, `u(σ) = β(σ)` with `β` in `𝔊^♮_τ` of sign `ε₂`, `u(ε₀) = ε₀^μ`, and `u` stabilises `𝔊^♮`.
In c) the page has `u(ε₀) = ε₀^μ`, from which follows `u(ε₀^λ) = ε₀^{μλ}` by continuity; it is the
second that is written here. -/
@[montpellier "140-3, 652"]
def Cond (z : MulAut D.sg.ker × Λˣ × ℤˣ × ℤˣ) : Prop :=
  (∃ a ∈ D.Ht, D.sg a = z.2.2.2 ∧ z.1 D.r = MulAut.conjNormal a D.r) ∧
  (∃ b ∈ D.Ht, D.sg b = z.2.2.1 ∧ z.1 D.s = MulAut.conjNormal b D.s) ∧
  (∀ l : Λ, z.1 (D.e (.ofAdd l)) = D.e (.ofAdd ((z.2.1 : Λ) * l))) ∧
  ∀ x, z.1 x ∈ D.Hp ↔ x ∈ D.Hp

lemma cond_iff (z : MulAut D.sg.ker × Λˣ × ℤˣ × ℤˣ) : D.Cond z ↔
    (∃ h ∈ D.Hp, z.1 D.r = h * D.rr z.2.2.2 * h⁻¹) ∧
    (∃ h ∈ D.Hp, z.1 D.s = h * D.ss z.2.2.1 * h⁻¹) ∧
    (∀ l : Λ, z.1 (D.e (.ofAdd l)) = D.e (.ofAdd ((z.2.1 : Λ) * l))) ∧
    ∀ x, z.1 x ∈ D.Hp ↔ x ∈ D.Hp := by
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact D.conj_iff D.r (D.s⁻¹ * D.r⁻¹ * D.s) D.t_r _ _
  · exact D.conj_iff D.s D.s⁻¹ D.t_s _ _

lemma s_central (x : D.sg.ker) : D.s ^ 2 * x = x * D.s ^ 2 := Subtype.ext (D.s_sq x)

/-- `σ` and `σ⁻¹` act in the same way by conjugation. -/
lemma s_conj (y : D.sg.ker) : D.s⁻¹ * y * D.s = D.s * y * D.s⁻¹ := by
  have := D.s_central (D.s⁻¹ * y)
  calc D.s⁻¹ * y * D.s = D.s⁻¹ * y * D.s ^ 2 * D.s⁻¹ := by group
    _ = D.s ^ 2 * (D.s⁻¹ * y) * D.s⁻¹ := by rw [← this]
    _ = _ := by group

/-- `k σ^ε k⁻¹` acts by conjugation as `k σ⁻¹ k⁻¹`. -/
lemma ss_conj (e : ℤˣ) (k x : D.sg.ker) :
    (k * D.ss e * k⁻¹) * x * (k * D.ss e * k⁻¹)⁻¹ =
      (k * D.s⁻¹ * k⁻¹) * x * (k * D.s⁻¹ * k⁻¹)⁻¹ := by
  obtain rfl | rfl := Int.units_eq_one_or e
  · rw [ss_one]
    calc _ = k * (D.s * (k⁻¹ * x * k) * D.s⁻¹) * k⁻¹ := by group
      _ = _ := by rw [← s_conj]; group
  · rw [ss_neg]

/-- The inverse of `k σ^ε k⁻¹` acts by conjugation as `k σ⁻¹ k⁻¹`. -/
lemma ss_conj_inv (e : ℤˣ) (k x : D.sg.ker) :
    (k * D.ss e * k⁻¹)⁻¹ * x * (k * D.ss e * k⁻¹) =
      (k * D.s⁻¹ * k⁻¹) * x * (k * D.s⁻¹ * k⁻¹)⁻¹ := by
  rw [← D.ss_conj (-e)]
  obtain rfl | rfl := Int.units_eq_one_or e
  · rw [ss_one, ss_neg]
    group
  · rw [neg_neg, ss_one, ss_neg]
    group

/-- `k σ⁻¹ k⁻¹ h σ` is in `𝔊^♮` if `k` and `h` are. -/
lemma mem_aux {k h : D.sg.ker} (hk : k ∈ D.Hp) (hh : h ∈ D.Hp) :
    k * D.s⁻¹ * k⁻¹ * h * D.s ∈ D.Hp := by
  have h1 : D.s⁻¹ * (k⁻¹ * h) * D.s⁻¹⁻¹ ∈ D.Hp :=
    (inferInstance : D.Hp.Normal).conj_mem _ (mul_mem (inv_mem hk) hh) _
  have := mul_mem hk h1
  rwa [show k * (D.s⁻¹ * (k⁻¹ * h) * D.s⁻¹⁻¹) = k * D.s⁻¹ * k⁻¹ * h * D.s by group] at this

/-- The Proposition of page 652: `Z_{ρ,σ}`, the set (4) of the `(u, μ, ε₂, ε₃)` that satisfy the
conditions a) to d), is a subgroup of `Aut(𝔊⁺) × ℤ̂* × μ × μ`. -/
@[montpellier "140-3, 652"]
def Zrs : Subgroup (MulAut D.sg.ker × Λˣ × ℤˣ × ℤˣ) where
  carrier := {z | D.Cond z}
  one_mem' := by
    refine (D.cond_iff 1).2 ⟨⟨1, one_mem _, ?_⟩, ⟨1, one_mem _, ?_⟩, fun l => ?_, fun x => Iff.rfl⟩
    · change D.r = 1 * D.rr 1 * 1⁻¹
      simp [rr]
    · change D.s = 1 * D.ss 1 * 1⁻¹
      simp [ss]
    · change D.e (.ofAdd l) = D.e (.ofAdd (((1 : Λˣ) : Λ) * l))
      rw [Units.val_one, one_mul]
  mul_mem' := by
    rintro ⟨u', m', e2', e3'⟩ ⟨u, m, e2, e3⟩ hz' hz
    obtain ⟨⟨h', hh', a'⟩, ⟨k', hk', b'⟩, c', d'⟩ := (D.cond_iff _).1 hz'
    obtain ⟨⟨h, hh, a⟩, ⟨k, hk, b⟩, c, d⟩ := (D.cond_iff _).1 hz
    change u' D.r = h' * D.rr e3' * h'⁻¹ at a'
    change u' D.s = k' * D.ss e2' * k'⁻¹ at b'
    change u D.r = h * D.rr e3 * h⁻¹ at a
    change u D.s = k * D.ss e2 * k⁻¹ at b
    refine (D.cond_iff _).2 ⟨?_, ⟨u' k * k', mul_mem ((d' k).2 hk) hk', ?_⟩, fun l => ?_,
      fun x => (d' _).trans (d x)⟩
    · change ∃ g ∈ D.Hp, u' (u D.r) = g * D.rr (e3' * e3) * g⁻¹
      rw [a, map_mul, map_mul, map_inv]
      obtain rfl | rfl := Int.units_eq_one_or e3
      · refine ⟨u' h * h', mul_mem ((d' h).2 hh) hh', ?_⟩
        rw [D.rr_one, a', mul_one]
        group
      · refine ⟨u' h * (k' * D.s⁻¹ * k'⁻¹ * h' * D.s), mul_mem ((d' h).2 hh) (D.mem_aux hk' hh'),
          ?_⟩
        rw [D.rr_neg, map_mul, map_mul, map_inv,
          map_inv, b', D.ss_conj_inv, a']
        obtain rfl | rfl := Int.units_eq_one_or e3'
        · rw [one_mul, D.rr_neg,
            D.rr_one]
          group
        · rw [show (-1 : ℤˣ) * -1 = 1 by decide,
            D.rr_neg,
            D.rr_one]
          have e1 : (h' * (D.s⁻¹ * D.r⁻¹ * D.s) * h'⁻¹)⁻¹ = h' * (D.s⁻¹ * D.r * D.s) * h'⁻¹ := by
            group
          rw [e1, s_conj]
          group
    · change u' (u D.s) = u' k * k' * D.ss (e2' * e2) * (u' k * k')⁻¹
      rw [b, map_mul, map_mul, map_inv]
      obtain rfl | rfl := Int.units_eq_one_or e2
      · rw [ss_one, b', mul_one]
        group
      · rw [ss_neg, map_inv, b']
        obtain rfl | rfl := Int.units_eq_one_or e2'
        · rw [one_mul, ss_one, ss_neg]
          group
        · rw [show (-1 : ℤˣ) * -1 = 1 by decide, ss_one, ss_neg]
          group
    · change u' (u (D.e (.ofAdd l))) = D.e (.ofAdd (((m' * m : Λˣ) : Λ) * l))
      rw [c l, c' _, Units.val_mul, mul_assoc]
  inv_mem' := by
    rintro ⟨u, m, e2, e3⟩ hz
    obtain ⟨⟨h, hh, a⟩, ⟨k, hk, b⟩, c, d⟩ := (D.cond_iff _).1 hz
    change u D.r = h * D.rr e3 * h⁻¹ at a
    change u D.s = k * D.ss e2 * k⁻¹ at b
    have d' (x : D.sg.ker) : u⁻¹ x ∈ D.Hp ↔ x ∈ D.Hp := by
      rw [← d (u⁻¹ x)]
      change u (u⁻¹ x) ∈ D.Hp ↔ _
      rw [MulAut.apply_inv_self]
    have b2 : u⁻¹ D.s = (u⁻¹ k)⁻¹ * D.ss e2 * (u⁻¹ k)⁻¹⁻¹ := by
      have h1 := congrArg (fun t => u⁻¹ t) b
      simp only [MulAut.inv_apply_self, map_mul, map_inv] at h1
      obtain rfl | rfl := Int.units_eq_one_or e2
      · rw [ss_one] at h1 ⊢
        nth_rw 2 [h1]
        group
      · rw [ss_neg, map_inv] at h1
        rw [ss_neg]
        nth_rw 2 [h1]
        group
    have hk2 : (u⁻¹ k)⁻¹ ∈ D.Hp := inv_mem ((d' k).2 hk)
    refine (D.cond_iff _).2 ⟨?_, ⟨(u⁻¹ k)⁻¹, hk2, ?_⟩, fun l => ?_, d'⟩
    · change ∃ g ∈ D.Hp, u⁻¹ D.r = g * D.rr e3⁻¹ * g⁻¹
      rw [Int.units_inv_eq_self]
      have h1 := congrArg (fun t => u⁻¹ t) a
      simp only [MulAut.inv_apply_self, map_mul, map_inv] at h1
      have hh2 : (u⁻¹ h)⁻¹ ∈ D.Hp := inv_mem ((d' h).2 hh)
      obtain rfl | rfl := Int.units_eq_one_or e3
      · rw [D.rr_one] at h1 ⊢
        refine ⟨_, hh2, ?_⟩
        nth_rw 2 [h1]
        group
      · rw [D.rr_neg] at h1 ⊢
        simp only [map_mul, map_inv] at h1
        set v := u⁻¹ D.r with hv
        set x := u⁻¹ h
        set y := (u⁻¹ k)⁻¹
        have h2 : v = u⁻¹ D.s * (x⁻¹ * D.r⁻¹ * x) * (u⁻¹ D.s)⁻¹ := by
          rw [h1]
          group
        refine ⟨y * D.s⁻¹ * y⁻¹ * x⁻¹ * D.s, D.mem_aux hk2 hh2, ?_⟩
        rw [h2, b2, D.ss_conj]
        group
    · change u⁻¹ D.s = _ * D.ss e2⁻¹ * _
      rw [Int.units_inv_eq_self]
      exact b2
    · change u⁻¹ (D.e (.ofAdd l)) = D.e (.ofAdd (((m⁻¹ : Λˣ) : Λ) * l))
      have h1 := c ((m⁻¹ : Λˣ) * l)
      change u _ = D.e (.ofAdd ((m : Λ) * _)) at h1
      rw [Units.mul_inv_cancel_left] at h1
      rw [← h1, MulAut.inv_apply_self]

/-! ### The formulas for a product -/

lemma sg_H {h : A} (hh : h ∈ D.H) : D.sg h = 1 := D.H_le hh

/-- (7) of page 653, the case `ε₃ = 1`: if `u(ρ) = α(ρ)` and `u'(ρ) = α'(ρ)`, with `α`, `α'` in
`𝔊^♮_τ`, `α` of sign 1 and `u'` stabilising `𝔊^♮`, then `(u'u)(ρ) = α''(ρ)` with `α'' = u'(α)α'`,
which is in `𝔊^♮_τ`, of the sign of `α'`. -/
@[montpellier "140-3, 653"]
theorem eq_7 {u u' : MulAut D.sg.ker} {a a' : A} (ha : a ∈ D.Ht) (ha' : a' ∈ D.Ht)
    (h1 : a ∈ D.sg.ker) (hu : u D.r = MulAut.conjNormal a D.r)
    (hu' : u' D.r = MulAut.conjNormal a' D.r) (hd : ∀ x, u' x ∈ D.Hp ↔ x ∈ D.Hp) :
    (u' * u) D.r = MulAut.conjNormal ((u' ⟨a, h1⟩ : A) * a') D.r ∧
      (u' ⟨a, h1⟩ : A) * a' ∈ D.Ht ∧ D.sg ((u' ⟨a, h1⟩ : A) * a') = D.sg a' := by
  have haH : a ∈ D.H := by
    rcases ha with h | ⟨h, hh, rfl⟩
    · exact h
    · have h1 : D.sg (h * D.t) = 1 := h1
      rw [map_mul, D.sg_t, D.sg_H hh, one_mul] at h1
      exact absurd h1 one_ne
  have hk : (u' ⟨a, h1⟩ : A) ∈ D.H := (hd ⟨a, h1⟩).2 haH
  refine ⟨?_, ?_, ?_⟩
  · have e : u D.r = ⟨a, h1⟩ * D.r * ⟨a, h1⟩⁻¹ :=
      hu.trans (Subtype.ext (MulAut.conjNormal_apply _ _))
    change u' (u D.r) = _
    rw [e, map_mul, map_mul, map_inv, hu']
    refine Subtype.ext (Eq.trans ?_ (MulAut.conjNormal_apply _ _).symm)
    change (u' ⟨a, h1⟩ : A) * (MulAut.conjNormal a' D.r : D.sg.ker) * (u' ⟨a, h1⟩ : A)⁻¹ = _
    rw [MulAut.conjNormal_apply]
    group
  · rcases ha' with h | ⟨h, hh, rfl⟩
    · exact .inl (mul_mem hk h)
    · exact .inr ⟨_, mul_mem hk hh, (mul_assoc _ _ _).symm⟩
  · rw [map_mul, D.sg_H hk, one_mul]

/-- `τ' = τσ` transforms `ρ` in `ρ⁻¹`. -/
lemma t'_r : D.t * D.s * D.r * (D.t * D.s)⁻¹ = (D.r : A)⁻¹ := by
  have h1 := D.t_s
  have h2 := D.t_r
  have h3 : (D.s : A) * D.s * (D.r : A)⁻¹ = (D.r : A)⁻¹ * (D.s * D.s) := by
    rw [← sq]
    exact D.s_sq _
  calc _ = (D.t * D.s * D.t⁻¹) * (D.t * D.r * D.t⁻¹) * (D.t * D.s * D.t⁻¹)⁻¹ := by group
    _ = (D.s : A)⁻¹ * (D.s : A)⁻¹ * ((D.r : A)⁻¹ * (D.s * D.s)) := by
      rw [h1, h2]
      group
    _ = _ := by
      rw [← h3]
      group

/-- `τσ = σ⁻¹τ`. -/
lemma t_mul_s : D.t * D.s = (D.s : A)⁻¹ * D.t := mul_inv_eq_iff_eq_mul.1 D.t_s

/-- (10) of page 654, the case `ε₃ = −1`: if `u(ρ) = α(ρ)`, `u'(ρ) = α'(ρ)`, with `α`, `α'` in
`𝔊^♮_τ`, `α` of sign `−1`, and if `u'` satisfies b) and d) with the sign `ε'₂`, then
`(u'u)(ρ) = α''(ρ)` with `α'' = ε'₂ε'₃ u'(ατ')(α'τ')`, `τ' = τσ`, `ε'₃` the sign of `α'`; and `α''`
is in `𝔊^♮_τ`, of the sign opposite to that of `α'`, (11). The sign `ε'₂ε'₃` is in the group
`{1, σ²}`. -/
@[montpellier "140-3, 654"]
theorem eq_10 {u u' : MulAut D.sg.ker} {a a' : A} (ha : a ∈ D.Ht) (ha' : a' ∈ D.Ht)
    (h1 : D.sg a = -1) (h2 : a * (D.t * D.s) ∈ D.sg.ker) (hu : u D.r = MulAut.conjNormal a D.r)
    (hu' : u' D.r = MulAut.conjNormal a' D.r) (hd : ∀ x, u' x ∈ D.Hp ↔ x ∈ D.Hp) {e2' : ℤˣ}
    (hb : ∃ b ∈ D.Ht, D.sg b = e2' ∧ u' D.s = MulAut.conjNormal b D.s) {a'' : A}
    (h'' : a'' = (if e2' * D.sg a' = 1 then 1 else (D.s : A) ^ 2) *
      ((u' ⟨a * (D.t * D.s), h2⟩ : A) * (a' * (D.t * D.s)))) :
    (u' * u) D.r = MulAut.conjNormal a'' D.r ∧ a'' ∈ D.Ht ∧ D.sg a'' = D.sg a * D.sg a' := by
  obtain ⟨h, hh, rfl⟩ : ∃ h ∈ D.H, a = h * D.t := by
    rcases ha with h | h
    · exact absurd (h1.symm.trans (D.sg_H h)) one_ne
    · exact h
  have hw : (⟨h * D.t * (D.t * D.s), h2⟩ : D.sg.ker) = ⟨h, D.H_le hh⟩ * D.s := by
    refine Subtype.ext ?_
    change h * D.t * (D.t * D.s) = h * D.s
    rw [mul_assoc h, ← mul_assoc D.t, D.t_sq, one_mul]
  have hz : ∀ x : A, (if e2' * D.sg a' = 1 then 1 else (D.s : A) ^ 2) * x =
      x * (if e2' * D.sg a' = 1 then 1 else (D.s : A) ^ 2) := by
    intro x
    split_ifs
    · rw [one_mul, mul_one]
    · exact D.s_sq x
  have hH := D.H_normal
  have hk : (u' ⟨h, D.H_le hh⟩ : A) ∈ D.H := (hd ⟨h, D.H_le hh⟩).2 hh
  refine ⟨?_, ?_, ?_⟩
  · have e : u D.r = ⟨h * D.t * (D.t * D.s), h2⟩ * D.r⁻¹ * ⟨h * D.t * (D.t * D.s), h2⟩⁻¹ := by
      refine hu.trans (Subtype.ext ((MulAut.conjNormal_apply _ _).trans ?_))
      change _ = h * D.t * (D.t * D.s) * (D.r : A)⁻¹ * (h * D.t * (D.t * D.s))⁻¹
      rw [← D.t'_r]
      have h3 : D.t * (D.s : A) * (D.t * D.s) = 1 := by
        nth_rw 1 [D.t_mul_s]
        rw [mul_assoc, ← mul_assoc D.t, D.t_sq, one_mul, inv_mul_cancel]
      calc _ = h * D.t * (D.t * D.s * (D.t * D.s)) * D.r *
            (D.t * D.s * (D.t * D.s))⁻¹ * (h * D.t)⁻¹ := by rw [h3]; group
        _ = _ := by group
    change u' (u D.r) = _
    rw [e, map_mul, map_mul, map_inv, map_inv, hu', h'']
    refine Subtype.ext (Eq.trans ?_ (MulAut.conjNormal_apply _ _).symm)
    generalize u' ⟨h * D.t * (D.t * D.s), h2⟩ = w
    change (w : A) * ((MulAut.conjNormal a' D.r : D.sg.ker) : A)⁻¹ * (w : A)⁻¹ = _
    rw [MulAut.conjNormal_apply]
    calc _ = w * (a' * (D.r : A)⁻¹ * a'⁻¹) * (w : A)⁻¹ := by group
      _ = w * (a' * (D.t * D.s)) * D.r * (w * (a' * (D.t * D.s)))⁻¹ := by
        rw [← D.t'_r]
        group
      _ = _ := by
        generalize (if e2' * D.sg a' = 1 then 1 else (D.s : A) ^ 2) = q at hz
        generalize w * (a' * (D.t * D.s)) = y
        rw [show q * y * D.r * (q * y)⁻¹ = q * (y * D.r * y⁻¹) * q⁻¹ by group, hz,
          mul_inv_cancel_right]
  · obtain ⟨k, hk', hs⟩ := (D.conj_iff D.s D.s⁻¹ D.t_s (u' D.s) e2').1 hb
    have hs : (u' D.s : A) = k * ((D.ss e2' : D.sg.ker) : A) * (k : A)⁻¹ :=
      congrArg Subtype.val hs
    have hk' : (k : A) ∈ D.H := hk'
    have c1 {x : A} (hx : x ∈ D.H) : (D.s : A) * x * (D.s : A)⁻¹ ∈ D.H := hH.conj_mem _ hx _
    have c2 {x : A} (hx : x ∈ D.H) : (D.s : A)⁻¹ * x * D.s ∈ D.H := by
      simpa using hH.conj_mem _ hx (D.s : A)⁻¹
    have hw' : (u' ⟨h * D.t * (D.t * D.s), h2⟩ : A) =
        (u' ⟨h, D.H_le hh⟩ : A) * (k * ((D.ss e2' : D.sg.ker) : A) * (k : A)⁻¹) := by
      rw [hw, map_mul, ← hs]
      rfl
    rw [hw'] at h''
    generalize (u' ⟨h, D.H_le hh⟩ : A) = y at hk h''
    rcases ha' with h' | ⟨h', hh', rfl⟩
    · refine .inr ⟨a'' * D.t⁻¹, ?_, by group⟩
      rw [D.sg_H h', mul_one, D.t_mul_s] at h''
      obtain rfl | rfl := Int.units_eq_one_or e2'
      · rw [ss_one] at h''
        simp only [↓reduceIte, one_mul] at h''
        have := mul_mem hk (mul_mem hk' (c1 (mul_mem (inv_mem hk') h')))
        convert this using 1
        rw [h'']
        group
      · rw [ss_neg] at h''
        simp only [one_ne, ↓reduceIte] at h''
        have := mul_mem hk (mul_mem hk' (c2 (mul_mem (inv_mem hk') h')))
        convert this using 1
        rw [h'', D.s_sq]
        simp only [InvMemClass.coe_inv]
        rw [show ∀ x : A, x * (D.s : A) ^ 2 * D.t⁻¹ = x * ((D.s : A) ^ 2 * D.t⁻¹) from
          fun x => mul_assoc _ _ _, D.s_sq]
        group
    · refine .inl ?_
      rw [map_mul, D.sg_t, D.sg_H hh', one_mul, mul_assoc h', ← mul_assoc D.t, D.t_sq,
        one_mul] at h''
      obtain rfl | rfl := Int.units_eq_one_or e2'
      · rw [ss_one] at h''
        simp only [one_mul, one_ne, ↓reduceIte] at h''
        have := mul_mem hk (mul_mem hk' (c1 (mul_mem (inv_mem hk') hh')))
        convert this using 1
        have h4 : (D.s : A) * (D.s : A) ^ 2 = (D.s : A)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← D.s_four]
          group
        rw [h'', D.s_sq, ← h4]
        group
      · rw [ss_neg] at h''
        simp only [show (-1 : ℤˣ) * -1 = 1 by decide, ↓reduceIte, one_mul] at h''
        have := mul_mem hk (mul_mem hk' (c2 (mul_mem (inv_mem hk') hh')))
        convert this using 1
        rw [h'']
        simp only [InvMemClass.coe_inv]
        group
  · have e1 : D.sg (u' ⟨h * D.t * (D.t * D.s), h2⟩ : A) = 1 := (u' _).property
    have e2 : D.sg (D.s : A) = 1 := D.s.property
    have e3 : D.sg (if e2' * D.sg a' = 1 then 1 else (D.s : A) ^ 2) = 1 := by
      split_ifs
      · exact map_one _
      · rw [map_pow, e2, one_pow]
    rw [h'', map_mul, map_mul, map_mul, map_mul, e1, e2, e3, D.sg_t, h1]
    rw [one_mul, one_mul, mul_one, mul_comm]

/-! ### Page 658 and the Proposition of page 660 -/

/-- (25 bis) of page 658: an element of `Z°_{ρ,σ}`, that is with `ε₂ = ε₃ = 1`, induces the identity
modulo `𝔊^♮` on the subgroup generated by `ρ` and `σ`. The page has `𝔊⁺`, generated by them as a
topological group. -/
@[montpellier "140-3, 658"]
theorem eq_25bis {z : MulAut D.sg.ker × Λˣ × ℤˣ × ℤˣ} (hz : z ∈ D.Zrs) (h2 : z.2.2.1 = 1)
    (h3 : z.2.2.2 = 1) {x : D.sg.ker} (hx : x ∈ Subgroup.closure {D.r, D.s}) :
    (z.1 x)⁻¹ * x ∈ D.Hp := by
  obtain ⟨⟨h, hh, a⟩, ⟨k, hk, b⟩, -, -⟩ := (D.cond_iff z).1 hz
  rw [h3, rr_one] at a
  rw [h2, ss_one] at b
  have key {g y : D.sg.ker} (hg : g ∈ D.Hp) :
      (QuotientGroup.mk' D.Hp) (g * y * g⁻¹) = QuotientGroup.mk' D.Hp y := by
    have : (QuotientGroup.mk' D.Hp) g = 1 := (QuotientGroup.eq_one_iff g).2 hg
    rw [map_mul, map_mul, map_inv, this, one_mul, inv_one, mul_one]
  have h : Set.EqOn ((QuotientGroup.mk' D.Hp).comp z.1.toMonoidHom) (QuotientGroup.mk' D.Hp)
      (Subgroup.closure {D.r, D.s}) := by
    refine MonoidHom.eqOn_closure ?_
    rintro y (rfl | rfl)
    · exact (congrArg _ a).trans (key hh)
    · exact (congrArg _ b).trans (key hk)
  exact QuotientGroup.eq.1 (h hx)

/-- (26) of page 658: `τ_Z = (int(τ), −1, −1, −1)` is in `Z_{ρ,σ}`. -/
@[montpellier "140-3, 658"]
theorem tauZ_mem : (MulAut.conjNormal D.t, -1, -1, -1) ∈ D.Zrs := by
  have hH := D.H_normal
  refine ⟨⟨D.t, .inr ⟨1, one_mem _, (one_mul _).symm⟩, D.sg_t, rfl⟩,
    ⟨D.t, .inr ⟨1, one_mem _, (one_mul _).symm⟩, D.sg_t, rfl⟩, fun l => ?_, fun x => ?_⟩
  · refine Subtype.ext ((MulAut.conjNormal_apply _ _).trans ((D.t_e l).trans ?_))
    change (D.e (.ofAdd (-l)) : A) = D.e (.ofAdd (((-1 : Λˣ) : Λ) * l))
    rw [Units.val_neg, Units.val_one, neg_one_mul]
  · change ((MulAut.conjNormal D.t x : D.sg.ker) : A) ∈ D.H ↔ (x : A) ∈ D.H
    rw [MulAut.conjNormal_apply]
    exact ⟨fun h => by simpa [mul_assoc] using hH.conj_mem _ h D.t⁻¹, fun h => hH.conj_mem _ h _⟩

/-- The image of (38), page 660. The group `G^♮_{ρ,σ}` is a quotient of the semidirect product of
`Z_{ρ,σ}` by `𝔊^♮`, and the homomorphism (38) sends the class of `f·z` to
`(int(f)∘u, μ, ε₂, ε₃)`, for `z = (u, μ, ε₂, ε₃)`; its image is a subgroup. -/
@[montpellier "140-3, 660"]
def image38 : Subgroup (MulAut D.sg.ker × Λˣ × ℤˣ × ℤˣ) where
  carrier := {q | ∃ f ∈ D.Hp, ∃ z ∈ D.Zrs, q = (MulAut.conj f, 1) * z}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, by rw [map_one]; exact (one_mul _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, z, hz, rfl⟩ ⟨f', hf', z', hz', rfl⟩
    refine ⟨f * z.1 f', mul_mem hf ((((D.cond_iff z).1 hz).2.2.2 f').2 hf'), z * z',
      mul_mem hz hz', Prod.ext ?_ ?_⟩
    · ext x
      simp [mul_assoc]
    · change 1 * z.2 * (1 * z'.2) = 1 * (z.2 * z'.2)
      simp only [one_mul]
  inv_mem' := by
    rintro _ ⟨f, hf, z, hz, rfl⟩
    refine ⟨z⁻¹.1 f⁻¹, (((D.cond_iff _).1 (inv_mem hz)).2.2.2 _).2 (inv_mem hf), z⁻¹,
      inv_mem hz, Prod.ext ?_ ?_⟩
    · ext x
      simp [mul_assoc]
    · change (1 * z.2)⁻¹ = 1 * z.2⁻¹
      simp only [one_mul]

/-- The Proposition of page 660, (39): the image of (38) is the set of the `(u, μ, ε₂, ε₃)` such
that `u(ρ)` is conjugate under `𝔊^♮` to `ε₃[τ](ρ)`, `u(σ)` to `ε₂[τ](σ)`, `u(ε₀)` to `ε₀^μ`, and `u`
stabilises `𝔊^♮`. See the header on the conjugation in a) and b). -/
@[montpellier "140-3, 660"]
theorem mem_image_iff (q : MulAut D.sg.ker × Λˣ × ℤˣ × ℤˣ) : q ∈ D.image38 ↔
    (∃ h ∈ D.Hp, q.1 D.r = h * D.rr q.2.2.2 * h⁻¹) ∧
    (∃ h ∈ D.Hp, q.1 D.s = h * D.ss q.2.2.1 * h⁻¹) ∧
    (∃ f ∈ D.Hp, ∀ l : Λ, q.1 (D.e (.ofAdd l)) = f * D.e (.ofAdd ((q.2.1 : Λ) * l)) * f⁻¹) ∧
    ∀ x, q.1 x ∈ D.Hp ↔ x ∈ D.Hp := by
  have hn {f x : D.sg.ker} (hf : f ∈ D.Hp) : f * x * f⁻¹ ∈ D.Hp ↔ x ∈ D.Hp := by
    rw [Subgroup.mul_mem_cancel_right _ (inv_mem hf), Subgroup.mul_mem_cancel_left _ hf]
  constructor
  · rintro ⟨f, hf, z, hz, rfl⟩
    obtain ⟨⟨h, hh, a⟩, ⟨k, hk, b⟩, c, d⟩ := (D.cond_iff z).1 hz
    have e2 : ((MulAut.conj f, 1) * z).2 = z.2 := one_mul _
    have e1 (x : D.sg.ker) : ((MulAut.conj f, 1) * z).1 x = f * z.1 x * f⁻¹ := rfl
    simp only [e2, e1]
    refine ⟨⟨f * h, mul_mem hf hh, ?_⟩, ⟨f * k, mul_mem hf hk, ?_⟩,
      ⟨f, hf, fun l => by rw [c]⟩, fun x => (hn hf).trans (d x)⟩
    · rw [a]
      group
    · rw [b]
      group
  · rintro ⟨⟨h, hh, a⟩, ⟨k, hk, b⟩, ⟨f, hf, c⟩, d⟩
    refine ⟨f, hf, (MulAut.conj f⁻¹ * q.1, q.2), (D.cond_iff _).2 ?_, ?_⟩
    · have e1 (x : D.sg.ker) : (MulAut.conj f⁻¹ * q.1, q.2).1 x = f⁻¹ * q.1 x * f⁻¹⁻¹ := rfl
      simp only [e1]
      refine ⟨⟨f⁻¹ * h, mul_mem (inv_mem hf) hh, ?_⟩, ⟨f⁻¹ * k, mul_mem (inv_mem hf) hk, ?_⟩,
        fun l => ?_, fun x => (hn (inv_mem hf)).trans (d x)⟩
      · rw [a]
        group
      · rw [b]
        group
      · rw [c]
        group
    · refine Prod.ext ?_ (one_mul _).symm
      change q.1 = MulAut.conj f * (MulAut.conj f⁻¹ * q.1)
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- The Proposition of page 660, (40): the elements `f⁻¹z` of the kernel of (38), with `f` in
`𝔊^♮` and `z = (u, μ, ε₂, ε₃)` in `Z_{ρ,σ}`, are those with `μ = ε₂ = ε₃ = 1` and `u = int(f)`. -/
@[montpellier "140-3, 660"]
theorem mem_kernel_iff (f : D.sg.ker) (z : MulAut D.sg.ker × Λˣ × ℤˣ × ℤˣ) :
    ((MulAut.conj f⁻¹, 1) * z = 1) ↔ z = (MulAut.conj f, 1, 1, 1) := by
  rw [map_inv, show ((MulAut.conj f)⁻¹, (1 : Λˣ × ℤˣ × ℤˣ)) = (MulAut.conj f, 1)⁻¹ from
    Prod.ext rfl inv_one.symm, inv_mul_eq_one]
  exact eq_comm

end Datum

open LoopParam in
/-- Ours: the group `GL(2, ℤ)`, with `ρ = (0 1; −1 1)`, `σ = (0 −1; 1 0)`, `τ = diag(−1, 1)` and
`ε₀^l = (1 l; 0 1)`, gives a `Datum`, for every invariant subgroup `H` of `SL(2, ℤ)`; so the
hypotheses of the structure are compatible. The pages have the profinite completion. -/
def glDatum (H : Subgroup (GL (Fin 2) ℤ)) (h1 : H ≤ (Matrix.GeneralLinearGroup.det).ker)
    (h2 : H.Normal) : Datum (GL (Fin 2) ℤ) ℤ where
  sg := Matrix.GeneralLinearGroup.det
  r := ⟨rho 1 (-1) 1, Units.ext ((det_rho _ _ _).trans (by simp))⟩
  s := ⟨sigma 1 (-1) 1, Units.ext ((det_rho _ _ _).trans (by simp))⟩
  t := bor (-1) 0
  H := H
  H_le := h1
  H_normal := h2
  sg_t := det_bor _ _
  t_sq := by decide +kernel
  t_s := by decide +kernel
  t_r := by decide +kernel
  s_sq x := by
    have : (sigma 1 (-1) (1 : ℤ)) ^ 2 = scal (-1) := by decide +kernel
    change (sigma 1 (-1) (1 : ℤ)) ^ 2 * x = x * (sigma 1 (-1) (1 : ℤ)) ^ 2
    rw [this, scal_comm]
  s_four := by decide +kernel
  e := {
    toFun := fun l => ⟨bor 1 l.toAdd, det_bor _ _⟩
    map_one' := Subtype.ext (Units.ext (by simp [bor, Matrix.one_fin_two]))
    map_mul' := fun a b => Subtype.ext (Units.ext (by simp [bor, add_comm])) }
  t_e l := by
    rw [mul_inv_eq_iff_eq_mul]
    exact Units.ext (by simp [bor])

/-! ## Page 580: stability of `Π̂` -/

/-- Page 580: let `u` be an automorphism of the topological group `𝔊⁺` such that `u(ρ)` is conjugate
to `ρ` or `ρ⁻¹` and `u(ℓ₀)` is in `Π̂` (it is `ℓ₀^μ`). Then `u` sends `Π̂` into itself,
`Π̂` being the closed subgroup generated by `ℓ₀`, `ℓ₁ = ρ(ℓ₀)` and `ℓ_∞ = −(ℓ₁ℓ₀)⁻¹`, supposed
invariant. Here `c` is the central element `−1 = ρ³`, of square 1. -/
@[montpellier "140-3, 580"]
theorem stable_Pi {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (r l c : E) (hc : ∀ x, c * x = x * c) (hr : r ^ 3 = c) (hc2 : c ^ 2 = 1) (P : Subgroup E)
    (hP : P = (Subgroup.closure {l, r * l * r⁻¹, c * (r * l * r⁻¹ * l)⁻¹}).topologicalClosure)
    (hn : P.Normal) (u : E ≃* E) (hu : Continuous u) (h0 : u l ∈ P)
    (h1 : ∃ f, u r = f * r * f⁻¹ ∨ u r = f * r⁻¹ * f⁻¹) {x : E} (hx : x ∈ P) : u x ∈ P := by
  have hin {y : E} (hy : y ∈ ({l, r * l * r⁻¹, c * (r * l * r⁻¹ * l)⁻¹} : Set E)) : y ∈ P := by
    rw [hP]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hy)
  have hl1 : u (r * l * r⁻¹) ∈ P := by
    rw [map_mul, map_mul, map_inv]
    exact hn.conj_mem _ h0 _
  have huc : u c = c := by
    have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_left (by rw [← sq, hc2])
    rw [← hr, map_pow]
    obtain ⟨f, h | h⟩ := h1
    · rw [h, conj_pow, hr, ← hc, mul_inv_cancel_right]
    · rw [h, conj_pow, inv_pow, hr, hci, ← hc, mul_inv_cancel_right]
  have hcP : c ∈ P := by
    have h2 := mul_mem (hin (by simp : c * (r * l * r⁻¹ * l)⁻¹ ∈ _))
      (mul_mem (hin (by simp : r * l * r⁻¹ ∈ _)) (hin (by simp : l ∈ _)))
    rwa [inv_mul_cancel_right] at h2
  have hcl : IsClosed (P : Set E) := by
    rw [hP]
    exact Subgroup.isClosed_topologicalClosure _
  have key : (Subgroup.closure
      {l, r * l * r⁻¹, c * (r * l * r⁻¹ * l)⁻¹}).topologicalClosure ≤ P.comap u.toMonoidHom := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (hcl.preimage hu)
    rintro y (rfl | rfl | rfl)
    · exact h0
    · exact hl1
    · change u (c * (r * l * r⁻¹ * l)⁻¹) ∈ P
      rw [map_mul, huc, map_inv, map_mul]
      exact mul_mem hcP (inv_mem (mul_mem hl1 h0))
  exact key (hP ▸ hx)

/-! ## Pages 638 to 640: what normalises `ℳ^!_0` -/

/-- The properties used on pages 638 to 640. `B` is the group `ℳ`, `P0` its invariant subgroup `Π₀`,
`M0 = ℳ(0)·Π₀` the subgroup `ℳ^!_0`, `X = 𝔊⁺`, `c = −1`, with the signs `sg` on `𝔊⁺` and `ε₂` on
`ℳ^!_0`; the last field is the congruence (*) of page 638, `[x, u] ≡ sg(x)^{ν₂(u)}` modulo `Π₀`. -/
structure StarDatum (B : Type*) [Group B] where
  /-- `Π₀`. -/
  P0 : Subgroup B
  P0_normal : P0.Normal
  /-- `ℳ^!_0`. -/
  M0 : Subgroup B
  P0_le : P0 ≤ M0
  /-- `−1`. -/
  c : B
  c_notMem : c ∉ M0
  /-- `𝔊⁺`. -/
  X : Subgroup B
  /-- The signature. -/
  sg : X →* ℤˣ
  /-- `ε₂`. -/
  e2 : M0 →* ℤˣ
  e2_P0 : ∀ x : M0, (x : B) ∈ P0 → e2 x = 1
  star : ∀ (x : X) (u : M0), ∃ p ∈ P0,
    (x : B) * u * (x : B)⁻¹ * (u : B)⁻¹ = (if sg x = 1 ∨ e2 u = 1 then 1 else c) * p

namespace StarDatum

variable {B : Type*} [Group B] (D : StarDatum B)

/-- The Lemme of page 638: for `x` in `𝔊⁺` and `u` in `ℳ^!_0`, the conditions a) `xux⁻¹ ∈ ℳ^!_0`,
b) `[x, u] ∈ Π₀`, c) `sg(x) = 1` or `ε₂(u) = 1` are equivalent. -/
@[montpellier "140-3, 638"]
theorem lemme (x : D.X) (u : D.M0) : List.TFAE [(x : B) * u * (x : B)⁻¹ ∈ D.M0,
    (x : B) * u * (x : B)⁻¹ * (u : B)⁻¹ ∈ D.P0, D.sg x = 1 ∨ D.e2 u = 1] := by
  obtain ⟨p, hp, h⟩ := D.star x u
  tfae_have 3 → 2 := by
    intro h3
    rw [h, ite_eq_left h3, one_mul]
    exact hp
  tfae_have 2 → 1 := by
    intro h2
    have := mul_mem (D.P0_le h2) u.property
    rwa [inv_mul_cancel_right] at this
  tfae_have 1 → 3 := by
    intro h1
    by_contra h3
    rw [ite_eq_right h3] at h
    refine D.c_notMem ?_
    rw [← mul_inv_eq_iff_eq_mul] at h
    rw [← h]
    exact mul_mem (mul_mem h1 (inv_mem u.property)) (inv_mem (D.P0_le hp))
  tfae_finish

lemma lemme_ac (x : D.X) (u : D.M0) : (x : B) * u * (x : B)⁻¹ ∈ D.M0 ↔
    D.sg x = 1 ∨ D.e2 u = 1 := (D.lemme x u).out 1 3

lemma lemme_bc (x : D.X) (u : D.M0) : (x : B) * u * (x : B)⁻¹ * (u : B)⁻¹ ∈ D.P0 ↔
    D.sg x = 1 ∨ D.e2 u = 1 := (D.lemme x u).out 2 3

/-- The Corollaire 1 of page 639: `x` in `𝔊⁺` normalises `ℳ^!_0` if and only if `sg(x) = 1`. The
hypothesis is that `ε₂` takes the value `−1` on `ℳ^!_0`. -/
@[montpellier "140-3, 639"]
theorem normalizes_iff (h : ∃ u, D.e2 u = -1) (x : D.X) :
    (∀ u : B, u ∈ D.M0 ↔ (x : B) * u * (x : B)⁻¹ ∈ D.M0) ↔ D.sg x = 1 := by
  constructor
  · intro hx
    obtain ⟨u, hu⟩ := h
    refine ((D.lemme_ac x u).1 ((hx u).1 u.property)).resolve_right ?_
    rw [hu]
    decide
  · intro hx u
    refine ⟨fun hu => (D.lemme_ac x ⟨u, hu⟩).2 (.inl hx), fun hu => ?_⟩
    have := (D.lemme_ac x⁻¹ ⟨_, hu⟩).2 (.inl (by rw [map_inv, hx, inv_one]))
    simpa [mul_assoc] using this

lemma e2_eq {x y : D.M0} (h : (x : B) * (y : B)⁻¹ ∈ D.P0) : D.e2 x = D.e2 y := by
  have := D.e2_P0 (x * y⁻¹) h
  rwa [map_mul, map_inv, mul_inv_eq_one] at this

/-- The Corollaire 2 of page 639: `ℳ''^!_0`, the kernel of `ε₂` in `ℳ^!_0`, is normalised by
`𝔊⁺`. -/
@[montpellier "140-3, 639"]
theorem normalizes_ker (x : D.X) {u : B} (hu : u ∈ D.e2.ker.map D.M0.subtype) :
    (x : B) * u * (x : B)⁻¹ ∈ D.e2.ker.map D.M0.subtype := by
  obtain ⟨v, hv, rfl⟩ := hu
  have h2 := (D.lemme_bc x v).2 (.inr hv)
  exact ⟨⟨_, (D.lemme_ac x v).2 (.inr hv)⟩, (D.e2_eq (y := v) h2).trans hv, rfl⟩

variable {t : B} (ht : t ∈ D.M0) {s : D.X} (hs : D.sg s = -1)

include ht hs

/-- (42) of page 640, with the correction of the header: let `τ` be in `ℳ^!_0`, `σ` in `𝔊⁺` of sign
`−1` and `τ' = τσ`. For `x` in `ℳ^!_0`, the conditions `τ'(x) ≡ τ(x)` modulo `Π₀`,
`τ'(x) ∈ ℳ^!_0` and `ε₂(x) = 1` are equivalent. -/
@[montpellier "140-3, 640"]
theorem eq_42 (x : D.M0) : List.TFAE [(t * s) * x * (t * s)⁻¹ * (t * x * t⁻¹)⁻¹ ∈ D.P0,
    (t * s) * x * (t * s)⁻¹ ∈ D.M0, D.e2 x = 1] := by
  have hn := D.P0_normal
  have e1 : (t * s) * x * (t * s)⁻¹ * (t * x * t⁻¹)⁻¹ =
      t * ((s : B) * x * (s : B)⁻¹ * (x : B)⁻¹) * t⁻¹ := by group
  have e2 : (t * s) * x * (t * s)⁻¹ = t * ((s : B) * x * (s : B)⁻¹) * t⁻¹ := by group
  have h3 : D.sg s = 1 ∨ D.e2 x = 1 ↔ D.e2 x = 1 := by
    rw [hs]
    exact or_iff_right (by decide)
  tfae_have 1 ↔ 3 := by
    rw [e1, ← h3, ← D.lemme_bc]
    exact ⟨fun h => by simpa [mul_assoc] using hn.conj_mem _ h t⁻¹, fun h => hn.conj_mem _ h _⟩
  tfae_have 2 ↔ 3 := by
    rw [e2, ← h3, ← D.lemme_ac, Subgroup.mul_mem_cancel_right _ (inv_mem ht),
      Subgroup.mul_mem_cancel_left _ ht]
  tfae_finish

lemma eq_42_ac (x : D.M0) : (t * s) * x * (t * s)⁻¹ * (t * x * t⁻¹)⁻¹ ∈ D.P0 ↔ D.e2 x = 1 :=
  (D.eq_42 ht hs x).out 1 3

lemma eq_42_bc (x : D.M0) : (t * s) * x * (t * s)⁻¹ ∈ D.M0 ↔ D.e2 x = 1 :=
  (D.eq_42 ht hs x).out 2 3

/-- (43) of page 640: let `Z` be a subgroup normalised by `τ'` (on the page `Z_ρ`). For `x` in
`Z ∩ ℳ^!_0`, `τ'(x)` is in `Z ∩ ℳ^!_0` if and only if `ε₂(x) = 1`. -/
@[montpellier "140-3, 640"]
theorem eq_43 {Z : Subgroup B} (hZ : ∀ x ∈ Z, (t * s) * x * (t * s)⁻¹ ∈ Z) (x : D.M0)
    (hx : (x : B) ∈ Z) : (t * s) * x * (t * s)⁻¹ ∈ Z ⊓ D.M0 ↔ D.e2 x = 1 := by
  rw [Subgroup.mem_inf, and_iff_right (hZ _ hx)]
  exact D.eq_42_bc ht hs x

/-- The Corollaire of page 640, first part: `Z^!_{ρ,0} = Z_ρ ∩ ℳ^!_0` is not normalised by `τ'`, if
`ε₂` takes the value `−1` on it. -/
@[montpellier "140-3, 640"]
theorem not_normalized {Z : Subgroup B} (hZ : ∀ x ∈ Z, (t * s) * x * (t * s)⁻¹ ∈ Z)
    (h : ∃ x : D.M0, (x : B) ∈ Z ∧ D.e2 x = -1) :
    ¬∀ x ∈ Z ⊓ D.M0, (t * s) * x * (t * s)⁻¹ ∈ Z ⊓ D.M0 := by
  obtain ⟨x, hx, he⟩ := h
  intro hn
  have := (D.eq_43 ht hs hZ x hx).1 (hn x ⟨hx, x.property⟩)
  rw [he] at this
  exact absurd this (by decide)

/-- The Corollaire of page 640, second part: `Z_ρ ∩ ℳ''^!_0` is normalised by `τ'`. -/
@[montpellier "140-3, 640"]
theorem normalized {Z : Subgroup B} (hZ : ∀ x ∈ Z, (t * s) * x * (t * s)⁻¹ ∈ Z) {x : B}
    (hx : x ∈ Z ⊓ D.e2.ker.map D.M0.subtype) :
    (t * s) * x * (t * s)⁻¹ ∈ Z ⊓ D.e2.ker.map D.M0.subtype := by
  obtain ⟨hx, y, hy, rfl⟩ := hx
  refine ⟨hZ _ hx, ?_⟩
  have hy' : D.e2 y = 1 := hy
  refine ⟨⟨_, (D.eq_42_bc ht hs y).2 hy'⟩, ?_, rfl⟩
  have h1 := D.e2_eq (x := ⟨_, (D.eq_42_bc ht hs y).2 hy'⟩) (y := ⟨t, ht⟩ * y * ⟨t, ht⟩⁻¹)
    ((D.eq_42_ac ht hs y).2 hy')
  refine h1.trans ?_
  rw [map_mul, map_mul, map_inv, hy', mul_one, mul_inv_cancel]

end StarDatum

/-! ## Page 617: the section `N^{*!}_{ρ0}` -/

/-- The properties used for the Proposition of page 617. `B` is `ℳ`, `X = 𝔊⁺`, `P = Π̂`, `P0 = Π₀`,
`M0 = ℳ^!_0`; `r = ρ` and `r' = τ(ρ)`; `ε₃` is the sign of `ℳ`, trivial on `𝔊⁺`. The field `eq_38`
is the first formula (38) of page 581: for `u` in `ℳ^!_0`, `u(ρ)` is conjugate under `Π₀` to `ρ` or
`τ(ρ)`, according to `ε₃(u)`. -/
structure SecDatum (B : Type*) [Group B] where
  /-- `𝔊⁺`. -/
  X : Subgroup B
  X_normal : X.Normal
  /-- `Π̂`. -/
  P : Subgroup B
  /-- `Π₀`. -/
  P0 : Subgroup B
  P0_le_X : P0 ≤ X
  /-- `ℳ^!_0`. -/
  M0 : Subgroup B
  P0_le : P0 ≤ M0
  inf_eq : M0 ⊓ X = P0
  /-- `ρ`. -/
  r : B
  /-- `τ(ρ)`. -/
  r' : B
  /-- `ε₃`. -/
  e3 : B →* ℤˣ
  e3_X : ∀ x ∈ X, e3 x = 1
  /-- `ℳ^!` acts trivially on `𝔊⁺/Π̂ = 𝔖₃`. -/
  trivial_mod : ∀ u ∈ M0, u * r * u⁻¹ * r⁻¹ ∈ P
  /-- The image of `ρ` in `𝔖₃` is not of order 2. -/
  r_sq : r ^ 2 ∉ P
  /-- `ρ` and `ρ⁻¹` are not conjugate under `𝔊⁺`, page 580; and `τ(ρ)` is conjugate to `ρ⁻¹`. -/
  not_conj : ∀ x ∈ X, x * r' * x⁻¹ ≠ r
  /-- The centraliser of `ρ` in `𝔊⁺` is `L_ρ`, which meets `Π₀` in `{1}`. -/
  centr : ∀ x ∈ P0, x * r = r * x → x = 1
  eq_38 : ∀ u ∈ M0, ∃ a ∈ P0, u * r * u⁻¹ = a * (if e3 u = 1 then r else r') * a⁻¹

namespace SecDatum

variable {B : Type*} [Group B] (D : SecDatum B)

/-- `N^{*!}_{ρ0} = N*_ρ ∩ ℳ^!_0`, (141) of page 616: the `v` in `ℳ^!_0` that normalise the group
`L_ρ` generated by `ρ`, that is such that `v(ρ) = ρ` or `ρ⁻¹` (`ρ` is of order 6). -/
@[montpellier "140-3, 616"]
def Nset : Set B := {v | v ∈ D.M0 ∧ (v * D.r * v⁻¹ = D.r ∨ v * D.r * v⁻¹ = D.r⁻¹)}

/-- The Corollaire of page 617: `N^{*!}_{ρ0}` is contained in the centraliser of `ρ`; and `ε₃ = 1`
on it, as the Proposition says. -/
@[montpellier "140-3, 617"]
theorem commute_of_mem {v : B} (hv : v ∈ D.Nset) : v * D.r * v⁻¹ = D.r ∧ D.e3 v = 1 := by
  obtain ⟨h0, h⟩ := hv
  have h1 : v * D.r * v⁻¹ = D.r := by
    refine h.resolve_right fun h => D.r_sq ?_
    have : (v * D.r * v⁻¹ * D.r⁻¹)⁻¹ ∈ D.P := inv_mem (D.trivial_mod v h0)
    rw [h] at this
    convert this using 1
    group
  refine ⟨h1, ?_⟩
  obtain ⟨a, ha, h2⟩ := D.eq_38 v h0
  by_contra h3
  rw [ite_eq_right h3, h1] at h2
  exact D.not_conj a (D.P0_le_X ha) h2.symm

/-- The Proposition of page 617, first part: `N^{*!}_{ρ0} → γ_{ρ,σ} = ℳ/𝔊⁺` is injective. -/
@[montpellier "140-3, 617"]
theorem inj {v w : B} (hv : v ∈ D.Nset) (hw : w ∈ D.Nset) (h : v⁻¹ * w ∈ D.X) : v = w := by
  have h0 : v⁻¹ * w ∈ D.P0 := by
    rw [← D.inf_eq]
    exact Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hv.1) hw.1, h⟩
  have e1 := mul_inv_eq_iff_eq_mul.1 (D.commute_of_mem hv).1
  have e2 := mul_inv_eq_iff_eq_mul.1 (D.commute_of_mem hw).1
  refine inv_mul_eq_one.1 (D.centr _ h0 ?_)
  rw [mul_assoc, e2, ← mul_assoc, ← mul_assoc, mul_left_inj, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    e1, mul_inv_cancel_right]

/-- The Proposition of page 617, second part: the image of `N^{*!}_{ρ0} → ℳ/𝔊⁺` contains the classes
on which `ε₃ = 1`; by `commute_of_mem` it is formed of them. It is used that every class has an
element in `ℳ^!_0`. -/
@[montpellier "140-3, 617"]
theorem exists_section {g : B} (hg : ∃ u ∈ D.M0, u⁻¹ * g ∈ D.X) (h3 : D.e3 g = 1) :
    ∃ v ∈ D.Nset, v⁻¹ * g ∈ D.X := by
  obtain ⟨u, hu, h⟩ := hg
  have hu3 : D.e3 u = 1 := by
    have := D.e3_X _ h
    rwa [map_mul, map_inv, h3, mul_one, inv_eq_one] at this
  obtain ⟨a, ha, h2⟩ := D.eq_38 u hu
  rw [ite_eq_left hu3] at h2
  have hn : u⁻¹ * a * u ∈ D.X := by
    simpa using D.X_normal.conj_mem _ (D.P0_le_X ha) u⁻¹
  refine ⟨a⁻¹ * u, ⟨mul_mem (inv_mem (D.P0_le ha)) hu, .inl ?_⟩, ?_⟩
  · calc _ = a⁻¹ * (u * D.r * u⁻¹) * a := by group
      _ = _ := by
        rw [h2]
        group
  · rw [show (a⁻¹ * u)⁻¹ * g = u⁻¹ * a * u * (u⁻¹ * g) by group]
    exact mul_mem hn h

end SecDatum

end Grothendieck.Folder140_3.ZSubgroup
