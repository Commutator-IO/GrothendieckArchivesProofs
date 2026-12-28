/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder140_3SectionGroup
import Grothendieck.Attr

/-!
# Folder 140-3, pages 646 to 649: the group `ℳ_{ρ,σ}` and its subgroup `ℳ^♮_{ρ,σ}`

The group `ℳ` is given, as in `Folder140_3SectionGroup`, by a structure `Univ` on an abstract group;
it is not constructed. The group `γ_{ρ,σ}` is `ℳ/𝔊⁺^`, and `G_{ρ,σ}` is `ℳ` itself, (49). The fibre
products over `γ_{ρ,σ}` are subgroups of `ℳ × ℳ × ℳ`, or of `ℳ × ℳ`.

## Results

* `Mrs`, `Mnat`: the groups `ℳ_{ρ,σ} = N*_ρ ×_γ N*_σ ×_γ G_{ρ,σ}`, (48), and
  `ℳ^♮_{ρ,σ} = N^?_ρ ×_γ Z^!_{σ0} ×_γ G_{ρ,σ}`, (53);
* `eq_51`; `eq_52` for the first isomorphism of (52); the second line of (52) is `Univ.eq_22`;
* `central_54`, `Mnat_inf`: the subgroup `μ × μ × μ` of (54) is central, and it meets `ℳ^♮` in
  `μ × 1 × μ`;
* `eq_55`: the exact sequence `1 → μ_ρ → ℳ^♮ → G_{ρ,σ} → 1`; `iso_56`: `ℳ ≃ ℳ^♮/μ_ρ`;
* `eq_57`: the kernels of `ℳ^♮ → γ` and of `ℳ_{ρ,σ} → γ`;
* `Grs`, `Gnat`, `eq_59`, `eq_60`: the groups `Γ_{ρ,σ} = N*_ρ ×_γ N*_σ`, `Γ^♮`, and the
  decomposition `Γ_{ρ,σ} = Γ^♮·(L_ρ × L_σ)` with `Γ^♮ ∩ (L_ρ × L_σ) = μ_ρ`.

## Where the pages differ from the computation

* Page 646, (50): `N^?_ρ` is said to be in `N*_σ`; it is in `N*_ρ`.
* Page 647: the intersection of `ℳ^♮` with `μ × μ × μ` is written `1 × μ × μ`. It is `μ × 1 × μ`
  (`Mnat_inf`): by (51), `N^?_ρ` contains `μ` and `Z^!_{σ0}` meets it in 1. The rest of the page
  uses the right one, with `μ_ρ = μ × 1`.
* Page 648: the image of `𝔊⁺^` is written as a quotient by `μ_σ`; it is by `μ_ρ`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').
-/

@[expose] public section

namespace Grothendieck.Folder140_3.SectionGroup.Univ

variable {M : Type*} [Group M] (D : Univ M)

/-- `ℳ → γ_{ρ,σ} = ℳ/𝔊⁺^`, (49) of page 646. -/
@[montpellier "140-3, 646"]
abbrev q : M →* M ⧸ D.G := QuotientGroup.mk' D.G

lemma q_eq_one {x : M} : D.q x = 1 ↔ x ∈ D.G := QuotientGroup.eq_one_iff x

/-- For subgroups `A`, `B` of `ℳ`, the group `A ×_γ B`. -/
def fib (A B : Subgroup M) : Subgroup (M × M) where
  carrier := {p | p.1 ∈ A ∧ p.2 ∈ B ∧ D.q p.1 = D.q p.2}
  one_mem' := ⟨one_mem _, one_mem _, rfl⟩
  mul_mem' {p p'} h h' := ⟨mul_mem h.1 h'.1, mul_mem h.2.1 h'.2.1, by
    change D.q (p.1 * p'.1) = D.q (p.2 * p'.2)
    rw [map_mul, map_mul, h.2.2, h'.2.2]⟩
  inv_mem' {p} h := ⟨inv_mem h.1, inv_mem h.2.1, by
    change D.q p.1⁻¹ = D.q p.2⁻¹
    rw [map_inv, map_inv, h.2.2]⟩

/-- For subgroups `A`, `B` of `ℳ`, the group `A ×_γ B ×_γ ℳ`. -/
def fib3 (A B : Subgroup M) : Subgroup (M × M × M) where
  carrier := {p | (p.1, p.2.1) ∈ D.fib A B ∧ D.q p.1 = D.q p.2.2}
  one_mem' := ⟨one_mem _, rfl⟩
  mul_mem' {p p'} h h' := ⟨mul_mem h.1 h'.1, by
    change D.q (p.1 * p'.1) = D.q (p.2.2 * p'.2.2)
    rw [map_mul, map_mul, h.2, h'.2]⟩
  inv_mem' {p} h := ⟨inv_mem h.1, by
    change D.q p.1⁻¹ = D.q p.2.2⁻¹
    rw [map_inv, map_inv, h.2]⟩

/-- `ℳ_{ρ,σ} = N*_ρ ×_γ N*_σ ×_γ G_{ρ,σ}`, (48) of page 646. -/
@[montpellier "140-3, 646"]
def Mrs : Subgroup (M × M × M) := D.fib3 D.Nr D.Ns

/-- `ℳ^♮_{ρ,σ} = N^?_ρ ×_γ Z^!_{σ0} ×_γ G_{ρ,σ}`, (53) of page 647, with `Z^!_{σ0} = ℳ(1/2)`. -/
@[montpellier "140-3, 647"]
def Mnat : Subgroup (M × M × M) := D.fib3 D.Nq D.Mhalf

/-- `ℳ^♮_{ρ,σ} ⊂ ℳ_{ρ,σ}`. -/
lemma Mnat_le : D.Mnat ≤ D.Mrs := fun _ h =>
  ⟨⟨D.Nq_le h.1.1, (inf_le_left : D.Mhalf ≤ D.Ns) h.1.2.1, h.1.2.2⟩, h.2⟩

lemma z_mem_Nq : D.z ∈ D.Nq :=
  (D.eq_22.1.symm ▸ Subgroup.mem_zpowers D.z : D.z ∈ D.Nq ⊓ D.G).1

lemma z_mem_G : D.z ∈ D.G := D.P_le_G D.z_mem_P

lemma mu_le_G : Subgroup.zpowers D.z ≤ D.G := (Subgroup.zpowers_le).2 D.z_mem_G

/-- (51) of page 646. -/
@[montpellier "140-3, 646"]
theorem eq_51 : D.Mhalf ⊓ Subgroup.zpowers D.z = ⊥ ∧ Subgroup.zpowers D.z ≤ D.Nq := by
  refine ⟨?_, (Subgroup.zpowers_le).2 D.z_mem_Nq⟩
  rw [eq_bot_iff, ← D.eq_10.1]
  exact inf_le_inf_left _ D.mu_le_G

/-- The first line of (52), page 646: `Z^!_{σ0} → γ_{ρ,σ}` is an isomorphism. -/
@[montpellier "140-3, 646"]
theorem eq_52 : Function.Bijective (D.q.comp D.Mhalf.subtype) := by
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have : (x : M) ∈ D.Mhalf ⊓ D.G := ⟨x.property, D.q_eq_one.1 hx⟩
    rw [D.eq_10.1] at this
    exact Subtype.ext this
  · intro y
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective _ y
    obtain ⟨h, hh, g, hg, rfl⟩ := D.eq_10.2 m
    refine ⟨⟨h, hh⟩, ?_⟩
    change D.q h = D.q (h * g)
    rw [map_mul, D.q_eq_one.2 hg, mul_one]

/-- (54) of page 647: `μ × μ × μ` is a central subgroup of `ℳ_{ρ,σ}`. -/
@[montpellier "140-3, 647"]
theorem central_54 : (Subgroup.zpowers D.z).prod ((Subgroup.zpowers D.z).prod
      (Subgroup.zpowers D.z)) ≤ D.Mrs ∧
    ∀ p ∈ (Subgroup.zpowers D.z).prod ((Subgroup.zpowers D.z).prod (Subgroup.zpowers D.z)),
      ∀ x, p * x = x * p := by
  have hc : ∀ e ∈ Subgroup.zpowers D.z, ∀ m, e * m = m * e := by
    intro e he m
    rcases D.mem_zpowers_z.1 he with rfl | rfl
    · rw [one_mul, mul_one]
    · exact D.z_central m
  refine ⟨fun p ⟨h1, h2, h3⟩ => ⟨⟨?_, ?_, ?_⟩, ?_⟩, fun p ⟨h1, h2, h3⟩ x =>
    Prod.ext (hc _ h1 _) (Prod.ext (hc _ h2 _) (hc _ h3 _))⟩
  · exact D.Nq_le (D.eq_51.2 h1)
  · exact (Subgroup.zpowers_le).2 (pow_mem D.s_mem 2 : D.z ∈ D.Ns) h2
  · exact (D.q_eq_one.2 (D.mu_le_G h1)).trans (D.q_eq_one.2 (D.mu_le_G h2)).symm
  · exact (D.q_eq_one.2 (D.mu_le_G h1)).trans (D.q_eq_one.2 (D.mu_le_G h3)).symm

/-- Page 647, with the correction of the header: `ℳ^♮` meets `μ × μ × μ` in `μ × 1 × μ`. -/
@[montpellier "140-3, 647"]
theorem Mnat_inf : D.Mnat ⊓ (Subgroup.zpowers D.z).prod ((Subgroup.zpowers D.z).prod
      (Subgroup.zpowers D.z)) =
    (Subgroup.zpowers D.z).prod ((⊥ : Subgroup M).prod (Subgroup.zpowers D.z)) := by
  refine le_antisymm ?_ ?_
  · rintro p ⟨h, h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    rw [← D.eq_51.1]
    exact ⟨h.1.2.1, h2⟩
  · rintro p ⟨h1, h2, h3⟩
    have h2' : p.2.1 = 1 := h2
    refine ⟨⟨⟨D.eq_51.2 h1, ?_, ?_⟩, ?_⟩, h1, ?_, h3⟩
    · rw [h2']
      exact one_mem _
    · change D.q p.1 = D.q p.2.1
      rw [h2', map_one, D.q_eq_one.2 (D.mu_le_G h1)]
    · exact (D.q_eq_one.2 (D.mu_le_G h1)).trans (D.q_eq_one.2 (D.mu_le_G h3)).symm
    · rw [h2']
      exact one_mem _

/-- The projection of `ℳ^♮` on `G_{ρ,σ}`. -/
def prG : D.Mnat →* M :=
  ((MonoidHom.snd M M).comp (MonoidHom.snd M (M × M))).comp D.Mnat.subtype

/-- `μ_ρ`, the subgroup `μ × 1 × 1` of `ℳ^♮`. -/
@[montpellier "140-3, 647"]
def muR : Subgroup D.Mnat := ((Subgroup.zpowers D.z).prod ⊥).subgroupOf D.Mnat

/-- (55) of page 647: `1 → μ_ρ → ℳ^♮_{ρ,σ} → G_{ρ,σ} → 1` is exact. -/
@[montpellier "140-3, 647"]
theorem eq_55 : Function.Surjective D.prG ∧ D.prG.ker = D.muR := by
  constructor
  · intro m
    obtain ⟨a, ha, g, hg, h1⟩ := D.eq_22.2 m
    obtain ⟨b, hb, g', hg', h2⟩ := D.eq_10.2 m
    have e1 : D.q a = D.q m := by rw [h1, map_mul, D.q_eq_one.2 hg, mul_one]
    have e2 : D.q b = D.q m := by rw [h2, map_mul, D.q_eq_one.2 hg', mul_one]
    exact ⟨⟨(a, b, m), ⟨⟨ha, hb, e1.trans e2.symm⟩, e1⟩⟩, rfl⟩
  · ext ⟨p, h⟩
    constructor
    · intro hp
      have hp : p.2.2 = 1 := hp
      have h1 : D.q p.1 = 1 := by rw [show D.q p.1 = D.q p.2.2 from h.2, hp, map_one]
      have h2 : D.q p.2.1 = 1 := (show D.q p.1 = D.q p.2.1 from h.1.2.2).symm.trans h1
      have h3 : p.2.1 ∈ D.Mhalf ⊓ D.G := ⟨h.1.2.1, D.q_eq_one.1 h2⟩
      rw [D.eq_10.1] at h3
      have h4 : p.1 ∈ D.Nq ⊓ D.G := ⟨h.1.1, D.q_eq_one.1 h1⟩
      rw [D.eq_22.1] at h4
      exact ⟨h4, Prod.ext h3 hp⟩
    · rintro ⟨-, hp⟩
      exact congrArg Prod.snd (hp : p.2 = 1)

instance : D.muR.Normal := D.eq_55.2 ▸ MonoidHom.normal_ker _

/-- (56) of page 648: `ℳ^♮_{ρ,σ}/μ_ρ ≃ ℳ`. -/
@[montpellier "140-3, 648"]
noncomputable def iso_56 : D.Mnat ⧸ D.muR ≃* M :=
  (QuotientGroup.quotientMulEquivOfEq D.eq_55.2.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective D.prG D.eq_55.1)

/-- `iso_56` is induced by the third projection. -/
@[montpellier "140-3, 648"]
theorem iso_56_mk (x : D.Mnat) : D.iso_56 (QuotientGroup.mk x) = x.val.2.2 := rfl

/-- (57) of page 648: the kernel of `ℳ^♮_{ρ,σ} → γ_{ρ,σ}` is `μ_ρ × 1 × 𝔊⁺_{ρ,σ}`, that of
`ℳ_{ρ,σ} → γ_{ρ,σ}` is `L_ρ × L_σ × 𝔊⁺_{ρ,σ}`; both homomorphisms are surjective. -/
@[montpellier "140-3, 648"]
theorem eq_57 :
    (∀ p, p ∈ D.Mnat ∧ D.q p.2.2 = 1 ↔ p ∈
      (Subgroup.zpowers D.z).prod ((⊥ : Subgroup M).prod D.G)) ∧
    (∀ p, p ∈ D.Mrs ∧ D.q p.2.2 = 1 ↔
      p ∈ (Subgroup.zpowers (D.r : M)).prod ((Subgroup.zpowers (D.s : M)).prod D.G)) ∧
    ∀ c : M ⧸ D.G, ∃ p ∈ D.Mnat, D.q p.2.2 = c := by
  have key (A B A' B' : Subgroup M) (hA : A ⊓ D.G = A') (hB : B ⊓ D.G = B') (p : M × M × M) :
      p ∈ D.fib3 A B ∧ D.q p.2.2 = 1 ↔ p ∈ A'.prod (B'.prod D.G) := by
    subst hA hB
    constructor
    · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
      have h6 : D.q p.1 = 1 := h4.trans h5
      have h7 : D.q p.2.1 = 1 := h3.symm.trans h6
      exact ⟨⟨h1, D.q_eq_one.1 h6⟩, ⟨h2, D.q_eq_one.1 h7⟩, D.q_eq_one.1 h5⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
      have e1 := D.q_eq_one.2 h2
      have e2 := D.q_eq_one.2 h4
      have e3 := D.q_eq_one.2 h5
      exact ⟨⟨⟨h1, h3, e1.trans e2.symm⟩, e1.trans e3.symm⟩, e3⟩
  refine ⟨key _ _ _ _ D.eq_22.1 D.eq_10.1, key _ _ _ _ D.eq_14.1 D.eq_7.1, fun c => ?_⟩
  obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective _ c
  obtain ⟨⟨p, hp⟩, rfl⟩ := D.eq_55.1 m
  exact ⟨p, hp, rfl⟩

/-! ### The groups `Γ_{ρ,σ}` and `Γ^♮_{ρ,σ}` -/

/-- `Γ_{ρ,σ} = N*_ρ ×_γ N*_σ`; see `Grs_eq`. -/
def Grs : Subgroup (M × M) := D.fib D.Nr D.Ns

/-- `Γ^♮_{ρ,σ} = N^?_ρ ×_γ Z^!_{σ0}`; see `Grs_eq`. -/
def Gnat : Subgroup (M × M) := D.fib D.Nq D.Mhalf

/-- The projection of `ℳ × ℳ × ℳ` on the first two factors. -/
def pr12 : M × M × M →* M × M :=
  (MonoidHom.fst M (M × M)).prod ((MonoidHom.fst M M).comp (MonoidHom.snd M (M × M)))

/-- Page 648, margin: `Γ_{ρ,σ} = ℳ_{ρ,σ}/𝔊⁺_{ρ,σ}` and `Γ^♮_{ρ,σ} = ℳ^♮_{ρ,σ}/𝔊⁺_{ρ,σ}`: they are
the images of `ℳ_{ρ,σ}` and `ℳ^♮_{ρ,σ}` by the projection on the first two factors, whose kernel on
each of them is `1 × 1 × 𝔊⁺^`. -/
@[montpellier "140-3, 648"]
theorem Grs_eq : D.Mrs.map pr12 = D.Grs ∧ D.Mnat.map pr12 = D.Gnat ∧
    ∀ p ∈ D.Mrs, pr12 p = 1 ↔ p.1 = 1 ∧ p.2.1 = 1 ∧ p.2.2 ∈ D.G := by
  have key (A B : Subgroup M) : (D.fib3 A B).map pr12 = D.fib A B := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.1
    · intro h
      exact ⟨(p.1, p.2, p.1), ⟨h, rfl⟩, rfl⟩
  refine ⟨key _ _, key _ _, fun p hp => ⟨fun h => ?_, fun h => Prod.ext h.1 h.2.1⟩⟩
  have h1 : p.1 = 1 := congrArg Prod.fst h
  refine ⟨h1, congrArg Prod.snd h, D.q_eq_one.1 ?_⟩
  rw [← show D.q p.1 = D.q p.2.2 from hp.2, h1, map_one]

/-- (59) of page 648: the kernel of `Γ_{ρ,σ} → γ_{ρ,σ}` is `L_ρ × L_σ`; the homomorphism
`Γ^♮_{ρ,σ} → γ_{ρ,σ}` is surjective, and its kernel, the intersection with `L_ρ × L_σ`, is
`μ_ρ × 1`. -/
@[montpellier "140-3, 648"]
theorem eq_59 : (∀ p, p ∈ D.Grs ∧ D.q p.1 = 1 ↔
      p ∈ (Subgroup.zpowers (D.r : M)).prod (Subgroup.zpowers (D.s : M))) ∧
    (∀ p, p ∈ D.Gnat ∧ D.q p.1 = 1 ↔ p ∈ (Subgroup.zpowers D.z).prod (⊥ : Subgroup M)) ∧
    ∀ c : M ⧸ D.G, ∃ p ∈ D.Gnat, D.q p.1 = c := by
  have key (A B A' B' : Subgroup M) (hA : A ⊓ D.G = A') (hB : B ⊓ D.G = B') (p : M × M) :
      p ∈ D.fib A B ∧ D.q p.1 = 1 ↔ p ∈ A'.prod B' := by
    subst hA hB
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨h1, D.q_eq_one.1 h4⟩, h2, D.q_eq_one.1 (h3.symm.trans h4)⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3, (D.q_eq_one.2 h2).trans (D.q_eq_one.2 h4).symm⟩, D.q_eq_one.2 h2⟩
  refine ⟨key _ _ _ _ D.eq_14.1 D.eq_7.1, key _ _ _ _ D.eq_22.1 D.eq_10.1, fun c => ?_⟩
  obtain ⟨p, hp, h⟩ := D.eq_57.2.2 c
  exact ⟨(p.1, p.2.1), hp.1, (show D.q p.1 = D.q p.2.2 from hp.2).trans h⟩

/-- (60) of page 649: `Γ_{ρ,σ} = Γ^♮_{ρ,σ}·(L_ρ × L_σ)` and `Γ^♮_{ρ,σ} ∩ (L_ρ × L_σ) = μ_ρ`; and
`L_ρ × L_σ` is invariant in `Γ_{ρ,σ}`. -/
@[montpellier "140-3, 649"]
theorem eq_60 : (∀ p ∈ D.Grs, ∃ x ∈ D.Gnat,
      ∃ y ∈ (Subgroup.zpowers (D.r : M)).prod (Subgroup.zpowers (D.s : M)), p = x * y) ∧
    D.Gnat ⊓ (Subgroup.zpowers (D.r : M)).prod (Subgroup.zpowers (D.s : M)) =
      (Subgroup.zpowers D.z).prod ⊥ ∧
    ∀ p ∈ D.Grs, ∀ y ∈ (Subgroup.zpowers (D.r : M)).prod (Subgroup.zpowers (D.s : M)),
      p * y * p⁻¹ ∈ (Subgroup.zpowers (D.r : M)).prod (Subgroup.zpowers (D.s : M)) := by
  obtain ⟨h1, h2, h3⟩ := D.eq_59
  have hle : D.Gnat ≤ D.Grs := fun _ h =>
    ⟨D.Nq_le h.1, (inf_le_left : D.Mhalf ≤ D.Ns) h.2.1, h.2.2⟩
  refine ⟨fun p hp => ?_, le_antisymm (fun p hp => ?_) fun p hp => ?_, fun p hp y hy => ?_⟩
  · obtain ⟨x, hx, e⟩ := h3 (D.q p.1)
    refine ⟨x, hx, x⁻¹ * p, (h1 _).1 ⟨mul_mem (inv_mem (hle hx)) hp, ?_⟩,
      (mul_inv_cancel_left _ _).symm⟩
    change D.q (x.1⁻¹ * p.1) = 1
    rw [map_mul, map_inv, e, inv_mul_cancel]
  · exact (h2 p).1 ⟨hp.1, ((h1 p).2 hp.2).2⟩
  · have := (h2 p).2 hp
    exact ⟨this.1, (h1 p).1 ⟨hle this.1, this.2⟩⟩
  · have h4 := (h1 y).2 hy
    refine (h1 _).1 ⟨conj_mem_of hp h4.1, ?_⟩
    change D.q (p.1 * y.1 * p.1⁻¹) = 1
    rw [map_mul, map_mul, h4.2, mul_one, map_inv, mul_inv_cancel]

end Grothendieck.Folder140_3.SectionGroup.Univ
