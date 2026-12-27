/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_3LoopAut
public import Grothendieck.GroupTheory.Folder140_3Phi
import Grothendieck.Attr

/-!
# Folder 140-3, pp. 58–63: when `φ̂` commutes with a loop automorphism

`E` is the profinite group presented by `σ² = ρ³ = 1`, the `𝔊̂⁺_{0,3}` of *La Longue Marche à
travers la théorie de Galois*, and `φ̂ : Π̂_{0,3} → E` the homomorphism `l_0 ↦ ε_0`, `l_1 ↦ σ_∞`,
`l_∞ ↦ ρ⁻¹`. Let `g_0 ∈ Π̂_{0,3}`, `γ ∈ Ẑ`, `p = 2γ + 1`, and let `u` be the endomorphism (15) of
page 58: `u(σ_∞) = σ_∞`, `u(ρ) = σ_∞(g_0) l_1^γ ρ(g_0)⁻¹ ρ`. Let `h_0 = σ_∞(g_0)⁻¹ g_0`. The pages
ask when there is `λ ∈ E` with `φ̂(u(x)) = λ u(φ̂(x)) λ⁻¹`, (20).

## What is proved

* `map_loops`: page 58, (11), the images of `l_0`, `l_1`, `l_∞`.
* `comm_iff_eq24`: pages 60–62, (20) holds for some `λ` if and only if there is `β ∈ Ẑ` with (24);
  the `λ` are given by (22). This is the proposition of page 62.
* `eq24_iff`: the margin (24 bis) of page 61, `φ̂(h_0) = σ_∞^i g_0 ε_0^β`.
* `eq24_iff_eq28`: page 62, the equivalence of (24) and (28), for a given `β`.
* `eq24_iff_eq30`: page 63, the equivalence of (24) and (30).
* `eq61`: page 82, (61).

That `u` be an automorphism is not used. `IsTriple.comm_iff` of `Folder140_3PhiNorm` is the
later form of the criterion, page 230, in terms of `ξ`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 58–63, 82; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Folder140_2 Equiv
open GTInvertibility (pow pow_mem_closedZpowers closedZpowers_pow)
open GTInvertibility renaming pow_one → hat_one, pow_add → hat_add, pow_mul → hat_mul,
  map_pow → map_hat, conj_pow → conj_hat

universe u

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [TotallyDisconnectedSpace E] {σ ρ : E} {θ : E →* Perm (ZMod 3)}

local notation "Ẑ" => GTInvertibility.ZHat

/-- The conjugate `k z k⁻¹` of an element `z` of `Π̂_{0,3}`. -/
def conjKer (k : E) (z : θ.ker) : θ.ker := ⟨k * z * k⁻¹, θ.normal_ker.conj_mem _ z.property k⟩

/-- Page 57, (8): `h_0 = σ_∞(g_0)⁻¹ g_0`, as an element of `Π̂_{0,3}`. -/
def hZero (σ : E) (g₀ : θ.ker) : θ.ker := (conjKer σ g₀)⁻¹ * g₀

/-- Pages 58 and 62, (11) and (29): `g_∞ = g_0 l_0^{-γ} ρ⁻¹(h_0)`. -/
noncomputable def gInf (h : IsProj σ ρ θ) (g₀ : θ.ker) (γ : Ẑ) : θ.ker :=
  g₀ * ⟨(pow ((σ * ρ) ^ 2) γ)⁻¹, by
    rw [MonoidHom.mem_ker, map_inv, theta_eq_one h (pow_mem_closedZpowers _ γ), inv_one]⟩ *
      conjKer ρ⁻¹ (hZero σ g₀)

/-- Page 58, (15): `u(σ_∞) = σ_∞` and `u(ρ) = g ρ`, `g = σ_∞(g_0) l_1^γ ρ(g_0)⁻¹`. -/
def IsU (σ ρ : E) (g₀ : θ.ker) (γ : Ẑ) (u : E →ₜ* E) : Prop :=
  u σ = σ ∧ u ρ = elemG σ ρ g₀ (pow ((σ * ρ) ^ 2) γ) * ρ

variable {h : IsProj σ ρ θ} {g₀ : θ.ker} {γ : Ẑ} {u : E →ₜ* E} {φ : θ.ker →ₜ* E}

lemma IsU.eps (hE : IsModularBasis σ ρ) (hu : IsU σ ρ g₀ γ u) :
    u (σ * ρ) = g₀ * pow (σ * ρ) (2 * γ + 1) * (g₀ : E)⁻¹ :=
  eps_eq hE u.toMonoidHom hu.1 hu.2

lemma IsU.theta (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) (hu : IsU σ ρ g₀ γ u) (e : E) :
    θ (u e) = θ e := by
  refine theta_comp hE h u (by rw [hu.1]) ?_ e
  have h1 : θ (σ * u ρ) = θ (σ * ρ) := by
    have h2 := congr_arg θ (hu.eps hE)
    rw [map_mul u, hu.1] at h2
    rw [h2, pow_eps, map_mul, map_mul, map_mul, map_inv, show θ g₀ = 1 from g₀.property,
      theta_eq_one h (pow_mem_closedZpowers _ γ), one_mul, one_mul, inv_one, mul_one]
  rw [map_mul, map_mul] at h1
  exact mul_left_cancel h1

/-- Page 58, (11): `u(l_0) = int(g_0)(l_0^p)`, `u(l_1) = int(σ_∞(g_0))(l_1^p)`,
`u(l_∞) = int(g_∞)(l_∞^p)`. -/
@[montpellier "140-3, 58"]
theorem map_loops (hE : IsModularBasis σ ρ) (hu : IsU σ ρ g₀ γ u) :
    u (h.loops 0) = g₀ * pow (h.loops 0 : E) (2 * γ + 1) * (g₀ : E)⁻¹ ∧
      u (h.loops 2) = conjKer σ g₀ * pow (h.loops 2 : E) (2 * γ + 1) * (conjKer σ g₀ : E)⁻¹ ∧
      u (h.loops 1) = gInf h g₀ γ * pow (h.loops 1 : E) (2 * γ + 1) * (gInf h g₀ γ : E)⁻¹ := by
  have hσi : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by rw [← sq, hE.sq])
  have h0 : u ((σ * ρ) ^ 2) = g₀ * pow ((σ * ρ) ^ 2) (2 * γ + 1) * (g₀ : E)⁻¹ := by
    rw [map_pow, hu.eps hE, conj_pow, pow_sq]
  have h1 : (ρ * σ) ^ 2 = σ * (σ * ρ) ^ 2 * σ⁻¹ := by
    rw [← conj_pow]
    congr 1
    rw [hσi, ← mul_assoc, ← sq, hE.sq, one_mul]
  refine ⟨h0, ?_, ?_⟩
  · change u ((ρ * σ) ^ 2) = σ * g₀ * σ⁻¹ * pow ((ρ * σ) ^ 2) _ * (σ * g₀ * σ⁻¹)⁻¹
    rw [h1, map_mul, map_mul, map_inv, hu.1, h0, conj_hat]
    group
  · have h2 : ρ * (ρ * σ) ^ 2 * ρ⁻¹ = ρ⁻¹ * (σ * ρ) ^ 2 * ρ⁻¹⁻¹ := by
      have h3 : ρ * ρ = ρ⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← sq, ← pow_succ, hE.cube]
      calc _ = ρ * ρ * (σ * ρ) ^ 2 * (ρ * ρ)⁻¹ := by
            rw [sq, sq]
            group
        _ = _ := by rw [h3]
    have h4 : (u ρ)⁻¹ * g₀ = gInf h g₀ γ * ρ⁻¹ := by
      have h5 : u ρ = σ * (g₀ * (pow ((σ * ρ) ^ 2) γ * (σ * ρ)) * (g₀ : E)⁻¹) := by
        have h6 := hu.eps hE
        rw [map_mul, hu.1, pow_eps] at h6
        rw [← h6, ← mul_assoc, ← sq, hE.sq, one_mul]
      have h7 := (commute_eps (pow_mem_closedZpowers ((σ * ρ) ^ 2) γ)).eq
      rw [h5, h7]
      change _ = g₀ * (pow ((σ * ρ) ^ 2) γ)⁻¹ * (ρ⁻¹ * ((σ * g₀ * σ⁻¹)⁻¹ * g₀) * ρ⁻¹⁻¹) * ρ⁻¹
      rw [hσi]
      simp only [mul_inv_rev, hσi, inv_inv, mul_assoc]
      rw [mul_inv_cancel, mul_one]
    change u (ρ * (ρ * σ) ^ 2 * ρ⁻¹) = _ * pow (ρ * (ρ * σ) ^ 2 * ρ⁻¹) _ * _
    rw [h2, map_mul, map_mul, map_inv u ρ⁻¹, map_inv u ρ, h0, conj_hat]
    calc _ = (u ρ)⁻¹ * g₀ * pow ((σ * ρ) ^ 2) (2 * γ + 1) * ((u ρ)⁻¹ * g₀)⁻¹ := by group
      _ = _ := by rw [h4]; group

/-! ### Pages 60–62 -/

/-- Page 60, (20): `φ̂` commutes with `u` up to the inner automorphism of `λ`. -/
def Eq20 (u : E →ₜ* E) (hu : ∀ e, θ (u e) = θ e) (φ : θ.ker →ₜ* E) (l : E) : Prop :=
  ∀ x, φ (restr u hu x) = l * u (φ x) * l⁻¹

/-- Page 61, (24): `ε_1^{-β} h_0 ε_0^β = σ_∞(φ̂(h_0))⁻¹ φ̂(h_0)`, `ε_1 = ρ σ_∞`. -/
def Eq24 (σ ρ : E) (φ : θ.ker →ₜ* E) (g₀ : θ.ker) (β : Ẑ) : Prop :=
  (pow (ρ * σ) β)⁻¹ * hZero σ g₀ * pow (σ * ρ) β =
    (σ * φ (hZero σ g₀) * σ⁻¹)⁻¹ * φ (hZero σ g₀)

omit [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] in
lemma rel_loops (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) :
    h.loops 0 * h.loops 1 * h.loops 2 = 1 := Subtype.ext (IsProj.rel hE.sq hE.cube)

/-- Two homomorphisms on `Π̂_{0,3}` are equal if they agree on `l_0` and `l_∞`, or on `l_0` and
`l_1`. -/
lemma hom_eq (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) {ψ ψ' : θ.ker →ₜ* E}
    (h0 : ψ (h.loops 0) = ψ' (h.loops 0))
    (h1 : ψ (h.loops 1) = ψ' (h.loops 1) ∨ ψ (h.loops 2) = ψ' (h.loops 2)) : ψ = ψ' := by
  have h2 : ψ (h.loops 1) = ψ' (h.loops 1) := by
    refine h1.elim id fun h2 => ?_
    have h3 : h.loops 1 = (h.loops 0)⁻¹ * (h.loops 2)⁻¹ := by
      have h4 := rel_loops hE h
      rw [mul_assoc, mul_eq_one_iff_eq_inv, mul_inv_rev] at h4
      rw [h4]
      group
    rw [h3, map_mul, map_mul, map_inv, map_inv, map_inv, map_inv, h0, h2]
  refine (h.isLoopBasis hE).isFreeProfinite.hom_ext ?_
  rintro ((a | a) | i)
  · exact a.elim0
  · exact a.elim0
  · fin_cases i
    exacts [h0, h2]

/-- An element that commutes with `σ_∞` is `1` or `σ_∞`. -/
lemma commute_sigma_iff (hE : IsModularBasis σ ρ) {z : E} :
    Commute z σ ↔ ∃ i : Fin 2, z = σ ^ (i : ℕ) := by
  constructor
  · intro hz
    have h1 := hE.mem_of_commute_sigma hz
    have h2 : closedZpowers σ ≤ Subgroup.zpowers σ := by
      refine Subgroup.topologicalClosure_minimal _ le_rfl (Set.Finite.isClosed ?_)
      exact Set.finite_coe_iff.1 (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, hE.sq⟩).finite_zpowers
    obtain ⟨k, rfl⟩ := h2 h1
    have hs : σ ^ (2 : ℤ) = 1 := by
      rw [zpow_ofNat, hE.sq]
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · exact ⟨0, by change σ ^ (2 * m) = _; rw [zpow_mul, hs, one_zpow]; exact (pow_zero σ).symm⟩
    · exact ⟨1, by change σ ^ (2 * m + 1) = _; rw [zpow_add, zpow_mul, hs, one_zpow]; simp⟩
  · rintro ⟨i, rfl⟩
    exact Commute.pow_left (Commute.refl σ) _

/-- Page 61, the margin (24 bis): the equation (24) says that `φ̂(h_0) = σ_∞^i g_0 ε_0^β`, `i` being
`0` or `1`. -/
@[montpellier "140-3, 61"]
theorem eq24_iff (hE : IsModularBasis σ ρ) {β : Ẑ} :
    Eq24 σ ρ φ g₀ β ↔ ∃ i : Fin 2, φ (hZero σ g₀) = σ ^ (i : ℕ) * g₀ * pow (σ * ρ) β := by
  have hσi : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by rw [← sq, hE.sq])
  have h1 : ρ * σ = σ * (σ * ρ) * σ⁻¹ := by
    rw [hσi, ← mul_assoc, ← sq, hE.sq, one_mul]
  have h2 : Eq24 σ ρ φ g₀ β ↔
      Commute (φ (hZero σ g₀) * (pow (σ * ρ) β)⁻¹ * (g₀ : E)⁻¹) σ := by
    rw [Eq24, h1, conj_hat]
    generalize φ (hZero σ g₀) = X
    change _ * ((σ * g₀ * σ⁻¹)⁻¹ * g₀ : E) * _ = _ ↔ _
    generalize pow (σ * ρ) β = B
    generalize (g₀ : E) = g
    rw [eq_inv_mul_iff_mul_eq]
    have h3 : σ * X * σ⁻¹ * ((σ * B * σ⁻¹)⁻¹ * ((σ * g * σ⁻¹)⁻¹ * g) * B) =
        σ * (X * B⁻¹ * g⁻¹) * σ⁻¹ * (g * B) := by group
    rw [h3, ← eq_mul_inv_iff_mul_eq, mul_inv_eq_iff_eq_mul, show X * (g * B)⁻¹ = X * B⁻¹ * g⁻¹ by
      group]
    exact eq_comm
  rw [h2, commute_sigma_iff hE]
  refine exists_congr fun i => ?_
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]

lemma eq20_zero_iff (hE : IsModularBasis σ ρ) (hu : IsU σ ρ g₀ γ u) (hφ : IsPhi h φ) (l : E) :
    φ (restr u (hu.theta hE h) (h.loops 0)) = l * u (φ (h.loops 0)) * l⁻¹ ↔
      ∃ β : Ẑ, l = φ g₀ * (pow (σ * ρ) β)⁻¹ * (g₀ : E)⁻¹ := by
  let ι : θ.ker →ₜ* E := ⟨θ.ker.subtype, continuous_subtypeVal⟩
  have : CompactSpace θ.ker :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ h.isOpen).isCompact
  have h1 : restr u (hu.theta hE h) (h.loops 0) =
      g₀ * pow (h.loops 0) (2 * γ + 1) * g₀⁻¹ := by
    refine Subtype.ext ((map_loops (h := h) hE hu).1.trans ?_)
    change _ = (g₀ : E) * ι (pow (h.loops 0) _) * (g₀ : E)⁻¹
    rw [map_hat]
    rfl
  rw [h1, map_mul, map_mul, map_inv, map_hat, hφ.zero, hu.eps hE]
  have h2 : (φ g₀ * pow (σ * ρ) (2 * γ + 1) * (φ g₀)⁻¹ =
      l * (g₀ * pow (σ * ρ) (2 * γ + 1) * (g₀ : E)⁻¹) * l⁻¹) ↔
      Commute ((l * g₀)⁻¹ * φ g₀) (pow (σ * ρ) (2 * γ + 1)) := by
    generalize pow (σ * ρ) (2 * γ + 1) = P
    generalize φ g₀ = X
    rw [show l * (g₀ * P * (g₀ : E)⁻¹) * l⁻¹ = l * g₀ * P * (l * g₀)⁻¹ by group,
      mul_inv_eq_iff_eq_mul, eq_comm, Commute, SemiconjBy, mul_assoc (l * (g₀ : E))⁻¹,
      inv_mul_eq_iff_eq_mul, eq_comm]
    simp only [mul_assoc]
  rw [h2]
  constructor
  · intro h3
    rw [pow_eps] at h3
    obtain ⟨β, hβ⟩ := mem_closedZpowers_iff.1
      (mem_of_commute_eps hE h (pow_mem_closedZpowers _ γ) h3)
    refine ⟨β, ?_⟩
    rw [← hβ]
    group
  · rintro ⟨β, rfl⟩
    have h3 : (φ g₀ * (pow (σ * ρ) β)⁻¹ * (g₀ : E)⁻¹ * g₀)⁻¹ * φ g₀ = pow (σ * ρ) β := by group
    rw [h3]
    exact (hat_add _ _ _).symm.trans ((congr_arg _ (add_comm _ _)).trans (hat_add _ _ _))

/-- Pages 60–62: for `λ = φ̂(g_0) ε_0^{-β} g_0⁻¹`, (22), the relation (20) is equivalent to
(24). -/
@[montpellier "140-3, 61"]
theorem eq20_iff_eq24 (hE : IsModularBasis σ ρ) (hu : IsU σ ρ g₀ γ u) (hφ : IsPhi h φ) (β : Ẑ) :
    Eq20 u (hu.theta hE h) φ (φ g₀ * (pow (σ * ρ) β)⁻¹ * (g₀ : E)⁻¹) ↔ Eq24 σ ρ φ g₀ β := by
  let ι : θ.ker →ₜ* E := ⟨θ.ker.subtype, continuous_subtypeVal⟩
  have : CompactSpace θ.ker :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ h.isOpen).isCompact
  set l := φ g₀ * (pow (σ * ρ) β)⁻¹ * (g₀ : E)⁻¹ with hl
  have h1 : Eq20 u (hu.theta hE h) φ l ↔
      φ (restr u (hu.theta hE h) (h.loops 2)) = l * u (φ (h.loops 2)) * l⁻¹ := by
    refine ⟨fun h2 => h2 _, fun h2 x => ?_⟩
    exact congr($(hom_eq hE h (ψ := φ.comp (restr u (hu.theta hE h)))
      (ψ' := (conjHom l).comp (u.comp φ)) ((eq20_zero_iff hE hu hφ l).2 ⟨β, hl⟩) (.inr h2)) x)
  have hσp : pow σ (2 * γ + 1) = σ := by
    rw [hat_add, hat_one, ← pow_sq', hE.sq, show pow (1 : E) γ = 1 from ?_, one_mul]
    have h2 := conj_hat (1 : E) 1 γ
    have h3 : pow (1 : E) γ ∈ closedZpowers (1 : E) := pow_mem_closedZpowers _ γ
    rw [closedZpowers, Subgroup.zpowers_one_eq_bot] at h3
    have h4 : (⊥ : Subgroup E).topologicalClosure ≤ ⊥ :=
      Subgroup.topologicalClosure_minimal _ le_rfl (by
        rw [Subgroup.coe_bot]
        exact isClosed_singleton)
    exact h4 h3
  have h2 : φ (restr u (hu.theta hE h) (h.loops 2)) =
      φ (conjKer σ g₀) * σ * (φ (conjKer σ g₀))⁻¹ := by
    have h3 : restr u (hu.theta hE h) (h.loops 2) =
        conjKer σ g₀ * pow (h.loops 2) (2 * γ + 1) * (conjKer σ g₀)⁻¹ := by
      refine Subtype.ext ((map_loops (h := h) hE hu).2.1.trans ?_)
      change _ = (conjKer σ g₀ : E) * ι (pow (h.loops 2) _) * (conjKer σ g₀ : E)⁻¹
      rw [map_hat]
      rfl
    rw [h3, map_mul, map_mul, map_inv, map_hat, hφ.one, hσp]
  have h3 : conjKer σ g₀ = g₀ * (hZero σ g₀)⁻¹ := by
    rw [hZero, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  rw [h1, h2, hφ.one, hu.1, eq24_iff hE, h3, map_mul, map_inv]
  have h4 : (φ g₀ * (φ (hZero σ g₀))⁻¹ * σ * (φ g₀ * (φ (hZero σ g₀))⁻¹)⁻¹ = l * σ * l⁻¹) ↔
      Commute (φ (hZero σ g₀) * (pow (σ * ρ) β)⁻¹ * (g₀ : E)⁻¹) σ := by
    rw [hl]
    generalize φ (hZero σ g₀) = X
    generalize φ g₀ = Y
    generalize (pow (σ * ρ) β)⁻¹ = B
    rw [mul_inv_eq_iff_eq_mul, Commute, SemiconjBy, ← mul_right_inj (X * Y⁻¹),
      ← mul_left_inj (X * B * (g₀ : E)⁻¹)]
    rw [show X * Y⁻¹ * (Y * X⁻¹ * σ) * (X * B * (g₀ : E)⁻¹) = σ * (X * B * (g₀ : E)⁻¹) by group,
      show X * Y⁻¹ * (Y * B * (g₀ : E)⁻¹ * σ * (Y * B * (g₀ : E)⁻¹)⁻¹ * (Y * X⁻¹)) *
        (X * B * (g₀ : E)⁻¹) = X * B * (g₀ : E)⁻¹ * σ by group]
    exact eq_comm
  rw [h4, commute_sigma_iff hE]
  refine exists_congr fun i => ?_
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]

/-- Page 62, the proposition: `φ̂` commutes with `u` up to an inner automorphism of `𝔊̂⁺_{0,3}`, if
and only if there is `β ∈ Ẑ` with (24). -/
@[montpellier "140-3, 62"]
theorem comm_iff_eq24 (hE : IsModularBasis σ ρ) (hu : IsU σ ρ g₀ γ u) (hφ : IsPhi h φ) :
    (∃ l, Eq20 u (hu.theta hE h) φ l) ↔ ∃ β, Eq24 σ ρ φ g₀ β := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨β, rfl⟩ := (eq20_zero_iff hE hu hφ l).1 (hl _)
    exact ⟨β, (eq20_iff_eq24 hE hu hφ β).1 hl⟩
  · rintro ⟨β, hβ⟩
    exact ⟨_, (eq20_iff_eq24 hE hu hφ β).2 hβ⟩

/-! ### Pages 62–63 -/

lemma phi_inf (hE : IsModularBasis σ ρ) (hu : IsU σ ρ g₀ γ u) (hφ : IsPhi h φ) :
    φ (restr u (hu.theta hE h) (h.loops 1)) =
      φ (gInf h g₀ γ) * pow ρ⁻¹ (2 * γ + 1) * (φ (gInf h g₀ γ))⁻¹ := by
  let ι : θ.ker →ₜ* E := ⟨θ.ker.subtype, continuous_subtypeVal⟩
  have : CompactSpace θ.ker :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ h.isOpen).isCompact
  have h3 : restr u (hu.theta hE h) (h.loops 1) =
      gInf h g₀ γ * pow (h.loops 1) (2 * γ + 1) * (gInf h g₀ γ)⁻¹ := by
    refine Subtype.ext ((map_loops (h := h) hE hu).2.2.trans ?_)
    change _ = (gInf h g₀ γ : E) * ι (pow (h.loops 1) _) * (gInf h g₀ γ : E)⁻¹
    rw [map_hat]
    rfl
  rw [h3, map_mul, map_mul, map_inv, map_hat, hφ.inf]

/-- Page 62, (28): for a given `β`, and `λ` given by (22), the equation (24) is equivalent to (20)
for `x = l_∞`, that is to `u(ρ⁻¹) = int(λ⁻¹ φ̂(g_∞))(ρ^{-p})`; here `ρ⁻¹ = l'_∞`. -/
@[montpellier "140-3, 62"]
theorem eq24_iff_eq28 (hE : IsModularBasis σ ρ) (hu : IsU σ ρ g₀ γ u) (hφ : IsPhi h φ) (β : Ẑ)
    {l : E} (hl : l = φ g₀ * (pow (σ * ρ) β)⁻¹ * (g₀ : E)⁻¹) :
    Eq24 σ ρ φ g₀ β ↔
      u ρ⁻¹ = l⁻¹ * φ (gInf h g₀ γ) * pow ρ⁻¹ (2 * γ + 1) * (l⁻¹ * φ (gInf h g₀ γ))⁻¹ := by
  rw [← eq20_iff_eq24 hE hu hφ β, ← hl]
  have h1 : Eq20 u (hu.theta hE h) φ l ↔
      φ (restr u (hu.theta hE h) (h.loops 1)) = l * u (φ (h.loops 1)) * l⁻¹ := by
    refine ⟨fun h2 => h2 _, fun h2 x => ?_⟩
    exact congr($(hom_eq hE h (ψ := φ.comp (restr u (hu.theta hE h)))
      (ψ' := (conjHom l).comp (u.comp φ)) ((eq20_zero_iff hE hu hφ l).2 ⟨β, hl⟩) (.inl h2)) x)
  rw [h1, phi_inf hE hu hφ, hφ.inf]
  generalize φ (gInf h g₀ γ) = X
  generalize pow ρ⁻¹ (2 * γ + 1) = P
  generalize u ρ⁻¹ = U
  constructor
  · intro h2
    calc U = l⁻¹ * (l * U * l⁻¹) * l := by group
      _ = _ := by rw [← h2]; group
  · intro h2
    rw [h2]
    group

lemma hat_inv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (g : G) (a : Ẑ) : pow g⁻¹ a = (pow g a)⁻¹ := by
  have h0 (g : G) (a : Ẑ) : pow g (-a) = (pow g a)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← hat_add, neg_add_cancel]
    exact map_one (TauCeti.zHat.lift g)
  have h1 : g⁻¹ = pow g (-1) := by rw [h0, hat_one]
  rw [h1, ← hat_mul, neg_one_mul, h0]

/-- Page 63, (30): `h_0⁻¹ l_1^γ ρ = int(ε_0^α φ̂(ρ⁻¹(h_0)))(ρ^p)`. -/
def Eq30 (σ ρ : E) (φ : θ.ker →ₜ* E) (g₀ : θ.ker) (γ α : Ẑ) : Prop :=
  (hZero σ g₀ : E)⁻¹ * (σ * pow ((σ * ρ) ^ 2) γ * σ⁻¹) * ρ =
    pow (σ * ρ) α * φ (conjKer ρ⁻¹ (hZero σ g₀)) * pow ρ (2 * γ + 1) *
      (pow (σ * ρ) α * φ (conjKer ρ⁻¹ (hZero σ g₀)))⁻¹

/-- Page 63: the equation (24) for `β` is equivalent to the equation (30) for `α`. We find
`α = β - γ` with the `g_∞` of (29), page 62; a margin of page 63 has `α = β + γ`. The page draws
from it that the existence of `β` is equivalent to that of `α`, which does not depend on the
sign. -/
@[montpellier "140-3, 63"]
theorem eq24_iff_eq30 (hE : IsModularBasis σ ρ) (hu : IsU σ ρ g₀ γ u) (hφ : IsPhi h φ) (β : Ẑ) :
    Eq24 σ ρ φ g₀ β ↔ Eq30 σ ρ φ g₀ γ (β - γ) := by
  rw [eq24_iff_eq28 hE hu hφ β rfl]
  have h2 : φ (gInf h g₀ γ) =
      φ g₀ * (pow (σ * ρ) γ)⁻¹ * φ (conjKer ρ⁻¹ (hZero σ g₀)) := by
    let ι : θ.ker →ₜ* E := ⟨θ.ker.subtype, continuous_subtypeVal⟩
    have : CompactSpace θ.ker :=
      isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ h.isOpen).isCompact
    have h3 : gInf h g₀ γ = g₀ * (pow (h.loops 0) γ)⁻¹ * conjKer ρ⁻¹ (hZero σ g₀) := by
      refine congr_arg (fun z => g₀ * z * conjKer ρ⁻¹ (hZero σ g₀)) (Subtype.ext ?_)
      change _ = (ι (pow (h.loops 0) γ))⁻¹
      rw [map_hat]
      rfl
    rw [h3, map_mul, map_mul, map_inv, map_hat, hφ.zero]
  have h3 : (hZero σ g₀ : E)⁻¹ * (σ * pow ((σ * ρ) ^ 2) γ * σ⁻¹) * ρ = (g₀ : E)⁻¹ * u ρ * g₀ := by
    rw [hu.2, elemG]
    change ((σ * g₀ * σ⁻¹)⁻¹ * g₀ : E)⁻¹ * _ * ρ = _
    group
  have h4 : pow (σ * ρ) (β - γ) = pow (σ * ρ) β * (pow (σ * ρ) γ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← hat_add, sub_add_cancel]
  rw [map_inv, hat_inv, Eq30, h3, h4, h2]
  generalize φ (conjKer ρ⁻¹ (hZero σ g₀)) = Z
  generalize φ g₀ = Y
  generalize pow (σ * ρ) γ = C
  generalize pow (σ * ρ) β = B
  generalize pow ρ (2 * γ + 1) = P
  generalize u ρ = R
  generalize (g₀ : E) = g
  rw [show (Y * B⁻¹ * g⁻¹)⁻¹ * (Y * C⁻¹ * Z) * P⁻¹ * ((Y * B⁻¹ * g⁻¹)⁻¹ * (Y * C⁻¹ * Z))⁻¹ =
      (g * (B * C⁻¹ * Z * P * (B * C⁻¹ * Z)⁻¹) * g⁻¹)⁻¹ by group, inv_inj,
    eq_mul_inv_iff_mul_eq, mul_assoc g⁻¹, inv_mul_eq_iff_eq_mul]

/-- Page 82, (61): if `ξ h_0 = l_0^γ` and `φ̂(h_0) = g_0 ε_0^β`, which is (24 bis) with `i = 0`,
then `g_0 = φ̂(ξ)⁻¹ ε_0^{γ-β}`. In (61) the page has `φ̂(ξ)` in the place of `φ̂(ξ)⁻¹`; so the `X`
of `Eq62` and `Eq63` is `φ̂(ξ)⁻¹`. -/
@[montpellier "140-3, 82"]
theorem eq61 (hφ : IsPhi h φ) {ξ : θ.ker} {β : Ẑ}
    (hξ : (ξ * hZero σ g₀ : E) = pow ((σ * ρ) ^ 2) γ)
    (h1 : φ (hZero σ g₀) = g₀ * pow (σ * ρ) β) :
    (g₀ : E) = (φ ξ)⁻¹ * pow (σ * ρ) (γ - β) := by
  let ι : θ.ker →ₜ* E := ⟨θ.ker.subtype, continuous_subtypeVal⟩
  have : CompactSpace θ.ker :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ h.isOpen).isCompact
  have h2 : ξ * hZero σ g₀ = pow (h.loops 0) γ := by
    refine Subtype.ext (hξ.trans ?_)
    change _ = ι (pow (h.loops 0) γ)
    rw [map_hat]
    rfl
  have h3 := congr_arg φ h2
  rw [map_mul, h1, map_hat, hφ.zero] at h3
  have h4 : pow (σ * ρ) γ = pow (σ * ρ) (γ - β) * pow (σ * ρ) β := by
    rw [← hat_add, sub_add_cancel]
  rw [h4, ← mul_assoc, mul_left_inj] at h3
  rw [← h3, inv_mul_cancel_left]

end Grothendieck.Folder140_3
