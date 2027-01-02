/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Programme
import Grothendieck.Attr

/-!
# Folder 78, pages 12–15, 34–36, 42–44: the group of a polygon and the operations `Ψ_r`

The « Cours Polygones réguliers » of folder 78 (transcriptions `transcripts/78/batch-01.fr.tex`
to `batch-03.fr.tex`). A combinatorial `n`-gon is `(S, ω = {u, u⁻¹})`, `u` a circular
permutation (`Folder78Flags.IsCircular`), and `Aut(S, ω) ⊂ 𝔖_S` its group (`autSub`).
Page numbers are those of the archive (our transcription).

## Main results

* `page12`, `page13` (pp. 12–13, (1)–(5)): a regular `n`-gon determines `Γ ⊂ Aff(E)`
  (`affGroup`) isomorphic to `D_n` (`autEquiv`, `affEquiv`), `S` is an orbit of `Γ`, and `Γ`
  does not determine `ω`: `ω^(r) = {uʳ, u⁻ʳ}`, `(r, n) = 1`, has the same group.
* `orbit_iff` (p. 15, (10)): for `Γ⁰ = ⟨u⟩` of index `2` acting simply transitively on `S`,
  `S` is an orbit of `Γ` iff some `σ_{s₀} ≠ 1` fixes `s₀`, which is then unique.
* `torsor_of_circular`, `circular_of_torsor`, `polor_free` (pp. 34–35, Remarque): an oriented
  `n`-gon is a `ℤ/n`-torsor, and `(ℤ/n)*` acts freely on `Polor(S)`.
* `IsRegular.psi`, `mem_omega_pow_iff`, `omega_zpow_eq_iff` (pp. 35–36, (26), (27)): `Ψ_r(P)` is
  a regular `n`-gon with the same group, and `(ℤ/n)*/{±1}` acts freely.
* `same_group_iff`, `IsRegular.of_zpowers_eq` (p. 42): the polygon structures compatible with
  `Z = ⟨u⟩` are the `Ψ_r(ω)`, all regular when one is.
* `le_rotations`, `normalClosure_sr`, `normalClosure_sr_eq_top_iff` (pp. 43–44): in `D_n`,
  `n ≥ 3`, the cyclic normal subgroups consist of rotations, and the normal subgroup generated
  by a reflection contains `u²`, is not cyclic, and is `D_n` iff `n` is odd.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 12–15, 34–36, 42–44.
-/

@[expose] public section

namespace Grothendieck.Folder78Psi

open Equiv Folder78Flags Folder78Realisations

variable {S : Type*}

/-! ## Oriented polygons as `ℤ_n`-torsors (pp. 34–35) -/

section Torsor

variable [Finite S] {u : Perm S}

theorem orderOf_eq_card (hu : IsCircular u) : orderOf u = Nat.card S := by
  classical
  have := Fintype.ofFinite S
  rw [hu.1.orderOf, Finset.eq_univ_of_forall fun x => Perm.mem_supportFinset_iff.2 (hu.2 x),
    Finset.card_univ, Fintype.card_eq_nat_card]

theorem zpow_apply_eq_iff (hu : IsCircular u) (s : S) (a b : ℤ) :
    (u ^ a) s = (u ^ b) s ↔ (Nat.card S : ℤ) ∣ a - b := by
  rw [← IsCircular.zpow_apply_eq_self_iff hu ((u ^ b) s), ← Perm.mul_apply, ← zpow_add,
    sub_add_cancel]

theorem card_pos (hu : IsCircular u) : 0 < Nat.card S := by
  rw [← orderOf_eq_card hu]
  exact orderOf_pos u

/-- **Pages 34–35, Remarque.** A structure of oriented `n`-polygon on `S`, a circular permutation
`u`, is a structure of `ℤ_n`-torsor on `S` (`n = card S`): `k ↦ uᵏ` makes `ℤ/n` act simply
transitively. -/
@[montpellier "78, 35"]
theorem torsor_of_circular (hu : IsCircular u) (s t : S) :
    ∃! k : ZMod (Nat.card S), (u ^ (k.val : ℤ)) s = t := by
  have : NeZero (Nat.card S) := ⟨(card_pos hu).ne'⟩
  obtain ⟨i, hi⟩ := hu.1.exists_zpow_eq (hu.2 s) (hu.2 t)
  refine ⟨(i : ZMod (Nat.card S)), ?_, fun k hk => ?_⟩
  · change (u ^ (((i : ZMod (Nat.card S)).val : ℕ) : ℤ)) s = t
    rw [← hi, zpow_apply_eq_iff hu, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  · rw [← hi, zpow_apply_eq_iff hu, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
    push_cast at hk
    rw [ZMod.natCast_zmod_val] at hk
    exact sub_eq_zero.1 hk

omit [Finite S] in
/-- **Page 35**, conversely: a simply transitive action of `ℤ/n` on `S`, `n ≥ 3`, is the
torsor structure of the oriented polygon `u = (1 +ᵥ ·)`. -/
@[montpellier "78, 35"]
theorem circular_of_torsor [Nonempty S] {n : ℕ} [NeZero n] [AddAction (ZMod n) S]
    (h : ∀ s t : S, ∃! k : ZMod n, k +ᵥ s = t) (hn : 2 ≤ n) (u : Perm S)
    (hu : ∀ s, u s = (1 : ZMod n) +ᵥ s) :
    IsCircular u ∧ Nat.card S = n ∧ ∀ (k : ZMod n) s, k +ᵥ s = (u ^ (k.val : ℤ)) s := by
  have hpow : ∀ (m : ℕ) s, (u ^ m) s = (m : ZMod n) +ᵥ s := fun m s => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hu, vadd_vadd]; push_cast; ring_nf
  have hk : ∀ (k : ZMod n) s, k +ᵥ s = (u ^ (k.val : ℤ)) s := fun k s => by
    rw [zpow_natCast, hpow, ZMod.natCast_zmod_val]
  have hfix : ∀ s, u s ≠ s := fun s hs => by
    rw [hu] at hs
    obtain ⟨k, -, hk'⟩ := h s s
    have h1 := hk' 1 hs
    have h0 := hk' 0 (zero_vadd _ _)
    have : (1 : ZMod n) ≠ 0 := by
      intro h10
      have := ZMod.val_one'' (n := n) (by omega)
      rw [h10, ZMod.val_zero] at this
      exact zero_ne_one this
    exact this (h1.trans h0.symm)
  refine ⟨⟨?_, hfix⟩, ?_, hk⟩
  · obtain ⟨s⟩ : Nonempty S := inferInstance
    refine ⟨s, hfix s, fun t _ => ?_⟩
    obtain ⟨k, hks, -⟩ := h s t
    exact ⟨(k.val : ℤ), by rw [← hk]; exact hks⟩
  · obtain ⟨s⟩ : Nonempty S := inferInstance
    have hb : Function.Bijective fun k : ZMod n => k +ᵥ s :=
      ⟨fun k k' e => (h s (k +ᵥ s)).unique rfl e.symm,
        fun t => (h s t).exists⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_zmod]

/-- **Page 35.** `(ℤ/n)*` acts freely on the oriented polygon structures `Polor(S)`:
`Ψ_r(u) = uʳ` equals `u` iff `r ≡ 1 (mod n)`. -/
@[montpellier "78, 35"]
theorem polor_free (hu : IsCircular u) (r : ℤ) : u ^ r = u ↔ (r : ZMod (Nat.card S)) = 1 := by
  have h1 : u ^ r = u ↔ u ^ (r - 1) = 1 := by rw [zpow_sub_one, mul_inv_eq_one]
  rw [h1, ← orderOf_dvd_iff_zpow_eq_one, orderOf_eq_card hu,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, sub_eq_zero]

end Torsor

/-! ## The data `(Γ, ω, S)` (pp. 12–15) -/

section Data

variable {Γ E : Type*} [Group Γ] [MulAction Γ E]

theorem conj_zpow_of_inv {τ u : Γ} (h : τ * u * τ⁻¹ = u⁻¹) (j : ℤ) :
    τ * u ^ j = u ^ (-j) * τ := by
  have : τ * u ^ j = (τ * u * τ⁻¹) ^ j * τ := by rw [conj_zpow]; group
  rw [this, h, inv_zpow']

/-- **Page 15, (10).** Let `Γ⁰ = ⟨u⟩` be of index `2` in `Γ`, the elements outside `Γ⁰`
inverting `u` ((6)), and let `S = Γ⁰ s₀` be a torsor under `Γ⁰` ((8), c')). Then `S` is stable
under `Γ` (an orbit of `Γ`) iff some `σ_{s₀} ≠ 1` of `Γ` fixes `s₀`; and such a `σ_{s₀}` is
unique. -/
@[montpellier "78, 15"]
theorem orbit_iff (u : Γ) (hσ : ∃ σ, σ ∉ Subgroup.zpowers u)
    (hidx : ∀ g h, g ∉ Subgroup.zpowers u → h ∉ Subgroup.zpowers u → g⁻¹ * h ∈ Subgroup.zpowers u)
    (hinv : ∀ g, g ∉ Subgroup.zpowers u → g * u * g⁻¹ = u⁻¹) (s₀ : E)
    (hfree : ∀ k : ℤ, u ^ k • s₀ = s₀ → u ^ k = 1) :
    ((∀ g : Γ, ∀ k : ℤ, ∃ m : ℤ, g • u ^ k • s₀ = u ^ m • s₀) ↔
        ∃ τ : Γ, τ ≠ 1 ∧ τ • s₀ = s₀) ∧
      ∀ τ τ' : Γ, τ ≠ 1 → τ • s₀ = s₀ → τ' ≠ 1 → τ' • s₀ = s₀ → τ = τ' := by
  have out : ∀ τ : Γ, τ ≠ 1 → τ • s₀ = s₀ → τ ∉ Subgroup.zpowers u := by
    rintro τ h1 hs ⟨k, rfl⟩
    exact h1 (hfree k hs)
  refine ⟨⟨fun h => ?_, fun ⟨τ, h1, hs⟩ g k => ?_⟩, fun τ τ' h1 hs h1' hs' => ?_⟩
  · obtain ⟨σ, hσ⟩ := hσ
    obtain ⟨m, hm⟩ := h σ 0
    rw [zpow_zero, one_smul] at hm
    refine ⟨u ^ (-m) * σ, fun h1 => hσ (Subgroup.mem_zpowers_iff.2 ⟨m, ?_⟩), ?_⟩
    · rw [← inv_mul_eq_one, ← zpow_neg]
      exact h1
    · rw [mul_smul, hm, smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
  · have hτ := out τ h1 hs
    by_cases hg : g ∈ Subgroup.zpowers u
    · obtain ⟨m, rfl⟩ := hg
      exact ⟨m + k, by rw [smul_smul, ← zpow_add]⟩
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hidx τ g hτ hg)
      have hg' : g = τ * u ^ m := by rw [hm]; group
      refine ⟨-(m + k), ?_⟩
      rw [hg', smul_smul, mul_assoc, ← zpow_add, conj_zpow_of_inv (hinv τ hτ), mul_smul, hs]
  · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hidx τ τ' (out τ h1 hs) (out τ' h1' hs'))
    have : u ^ m = 1 := hfree m (by rw [hm, mul_smul, hs', inv_smul_eq_iff, hs])
    rw [this] at hm
    exact inv_mul_eq_one.1 hm.symm

end Data

/-! ## The operations `Ψ_r` (pp. 35–36) -/

section Psi

variable [Finite S] {u : Perm S}

theorem exists_pow_mul_eq (hu : IsCircular u) {r : ℕ} (hr : r.Coprime (Nat.card S)) :
    ∃ r' : ℕ, u ^ (r * r') = u := by
  have : NeZero (Nat.card S) := ⟨(card_pos hu).ne'⟩
  let a := ZMod.unitOfCoprime r hr
  refine ⟨(a⁻¹ : (ZMod (Nat.card S))ˣ).val.val, ?_⟩
  conv_rhs => rw [← pow_one u]
  rw [pow_eq_pow_iff_modEq, orderOf_eq_card hu, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, show (r : ZMod (Nat.card S)) = a.val from rfl, Units.mul_inv]

theorem isCircular_pow (hu : IsCircular u) {r : ℕ} (hr : r.Coprime (Nat.card S)) :
    IsCircular (u ^ r) := by
  refine ⟨hu.1.pow_iff.2 (by rwa [orderOf_eq_card hu]), fun x hx => ?_⟩
  have : (u ^ (r : ℤ)) x = x := by rwa [zpow_natCast]
  rw [IsCircular.zpow_apply_eq_self_iff hu] at this
  have h1 : Nat.card S = 1 := Nat.Coprime.eq_one_of_dvd hr.symm (Int.natCast_dvd_natCast.1 this)
  have := (Nat.card_eq_one_iff_unique.1 h1).1
  exact hu.2 x (Subsingleton.elim _ _)

/-- **Page 36, (27).** `Aut(Π) = Aut(Ψ_r(Π))` as subgroups of `𝔖_S`: `g` normalises
`ω = {u, u⁻¹}` iff it normalises `Ψ_r(ω) = {uʳ, u⁻ʳ}`, for `(r, n) = 1`. -/
@[montpellier "78, 36"]
theorem mem_omega_pow_iff (hu : IsCircular u) {r : ℕ} (hr : r.Coprime (Nat.card S))
    (g : Perm S) : g * u ^ r * g⁻¹ ∈ omega (u ^ r) ↔ g * u * g⁻¹ ∈ omega u := by
  obtain ⟨r', hr'⟩ := exists_pow_mul_eq hu hr
  constructor
  · intro h
    have e : g * u * g⁻¹ = (g * u ^ r * g⁻¹) ^ r' := by
      rw [conj_pow, ← pow_mul, hr']
    rcases mem_omega.1 h with h | h
    · rw [e, h, ← pow_mul, hr']; exact mem_omega.2 (Or.inl rfl)
    · rw [e, h, inv_pow, ← pow_mul, hr']; exact mem_omega.2 (Or.inr rfl)
  · intro h
    rw [← conj_pow]
    rcases mem_omega.1 h with h | h
    · rw [h]; exact mem_omega.2 (Or.inl rfl)
    · rw [h, inv_pow]; exact mem_omega.2 (Or.inr rfl)

/-- **Page 35, (26), and p. 36.** For `(r, n) = 1`, `Ψ_r(P) = (E, S, Ψ_r(ω))` is again a regular
`n`-gon, with the same embedding `S → E`. -/
@[montpellier "78, 36"]
theorem IsRegular.psi {k V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]
    {φ : S → P} (hP : IsRegular k φ u) {r : ℕ} (hr : r.Coprime (Nat.card S)) :
    IsRegular k φ (u ^ r) := by
  refine ⟨hP.plane, hP.injective, isCircular_pow hP.circular hr, fun h => hP.two ?_,
    fun g hg => hP.extends_unique g ((mem_omega_pow_iff hP.circular hr g).1 hg)⟩
  obtain ⟨r', hr'⟩ := exists_pow_mul_eq hP.circular hr
  have e : u = (u ^ r) ^ r' := by rw [← pow_mul, hr']
  calc u⁻¹ = ((u ^ r) ^ r')⁻¹ := by rw [← e]
    _ = ((u ^ r)⁻¹) ^ r' := (inv_pow _ _).symm
    _ = u := by rw [h, ← e]

/-- **Page 35.** `Ψ_n = (ℤ/n)*/{±1}` acts freely on the regular `n`-gons: `Ψ_r(ω) = ω` iff
`r ≡ ±1 (mod n)`. -/
@[montpellier "78, 35"]
theorem omega_zpow_eq_iff (hu : IsCircular u) (r : ℤ) :
    omega (u ^ r) = omega u ↔
      (r : ZMod (Nat.card S)) = 1 ∨ (r : ZMod (Nat.card S)) = -1 := by
  have e : u ^ r = u⁻¹ ↔ (r : ZMod (Nat.card S)) = -1 := by
    rw [← mul_eq_one_iff_eq_inv, ← zpow_add_one, ← orderOf_dvd_iff_zpow_eq_one,
      orderOf_eq_card hu, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_one,
      add_eq_zero_iff_eq_neg]
  rw [← polor_free hu, ← e]
  constructor
  · intro h
    have : u ^ r ∈ omega u := h ▸ mem_omega.2 (Or.inl rfl)
    exact mem_omega.1 this
  · rintro (h | h) <;> rw [h]
    rw [omega, omega, inv_inv, Set.pair_comm]

/-- **Page 42.** The polygon structures `ω'` on `S` with the same cyclic group `Z = ⟨u⟩` are
the `Ψ_r(ω)`, `(r, n) = 1`: a regular system of `n` vertices is an orbit of
`(ℤ/n)*/{±1}` on the regular `n`-gons (`omega_zpow_eq_iff`), all regular (`IsRegular.psi`). -/
@[montpellier "78, 42"]
theorem same_group_iff (hu : IsCircular u) (v : Perm S) :
    (IsCircular v ∧ Subgroup.zpowers v = Subgroup.zpowers u) ↔
      ∃ r : ℕ, r.Coprime (Nat.card S) ∧ v = u ^ r := by
  constructor
  · rintro ⟨hv, he⟩
    have hm : v ∈ Subgroup.zpowers u := he ▸ Subgroup.mem_zpowers v
    obtain ⟨m, rfl⟩ := (mem_powers_iff_mem_zpowers (x := u) (y := v)).2 hm
    exact ⟨m, by rw [← orderOf_eq_card hu]; exact hu.1.pow_iff.1 hv.1, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨isCircular_pow hu hr, le_antisymm (Subgroup.zpowers_le.2
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers u) r)) (Subgroup.zpowers_le.2 ?_)⟩
    obtain ⟨r', hr'⟩ := exists_pow_mul_eq hu hr
    have := Subgroup.pow_mem _ (Subgroup.mem_zpowers (u ^ r)) r'
    rwa [← pow_mul, hr'] at this

/-- **Page 42.** A regular system of `n` vertices `(S, Z)`: if one polygon structure `ω`
compatible with `Z = ⟨u⟩` makes `(E, S, ω)` regular, so does every compatible one. -/
@[montpellier "78, 42"]
theorem IsRegular.of_zpowers_eq {k V P : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddTorsor V P] {φ : S → P} (hP : IsRegular k φ u) {v : Perm S} (hv : IsCircular v)
    (he : Subgroup.zpowers v = Subgroup.zpowers u) : IsRegular k φ v := by
  obtain ⟨r, hr, rfl⟩ := (same_group_iff hP.circular v).1 ⟨hv, he⟩
  exact IsRegular.psi hP hr

end Psi


/-! ## The group of a polygon (pp. 12–13) -/

section Group

open Folder78Contours (ρ τ G1 G1_cases mem_zpowers_ρ τ_notMem_zpowers_ρ quotEquiv quotEquiv_mk
  toDn_ρ toDn_τ)
open Folder78Programme (liftD liftD_ρ liftD_τ)

/-- The group `Aut(S, ω) ⊂ 𝔖_S` of the combinatorial polygon `(S, ω = {u, u⁻¹})` (p. 10). -/
def autSub (u : Perm S) : Subgroup (Perm S) where
  carrier := {g | g * u * g⁻¹ ∈ omega u}
  one_mem' := mem_omega.2 (Or.inl (by group))
  mul_mem' {a b} ha hb := by
    change a * b * u * (a * b)⁻¹ ∈ omega u
    rw [show a * b * u * (a * b)⁻¹ = a * (b * u * b⁻¹) * a⁻¹ by group]
    rcases mem_omega.1 hb with h | h <;> rw [h]
    · exact ha
    · rw [show a * u⁻¹ * a⁻¹ = (a * u * a⁻¹)⁻¹ by group]
      exact inv_mem_omega ha
  inv_mem' {a} ha := by
    change a⁻¹ * u * a⁻¹⁻¹ ∈ omega u
    rcases mem_omega.1 ha with h | h
    · refine mem_omega.2 (Or.inl ?_)
      calc a⁻¹ * u * a⁻¹⁻¹ = a⁻¹ * (a * u * a⁻¹) * a := by rw [h]; group
        _ = u := by group
    · have h' : a * u⁻¹ * a⁻¹ = u := by
        rw [show a * u⁻¹ * a⁻¹ = (a * u * a⁻¹)⁻¹ by group, h, inv_inv]
      refine mem_omega.2 (Or.inr ?_)
      calc a⁻¹ * u * a⁻¹⁻¹ = a⁻¹ * (a * u⁻¹ * a⁻¹) * a := by rw [h']; group
        _ = u⁻¹ := by group

theorem mem_autSub {u g : Perm S} : g ∈ autSub u ↔ g * u * g⁻¹ ∈ omega u := Iff.rfl

variable {u σ : Perm S}

theorem sq_σu (hσu : σ * u = u⁻¹ * σ) (hσσ : σ * σ = 1) : σ * u * (σ * u) = 1 := by
  calc σ * u * (σ * u) = σ * u * σ * u := by group
    _ = u⁻¹ * (σ * σ) * u := by rw [hσu]; group
    _ = 1 := by rw [hσσ]; group

/-- The representation `D_∞ → 𝔖_S`, `u ↦ u`, `σ ↦ σ`. -/
def rep (hσu : σ * u = u⁻¹ * σ) (hσσ : σ * σ = 1) : G1 →* Perm S :=
  liftD σ (σ * u) hσσ (sq_σu hσu hσσ)

theorem rep_ρ (hσu : σ * u = u⁻¹ * σ) (hσσ : σ * σ = 1) (k : ℤ) :
    rep hσu hσσ (ρ k) = u ^ k := by
  rw [rep, liftD_ρ, ← mul_assoc, hσσ, one_mul]

theorem rep_τ (hσu : σ * u = u⁻¹ * σ) (hσσ : σ * σ = 1) (k : ℤ) :
    rep hσu hσσ (τ k) = σ * u ^ k := by
  rw [rep, liftD_τ, ← mul_assoc, hσσ, one_mul]

theorem conj_σ (hσu : σ * u = u⁻¹ * σ) : σ * u * σ⁻¹ = u⁻¹ := by
  rw [hσu, mul_inv_cancel_right]

variable [Finite S]

theorem ker_rep (hu : IsCircular u) (h2 : u⁻¹ ≠ u) {s : S} (hσs : σ s = s)
    (hσu : σ * u = u⁻¹ * σ) (hσσ : σ * σ = 1) :
    (rep hσu hσσ).ker = Subgroup.zpowers (ρ (Nat.card S)) := by
  ext g
  rcases G1_cases g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [MonoidHom.mem_ker, rep_ρ, mem_zpowers_ρ, ← orderOf_dvd_iff_zpow_eq_one,
      orderOf_eq_card hu]
  · refine iff_of_false (fun h => ?_) (τ_notMem_zpowers_ρ _ _)
    rw [MonoidHom.mem_ker, rep_τ] at h
    have hk : u ^ k = σ⁻¹ := eq_inv_of_mul_eq_one_right h
    have hs : (u ^ k) s = s := by rw [hk, Perm.inv_eq_iff_eq, hσs]
    have h1 : u ^ k = 1 := eq_one_of_commute hu hs ((Commute.refl u).zpow_left k).eq
    have : σ = 1 := by rw [← inv_inv σ, ← hk, h1, inv_one]
    rw [this, one_mul, mul_one] at hσu
    exact h2 hσu.symm

theorem range_rep (hu : IsCircular u) {s : S} (hσs : σ s = s)
    (hσu : σ * u = u⁻¹ * σ) (hσσ : σ * σ = 1) : (rep hσu hσσ).range = autSub u := by
  ext g
  constructor
  · rintro ⟨g, rfl⟩
    rcases G1_cases g with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [mem_autSub, rep_ρ]
      exact mem_omega.2 (Or.inl (by group))
    · rw [mem_autSub, rep_τ,
        show σ * u ^ k * u * (σ * u ^ k)⁻¹ = σ * u * σ⁻¹ by group, conj_σ hσu]
      exact mem_omega.2 (Or.inr rfl)
  · intro hg
    obtain ⟨k, hk⟩ := hu.1.exists_zpow_eq (hu.2 s) (hu.2 (g s))
    rcases mem_omega.1 hg with h | h
    · obtain ⟨a, -, ha⟩ := prop1 hu (s := s) (s' := g s) (mem_omega.2 (Or.inl rfl))
        (mem_omega.2 (Or.inl rfl))
      refine ⟨ρ k, ?_⟩
      rw [rep_ρ, ha (u ^ k) ⟨mem_omega.2 (Or.inl (by group)), hk, by group⟩,
        ha g ⟨mem_omega.2 (Or.inl h), rfl, h⟩]
    · obtain ⟨a, -, ha⟩ := prop1 hu (s := s) (s' := g s) (mem_omega.2 (Or.inl rfl))
        (mem_omega.2 (Or.inr rfl))
      have hc : σ * u ^ (-k) = u ^ k * σ := by
        rw [conj_zpow_of_inv (conj_σ hσu), neg_neg]
      have hcu : u ^ k * σ * u * (u ^ k * σ)⁻¹ = u⁻¹ := by
        rw [show u ^ k * σ * u * (u ^ k * σ)⁻¹ = u ^ k * (σ * u * σ⁻¹) * u ^ (-k) by group,
          conj_σ hσu]
        group
      refine ⟨τ (-k), ?_⟩
      rw [rep_τ, hc, ha (u ^ k * σ) ⟨mem_omega.2 (Or.inr hcu), by rw [Perm.mul_apply, hσs, hk],
        hcu⟩, ha g ⟨mem_omega.2 (Or.inr h), rfl, h⟩]

/-- **Pages 12–13, (1).** The group `Γ = Aut(S, ω)` of a combinatorial `n`-gon (`n ≥ 3`) is
isomorphic to `D_n`: `r 1 ↦ u` and `sr 0 ↦ σ`, for a reflection `σ` (fixing a vertex,
`σuσ⁻¹ = u⁻¹`, `σ² = 1`; one exists by `exists_reflection`). The isomorphism is not given
(it depends on `σ` and on `u ∈ ω`). -/
@[montpellier "78, 12"]
noncomputable def autEquiv (hu : IsCircular u) (h2 : u⁻¹ ≠ u) {s : S} (hσs : σ s = s)
    (hσu : σ * u = u⁻¹ * σ) (hσσ : σ * σ = 1) : DihedralGroup (Nat.card S) ≃* autSub u :=
  (quotEquiv (Nat.card S)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (ker_rep hu h2 hσs hσu hσσ).symm).trans
      ((QuotientGroup.quotientKerEquivRange (rep hσu hσσ)).trans
        (MulEquiv.subgroupCongr (range_rep hu hσs hσu hσσ))))

theorem autEquiv_r (hu : IsCircular u) (h2 : u⁻¹ ≠ u) {s : S} (hσs : σ s = s)
    (hσu : σ * u = u⁻¹ * σ) (hσσ : σ * σ = 1) (k : ℤ) :
    (autEquiv hu h2 hσs hσu hσσ (DihedralGroup.r k)).val = u ^ k := by
  have : (quotEquiv (Nat.card S)).symm (DihedralGroup.r k) = (ρ k : Folder78Contours.Pi _) := by
    rw [MulEquiv.symm_apply_eq, quotEquiv_mk, toDn_ρ]
  simp only [autEquiv, MulEquiv.trans_apply, this]
  exact rep_ρ hσu hσσ k

theorem autEquiv_sr (hu : IsCircular u) (h2 : u⁻¹ ≠ u) {s : S} (hσs : σ s = s)
    (hσu : σ * u = u⁻¹ * σ) (hσσ : σ * σ = 1) (k : ℤ) :
    (autEquiv hu h2 hσs hσu hσσ (DihedralGroup.sr k)).val = σ * u ^ k := by
  have : (quotEquiv (Nat.card S)).symm (DihedralGroup.sr k) = (τ k : Folder78Contours.Pi _) := by
    rw [MulEquiv.symm_apply_eq, quotEquiv_mk, toDn_τ]
  simp only [autEquiv, MulEquiv.trans_apply, this]
  exact rep_τ hσu hσσ k

/-- **Pages 12–13, (1)–(5).** For a combinatorial `n`-gon `(S, ω)`, `n ≥ 3`: its group
`Γ = Aut(S, ω)` is isomorphic to `D_n`, `S` is one orbit of `Γ`, and `Γ` does not determine
`ω`: `ω^(r) = {uʳ, u⁻ʳ}`, `(r, n) = 1`, has the same group, and `ω^(r) ≠ ω` unless
`r ≡ ±1 (mod n)`. -/
@[montpellier "78, 13"]
theorem page13 (hu : IsCircular u) (h2 : u⁻¹ ≠ u) :
    Nonempty (DihedralGroup (Nat.card S) ≃* autSub u) ∧
      (∀ s t : S, ∃ g ∈ autSub u, g s = t) ∧
      ∀ r : ℕ, r.Coprime (Nat.card S) →
        autSub (u ^ r) = autSub u ∧
          (omega (u ^ r) = omega u ↔
            (r : ZMod (Nat.card S)) = 1 ∨ (r : ZMod (Nat.card S)) = -1) := by
  obtain ⟨s, -, -⟩ := hu.1
  refine ⟨?_, fun s t => ?_, fun r hr => ⟨Subgroup.ext fun g => mem_omega_pow_iff hu hr g, ?_⟩⟩
  · obtain ⟨σ, hσs, hσu, hσσ⟩ := exists_reflection hu s
    exact ⟨autEquiv hu h2 hσs hσu hσσ⟩
  · obtain ⟨k, hk⟩ := hu.1.exists_zpow_eq (hu.2 s) (hu.2 t)
    exact ⟨u ^ k, mem_omega.2 (Or.inl (by group)), hk⟩
  · rw [← zpow_natCast]
    exact_mod_cast omega_zpow_eq_iff hu r

end Group

section Affine

variable (k : Type*) {V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- The group `Γ ⊂ Aff(E)` of a polygon `(E, S, ω)` (p. 12): the affinities inducing an
automorphism of `(S, ω)` on the vertices. -/
def affGroup (φ : S → P) (u : Perm S) : Subgroup (P ≃ᵃ[k] P) where
  carrier := {a | ∃ g ∈ autSub u, ∀ s, a (φ s) = φ (g s)}
  one_mem' := ⟨1, (autSub u).one_mem, fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨g, hg, ha⟩ ⟨h, hh, hb⟩
    exact ⟨g * h, (autSub u).mul_mem hg hh, fun s => by
      rw [Folder78Programme.aff_mul_apply, hb, ha]; rfl⟩
  inv_mem' := by
    rintro a ⟨g, hg, ha⟩
    refine ⟨g⁻¹, (autSub u).inv_mem hg, fun s => ?_⟩
    rw [AffineEquiv.inv_def, AffineEquiv.symm_apply_eq, ha, ← Perm.mul_apply, mul_inv_cancel,
      Perm.one_apply]

variable {k} {φ : S → P} {u : Perm S}

theorem perm_eq (hφ : Function.Injective φ) {a : P ≃ᵃ[k] P} {g g' : Perm S}
    (hg : ∀ s, a (φ s) = φ (g s)) (hg' : ∀ s, a (φ s) = φ (g' s)) : g = g' :=
  Equiv.ext fun s => hφ ((hg s).symm.trans (hg' s))

/-- The restriction `Γ → Aut(S, ω)` to the vertices. -/
noncomputable def toAut (hφ : Function.Injective φ) : affGroup k φ u →* autSub u where
  toFun a := ⟨a.prop.choose, a.prop.choose_spec.1⟩
  map_one' := Subtype.ext (perm_eq hφ (a := 1) (affGroup k φ u).one_mem.choose_spec.2
    fun _ => rfl)
  map_mul' a b := Subtype.ext (perm_eq hφ (a := a.val * b.val) (a * b).prop.choose_spec.2
    fun s => by
      rw [Folder78Programme.aff_mul_apply, b.prop.choose_spec.2, a.prop.choose_spec.2]; rfl)

theorem toAut_spec (hφ : Function.Injective φ) (a : affGroup k φ u) (s : S) :
    a.val (φ s) = φ ((toAut hφ a).val s) :=
  a.prop.choose_spec.2 s

/-- For a regular polygon, `Γ ≅ Aut(S, ω)` by restriction to the vertices. -/
noncomputable def affEquiv (hP : IsRegular k φ u) : affGroup k φ u ≃* autSub u :=
  MulEquiv.ofBijective (toAut hP.injective) ⟨fun a b hab => by
    have hab' : ∀ s, a.val (φ s) = b.val (φ s) := fun s => by
      rw [toAut_spec hP.injective, toAut_spec hP.injective, hab]
    have : b.val⁻¹ * a.val = AffineEquiv.refl k P := hP.eq_refl fun s => by
      rw [Folder78Programme.aff_mul_apply, hab', AffineEquiv.inv_def,
        AffineEquiv.symm_apply_apply]
    exact Subtype.ext (inv_mul_eq_one.1 (this.trans AffineEquiv.one_def.symm)).symm,
  fun g => by
    obtain ⟨a, ha, -⟩ := hP.extends_unique g.val g.prop
    exact ⟨⟨a, g.val, g.prop, ha⟩, Subtype.ext (perm_eq hP.injective (toAut_spec _ _) ha)⟩⟩

/-- **Page 12, (1), (2).** A regular `n`-gon `P = (E, S, ω)` determines a subgroup
`Γ ⊂ Aff(E)` isomorphic to `D_n` (the isomorphism is not given), and `S` is an orbit of `Γ`. -/
@[montpellier "78, 12"]
theorem page12 [Finite S] (hP : IsRegular k φ u) :
    Nonempty (DihedralGroup (Nat.card S) ≃* affGroup k φ u) ∧
      ∀ s t : S, ∃ a ∈ affGroup k φ u, a (φ s) = φ t := by
  obtain ⟨⟨e⟩, htr, -⟩ := page13 hP.circular hP.two
  refine ⟨⟨e.trans (affEquiv hP).symm⟩, fun s t => ?_⟩
  obtain ⟨g, hg, hgs⟩ := htr s t
  obtain ⟨a, ha, -⟩ := hP.extends_unique g hg
  exact ⟨a, ⟨g, hg, ha⟩, by rw [ha, hgs]⟩

end Affine

/-! ## The cyclic normal subgroup `Z` of `D_n` (pp. 43–44) -/

section Dihedral

open DihedralGroup

variable {n : ℕ}

theorem sr_ne_sr_sub_two (hn : 3 ≤ n) (j : ZMod n) : sr j ≠ sr (j - 2) := by
  intro h
  have h2 : (2 : ZMod n) = 0 := by
    have := sr.inj h
    linear_combination this
  have : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at this
  exact absurd (Nat.le_of_dvd two_pos this) (by omega)

theorem sr_mem_of_normal {H : Subgroup (DihedralGroup n)} (hH : H.Normal) {j : ZMod n}
    (hj : sr j ∈ H) : sr (j - 2) ∈ H := by
  have := hH.conj_mem _ hj (r 1)
  rwa [r_mul_sr, inv_r, sr_mul_r, show j - 1 + -1 = j - 2 by ring] at this

/-- **Pages 43–44.** For `n ≥ 3`, every cyclic normal subgroup of `D_n` consists of rotations:
`Z = ⟨u⟩` is the largest cyclic normal subgroup (a cyclic subgroup containing a reflection is
`{1, σ}`, never normal). -/
@[montpellier "78, 43"]
theorem le_rotations (hn : 3 ≤ n) {H : Subgroup (DihedralGroup n)} (hH : H.Normal)
    (hc : IsCyclic H) {g : DihedralGroup n} (hg : g ∈ H) : ∃ k, g = r k := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨⟨c, hcH⟩, hgen⟩ := hc.exists_generator
  have key : ∀ x ∈ H, ∃ m : ℕ, x = c ^ m := fun x hx => by
    obtain ⟨m, hm⟩ := (mem_powers_iff_mem_zpowers (y := (⟨x, hx⟩ : H))).2 (hgen ⟨x, hx⟩)
    exact ⟨m, congrArg Subtype.val hm.symm⟩
  rcases g with k | j
  · exact ⟨k, rfl⟩
  · exfalso
    have hj2 := sr_mem_of_normal hH hg
    obtain ⟨a, ha⟩ := key _ hg
    obtain ⟨b, hb⟩ := key _ hj2
    rcases c with m | m
    · rw [r_pow] at ha
      exact absurd ha.symm nofun
    · have hp : ∀ e : ℕ, sr (n := n) m ^ e = 1 ∨ sr m ^ e = sr m := fun e => by
        rw [← pow_mod_orderOf, orderOf_sr]
        rcases Nat.mod_two_eq_zero_or_one e with h | h <;> rw [h] <;> simp
      apply sr_ne_sr_sub_two hn j
      have ne1 : ∀ k : ZMod n, sr k ≠ 1 := fun k => by rw [DihedralGroup.one_def]; nofun
      rcases hp a with h | h
      · exact absurd (ha.trans h) (ne1 j)
      rcases hp b with h' | h'
      · exact absurd (hb.trans h') (ne1 _)
      exact (ha.trans h).trans (hb.trans h').symm

/-- **Page 44.** The normal subgroup generated by a reflection `σ ∉ Z` contains `u²`, and it
is not cyclic (`n ≥ 3`). -/
@[montpellier "78, 44"]
theorem normalClosure_sr (hn : 3 ≤ n) (i : ZMod n) :
    sr i ∈ Subgroup.normalClosure {sr i} ∧ r 2 ∈ Subgroup.normalClosure {sr i} ∧
      ¬IsCyclic (Subgroup.normalClosure ({sr i} : Set (DihedralGroup n))) := by
  set N := Subgroup.normalClosure ({sr i} : Set (DihedralGroup n))
  have hi : sr i ∈ N := Subgroup.subset_normalClosure rfl
  have h2 := sr_mem_of_normal (Subgroup.normalClosure_normal) hi
  refine ⟨hi, ?_, fun hc => ?_⟩
  · have := N.mul_mem h2 hi
    rwa [sr_mul_sr, sub_sub_cancel] at this
  · obtain ⟨k, hk⟩ := le_rotations hn Subgroup.normalClosure_normal hc hi
    exact absurd hk.symm nofun

/-- **Page 44.** If `n` is odd, the normal subgroup generated by a reflection is `G`. -/
@[montpellier "78, 44"]
theorem normalClosure_sr_odd (hn : 3 ≤ n) (ho : Odd n) (i : ZMod n) :
    Subgroup.normalClosure ({sr i} : Set (DihedralGroup n)) = ⊤ := by
  set N := Subgroup.normalClosure ({sr i} : Set (DihedralGroup n))
  obtain ⟨hi, h2, -⟩ := normalClosure_sr hn i
  obtain ⟨m, rfl⟩ := ho
  have h1 : r 1 ∈ N := by
    have := N.pow_mem h2 (m + 1)
    rwa [r_pow, show (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) = 1 by
      push_cast
      have : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
      push_cast at this
      linear_combination this] at this
  have hr : ∀ k, r k ∈ N := fun k => by
    have := N.zpow_mem h1 k.val
    rwa [r_one_zpow, Int.cast_natCast, ZMod.natCast_zmod_val] at this
  refine eq_top_iff.2 fun g _ => ?_
  rcases g with k | k
  · exact hr k
  · have := N.mul_mem (hr (i - k)) hi
    rwa [r_mul_sr, sub_sub_cancel] at this

/-- The parity character `D_n → ℤ/2` (`n` even) trivial on `sr i`. -/
def parity (hn : 2 ∣ n) (i : ZMod n) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun
    | r k => Multiplicative.ofAdd (ZMod.castHom hn (ZMod 2) k)
    | sr k => Multiplicative.ofAdd (ZMod.castHom hn (ZMod 2) (k - i))
  map_one' := by rw [DihedralGroup.one_def]; simp
  map_mul' a b := by
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, ← ofAdd_add, map_add, map_sub,
        EmbeddingLike.apply_eq_iff_eq] <;>
      generalize ZMod.castHom hn (ZMod 2) a = x <;>
      generalize ZMod.castHom hn (ZMod 2) b = y <;>
      generalize ZMod.castHom hn (ZMod 2) i = z <;>
      revert x y z <;> decide

/-- **Page 44.** If `n` is even, the normal subgroup generated by a reflection is not `G`: it
misses `u` (it is the dihedral group of order `n` generated by `u²` and `σ`). -/
@[montpellier "78, 44"]
theorem normalClosure_sr_even (he : Even n) (i : ZMod n) :
    r 1 ∉ Subgroup.normalClosure ({sr i} : Set (DihedralGroup n)) := by
  have hn : 2 ∣ n := even_iff_two_dvd.1 he
  have hle : Subgroup.normalClosure ({sr i} : Set (DihedralGroup n)) ≤ (parity hn i).ker :=
    Subgroup.normalClosure_le_normal (by
      rintro _ rfl
      change Multiplicative.ofAdd (ZMod.castHom hn (ZMod 2) (i - i)) = 1
      rw [sub_self, map_zero, ofAdd_zero])
  intro h
  have := hle h
  rw [MonoidHom.mem_ker] at this
  change Multiplicative.ofAdd (ZMod.castHom hn (ZMod 2) 1) = 1 at this
  rw [map_one] at this
  exact absurd this (by decide)

/-- **Page 44.** For `n ≥ 3`, the normal subgroup generated by a reflection is `G` iff `n` is
odd. -/
@[montpellier "78, 44"]
theorem normalClosure_sr_eq_top_iff (hn : 3 ≤ n) (i : ZMod n) :
    Subgroup.normalClosure ({sr i} : Set (DihedralGroup n)) = ⊤ ↔ Odd n := by
  refine ⟨fun h => ?_, fun h => normalClosure_sr_odd hn h i⟩
  by_contra ho
  exact normalClosure_sr_even (Nat.not_odd_iff_even.1 ho) i (h ▸ Subgroup.mem_top _)

end Dihedral

end Grothendieck.Folder78Psi
