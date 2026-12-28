/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder140_3Epsilon
import Grothendieck.Attr

/-!
# Folder 140-3, pages 582–597: the section `A` and its default of multiplicativity

To an element `u` of `Z^!_{ρ,σ}` the pages attach `α` and `β`, with `u(ρ) = α(ρ)` and
`u(σ) = ε₂(u) β(σ)`, normalised by a congruence, and then `a` in `N_ρ^*` and `b` in `N_σ^*`. The
question is whether `a` and `b` depend multiplicatively on `u`: `b` does, `a` does not, and the
default is a sign that is computed.

The setting is `LacetFrame` of `Folder140_3Epsilon`, with the hypothesis, (57) of page 591, that
`N_ρ^*` and `N_σ^*` meet `Π̂₀` in `{1}`. In it `a` is characterised by (52) of page 586,
`u ≡ ε₃(u)[σ] a` modulo `Π̂₀`, which is `F.Rel 1 u a`.

## Main results

* `eq_47`, `eq_48` (page 584): the first obstruction, in the group `γ_{ρ,σ}`;
* `exists_unique_a`, `exists_unique_b`, `b_mul` (pages 583, 586): `a` and `b` are determined by `u`,
  and `b(u'u) = b(u')b(u)`;
* `eq_62` (page 594): `a'' = ε a'a`, with `ε = −1` if and only if `ε₃ = −1` and `ε₂'ε₃' = −1`, (63);
* `proposition_p588`: the equivalent conditions a) to d) of page 589 for `a'' = a'a`;
* `corollaire_p589`: the section is multiplicative over `Z^!'` and `Z^!'''`, not over `Z^!`;
* `eq_65`, `eq_64_iff` (pages 594, 595): the formula for `α''`.

## Remark on the pages

At the end of page 593 the case `ε = −1` is given as `ε₃(u) = −1` and `ε₂(u')ε₃(u') = +1`; the
second sign must be `−1`, as in (59 bis) of the same page and in (63) of page 594, where the
statement is written again. `eq_62` is (63).

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open scoped commutatorElement

section Delta

variable {Γ : Type*} [Group Γ]

/-- `ε[t]` and `ε'[t]` commute. -/
lemma signPow_comm (t : Γ) (s s' : ℤˣ) :
    signPow s t * signPow s' t = signPow s' t * signPow s t := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or s' with rfl | rfl <;>
    simp

lemma signPow_mul_self {t : Γ} (ht : t * t = 1) (s : ℤˣ) : signPow s t * signPow s t = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [ht]

/-- (47) of page 584. In a group `γ` with an element `t` of square 1, let `x = ε₃[t] y` and
`x' = ε₃'[t] y'` and `x'x = (ε₃'ε₃)[t] y''`; then `y'' = ε₃[t](y')·y`, where `ε₃[t]` acts by
conjugation. On the page `x = δ(u)`, `y = δ(a)` and `t = τ_γ`. -/
@[montpellier "140-3, 584"]
theorem eq_47 {t x x' y y' y'' : Γ} (ht : t * t = 1) {s s' : ℤˣ} (h : x = signPow s t * y)
    (h' : x' = signPow s' t * y') (h'' : x' * x = signPow (s' * s) t * y'') :
    y'' = signPow s t * y' * (signPow s t)⁻¹ * y := by
  have h1 := signPow_mul_self ht s
  have h2 := signPow_mul_self ht s'
  have h3 : signPow s t * signPow s' t * (signPow (s' * s) t) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      rcases Int.units_eq_one_or s' with rfl | rfl <;> simp [ht]
  rw [h, h'] at h''
  calc y'' = signPow s t * signPow s' t * (signPow (s' * s) t) * y'' := by rw [h3, one_mul]
    _ = signPow s t * (signPow s' t * (signPow s' t * y' * (signPow s t * y))) := by
      rw [h'']; simp only [mul_assoc]
    _ = signPow s t * (signPow s' t * signPow s' t) * y' * signPow s t * y := by
      simp only [mul_assoc]
    _ = _ := by rw [h2, mul_one, inv_eq_of_mul_eq_one_right h1]

/-- (48) of page 584: with the notation of `eq_47`, `y'' = y'y` if and only if `y'` commutes with
`ε₃[t]`, if and only if `x'` does. -/
@[montpellier "140-3, 584"]
theorem eq_48 {t x x' y y' y'' : Γ} (ht : t * t = 1) {s s' : ℤˣ} (h : x = signPow s t * y)
    (h' : x' = signPow s' t * y') (h'' : x' * x = signPow (s' * s) t * y'') :
    (y'' = y' * y ↔ Commute y' (signPow s t)) ∧
      (Commute y' (signPow s t) ↔ Commute x' (signPow s t)) := by
  constructor
  · rw [eq_47 ht h h' h'', mul_left_inj, mul_inv_eq_iff_eq_mul]
    exact eq_comm
  · have h0 : Commute (signPow s' t) (signPow s t) := signPow_comm t s' s
    rw [h']
    refine ⟨fun hc => h0.mul_left hc, fun hc => ?_⟩
    have := h0.inv_left.mul_left hc
    rwa [inv_mul_cancel_left] at this

end Delta

lemma signPair_eq_one_iff : ∀ s t : ℤˣ, signPair s t = 1 ↔ t = 1 ∨ s = 1 := by decide

lemma signPow_eq_one_iff {G : Type*} [Group G] {z : G} (hz : z ≠ 1) (s : ℤˣ) :
    signPow s z = 1 ↔ s = 1 := by
  refine ⟨fun h => signPow_injective hz (h.trans (signPow_one z).symm), ?_⟩
  rintro rfl
  exact signPow_one z

namespace LacetFrame

variable {M : Type*} [Group M] {F : LacetFrame M}

lemma q_eq_iff {x y : M} : F.q x = F.q y ↔ x⁻¹ * y ∈ F.N := QuotientGroup.eq

lemma eq_of_q_eq {H : Subgroup M} (hH : ∀ x ∈ H, x ∈ F.N → x = 1) {x y : M} (hx : x ∈ H)
    (hy : y ∈ H) (h : F.q x = F.q y) : x = y :=
  inv_mul_eq_one.1 (hH _ (mul_mem (inv_mem hx) hy) (q_eq_iff.1 h))

/-- (51), (52) of page 586: over `u` in `Z^!_{ρ,σ}` there is exactly one `a` in `N_ρ^*` such that
`u ≡ ε₃(u)[σ] a` modulo `Π̂₀`. -/
@[montpellier "140-3, 586"]
theorem exists_unique_a (hA : ∀ a ∈ F.A, a ∈ F.N → a = 1) {u : M} (hu : u ∈ F.Z) :
    ∃! a, a ∈ F.A ∧ F.Rel 1 u a := by
  obtain ⟨a, ha, b, -, -, h⟩ := F.lift u hu
  have h1 : F.Rel 1 u a := by
    unfold Rel
    rw [signPow_one, one_mul, ← map_signPow]
    exact h
  refine ⟨a, ⟨ha, h1⟩, fun a' ha' => eq_of_q_eq hA ha'.1 ha ?_⟩
  have h2 := ha'.2
  unfold Rel at h1 h2
  rw [h1] at h2
  exact (mul_left_cancel h2).symm

/-- (51), (52) of page 586: over `u` in `Z^!_{ρ,σ}` there is exactly one `b` in `N_σ^*` such that
`u ≡ b` modulo `Π̂₀`. -/
@[montpellier "140-3, 586"]
theorem exists_unique_b (hB : ∀ b ∈ F.B, b ∈ F.N → b = 1) {u : M} (hu : u ∈ F.Z) :
    ∃! b, b ∈ F.B ∧ F.q u = F.q b := by
  obtain ⟨a, -, b, hb, h, -⟩ := F.lift u hu
  exact ⟨b, ⟨hb, h⟩, fun b' hb' => eq_of_q_eq hB hb'.1 hb (hb'.2.symm.trans h)⟩

/-- (44) of page 582, proved on page 583: `b'' = b'b`. -/
@[montpellier "140-3, 583"]
theorem b_mul (hB : ∀ b ∈ F.B, b ∈ F.N → b = 1) {u u' b b' b'' : M} (hb : b ∈ F.B)
    (hb' : b' ∈ F.B) (hb'' : b'' ∈ F.B) (h : F.q u = F.q b) (h' : F.q u' = F.q b')
    (h'' : F.q (u' * u) = F.q b'') : b'' = b' * b :=
  eq_of_q_eq hB hb'' (mul_mem hb' hb) (by rw [← h'', map_mul, map_mul, h, h'])

/-- (62), (63) of page 594: `a'' = ε a'a`, where `ε = −1` if and only if `ε₃ = −1` and
`ε₂'ε₃' = −1`; here `ε₃ = ε₃(u)`, `ε₂' = ε₂(u')`, `ε₃' = ε₃(u')`. -/
@[montpellier "140-3, 594"]
theorem eq_62 (hA : ∀ a ∈ F.A, a ∈ F.N → a = 1) {u u' a a' a'' : M} (hu' : u' ∈ F.Z)
    (ha : a ∈ F.A) (ha' : a' ∈ F.A) (ha'' : a'' ∈ F.A) (h : F.Rel 1 u a) (h' : F.Rel 1 u' a')
    (h'' : F.Rel 1 (u' * u) a'') :
    a'' = signPow (signPair (F.ε₂ u' * F.ε₃ u') (F.ε₃ u)) F.z * (a' * a) := by
  have h1 := h'.mul hu' h
  rw [one_mul, one_mul] at h1
  set s := signPair (F.ε₂ u' * F.ε₃ u') (F.ε₃ u)
  have hz : signPow s F.z ∈ F.A := by
    unfold signPow
    split_ifs
    exacts [one_mem _, F.z_mem]
  refine eq_of_q_eq hA ha'' (mul_mem hz (mul_mem ha' ha)) ?_
  unfold Rel at h1 h''
  rw [h1, signPow_one, one_mul, F.sign_comm, mul_assoc] at h''
  rw [map_mul, map_signPow]
  exact (mul_left_cancel h'').symm

/-- `u'` and `a'` have the same commutator `ε₂(u')` with `σ` modulo `Π̂₀`: (57) of page 588, and
the remark that (55) and (56) are equivalent. -/
@[montpellier "140-3, 588"]
theorem eq_57 {u a : M} (hu : u ∈ F.Z) (h : F.Rel 1 u a) :
    F.q F.σ * F.q u = signPow (F.ε₂ u) (F.q F.z) * F.q u * F.q F.σ ∧
      F.q F.σ * F.q a = signPow (F.ε₂ u) (F.q F.z) * F.q a * F.q F.σ := by
  have h0 := F.bracket' hu (-1)
  have h1 : signPair (F.ε₂ u) (-1) = F.ε₂ u := by
    generalize F.ε₂ u = s
    revert s
    decide
  rw [h1, signPow_neg_one] at h0
  have h2 := signPow_mul_self F.q_z_mul_self (F.ε₂ u)
  have h3 : F.q F.σ * F.q u = signPow (F.ε₂ u) (F.q F.z) * F.q u * F.q F.σ := by
    rw [mul_assoc, h0, ← mul_assoc, ← mul_assoc, h2, one_mul]
  refine ⟨h3, ?_⟩
  unfold Rel at h
  rw [signPow_one, one_mul] at h
  have hc : signPow (F.ε₃ u) (F.q F.σ) * F.q F.σ = F.q F.σ * signPow (F.ε₃ u) (F.q F.σ) := by
    rcases Int.units_eq_one_or (F.ε₃ u) with h | h <;> simp [h]
  apply mul_left_cancel (a := signPow (F.ε₃ u) (F.q F.σ))
  calc signPow (F.ε₃ u) (F.q F.σ) * (F.q F.σ * F.q a) = F.q F.σ * F.q u := by
        rw [h, ← mul_assoc, hc, mul_assoc]
    _ = _ := by
        rw [h3, h, F.sign_comm, F.sign_comm]
        simp only [mul_assoc]

lemma conj_iff {x : M ⧸ F.N} {s : ℤˣ}
    (h : F.q F.σ * x = signPow s (F.q F.z) * x * F.q F.σ) (t : ℤˣ) :
    (F.q F.σ * x * (F.q F.σ)⁻¹ = signPow t (F.q F.z) * x ↔ s = t) ∧
      (x * F.q F.σ * x⁻¹ = signPow t (F.q F.z) * F.q F.σ ↔ s = t) := by
  constructor
  · rw [h, mul_inv_cancel_right, mul_left_inj]
    exact ⟨fun h => signPow_injective F.q_z_ne_one h, fun h => h ▸ rfl⟩
  · rw [mul_inv_eq_iff_eq_mul, mul_assoc, h, ← mul_assoc, ← mul_assoc,
      ← signPow_mul F.q_z_mul_self, mul_assoc, eq_comm, mul_eq_right,
      signPow_eq_one_iff F.q_z_ne_one]
    generalize s = s, t = t
    revert s t
    decide

/-- The Proposition of pages 588 and 589. Let `u`, `u'` be in `Z^!_{ρ,σ}`, and `a`, `a'`, `a''` be
associated to `u`, `u'`, `u'' = u'u`. The conditions a) `a'' = a'a`; a') `a'' ≡ a'a`; b) `ε₃ = 1`
or `σ(a') ≡ ε₃'a'`; b') `ε₃ = 1` or `a'(σ) ≡ ε₃'σ`; c) `ε₃ = 1` or `σ(u') ≡ ε₃'u'`; c') `ε₃ = 1`
or `u'(σ) ≡ ε₃'σ`; d) `ε₃ = 1` or `ε₂' = ε₃'`, are equivalent. The congruences are modulo `Π̂₀`,
and `σ(x) = σxσ⁻¹`. -/
@[montpellier "140-3, 588", montpellier "140-3, 589"]
theorem proposition_p588 (hA : ∀ a ∈ F.A, a ∈ F.N → a = 1) {u u' a a' a'' : M} (hu' : u' ∈ F.Z)
    (ha : a ∈ F.A) (ha' : a' ∈ F.A) (ha'' : a'' ∈ F.A) (h : F.Rel 1 u a) (h' : F.Rel 1 u' a')
    (h'' : F.Rel 1 (u' * u) a'') : List.TFAE [a'' = a' * a, F.q a'' = F.q (a' * a),
      F.ε₃ u = 1 ∨
        F.q F.σ * F.q a' * (F.q F.σ)⁻¹ = signPow (F.ε₃ u') (F.q F.z) * F.q a',
      F.ε₃ u = 1 ∨
        F.q a' * F.q F.σ * (F.q a')⁻¹ = signPow (F.ε₃ u') (F.q F.z) * F.q F.σ,
      F.ε₃ u = 1 ∨
        F.q F.σ * F.q u' * (F.q F.σ)⁻¹ = signPow (F.ε₃ u') (F.q F.z) * F.q u',
      F.ε₃ u = 1 ∨
        F.q u' * F.q F.σ * (F.q u')⁻¹ = signPow (F.ε₃ u') (F.q F.z) * F.q F.σ,
      F.ε₃ u = 1 ∨ F.ε₂ u' = F.ε₃ u'] := by
  obtain ⟨h1, h2⟩ := eq_57 hu' h'
  have hz : F.z ≠ 1 := fun h => F.z_notMem (h ▸ one_mem _)
  tfae_have 1 ↔ 2 := ⟨fun h => h ▸ rfl, eq_of_q_eq hA ha'' (mul_mem ha' ha)⟩
  tfae_have 1 ↔ 7 := by
    rw [eq_62 hA hu' ha ha' ha'' h h' h'', mul_eq_right, signPow_eq_one_iff hz,
      signPair_eq_one_iff]
    refine or_congr Iff.rfl ?_
    generalize F.ε₂ u' = s, F.ε₃ u' = t
    revert s t
    decide
  tfae_have 3 ↔ 7 := or_congr Iff.rfl (conj_iff h2 _).1
  tfae_have 4 ↔ 7 := or_congr Iff.rfl (conj_iff h2 _).2
  tfae_have 5 ↔ 7 := or_congr Iff.rfl (conj_iff h1 _).1
  tfae_have 6 ↔ 7 := or_congr Iff.rfl (conj_iff h1 _).2
  tfae_finish

/-- The Corollaire of page 589: `u ↦ a` is multiplicative over `Z^!' = {ε₃ = 1}` and over
`Z^!''' = {ε₂ = ε₃}`, but not over `Z^!`. That it is not uses that `(ε₃, ε₂)` is onto, the field
`surj` of `LacetFrame`. -/
@[montpellier "140-3, 589"]
theorem corollaire_p589 (hA : ∀ a ∈ F.A, a ∈ F.N → a = 1) :
    (∀ u ∈ F.Z, ∀ u' ∈ F.Z, (F.ε₃ u = 1 ∧ F.ε₃ u' = 1 ∨ F.ε₂ u = F.ε₃ u ∧ F.ε₂ u' = F.ε₃ u') →
      ∀ a ∈ F.A, ∀ a' ∈ F.A, F.Rel 1 u a → F.Rel 1 u' a' → F.Rel 1 (u' * u) (a' * a)) ∧
    ∃ u ∈ F.Z, ∃ u' ∈ F.Z, ∀ a ∈ F.A, ∀ a' ∈ F.A, F.Rel 1 u a → F.Rel 1 u' a' →
      ¬ F.Rel 1 (u' * u) (a' * a) := by
  constructor
  · intro u hu u' hu' hs a ha a' ha' h h'
    obtain ⟨a'', ⟨ha'', h''⟩, -⟩ := exists_unique_a hA (mul_mem hu' hu)
    have h1 := ((proposition_p588 hA hu' ha ha' ha'' h h' h'').out 1 7).2
      (hs.elim (fun h => Or.inl h.1) fun h => Or.inr h.2)
    exact h1 ▸ h''
  · obtain ⟨u, hu, h3, -⟩ := F.surj (-1) 1
    obtain ⟨u', hu', h3', h2'⟩ := F.surj 1 (-1)
    refine ⟨u, hu, u', hu', fun a ha a' ha' h h' h'' => ?_⟩
    have h1 := ((proposition_p588 hA hu' ha ha' (mul_mem ha' ha) h h' h'').out 1 7).1 rfl
    rw [h3, h2', h3'] at h1
    revert h1
    decide

/-! ### The formula for `α''` -/

section Alpha

variable {t z u u' a a' a'' : M} {s s' e : ℤˣ}

/-- (65) of page 595, with (61): let `α = u a⁻¹ ε₃[τ']`, and let `α'`, `α''` be defined in the same
way from `u'`, `a'` and from `u'' = u'u`, `a''`, with `ε₃'' = ε₃'ε₃` and `a'' = ε a'a`. Then
`α'' = ε u'(α)α' [α'⁻¹u', ε₃[τ']]`, where `u'(α) = u'αu'⁻¹`. Only `τ'² = 1`, and that `−1` is
central of square 1, are used. -/
@[montpellier "140-3, 595"]
theorem eq_65 (ht : t * t = 1) (hz : ∀ g, z * g = g * z) (hz1 : z * z = 1)
    (h : a'' = signPow e z * (a' * a)) :
    u' * u * a''⁻¹ * signPow (s' * s) t =
      signPow e z * (u' * (u * a⁻¹ * signPow s t) * u'⁻¹) * (u' * a'⁻¹ * signPow s' t) *
        ⁅(u' * a'⁻¹ * signPow s' t)⁻¹ * u', signPow s t⁆ := by
  have h1 := signPow_mul_self ht s
  have h3 : signPow (s' * s) t = signPow s' t * signPow s t := by
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      rcases Int.units_eq_one_or s' with rfl | rfl <;> simp [ht]
  have h4 : (signPow e z)⁻¹ = signPow e z :=
    inv_eq_of_mul_eq_one_right (signPow_mul_self hz1 e)
  have h5 (g : M) : signPow e z * g = g * signPow e z := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp [hz]
  rw [h, h3, mul_inv_rev, h4, ← h5, ← mul_assoc (u' * u), ← h5 (u' * u), commutatorElement_def]
  calc _ = signPow e z * (u' * u * a⁻¹ * (signPow s t * signPow s t) * a'⁻¹ * signPow s' t *
        signPow s t) := by
        rw [h1]
        group
    _ = signPow e z * (u' * u * a⁻¹ * (signPow s t * signPow s t) * a'⁻¹ * signPow s' t *
        (signPow s t)⁻¹) := by rw [inv_eq_of_mul_eq_one_right h1]
    _ = _ := by group

/-- Page 594: with the notation of `eq_65`, the formula (64) `α'' = ε u'(α)α'` is equivalent to
`[ε₃[τ'], a'⁻¹] = 1`; the page notes that it is not true in general. -/
@[montpellier "140-3, 594"]
theorem eq_64_iff (ht : t * t = 1) (hz : ∀ g, z * g = g * z) (hz1 : z * z = 1)
    (h : a'' = signPow e z * (a' * a)) :
    u' * u * a''⁻¹ * signPow (s' * s) t =
      signPow e z * (u' * (u * a⁻¹ * signPow s t) * u'⁻¹) * (u' * a'⁻¹ * signPow s' t) ↔
        ⁅signPow s t, a'⁻¹⁆ = 1 := by
  have h2 := signPow_mul_self ht s'
  have h6 : Commute (signPow s' t) (signPow s t) := signPow_comm t s' s
  rw [eq_65 ht hz hz1 h, mul_eq_left, commutatorElement_eq_one_iff_commute,
    commutatorElement_eq_one_iff_commute]
  have e1 : (u' * a'⁻¹ * signPow s' t)⁻¹ * u' = signPow s' t * a' := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right h2, mul_assoc, mul_assoc,
      inv_mul_cancel, mul_one]
  rw [e1, Commute.inv_right_iff]
  refine ⟨fun hc => ?_, fun hc => h6.mul_left hc.symm⟩
  have := h6.inv_left.mul_left hc
  rw [inv_mul_cancel_left] at this
  exact this.symm

end Alpha

end LacetFrame

end Grothendieck.Folder140_3
