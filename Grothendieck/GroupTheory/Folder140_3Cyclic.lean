/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-3, pp. 120–128: the 1-cocycles of cyclic groups

Section 43 of *La Longue Marche à travers la théorie de Galois*. `Π` is a group, `ρ` an automorphism
of `Π` with `ρⁿ = 1`, `Π̃ = Π ⋊ ℤ/n`. The equation (8) is `g ρ(g) ⋯ ρ^{n-1}(g) = 1`.

## What is proved

* `splittingEquiv`: page 120, the splittings of `1 → Π → Π̃ → ℤ/n → 1` correspond to the solutions
  `g ∈ Π` of (8), and `isConj_iff`: page 121, two of them are conjugate under `Π` if and only if
  `g' = α g ρ(α)⁻¹`. The extension, its splittings and their conjugacy are those of Mathlib's
  `GroupExtension`.
* For a group `E`, a normal subgroup `Π` and `ρ ∈ E`, where `ρ(α) = ρ α ρ⁻¹`:
  `twist_eq_iff`, `twist_unique_iff`: page 122, (14) and (15). `twist_inv`, `twist_pow`,
  `exists_twist`: pages 123 and 124, (17) and (19).
  `twist_one_mem_iff`: page 126, `α ρ(α)⁻¹ ∈ Π` if and only if the class of `α` commutes with that
  of `ρ`. `bijOn_transporter`: pages 127 and 128, if `ρ` centralises no
  element of `Π` other than `1`, (29), the `α ∈ E` with `α ρ(α)⁻¹ = g` correspond to their images in
  `E/Π`, which are the elements that map the class of `1` to the class of `g`, (27).

Mathlib has the cocycles of a group with values in a commutative group; its nonabelian case is used
here through the splittings only.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 120–128; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3.Cyclic

open Multiplicative (ofAdd)

/-! ### Pages 120 and 121: splittings -/

section Splitting

variable {N : Type*} [Group N] {n : ℕ} [NeZero n] (φ : Multiplicative (ZMod n) →* MulAut N)

/-- The automorphism `ρ`, the action of the generator `1` of `ℤ/n`. -/
def gen : MulAut N := φ (ofAdd 1)

/-- Page 120: the product `g ρ(g) ⋯ ρ^{k-1}(g)`. -/
def norm (r : MulAut N) (k : ℕ) (g : N) : N := ((List.range k).map fun i => (r ^ i) g).prod

lemma norm_succ (r : MulAut N) (k : ℕ) (g : N) : norm r (k + 1) g = norm r k g * (r ^ k) g := by
  rw [norm, List.range_succ, List.map_append, List.prod_append]
  simp [norm]

omit [NeZero n] in
lemma pow_eq (g : N) (k : ℕ) :
    (⟨g, ofAdd 1⟩ : N ⋊[φ] Multiplicative (ZMod n)) ^ k = ⟨norm (gen φ) k g, ofAdd 1 ^ k⟩ := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ, ih, norm_succ]
    refine SemidirectProduct.ext ?_ (pow_succ _ _).symm
    change _ * φ (ofAdd 1 ^ k) g = _
    rw [map_pow]
    rfl

omit [NeZero n] in
lemma ofAdd_one_pow : (ofAdd (1 : ZMod n)) ^ n = 1 := by
  rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]
  rfl

lemma eq_pow (z : Multiplicative (ZMod n)) : ∃ k : ℕ, z = ofAdd 1 ^ k :=
  ⟨(Multiplicative.toAdd z).val, by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    rfl⟩

lemma splitting_ext {s s' : (SemidirectProduct.toGroupExtension φ).Splitting}
    (h : s (ofAdd 1) = s' (ofAdd 1)) : s = s' := by
  refine DFunLike.ext _ _ fun z => ?_
  obtain ⟨k, rfl⟩ := eq_pow z
  rw [map_pow, map_pow, h]

omit [NeZero n] in
lemma splitting_one (s : (SemidirectProduct.toGroupExtension φ).Splitting) :
    s (ofAdd 1) = ⟨(s (ofAdd 1)).left, ofAdd 1⟩ :=
  SemidirectProduct.ext rfl (s.rightHom_splitting _)

/-- Page 120: the splittings of `1 → Π → Π ⋊ ℤ/n → ℤ/n → 1` correspond to the solutions of (8),
`g ρ(g) ⋯ ρ^{n-1}(g) = 1`; the image of the generator is `g ρ`, (7). -/
@[montpellier "140-3, 120"]
noncomputable def splittingEquiv :
    (SemidirectProduct.toGroupExtension φ).Splitting ≃ {g : N // norm (gen φ) n g = 1} := by
  refine Equiv.ofBijective (fun s => ⟨(s (ofAdd 1)).left, ?_⟩) ⟨fun s s' h => ?_, fun g => ?_⟩
  · have h1 := map_pow s (ofAdd 1) n
    rw [ofAdd_one_pow, map_one, splitting_one, pow_eq] at h1
    exact (congr_arg SemidirectProduct.left h1).symm
  · refine splitting_ext φ ?_
    have h1 : (s (ofAdd 1)).left = (s' (ofAdd 1)).left := congr_arg Subtype.val h
    rw [splitting_one, splitting_one φ s', h1]
  · let x : N ⋊[φ] Multiplicative (ZMod n) := ⟨g, ofAdd 1⟩
    have hx : x ^ n = 1 := by
      rw [pow_eq, g.property, ofAdd_one_pow]
      rfl
    let f : ZMod n →+ Additive (N ⋊[φ] Multiplicative (ZMod n)) :=
      ZMod.lift n ⟨zmultiplesHom _ (Additive.ofMul x), by
        rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hx]
        rfl⟩
    let F : Multiplicative (ZMod n) →* N ⋊[φ] Multiplicative (ZMod n) :=
      AddMonoidHom.toMultiplicativeLeft f
    have hF : F (ofAdd 1) = x := by
      change Additive.toMul (f 1) = x
      rw [← Int.cast_one, ZMod.lift_coe]
      simp
    refine ⟨⟨F, fun z => ?_⟩, Subtype.ext ?_⟩
    · obtain ⟨k, rfl⟩ := eq_pow z
      change (F (ofAdd 1 ^ k)).right = _
      rw [map_pow, hF, pow_eq]
    · change (F (ofAdd 1)).left = _
      rw [hF]

lemma splittingEquiv_apply (s : (SemidirectProduct.toGroupExtension φ).Splitting) :
    (splittingEquiv φ s : N) = (s (ofAdd 1)).left := rfl

/-- Page 121, (9) and (10): two splittings are conjugate under `Π` if and only if the corresponding
solutions of (8) satisfy `g' = α g ρ(α)⁻¹` for some `α ∈ Π`. -/
@[montpellier "140-3, 121"]
theorem isConj_iff (s s' : (SemidirectProduct.toGroupExtension φ).Splitting) :
    GroupExtension.IsConj _ s' s ↔
      ∃ α : N, (splittingEquiv φ s' : N) = α * splittingEquiv φ s * (gen φ α)⁻¹ := by
  refine exists_congr fun α => ?_
  have h1 : SemidirectProduct.inl α * s (ofAdd 1) * (SemidirectProduct.inl α)⁻¹ =
      ⟨α * (s (ofAdd 1)).left * (gen φ α)⁻¹, ofAdd 1⟩ := by
    rw [splitting_one, ← map_inv]
    refine SemidirectProduct.ext ?_ ?_
    · simp [gen]
    · simp
  constructor
  · intro h
    have h2 := (congr_fun h (ofAdd 1)).trans h1
    exact congr_arg SemidirectProduct.left h2
  · intro h
    have h2 : s' (ofAdd 1) = SemidirectProduct.inl α * s (ofAdd 1) *
        (SemidirectProduct.inl α)⁻¹ := by
      rw [h1, splitting_one]
      exact SemidirectProduct.ext h rfl
    funext z
    obtain ⟨k, rfl⟩ := eq_pow z
    change s' _ = SemidirectProduct.inl α * s _ * (SemidirectProduct.inl α)⁻¹
    rw [map_pow, map_pow, h2, conj_pow]

end Splitting

/-! ### Pages 122–128: the `ρ`-conjugation -/

variable {E : Type*} [Group E]

/-- Pages 121 and 123, (10): the `ρ`-conjugate `α g ρ(α)⁻¹`, where `ρ(α) = ρ α ρ⁻¹`. -/
def twist (r α g : E) : E := α * g * (r * α * r⁻¹)⁻¹

/-- Pages 121 and 125, (9) and (23): `α (g ρ) α⁻¹ = (α g ρ(α)⁻¹) ρ`. -/
@[montpellier "140-3, 121", montpellier "140-3, 125"]
theorem conj_eq_twist (r α g : E) : α * (g * r) * α⁻¹ = twist r α g * r := by
  rw [twist]
  group

lemma twist_mul (r α β g : E) : twist r (α * β) g = twist r α (twist r β g) := by
  rw [twist, twist, twist]
  group

/-- Page 122, (14): the `α'` with the same `α' g ρ(α')⁻¹` as `α` are the `α β`, where `β` commutes
with `g ρ`. -/
@[montpellier "140-3, 122"]
theorem twist_eq_iff (r α α' g : E) :
    twist r α' g = twist r α g ↔ Commute (α⁻¹ * α') (g * r) := by
  rw [← mul_left_inj r, ← conj_eq_twist, ← conj_eq_twist, Commute, SemiconjBy,
    mul_inv_eq_iff_eq_mul, mul_assoc α⁻¹, inv_mul_eq_iff_eq_mul]
  simp only [mul_assoc]

/-- Page 122, (15): in a subgroup `Π`, the `α` with `α g ρ(α)⁻¹ = g'` is unique, for all `g'`, if
and only if the centraliser of `g ρ` in `Π` is `{1}`. -/
@[montpellier "140-3, 122"]
theorem twist_unique_iff (P : Subgroup E) (r g : E) :
    (Set.InjOn (fun α => twist r α g) P) ↔ ∀ β ∈ P, Commute β (g * r) → β = 1 := by
  constructor
  · intro h β hβ hc
    refine h hβ P.one_mem ((twist_eq_iff r 1 β g).2 ?_)
    rwa [inv_one, one_mul]
  · intro h α hα α' hα' h1
    have h2 := h _ (P.mul_mem (P.inv_mem hα') hα) ((twist_eq_iff r α' α g).1 h1)
    exact (inv_mul_eq_one.1 h2).symm

/-- Page 123, (17): `ρ(g) = α g ρ(α)⁻¹` for `α = g⁻¹`. -/
@[montpellier "140-3, 123"]
theorem twist_inv (r g : E) : twist r g⁻¹ g = r * g * r⁻¹ := by
  rw [twist]
  group

/-- The product `g ρ(g) ⋯ ρ^{i-1}(g)` is `(g ρ)^i ρ^{-i}`. -/
lemma prod_eq (r g : E) (i : ℕ) :
    ((List.range i).map fun j => r ^ j * g * (r ^ j)⁻¹).prod = (g * r) ^ i * (r ^ i)⁻¹ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, pow_succ (g * r), pow_succ r]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    group

/-- Page 124, (19): for `α = α_0 ρ^i`, `α g ρ(α)⁻¹ = (α_0 β) g ρ(α_0 β)⁻¹` with
`β = (g ρ(g) ⋯ ρ^{i-1}(g))⁻¹`. -/
@[montpellier "140-3, 124"]
theorem twist_pow (r α₀ g : E) (i : ℕ) : twist r (α₀ * r ^ i) g =
    twist r (α₀ * ((List.range i).map fun j => r ^ j * g * (r ^ j)⁻¹).prod⁻¹) g := by
  rw [prod_eq, twist_eq_iff]
  have h1 : (α₀ * ((g * r) ^ i * (r ^ i)⁻¹)⁻¹)⁻¹ * (α₀ * r ^ i) = (g * r) ^ i := by group
  rw [h1]
  exact Commute.pow_self _ _

/-- Pages 123 and 124: the classes for the `ρ`-conjugation under the group generated by `Π` and `ρ`
are the classes under `Π`. -/
@[montpellier "140-3, 123", montpellier "140-3, 124"]
theorem exists_twist (P : Subgroup E) [P.Normal] (r : E) {g α₀ : E} (hg : g ∈ P) (hα : α₀ ∈ P)
    (i : ℕ) : ∃ α ∈ P, twist r (α₀ * r ^ i) g = twist r α g := by
  refine ⟨_, P.mul_mem hα (P.inv_mem (P.list_prod_mem fun x hx => ?_)), twist_pow r α₀ g i⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  exact ‹P.Normal›.conj_mem g hg _

/-- Page 126: `α ρ(α)⁻¹ ∈ Π` if and only if the image of `α` in `E/Π` commutes with that of `ρ`. -/
@[montpellier "140-3, 126"]
theorem twist_one_mem_iff (P : Subgroup E) [P.Normal] (r α : E) :
    twist r α 1 ∈ P ↔ Commute (α : E ⧸ P) (r : E ⧸ P) := by
  rw [← QuotientGroup.eq_one_iff, twist, Commute, SemiconjBy, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, mul_inv_eq_one, mul_one, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, eq_mul_inv_iff_mul_eq]

/-- Page 127, (27): the elements `a` of `E/Π` that map the class of `1`, for the `ρ`-conjugation
under `Π`, to the class of `g`. -/
def transporter (P : Subgroup E) [P.Normal] (r g : E) : Set (E ⧸ P) :=
  {a | ∀ α : E, (α : E ⧸ P) = a → ∃ β ∈ P, twist r β (twist r α 1) = g}

/-- Pages 127 and 128: if `1` is the only element of `Π` that commutes with `ρ`, (29), the `α ∈ E`
with `g = α ρ(α)⁻¹`, (26), correspond to their images in `E/Π`, which are the elements of the
transporter (27). -/
@[montpellier "140-3, 127–128"]
theorem bijOn_transporter (P : Subgroup E) [P.Normal] (r g : E)
    (h : ∀ β ∈ P, Commute β r → β = 1) :
    Set.BijOn (fun α : E => (α : E ⧸ P)) {α | twist r α 1 = g} (transporter P r g) := by
  refine ⟨fun α hα α' h1 => ?_, fun α hα α' hα' h1 => ?_, fun a ha => ?_⟩
  · refine ⟨α * α'⁻¹, ?_, by rw [← twist_mul, inv_mul_cancel_right]; exact hα⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, mul_inv_cancel]
  · have h2 : Commute (α⁻¹ * α') r := by
      have h3 := (twist_eq_iff r α α' 1).1 (hα'.trans hα.symm)
      rwa [one_mul] at h3
    exact inv_mul_eq_one.1 (h _ (QuotientGroup.eq.1 h1) h2)
  · obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨β, hβ, h1⟩ := ha α rfl
    refine ⟨β * α, (twist_mul r β α 1).trans h1, ?_⟩
    change ((β * α : E) : E ⧸ P) = α
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff β).2 hβ, one_mul]

end Grothendieck.Folder140_3.Cyclic
