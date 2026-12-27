/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_3Generation
public import Grothendieck.GroupTheory.GTInvertibility
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod
import Grothendieck.Attr

/-!
# Folder 140-3, pp. 64, 68–72, 82: automorphisms of `𝔊̂⁺_{0,3}` and the structure of the loops

`E` is the profinite group presented by `σ² = ρ³ = 1`, the `𝔊̂⁺_{0,3}` of *La Longue Marche à
travers la théorie de Galois*, `θ : E → 𝔖₃` the projection, `Π̂_{0,3}` its kernel, `ε_0 = σ ρ`,
`l_0 = ε_0²`. The exponents are here in the ring `Ẑ` of Tau Ceti, with `GTInvertibility.pow`.

## What is proved

* `outerEquiv`: page 64, (32), the outer automorphisms of `𝔊̂⁺_{0,3}` that induce an inner
  automorphism of `𝔖₃` are the automorphisms that induce the identity on `𝔖₃`, modulo the inner
  automorphisms by the elements of `Π̂_{0,3}`.
* `loopAut_tfae`: pages 68–69, the corollary. For an automorphism `u` that induces the identity on
  `𝔖₃`, there is `p ∈ Ẑ^*` such that `u(ε_0)` is conjugate to `ε_0^p`, if and only if there is `p`
  such that `u(l_0)` is conjugate to `l_0^p` in `Π̂_{0,3}`, if and only if `u` respects the
  structure of the loops of `Π̂_{0,3}`. `exponent_unique`: `p` is unique, and the same in the
  three conditions.
* `exists_exponent`, `exponent_eq_iff`, `existsUnique_of_exponent`: pages 70–72, the automorphisms
  that fix `σ_∞` are given by `g_0 ∈ Π̂_{0,3}` modulo `L_0` and `γ ∈ Ẑ`, and
  `u(ε_0) = g_0 ε_0^{2γ+1} g_0⁻¹`.
* `eq62_iff_eq63`: page 82, the elimination of `g_0` between the equations (62).
  `xi_of_lambda`, `xi_of_lambda'`: the two forms of `ξ` that the page writes beside (63).

The propositions of pages 62 and 63 depend on the condition (24) of the pages before and are not
here.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 64, 68–72, 82; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Folder140_2 Equiv
open GTInvertibility (pow pow_mem_closedZpowers closedZpowers_pow)
open GTInvertibility renaming pow_one → hat_one, pow_add → hat_add, pow_mul → hat_mul,
  map_pow → map_hat, conj_pow → conj_hat

universe u

/-! ### Page 64: outer automorphisms -/

section Outer

variable {E Q : Type*} [Group E] [Group Q] (θ : E →* Q) (A : Subgroup (MulAut E))

/-- The automorphisms in `A` that induce the identity on the quotient `Q`. -/
def autOne : Subgroup (MulAut E) where
  carrier := {u | u ∈ A ∧ ∀ e, θ (u e) = θ e}
  one_mem' := ⟨one_mem A, fun _ => rfl⟩
  mul_mem' := fun {u v} hu hv =>
    ⟨mul_mem hu.1 hv.1, fun e => by rw [MulAut.mul_apply, hu.2, hv.2]⟩
  inv_mem' := fun {u} hu => ⟨inv_mem hu.1, fun e => by
    rw [← hu.2, ← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]⟩

/-- The automorphisms in `A` that induce an inner automorphism of the quotient `Q`. -/
def autInner : Subgroup (MulAut E) where
  carrier := {u | u ∈ A ∧ ∃ g, ∀ e, θ (u e) = θ (g * e * g⁻¹)}
  one_mem' := ⟨one_mem A, 1, fun e => by simp⟩
  mul_mem' := by
    rintro u v ⟨hu, g, hg⟩ ⟨hv, g', hg'⟩
    refine ⟨mul_mem hu hv, g * g', fun e => ?_⟩
    rw [MulAut.mul_apply, hg, map_mul, map_mul, hg', ← map_mul, ← map_mul]
    congr 1
    group
  inv_mem' := by
    rintro u ⟨hu, g, hg⟩
    refine ⟨inv_mem hu, g⁻¹, fun e => ?_⟩
    have h1 := hg (u⁻¹ e)
    rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply] at h1
    rw [map_mul, map_mul, h1, ← map_mul, ← map_mul]
    congr 1
    group

instance : (MulAut.conj : E →* MulAut E).range.Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ u
    refine ⟨u g, ?_⟩
    ext e
    change u g * e * (u g)⁻¹ = u (g * u⁻¹ e * g⁻¹)
    rw [map_mul, map_mul, map_inv, MulAut.apply_inv_self]

/-- The class in the outer automorphisms of an automorphism that induces the identity on `Q`. -/
def toOuter :
    autOne θ A →* autInner θ A ⧸ (MulAut.conj : E →* MulAut E).range.subgroupOf (autInner θ A) :=
  (QuotientGroup.mk' _).comp (Subgroup.inclusion fun _ hu =>
    ⟨hu.1, 1, fun e => by rw [hu.2, one_mul, inv_one, mul_one]⟩)

variable {θ A}

/-- Page 64: every class contains an automorphism that induces the identity on the quotient. -/
theorem toOuter_surjective (hA : (MulAut.conj : E →* MulAut E).range ≤ A) :
    Function.Surjective (toOuter θ A) := by
  intro q
  obtain ⟨⟨u, hu, g, hg⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
  have hc : MulAut.conj g⁻¹ ∈ A := hA ⟨g⁻¹, rfl⟩
  refine ⟨⟨u * (MulAut.conj (u⁻¹ g⁻¹)), mul_mem hu (hA ⟨_, rfl⟩), fun e => ?_⟩, ?_⟩
  · have h1 : u (u⁻¹ g⁻¹) = g⁻¹ := by rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
    have h2 : u (u⁻¹ g⁻¹ * e * (u⁻¹ g⁻¹)⁻¹) = g⁻¹ * u e * g := by
      rw [map_mul, map_mul, map_inv u (u⁻¹ g⁻¹), h1, inv_inv]
    rw [MulAut.mul_apply, MulAut.conj_apply, h2, map_mul, map_mul, hg, ← map_mul, ← map_mul]
    congr 1
    group
  · refine (QuotientGroup.eq.2 ?_).symm
    exact ⟨u⁻¹ g⁻¹, by
      ext e
      change _ = (u⁻¹ * (u * MulAut.conj (u⁻¹ g⁻¹))) e
      rw [inv_mul_cancel_left]⟩

/-- Page 64: if the centre of the quotient is trivial, the automorphisms that induce the identity on
it and are inner are those given by the elements of the kernel. -/
theorem mem_ker_toOuter (hθ : Function.Surjective θ) (hQ : Subgroup.center Q = ⊥) (u : autOne θ A) :
    u ∈ (toOuter θ A).ker ↔ ∃ g, θ g = 1 ∧ MulAut.conj g = (u : MulAut E) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (QuotientGroup.eq_one_iff _).1 h
    have hg' : MulAut.conj g = (u : MulAut E) := hg
    refine ⟨g, ?_, hg'⟩
    rw [← Subgroup.mem_bot, ← hQ, Subgroup.mem_center_iff]
    intro q
    obtain ⟨e, rfl⟩ := hθ q
    have h1 := u.property.2 e
    rw [← hg', MulAut.conj_apply, map_mul, map_mul, map_inv] at h1
    exact (mul_inv_eq_iff_eq_mul.1 h1).symm
  · rintro ⟨g, -, hg⟩
    exact (QuotientGroup.eq_one_iff _).2 ⟨g, hg⟩

/-- Page 64, (32), for a group `E`, a homomorphism `θ` onto a group with trivial centre, and a group
`A` of automorphisms of `E` that contains the inner ones (the continuous ones, for a topological
group): the outer automorphisms of `E` that induce an inner automorphism of the quotient are the
automorphisms that induce the identity on it, modulo those given by the elements of the kernel
(`mem_ker_toOuter`). On the page `E = 𝔊̂⁺_{0,3}` and the quotient is `𝔖₃`. -/
@[montpellier "140-3, 64"]
noncomputable def outerEquiv (hA : (MulAut.conj : E →* MulAut E).range ≤ A) :
    autOne θ A ⧸ (toOuter θ A).ker ≃*
      autInner θ A ⧸ (MulAut.conj : E →* MulAut E).range.subgroupOf (autInner θ A) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (toOuter_surjective hA)

/-- The centre of `𝔖₃` is trivial. -/
lemma center_perm : Subgroup.center (Perm (ZMod 3)) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  have h : ∀ x : Perm (ZMod 3), (∀ y, y * x = x * y) → x = 1 := by decide
  exact h x (Subgroup.mem_center_iff.1 hx)

end Outer

/-! ### Exponents -/

section Exponent

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- The ring `Ẑ`. -/
local notation "Ẑ" => GTInvertibility.ZHat

lemma pow_two (g : G) : pow g 2 = g ^ 2 := by
  rw [← one_add_one_eq_two, hat_add, hat_one, sq]

lemma pow_sq (g : G) (a : Ẑ) : pow (g ^ 2) a = pow g a ^ 2 := by
  rw [← pow_two g, ← hat_mul, mul_comm, hat_mul, pow_two]

lemma pow_sq' (g : G) (a : Ẑ) : pow (g ^ 2) a = pow g (2 * a) := by
  rw [← pow_two g, ← hat_mul]

lemma mem_closedZpowers_iff {g c : G} : c ∈ closedZpowers g ↔ ∃ a : Ẑ, c = pow g a := by
  constructor
  · intro hc
    let L : TauCeti.zHat.{0} →ₜ* G := TauCeti.zHat.lift g
    have h1 : closedZpowers g ≤ L.toMonoidHom.range :=
      Subgroup.topologicalClosure_minimal _
        (Subgroup.zpowers_le.2 ⟨(1 : Ẑ).toMul, hat_one g⟩)
        (isCompact_range (map_continuous L)).isClosed
    obtain ⟨a, ha⟩ := h1 hc
    exact ⟨.ofMul a, ha.symm⟩
  · rintro ⟨a, rfl⟩
    exact pow_mem_closedZpowers g a

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [TotallyDisconnectedSpace E] {σ ρ : E} {θ : E →* Perm (ZMod 3)}

/-- `L_0` is isomorphic to `Ẑ`: the exponent of `l_0` is determined. -/
lemma pow_loop_injective (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) :
    Function.Injective fun a : Ẑ => pow ((σ * ρ) ^ 2) a := by
  intro a b hab
  have : CompactSpace θ.ker :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ h.isOpen).isCompact
  let ι : θ.ker →ₜ* E := ⟨θ.ker.subtype, continuous_subtypeVal⟩
  have h1 : pow (h.loops 0) a = pow (h.loops 0) b := by
    refine Subtype.val_injective ?_
    change ι (pow (h.loops 0) a) = ι (pow (h.loops 0) b)
    rw [map_hat, map_hat]
    exact hab
  refine TauCeti.zHat.ext_of_toZMod fun n => ?_
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  obtain ⟨φ, hφ, h2⟩ := (h.isLoopBasis hE).isFreeProfinite.exists_hom
    (ULift.{u} (Multiplicative (ZMod n))) fun _ => ⟨.ofAdd 1⟩
  let ψ : θ.ker →ₜ* Multiplicative (ZMod n) :=
    ⟨MulEquiv.ulift.toMonoidHom.comp φ, by
      refine continuous_of_continuousAt_one (MulEquiv.ulift.toMonoidHom.comp φ) ?_
      refine continuousAt_const.congr (f := fun _ => 1) ?_
      filter_upwards [hφ.mem_nhds (one_mem φ.ker)] with z hz
      change (1 : Multiplicative (ZMod n)) = (φ z).down
      rw [show φ z = 1 from hz]
      rfl⟩
  have h3 : ψ (h.loops 0) = .ofAdd 1 := congr_arg ULift.down (h2 (.inr 0))
  have h4 := congr_arg ψ h1
  rw [map_hat, map_hat, h3] at h4
  rw [TauCeti.zHat.toZMod_apply, TauCeti.zHat.toZMod_apply]
  exact congr_arg Multiplicative.toAdd h4

/-- The exponent of `ε_0` is determined. -/
lemma pow_eps_injective (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) :
    Function.Injective fun a : Ẑ => pow (σ * ρ) a := fun a b hab =>
  pow_loop_injective hE h (by
    change pow _ a = pow _ b
    rw [pow_sq, pow_sq, show pow (σ * ρ) a = pow (σ * ρ) b from hab])

/-- `ε_0^{2a+1} = l_0^a ε_0`. -/
lemma pow_eps (a : Ẑ) : pow (σ * ρ) (2 * a + 1) = pow ((σ * ρ) ^ 2) a * (σ * ρ) := by
  rw [hat_add, hat_one, pow_sq']

/-- An element of `Ẑ` is even or odd. -/
lemma exists_two_mul (p : Ẑ) : ∃ a : Ẑ, p = 2 * a ∨ p = 2 * a + 1 := by
  have h1 : IsClosed (Set.range (fun a : Ẑ => 2 * a) ∪ Set.range fun a : Ẑ => 2 * a + 1) :=
    ((isCompact_range (continuous_const.mul continuous_id)).union
      (isCompact_range ((continuous_const.mul continuous_id).add continuous_const))).isClosed
  have h2 := TauCeti.zHat.denseRange_intCast.induction_on (p := fun b : Ẑ =>
    b ∈ Set.range (fun a : Ẑ => 2 * a) ∪ Set.range fun a : Ẑ => 2 * a + 1) p h1 fun k => by
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
      · exact Or.inl ⟨m, by push_cast; rfl⟩
      · exact Or.inr ⟨m, by push_cast; rfl⟩
  obtain ⟨a, ha⟩ | ⟨a, ha⟩ := h2
  exacts [⟨a, Or.inl ha.symm⟩, ⟨a, Or.inr ha.symm⟩]

/-- A unit of `Ẑ` is odd. -/
lemma exists_eq_two_mul_add_one {p : Ẑ} (hp : IsUnit p) : ∃ a : Ẑ, p = 2 * a + 1 := by
  obtain ⟨a, rfl | rfl⟩ := exists_two_mul p
  · have h1 := hp.map (TauCeti.zHat.toZMod 2)
    rw [map_mul, map_ofNat] at h1
    have h2 : ∀ t : ZMod 2, ¬ IsUnit (2 * t) := by decide
    exact absurd h1 (h2 _)
  · exact ⟨a, rfl⟩

/-- The exponents of the generators of `L_0` are the units. -/
lemma isUnit_of_closedZpowers (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) {p : Ẑ}
    (hp : closedZpowers (pow ((σ * ρ) ^ 2) p) = closedZpowers ((σ * ρ) ^ 2)) : IsUnit p := by
  obtain ⟨q, hq⟩ := mem_closedZpowers_iff.1 (hp.ge (mem_closedZpowers _))
  refine IsUnit.of_mul_eq_one q (pow_loop_injective hE h ?_)
  change pow _ (p * q) = pow _ 1
  rw [hat_mul, ← hq, hat_one]

lemma map_closedZpowers (u : MulAut E) (huc : Continuous u) (e : E) :
    (closedZpowers e).map u.toMonoidHom = closedZpowers (u e) := by
  let v : E →ₜ* E := ⟨u.toMonoidHom, huc⟩
  ext z
  rw [mem_closedZpowers_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := mem_closedZpowers_iff.1 hc
    exact ⟨a, map_hat v e a⟩
  · rintro ⟨a, rfl⟩
    exact ⟨pow e a, pow_mem_closedZpowers e a, map_hat v e a⟩

/-! ### Pages 68–69: the corollary -/

/-- `u(ε_0)` is conjugate to `ε_0^p` in `𝔊̂⁺_{0,3}`. -/
def ConjEps (σ ρ : E) (u : MulAut E) (p : Ẑ) : Prop :=
  ∃ g, u (σ * ρ) = g * pow (σ * ρ) p * g⁻¹

/-- `u(l_0)` is conjugate to `l_0^p` in `Π̂_{0,3}`. -/
def ConjLoop (σ ρ : E) (θ : E →* Perm (ZMod 3)) (u : MulAut E) (p : Ẑ) : Prop :=
  ∃ g, θ g = 1 ∧ u ((σ * ρ) ^ 2) = g * pow ((σ * ρ) ^ 2) p * g⁻¹

lemma theta_pow_eps (h : IsProj σ ρ θ) {p : Ẑ} (hp : IsUnit p) :
    θ (pow (σ * ρ) p) = θ (σ * ρ) := by
  obtain ⟨a, rfl⟩ := exists_eq_two_mul_add_one hp
  rw [pow_eps, map_mul, theta_eq_one h (pow_mem_closedZpowers _ a), one_mul]

/-- Page 68, a) implies b), with the same `p`. -/
theorem ConjEps.conjLoop (h : IsProj σ ρ θ) {u : MulAut E} (hu : ∀ e, θ (u e) = θ e) {p : Ẑ}
    (hp : IsUnit p) (ha : ConjEps σ ρ u p) : ConjLoop σ ρ θ u p := by
  obtain ⟨g, hg⟩ := ha
  have h1 : θ (σ * ρ) = θ g * θ (σ * ρ) * (θ g)⁻¹ := by
    have h2 := congr_arg θ hg
    rwa [hu, map_mul _ _ g⁻¹, map_mul _ g, map_inv, theta_pow_eps h hp] at h2
  have h2 : θ g = 1 ∨ θ g = θ (σ * ρ) := by
    have h3 : ∀ s t : Perm (ZMod 3), s = Equiv.neg (ZMod 3) * Equiv.addRight 1 →
        s = t * s * t⁻¹ → t = 1 ∨ t = s := by decide
    exact h3 _ _ (by rw [map_mul, h.sigma, h.rho]) h1
  have h3 : u ((σ * ρ) ^ 2) = g * pow ((σ * ρ) ^ 2) p * g⁻¹ := by
    rw [map_pow, hg, conj_pow, pow_sq]
  obtain h2 | h2 := h2
  · exact ⟨g, h2, h3⟩
  · refine ⟨g * (σ * ρ)⁻¹, by rw [map_mul, map_inv, h2, mul_inv_cancel], ?_⟩
    have h4 := (commute_eps (pow_mem_closedZpowers ((σ * ρ) ^ 2) p)).eq
    calc _ = g * ((σ * ρ)⁻¹ * (σ * ρ * pow ((σ * ρ) ^ 2) p)) * g⁻¹ := by
          rw [h3, inv_mul_cancel_left]
      _ = _ := by rw [← h4]; group

/-- Page 69, c) implies a), with the same `p`: `u(ε_0)` is conjugate to `ε_0^p` by the same element
of `Π̂_{0,3}`. The page uses that the square roots of `l_0` are known; here an element with the
square `l_0^p` and the class of `ε_0` is `ε_0^p`. -/
@[montpellier "140-3, 69"]
theorem eps_of_loop (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) {u : MulAut E}
    (hu : ∀ e, θ (u e) = θ e) {p : Ẑ} (hp : IsUnit p) {g : E} (hg : θ g = 1)
    (hgl : u ((σ * ρ) ^ 2) = g * pow ((σ * ρ) ^ 2) p * g⁻¹) :
    u (σ * ρ) = g * pow (σ * ρ) p * g⁻¹ := by
  let e := g⁻¹ * u (σ * ρ) * g
  have h1 : e ^ 2 = pow ((σ * ρ) ^ 2) p := by
    have h2 : e ^ 2 = g⁻¹ * u ((σ * ρ) ^ 2) * g := by
      rw [map_pow, sq, sq]
      change g⁻¹ * u (σ * ρ) * g * (g⁻¹ * u (σ * ρ) * g) = _
      group
    rw [h2, hgl]
    group
  have h3 : θ (e * (σ * ρ)⁻¹) = 1 := by
    change θ (g⁻¹ * u (σ * ρ) * g * (σ * ρ)⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hg, hu, inv_one, one_mul, mul_one,
      mul_inv_cancel]
  have hq := pow_mem_closedZpowers ((σ * ρ) ^ 2) p
  have h4 : e * (σ * ρ)⁻¹ * pow ((σ * ρ) ^ 2) p * (e * (σ * ρ)⁻¹)⁻¹ = pow ((σ * ρ) ^ 2) p := by
    calc _ = e * ((σ * ρ)⁻¹ * (pow ((σ * ρ) ^ 2) p * (σ * ρ))) * e⁻¹ := by group
      _ = e * e ^ 2 * e⁻¹ := by rw [(commute_eps hq).eq, inv_mul_cancel_left, h1]
      _ = e ^ 2 := by group
      _ = _ := h1
  have h5 : pow ((σ * ρ) ^ 2) p ≠ 1 := by
    intro h6
    have h7 : p = 0 := pow_loop_injective hE h
      (h6.trans (map_one (TauCeti.zHat.lift ((σ * ρ) ^ 2))).symm)
    have h8 := hp.map (TauCeti.zHat.toZMod 2)
    rw [h7, map_zero] at h8
    exact absurd h8 (by decide)
  obtain ⟨a, ha⟩ := mem_closedZpowers_iff.1
    (mem_loop_of_conj_mem hE h h3 h5 hq (h4.symm ▸ hq))
  have h6 : e = pow (σ * ρ) (2 * a + 1) := by rw [pow_eps, ← ha, inv_mul_cancel_right]
  have h7 : 2 * a + 1 = p := pow_loop_injective hE h (by
    change pow _ (2 * a + 1) = pow _ p
    rw [← h1, h6, pow_sq])
  rw [← h7, ← h6]
  change _ = g * (g⁻¹ * u (σ * ρ) * g) * g⁻¹
  group

/-- Pages 68–69: the exponent `p` is unique, and it is the same for `ε_0` and for `l_0`. -/
@[montpellier "140-3, 68"]
theorem exponent_unique (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) {u : MulAut E}
    (hu : ∀ e, θ (u e) = θ e) {p p' : Ẑ} (hp : IsUnit p) (hp' : IsUnit p')
    (h1 : ConjEps σ ρ u p ∨ ConjLoop σ ρ θ u p) (h2 : ConjEps σ ρ u p' ∨ ConjLoop σ ρ θ u p') :
    p = p' := by
  obtain ⟨g, hg, h3⟩ := h1.elim (fun h' => h'.conjLoop h hu hp) id
  obtain ⟨g', hg', h4⟩ := h2.elim (fun h' => h'.conjLoop h hu hp') id
  have h5 := eps_of_loop hE h hu hp hg h3
  have h6 := eps_of_loop hE h hu hp' hg' h4
  obtain ⟨a, rfl⟩ := exists_eq_two_mul_add_one hp
  obtain ⟨b, rfl⟩ := exists_eq_two_mul_add_one hp'
  rw [pow_eps] at h5 h6
  have h7 : g'⁻¹ * g * (pow ((σ * ρ) ^ 2) a * (σ * ρ)) * (g'⁻¹ * g)⁻¹ =
      pow ((σ * ρ) ^ 2) b * (σ * ρ) := by
    calc _ = g'⁻¹ * (g * (pow ((σ * ρ) ^ 2) a * (σ * ρ)) * g⁻¹) * g' := by group
      _ = _ := by rw [← h5, h6]; group
  rw [pow_loop_injective hE h (mem_of_conj_eps hE h (by rw [map_mul, map_inv, hg, hg', inv_one,
    one_mul]) (pow_mem_closedZpowers _ b) (pow_mem_closedZpowers _ a) h7).2]

/-- Pages 68–69, the corollary: let `u` be a continuous automorphism of `𝔊̂⁺_{0,3}` that induces
the identity on `𝔖₃`. The conditions are equivalent: a) there is `p ∈ Ẑ^*` such that `u(ε_0)` is
conjugate to `ε_0^p` in `𝔊̂⁺_{0,3}`; b) there is `p ∈ Ẑ^*` such that `u(l_0)` is conjugate to
`l_0^p` in `Π̂_{0,3}`; c) `u` respects the structure of the loops of `Π̂_{0,3}`: it maps each of
the three groups `L_i` to a conjugate of `L_i` in `Π̂_{0,3}`. -/
@[montpellier "140-3, 68"]
theorem loopAut_tfae (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) (u : MulAut E)
    (huc : Continuous u) (hu : ∀ e, θ (u e) = θ e) :
    List.TFAE [∃ p : Ẑ, IsUnit p ∧ ConjEps σ ρ u p, ∃ p : Ẑ, IsUnit p ∧ ConjLoop σ ρ θ u p,
      ∀ i, ∃ g, θ g = 1 ∧ (closedZpowers (h.loops i : E)).map u.toMonoidHom =
        (closedZpowers (h.loops i : E)).map (MulAut.conj g).toMonoidHom] := by
  have hconj (g : E) : Continuous (MulAut.conj g : MulAut E) :=
    (continuous_const.mul continuous_id).mul continuous_const
  tfae_have 1 → 2 := fun ⟨p, hp, h1⟩ => ⟨p, hp, h1.conjLoop h hu hp⟩
  tfae_have 2 → 1 := fun ⟨p, hp, g, hg, h1⟩ => ⟨p, hp, g, eps_of_loop hE h hu hp hg h1⟩
  tfae_have 2 → 3 := by
    rintro ⟨p, hp, g, hg, h1⟩
    have key (k : E) : ∃ g, θ g = 1 ∧
        (closedZpowers (k * (σ * ρ) ^ 2 * k⁻¹)).map u.toMonoidHom =
          (closedZpowers (k * (σ * ρ) ^ 2 * k⁻¹)).map (MulAut.conj g).toMonoidHom := by
      refine ⟨u k * g * k⁻¹, ?_, ?_⟩
      · rw [map_mul, map_mul, hu, hg, map_inv, mul_one, mul_inv_cancel]
      · rw [map_closedZpowers u huc, map_closedZpowers _ (hconj _)]
        have h2 : u (k * (σ * ρ) ^ 2 * k⁻¹) =
            pow (MulAut.conj (u k * g * k⁻¹) (k * (σ * ρ) ^ 2 * k⁻¹)) hp.unit := by
          rw [MulAut.conj_apply, conj_hat, conj_hat, map_mul, map_mul, h1, map_inv, hp.unit_spec]
          group
        rw [h2, closedZpowers_pow]
    have h3 : ρ * σ = σ * (σ * ρ) * σ⁻¹ := by
      rw [inv_eq_of_mul_eq_one_right (by rw [← sq, hE.sq] : σ * σ = 1), ← mul_assoc, ← sq, hE.sq,
        one_mul]
    have h4 : (ρ * σ) ^ 2 = σ * (σ * ρ) ^ 2 * σ⁻¹ := by rw [h3, conj_pow]
    intro i
    fin_cases i
    · have h5 := key 1
      rw [one_mul, inv_one, mul_one] at h5
      exact h5
    · have h5 := key (ρ * σ)
      rw [show ρ * σ * (σ * ρ) ^ 2 * (ρ * σ)⁻¹ = ρ * (σ * (σ * ρ) ^ 2 * σ⁻¹) * ρ⁻¹ by group,
        ← h4] at h5
      exact h5
    · have h5 := key σ
      rw [← h4] at h5
      exact h5
  tfae_have 3 → 2 := by
    intro h1
    obtain ⟨g, hg, h2⟩ := h1 0
    change (closedZpowers ((σ * ρ) ^ 2)).map _ = (closedZpowers ((σ * ρ) ^ 2)).map _ at h2
    rw [map_closedZpowers u huc] at h2
    obtain ⟨c, hc, h3⟩ := h2.le (mem_closedZpowers _)
    obtain ⟨p, rfl⟩ := mem_closedZpowers_iff.1 hc
    have h4 : g * pow ((σ * ρ) ^ 2) p * g⁻¹ = u ((σ * ρ) ^ 2) := h3
    refine ⟨p, isUnit_of_closedZpowers hE h ?_, g, hg, h4.symm⟩
    refine Subgroup.map_injective (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective ?_
    rw [map_closedZpowers _ (hconj g), MulAut.conj_apply, h4, h2]
  tfae_finish

/-! ### Pages 70–72: the automorphisms that fix `σ_∞` -/

/-- Page 72, (43) and the remark beside it: `u(ε_0) = g_0 ε_0^{2γ+1} g_0⁻¹`. The page finds that
this relation adds nothing to the others. -/
@[montpellier "140-3, 72"]
theorem eps_eq (hE : IsModularBasis σ ρ) (u : E →* E) {g₀ : E} {γ : Ẑ} (hσ : u σ = σ)
    (hρ : u ρ = elemG σ ρ g₀ (pow ((σ * ρ) ^ 2) γ) * ρ) :
    u (σ * ρ) = g₀ * pow (σ * ρ) (2 * γ + 1) * g₀⁻¹ := by
  rw [map_mul, hσ, hρ, sigma_mul_elemG hE.sq, pow_eps]

/-- Pages 70–71, (40): a continuous automorphism `u` of `𝔊̂⁺_{0,3}` that induces the identity on
`𝔖₃`, fixes `σ_∞` and maps `L_0` to a conjugate in `Π̂_{0,3}` is given by `g_0 ∈ Π̂_{0,3}` and
`γ ∈ Ẑ`: `u(ρ) = g ρ`, `g = σ_∞(g_0) l_1^γ ρ(g_0)⁻¹`. -/
@[montpellier "140-3, 70"]
theorem exists_exponent (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) (u : MulAut E)
    (huc : Continuous u) (hu : ∀ e, θ (u e) = θ e) (hσ : u σ = σ) {a : E} (ha : θ a = 1)
    (hL : (closedZpowers ((σ * ρ) ^ 2)).map u.toMonoidHom =
      (closedZpowers ((σ * ρ) ^ 2)).map (MulAut.conj a).toMonoidHom) :
    ∃ (g₀ : E) (γ : Ẑ), θ g₀ = 1 ∧ u ρ = elemG σ ρ g₀ (pow ((σ * ρ) ^ 2) γ) * ρ := by
  obtain ⟨g₀, c, hd, h1⟩ := exists_isDatum hE h u huc hu hσ ha hL
  obtain ⟨γ, rfl⟩ := mem_closedZpowers_iff.1 hd.loop
  exact ⟨g₀, γ, hd.mem, h1⟩

/-- Pages 70–71: `γ` is determined by `u`, and `g_0` is determined modulo `L_0`. -/
@[montpellier "140-3, 71"]
theorem exponent_eq_iff (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) {g₀ g₀' : E} {γ γ' : Ẑ}
    (hg : θ g₀ = 1) (hg' : θ g₀' = 1) :
    elemG σ ρ g₀ (pow ((σ * ρ) ^ 2) γ) = elemG σ ρ g₀' (pow ((σ * ρ) ^ 2) γ') ↔
      γ' = γ ∧ g₀⁻¹ * g₀' ∈ closedZpowers ((σ * ρ) ^ 2) := by
  rw [elemG_eq_iff hE h hg hg' (pow_mem_closedZpowers _ _) (pow_mem_closedZpowers _ _),
    (pow_loop_injective hE h).eq_iff]

/-- Pages 71–72: if `g_0 ∈ Π̂_{0,3}` and `γ ∈ Ẑ` satisfy the relation (38), `g ρ(g) ρ²(g) = 1` for
`g = σ_∞(g_0) l_1^γ ρ(g_0)⁻¹`, there is a unique continuous endomorphism `u` with (36),
`u(σ_∞) = σ_∞` and `u(ρ) = g ρ`. It is an automorphism, it induces the identity on `𝔖₃`, it maps
`L_0` to `int(g_0)(L_0)`, and `2γ + 1` is a unit. That it is an automorphism is in
`isDatum_iff`. -/
@[montpellier "140-3, 71"]
theorem existsUnique_of_exponent (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) {g₀ : E} {γ : Ẑ}
    (hg : θ g₀ = 1) {g : E} (hgg : g = elemG σ ρ g₀ (pow ((σ * ρ) ^ 2) γ))
    (h38 : g * (ρ * g * ρ⁻¹) * (ρ ^ 2 * g * (ρ ^ 2)⁻¹) = 1) :
    IsUnit (2 * γ + 1) ∧ ∃! u : E →ₜ* E, (u σ = σ ∧ u ρ = g * ρ) ∧ Function.Bijective u ∧
      (∀ e, θ (u e) = θ e) ∧ (closedZpowers ((σ * ρ) ^ 2)).map u.toMonoidHom =
        (closedZpowers ((σ * ρ) ^ 2)).map (MulAut.conj g₀).toMonoidHom := by
  have hc := pow_mem_closedZpowers ((σ * ρ) ^ 2) γ
  have hd : IsDatum σ ρ θ g₀ (pow ((σ * ρ) ^ 2) γ) := by
    refine (isDatum_iff hE h).2 ⟨hg, hc, ?_⟩
    rw [← mul_rho_pow hE.cube, elemXi_iff hE.sq (commute_eps hc), ← hgg, mul_rho_pow hE.cube, h38]
  subst hgg
  obtain ⟨u, ⟨h1, h2, h3, -, h4, h5⟩, h6⟩ := hd.existsUnique hE h
  refine ⟨isUnit_of_closedZpowers hE h ?_, u, ⟨h1, h2, h3, h4⟩, fun v hv => ?_⟩
  · rw [hat_add, hat_one, ← pow_sq', pow_sq]
    exact h5
  · refine (hE.lift E σ _ hE.sq ?_).unique hv.1 h1
    rw [mul_rho_pow hE.cube, h38]

/-! ### Page 82 -/

/-- Page 82: the system (62) in `ξ`, `g_0`, `γ`, `β`, where `X` stands for `φ̂(ξ)`. -/
def Eq62 (σ ρ X ξ g₀ : E) (γ β : Ẑ) : Prop :=
  ξ * (ρ * ξ * ρ⁻¹) * (ρ ^ 2 * ξ * (ρ ^ 2)⁻¹) = 1 ∧
    ξ * ((σ * g₀ * σ⁻¹)⁻¹ * g₀) = pow ((σ * ρ) ^ 2) γ ∧ g₀ = X * pow (σ * ρ) (γ - β) ∧
      IsUnit (2 * γ + 1)

/-- Page 82: the system (63) in `ξ`, `r`, `s`, where `X` stands for `φ̂(ξ)` and `ε_1 = ρ σ`. -/
def Eq63 (σ ρ X ξ : E) (r s : Ẑ) : Prop :=
  ξ * (ρ * ξ * ρ⁻¹) * (ρ ^ 2 * ξ * (ρ ^ 2)⁻¹) = 1 ∧
    (σ * X * σ⁻¹)⁻¹ * X = pow (ρ * σ) r * ξ⁻¹ * pow (σ * ρ) s ∧ IsUnit (r + s + 1)

/-- Page 82, the elimination of `g_0`: the system (62) for `(ξ, g_0, γ, β)` is equivalent to the
system (63) for `(ξ, r, s)`, `r = γ - β`, `s = γ + β`. The homomorphism `φ̂` occurs only through its
value `X = φ̂(ξ)`. The page asks also that `ξ` and `g_0` be in `Π̂_{0,3}`; this condition is not in
the statement. -/
@[montpellier "140-3, 82"]
theorem eq62_iff_eq63 (hσ : σ ^ 2 = 1) {X ξ : E} {r s : Ẑ} :
    Eq63 σ ρ X ξ r s ↔
      ∃ (g₀ : E) (γ β : Ẑ), r = γ - β ∧ s = γ + β ∧ Eq62 σ ρ X ξ g₀ γ β := by
  have h1 : ρ * σ = σ * (σ * ρ) * σ⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right (by rw [← sq, hσ] : σ * σ = 1), ← mul_assoc, ← sq, hσ, one_mul]
  have key (γ β : Ẑ) : (σ * X * σ⁻¹)⁻¹ * X = pow (ρ * σ) (γ - β) * ξ⁻¹ * pow (σ * ρ) (γ + β) ↔
      ξ * ((σ * (X * pow (σ * ρ) (γ - β)) * σ⁻¹)⁻¹ * (X * pow (σ * ρ) (γ - β))) =
        pow ((σ * ρ) ^ 2) γ := by
    have h2 : pow ((σ * ρ) ^ 2) γ = pow (σ * ρ) (γ + β) * pow (σ * ρ) (γ - β) := by
      rw [← hat_add, pow_sq']
      congr 1
      ring
    rw [h1, conj_hat, h2]
    generalize pow (σ * ρ) (γ - β) = A
    generalize pow (σ * ρ) (γ + β) = B
    have h3 : ξ * ((σ * (X * A) * σ⁻¹)⁻¹ * (X * A)) =
        ξ * (σ * A * σ⁻¹)⁻¹ * ((σ * X * σ⁻¹)⁻¹ * X) * A := by group
    rw [h3, mul_left_inj, ← eq_inv_mul_iff_mul_eq (b := ξ * (σ * A * σ⁻¹)⁻¹)]
    have h4 : (ξ * (σ * A * σ⁻¹)⁻¹)⁻¹ * B = σ * A * σ⁻¹ * ξ⁻¹ * B := by group
    rw [h4]
  constructor
  · rintro ⟨h2, h3, h4⟩
    obtain ⟨a, ha⟩ := exists_eq_two_mul_add_one h4
    have hs : s = a + (a - r) := by linear_combination ha
    have hr : r = a - (a - r) := by ring
    refine ⟨X * pow (σ * ρ) (a - (a - r)), a, a - r, hr, hs, h2, (key a (a - r)).1 ?_, rfl,
      ha ▸ h4⟩
    rw [← hr, ← hs]
    exact h3
  · rintro ⟨g₀, γ, β, rfl, rfl, h2, h3, rfl, h4⟩
    exact ⟨h2, (key γ β).2 h3, by convert h4 using 1; ring⟩

omit [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] in
/-- Page 82, beside (63) and at the foot of the page: the elements `ξ = λ ρ(λ)⁻¹` satisfy the first
equation of (63), and the change of `λ` to `λ' = l_0^α λ` changes `ξ` to `l_0^α ξ l_1^{-α}`; here
`c = l_0^α`, and `ρ(l_0) = l_1`. The other form of `ξ` is in `xi_of_lambda'`; that every solution
has one of the two forms, which the page takes from page 77, is `exists_lambda`. -/
@[montpellier "140-3, 82"]
theorem xi_of_lambda (hρ : ρ ^ 3 = 1) (l c : E) :
    (l * (ρ * l * ρ⁻¹)⁻¹) * (ρ * (l * (ρ * l * ρ⁻¹)⁻¹) * ρ⁻¹) *
        (ρ ^ 2 * (l * (ρ * l * ρ⁻¹)⁻¹) * (ρ ^ 2)⁻¹) = 1 ∧
      c * l * (ρ * (c * l) * ρ⁻¹)⁻¹ = c * (l * (ρ * l * ρ⁻¹)⁻¹) * (ρ * c * ρ⁻¹)⁻¹ := by
  refine ⟨?_, by group⟩
  have h1 : ρ * ρ * ρ = 1 := by rw [← hρ, pow_succ, sq]
  calc _ = l * (ρ * ρ * ρ) * l⁻¹ * (ρ * ρ * ρ)⁻¹ := by group
    _ = 1 := by rw [h1]; group

omit [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] in
/-- Page 82, the second form written beside (63), which is (56) of page 77: the elements
`ξ = λ l_0⁻¹ ρ(λ)⁻¹` satisfy the first equation of (63), and the change of `λ` to `λ' = l_0^α λ`
changes `ξ` to `l_0^α ξ l_1^{-α}`; here `c = l_0^α`, and `ρ(l_0) = l_1`. -/
@[montpellier "140-3, 82"]
theorem xi_of_lambda' (hσ : σ ^ 2 = 1) (hρ : ρ ^ 3 = 1) (l c : E) :
    (l * ((σ * ρ) ^ 2)⁻¹ * (ρ * l * ρ⁻¹)⁻¹) *
        (ρ * (l * ((σ * ρ) ^ 2)⁻¹ * (ρ * l * ρ⁻¹)⁻¹) * ρ⁻¹) *
        (ρ ^ 2 * (l * ((σ * ρ) ^ 2)⁻¹ * (ρ * l * ρ⁻¹)⁻¹) * (ρ ^ 2)⁻¹) = 1 ∧
      c * l * ((σ * ρ) ^ 2)⁻¹ * (ρ * (c * l) * ρ⁻¹)⁻¹ =
        c * (l * ((σ * ρ) ^ 2)⁻¹ * (ρ * l * ρ⁻¹)⁻¹) * (ρ * c * ρ⁻¹)⁻¹ := by
  refine ⟨?_, by group⟩
  have hs : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by rw [← sq, hσ])
  have h1 : l * ((σ * ρ) ^ 2)⁻¹ * (ρ * l * ρ⁻¹)⁻¹ * ρ =
      l * (ρ⁻¹ * σ⁻¹) * ρ⁻¹ * (l * (ρ⁻¹ * σ⁻¹))⁻¹ := by
    calc _ = l * (ρ⁻¹ * σ⁻¹ * ρ⁻¹) * σ⁻¹ * (ρ * l⁻¹) := by rw [sq]; group
      _ = l * (ρ⁻¹ * σ⁻¹ * ρ⁻¹) * σ * (ρ * l⁻¹) :=
        congrArg (fun s => l * (ρ⁻¹ * σ⁻¹ * ρ⁻¹) * s * (ρ * l⁻¹)) hs
      _ = _ := by group
  rw [← mul_rho_pow hρ, h1, conj_pow, inv_pow, hρ]
  group

end Exponent

end Grothendieck.Folder140_3
