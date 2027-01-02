/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_1Extensions
public import Grothendieck.GroupTheory.Folder140_1GammaTwo
import Grothendieck.Attr

/-!
# Folder 140-1: the extensions of `Π^𝔻_{0,3}` as fibre products

The group theory of pages 5, 7, 11, 13, 15, 17, 19, 28, 30, 33, 35, each read on the facsimile. `ℤ`
and `ℤ/N` are written multiplicatively, `fib c q` is the fibre product of `c : A →* C` and `q : B
→* C`, `Ext n = ⟨ρ, σ ∣ ρⁿ = σ²⟩` and `PiD n = ⟨ρ, σ ∣ ρⁿ = σ² = 1⟩` are those of
`Folder140_1Extensions`.

* Page 33: `extEquivFib`, `S𝒯_{1,1} = Ext 3 ≃ Π^𝔻_{0,3} ×_{ℤ/6} ℤ`, `ρ ↦ (ρ, 2)`, `σ ↦ (σ, 3)`;
  proved for every `n ≥ 1` (`Ext n ≃ Π^𝔻_n ×_{ℤ/2n} ℤ`), where the page has `n = 3`.
* Pages 11, 13, `n` odd: `FibOdd`, the group `Π^𝔻_n ×_{ℤ/2n} ℤ`; `star_relations`, `ρ̃*ⁿ = σ̃*² =
  ω̃^{(n² + 1)/2}`; `exists_lifts_iff`, which `ν` occur in `ρ̃ⁿ = σ̃² = ω̃^ν`.
* Page 15: `slEquivFour`, `SL(2, ℤ) ≃ Π^𝔻_{0,3} ×_{ℤ/2} ℤ/4`; `dEquivFour`, `𝔻′₃ ≃ 𝔻₃ ×_{ℤ/2} ℤ/4`;
  `slEquivD`, `SL(2, ℤ) ≃ Π^𝔻_{0,3} ×_{𝔻₃} 𝔻′₃`.
* Page 17: `extToSL_eq_one_iff`, `𝒯_{1,1} = S𝒯_{1,1}/⟨ω²⟩`; `stEquiv`, `S𝒯_{1,1} ≃ SL(2, ℤ)
  ×_{ℤ/12} ℤ`; `stAbEquiv`, `(S𝒯_{1,1})_ab ≃ ℤ`; page 19: `slEquivTwelve`, `SL(2, ℤ) ≃ Π^𝔻_{0,3}
  ×_{ℤ/6} ℤ/12`.
* Page 35: `SP4`, the presented group `SΠ^𝔻_{0,3}(4)`; `toProd4_eq_one_iff`, `toProd4_surjective`,
  its second exact sequence; `stToSP4_omega`, `slToProd4_neg_one`, `spToSP4_injective`, the
  vertical arrows; `stEquivPull`, the square of `S𝒯_{1,1}` is cartesian, so that `S𝒯_{1,1}` is the
  group marked « ? » at the foot of page 28.
* Pages 28, 30: `DTilde = 𝔻₃ ×_{ℤ/2} ℤ`, `extToDTilde_surjective`, `dTildeTo_surjective`,
  `dTildeTo_eq_one_iff`, `extEquivDThree`.
* Page 7: `glToSemi_surjective`, `ker_glToSemi`, the exact sequence `1 → Π_{0,3} → GL(2, ℤ) → 𝔻′₃ ⋊
  {1, τ} → 1`. The page writes the last group `𝔻′₃ × {1, τ}`; `not_surjective_prod` (ours) shows
  that the product cannot be direct.
* Page 5: `conj_rho_zero`, `conj_rho_one`, the two conjugates by `σ̃` that the page computes.

Here `S𝒯_{1,1}` and `𝒯_{1,1}` are the groups `⟨ρ, σ ∣ ρ³ = σ²⟩` and `SL(2, ℤ)`, by which the pages
describe them. Not formalised: that these are the Teichmüller groups of the torus with one boundary
component; the stack `M_{1,1} ≃ (U_{0,3}, 𝔻′₃)` (page 15), `PM_{1,1}` (page 19); `G̃L(2, ℤ)` (page
7).
-/

@[expose] public section

namespace Grothendieck.Folder140_1FibreProducts

open Folder140_1Modular Folder140_1Extensions
open Folder140_1Groups (D3')
open Matrix (SpecialLinearGroup)
open scoped MatrixGroups

/-! ## Fibre products -/

section Fib

variable {A B C E : Type*} [Group A] [Group B] [Group C] [Group E]

/-- The fibre product `A ×_C B`. -/
def fib (c : A →* C) (q : B →* C) : Subgroup (A × B) :=
  (c.comp (MonoidHom.fst A B)).eqLocus (q.comp (MonoidHom.snd A B))

lemma mem_fib {c : A →* C} {q : B →* C} {x : A × B} : x ∈ fib c q ↔ c x.1 = q x.2 := Iff.rfl

/-- A commutative square of groups with `E ⟶ A` surjective is cartesian as soon as `ker(E ⟶ A)` is
mapped bijectively onto `ker(B ⟶ C)`. -/
noncomputable def fibEquiv (p : E →* A) (f : E →* B) (c : A →* C) (q : B →* C)
    (h : c.comp p = q.comp f) (hp : Function.Surjective p)
    (hi : ∀ x, p x = 1 → f x = 1 → x = 1) (hs : ∀ b, q b = 1 → ∃ x, p x = 1 ∧ f x = b) :
    E ≃* fib c q :=
  MulEquiv.ofBijective ((p.prod f).codRestrict (fib c q) fun x => DFunLike.congr_fun h x) (by
    constructor
    · rw [injective_iff_map_eq_one]
      intro x hx
      have := congrArg Subtype.val hx
      exact hi x (congrArg Prod.fst this) (congrArg Prod.snd this)
    · rintro ⟨⟨a, b⟩, hab : c a = q b⟩
      obtain ⟨e, rfl⟩ := hp a
      have he : c (p e) = q (f e) := DFunLike.congr_fun h e
      obtain ⟨x, hx, hx'⟩ := hs (b * (f e)⁻¹) (by rw [map_mul, map_inv, ← hab, he, mul_inv_cancel])
      refine ⟨x * e, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change p (x * e) = p e
        rw [map_mul, hx, one_mul]
      · change f (x * e) = b
        rw [map_mul, hx', inv_mul_cancel_right])

lemma fibEquiv_apply (p : E →* A) (f : E →* B) (c : A →* C) (q : B →* C)
    (h : c.comp p = q.comp f) (hp : Function.Surjective p)
    (hi : ∀ x, p x = 1 → f x = 1 → x = 1) (hs : ∀ b, q b = 1 → ∃ x, p x = 1 ∧ f x = b) (x : E) :
    (fibEquiv p f c q h hp hi hs x).val = (p x, f x) := rfl

end Fib

/-- The reduction `ℤ → ℤ/N`, written multiplicatively. -/
def red (N : ℕ) : Multiplicative ℤ →* Multiplicative (ZMod N) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod N))

lemma red_ofAdd (N : ℕ) (k : ℤ) : red N (.ofAdd k) = .ofAdd (k : ZMod N) := rfl

lemma red_eq_one {N : ℕ} {b : Multiplicative ℤ} (h : red N b = 1) :
    ∃ k : ℤ, b = .ofAdd ((N : ℤ) * k) := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b.toAdd N).1 h
  exact ⟨k, congrArg Multiplicative.ofAdd hk⟩

/-! ## Page 33: `S𝒯_{1,1} ≃ Π^𝔻_{0,3} ×_{ℤ/6} ℤ` -/

section Any

variable (n : ℕ)

/-- `ρ ∈ Π^𝔻_n`. -/
def rD : PiD n := PresentedGroup.of false

/-- `σ ∈ Π^𝔻_n`. -/
def sD : PiD n := PresentedGroup.of true

lemma rD_pow : rD n ^ n = 1 := (d_rel n).1

lemma sD_sq : sD n ^ 2 = 1 := (d_rel n).2

@[simp] lemma extToD_r : extToD n (r n) = rD n := extHom_r ..

@[simp] lemma extToD_s : extToD n (s n) = sD n := extHom_s ..

@[simp] lemma dHom_r {G : Type*} [Group G] (x y : G) (hx : x ^ n = 1) (hy : y ^ 2 = 1) :
    dHom n x y hx hy (rD n) = x := presHom_false ..

@[simp] lemma dHom_s {G : Type*} [Group G] (x y : G) (hx : x ^ n = 1) (hy : y ^ 2 = 1) :
    dHom n x y hx hy (sD n) = y := presHom_true ..

lemma ext_hom_ext {G : Type*} [Group G] {f g : Ext n →* G} (h1 : f (r n) = g (r n))
    (h2 : f (s n) = g (s n)) : f = g :=
  hom_ext_of_closure (closure_r_s n) h1 h2

/-- The homomorphism `Π̃^𝔻_n → ℤ`, `ρ̃ ↦ 2`, `σ̃ ↦ n`. -/
@[montpellier "140-1, 17", montpellier "140-1, 33"]
def deg : Ext n →* Multiplicative ℤ :=
  extHom n (.ofAdd 2) (.ofAdd n) (by
    rw [← ofAdd_nsmul, ← ofAdd_nsmul]
    congr 1
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring)

lemma deg_omega : deg n (r n ^ n) = .ofAdd (2 * (n : ℤ)) := by
  rw [map_pow, deg, extHom_r, ← ofAdd_nsmul]
  congr 1
  simp only [nsmul_eq_mul]
  ring

lemma deg_omega_zpow (k : ℤ) : deg n ((r n ^ n) ^ k) = .ofAdd (2 * (n : ℤ) * k) := by
  rw [map_zpow, deg_omega, ← ofAdd_zsmul]
  congr 1
  simp only [smul_eq_mul]
  ring

/-- The homomorphism `Π^𝔻_n → ℤ/2n`, `ρ ↦ 2`, `σ ↦ n`. -/
@[montpellier "140-1, 33"]
def chi : PiD n →* Multiplicative (ZMod (2 * n)) :=
  dHom n (.ofAdd 2) (.ofAdd (n : ZMod (2 * n)))
    (by
      rw [← ofAdd_nsmul, ← ofAdd_zero]
      congr 1
      rw [nsmul_eq_mul]
      have h := ZMod.natCast_self (2 * n)
      push_cast at h
      exact (mul_comm _ _).trans h)
    (by
      rw [← ofAdd_nsmul, ← ofAdd_zero]
      congr 1
      rw [nsmul_eq_mul]
      exact_mod_cast ZMod.natCast_self (2 * n))

/-- **Page 33**, there for `n = 3`: `⟨ρ, σ ∣ ρⁿ = σ²⟩ ≃ Π^𝔻_n ×_{ℤ/2n} ℤ`, `ρ ↦ (ρ, 2)`, `σ ↦ (σ,
n)`, for every `n ≥ 1`. -/
@[montpellier "140-1, 33"]
noncomputable def extEquivFib [NeZero n] : Ext n ≃* fib (chi n) (red (2 * n)) :=
  fibEquiv (extToD n) (deg n) (chi n) (red (2 * n))
    (ext_hom_ext n (by simp [chi, deg, red_ofAdd]) (by simp [chi, deg, red_ofAdd]))
    (extToD_surjective n)
    (fun x hx hd => by
      have h : x ∈ (extToD n).ker := hx
      rw [ker_extToD] at h
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
      rw [deg_omega_zpow] at hd
      have h0 : 2 * (n : ℤ) * k = 0 := hd
      have hn : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne n)
      have : k = 0 := by
        rcases mul_eq_zero.1 h0 with h | h
        · omega
        · exact h
      rw [this, zpow_zero])
    (fun b hb => by
      obtain ⟨k, rfl⟩ := red_eq_one hb
      refine ⟨(r n ^ n) ^ k, ?_, ?_⟩
      · have : (r n ^ n) ^ k ∈ (extToD n).ker := by
          rw [ker_extToD]
          exact Subgroup.zpow_mem_zpowers _ k
        exact this
      · rw [deg_omega_zpow]
        congr 1)

@[montpellier "140-1, 33"]
theorem extEquivFib_apply [NeZero n] :
    (extEquivFib n (r n)).val = (rD n, .ofAdd 2) ∧ (extEquivFib n (s n)).val = (sD n, .ofAdd n) :=
  ⟨Prod.ext (extToD_r n) (extHom_r ..), Prod.ext (extToD_s n) (extHom_s ..)⟩

end Any

/-! ## Pages 11, 13: the normalised lifts for `n` odd -/

section Odd

variable (α : ℕ)

/-- The homomorphism `Π^𝔻_n → ℤ/2n` of page 11, `ρ ↦ n + 1`, `σ ↦ n`, for `n = 2α + 1` odd. -/
@[montpellier "140-1, 11"]
def chiOdd : PiD (2 * α + 1) →* Multiplicative (ZMod (2 * (2 * α + 1))) :=
  dHom (2 * α + 1) (.ofAdd ((2 * α + 1 : ℕ) + 1)) (.ofAdd ((2 * α + 1 : ℕ) : ZMod _))
    (by
      rw [← ofAdd_nsmul, ← ofAdd_zero]
      congr 1
      rw [nsmul_eq_mul]
      have h := ZMod.natCast_self (2 * (2 * α + 1))
      calc _ = ((2 * (2 * α + 1) : ℕ) : ZMod (2 * (2 * α + 1))) * (α + 1) := by
            push_cast
            ring
        _ = 0 := by rw [h, zero_mul])
    (by
      rw [← ofAdd_nsmul, ← ofAdd_zero]
      congr 1
      rw [nsmul_eq_mul]
      exact_mod_cast ZMod.natCast_self (2 * (2 * α + 1)))

/-- The group `Π^𝔻_n ×_{ℤ/2n} ℤ` of page 11. -/
@[montpellier "140-1, 11"]
abbrev FibOdd : Type := fib (chiOdd α) (red (2 * (2 * α + 1)))

/-- `ω̃ = (1, 2n)`. -/
@[montpellier "140-1, 11"]
def omegaOdd : FibOdd α := ⟨(1, .ofAdd (2 * (2 * α + 1 : ℕ) : ℤ)), by
  rw [mem_fib, map_one]
  change 1 = red _ (.ofAdd _)
  rw [red_ofAdd, ← ofAdd_zero]
  congr 1
  exact_mod_cast (ZMod.natCast_self (2 * (2 * α + 1))).symm⟩

lemma omegaOdd_comm (x : FibOdd α) : Commute (omegaOdd α) x :=
  Subtype.ext (Prod.ext ((one_mul _).trans (mul_one _).symm) (mul_comm _ _))

/-- A lift of `x` to `Π^𝔻_n ×_{ℤ/2n} ℤ`. -/
def lift (x : PiD (2 * α + 1)) (k : ℤ)
    (h : chiOdd α x = .ofAdd (k : ZMod (2 * (2 * α + 1)))) : FibOdd α :=
  ⟨(x, .ofAdd k), h⟩

/-- `ρ̃* = (ρ, n² + 1)`. -/
@[montpellier "140-1, 11", montpellier "140-1, 13"]
def rhoStar : FibOdd α := lift α (rD _) ((2 * α + 1) ^ 2 + 1) (by
  rw [chiOdd, dHom_r]
  congr 1
  have h := ZMod.natCast_self (2 * (2 * α + 1))
  have : ((2 * α + 1 : ℕ) : ZMod (2 * (2 * α + 1))) + 1 + (2 * (2 * α + 1) : ℕ) * α =
      (2 * α + 1 : ℕ) + 1 := by rw [h, zero_mul, add_zero]
  rw [← this]
  push_cast
  ring)

/-- `σ̃* = (σ, (n³ + n)/2)`, written `(2α + 1)(2α² + 2α + 1)`. -/
@[montpellier "140-1, 11", montpellier "140-1, 13"]
def sigmaStar : FibOdd α := lift α (sD _) ((2 * α + 1) * (2 * α ^ 2 + 2 * α + 1)) (by
  rw [chiOdd, dHom_s]
  congr 1
  have h := ZMod.natCast_self (2 * (2 * α + 1))
  have : ((2 * α + 1 : ℕ) : ZMod (2 * (2 * α + 1))) + (2 * (2 * α + 1) : ℕ) * (α ^ 2 + α) =
      (2 * α + 1 : ℕ) := by rw [h, zero_mul, add_zero]
  rw [← this]
  push_cast
  ring)

/-- `(n³ + n)/2`. -/
lemma sigmaStar_value : (2 * ((2 * α + 1) * (2 * α ^ 2 + 2 * α + 1)) : ℤ) =
    (2 * α + 1) ^ 3 + (2 * α + 1) := by ring

/-- **Pages 11, 13.** For `n = 2α + 1` odd, the lifts `ρ̃*`, `σ̃*` satisfy `ρ̃*ⁿ = σ̃*² = ω̃^{(n² +
1)/2}`. -/
@[montpellier "140-1, 11", montpellier "140-1, 13"]
theorem star_relations :
    rhoStar α ^ (2 * α + 1) = omegaOdd α ^ (2 * α ^ 2 + 2 * α + 1) ∧
      sigmaStar α ^ 2 = omegaOdd α ^ (2 * α ^ 2 + 2 * α + 1) := by
  constructor
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · change rD _ ^ _ = 1 ^ _
      rw [one_pow]
      exact (d_rel _).1
    · refine congrArg Multiplicative.ofAdd (?_ : (2 * α + 1) • ((2 * α + 1) ^ 2 + 1 : ℤ) =
        (2 * α ^ 2 + 2 * α + 1) • (2 * (2 * α + 1 : ℕ) : ℤ))
      simp only [nsmul_eq_mul]
      push_cast
      ring
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · change sD _ ^ _ = 1 ^ _
      rw [one_pow]
      exact (d_rel _).2
    · refine congrArg Multiplicative.ofAdd
        (?_ : 2 • ((2 * α + 1) * (2 * α ^ 2 + 2 * α + 1) : ℤ) =
          (2 * α ^ 2 + 2 * α + 1) • (2 * (2 * α + 1 : ℕ) : ℤ))
      simp only [nsmul_eq_mul]
      push_cast
      ring

/-- **Page 13.** For `n = 2α + 1` odd there are lifts `ρ̃`, `σ̃` of `ρ`, `σ` with `ρ̃ⁿ = σ̃² =
ω̃^ν` if and only if `ν ≡ (n² + 1)/2` modulo `2n`. -/
@[montpellier "140-1, 13"]
theorem exists_lifts_iff (ν : ℤ) :
    (∃ x y : FibOdd α, x.val.1 = rD _ ∧ y.val.1 = sD _ ∧ x ^ (2 * α + 1) = omegaOdd α ^ ν ∧
      y ^ 2 = omegaOdd α ^ ν) ↔ ν ≡ 2 * α ^ 2 + 2 * α + 1 [ZMOD 2 * (2 * α + 1)] := by
  have two : ((2 * (2 * α + 1) : ℕ) : ℤ) = 2 * (2 * α + 1) := by push_cast; ring
  constructor
  · rintro ⟨⟨⟨_, k⟩, hx⟩, ⟨⟨_, l⟩, hy⟩, rfl, rfl, h1, h2⟩
    have h1' := congrArg (fun z : FibOdd α => (z.val.2).toAdd) h1
    have h2' := congrArg (fun z : FibOdd α => (z.val.2).toAdd) h2
    change (2 * α + 1) • k.toAdd = ν • (2 * (2 * α + 1 : ℕ) : ℤ) at h1'
    change 2 • l.toAdd = ν • (2 * (2 * α + 1 : ℕ) : ℤ) at h2'
    simp only [nsmul_eq_mul, smul_eq_mul] at h1' h2'
    push_cast at h1' h2'
    have hk : k.toAdd = 2 * ν := by
      have : (2 * (α : ℤ) + 1) * (k.toAdd - 2 * ν) = 0 := by linear_combination h1'
      rcases mul_eq_zero.1 this with h | h
      · omega
      · omega
    have hl : l.toAdd = (2 * α + 1) * ν := by linarith
    rw [mem_fib] at hx hy
    have hx' : (((2 * α + 1 : ℕ) + 1 : ℤ) : ZMod (2 * (2 * α + 1))) = (k.toAdd : ZMod _) := by
      have h := hx
      change chiOdd α (rD _) = Multiplicative.ofAdd (k.toAdd : ZMod _) at h
      rw [chiOdd, dHom_r] at h
      push_cast
      exact_mod_cast Multiplicative.ofAdd.injective h
    have hy' : (((2 * α + 1 : ℕ) : ℤ) : ZMod (2 * (2 * α + 1))) = (l.toAdd : ZMod _) := by
      have h := hy
      change chiOdd α (sD _) = Multiplicative.ofAdd (l.toAdd : ZMod _) at h
      rw [chiOdd, dHom_s] at h
      exact_mod_cast Multiplicative.ofAdd.injective h
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, two] at hx' hy'
    rw [hk] at hx'
    rw [hl] at hy'
    obtain ⟨a, ha⟩ := hx'
    obtain ⟨b, hb⟩ := hy'
    push_cast at ha hb
    have hb1 : ν - 1 = 2 * b := by
      have : (2 * (α : ℤ) + 1) * (ν - 1 - 2 * b) = 0 := by linear_combination hb
      rcases mul_eq_zero.1 this with h | h
      · omega
      · omega
    rw [Int.modEq_iff_dvd]
    have ha1 : ν = α + 1 + (2 * α + 1) * a := by linarith
    refine ⟨α - b + α * a, ?_⟩
    linear_combination -(2 * (α : ℤ) + 1) * hb1 + (2 * α : ℤ) * ha1
  · intro h
    obtain ⟨x, hx⟩ := Int.modEq_iff_dvd.1 h
    refine ⟨rhoStar α * omegaOdd α ^ (-2 * x), sigmaStar α * omegaOdd α ^ (-(2 * α + 1) * x),
      ?_, ?_, ?_, ?_⟩
    · change rD (2 * α + 1) * (1 : PiD (2 * α + 1)) ^ (-2 * x) = _
      rw [one_zpow, mul_one]
    · change sD (2 * α + 1) * (1 : PiD (2 * α + 1)) ^ (-(2 * α + 1) * x) = _
      rw [one_zpow, mul_one]
    · rw [((omegaOdd_comm α (rhoStar α)).symm.zpow_right _).mul_pow, (star_relations α).1,
        ← zpow_natCast, ← zpow_natCast (omegaOdd α ^ _), ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      linear_combination hx
    · rw [((omegaOdd_comm α (sigmaStar α)).symm.zpow_right _).mul_pow, (star_relations α).2,
        ← zpow_natCast, ← zpow_natCast (omegaOdd α ^ _), ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      linear_combination hx

end Odd

/-! ## Pages 15, 17, 19: `SL(2, ℤ)` and `S𝒯_{1,1}` as fibre products -/

lemma eq_omega_zpow (n : ℕ) {x : Ext n} (hx : extToD n x = 1) : ∃ k : ℤ, x = (r n ^ n) ^ k := by
  have h : x ∈ (extToD n).ker := hx
  rw [ker_extToD] at h
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
  exact ⟨k, rfl⟩

lemma extToD_omega_zpow (n : ℕ) (k : ℤ) : extToD n ((r n ^ n) ^ k) = 1 := by
  have : (r n ^ n) ^ k ∈ (extToD n).ker := by
    rw [ker_extToD]
    exact Subgroup.zpow_mem_zpowers _ k
  exact this

/-- `S𝒯_{1,1} = ⟨ρ, σ ∣ ρ³ = σ²⟩ → SL(2, ℤ)`. -/
@[montpellier "140-1, 17"]
def extToSL : Ext 3 →* SL(2, ℤ) :=
  extHom 3 rhoZ sigmaZ (rhoZ_pow_three.trans sigmaZ_sq.symm)

lemma extToSL_surjective : Function.Surjective extToSL := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_rhoZ_sigmaZ, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact ⟨r 3, extHom_r ..⟩
  · exact ⟨s 3, extHom_s ..⟩

lemma extToSL_omega : extToSL (r 3 ^ 3) = -1 := by
  rw [map_pow, extToSL, extHom_r, rhoZ_pow_three]

/-- The homomorphism `SL(2, ℤ) → Π^𝔻_{0,3}`, `ρ ↦ ρ`, `σ ↦ σ`. -/
@[montpellier "140-1, 15"]
noncomputable def slToD : SL(2, ℤ) →* PiD 3 :=
  slLift (rD 3) (sD 3) ((rD_pow 3).trans (sD_sq 3).symm)
    (by rw [show 6 = 3 * 2 from rfl, pow_mul, rD_pow, one_pow])

@[simp] lemma slToD_rhoZ : slToD rhoZ = rD 3 := slLift_rhoZ ..

@[simp] lemma slToD_sigmaZ : slToD sigmaZ = sD 3 := slLift_sigmaZ ..

lemma slToD_comp : slToD.comp extToSL = extToD 3 :=
  ext_hom_ext 3 (by simp [extToSL]) (by simp [extToSL])

lemma slToD_surjective : Function.Surjective slToD := fun x => by
  obtain ⟨y, rfl⟩ := extToD_surjective 3 x
  exact ⟨extToSL y, DFunLike.congr_fun slToD_comp y⟩

/-- `1 → {±1} → SL(2, ℤ) → Π^𝔻_{0,3} → 1`. -/
@[montpellier "140-1, 15"]
theorem slToD_eq_one_iff (g : SL(2, ℤ)) : slToD g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := extToSL_surjective g
    obtain ⟨k, rfl⟩ := eq_omega_zpow 3 ((DFunLike.congr_fun slToD_comp y).symm.trans h)
    rw [map_zpow, extToSL_omega]
    rcases Int.even_or_odd k with hk | hk
    · exact Or.inl hk.neg_one_zpow
    · exact Or.inr hk.neg_one_zpow
  · rintro (rfl | rfl)
    · exact map_one _
    · rw [← extToSL_omega]
      exact (DFunLike.congr_fun slToD_comp _).trans ((map_pow _ _ _).trans (by
        rw [extToD_r]
        exact (d_rel 3).1))

/-- **Page 17.** `𝒯_{1,1} = S𝒯_{1,1}/⟨ω²⟩`: the kernel of `⟨ρ, σ ∣ ρ³ = σ²⟩ → SL(2, ℤ)` is
generated by `ω²`, `ω = ρ³`. -/
@[montpellier "140-1, 17"]
theorem extToSL_eq_one_iff (x : Ext 3) : extToSL x = 1 ↔ ∃ k : ℤ, x = (r 3 ^ 3) ^ (2 * k) := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := eq_omega_zpow 3 (x := x) (by
      rw [← slToD_comp, MonoidHom.comp_apply, h, map_one])
    rw [map_zpow, extToSL_omega] at h
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact ⟨m, rfl⟩
    · rw [(odd_two_mul_add_one m).neg_one_zpow] at h
      exact absurd (congrArg (fun g : SL(2, ℤ) => g 0 0) h) (by simp)
  · rintro ⟨k, rfl⟩
    rw [map_zpow, extToSL_omega, (even_two_mul k).neg_one_zpow]

/-- The homomorphism `𝒯_{1,1} = SL(2, ℤ) → ℤ/12` of page 17, `ρ ↦ 2`, `σ ↦ 3`. -/
@[montpellier "140-1, 17"]
noncomputable def degSL : SL(2, ℤ) →* Multiplicative (ZMod 12) :=
  slLift (.ofAdd 2) (.ofAdd 3) (by decide) (by decide)

/-- The homomorphism of page 17 is the fifth power of the one of page 9 (`ρ ↦ 10`, `σ ↦ 3`), so it
is also the abelianisation. -/
@[montpellier "140-1, 17"]
theorem degSL_eq (g : SL(2, ℤ)) : degSL g = ab12 g ^ 5 := by
  have h : degSL = (powMonoidHom 5).comp ab12 :=
    hom_ext_of_closure closure_rhoZ_sigmaZ
      (by simp only [degSL, slLift_rhoZ, MonoidHom.comp_apply, ab12_values.1]; decide)
      (by simp only [degSL, slLift_sigmaZ, MonoidHom.comp_apply, ab12_values.2.1]; decide)
  exact DFunLike.congr_fun h g

lemma degSL_neg_one : degSL (-1) = .ofAdd 6 := by
  rw [← sigmaZ_sq, map_pow, degSL, slLift_sigmaZ]
  decide

/-- **Page 17.** `S𝒯_{1,1}` is the inverse image, by `𝒯_{1,1} → ℤ/12`, of the extension `ℤ → ℤ/12`:
`⟨ρ, σ ∣ ρ³ = σ²⟩ ≃ SL(2, ℤ) ×_{ℤ/12} ℤ`, `ρ ↦ (ρ, 2)`, `σ ↦ (σ, 3)`. -/
@[montpellier "140-1, 17", montpellier "140-1, 19"]
noncomputable def stEquiv : Ext 3 ≃* fib degSL (red 12) :=
  fibEquiv extToSL (deg 3) degSL (red 12)
    (ext_hom_ext 3 (by simp [extToSL, degSL, deg, red_ofAdd])
      (by simp [extToSL, degSL, deg, red_ofAdd]))
    extToSL_surjective
    (fun x hx hd => by
      obtain ⟨k, rfl⟩ := (extToSL_eq_one_iff x).1 hx
      rw [deg_omega_zpow] at hd
      have h0 : 2 * ((3 : ℕ) : ℤ) * (2 * k) = 0 := hd
      have : k = 0 := by omega
      rw [this, mul_zero, zpow_zero])
    (fun b hb => by
      obtain ⟨k, rfl⟩ := red_eq_one hb
      refine ⟨(r 3 ^ 3) ^ (2 * k), (extToSL_eq_one_iff _).2 ⟨k, rfl⟩, ?_⟩
      rw [deg_omega_zpow]
      congr 1
      push_cast
      ring)

/-- The reduction `ℤ/N → ℤ/M` for `M ∣ N`, written multiplicatively. -/
def redTo {M N : ℕ} (h : M ∣ N) : Multiplicative (ZMod N) →* Multiplicative (ZMod M) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom h (ZMod M)).toAddMonoidHom

/-- The homomorphism `Π^𝔻_{0,3} → ℤ/2`, `ρ ↦ 0`, `σ ↦ 1`. -/
@[montpellier "140-1, 15"]
def sgnD : PiD 3 →* Multiplicative (ZMod 2) := dHom 3 (.ofAdd 0) (.ofAdd 1) (by decide) (by decide)

/-- The homomorphism `SL(2, ℤ) → ℤ/4`, `ρ ↦ 2`, `σ ↦ 3`. -/
@[montpellier "140-1, 15"]
noncomputable def degFour : SL(2, ℤ) →* Multiplicative (ZMod 4) :=
  slLift (.ofAdd 2) (.ofAdd 3) (by decide) (by decide)

lemma degFour_neg_one : degFour (-1) = .ofAdd 2 := by
  rw [← sigmaZ_sq, map_pow, degFour, slLift_sigmaZ]
  decide

lemma slToD_neg_one : slToD (-1) = 1 := (slToD_eq_one_iff _).2 (Or.inr rfl)

/-- **Page 15.** `SL(2, ℤ) ≃ Π^𝔻_{0,3} ×_{ℤ/2} ℤ/4`, `ρ ↦ ρ′ = (ρ, 2)`, `σ ↦ σ′ = (σ, 3)`. -/
@[montpellier "140-1, 15"]
noncomputable def slEquivFour : SL(2, ℤ) ≃* fib sgnD (redTo (by decide : 2 ∣ 4)) :=
  fibEquiv slToD degFour sgnD (redTo (by decide : 2 ∣ 4))
    (hom_ext_of_closure closure_rhoZ_sigmaZ
      (by simp only [MonoidHom.comp_apply, slToD_rhoZ, degFour, slLift_rhoZ, sgnD, dHom_r]; decide)
      (by
        simp only [MonoidHom.comp_apply, slToD_sigmaZ, degFour, slLift_sigmaZ, sgnD, dHom_s]
        decide))
    slToD_surjective
    (fun g hg hd => by
      rcases (slToD_eq_one_iff g).1 hg with rfl | rfl
      · rfl
      · rw [degFour_neg_one] at hd
        exact absurd hd (by decide))
    (fun b hb => by
      have key : ∀ b : Multiplicative (ZMod 4), redTo (by decide : 2 ∣ 4) b = 1 →
          b = 1 ∨ b = .ofAdd 2 := by decide
      rcases key b hb with rfl | rfl
      · exact ⟨1, map_one _, map_one _⟩
      · exact ⟨-1, slToD_neg_one, degFour_neg_one⟩)

/-- **Page 19.** `SL(2, ℤ) ≃ Π^𝔻_{0,3} ×_{ℤ/6} ℤ/12`, `ρ ↦ (ρ, 2)`, `σ ↦ (σ, 3)`. -/
@[montpellier "140-1, 19"]
noncomputable def slEquivTwelve : SL(2, ℤ) ≃* fib (chi 3) (redTo (by decide : 2 * 3 ∣ 12)) :=
  fibEquiv slToD degSL (chi 3) (redTo (by decide : 2 * 3 ∣ 12))
    (hom_ext_of_closure closure_rhoZ_sigmaZ
      (by simp only [MonoidHom.comp_apply, slToD_rhoZ, degSL, slLift_rhoZ, chi, dHom_r]; decide)
      (by
        simp only [MonoidHom.comp_apply, slToD_sigmaZ, degSL, slLift_sigmaZ, chi, dHom_s]
        decide))
    slToD_surjective
    (fun g hg hd => by
      rcases (slToD_eq_one_iff g).1 hg with rfl | rfl
      · rfl
      · rw [degSL_neg_one] at hd
        exact absurd hd (by decide))
    (fun b hb => by
      have key : ∀ b : Multiplicative (ZMod 12), redTo (by decide : 2 * 3 ∣ 12) b = 1 →
          b = 1 ∨ b = .ofAdd 6 := by decide
      rcases key b hb with rfl | rfl
      · exact ⟨1, map_one _, map_one _⟩
      · exact ⟨-1, slToD_neg_one, degSL_neg_one⟩)

/-- The projection `𝔻′₃ → 𝔻₃`, `ρ ↦ ρ`, `σ ↦ σ`. -/
@[montpellier "140-1, 15"]
def prD : D3' →* DihedralGroup 3 where
  toFun
    | .a i => .r (ZMod.castHom (by decide : 3 ∣ 2 * 3) (ZMod 3) i)
    | .xa i => .sr (ZMod.castHom (by decide : 3 ∣ 2 * 3) (ZMod 3) i)
  map_one' := by decide
  map_mul' := by decide

/-- The homomorphism `𝔻′₃ → ℤ/4`, `ρ ↦ 2`, `σ ↦ 3`. -/
@[montpellier "140-1, 15"]
def prFour : D3' →* Multiplicative (ZMod 4) where
  toFun
    | .a i => .ofAdd (2 * (i.val : ZMod 4))
    | .xa i => .ofAdd (3 + 2 * (i.val : ZMod 4))
  map_one' := by decide
  map_mul' := by decide

/-- The canonical homomorphism `𝔻₃ → ℤ/2`. -/
@[montpellier "140-1, 15"]
def sgnDih : DihedralGroup 3 →* Multiplicative (ZMod 2) where
  toFun
    | .r _ => .ofAdd 0
    | .sr _ => .ofAdd 1
  map_one' := by decide
  map_mul' := by decide

/-- **Page 15.** `𝔻′₃ ≃ 𝔻₃ ×_{ℤ/2} ℤ/4`; here `𝔻′₃` is the dicyclic group of page 7. -/
@[montpellier "140-1, 15"]
noncomputable def dEquivFour : D3' ≃* fib sgnDih (redTo (by decide : 2 ∣ 4)) :=
  fibEquiv prD prFour sgnDih (redTo (by decide : 2 ∣ 4)) (MonoidHom.ext (by decide)) (by decide)
    (by decide) (by decide)

/-- **Page 15.** The upper square is cartesian: `SL(2, ℤ) ≃ Π^𝔻_{0,3} ×_{𝔻₃} 𝔻′₃`. -/
@[montpellier "140-1, 15"]
noncomputable def slEquivD : SL(2, ℤ) ≃* fib (dToD 3) prD :=
  fibEquiv slToD Folder140_1GammaTwo.toD3' (dToD 3) prD
    (hom_ext_of_closure closure_rhoZ_sigmaZ
      (by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Folder140_1GammaTwo.toD3'_rhoZ, slToD_rhoZ,
          dToD, dHom_r]
        decide)
      (by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Folder140_1GammaTwo.toD3'_sigmaZ,
          slToD_sigmaZ, dToD, dHom_s]
        decide))
    slToD_surjective
    (fun g hg hd => by
      rcases (slToD_eq_one_iff g).1 hg with rfl | rfl
      · rfl
      · rw [← sigmaZ_sq, map_pow, Folder140_1GammaTwo.toD3'_sigmaZ] at hd
        exact absurd hd (by decide))
    (fun b hb => by
      have key : ∀ b : D3', prD b = 1 → b = 1 ∨ b = Folder140_1Groups.sigma ^ 2 := by decide
      rcases key b hb with rfl | rfl
      · exact ⟨1, map_one _, map_one _⟩
      · refine ⟨-1, slToD_neg_one, ?_⟩
        rw [← sigmaZ_sq, map_pow, Folder140_1GammaTwo.toD3'_sigmaZ])

/-! ## Page 17: the abelianisation of `S𝒯_{1,1}` -/

/-- The class of `σρ⁻¹`, a generator of `(S𝒯_{1,1})_ab`. -/
def stGen : Group.Abelianization (Ext 3) :=
  Group.Abelianization.of (s 3) * (Group.Abelianization.of (r 3))⁻¹

lemma stGen_pow : stGen ^ 2 = Group.Abelianization.of (r 3) ∧
    stGen ^ 3 = Group.Abelianization.of (s 3) := by
  have h : (Group.Abelianization.of (r 3)) ^ 3 = Group.Abelianization.of (s 3) ^ 2 := by
    rw [← map_pow, r_pow, map_pow]
  unfold stGen
  generalize Group.Abelianization.of (r 3) = a at h ⊢
  generalize Group.Abelianization.of (s 3) = b at h ⊢
  constructor
  · rw [mul_pow, ← h, inv_pow, pow_succ, mul_comm (a ^ 2), mul_inv_cancel_right]
  · rw [mul_pow, inv_pow, h, pow_succ, mul_comm (b ^ 2), mul_inv_cancel_right]

/-- **Page 17.** `(S𝒯_{1,1})_ab ≃ ℤ`, `ρ ↦ 2`, `σ ↦ 3`, `ω ↦ 6`. -/
@[montpellier "140-1, 17"]
def stAbEquiv : Group.Abelianization (Ext 3) ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv (Group.Abelianization.lift (deg 3)) (zpowersHom _ stGen)
    (by
      apply Group.Abelianization.hom_ext
      apply ext_hom_ext
      · change zpowersHom _ stGen (deg 3 (r 3)) = Group.Abelianization.of (r 3)
        rw [deg, extHom_r, zpowersHom_apply]
        exact_mod_cast stGen_pow.1
      · change zpowersHom _ stGen (deg 3 (s 3)) = Group.Abelianization.of (s 3)
        rw [deg, extHom_s, zpowersHom_apply]
        exact_mod_cast stGen_pow.2)
    (by
      ext
      rfl)

/-! ## Pages 28, 35: the extension `SΠ^𝔻_{0,3}(4)` -/

/-- The relators `ρ³ϖ⁴`, `σ²ϖ⁴`, `[ϖ, ρ]`, `[ϖ, σ]`; the generators `ρ`, `σ`, `ϖ` are `0`, `1`,
`2`. -/
def rels4 : Set (FreeGroup (Fin 3)) :=
  {.of 0 ^ 3 * .of 2 ^ 4, .of 1 ^ 2 * .of 2 ^ 4, .of 2 * .of 0 * (.of 2)⁻¹ * (.of 0)⁻¹,
    .of 2 * .of 1 * (.of 2)⁻¹ * (.of 1)⁻¹}

/-- **Page 35.** `SΠ^𝔻_{0,3}(4) = ⟨ρ, σ, ϖ ∣ ρ³ = σ² = ϖ⁻⁴, ϖ central⟩`; `ϖ⁴ = ω⁻¹ = ω′`. -/
@[montpellier "140-1, 35"]
abbrev SP4 : Type := PresentedGroup rels4

/-- `ρ ∈ SΠ^𝔻_{0,3}(4)`. -/
def r4 : SP4 := PresentedGroup.of 0

/-- `σ ∈ SΠ^𝔻_{0,3}(4)`. -/
def s4 : SP4 := PresentedGroup.of 1

/-- `ϖ ∈ SΠ^𝔻_{0,3}(4)`. -/
def v4 : SP4 := PresentedGroup.of 2

lemma rel4 {x : FreeGroup (Fin 3)} (h : x ∈ rels4) : PresentedGroup.mk rels4 x = 1 :=
  (PresentedGroup.mk_eq_one_iff).2 (Subgroup.subset_normalClosure h)

lemma r4_pow : r4 ^ 3 * v4 ^ 4 = 1 := by
  have h := rel4 (Or.inl rfl)
  rwa [map_mul, map_pow, map_pow] at h

lemma s4_sq : s4 ^ 2 * v4 ^ 4 = 1 := by
  have h := rel4 (Or.inr (Or.inl rfl))
  rwa [map_mul, map_pow, map_pow] at h

lemma v4_r4 : Commute v4 r4 := by
  have h := rel4 (Or.inr (Or.inr (Or.inl rfl)))
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

lemma v4_s4 : Commute v4 s4 := by
  have h := rel4 (Or.inr (Or.inr (Or.inr rfl)))
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

section hom4

variable {G : Type*} [Group G] (x y z : G) (h1 : x ^ 3 * z ^ 4 = 1) (h2 : y ^ 2 * z ^ 4 = 1)
  (h3 : Commute z x) (h4 : Commute z y)

/-- The homomorphism from `SΠ^𝔻_{0,3}(4)` given by the images `x`, `y`, `z` of `ρ`, `σ`, `ϖ`. -/
def hom4 : SP4 →* G :=
  PresentedGroup.toGroup (f := ![x, y, z]) (by
    rintro _ (rfl | rfl | rfl | rfl)
    · simpa using h1
    · simpa using h2
    · simp [h3.eq]
    · simp [h4.eq])

@[simp] lemma hom4_r : hom4 x y z h1 h2 h3 h4 r4 = x := by simp [hom4, r4]

@[simp] lemma hom4_s : hom4 x y z h1 h2 h3 h4 s4 = y := by simp [hom4, s4]

@[simp] lemma hom4_v : hom4 x y z h1 h2 h3 h4 v4 = z := by simp [hom4, v4]

end hom4

lemma hom4_ext {G : Type*} [Group G] {f g : SP4 →* G} (h1 : f r4 = g r4) (h2 : f s4 = g s4)
    (h3 : f v4 = g v4) : f = g :=
  PresentedGroup.ext fun i => by
    fin_cases i
    · exact h1
    · exact h2
    · exact h3

lemma v4_central (x : SP4) : Commute v4 x := by
  have h : (MulAut.conj v4).toMonoidHom = MonoidHom.id SP4 :=
    hom4_ext (mul_inv_eq_of_eq_mul v4_r4.eq) (mul_inv_eq_of_eq_mul v4_s4.eq)
      (mul_inv_cancel_right v4 v4)
  have hx : v4 * x * v4⁻¹ = x := DFunLike.congr_fun h x
  exact mul_inv_eq_iff_eq_mul.1 hx

/-- The character `ρ ↦ −4`, `σ ↦ −6`, `ϖ ↦ 3` of `SΠ^𝔻_{0,3}(4)` (ours), which shows that `ϖ` has
infinite order. -/
def deg4 : SP4 →* Multiplicative ℤ :=
  hom4 (.ofAdd (-4)) (.ofAdd (-6)) (.ofAdd 3) (by decide) (by decide) (Commute.all _ _)
    (Commute.all _ _)

lemma v4_zpow_injective {k : ℤ} (h : v4 ^ k = 1) : k = 0 := by
  have h' := congrArg deg4 h
  rw [map_zpow, deg4, hom4_v, map_one, ← ofAdd_zsmul] at h'
  have : k * 3 = 0 := h'
  omega

/-- **Page 35.** `SΠ^𝔻_{0,3}(4) → Π^𝔻_{0,3} × ℤ/4`, `ρ ↦ (ρ, 0)`, `σ ↦ (σ, 0)`, `ϖ ↦ (1, 1)`. The
page draws the arrow; the images are those which its other arrows force. -/
@[montpellier "140-1, 35", montpellier "140-1, 28"]
def toProd4 : SP4 →* PiD 3 × Multiplicative (ZMod 4) :=
  hom4 (rD 3, 1) (sD 3, 1) (1, .ofAdd 1)
    (Prod.ext (by simp [rD_pow]) (by decide)) (Prod.ext (by simp [sD_sq]) (by decide))
    (Prod.ext (Commute.one_left _) (Commute.one_right _))
    (Prod.ext (Commute.one_left _) (Commute.one_right _))

@[simp] lemma toProd4_r : toProd4 r4 = (rD 3, 1) := hom4_r ..

@[simp] lemma toProd4_s : toProd4 s4 = (sD 3, 1) := hom4_s ..

@[simp] lemma toProd4_v : toProd4 v4 = (1, .ofAdd 1) := hom4_v ..

/-- **Page 35**, second line: `SΠ^𝔻_{0,3}(4) → Π^𝔻_{0,3} × ℤ/4` is surjective. -/
@[montpellier "140-1, 35", montpellier "140-1, 28"]
theorem toProd4_surjective : Function.Surjective toProd4 := by
  have h1 : ∀ x : PiD 3, (x, (1 : Multiplicative (ZMod 4))) ∈ toProd4.range := by
    intro x
    have h : (⊤ : Subgroup (PiD 3)) ≤ toProd4.range.comap (MonoidHom.inl _ _) := by
      rw [← closure_of_bool, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact ⟨r4, toProd4_r⟩
      · exact ⟨s4, toProd4_s⟩
    exact h (Subgroup.mem_top x)
  rintro ⟨x, a⟩
  obtain ⟨y, hy⟩ := h1 x
  have key : ∀ a : Multiplicative (ZMod 4),
      Multiplicative.ofAdd (1 : ZMod 4) ^ a.toAdd.val = a := by decide
  refine ⟨y * v4 ^ (a.toAdd.val), ?_⟩
  rw [map_mul, hy, map_pow, toProd4_v]
  exact Prod.ext ((congrArg (x * ·) (one_pow _)).trans (mul_one x)) ((one_mul _).trans (key a))

/-- The kernel of `SΠ^𝔻_{0,3}(4) → Π^𝔻_{0,3}` is generated by `ϖ` (p. 28, second line of the first
diagram at the foot). -/
@[montpellier "140-1, 28"]
theorem fst_toProd4_eq_one {x : SP4} (h : (toProd4 x).1 = 1) : ∃ k : ℤ, x = v4 ^ k := by
  have hN : (Subgroup.zpowers v4).Normal := Subgroup.normal_of_le_center
    (Subgroup.zpowers_le.2 (Subgroup.mem_center_iff.2 fun x => (v4_central x).eq.symm))
  let π := QuotientGroup.mk' (Subgroup.zpowers v4)
  have hv : π v4 = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  have e1 := congrArg π r4_pow
  have e2 := congrArg π s4_sq
  rw [map_mul, map_pow, map_pow, hv, one_pow, mul_one, map_one] at e1 e2
  let q : PiD 3 →* SP4 ⧸ Subgroup.zpowers v4 := dHom 3 (π r4) (π s4) e1 e2
  have hq : (q.comp (MonoidHom.fst _ _)).comp toProd4 = π :=
    hom4_ext (by simp [q]) (by simp [q]) (by simp [hv])
  have hx := DFunLike.congr_fun hq x
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.coe_fst, h, map_one] at hx
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq_one_iff _).1 hx.symm)
  exact ⟨k, hk.symm⟩

lemma toProd4_v_zpow (k : ℤ) : (toProd4 (v4 ^ k)).2 = .ofAdd (k : ZMod 4) := by
  rw [map_zpow, toProd4_v, Prod.pow_snd, ← ofAdd_zsmul, zsmul_one]

/-- **Page 35**, second line: the kernel of `SΠ^𝔻_{0,3}(4) → Π^𝔻_{0,3} × ℤ/4` is generated by `ω′ =
ϖ⁴`; it is infinite cyclic by `v4_zpow_injective`. -/
@[montpellier "140-1, 35", montpellier "140-1, 28"]
theorem toProd4_eq_one_iff (x : SP4) : toProd4 x = 1 ↔ ∃ k : ℤ, x = (v4 ^ 4) ^ k := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := fst_toProd4_eq_one (congrArg Prod.fst h)
    have h3 : (k : ZMod 4) = 0 := (toProd4_v_zpow k).symm.trans (congrArg Prod.snd h)
    obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 4).1 h3
    refine ⟨m, ?_⟩
    rw [zpow_mul]
    rfl
  · rintro ⟨k, rfl⟩
    have h1 : toProd4 (v4 ^ 4) = 1 := by
      rw [map_pow, toProd4_v]
      exact Prod.ext (one_pow _) (by decide)
    rw [map_zpow, h1, one_zpow]

lemma v4_pow_mul (x : SP4) (a b : ℕ) : (x * v4 ^ a) ^ b = x ^ b * v4 ^ (a * b) := by
  rw [((v4_central x).symm.pow_right a).mul_pow, pow_mul]

lemma st4_aux : (r4 * v4 ^ 2) ^ 3 = v4 ^ 2 ∧ (s4 * v4 ^ 3) ^ 2 = v4 ^ 2 := by
  constructor
  · rw [v4_pow_mul, show 2 * 3 = 4 + 2 from rfl, pow_add, ← mul_assoc, r4_pow, one_mul]
  · rw [v4_pow_mul, show 3 * 2 = 4 + 2 from rfl, pow_add, ← mul_assoc, s4_sq, one_mul]

/-- **Page 35.** `S𝒯_{1,1} → SΠ^𝔻_{0,3}(4)`, `ρ ↦ ρϖ²`, `σ ↦ σϖ³`. -/
@[montpellier "140-1, 35"]
def stToSP4 : Ext 3 →* SP4 :=
  extHom 3 (r4 * v4 ^ 2) (s4 * v4 ^ 3) (st4_aux.1.trans st4_aux.2.symm)

@[simp] lemma stToSP4_r : stToSP4 (r 3) = r4 * v4 ^ 2 := extHom_r ..

@[simp] lemma stToSP4_s : stToSP4 (s 3) = s4 * v4 ^ 3 := extHom_s ..

/-- **Page 35.** `ω ↦ ϖ²`, and `ω² ↦ ϖ⁴ = ω′`. -/
@[montpellier "140-1, 35"]
theorem stToSP4_omega : stToSP4 (r 3 ^ 3) = v4 ^ 2 ∧ stToSP4 ((r 3 ^ 3) ^ 2) = v4 ^ 4 := by
  have h : stToSP4 (r 3 ^ 3) = v4 ^ 2 := by rw [map_pow, stToSP4_r, st4_aux.1]
  exact ⟨h, by rw [map_pow, h, ← pow_mul]⟩

/-- **Page 35.** `𝒯_{1,1} = SL(2, ℤ) → Π^𝔻_{0,3} × ℤ/4`, `ρ ↦ (ρ, 2)`, `σ ↦ (σ, 3)`. -/
@[montpellier "140-1, 35"]
noncomputable def slToProd4 : SL(2, ℤ) →* PiD 3 × Multiplicative (ZMod 4) := slToD.prod degFour

/-- **Page 35.** `ω ↦ (1, 2)`. -/
@[montpellier "140-1, 35"]
theorem slToProd4_neg_one : slToProd4 (-1) = (1, .ofAdd 2) :=
  Prod.ext slToD_neg_one degFour_neg_one

/-- **Page 35.** `𝒯_{1,1} → Π^𝔻_{0,3} × ℤ/4` is injective. -/
@[montpellier "140-1, 35"]
theorem slToProd4_injective : Function.Injective slToProd4 := by
  rw [injective_iff_map_eq_one]
  intro g hg
  rcases (slToD_eq_one_iff g).1 (congrArg Prod.fst hg) with rfl | rfl
  · rfl
  · rw [slToProd4_neg_one] at hg
    exact absurd (congrArg Prod.snd hg) (by decide)

lemma prod4_aux (x : PiD 3) (k : ℕ) : (x, (1 : Multiplicative (ZMod 4))) * (1, .ofAdd 1) ^ k =
    (x, .ofAdd 1 ^ k) :=
  Prod.ext ((congrArg (x * ·) (one_pow k)).trans (mul_one x)) (one_mul _)

lemma st_square : slToProd4.comp extToSL = toProd4.comp stToSP4 := by
  refine ext_hom_ext 3 ?_ ?_
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, stToSP4_r, map_mul, map_pow, toProd4_r,
      toProd4_v, prod4_aux, extToSL, extHom_r]
    exact Prod.ext slToD_rhoZ ((slLift_rhoZ ..).trans (by decide))
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, stToSP4_s, map_mul, map_pow, toProd4_s,
      toProd4_v, prod4_aux, extToSL, extHom_s]
    exact Prod.ext slToD_sigmaZ ((slLift_sigmaZ ..).trans (by decide))

/-- **Page 35.** The square of `S𝒯_{1,1}`, `𝒯_{1,1}`, `SΠ^𝔻_{0,3}(4)`, `Π^𝔻_{0,3} × ℤ/4` is
cartesian: `S𝒯_{1,1}` is the extension by `ℤ` which is asked for on page 28 (« ? »), the pull-back
to `SL(2, ℤ)` of `1 → ℤ → SΠ^𝔻_{0,3}(4) → Π^𝔻_{0,3} × ℤ/4 → 1`. -/
@[montpellier "140-1, 35", montpellier "140-1, 28"]
noncomputable def stEquivPull : Ext 3 ≃* fib slToProd4 toProd4 :=
  fibEquiv extToSL stToSP4 slToProd4 toProd4 st_square extToSL_surjective
    (fun x hx hd => by
      obtain ⟨k, rfl⟩ := (extToSL_eq_one_iff x).1 hx
      rw [map_zpow, stToSP4_omega.1, ← zpow_natCast, ← zpow_mul] at hd
      have := v4_zpow_injective hd
      have hk : k = 0 := by
        push_cast at this
        omega
      rw [hk, mul_zero, zpow_zero])
    (fun b hb => by
      obtain ⟨k, rfl⟩ := (toProd4_eq_one_iff b).1 hb
      refine ⟨(r 3 ^ 3) ^ (2 * k), (extToSL_eq_one_iff _).2 ⟨k, rfl⟩, ?_⟩
      rw [zpow_mul]
      exact (map_zpow stToSP4 ((r 3 ^ 3) ^ 2) k).trans (congrArg (· ^ k) stToSP4_omega.2))

/-- **Page 35**, first line: `SΠ^𝔻_{0,3} = ⟨ρ, σ ∣ ρ³ = σ²⟩ → SΠ^𝔻_{0,3}(4)`, `ρ ↦ ρ`, `σ ↦ σ`. -/
@[montpellier "140-1, 35", montpellier "140-1, 28"]
def spToSP4 : Ext 3 →* SP4 :=
  extHom 3 r4 s4 ((mul_eq_one_iff_eq_inv.1 r4_pow).trans (mul_eq_one_iff_eq_inv.1 s4_sq).symm)

@[simp] lemma spToSP4_r : spToSP4 (r 3) = r4 := extHom_r ..

@[simp] lemma spToSP4_s : spToSP4 (s 3) = s4 := extHom_s ..

/-- `ω = ρ³` goes to `ϖ⁻⁴ = ω′⁻¹`. -/
@[montpellier "140-1, 35"]
theorem spToSP4_omega : spToSP4 (r 3 ^ 3) = (v4 ^ 4)⁻¹ := by
  rw [map_pow, spToSP4_r]
  exact mul_eq_one_iff_eq_inv.1 r4_pow

/-- **Page 35.** `SΠ^𝔻_{0,3} → SΠ^𝔻_{0,3}(4)` is injective. -/
@[montpellier "140-1, 35", montpellier "140-1, 28"]
theorem spToSP4_injective : Function.Injective spToSP4 := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h : (MonoidHom.fst _ _).comp (toProd4.comp spToSP4) = extToD 3 :=
    ext_hom_ext 3 (by simp) (by simp)
  obtain ⟨k, rfl⟩ := eq_omega_zpow 3 (x := x) (by
    rw [← h, MonoidHom.comp_apply, MonoidHom.comp_apply, hx, map_one, map_one])
  rw [map_zpow, spToSP4_omega, ← zpow_natCast, ← zpow_neg, ← zpow_mul] at hx
  have := v4_zpow_injective hx
  have hk : k = 0 := by
    push_cast at this
    omega
  rw [hk, zpow_zero]

/-! ## Pages 28, 30: the infinite extension `𝔻̃₃` -/

/-- `𝔻̃₃ = 𝔻₃ ×_{ℤ/2} ℤ`. -/
@[montpellier "140-1, 28", montpellier "140-1, 30"]
abbrev DTilde : Subgroup (DihedralGroup 3 × Multiplicative ℤ) := fib sgnDih (red 2)

/-- `𝔻‴₃ = 𝔻₃ ×_{ℤ/2} ℤ/12`. -/
@[montpellier "140-1, 28", montpellier "140-1, 30"]
abbrev DThree : Subgroup (DihedralGroup 3 × Multiplicative (ZMod 12)) :=
  fib sgnDih (redTo (by decide : 2 ∣ 12))

lemma redTo_red : (redTo (by decide : 2 ∣ 12)).comp (red 12) = red 2 := by
  ext
  decide

lemma toD_deg : sgnDih.comp (toD 3) = (red 2).comp (deg 3) :=
  ext_hom_ext 3
    (by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, toD, deg, extHom_r, extHom_r]
      decide)
    (by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, toD, deg, extHom_s, extHom_s]
      decide)

/-- The homomorphism `Π̃^𝔻_{0,3} → 𝔻̃₃`, `ρ ↦ (ρ, 2)`, `σ ↦ (σ, 3)`. -/
@[montpellier "140-1, 28", montpellier "140-1, 30"]
def extToDTilde : Ext 3 →* DTilde :=
  ((toD 3).prod (deg 3)).codRestrict DTilde (DFunLike.congr_fun toD_deg)

/-- **Pages 28, 30.** `Π̃^𝔻_{0,3} → 𝔻̃₃` is surjective. -/
@[montpellier "140-1, 28", montpellier "140-1, 30"]
theorem extToDTilde_surjective : Function.Surjective extToDTilde := by
  rintro ⟨⟨d, k⟩, h : sgnDih d = red 2 k⟩
  have hd : Function.Surjective (toD 3) := by
    have key : ∀ d : DihedralGroup 3, ∃ i j : Fin 3,
        d = .r 1 ^ (i : ℕ) * .sr 0 ^ (j : ℕ) := by decide
    intro d
    obtain ⟨i, j, rfl⟩ := key d
    exact ⟨r 3 ^ (i : ℕ) * s 3 ^ (j : ℕ), by simp [toD]⟩
  obtain ⟨x, rfl⟩ := hd d
  let u : Ext 3 := r 3 ^ 3 * (r 3 * s 3 * r 3 * (s 3)⁻¹)⁻¹
  have hu1 : toD 3 u = 1 := by
    simp only [u, toD, map_mul, map_pow, map_inv, extHom_r, extHom_s]
    decide
  have hu2 : deg 3 u = .ofAdd 2 := by
    simp only [u, deg, map_mul, map_pow, map_inv, extHom_r, extHom_s]
    decide
  have hx : sgnDih (toD 3 x) = red 2 (deg 3 x) := DFunLike.congr_fun toD_deg x
  obtain ⟨m, hm⟩ := red_eq_one (N := 2) (b := k * (deg 3 x)⁻¹) (by
    rw [map_mul, map_inv, ← h, ← hx, mul_inv_cancel])
  refine ⟨u ^ m * x, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change toD 3 (u ^ m * x) = toD 3 x
    rw [map_mul, map_zpow, hu1, one_zpow, one_mul]
  · change deg 3 (u ^ m * x) = k
    rw [map_mul, map_zpow, hu2, ← ofAdd_zsmul, smul_eq_mul, mul_inv_eq_iff_eq_mul.1 hm,
      mul_comm m]
    rfl

/-- The homomorphism `𝔻̃₃ → 𝔻‴₃`. -/
@[montpellier "140-1, 28", montpellier "140-1, 30"]
def dTildeTo : DTilde →* DThree :=
  (((MonoidHom.id _).prodMap (red 12)).comp DTilde.subtype).codRestrict DThree fun x =>
    x.property.trans (DFunLike.congr_fun redTo_red x.val.2).symm

/-- **Pages 28, 30**, `1 → ℤ → 𝔻̃₃ → 𝔻‴₃ → 1`: surjectivity. -/
@[montpellier "140-1, 28", montpellier "140-1, 30"]
theorem dTildeTo_surjective : Function.Surjective dTildeTo := by
  rintro ⟨⟨d, a⟩, h : sgnDih d = redTo _ a⟩
  have key : ∀ a : Multiplicative (ZMod 12), red 12 (.ofAdd (a.toAdd.val : ℤ)) = a := by decide
  refine ⟨⟨(d, .ofAdd (a.toAdd.val : ℤ)), ?_⟩, Subtype.ext (Prod.ext rfl (key a))⟩
  rw [mem_fib, ← redTo_red, MonoidHom.comp_apply, key a]
  exact h

/-- **Pages 28, 30**, `1 → ℤ → 𝔻̃₃ → 𝔻‴₃ → 1`: the kernel is the group of the `(1, 12k)`. -/
@[montpellier "140-1, 28", montpellier "140-1, 30"]
theorem dTildeTo_eq_one_iff (x : DTilde) :
    dTildeTo x = 1 ↔ ∃ k : ℤ, x.val = (1, .ofAdd (12 * k)) := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    obtain ⟨k, hk⟩ := red_eq_one (N := 12) (congrArg Prod.snd h1)
    exact ⟨k, Prod.ext (show x.val.1 = 1 from congrArg Prod.fst h1) hk⟩
  · rintro ⟨k, hk⟩
    refine Subtype.ext (Prod.ext (show x.val.1 = 1 from congrArg Prod.fst hk) ?_)
    change red 12 x.val.2 = 1
    rw [hk, red_ofAdd, ← ofAdd_zero]
    congr 1
    rw [Int.cast_mul]
    exact (congrArg (· * (k : ZMod 12)) (by decide : ((12 : ℤ) : ZMod 12) = 0)).trans (zero_mul _)

lemma slToDThree_aux :
    sgnDih.comp ((dToD 3).comp slToD) = (redTo (by decide : 2 ∣ 12)).comp degSL :=
  hom_ext_of_closure closure_rhoZ_sigmaZ
    (by
      simp only [MonoidHom.comp_apply, slToD_rhoZ, degSL, slLift_rhoZ, dToD, dHom_r]
      decide)
    (by
      simp only [MonoidHom.comp_apply, slToD_sigmaZ, degSL, slLift_sigmaZ, dToD, dHom_s]
      decide)

/-- The homomorphism `SL(2, ℤ) → 𝔻‴₃`, `ρ ↦ (ρ, 2)`, `σ ↦ (σ, 3)`. -/
@[montpellier "140-1, 28", montpellier "140-1, 30"]
noncomputable def slToDThree : SL(2, ℤ) →* DThree :=
  (((dToD 3).comp slToD).prod degSL).codRestrict DThree (DFunLike.congr_fun slToDThree_aux)

/-- **Pages 28, 30.** The square of `S̃L(2, ℤ) = Π̃^𝔻_{0,3}`, `SL(2, ℤ)`, `𝔻̃₃`, `𝔻‴₃` is
cartesian, both kernels being the same `ℤ`. -/
@[montpellier "140-1, 28", montpellier "140-1, 30"]
noncomputable def extEquivDThree : Ext 3 ≃* fib slToDThree dTildeTo :=
  fibEquiv extToSL extToDTilde slToDThree dTildeTo
    (by
      have h1 : ((dToD 3).comp slToD).comp extToSL = toD 3 := by
        rw [MonoidHom.comp_assoc, slToD_comp, dToD_comp]
      have h2 : degSL.comp extToSL = (red 12).comp (deg 3) :=
        ext_hom_ext 3 (by simp [extToSL, degSL, deg, red_ofAdd])
          (by simp [extToSL, degSL, deg, red_ofAdd])
      refine MonoidHom.ext fun x => ?_
      exact Subtype.ext (Prod.ext (DFunLike.congr_fun h1 x) (DFunLike.congr_fun h2 x)))
    extToSL_surjective
    (fun x hx hd => by
      obtain ⟨k, rfl⟩ := (extToSL_eq_one_iff x).1 hx
      have h : deg 3 ((r 3 ^ 3) ^ (2 * k)) = 1 := congrArg (fun z => z.val.2) hd
      rw [deg_omega_zpow] at h
      have h0 : 2 * ((3 : ℕ) : ℤ) * (2 * k) = 0 := h
      have : k = 0 := by omega
      rw [this, mul_zero, zpow_zero])
    (fun b hb => by
      obtain ⟨k, hk⟩ := (dTildeTo_eq_one_iff b).1 hb
      refine ⟨(r 3 ^ 3) ^ (2 * k), (extToSL_eq_one_iff _).2 ⟨k, rfl⟩, Subtype.ext ?_⟩
      rw [hk]
      refine Prod.ext ?_ ?_
      · change toD 3 _ = 1
        rw [← dToD_comp, MonoidHom.comp_apply, extToD_omega_zpow, map_one]
      · change deg 3 _ = _
        rw [deg_omega_zpow]
        congr 1
        push_cast
        ring)

/-! ## Page 7: `1 → Π_{0,3} → GL(2, ℤ) → 𝔻′₃ ⋊ {1, τ} → 1` -/

section GLTwo

open Folder140_1GammaTwo (tauGL toD3' pi03)

lemma units_sq (u : ℤˣ) : u.val * u.val = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> rw [h] <;> rfl

lemma sl_mul_apply (a b : SL(2, ℤ)) (i j : Fin 2) :
    (a * b) i j = a i 0 * b 0 j + a i 1 * b 1 j :=
  (Matrix.mul_apply (M := a.val) (N := b.val)).trans (Fin.sum_univ_two _)

lemma gl_mul_apply (a b : GL (Fin 2) ℤ) (i j : Fin 2) :
    (a * b) i j = a i 0 * b 0 j + a i 1 * b 1 j := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix `g · diag(1, det g)` of `SL(2, ℤ)`, for `g ∈ GL(2, ℤ)`. -/
def slPart (g : GL (Fin 2) ℤ) : SL(2, ℤ) :=
  ⟨!![g 0 0, g 0 1 * (Matrix.GeneralLinearGroup.det g).val;
    g 1 0, g 1 1 * (Matrix.GeneralLinearGroup.det g).val], by
    have h : (Matrix.GeneralLinearGroup.det g).val = g 0 0 * g 1 1 - g 0 1 * g 1 0 :=
      Matrix.det_fin_two _
    have h2 := units_sq (Matrix.GeneralLinearGroup.det g)
    rw [Matrix.det_fin_two_of]
    linear_combination h2 - (Matrix.GeneralLinearGroup.det g).val * h⟩

/-- Conjugation by `diag(1, u)`, `u = ±1`, on `SL(2, ℤ)`. -/
def conjDiag (u : ℤˣ) : SL(2, ℤ) →* SL(2, ℤ) where
  toFun g := ⟨!![g 0 0, g 0 1 * u.val; u.val * g 1 0, g 1 1], by
    have h2 := units_sq u
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two_of]
    linear_combination h - g 0 1 * g 1 0 * h2⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    have h2 := units_sq u
    ext i j
    fin_cases i <;> fin_cases j <;> refine Eq.trans ?_ (sl_mul_apply _ _ _ _).symm
    · change (a * b) 0 0 = a 0 0 * b 0 0 + a 0 1 * u.val * (u.val * b 1 0)
      rw [sl_mul_apply]
      linear_combination -(a 0 1 * b 1 0) * h2
    · change (a * b) 0 1 * u.val = a 0 0 * (b 0 1 * u.val) + a 0 1 * u.val * b 1 1
      rw [sl_mul_apply]
      ring
    · change u.val * (a * b) 1 0 = u.val * a 1 0 * b 0 0 + a 1 1 * (u.val * b 1 0)
      rw [sl_mul_apply]
      ring
    · change (a * b) 1 1 = u.val * a 1 0 * (b 0 1 * u.val) + a 1 1 * b 1 1
      rw [sl_mul_apply]
      linear_combination -(a 1 0 * b 0 1) * h2

lemma slPart_mul (g h : GL (Fin 2) ℤ) :
    slPart (g * h) = slPart g * conjDiag (Matrix.GeneralLinearGroup.det g) (slPart h) := by
  let u := (Matrix.GeneralLinearGroup.det g).val
  let v := (Matrix.GeneralLinearGroup.det h).val
  have h2 : u * u = 1 := units_sq _
  have hd : (Matrix.GeneralLinearGroup.det (g * h)).val = u * v := by
    rw [map_mul, Units.val_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> refine Eq.trans ?_ (sl_mul_apply _ _ _ _).symm
  · change (g * h) 0 0 = g 0 0 * h 0 0 + g 0 1 * u * (u * h 1 0)
    rw [gl_mul_apply]
    linear_combination -(g 0 1 * h 1 0) * h2
  · change (g * h) 0 1 * (Matrix.GeneralLinearGroup.det (g * h)).val =
      g 0 0 * (h 0 1 * v * u) + g 0 1 * u * (h 1 1 * v)
    rw [gl_mul_apply, hd]
    ring
  · change (g * h) 1 0 = g 1 0 * h 0 0 + g 1 1 * u * (u * h 1 0)
    rw [gl_mul_apply]
    linear_combination -(g 1 1 * h 1 0) * h2
  · change (g * h) 1 1 * (Matrix.GeneralLinearGroup.det (g * h)).val =
      g 1 0 * (h 0 1 * v * u) + g 1 1 * u * (h 1 1 * v)
    rw [gl_mul_apply, hd]
    ring

/-- The automorphism of `𝔻′₃` induced by the conjugation by `τ`: `ρ ↦ ρ`, `σ ↦ σω`. -/
def tauAut : MulAut D3' where
  toFun
    | .a i => .a i
    | .xa i => .xa (i + 3)
  invFun
    | .a i => .a i
    | .xa i => .xa (i + 3)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

lemma tauAut_sq : tauAut ^ 2 = 1 := MulEquiv.ext (by decide)

/-- `{1, τ}` acting on `𝔻′₃` by `tauAut`. -/
def tauAct : ℤˣ →* MulAut D3' where
  toFun u := if u = 1 then 1 else tauAut
  map_one' := ite_eq_left rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact (tauAut_sq.symm.trans (sq tauAut))

lemma tauAct_apply (u : ℤˣ) (g : SL(2, ℤ)) : tauAct u (toD3' g) = toD3' (conjDiag u g) := by
  have h : (tauAct u).toMonoidHom.comp toD3' = toD3'.comp (conjDiag u) := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · refine hom_ext_of_closure closure_rhoZ_sigmaZ ?_ ?_
      · change toD3' rhoZ = toD3' (conjDiag 1 rhoZ)
        rw [show conjDiag 1 rhoZ = rhoZ by decide]
      · change toD3' sigmaZ = toD3' (conjDiag 1 sigmaZ)
        rw [show conjDiag 1 sigmaZ = sigmaZ by decide]
    · refine hom_ext_of_closure closure_rhoZ_sigmaZ ?_ ?_
      · change tauAut (toD3' rhoZ) = toD3' (conjDiag (-1) rhoZ)
        rw [show conjDiag (-1) rhoZ = sigmaZ * rhoZ⁻¹ * sigmaZ⁻¹ by decide, map_mul, map_mul,
          map_inv, map_inv, Folder140_1GammaTwo.toD3'_rhoZ, Folder140_1GammaTwo.toD3'_sigmaZ]
        decide
      · change tauAut (toD3' sigmaZ) = toD3' (conjDiag (-1) sigmaZ)
        rw [show conjDiag (-1) sigmaZ = sigmaZ⁻¹ by decide, map_inv,
          Folder140_1GammaTwo.toD3'_sigmaZ]
        decide
  exact DFunLike.congr_fun h g

/-- The homomorphism `GL(2, ℤ) → 𝔻′₃ ⋊ {1, τ}`, equal to `SL(2, ℤ) → 𝔻′₃` on `SL(2, ℤ)`, `τ` acting
on `𝔻′₃` by `ρ ↦ ρ`, `σ ↦ σω`. -/
@[montpellier "140-1, 7"]
noncomputable def glToSemi : GL (Fin 2) ℤ →* D3' ⋊[tauAct] ℤˣ :=
  MonoidHom.mk' (fun g => ⟨toD3' (slPart g), Matrix.GeneralLinearGroup.det g⟩) fun g h =>
    SemidirectProduct.ext
      ((congrArg toD3' (slPart_mul g h)).trans ((map_mul _ _ _).trans
        (congrArg (toD3' (slPart g) * ·) (tauAct_apply _ _).symm)))
      (map_mul _ _ _)

lemma slPart_toGL (g : SL(2, ℤ)) : slPart (SpecialLinearGroup.toGL g) = g := by
  have h : Matrix.GeneralLinearGroup.det (SpecialLinearGroup.toGL g) = 1 :=
    SpecialLinearGroup.coeToGL_det g
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slPart, h]

lemma glToSemi_toGL (g : SL(2, ℤ)) :
    glToSemi (SpecialLinearGroup.toGL g) = SemidirectProduct.inl (toD3' g) :=
  SemidirectProduct.ext (congrArg toD3' (slPart_toGL g)) (SpecialLinearGroup.coeToGL_det g)

lemma glToSemi_tau : glToSemi tauGL = SemidirectProduct.inr (-1) :=
  SemidirectProduct.ext ((congrArg toD3' (by decide : slPart tauGL = 1)).trans (map_one _))
    (by decide)

/-- **Page 7**, `1 → Π_{0,3} → GL(2, ℤ) → 𝔻′₃ × {1, τ} → 1`, with the semidirect product for the
last group: surjectivity. -/
@[montpellier "140-1, 7"]
theorem glToSemi_surjective : Function.Surjective glToSemi := by
  rintro ⟨d, u⟩
  obtain ⟨g, rfl⟩ := Folder140_1GammaTwo.toD3'_surjective d
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨_, glToSemi_toGL g⟩
  · refine ⟨SpecialLinearGroup.toGL g * tauGL, ?_⟩
    rw [map_mul, glToSemi_toGL, glToSemi_tau]
    exact SemidirectProduct.ext (by simp) (by simp)

/-- **Page 7**, `1 → Π_{0,3} → GL(2, ℤ) → 𝔻′₃ × {1, τ} → 1`, with the semidirect product for the
last group: the kernel is `Π_{0,3}`. -/
@[montpellier "140-1, 7"]
theorem ker_glToSemi : glToSemi.ker = pi03.map SpecialLinearGroup.toGL := by
  ext g
  constructor
  · intro hg
    have hd : g ∈ Matrix.GeneralLinearGroup.det.ker := congrArg SemidirectProduct.right hg
    rw [← SpecialLinearGroup.range_toGL_eq_ker_det] at hd
    obtain ⟨h, rfl⟩ := hd
    refine ⟨h, ?_, rfl⟩
    rw [SetLike.mem_coe, ← Folder140_1GammaTwo.ker_toD3']
    exact congrArg SemidirectProduct.left ((glToSemi_toGL h).symm.trans hg)
  · rintro ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, ← Folder140_1GammaTwo.ker_toD3'] at hh
    rw [MonoidHom.mem_ker, glToSemi_toGL, show toD3' h = 1 from hh, map_one]

/-- A homomorphism from `GL(2, ℤ)` to a commutative group takes values of square `1`. -/
lemma gl_comm_sq {C : Type*} [CommGroup C] (f : GL (Fin 2) ℤ →* C) (g : GL (Fin 2) ℤ) :
    f g ^ 2 = 1 := by
  let j : SL(2, ℤ) →* C := f.comp SpecialLinearGroup.toGL
  have hs : j sigmaZ ^ 2 = 1 := by
    have h : tauGL * SpecialLinearGroup.toGL sigmaZ =
        (SpecialLinearGroup.toGL sigmaZ)⁻¹ * tauGL := by decide
    have h' := congrArg f h
    rw [map_mul, map_mul, map_inv, mul_comm, mul_left_inj] at h'
    rw [sq, mul_eq_one_iff_eq_inv]
    exact h'
  have hr : j rhoZ ^ 2 = 1 := by
    have h : tauGL * SpecialLinearGroup.toGL rhoZ =
        SpecialLinearGroup.toGL (sigmaZ * rhoZ⁻¹ * sigmaZ⁻¹) * tauGL := by decide
    have h' := congrArg f h
    rw [map_mul, map_mul, mul_comm, mul_left_inj] at h'
    have h2 : j rhoZ = j (sigmaZ * rhoZ⁻¹ * sigmaZ⁻¹) := h'
    rw [map_mul, map_mul, map_inv, map_inv, mul_comm (j sigmaZ), mul_inv_cancel_right] at h2
    rw [sq, mul_eq_one_iff_eq_inv]
    exact h2
  have hj : ∀ h : SL(2, ℤ), j h ^ 2 = 1 := by
    have e : (powMonoidHom 2).comp j = 1 := hom_ext_of_closure closure_rhoZ_sigmaZ hr hs
    exact DFunLike.congr_fun e
  have ht : f tauGL ^ 2 = 1 := by
    rw [← map_pow, show tauGL ^ 2 = 1 by decide, map_one]
  have hg : ∃ h : SL(2, ℤ), g = SpecialLinearGroup.toGL h ∨
      g = SpecialLinearGroup.toGL h * tauGL := by
    rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det g) with h | h
    · have hd : g ∈ Matrix.GeneralLinearGroup.det.ker := h
      rw [← SpecialLinearGroup.range_toGL_eq_ker_det] at hd
      obtain ⟨x, rfl⟩ := hd
      exact ⟨x, Or.inl rfl⟩
    · have hd : g * tauGL ∈ Matrix.GeneralLinearGroup.det.ker := by
        rw [MonoidHom.mem_ker, map_mul, h]
        decide
      rw [← SpecialLinearGroup.range_toGL_eq_ker_det] at hd
      obtain ⟨x, hx⟩ := hd
      refine ⟨x, Or.inr ?_⟩
      rw [hx, mul_assoc, show tauGL * tauGL = 1 by decide, mul_one]
  obtain ⟨h, rfl | rfl⟩ := hg
  · exact hj h
  · rw [map_mul, mul_pow, ht, mul_one]
    exact hj h

/-- Ours, on the reading of the « × » of page 7: there is no surjective homomorphism from `GL(2,
ℤ)` to the *direct* product `𝔻′₃ × {1, τ}`, since `𝔻′₃` maps onto `ℤ/4` while the commutative
quotients of `GL(2, ℤ)` have exponent `2`. The `×` which the page writes in `GL(2, ℤ) → 𝔻′₃ × {1,
τ}` holds as the semidirect product of `glToSemi`. -/
theorem not_surjective_prod (f : GL (Fin 2) ℤ →* D3' × ℤˣ) : ¬ Function.Surjective f := by
  intro hf
  obtain ⟨g, hg⟩ := hf (Folder140_1Groups.sigma, 1)
  have h := gl_comm_sq ((prFour.comp (MonoidHom.fst _ _)).comp f) g
  rw [MonoidHom.comp_apply, hg] at h
  exact absurd h (by decide)

end GLTwo

/-! ## Page 5: conjugation by `σ̃` -/

section Page5

variable {E : Type*} [Group E]

/-- Page 5: let `σ̃²` be central, `ρ̃₀ = σ̃ρ̃σ̃⁻¹ρ̃` and `ρ̃₁ = ρ̃ρ̃₀ρ̃⁻¹ = ρ̃σ̃ρ̃σ̃⁻¹`. Then
`σ̃⁻¹ρ̃₀σ̃ = ρ̃₁`: this is `z₀ = 1` on the page. -/
@[montpellier "140-1, 5"]
theorem conj_rho_zero {r s : E} (h : s ^ 2 ∈ Subgroup.center E) :
    s⁻¹ * (s * r * s⁻¹ * r) * s = r * (s * r * s⁻¹) := by
  have h1 : r * s ^ 2 = s ^ 2 * r := Subgroup.mem_center_iff.1 h r
  have h2 : s⁻¹ * r * s = s * r * s⁻¹ := by
    have : s⁻¹ * r * s = s⁻¹ * (r * s ^ 2) * s⁻¹ := by group
    rw [this, h1]
    group
  have : s⁻¹ * (s * r * s⁻¹ * r) * s = r * (s⁻¹ * r * s) := by group
  rw [this, h2]

/-- Page 5: and `σ̃⁻¹ρ̃₁σ̃ = ρ̃₀`: this is `z₁ = 1`. -/
@[montpellier "140-1, 5"]
theorem conj_rho_one {r s : E} (h : s ^ 2 ∈ Subgroup.center E) :
    s⁻¹ * (r * (s * r * s⁻¹)) * s = s * r * s⁻¹ * r := by
  have h1 : r * s ^ 2 = s ^ 2 * r := Subgroup.mem_center_iff.1 h r
  have h2 : s⁻¹ * r * s = s * r * s⁻¹ := by
    have : s⁻¹ * r * s = s⁻¹ * (r * s ^ 2) * s⁻¹ := by group
    rw [this, h1]
    group
  have : s⁻¹ * (r * (s * r * s⁻¹)) * s = s⁻¹ * r * s * r := by group
  rw [this, h2]

end Page5

end Grothendieck.Folder140_1FibreProducts
