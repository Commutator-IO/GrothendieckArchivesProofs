/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-1, pages 32, 34: the class of `Π̃₀′` in `Ext¹(ℤ/μ, ℤ)`

Page 32 takes the extension `0 → ℤ → Π̃₀ → ℤ/p → 0`, `Π̃₀ = ℤ`, `ω = p`, with the projection
multiplied by a unit `α` of `ℤ/p`, forms its amalgamated sum `Π̃₀(q)` with `0 → ℤ → ℤ → ℤ/q → 0`,
an extension of `ℤ/p × ℤ/q` by `ℤ`, and the inverse image `Π̃₀′` of the latter by the diagonal map
`δ : ℤ/μ → ℤ/p × ℤ/q`; page 34 gives the class of `Π̃₀′` in `Ext¹(ℤ/μ, ℤ) ≃ ℤ/μ` as `(p′ + q′α)
η_μ`, and applies it to `p = 6`, `q = 4`, `α = −1`. Here `μ` is the least common multiple of `p`
and `q`, `q′ = μ/p`, `p′ = μ/q`, as in the example of page 34 (`μ = 12`, `p′ = 3`, `q′ = 2`).

* `HasClass i f k`: the extension `0 → ℤ → E → ℤ/μ → 0` has the class `k η_μ`: a lift `x` of `1`
  has `μ x = k ω`. `HasClass.iff_dvd`: `k` is determined modulo `μ`; `HasClass.exists_equiv`: two
  extensions of the same class are isomorphic. This stands for `Ext¹(ℤ/μ, ℤ) ≃ ℤ/μ`.
* `Amalg`, `Pull`, `pullOmega`, `pullProj`: the groups `Π̃₀(q)`, `Π̃₀′` and their maps;
  `pullOmega_injective`, `pullProj_surjective`, `pullProj_eq_zero_iff`: the extension is exact.
* `hasClass_alpha`, `hasClass_pull`: `Π̃₀` has the class `α⁻¹ η_p` and `Π̃₀′` the class `(p′ +
  q′α⁻¹) η_μ`. The page has `α` for `α⁻¹`: this depends on the convention for the pull-back by an
  automorphism of `ℤ/p`, and is the same thing if `α² = 1` (`hasClass_pull_of_sq`), so whenever `p`
  divides `24` and in particular for `p = 6`.
* `exists_equiv_six_four`: for `p = 6`, `q = 4`, `α = −1`, the class is `(3 − 2) η₁₂` and `Π̃₀′ ≃
  ℤ`, `ω ↦ 12`.

## References

* A. Grothendieck, cote 140-1, pp. 32, 34, read on the facsimile;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_1ExtClass

section Class

variable {E E' : Type*} [AddCommGroup E] [AddCommGroup E'] {m : ℕ}

/-- The class of the extension `0 → ℤ → E → ℤ/m → 0`, given by `ω ∈ E` and `f : E → ℤ/m`, is `k
η_m`: some lift `x` of `1` has `m x = k ω`. -/
def HasClass (ω : E) (f : E →+ ZMod m) (k : ℤ) : Prop :=
  ∃ x, f x = 1 ∧ (m : ℤ) • x = k • ω

/-- The class is determined modulo `m`. -/
theorem HasClass.iff_dvd {ω : E} {f : E →+ ZMod m} (hω : Function.Injective fun n : ℤ => n • ω)
    (hf : ∀ x, f x = 0 ↔ ∃ n : ℤ, x = n • ω) {k l : ℤ} (hk : HasClass ω f k) :
    HasClass ω f l ↔ (m : ℤ) ∣ l - k := by
  obtain ⟨x, hx, hxk⟩ := hk
  constructor
  · rintro ⟨y, hy, hyl⟩
    obtain ⟨n, hn⟩ := (hf (y - x)).1 (by rw [map_sub, hx, hy, sub_self])
    refine ⟨n, hω ?_⟩
    change (l - k) • ω = ((m : ℤ) * n) • ω
    rw [sub_smul, ← hyl, ← hxk, ← smul_sub, hn, smul_smul]
  · rintro ⟨n, hn⟩
    refine ⟨x + n • ω, by rw [map_add, hx, (hf _).2 ⟨n, rfl⟩, add_zero], ?_⟩
    rw [smul_add, hxk, smul_smul, ← hn, ← add_smul, add_sub_cancel]

/-- The presentation of `E` by `ω` and a lift `x` of `1`. -/
def pres (ω x : E) : ℤ × ℤ →+ E :=
  ((zmultiplesHom E ω).comp (AddMonoidHom.fst ℤ ℤ)) +
    ((zmultiplesHom E x).comp (AddMonoidHom.snd ℤ ℤ))

lemma pres_apply (ω x : E) (a : ℤ × ℤ) : pres ω x a = a.1 • ω + a.2 • x := rfl

lemma pres_surjective {ω x : E} {f : E →+ ZMod m} (hf : ∀ x, f x = 0 ↔ ∃ n : ℤ, x = n • ω)
    (hx : f x = 1) : Function.Surjective (pres ω x) := by
  intro y
  obtain ⟨n, hn⟩ := (ZMod.intCast_surjective (f y))
  obtain ⟨k, hk⟩ := (hf (y - n • x)).1 (by
    rw [map_sub, map_zsmul, hx, ← hn, zsmul_one, sub_self])
  exact ⟨(k, n), by rw [pres_apply, ← hk, sub_add_cancel]⟩

lemma pres_eq_zero_iff {ω x : E} {f : E →+ ZMod m} (hω : Function.Injective fun n : ℤ => n • ω)
    (hf : ∀ x, f x = 0 ↔ ∃ n : ℤ, x = n • ω) (hx : f x = 1) {k : ℤ}
    (hk : (m : ℤ) • x = k • ω) (a : ℤ × ℤ) :
    pres ω x a = 0 ↔ ∃ n : ℤ, a = (-(n * k), n * m) := by
  rw [pres_apply]
  constructor
  · intro h
    have h1 : ((a.2 : ℤ) : ZMod m) = 0 := by
      have h2 := congrArg f h
      rw [map_add, map_zsmul, map_zsmul, hx, (hf ω).2 ⟨1, (one_smul _ _).symm⟩, smul_zero,
        zero_add, zsmul_one, map_zero] at h2
      exact h2
    obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
    refine ⟨n, Prod.ext (hω ?_) (by rw [hn, mul_comm])⟩
    change a.1 • ω = (-(n * k)) • ω
    rw [hn, mul_comm, mul_smul, hk, smul_smul] at h
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  · rintro ⟨n, rfl⟩
    change (-(n * k)) • ω + (n * m) • x = 0
    rw [mul_smul n (m : ℤ), hk, smul_smul, neg_smul, neg_add_cancel]

/-- Two extensions of `ℤ/m` by `ℤ` with the same class are isomorphic. -/
theorem HasClass.exists_equiv {ω : E} {f : E →+ ZMod m} {ω' : E'} {f' : E' →+ ZMod m} {k : ℤ}
    (hω : Function.Injective fun n : ℤ => n • ω) (hf : ∀ x, f x = 0 ↔ ∃ n : ℤ, x = n • ω)
    (hω' : Function.Injective fun n : ℤ => n • ω') (hf' : ∀ x, f' x = 0 ↔ ∃ n : ℤ, x = n • ω')
    (h : HasClass ω f k) (h' : HasClass ω' f' k) :
    ∃ e : E ≃+ E', e ω = ω' ∧ ∀ x, f' (e x) = f x := by
  obtain ⟨x, hx, hxk⟩ := h
  obtain ⟨x', hx', hxk'⟩ := h'
  have hs := pres_surjective hf hx
  have hs' := pres_surjective hf' hx'
  have hk : (pres ω x).ker = (pres ω' x').ker := by
    ext a
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, pres_eq_zero_iff hω hf hx hxk,
      pres_eq_zero_iff hω' hf' hx' hxk']
  let e : E ≃+ E' := ((QuotientAddGroup.quotientKerEquivOfSurjective _ hs).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hk)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ hs')
  have he (a : ℤ × ℤ) : e (pres ω x a) = pres ω' x' a := by
    have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective _ hs).symm (pres ω x a) =
        (a : (ℤ × ℤ) ⧸ (pres ω x).ker) := by
      rw [AddEquiv.symm_apply_eq]
      rfl
    change (QuotientAddGroup.quotientKerEquivOfSurjective _ hs')
      (QuotientAddGroup.quotientAddEquivOfEq hk
        ((QuotientAddGroup.quotientKerEquivOfSurjective _ hs).symm (pres ω x a))) = _
    rw [h1]
    rfl
  refine ⟨e, ?_, fun y => ?_⟩
  · have := he (1, 0)
    rwa [pres_apply, pres_apply, one_smul, one_smul, zero_smul, zero_smul, add_zero,
      add_zero] at this
  · obtain ⟨a, rfl⟩ := hs y
    rw [he, pres_apply, pres_apply, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      hx, hx', (hf ω).2 ⟨1, (one_smul _ _).symm⟩, (hf' ω').2 ⟨1, (one_smul _ _).symm⟩]

end Class

section Page32

variable (p q : ℕ)

/-- Page 32: the class of `0 → ℤ → ℤ → ℤ/p → 0`, `ω = p`, with the projection multiplied by a unit
`α`, is `α⁻¹ η_p`. -/
@[montpellier "140-1, 32"]
theorem hasClass_alpha {α : ZMod p} {a : ℤ} (ha : α * a = 1) :
    HasClass (p : ℤ) ((AddMonoidHom.mulLeft α).comp (Int.castAddHom (ZMod p))) a :=
  ⟨a, ha, mul_comm _ _⟩

/-- Page 32: the group `Π̃₀(q)`, amalgamated sum of `ℤ` and `ℤ` along `p : ℤ → ℤ`, `q : ℤ → ℤ`. -/
@[montpellier "140-1, 32"]
abbrev Amalg : Type := (ℤ × ℤ) ⧸ AddSubgroup.zmultiples ((p : ℤ), -(q : ℤ))

/-- The projection of `Π̃₀(q)` on `ℤ/p × ℤ/q`, `(x, y) ↦ (αx, y)`. -/
@[montpellier "140-1, 32"]
def proj (α : ZMod p) : Amalg p q →+ ZMod p × ZMod q :=
  QuotientAddGroup.lift _ (((AddMonoidHom.mulLeft α).comp (Int.castAddHom (ZMod p))).prodMap
    (Int.castAddHom (ZMod q))) (by
      rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker]
      refine Prod.ext ?_ ?_
      · change α * (((p : ℤ) : ℤ) : ZMod p) = 0
        rw [Int.cast_natCast, ZMod.natCast_self, mul_zero]
      · change (((-(q : ℤ)) : ℤ) : ZMod q) = 0
        rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_self, neg_zero])

lemma proj_mk (α : ZMod p) (x y : ℤ) :
    proj p q α ((x, y) : ℤ × ℤ) = (α * (x : ZMod p), (y : ZMod q)) := rfl

/-- The element `ω` of `Π̃₀(q)`, image of `ω` in each of the two factors (`omega_eq`). -/
def omega : Amalg p q := (((p : ℤ), 0) : ℤ × ℤ)

lemma mk_eq_iff (x y x' y' : ℤ) : (((x, y) : ℤ × ℤ) : Amalg p q) = ((x', y') : ℤ × ℤ) ↔
    ∃ n : ℤ, x' = x + n * p ∧ y' = y - n * q := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : n * (p : ℤ) = -x + x' := congrArg Prod.fst hn
    have h2 : n * -(q : ℤ) = -y + y' := congrArg Prod.snd hn
    exact ⟨n, by linear_combination -h1, by linear_combination -h2⟩
  · rintro ⟨n, rfl, rfl⟩
    refine ⟨n, Prod.ext ?_ ?_⟩
    · change n * (p : ℤ) = -x + (x + n * p)
      ring
    · change n * -(q : ℤ) = -y + (y - n * q)
      ring

lemma omega_eq : omega p q = (((0, (q : ℤ)) : ℤ × ℤ) : Amalg p q) :=
  (mk_eq_iff p q _ _ _ _).2 ⟨-1, by ring, by ring⟩

lemma smul_mk (n x y : ℤ) : n • (((x, y) : ℤ × ℤ) : Amalg p q) = ((n * x, n * y) : ℤ × ℤ) := rfl

/-- Page 32: the group `Π̃₀′`, inverse image of `Π̃₀(q)` by the diagonal map of `ℤ/μ`, `μ` the
least common multiple of `p` and `q`. -/
@[montpellier "140-1, 32"]
def Pull (α : ZMod p) : AddSubgroup (Amalg p q × ZMod (p.lcm q)) :=
  ((proj p q α).comp (AddMonoidHom.fst _ _)).eqLocus
    (((ZMod.castHom (Nat.dvd_lcm_left p q) (ZMod p)).toAddMonoidHom.prod
      (ZMod.castHom (Nat.dvd_lcm_right p q) (ZMod q)).toAddMonoidHom).comp (AddMonoidHom.snd _ _))

lemma mem_pull {α : ZMod p} {e : Amalg p q} {z : ℤ} :
    (e, (z : ZMod (p.lcm q))) ∈ Pull p q α ↔ proj p q α e = ((z : ZMod p), (z : ZMod q)) := by
  change _ = (ZMod.castHom (Nat.dvd_lcm_left p q) (ZMod p) (z : ZMod (p.lcm q)),
    ZMod.castHom (Nat.dvd_lcm_right p q) (ZMod q) (z : ZMod (p.lcm q))) ↔ _
  rw [map_intCast, map_intCast]
  exact Iff.rfl

lemma omega_mem (α : ZMod p) : (omega p q, (0 : ZMod (p.lcm q))) ∈ Pull p q α := by
  rw [← Int.cast_zero, mem_pull, omega, proj_mk, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    Int.cast_zero, Int.cast_zero]

/-- The element `ω` of `Π̃₀′`. -/
def pullOmega (α : ZMod p) : Pull p q α := ⟨(omega p q, 0), omega_mem p q α⟩

/-- The projection `Π̃₀′ → ℤ/μ`. -/
def pullProj (α : ZMod p) : Pull p q α →+ ZMod (p.lcm q) :=
  (AddMonoidHom.snd _ _).comp (Pull p q α).subtype

variable {p q}

lemma pullOmega_injective (hp : p ≠ 0) (hq : q ≠ 0) (α : ZMod p) :
    Function.Injective fun n : ℤ => n • pullOmega p q α := by
  intro n m h
  have h1 : n • omega p q = m • omega p q := congrArg (fun x => x.val.1) h
  rw [omega, smul_mk, smul_mk, mk_eq_iff] at h1
  obtain ⟨k, h2, h3⟩ := h1
  have h4 : k = 0 := by
    have : k * (q : ℤ) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 this).resolve_right (by exact_mod_cast hq)
  have h5 : (m - n) * (p : ℤ) = 0 := by
    rw [h4] at h2
    linear_combination h2
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right (by exact_mod_cast hp))).symm

/-- Page 32: the kernel of `Π̃₀′ → ℤ/μ` is generated by `ω`. -/
@[montpellier "140-1, 32"]
theorem pullProj_eq_zero_iff {α : ZMod p} (hα : IsUnit α) (x : Pull p q α) :
    pullProj p q α x = 0 ↔ ∃ n : ℤ, x = n • pullOmega p q α := by
  constructor
  · obtain ⟨⟨e, z⟩, hx⟩ := x
    intro h
    obtain rfl : z = 0 := h
    induction e using QuotientAddGroup.induction_on with
    | H e =>
      obtain ⟨u, v⟩ := e
      rw [← Int.cast_zero, mem_pull, proj_mk, Int.cast_zero, Int.cast_zero, Prod.mk.injEq,
        hα.mul_right_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
        ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := hx
      refine ⟨s + t, Subtype.ext (Prod.ext ?_ (smul_zero (s + t)).symm)⟩
      change _ = (s + t) • omega p q
      rw [omega, smul_mk]
      exact (mk_eq_iff p q _ _ _ _).2 ⟨t, by ring, by ring⟩
  · rintro ⟨n, rfl⟩
    exact smul_zero n

/-- **Page 34**, first line: the class of `Π̃₀′` is `(p′ + q′α⁻¹) η_μ`, `μ` the least common
multiple of `p` and `q`, `μ = p q′ = q p′`. The page has `α` in the place of `α⁻¹`. -/
@[montpellier "140-1, 32", montpellier "140-1, 34"]
theorem hasClass_pull {α : ZMod p} {a : ℤ} (ha : α * a = 1) {p' q' : ℕ} (hq' : p.lcm q = p * q')
    (hp' : p.lcm q = q * p') :
    HasClass (pullOmega p q α) (pullProj p q α) (p' + q' * a) := by
  have hm : ((((a, 1) : ℤ × ℤ) : Amalg p q), (((1 : ℤ) : ZMod (p.lcm q)))) ∈ Pull p q α := by
    rw [mem_pull, proj_mk, ha, Int.cast_one, Int.cast_one]
  refine ⟨⟨_, hm⟩, Int.cast_one, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change ((p.lcm q : ℕ) : ℤ) • (((a, 1) : ℤ × ℤ) : Amalg p q) = (p' + q' * a) • omega p q
    rw [omega, smul_mk, smul_mk, mk_eq_iff]
    have h1 : ((p.lcm q : ℕ) : ℤ) = p * q' := by exact_mod_cast hq'
    have h2 : ((p.lcm q : ℕ) : ℤ) = q * p' := by exact_mod_cast hp'
    exact ⟨p', by linear_combination -a * h1, by linear_combination -h2⟩
  · change ((p.lcm q : ℕ) : ℤ) • (((1 : ℤ) : ZMod (p.lcm q))) = (p' + q' * a) • (0 : ZMod _)
    rw [smul_zero, Int.cast_one, zsmul_one, Int.cast_natCast, ZMod.natCast_self]

/-- **Page 34**: `(p′ + q′α) η_μ`, as the page writes it, if `α² = 1`. -/
@[montpellier "140-1, 34"]
theorem hasClass_pull_of_sq {a : ℤ} (ha : (a : ZMod p) * a = 1) {p' q' : ℕ}
    (hq' : p.lcm q = p * q') (hp' : p.lcm q = q * p') :
    HasClass (pullOmega p q (a : ZMod p)) (pullProj p q (a : ZMod p)) (p' + q' * a) :=
  hasClass_pull ha hq' hp'

lemma pullProj_surjective {α : ZMod p} (hα : IsUnit α) :
    Function.Surjective (pullProj p q α) := by
  obtain ⟨b, hb⟩ := hα.exists_right_inv
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨q', h1⟩ := Nat.dvd_lcm_left p q
  obtain ⟨p', h2⟩ := Nat.dvd_lcm_right p q
  obtain ⟨x, hx, -⟩ := hasClass_pull hb h1 h2
  intro z
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨n • x, by rw [map_zsmul, hx, zsmul_one]⟩

/-- **Page 34**: for `p = 6`, `q = 4`, `μ = 12`, `α = −1`, the class of `Π̃₀′` is `(3 − 2) η₁₂ =
η₁₂`. -/
@[montpellier "140-1, 34"]
theorem hasClass_six_four :
    HasClass (pullOmega 6 4 (-1)) (pullProj 6 4 (-1)) 1 := by
  have h := hasClass_pull (p := 6) (q := 4) (α := -1) (a := -1) (by decide) (p' := 3) (q' := 2)
    (by decide) (by decide)
  exact h

/-- Hence `Π̃₀′` is the extension `0 → ℤ → ℤ → ℤ/12 → 0`, `ω = 12`. -/
@[montpellier "140-1, 34"]
theorem exists_equiv_six_four :
    ∃ e : Pull 6 4 (-1) ≃+ ℤ, e (pullOmega 6 4 (-1)) = 12 ∧
      ∀ x, ((e x : ℤ) : ZMod (Nat.lcm 6 4)) = pullProj 6 4 (-1) x := by
  refine hasClass_six_four.exists_equiv (f' := Int.castAddHom (ZMod (Nat.lcm 6 4))) (ω' := 12)
    (pullOmega_injective (by decide) (by decide) _)
    (pullProj_eq_zero_iff (isUnit_one.neg)) (fun a b h => ?_) (fun x => ?_) ⟨1, Int.cast_one, rfl⟩
  · have : a * 12 = b * 12 := h
    omega
  · change ((x : ℤ) : ZMod (Nat.lcm 6 4)) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, hc.trans (mul_comm _ _)⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, hc.trans (mul_comm _ _)⟩

end Page32

end Grothendieck.Folder140_1ExtClass
