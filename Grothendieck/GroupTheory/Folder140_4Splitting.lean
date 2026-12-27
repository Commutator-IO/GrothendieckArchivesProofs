/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder140_4Tower
import Grothendieck.Attr

/-!
# *La Longue Marche*, folder 140-4, pages 62 and 104 to 115: the splittings of `𝔖⁺`

`Π₀ ⊂ SL(2, ℤ)` is the subgroup of `Folder140_4Tower`, `M = Π₀/[Π₀, Π₀] = ℤλ₀ ⊕ ℤλ₁`, and
`𝔖⁺ = SL(2, ℤ)/[Π₀, Π₀]`. Pages 104 to 108 and 113 to 115 study the splittings of the extension
(243) of `𝔖₃` by `M`, which is `𝔖⁺/μ`, and of the extension `𝔖⁺` of `H⁺ = SL(2, ℤ)/Π₀` by `M`.

* `Ext`: what the computation uses of the two extensions;
* `Ext.cube_eq`, `Ext.sq_eq_iff`, `Ext.conj_eq_inv_iff`: (245), (246) and (249)–(250): the
  splittings correspond to the integral solutions of `2a₁ − a₀ + 1 = 3b`;
* `proposition_p108`, `proposition_p115`: the two extensions are split, and two splittings are
  conjugate by a unique element of `M`;
* `Ext.eq_one_of_mem_center`: (268), page 114;
* `M0_eq`, `sub_mem_M0`: (108) and (109) of page 62; `mem_Pi00_iff`: `M₀` is `Π₀₀/[Π₀, Π₀]`.

## Not formalised

The pages work with sheaves of groups on an arbitrary base `S`, with `M ⊗ 𝔾ₐ` in place of `M`; here
only the discrete groups, which the pages also mention. The end of the Proposition of page 115 and
the second half of (268) are in `Folder140_4SplittingMu`. The extension `G_{ρ,σ}/μ` of
`𝕆₁₂^* × 𝔖₃` (pages 109 to 113), and its consequences for `𝓜_{0,3}`, are not treated.

## References

* A. Grothendieck, cote 140-4, pp. 62, 66, 104–108, 114, 115;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_4Splitting

open CongruenceSubgroup Folder140_1GammaTwo Folder140_1Modular Folder140_4Tower
open Matrix (SpecialLinearGroup)
open scoped MatrixGroups

/-! ## The computation of pages 105 to 107, for an extension with the given relations -/

/-- The situation of pages 105 to 107: a homomorphism `p : G → H` whose kernel is
`M = ℤλ₀ ⊕ ℤλ₁`, and generators `ρ`, `σ` of `G` that act on `M` by `ρ(λ₀) = λ₁`,
`ρ(λ₁) = −λ₀ − λ₁`, `σ(λ₀) = λ₁`, `σ(λ₁) = λ₀`, with `ρ³ = σ²`, `ρ⁶ = 1` and
`σ(ρ) = ρ⁻¹λ₁`. It serves for the two extensions of the pages. -/
structure Ext {G H : Type*} [Group G] [Group H] (p : G →* H) where
  /-- The inclusion `M → G`, `(a, b) ↦ aλ₀ + bλ₁`. -/
  e : Multiplicative (ℤ × ℤ) →* G
  inj : Function.Injective e
  range_eq : e.range = p.ker
  surj : Function.Surjective p
  /-- The generator `ρ`. -/
  r : G
  /-- The generator `σ`. -/
  s : G
  closure_eq : Subgroup.closure {r, s} = ⊤
  conj_r : ∀ a b : ℤ, r * e (.ofAdd (a, b)) * r⁻¹ = e (.ofAdd (-b, a - b))
  conj_s : ∀ a b : ℤ, s * e (.ofAdd (a, b)) * s⁻¹ = e (.ofAdd (b, a))
  r_cube : r ^ 3 = s ^ 2
  r_six : r ^ 6 = 1
  rel : s * r * s⁻¹ = r⁻¹ * e (.ofAdd (0, 1))

namespace Ext

variable {G H : Type*} [Group G] [Group H] {p : G →* H} (F : Ext p)

/-- The element `aλ₀ + bλ₁` of `M`. -/
def m (a b : ℤ) : G := F.e (.ofAdd (a, b))

lemma m_mul (a b c d : ℤ) : F.m a b * F.m c d = F.m (a + c) (b + d) := (map_mul F.e _ _).symm

lemma m_zero : F.m 0 0 = 1 := map_one F.e

lemma m_inv (a b : ℤ) : (F.m a b)⁻¹ = F.m (-a) (-b) := (map_inv F.e _).symm

lemma m_inj {a b c d : ℤ} (h : F.m a b = F.m c d) : a = c ∧ b = d := by
  have := Multiplicative.ofAdd.injective (F.inj h)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

lemma p_m (a b : ℤ) : p (F.m a b) = 1 := by
  have : F.m a b ∈ p.ker := F.range_eq ▸ ⟨_, rfl⟩
  exact this

lemma exists_m {x : G} (h : p x = 1) : ∃ a b, x = F.m a b := by
  have : x ∈ F.e.range := F.range_eq ▸ h
  obtain ⟨y, rfl⟩ := this
  exact ⟨y.toAdd.1, y.toAdd.2, rfl⟩

lemma r_m (a b : ℤ) : F.r * F.m a b = F.m (-b) (a - b) * F.r :=
  mul_inv_eq_iff_eq_mul.1 (F.conj_r a b)

lemma s_m (a b : ℤ) : F.s * F.m a b = F.m b a * F.s := mul_inv_eq_iff_eq_mul.1 (F.conj_s a b)

/-- (245) of page 105: `ρ′³ = ρ³` for `ρ′ = ζρ`, since `1 + ρ_M + ρ_M² = 0`. -/
@[montpellier "140-4, 105"]
theorem cube_eq (a₀ a₁ : ℤ) : (F.m a₀ a₁ * F.r) ^ 3 = F.r ^ 3 := by
  have h : F.m a₀ a₁ * F.r * (F.m a₀ a₁ * F.r) = F.m (a₀ - a₁) a₀ * F.r ^ 2 := by
    rw [mul_assoc, ← mul_assoc F.r, F.r_m, ← mul_assoc, ← mul_assoc, F.m_mul, mul_assoc, sq]
    congr 2
    ring
  rw [pow_succ, sq, h, sq, mul_assoc, mul_assoc F.r, ← mul_assoc F.r (F.m a₀ a₁), F.r_m,
    ← mul_assoc F.r, ← mul_assoc F.r, F.r_m, ← mul_assoc, ← mul_assoc, ← mul_assoc, F.m_mul]
  rw [show a₀ - a₁ + -(a₀ - a₁) = 0 by ring, show a₀ + (-a₁ - (a₀ - a₁)) = 0 by ring, F.m_zero,
    one_mul, pow_succ, sq]

/-- (246) of page 105: for `σ′ = ησ`, `σ′² = σ²` if and only if `η ∈ ℤδ`, `δ = λ₁ − λ₀`. -/
@[montpellier "140-4, 105"]
theorem sq_eq_iff (c d : ℤ) : (F.m c d * F.s) ^ 2 = F.s ^ 2 ↔ c = -d := by
  have h : (F.m c d * F.s) ^ 2 = F.m (c + d) (d + c) * F.s ^ 2 := by
    rw [sq, mul_assoc, ← mul_assoc F.s, F.s_m, sq, ← mul_assoc, ← mul_assoc, F.m_mul, mul_assoc]
  rw [h, mul_eq_right, ← F.m_zero]
  constructor
  · intro h
    linarith [(F.m_inj h).1]
  · rintro rfl
    rw [neg_add_cancel, add_neg_cancel]

/-- **(249), (250) of page 106**: for `ρ′ = (a₀λ₀ + a₁λ₁)ρ` and `σ′ = b(λ₁ − λ₀)σ`,
`σ′(ρ′) = ρ′⁻¹` if and only if `2a₁ − a₀ + 1 = 3b`. -/
@[montpellier "140-4, 106"]
theorem conj_eq_inv_iff (a₀ a₁ b : ℤ) :
    F.m (-b) b * F.s * (F.m a₀ a₁ * F.r) * (F.m (-b) b * F.s)⁻¹ = (F.m a₀ a₁ * F.r)⁻¹ ↔
      2 * a₁ - a₀ + 1 = 3 * b := by
  have h1 : F.s * F.r = F.r⁻¹ * F.m 0 1 * F.s := mul_inv_eq_iff_eq_mul.1 F.rel
  have h2 : F.r * (F.m (-b) b * F.s * (F.m a₀ a₁ * F.r)) =
      F.m (-(b + a₀)) (-b + a₁ - (b + a₀) + 1) * F.s := by
    rw [mul_assoc, ← mul_assoc F.s, F.s_m, mul_assoc _ F.s, h1, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, F.r_m, mul_assoc _ F.r, F.r_m, ← mul_assoc,
      mul_inv_cancel_right, F.m_mul, F.m_mul]
    congr 2 <;> ring
  have h3 : F.r * ((F.m a₀ a₁ * F.r)⁻¹ * (F.m (-b) b * F.s)) = F.m (-a₀ - b) (-a₁ + b) * F.s := by
    rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left, F.m_inv, ← mul_assoc, F.m_mul,
      sub_eq_add_neg]
  rw [mul_inv_eq_iff_eq_mul, ← mul_right_inj F.r, h2, h3, mul_left_inj]
  constructor
  · intro h
    linarith [(F.m_inj h).2]
  · intro h
    congr 1 <;> linarith

/-! ### The splittings -/

/-- Two homomorphisms out of `H` that agree on the images of `ρ` and `σ` are equal. -/
lemma hom_ext {K : Type*} [Group K] {t t' : H →* K} (hr : t (p F.r) = t' (p F.r))
    (hs : t (p F.s) = t' (p F.s)) : t = t' := by
  have h : t.comp p = t'.comp p := MonoidHom.eq_of_eqOn_dense F.closure_eq (by
    rintro x (rfl | rfl)
    exacts [hr, hs])
  ext x
  obtain ⟨g, rfl⟩ := F.surj x
  exact DFunLike.congr_fun h g

/-- (244), (247), (248) of page 105 and (250) of page 106: a splitting `t` of `p` is given by a
triple `(a₀, a₁, b)` with `2a₁ − a₀ + 1 = 3b`, by `t(ρ) = (a₀λ₀ + a₁λ₁)ρ` and
`t(σ) = b(λ₁ − λ₀)σ`. -/
@[montpellier "140-4, 106"]
theorem exists_triple {t : H →* G} (ht : ∀ x, p (t x) = x) : ∃ a₀ a₁ b : ℤ,
    t (p F.r) = F.m a₀ a₁ * F.r ∧ t (p F.s) = F.m (-b) b * F.s ∧ 2 * a₁ - a₀ + 1 = 3 * b := by
  have key (x : G) : ∃ a b, t (p x) = F.m a b * x := by
    obtain ⟨a, b, h⟩ := F.exists_m (x := t (p x) * x⁻¹) (by
      rw [map_mul, ht, map_inv, mul_inv_cancel])
    exact ⟨a, b, eq_mul_of_mul_inv_eq h⟩
  obtain ⟨a₀, a₁, h1⟩ := key F.r
  obtain ⟨c, b, h2⟩ := key F.s
  have h3 : (F.m c b * F.s) ^ 2 = F.s ^ 2 := by
    rw [← h2, ← F.r_cube, ← F.cube_eq a₀ a₁, ← h1, ← map_pow, ← map_pow, ← map_pow, ← map_pow,
      F.r_cube]
  obtain rfl := (F.sq_eq_iff c b).1 h3
  refine ⟨a₀, a₁, b, h1, h2, (F.conj_eq_inv_iff a₀ a₁ b).1 ?_⟩
  have h4 : p F.s * p F.r * (p F.s)⁻¹ = (p F.r)⁻¹ := by
    rw [← map_mul, ← map_inv, ← map_mul, F.rel, map_mul,
      show p (F.e (.ofAdd (0, 1))) = 1 from F.p_m 0 1, mul_one, map_inv]
  rw [← h1, ← h2, ← map_mul, ← map_inv, ← map_mul, h4, map_inv]

include F in
/-- **The Propositions of pages 108 and 115**, second part: two splittings are conjugate by a
unique element of `M`. -/
@[montpellier "140-4, 108"]
theorem existsUnique_conj {t t' : H →* G} (ht : ∀ x, p (t x) = x) (ht' : ∀ x, p (t' x) = x) :
    ∃! m : G, p m = 1 ∧ ∀ x, t' x = m * t x * m⁻¹ := by
  obtain ⟨a₀, a₁, b, h1, h2, h3⟩ := F.exists_triple ht
  obtain ⟨a₀', a₁', b', h1', h2', h3'⟩ := F.exists_triple ht'
  have er (c₀ c₁ : ℤ) : F.m c₀ c₁ * (F.m a₀ a₁ * F.r) * (F.m c₀ c₁)⁻¹ =
      F.m (c₀ + c₁ + a₀) (2 * c₁ - c₀ + a₁) * F.r := by
    rw [F.m_inv, mul_assoc, mul_assoc, F.r_m, ← mul_assoc, ← mul_assoc, F.m_mul, F.m_mul]
    congr 2 <;> ring
  have es (c₀ c₁ : ℤ) : F.m c₀ c₁ * (F.m (-b) b * F.s) * (F.m c₀ c₁)⁻¹ =
      F.m (c₀ - c₁ - b) (c₁ - c₀ + b) * F.s := by
    rw [F.m_inv, mul_assoc, mul_assoc, F.s_m, ← mul_assoc, ← mul_assoc, F.m_mul, F.m_mul]
    congr 2 <;> ring
  refine ⟨F.m (a₁' - a₁ - 2 * (b' - b)) (a₁' - a₁ - (b' - b)), ⟨F.p_m _ _, ?_⟩, ?_⟩
  · have : t' = (MulAut.conj (F.m (a₁' - a₁ - 2 * (b' - b)) (a₁' - a₁ - (b' - b)))).toMonoidHom.comp
        t := by
      apply F.hom_ext
      · change _ = _ * t (p F.r) * _
        rw [h1, h1', er]
        congr 2 <;> linarith
      · change _ = _ * t (p F.s) * _
        rw [h2, h2', es]
        congr 2 <;> ring
    intro x
    exact DFunLike.congr_fun this x
  · rintro y ⟨hy, hy'⟩
    obtain ⟨c₀, c₁, rfl⟩ := F.exists_m hy
    have k1 := hy' (p F.r)
    have k2 := hy' (p F.s)
    rw [h1, h1', er] at k1
    rw [h2, h2', es] at k2
    obtain ⟨l1, l2⟩ := F.m_inj (mul_right_cancel k1)
    obtain ⟨-, l3⟩ := F.m_inj (mul_right_cancel k2)
    congr 1 <;> linarith

/-- The subgroup formed of the `xⁱ` and the `xⁱy`, for `x³ = y²`, `yxy⁻¹ = x⁻¹`. -/
def dic {x y : G} (h : x ^ 3 = y ^ 2) (h' : y * x * y⁻¹ = x⁻¹) : Subgroup G where
  carrier := {g | ∃ i : ℤ, g = x ^ i ∨ g = x ^ i * y}
  one_mem' := ⟨0, Or.inl (zpow_zero x).symm⟩
  mul_mem' := by
    have h1 (i : ℤ) : y * x ^ i = x ^ (-i) * y := by
      rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, h', inv_zpow, zpow_neg]
    rintro _ _ ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩
    · exact ⟨i + j, Or.inl (zpow_add x i j).symm⟩
    · exact ⟨i + j, Or.inr (by rw [zpow_add, mul_assoc])⟩
    · exact ⟨i - j, Or.inr (by rw [mul_assoc, h1, ← mul_assoc, ← zpow_add, sub_eq_add_neg])⟩
    · refine ⟨i - j + 3, Or.inl ?_⟩
      rw [mul_assoc, ← mul_assoc y, h1, mul_assoc (x ^ (-j)), ← sq, ← h, ← mul_assoc, ← zpow_add,
        ← sub_eq_add_neg, zpow_add]
      exact congrArg _ (zpow_natCast x 3).symm
  inv_mem' := by
    have h1 (i : ℤ) : y * x ^ i = x ^ (-i) * y := by
      rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, h', inv_zpow, zpow_neg]
    rintro _ ⟨i, rfl | rfl⟩
    · exact ⟨-i, Or.inl (zpow_neg x i).symm⟩
    · refine ⟨i + 3, Or.inr ?_⟩
      rw [inv_eq_iff_mul_eq_one, mul_assoc, ← mul_assoc y, h1, mul_assoc (x ^ (-(i + 3))), ← sq,
        ← h, ← mul_assoc, ← zpow_add, ← zpow_natCast, ← zpow_add]
      simp

/-- **The Propositions of pages 108 and 115**, first part: `p` has a splitting. The one given here
is `ρ ↦ λ₀ρ`, `σ ↦ σ`, the triple `(1, 0, 0)` of (252). -/
@[montpellier "140-4, 108"]
theorem exists_splitting : ∃ t : H →* G, (∀ x, p (t x) = x) ∧
    t (p F.r) = F.m 1 0 * F.r ∧ t (p F.s) = F.s := by
  set x := F.m 1 0 * F.r with hx
  have h3 : x ^ 3 = F.s ^ 2 := (F.cube_eq 1 0).trans F.r_cube
  have hrel : F.s * x * F.s⁻¹ = x⁻¹ := by
    have := (F.conj_eq_inv_iff 1 0 0).2 (by norm_num)
    rwa [neg_zero, F.m_zero, one_mul] at this
  have h6 : x ^ 6 = 1 := by
    rw [show 6 = 3 * 2 from rfl, pow_mul, F.cube_eq, ← pow_mul, F.r_six]
  let T := dic h3 hrel
  have hxT : x ∈ T := ⟨1, Or.inl (zpow_one x).symm⟩
  have hsT : F.s ∈ T := ⟨0, Or.inr (by rw [zpow_zero, one_mul])⟩
  have hfin : ∀ g ∈ T, g ^ 12 = 1 := by
    have h1 (i : ℤ) : (x ^ i) ^ 6 = 1 := by
      rw [← zpow_natCast, zpow_comm, zpow_natCast, h6, one_zpow]
    rintro g ⟨i, rfl | rfl⟩
    · rw [show 12 = 6 * 2 from rfl, pow_mul, h1, one_pow]
    · have h2 : (x ^ i * F.s) ^ 2 = x ^ 3 := by
        have h4 : F.s * x ^ i = x ^ (-i) * F.s := by
          rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, hrel, inv_zpow, zpow_neg]
        rw [sq, mul_assoc, ← mul_assoc F.s, h4, mul_assoc (x ^ (-i)), ← sq, ← mul_assoc,
          ← zpow_add, add_neg_cancel, zpow_zero, one_mul, h3]
      rw [show 12 = 2 * 6 from rfl, pow_mul, h2, ← pow_mul, show 3 * 6 = 6 * 3 from rfl, pow_mul,
        h6, one_pow]
  have hbij : Function.Bijective (p.comp T.subtype) := by
    constructor
    · rw [injective_iff_map_eq_one]
      rintro ⟨g, hg⟩ h
      obtain ⟨a, b, rfl⟩ := F.exists_m h
      have h1 := hfin _ hg
      have h2 : (F.m a b) ^ 12 = F.m (12 * a) (12 * b) := by
        rw [m, ← map_pow, ← ofAdd_nsmul]
        simp [m]
      rw [h2, ← F.m_zero] at h1
      obtain ⟨k1, k2⟩ := F.m_inj h1
      apply Subtype.ext
      change F.m a b = 1
      rw [show a = 0 by omega, show b = 0 by omega, F.m_zero]
    · rw [← MonoidHom.range_eq_top, eq_top_iff]
      rintro h -
      obtain ⟨g, rfl⟩ := F.surj h
      have : Subgroup.closure {F.r, F.s} ≤ (p.comp T.subtype).range.comap p := by
        rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨⟨⟨x, hxT⟩, ?_⟩, ⟨⟨F.s, hsT⟩, rfl⟩⟩
        change p (F.m 1 0 * F.r) = p F.r
        rw [map_mul, F.p_m, one_mul]
      rw [F.closure_eq] at this
      exact this (Subgroup.mem_top g)
  let E := MulEquiv.ofBijective _ hbij
  have hE (y : T) : ((E.symm (p y) : T) : G) = y := by
    rw [show p y = E y from rfl, E.symm_apply_apply]
  refine ⟨T.subtype.comp E.symm.toMonoidHom, fun y => E.apply_symm_apply y, ?_, hE ⟨F.s, hsT⟩⟩
  have : p F.r = p x := by rw [hx, map_mul, F.p_m, one_mul]
  rw [this]
  exact hE ⟨x, hxT⟩

include F in
/-- (268) of page 114: `0` is the only element of `M` in the centre. -/
@[montpellier "140-4, 114"]
theorem eq_one_of_mem_center {x : G} (hx : p x = 1) (h : x ∈ Subgroup.center G) : x = 1 := by
  obtain ⟨a, b, rfl⟩ := F.exists_m hx
  have h1 := Subgroup.mem_center_iff.1 h F.r
  rw [F.r_m] at h1
  obtain ⟨k1, k2⟩ := F.m_inj (mul_right_cancel h1)
  rw [show a = 0 by omega, show b = 0 by omega, F.m_zero]

end Ext

/-! ## The two extensions -/

/-- `ρ = (0 1; −1 1)`, the inverse of `Folder140_1Modular.rhoZ`. -/
def rho : SL(2, ℤ) := ⟨!![0, 1; -1, 1], by decide⟩

/-- `σ = (0 −1; 1 0)`, the inverse of `Folder140_1Modular.sigmaZ`. -/
def sigma : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by decide⟩

lemma closure_rho_sigma : Subgroup.closure {rho, sigma} = ⊤ := by
  rw [eq_top_iff, ← closure_rhoZ_sigmaZ, Subgroup.closure_le, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  have hr : rho ∈ Subgroup.closure {rho, sigma} := Subgroup.subset_closure (by simp)
  have hs : sigma ∈ Subgroup.closure {rho, sigma} := Subgroup.subset_closure (by simp)
  rw [show rhoZ = rho⁻¹ by decide, show sigmaZ = sigma⁻¹ by decide]
  exact ⟨inv_mem hr, inv_mem hs⟩

/-- `𝔖⁺ = SL(2, ℤ)/[Π₀, Π₀]`, the extension of `H⁺ = SL(2, ℤ)/Π₀` by `M = Π₀/[Π₀, Π₀]`. -/
@[montpellier "140-4, 115"]
abbrev SPlus : Type := SL(2, ℤ) ⧸ ⁅Pi0, Pi0⁆

lemma commutator_le_Pi0 : ⁅Pi0, Pi0⁆ ≤ Pi0 := Subgroup.commutator_le_left _ _

/-- The projection `𝔖⁺ → H⁺`. -/
def proj : SPlus →* SL(2, ℤ) ⧸ Pi0 :=
  QuotientGroup.map _ _ (MonoidHom.id _) commutator_le_Pi0

lemma mk_comm {x y : SL(2, ℤ)} (hx : x ∈ Pi0) (hy : y ∈ Pi0) :
    Commute (x : SPlus) (y : SPlus) := by
  have h := (QuotientGroup.eq_one_iff (N := ⁅Pi0, Pi0⁆) _).2
    (Subgroup.commutator_mem_commutator hx hy)
  rwa [← QuotientGroup.mk'_apply, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm] at h

/-- `M → 𝔖⁺`, `(a, b) ↦ aλ₀ + bλ₁`. -/
def inclM : Multiplicative (ℤ × ℤ) →* SPlus := MonoidHom.mk'
  (fun x => (lam0 : SPlus) ^ x.toAdd.1 * (lam1 : SPlus) ^ x.toAdd.2) fun x y => by
    have h := ((mk_comm lam0_mem lam1_mem).zpow_zpow y.toAdd.1 x.toAdd.2).eq
    rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add, mul_assoc, mul_assoc,
      ← mul_assoc ((lam1 : SPlus) ^ _), ← h, mul_assoc]

lemma inclM_apply (a b : ℤ) : inclM (.ofAdd (a, b)) = (lam0 : SPlus) ^ a * (lam1 : SPlus) ^ b :=
  rfl

/-- The coordinates `Π₀ → ℤ²` of the class in `M`: `λ₀ ↦ (1, 0)`, `λ₁ ↦ (0, 1)`. -/
noncomputable def coord : pi03 →* Multiplicative (ℤ × ℤ) :=
  (FreeGroup.lift fun b : Bool => cond b (.ofAdd (-1, 0)) (.ofAdd (0, -1))).comp
    freeEquivPi03.symm.toMonoidHom

lemma coord_lam0 : coord ⟨lam0, Pi0_eq ▸ lam0_mem⟩ = .ofAdd (1, 0) := by
  have h : freeEquivPi03 (FreeGroup.of true)⁻¹ = ⟨lam0, Pi0_eq ▸ lam0_mem⟩ := by
    rw [map_inv]
    apply Subtype.ext
    change (FreeGroup.lift (fun b : Bool => cond b r1Z r0Z) (.of true))⁻¹ = _
    rw [FreeGroup.lift_apply_of]
    exact lam0_eq.symm
  rw [← h, coord, MonoidHom.comp_apply]
  change FreeGroup.lift _ (freeEquivPi03.symm _) = _
  rw [MulEquiv.symm_apply_apply, map_inv, FreeGroup.lift_apply_of]
  rfl

lemma coord_lam1 : coord ⟨lam1, Pi0_eq ▸ lam1_mem⟩ = .ofAdd (0, 1) := by
  have h : freeEquivPi03 (FreeGroup.of false)⁻¹ = ⟨lam1, Pi0_eq ▸ lam1_mem⟩ := by
    rw [map_inv]
    apply Subtype.ext
    change (FreeGroup.lift (fun b : Bool => cond b r1Z r0Z) (.of false))⁻¹ = _
    rw [FreeGroup.lift_apply_of]
    exact lam1_eq.symm
  rw [← h, coord, MonoidHom.comp_apply]
  change FreeGroup.lift _ (freeEquivPi03.symm _) = _
  rw [MulEquiv.symm_apply_apply, map_inv, FreeGroup.lift_apply_of]
  rfl

lemma coord_eq_one {x : SL(2, ℤ)} (h : x ∈ ⁅Pi0, Pi0⁆) :
    coord ⟨x, Pi0_eq ▸ commutator_le_Pi0 h⟩ = 1 := by
  have h' : x ∈ (commutator pi03).map pi03.subtype := by
    rw [Subgroup.map_subtype_commutator, ← Pi0_eq]
    exact h
  obtain ⟨y, hy, rfl⟩ := h'
  exact Group.Abelianization.commutator_le_ker coord hy

/-- `M` is free on `λ₀`, `λ₁`. -/
lemma inclM_injective : Function.Injective inclM := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h : lam0 ^ x.toAdd.1 * lam1 ^ x.toAdd.2 ∈ ⁅Pi0, Pi0⁆ := (QuotientGroup.eq_one_iff _).1 hx
  have h1 := coord_eq_one h
  have h2 : (⟨_, Pi0_eq ▸ commutator_le_Pi0 h⟩ : pi03) =
      ⟨lam0, Pi0_eq ▸ lam0_mem⟩ ^ x.toAdd.1 * ⟨lam1, Pi0_eq ▸ lam1_mem⟩ ^ x.toAdd.2 := rfl
  rw [h2, map_mul, map_zpow, map_zpow, coord_lam0, coord_lam1, ← ofAdd_zsmul, ← ofAdd_zsmul,
    ← ofAdd_add] at h1
  have h3 := Multiplicative.ofAdd.injective h1
  apply Multiplicative.toAdd.injective
  have h4 : x.toAdd = x.toAdd.1 • ((1, 0) : ℤ × ℤ) + x.toAdd.2 • ((0, 1) : ℤ × ℤ) := by
    ext <;> simp
  rw [h4, h3]
  rfl

lemma lamInf_eq : lamInf = lam0⁻¹ * lam1⁻¹ := by decide

/-- Every element of `Π₀` has a class `aλ₀ + bλ₁` in `M`. -/
lemma exists_inclM {x : SL(2, ℤ)} (hx : x ∈ Pi0) : (x : SPlus) ∈ inclM.range := by
  have : Pi0 ≤ inclM.range.comap (QuotientGroup.mk' ⁅Pi0, Pi0⁆) := by
    have h0 : (lam0 : SPlus) ∈ inclM.range := ⟨.ofAdd (1, 0), by simp [inclM_apply]⟩
    have h1 : (lam1 : SPlus) ∈ inclM.range := ⟨.ofAdd (0, 1), by simp [inclM_apply]⟩
    refine (Subgroup.closure_le _).2 ?_
    rintro x (rfl | rfl | rfl)
    · exact h0
    · exact h1
    · rw [lamInf_eq]
      exact mul_mem (inv_mem h0) (inv_mem h1)
  exact this hx

lemma inclM_range : inclM.range = proj.ker := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact (QuotientGroup.eq_one_iff (N := Pi0) _).2
      (mul_mem (zpow_mem lam0_mem x.toAdd.1) (zpow_mem lam1_mem x.toAdd.2))
  · intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact exists_inclM ((QuotientGroup.eq_one_iff (N := Pi0) _).1 hx)

lemma conj_inclM_rho (a b : ℤ) : (rho : SPlus) * inclM (.ofAdd (a, b)) * (rho : SPlus)⁻¹ =
    inclM (.ofAdd (-b, a - b)) := by
  have h0 : (rho : SPlus) * lam0 * (rho : SPlus)⁻¹ = lam1 :=
    congrArg (QuotientGroup.mk' ⁅Pi0, Pi0⁆) (show rho * lam0 * rho⁻¹ = lam1 by decide)
  have h1 : (rho : SPlus) * lam1 * (rho : SPlus)⁻¹ = (lam0 : SPlus)⁻¹ * (lam1 : SPlus)⁻¹ :=
    congrArg (QuotientGroup.mk' ⁅Pi0, Pi0⁆)
      (show rho * lam1 * rho⁻¹ = lam0⁻¹ * lam1⁻¹ by decide)
  have hc := mk_comm lam0_mem lam1_mem
  rw [inclM_apply, inclM_apply, ← conj_mul, ← conj_zpow, ← conj_zpow, h0, h1,
    hc.inv_inv.mul_zpow, inv_zpow', inv_zpow', ← mul_assoc, ← (hc.zpow_zpow (-b) a).eq, mul_assoc,
    ← zpow_add, sub_eq_add_neg]

lemma conj_inclM_sigma (a b : ℤ) : (sigma : SPlus) * inclM (.ofAdd (a, b)) * (sigma : SPlus)⁻¹ =
    inclM (.ofAdd (b, a)) := by
  have h0 : (sigma : SPlus) * lam0 * (sigma : SPlus)⁻¹ = lam1 :=
    congrArg (QuotientGroup.mk' ⁅Pi0, Pi0⁆) (show sigma * lam0 * sigma⁻¹ = lam1 by decide)
  have h1 : (sigma : SPlus) * lam1 * (sigma : SPlus)⁻¹ = lam0 :=
    congrArg (QuotientGroup.mk' ⁅Pi0, Pi0⁆) (show sigma * lam1 * sigma⁻¹ = lam0 by decide)
  rw [inclM_apply, inclM_apply, ← conj_mul, ← conj_zpow, ← conj_zpow, h0, h1,
    ((mk_comm lam0_mem lam1_mem).zpow_zpow b a).eq]

/-- The extension `𝔖⁺` of `H⁺` by `M` satisfies the relations of page 105. -/
def extPlus : Ext proj where
  e := inclM
  inj := inclM_injective
  range_eq := inclM_range
  surj := fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨(g : SPlus), rfl⟩
  r := rho
  s := sigma
  closure_eq := by
    have h := congrArg (Subgroup.map (QuotientGroup.mk' ⁅Pi0, Pi0⁆)) closure_rho_sigma
    rwa [MonoidHom.map_closure, Set.image_pair,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h
  conj_r := conj_inclM_rho
  conj_s := conj_inclM_sigma
  r_cube := congrArg (QuotientGroup.mk' ⁅Pi0, Pi0⁆) (show rho ^ 3 = sigma ^ 2 by decide)
  r_six := congrArg (QuotientGroup.mk' ⁅Pi0, Pi0⁆) (show rho ^ 6 = 1 by decide)
  rel := by
    rw [inclM_apply, zpow_zero, one_mul, zpow_one]
    exact congrArg (QuotientGroup.mk' ⁅Pi0, Pi0⁆)
      (show sigma * rho * sigma⁻¹ = rho⁻¹ * lam1 by decide)

/-- **Proposition of page 115**, for the discrete groups: the extension `𝔖⁺` of `H⁺` by `M` is
split, and two splittings are conjugate by a unique element of `M`. -/
@[montpellier "140-4, 115"]
theorem proposition_p115 : (∃ t : SL(2, ℤ) ⧸ Pi0 →* SPlus, ∀ x, proj (t x) = x) ∧
    ∀ t t' : SL(2, ℤ) ⧸ Pi0 →* SPlus, (∀ x, proj (t x) = x) → (∀ x, proj (t' x) = x) →
      ∃! m : SPlus, proj m = 1 ∧ ∀ x, t' x = m * t x * m⁻¹ :=
  ⟨extPlus.exists_splitting.imp fun _ h => h.1, fun _ _ h h' => extPlus.existsUnique_conj h h'⟩

/-- `[Π₀, Π₀] · {±1}`. -/
def commPM : Subgroup SL(2, ℤ) where
  carrier := {g | g ∈ ⁅Pi0, Pi0⁆ ∨ -g ∈ ⁅Pi0, Pi0⁆}
  one_mem' := Or.inl (one_mem _)
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (mul_mem ha hb)
    · exact Or.inr (by rw [← mul_neg]; exact mul_mem ha hb)
    · exact Or.inr (by rw [← neg_mul]; exact mul_mem ha hb)
    · exact Or.inl (by rw [← neg_mul_neg]; exact mul_mem ha hb)
  inv_mem' := by
    rintro a (ha | ha)
    · exact Or.inl (inv_mem ha)
    · exact Or.inr (by rw [← inv_neg]; exact inv_mem ha)

instance commPM_normal : commPM.Normal := ⟨by
  have hn : (⁅Pi0, Pi0⁆ : Subgroup SL(2, ℤ)).Normal := inferInstance
  rintro a (ha | ha) g
  · exact Or.inl (hn.conj_mem a ha g)
  · refine Or.inr ?_
    rw [← neg_mul, ← mul_neg]
    exact hn.conj_mem _ ha g⟩

/-- `𝔖⁺/μ`, with `μ = {±1}`: the extension (243) of `𝔖₃ = SL(2, ℤ)/Π[2]` by `M`. -/
@[montpellier "140-4, 104"]
abbrev SBar : Type := SL(2, ℤ) ⧸ commPM

instance gammaTwo_normal : (Gamma 2).Normal := Gamma_normal 2

lemma commPM_le : commPM ≤ Gamma 2 := by
  rintro g (h | h)
  · exact Pi0_le (commutator_le_Pi0 h)
  · exact (mem_gamma_two_iff g).2 (Or.inr (Pi0_eq ▸ commutator_le_Pi0 h))

/-- The projection `𝔖⁺/μ → 𝔖₃`. -/
def projBar : SBar →* SL(2, ℤ) ⧸ Gamma 2 :=
  QuotientGroup.map _ _ (MonoidHom.id _) commPM_le

/-- The quotient `𝔖⁺ → 𝔖⁺/μ`. -/
def toBar : SPlus →* SBar :=
  QuotientGroup.map _ _ (MonoidHom.id _) fun _ h => Or.inl h

lemma toBar_injOn : Function.Injective (toBar.comp inclM) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  apply (injective_iff_map_eq_one _).1 inclM_injective
  have h0 : lam0 ^ x.toAdd.1 * lam1 ^ x.toAdd.2 ∈ Pi0 :=
    mul_mem (zpow_mem lam0_mem _) (zpow_mem lam1_mem _)
  have h : lam0 ^ x.toAdd.1 * lam1 ^ x.toAdd.2 ∈ commPM := (QuotientGroup.eq_one_iff _).1 hx
  rcases h with h | h
  · exact (QuotientGroup.eq_one_iff _).2 h
  · have h1 := mul_mem (commutator_le_Pi0 h) (inv_mem h0)
    rw [neg_mul, mul_inv_cancel, Pi0_eq] at h1
    exact absurd h1 neg_one_notMem

/-- The extension `𝔖⁺/μ` of `𝔖₃` by `M` satisfies the relations of page 105. -/
def extBar : Ext projBar where
  e := toBar.comp inclM
  inj := toBar_injOn
  range_eq := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact (QuotientGroup.eq_one_iff (N := Gamma 2) _).2
        (Pi0_le (mul_mem (zpow_mem lam0_mem x.toAdd.1) (zpow_mem lam1_mem x.toAdd.2)))
    · intro x hx
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have hg : g ∈ Gamma 2 := (QuotientGroup.eq_one_iff (N := Gamma 2) _).1 hx
      rcases (mem_gamma_two_iff g).1 hg with h | h
      · obtain ⟨y, hy⟩ := exists_inclM (Pi0_eq ▸ h : g ∈ Pi0)
        exact ⟨y, congrArg toBar hy⟩
      · obtain ⟨y, hy⟩ := exists_inclM (Pi0_eq ▸ h : -g ∈ Pi0)
        refine ⟨y, (congrArg toBar hy).trans (QuotientGroup.eq.2 (Or.inr ?_))⟩
        change -((-g)⁻¹ * g) ∈ _
        rw [inv_neg, neg_mul, neg_neg, inv_mul_cancel]
        exact one_mem _
  surj := fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨(g : SBar), rfl⟩
  r := rho
  s := sigma
  closure_eq := by
    have h := congrArg (Subgroup.map (QuotientGroup.mk' commPM)) closure_rho_sigma
    rwa [MonoidHom.map_closure, Set.image_pair,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h
  conj_r := fun a b => congrArg toBar (conj_inclM_rho a b)
  conj_s := fun a b => congrArg toBar (conj_inclM_sigma a b)
  r_cube := congrArg toBar extPlus.r_cube
  r_six := congrArg toBar extPlus.r_six
  rel := congrArg toBar extPlus.rel

/-- **Proposition of page 108**, for the discrete groups: the extension (243), `𝔖⁺/μ` of `𝔖₃` by
`M`, is split, and two splittings are conjugate by a unique element of `M`. -/
@[montpellier "140-4, 108"]
theorem proposition_p108 : (∃ t : SL(2, ℤ) ⧸ Gamma 2 →* SBar, ∀ x, projBar (t x) = x) ∧
    ∀ t t' : SL(2, ℤ) ⧸ Gamma 2 →* SBar, (∀ x, projBar (t x) = x) →
      (∀ x, projBar (t' x) = x) → ∃! m : SBar, projBar m = 1 ∧ ∀ x, t' x = m * t x * m⁻¹ :=
  ⟨extBar.exists_splitting.imp fun _ h => h.1, fun _ _ h h' => extBar.existsUnique_conj h h'⟩

/-! ## The submodule `M₀` of page 62 -/

/-- `M₀ = {c₀λ₀ + c₁λ₁ ∣ c₀ + c₁ ≡ 0 (3)}`, in the coordinates `(c₀, c₁)`. -/
@[montpellier "140-4, 62"]
def M0 : AddSubgroup (ℤ × ℤ) where
  carrier := {c | 3 ∣ c.1 + c.2}
  add_mem' {a b} ha hb := by
    change 3 ∣ a.1 + b.1 + (a.2 + b.2)
    rw [add_add_add_comm]
    exact dvd_add ha hb
  zero_mem' := dvd_zero 3
  neg_mem' {a} ha := by
    change 3 ∣ -a.1 + -a.2
    rw [← neg_add]
    exact (dvd_neg).2 ha

lemma mem_M0 (c : ℤ × ℤ) : c ∈ M0 ↔ 3 ∣ c.1 + c.2 := Iff.rfl

/-- (108) of page 62: with `δ = λ₁ − λ₀`, `M₀ = ℤδ + ℤ·3λ₁ = ℤδ + ℤρ(δ)`; here
`ρ(δ) = −λ₀ − 2λ₁`. -/
@[montpellier "140-4, 62"]
theorem M0_eq : (∀ c : ℤ × ℤ, c ∈ M0 ↔ ∃ x y : ℤ, c = x • (-1, 1) + y • (0, 3)) ∧
    ∀ c : ℤ × ℤ, c ∈ M0 ↔ ∃ x y : ℤ, c = x • (-1, 1) + y • (-1, -2) := by
  constructor <;> rintro ⟨a, b⟩ <;> rw [mem_M0] <;> constructor
  · rintro ⟨k, hk⟩
    exact ⟨-a, k, by ext <;> simp at hk ⊢; linarith⟩
  · rintro ⟨x, y, h⟩
    rw [h]
    exact ⟨y, by simp; ring⟩
  · rintro ⟨k, hk⟩
    exact ⟨k - a, -k, by ext <;> simp at hk ⊢; linarith⟩
  · rintro ⟨x, y, h⟩
    rw [h]
    exact ⟨-y, by simp; ring⟩

/-- (109) of page 62: `x ≡ ρ_M(x)` and `x ≡ σ_M(x)` modulo `M₀`, for `x = aλ₀ + bλ₁`. -/
@[montpellier "140-4, 62"]
theorem sub_mem_M0 (a b : ℤ) : (a, b) - (-b, a - b) ∈ M0 ∧ (a, b) - (b, a) ∈ M0 :=
  ⟨⟨b, by change a - -b + (b - (a - b)) = _; ring⟩, ⟨0, by change a - b + (b - a) = _; ring⟩⟩

/-- `M₀` is the image of `Π₀₀` in `M = Π₀/[Π₀, Π₀]`, and `Π₀₀` its inverse image in `Π₀`:
every element of `Π₀` has a class of this form, by `exists_inclM`. -/
@[montpellier "140-4, 66"]
theorem mem_Pi00_iff {x : SL(2, ℤ)} (c : ℤ × ℤ)
    (hc : (x : SPlus) = inclM (.ofAdd c)) : x ∈ Pi00 ↔ c ∈ M0 := by
  have h1 : (x : SL(2, ℤ) ⧸ Pi00) = (lam0 : SL(2, ℤ) ⧸ Pi00) ^ (c.1 + c.2) := by
    have h := congrArg (QuotientGroup.map ⁅Pi0, Pi0⁆ Pi00 (MonoidHom.id _) commutator_le) hc
    change (x : SL(2, ℤ) ⧸ Pi00) = (lam0 : SL(2, ℤ) ⧸ Pi00) ^ c.1 *
      (lam1 : SL(2, ℤ) ⧸ Pi00) ^ c.2 at h
    rw [h, mk_lam1, zpow_add]
  have h2 : orderOf (lam0 : SL(2, ℤ) ⧸ Pi00) = 3 := by
    refine orderOf_eq_prime mk_lam0_pow fun h => ?_
    have h3 : lam0 ∈ Pi00B.comap toH := comap_Pi00B ▸ (QuotientGroup.eq_one_iff _).1 h
    have h4 : (toH lam0).2 ∈ syl := h3.2
    exact absurd h4 (by decide)
  rw [← QuotientGroup.eq_one_iff, h1, ← orderOf_dvd_iff_zpow_eq_one, h2]
  rfl

end Grothendieck.Folder140_4Splitting
