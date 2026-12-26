/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 78, pages 54–60: combinatorial polygons as homogeneous spaces of `D_∞`

The « Cours Polygones réguliers II » of folder 78 (transcription `transcripts/78/batch-03.fr.tex`)
starts again from the set `R` of flags (*repères*) of a contour, with the two fixed-point-free
involutions `σ₁` (`R/σ₁ ≃ S`, the vertices) and `σ₀` (`R/σ₀ ≃ A`, the edges). They generate an
action of `𝔊₁ = ⟨σ₀, σ₁ | σ₀² = σ₁² = 1⟩ = D_∞`; the contours become the `𝔊₁`-sets on which
`σ₀`, `σ₁` have no fixed point and `σ₀x ≠ σ₁x` (p. 54, « admissibles »), the polygons the
transitive ones.

Here `𝔊₁` is mathlib's `DihedralGroup 0` (`ρ k = r k`, `τ k = sr k`), with his generators
`σ = σ₁ = τ 0`, `u = σ₁σ₀ = ρ 1` (p. 55), so that `σ₀ = u⁻¹σ = σu = τ 1`. An isomorphism of
contours is a `𝔊₁`-equivariant bijection of the flags (`Iso`). Page numbers are those of the
archive (our transcription).

## Main results

* `admissible_iff` (p. 55): admissibility is `Card {x, σx, ux} = 3` for every flag `x`.
* `subgroup_iff` (p. 56, Cor. de Prop): the subgroups `H` of `D_∞` no conjugate of which contains
  `σ`, `u` or `σu` are the `⟨uⁿ⟩`, `n ≠ 1` (`n = 0` standing for his `n = ∞`), with his proof
  (the conjugates of `uᵐσ`); `stabilizer_eq` (every stabiliser of an admissible set is one of
  them), `Pi n` (p. 57, `Π_n = D_∞/⟨uⁿ⟩`) and `admissible_Pi`.
* `cor2` (p. 57, Corollaire 2): for isomorphic polygons `Π ≅ Π'` and a flag `r` of `Π`,
  `φ ↦ φ(r)` is a bijection `Isom(Π, Π') → Rep(Π')`; it rests on `existsUnique_iso` (two flags
  with the same stabiliser are exchanged by a unique isomorphism) and on the stabilisers being
  normal (`stabilizer_normal`), his « espaces homogènes réguliers ».
* `cor3` (p. 58, Corollaire 3): a polygon with a flag whose stabiliser is `⟨uⁿ⟩` is isomorphic
  to `Π_n` by a unique isomorphism sending the flag to the class of `1`.
* `orientation_iff`, `orientation_ne` (p. 59, § 6 c)): a polygon has exactly two orientations,
  the two orbits of the rotations `⟨u⟩`.

## Not formalised

The equivalence of categories of p. 55 (« une tautologie ») between contours `(S, A, R)` and
admissible `𝔊₁`-sets: the contours are taken here on the `𝔊₁`-set side. Corollaire 4 (p. 58,
`Aut(Π_n) ≅ D_n`) and the Proposition (7.) of pp. 60–61.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 54–60.
-/

@[expose] public section

namespace Grothendieck.Folder78Contours

open DihedralGroup MulAction
open scoped Pointwise

/-- `𝔊₁ = ⟨σ₀, σ₁ | σ₀² = σ₁² = 1⟩ = D_∞`. -/
abbrev G1 : Type := DihedralGroup 0

/-- The rotation `uᵏ`, `k ∈ ℤ`. -/
def ρ (k : ℤ) : G1 := r k

/-- The reflection `σuᵏ` (mathlib's `sr k`). -/
def τ (k : ℤ) : G1 := sr k

theorem ρ_mul_ρ (a b : ℤ) : ρ a * ρ b = ρ (a + b) := rfl
theorem ρ_mul_τ (a b : ℤ) : ρ a * τ b = τ (b - a) := rfl
theorem τ_mul_ρ (a b : ℤ) : τ a * ρ b = τ (a + b) := rfl
theorem τ_mul_τ (a b : ℤ) : τ a * τ b = ρ (b - a) := rfl
theorem ρ_inv (a : ℤ) : (ρ a)⁻¹ = ρ (-a) := rfl
theorem τ_inv (a : ℤ) : (τ a)⁻¹ = τ a := rfl
theorem ρ_zero : ρ 0 = 1 := rfl
theorem ρ_injective : Function.Injective ρ := fun _ _ h => r.inj h
theorem ρ_ne_τ (a b : ℤ) : ρ a ≠ τ b := nofun

theorem ρ_zpow (a k : ℤ) : ρ a ^ k = ρ (a * k) := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, mul_zero, ρ_zero]
  | succ k ih => rw [zpow_add_one, ih, ρ_mul_ρ, mul_add, mul_one]
  | pred k ih => rw [zpow_sub_one, ih, ρ_inv, ρ_mul_ρ, mul_sub, mul_one, sub_eq_add_neg]

theorem G1_cases (g : G1) : (∃ k, g = ρ k) ∨ ∃ k, g = τ k := by
  rcases g with k | k
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨k, rfl⟩

/-- `σ = σ₁`. -/
def σ : G1 := τ 0

/-- `u = σ₁σ₀`. -/
def u : G1 := ρ 1

/-- `σ₀ = u⁻¹σ`. -/
def σ₀ : G1 := τ 1

theorem σ₀_eq : σ₀ = u⁻¹ * σ := rfl

theorem u_eq : u = σ * σ₀ := rfl

theorem σ_mul_u : σ * u = σ₀ := rfl

theorem σ_mul_σ : σ * σ = 1 := rfl

theorem σ_inv : σ⁻¹ = σ := rfl

theorem σ₀_inv : σ₀⁻¹ = σ₀ := rfl

variable {R R' : Type*} [MulAction G1 R] [MulAction G1 R']

/-- **Page 54.** An admissible `𝔊₁`-set (a contour): `σ₀`, `σ₁` have no fixed point and
`σ₀x ≠ σ₁x`. -/
def Admissible (R : Type*) [MulAction G1 R] : Prop :=
  ∀ x : R, σ • x ≠ x ∧ σ₀ • x ≠ x ∧ σ₀ • x ≠ σ • x

theorem σ_smul_σ_smul (x : R) : σ • σ • x = x := by rw [smul_smul, σ_mul_σ, one_smul]

/-- **Page 55.** The admissibility conditions say `Card {x, σx, ux} = 3` for every flag `x`. -/
@[montpellier "78, 55"]
theorem admissible_iff : Admissible R ↔ ∀ x : R, x ≠ σ • x ∧ x ≠ u • x ∧ σ • x ≠ u • x := by
  have hu : ∀ x : R, u • x = σ • σ₀ • x := fun x => by rw [u_eq, mul_smul]
  have h1 : ∀ x y : R, σ • x = σ • y ↔ x = y := fun x y => smul_left_cancel_iff σ
  refine forall_congr' fun x => ?_
  rw [hu, ne_comm (a := x), ne_comm (a := x)]
  constructor
  · rintro ⟨h0, h1', h2⟩
    refine ⟨h0, fun h => h2 ?_, fun h => h1' ((h1 _ _).1 h).symm⟩
    have := congrArg (σ • ·) h
    simp only [σ_smul_σ_smul] at this
    exact this
  · rintro ⟨h0, h1', h2⟩
    refine ⟨h0, fun h => h2 (by rw [h]), fun h => h1' (by rw [h, σ_smul_σ_smul])⟩

/-! ### The stabilisers (p. 56) -/

theorem mem_zpowers_ρ {n k : ℤ} : ρ k ∈ Subgroup.zpowers (ρ n) ↔ n ∣ k := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨j, hj⟩
    rw [ρ_zpow] at hj
    exact ⟨j, (ρ_injective hj).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, ρ_zpow n j⟩

theorem τ_notMem_zpowers_ρ (n k : ℤ) : τ k ∉ Subgroup.zpowers (ρ n) := by
  rw [Subgroup.mem_zpowers_iff]
  rintro ⟨j, hj⟩
  rw [ρ_zpow] at hj
  exact ρ_ne_τ _ _ hj

/-- **Page 56, Cor. de Prop.** The subgroups `H ⊂ D_∞` such that no conjugate of `H` contains
`σ`, `u` or `σu` are the `⟨uⁿ⟩` with `n ≠ 1` (`n = 0` is his `n = ∞`). His proof: such an `H`
contains no `uᵐσ`, which is conjugate to `σ` or to `uσ`. -/
@[montpellier "78, 56"]
theorem subgroup_iff (H : Subgroup G1) :
    (∀ g : G1, g * σ * g⁻¹ ∉ H ∧ g * u * g⁻¹ ∉ H ∧ g * σ₀ * g⁻¹ ∉ H) ↔
      ∃ n : ℕ, n ≠ 1 ∧ H = Subgroup.zpowers (ρ n) := by
  constructor
  · intro h
    -- no reflection lies in `H`: `τ (2m)` is conjugate to `σ`, `τ (2m + 1)` to `σ₀`
    have hτ : ∀ k : ℤ, τ k ∉ H := by
      intro k hk
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
      · refine (h (ρ (-m))).1 ?_
        rw [σ, ρ_inv, ρ_mul_τ, τ_mul_ρ, show (0 - -m + - -m : ℤ) = 2 * m by ring]
        exact hk
      · refine (h (ρ (-m))).2.2 ?_
        rw [σ₀, ρ_inv, ρ_mul_τ, τ_mul_ρ, show (1 - -m + - -m : ℤ) = 2 * m + 1 by ring]
        exact hk
    -- `H` is a subgroup of the rotations `ℤ`
    let K : AddSubgroup ℤ :=
      { carrier := {k | ρ k ∈ H}
        add_mem' := fun {a b} ha hb => by
          change ρ (a + b) ∈ H
          rw [← ρ_mul_ρ]; exact H.mul_mem ha hb
        zero_mem' := by change ρ 0 ∈ H; rw [ρ_zero]; exact H.one_mem
        neg_mem' := fun {a} ha => by
          change ρ (-a) ∈ H
          rw [← ρ_inv]; exact H.inv_mem ha }
    obtain ⟨m, hm⟩ := (AddSubgroup.isAddCyclic K).exists_generator
    have hK : ∀ k, ρ k ∈ H ↔ ((m : ℤ).natAbs : ℤ) ∣ k := fun k => by
      change k ∈ K ↔ _
      rw [Int.natCast_natAbs, abs_dvd]
      constructor
      · intro hk
        obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (hm ⟨k, hk⟩)
        have hj' := congrArg Subtype.val hj
        rw [AddSubgroup.coe_zsmul, smul_eq_mul] at hj'
        have hj'' : j * (m : ℤ) = k := hj'
        exact ⟨j, by rw [← hj'', mul_comm]⟩
      · rintro ⟨j, rfl⟩
        have := K.zsmul_mem m.property j
        rwa [smul_eq_mul, mul_comm] at this
    refine ⟨(m : ℤ).natAbs, fun h1 => ?_, ?_⟩
    · have h2 := (h 1).2.1
      rw [one_mul, inv_one, mul_one, u, hK, h1, Nat.cast_one] at h2
      exact h2 (by norm_num)
    · ext g
      rcases G1_cases g with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [mem_zpowers_ρ, hK]
      · exact iff_of_false (hτ k) (τ_notMem_zpowers_ρ _ k)
  · rintro ⟨n, hn, rfl⟩ g
    rcases G1_cases g with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [σ, ρ_mul_τ, ρ_inv, τ_mul_ρ]; exact τ_notMem_zpowers_ρ _ _
      · rw [u, ρ_mul_ρ, ρ_inv, ρ_mul_ρ, mem_zpowers_ρ, show i + 1 + -i = 1 by ring]
        intro h
        exact hn (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
      · rw [σ₀, ρ_mul_τ, ρ_inv, τ_mul_ρ]; exact τ_notMem_zpowers_ρ _ _
    · refine ⟨?_, ?_, ?_⟩
      · rw [σ, τ_mul_τ, τ_inv, ρ_mul_τ]; exact τ_notMem_zpowers_ρ _ _
      · rw [u, τ_mul_ρ, τ_inv, τ_mul_τ, mem_zpowers_ρ, show i - (i + 1) = -1 by ring,
          dvd_neg]
        intro h
        exact hn (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
      · rw [σ₀, τ_mul_τ, τ_inv, ρ_mul_τ]; exact τ_notMem_zpowers_ρ _ _

/-- The conjugation condition on a stabiliser is admissibility at the translated flag. -/
theorem conj_mem_stabilizer_iff (g a : G1) (x : R) :
    g * a * g⁻¹ ∈ stabilizer G1 x ↔ a • g⁻¹ • x = g⁻¹ • x := by
  rw [mem_stabilizer_iff, mul_smul, mul_smul, smul_eq_iff_eq_inv_smul]

/-- **Page 56.** Every stabiliser of an admissible `𝔊₁`-set is a `⟨uⁿ⟩`, `n ≠ 1`. -/
@[montpellier "78, 56"]
theorem stabilizer_eq (hR : Admissible R) (x : R) :
    ∃ n : ℕ, n ≠ 1 ∧ stabilizer G1 x = Subgroup.zpowers (ρ n) := by
  refine (subgroup_iff _).1 fun g => ?_
  obtain ⟨h0, h1, -⟩ := (admissible_iff.1 hR) (g⁻¹ • x)
  obtain ⟨-, h0', -⟩ := hR (g⁻¹ • x)
  rw [conj_mem_stabilizer_iff, conj_mem_stabilizer_iff, conj_mem_stabilizer_iff]
  exact ⟨fun h => h0 h.symm, fun h => h1 h.symm, h0'⟩

theorem zpowers_ρ_normal (n : ℤ) : (Subgroup.zpowers (ρ n)).Normal := by
  refine ⟨fun a ha g => ?_⟩
  rcases G1_cases a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [mem_zpowers_ρ] at ha
    obtain ⟨j, rfl⟩ := ha
    rcases G1_cases g with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [ρ_mul_ρ, ρ_inv, ρ_mul_ρ, mem_zpowers_ρ]
      exact ⟨j, by ring⟩
    · rw [τ_mul_ρ, τ_inv, τ_mul_τ, mem_zpowers_ρ]
      exact ⟨-j, by ring⟩
  · exact absurd ha (τ_notMem_zpowers_ρ _ _)

/-- The stabilisers of an admissible `𝔊₁`-set are normal: his « espaces homogènes réguliers ». -/
theorem stabilizer_normal (hR : Admissible R) (x : R) : (stabilizer G1 x).Normal := by
  obtain ⟨n, -, hn⟩ := stabilizer_eq hR x
  rw [hn]
  exact zpowers_ρ_normal n

/-- **Page 57.** `Π_n`, the polygon defined by `D_n = D_∞/⟨uⁿ⟩` as a homogeneous space of `𝔊₁`
(`n = 0` for `n = ∞`). -/
abbrev Pi (n : ℕ) : Type := G1 ⧸ Subgroup.zpowers (ρ n)

/-- **Page 57.** `Π_n` is a polygon (an admissible homogeneous space) for `n ≠ 1`. -/
@[montpellier "78, 57"]
theorem admissible_Pi {n : ℕ} (hn : n ≠ 1) : Admissible (Pi n) := by
  have hc := (subgroup_iff _).2 ⟨n, hn, rfl⟩
  intro x
  induction x using QuotientGroup.induction_on with
  | H g =>
  have key : ∀ a : G1, a • (g : Pi n) = g ↔ g⁻¹ * a * g⁻¹⁻¹ ∈ Subgroup.zpowers (ρ n) := by
    intro a
    rw [inv_inv, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq,
      ← Subgroup.inv_mem_iff, show ((a * g)⁻¹ * g)⁻¹ = g⁻¹ * a * g by group]
  refine ⟨fun h => (hc g⁻¹).1 ((key σ).1 h), fun h => (hc g⁻¹).2.2 ((key σ₀).1 h), fun h => ?_⟩
  have h' : (σ * σ₀) • (g : Pi n) = g := by rw [mul_smul, h, ← mul_smul, σ_mul_σ, one_smul]
  rw [← u_eq] at h'
  exact (hc g⁻¹).2.1 ((key u).1 h')

/-! ### Isomorphisms and flags (pp. 57–58) -/

/-- An isomorphism of contours: a `𝔊₁`-equivariant bijection of the flags. -/
@[ext]
structure Iso (R R' : Type*) [MulAction G1 R] [MulAction G1 R'] where
  /-- The bijection of flags. -/
  toEquiv : R ≃ R'
  map_smul : ∀ (g : G1) (x : R), toEquiv (g • x) = g • toEquiv x

theorem Iso.stabilizer_eq (e : Iso R R') (x : R) :
    stabilizer G1 (e.toEquiv x) = stabilizer G1 x := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← e.map_smul, e.toEquiv.apply_eq_iff_eq]

theorem smul_congr_of_stabilizer {x : R} {x' : R'} (h : stabilizer G1 x ≤ stabilizer G1 x')
    {g g' : G1} (hg : g • x = g' • x) : g • x' = g' • x' := by
  have hm : g'⁻¹ * g ∈ stabilizer G1 x := by rw [mem_stabilizer_iff, mul_smul, hg, inv_smul_smul]
  have := h hm
  rwa [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at this

/-- Two flags of polygons with the same stabiliser are exchanged by a unique isomorphism. -/
theorem existsUnique_iso [IsPretransitive G1 R] [IsPretransitive G1 R'] (x : R) (x' : R')
    (h : stabilizer G1 x = stabilizer G1 x') : ∃! e : Iso R R', e.toEquiv x = x' := by
  classical
  let c : R → G1 := fun y => (exists_smul_eq G1 x y).choose
  let c' : R' → G1 := fun y => (exists_smul_eq G1 x' y).choose
  have hc : ∀ y, c y • x = y := fun y => (exists_smul_eq G1 x y).choose_spec
  have hc' : ∀ y, c' y • x' = y := fun y => (exists_smul_eq G1 x' y).choose_spec
  let f : R → R' := fun y => c y • x'
  let f' : R' → R := fun y => c' y • x
  have hf : ∀ g : G1, f (g • x) = g • x' := fun g => smul_congr_of_stabilizer h.le (hc _)
  have hf' : ∀ g : G1, f' (g • x') = g • x := fun g =>
    smul_congr_of_stabilizer h.symm.le (hc' _)
  have hfg : ∀ (g : G1) (y : R), f (g • y) = g • f y := fun g y => by
    conv_lhs => rw [← hc y, smul_smul]
    rw [hf, mul_smul]
  let e : Iso R R' :=
    { toEquiv :=
        { toFun := f
          invFun := f'
          left_inv := fun y => by
            change f' (c y • x') = y
            rw [hf', hc]
          right_inv := fun y => by
            change f (c' y • x) = y
            rw [hf, hc'] }
      map_smul := hfg }
  refine ⟨e, ?_, fun e' he' => ?_⟩
  · change f x = x'
    rw [← one_smul G1 x, hf, one_smul]
  · ext y
    change e'.toEquiv y = f y
    rw [← hc y, hf, e'.map_smul, he']

/-- **Page 57, Corollaire 2.** If `Π ≅ Π'` are polygons and `r` is a flag of `Π`, then
`φ ↦ φ(r)` is a bijection `Isom(Π, Π') → Rep(Π')`. -/
@[montpellier "78, 57"]
theorem cor2 [IsPretransitive G1 R] [IsPretransitive G1 R'] (hR : Admissible R)
    (e₀ : Iso R R') (x : R) : Function.Bijective (fun e : Iso R R' => e.toEquiv x) := by
  constructor
  · intro e₁ e₂ h
    exact (existsUnique_iso x (e₁.toEquiv x) (e₁.stabilizer_eq x).symm).unique rfl h.symm
  · intro x'
    obtain ⟨h, rfl⟩ := exists_smul_eq G1 (e₀.toEquiv x) x'
    have hn := stabilizer_normal hR x
    have hst : stabilizer G1 x = stabilizer G1 (h • e₀.toEquiv x) := by
      ext g
      rw [mem_stabilizer_iff (a := h • e₀.toEquiv x), ← inv_smul_eq_iff, smul_smul, smul_smul,
        ← mem_stabilizer_iff, e₀.stabilizer_eq]
      constructor
      · intro hg
        simpa using hn.conj_mem _ hg h⁻¹
      · intro hg
        simpa [mul_assoc] using hn.conj_mem _ hg h
    obtain ⟨e, he, -⟩ := existsUnique_iso x (h • e₀.toEquiv x) hst
    exact ⟨e, he⟩

/-- **Page 58, Corollaire 3.** A polygon `Π` with a flag `r` whose stabiliser is `⟨uⁿ⟩` (an
`n`-gon, `2 ≤ n ≤ ∞`) is isomorphic to `Π_n` by a unique isomorphism sending the class of `1`
to `r`. -/
@[montpellier "78, 58"]
theorem cor3 [IsPretransitive G1 R] {n : ℕ} (x : R)
    (hx : stabilizer G1 x = Subgroup.zpowers (ρ n)) :
    ∃! e : Iso (Pi n) R, e.toEquiv ((1 : G1) : Pi n) = x :=
  existsUnique_iso _ x (by rw [stabilizer_quotient, hx])

/-! ### Orientations (pp. 59–60) -/

/-- **Page 59, § 6 a).** An orientation of a contour: a set of flags `R⁺` with
`σ₀R⁺ = σ₁R⁺ = R⁻`. -/
def IsOrientation (Rp : Set R) : Prop := σ • Rp = Rpᶜ ∧ σ₀ • Rp = Rpᶜ

theorem isOrientation_iff (Rp : Set R) :
    IsOrientation Rp ↔ ∀ x, (σ • x ∈ Rp ↔ x ∉ Rp) ∧ (σ₀ • x ∈ Rp ↔ x ∉ Rp) := by
  simp only [IsOrientation, Set.ext_iff, Set.mem_smul_set_iff_inv_smul_mem, σ_inv, σ₀_inv,
    Set.mem_compl_iff]
  constructor
  · rintro ⟨h1, h2⟩ x
    exact ⟨h1 x, h2 x⟩
  · intro h
    exact ⟨fun x => (h x).1, fun x => (h x).2⟩

/-- The orbit of a flag under the rotations `⟨u⟩`. -/
def rotOrbit (x₀ : R) : Set R := {x | ∃ k : ℤ, ρ k • x₀ = x}

/-- The other orbit, `σ⟨u⟩x₀`. -/
def refOrbit (x₀ : R) : Set R := {x | ∃ k : ℤ, τ k • x₀ = x}

theorem rot_ne_ref (hR : Admissible R) (x₀ : R) {k j : ℤ} :
    ρ k • x₀ ≠ τ j • x₀ := by
  intro h
  obtain ⟨n, -, hn⟩ := stabilizer_eq hR x₀
  have hm : (ρ k)⁻¹ * τ j ∈ stabilizer G1 x₀ := by
    rw [mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]
  rw [hn, ρ_inv, ρ_mul_τ] at hm
  exact τ_notMem_zpowers_ρ _ _ hm

theorem mem_rot_or_ref [IsPretransitive G1 R] (x₀ x : R) : x ∈ rotOrbit x₀ ∨ x ∈ refOrbit x₀ := by
  obtain ⟨g, rfl⟩ := exists_smul_eq G1 x₀ x
  rcases G1_cases g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨k, rfl⟩

theorem mem_ref_iff [IsPretransitive G1 R] (hR : Admissible R) (x₀ x : R) :
    x ∈ refOrbit x₀ ↔ x ∉ rotOrbit x₀ := by
  constructor
  · rintro ⟨j, rfl⟩ ⟨k, hk⟩
    exact rot_ne_ref hR x₀ hk
  · intro h
    exact (mem_rot_or_ref x₀ x).resolve_left h

/-- `σ` and `σ₀` exchange the two orbits of the rotations. -/
theorem smul_mem_rotOrbit_iff [IsPretransitive G1 R] (hR : Admissible R) (x₀ : R) {a : G1}
    (ha : a = σ ∨ a = σ₀) (x : R) : a • x ∈ rotOrbit x₀ ↔ x ∉ rotOrbit x₀ := by
  rcases mem_rot_or_ref x₀ x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, a • ρ k • x₀ = τ j • x₀ := by
      rcases ha with rfl | rfl
      · exact ⟨k, by rw [smul_smul, σ, τ_mul_ρ, zero_add]⟩
      · exact ⟨1 + k, by rw [smul_smul, σ₀, τ_mul_ρ]⟩
    rw [hj, ← mem_ref_iff hR]
    exact iff_of_false (fun h => (mem_ref_iff hR x₀ _).1 ⟨j, rfl⟩ h)
      (fun h => (mem_ref_iff hR x₀ _).1 h ⟨k, rfl⟩)
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, a • τ k • x₀ = ρ j • x₀ := by
      rcases ha with rfl | rfl
      · exact ⟨k, by rw [smul_smul, σ, τ_mul_τ, sub_zero]⟩
      · exact ⟨k - 1, by rw [smul_smul, σ₀, τ_mul_τ]⟩
    rw [hj, ← mem_ref_iff hR]
    exact iff_of_true ⟨j, rfl⟩ ⟨k, rfl⟩

theorem rotOrbit_isOrientation [IsPretransitive G1 R] (hR : Admissible R) (x₀ : R) :
    IsOrientation (rotOrbit x₀) :=
  (isOrientation_iff _).2 fun x =>
    ⟨smul_mem_rotOrbit_iff hR x₀ (Or.inl rfl) x, smul_mem_rotOrbit_iff hR x₀ (Or.inr rfl) x⟩

theorem refOrbit_eq_compl [IsPretransitive G1 R] (hR : Admissible R) (x₀ : R) :
    refOrbit x₀ = (rotOrbit x₀)ᶜ :=
  Set.ext fun x => mem_ref_iff hR x₀ x

theorem refOrbit_isOrientation [IsPretransitive G1 R] (hR : Admissible R) (x₀ : R) :
    IsOrientation (refOrbit x₀) := by
  rw [isOrientation_iff, refOrbit_eq_compl hR]
  intro x
  simp only [Set.mem_compl_iff, not_not]
  exact ⟨by rw [smul_mem_rotOrbit_iff hR x₀ (Or.inl rfl) x, not_not],
    by rw [smul_mem_rotOrbit_iff hR x₀ (Or.inr rfl) x, not_not]⟩

/-- Two orientations of a polygon that agree at one flag are equal. -/
theorem IsOrientation.eq [IsPretransitive G1 R] {A B : Set R} (hA : IsOrientation A)
    (hB : IsOrientation B) {x₀ : R} (h0 : x₀ ∈ A ↔ x₀ ∈ B) : A = B := by
  rw [isOrientation_iff] at hA hB
  have hσ : ∀ x, (x ∈ A ↔ x ∈ B) → (σ • x ∈ A ↔ σ • x ∈ B) := fun x h => by
    rw [(hA x).1, (hB x).1, h]
  have hσ₀ : ∀ x, (x ∈ A ↔ x ∈ B) → (σ₀ • x ∈ A ↔ σ₀ • x ∈ B) := fun x h => by
    rw [(hA x).2, (hB x).2, h]
  have hrot : ∀ k : ℤ, (ρ k • x₀ ∈ A ↔ ρ k • x₀ ∈ B) := by
    intro k
    induction k using Int.induction_on with
    | zero => rwa [ρ_zero, one_smul]
    | succ k ih =>
      have e : ρ ((k : ℤ) + 1) • x₀ = σ • σ₀ • ρ (k : ℤ) • x₀ := by
        rw [smul_smul, smul_smul, σ, σ₀, τ_mul_τ, ρ_mul_ρ]; congr 2; ring
      rw [e]
      exact hσ _ (hσ₀ _ ih)
    | pred k ih =>
      have e : ρ (-(k : ℤ) - 1) • x₀ = σ₀ • σ • ρ (-(k : ℤ)) • x₀ := by
        rw [smul_smul, smul_smul, σ, σ₀, τ_mul_τ, ρ_mul_ρ]; congr 2; ring
      rw [e]
      exact hσ₀ _ (hσ _ ih)
  ext x
  obtain ⟨g, rfl⟩ := exists_smul_eq G1 x₀ x
  rcases G1_cases g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact hrot k
  · have e : τ k • x₀ = σ • ρ k • x₀ := by
      rw [smul_smul, σ, τ_mul_ρ, zero_add]
    rw [e]
    exact hσ _ (hrot k)

/-- **Page 59, § 6 c).** The orientations of a polygon are the two orbits of the rotations
`⟨u⟩`. -/
@[montpellier "78, 59"]
theorem orientation_iff [IsPretransitive G1 R] (hR : Admissible R) (x₀ : R) (Rp : Set R) :
    IsOrientation Rp ↔ Rp = rotOrbit x₀ ∨ Rp = refOrbit x₀ := by
  have hx₀ : x₀ ∈ rotOrbit x₀ := ⟨0, by rw [ρ_zero, one_smul]⟩
  constructor
  · intro h
    by_cases hp : x₀ ∈ Rp
    · exact Or.inl (h.eq (rotOrbit_isOrientation hR x₀) (iff_of_true hp hx₀))
    · refine Or.inr (h.eq (refOrbit_isOrientation hR x₀) (iff_of_false hp ?_))
      rw [mem_ref_iff hR]
      exact not_not.2 hx₀
  · rintro (rfl | rfl)
    · exact rotOrbit_isOrientation hR x₀
    · exact refOrbit_isOrientation hR x₀

/-- **Page 59, § 6 c).** The two orientations are distinct: `card Or(Π) = 2`. -/
@[montpellier "78, 59"]
theorem orientation_ne [IsPretransitive G1 R] (hR : Admissible R) (x₀ : R) :
    rotOrbit x₀ ≠ refOrbit x₀ := by
  intro h
  have hx₀ : x₀ ∈ rotOrbit x₀ := ⟨0, by rw [ρ_zero, one_smul]⟩
  have h1 : x₀ ∈ refOrbit x₀ := h ▸ hx₀
  exact (mem_ref_iff hR x₀ x₀).1 h1 hx₀

end Grothendieck.Folder78Contours
