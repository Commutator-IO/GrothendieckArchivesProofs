/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder144Amalgam
public import Grothendieck.GroupTheory.Folder144Cartographic
import Grothendieck.Attr

/-!
# Folder 144, pages 77 to 85: the combinatorial polygon and its four groups

The page attaches to a combinatorial polygon `P = (S, A, R ⊂ S × A)` with `n` sides its group of
automorphisms `D_P`, a sphere `Σ_P` with `S` on the equator, and the fundamental groups, simple or
mixed, of the complement of `S`: `Π_P`, `Π^τ`, `Π^𝔻` and `Π^{𝔻,τ}`. Here `P` is the standard polygon
`S = A = ℤ/n`, the vertices of the side `a` being `a` and `a + 1`, and the groups are given by
generators and relations; the identification with fundamental groups is not proved.

* `PolAut`, `polAutEquiv` (p. 77): the group of automorphisms of the polygon is dihedral. The page
  has `n ≥ 3`; the proof works for all `n ≠ 1`, with the line for `n = 0`. `sgD`, `exact46`: the
  sequence (46). `sigA_unique`, `sigS_unique` (p. 82, (71), (75)): the unique automorphism other
  than the identity that fixes a side, or a vertex.
* `PolT`, `PolO` (p. 81, (62)): `Π^τ = ⟨τ_a ∣ τ_a² = 1⟩` and its subgroup `Π_P` of index two;
  `rhoPol` (p. 81, (63), (65)): `ρ_i = τ_iτ_{i-1}`; `prod_rhoPol` (pp. 80, 81, (57), (59)) and
  `cyc_eq_one_iff` (p. 80): the `n` relations are equivalent.
* `equiv60` (p. 81, (60)): `Π_P` is presented by the `ρ_i` and the relation (59); `polOEquiv`
  (ours): it is free on `n - 1` generators.
* `PolDT` (pp. 82 to 84): `Π^{𝔻,τ}` as the semidirect product of `Π^τ` by `D_P`; the formulas (73),
  (79), (81), (82); `equivDT`: it is the group `PiDT` of (84) and (86).
* `amalg87` (p. 85, (87), (88)): `Π^{𝔻,τ} = 𝔻_n *_{𝔻₁} (ℤ/2 × ℤ/2)`.

## References

* A. Grothendieck, folder 144, pp. 77 to 85, transcriptions `transcripts/144/batch-04.fr.tex` and
  `batch-05.fr.tex`. The facsimile was read for pp. 77 and 80 to 85.
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder144

open Folder140_1Modular Folder141 DihedralGroup
open Folder140_1Extensions (dihHom dihHom_r dihHom_sr)

variable (n : ℕ)

/-! ### Page 77: the group of automorphisms of the polygon -/

/-- P. 77, (44): the incidence relation `R ⊂ S × A` of the standard polygon with `n` sides: the side
`a` joins the vertices `a` and `a + 1`. -/
@[montpellier "144, 77"]
def Inc (s a : ZMod n) : Prop := s = a ∨ s = a + 1

/-- P. 77, (45): the group `D_P` of automorphisms of the polygon, the pairs of a permutation of the
vertices and a permutation of the sides that respect the incidence. -/
@[montpellier "144, 77"]
def PolAut : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n)) where
  carrier := {g | ∀ s a, Inc n (g.1 s) (g.2 a) ↔ Inc n s a}
  one_mem' _ _ := Iff.rfl
  mul_mem' hg hh s a := (hg _ _).trans (hh s a)
  inv_mem' {g} hg s a := by
    have h := hg (g.1.symm s) (g.2.symm a)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

/-- The action of the dihedral group on the sides: `r i` is `a ↦ a + i` and `sr i` is
`a ↦ -i - a`. -/
def dihA : DihedralGroup n →* Equiv.Perm (ZMod n) where
  toFun
    | r i => Equiv.addRight i
    | sr i => Equiv.subLeft (-i)
  map_one' := Equiv.ext fun a => add_zero a
  map_mul' := by
    rintro (i | i) (j | j) <;> refine Equiv.ext fun a => ?_
    · change a + (i + j) = a + j + i
      ring
    · change -(j - i) - a = -j - a + i
      ring
    · change -(i + j) - a = -i - (a + j)
      ring
    · change a + (j - i) = -i - (-j - a)
      ring

/-- The action of the dihedral group on the vertices: `r i` is `s ↦ s + i` and `sr i` is
`s ↦ 1 - i - s`. -/
def dihS : DihedralGroup n →* Equiv.Perm (ZMod n) where
  toFun
    | r i => Equiv.addRight i
    | sr i => Equiv.subLeft (1 - i)
  map_one' := Equiv.ext fun a => add_zero a
  map_mul' := by
    rintro (i | i) (j | j) <;> refine Equiv.ext fun a => ?_
    · change a + (i + j) = a + j + i
      ring
    · change 1 - (j - i) - a = 1 - j - a + i
      ring
    · change 1 - (i + j) - a = 1 - i - (a + j)
      ring
    · change a + (j - i) = 1 - i - (1 - j - a)
      ring

variable {n}

@[simp] lemma dihA_r (i a : ZMod n) : dihA n (r i) a = a + i := rfl
@[simp] lemma dihA_sr (i a : ZMod n) : dihA n (sr i) a = -i - a := rfl
@[simp] lemma dihS_r (i a : ZMod n) : dihS n (r i) a = a + i := rfl
@[simp] lemma dihS_sr (i a : ZMod n) : dihS n (sr i) a = 1 - i - a := rfl

variable (n)

/-- The dihedral group acts on the polygon. -/
def toPolAut : DihedralGroup n →* PolAut n :=
  ((dihS n).prod (dihA n)).codRestrict (PolAut n) (by
    rintro (i | i) s a
    · change s + i = a + i ∨ s + i = a + i + 1 ↔ _
      rw [add_right_comm, add_left_inj, add_left_inj]
      rfl
    · change 1 - i - s = -i - a ∨ 1 - i - s = -i - a + 1 ↔ _
      constructor
      · rintro (h | h)
        · exact .inr (by linear_combination -h)
        · exact .inl (by linear_combination -h)
      · rintro (rfl | rfl)
        · exact .inr (by ring)
        · exact .inl (by ring))

lemma polAut_shift (h01 : (1 : ZMod n) ≠ 0) (g : PolAut n) (c : ZMod n)
    (h0 : g.val.1 0 = c) (h2 : g.val.2 0 = c) (k : ZMod n) :
    g.val.1 k = k + c ∧ g.val.2 k = k + c := by
  have hk1 : ∀ k : ZMod n, k + 1 ≠ k := fun k h => h01 (by linear_combination h)
  have hi : ∀ k, Inc n (g.val.1 k) (g.val.2 k) := fun k => (g.property _ _).2 (.inl rfl)
  have hj : ∀ k, Inc n (g.val.1 (k + 1)) (g.val.2 k) := fun k => (g.property _ _).2 (.inr rfl)
  have key : ∀ m : ℤ, g.val.1 (m : ZMod n) = m + c ∧ g.val.2 (m : ZMod n) = m + c := by
    intro m
    induction m using Int.induction_on with
    | zero => exact ⟨by rw [Int.cast_zero, h0, zero_add], by rw [Int.cast_zero, h2, zero_add]⟩
    | succ m ih =>
      obtain ⟨i1, i2⟩ := ih
      have e1 : g.val.1 (((m : ℤ) : ZMod n) + 1) = ((m : ℤ) : ZMod n) + c + 1 := by
        rcases hj ((m : ℤ) : ZMod n) with h | h
        · rw [i2, ← i1] at h
          exact absurd (g.val.1.injective h) (hk1 _)
        · rw [h, i2]
      have e2 : g.val.2 (((m : ℤ) : ZMod n) + 1) = ((m : ℤ) : ZMod n) + c + 1 := by
        rcases hi (((m : ℤ) : ZMod n) + 1) with h | h
        · rw [← h, e1]
        · rw [e1, add_left_inj, ← i2] at h
          exact absurd (g.val.2.injective h).symm (hk1 _)
      rw [Int.cast_add, Int.cast_one, e1, e2]
      constructor <;> ring
    | pred m ih =>
      obtain ⟨i1, i2⟩ := ih
      set x : ZMod n := ((-(m : ℤ) : ℤ) : ZMod n) with hx
      have hs : ((-(m : ℤ) - 1 : ℤ) : ZMod n) = x - 1 := by rw [Int.cast_sub, Int.cast_one]
      have e2 : g.val.2 (x - 1) = x - 1 + c := by
        have := hj (x - 1)
        rw [sub_add_cancel, i1] at this
        rcases this with h | h
        · rw [← i2] at h
          exact absurd (g.val.2.injective h)
            (fun e => hk1 (x - 1) (by rw [sub_add_cancel]; exact e))
        · linear_combination -h
      have e1 : g.val.1 (x - 1) = x - 1 + c := by
        rcases hi (x - 1) with h | h
        · rw [h, e2]
        · rw [e2, show x - 1 + c + 1 = x + c by ring, ← i1] at h
          exact absurd (g.val.1.injective h)
            (fun e => hk1 (x - 1) (by rw [sub_add_cancel]; exact e.symm))
      rw [hs, e1, e2]
      exact ⟨rfl, rfl⟩
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
  exact key m

lemma toPolAut_bijective (hn : n ≠ 1) : Function.Bijective (toPolAut n) := by
  have : Fact (n ≠ 1) := ⟨hn⟩
  have h01 : (1 : ZMod n) ≠ 0 := by
    intro h
    rw [← Nat.cast_one, ZMod.natCast_eq_zero_iff, Nat.dvd_one] at h
    exact hn h
  constructor
  · rw [injective_iff_map_eq_one]
    intro g hg
    have hS : dihS n g = 1 := congrArg (fun g : PolAut n => g.val.1) hg
    have hA : dihA n g = 1 := congrArg (fun g : PolAut n => g.val.2) hg
    rcases g with i | i
    · have := DFunLike.congr_fun hA 0
      rw [dihA_r, zero_add] at this
      rw [this]
      rfl
    · have h1 := DFunLike.congr_fun hA 0
      have h2 := DFunLike.congr_fun hS 0
      rw [dihA_sr] at h1
      rw [dihS_sr] at h2
      change -i - 0 = 0 at h1
      change 1 - i - 0 = 0 at h2
      exact absurd (by linear_combination h2 - h1) h01
  · intro g
    have hi : Inc n (g.val.1 0) (g.val.2 0) := (g.property _ _).2 (.inl rfl)
    have hj : Inc n (g.val.1 1) (g.val.2 0) := (g.property _ _).2 (.inr (zero_add 1).symm)
    have hne : g.val.1 1 ≠ g.val.1 0 := fun h => h01 (g.val.1.injective h)
    -- an automorphism which respects the direction of the side `0` is a rotation
    have rot : ∀ g : PolAut n, g.val.1 0 = g.val.2 0 → g.val.1 1 = g.val.2 0 + 1 →
        toPolAut n (r (g.val.2 0)) = g := fun g h1 h2 => by
      have k := polAut_shift n h01 g (g.val.2 0) h1 rfl
      exact Subtype.ext (Prod.ext (Equiv.ext fun a => (k a).1.symm)
        (Equiv.ext fun a => (k a).2.symm))
    rcases hi with hi | hi
    · rcases hj with hj | hj
      · exact absurd (hj.trans hi.symm) hne
      · exact ⟨_, rot g hi hj⟩
    · rcases hj with hj | hj
      · -- compose with the reflection which fixes the side `0`
        have h1 := rot (g * toPolAut n (sr 0))
          (by
            change g.val.1 (1 - 0 - 0) = g.val.2 (-0 - 0)
            rw [sub_zero, sub_zero, neg_zero, sub_zero, hj])
          (by
            change g.val.1 (1 - 0 - 1) = g.val.2 (-0 - 0) + 1
            rw [sub_zero, sub_self, neg_zero, sub_zero, hi])
        exact ⟨_, (map_mul _ _ (sr 0)⁻¹).trans (by rw [h1, map_inv, mul_inv_cancel_right])⟩
      · exact absurd (hj.trans hi.symm) hne

/-- P. 77: `D_P` is the dihedral group of order `2n`. The page has `n ≥ 3`; here `n ≠ 1`, and
`n = 0` is the line, with an infinite dihedral group. -/
@[montpellier "144, 77"]
def polAutEquiv (hn : n ≠ 1) : DihedralGroup n ≃* PolAut n :=
  MulEquiv.ofBijective _ (toPolAut_bijective n hn)

/-- P. 77, (46): the sign `D → {±1}`, equal to `1` on the rotations. -/
@[montpellier "144, 77"]
def sgD : DihedralGroup n →* ℤˣ where
  toFun
    | r _ => 1
    | sr _ => -1
  map_one' := rfl
  map_mul' := by rintro (i | i) (j | j) <;> rfl

/-- P. 77, (46): the sequence `1 → D⁺ → D → {±1} → 1`, where `D⁺` is the group of rotations,
generated by `ω` (or by `ω⁻¹`), is exact. -/
@[montpellier "144, 77"]
theorem exact46 : (sgD n).ker = Subgroup.zpowers (r 1) ∧
    (sgD n).ker = Subgroup.zpowers (r 1)⁻¹ ∧ Function.Surjective (sgD n) := by
  have h : (sgD n).ker = Subgroup.zpowers (r 1) := by
    ext g
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · rcases g with i | i
      · intro _
        obtain ⟨m, rfl⟩ := ZMod.intCast_surjective i
        exact ⟨m, by rw [r_one_zpow]⟩
      · intro h
        exact absurd (show (-1 : ℤˣ) = 1 from h) (by decide)
    · rintro ⟨m, rfl⟩
      rw [r_one_zpow]
      rfl
  refine ⟨h, by rw [h, Subgroup.zpowers_inv], fun e => ?_⟩
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨sr 0, rfl⟩

/-- P. 82, (71): `σ_a⁰ ∈ D_P` is the only automorphism other than the identity that fixes the side
`a`. -/
@[montpellier "144, 82"]
theorem sigA_unique (a : ZMod n) (g : DihedralGroup n) :
    (g ≠ 1 ∧ dihA n g a = a) ↔ g = sr (-(2 * a)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases g with i | i
    · rw [dihA_r, add_eq_left] at h2
      rw [h2] at h1
      exact absurd rfl h1
    · rw [dihA_sr] at h2
      exact congrArg sr (by linear_combination -h2)
  · rintro rfl
    refine ⟨fun h => (by cases h), ?_⟩
    rw [dihA_sr]
    ring

/-- P. 82, (75): `σ_s⁰ ∈ D_P` is the only automorphism other than the identity that fixes the vertex
`s`. -/
@[montpellier "144, 82"]
theorem sigS_unique (s : ZMod n) (g : DihedralGroup n) :
    (g ≠ 1 ∧ dihS n g s = s) ↔ g = sr (1 - 2 * s) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases g with i | i
    · rw [dihS_r, add_eq_left] at h2
      rw [h2] at h1
      exact absurd rfl h1
    · rw [dihS_sr] at h2
      exact congrArg sr (by linear_combination -h2)
  · rintro rfl
    refine ⟨fun h => (by cases h), ?_⟩
    rw [dihS_sr]
    ring

/-! ### Pages 80 and 81: `Π^τ` and `Π_P` -/

/-- P. 81, (62), (62 bis): `Π^τ = ⟨τ_a, a ∈ A ∣ τ_a² = 1⟩`. -/
@[montpellier "144, 81"]
abbrev PolT : Type := PresentedGroup (Set.range fun a : ZMod n => FreeGroup.of a ^ 2)

variable {n}

/-- P. 81, (61): the generator `τ_a`. -/
@[montpellier "144, 81"]
def tauP (a : ZMod n) : PolT n := PresentedGroup.of a

lemma tauP_sq (a : ZMod n) : tauP a * tauP a = 1 := by
  rw [← sq]
  exact PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure ⟨a, rfl⟩)

lemma tauP_inv (a : ZMod n) : (tauP a)⁻¹ = tauP a := inv_eq_of_mul_eq_one_left (tauP_sq a)

/-- The homomorphism from `Π^τ` given by involutions. -/
def liftP {G : Type*} [Group G] (f : ZMod n → G) (h : ∀ i, f i ^ 2 = 1) : PolT n →* G :=
  PresentedGroup.toGroup (f := f) (by
    rintro _ ⟨i, rfl⟩
    simpa using h i)

@[simp] lemma liftP_tauP {G : Type*} [Group G] (f : ZMod n → G) (h : ∀ i, f i ^ 2 = 1)
    (i : ZMod n) : liftP f h (tauP i) = f i := PresentedGroup.toGroup.of ..

lemma polT_hom_ext {G : Type*} [Group G] {f g : PolT n →* G}
    (h : ∀ i, f (tauP i) = g (tauP i)) : f = g := PresentedGroup.ext h

variable (n)

/-- The homomorphism `Π^τ → {1, τ}`. -/
def parP : PolT n →* Multiplicative (ZMod 2) := liftP (fun _ => .ofAdd 1) (fun _ => by decide)

/-- P. 80, (54): `Π_P ⊂ Π^τ`, of index two. -/
@[montpellier "144, 80"]
abbrev PolO : Subgroup (PolT n) := (parP n).ker

variable {n}

lemma parP_tauP (a : ZMod n) : parP n (tauP a) = .ofAdd 1 := liftP_tauP ..

/-- P. 81, (63), (65): `ρ_i = τ_iτ_{i-1}`, `i` and `i - 1` being the two sides which contain the
vertex `i`. -/
@[montpellier "144, 81"]
def rhoPol (i : ZMod n) : PolO n :=
  ⟨tauP i * tauP (i - 1), by rw [MonoidHom.mem_ker, map_mul, parP_tauP, parP_tauP]; decide⟩

/-- The product `ρ_{s+k-1} ⋯ ρ_{s+1}ρ_s` of `k` factors. -/
def cyc {G : Type*} [Group G] (ρ : ZMod n → G) (s : ZMod n) : ℕ → G
  | 0 => 1
  | k + 1 => ρ (s + k) * cyc ρ s k

lemma cyc_succ' {G : Type*} [Group G] (ρ : ZMod n → G) (s : ZMod n) (k : ℕ) :
    cyc ρ s (k + 1) = cyc ρ (s + 1) k * ρ s := by
  induction k with
  | zero => simp [cyc]
  | succ k ih =>
    rw [cyc, ih, cyc, mul_assoc, Nat.cast_succ, add_assoc, add_comm (1 : ZMod n)]

lemma map_cyc {G H : Type*} [Group G] [Group H] (f : G →* H) (ρ : ZMod n → G) (s : ZMod n)
    (k : ℕ) : f (cyc ρ s k) = cyc (fun i => f (ρ i)) s k := by
  induction k with
  | zero => exact map_one f
  | succ k ih => rw [cyc, map_mul, ih, cyc]

lemma cyc_conj {G : Type*} [Group G] (ρ : ZMod n → G) (s : ZMod n) :
    cyc ρ (s + 1) n = ρ s * cyc ρ s n * (ρ s)⁻¹ := by
  have h1 := cyc_succ' ρ s n
  rw [cyc, ZMod.natCast_self, add_zero] at h1
  rw [h1, mul_inv_cancel_right]

/-- P. 80: the relations (57), `ρ_{ωⁿ⁻¹s} ⋯ ρ_{ωs}ρ_s = 1`, for the `n` vertices `s`, are equivalent
to each other, in any group. -/
@[montpellier "144, 80"]
theorem cyc_eq_one_iff {G : Type*} [Group G] (ρ : ZMod n → G) (s t : ZMod n) :
    cyc ρ s n = 1 ↔ cyc ρ t n = 1 := by
  have h1 : ∀ s, cyc ρ (s + 1) n = 1 ↔ cyc ρ s n = 1 := fun s => by
    rw [cyc_conj, conj_eq_one_iff]
  have h2 : ∀ (m : ℤ) (s : ZMod n), cyc ρ (s + m) n = 1 ↔ cyc ρ s n = 1 := by
    intro m
    induction m using Int.induction_on with
    | zero => intro s; rw [Int.cast_zero, add_zero]
    | succ m ih => intro s; rw [Int.cast_add, Int.cast_one, ← add_assoc, h1, ih]
    | pred m ih =>
      intro s
      rw [← h1, Int.cast_sub, Int.cast_one, add_assoc, sub_add_cancel, ih]
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (t - s)
  rw [← h2 m s, hm, add_sub_cancel]

lemma cyc_rhoPol (s : ZMod n) (k : ℕ) :
    (cyc rhoPol s k : PolO n).val = tauP (s + (k : ZMod n) - 1) * tauP (s - 1) := by
  induction k with
  | zero => rw [Nat.cast_zero, add_zero, tauP_sq]; rfl
  | succ k ih =>
    rw [cyc, Subgroup.coe_mul, ih]
    change tauP (s + (k : ZMod n)) * tauP (s + (k : ZMod n) - 1) * _ = _
    rw [mul_assoc, ← mul_assoc (tauP (s + (k : ZMod n) - 1)), tauP_sq, one_mul, Nat.cast_succ,
      ← add_assoc, add_sub_cancel_right]

/-- Pp. 80 and 81, (57) and (59): `ρ_{n-1} ⋯ ρ₁ρ₀ = 1`, and the same from any vertex `s`; it is a
consequence of the relations `τ_i² = 1`. -/
@[montpellier "144, 80", montpellier "144, 81"]
theorem prod_rhoPol (s : ZMod n) : cyc rhoPol s n = (1 : PolO n) := by
  refine Subtype.ext ((cyc_rhoPol s n).trans ?_)
  rw [ZMod.natCast_self, add_zero, tauP_sq]
  rfl

/-! ### Page 81, (60): the presentation of `Π_P` -/

section Presentation

variable (m : ℕ)

/-- The elements `1, x₁, …, x_m` of the free group on `x₁, …, x_m`. -/
def frE : ZMod (m + 1) → FreeGroup (Fin m) := Fin.cases 1 FreeGroup.of

/-- The elements of `ℤ/(m + 1)` other than `0`. -/
def sc (i : Fin m) : ZMod (m + 1) := Fin.succ i

lemma zcases {P : ZMod (m + 1) → Prop} (h0 : P 0) (h : ∀ i, P (sc m i)) (a : ZMod (m + 1)) : P a :=
  Fin.cases (motive := P) h0 h a

lemma sc_eq (i : Fin m) : sc m i = 1 + ((i : ℕ) : ZMod (m + 1)) := by
  refine (Fin.cast_val_eq_self (Fin.succ i)).symm.trans ?_
  change ((i + 1 : ℕ) : ZMod (m + 1)) = _
  rw [Nat.cast_succ]
  exact add_comm _ _

lemma frE_zero : frE m 0 = 1 := rfl

lemma frE_sc (i : Fin m) : frE m (sc m i) = .of i := rfl

/-- `τ_aτ₀`, an element of `Π_P`. -/
def uPol (a : ZMod (m + 1)) : PolO (m + 1) :=
  ⟨tauP a * tauP 0, by rw [MonoidHom.mem_ker, map_mul, parP_tauP, parP_tauP]; decide⟩

/-- The homomorphism from the free group to `Π_P`, onto the `τ_aτ₀`, `a ≠ 0`. -/
def freeP : FreeGroup (Fin m) →* PolO (m + 1) := FreeGroup.lift fun i => uPol m (sc m i)

variable {m}

lemma uPol_zero : uPol m 0 = 1 := Subtype.ext (tauP_sq 0)

lemma freeP_frE (a : ZMod (m + 1)) : freeP m (frE m a) = uPol m a := by
  induction a using zcases with
  | h0 => exact (map_one _).trans uPol_zero.symm
  | h i => exact FreeGroup.lift_apply_of

variable (m)

/-- The automorphism which inverts the generators of the free group. -/
def invF : FreeGroup (Fin m) →* FreeGroup (Fin m) := FreeGroup.lift fun b => (.of b)⁻¹

lemma invF_invF : (invF m).comp (invF m) = MonoidHom.id _ :=
  FreeGroup.ext_hom _ _ fun b => by simp [invF]

variable {m}

lemma invF_frE (a : ZMod (m + 1)) : invF m (frE m a) = (frE m a)⁻¹ := by
  induction a using zcases with
  | h0 => exact (map_one _).trans inv_one.symm
  | h i => exact FreeGroup.lift_apply_of

lemma tau_mul_freeP (g : FreeGroup (Fin m)) :
    tauP 0 * (freeP m g).val = (freeP m (invF m g)).val * tauP 0 := by
  have h : (MulAut.conj (tauP (0 : ZMod (m + 1)))).toMonoidHom.comp
      ((PolO (m + 1)).subtype.comp (freeP m)) =
      ((PolO (m + 1)).subtype.comp (freeP m)).comp (invF m) := FreeGroup.ext_hom _ _ fun b => by
    change tauP 0 * (freeP m (.of b)).val * (tauP 0)⁻¹ = (freeP m (invF m (.of b))).val
    rw [invF, FreeGroup.lift_apply_of, map_inv, freeP, FreeGroup.lift_apply_of,
      InvMemClass.coe_inv]
    change tauP 0 * (tauP _ * tauP 0) * _ = (tauP _ * tauP 0)⁻¹
    rw [mul_inv_rev, mul_assoc, mul_inv_cancel_right, tauP_inv, tauP_inv]
  exact mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun h g)

/-- Every element of `Π^τ` is in the image of the free group, up to the factor `τ₀`. -/
lemma exists_freeP (x : PolT (m + 1)) :
    ∃ g, x = (freeP m g).val ∨ x = (freeP m g).val * tauP 0 := by
  let P : PolT (m + 1) → Prop := fun x => ∃ g, x = (freeP m g).val ∨ x = (freeP m g).val * tauP 0
  have hs : ∀ i x, P x → P (tauP i * x) := by
    intro i x hx
    have e : tauP i = (freeP m (frE m i)).val * tauP 0 := by
      rw [freeP_frE]
      change _ = tauP i * tauP 0 * tauP 0
      rw [mul_assoc, tauP_sq, mul_one]
    rcases hx with ⟨y, rfl | rfl⟩
    · exact ⟨frE m i * invF m y, .inr (by
        rw [e, mul_assoc, tau_mul_freeP, ← mul_assoc, map_mul, Subgroup.coe_mul])⟩
    · exact ⟨frE m i * invF m y, .inl (by
        rw [e, mul_assoc, ← mul_assoc (tauP 0), tau_mul_freeP, mul_assoc _ (tauP 0), tauP_sq,
          mul_one, map_mul, Subgroup.coe_mul])⟩
  have hx : x ∈ Subgroup.closure (Set.range (tauP (n := m + 1))) := by
    rw [show Set.range (tauP (n := m + 1)) = Set.range PresentedGroup.of from rfl,
      PresentedGroup.closure_range_of]
    trivial
  change P x
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨1, .inl (by rw [map_one, Subgroup.coe_one])⟩
  | mul_left g hg z _ ih =>
    obtain ⟨i, rfl⟩ := hg
    exact hs i _ ih
  | inv_mul_cancel g hg z _ ih =>
    obtain ⟨i, rfl⟩ := hg
    rw [tauP_inv]
    exact hs i _ ih

lemma freeP_surjective : Function.Surjective (freeP m) := by
  rintro ⟨x, hx⟩
  obtain ⟨g, rfl | rfl⟩ := exists_freeP x
  · exact ⟨g, rfl⟩
  · exfalso
    rw [MonoidHom.mem_ker, map_mul, (freeP m g).property, one_mul, parP_tauP] at hx
    exact absurd hx (by decide)

variable (m)

/-- `ℤ/2` acting on the free group by the inversion of the generators. -/
def invActF : Multiplicative (ZMod 2) →* MulAut (FreeGroup (Fin m)) :=
  zmodHom 2 (MonoidHom.toMulEquiv (invF m) (invF m) (invF_invF m) (invF_invF m))
    (MulEquiv.ext fun z => DFunLike.congr_fun (invF_invF m) z)

/-- The involution of the semidirect product of the free group by `ℤ/2`. -/
def sP : FreeGroup (Fin m) ⋊[invActF m] Multiplicative (ZMod 2) :=
  SemidirectProduct.inr (.ofAdd 1)

variable {m}

lemma sP_sq : sP m * sP m = 1 := by
  rw [sP, ← map_mul, show (.ofAdd 1 * .ofAdd 1 : Multiplicative (ZMod 2)) = 1 by decide, map_one]

lemma sP_mul (z : FreeGroup (Fin m)) :
    sP m * SemidirectProduct.inl z = SemidirectProduct.inl (invF m z) * sP m := by
  have h : (SemidirectProduct.inl (invF m z) :
      FreeGroup (Fin m) ⋊[invActF m] Multiplicative (ZMod 2)) =
      sP m * SemidirectProduct.inl z * (sP m)⁻¹ := by
    have h := SemidirectProduct.inl_aut (φ := invActF m) (.ofAdd 1) z
    rw [map_inv, invActF, zmodHom_ofAdd_one] at h
    exact h
  rw [h, inv_mul_cancel_right]

variable (m)

/-- The homomorphism from `Π^τ` to the semidirect product, `τ_a ↦ x_as` with `x₀ = 1`. -/
def toSemiP : PolT (m + 1) →* FreeGroup (Fin m) ⋊[invActF m] Multiplicative (ZMod 2) :=
  liftP (fun a => SemidirectProduct.inl (frE m a) * sP m) fun a => by
    rw [sq, mul_assoc, ← mul_assoc (sP m), sP_mul, invF_frE, mul_assoc, sP_sq, mul_one,
      ← map_mul, mul_inv_cancel, map_one]

variable {m}

lemma toSemiP_freeP (g : FreeGroup (Fin m)) :
    toSemiP m (freeP m g).val = SemidirectProduct.inl g := by
  have h : ((toSemiP m).comp (PolO (m + 1)).subtype).comp (freeP m) = SemidirectProduct.inl :=
    FreeGroup.ext_hom _ _ fun b => by
      change toSemiP m (freeP m (.of b)).val = _
      rw [freeP, FreeGroup.lift_apply_of]
      change toSemiP m (tauP (sc m b) * tauP 0) = _
      rw [map_mul, toSemiP, liftP_tauP, liftP_tauP, frE_sc, frE_zero, map_one, one_mul,
        mul_assoc, sP_sq, mul_one]
  exact DFunLike.congr_fun h g

variable (m)

/-- `Π_P` is free on the `n - 1` elements `τ_aτ₀`, `a ≠ 0`, where `n = m + 1`. -/
def polOEquiv : FreeGroup (Fin m) ≃* PolO (m + 1) :=
  MulEquiv.ofBijective (freeP m) ⟨fun a b h => SemidirectProduct.inl_injective
    ((toSemiP_freeP a).symm.trans
      ((congrArg (fun g : PolO (m + 1) => toSemiP m g.val) h).trans (toSemiP_freeP b))),
    freeP_surjective⟩

lemma polOEquiv_frE (a : ZMod (m + 1)) : (polOEquiv m).symm (uPol m a) = frE m a := by
  rw [MulEquiv.symm_apply_eq]
  exact (freeP_frE a).symm

/-- P. 81, (60): the group `{ρ₀, …, ρ_{n-1} ∣ ρ_{n-1} ⋯ ρ₁ρ₀ = 1}`. -/
@[montpellier "144, 81"]
abbrev Pres60 (n : ℕ) : Type := PresentedGroup {cyc (fun i : ZMod n => FreeGroup.of i) 0 n}

/-- The generators of `Pres60`. -/
def g60 {n : ℕ} (i : ZMod n) : Pres60 n := PresentedGroup.of i

lemma cyc_g60 (n : ℕ) : cyc (g60 (n := n)) 0 n = 1 :=
  (map_cyc (PresentedGroup.mk _) (fun i : ZMod n => FreeGroup.of i) 0 n).symm.trans
    (PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure rfl))

/-- The homomorphism from the free group on `x₁, …, x_m` to `Pres60`, `x_a ↦ ρ_a ⋯ ρ₁`. -/
def from60 : FreeGroup (Fin m) →* Pres60 (m + 1) :=
  FreeGroup.lift fun i => cyc g60 1 (i + 1)

lemma from60_frE (a : ZMod (m + 1)) : from60 m (frE m a) = cyc g60 1 (ZMod.val a) := by
  induction a using zcases with
  | h0 => exact map_one _
  | h i => exact FreeGroup.lift_apply_of

lemma from60_step (j : ZMod (m + 1)) :
    from60 m (frE m j) * (from60 m (frE m (j - 1)))⁻¹ = g60 j := by
  rw [mul_inv_eq_iff_eq_mul, from60_frE, from60_frE]
  induction j using zcases with
  | h0 =>
    have h1 := cyc_g60 (m + 1)
    rw [cyc_succ', zero_add] at h1
    rw [zero_sub, ZMod.val_neg_one m, ZMod.val_zero, mul_eq_one_comm.1 h1]
    rfl
  | h i =>
    have h2 : (i : ℕ) < m + 1 := i.isLt.trans (Nat.lt_succ_self m)
    have h3 : ZMod.val (sc m i) = i + 1 := rfl
    rw [h3, sc_eq, add_sub_cancel_left, ZMod.val_cast_of_lt h2, cyc]

lemma rel60 : ∀ x ∈ ({cyc (fun i : ZMod (m + 1) => FreeGroup.of i) 0 (m + 1)} : Set _),
    FreeGroup.lift (rhoPol (n := m + 1)) x = 1 := by
  rintro _ rfl
  rw [map_cyc]
  simp only [FreeGroup.lift_apply_of]
  exact prod_rhoPol 0

/-- P. 81, (60): `Π_P ≃ {ρ₀, …, ρ_{n-1} ∣ ρ_{n-1} ⋯ ρ₁ρ₀ = 1}`, for `n = m + 1`. -/
@[montpellier "144, 81"]
def equiv60 : Pres60 (m + 1) ≃* PolO (m + 1) :=
  let A : Pres60 (m + 1) →* PolO (m + 1) := PresentedGroup.toGroup (rel60 m)
  have hA : ∀ i, A (g60 i) = rhoPol i := fun i => PresentedGroup.toGroup.of (rel60 m)
  MonoidHom.toMulEquiv A ((from60 m).comp (polOEquiv m).symm.toMonoidHom)
    (PresentedGroup.ext fun i => by
      change from60 m ((polOEquiv m).symm (A (g60 i))) = g60 i
      have h : rhoPol i = uPol m i * (uPol m (i - 1))⁻¹ := Subtype.ext (by
        change _ = tauP i * tauP 0 * (tauP (i - 1) * tauP 0)⁻¹
        rw [mul_inv_rev, tauP_inv, tauP_inv, mul_assoc, ← mul_assoc (tauP 0), tauP_sq, one_mul]
        rfl)
      rw [hA, h, map_mul, map_inv, polOEquiv_frE, polOEquiv_frE, map_mul, map_inv, from60_step])
    (by
      refine MonoidHom.ext fun x => ?_
      obtain ⟨g, rfl⟩ := (polOEquiv m).surjective x
      change A (from60 m ((polOEquiv m).symm (polOEquiv m g))) = polOEquiv m g
      rw [MulEquiv.symm_apply_apply]
      have h : A.comp (from60 m) = freeP m := FreeGroup.ext_hom _ _ fun b => by
        rw [MonoidHom.comp_apply, from60, FreeGroup.lift_apply_of, map_cyc, freeP,
          FreeGroup.lift_apply_of]
        simp only [hA]
        refine Subtype.ext ((cyc_rhoPol 1 _).trans ?_)
        rw [sub_self, add_sub_cancel_left]
        exact congrArg (fun k => tauP k * tauP 0)
          (Fin.cast_val_eq_self (Fin.succ b))
      exact DFunLike.congr_fun h g)

/-- The isomorphism (60) sends `ρ_i` to `τ_iτ_{i-1}`. -/
theorem equiv60_apply (i : ZMod (m + 1)) : equiv60 m (g60 i) = rhoPol i :=
  PresentedGroup.toGroup.of (rel60 m)

end Presentation

/-! ### Pages 82 to 84: `Π^{𝔻,τ}` -/

variable (n)

/-- The endomorphism of `Π^τ` given by a map of the set of sides, `τ_a ↦ τ_{g(a)}`. -/
def endP (g : ZMod n → ZMod n) : PolT n →* PolT n :=
  liftP (fun a => tauP (g a)) fun _ => (sq _).trans (tauP_sq _)

variable {n}

@[simp] lemma endP_tauP (g : ZMod n → ZMod n) (a : ZMod n) : endP n g (tauP a) = tauP (g a) :=
  liftP_tauP ..

variable (n)

/-- P. 82: `D_P` acts on `Π^τ` by `τ_a ↦ τ_{g(a)}`, as it does on the arcs `λ_a`. -/
def actP : DihedralGroup n →* MulAut (PolT n) where
  toFun g := MonoidHom.toMulEquiv (endP n (dihA n g)) (endP n (dihA n g⁻¹))
    (polT_hom_ext fun a => by
      rw [MonoidHom.comp_apply, endP_tauP, endP_tauP, ← Equiv.Perm.mul_apply, ← map_mul,
        inv_mul_cancel, map_one]
      rfl)
    (polT_hom_ext fun a => by
      rw [MonoidHom.comp_apply, endP_tauP, endP_tauP, ← Equiv.Perm.mul_apply, ← map_mul,
        mul_inv_cancel, map_one]
      rfl)
  map_one' := MulEquiv.ext fun x => by
    have h : endP n (dihA n 1) = MonoidHom.id _ := polT_hom_ext fun a => by
      rw [endP_tauP, map_one]
      rfl
    exact DFunLike.congr_fun h x
  map_mul' g h := MulEquiv.ext fun x => by
    have h : endP n (dihA n (g * h)) = (endP n (dihA n g)).comp (endP n (dihA n h)) :=
      polT_hom_ext fun a => by
        rw [MonoidHom.comp_apply, endP_tauP, endP_tauP, endP_tauP, map_mul,
          Equiv.Perm.mul_apply]
    exact DFunLike.congr_fun h x

/-- P. 80, (54), and p. 82, (67): `Π^{𝔻,τ}`, the semidirect product of `Π^τ` by `D_P`, which the
page embeds in it by `g ↦ g̃`. -/
@[montpellier "144, 80", montpellier "144, 82"]
abbrev PolDT : Type := PolT n ⋊[actP n] DihedralGroup n

variable {n}

/-- The element `τ_a` of `Π^{𝔻,τ}`. -/
def tauD (a : ZMod n) : PolDT n := SemidirectProduct.inl (tauP a)

/-- P. 82, (67): the element `g̃` of `Π^{𝔻,τ}`. -/
@[montpellier "144, 82"]
def lft : DihedralGroup n →* PolDT n := SemidirectProduct.inr

/-- P. 82, (69): `ρ = ω̃`. -/
@[montpellier "144, 82"]
def rhoPD : PolDT n := lft (r 1)

/-- P. 82, (70): `σ̃_a`, the image of the automorphism `σ_a⁰` that fixes the side `a`. -/
@[montpellier "144, 82"]
def sigtP (a : ZMod n) : PolDT n := lft (sr (-(2 * a)))

/-- P. 82, (72): `σ_a = σ̃_aτ_a`. -/
@[montpellier "144, 82"]
def sigP (a : ZMod n) : PolDT n := sigtP a * tauD a

/-- P. 82, (74): `ε_s = σ_aρ`, where `a = a(s, ω)` is here the side `s`. -/
@[montpellier "144, 82"]
def epsP (s : ZMod n) : PolDT n := sigP s * rhoPD

/-- The element `ρ_s` of `Π_P`, in `Π^{𝔻,τ}`. -/
def rhoS (s : ZMod n) : PolDT n := SemidirectProduct.inl (rhoPol s).val

/-- Conjugation by `g̃` permutes the `τ_a`: the first line of (73), for every `g`. -/
theorem lft_tauD (g : DihedralGroup n) (a : ZMod n) :
    lft g * tauD a * (lft g)⁻¹ = tauD (dihA n g a) := by
  have h := SemidirectProduct.inl_aut (φ := actP n) g (tauP a)
  rw [map_inv] at h
  exact h.symm.trans (congrArg _ (endP_tauP ..))

lemma tauD_sq (a : ZMod n) : tauD a * tauD a = 1 := by
  rw [tauD, ← map_mul, tauP_sq, map_one]

lemma tauD_inv (a : ZMod n) : (tauD a)⁻¹ = tauD a := inv_eq_of_mul_eq_one_left (tauD_sq a)

lemma sigtP_sq (a : ZMod n) : sigtP a * sigtP a = 1 := by
  rw [sigtP, ← map_mul, sr_mul_self, map_one]

lemma sigtP_inv (a : ZMod n) : (sigtP a)⁻¹ = sigtP a := inv_eq_of_mul_eq_one_left (sigtP_sq a)

lemma lft_sigtP (g : DihedralGroup n) (a : ZMod n) :
    lft g * sigtP a * (lft g)⁻¹ = sigtP (dihA n g a) := by
  rw [sigtP, ← map_inv, ← map_mul, ← map_mul]
  refine congrArg lft ?_
  rcases g with i | i
  · change r i * sr _ * r (-i) = _
    rw [r_mul_sr, sr_mul_r, dihA_r]
    exact congrArg sr (by ring)
  · change sr i * sr _ * sr i = _
    rw [sr_mul_sr, r_mul_sr, dihA_sr]
    exact congrArg sr (by ring)

/-- P. 82, (69), (70), (72): `ρⁿ = 1`, `σ̃_a² = 1`, `σ̃_aτ_a = τ_aσ̃_a`, `σ_a² = 1`; and `σ_a ≠ 1`,
so that `σ_a` is of order two. -/
@[montpellier "144, 82"]
theorem page82_72 (a : ZMod n) : rhoPD (n := n) ^ n = 1 ∧ sigtP a ^ 2 = 1 ∧
    sigtP a * tauD a = tauD a * sigtP a ∧ sigP a ^ 2 = 1 ∧ sigP a ≠ 1 := by
  have h : sigtP a * tauD a = tauD a * sigtP a := by
    rw [← mul_inv_eq_iff_eq_mul]
    refine (lft_tauD _ a).trans (congrArg tauD ?_)
    rw [dihA_sr]
    ring
  refine ⟨?_, (sq _).trans (sigtP_sq a), h, ?_, fun h1 => ?_⟩
  · rw [rhoPD, ← map_pow, r_one_pow_n, map_one]
  · rw [sq, sigP]
    nth_rewrite 1 [h]
    rw [mul_assoc, ← mul_assoc (sigtP a), sigtP_sq, one_mul, tauD_sq]
  · have h2 := congrArg (SemidirectProduct.rightHom (φ := actP n)) h1
    rw [sigP, map_mul, map_one] at h2
    exact absurd h2 (fun h => by cases h)

/-- P. 82, (73): `ρ(τ_a) = τ_{ρ(a)}`, `ρ(σ̃_a) = σ̃_{ρ(a)}`, `ρ(σ_a) = σ_{ρ(a)}`, where
`ρ(a) = a + 1` is the side which follows `a`. -/
@[montpellier "144, 82"]
theorem page82_73 (a : ZMod n) : rhoPD * tauD a * rhoPD⁻¹ = tauD (a + 1) ∧
    rhoPD * sigtP a * rhoPD⁻¹ = sigtP (a + 1) ∧ rhoPD * sigP a * rhoPD⁻¹ = sigP (a + 1) := by
  refine ⟨lft_tauD _ a, lft_sigtP _ a, ?_⟩
  rw [sigP, ← conj_mul]
  exact congrArg₂ _ (lft_sigtP _ a) (lft_tauD _ a)

/-- P. 82, (74) and the note in the margin: the image of `ε_s` in `D_P` is `σ_s⁰`, the automorphism
that fixes the vertex `s`, and `ε_s⁻¹ = ρ⁻¹σ_a`. -/
@[montpellier "144, 82"]
theorem page82_74 (s : ZMod n) :
    SemidirectProduct.rightHom (epsP s) = sr (1 - 2 * s) ∧ (epsP s)⁻¹ = rhoPD⁻¹ * sigP s := by
  constructor
  · change sr (-(2 * s)) * 1 * r 1 = _
    rw [mul_one, sr_mul_r]
    exact congrArg sr (by ring)
  · rw [epsP, mul_inv_rev, inv_eq_of_mul_eq_one_left ((sq _).symm.trans (page82_72 s).2.2.2.1)]

lemma rhoS_eq (s : ZMod n) : rhoS s = tauD s * tauD (s - 1) := map_mul _ _ _

/-- P. 83, (76): `ρ_s = ε_s² = σ_aρσ_aρ`; the note in the margin gives the cases `s = 0` and
`s = 1`, `ρ₁ = ρ(ρ₀) = ρσ_{a₀}ρσ_{a₀}`. -/
@[montpellier "144, 83"]
theorem page83_76 (s : ZMod n) : rhoS s = epsP s ^ 2 ∧
    epsP s ^ 2 = sigP s * rhoPD * sigP s * rhoPD ∧
    rhoS (1 : ZMod n) = rhoPD * rhoS 0 * rhoPD⁻¹ ∧
    rhoS (1 : ZMod n) = rhoPD * sigP 0 * rhoPD * sigP 0 := by
  have h1 : ∀ s : ZMod n, epsP s ^ 2 = sigP s * rhoPD * sigP s * rhoPD := fun s => by
    rw [sq, epsP, ← mul_assoc]
  have h2 : ∀ s : ZMod n, rhoS s = epsP s ^ 2 := fun s => by
    have k := page82_72 s
    have h3 : sigP s = tauD s * sigtP s := k.2.2.1
    have h4 : sigtP s * rhoPD * sigtP s = (rhoPD : PolDT n)⁻¹ := by
      rw [sigtP, rhoPD, ← map_mul, ← map_mul, ← map_inv, sr_mul_r, sr_mul_sr]
      exact congrArg (fun i => lft (r i)) (by ring)
    have h5 : (rhoPD : PolDT n)⁻¹ * tauD s * rhoPD = tauD (s - 1) := by
      have h := (page82_73 (s - 1)).1
      rw [sub_add_cancel] at h
      rw [← h]
      group
    rw [h1, rhoS_eq, ← h5, ← h4]
    nth_rewrite 1 [h3]
    rw [sigP]
    simp only [mul_assoc]
  have h3 : rhoS (1 : ZMod n) = rhoPD * rhoS 0 * rhoPD⁻¹ := by
    rw [rhoS_eq, rhoS_eq, ← conj_mul, (page82_73 _).1, (page82_73 _).1, zero_add, sub_self,
      sub_add_cancel]
  refine ⟨h2 s, h1 s, h3, ?_⟩
  rw [h3, h2, h1]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- P. 83, (79) and (81), p. 84, (82): conjugation by `g̃` sends `ε_s` to `ε_{g(s)}` and `ρ_s` to
`ρ_{g(s)}` if `g` respects the orientation, and to their inverses if not. -/
@[montpellier "144, 83", montpellier "144, 84"]
theorem page83_81 (g : DihedralGroup n) (s : ZMod n) :
    lft g * epsP s * (lft g)⁻¹ = epsP (dihS n g s) ^ (sgD n g : ℤ) ∧
    lft g * rhoS s * (lft g)⁻¹ = rhoS (dihS n g s) ^ (sgD n g : ℤ) := by
  have h1 : lft g * epsP s * (lft g)⁻¹ = epsP (dihS n g s) ^ (sgD n g : ℤ) := by
    have h2 : lft g * sigP s * (lft g)⁻¹ = sigP (dihA n g s) := by
      rw [sigP, ← conj_mul, lft_sigtP, lft_tauD, ← sigP]
    rw [epsP, ← conj_mul, h2]
    rcases g with i | i
    · have h3 : lft (r i) * rhoPD * (lft (r i))⁻¹ = (rhoPD : PolDT n) := by
        rw [rhoPD, ← map_mul, ← map_inv, ← map_mul, r_mul_r, inv_r, r_mul_r]
        exact congrArg (fun i => lft (r i)) (by ring)
      rw [h3]
      exact (zpow_one _).symm
    · have h3 : lft (sr i) * rhoPD * (lft (sr i))⁻¹ = (rhoPD : PolDT n)⁻¹ := by
        rw [rhoPD, ← map_mul, ← map_inv, ← map_mul, ← map_inv, sr_mul_r, inv_sr, sr_mul_sr]
        exact congrArg (fun i => lft (r i)) (by ring)
      rw [h3, dihA_sr, dihS_sr]
      refine Eq.trans ?_ (zpow_neg_one _).symm
      have h4 := (page82_73 (-i - s)).2.2
      rw [(page82_74 _).2, show 1 - i - s = -i - s + 1 by ring, ← h4]
      group
  refine ⟨h1, ?_⟩
  rw [(page83_76 s).1, (page83_76 (dihS n g s)).1, ← conj_pow, h1, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, mul_comm]

variable (n)

/-- The images of the `τ_a` in the group `PiDT`: the conjugates of `σ̃σ` by the powers of `ρ`. -/
def dihPiDT : DihedralGroup n →* PiDT n :=
  dihHom n (rhoD n) (sigDt n) (piDT_relations n).1 (piDT_relations n).2.2.1
    (piDT_relations n).2.2.2.2

lemma dihPiDT_apply : dihPiDT n (r 1) = rhoD n ∧ dihPiDT n (sr 0) = sigDt n :=
  ⟨dihHom_r n _ _ (piDT_relations n).1 (piDT_relations n).2.2.1 (piDT_relations n).2.2.2.2,
    dihHom_sr n _ _ (piDT_relations n).1 (piDT_relations n).2.2.1 (piDT_relations n).2.2.2.2⟩

/-- The image of `τ_a` in `PiDT`. -/
def tauPi (a : ZMod n) : PiDT n :=
  dihPiDT n (r a) * (sigDt n * sigD n) * (dihPiDT n (r a))⁻¹

lemma tauPi_sq (a : ZMod n) : tauPi n a ^ 2 = 1 := by
  have h := piDT_relations n
  rw [tauPi, conj_pow, (page84_tau h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1, mul_one, mul_inv_cancel]

lemma tauPi_zero : tauPi n 0 = sigDt n * sigD n := by
  rw [tauPi, show (r 0 : DihedralGroup n) = 1 from rfl, map_one, one_mul, inv_one, mul_one]

lemma conj_tauPi (g : DihedralGroup n) (a : ZMod n) :
    dihPiDT n g * tauPi n a * (dihPiDT n g)⁻¹ = tauPi n (dihA n g a) := by
  have h := piDT_relations n
  have e : ∀ x y z : PiDT n, x * (y * z * y⁻¹) * x⁻¹ = x * y * z * (x * y)⁻¹ := fun x y z => by
    group
  rcases g with i | i
  · rw [tauPi, e, ← map_mul, r_mul_r, dihA_r, add_comm i]
    rfl
  · have h1 : sr i * r a = r (-i - a) * (sr 0 : DihedralGroup n) := by
      rw [sr_mul_r, r_mul_sr]
      exact congrArg sr (by ring)
    have h2 : sigDt n * (sigDt n * sigD n) * (sigDt n)⁻¹ = sigDt n * sigD n := by
      nth_rewrite 2 [← h.2.2.2.1]
      group
    rw [tauPi, e, ← map_mul, h1, map_mul, (dihPiDT_apply n).2, ← e, h2, dihA_sr]
    rfl

/-- P. 84, (84), (86): `Π^{𝔻,τ}`, as the semidirect product of `Π^τ` by `D_P`, is the group `PiDT`,
the semidirect product of `ℤ/n * ℤ/2` by `{1, σ̃}`; `σ̃` is `σ̃_{a₀}`. -/
@[montpellier "144, 84"]
def equivDT : PolDT n ≃* PiDT n :=
  let f : PolDT n →* PiDT n := SemidirectProduct.lift (liftP (tauPi n) (tauPi_sq n)) (dihPiDT n)
    fun g => polT_hom_ext fun a => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, liftP_tauP]
      exact (congrArg _ (endP_tauP _ a)).trans ((liftP_tauP ..).trans (conj_tauPi n g a).symm)
  have hf1 : ∀ a, f (tauD a) = tauPi n a := fun a =>
    (SemidirectProduct.lift_inl ..).trans (liftP_tauP ..)
  have hf2 : ∀ g, f (lft g) = dihPiDT n g := fun g => SemidirectProduct.lift_inr ..
  have h0 : sigtP (0 : ZMod n) = lft (sr 0) := by rw [sigtP, mul_zero, neg_zero]
  have h := page82_72 (0 : ZMod n)
  have h3 : lft (sr 0) * sigP 0 * (lft (sr 0))⁻¹ = sigP (0 : ZMod n) := by
    rw [← h0, sigP, ← mul_assoc, sigtP_sq, one_mul, sigtP_inv, h.2.2.1]
  have h4 : lft (sr 0) * rhoPD * (lft (sr 0))⁻¹ = (rhoPD : PolDT n)⁻¹ := by
    rw [rhoPD, ← map_mul, ← map_inv, ← map_mul, ← map_inv, sr_mul_r, inv_sr, sr_mul_sr]
    exact congrArg (fun i => lft (r i)) (by ring)
  let g : PiDT n →* PolDT n := liftDT n h.1 h.2.2.2.1 (by rw [← h0]; exact h.2.1) h3 h4
  have hg : ∀ x, g (dihPiDT n x) = lft x := DFunLike.congr_fun
    (dih_hom_ext (f := g.comp (dihPiDT n)) (g := lft)
      ((congrArg g (dihPiDT_apply n).1).trans (liftDT_rho ..))
      ((congrArg g (dihPiDT_apply n).2).trans (liftDT_sigt ..)))
  MonoidHom.toMulEquiv f g
    (SemidirectProduct.hom_ext
      (polT_hom_ext fun a => by
        change g (f (tauD a)) = tauD a
        have h5 : g (sigDt n * sigD n) = tauD 0 := by
          rw [map_mul, liftDT_sigt, liftDT_sig, ← h0, sigP, ← mul_assoc, sigtP_sq, one_mul]
        rw [hf1, tauPi, map_mul, map_mul, map_inv, hg, h5, lft_tauD, dihA_r, zero_add])
      (MonoidHom.ext fun x => (congrArg g (hf2 x)).trans (hg x)))
    (piDT_hom_ext n
      (by
        change f (g (rhoD n)) = rhoD n
        rw [liftDT_rho, rhoPD, hf2, (dihPiDT_apply n).1])
      (by
        change f (g (sigD n)) = sigD n
        rw [liftDT_sig, sigP, map_mul, h0, hf2, hf1, tauPi_zero, (dihPiDT_apply n).2, ← mul_assoc,
          ← sq, (piDT_relations n).2.2.1, one_mul])
      (by
        change f (g (sigDt n)) = sigDt n
        rw [liftDT_sigt, hf2, (dihPiDT_apply n).2]))

/-! ### Page 85: the amalgamated sum -/

/-- The inclusions of `𝔻₁ = {1, σ̃}` in `𝔻_n` and in `𝔻₂ = {1, σ} × {1, σ̃}`. -/
def incl87 (i : Bool) : Cyc 2 →* DihedralGroup (cond i 2 n) :=
  cycHom 2 (sr 0) ((sq _).trans (sr_mul_self 0))

/-- P. 85, (87): the amalgamated sum `D(ρ) *_{𝔻₁} D(σ)`. -/
@[montpellier "144, 85"]
abbrev Amalg87 : Type :=
  Monoid.PushoutI (G := fun i : Bool => DihedralGroup (cond i 2 n)) (incl87 n)

/-- The class of an element of `D(ρ) = 𝔻_n` (`false`) or `D(σ) = 𝔻₂` (`true`) in the sum. -/
def in87 (i : Bool) : DihedralGroup (cond i 2 n) →* Amalg87 n :=
  Monoid.PushoutI.of (φ := incl87 n) i

lemma in87_incl : in87 n false (sr 0) = in87 n true (sr 0) := by
  have h : ∀ i, in87 n i (sr 0) =
      Monoid.PushoutI.base (G := fun i : Bool => DihedralGroup (cond i 2 n)) (incl87 n)
        (cgen 2) := fun i => by
    have h := Monoid.PushoutI.of_apply_eq_base (G := fun i : Bool => DihedralGroup (cond i 2 n))
      (incl87 n) i (cgen 2)
    rwa [incl87, cycHom_cgen] at h
  exact (h false).trans (h true).symm

lemma sigD_conj : sigDt n * sigD n * (sigDt n)⁻¹ = (sigD n)⁻¹ := by
  have h := piDT_relations n
  rw [h.2.2.2.1]
  exact (inv_eq_of_mul_eq_one_left ((sq _).symm.trans h.2.1)).symm

/-- The homomorphisms from `𝔻_n` and `𝔻₂` to `Π^{𝔻,τ}`. -/
def out87 (i : Bool) : DihedralGroup (cond i 2 n) →* PiDT n :=
  match i with
  | false => dihPiDT n
  | true => dihHom 2 (sigD n) (sigDt n) (piDT_relations n).2.1 (piDT_relations n).2.2.1
      (sigD_conj n)

lemma out87_apply : out87 n false (r 1) = rhoD n ∧ out87 n true (r 1) = sigD n ∧
    ∀ i, out87 n i (sr 0) = sigDt n :=
  ⟨(dihPiDT_apply n).1, dihHom_r 2 _ _ _ (piDT_relations n).2.2.1 (sigD_conj n), fun i => by
    cases i
    · exact (dihPiDT_apply n).2
    · exact dihHom_sr 2 _ _ (piDT_relations n).2.1 (piDT_relations n).2.2.1
        (sigD_conj n)⟩

/-- P. 85, (87), (88): `Π^{𝔻,τ} ≃ D(ρ) *_{𝔻₁} D(σ)`, where `D(ρ)` is the dihedral group of order
`2n` generated by `ρ` and `σ̃`, `D(σ) = {1, σ} × {1, σ̃}`, and `𝔻₁ = {1, σ̃}`. -/
@[montpellier "144, 85"]
def amalg87 : Amalg87 n ≃* PiDT n :=
  let f : Amalg87 n →* PiDT n := Monoid.PushoutI.lift (φ := incl87 n) (out87 n)
    (cycHom 2 (sigDt n) (piDT_relations n).2.2.1) fun i => cyc_hom_ext (by
      rw [MonoidHom.comp_apply, incl87, cycHom_cgen, cycHom_cgen, (out87_apply n).2.2])
  have hf : ∀ i x, f (in87 n i x) = out87 n i x := fun i x => Monoid.PushoutI.lift_of ..
  have h1 : in87 n true (r 1) ^ 2 = 1 := by
    rw [← map_pow, show (r 1 : DihedralGroup 2) ^ 2 = 1 by decide]
    exact map_one _
  have h2 : in87 n true (sr 0) ^ 2 = 1 := by
    rw [← map_pow, show (sr 0 : DihedralGroup 2) ^ 2 = 1 by decide]
    exact map_one _
  have h3 : in87 n true (sr 0) * in87 n true (r 1) * (in87 n true (sr 0))⁻¹ =
      in87 n true (r 1) := by
    rw [← map_inv, ← map_mul, ← map_mul,
      show (sr 0 * r 1 * (sr 0)⁻¹ : DihedralGroup 2) = r 1 by decide]
  have h4 : in87 n true (sr 0) * in87 n false (r 1) * (in87 n true (sr 0))⁻¹ =
      (in87 n false (r 1))⁻¹ := by
    rw [← in87_incl, ← map_inv, ← map_mul, ← map_mul, ← map_inv]
    refine congrArg (in87 n false) ?_
    change (sr 0 * r 1 * (sr 0)⁻¹ : DihedralGroup n) = (r 1)⁻¹
    rw [sr_mul_r, inv_sr, sr_mul_sr, inv_r]
    exact congrArg r (by ring)
  have h5 : in87 n false (r 1) ^ n = 1 :=
    (map_pow (in87 n false) (r 1) n).symm.trans
      ((congrArg (in87 n false) (r_one_pow_n (n := n))).trans (map_one _))
  let g : PiDT n →* Amalg87 n := liftDT n h5 h1 h2 h3 h4
  MonoidHom.toMulEquiv f g
    (Monoid.PushoutI.hom_ext_nonempty fun i => by
      have h6 : g (f (in87 n i (sr 0))) = in87 n i (sr 0) := by
        rw [hf, (out87_apply n).2.2, liftDT_sigt]
        cases i
        · exact (in87_incl n).symm
        · rfl
      refine dih_hom_ext ?_ h6
      cases i
      · exact (congrArg g ((hf ..).trans (out87_apply n).1)).trans (liftDT_rho ..)
      · exact (congrArg g ((hf ..).trans (out87_apply n).2.1)).trans (liftDT_sig ..))
    (piDT_hom_ext n
      (by
        change f (g (rhoD n)) = rhoD n
        rw [liftDT_rho]
        exact (hf false (r 1)).trans (out87_apply n).1)
      (by
        change f (g (sigD n)) = sigD n
        rw [liftDT_sig]
        exact (hf true (r 1)).trans (out87_apply n).2.1)
      (by
        change f (g (sigDt n)) = sigDt n
        rw [liftDT_sigt]
        exact (hf true (sr 0)).trans ((out87_apply n).2.2 true)))

end Grothendieck.Folder144
