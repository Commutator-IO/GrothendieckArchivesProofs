/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Grothendieck.AlgebraicGeometry.Folder14AlbaneseProduct
import Grothendieck.Attr

/-!
# Folder 14: rings of cycle classes, the example « E », a chain of statements on 0-cycles

Statements of folder 14 (transcriptions `transcripts/14/batch-01.fr.tex` to `batch-07.fr.tex`,
second transcription Book II, modernised reading `transcripts/14/14.modern.tex`) whose core is
ring theory or bilinear algebra. Cycles on varieties, their intersection product and the
adequate equivalence relations are not in Mathlib: a ring of cycle classes is an arbitrary
commutative ring, an equivalence relation an ideal of it, and the intersection numbers the
page uses are hypotheses.

## Main results

* `theta0_sq` (p. 20): `Θ₀² = −2` for `Θ₀ = Δ − A × 0 − 0 × A` on `A × A`, `A` an elliptic
  curve, from `Δ² = 0` and the five other intersection numbers, by bilinearity;
  `theta0_sq_model` checks the hypotheses on the lattice `ℤ³` with the intersection matrix of
  `Δ`, `A × 0`, `0 × A`; `sign_flip` (p. 20): `−2 c(0,0)` changes sign with `c`.
* `eq_zero_of_nsmul_eq_zero` (p. 33): a homomorphism `u` on a divisible group with `m u = 0`,
  `m > 0`, is zero (step (i) of Th. 2.1).
* `tauIdeal`: the classes `τ`-equivalent to `0` (a multiple is algebraically trivial), an
  ideal; `mul_eq_zero_of_mem_tauIdeal` (p. 33, Cor. 2.4): if products of algebraically trivial
  classes vanish (Th. 1.6) and those classes form a divisible group (Cor. 2.3), the product of an
  algebraically trivial class with a `τ`-trivial one vanishes.
* `CycleTable`, `CycleTable.alg_le_tau`, `CycleTable.tau_le_qlHom`, `CycleTable.tau_le_num`,
  `mem_tauIdeal_iff_torsion` (p. 91): the order of the equivalences in the table, the arrows
  `A_alg → A_τ → A_{ℚ_ℓ-hom}`, `A_τ → A_num`, and the kernel of `A_alg → A_τ` is the torsion.
* `injective_of_four` (p. 107): with `0 → J → 𝒜 → N → 0` on both sides, `J` injective and `N`
  injective give `𝒜` injective; `bijective_not_forced` (p. 107): bijectivity of `𝒜` does not
  follow.
* `extProd_mem_iff` (p. 125, 2°) ⟺ 3°)): the exterior product of 0-cycles of degree `0` is
  `~ 0` for every pair iff `(x,y) − (x,b) − (a,y) + (a,b) ~ 0` for all points.

## Not formalised

Varieties, cycles, the intersection product, Chow groups, the equivalence relations themselves
and their properties (Th. 1.6, Cor. 2.3 are hypotheses here), abelian varieties, the geometric
counterexample of p. 107 (the three-dimensional node, by hand in the register).

## References

* A. Grothendieck, folder 14, pp. 18–20, 33, 91, 107, 125.
-/

@[expose] public section

namespace Grothendieck.Folder14

/-! ### The example « E » (pp. 18–20) -/

/-- (p. 20) `Θ₀² = Δ² + 0 + 0 − 2(0,0) − 2(0,0) + 2(0,0) = −2(0,0)`: for `Θ₀ = Δ − h − v`
with `h = A × 0`, `v = 0 × A` on `A × A`, given `Δ² = h² = v² = 0` and
`Δ·h = Δ·v = h·v = 1` for a symmetric intersection form. -/
@[montpellier "14, 20"]
theorem theta0_sq {L : Type*} [AddCommGroup L] (B : L →+ L →+ ℤ) (Δ h v : L)
    (hΔ : B Δ Δ = 0) (hh : B h h = 0) (hv : B v v = 0) (hΔh : B Δ h = 1) (hhΔ : B h Δ = 1)
    (hΔv : B Δ v = 1) (hvΔ : B v Δ = 1) (hhv : B h v = 1) (hvh : B v h = 1) :
    B (Δ - h - v) (Δ - h - v) = -2 := by
  simp only [map_sub, AddMonoidHom.sub_apply, hΔ, hh, hv, hΔh, hhΔ, hΔv, hvΔ, hhv, hvh]
  norm_num

/-- The intersection matrix of `Δ`, `A × 0`, `0 × A` on `A × A`, `A` an elliptic curve. -/
def thetaMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- The hypotheses of `theta0_sq` hold together: on `ℤ³` with `thetaMatrix`, the class
`(1, −1, −1)` of `Θ₀` has square `−2`. -/
theorem theta0_sq_model :
    dotProduct (Pi.single 0 1 - Pi.single 1 1 - Pi.single 2 1 : Fin 3 → ℤ)
      (thetaMatrix.mulVec (Pi.single 0 1 - Pi.single 1 1 - Pi.single 2 1)) = -2 := by
  decide

/-- (p. 20) With `K(s_*(z²)) = −2 c(0,0)` and a class `c` with `c(0,0) = 1`, replacing `c` by
`−c` gives `−2` and `2`, « des signes différents ». -/
@[montpellier "14, 20"]
theorem sign_flip {C : Type*} [AddCommGroup C] (φ : C →+ ℤ) {c : C} (hc : φ c = 1) :
    -2 * φ c = -2 ∧ -2 * φ (-c) = 2 := by
  simp [hc]

/-! ### Divisibility and the ring `A_alb` (p. 33) -/

/-- (p. 33, proof of Th. 2.1 (i)) If `m u = 0` for some `m > 0` and the source is divisible, then
`u = 0` (`m > 0` is not needed: for `m = 0` divisibility makes the source trivial). -/
@[montpellier "14, 33"]
theorem eq_zero_of_nsmul_eq_zero {G H : Type*} [AddCommGroup G] [AddCommGroup H] (u : G →+ H)
    {m : ℕ} (hmu : m • u = 0) (hdiv : ∀ g : G, ∃ g', m • g' = g) : u = 0 := by
  ext g
  obtain ⟨g', rfl⟩ := hdiv g
  rw [map_nsmul, ← AddMonoidHom.nsmul_apply, hmu, AddMonoidHom.zero_apply,
    AddMonoidHom.zero_apply]

variable {R : Type*} [CommRing R]

/-- The classes `τ`-equivalent to `0`: some multiple `m x`, `m > 0`, lies in the ideal `P` of
algebraically trivial classes. -/
def tauIdeal (P : Ideal R) : Ideal R where
  carrier := {x | ∃ m : ℕ, 0 < m ∧ (m : R) * x ∈ P}
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    have : ((m * n : ℕ) : R) * (x + y) = (n : R) * ((m : R) * x) + (m : R) * ((n : R) * y) := by
      push_cast; ring
    rw [this]
    exact P.add_mem (P.mul_mem_left _ hx) (P.mul_mem_left _ hy)
  zero_mem' := ⟨1, one_pos, by simp⟩
  smul_mem' := by
    rintro c x ⟨m, hm, hx⟩
    refine ⟨m, hm, ?_⟩
    have : (m : R) * (c • x) = c * ((m : R) * x) := by rw [smul_eq_mul]; ring
    rw [this]
    exact P.mul_mem_left _ hx

theorem mem_tauIdeal {P : Ideal R} {x : R} : x ∈ tauIdeal P ↔ ∃ m : ℕ, 0 < m ∧ (m : R) * x ∈ P :=
  Iff.rfl

theorem le_tauIdeal (P : Ideal R) : P ≤ tauIdeal P :=
  fun x hx => ⟨1, one_pos, by simpa using hx⟩

/-- (p. 33, Cor. 2.4) In the ring `A_alb`, let `P` be the ideal of algebraically trivial classes.
If products of two elements of `P` vanish (Th. 1.6) and `P` is divisible (Cor. 2.3), then
`Z Z' = 0` for `Z` algebraically trivial and `Z'` `τ`-trivial. -/
@[montpellier "14, 33"]
theorem mul_eq_zero_of_mem_tauIdeal {P : Ideal R} (hPP : ∀ a ∈ P, ∀ b ∈ P, a * b = 0)
    (hdiv : ∀ a ∈ P, ∀ m : ℕ, 0 < m → ∃ b ∈ P, (m : R) * b = a) {z z' : R} (hz : z ∈ P)
    (hz' : z' ∈ tauIdeal P) : z * z' = 0 := by
  obtain ⟨m, hm, hmz'⟩ := hz'
  obtain ⟨z₁, hz₁, rfl⟩ := hdiv z hz m hm
  rw [mul_comm (m : R) z₁, mul_assoc]
  exact hPP z₁ hz₁ _ hmz'

/-- An ideal `I` is saturated when `R ⧸ I` has no torsion: `m x ∈ I`, `m > 0`, forces `x ∈ I`. -/
def IsSaturated (I : Ideal R) : Prop :=
  ∀ (m : ℕ) (x : R), 0 < m → (m : R) * x ∈ I → x ∈ I

/-- The kernel of `A_alg → A_τ` is the torsion of `A_alg` (the brace « Groupe fini ? » of p. 91
asks whether it is finite). -/
theorem mem_tauIdeal_iff_torsion (P : Ideal R) (x : R) :
    x ∈ tauIdeal P ↔ ∃ m : ℕ, 0 < m ∧ m • Ideal.Quotient.mk P x = 0 := by
  simp only [mem_tauIdeal, nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk P), ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]

/-- The rings of p. 91 on a ring `R` of cycle classes modulo linear (rational) equivalence:
the ideals of the cycles Albanese-, Picard-, algebraically, `ℤ_ℓ`-homologically,
`ℚ_ℓ`-homologically and numerically equivalent to `0`, in the order of the arrows of the table.
The last two are saturated (their quotients sit in `ℚ_ℓ`-vector spaces, resp. in `ℤ`-valued
pairings). -/
structure CycleTable (R : Type*) [CommRing R] where
  /-- Albanese-trivial classes. -/
  alb : Ideal R
  /-- Picard-trivial classes. -/
  pic : Ideal R
  /-- Algebraically trivial classes. -/
  alg : Ideal R
  /-- `ℤ_ℓ`-homologically trivial classes. -/
  zlHom : Ideal R
  /-- `ℚ_ℓ`-homologically trivial classes. -/
  qlHom : Ideal R
  /-- Numerically trivial classes. -/
  num : Ideal R
  alb_le_pic : alb ≤ pic
  pic_le_alg : pic ≤ alg
  alg_le_zlHom : alg ≤ zlHom
  zlHom_le_qlHom : zlHom ≤ qlHom
  alg_le_num : alg ≤ num
  qlHom_saturated : IsSaturated qlHom
  num_saturated : IsSaturated num

namespace CycleTable

variable (T : CycleTable R)

/-- The `τ`-trivial classes of the table. -/
def tau : Ideal R :=
  tauIdeal T.alg

/-- The arrow `A_alg → A_τ` of p. 91. -/
@[montpellier "14, 91"]
theorem alg_le_tau : T.alg ≤ T.tau :=
  le_tauIdeal _

theorem tau_le_of_saturated {I : Ideal R} (hI : IsSaturated I) (h : T.alg ≤ I) : T.tau ≤ I := by
  rintro x ⟨m, hm, hx⟩
  exact hI m x hm (h hx)

/-- The arrow `A_τ → A_{ℚ_ℓ-hom}` of p. 91. -/
@[montpellier "14, 91"]
theorem tau_le_qlHom : T.tau ≤ T.qlHom :=
  T.tau_le_of_saturated T.qlHom_saturated (T.alg_le_zlHom.trans T.zlHom_le_qlHom)

/-- The arrow `A_τ → A_num` of p. 91. -/
@[montpellier "14, 91"]
theorem tau_le_num : T.tau ≤ T.num :=
  T.tau_le_of_saturated T.num_saturated T.alg_le_num

/-- The vertical chain `A_lin → A_alb → A_pic → A_alg → A_τ` of p. 91. -/
@[montpellier "14, 91"]
theorem alb_le_tau : T.alb ≤ T.tau :=
  T.alb_le_pic.trans (T.pic_le_alg.trans T.alg_le_tau)

end CycleTable

/-! ### Local Lefschetz, `N = 4` (p. 107) -/

/-- (p. 107, corrected) Given `0 → J → 𝒜 → N → 0` exact at `𝒜` on `X`, `J' → 𝒜'` injective on
`Y`, and compatible restriction maps, `J` injective and `N` injective give `𝒜` injective (a
four lemma). This is what his table of p. 106 asserts for `𝒜^i` with `i ≤ (N − 2)/2`. -/
theorem injective_of_four {J A N J' A' N' : Type*} [AddCommGroup J] [AddCommGroup A]
    [AddCommGroup N] [AddCommGroup J'] [AddCommGroup A'] [AddCommGroup N']
    (i : J →+ A) (p : A →+ N) (hexact : ∀ a, p a = 0 → ∃ j, i j = a)
    (i' : J' →+ A') (p' : A' →+ N') (hi' : Function.Injective i')
    (fJ : J →+ J') (fA : A →+ A') (fN : N →+ N')
    (h1 : ∀ j, fA (i j) = i' (fJ j)) (h2 : ∀ a, fN (p a) = p' (fA a))
    (hJ : Function.Injective fJ) (hN : Function.Injective fN) : Function.Injective fA := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hpa : p a = 0 := hN (by rw [h2, ha, map_zero, map_zero])
  obtain ⟨j, rfl⟩ := hexact a hpa
  have hj : fJ j = 0 := hi' (by rw [← h1, ha, map_zero])
  rw [(injective_iff_map_eq_zero fJ).mp hJ j hj, map_zero]

/-- (p. 107) Bijectivity of `𝒜 → 𝒜'` does not follow from bijectivity on `J` and injectivity on
`N`: with `J = J' = 𝒜 = N = 0` and `𝒜' = N' = ℤ`, every hypothesis of the shape holds and
`𝒜 → 𝒜'` is not surjective. -/
@[montpellier "14, 107"]
theorem bijective_not_forced :
    let i : PUnit.{1} →+ PUnit.{1} := 0
    let p : PUnit.{1} →+ PUnit.{1} := 0
    let i' : PUnit.{1} →+ ℤ := 0
    let p' : ℤ →+ ℤ := AddMonoidHom.id ℤ
    let fJ : PUnit.{1} →+ PUnit.{1} := 0
    let fA : PUnit.{1} →+ ℤ := 0
    let fN : PUnit.{1} →+ ℤ := 0
    (∀ a, p a = 0 ↔ ∃ j, i j = a) ∧ (∀ a', p' a' = 0 ↔ ∃ j', i' j' = a') ∧
      Function.Injective i' ∧ Function.Surjective p' ∧ (∀ j, fA (i j) = i' (fJ j)) ∧
      (∀ a, fN (p a) = p' (fA a)) ∧ Function.Bijective fJ ∧ Function.Injective fN ∧
      ¬ Function.Surjective fA := by
  intro i p i' p' fJ fA fN
  refine ⟨fun _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩, fun a' => ?_,
    fun _ _ _ => rfl, fun a' => ⟨a', rfl⟩, fun _ => rfl, fun _ => rfl,
    ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩, fun _ _ _ => rfl, fun h => ?_⟩
  · simp only [p', i', AddMonoidHom.id_apply, AddMonoidHom.zero_apply]
    exact ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  · obtain ⟨_, h1⟩ := h 1
    exact one_ne_zero h1.symm

/-! ### The chain of p. 125: 2°) ⟺ 3°) -/

open Finsupp

variable {X Y : Type*}

/-- Under 3°), the exterior product of the cycles `z − deg z · (a)` and `z′ − deg z′ · (b)` is
`~ 0`, for any cycles `z`, `z′` and base points `a`, `b`. -/
theorem extProd_sub_deg_mem (S : AddSubgroup (X × Y →₀ ℤ))
    (h3 : ∀ (x a : X) (y b : Y),
      single (x, y) 1 - single (x, b) 1 - single (a, y) 1 + single (a, b) 1 ∈ S)
    (a : X) (b : Y) (z : X →₀ ℤ) (z' : Y →₀ ℤ) :
    extProd (z - single a (deg z)) (z' - single b (deg z')) ∈ S := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    have e : f + g - single a (deg (f + g)) =
        (f - single a (deg f)) + (g - single a (deg g)) := by
      rw [map_add, single_add]; abel
    rw [e, map_add, AddMonoidHom.add_apply]
    exact S.add_mem hf hg
  | single p n =>
    induction z' using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      have e : f + g - single b (deg (f + g)) =
          (f - single b (deg f)) + (g - single b (deg g)) := by
        rw [map_add, single_add]; abel
      rw [e, map_add]
      exact S.add_mem hf hg
    | single q m =>
      have e1 : single p n - single a (deg (single p n)) = n • (single p 1 - single a 1) := by
        rw [deg_single, smul_sub, smul_single, smul_single, smul_eq_mul, mul_one]
      have e2 : single q m - single b (deg (single q m)) = m • (single q 1 - single b 1) := by
        rw [deg_single, smul_sub, smul_single, smul_single, smul_eq_mul, mul_one]
      rw [e1, e2, map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, extProd_sub_single]
      exact S.zsmul_mem (S.zsmul_mem (h3 p a q b) n) m

/-- (p. 125, 2°) ⟺ 3°)) For a subgroup `S` of 0-cycles on `X × Y` (the cycles `~ 0`): the
exterior product of any two 0-cycles of degree `0` lies in `S` iff
`(x, y) − (x, b) − (a, y) + (a, b) ∈ S` for all points `x, a` of `X` and `y, b` of `Y`. -/
@[montpellier "14, 125"]
theorem extProd_mem_iff (S : AddSubgroup (X × Y →₀ ℤ)) :
    (∀ (z : X →₀ ℤ) (z' : Y →₀ ℤ), deg z = 0 → deg z' = 0 → extProd z z' ∈ S) ↔
      ∀ (x a : X) (y b : Y),
        single (x, y) 1 - single (x, b) 1 - single (a, y) 1 + single (a, b) 1 ∈ S := by
  constructor
  · intro h2 x a y b
    have := h2 (single x 1 - single a 1) (single y 1 - single b 1) (by simp) (by simp)
    rwa [extProd_sub_single] at this
  · intro h3 z z' hz hz'
    rcases isEmpty_or_nonempty X with hX | ⟨⟨a⟩⟩
    · rw [Subsingleton.elim z 0, map_zero, AddMonoidHom.zero_apply]
      exact S.zero_mem
    rcases isEmpty_or_nonempty Y with hY | ⟨⟨b⟩⟩
    · rw [Subsingleton.elim z' 0, map_zero]
      exact S.zero_mem
    have := extProd_sub_deg_mem S h3 a b z z'
    rwa [hz, hz', single_zero, single_zero, sub_zero, sub_zero] at this

end Grothendieck.Folder14
