/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_1GammaTwo
import Grothendieck.Attr

/-!
# Folders 140-2, page 226, and 140-4, page 184: loop automorphisms in the discrete case

Page 226 of folder 140-2 finds `Γ⁺_{0,3} ≃ 𝔖₃` and `Γ_{0,3} ≃ 𝔖₃ × {±1}` for the Teichmüller groups
of the sphere with three holes. Page 220 identifies `Γ_{g,ν}` with the group of the exterior
automorphisms of the discrete group `Π_{g,ν}` that respect its loop structure. This file proves
the algebraic form: the computation of that group of automorphisms for `Π_{0,3}`, free of rank 2.
The profinite groups are in `Folder140_2AutLac`.

Page 184 of folder 140-4 says of the discrete group `𝔖⁺_{0,3} ≃ SL(2, ℤ)/{±1}` that its « direct »
automorphisms for the `L`-structure are inner. The proofs of both results are ours: they are
computations with matrices of `SL(2, ℤ)`, in which `Π_{0,3}` embeds
(`Folder140_1GammaTwo.lift_injective`).

## Main results

* `LoopAut`, `chi`: the automorphisms that permute the three classes of loop subgroups, and their
  action on these classes and on the orientation;
* `inner_of_isLoop`: such an automorphism is inner if it acts trivially;
* `autextLacEquiv`: `Autext_lac(Π_{0,3}) ≃ 𝔖₃ × {±1}`; `autextLacPlusEquiv`: the automorphisms that
  preserve the orientation give `𝔖₃`;
* `inner_of_isConj_T`: an automorphism of `PSL(2, ℤ)` that sends `T` to a conjugate of `T` is
  inner.

## Not formalised

The groups `Γ_{0,3}` themselves (isotopy classes of homeomorphisms) and their identification with
the groups of this file, a case of the theorem of Dehn, Nielsen and Baer. Pages 184 and 185 also
suggest, without asserting it, that the property of page 184 and the triviality of the centre
characterise `𝔖⁺_{0,3}` up to isomorphism; this is not studied here.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-2, pp. 220, 226; cote 140-4, pp. 184, 185;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2DiscreteLac

open Folder140_1Modular Folder140_1GammaTwo ModularGroup Equiv
open Matrix (SpecialLinearGroup)
open scoped MatrixGroups

/-! ## Matrices of `SL(2, ℤ)` -/

lemma mul_entry (A B : SL(2, ℤ)) (i j : Fin 2) : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change (A.val * B.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

lemma det_entry (A : SL(2, ℤ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact A.det_coe

lemma inv_entry (A : SL(2, ℤ)) : A⁻¹ 0 0 = A 1 1 ∧ A⁻¹ 0 1 = -A 0 1 ∧ A⁻¹ 1 0 = -A 1 0 ∧
    A⁻¹ 1 1 = A 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The trace of a matrix of `SL(2, ℤ)`. -/
def tr (A : SL(2, ℤ)) : ℤ := A 0 0 + A 1 1

lemma tr_conj (h A : SL(2, ℤ)) : tr (h * A * h⁻¹) = tr A := by
  obtain ⟨h1, h2, h3, h4⟩ := inv_entry h
  have hd := det_entry h
  simp only [tr, mul_entry, h1, h2, h3, h4]
  linear_combination (A 0 0 + A 1 1) * hd

lemma tr_neg (A : SL(2, ℤ)) : tr (-A) = -tr A := by
  change -A 0 0 + -A 1 1 = _
  rw [tr]
  ring

/-- The unipotent matrices `(1, 0; x, 1)`. -/
def low : Multiplicative ℤ →* SL(2, ℤ) where
  toFun x := ⟨!![1, 0; x.toAdd, 1], by simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by
    ext i j
    change _ = (!![1, 0; x.toAdd, 1] * !![1, 0; y.toAdd, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The unipotent matrices `(1, x; 0, 1)`. -/
def upp : Multiplicative ℤ →* SL(2, ℤ) where
  toFun x := ⟨!![1, x.toAdd; 0, 1], by simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by
    ext i j
    change _ = (!![1, x.toAdd; 0, 1] * !![1, y.toAdd; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma neg_zpow_or (A : SL(2, ℤ)) (k : ℤ) : (-A) ^ k = A ^ k ∨ (-A) ^ k = -A ^ k := by
  have hc : Commute (-1 : SL(2, ℤ)) A := by
    change -1 * A = A * -1
    rw [neg_one_mul, mul_neg_one]
  rw [← neg_one_mul, hc.mul_zpow]
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    rw [zpow_mul (-1 : SL(2, ℤ))]
    simp
  · right
    rw [zpow_add (-1 : SL(2, ℤ)), zpow_mul (-1 : SL(2, ℤ))]
    simp

lemma low_two (k : ℤ) : ∃ m : ℤ, low (.ofAdd (2 * k)) = r0Z ^ m ∨
    low (.ofAdd (2 * k)) = -r0Z ^ m := by
  have h : low (.ofAdd 2) = -r0Z⁻¹ := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have h2 : low (.ofAdd (2 * k)) = (-r0Z⁻¹) ^ k := by
    rw [← h, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_comm]
  refine ⟨-k, ?_⟩
  rw [h2, zpow_neg, ← inv_zpow]
  exact neg_zpow_or _ _

lemma upp_two (k : ℤ) : ∃ m : ℤ, upp (.ofAdd (2 * k)) = r1Z ^ m ∨
    upp (.ofAdd (2 * k)) = -r1Z ^ m := by
  have h : upp (.ofAdd 2) = -r1Z := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have h2 : upp (.ofAdd (2 * k)) = (-r1Z) ^ k := by
    rw [← h, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_comm]
  exact ⟨k, h2 ▸ neg_zpow_or _ _⟩

/-- A matrix of determinant 1 with first entry 1 is `(1, 0; c, 1)(1, b; 0, 1)`. -/
lemma eq_low_mul_upp {A : SL(2, ℤ)} (h : A 0 0 = 1) :
    A = low (.ofAdd (A 1 0)) * upp (.ofAdd (A 0 1)) := by
  have hd := det_entry A
  rw [h, one_mul] at hd
  ext i j
  rw [mul_entry]
  fin_cases i <;> fin_cases j
  · change A 0 0 = 1 * 1 + 0 * 0
    rw [h]
    ring
  · change A 0 1 = 1 * A 0 1 + 0 * 1
    ring
  · change A 1 0 = A 1 0 * 1 + 1 * 0
    ring
  · change A 1 1 = A 1 0 * A 0 1 + 1 * 1
    linarith

/-- An element of `Π_{0,3} ⊂ SL(2, ℤ)` with first entry `±1` is `ρ₀ⁱρ₁ʲ`. -/
lemma exists_of_sq_eq_one {A : SL(2, ℤ)} (hA : A ∈ pi03) (h : A 0 0 * A 0 0 = 1) :
    ∃ i j : ℤ, A = r0Z ^ i * r1Z ^ j := by
  have hΓ := pi03_le_gamma hA
  rw [CongruenceSubgroup.Gamma_mem] at hΓ
  obtain ⟨-, hb, hc, -⟩ := hΓ
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hb
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hc
  have key : ∃ i j : ℤ, A = r0Z ^ i * r1Z ^ j ∨ A = -(r0Z ^ i * r1Z ^ j) := by
    have aux : ∀ (B : SL(2, ℤ)) (b c : ℤ), B 0 0 = 1 → B 0 1 = 2 * b → B 1 0 = 2 * c →
        ∃ i j : ℤ, B = r0Z ^ i * r1Z ^ j ∨ B = -(r0Z ^ i * r1Z ^ j) := by
      intro B b c h hb hc
      have hB := eq_low_mul_upp h
      rw [hb, hc] at hB
      obtain ⟨i, hi⟩ := low_two c
      obtain ⟨j, hj⟩ := upp_two b
      refine ⟨i, j, ?_⟩
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] at hB
      · exact .inl hB
      · exact .inr (by rw [hB, mul_neg])
      · exact .inr (by rw [hB, neg_mul])
      · exact .inl (by rw [hB, neg_mul_neg])
    rcases mul_self_eq_one_iff.1 h with h | h
    · exact aux A b c h hb hc
    · obtain ⟨i, j, h'⟩ := aux (-A) (-b) (-c)
        (by change -A 0 0 = 1; rw [h]; rfl)
        (by change -A 0 1 = _; rw [hb]; ring) (by change -A 1 0 = _; rw [hc]; ring)
      refine ⟨i, j, ?_⟩
      rcases h' with h' | h'
      · exact .inr (by rw [← h', neg_neg])
      · exact .inl (neg_injective h')
  obtain ⟨i, j, h' | h'⟩ := key
  · exact ⟨i, j, h'⟩
  · have hmem : r0Z ^ i * r1Z ^ j ∈ pi03 :=
      mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _)
        (zpow_mem (Subgroup.subset_closure (by simp)) _)
    have h1 := mul_mem hA (inv_mem hmem)
    rw [h', neg_mul, mul_inv_cancel] at h1
    exact absurd h1 neg_one_notMem

/-! ## The loops of `Π_{0,3}` -/

/-- `Π_{0,3} = ⟨l₀, l₁, l_∞ ∣ l_∞l₁l₀ = 1⟩`, free on `l₀`, `l₁`. -/
abbrev F : Type := FreeGroup Bool

/-- The generators `l₀`, `l₁`, `l_∞ = (l₁l₀)⁻¹` of the loop subgroups. -/
def loop : Fin 3 → F := ![.of false, .of true, (.of true * .of false)⁻¹]

lemma loop_rel : loop 2 * loop 1 * loop 0 = 1 := by
  change (FreeGroup.of true * FreeGroup.of false)⁻¹ * .of true * .of false = 1
  group

/-- The automorphisms of `Π_{0,3}` that respect the loop structure: each `lᵢ` goes to a conjugate
of some `lⱼ^{±1}`, the `j` forming a permutation; that is, the three classes of conjugate loop
subgroups are permuted. -/
def IsLoop (φ : MulAut F) (s : Perm (Fin 3)) (ε : Fin 3 → ℤˣ) : Prop :=
  ∀ i, IsConj (φ (loop i)) (loop (s i) ^ (ε i : ℤ))

/-- The exponents of `l₀` and `l₁` in an element of `Π_{0,3}`. -/
def ab : F →* Multiplicative ℤ × Multiplicative ℤ :=
  FreeGroup.lift fun b => cond b (1, .ofAdd 1) (.ofAdd 1, 1)

/-- The classes of the loops in the abelianised group `ℤ²`. -/
def vec : Fin 3 → Multiplicative ℤ × Multiplicative ℤ :=
  ![(.ofAdd 1, 1), (1, .ofAdd 1), (.ofAdd (-1), .ofAdd (-1))]

lemma ab_loop (i : Fin 3) : ab (loop i) = vec i := by
  fin_cases i
  · exact FreeGroup.lift_apply_of
  · exact FreeGroup.lift_apply_of
  · change ab (FreeGroup.of true * FreeGroup.of false)⁻¹ = _
    rw [map_inv, map_mul, ab, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    rfl

lemma ab_conj {x y : F} (h : IsConj x y) : ab x = ab y :=
  isConj_iff_eq.1 (ab.map_isConj h)

lemma vec_inj : ∀ (i j : Fin 3) (ε δ : ℤˣ), vec i ^ (ε : ℤ) = vec j ^ (δ : ℤ) → i = j ∧ ε = δ := by
  decide

lemma vec_sign : ∀ (s : Perm (Fin 3)) (a b c : ℤˣ),
    vec (s 2) ^ (c : ℤ) * vec (s 1) ^ (b : ℤ) * vec (s 0) ^ (a : ℤ) = 1 → a = b ∧ b = c := by
  decide

/-- The three signs are equal: an automorphism that respects the loops acts on the orientation. -/
lemma IsLoop.sign {φ : MulAut F} {s : Perm (Fin 3)} {ε : Fin 3 → ℤˣ} (h : IsLoop φ s ε)
    (i : Fin 3) : ε i = ε 0 := by
  have e : ∀ i, ab (φ (loop i)) = vec (s i) ^ (ε i : ℤ) := fun i => by
    rw [ab_conj (h i), map_zpow, ab_loop]
  have h1 := congrArg (fun x => ab (φ x)) loop_rel
  simp only [map_mul, map_one, e] at h1
  obtain ⟨h2, h3⟩ := vec_sign s _ _ _ h1
  fin_cases i
  · rfl
  · exact h2.symm
  · exact (h2.trans h3).symm

lemma IsLoop.unique {φ : MulAut F} {s t : Perm (Fin 3)} {ε δ : Fin 3 → ℤˣ} (h : IsLoop φ s ε)
    (h' : IsLoop φ t δ) : s = t ∧ ε = δ := by
  have e : ∀ i, s i = t i ∧ ε i = δ i := fun i => vec_inj _ _ _ _ (by
    rw [← ab_loop, ← ab_loop, ← map_zpow, ← map_zpow, ← ab_conj (h i), ab_conj (h' i)])
  exact ⟨Equiv.ext fun i => (e i).1, funext fun i => (e i).2⟩

lemma isConj_zpow {x y : F} (h : IsConj x y) (k : ℤ) : IsConj (x ^ k) (y ^ k) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨c, by rw [← conj_zpow, hc]⟩

lemma IsLoop.mul {φ ψ : MulAut F} {s t : Perm (Fin 3)} {ε δ : Fin 3 → ℤˣ} (h : IsLoop φ s ε)
    (h' : IsLoop ψ t δ) : IsLoop (φ * ψ) (s * t) fun i => ε (t i) * δ i := by
  intro i
  have h1 := φ.toMonoidHom.map_isConj (h' i)
  have h2 := isConj_zpow (h (t i)) (δ i)
  rw [← zpow_mul, ← map_zpow] at h2
  exact h1.trans h2

lemma isLoop_one : IsLoop 1 1 1 := fun i => by
  rw [Pi.one_apply, Units.val_one, zpow_one]
  exact IsConj.refl _

/-- The group of the automorphisms of `Π_{0,3}` that respect the loop structure. -/
def LoopAut : Subgroup (MulAut F) where
  carrier := {φ | ∃ s ε, IsLoop φ s ε}
  one_mem' := ⟨1, 1, isLoop_one⟩
  mul_mem' := by
    rintro φ ψ ⟨s, ε, h⟩ ⟨t, δ, h'⟩
    exact ⟨_, _, h.mul h'⟩
  inv_mem' := by
    rintro φ ⟨s, ε, h⟩
    refine ⟨s⁻¹, fun i => ε (s⁻¹ i), fun i => ?_⟩
    have h2 : (ε (s⁻¹ i) : ℤ) * ε (s⁻¹ i) = 1 := by
      rcases Int.units_eq_one_or (ε (s⁻¹ i)) with h | h <;> rw [h] <;> decide
    have h1 := (φ⁻¹).toMonoidHom.map_isConj (isConj_zpow (h (s⁻¹ i)) (ε (s⁻¹ i)))
    rw [← zpow_mul, h2, zpow_one, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply,
      ← map_zpow] at h1
    change IsConj (φ⁻¹ (φ _)) (φ⁻¹ (loop i)) at h1
    rw [MulAut.inv_apply_self] at h1
    exact h1.symm

/-- The action of a loop automorphism on the three classes of loops, and its sign. -/
def chi : LoopAut →* Perm (Fin 3) × ℤˣ where
  toFun φ := (φ.prop.choose, φ.prop.choose_spec.choose 0)
  map_one' := by
    obtain ⟨h1, h2⟩ := (1 : LoopAut).prop.choose_spec.choose_spec.unique isLoop_one
    exact Prod.ext h1 (congrFun h2 0)
  map_mul' φ ψ := by
    have hφ := φ.prop.choose_spec.choose_spec
    have hψ := ψ.prop.choose_spec.choose_spec
    obtain ⟨h1, h2⟩ := (φ * ψ).prop.choose_spec.choose_spec.unique (hφ.mul hψ)
    refine Prod.ext h1 ((congrFun h2 0).trans ?_)
    rw [hφ.sign]
    rfl

lemma chi_eq {φ : LoopAut} {s : Perm (Fin 3)} {ε : Fin 3 → ℤˣ} (h : IsLoop φ.val s ε) :
    chi φ = (s, ε 0) := by
  obtain ⟨h1, h2⟩ := φ.prop.choose_spec.choose_spec.unique h
  exact Prod.ext h1 (congrFun h2 0)

lemma isLoop_chi (φ : LoopAut) : IsLoop φ.val (chi φ).1 fun _ => (chi φ).2 := by
  have h := φ.prop.choose_spec.choose_spec
  intro i
  have h2 := h i
  rw [h.sign i] at h2
  exact h2

/-! ## Surjectivity -/

/-- An automorphism of `Π_{0,3}` given by its values and those of its inverse. -/
def autMk (a b c d : F) (h1 : FreeGroup.lift (fun x => cond x d c) a = .of false)
    (h2 : FreeGroup.lift (fun x => cond x d c) b = .of true)
    (h3 : FreeGroup.lift (fun x => cond x b a) c = .of false)
    (h4 : FreeGroup.lift (fun x => cond x b a) d = .of true) : MulAut F :=
  MonoidHom.toMulEquiv (FreeGroup.lift fun x => cond x b a) (FreeGroup.lift fun x => cond x d c)
    (by
      ext x
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      cases x
      · exact h1
      · exact h2)
    (by
      ext x
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      cases x
      · exact h3
      · exact h4)

lemma autMk_of (a b c d : F) (h1 h2 h3 h4) :
    autMk a b c d h1 h2 h3 h4 (.of false) = a ∧ autMk a b c d h1 h2 h3 h4 (.of true) = b := by
  constructor
  · change FreeGroup.lift (fun x => cond x b a) (FreeGroup.of false) = _
    rw [FreeGroup.lift_apply_of]
    rfl
  · change FreeGroup.lift (fun x => cond x b a) (FreeGroup.of true) = _
    rw [FreeGroup.lift_apply_of]
    rfl

/-- The complex conjugation `lᵢ ↦ lᵢ⁻¹` for `i = 0, 1`. -/
def conjAut : MulAut F :=
  autMk (.of false)⁻¹ (.of true)⁻¹ (.of false)⁻¹ (.of true)⁻¹ (by simp) (by simp) (by simp)
    (by simp)

/-- The rotation `l₀ ↦ l₁ ↦ l_∞ ↦ l₀`. -/
def rotAut : MulAut F :=
  autMk (.of true) (.of true * .of false)⁻¹ (.of true * .of false)⁻¹ (.of false)
    (by simp) (by simp) (by simp) (by simp)

/-- The automorphism `l₀ ↦ l₁`, `l₁ ↦ l₁l₀l₁⁻¹`, which fixes `l_∞`. -/
def swapAut : MulAut F :=
  autMk (.of true) (.of true * .of false * (.of true)⁻¹)
    ((.of false)⁻¹ * .of true * .of false) (.of false) (by simp) (by simp [mul_assoc])
    (by simp [mul_assoc]) (by simp)

lemma isLoop_conjAut : IsLoop conjAut 1 fun _ => -1 := by
  intro i
  fin_cases i
  · change IsConj (conjAut (.of false)) (FreeGroup.of false ^ (-1 : ℤ))
    rw [zpow_neg_one, show conjAut (.of false) = (.of false)⁻¹ from (autMk_of ..).1]
  · change IsConj (conjAut (.of true)) (FreeGroup.of true ^ (-1 : ℤ))
    rw [zpow_neg_one, show conjAut (.of true) = (.of true)⁻¹ from (autMk_of ..).2]
  · change IsConj (conjAut (FreeGroup.of true * .of false)⁻¹)
      ((FreeGroup.of true * .of false)⁻¹ ^ (-1 : ℤ))
    rw [zpow_neg_one, inv_inv, map_inv, map_mul,
      show conjAut (.of false) = (.of false)⁻¹ from (autMk_of ..).1,
      show conjAut (.of true) = (.of true)⁻¹ from (autMk_of ..).2]
    exact isConj_iff.2 ⟨.of true, by group⟩

lemma isLoop_rotAut : IsLoop rotAut (finRotate 3) fun _ => 1 := by
  have h0 : rotAut (.of false) = .of true := (autMk_of ..).1
  have h1 : rotAut (.of true) = (.of true * .of false)⁻¹ := (autMk_of ..).2
  intro i
  rw [Units.val_one, zpow_one]
  fin_cases i
  · exact h0 ▸ IsConj.refl _
  · exact h1 ▸ IsConj.refl _
  · change IsConj (rotAut (FreeGroup.of true * .of false)⁻¹) (FreeGroup.of false)
    rw [map_inv, map_mul, h0, h1]
    convert IsConj.refl _ using 1
    group

lemma isLoop_swapAut : IsLoop swapAut (swap 0 1) fun _ => 1 := by
  have h0 : swapAut (.of false) = .of true := (autMk_of ..).1
  have h1 : swapAut (.of true) = .of true * .of false * (.of true)⁻¹ := (autMk_of ..).2
  intro i
  rw [Units.val_one, zpow_one]
  fin_cases i
  · exact h0 ▸ IsConj.refl _
  · change IsConj (swapAut (.of true)) (FreeGroup.of false)
    rw [h1]
    exact (isConj_iff.2 ⟨FreeGroup.of true, rfl⟩).symm
  · change IsConj (swapAut (FreeGroup.of true * .of false)⁻¹) (FreeGroup.of true * .of false)⁻¹
    rw [map_inv, map_mul, h0, h1, inv_mul_cancel_right]

theorem chi_surjective : Function.Surjective chi := by
  intro p
  have key : ∀ p : Perm (Fin 3) × ℤˣ, ∃ (a : Fin 3) (b c : Fin 2),
      ((finRotate 3, 1) ^ (a : ℕ) * (swap 0 1, 1) ^ (b : ℕ) * (1, -1) ^ (c : ℕ) :
        Perm (Fin 3) × ℤˣ) = p := by decide
  obtain ⟨a, b, c, h⟩ := key p
  let x : LoopAut := ⟨rotAut, _, _, isLoop_rotAut⟩
  let y : LoopAut := ⟨swapAut, _, _, isLoop_swapAut⟩
  let z : LoopAut := ⟨conjAut, _, _, isLoop_conjAut⟩
  have hx : chi x = (finRotate 3, 1) :=
    chi_eq (φ := x) (ε := fun _ => 1) isLoop_rotAut
  have hy : chi y = (swap 0 1, 1) :=
    chi_eq (φ := y) (ε := fun _ => 1) isLoop_swapAut
  have hz : chi z = (1, -1) :=
    chi_eq (φ := z) (ε := fun _ => -1) isLoop_conjAut
  refine ⟨x ^ (a : ℕ) * y ^ (b : ℕ) * z ^ (c : ℕ), ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, hx, hy, hz]
  exact h

/-! ## The kernel -/

/-- The representation of `Π_{0,3}` in `SL(2, ℤ)`. -/
def mat : F →* SL(2, ℤ) := FreeGroup.lift fun b => cond b r1Z r0Z

/-- An automorphism of `Π_{0,3}` that sends each `lᵢ` to a conjugate of `lᵢ` is inner. After
conjugation it fixes `l₀` and sends `l₁` to `gl₁g⁻¹`; the trace of the image of `l₁l₀` in
`SL(2, ℤ)` then gives `a² = 1` for the first entry `a` of the matrix of `g`, so that
`g = l₀ⁱl₁ʲ`. -/
theorem inner_of_isLoop {φ : MulAut F} (h : IsLoop φ 1 1) : φ ∈ (MulAut.conj (G := F)).range := by
  have hf := h 0
  have ht := h 1
  have hi := h 2
  simp only [Pi.one_apply, Units.val_one, zpow_one, Perm.one_apply] at hf ht hi
  change IsConj (φ (.of false)) (.of false) at hf
  change IsConj (φ (.of true)) (.of true) at ht
  change IsConj (φ (.of true * .of false)⁻¹) (.of true * .of false)⁻¹ at hi
  obtain ⟨u, hu⟩ := isConj_iff.1 hf
  obtain ⟨v, hv⟩ := isConj_iff.1 ht
  obtain ⟨x, hx⟩ := isConj_iff.1 hi
  obtain ⟨g, hg⟩ : ∃ g, g = u * v⁻¹ := ⟨_, rfl⟩
  have h0 : φ (.of false) = u⁻¹ * .of false * u := by
    have h : φ (.of false) = u⁻¹ * (u * φ (.of false) * u⁻¹) * u := by group
    rwa [hu] at h
  have h1 : φ (.of true) = u⁻¹ * (g * .of true * g⁻¹) * u := by
    have h : φ (.of true) = v⁻¹ * (v * φ (.of true) * v⁻¹) * v := by group
    rw [hv] at h
    rw [h, hg]
    group
  have h2 : (x * u⁻¹) * (g * .of true * g⁻¹ * .of false) * (x * u⁻¹)⁻¹ =
      .of true * .of false := by
    rw [map_inv, map_mul, h0, h1] at hx
    have := congrArg (·⁻¹) hx
    simp only [inv_inv] at this
    rw [← this]
    group
  have h3 := congrArg (fun y => tr (mat y)) h2
  have m0 : mat (.of false) = r0Z := FreeGroup.lift_apply_of
  have m1 : mat (.of true) = r1Z := FreeGroup.lift_apply_of
  have hmc : ∀ y m : F, tr (mat (y * m * y⁻¹)) = tr (mat m) := fun y m => by
    rw [map_mul, map_mul, map_inv, tr_conj]
  simp only [hmc] at h3
  simp only [map_mul, map_inv, m0, m1] at h3
  have hd := det_entry (mat g)
  have ha : mat g 0 0 * mat g 0 0 = 1 := by
    obtain ⟨i1, i2, i3, i4⟩ := inv_entry (mat g)
    have e0 : r0Z 0 0 = -1 ∧ r0Z 0 1 = 0 ∧ r0Z 1 0 = 2 ∧ r0Z 1 1 = -1 := by decide
    have e1 : r1Z 0 0 = -1 ∧ r1Z 0 1 = -2 ∧ r1Z 1 0 = 0 ∧ r1Z 1 1 = -1 := by decide
    obtain ⟨a1, a2, a3, a4⟩ := e0
    obtain ⟨b1, b2, b3, b4⟩ := e1
    simp only [tr, mul_entry, i1, i2, i3, i4, a1, a2, a3, a4, b1, b2, b3, b4] at h3
    have : 4 * (mat g 0 0 * mat g 0 0) = 4 := by linear_combination (-1) * h3 + 2 * hd
    linarith
  obtain ⟨i, j, hij⟩ := exists_of_sq_eq_one (lift_mem g) ha
  have hgij : g = .of false ^ i * .of true ^ j := lift_injective (by
    change mat g = mat _
    rw [map_mul, map_zpow, map_zpow, m0, m1]
    exact hij)
  refine ⟨u⁻¹ * .of false ^ i, ?_⟩
  have key : (MulAut.conj (u⁻¹ * .of false ^ i) : MulAut F).toMonoidHom = φ.toMonoidHom := by
    ext x
    cases x
    · change u⁻¹ * .of false ^ i * .of false * (u⁻¹ * .of false ^ i)⁻¹ = φ (.of false)
      rw [h0]
      group
    · change u⁻¹ * .of false ^ i * .of true * (u⁻¹ * .of false ^ i)⁻¹ = φ (.of true)
      rw [h1, hgij]
      group
  exact MulEquiv.ext fun x => DFunLike.congr_fun key x

lemma isLoop_conj (a : F) : IsLoop (MulAut.conj a) 1 1 := fun i => by
  rw [Pi.one_apply, Units.val_one, zpow_one]
  exact (isConj_iff.2 ⟨a, rfl⟩).symm

/-- The inner automorphisms, in the group of the automorphisms that respect the loops. -/
def inn : Subgroup LoopAut := (MulAut.conj (G := F)).range.subgroupOf LoopAut

lemma ker_chi : chi.ker = inn := by
  ext φ
  constructor
  · intro h
    have h2 := isLoop_chi φ
    rw [show chi φ = 1 from h] at h2
    exact inner_of_isLoop h2
  · rintro ⟨a, ha⟩
    have h := isLoop_conj a
    rw [ha] at h
    exact chi_eq h

instance : inn.Normal := ker_chi ▸ chi.normal_ker

/-- (56) of page 226, in algebraic form and for the discrete group: the group of the exterior
automorphisms of `Π_{0,3}` that respect the loop structure is `𝔖₃ × {±1}`, by the permutation of
the three classes of loops and the sign on the orientation. The page states it for the
Teichmüller group `Γ_{0,3}` of the surface, which the folder identifies with this one. -/
@[montpellier "140-2, 226"]
def autextLacEquiv : LoopAut ⧸ inn ≃* Perm (Fin 3) × ℤˣ :=
  (QuotientGroup.quotientMulEquivOfEq ker_chi.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective chi chi_surjective)

/-- The isomorphism `autextLacEquiv` is induced by `chi`. -/
theorem autextLacEquiv_mk (φ : LoopAut) :
    autextLacEquiv (QuotientGroup.mk φ) = chi φ := rfl

/-- The sign of an exterior automorphism: its action on the orientation. -/
def orientation : LoopAut ⧸ inn →* ℤˣ := (MonoidHom.snd _ _).comp autextLacEquiv.toMonoidHom

/-- The first line of (56), page 226, in the same algebraic form: the exterior loop automorphisms of
`Π_{0,3}` that preserve the orientation form a group isomorphic to `𝔖₃`. -/
@[montpellier "140-2, 226"]
def autextLacPlusEquiv : orientation.ker ≃* Perm (Fin 3) :=
  MulEquiv.ofBijective (((MonoidHom.fst _ _).comp autextLacEquiv.toMonoidHom).comp
    orientation.ker.subtype) (by
      constructor
      · intro x y h
        refine Subtype.ext (autextLacEquiv.injective (Prod.ext h ?_))
        exact (MonoidHom.mem_ker.1 x.prop).trans (MonoidHom.mem_ker.1 y.prop).symm
      · intro s
        refine ⟨⟨autextLacEquiv.symm (s, 1), ?_⟩, ?_⟩
        · change (autextLacEquiv (autextLacEquiv.symm (s, 1))).2 = 1
          rw [MulEquiv.apply_symm_apply]
        · change (autextLacEquiv (autextLacEquiv.symm (s, 1))).1 = s
          rw [MulEquiv.apply_symm_apply])

/-! ## The automorphisms of `PSL(2, ℤ)` that respect the class of `T` -/

/-- The class in `PSL(2, ℤ)`. -/
abbrev cls : SL(2, ℤ) →* PSL(2, ℤ) := QuotientGroup.mk' _

lemma cls_eq_one {A : SL(2, ℤ)} (h : cls A = 1) : A = 1 ∨ A = -1 :=
  (toS03_eq_one_iff A).1 (by
    change Folder140_4.s03EquivPSL.symm (cls A) = 1
    rw [h, map_one])

lemma cls_neg (A : SL(2, ℤ)) : cls (-A) = cls A := by
  have h : cls (-1) = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.mem_center_iff.2 fun g => by rw [mul_neg_one, neg_one_mul])
  rw [← neg_one_mul, map_mul, h, one_mul]

/-- Page 184: every « direct » automorphism of the `L`-group `𝔖⁺_{0,3} ≃ PSL(2, ℤ)` is inner. The
`L`-structure is given by the conjugacy class of the subgroup generated by `ε₀ = T⁻¹`; on the page
« direct » means inducing the identity on the module of orientation, which we translate by: `T`
goes to a conjugate of `T`. Page 185 sketches another proof, through the subgroup `Π_{0,3}`. -/
@[montpellier "140-4, 184"]
theorem inner_of_isConj_T {φ : MulAut PSL(2, ℤ)} (h : IsConj (φ (cls T)) (cls T)) :
    φ ∈ (MulAut.conj (G := PSL(2, ℤ))).range := by
  obtain ⟨u, hu⟩ := isConj_iff.1 h
  obtain ⟨X, hX⟩ := QuotientGroup.mk'_surjective _ (u * φ (cls S) * u⁻¹)
  change cls X = _ at hX
  have hS : cls S * cls S = 1 := by
    rw [← map_mul, show (S * S : SL(2, ℤ)) = -1 by
      ext i j
      fin_cases i <;> fin_cases j <;> decide, cls_neg, map_one]
  have hTS : (cls T * cls S) ^ 3 = 1 := by
    rw [← map_mul, ← map_pow, show ((T * S) ^ 3 : SL(2, ℤ)) = -1 by
      ext i j
      fin_cases i <;> fin_cases j <;> decide, cls_neg, map_one]
  have hX2 : cls (X * X) = 1 := by
    rw [map_mul, hX]
    calc _ = u * φ (cls S * cls S) * u⁻¹ := by rw [map_mul]; group
      _ = 1 := by rw [hS, map_one, mul_one, mul_inv_cancel]
  have hY3 : cls ((T * X) * ((T * X) * (T * X))) = 1 := by
    have e : cls (T * X) = u * φ (cls T * cls S) * u⁻¹ := by
      rw [map_mul, hX, map_mul]
      nth_rewrite 1 [← hu]
      group
    rw [map_mul cls (T * X) (T * X * (T * X)), map_mul cls (T * X) (T * X), e, ← mul_assoc, ← sq,
      ← pow_succ, conj_pow, ← map_pow, hTS, map_one,
      mul_one, mul_inv_cancel]
  have hd := det_entry X
  have eT : T 0 0 = 1 ∧ T 0 1 = 1 ∧ T 1 0 = 0 ∧ T 1 1 = 1 := by decide
  obtain ⟨t1, t2, t3, t4⟩ := eT
  have off : ∀ {A : SL(2, ℤ)}, cls A = 1 → A 0 1 = 0 ∧ A 1 0 = 0 := by
    intro A hA
    rcases cls_eq_one hA with rfl | rfl <;> decide
  obtain ⟨x1, x2⟩ := off hX2
  obtain ⟨-, y2⟩ := off hY3
  simp only [mul_entry, t1, t2, t3, t4] at x1 x2 y2
  have htr : X 0 0 + X 1 1 = 0 := by
    by_contra hne
    have hb : X 0 1 = 0 := by
      have : (X 0 0 + X 1 1) * X 0 1 = 0 := by linear_combination x1
      exact (mul_eq_zero.1 this).resolve_left hne
    have hc : X 1 0 = 0 := by
      have : (X 0 0 + X 1 1) * X 1 0 = 0 := by linear_combination x2
      exact (mul_eq_zero.1 this).resolve_left hne
    rw [hb, zero_mul, sub_zero] at hd
    have hX1 : X = 1 ∨ X = -1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h1, h2, hb, hc]
      · right
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h1, h2, hb, hc]
    have hX1' : cls X = 1 := by
      rcases hX1 with h | h
      · rw [h, map_one]
      · rw [h, cls_neg, map_one]
    rw [hX1'] at hX
    have h1 : φ (cls S) = 1 := by
      have := congrArg (fun y => u⁻¹ * y * u) hX
      simpa [mul_assoc] using this.symm
    rw [map_eq_one_iff _ φ.injective] at h1
    have := (off h1).2
    exact absurd this (by decide)
  have hd2 : X 1 1 = -X 0 0 := by linarith
  rw [hd2] at hd y2
  have hc0 : X 1 0 ≠ 0 := by
    intro h0
    rw [h0] at hd
    nlinarith [sq_nonneg (X 0 0)]
  have hc : X 1 0 * X 1 0 = 1 := by
    have : X 1 0 * (X 1 0 * X 1 0 - 1) = 0 := by
      linear_combination y2 + (X 1 0) * hd
    have := (mul_eq_zero.1 this).resolve_left hc0
    linarith
  have key : ∃ k : ℤ, cls X = cls (upp (.ofAdd k) * S * (upp (.ofAdd k))⁻¹) := by
    have aux : ∀ B : SL(2, ℤ), B 1 0 = 1 → B 1 1 = -B 0 0 →
        B = upp (.ofAdd (B 0 0)) * S * (upp (.ofAdd (B 0 0)))⁻¹ := by
      intro B h1 h2
      have hB := det_entry B
      rw [h1, h2] at hB
      rw [eq_mul_inv_iff_mul_eq]
      ext i j
      rw [mul_entry, mul_entry]
      fin_cases i <;> fin_cases j
      · change B 0 0 * 1 + B 0 1 * 0 = 1 * 0 + B 0 0 * 1
        ring
      · change B 0 0 * B 0 0 + B 0 1 * 1 = 1 * (-1) + B 0 0 * 0
        linarith
      · change B 1 0 * 1 + B 1 1 * 0 = 0 * 0 + 1 * 1
        rw [h1]
        ring
      · change B 1 0 * B 0 0 + B 1 1 * 1 = 0 * (-1) + 1 * 0
        rw [h1, h2]
        ring
    rcases mul_self_eq_one_iff.1 hc with h1 | h1
    · exact ⟨X 0 0, congrArg cls (aux X h1 hd2)⟩
    · refine ⟨-X 0 0, ?_⟩
      rw [← cls_neg X]
      exact congrArg cls (aux (-X) (by change -X 1 0 = 1; rw [h1]; rfl)
        (by change -X 1 1 = - -X 0 0; rw [hd2]))
  obtain ⟨k, hk⟩ := key
  have hTk : Commute (cls (upp (.ofAdd k))) (cls T) := by
    have e : T = upp (.ofAdd 1) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [e]
    exact ((Commute.all _ _).map upp).map cls
  refine ⟨u⁻¹ * cls (upp (.ofAdd k)), ?_⟩
  have hgen : Subgroup.closure {cls S, cls T} = ⊤ := by
    rw [← Set.image_pair, ← MonoidHom.map_closure, SpecialLinearGroup.SL2Z_generators,
      ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact QuotientGroup.mk'_surjective _
  have hom : (MulAut.conj (u⁻¹ * cls (upp (.ofAdd k))) : MulAut PSL(2, ℤ)).toMonoidHom =
      φ.toMonoidHom := by
    refine hom_ext_of_closure hgen ?_ ?_
    · change u⁻¹ * cls (upp (.ofAdd k)) * cls S * (u⁻¹ * cls (upp (.ofAdd k)))⁻¹ = φ (cls S)
      rw [hX, map_mul, map_mul, map_inv] at hk
      have h1 : φ (cls S) = u⁻¹ * (u * φ (cls S) * u⁻¹) * u := by group
      rw [h1, hk]
      group
    · change u⁻¹ * cls (upp (.ofAdd k)) * cls T * (u⁻¹ * cls (upp (.ofAdd k)))⁻¹ = φ (cls T)
      rw [mul_assoc u⁻¹, hTk.eq]
      have h1 : φ (cls T) = u⁻¹ * (u * φ (cls T) * u⁻¹) * u := by group
      rw [h1, hu]
      group
  exact MulEquiv.ext fun x => DFunLike.congr_fun hom x

end Grothendieck.Folder140_2DiscreteLac
