/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_1Modular
import Grothendieck.Attr

/-!
# Folder 140-1, pages 3 and 5: the extensions `Π̃^𝔻_n`, `Π̃_n`, `Π̃°_n`

Page 3 of folder 140-1 takes `Π̃^𝔻_n = ⟨ρ̃, σ̃ ∣ ρ̃ⁿ = σ̃²⟩`, a central extension by `ℤω̃₀`,
`ω̃₀ = ρ̃ⁿ`, of `Π^𝔻_n = ⟨ρ, σ ∣ ρⁿ = σ² = 1⟩`, and the inverse image `Π̃_n` of the kernel `Π_n` of
`Π^𝔻_n → 𝔻_n`. It gives a presentation of `Π̃_n`, introduces the group `Π̃°_n` where the product
`ϖ = ρ̃_{n−1} ⋯ ρ̃₀` is only asked to be central, and writes `Π̃_n` as an amalgamated sum. The
relations between the lifts `ρ̃ᵢ` are in `Folder140_1Groups`. Everything here is for `n ≥ 1`,
except for the definitions.

## Main results

* `piEquiv`, `piEquiv_apply`: `Π̃_n = ⟨ρ̃₀, …, ρ̃_{n−1}, ω̃₀ ∣ ω̃₀ central, ρ̃_{n−1} ⋯ ρ̃₀ = ω̃₀²⟩`;
  the injectivity (`toExt_injective`) comes from an action of `Π̃^𝔻_n` on `Bool × Q`, `Q` a
  semidirect product; the page gives no proof;
* `amalgEquiv`: `Π̃_n ≃ Π̃°_n ∧_{ℤϖ} ℤω̃₀`, `ϖ ↦ ω̃₀²`; `circToPi_injective`, and `index_circ`:
  `Π̃°_n` is of index 2 in `Π̃_n`;
* `ker_piTo0`, `ker_circTo0`, `ker_extToD`, with the surjectivity of the three homomorphisms and
  `w_zpow_injective`, `varpi_zpow_injective`: the three exact sequences of page 3;
* `pi0Equiv`: `Π_n = ⟨ρ₀, …, ρ_{n−1} ∣ ρ_{n−1} ⋯ ρ₀ = 1⟩` is the kernel of `Π^𝔻_n → 𝔻_n`;
  `comap_ker`: `Π̃_n` is its inverse image;
* `piO_normal`: `Π̃°_n` is normal in `Π̃^𝔻_n` for every `n ≥ 1`. Page 5 looks for this and stops
  before the end; the statement and the proof are ours.

## Not formalised

The surfaces and the coverings that the groups come from.

## References

* A. Grothendieck, cote 140-1, pp. 3, 5; `transcripts/140-1/batch-01.fr.tex`;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_1Extensions

open Folder140_1Modular
open Folder140_1Groups (rhoI prodRho)

/-! ## Descending products -/

section Desc

variable {G : Type*} [Group G]

/-- The descending product `f(k − 1) ⋯ f(1)f(0)`. -/
def desc (f : ℕ → G) : ℕ → G
  | 0 => 1
  | k + 1 => f k * desc f k

lemma map_desc {H : Type*} [Group H] (φ : G →* H) (f : ℕ → G) (k : ℕ) :
    φ (desc f k) = desc (fun i => φ (f i)) k := by
  induction k with
  | zero => exact map_one φ
  | succ k ih => rw [desc, map_mul, ih, desc]

lemma desc_shift (f : ℕ → G) (k : ℕ) :
    desc (fun i => f (i + 1)) k * f 0 = f k * desc f k := by
  induction k with
  | zero => simp [desc]
  | succ k ih => rw [desc, mul_assoc, ih, desc]

lemma desc_congr {f g : ℕ → G} (k : ℕ) (h : ∀ i, f i = g i) : desc f k = desc g k := by
  rw [funext h]

/-- A central descending product over a period does not depend on where it starts. -/
lemma desc_rotate (f : ℕ → G) (n : ℕ) (hn : f n = f 0) (hc : Commute (desc f n) (f 0)) :
    desc (fun i => f (i + 1)) n = desc f n := by
  have h := desc_shift f n
  rw [hn, ← hc.eq] at h
  exact mul_right_cancel h

lemma desc_const (f : ℕ → G) {H : Type*} [Group H] (φ : G →* H) (h : H) (hf : ∀ i, φ (f i) = h)
    (k : ℕ) : φ (desc f k) = h ^ k := by
  induction k with
  | zero => simp [desc]
  | succ k ih => rw [desc, map_mul, ih, hf, pow_succ']

end Desc

variable (n : ℕ)

/-! ## The groups -/

/-- The relator of `Π̃^𝔻_n = ⟨ρ̃, σ̃ ∣ ρ̃ⁿ = σ̃²⟩`. -/
def extRels : Set (FreeGroup Bool) := {.of false ^ n * (.of true ^ 2)⁻¹}

/-- `Π̃^𝔻_n = ⟨ρ̃, σ̃ ∣ ρ̃ⁿ = σ̃²⟩`. -/
@[montpellier "140-1, 3"]
abbrev Ext : Type := PresentedGroup (extRels n)

/-- `ρ̃`. -/
def r : Ext n := PresentedGroup.of false

/-- `σ̃`. -/
def s : Ext n := PresentedGroup.of true

lemma r_pow : r n ^ n = s n ^ 2 := by
  have h := pres_rel (R := extRels n) rfl
  rw [map_mul, map_inv, map_pow, map_pow, mul_inv_eq_one] at h
  exact h

/-- The homomorphism from `Π̃^𝔻_n` given by `x`, `y` with `xⁿ = y²`. -/
def extHom {G : Type*} [Group G] (x y : G) (h : x ^ n = y ^ 2) : Ext n →* G :=
  presHom (extRels n) x y (by rintro _ rfl; simp [h])

@[simp] lemma extHom_r {G : Type*} [Group G] (x y : G) (h : x ^ n = y ^ 2) :
    extHom n x y h (r n) = x := presHom_false ..

@[simp] lemma extHom_s {G : Type*} [Group G] (x y : G) (h : x ^ n = y ^ 2) :
    extHom n x y h (s n) = y := presHom_true ..

lemma closure_r_s : Subgroup.closure {r n, s n} = ⊤ := closure_of_bool _

/-- The generators `ρ̃₀, …, ρ̃_{n−1}` (indices modulo `n`) and `ω̃₀`. -/
abbrev Gen : Type := Option (ZMod n)

/-- The relators of `Π̃_n`: `ω̃₀` commutes with the `ρ̃ᵢ`, and `ρ̃_{n−1} ⋯ ρ̃₀ = ω̃₀²`. -/
def piRels : Set (FreeGroup (Gen n)) :=
  {x | (∃ i : ZMod n, x = FreeGroup.of none * FreeGroup.of (some i) *
      (FreeGroup.of (some i) * FreeGroup.of none)⁻¹) ∨
    x = desc (fun i => FreeGroup.of (some (i : ZMod n))) n * (FreeGroup.of none ^ 2)⁻¹}

/-- Page 3: the presented group `⟨ρ̃₀, …, ρ̃_{n−1}, ω̃₀ ∣ ω̃₀ central, ρ̃_{n−1} ⋯ ρ̃₀ = ω̃₀²⟩`. -/
@[montpellier "140-1, 3"]
abbrev PiT : Type := PresentedGroup (piRels n)

/-- The generator `ρ̃ᵢ` of `PiT n`. -/
def g (i : ZMod n) : PiT n := PresentedGroup.of (some i)

/-- The generator `ω̃₀` of `PiT n`. -/
def w : PiT n := PresentedGroup.of none

lemma w_comm (i : ZMod n) : Commute (w n) (g n i) := by
  have h := PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure
    (show _ ∈ piRels n from Or.inl ⟨i, rfl⟩))
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at h
  exact h

lemma desc_g : desc (fun i => g n (i : ZMod n)) n = w n ^ 2 := by
  have h := PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure
    (show _ ∈ piRels n from Or.inr rfl))
  rw [map_mul, map_inv, map_pow, mul_inv_eq_one, map_desc] at h
  exact h

/-- The homomorphism from `PiT n` given by the images of the generators. -/
def piHom {G : Type*} [Group G] (f : ZMod n → G) (c : G) (hc : ∀ i, Commute c (f i))
    (h : desc (fun i => f (i : ZMod n)) n = c ^ 2) : PiT n →* G :=
  PresentedGroup.toGroup (f := fun o : Gen n => o.elim c f) (by
    rintro x (⟨i, rfl⟩ | rfl)
    · rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
      simpa using (hc i).eq
    · rw [map_mul, map_inv, map_pow, map_desc]
      simp [h])

@[simp] lemma piHom_g {G : Type*} [Group G] (f : ZMod n → G) (c : G) (hc : ∀ i, Commute c (f i))
    (h : desc (fun i => f (i : ZMod n)) n = c ^ 2) (i : ZMod n) :
    piHom n f c hc h (g n i) = f i := PresentedGroup.toGroup.of ..

@[simp] lemma piHom_w {G : Type*} [Group G] (f : ZMod n → G) (c : G) (hc : ∀ i, Commute c (f i))
    (h : desc (fun i => f (i : ZMod n)) n = c ^ 2) :
    piHom n f c hc h (w n) = c := PresentedGroup.toGroup.of ..

lemma pi_hom_ext {G : Type*} [Group G] {φ ψ : PiT n →* G} (hg : ∀ i, φ (g n i) = ψ (g n i))
    (hw : φ (w n) = ψ (w n)) : φ = ψ := by
  refine PresentedGroup.ext fun o => ?_
  cases o
  · exact hw
  · exact hg _

lemma closure_g_w : Subgroup.closure (insert (w n) (Set.range (g n))) = ⊤ := by
  rw [← PresentedGroup.closure_range_of (piRels n)]
  congr 1
  ext x
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩
  · rintro ⟨_ | i, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨i, rfl⟩

lemma w_central (x : PiT n) : Commute (w n) x := by
  have hx : x ∈ Subgroup.closure (insert (w n) (Set.range (g n))) := closure_g_w n ▸ trivial
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨i, rfl⟩
    · exact Commute.refl _
    · exact w_comm n i
  | one => exact Commute.one_right _
  | mul y z _ _ hy hz => exact hy.mul_right hz
  | inv y _ hy => exact hy.inv_right

/-! ## The rotation and the auxiliary group -/

/-- The rotation `ρ̃ᵢ ↦ ρ̃ᵢ₊₁` of `PiT n`. -/
def rot (k : ZMod n) : PiT n →* PiT n :=
  piHom n (fun i => g n (i + k)) (w n) (fun _ => w_comm n _) (by
    have key : ∀ m : ℕ, desc (fun i => g n (i + m)) n = w n ^ 2 := by
      intro m
      induction m with
      | zero => simpa using desc_g n
      | succ m ih =>
        have h := desc_rotate (fun i => g n (i + m)) n (by simp) (by
          rw [ih]
          exact (w_central n _).pow_left 2)
        rw [← ih, ← h]
        refine desc_congr _ fun i => ?_
        push_cast
        congr 1
        ring
    rcases n.eq_zero_or_pos with rfl | hn
    · exact desc_g 0
    · have : NeZero n := ⟨hn.ne'⟩
      simpa using key k.val)

@[simp] lemma rot_g (k i : ZMod n) : rot n k (g n i) = g n (i + k) := piHom_g ..

@[simp] lemma rot_w (k : ZMod n) : rot n k (w n) = w n := piHom_w ..

lemma rot_comp (k l : ZMod n) : (rot n k).comp (rot n l) = rot n (l + k) :=
  pi_hom_ext n (fun i => by simp [add_assoc]) (by simp)

lemma rot_zero : rot n 0 = MonoidHom.id _ := pi_hom_ext n (fun i => by simp) (by simp)

/-- The rotation as an automorphism. -/
def rotAut (k : ZMod n) : MulAut (PiT n) :=
  MonoidHom.toMulEquiv (rot n k) (rot n (-k)) (by rw [rot_comp, add_neg_cancel, rot_zero])
    (by rw [rot_comp, neg_add_cancel, rot_zero])

/-- The action of `ℤ` on `PiT n` by rotation. -/
def rotAct : Multiplicative ℤ →* MulAut (PiT n) where
  toFun k := rotAut n (k.toAdd : ZMod n)
  map_one' := by
    ext1 x
    change rot n ((0 : ℤ) : ZMod n) x = x
    rw [Int.cast_zero, rot_zero]
    rfl
  map_mul' k l := by
    ext1 x
    change rot n ((k.toAdd + l.toAdd : ℤ) : ZMod n) x = (rot n _).comp (rot n _) x
    rw [rot_comp, Int.cast_add, add_comm]

/-- The semidirect product of `PiT n` by the rotations. -/
abbrev Semi : Type := PiT n ⋊[rotAct n] Multiplicative ℤ

/-- The generator of the rotations. -/
def t : Semi n := SemidirectProduct.inr (.ofAdd 1)

lemma t_zpow_mul_inl (k : ℤ) (x : PiT n) :
    t n ^ k * SemidirectProduct.inl x = SemidirectProduct.inl (rot n k x) * t n ^ k := by
  have h := SemidirectProduct.inl_aut (φ := rotAct n) (.ofAdd k) x
  have h2 : (SemidirectProduct.inr (.ofAdd k) : Semi n) = t n ^ k := by
    rw [t, ← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
  change (SemidirectProduct.inl (rot n k x) : Semi n) = _ at h
  rw [map_inv, h2] at h
  rw [h, inv_mul_cancel_right]

lemma t_mul_inl (x : PiT n) :
    t n * SemidirectProduct.inl x = SemidirectProduct.inl (rot n 1 x) * t n := by
  simpa using t_zpow_mul_inl n 1 x

/-- The element `tⁿω̃₀⁻¹`, which is central. -/
def z : Semi n := t n ^ n * (SemidirectProduct.inl (w n))⁻¹

lemma inl_w_comm_inl (x : PiT n) :
    Commute (SemidirectProduct.inl (w n) : Semi n) (SemidirectProduct.inl x) :=
  (w_central n x).map SemidirectProduct.inl

lemma inl_w_comm_t : Commute (SemidirectProduct.inl (w n) : Semi n) (t n) := by
  have h := t_mul_inl n (w n)
  rw [rot_w] at h
  exact h.symm

lemma closure_semi : Subgroup.closure
    (insert (t n) (Set.range (SemidirectProduct.inl : PiT n → Semi n))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  refine mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨_, rfl⟩)) ?_
  have : (SemidirectProduct.inr x.right : Semi n) = t n ^ (x.right.toAdd) := by
    rw [t, ← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
    rfl
  rw [this]
  exact zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _

lemma mem_center_semi {x : Semi n} (h1 : Commute x (t n))
    (h2 : ∀ a, Commute x (SemidirectProduct.inl a)) : x ∈ Subgroup.center (Semi n) := by
  rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top, ← closure_semi,
    Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
  rintro y (rfl | ⟨a, rfl⟩)
  · exact h1.symm.eq
  · exact (h2 a).symm.eq

lemma inl_w_central : (SemidirectProduct.inl (w n) : Semi n) ∈ Subgroup.center (Semi n) :=
  mem_center_semi n (inl_w_comm_t n) (inl_w_comm_inl n)

lemma z_central : z n ∈ Subgroup.center (Semi n) := by
  refine mul_mem (mem_center_semi n ((Commute.refl _).pow_left n) fun a => ?_)
    (inv_mem (inl_w_central n))
  have h := t_zpow_mul_inl n n a
  rwa [Int.cast_natCast, ZMod.natCast_self, rot_zero, MonoidHom.id_apply, zpow_natCast] at h

instance : (Subgroup.zpowers (z n)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.2 (z_central n))

/-- The quotient of `Semi n` by `tⁿ = ω̃₀`: the group generated in `Π̃^𝔻_n` by the `ρ̃ᵢ` and
`ρ̃`, of index 2. -/
abbrev Q : Type := Semi n ⧸ Subgroup.zpowers (z n)

/-- The homomorphism `PiT n → Q n`. -/
def toQ : PiT n →* Q n := (QuotientGroup.mk' _).comp SemidirectProduct.inl

/-- The image of the rotation in `Q n`. -/
def tQ : Q n := QuotientGroup.mk' _ (t n)

lemma z_zpow_right (k : ℤ) : ((z n ^ k).right).toAdd = k * n := by
  have : SemidirectProduct.rightHom (z n) = Multiplicative.ofAdd (n : ℤ) := by
    rw [z, map_mul, map_pow, map_inv, SemidirectProduct.rightHom_inl, inv_one, mul_one, t,
      SemidirectProduct.rightHom_inr, ← ofAdd_nsmul]
    simp
  change (SemidirectProduct.rightHom (z n ^ k)).toAdd = _
  rw [map_zpow, this, ← ofAdd_zsmul]
  simp [mul_comm]

lemma toQ_injective (hn : n ≠ 0) : Function.Injective (toQ n) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq_one_iff _).1 hx)
  have h := z_zpow_right n k
  rw [hk, SemidirectProduct.right_inl, toAdd_one] at h
  have hk0 : k = 0 := by
    rcases mul_eq_zero.1 h.symm with h | h
    · exact h
    · exact absurd (Int.natCast_eq_zero.1 h) hn
  rw [hk0, zpow_zero] at hk
  exact SemidirectProduct.inl_injective (hk.symm.trans (map_one _).symm)

lemma tQ_mul (x : PiT n) : tQ n * toQ n x = toQ n (rot n 1 x) * tQ n :=
  congrArg (QuotientGroup.mk' _) (t_mul_inl n x)

lemma tQ_pow : tQ n ^ n = toQ n (w n) := by
  have h : QuotientGroup.mk' (Subgroup.zpowers (z n)) (z n) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  have h2 : tQ n ^ n * (toQ n (w n))⁻¹ = 1 := h
  exact mul_inv_eq_one.1 h2

lemma toQ_w_central (x : Q n) : Commute (toQ n (w n)) x := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact congrArg (QuotientGroup.mk' _) (Subgroup.mem_center_iff.1 (inl_w_central n) y).symm

/-- The image of `σ̃ρ̃σ̃⁻¹ = ρ̃₀ρ̃⁻¹`. -/
def tQ' : Q n := toQ n (g n 0) * (tQ n)⁻¹

lemma tQ_inv_mul (i : ZMod n) :
    (tQ n)⁻¹ * toQ n (g n i) = toQ n (g n (i - 1)) * (tQ n)⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, tQ_mul, rot_g, sub_add_cancel, mul_inv_cancel_right]

lemma tQ'_pow_aux (k : ℕ) :
    tQ' n ^ k = toQ n (desc (fun i => g n (i - k + 1)) k) * (tQ n)⁻¹ ^ k := by
  have hinv : ∀ (f : ℕ → ZMod n) (m : ℕ), (tQ n)⁻¹ * toQ n (desc (fun i => g n (f i)) m) =
      toQ n (desc (fun i => g n (f i - 1)) m) * (tQ n)⁻¹ := by
    intro f m
    induction m with
    | zero => simp [desc]
    | succ m ih =>
      rw [desc, map_mul, ← mul_assoc, tQ_inv_mul, mul_assoc, ih, desc, map_mul, mul_assoc]
  induction k with
  | zero => simp [desc]
  | succ k ih =>
    have e1 : ((k : ℕ) : ZMod n) - ((k + 1 : ℕ) : ZMod n) + 1 = 0 := by
      push_cast
      ring
    have e2 : desc (fun i : ℕ => g n ((i : ZMod n) - k + 1 - 1)) k =
        desc (fun i : ℕ => g n (i - ((k + 1 : ℕ) : ZMod n) + 1)) k := by
      refine desc_congr _ fun i => congrArg (g n) ?_
      push_cast
      ring
    rw [pow_succ', ih, tQ', mul_assoc, ← mul_assoc _ (toQ n _),
      hinv (fun i : ℕ => (i - k + 1 : ZMod n)), desc, map_mul, pow_succ', mul_assoc, mul_assoc,
      e1, e2]

lemma tQ'_pow : tQ' n ^ n = toQ n (w n) := by
  rw [tQ'_pow_aux, inv_pow, tQ_pow, mul_inv_eq_iff_eq_mul, ← sq, ← map_pow]
  refine congrArg (toQ n) ?_
  have h := desc_rotate (fun i : ℕ => g n (i : ZMod n)) n (by simp) (by
    rw [desc_g]
    exact (w_central n _).pow_left 2)
  rw [← desc_g, ← h]
  refine desc_congr _ fun i => ?_
  simp

/-! ## The action of `Π̃^𝔻_n` -/

/-- The action of `ρ̃` on `Bool × Q n`: by `ρ̃` on the first copy, by `σ̃⁻¹ρ̃σ̃` on the other. -/
def actR : Equiv.Perm (Bool × Q n) :=
  Equiv.prodShear (Equiv.refl _) fun b => Equiv.mulLeft (cond b (tQ' n) (tQ n))

/-- The action of `σ̃` on `Bool × Q n`: it exchanges the copies, and `σ̃² = ω̃₀`. -/
def actS : Equiv.Perm (Bool × Q n) where
  toFun p := (!p.1, cond p.1 (toQ n (w n)) 1 * p.2)
  invFun p := (!p.1, (cond p.1 1 (toQ n (w n)))⁻¹ * p.2)
  left_inv := by rintro ⟨_ | _, x⟩ <;> simp
  right_inv := by rintro ⟨_ | _, x⟩ <;> simp

lemma actR_pow (k : ℕ) (b : Bool) (x : Q n) :
    (actR n ^ k) (b, x) = (b, cond b (tQ' n) (tQ n) ^ k * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', mul_assoc]
    rfl

lemma act_rel : actR n ^ n = actS n ^ 2 := by
  ext1 ⟨b, x⟩
  rw [actR_pow, sq, Equiv.Perm.mul_apply]
  cases b
  · simp [actS, tQ_pow]
  · simp [actS, tQ'_pow]

/-- The action of `Π̃^𝔻_n` on `Bool × Q n`. -/
def act : Ext n →* Equiv.Perm (Bool × Q n) := extHom n (actR n) (actS n) (act_rel n)

/-! ## The homomorphism `PiT n → Π̃^𝔻_n` -/

lemma w0_commute (x : Ext n) : Commute (r n ^ n) x := by
  have hx : x ∈ Subgroup.closure {r n, s n} := closure_r_s n ▸ trivial
  have h := Folder140_1Groups.rho_pow_commute_sigma (r n) (s n) n (r_pow n)
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact h.2
    · exact h.1
  | one => exact Commute.one_right _
  | mul y z _ _ hy hz => exact hy.mul_right hz
  | inv y _ hy => exact hy.inv_right

lemma prodRho_eq_desc (k : ℕ) : prodRho (r n) (s n) k = desc (rhoI (r n) (s n)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prodRho, ih, desc]

lemma rhoI_mod (i j : ℕ) (h : (i : ZMod n) = j) :
    rhoI (r n) (s n) i = rhoI (r n) (s n) j := by
  have key : ∀ i k : ℕ, rhoI (r n) (s n) (i + n * k) = rhoI (r n) (s n) i := by
    intro i k
    have hc : Commute (r n ^ (n * k)) (Folder140_1Groups.rho0 (r n) (s n)) := by
      rw [pow_mul]
      exact (w0_commute n _).pow_left k
    rw [rhoI, pow_add, mul_inv_rev, mul_assoc (r n ^ i), hc.eq, rhoI]
    group
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.mod_add_div i n, key, h, ← key _ (j / n), Nat.mod_add_div]

/-- The lifts `ρ̃ᵢ = ρ̃ⁱρ̃₀ρ̃⁻ⁱ`, with `ρ̃₀ = σ̃ρ̃σ̃⁻¹ρ̃`, for `i` modulo `n`. -/
@[montpellier "140-1, 3"]
def lifts (i : ZMod n) : Ext n := rhoI (r n) (s n) i.val

lemma lifts_natCast [NeZero n] (i : ℕ) : lifts n i = rhoI (r n) (s n) i :=
  rhoI_mod n _ _ (by simp)

lemma desc_lifts [NeZero n] : desc (fun i => lifts n (i : ZMod n)) n = (r n ^ n) ^ 2 := by
  rw [desc_congr n (lifts_natCast n), ← Folder140_1Groups.prod_rhoI _ _ _ (r_pow n),
    prodRho_eq_desc]

variable [NeZero n]

/-- The homomorphism from the presented group to `Π̃^𝔻_n`, with values the `ρ̃ᵢ` and
`ω̃₀ = ρ̃ⁿ`. -/
def toExt : PiT n →* Ext n :=
  piHom n (lifts n) (r n ^ n) (fun _ => w0_commute n _) (desc_lifts n)

lemma act_toExt (x : PiT n) (c : Q n) : act n (toExt n x) (false, c) = (false, toQ n x * c) := by
  have hx : x ∈ Subgroup.closure (insert (w n) (Set.range (g n))) := closure_g_w n ▸ trivial
  have hr : ∀ (k : ℕ) (c : Q n), act n (r n ^ k) (false, c) = (false, tQ n ^ k * c) := by
    intro k c
    rw [map_pow, act, extHom_r, actR_pow]
    rfl
  have hr' : ∀ (k : ℕ) (c : Q n), act n (r n ^ k)⁻¹ (false, c) = (false, (tQ n ^ k)⁻¹ * c) := by
    intro k c
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hr, mul_inv_cancel_left]
  have h0 : ∀ c : Q n, act n (Folder140_1Groups.rho0 (r n) (s n)) (false, c) =
      (false, toQ n (g n 0) * c) := by
    intro c
    have e1 : act n (s n)⁻¹ (false, tQ n * c) = (true, (toQ n (w n))⁻¹ * (tQ n * c)) := by
      rw [map_inv, act, extHom_s]
      rfl
    rw [Folder140_1Groups.rho0, map_mul, map_mul, map_mul]
    simp only [Equiv.Perm.mul_apply]
    have h1 := hr 1 c
    rw [pow_one, pow_one] at h1
    rw [h1, e1, act, extHom_r, extHom_s]
    change ((false, _) : Bool × Q n) = _
    congr 1
    change toQ n (w n) * (tQ' n * ((toQ n (w n))⁻¹ * (tQ n * c))) = _
    rw [← mul_assoc (tQ' n), ← ((toQ_w_central n (tQ' n)).inv_left).eq, mul_assoc,
      mul_inv_cancel_left, tQ', mul_assoc, inv_mul_cancel_left]
  have hp : ∀ (k : ℕ) (a : PiT n), tQ n ^ k * toQ n a * (tQ n ^ k)⁻¹ = toQ n (rot n k a) := by
    intro k
    induction k with
    | zero => intro a; simp [rot_zero]
    | succ k ih =>
      intro a
      have : tQ n ^ (k + 1) * toQ n a * (tQ n ^ (k + 1))⁻¹ =
          tQ n * (tQ n ^ k * toQ n a * (tQ n ^ k)⁻¹) * (tQ n)⁻¹ := by
        rw [pow_succ']
        group
      rw [this, ih, tQ_mul, mul_inv_cancel_right, Nat.cast_succ, ← rot_comp]
      rfl
  induction hx using Subgroup.closure_induction generalizing c with
  | mem y hy =>
    rcases hy with rfl | ⟨i, rfl⟩
    · rw [toExt, piHom_w, hr, tQ_pow]
    · rw [toExt, piHom_g, lifts, rhoI, map_mul, map_mul, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, hr', h0, hr, ← mul_assoc, ← mul_assoc, hp, rot_g, zero_add,
        ZMod.natCast_zmod_val]
  | one => simp
  | mul y z _ _ hy hz => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hz, hy, map_mul, mul_assoc]
  | inv y _ hy =>
    rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, hy, map_inv, mul_inv_cancel_left]

/-- The `ρ̃ᵢ` and `ω̃₀` satisfy in `Π̃^𝔻_n` no other relation than those of the presentation. -/
lemma toExt_injective : Function.Injective (toExt n) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h := act_toExt n x 1
  rw [hx, map_one, mul_one] at h
  exact toQ_injective n (NeZero.ne n) ((Prod.ext_iff.1 h).2.symm.trans (map_one _).symm)

/-! ## `Π̃_n` as the inverse image of `Π_n` in `Π̃^𝔻_n` -/

omit [NeZero n] in
/-- The homomorphism from the dihedral group given by `xⁿ = 1`, `y² = 1`, `yxy⁻¹ = x⁻¹`; for
`n = 0`, from the infinite dihedral group. -/
def dihHom {G : Type*} [Group G] (x y : G) (hx : x ^ n = 1) (hy : y ^ 2 = 1)
    (h : y * x * y⁻¹ = x⁻¹) : DihedralGroup n →* G :=
  have hyx : ∀ i, zmodHom n x hx i * y = y * (zmodHom n x hx i)⁻¹ := by
    intro i
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd i)
    have hi : i = Multiplicative.ofAdd 1 ^ k := by
      rw [← ofAdd_zsmul, zsmul_one, hk]
      rfl
    have hy' : y⁻¹ = y := inv_eq_of_mul_eq_one_left (by rw [← sq, hy])
    rw [hi, map_zpow, zmodHom_ofAdd_one, ← inv_zpow, ← h, conj_zpow, hy', ← mul_assoc,
      ← mul_assoc, ← sq, hy, one_mul]
  { toFun := fun g => match g with
      | .r i => zmodHom n x hx (.ofAdd i)
      | .sr i => y * zmodHom n x hx (.ofAdd i)
    map_one' := map_one _
    map_mul' := by
      rintro (i | i) (j | j)
      · exact map_mul (zmodHom n x hx) (.ofAdd i) (.ofAdd j)
      · change y * zmodHom n x hx (.ofAdd (j - i)) = zmodHom n x hx (.ofAdd i) * (y * _)
        rw [← mul_assoc, hyx, mul_assoc, sub_eq_neg_add, ofAdd_add, map_mul, ofAdd_neg, map_inv]
      · change y * zmodHom n x hx (.ofAdd (i + j)) = y * _ * _
        rw [mul_assoc, ofAdd_add, map_mul]
      · change zmodHom n x hx (.ofAdd (j - i)) = y * _ * (y * _)
        rw [mul_assoc, ← mul_assoc _ y, hyx, ← mul_assoc, ← mul_assoc, ← sq, hy, one_mul,
          sub_eq_neg_add, ofAdd_add, map_mul, ofAdd_neg, map_inv] }

omit [NeZero n] in
@[simp] lemma dihHom_r {G : Type*} [Group G] (x y : G) (hx : x ^ n = 1) (hy : y ^ 2 = 1)
    (h : y * x * y⁻¹ = x⁻¹) : dihHom n x y hx hy h (.r 1) = x := zmodHom_ofAdd_one n x hx

omit [NeZero n] in
@[simp] lemma dihHom_sr {G : Type*} [Group G] (x y : G) (hx : x ^ n = 1) (hy : y ^ 2 = 1)
    (h : y * x * y⁻¹ = x⁻¹) : dihHom n x y hx hy h (.sr 0) = y := by
  change y * zmodHom n x hx 1 = y
  rw [map_one, mul_one]

omit [NeZero n] in
/-- The homomorphism `Π̃^𝔻_n → 𝔻_n`, `ρ̃` going to the rotation `r 1` and `σ̃` to the reflection
`sr 0`. -/
def toD : Ext n →* DihedralGroup n :=
  extHom n (.r 1) (.sr 0) (by rw [DihedralGroup.r_one_pow_n, sq, DihedralGroup.sr_mul_self])

omit [NeZero n] in
lemma r_inv_conj (x : Ext n) : (s n)⁻¹ * x * s n = s n * x * (s n)⁻¹ := by
  have h := (w0_commute n x).eq
  rw [r_pow, sq] at h
  calc _ = (s n)⁻¹ * (x * (s n * s n)) * (s n)⁻¹ := by group
    _ = _ := by rw [← h]; group

omit [NeZero n] in
/-- A subgroup of `Π̃^𝔻_n` generated by a set whose conjugates by `ρ̃`, `ρ̃⁻¹`, `σ̃` it contains
is normal. -/
lemma normal_of_conj (T : Set (Ext n)) (h1 : ∀ x ∈ T, r n * x * (r n)⁻¹ ∈ Subgroup.closure T)
    (h2 : ∀ x ∈ T, (r n)⁻¹ * x * r n ∈ Subgroup.closure T)
    (h3 : ∀ x ∈ T, s n * x * (s n)⁻¹ ∈ Subgroup.closure T) : (Subgroup.closure T).Normal := by
  have key : ∀ a : Ext n, (∀ x ∈ T, a * x * a⁻¹ ∈ Subgroup.closure T) →
      ∀ x ∈ Subgroup.closure T, a * x * a⁻¹ ∈ Subgroup.closure T := by
    intro a ha x hx
    have : Subgroup.closure T ≤ (Subgroup.closure T).comap (MulAut.conj a).toMonoidHom :=
      (Subgroup.closure_le _).2 ha
    exact this hx
  have k1 := key (r n) h1
  have k2 := key (r n)⁻¹ (by simpa using h2)
  have k3 := key (s n) h3
  have all : ∀ a : Ext n, (∀ x ∈ Subgroup.closure T, a * x * a⁻¹ ∈ Subgroup.closure T) ∧
      ∀ x ∈ Subgroup.closure T, a⁻¹ * x * a⁻¹⁻¹ ∈ Subgroup.closure T := by
    intro a
    have ha : a ∈ Subgroup.closure {r n, s n} := closure_r_s n ▸ trivial
    induction ha using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact ⟨k1, k2⟩
      · refine ⟨k3, fun x hx => ?_⟩
        rw [inv_inv, r_inv_conj]
        exact k3 x hx
    | one => simp
    | mul y z _ _ hy hz =>
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have := hy.1 _ (hz.1 x hx)
        simpa [mul_assoc] using this
      · have := hz.2 _ (hy.2 x hx)
        simpa [mul_assoc] using this
    | inv y _ hy => exact ⟨hy.2, by simpa using hy.1⟩
  exact ⟨fun x hx a => (all a).1 x hx⟩

lemma conj_lifts (i : ZMod n) : r n * lifts n i * (r n)⁻¹ = lifts n (i + 1) := by
  have h : lifts n (i + 1) = rhoI (r n) (s n) (i.val + 1) := by
    rw [← lifts_natCast]
    simp
  rw [h, lifts, rhoI, rhoI, pow_succ']
  group

lemma conj_lifts' (i : ZMod n) : (r n)⁻¹ * lifts n i * r n = lifts n (i - 1) := by
  have h := conj_lifts n (i - 1)
  rw [sub_add_cancel] at h
  rw [← h]
  group

/-- `Π̃°_n`, the subgroup of `Π̃^𝔻_n` generated by the `ρ̃ᵢ`. -/
def piO : Subgroup (Ext n) := Subgroup.closure (Set.range (lifts n))

omit [NeZero n] in
lemma lifts_mem (i : ZMod n) : lifts n i ∈ piO n := Subgroup.subset_closure ⟨i, rfl⟩

omit [NeZero n] in
lemma lifts_zero : lifts n 0 = Folder140_1Groups.rho0 (r n) (s n) := by
  rw [lifts, ZMod.val_zero, rhoI]
  simp

lemma conj_s_lifts (i : ZMod n) : s n * lifts n i * (s n)⁻¹ ∈ piO n := by
  have hr : ∀ x ∈ piO n, (r n)⁻¹ * x * r n ∈ piO n := by
    intro x hx
    have : piO n ≤ (piO n).comap (MulAut.conj (r n)⁻¹).toMonoidHom := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨j, rfl⟩
      change (r n)⁻¹ * lifts n j * (r n)⁻¹⁻¹ ∈ piO n
      rw [inv_inv, conj_lifts']
      exact lifts_mem n _
    have h := this hx
    change (r n)⁻¹ * x * (r n)⁻¹⁻¹ ∈ piO n at h
    rwa [inv_inv] at h
  have key : ∀ k : ℕ, s n * lifts n (k : ZMod n) * (s n)⁻¹ ∈ piO n := by
    intro k
    induction k with
    | zero =>
      have hc := (w0_commute n (r n * (s n)⁻¹)).eq
      rw [r_pow, sq] at hc
      have h1 : s n * lifts n 0 * (s n)⁻¹ = lifts n (0 + 1) := by
        rw [← conj_lifts, lifts_zero, Folder140_1Groups.rho0]
        calc _ = s n * s n * (r n * (s n)⁻¹) * r n * (s n)⁻¹ := by group
          _ = r n * (s n * r n * (s n)⁻¹) := by rw [hc]; group
          _ = _ := by group
      rw [Nat.cast_zero, h1]
      exact lifts_mem n _
    | succ k ih =>
      have h1 : s n * lifts n ((k + 1 : ℕ) : ZMod n) * (s n)⁻¹ = lifts n 0 *
          ((r n)⁻¹ * (s n * lifts n (k : ZMod n) * (s n)⁻¹) * r n) * (lifts n 0)⁻¹ := by
        rw [Nat.cast_succ, ← conj_lifts, lifts_zero, Folder140_1Groups.rho0]
        group
      rw [h1]
      exact mul_mem (mul_mem (lifts_mem n 0) (hr _ ih)) (inv_mem (lifts_mem n 0))
  simpa using key i.val

/-- `Π̃°_n`, the subgroup generated by the `ρ̃ᵢ`, is normal in `Π̃^𝔻_n`, for every `n ≥ 1`: page 5
asks whether it is invariant by `σ̃`, sees that it is by `ρ̃`, and computes the first two cases of
`σ̃⁻¹(ρ̃ᵢ)`. The proof is ours. -/
theorem piO_normal : (piO n).Normal := by
  refine normal_of_conj n _ ?_ ?_ ?_ <;> rintro _ ⟨i, rfl⟩
  · rw [conj_lifts]
    exact lifts_mem n _
  · rw [conj_lifts']
    exact lifts_mem n _
  · exact conj_s_lifts n i

@[simp] lemma toExt_g (i : ZMod n) : toExt n (g n i) = lifts n i := piHom_g ..

@[simp] lemma toExt_w : toExt n (w n) = r n ^ n := piHom_w ..

lemma toExt_range :
    (toExt n).range = Subgroup.closure (insert (r n ^ n) (Set.range (lifts n))) := by
  rw [MonoidHom.range_eq_map, ← closure_g_w, MonoidHom.map_closure, Set.image_insert_eq, toExt_w,
    ← Set.range_comp]
  congr 2
  ext1 x
  simp [Function.comp_def]

lemma toExt_range_normal : (toExt n).range.Normal := by
  rw [toExt_range]
  have hle : piO n ≤ Subgroup.closure (insert (r n ^ n) (Set.range (lifts n))) :=
    Subgroup.closure_mono (Set.subset_insert _ _)
  have hw : r n ^ n ∈ Subgroup.closure (insert (r n ^ n) (Set.range (lifts n))) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  refine normal_of_conj n _ ?_ ?_ ?_ <;> rintro x (rfl | ⟨i, rfl⟩)
  · rwa [← (w0_commute n _).eq, mul_inv_cancel_right]
  · rw [conj_lifts]
    exact hle (lifts_mem n _)
  · rwa [mul_assoc, (w0_commute n _).eq, inv_mul_cancel_left]
  · rw [conj_lifts']
    exact hle (lifts_mem n _)
  · rwa [← (w0_commute n _).eq, mul_inv_cancel_right]
  · exact hle (conj_s_lifts n i)

omit [NeZero n] in
lemma toD_lifts (i : ZMod n) : toD n (lifts n i) = 1 := by
  have h0 : toD n (Folder140_1Groups.rho0 (r n) (s n)) = 1 := by
    rw [Folder140_1Groups.rho0]
    simp only [map_mul, map_inv, toD, extHom_r, extHom_s]
    rw [inv_eq_of_mul_eq_one_left (DihedralGroup.sr_mul_self 0)]
    simp
  rw [lifts, rhoI, map_mul, map_mul, h0, mul_one, map_inv, mul_inv_cancel]

lemma range_eq_ker : (toExt n).range = (toD n).ker := by
  apply le_antisymm
  · rw [toExt_range, Subgroup.closure_le]
    rintro x (rfl | ⟨i, rfl⟩)
    · change toD n (r n ^ n) = 1
      rw [map_pow, toD, extHom_r, DihedralGroup.r_one_pow_n]
    · exact toD_lifts n i
  · have := toExt_range_normal n
    let π := QuotientGroup.mk' (toExt n).range
    have hw : π (r n ^ n) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨w n, toExt_w n⟩
    have h0 : π (Folder140_1Groups.rho0 (r n) (s n)) = 1 :=
      (QuotientGroup.eq_one_iff _).2 ⟨g n 0, by rw [toExt_g, lifts_zero]⟩
    let q : DihedralGroup n →* Ext n ⧸ (toExt n).range :=
      dihHom n (π (r n)) (π (s n)) (by rw [← map_pow, hw]) (by rw [← map_pow, ← r_pow, hw]) (by
        rw [Folder140_1Groups.rho0, map_mul, map_mul, map_mul, map_inv] at h0
        exact eq_inv_of_mul_eq_one_left h0)
    have hq : q.comp (toD n) = π := by
      refine hom_ext_of_closure (closure_r_s n) ?_ ?_
      · simp [q, toD]
      · simp [q, toD]
    intro x hx
    have h := DFunLike.congr_fun hq x
    rw [MonoidHom.comp_apply, show toD n x = 1 from hx, map_one] at h
    exact (QuotientGroup.eq_one_iff _).1 h.symm

/-- Page 3: `Π̃_n`, the inverse image of `Π_n` in `Π̃^𝔻_n`, has the presentation
`⟨ρ̃₀, …, ρ̃_{n−1}, ω̃₀ ∣ ω̃₀ central, ρ̃_{n−1} ⋯ ρ̃₀ = ω̃₀²⟩`. Here `Π_n` is the kernel of
`Π^𝔻_n → 𝔻_n`, so that `Π̃_n` is that of `Π̃^𝔻_n → 𝔻_n`. -/
@[montpellier "140-1, 3"]
def piEquiv : PiT n ≃* (toD n).ker :=
  (MonoidHom.ofInjective (toExt_injective n)).trans (MulEquiv.subgroupCongr (range_eq_ker n))

/-- `piEquiv` sends the generators to the lifts `ρ̃ᵢ` and to `ω̃₀ = ρ̃ⁿ`. -/
@[montpellier "140-1, 3"]
theorem piEquiv_apply :
    (∀ i, (piEquiv n (g n i) : Ext n) = lifts n i) ∧ (piEquiv n (w n) : Ext n) = r n ^ n :=
  ⟨toExt_g n, toExt_w n⟩

/-! ## `Π̃°_n` and the amalgamated sum -/

section Circ

omit [NeZero n]

/-- The relators of `Π̃°_n`: the product `ρ̃_{n−1} ⋯ ρ̃₀` commutes with the `ρ̃ᵢ`. -/
def circRels : Set (FreeGroup (ZMod n)) :=
  {x | ∃ j : ZMod n, x = desc (fun i => FreeGroup.of (i : ZMod n)) n * FreeGroup.of j *
    (FreeGroup.of j * desc (fun i => FreeGroup.of (i : ZMod n)) n)⁻¹}

/-- Page 3: `Π̃°_n = ⟨ρ̃₀, …, ρ̃_{n−1} ∣ ρ̃_{n−1} ⋯ ρ̃₀ central⟩`. -/
@[montpellier "140-1, 3"]
abbrev Circ : Type := PresentedGroup (circRels n)

/-- The generator `ρ̃ᵢ` of `Circ n`. -/
def gO (i : ZMod n) : Circ n := PresentedGroup.of i

/-- `ϖ = ρ̃_{n−1} ⋯ ρ̃₀` in `Circ n`. -/
@[montpellier "140-1, 3"]
def varpi : Circ n := desc (fun i => gO n (i : ZMod n)) n

lemma varpi_comm (i : ZMod n) : Commute (varpi n) (gO n i) := by
  have h := PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure
    (show _ ∈ circRels n from ⟨i, rfl⟩))
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_desc] at h
  exact h

/-- The homomorphism from `Circ n` given by the images of the generators. -/
def circHom {G : Type*} [Group G] (f : ZMod n → G)
    (h : ∀ j, Commute (desc (fun i => f (i : ZMod n)) n) (f j)) : Circ n →* G :=
  PresentedGroup.toGroup (f := f) (by
    rintro x ⟨j, rfl⟩
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_desc]
    simpa using (h j).eq)

@[simp] lemma circHom_g {G : Type*} [Group G] (f : ZMod n → G)
    (h : ∀ j, Commute (desc (fun i => f (i : ZMod n)) n) (f j)) (i : ZMod n) :
    circHom n f h (gO n i) = f i := PresentedGroup.toGroup.of ..

lemma circ_hom_ext {G : Type*} [Group G] {φ ψ : Circ n →* G}
    (h : ∀ i, φ (gO n i) = ψ (gO n i)) : φ = ψ := PresentedGroup.ext h

lemma varpi_central : varpi n ∈ Subgroup.center (Circ n) := by
  rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top,
    ← PresentedGroup.closure_range_of (circRels n), Subgroup.centralizer_closure,
    Subgroup.mem_centralizer_iff]
  rintro _ ⟨i, rfl⟩
  exact (varpi_comm n i).symm.eq

/-- The homomorphism `Π̃°_n → Π̃_n`. -/
def circToPi : Circ n →* PiT n := circHom n (g n) fun j => by
  rw [desc_g]
  exact (w_comm n j).pow_left 2

@[simp] lemma circToPi_g (i : ZMod n) : circToPi n (gO n i) = g n i := circHom_g ..

lemma circToPi_varpi : circToPi n (varpi n) = w n ^ 2 := by
  rw [varpi, map_desc, ← desc_g]
  exact desc_congr _ fun i => circToPi_g n i

/-- The element `(ϖ, ω̃₀⁻²)` of `Π̃°_n × ℤω̃₀`. -/
def amalgRel : Circ n × Multiplicative ℤ := (varpi n, .ofAdd (-2))

lemma amalgRel_central : amalgRel n ∈ Subgroup.center (Circ n × Multiplicative ℤ) := by
  rw [Subgroup.mem_center_iff]
  rintro ⟨x, k⟩
  exact Prod.ext (Subgroup.mem_center_iff.1 (varpi_central n) x) (mul_comm _ _)

instance : (Subgroup.zpowers (amalgRel n)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.2 (amalgRel_central n))

/-- The amalgamated sum `Π̃°_n ∧_{ℤϖ} ℤω̃₀` of page 3, `ϖ ↦ ω̃₀²`: the quotient of the product
`Π̃°_n × ℤω̃₀` by `(ϖ, ω̃₀⁻²)`, as for central extensions, and not a quotient of the free
product. -/
@[montpellier "140-1, 3"]
abbrev Amalg : Type := (Circ n × Multiplicative ℤ) ⧸ Subgroup.zpowers (amalgRel n)

/-- The homomorphism from the amalgamated sum to `Π̃_n`. -/
def amalgTo : Amalg n →* PiT n :=
  QuotientGroup.lift _ (MonoidHom.noncommCoprod (circToPi n) (zpowersHom _ (w n))
    fun x k => ((w_central n (circToPi n x)).zpow_left k.toAdd).symm) (by
      rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
      change circToPi n (varpi n) * w n ^ (-2 : ℤ) = 1
      rw [circToPi_varpi, zpow_neg]
      exact mul_inv_cancel _)

lemma mk_varpi : (QuotientGroup.mk' (Subgroup.zpowers (amalgRel n))) (varpi n, 1) =
    QuotientGroup.mk' _ (1, .ofAdd 1) ^ 2 := by
  rw [← map_pow]
  refine (QuotientGroup.eq.2 ?_).symm
  refine Subgroup.mem_zpowers_iff.2 ⟨1, ?_⟩
  rw [zpow_one]
  exact Prod.ext (by simp [amalgRel]) rfl

/-- The homomorphism from `Π̃_n` to the amalgamated sum. -/
def amalgFrom : PiT n →* Amalg n :=
  piHom n (fun i => QuotientGroup.mk' _ (gO n i, 1)) (QuotientGroup.mk' _ (1, .ofAdd 1))
    (fun i => (show Commute ((1 : Circ n), Multiplicative.ofAdd (1 : ℤ)) (gO n i, 1) from
      Prod.ext (by simp) (by simp)).map (QuotientGroup.mk' _)) (by
      rw [← mk_varpi, varpi]
      have h : ∀ k : ℕ, QuotientGroup.mk' (Subgroup.zpowers (amalgRel n))
          (desc (fun i => gO n (i : ZMod n)) k, 1) =
          desc (fun i => QuotientGroup.mk' _ (gO n (i : ZMod n), 1)) k := fun k =>
        map_desc ((QuotientGroup.mk' (Subgroup.zpowers (amalgRel n))).comp
          (MonoidHom.inl _ _)) _ k
      exact (h n).symm)

/-- Page 3: `Π̃_n ≃ Π̃°_n ∧_{ℤϖ} ℤω̃₀`, with `ϖ ↦ ω̃₀²`. -/
@[montpellier "140-1, 3"]
def amalgEquiv : Amalg n ≃* PiT n :=
  MonoidHom.toMulEquiv (amalgTo n) (amalgFrom n)
    (by
      refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun ⟨x, k⟩ => ?_)
      have h1 : ((amalgFrom n).comp (circToPi n)) =
          (QuotientGroup.mk' (Subgroup.zpowers (amalgRel n))).comp (MonoidHom.inl _ _) :=
        circ_hom_ext n fun i => by simp [amalgFrom]
      have h2 : amalgFrom n (w n ^ k.toAdd) =
          QuotientGroup.mk' (Subgroup.zpowers (amalgRel n)) (1, k) := by
        rw [map_zpow, amalgFrom, piHom_w, ← map_zpow]
        congr 1
        exact Prod.ext (one_zpow _) (by
          change Multiplicative.ofAdd (1 : ℤ) ^ k.toAdd = k
          rw [← ofAdd_zsmul, zsmul_one, Int.cast_id]
          rfl)
      change amalgFrom n (circToPi n x * w n ^ k.toAdd) = QuotientGroup.mk' _ (x, k)
      rw [map_mul, h2, ← MonoidHom.comp_apply, h1, MonoidHom.comp_apply, ← map_mul]
      congr 1
      exact Prod.ext (mul_one _) (one_mul _))
    (by
      refine pi_hom_ext n (fun i => ?_) ?_
      · rw [MonoidHom.comp_apply, amalgFrom, piHom_g]
        change circToPi n (gO n i) * w n ^ (0 : ℤ) = _
        rw [zpow_zero, mul_one, circToPi_g]
        rfl
      · rw [MonoidHom.comp_apply, amalgFrom, piHom_w]
        change circToPi n 1 * w n ^ (1 : ℤ) = _
        rw [map_one, one_mul, zpow_one]
        rfl)

/-- `Π̃°_n` is a subgroup of `Π̃_n`. -/
theorem circToPi_injective : Function.Injective (circToPi n) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h : amalgEquiv n (QuotientGroup.mk' _ (x, 1)) = 1 := by
    change circToPi n x * w n ^ (0 : ℤ) = 1
    rw [hx, zpow_zero, mul_one]
  rw [map_eq_one_iff _ (amalgEquiv n).injective] at h
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq_one_iff _).1 h)
  have h2 : Multiplicative.ofAdd (-2 : ℤ) ^ k = 1 := congrArg Prod.snd hk
  rw [← ofAdd_zsmul, ofAdd_eq_one] at h2
  have h3 : k = 0 := by simpa using h2
  rw [h3, zpow_zero] at hk
  exact (congrArg Prod.fst hk).symm

/-- The parity of the exponent of `ω̃₀`. -/
def parity : PiT n →* Multiplicative (ZMod 2) :=
  piHom n (fun _ => 1) (.ofAdd 1) (fun _ => Commute.one_right _) (by
    have h : ∀ k : ℕ, desc (fun _ => (1 : Multiplicative (ZMod 2))) k = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [desc, ih, mul_one]
    rw [h]
    decide)

lemma circToPi_range : (circToPi n).range = (parity n).ker := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have h : (parity n).comp (circToPi n) = 1 := circ_hom_ext n fun i => by simp [parity]
    exact DFunLike.congr_fun h y
  · intro hx
    obtain ⟨y, rfl⟩ := (amalgEquiv n).surjective x
    obtain ⟨⟨y, k⟩, rfl⟩ := QuotientGroup.mk'_surjective _ y
    have e : amalgEquiv n (QuotientGroup.mk' _ (y, k)) = circToPi n y * w n ^ k.toAdd := rfl
    rw [e] at hx ⊢
    have h : (parity n).comp (circToPi n) = 1 := circ_hom_ext n fun i => by simp [parity]
    have hy : parity n (circToPi n y) = 1 := DFunLike.congr_fun h y
    rw [MonoidHom.mem_ker, map_mul, hy, one_mul, map_zpow, parity, piHom_w, ← ofAdd_zsmul,
      ofAdd_eq_one, zsmul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨m, hm⟩ := hx
    refine mul_mem ⟨y, rfl⟩ ?_
    rw [hm, zpow_mul]
    have h2 : w n ^ (2 : ℤ) ∈ (circToPi n).range := ⟨varpi n, circToPi_varpi n⟩
    exact zpow_mem h2 _

/-- Page 5: `Π̃°_n` is of index 2 in `Π̃_n`. -/
@[montpellier "140-1, 5"]
theorem index_circ : (circToPi n).range.index = 2 := by
  have h : Function.Surjective (parity n) := by
    intro e
    have : ∀ e : Multiplicative (ZMod 2), e = 1 ∨ e = .ofAdd 1 := by decide
    rcases this e with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨w n, piHom_w ..⟩
  rw [circToPi_range, Subgroup.index_ker, MonoidHom.range_eq_top.2 h, Subgroup.card_top,
    Nat.card_eq_fintype_card]
  rfl

end Circ

/-- `Π̃°_n`, presented, is the subgroup of `Π̃^𝔻_n` generated by the `ρ̃ᵢ`. -/
theorem circ_range : ((toExt n).comp (circToPi n)).range = piO n := by
  rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
    ← Set.range_comp]
  congr 2
  ext1 i
  exact (congrArg (toExt n) (circToPi_g n i)).trans (toExt_g n i)

/-! ## The exact sequences -/

/-- The presented group `Π_n = ⟨ρ₀, …, ρ_{n−1} ∣ ρ_{n−1} ⋯ ρ₀ = 1⟩`. -/
@[montpellier "140-1, 3"]
abbrev Pi0 : Type := PresentedGroup {desc (fun i => FreeGroup.of (i : ZMod n)) n}

section Seq

omit [NeZero n]

lemma desc_pi0 : desc (fun i => (PresentedGroup.of (i : ZMod n) : Pi0 n)) n = 1 := by
  have h := PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure
    (show _ ∈ {desc (fun i => FreeGroup.of (i : ZMod n)) n} from rfl))
  rw [map_desc] at h
  exact h

/-- `Π̃_n → Π_n`, `ω̃₀ ↦ 1`. -/
def piTo0 : PiT n →* Pi0 n :=
  piHom n (fun i => PresentedGroup.of i) 1 (fun _ => Commute.one_left _) (by
    rw [desc_pi0, one_pow])

/-- Page 3, `1 → ℤ → Π̃_n → Π_n → 1`: the kernel is generated by `ω̃₀`. -/
@[montpellier "140-1, 3"]
theorem ker_piTo0 : (piTo0 n).ker = Subgroup.zpowers (w n) := by
  have : (Subgroup.zpowers (w n)).Normal := Subgroup.normal_of_le_center
    (Subgroup.zpowers_le.2 (Subgroup.mem_center_iff.2 fun x => (w_central n x).eq.symm))
  apply le_antisymm
  · have hw : QuotientGroup.mk' (Subgroup.zpowers (w n)) (w n) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
    let q : Pi0 n →* PiT n ⧸ Subgroup.zpowers (w n) :=
      PresentedGroup.toGroup (f := fun i => QuotientGroup.mk' _ (g n i)) (by
        rintro x rfl
        have h := congrArg (QuotientGroup.mk' (Subgroup.zpowers (w n))) (desc_g n)
        rw [map_desc, map_pow, hw, one_pow] at h
        rw [map_desc]
        simpa using h)
    have hq : q.comp (piTo0 n) = QuotientGroup.mk' _ := by
      refine pi_hom_ext n (fun i => ?_) ?_
      · simp [q, piTo0]
      · rw [hw, MonoidHom.comp_apply, piTo0, piHom_w, map_one]
    intro x hx
    have h := DFunLike.congr_fun hq x
    rw [MonoidHom.comp_apply, show piTo0 n x = 1 from hx, map_one] at h
    exact (QuotientGroup.eq_one_iff _).1 h.symm
  · rw [Subgroup.zpowers_le]
    exact piHom_w ..

lemma piTo0_surjective : Function.Surjective (piTo0 n) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨g n i, piHom_g ..⟩

/-- Page 3, `1 → ℤ → Π̃°_n → Π_n → 1`: the kernel is generated by `ϖ`. -/
@[montpellier "140-1, 3"]
theorem ker_circTo0 : ((piTo0 n).comp (circToPi n)).ker = Subgroup.zpowers (varpi n) := by
  apply le_antisymm
  · intro x hx
    have h : circToPi n x ∈ (piTo0 n).ker := hx
    rw [ker_piTo0] at h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
    have h2 : circToPi n x ∈ (parity n).ker := circToPi_range n ▸ ⟨x, rfl⟩
    rw [← hk, MonoidHom.mem_ker, map_zpow, parity, piHom_w, ← ofAdd_zsmul, ofAdd_eq_one,
      zsmul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    obtain ⟨m, rfl⟩ := h2
    refine Subgroup.mem_zpowers_iff.2 ⟨m, circToPi_injective n ?_⟩
    rw [map_zpow, circToPi_varpi, ← hk, zpow_mul]
    rfl
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker, MonoidHom.comp_apply, circToPi_varpi, map_pow,
      piTo0, piHom_w, one_pow]

lemma circTo0_surjective : Function.Surjective ((piTo0 n).comp (circToPi n)) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  refine ⟨gO n i, ?_⟩
  rw [MonoidHom.comp_apply, circToPi_g]
  exact piHom_g ..

end Seq

/-- `ω̃₀` has infinite order in `Π̃_n`: with `ker_piTo0` and `piTo0_surjective`, the sequence
`1 → ℤ → Π̃_n → Π_n → 1` is exact. -/
@[montpellier "140-1, 3"]
theorem w_zpow_injective : Function.Injective fun k : ℤ => w n ^ k := by
  let d : PiT n →* Multiplicative ℤ :=
    piHom n (fun _ => .ofAdd 2) (.ofAdd (n : ℤ)) (fun _ => Commute.all _ _) (by
      have h := desc_const (fun _ => Multiplicative.ofAdd (2 : ℤ)) (MonoidHom.id _) _
        (fun _ => rfl) n
      change desc (fun _ => Multiplicative.ofAdd (2 : ℤ)) n = Multiplicative.ofAdd (2 : ℤ) ^ n at h
      rw [h, ← ofAdd_nsmul, ← ofAdd_nsmul]
      simp [mul_comm])
  intro k l h
  have h2 := congrArg d h
  simp only [map_zpow, d, piHom_w, ← ofAdd_zsmul] at h2
  have h3 : k * (n : ℤ) = l * n := Multiplicative.ofAdd.injective h2
  exact mul_right_cancel₀ (Int.natCast_ne_zero.2 (NeZero.ne n)) h3

/-- `ϖ` has infinite order in `Π̃°_n`. -/
@[montpellier "140-1, 3"]
theorem varpi_zpow_injective : Function.Injective fun k : ℤ => varpi n ^ k := by
  intro k l h
  have h2 := congrArg (circToPi n) h
  simp only [map_zpow, circToPi_varpi] at h2
  have h3 : w n ^ (2 * k) = w n ^ (2 * l) := by
    rw [zpow_mul, zpow_mul]
    exact h2
  have h4 : 2 * k = 2 * l := w_zpow_injective n h3
  omega

/-! ## `Π_n` as the kernel of `Π^𝔻_n → 𝔻_n` -/

section PiD

omit [NeZero n]

/-- The relators of `Π^𝔻_n`. -/
def dRels : Set (FreeGroup Bool) := {.of false ^ n, .of true ^ 2}

/-- `Π^𝔻_n = ⟨ρ, σ ∣ ρⁿ = σ² = 1⟩`. -/
abbrev PiD : Type := PresentedGroup (dRels n)

/-- The homomorphism from `Π^𝔻_n` given by `x`, `y` with `xⁿ = y² = 1`. -/
def dHom {G : Type*} [Group G] (x y : G) (hx : x ^ n = 1) (hy : y ^ 2 = 1) : PiD n →* G :=
  presHom (dRels n) x y (by rintro _ (rfl | rfl) <;> simp [hx, hy])

lemma d_rel : (PresentedGroup.of false : PiD n) ^ n = 1 ∧
    (PresentedGroup.of true : PiD n) ^ 2 = 1 := by
  have h1 := pres_rel (R := dRels n) (Or.inl rfl)
  have h2 := pres_rel (R := dRels n) (Or.inr rfl)
  rw [map_pow] at h1 h2
  exact ⟨h1, h2⟩

/-- `Π̃^𝔻_n → Π^𝔻_n`. -/
def extToD : Ext n →* PiD n :=
  extHom n (PresentedGroup.of false) (PresentedGroup.of true) (by rw [(d_rel n).1, (d_rel n).2])

/-- `Π^𝔻_n → 𝔻_n`. -/
def dToD : PiD n →* DihedralGroup n :=
  dHom n (.r 1) (.sr 0) (DihedralGroup.r_one_pow_n) (by rw [sq, DihedralGroup.sr_mul_self])

lemma dToD_comp : (dToD n).comp (extToD n) = toD n :=
  hom_ext_of_closure (closure_r_s n) (by simp [dToD, dHom, extToD, toD])
    (by simp [dToD, dHom, extToD, toD])

/-- Page 3, `1 → ℤ → Π̃^𝔻_n → Π^𝔻_n → 1`: the kernel is generated by `ω̃₀ = ρ̃ⁿ`. -/
@[montpellier "140-1, 3"]
theorem ker_extToD : (extToD n).ker = Subgroup.zpowers (r n ^ n) := by
  have : (Subgroup.zpowers (r n ^ n)).Normal := Subgroup.normal_of_le_center
    (Subgroup.zpowers_le.2 (Subgroup.mem_center_iff.2 fun x => (w0_commute n x).eq.symm))
  apply le_antisymm
  · let π := QuotientGroup.mk' (Subgroup.zpowers (r n ^ n))
    have hw : π (r n ^ n) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
    let q : PiD n →* Ext n ⧸ Subgroup.zpowers (r n ^ n) :=
      dHom n (π (r n)) (π (s n)) (by rw [← map_pow, hw]) (by rw [← map_pow, ← r_pow, hw])
    have hq : q.comp (extToD n) = π :=
      hom_ext_of_closure (closure_r_s n) (by simp [q, dHom, extToD]) (by simp [q, dHom, extToD])
    intro x hx
    have h := DFunLike.congr_fun hq x
    rw [MonoidHom.comp_apply, show extToD n x = 1 from hx, map_one] at h
    exact (QuotientGroup.eq_one_iff _).1 h.symm
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow, extToD, extHom_r, (d_rel n).1]

lemma extToD_surjective : Function.Surjective (extToD n) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_of_bool, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact ⟨r n, extHom_r ..⟩
  · exact ⟨s n, extHom_s ..⟩

end PiD

/-- The homomorphism `Π_n → Π^𝔻_n`, `ρᵢ ↦ ρⁱρ₀ρ⁻ⁱ`. -/
def pi0ToD : Pi0 n →* PiD n :=
  PresentedGroup.toGroup (f := fun i => extToD n (lifts n i)) (by
    rintro x rfl
    have h := congrArg (extToD n) (desc_lifts n)
    rw [map_desc, map_pow, map_pow, extToD, extHom_r, (d_rel n).1, one_pow] at h
    rw [map_desc]
    simpa [extToD] using h)

lemma pi0ToD_comp : (pi0ToD n).comp (piTo0 n) = (extToD n).comp (toExt n) := by
  refine pi_hom_ext n (fun i => ?_) ?_
  · simp [pi0ToD, piTo0]
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, toExt_w, piTo0, piHom_w, map_one, map_pow,
      extToD, extHom_r, (d_rel n).1]

lemma pi0ToD_injective : Function.Injective (pi0ToD n) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨y, rfl⟩ := piTo0_surjective n x
  have h : toExt n y ∈ (extToD n).ker := (DFunLike.congr_fun (pi0ToD_comp n) y).symm.trans hx
  rw [ker_extToD, ← toExt_w] at h
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
  rw [← map_zpow] at hk
  have h2 : y ∈ (piTo0 n).ker := by
    rw [ker_piTo0, ← toExt_injective n hk]
    exact Subgroup.zpow_mem_zpowers _ _
  exact h2

/-- `Π_n = ⟨ρ₀, …, ρ_{n−1} ∣ ρ_{n−1} ⋯ ρ₀ = 1⟩` is the kernel of `Π^𝔻_n → 𝔻_n`: the inclusion
`Π_n ⊂ Π^𝔻_n` of page 3. -/
@[montpellier "140-1, 3"]
def pi0Equiv : Pi0 n ≃* (dToD n).ker :=
  (MonoidHom.ofInjective (pi0ToD_injective n)).trans (MulEquiv.subgroupCongr (by
    ext x
    have key : ∀ y, dToD n (extToD n y) = toD n y := DFunLike.congr_fun (dToD_comp n)
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := piTo0_surjective n y
      have h : toExt n y ∈ (toD n).ker := range_eq_ker n ▸ ⟨y, rfl⟩
      rw [← MonoidHom.comp_apply, pi0ToD_comp, MonoidHom.mem_ker, MonoidHom.comp_apply, key]
      exact h
    · intro hx
      obtain ⟨y, rfl⟩ := extToD_surjective n x
      have h : y ∈ (toExt n).range := range_eq_ker n ▸ (key y).symm.trans hx
      obtain ⟨z, rfl⟩ := h
      exact ⟨piTo0 n z, DFunLike.congr_fun (pi0ToD_comp n) z⟩))

/-- `Π̃_n` is the inverse image of `Π_n ⊂ Π^𝔻_n` in `Π̃^𝔻_n`, as page 3 defines it. -/
@[montpellier "140-1, 3"]
theorem comap_ker : (dToD n).ker.comap (extToD n) = (toExt n).range := by
  rw [range_eq_ker, ← dToD_comp, MonoidHom.comap_ker]

end Grothendieck.Folder140_1Extensions
