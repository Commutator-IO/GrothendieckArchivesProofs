/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart03d
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import Grothendieck.Attr
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Buffalo, algebraic geometry, part 03 (e): the Čech complex of a covering by basic open sets

Let `f_1, …, f_r` be elements of a ring `A` and `M` an `A`-module.

* `cechD` is the differential of the Čech complex
  `∏ M_{f_i} → ∏ M_{f_i f_j} → ∏ M_{f_i f_j f_k} → ⋯`, an alternating sum of restriction maps.
* This complex is the complex `M ⊗ A' → M ⊗ A' ⊗ A' → ⋯` of part 03 (d) for `A' = ∏ A_{f_i}`
  (`amitsurEquivCech`, `amitsurEquivCech_d`).
* Hence, if the `f_i` generate the unit ideal, `0 → M → ∏ M_{f_i} → ∏ M_{f_i f_j} → ⋯` is exact
  in all degrees (`prop_36939_all`), and the sheaf condition is the exactness of the descent
  sequence (`prop_17311_sheaf`); the rings `A' ⊗ A'` and `∏ A_{f_i f_j}` are isomorphic
  (`prop_17311_algEquiv`).
* The sheaf condition for a covering of an `X_g` by arbitrarily many `X_{f_i}` (`thm_15707_all`).

## References

* the Buffalo lectures on algebraic geometry (1973), video `51wmmpHand0`, 10:15:39, video
  `_lTf_L0yvrU`, 4:21:47–4:48:31, and video `thSz9ZHDK9o`, 1:26:05 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory TensorProduct

universe u

namespace Buffalo.AG.Part03

noncomputable section

section Restriction

variable {A : Type*} [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]

/-- The localized module `M_f`. -/
abbrev MAway (f : A) : Type _ := LocalizedModule (Submonoid.powers f) M

variable {M}

/-- The map `M → M_f`. -/
abbrev toMAway (f : A) : M →ₗ[A] MAway M f := LocalizedModule.mkLinearMap (Submonoid.powers f) M

theorem isUnit_end_of_dvd {N : Type*} [AddCommGroup N] [Module A N] {f g : A} (h : f ∣ g)
    (hg : IsUnit (algebraMap A (Module.End A N) g)) : IsUnit (algebraMap A (Module.End A N) f) := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul] at hg
  have hc : Commute (algebraMap A (Module.End A N) f) (algebraMap A (Module.End A N) c) :=
    Algebra.commutes f _
  exact (hc.isUnit_mul_iff.1 hg).1

theorem isUnit_end_powers {N : Type*} [AddCommGroup N] [Module A N] {f : A}
    (hf : IsUnit (algebraMap A (Module.End A N) f)) (x : Submonoid.powers f) :
    IsUnit (algebraMap A (Module.End A N) x) := by
  obtain ⟨_, n, rfl⟩ := x
  change IsUnit (algebraMap A (Module.End A N) (f ^ n))
  rw [map_pow]
  exact hf.pow n

theorem isUnit_end_MAway (f : A) : IsUnit (algebraMap A (Module.End A (MAway M f)) f) :=
  IsLocalizedModule.map_units (toMAway f) ⟨f, Submonoid.mem_powers f⟩

/-- The restriction `M_f → M_g` when `f` divides a power of `g`, i.e. `X_g ⊆ X_f`. -/
def resMAway {f g : A} (h : ∃ n : ℕ, f ∣ g ^ n) : MAway M f →ₗ[A] MAway M g :=
  IsLocalizedModule.lift (Submonoid.powers f) (toMAway f) (toMAway g) (isUnit_end_powers (by
    obtain ⟨n, hn⟩ := h
    refine isUnit_end_of_dvd hn ?_
    rw [map_pow]
    exact (isUnit_end_MAway g).pow n))

theorem resMAway_toMAway {f g : A} (h : ∃ n : ℕ, f ∣ g ^ n) (m : M) :
    resMAway h (toMAway f m) = toMAway g m :=
  IsLocalizedModule.lift_apply _ _ _ _ _

/-- Two linear maps from `M_f` to a module on which `f` acts bijectively are equal if they agree
on the image of `M`. -/
theorem MAway_ext {N : Type*} [AddCommGroup N] [Module A N] {f : A}
    (hf : IsUnit (algebraMap A (Module.End A N) f)) {u v : MAway M f →ₗ[A] N}
    (h : ∀ m, u (toMAway f m) = v (toMAway f m)) : u = v :=
  IsLocalizedModule.ext (Submonoid.powers f) (toMAway f) (isUnit_end_powers hf) (LinearMap.ext h)

theorem isUnit_end_of_dvd_pow {f g : A} (h : ∃ n : ℕ, f ∣ g ^ n) :
    IsUnit (algebraMap A (Module.End A (MAway M g)) f) := by
  obtain ⟨n, hn⟩ := h
  refine isUnit_end_of_dvd hn ?_
  rw [map_pow]
  exact (isUnit_end_MAway g).pow n

theorem resMAway_resMAway {f g h : A} (h₁ : ∃ n : ℕ, f ∣ g ^ n) (h₂ : ∃ n : ℕ, g ∣ h ^ n)
    (h₃ : ∃ n : ℕ, f ∣ h ^ n) (x : MAway M f) :
    resMAway h₂ (resMAway h₁ x) = resMAway h₃ x := by
  have : (resMAway h₂).comp (resMAway h₁) = resMAway (M := M) h₃ :=
    MAway_ext (isUnit_end_of_dvd_pow h₃) fun m => by
      rw [LinearMap.comp_apply, resMAway_toMAway, resMAway_toMAway, resMAway_toMAway]
  exact DFunLike.congr_fun this x

theorem resMAway_self {f : A} (h : ∃ n : ℕ, f ∣ f ^ n) (x : MAway M f) : resMAway h x = x := by
  have : resMAway h = LinearMap.id (R := A) (M := MAway M f) :=
    MAway_ext (isUnit_end_MAway f) fun m => resMAway_toMAway h m
  exact DFunLike.congr_fun this x

/-- For `g = f a`, the restriction `M_a → M_g` is a localization at `f`. -/
theorem resMAway_isLocalizedModule {f a g : A} (hg : g = f * a) (h : ∃ n : ℕ, a ∣ g ^ n) :
    IsLocalizedModule (Submonoid.powers f) (resMAway (M := M) h) := by
  have hinj : ∀ (k : ℕ) {x y : MAway M g}, a ^ k • x = a ^ k • y → x = y := fun k x y hxy => by
    have h1 : IsUnit (algebraMap A (Module.End A (MAway M g)) (a ^ k)) := by
      rw [map_pow]; exact (isUnit_end_of_dvd_pow h).pow k
    exact ((Module.End.isUnit_iff _).1 h1).1 hxy
  have hinj' : ∀ (k : ℕ) {x y : MAway M a}, a ^ k • x = a ^ k • y → x = y := fun k x y hxy => by
    have h1 : IsUnit (algebraMap A (Module.End A (MAway M a)) (a ^ k)) := by
      rw [map_pow]; exact (isUnit_end_MAway a).pow k
    exact ((Module.End.isUnit_iff _).1 h1).1 hxy
  refine ⟨isUnit_end_powers (isUnit_end_of_dvd_pow ⟨1, a, by rw [pow_one, hg]⟩), fun y => ?_,
    fun {x₁ x₂} hx => ?_⟩
  · obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers g) (toMAway g) y
    change g ^ k • y = toMAway g m at hm
    have h1 : IsUnit (algebraMap A (Module.End A (MAway M a)) (a ^ k)) := by
      rw [map_pow]; exact (isUnit_end_MAway a).pow k
    obtain ⟨z, hz⟩ := ((Module.End.isUnit_iff _).1 h1).2 (toMAway a m)
    change a ^ k • z = toMAway a m at hz
    refine ⟨⟨z, ⟨f ^ k, k, rfl⟩⟩, hinj k ?_⟩
    change a ^ k • f ^ k • y = a ^ k • resMAway h z
    rw [smul_smul, ← mul_pow, mul_comm a f, ← hg, hm, ← map_smul, hz, resMAway_toMAway]
  · obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, hm⟩ :=
      IsLocalizedModule.surj (Submonoid.powers a) (toMAway a) (x₁ - x₂)
    change a ^ k • (x₁ - x₂) = toMAway a m at hm
    have h1 : toMAway g m = 0 := by
      rw [← resMAway_toMAway h, ← hm, map_smul, map_sub, hx, sub_self, smul_zero]
    obtain ⟨⟨_, j, rfl⟩, hj⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g) _).1 h1
    change g ^ j • m = 0 at hj
    refine ⟨⟨f ^ j, j, rfl⟩, ?_⟩
    change f ^ j • x₁ = f ^ j • x₂
    rw [← sub_eq_zero, ← smul_sub]
    refine hinj' j (hinj' k ?_)
    calc a ^ k • a ^ j • f ^ j • (x₁ - x₂) = g ^ j • a ^ k • (x₁ - x₂) := by
          rw [hg, smul_smul, smul_smul, smul_smul]; congr 1; ring
      _ = 0 := by rw [hm, ← map_smul, hj, map_zero]
      _ = _ := by rw [smul_zero, smul_zero]

end Restriction

section Cech

variable {A : Type*} [CommRing A] {ι : Type*} (f : ι → A) (M : Type*) [AddCommGroup M] [Module A M]

/-- The product `f_{s_0} ⋯ f_{s_{n - 1}}`. -/
def fProd {n : ℕ} (s : Fin n → ι) : A := ∏ j, f (s j)

theorem fProd_cons {n : ℕ} (i : ι) (s : Fin n → ι) :
    fProd f (Fin.cons i s : Fin (n + 1) → ι) = f i * fProd f s := by
  simp [fProd, Fin.prod_univ_succ]

theorem fProd_comp_dvd {n : ℕ} (s : Fin (n + 1) → ι) (j : Fin (n + 1)) :
    ∃ k : ℕ, fProd f (s ∘ j.succAbove) ∣ fProd f s ^ k :=
  ⟨1, f (s j), by rw [pow_one, fProd, Fin.prod_univ_succAbove _ j, mul_comm]; rfl⟩

theorem fProd_cons_comp_dvd {n : ℕ} (i : ι) (s : Fin (n + 1) → ι) (j : Fin (n + 1)) :
    ∃ k : ℕ, fProd f (Fin.cons i (s ∘ j.succAbove) : Fin (n + 1) → ι) ∣
      fProd f (Fin.cons i s : Fin (n + 2) → ι) ^ k := by
  refine ⟨1, f (s j), ?_⟩
  rw [pow_one, fProd_cons, fProd_cons, mul_assoc]
  congr 1
  rw [fProd, Fin.prod_univ_succAbove _ j, mul_comm]
  rfl

theorem fProd_dvd_cons {n : ℕ} (i : ι) (s : Fin n → ι) :
    ∃ k : ℕ, fProd f s ∣ fProd f (Fin.cons i s : Fin (n + 1) → ι) ^ k :=
  ⟨1, f i, by rw [pow_one, fProd_cons, mul_comm]⟩

/-- The Čech cochains `∏ M_{f_{s_0} ⋯ f_{s_{n - 1}}}`, the product being over the sequences
`s_0, …, s_{n - 1}`; for `n = 0` this is `M_1 = M`. -/
abbrev CechC (n : ℕ) : Type _ := ∀ s : Fin n → ι, MAway M (fProd f s)

/-- The Čech differential: the alternating sum of the restrictions along the omissions of an
index. -/
def cechD (n : ℕ) : CechC f M n →ₗ[A] CechC f M (n + 1) :=
  LinearMap.pi fun s => ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
    (resMAway (fProd_comp_dvd f s j)).comp (LinearMap.proj (s ∘ j.succAbove))

theorem cechD_apply (n : ℕ) (x : CechC f M n) (s : Fin (n + 1) → ι) :
    cechD f M n x s = ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
      resMAway (fProd_comp_dvd f s j) (x (s ∘ j.succAbove)) := by
  refine (LinearMap.sum_apply _ _ _).trans ?_
  rfl

/-- The cochains whose first index is `i`. -/
abbrev CechCons (i : ι) (n : ℕ) : Type _ :=
  ∀ s : Fin n → ι, MAway M (fProd f (Fin.cons i s : Fin (n + 1) → ι))

/-- The Čech differential on the last indices, for the cochains whose first index is `i`. -/
def cechDCons (i : ι) (n : ℕ) : CechCons f M i n →ₗ[A] CechCons f M i (n + 1) :=
  LinearMap.pi fun s => ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
    (resMAway (fProd_cons_comp_dvd f i s j)).comp (LinearMap.proj (s ∘ j.succAbove))

theorem cechDCons_apply (i : ι) (n : ℕ) (x : CechCons f M i n) (s : Fin (n + 1) → ι) :
    cechDCons f M i n x s = ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
      resMAway (fProd_cons_comp_dvd f i s j) (x (s ∘ j.succAbove)) := by
  refine (LinearMap.sum_apply _ _ _).trans ?_
  rfl

/-- The restriction of the cochains to `X_{f_i}`. -/
def cechRes (i : ι) (n : ℕ) : CechC f M n →ₗ[A] CechCons f M i n :=
  LinearMap.pi fun s => (resMAway (fProd_dvd_cons f i s)).comp (LinearMap.proj s)

theorem cechRes_apply (i : ι) (n : ℕ) (x : CechC f M n) (s : Fin n → ι) :
    cechRes f M i n x s = resMAway (fProd_dvd_cons f i s) (x s) := rfl

theorem cechRes_isLocalizedModule [Finite ι] (i : ι) (n : ℕ) :
    IsLocalizedModule (Submonoid.powers (f i)) (cechRes f M i n) := by
  have := Fintype.ofFinite ι
  have (s : Fin n → ι) : IsLocalizedModule (Submonoid.powers (f i))
      (resMAway (M := M) (fProd_dvd_cons f i s)) :=
    resMAway_isLocalizedModule (fProd_cons f i s) _
  exact IsLocalizedModule.pi _ _

variable {f M}

theorem cechRes_cechD (i : ι) (n : ℕ) (x : CechC f M n) :
    cechRes f M i (n + 1) (cechD f M n x) = cechDCons f M i n (cechRes f M i n x) := by
  funext s
  rw [cechRes_apply, cechD_apply, cechDCons_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₃ : ∃ k : ℕ, fProd f (s ∘ j.succAbove) ∣
      fProd f (Fin.cons i s : Fin (n + 2) → ι) ^ k :=
    ⟨1, f i * f (s j), by
      rw [pow_one, fProd_cons, fProd, fProd, Fin.prod_univ_succAbove _ j]
      simp only [Function.comp_apply]
      ring⟩
  rw [map_zsmul, cechRes_apply, resMAway_resMAway _ _ h₃, resMAway_resMAway _ _ h₃]

theorem resMAway_congr {n : ℕ} (x : CechC f M n) {s s' : Fin n → ι} (hs : s = s') {g : A}
    (h : ∃ k : ℕ, fProd f s ∣ g ^ k) (h' : ∃ k : ℕ, fProd f s' ∣ g ^ k) :
    resMAway h (x s) = resMAway h' (x s') := by
  subst hs
  rfl

theorem cons_comp_succAbove_zero {n : ℕ} (i : ι) (s : Fin n → ι) :
    (Fin.cons i s : Fin (n + 1) → ι) ∘ (0 : Fin (n + 1)).succAbove = s := by
  funext j
  rw [Function.comp_apply, Fin.zero_succAbove, Fin.cons_succ]

theorem cons_comp_succAbove_succ {n : ℕ} (i : ι) (s : Fin (n + 1) → ι) (j : Fin (n + 1)) :
    (Fin.cons i s : Fin (n + 2) → ι) ∘ j.succ.succAbove = Fin.cons i (s ∘ j.succAbove) := by
  funext l
  cases l using Fin.cases with
  | zero => simp
  | succ l => simp

theorem cechD_zero_cons (i : ι) (x : CechC f M 0) (s : Fin 0 → ι) :
    cechD f M 0 x (Fin.cons i s) = cechRes f M i 0 x s := by
  rw [cechD_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, cechRes_apply]
  exact resMAway_congr x (cons_comp_succAbove_zero i s) _ _

/-- The recursive description of the Čech differential. -/
theorem cechD_succ_cons (i : ι) (n : ℕ) (x : CechC f M (n + 1)) (s : Fin (n + 1) → ι) :
    cechD f M (n + 1) x (Fin.cons i s) =
      cechRes f M i (n + 1) x s - cechDCons f M i n (fun t => x (Fin.cons i t)) s := by
  rw [cechD_apply, Fin.sum_univ_succ, cechDCons_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · rw [Fin.val_zero, pow_zero, one_smul, cechRes_apply]
    exact resMAway_congr x (cons_comp_succAbove_zero i s) _ _
  · rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    exact congrArg (fun y => -((-1 : ℤ) ^ (j : ℕ) • y))
      (resMAway_congr x (cons_comp_succAbove_succ i s j) _ _)

end Cech

section Comparison

variable {A : Type u} [CommRing A] {ι : Type u} [Finite ι] (f : ι → A) (M : Type u)
  [AddCommGroup M] [Module A M]

/-- The ring `A' = ∏ A_{f_i}` of the covering of `Spec A` by the `X_{f_i}`. -/
abbrev CoverRing : Type u := ∀ i, Localization.Away (f i)

/-- `A_{f_i} ⊗ ∏_s M_{f_s} ≃ ∏_s M_{f_i f_s}`. -/
def awayTensorCech (i : ι) (n : ℕ) :
    Localization.Away (f i) ⊗[A] CechC f M n ≃ₗ[A] CechCons f M i n :=
  have := cechRes_isLocalizedModule f M i n
  IsLocalizedModule.linearEquiv (Submonoid.powers (f i))
    (TensorProduct.mk A (Localization.Away (f i)) (CechC f M n) 1) (cechRes f M i n)

theorem awayTensorCech_one_tmul (i : ι) (n : ℕ) (x : CechC f M n) :
    awayTensorCech f M i n (1 ⊗ₜ[A] x) = cechRes f M i n x :=
  have := cechRes_isLocalizedModule f M i n
  IsLocalizedModule.linearEquiv_apply (Submonoid.powers (f i))
    (TensorProduct.mk A (Localization.Away (f i)) (CechC f M n) 1) (cechRes f M i n) x

/-- The isomorphism `awayTensorCech` is compatible with the Čech differentials. -/
theorem awayTensorCech_d (i : ι) (n : ℕ) (x : Localization.Away (f i) ⊗[A] CechC f M n) :
    awayTensorCech f M i (n + 1) ((cechD f M n).lTensor _ x) =
      cechDCons f M i n (awayTensorCech f M i n x) := by
  have h1 := cechRes_isLocalizedModule f M i (n + 1)
  have : (awayTensorCech f M i (n + 1)).toLinearMap.comp ((cechD f M n).lTensor _) =
      (cechDCons f M i n).comp (awayTensorCech f M i n).toLinearMap := by
    refine IsLocalizedModule.ext (Submonoid.powers (f i))
      (TensorProduct.mk A (Localization.Away (f i)) (CechC f M n) 1)
      (IsLocalizedModule.map_units (cechRes f M i (n + 1))) (LinearMap.ext fun y => ?_)
    change awayTensorCech f M i (n + 1) (1 ⊗ₜ[A] cechD f M n y) =
      cechDCons f M i n (awayTensorCech f M i n (1 ⊗ₜ[A] y))
    rw [awayTensorCech_one_tmul, awayTensorCech_one_tmul, cechRes_cechD]
  exact DFunLike.congr_fun this x

/-- The family of cochains with given first index defined by a cochain of degree `n + 1`. -/
def cechCurryHom (n : ℕ) : CechC f M (n + 1) →ₗ[A] ∀ i, CechCons f M i n where
  toFun x i s := x (Fin.cons i s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Finite ι] in
theorem cechCurryHom_bijective (n : ℕ) : Function.Bijective (cechCurryHom f M n) := by
  refine ⟨fun x y h => funext fun s => ?_, fun y => ?_⟩
  · have h1 := congrFun (congrFun h (s 0)) (Fin.tail s)
    change x (Fin.cons (s 0) (Fin.tail s)) = y (Fin.cons (s 0) (Fin.tail s)) at h1
    rwa [Fin.cons_self_tail] at h1
  · refine ⟨Fin.consCases (motive := fun s => MAway M (fProd f s)) fun i s => y i s, ?_⟩
    funext i s
    exact Fin.consCases_cons (motive := fun s => MAway M (fProd f s)) (fun i s => y i s) i s

/-- `M ≃ ∏_{s : ∅ → ι} M_1`. -/
def cechZeroEquiv : M ≃ₗ[A] CechC f M 0 :=
  LinearEquiv.ofBijective (LinearMap.pi fun s => toMAway (fProd f s)) (by
    have key : ∀ s : Fin 0 → ι, Function.Bijective (toMAway (M := M) (fProd f s)) := by
      intro s
      have h1 : fProd f s = 1 := by simp [fProd]
      have h2 : Submonoid.powers (fProd f s) = ⊥ := by rw [h1, Submonoid.powers_one]
      refine ⟨fun x y h => ?_, fun y => ?_⟩
      · obtain ⟨⟨c, hc⟩, h⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers (fProd f s))
          (toMAway (fProd f s))).1 h
        rw [h2, Submonoid.mem_bot] at hc
        subst hc
        simpa [Submonoid.smul_def] using h
      · obtain ⟨⟨m, ⟨c, hc⟩⟩, h⟩ :=
          IsLocalizedModule.surj (Submonoid.powers (fProd f s)) (toMAway (fProd f s)) y
        rw [h2, Submonoid.mem_bot] at hc
        subst hc
        exact ⟨m, by simpa [Submonoid.smul_def] using h.symm⟩
    refine ⟨fun x y h => (key Fin.elim0).1 (congrFun h Fin.elim0), fun y => ?_⟩
    obtain ⟨m, hm⟩ := (key Fin.elim0).2 (y Fin.elim0)
    refine ⟨m, funext fun s => ?_⟩
    obtain rfl : s = Fin.elim0 := Subsingleton.elim _ _
    exact hm)

open scoped Classical in
/-- The isomorphism of the terms of degree `n` of the complex of `A' = ∏ A_{f_i}` over `A` and of
the Čech complex: `A' ⊗ ⋯ ⊗ A' ⊗ M ≃ ∏_s M_{f_{s_0} ⋯ f_{s_{n - 1}}}`. -/
def amitsurEquivCech : ∀ n : ℕ, AmitsurT A (CoverRing f) M n ≃ₗ[A] CechC f M n
  | 0 => cechZeroEquiv f M
  | n + 1 =>
    have := Fintype.ofFinite ι
    (TensorProduct.congr (LinearEquiv.refl A (CoverRing f)) (amitsurEquivCech n)).trans
      ((TensorProduct.piLeft A (CechC f M n) (fun i => Localization.Away (f i))).trans
        ((LinearEquiv.piCongrRight fun i => awayTensorCech f M i n).trans
          (LinearEquiv.ofBijective _ (cechCurryHom_bijective f M n)).symm))

theorem amitsurEquivCech_tmul (n : ℕ) (a : CoverRing f) (x : AmitsurT A (CoverRing f) M n)
    (i : ι) (s : Fin n → ι) :
    amitsurEquivCech f M (n + 1) (a ⊗ₜ[A] x) (Fin.cons i s) =
      awayTensorCech f M i n (a i ⊗ₜ[A] amitsurEquivCech f M n x) s := by
  have := Fintype.ofFinite ι
  refine congrFun (congrFun ((LinearEquiv.ofBijective _
    (cechCurryHom_bijective f M n)).apply_symm_apply _) i) s

/-- The isomorphisms `amitsurEquivCech` commute with the differentials: for `A' = ∏ A_{f_i}`, the
complex `M → M ⊗ A' → M ⊗ A' ⊗ A' → ⋯` is the Čech complex of the covering by the `X_{f_i}`. -/
theorem amitsurEquivCech_d (n : ℕ) (x : AmitsurT A (CoverRing f) M n) :
    amitsurEquivCech f M (n + 1) (amitsurD A (CoverRing f) M n x) =
      cechD f M n (amitsurEquivCech f M n x) := by
  have key : ∀ (n : ℕ) (x : AmitsurT A (CoverRing f) M n) (i : ι) (s : Fin n → ι),
      amitsurEquivCech f M (n + 1) ((1 : CoverRing f) ⊗ₜ[A] x) (Fin.cons i s) =
        cechRes f M i n (amitsurEquivCech f M n x) s := by
    intro n x i s
    rw [amitsurEquivCech_tmul, Pi.one_apply, awayTensorCech_one_tmul]
  induction n with
  | zero =>
    funext s
    rw [← Fin.cons_self_tail s, cechD_zero_cons]
    exact key 0 x _ _
  | succ n ih =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul a x =>
      funext s
      rw [← Fin.cons_self_tail s, cechD_succ_cons, amitsurD_succ_tmul, map_sub, Pi.sub_apply]
      refine congrArg₂ _ (key (n + 1) _ _ _) ?_
      rw [amitsurEquivCech_tmul, ih]
      have h1 : (a (s 0) ⊗ₜ[A] cechD f M n (amitsurEquivCech f M n x) :
          Localization.Away (f (s 0)) ⊗[A] CechC f M (n + 1)) =
          (cechD f M n).lTensor _ (a (s 0) ⊗ₜ[A] amitsurEquivCech f M n x) := rfl
      rw [h1, awayTensorCech_d]
      refine congrArg (fun y => cechDCons f M (s 0) n y (Fin.tail s)) (funext fun t => ?_)
      exact (amitsurEquivCech_tmul f M n a x (s 0) t).symm

/-- The augmentation `M → ∏ M_{f_i}`. -/
def cechAug : M →ₗ[A] CechC f M 1 := LinearMap.pi fun s => toMAway (fProd f s)

omit [Finite ι] in
theorem cechAug_eq (m : M) : cechAug f M m = cechD f M 0 (cechZeroEquiv f M m) := by
  funext s
  rw [cechD_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  exact (resMAway_toMAway _ m).symm

omit [Finite ι] in
/-- The first differential: `(x_i) ↦ (x_j - x_i)` in `∏ M_{f_i f_j}`. -/
theorem cechD_one_apply (x : CechC f M 1) (s : Fin 2 → ι) :
    cechD f M 1 x s = resMAway (fProd_comp_dvd f s 0) (x (s ∘ (0 : Fin 2).succAbove)) -
      resMAway (fProd_comp_dvd f s 1) (x (s ∘ (1 : Fin 2).succAbove)) := by
  rw [cechD_apply, Fin.sum_univ_two, sub_eq_add_neg]
  simp

/-- _lTf_L0yvrU-17311 (4:48:31) [prop] Let `A' = ∏ A_{f_i}` (finite product). The sheaf condition
for `M` and the `f_i`, i.e. the exactness of `0 → M → ∏ M_{f_i} ⇉ ∏ M_{f_i f_j}`, is equivalent to
the exactness of `0 → M → A' ⊗_A M ⇉ A' ⊗_A A' ⊗_A M`. -/
@[buffalo "_lTf_L0yvrU-17311"]
theorem prop_17311_sheaf :
    (Function.Injective (cechAug f M) ∧ Function.Exact (cechAug f M) (cechD f M 1)) ↔
      (Function.Injective (amitsurD A (CoverRing f) M 0) ∧
        Function.Exact (amitsurD A (CoverRing f) M 0) (amitsurD A (CoverRing f) M 1)) := by
  have h0 : ∀ m : M, amitsurEquivCech f M 1 (amitsurD A (CoverRing f) M 0 m) = cechAug f M m :=
    fun m => (amitsurEquivCech_d f M 0 m).trans (cechAug_eq f M m).symm
  refine and_congr ?_ ?_
  · have h : ⇑(cechAug f M) = amitsurEquivCech f M 1 ∘ amitsurD A (CoverRing f) M 0 :=
      funext fun m => (h0 m).symm
    rw [h]
    exact (amitsurEquivCech f M 1).injective.of_comp_iff _
  · exact Function.Exact.iff_of_ladder_linearEquiv (e₁ := LinearEquiv.refl A M)
      (e₂ := amitsurEquivCech f M 1) (e₃ := amitsurEquivCech f M 2)
      (LinearMap.ext fun m => (h0 m).symm)
      (LinearMap.ext fun x => (amitsurEquivCech_d f M 1 x).symm)

/-- 51wmmpHand0-36939 (10:15:39) [prop] If the `f_i` (finite family) generate the unit ideal of
`A`, the Čech complex of the covering of `Spec A` by the `X_{f_i}` with coefficients `M_f` on
`X_f` is exact in degrees `> 0` and its `H^0` is `M`: the sequence
`0 → M → ∏ M_{f_i} → ∏ M_{f_i f_j} → ∏ M_{f_i f_j f_k} → ⋯` is exact. -/
@[buffalo "51wmmpHand0-36939"]
theorem prop_36939_all (hf : Ideal.span (Set.range f) = ⊤) :
    Function.Injective (cechAug f M) ∧ Function.Exact (cechAug f M) (cechD f M 1) ∧
      ∀ n, Function.Exact (cechD f M (n + 1)) (cechD f M (n + 2)) := by
  have := prop_37263 f hf
  obtain ⟨h1, h2⟩ := thm_36802_all (A := A) (A' := CoverRing f) (M := M)
  refine ⟨((prop_17311_sheaf f M).2 ⟨h1, h2 0⟩).1, ((prop_17311_sheaf f M).2 ⟨h1, h2 0⟩).2,
    fun n => ?_⟩
  exact Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := amitsurEquivCech f M (n + 1))
    (e₂ := amitsurEquivCech f M (n + 2)) (e₃ := amitsurEquivCech f M (n + 3))
    (LinearMap.ext fun x => (amitsurEquivCech_d f M (n + 1) x).symm)
    (LinearMap.ext fun x => (amitsurEquivCech_d f M (n + 2) x).symm) (h2 (n + 1))

end Comparison

/-! ### The ring `A' ⊗ A'` -/

section Rings

variable {A : Type*} [CommRing A]

/-- `A_f ⊗_A A_g ≃ A_{fg}`. -/
def awayTensorAway (f g : A) :
    Localization.Away f ⊗[A] Localization.Away g ≃ₐ[A] Localization.Away (f * g) :=
  have : IsLocalization.Away (f * g) (Localization.Away f ⊗[A] Localization.Away g) :=
    IsLocalization.Away.mul' (Localization.Away f) _ f g
  IsLocalization.algEquiv (Submonoid.powers (f * g)) _ _

/-- _lTf_L0yvrU-17311 (4:48:31) [prop] For `A' = ∏ A_{f_i}` (finite product), one has
`A' ⊗_A A' ≃ ∏_{i,j} A_{f_i f_j}`, as `A`-algebras. -/
@[buffalo "_lTf_L0yvrU-17311"]
def prop_17311_algEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → A) :
    (∀ i, Localization.Away (f i)) ⊗[A] (∀ i, Localization.Away (f i)) ≃ₐ[A]
      ∀ i j, Localization.Away (f i * f j) :=
  (Algebra.TensorProduct.comm A _ _).trans
    ((Algebra.TensorProduct.piRight A A _ _).trans
      (AlgEquiv.piCongrRight fun i =>
        (Algebra.TensorProduct.comm A _ _).trans
          ((Algebra.TensorProduct.piRight A A _ _).trans
            (AlgEquiv.piCongrRight fun j => awayTensorAway (f i) (f j)))))

/-- The isomorphism `A' ⊗_A A' ≃ ∏_{i,j} A_{f_i f_j}` sends `a ⊗ 1` to the family of the
restrictions of the `a_i`, and `1 ⊗ a` to that of the restrictions of the `a_j`. Thus an
isomorphism of the two inverse images on `A' ⊗ A'` of an `A'`-module `(M_i)` is the same as a
family of isomorphisms of `M_i` with `M_j` over `A_{f_i f_j}`. -/
@[buffalo "thSz9ZHDK9o-5165"]
theorem prop_5165_tmul {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → A)
    (a b : ∀ i, Localization.Away (f i)) (i j : ι) :
    prop_17311_algEquiv f (a ⊗ₜ[A] b) i j =
      IsLocalization.Away.lift (f i) (g := algebraMap A (Localization.Away (f i * f j)))
          (isUnit_of_dvd_unit (map_dvd _ ⟨f j, rfl⟩)
            (IsLocalization.Away.algebraMap_isUnit (f i * f j))) (a i) *
        IsLocalization.Away.lift (f j) (g := algebraMap A (Localization.Away (f i * f j)))
          (isUnit_of_dvd_unit (map_dvd _ ⟨f i, mul_comm _ _⟩)
            (IsLocalization.Away.algebraMap_isUnit (f i * f j))) (b j) := by
  change awayTensorAway (f i) (f j) (a i ⊗ₜ[A] b j) = _
  have h1 : (awayTensorAway (f i) (f j)).toRingHom.comp
      Algebra.TensorProduct.includeLeftRingHom = IsLocalization.Away.lift (f i)
        (g := algebraMap A (Localization.Away (f i * f j)))
          (isUnit_of_dvd_unit (map_dvd _ ⟨f j, rfl⟩)
            (IsLocalization.Away.algebraMap_isUnit (f i * f j))) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (f i)) (RingHom.ext fun x => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.lift_eq]
    exact (awayTensorAway (f i) (f j)).commutes x
  have h2 : (awayTensorAway (f i) (f j)).toRingHom.comp
      (Algebra.TensorProduct.includeRight : _ →ₐ[A] _).toRingHom = IsLocalization.Away.lift (f j)
        (g := algebraMap A (Localization.Away (f i * f j)))
          (isUnit_of_dvd_unit (map_dvd _ ⟨f i, mul_comm _ _⟩)
            (IsLocalization.Away.algebraMap_isUnit (f i * f j))) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (f j)) (RingHom.ext fun x => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.lift_eq]
    exact ((awayTensorAway (f i) (f j)).toAlgHom.comp
      Algebra.TensorProduct.includeRight).commutes x
  rw [← h1, ← h2]
  change _ = awayTensorAway (f i) (f j) (a i ⊗ₜ[A] 1) * awayTensorAway (f i) (f j) (1 ⊗ₜ[A] b j)
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end Rings

/-! ### The sheaf condition for a covering of a basic open set -/

section Sheaf

open TopologicalSpace AlgebraicGeometry

variable {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M] [Module A M]

theorem dvd_pow_of_basicOpen_le {f g : A}
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) : ∃ n : ℕ, f ∣ g ^ n := by
  rw [PrimeSpectrum.basicOpen_le_basicOpen_iff, Ideal.mem_radical_iff] at h
  exact h.imp fun n hn => Ideal.mem_span_singleton.1 hn

/-- The sheaf `M~`, as a sheaf of `A`-modules. -/
abbrev tildeSheaf (A M : Type u) [CommRing A] [AddCommGroup M] [Module A M] :
    TopCat.Sheaf (ModuleCat.{u} A) (Spec (CommRingCat.of A)) :=
  modulesSpecToSheaf.obj (tilde (R := CommRingCat.of A) (ModuleCat.of A M))

/-- The map from `M` to the sections of `M~` over an open set. -/
abbrev toTilde (U : (Spec (CommRingCat.of A)).Opens) :
    M →ₗ[A] (tildeSheaf A M).obj.obj (.op U) :=
  (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A M) U).hom

theorem toTilde_isLocalizedModule (f : A) : IsLocalizedModule (Submonoid.powers f)
    (toTilde (A := A) (M := M) (PrimeSpectrum.basicOpen f)) :=
  have key : ∀ (R : CommRingCat.{u}) (N : ModuleCat.{u} R) (g : R),
      IsLocalizedModule (Submonoid.powers g) (tilde.toOpen N (PrimeSpectrum.basicOpen g)).hom :=
    fun _ _ _ => inferInstance
  key (CommRingCat.of A) (ModuleCat.of A M) f

theorem map_eq_map_of_eq {X : TopCat.{u}} (F : TopCat.Presheaf (ModuleCat.{u} A) X)
    {U V W W' : Opens X} (h : W' = W) (a : W ⟶ U) (b : W ⟶ V) {s : F.obj (.op U)}
    {t : F.obj (.op V)} (H : F.map (eqToHom h ≫ a).op s = F.map (eqToHom h ≫ b).op t) :
    F.map a.op s = F.map b.op t := by
  subst h
  rwa [eqToHom_refl, Category.id_comp, Category.id_comp] at H

/-- `M_f ≃ Γ(X_f, M~)`. -/
def tildeEquiv (f : A) :
    MAway M f ≃ₗ[A] (tildeSheaf A M).obj.obj (.op (PrimeSpectrum.basicOpen f)) :=
  have := toTilde_isLocalizedModule (M := M) f
  IsLocalizedModule.linearEquiv (Submonoid.powers f) (toMAway f) (toTilde _)

theorem tildeEquiv_toMAway (f : A) (m : M) : tildeEquiv f (toMAway f m) = toTilde _ m :=
  have := toTilde_isLocalizedModule (M := M) f
  IsLocalizedModule.linearEquiv_apply (Submonoid.powers f) (toMAway f) (toTilde _) m

theorem tildeEquiv_res {f g : A} (h : ∃ n : ℕ, f ∣ g ^ n)
    (i : PrimeSpectrum.basicOpen g ⟶ PrimeSpectrum.basicOpen f) (x : MAway M f) :
    (tildeSheaf A M).obj.map i.op (tildeEquiv f x) = tildeEquiv g (resMAway h x) := by
  have : ((tildeSheaf A M).obj.map i.op).hom.comp (tildeEquiv f).toLinearMap =
      (tildeEquiv g).toLinearMap.comp (resMAway h) := by
    refine MAway_ext ?_ fun m => ?_
    · have h1 := isUnit_end_of_dvd_pow (M := M) h
      rw [Module.End.isUnit_iff] at h1 ⊢
      have h2 : ⇑(algebraMap A (Module.End A _) f) =
          (tildeEquiv (M := M) g) ∘ (algebraMap A (Module.End A (MAway M g)) f) ∘
            (tildeEquiv g).symm := by
        funext y
        change f • y = tildeEquiv g (f • (tildeEquiv g).symm y)
        rw [map_smul, LinearEquiv.apply_symm_apply]
      refine (congrArg Function.Bijective h2).mpr ?_
      exact (tildeEquiv g).bijective.comp (h1.comp (tildeEquiv g).symm.bijective)
    · change (tildeSheaf A M).obj.map i.op (tildeEquiv f (toMAway f m)) =
        tildeEquiv g (resMAway h (toMAway f m))
      rw [resMAway_toMAway, tildeEquiv_toMAway, tildeEquiv_toMAway]
      exact ConcreteCategory.congr_hom
        (tilde.toOpen_res (R := CommRingCat.of A) (ModuleCat.of A M) _ _ i) m
  exact DFunLike.congr_fun this x

/-- _lTf_L0yvrU-15707 (4:21:47) [thm] `f ↦ M_f` is a sheaf on the base of open sets `X_f`: for a
covering of `X_g` by a family (finite or not) of open sets `X_{f_i}`, the sequence
`M_g → ∏ M_{f_i} ⇉ ∏ M_{f_i f_j}` is exact, i.e. a family of elements of the `M_{f_i}` whose
restrictions to the `M_{f_i f_j}` agree comes from a unique element of `M_g`. -/
@[buffalo "_lTf_L0yvrU-15707"]
theorem thm_15707_all {ι : Type*} (g : A) (f : ι → A)
    (hcov : PrimeSpectrum.basicOpen g = ⨆ i, PrimeSpectrum.basicOpen (f i))
    (x : ∀ i, MAway M (f i))
    (hx : ∀ i j, resMAway ⟨1, f j, pow_one _⟩ (x i) =
      resMAway (f := f j) (g := f i * f j) ⟨1, f i, by rw [pow_one, mul_comm]⟩ (x j)) :
    ∃! y : MAway M g, ∀ i, resMAway
      (dvd_pow_of_basicOpen_le
        ((le_iSup (fun i => PrimeSpectrum.basicOpen (f i)) i).trans hcov.ge)) y = x i := by
  have hle : ∀ i, PrimeSpectrum.basicOpen (f i) ≤ PrimeSpectrum.basicOpen g :=
    fun i => (le_iSup (fun i => PrimeSpectrum.basicOpen (f i)) i).trans hcov.ge
  have hcomp : TopCat.Presheaf.IsCompatible (tildeSheaf A M).obj
      (fun i => PrimeSpectrum.basicOpen (f i)) fun i => tildeEquiv (f i) (x i) := by
    intro i j
    have hij : PrimeSpectrum.basicOpen (f i * f j) =
        PrimeSpectrum.basicOpen (f i) ⊓ PrimeSpectrum.basicOpen (f j) :=
      PrimeSpectrum.basicOpen_mul _ _
    refine map_eq_map_of_eq _ hij _ _ ?_
    exact (tildeEquiv_res _ _ _).trans
      ((congrArg _ (hx i j)).trans (tildeEquiv_res _ _ _).symm)
  obtain ⟨s, hs, hs'⟩ := (tildeSheaf A M).existsUnique_gluing' _ (PrimeSpectrum.basicOpen g)
    (fun i => homOfLE (hle i)) hcov.le _ hcomp
  refine ⟨(tildeEquiv g).symm s, fun i => (tildeEquiv (f i)).injective ?_, fun y hy => ?_⟩
  · rw [← tildeEquiv_res _ (homOfLE (hle i)), LinearEquiv.apply_symm_apply]
    exact hs i
  · rw [LinearEquiv.eq_symm_apply]
    exact hs' _ fun i => (tildeEquiv_res _ _ _).trans (congrArg _ (hy i))

end Sheaf

end

end Buffalo.AG.Part03
