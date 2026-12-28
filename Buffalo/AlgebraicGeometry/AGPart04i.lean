/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 04: global functions on projective space

The global sections of the structure sheaf of the projective space `ℙⁿ`, `n ≥ 1`, over a field are
the constants; so `ℙⁿ` is not affine.

## Implementation notes

`ℙⁿ` is `Proj k[X₀, …, Xₙ]`. A section `s` is described by its restrictions to the charts
`Spec k[X₀, …, Xₙ]_{(X_i)}` of the points where `X_i ≠ 0` (`secAway`).

## References

* the Buffalo lectures on algebraic geometry (1973), 13 June 1973, video `thSz9ZHDK9o`, 3:31:05
  (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

universe u

namespace Buffalo.AG.Part04

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k] (n : ℕ)

/-- The grading of `k[X₀, …, Xₙ]`. -/
abbrev gr : ℕ → Submodule k (MvPolynomial (Fin (n + 1)) k) :=
  homogeneousSubmodule (Fin (n + 1)) k

/-- The projective space `ℙⁿ` over `k`. -/
abbrev projSpace : Scheme.{u} := Proj (gr k n)

/-- The structure morphism of `ℙⁿ`. -/
def projSpaceStr : projSpace k n ⟶ Spec (.of k) :=
  Proj.toSpecZero (gr k n) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (gr k n 0)))

variable {k n}

/-- The restriction of a global section to the chart of a homogeneous element `f`. -/
def secAway {f : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (hf : f ∈ gr k n m) (hm : 0 < m) :
    Γ(projSpace k n, ⊤) ⟶ .of (Away (gr k n) f) :=
  (Proj.awayι (gr k n) f hf hm).appTop ≫ (Scheme.ΓSpecIso _).hom

theorem secAway_awayMap {f g x : MvPolynomial (Fin (n + 1)) k} {m m' : ℕ} (hf : f ∈ gr k n m)
    (hm : 0 < m) (hg : g ∈ gr k n m') (hx : x = f * g) (hxm : x ∈ gr k n (m + m'))
    (s : Γ(projSpace k n, ⊤)) :
    awayMap (gr k n) hg hx (secAway hf hm s) =
      secAway hxm (hm.trans_le (m.le_add_right m')) s := by
  have h1 := Proj.SpecMap_awayMap_awayι (gr k n) hf hm hg hx
  have h2 : secAway hf hm ≫ CommRingCat.ofHom (awayMap (gr k n) hg hx) =
      secAway hxm (hm.trans_le (m.le_add_right m')) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((Proj.awayι (gr k n) f hf hm).appTop ≫ ·)
      (Scheme.ΓSpecIso_naturality _).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine congrArg (· ≫ (Scheme.ΓSpecIso _).hom) ?_
    exact (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop h1)
  exact ConcreteCategory.congr_hom h2 s

/-- The constant function on `ℙⁿ` defined by `c`. -/
def constSec (c : k) : Γ(projSpace k n, ⊤) :=
  (projSpaceStr k n).appTop ((Scheme.ΓSpecIso (.of k)).inv c)

/-- The constant `c` in the ring of a chart. -/
def constAway (f : MvPolynomial (Fin (n + 1)) k) : k →+* Away (gr k n) f :=
  (fromZeroRingHom (gr k n) (Submonoid.powers f)).comp (algebraMap k (gr k n 0))

theorem secAway_constSec {f : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (hf : f ∈ gr k n m)
    (hm : 0 < m) (c : k) : secAway hf hm (constSec c) = constAway f c := by
  have h1 : Proj.awayι (gr k n) f hf hm ≫ projSpaceStr k n =
      Spec.map (CommRingCat.ofHom (constAway f)) := by
    rw [projSpaceStr, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have h2 : (Scheme.ΓSpecIso (.of k)).inv ≫ (projSpaceStr k n).appTop ≫ secAway hf hm =
      CommRingCat.ofHom (constAway f) := by
    refine (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) (Category.assoc _ _ _).symm).trans ?_
    have h3 : (projSpaceStr k n).appTop ≫ (Proj.awayι (gr k n) f hf hm).appTop =
        (Spec.map (CommRingCat.ofHom (constAway f))).appTop :=
      (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop h1)
    refine (congrArg (fun z => (Scheme.ΓSpecIso (.of k)).inv ≫ z ≫ (Scheme.ΓSpecIso _).hom)
      h3).trans ?_
    rw [Scheme.ΓSpecIso_naturality]
    exact Iso.inv_hom_id_assoc _ _
  rw [constSec, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, h2]
  exact CommRingCat.ofHom_apply _ _

theorem X_mem_gr (i : Fin (n + 1)) : (X i : MvPolynomial (Fin (n + 1)) k) ∈ gr k n 1 :=
  isHomogeneous_X k i

theorem val_constAway (f : MvPolynomial (Fin (n + 1)) k) (c : k) :
    (constAway f c).val =
      algebraMap (MvPolynomial (Fin (n + 1)) k) (Localization.Away f) (C c) :=
  Localization.mk_one_eq_algebraMap _

/-- A homogeneous polynomial `p` of degree `r` that is divisible by `X_i ^ r` is `c X_i ^ r`. -/
theorem exists_eq_C_mul {p : MvPolynomial (Fin (n + 1)) k} {r : ℕ} (hp : p ∈ gr k n r)
    {i : Fin (n + 1)} (h : X i ^ r ∣ p) : ∃ c : k, p = C c * X i ^ r := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨q.coeff 0, ?_⟩
  rw [mul_comm]
  congr 1
  ext d
  rw [coeff_C]
  split_ifs with hd
  · rw [hd]
  · by_contra hq
    have h1 : (X i ^ r * q).coeff (Finsupp.single i r + d) ≠ 0 := by
      rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
      exact hq
    have h2 := (mem_homogeneousSubmodule _ _).1 hp h1
    have h3 : d.degree = 0 := by
      have h4 : (Finsupp.single i r + d).degree = r := by
        rw [Finsupp.degree_eq_weight_one]
        exact h2
      rw [map_add, Finsupp.degree_single] at h4
      omega
    exact hd ((Finsupp.degree_eq_zero_iff d).1 h3).symm

/-- A global section is given on two different charts by the same constant. -/
theorem exists_constAway {i j : Fin (n + 1)} (hij : i ≠ j) (s : Γ(projSpace k n, ⊤)) :
    ∃ c : k, secAway (X_mem_gr i) one_pos s = constAway (X i) c ∧
      secAway (X_mem_gr j) one_pos s = constAway (X j) c := by
  obtain ⟨r, p, hp, h1⟩ := Away.mk_surjective (gr k n) (X_mem_gr i)
    (secAway (X_mem_gr i) one_pos s)
  obtain ⟨t, q, hq, h2⟩ := Away.mk_surjective (gr k n) (X_mem_gr j)
    (secAway (X_mem_gr j) one_pos s)
  have hx : (X i * X j : MvPolynomial (Fin (n + 1)) k) ∈ gr k n (1 + 1) :=
    SetLike.mul_mem_graded (X_mem_gr i) (X_mem_gr j)
  have e1 := secAway_awayMap (X_mem_gr i) one_pos (X_mem_gr j) rfl hx s
  have e2 := secAway_awayMap (X_mem_gr j) one_pos (X_mem_gr i) (mul_comm _ _) hx s
  rw [← h1, awayMap_mk] at e1
  rw [← h2, awayMap_mk] at e2
  have e3 := congrArg HomogeneousLocalization.val (e1.trans e2.symm)
  rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at e3
  obtain ⟨⟨_, w, rfl⟩, e4⟩ := e3
  have hi : (X i : MvPolynomial (Fin (n + 1)) k) ≠ 0 := X_ne_zero i
  have hj : (X j : MvPolynomial (Fin (n + 1)) k) ≠ 0 := X_ne_zero j
  have e5 : p * X j ^ t = q * X i ^ r := by
    have e6 := mul_left_cancel₀ (pow_ne_zero w (mul_ne_zero hi hj)) e4
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero t hi) (pow_ne_zero r hj)) ?_
    simp only [mul_pow] at e6
    linear_combination e6
  have hdvd : X i ^ r ∣ p := by
    refine Prime.pow_dvd_of_dvd_mul_right (prime_X (R := k) (i := i)) r (a := p) (b := X j ^ t)
      (fun h => hij ?_) ⟨q, e5.trans (mul_comm _ _)⟩
    exact X_dvd_X.1 ((prime_X (R := k) (i := i)).dvd_of_dvd_pow h)
  obtain ⟨c, hc⟩ := exists_eq_C_mul (by simpa using hp) hdvd
  have hq' : q = C c * X j ^ t := by
    refine mul_right_cancel₀ (pow_ne_zero r hi) ?_
    rw [← e5, hc]
    ring
  have key : ∀ (l : Fin (n + 1)) (v : ℕ) (a : MvPolynomial (Fin (n + 1)) k)
      (ha : a ∈ gr k n (v • 1)), a = C c * X l ^ v →
        Away.mk (gr k n) (X_mem_gr l) v a ha = constAway (X l) c := by
    rintro l v a ha rfl
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, val_constAway, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul,
      ← map_mul]
  exact ⟨c, h1.symm.trans (key i r p hp hc), h2.symm.trans (key j t q hq hq')⟩

theorem constAway_injective (i : Fin (n + 1)) :
    Function.Injective (constAway (k := k) (n := n) (X i)) := by
  have h : Nontrivial (Away (gr k n) (X i)) := by
    refine ⟨0, 1, fun h => ?_⟩
    have h1 := congrArg HomogeneousLocalization.val h
    rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_one] at h1
    have h2 : Function.Injective (algebraMap (MvPolynomial (Fin (n + 1)) k)
        (Localization.Away (X i : MvPolynomial (Fin (n + 1)) k))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero i))
    exact zero_ne_one (h2 ((map_zero _).trans (h1.trans (map_one _).symm)))
  exact (constAway (k := k) (n := n) (X i)).injective

/-- The charts of the `X_i` cover `ℙⁿ`. -/
theorem irrelevant_le : (HomogeneousIdeal.irrelevant (gr k n)).toIdeal ≤
    Ideal.span (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k)) := by
  intro p hp
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro d hd
  by_contra! h
  have h1 : d = 0 := Finsupp.ext fun i => h i trivial
  have h2 : homogeneousComponent 0 p = 0 := (decomposition.decompose'_apply p 0).symm.trans
    ((HomogeneousIdeal.mem_irrelevant_iff (gr k n) p).1 hp)
  rw [homogeneousComponent_zero, C_eq_zero] at h2
  rw [h1, mem_support_iff] at hd
  exact hd h2

/-- Two global sections that agree on the charts of the `X_i` are equal. -/
theorem ext_secAway {s t : Γ(projSpace k n, ⊤)}
    (h : ∀ i, secAway (X_mem_gr i) one_pos s = secAway (X_mem_gr i) one_pos t) : s = t := by
  let 𝒰 := Proj.affineOpenCoverOfIrrelevantLESpan (gr k n) (fun i : Fin (n + 1) => X i)
    (m := fun _ => 1) X_mem_gr (fun _ => one_pos) irrelevant_le
  refine Scheme.OpenCover.ext_elem s t 𝒰.openCover fun i => ?_
  let f : MvPolynomial (Fin (n + 1)) k := X i
  have h1 : Function.Injective (Scheme.ΓSpecIso (.of (Away (gr k n) f))).hom :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1
  exact h1 (h i)

/-- thSz9ZHDK9o-12665 (3:31:05) [prop] The only global functions on the projective space `ℙⁿ`,
`n ≥ 1`, over a field `k` are the constants: `k → Γ(ℙⁿ, 𝒪)` is bijective. So `ℙⁿ` is not affine. -/
@[buffalo "thSz9ZHDK9o-12665"]
theorem prop_12665_scheme (k : Type u) [Field k] (n : ℕ) (hn : 1 ≤ n) :
    Function.Bijective (constSec : k → Γ(projSpace k n, ⊤)) ∧ ¬ IsAffine (projSpace k n) := by
  let o : Fin (n + 1) := ⟨1, by omega⟩
  have ho : (0 : Fin (n + 1)) ≠ o := fun h => by
    have := congrArg Fin.val h
    exact absurd this zero_ne_one
  have hbij : Function.Bijective (constSec : k → Γ(projSpace k n, ⊤)) := by
    constructor
    · intro a b hab
      apply constAway_injective (n := n) 0
      rw [← secAway_constSec (X_mem_gr 0) one_pos, ← secAway_constSec (X_mem_gr 0) one_pos, hab]
    · intro s
      obtain ⟨c, hc, -⟩ := exists_constAway ho s
      refine ⟨c, ext_secAway fun i => ?_⟩
      rw [secAway_constSec]
      by_cases hi : (0 : Fin (n + 1)) = i
      · subst hi
        exact hc.symm
      · obtain ⟨c', h0, h1⟩ := exists_constAway hi s
        rw [h1, constAway_injective 0 (hc.symm.trans h0)]
  refine ⟨hbij, fun haff => ?_⟩
  -- `Γ(ℙⁿ, 𝒪)` is a field, so `ℙⁿ` would have only one point
  have hsurj : Function.Surjective (projSpaceStr k n).appTop := fun s => by
    obtain ⟨c, hc⟩ := hbij.2 s
    exact ⟨_, hc⟩
  have hsub : Subsingleton (projSpace k n) := by
    have h1 : Subsingleton (PrimeSpectrum Γ(projSpace k n, ⊤)) := by
      let φ : k →+* Γ(projSpace k n, ⊤) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ (projSpaceStr k n).appTop).hom
      exact (PrimeSpectrum.comap_injective_of_surjective φ hbij.2).subsingleton
    exact (projSpace k n).isoSpec.hom.homeomorph.injective.subsingleton (β := PrimeSpectrum _)
  let ι₀ := Proj.awayι (gr k n) (X 0) (X_mem_gr 0) one_pos
  have hι : IsIso ι₀ := by
    have hne : Nonempty (Spec (.of (Away (gr k n) (X 0)))) := by
      have : Nontrivial (Away (gr k n) (X 0)) :=
        (constAway_injective (k := k) (n := n) 0).nontrivial
      exact inferInstanceAs (Nonempty (PrimeSpectrum (Away (gr k n) (X 0))))
    have : Surjective ι₀ := ⟨fun x => ⟨hne.some, Subsingleton.elim _ _⟩⟩
    exact (isIso_iff_isOpenImmersion_and_surjective ι₀).2 ⟨inferInstance, this⟩
  have hι' : IsIso ι₀.appTop := inferInstanceAs (IsIso (ι₀.app ⊤))
  have h3 : Function.Surjective (secAway (k := k) (n := n) (X_mem_gr 0) one_pos) :=
    ((ConcreteCategory.isIso_iff_bijective (secAway (k := k) (n := n) (X_mem_gr 0) one_pos)).1
      (IsIso.comp_isIso' hι' inferInstance)).2
  -- the function `X₁ / X₀` would be constant
  obtain ⟨s, hs⟩ := h3 (Away.mk (gr k n) (X_mem_gr 0) 1 (X o) (X_mem_gr o))
  obtain ⟨c, rfl⟩ := hbij.2 s
  rw [secAway_constSec] at hs
  have h4 := congrArg HomogeneousLocalization.val hs
  rw [Away.val_mk, val_constAway, Localization.mk_eq_mk', eq_comm,
    IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at h4
  have h5 := IsLocalization.injective (Localization.Away (X 0 : MvPolynomial (Fin (n + 1)) k))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero 0)) h4
  have h6 : (X 0 : MvPolynomial (Fin (n + 1)) k) ∣ X o := ⟨C c, h5.trans (by
    change C c * X 0 ^ 1 = X 0 * C c
    rw [pow_one, mul_comm])⟩
  exact ho (X_dvd_X.1 h6)

end

end Buffalo.AG.Part04
