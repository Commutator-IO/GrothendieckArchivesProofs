/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder145ProfiniteSigma
public import Grothendieck.GroupTheory.GTGroup
import Grothendieck.Attr

/-!
# Folder 145, pages 7 to 11: the exponents `p`, and the relations (I) and (II)

Pages 7 to 11 describe the exterior automorphisms `u` of `π = π̂_{0,3}` that respect the loops and
commute with `𝔖₃`, by `p = χ(u) ∈ ℤ̂*` and `g ∈ π`, subject to the boxed relation of page 7,

`l₀ᵖ · int(g)(l₁ᵖ) · int(g ρ(g))(l_∞ᵖ) = 1`,

and to the relation of page 9, `g l₁^q σ_∞(g) = l₀^{-q}`. This file is about the set of the `p` that
occur, and about the link with the Grothendieck–Teichmüller group. The statements are ours, except
where a page is given.

## Main results

* `two_mul_ab`: a solution of the relation of page 7 has `2 (a + b) = 1 - p`, where `a` and `b` are
  the exponents of `l₀` and `l₁` in `g`. So `g` determines `p` (`eq_of_gamma`): on page 10, the map
  `γ` alone is injective (`inner_iff_gamma`);
* `two_mul_beta`: the exponent `β = q` of pages 9 and 11 is `(p - 1)/2`;
* `solutions_iff_gt`: the solutions `(p, g)` of the two relations are the
  `g = l₀^α f⁻¹ l₁^{-m-α}`, where `p = 2m + 1`, `f` is in the closed derived subgroup and satisfies
  the relations (I) and (II) of the Grothendieck–Teichmüller group;
* `exponents`: the subgroup of `ℤ̂*` of the `p` that occur; it contains `-1`
  (`neg_one_mem_exponents`) and is closed (`isClosed_exponents`);
* `mem_exponents_iff_finite`: `p` occurs if and only if the two relations have a solution modulo
  each open normal subgroup of `π`;
* `mem_exponents_iff_gt`: `p` occurs if and only if `p = 2m + 1` for a pair `(p, f)` with (I), (II);
* `exponents_eq_range`: `exponents` is the image of the group `GTPair`.

## What is known

Every `p ∈ ℤ̂*` occurs: the Galois group of `ℚ` acts on `π` by the pairs of the
Grothendieck–Teichmüller group, with the cyclotomic character for `p`, and this character is onto
`ℤ̂*` (see the reference). This is not proved here. The class-two quotient used for `two_mul_ab`
gives no condition on `p` alone.

## References

* Y. Ihara, *Braids, Galois groups, and some arithmetic functions*, Proceedings of the International
  Congress of Mathematicians, Kyoto 1990, pp. 99–120
-/

@[expose] public section

namespace Grothendieck.Folder145.Hat

open Folder140_2
open GTInvertibility (ZHat subst subst_x subst_y hom_ext' RelI RelII GTPair)
open scoped commutatorElement

/-- The power `g^a`, `a ∈ ℤ̂`, in a profinite group. -/
local infixr:80 " ^ᶻ " => GTInvertibility.pow

/-! ### A quotient of class two -/

/-- The group of the triples `(a, b, c)` of elements of `ℤ̂` with the law
`(a, b, c) (a', b', c') = (a + a', b + b', c + c' + a b' - a' b)`. -/
def Heis : Type := ZHat × ZHat × ZHat

namespace Heis

noncomputable instance : TopologicalSpace Heis :=
  inferInstanceAs (TopologicalSpace (ZHat × ZHat × ZHat))
instance : CompactSpace Heis := inferInstanceAs (CompactSpace (ZHat × ZHat × ZHat))
instance : TotallyDisconnectedSpace Heis :=
  inferInstanceAs (TotallyDisconnectedSpace (ZHat × ZHat × ZHat))

/-- The triple `(a, b, c)`. -/
noncomputable def mk (a b c : ZHat) : Heis := (a, b, c)

/-- The first coordinate. -/
def fst (v : Heis) : ZHat := Prod.fst v

/-- The second coordinate. -/
def snd (v : Heis) : ZHat := (Prod.snd v).1

/-- The third coordinate. -/
def trd (v : Heis) : ZHat := (Prod.snd v).2

theorem ext {v w : Heis} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) (h3 : v.trd = w.trd) : v = w :=
  Prod.ext h1 (Prod.ext h2 h3)

theorem continuous_fst : Continuous fst := _root_.continuous_fst
theorem continuous_snd : Continuous snd := _root_.continuous_fst.comp _root_.continuous_snd
theorem continuous_trd : Continuous trd := _root_.continuous_snd.comp _root_.continuous_snd

theorem continuous_mk {T : Type*} [TopologicalSpace T] {a b c : T → ZHat} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun t => mk (a t) (b t) (c t) :=
  ha.prodMk (hb.prodMk hc)

noncomputable instance : Mul Heis :=
  ⟨fun v w => mk (v.fst + w.fst) (v.snd + w.snd) (v.trd + w.trd + v.fst * w.snd - w.fst * v.snd)⟩
noncomputable instance : One Heis := ⟨mk 0 0 0⟩
noncomputable instance : Inv Heis := ⟨fun v => mk (-v.fst) (-v.snd) (-v.trd)⟩

@[simp] theorem fst_mk (a b c : ZHat) : (mk a b c).fst = a := rfl
@[simp] theorem snd_mk (a b c : ZHat) : (mk a b c).snd = b := rfl
@[simp] theorem trd_mk (a b c : ZHat) : (mk a b c).trd = c := rfl
@[simp] theorem fst_mul (v w : Heis) : (v * w).fst = v.fst + w.fst := rfl
@[simp] theorem snd_mul (v w : Heis) : (v * w).snd = v.snd + w.snd := rfl
@[simp] theorem trd_mul (v w : Heis) :
    (v * w).trd = v.trd + w.trd + v.fst * w.snd - w.fst * v.snd := rfl
@[simp] theorem fst_one : (1 : Heis).fst = 0 := rfl
@[simp] theorem snd_one : (1 : Heis).snd = 0 := rfl
@[simp] theorem trd_one : (1 : Heis).trd = 0 := rfl
@[simp] theorem fst_inv (v : Heis) : v⁻¹.fst = -v.fst := rfl
@[simp] theorem snd_inv (v : Heis) : v⁻¹.snd = -v.snd := rfl
@[simp] theorem trd_inv (v : Heis) : v⁻¹.trd = -v.trd := rfl

noncomputable instance : Group Heis :=
  Group.ofLeftAxioms
    (fun u v w => ext (by simp [add_assoc]) (by simp [add_assoc]) (by simp; ring))
    (fun v => ext (by simp) (by simp) (by simp))
    (fun v => ext (by simp) (by simp) (by simp))

instance : IsTopologicalGroup Heis where
  continuous_mul := by
    have h1 := continuous_fst.comp (_root_.continuous_fst (X := Heis) (Y := Heis))
    have h2 := continuous_snd.comp (_root_.continuous_fst (X := Heis) (Y := Heis))
    have h3 := continuous_trd.comp (_root_.continuous_fst (X := Heis) (Y := Heis))
    have k1 := continuous_fst.comp (_root_.continuous_snd (X := Heis) (Y := Heis))
    have k2 := continuous_snd.comp (_root_.continuous_snd (X := Heis) (Y := Heis))
    have k3 := continuous_trd.comp (_root_.continuous_snd (X := Heis) (Y := Heis))
    exact continuous_mk (h1.add k1) (h2.add k2)
      (((h3.add k3).add (h1.mul k2)).sub (k1.mul h2))
  continuous_inv := continuous_mk continuous_fst.neg continuous_snd.neg continuous_trd.neg

/-- The powers with exponent in `ℤ̂`. -/
theorem pow_eq (v : Heis) (n : ZHat) :
    v ^ᶻ n = mk (v.fst * n) (v.snd * n) (v.trd * n) := by
  have hc : Continuous fun t : TauCeti.zHat.{0} => (Additive.ofMul t : ZHat) := continuous_ofMul
  have hm (a : ZHat) : Continuous fun t : TauCeti.zHat.{0} => a * (Additive.ofMul t : ZHat) :=
    (continuous_const : Continuous fun _ : TauCeti.zHat.{0} => a).mul hc
  let φ : TauCeti.zHat.{0} →ₜ* Heis :=
    { toFun := fun t => mk (v.fst * .ofMul t) (v.snd * .ofMul t) (v.trd * .ofMul t)
      map_one' := ext (by simp) (by simp) (by simp)
      map_mul' := fun s t => ext (by simp [mul_add]) (by simp [mul_add]) (by simp; ring)
      continuous_toFun := continuous_mk (hm _) (hm _) (hm _) }
  have h : TauCeti.zHat.lift v = φ := (TauCeti.zHat.lift_unique v φ (by
    change mk (v.fst * .ofMul TauCeti.zHat.gen) (v.snd * .ofMul TauCeti.zHat.gen)
      (v.trd * .ofMul TauCeti.zHat.gen) = v
    rw [TauCeti.zHat.ofMul_gen, mul_one, mul_one, mul_one]
    rfl)).symm
  exact DFunLike.congr_fun h n.toMul

end Heis

variable {π : Type} [Group π] [TopologicalSpace π] [IsTopologicalGroup π] [CompactSpace π]
  [TotallyDisconnectedSpace π] {l₀ l₁ : π} (hb : IsFreeProfinite ![l₀, l₁])

/-! ### The exponents of `g` -/

/-- The boxed relation of page 7, `l₀ᵖ · int(g)(l₁ᵖ) · int(g ρ(g))(l_∞ᵖ) = 1`: its left side. -/
@[montpellier "145, 7"]
noncomputable def word7 (p : ZHat) (g : π) : π :=
  l₀ ^ᶻ p * (g * l₁ ^ᶻ p * g⁻¹) * (g * rho hb g * (l₀ * l₁)⁻¹ ^ᶻ p * (g * rho hb g)⁻¹)

/-- The relation of page 9, `g l₁^q σ_∞(g) = l₀^r` with `r = -q`, in the form
`g l₁^q σ_∞(g) l₀^q = 1`: its left side. -/
@[montpellier "145, 9"]
noncomputable def word9 (q : ZHat) (g : π) : π := g * l₁ ^ᶻ q * sInf hb g * l₀ ^ᶻ q

theorem word9_eq_one_iff (q : ZHat) (g : π) :
    word9 hb q g = 1 ↔ g * l₁ ^ᶻ q * sInf hb g = l₀ ^ᶻ (-q) := by
  rw [word9, mul_eq_one_iff_eq_inv, zpow_neg]

theorem exists_word9_iff (g : π) :
    (∃ q, word9 hb q g = 1) ↔ ∃ q r : ZHat, g * l₁ ^ᶻ q * sInf hb g = l₀ ^ᶻ r := by
  constructor
  · rintro ⟨q, h⟩
    exact ⟨q, _, (word9_eq_one_iff hb q g).1 h⟩
  · rintro ⟨q, r, h⟩
    obtain rfl := rel_exponents hb h
    exact ⟨q, (word9_eq_one_iff hb q g).2 h⟩

/-- The homomorphism from `π` to the group of class two. -/
noncomputable def toHeis : π →ₜ* Heis := subst hb (Heis.mk 1 0 0) (Heis.mk 0 1 0)

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
theorem toHeis_fst (x : π) : (toHeis hb x).fst = ab0 hb x := by
  let φ : Heis →ₜ* TauCeti.zHat.{0} :=
    { toFun := fun v => v.fst.toMul
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_toMul.comp Heis.continuous_fst }
  have h : φ.comp (toHeis hb) = subst hb TauCeti.zHat.gen 1 := by
    refine hom_ext' hb ?_ ?_
    · change (Heis.fst (toHeis hb l₀)).toMul = _
      rw [toHeis, subst_x, subst_x]
      exact TauCeti.zHat.toMul_one
    · change (Heis.fst (toHeis hb l₁)).toMul = _
      rw [toHeis, subst_y, subst_y]
      rfl
  exact congrArg Additive.ofMul (DFunLike.congr_fun h x)

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
theorem toHeis_snd (x : π) : (toHeis hb x).snd = ab1 hb x := by
  let φ : Heis →ₜ* TauCeti.zHat.{0} :=
    { toFun := fun v => v.snd.toMul
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_toMul.comp Heis.continuous_snd }
  have h : φ.comp (toHeis hb) = subst hb 1 TauCeti.zHat.gen := by
    refine hom_ext' hb ?_ ?_
    · change (Heis.snd (toHeis hb l₀)).toMul = _
      rw [toHeis, subst_x, subst_x]
      rfl
    · change (Heis.snd (toHeis hb l₁)).toMul = _
      rw [toHeis, subst_y, subst_y]
      exact TauCeti.zHat.toMul_one
  exact congrArg Additive.ofMul (DFunLike.congr_fun h x)

/-- The exponents of `ρ(x)`. -/
theorem ab_rho (x : π) : ab0 hb (rho hb x) = -ab1 hb x ∧
    ab1 hb (rho hb x) = ab0 hb x - ab1 hb x := by
  have h0 : (subst hb TauCeti.zHat.gen 1).comp (rho hb) = subst hb 1 TauCeti.zHat.gen⁻¹ :=
    hom_ext' hb (by change subst hb _ _ (rho hb l₀) = _; rw [rho_l0, subst_y, subst_x])
      (by change subst hb _ _ (rho hb l₁) = _
          rw [rho_l1, map_inv, map_mul, subst_x, subst_y, subst_y, mul_one])
  have h1 : (subst hb 1 TauCeti.zHat.gen).comp (rho hb) =
      subst hb TauCeti.zHat.gen TauCeti.zHat.gen⁻¹ :=
    hom_ext' hb (by change subst hb _ _ (rho hb l₀) = _; rw [rho_l0, subst_y, subst_x])
      (by change subst hb _ _ (rho hb l₁) = _
          rw [rho_l1, map_inv, map_mul, subst_x, subst_y, subst_y, one_mul])
  have g1 : (Additive.ofMul (TauCeti.zHat.gen⁻¹ : TauCeti.zHat.{0}) : ZHat) = -1 := by
    rw [ofMul_inv, TauCeti.zHat.ofMul_gen]
  constructor
  · refine (congrArg Additive.ofMul (DFunLike.congr_fun h0 x)).trans
      ((Mixed.ofMul_eq hb _ x).trans ?_)
    rw [subst_x, subst_y, g1, ofMul_one]
    ring
  · refine (congrArg Additive.ofMul (DFunLike.congr_fun h1 x)).trans
      ((Mixed.ofMul_eq hb _ x).trans ?_)
    rw [subst_x, subst_y, g1, TauCeti.zHat.ofMul_gen]
    ring

/-- If `(p, g)` satisfies the boxed relation of page 7, with `p ∈ ℤ̂*`, and if `a`, `b` are the
exponents of `l₀` and `l₁` in `g`, then `2 (a + b) = 1 - p`. For `p = -1` the condition of page 10
is `α + β = 1`. -/
theorem two_mul_ab (p : ZHatˣ) {g : π} (h : word7 hb p g = 1) :
    2 * (ab0 hb g + ab1 hb g) = 1 - p := by
  have h1 := congrArg (fun x => (toHeis hb x).trd) h
  have e0 : toHeis hb l₀ = Heis.mk 1 0 0 := subst_x hb _ _
  have e1 : toHeis hb l₁ = Heis.mk 0 1 0 := subst_y hb _ _
  simp only [word7, map_mul, map_inv, GTInvertibility.map_pow, e0, e1, Heis.pow_eq, map_one,
    Heis.trd_mul, Heis.fst_mul, Heis.snd_mul, Heis.trd_inv, Heis.fst_inv, Heis.snd_inv,
    Heis.fst_mk, Heis.snd_mk, Heis.trd_mk, Heis.trd_one, toHeis_fst, toHeis_snd,
    (ab_rho hb g).1, (ab_rho hb g).2] at h1
  refine p.isUnit.mul_left_cancel ?_
  linear_combination h1

/-- The class `γ(u)` of `g` of page 10 determines the exponent `p`. -/
theorem eq_of_gamma {p p' : ZHatˣ} {g g' : π} (h : word7 hb p g = 1) (h' : word7 hb p' g' = 1)
    {α : ZHat} (hg : g' = l₀ ^ᶻ α * g * l₁ ^ᶻ (-α)) : p = p' := by
  have h1 := two_mul_ab hb p h
  have h2 := two_mul_ab hb p' h'
  rw [hg] at h2
  simp only [ab0_mul, ab1_mul, ab0_pow, ab1_pow, ab0_l0, ab0_l1, ab1_l0, ab1_l1] at h2
  exact Units.ext (by linear_combination h1 - h2)

/-- Page 10 has the injectivity of `(γ, χ)`. The map `γ` alone is injective: two automorphisms
`u`, `u'` as on page 7 differ by an inner automorphism if and only if `g' = l₀^α g l₁^{-α}` for some
`α`. -/
theorem inner_iff_gamma {u u' : π →ₜ* π} {g g' : π} (p p' : ZHatˣ) (h0 : u l₀ = l₀ ^ᶻ (p : ZHat))
    (h0' : u' l₀ = l₀ ^ᶻ (p' : ZHat)) (h : CommUpTo u (rho hb) g) (h' : CommUpTo u' (rho hb) g') :
    (∃ a, ∀ x, u' x = a * u x * a⁻¹) ↔ ∃ α : ZHat, g' = l₀ ^ᶻ α * g * l₁ ^ᶻ (-α) := by
  rw [inner_iff hb p p' h0 h0' h h']
  refine and_iff_right_of_imp ?_
  rintro ⟨α, hα⟩
  have k {v : π →ₜ* π} {q : ZHatˣ} {k : π} (e : v l₀ = l₀ ^ᶻ (q : ZHat))
      (hv : CommUpTo v (rho hb) k) : word7 hb q k = 1 :=
    (existsUnique_comm_rho hb _ _).1 ⟨v, ⟨e, hv⟩, fun w hw => hom_ext' hb (hw.1.trans e.symm)
      (((comm_rho_iff hb hw.1).1 hw.2).1.trans ((comm_rho_iff hb e).1 hv).1.symm)⟩
  exact eq_of_gamma hb (k h0 h) (k h0' h') hα

/-- The exponent of the relation of page 9 is the opposite of the sum of the exponents of `g`. -/
theorem eq_neg_ab {q : ZHat} {g : π} (h : word9 hb q g = 1) :
    q = -(ab0 hb g + ab1 hb g) := by
  have h1 := congrArg (ab0 hb) h
  simp only [word9, ab0_mul, ab0_pow, ab0_l0, ab0_l1, (ab_sInf hb g).1, (ab_one hb).1] at h1
  linear_combination h1

/-- For a solution of the relations of pages 7 and 9, the exponent `β = q` of pages 9 and 11 is
`(p - 1)/2`. -/
theorem two_mul_beta (p : ZHatˣ) {q : ZHat} {g : π} (h : word7 hb p g = 1)
    (h' : word9 hb q g = 1) : (p : ZHat) = 2 * q + 1 := by
  have h1 := two_mul_ab hb p h
  have h2 := eq_neg_ab hb h'
  linear_combination h1 - 2 * h2

/-! ### The relations (I) and (II) -/

/-- The powers of `g` depend continuously on the exponent. -/
theorem continuous_pow_right (g : π) : Continuous fun a : ZHat => g ^ᶻ a :=
  (map_continuous (TauCeti.zHat.lift g)).comp continuous_toMul

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
theorem continuous_ab : Continuous (ab0 hb) ∧ Continuous (ab1 hb) :=
  ⟨continuous_ofMul.comp (map_continuous (subst hb TauCeti.zHat.gen 1)),
    continuous_ofMul.comp (map_continuous (subst hb 1 TauCeti.zHat.gen))⟩

/-- The closed derived subgroup of `π` is the set of the elements with exponents `0` and `0`. -/
theorem mem_derived_iff (f : π) :
    f ∈ (commutator π).topologicalClosure ↔ ab0 hb f = 0 ∧ ab1 hb f = 0 := by
  constructor
  · intro hf
    have key (φ : π →ₜ* TauCeti.zHat.{0}) : φ f = 1 := by
      have h : (commutator π).topologicalClosure ≤ φ.toMonoidHom.ker := by
        refine Subgroup.topologicalClosure_minimal _ ?_
          (isClosed_singleton.preimage (map_continuous φ))
        rw [commutator_def, Subgroup.commutator_le]
        intro v _ w _
        change φ ⁅v, w⁆ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact mul_comm' _ _
      exact h hf
    exact ⟨congrArg Additive.ofMul (key _), congrArg Additive.ofMul (key _)⟩
  · set D := (commutator π).topologicalClosure
    have hD : D.Normal := Subgroup.is_normal_topologicalClosure _
    have hc (v w : π ⧸ D) : v * w = w * v := by
      induction v using QuotientGroup.induction_on with
      | _ v =>
        induction w using QuotientGroup.induction_on with
        | _ w =>
          rw [← commutatorElement_eq_one_iff_mul_comm]
          exact (QuotientGroup.eq_one_iff ⁅v, w⁆).2 (Subgroup.le_topologicalClosure _
            (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
    let r (w : π) : π := l₀ ^ᶻ ab0 hb w * l₁ ^ᶻ ab1 hb w
    let K : Subgroup π :=
      { carrier := {w | (r w : π ⧸ D) = w}
        one_mem' := by
          change ((r 1 : π) : π ⧸ D) = (1 : π)
          simp only [r, (ab_one hb).1, (ab_one hb).2, zpow_zero, mul_one]
        mul_mem' := fun {v w} hv hw => by
          have hv : ((r v : π) : π ⧸ D) = v := hv
          have hw : ((r w : π) : π ⧸ D) = w := hw
          change ((r (v * w) : π) : π ⧸ D) = (v * w : π)
          refine Eq.trans ?_ (congrArg₂ (· * ·) hv hw)
          simp only [r, ab0_mul, ab1_mul, GTInvertibility.pow_add, QuotientGroup.mk_mul]
          rw [mul_assoc, ← mul_assoc ((l₀ ^ᶻ ab0 hb w : π) : π ⧸ D), hc _ ((l₁ ^ᶻ ab1 hb v : π) :
            π ⧸ D)]
          simp only [mul_assoc]
        inv_mem' := fun {v} hv => by
          have hv : ((r v : π) : π ⧸ D) = v := hv
          change ((r v⁻¹ : π) : π ⧸ D) = (v⁻¹ : π)
          rw [QuotientGroup.mk_inv, ← hv]
          simp only [r, ab0_inv, ab1_inv, zpow_neg, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
            mul_inv_rev]
          exact hc _ _ }
    have hK : K = ⊤ := by
      refine hb.eq_top_of_isClosed K ?_ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · have h1 : (K : Set π) = (fun w => (r w)⁻¹ * w) ⁻¹' (D : Set π) :=
          Set.ext fun w => QuotientGroup.eq
        rw [h1]
        refine (Subgroup.isClosed_topologicalClosure _).preimage ?_
        exact (((continuous_pow_right l₀).comp (continuous_ab hb).1).mul
          ((continuous_pow_right l₁).comp (continuous_ab hb).2)).inv.mul continuous_id
      · change ((r l₀ : π) : π ⧸ D) = l₀
        simp only [r, ab0_l0, ab1_l0, GTInvertibility.pow_one, zpow_zero, mul_one]
      · change ((r l₁ : π) : π ⧸ D) = l₁
        simp only [r, ab0_l1, ab1_l1, GTInvertibility.pow_one, zpow_zero, one_mul]
    rintro ⟨h0, h1⟩
    have h2 : ((r f : π) : π ⧸ D) = f := hK.ge (Subgroup.mem_top f)
    simp only [r, h0, h1, zpow_zero, mul_one] at h2
    exact (QuotientGroup.eq_one_iff f).1 h2.symm

/-- If `(p, g)` satisfies the boxed relation of page 7, with `p ∈ ℤ̂*`, then `g ρ(g) ρ²(g) = 1`: by
`ρ³ = 1` this element commutes with the image of `u`. -/
theorem mul_rho_mul_rho (p : ZHatˣ) {g : π} (h : word7 hb p g = 1) :
    g * rho hb g * rho hb (rho hb g) = 1 := by
  obtain ⟨u, ⟨hu, -, hc⟩, -⟩ := (existsUnique_aut hb p g).2 h
  have h1 : g * rho hb g * rho hb (rho hb g) ∈ Subgroup.center π := by
    refine Subgroup.mem_center_iff.2 fun w => ?_
    obtain ⟨x, rfl⟩ := hu.2 w
    have h2 : u (rho hb (rho hb (rho hb x))) = _ := hc _
    rw [rho_rho_rho, hc, hc] at h2
    simp only [map_mul, map_inv, rho_rho_rho] at h2
    nth_rw 1 [h2]
    group
  rwa [hb.center_eq_bot, Subgroup.mem_bot] at h1

/-- Let `(p, g)` be a solution of the relations of pages 7 and 9, `a` and `b` the exponents of `g`
and `f = (l₀^{-a} g l₁^{-b})⁻¹`. Then `f` is in the closed derived subgroup and satisfies (I) and
(II) with `m = q = (p - 1)/2`. -/
theorem gt_of_solution (p : ZHatˣ) {q : ZHat} {g f : π} (h7 : word7 hb p g = 1)
    (h9 : word9 hb q g = 1) (hf : f = (l₀ ^ᶻ (-ab0 hb g) * g * l₁ ^ᶻ (-ab1 hb g))⁻¹) :
    f ∈ (commutator π).topologicalClosure ∧ RelI hb f ∧ RelII hb q f := by
  have hq := eq_neg_ab hb h9
  have h3 := mul_rho_mul_rho hb p h7
  set a := ab0 hb g with ha
  set b := ab1 hb g with hb'
  have hg : g = l₀ ^ᶻ a * f⁻¹ * l₁ ^ᶻ b := by
    rw [hf, zpow_neg, zpow_neg]
    group
  have e (x : π) : x ^ᶻ b * x ^ᶻ a = (x ^ᶻ q)⁻¹ := by
    rw [← GTInvertibility.pow_add, ← zpow_neg, hq]
    congr 1
    ring
  have e' (x : π) : x ^ᶻ b = (x ^ᶻ q)⁻¹ * (x ^ᶻ a)⁻¹ := by rw [← e x]; group
  refine ⟨(mem_derived_iff hb f).2 ?_, ?_, ?_⟩
  · rw [hf]
    simp only [ab0_mul, ab1_mul, ab0_inv, ab1_inv, ab0_pow, ab1_pow, ab0_l0, ab0_l1, ab1_l0,
      ab1_l1, ← ha, ← hb']
    exact ⟨by ring, by ring⟩
  · rw [RelI, GTInvertibility.subst_self]
    change f * sInf hb f = 1
    have h4 := h9
    rw [word9, hg] at h4
    simp only [map_mul, map_inv, GTInvertibility.map_pow, sInf_l0, sInf_l1] at h4
    have c (x : π) : x ^ᶻ b * x ^ᶻ q = (x ^ᶻ a)⁻¹ := by
      rw [← GTInvertibility.pow_add, ← zpow_neg, hq]
      congr 1
      ring
    have h5 : l₀ ^ᶻ a * (f⁻¹ * (sInf hb f)⁻¹) * (l₀ ^ᶻ a)⁻¹ = 1 := by
      refine Eq.trans ?_ h4
      calc _ = l₀ ^ᶻ a * f⁻¹ * ((l₁ ^ᶻ a)⁻¹ * l₁ ^ᶻ a) * (sInf hb f)⁻¹ * (l₀ ^ᶻ a)⁻¹ := by group
        _ = _ := by
          rw [← c, ← c]
          group
    rw [conj_eq_one_iff, ← mul_inv_rev, inv_eq_one] at h5
    exact mul_eq_one_comm.1 h5
  · rw [RelII, GTInvertibility.subst_self]
    have r2 : subst hb (l₀ * l₁)⁻¹ l₀ f = rho hb (rho hb f) := by
      have h : subst hb (l₀ * l₁)⁻¹ l₀ = (rho hb).comp (rho hb) := hom_ext' hb
        (by change _ = rho hb (rho hb l₀); rw [subst_x, rho_l0, rho_l1])
        (by change _ = rho hb (rho hb l₁); rw [subst_y, rho_l1, rho_lInf])
      exact DFunLike.congr_fun h f
    rw [r2]
    change f * l₀ ^ᶻ q * rho hb (rho hb f) * (l₀ * l₁)⁻¹ ^ᶻ q * rho hb f * l₁ ^ᶻ q = 1
    rw [hg] at h3
    simp only [map_mul, map_inv, GTInvertibility.map_pow, rho_l0, rho_l1] at h3
    have r3 : ((l₁ : π) * (l₀ * l₁)⁻¹)⁻¹ = l₀ := by group
    simp only [r3, e'] at h3
    have h5 : l₀ ^ᶻ a * (f⁻¹ * (l₁ ^ᶻ q)⁻¹ * (rho hb f)⁻¹ * ((l₀ * l₁)⁻¹ ^ᶻ q)⁻¹ *
        (rho hb (rho hb f))⁻¹ * (l₀ ^ᶻ q)⁻¹) * (l₀ ^ᶻ a)⁻¹ = 1 := by
      refine Eq.trans ?_ h3
      group
    rw [conj_eq_one_iff] at h5
    have h6 : f⁻¹ * (f * l₀ ^ᶻ q * rho hb (rho hb f) * (l₀ * l₁)⁻¹ ^ᶻ q * rho hb f * l₁ ^ᶻ q)⁻¹ *
        f⁻¹⁻¹ = 1 := by
      refine Eq.trans ?_ h5
      group
    rwa [conj_eq_one_iff, inv_eq_one] at h6

/-- Conversely, if `p = 2m + 1` and `f` satisfies (I) and (II), then `g = l₀^α f⁻¹ l₁^{-m-α}` is a
solution of the relations of pages 7 and 9, for every `α`. -/
theorem solution_of_gt {p m : ZHat} (hm : p = 2 * m + 1) {f : π} (h1 : RelI hb f)
    (h2 : RelII hb m f) (α : ZHat) :
    word7 hb p (l₀ ^ᶻ α * f⁻¹ * l₁ ^ᶻ (-m - α)) = 1 ∧
      word9 hb m (l₀ ^ᶻ α * f⁻¹ * l₁ ^ᶻ (-m - α)) = 1 := by
  have e (x : π) : x ^ᶻ (-m - α) = (x ^ᶻ m)⁻¹ * (x ^ᶻ α)⁻¹ := by
    rw [sub_eq_add_neg, GTInvertibility.pow_add, zpow_neg, zpow_neg]
  have c (x : π) (s t : ZHat) : x ^ᶻ s * x ^ᶻ t = x ^ᶻ t * x ^ᶻ s := by
    rw [← GTInvertibility.pow_add, ← GTInvertibility.pow_add, add_comm]
  constructor
  · have h3 := GTInvertibility.image_z hb hm h1 h2
    have h4 := h2
    rw [RelII, GTInvertibility.subst_self] at h4
    change f * l₀ ^ᶻ m * _ * (l₀ * l₁)⁻¹ ^ᶻ m * rho hb f * l₁ ^ᶻ m = 1 at h4
    set z := (l₀ * l₁)⁻¹ with hz
    set F := subst hb z l₀ f
    have h5 : l₀ ^ᶻ m * F * z ^ᶻ m = f⁻¹ * (l₁ ^ᶻ m)⁻¹ * (rho hb f)⁻¹ := by
      calc _ = f⁻¹ * (f * l₀ ^ᶻ m * F * z ^ᶻ m * rho hb f * l₁ ^ᶻ m) * (l₁ ^ᶻ m)⁻¹ *
            (rho hb f)⁻¹ := by group
        _ = _ := by rw [h4]; group
    have hgr : l₀ ^ᶻ α * f⁻¹ * l₁ ^ᶻ (-m - α) * rho hb (l₀ ^ᶻ α * f⁻¹ * l₁ ^ᶻ (-m - α)) =
        l₀ ^ᶻ α * (l₀ ^ᶻ m * F) * (z ^ᶻ α)⁻¹ := by
      simp only [map_mul, map_inv, GTInvertibility.map_pow, rho_l0, rho_l1, ← hz, e]
      calc _ = l₀ ^ᶻ α * (f⁻¹ * (l₁ ^ᶻ m)⁻¹ * (rho hb f)⁻¹) * (z ^ᶻ m)⁻¹ * (z ^ᶻ α)⁻¹ := by group
        _ = _ := by rw [← h5]; group
    rw [word7, ← hz, hgr, e]
    have k1 : (l₁ ^ᶻ m)⁻¹ * (l₁ ^ᶻ α)⁻¹ * l₁ ^ᶻ p * ((l₁ ^ᶻ m)⁻¹ * (l₁ ^ᶻ α)⁻¹)⁻¹ = l₁ ^ᶻ p := by
      rw [← e, mul_inv_eq_iff_eq_mul, c]
    have k2 : (z ^ᶻ α)⁻¹ * z ^ᶻ p * (z ^ᶻ α)⁻¹⁻¹ = z ^ᶻ p := by
      rw [← zpow_neg, mul_inv_eq_iff_eq_mul, c]
    have k3 : l₀ ^ᶻ α * l₀ ^ᶻ p * (l₀ ^ᶻ α)⁻¹ = l₀ ^ᶻ p := by rw [mul_inv_eq_iff_eq_mul, c]
    calc _ = l₀ ^ᶻ p * (l₀ ^ᶻ α * f⁻¹ * ((l₁ ^ᶻ m)⁻¹ * (l₁ ^ᶻ α)⁻¹ * l₁ ^ᶻ p *
            ((l₁ ^ᶻ m)⁻¹ * (l₁ ^ᶻ α)⁻¹)⁻¹) * (l₀ ^ᶻ α * f⁻¹)⁻¹) *
          (l₀ ^ᶻ α * (l₀ ^ᶻ m * F) * ((z ^ᶻ α)⁻¹ * z ^ᶻ p * (z ^ᶻ α)⁻¹⁻¹) *
            (l₀ ^ᶻ α * (l₀ ^ᶻ m * F))⁻¹) := by group
      _ = l₀ ^ᶻ α * l₀ ^ᶻ p * (l₀ ^ᶻ α)⁻¹ * (l₀ ^ᶻ α * f⁻¹ * l₁ ^ᶻ p * (l₀ ^ᶻ α * f⁻¹)⁻¹) *
          (l₀ ^ᶻ α * (l₀ ^ᶻ m * F) * z ^ᶻ p * (l₀ ^ᶻ α * (l₀ ^ᶻ m * F))⁻¹) := by
        rw [k1, k2, k3]
      _ = l₀ ^ᶻ α * (l₀ ^ᶻ p * (f⁻¹ * l₁ ^ᶻ p * f⁻¹⁻¹) *
          (l₀ ^ᶻ m * F * z ^ᶻ p * (l₀ ^ᶻ m * F)⁻¹)) * (l₀ ^ᶻ α)⁻¹ := by group
      _ = 1 := by rw [h3]; group
  · rw [RelI, GTInvertibility.subst_self] at h1
    change f * sInf hb f = 1 at h1
    rw [word9]
    simp only [map_mul, map_inv, GTInvertibility.map_pow, sInf_l0, sInf_l1, e]
    have k : (l₁ ^ᶻ m)⁻¹ * (l₁ ^ᶻ α)⁻¹ * l₁ ^ᶻ m * l₁ ^ᶻ α = 1 := by
      rw [mul_assoc, c, ← mul_inv_rev, inv_mul_cancel]
    have k' : (l₀ ^ᶻ m)⁻¹ * (l₀ ^ᶻ α)⁻¹ * l₀ ^ᶻ m = (l₀ ^ᶻ α)⁻¹ := by
      rw [← mul_inv_rev, c, mul_inv_rev, inv_mul_cancel_right]
    calc _ = l₀ ^ᶻ α * f⁻¹ * ((l₁ ^ᶻ m)⁻¹ * (l₁ ^ᶻ α)⁻¹ * l₁ ^ᶻ m * l₁ ^ᶻ α) * (sInf hb f)⁻¹ *
          ((l₀ ^ᶻ m)⁻¹ * (l₀ ^ᶻ α)⁻¹ * l₀ ^ᶻ m) := by group
      _ = l₀ ^ᶻ α * (sInf hb f * f)⁻¹ * (l₀ ^ᶻ α)⁻¹ := by rw [k, k']; group
      _ = 1 := by rw [mul_eq_one_comm.1 h1]; group

/-- The solutions `(p, g)` of the relations of pages 7 and 9, `p ∈ ℤ̂*`, are the
`g = l₀^α f⁻¹ l₁^{-m-α}`, where `p = 2m + 1` and `f`, in the closed derived subgroup of `π`,
satisfies (I) and (II). The exterior automorphisms of page 7 that commute with `𝔖₃` are so the pairs
`(p, f)` of the Grothendieck–Teichmüller group without the relation (III) (see also
`class_iff`). -/
theorem solutions_iff_gt (p : ZHatˣ) (g : π) :
    (word7 hb p g = 1 ∧ ∃ q, word9 hb q g = 1) ↔
      ∃ (m α : ZHat) (f : π), (p : ZHat) = 2 * m + 1 ∧
        f ∈ (commutator π).topologicalClosure ∧ RelI hb f ∧ RelII hb m f ∧
          g = l₀ ^ᶻ α * f⁻¹ * l₁ ^ᶻ (-m - α) := by
  constructor
  · rintro ⟨h7, q, h9⟩
    obtain ⟨h1, h2, h3⟩ := gt_of_solution hb p h7 h9 rfl
    refine ⟨q, ab0 hb g, _, two_mul_beta hb p h7 h9, h1, h2, h3, ?_⟩
    rw [show -q - ab0 hb g = ab1 hb g by linear_combination -eq_neg_ab hb h9, zpow_neg, zpow_neg]
    group
  · rintro ⟨m, α, f, hm, -, h1, h2, rfl⟩
    exact ⟨(solution_of_gt hb hm h1 h2 α).1, m, (solution_of_gt hb hm h1 h2 α).2⟩

include hb in
/-- In `solutions_iff_gt`, two elements `g`, `g'` have the same class for the operation
`g ↦ l₀^β g l₁^{-β}` of page 10 if and only if `f = f'`. -/
theorem class_iff {m α α' : ZHat} {f f' : π} (hf : f ∈ (commutator π).topologicalClosure)
    (hf' : f' ∈ (commutator π).topologicalClosure) :
    (∃ β : ZHat, l₀ ^ᶻ α' * f'⁻¹ * l₁ ^ᶻ (-m - α') =
      l₀ ^ᶻ β * (l₀ ^ᶻ α * f⁻¹ * l₁ ^ᶻ (-m - α)) * l₁ ^ᶻ (-β)) ↔ f = f' := by
  have e (β : ZHat) : l₀ ^ᶻ β * (l₀ ^ᶻ α * f⁻¹ * l₁ ^ᶻ (-m - α)) * l₁ ^ᶻ (-β) =
      l₀ ^ᶻ (β + α) * f⁻¹ * l₁ ^ᶻ (-m - (β + α)) := by
    rw [show -m - (β + α) = -m - α + -β by ring, GTInvertibility.pow_add, GTInvertibility.pow_add]
    simp only [mul_assoc]
  constructor
  · rintro ⟨β, h⟩
    rw [e] at h
    have h0 := congrArg (ab0 hb) h
    simp only [ab0_mul, ab0_inv, ab0_pow, ab0_l0, ab0_l1, ((mem_derived_iff hb f).1 hf).1,
      ((mem_derived_iff hb f').1 hf').1] at h0
    obtain rfl : α' = β + α := by linear_combination h0
    exact (inv_injective (mul_left_cancel (mul_right_cancel h))).symm
  · rintro rfl
    refine ⟨α' - α, ?_⟩
    rw [e, sub_add_cancel]

/-! ### The subgroup of the exponents -/

/-- The condition on `p` in terms of the automorphisms. -/
theorem exists_solution_iff (p : ZHatˣ) :
    (∃ g q, word7 hb p g = 1 ∧ word9 hb q g = 1) ↔
      ∃ u : π →ₜ* π, Function.Bijective u ∧ u l₀ = l₀ ^ᶻ (p : ZHat) ∧
        (∃ g, CommUpTo u (rho hb) g) ∧ ∃ h, CommUpTo u (sInf hb) h := by
  constructor
  · rintro ⟨g, q, h7, h9⟩
    obtain ⟨u, ⟨hu, h0, hc⟩, -⟩ := (existsUnique_aut hb p g).2 h7
    exact ⟨u, hu, h0, ⟨g, hc⟩, _, (comm_sInf_iff hb (unit_ne_zero hb p) h0
      ((comm_rho_iff hb h0).1 hc).1).2 ⟨q, -q, rfl, (word9_eq_one_iff hb q g).1 h9⟩⟩
  · rintro ⟨u, hu, h0, ⟨g, hc⟩, h, hh⟩
    obtain ⟨q, r, -, h9⟩ := (comm_sInf_iff hb (unit_ne_zero hb p) h0
      ((comm_rho_iff hb h0).1 hc).1).1 hh
    obtain ⟨q, h9⟩ := (exists_word9_iff hb g).2 ⟨q, r, h9⟩
    refine ⟨g, q, (existsUnique_comm_rho hb _ _).1 ⟨u, ⟨h0, hc⟩, fun w hw => ?_⟩, h9⟩
    exact hom_ext' hb (hw.1.trans h0.symm)
      (((comm_rho_iff hb hw.1).1 hw.2).1.trans ((comm_rho_iff hb h0).1 hc).1.symm)

/-- The inverse of a bijective continuous endomorphism. -/
noncomputable def invHom (u : π →ₜ* π) (hu : Function.Bijective u) : π →ₜ* π :=
  ⟨(MulEquiv.ofBijective u hu).symm.toMonoidHom,
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := Equiv.ofBijective u hu)
      (map_continuous u)⟩

theorem invHom_apply (u : π →ₜ* π) (hu : Function.Bijective u) (x : π) : u (invHom u hu x) = x :=
  (Equiv.ofBijective u hu).apply_symm_apply x

theorem CommUpTo.inv {u v : π →ₜ* π} (hu : Function.Bijective u) {g : π} (h : CommUpTo u v g) :
    CommUpTo (invHom u hu) v (invHom u hu g)⁻¹ := by
  intro x
  refine hu.1 ?_
  simp only [map_mul, map_inv, invHom_apply]
  rw [h, invHom_apply]
  group

/-- The subgroup of `ℤ̂*` of the exponents `p = χ(u)` of the exterior automorphisms `u` of page 7
that commute with `𝔖₃`, the image of the map `χ` of page 10: the `p` for which the relations of
pages 7 and 9 have a solution `g`. -/
@[montpellier "145, 10"]
noncomputable def exponents : Subgroup ZHatˣ where
  carrier := {p | ∃ g q, word7 hb p g = 1 ∧ word9 hb q g = 1}
  one_mem' := (exists_solution_iff hb 1).2 ⟨ContinuousMonoidHom.id π, Function.bijective_id, by
    rw [Units.val_one, GTInvertibility.pow_one]; rfl, ⟨1, fun x => by
      rw [one_mul, inv_one, mul_one]; rfl⟩, 1, fun x => by rw [one_mul, inv_one, mul_one]; rfl⟩
  mul_mem' := fun {p p'} hp hp' => by
    obtain ⟨u, hu, h0, ⟨g, hg⟩, h, hh⟩ := (exists_solution_iff hb p).1 hp
    obtain ⟨u', hu', h0', ⟨g', hg'⟩, h', hh'⟩ := (exists_solution_iff hb p').1 hp'
    refine (exists_solution_iff hb (p * p')).2 ⟨u.comp u', hu.comp hu', ?_, ⟨_, hg.comp hg'⟩, _,
      hh.comp hh'⟩
    change u (u' l₀) = _
    rw [h0', GTInvertibility.map_pow, h0, Units.val_mul, GTInvertibility.pow_mul]
  inv_mem' := fun {p} hp => by
    obtain ⟨u, hu, h0, ⟨g, hg⟩, h, hh⟩ := (exists_solution_iff hb p).1 hp
    refine (exists_solution_iff hb p⁻¹).2 ⟨invHom u hu, ?_, ?_, ⟨_, hg.inv hu⟩, _, hh.inv hu⟩
    · exact (Equiv.ofBijective u hu).symm.bijective
    · refine hu.1 ?_
      rw [invHom_apply, GTInvertibility.map_pow, h0, ← GTInvertibility.pow_mul, p.mul_inv,
        GTInvertibility.pow_one]

theorem mem_exponents_iff (p : ZHatˣ) :
    p ∈ exponents hb ↔ ∃ g q, word7 hb p g = 1 ∧ word9 hb q g = 1 := Iff.rfl

/-- `p = -1` occurs, by the automorphism `τ` of page 6. -/
theorem neg_one_mem_exponents : -1 ∈ exponents hb := by
  refine (exists_solution_iff hb (-1)).2 ⟨t hb, ?_, ?_, ⟨_, (commUpTo_t hb).1⟩, _,
    (commUpTo_t hb).2⟩
  · refine bijective hb (-1) ?_ (commUpTo_t hb).1
    rw [t_l0, Units.val_neg, Units.val_one, zpow_neg_one]
  · rw [t_l0, Units.val_neg, Units.val_one, zpow_neg_one]

/-- `p` occurs if and only if `p = 2m + 1` for a pair `(p, f)` with the relations (I) and (II). -/
theorem mem_exponents_iff_gt (p : ZHatˣ) :
    p ∈ exponents hb ↔ ∃ (m : ZHat) (f : π), (p : ZHat) = 2 * m + 1 ∧
      f ∈ (commutator π).topologicalClosure ∧ RelI hb f ∧ RelII hb m f := by
  constructor
  · rintro ⟨g, q, h7, h9⟩
    exact ⟨q, _, two_mul_beta hb p h7 h9, gt_of_solution hb p h7 h9 rfl⟩
  · rintro ⟨m, f, hm, -, h1, h2⟩
    exact ⟨_, m, solution_of_gt hb hm h1 h2 0⟩

/-- The subgroup of the exponents is the image of the group `GTPair` of the pairs `(λ, f)` with (I)
and (II) by `(λ, f) ↦ λ`. -/
theorem exponents_eq_range :
    exponents hb = (⟨⟨GTPair.l, GTPair.one_l⟩, GTPair.mul_l⟩ : GTPair hb →* ZHatˣ).range := by
  ext p
  rw [mem_exponents_iff_gt]
  constructor
  · rintro ⟨m, f, hm, hf, h1, h2⟩
    exact ⟨⟨p, f, hf, h1, m, hm, h2⟩, rfl⟩
  · rintro ⟨⟨l, f, hf, h1, m, hm, h2⟩, rfl⟩
    exact ⟨m, f, hm, hf, h1, h2⟩

theorem continuous_words : Continuous (fun x : ZHat × π × ZHat => word7 hb x.1 x.2.1) ∧
    Continuous (fun x : ZHat × π × ZHat => word9 hb x.2.2 x.2.1) := by
  have hp : Continuous fun x : ZHat × π × ZHat => x.1 := continuous_fst
  have hg : Continuous fun x : ZHat × π × ZHat => x.2.1 := continuous_fst.comp continuous_snd
  have hq : Continuous fun x : ZHat × π × ZHat => x.2.2 := continuous_snd.comp continuous_snd
  have hr : Continuous fun x : ZHat × π × ZHat => rho hb x.2.1 := (map_continuous _).comp hg
  have hs : Continuous fun x : ZHat × π × ZHat => sInf hb x.2.1 := (map_continuous _).comp hg
  constructor
  · exact (((continuous_pow_right l₀).comp hp).mul
      ((hg.mul ((continuous_pow_right l₁).comp hp)).mul hg.inv)).mul
        (((hg.mul hr).mul ((continuous_pow_right (l₀ * l₁)⁻¹).comp hp)).mul (hg.mul hr).inv)
  · exact ((hg.mul ((continuous_pow_right l₁).comp hq)).mul hs).mul
      ((continuous_pow_right l₀).comp hq)

/-- The subgroup of the exponents is closed in `ℤ̂*`. -/
theorem isClosed_exponents : IsClosed (exponents hb : Set ZHatˣ) := by
  let C : Set (ZHat × π × ZHat) := {x | word7 hb x.1 x.2.1 = 1 ∧ word9 hb x.2.2 x.2.1 = 1}
  have hC : IsClosed C := (isClosed_singleton.preimage (continuous_words hb).1).inter
    (isClosed_singleton.preimage (continuous_words hb).2)
  have h : (exponents hb : Set ZHatˣ) = Units.val ⁻¹' (Prod.fst '' C) := by
    ext p
    constructor
    · rintro ⟨g, q, h⟩
      exact ⟨(p, g, q), h, rfl⟩
    · rintro ⟨⟨a, g, q⟩, h, rfl⟩
      exact ⟨g, q, h⟩
  rw [h]
  exact (hC.isCompact.image continuous_fst).isClosed.preimage Units.continuous_val

/-- Reduction to the finite quotients: `p` occurs if and only if the relations of pages 7 and 9 have
a solution modulo each open normal subgroup of `π`. -/
theorem mem_exponents_iff_finite (p : ZHatˣ) :
    p ∈ exponents hb ↔ ∀ N : OpenNormalSubgroup π, ∃ g q, word7 hb p g ∈ N ∧ word9 hb q g ∈ N := by
  refine ⟨fun ⟨g, q, h7, h9⟩ N => ⟨g, q, h7 ▸ one_mem N, h9 ▸ one_mem N⟩, fun h => ?_⟩
  let j : π × ZHat → ZHat × π × ZHat := fun x => (p, x)
  have hj : Continuous j := Continuous.prodMk_right _
  let C (N : OpenNormalSubgroup π) : Set (π × ZHat) :=
    {x | word7 hb p x.1 ∈ N ∧ word9 hb x.2 x.1 ∈ N}
  have hN (N : OpenNormalSubgroup π) : IsClosed (N : Set π) :=
    N.toOpenSubgroup.isClosed
  have hC (N : OpenNormalSubgroup π) : IsClosed (C N) :=
    ((hN N).preimage ((continuous_words hb).1.comp hj)).inter
      ((hN N).preimage ((continuous_words hb).2.comp hj))
  obtain ⟨⟨g, q⟩, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun N M => ⟨N ⊓ M, fun x hx => ⟨hx.1.1, hx.2.1⟩, fun x hx => ⟨hx.1.2, hx.2.2⟩⟩)
    (fun N => let ⟨g, q, h1⟩ := h N; ⟨(g, q), h1⟩) (fun N => (hC N).isCompact) hC
  have key (w : π) (hw : ∀ N : OpenNormalSubgroup π, w ∈ N) : w = 1 := by
    by_contra h1
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := w)) (Ne.symm h1)
    exact hN (hw N) rfl
  have hx := Set.mem_iInter.1 hx
  exact ⟨g, q, key _ fun N => (hx N).1, key _ fun N => (hx N).2⟩

end Grothendieck.Folder145.Hat
