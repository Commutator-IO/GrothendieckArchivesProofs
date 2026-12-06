/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# IHÉS FG_IL_5_SGA6_2_5, view 1: a full abelian subcategory with a different Ext¹

Autograph page of the Fonds Grothendieck–Illusie (IHÉS), FG_IL_5_SGA6_2_5, view 1. The finding
row `FG_IL_5_SGA6_2_5-abelian-subcategory-fully-faithful` (status « refuted »): the pencil
statement, as read (a full abelian subcategory gives a fully faithful functor on derived
categories), fails without further hypotheses: 𝔽_p-vector spaces in abelian groups have
different Ext¹. This file proves that counterexample, in mathlib's `Abelian.Ext`.

## Main results

Fix a prime `p` and let `F : ModuleCat (ZMod p) ⥤ ModuleCat ℤ` be the restriction of scalars
along `ℤ → 𝔽_p`, which identifies 𝔽_p-vector spaces with the abelian groups killed by `p`.

* `full_restrictScalars`: `F` is full (and mathlib's instances make it faithful, additive and
  exact): 𝔽_p-vector spaces form a full abelian subcategory of abelian groups, with exact
  inclusion;
* `ext_succ_eq_zero`: in `ModuleCat (ZMod p)`, every class in `Extⁿ⁺¹(X, Y)` is zero (every
  vector space is projective); in particular `Ext¹(𝔽_p, 𝔽_p) = 0`;
* `extClass_comp_red_ne_zero`, `ext_one_nontrivial`: in `ModuleCat ℤ`, `Ext¹(ℤ/p, ℤ/p) ≠ 0`;
  the non-zero class is the image of the reduction `ℤ → ℤ/p` under the connecting map of
  `0 → ℤ →·p ℤ → ℤ/p → 0` (it is the class of `0 → ℤ/p → ℤ/p² → ℤ/p → 0`, an identification
  not formalised here);
* `not_surjective_mapExt_one`: hence `F` is not surjective on `Ext¹(𝔽_p, 𝔽_p)`: the map
  `Ext¹(𝔽_p, 𝔽_p) → Ext¹(F 𝔽_p, F 𝔽_p)` induced by the exact, fully faithful `F` has zero
  source and non-zero target, so `F` does not induce a fully faithful functor on derived
  categories (`Hom_D(X, Y[1]) = Ext¹(X, Y)`).

## Implementation notes

The ambient subcategory is that of *all* 𝔽_p-vector spaces (mathlib's `ModuleCat (ZMod p)`),
not only the finite-dimensional ones of the row: mathlib has `Ext` for module categories, not
for finite-dimensional vector spaces. The two Ext¹ that the row compares are between `𝔽_p` and
itself, a finite-dimensional space, and the vanishing holds in both subcategories for the same
reason (all objects projective); only the version with all vector spaces is proved here.
The source attributes of `Grothendieck.Attr` record Montpellier cotes and Buffalo entries only;
IHÉS items are cited in docstrings, as in the other `Ihes*` files.

## References

* A. Grothendieck, autograph page, Fonds Grothendieck–Illusie (IHÉS), FG_IL_5_SGA6_2_5, view 1
-/

@[expose] public section

namespace Grothendieck.IhesSGA6_2_5

open CategoryTheory Abelian Limits

variable (p : ℕ) [hp : Fact p.Prime]

/-- The restriction of scalars along `ℤ → 𝔽_p`: an 𝔽_p-vector space as an abelian group. -/
noncomputable abbrev F : ModuleCat.{0} (ZMod p) ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom (ZMod p))

/-- `𝔽_p` as an object of `ModuleCat (ZMod p)`. -/
abbrev Fp : ModuleCat.{0} (ZMod p) := ModuleCat.of (ZMod p) (ZMod p)

/-- **Full subcategory**: an additive map between 𝔽_p-vector spaces is 𝔽_p-linear, so the
restriction of scalars along `ℤ → 𝔽_p` is full (it is faithful, additive and exact by mathlib's
instances). -/
theorem full_restrictScalars : (F p).Full where
  map_surjective {M N} g := ⟨ModuleCat.ofHom
    { toFun := g
      map_add' := map_add g.hom
      map_smul' := fun c x => by
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
        exact g.hom.map_smul k x }, rfl⟩

/-- **Ext vanishes over `𝔽_p`**: in `ModuleCat (ZMod p)` every object is projective, so every
class of positive degree is zero. -/
theorem ext_succ_eq_zero (X Y : ModuleCat.{0} (ZMod p)) (n : ℕ) (e : Ext X Y (n + 1)) :
    e = 0 := by
  have : Module.Free (ZMod p) X := Module.Free.of_divisionRing (ZMod p) X
  have : Module.Projective (ZMod p) X := Module.Projective.of_free
  have : Projective X := ModuleCat.projective_of_categoryTheory_projective X
  exact Ext.eq_zero_of_projective e

/-- `Ext¹(𝔽_p, 𝔽_p) = 0` in `ModuleCat (ZMod p)`. -/
theorem ext_one_subsingleton : Subsingleton (Ext (Fp p) (Fp p) 1) :=
  ⟨fun a b => (ext_succ_eq_zero p _ _ 0 a).trans (ext_succ_eq_zero p _ _ 0 b).symm⟩

/-- The reduction `ℤ → F 𝔽_p`, `n ↦ n mod p`. -/
noncomputable def red : ModuleCat.of ℤ ℤ ⟶ (F p).obj (Fp p) where
  hom' :=
    { toFun := fun n => (n : ZMod p)
      map_add' := fun m n => (Int.cast_add m n : ((m + n : ℤ) : ZMod p) = m + n)
      map_smul' := fun m n => (Int.cast_mul m n : ((m * n : ℤ) : ZMod p) = m * n) }

/-- The short exact sequence `0 → ℤ → ℤ → ℤ/p → 0` of abelian groups, the first map being
multiplication by `p`. -/
noncomputable def ses : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.mulLeft ℤ (p : ℤ))) (red p) (by
    ext
    exact (by simp : ((p * 1 : ℤ) : ZMod p) = 0))

/-- `0 → ℤ →·p ℤ → ℤ/p → 0` is short exact. -/
theorem ses_shortExact : (ses p).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro (n : ℤ) hn
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 (hn : ((n : ℤ) : ZMod p) = 0)
    exact ⟨k, rfl⟩
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective (fun a : ℤ => (p : ℤ) * a)
    exact mul_right_injective₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  · rw [ModuleCat.epi_iff_surjective]
    intro (x : ZMod p)
    refine ⟨(x.val : ℤ), ?_⟩
    change ((x.val : ℤ) : ZMod p) = x
    simp

/-- **Ext¹(ℤ/p, ℤ/p) ≠ 0 in abelian groups**: the class `δ(red)` obtained from the reduction
`ℤ → ℤ/p` by the connecting map of `0 → ℤ →·p ℤ → ℤ/p → 0` is non-zero, because the reduction
does not extend along multiplication by `p` (it would send `p` to `1`). -/
theorem extClass_comp_red_ne_zero :
    (ses_shortExact p).extClass.comp (Ext.mk₀ (red p)) (add_zero 1) ≠ 0 := by
  intro h
  obtain ⟨x₂, hx₂⟩ :=
    Ext.contravariant_sequence_exact₁ (ses_shortExact p) _ (Ext.mk₀ (red p)) (add_zero 1) h
  rw [← Ext.mk₀_homEquiv₀_apply x₂, Ext.mk₀_comp_mk₀] at hx₂
  have h1 := congrArg (fun φ => φ.hom (1 : ℤ)) ((Ext.mk₀_bijective _ _).1 hx₂)
  have h2 := (Ext.homEquiv₀ x₂).hom.map_smul (p : ℤ) (show (ses p).X₂ from (1 : ℤ))
  change (Ext.homEquiv₀ x₂).hom ((p : ℤ) • (1 : ℤ)) = ((1 : ℤ) : ZMod p) at h1
  have h3 := h1.symm.trans h2
  rw [ModuleCat.restrictScalars.smul_def] at h3
  have h4 : ((1 : ℤ) : ZMod p) = ((p : ℤ) : ZMod p) • (Ext.homEquiv₀ x₂).hom (1 : ℤ) := h3
  simp only [Int.cast_one, Int.cast_natCast, ZMod.natCast_self, zero_smul] at h4
  exact (one_ne_zero : (1 : ZMod p) ≠ 0) h4

/-- `Ext¹(ℤ/p, ℤ/p)` is non-zero in `ModuleCat ℤ` (here `ℤ/p` is `F 𝔽_p`). -/
theorem ext_one_nontrivial : Nontrivial (Ext ((F p).obj (Fp p)) ((F p).obj (Fp p)) 1) :=
  ⟨⟨_, 0, extClass_comp_red_ne_zero p⟩⟩

/-- **The counterexample**: the exact, fully faithful functor `F` from 𝔽_p-vector spaces to
abelian groups is not surjective on `Ext¹(𝔽_p, 𝔽_p)` (its source is zero, its target is not),
so it does not induce a fully faithful functor on derived categories. -/
theorem not_surjective_mapExt_one :
    ¬ Function.Surjective ((F p).mapExtAddHom (Fp p) (Fp p) 1) := by
  intro h
  obtain ⟨a, ha⟩ := h ((ses_shortExact p).extClass.comp (Ext.mk₀ (red p)) (add_zero 1))
  rw [ext_succ_eq_zero p _ _ 0 a, map_zero] at ha
  exact extClass_comp_red_ne_zero p ha.symm

end Grothendieck.IhesSGA6_2_5
