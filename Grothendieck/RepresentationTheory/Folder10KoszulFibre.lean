/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 10, page 121: no fibre functor for the Koszul rule in characteristic `≠ 2`

Page 121 (typescript « ⊗-catégories », n° 7) puts on graded modules the symmetry given by the
Koszul rule and writes « A prouver » (margin « ??? ») that there is then no fibre functor « sur
aucune extension K de k (même en se bornant aux vectoriels de dimension finie) ». « de car.
nulle » is struck, so the claim is made for every `k`; page 123 notes that in characteristic `2`
the Koszul rule changes nothing.

* `two_eq_zero_of_braided`: if a braided monoidal preadditive category has an object `L` with
  `ψ(L, L) = -1` and `𝟙 L ≠ 0` (the odd line `k[1]` of graded spaces with the Koszul rule), an
  additive faithful braided monoidal functor to `K`-vector spaces exists only if `2 = 0` in `K`.
  This is the claim of the page in characteristic `≠ 2`, by contraposition, with no finiteness
  assumption. `two_eq_zero_of_comm_eq_neg` is the linear-algebra core: on `V ⊗ V`, `V ≠ 0`, the
  flip is `-1` only if `2 = 0`. It extends `two_eq_zero_of_koszul_line` (lines only).

## See also

The category of graded spaces with the Koszul symmetry itself is built in
`Folder10KoszulCategory.lean` (`Koszul`, Mathlib's `GradedObject` braiding twisted by the sign),
where the theorem is applied to its odd line (`koszul_no_fibre_functor`), and where in
characteristic `2` the Koszul symmetry is shown to be the plain one (`koszul_hom_eq_of_two`). The
forgetful functor `Gradf(k) → Vect(k)` as a monoidal functor is not formalised there: Mathlib has
no monoidal structure on the total-space functor of graded objects.

## References

* A. Grothendieck, cote 10, pp. 121, 123; modernised reading `transcripts/10/10.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder10.KoszulFibre

open CategoryTheory MonoidalCategory TensorProduct

universe u

/-- The flip of `V ⊗ V` is `-1` only if `2 = 0` (`V ≠ 0`, over a field). -/
lemma two_eq_zero_of_comm_eq_neg {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (h : ∀ t : V ⊗[K] V, TensorProduct.comm K V V t = -t) : (2 : K) = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hvv : v ⊗ₜ[K] v ≠ 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K V, φ v ≠ 0 := by
      by_contra! H
      exact hv ((Module.forall_dual_apply_eq_zero_iff K v).1 H)
    intro h0
    have := congrArg (TensorProduct.lift ((LinearMap.mul K K).compl₁₂ φ φ)) h0
    simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      map_zero] at this
    exact hφ (mul_self_eq_zero.1 this)
  have h1 : v ⊗ₜ[K] v = -(v ⊗ₜ[K] v) := by
    rw [← h (v ⊗ₜ v), TensorProduct.comm_tmul]
  have h2 : (2 : K) • (v ⊗ₜ[K] v) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_right hvv

/-- Page 121: in characteristic `≠ 2` there is no fibre functor respecting the symmetry on a
⊗-category containing an object `L` with `ψ(L, L) = -1`, such as the odd line `k[1]` of graded
spaces with the Koszul rule. Stated contrapositively: an additive faithful braided (symmetric)
⊗-functor to `K`-vector spaces forces `2 = 0` in `K`. No finiteness is needed. -/
theorem two_eq_zero_of_braided {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [BraidedCategory C] {K : Type u} [Field K] (F : C ⥤ ModuleCat.{u} K) [F.Braided]
    [F.Additive] [F.Faithful] (L : C) (hL : (β_ L L).hom = -𝟙 (L ⊗ L)) (h0 : 𝟙 L ≠ 0) :
    (2 : K) = 0 := by
  have hb := Functor.LaxBraided.braided (F := F) L L
  rw [hL, F.map_neg, F.map_id, Preadditive.comp_neg, Category.comp_id] at hb
  have hβ : (β_ (F.obj L) (F.obj L)).hom = -𝟙 _ := by
    rw [← cancel_mono (Functor.Monoidal.μIso F L L).hom, Preadditive.neg_comp,
      Category.id_comp]
    exact hb.symm
  have hV : Nontrivial (F.obj L) := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    refine h0 (F.map_injective ?_)
    ext x
    exact Subsingleton.elim _ _
  refine two_eq_zero_of_comm_eq_neg (K := K) (V := F.obj L) fun t => ?_
  have := congr(($hβ).hom t)
  exact this

end Grothendieck.Folder10.KoszulFibre
