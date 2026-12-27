/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder132Teichmuller
public import Grothendieck.GroupTheory.Folder140_3Extension
import Grothendieck.Attr

/-!
# Folder 143, page 32: extensions whose kernel has trivial centre

Page 32 compares two diagrams of exact sequences. In the first, `π₁(M_{g,ν+1})` is an extension of
`π₁(M_{g,ν})` by the fundamental group `π` of a curve with `ν` points removed; in the second,
`Aut_lac(π̂)` is an extension of `Autext_lac(π̂)` by the same kernel. The page writes no statement.

We give the algebra behind the comparison. Let `N` be a normal subgroup of a group `E`, with trivial
centre. The operation of `E` on `N` by inner automorphisms gives `E → Aut(N)` and
`E/N → Autext(N)`, and `E` is the fibre product of `E/N` and `Aut(N)` over `Autext(N)`. So
`E → Aut(N)` is injective, or bijective, if and only if `E/N → Autext(N)` is. The conjecture of
pages 28 to 30 on `π₁(M_{g,ν})` is about the second map.

The groups are discrete, and we do not treat the conditions on the loops (« lac »).

## Main results

* `outer`: the homomorphism `E/N → Autext(N)`;
* `toFibreProduct_bijective`: `E` is the fibre product;
* `conjNormal_injective_iff`, `conjNormal_surjective_iff`: the comparison of the two maps.
-/

@[expose] public section

open Grothendieck.Folder132 Grothendieck.Folder140_3

namespace Grothendieck.Folder143

variable {E : Type*} [Group E] {N : Subgroup E} [hN : N.Normal]

variable (N) in
/-- The homomorphism `E/N → Autext(N)` of an extension of `E/N` by `N`. -/
def outer : E ⧸ N →* Out N :=
  QuotientGroup.lift N ((QuotientGroup.mk' _).comp MulAut.conjNormal) fun n hn =>
    (QuotientGroup.eq_one_iff _).2 ⟨⟨n, hn⟩, MulEquiv.ext fun _ => Subtype.ext rfl⟩

theorem outer_mk (e : E) :
    outer N (e : E ⧸ N) = ((MulAut.conjNormal e : MulAut N) : Out N) := rfl

/-- An element of `N` acts on `N` by the inner automorphism that it defines. -/
theorem conjNormal_coe (n : N) : (MulAut.conjNormal (n : E) : MulAut N) = MulAut.conj n :=
  MulEquiv.ext fun _ => Subtype.ext rfl

theorem eq_one_of_conjNormal (hZ : Subgroup.center N = ⊥) {e : E} (he : e ∈ N)
    (h : (MulAut.conjNormal e : MulAut N) = 1) : e = 1 :=
  eq_one_of_center hZ he fun x hx => by
    have h1 : e * x * e⁻¹ = x :=
      congrArg (Subtype.val : N → E) (DFunLike.congr_fun h (⟨x, hx⟩ : N))
    exact mul_inv_eq_iff_eq_mul.1 h1

/-- P. 32: if `N` has trivial centre, `E` is the fibre product of `E/N` and `Aut(N)` over
`Autext(N)`. The page draws the diagram; the statement is ours. -/
theorem toFibreProduct_bijective (hZ : Subgroup.center N = ⊥) :
    Function.Bijective fun e : E => (⟨((e : E ⧸ N), MulAut.conjNormal e), rfl⟩ :
      {p : (E ⧸ N) × MulAut N // outer N p.1 = ((p.2 : MulAut N) : Out N)}) := by
  constructor
  · intro a b h
    have h1 : (a : E ⧸ N) = b := congrArg (fun p => p.val.1) h
    have h2 : (MulAut.conjNormal a : MulAut N) = MulAut.conjNormal b :=
      congrArg (fun p => p.val.2) h
    refine inv_mul_eq_one.1 (eq_one_of_conjNormal hZ (QuotientGroup.eq.1 h1) ?_)
    rw [map_mul, map_inv, h2, inv_mul_cancel]
  · rintro ⟨⟨q, u⟩, h⟩
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, hn⟩ := out_eq_iff.1 h
    refine ⟨n * e, Subtype.ext (Prod.ext ?_ ?_)⟩
    · refine QuotientGroup.eq.2 ?_
      rw [mul_inv_rev]
      exact hN.conj_mem' _ (inv_mem n.property) e
    · change (MulAut.conjNormal ((n : E) * e) : MulAut N) = u
      rw [map_mul, conjNormal_coe]
      exact hn.symm

/-- P. 32: if `N` has trivial centre, `E → Aut(N)` is injective if and only if `E/N → Autext(N)`
is. The statement is ours. -/
theorem conjNormal_injective_iff (hZ : Subgroup.center N = ⊥) :
    Function.Injective (MulAut.conjNormal : E →* MulAut N) ↔ Function.Injective (outer N) := by
  rw [injective_iff_map_eq_one, injective_iff_map_eq_one]
  constructor
  · intro h q hq
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, hn⟩ := (QuotientGroup.eq_one_iff _).1 hq
    have h1 := h ((n : E)⁻¹ * e) (by
      rw [map_mul, map_inv, conjNormal_coe, hn]
      exact inv_mul_cancel _)
    rw [← inv_mul_eq_one.1 h1]
    exact (QuotientGroup.eq_one_iff _).2 n.property
  · intro h e he
    refine eq_one_of_conjNormal hZ ((QuotientGroup.eq_one_iff e).1 (h e ?_)) he
    rw [outer_mk, he]
    rfl

/-- P. 32: `E → Aut(N)` is surjective if and only if `E/N → Autext(N)` is. No hypothesis on the
centre is needed. The statement is ours. -/
theorem conjNormal_surjective_iff :
    Function.Surjective (MulAut.conjNormal : E →* MulAut N) ↔ Function.Surjective (outer N) := by
  constructor
  · intro h q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨e, rfl⟩ := h u
    exact ⟨e, rfl⟩
  · intro h u
    obtain ⟨q, hq⟩ := h (u : Out N)
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, hn⟩ := out_eq_iff.1 hq
    refine ⟨n * e, ?_⟩
    rw [map_mul, conjNormal_coe]
    exact hn.symm

end Grothendieck.Folder143
