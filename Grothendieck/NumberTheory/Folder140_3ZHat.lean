/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# The ring `Ẑ` for folder 140-3

*La Longue Marche à travers la théorie de Galois* computes in `GL(2, Ẑ)`. Mathlib has no ring `Ẑ`;
we take the compatible families of residues, with the topology of the product. Nothing here comes
from a page. Tau Ceti has the profinite completion of `ℤ`, `Additive TauCeti.zHat`, which
`Folder140_3PiZero` and `GTInvertibility` use; `ZHat.equivTauCeti` in `Folder140_3PiZeroZHat` is the
isomorphism of topological rings between the two.

## What is proved

* `ZHat` is a compact Hausdorff totally disconnected topological ring in which `ℤ` is dense:
  `eq_univ_of_isClosed`.
* `exists_two_mul`: an element whose residue modulo `2` is `0` is in `2 Ẑ`; `exists_odd`: a unit is
  of the form `2 ν + 1`; `eq_zero_of_two_mul`: `Ẑ` has no `2`-torsion.

## References

* A. Grothendieck, cote 140-3, p. 217; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

/-- The ring `Ẑ`: the families of residues modulo `n`, `n ≥ 1`, compatible under reduction. -/
def ZHat : Subring (∀ n : ℕ+, ZMod n) where
  carrier := {x | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), ZMod.castHom h (ZMod m) (x n) = x m}
  mul_mem' hx hy m n h := by rw [Pi.mul_apply, map_mul, hx m n h, hy m n h, Pi.mul_apply]
  one_mem' m n h := by rw [Pi.one_apply, map_one, Pi.one_apply]
  add_mem' hx hy m n h := by rw [Pi.add_apply, map_add, hx m n h, hy m n h, Pi.add_apply]
  zero_mem' m n h := by rw [Pi.zero_apply, map_zero, Pi.zero_apply]
  neg_mem' hx m n h := by rw [Pi.neg_apply, map_neg, hx m n h, Pi.neg_apply]

namespace ZHat

/-- Reduction modulo `n`. -/
def toZMod (n : ℕ+) : ZHat →+* ZMod n := (Pi.evalRingHom _ n).comp ZHat.subtype

lemma continuous_toZMod (n : ℕ+) : Continuous (toZMod n) :=
  (continuous_apply n).comp continuous_subtypeVal

lemma castHom_toZMod (x : ZHat) {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    ZMod.castHom h (ZMod m) (toZMod n x) = toZMod m x := x.property m n h

lemma ext_toZMod {x y : ZHat} (h : ∀ n, toZMod n x = toZMod n y) : x = y :=
  Subtype.ext (funext h)

lemma isClosed_coe : IsClosed (ZHat : Set (∀ n : ℕ+, ZMod n)) := by
  change IsClosed {x : ∀ n : ℕ+, ZMod n |
    ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), ZMod.castHom h (ZMod m) (x n) = x m}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun h =>
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply m)

instance : CompactSpace ZHat := isCompact_iff_compactSpace.1 isClosed_coe.isCompact

/-- An open set that contains `x` contains the elements with the residue of `x` modulo some `n`. -/
lemma exists_toZMod_subset {s : Set ZHat} (hs : IsOpen s) {x : ZHat} (hx : x ∈ s) :
    ∃ n : ℕ+, ∀ y, toZMod n y = toZMod n x → y ∈ s := by
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hs
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 ht x.val hx
  refine ⟨∏ i ∈ I, i, fun y hy => hI fun i hi => ?_⟩
  have h1 : (i : ℕ) ∣ ((∏ i ∈ I, i : ℕ+) : ℕ) := PNat.dvd_iff.1 (Finset.dvd_prod_of_mem _ hi)
  have h2 : toZMod i y = toZMod i x := by rw [← castHom_toZMod y h1, hy, castHom_toZMod x h1]
  change toZMod i y ∈ u i
  rw [h2]
  exact (hu i hi).2

/-- `ℤ` is dense in `Ẑ`: a closed subset that contains `ℤ` is `Ẑ`. More generally, `s` contains `x`
if it contains the integers with the same residue as `x` modulo some fixed `m`. -/
lemma mem_of_isClosed {s : Set ZHat} (hs : IsClosed s) (m : ℕ+) (x : ZHat)
    (h : ∀ k : ℤ, toZMod m (k : ZHat) = toZMod m x → (k : ZHat) ∈ s) : x ∈ s := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_toZMod_subset hs.isOpen_compl hx
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (toZMod (n * m) x)
  have h1 (d : ℕ+) (hd : (d : ℕ) ∣ (n * m : ℕ+)) : toZMod d (k : ZHat) = toZMod d x := by
    rw [← castHom_toZMod x hd, ← hk, map_intCast, map_intCast]
  exact hn k (h1 n (by rw [PNat.mul_coe]; exact dvd_mul_right _ _))
    (h k (h1 m (by rw [PNat.mul_coe]; exact dvd_mul_left _ _)))

lemma eq_univ_of_isClosed {s : Set ZHat} (hs : IsClosed s) (h : ∀ k : ℤ, (k : ZHat) ∈ s)
    (x : ZHat) : x ∈ s := mem_of_isClosed hs 1 x fun k _ => h k

/-- An element of `Ẑ` that is `0` modulo `2` is in `2 Ẑ`. -/
lemma exists_two_mul {x : ZHat} (hx : toZMod 2 x = 0) : ∃ y, x = 2 * y := by
  have h1 : IsClosed (Set.range fun y : ZHat => 2 * y) :=
    (isCompact_range (continuous_const.mul continuous_id)).isClosed
  obtain ⟨y, hy⟩ := mem_of_isClosed h1 2 x fun k hk => by
    rw [hx, map_intCast] at hk
    obtain ⟨l, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).1 hk
    exact ⟨l, by push_cast; rfl⟩
  exact ⟨y, hy.symm⟩

/-- A unit of `Ẑ` is of the form `2 ν + 1`. -/
lemma exists_odd (μ : ZHatˣ) : ∃ n : ZHat, (μ : ZHat) = 2 * n + 1 := by
  have h1 : toZMod 2 (μ : ZHat) = 1 := by
    have h2 : ∀ x : ZMod 2, IsUnit x → x = 1 := by decide
    exact h2 _ (μ.isUnit.map (toZMod 2))
  obtain ⟨n, hn⟩ := exists_two_mul (x := μ - 1) (by rw [map_sub, h1, map_one, sub_self])
  exact ⟨n, by rw [← hn, sub_add_cancel]⟩

/-- `Ẑ` has no `2`-torsion. -/
lemma eq_zero_of_two_mul {x : ZHat} (hx : 2 * x = 0) : x = 0 := by
  refine ext_toZMod fun m => ?_
  have h1 : (m : ℕ) ∣ (2 * m : ℕ+) := by rw [PNat.mul_coe]; exact dvd_mul_left _ _
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (toZMod (2 * m) x)
  have h2 := congr_arg (toZMod (2 * m)) hx
  rw [map_mul, ← hk, map_zero, map_ofNat, ← Int.cast_ofNat, ← Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd, PNat.mul_coe] at h2
  rw [← castHom_toZMod x h1, ← hk, map_intCast, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.dvd_of_mul_dvd_mul_left (a := 2) (by norm_num) (by exact_mod_cast h2)

end ZHat

end Grothendieck.Folder140_3
