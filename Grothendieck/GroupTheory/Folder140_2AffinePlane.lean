/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_2Klein
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Algebra.Module.ZMod
import Grothendieck.Attr

/-!
# Folder 140-2, pages 550, 551 and 553: a set of four elements is an affine plane over `𝔽₂`

For a set `I` of four elements, let `Ĩ` be the set of its three partitions of type `(2, 2)`. The
pages show that `𝔖_I → 𝔖_Ĩ` is surjective, with kernel the group `V(I)` of `1` and the three double
transpositions; that `I` is a torsor under `V(I)`, hence an affine plane over `𝔽₂`, of which every
permutation of `I` is an affine automorphism; that `Ĩ` is `V(I) ∖ {0}` (33); and that, for `i ∈ I`,
the bijection `I ∖ {i} → Ĩ` (34) identifies the stabiliser of `i` with `𝔖_Ĩ` (35), (36), and
gives the transitive system of the bijections `I ∖ {i} → I ∖ {j}` (37). The exact sequence is also
on page 19 of folder 148.

Everything is stated for `I = {0, 1, 2, 3}`. The partitions are numbered by `Fin 3`, through
`part`: `part 0 = {03, 12}`, `part 1 = {01, 23}`, `part 2 = {02, 13}`; `part_injective` and
`exists_part` say that this is the set `Ĩ`. The numbering is ours.

## Main results

* `toThree`, `part_toThree`: the homomorphism `𝔖_I → 𝔖_Ĩ` (32); `toThree_surjective`,
  `mem_ker_toThree`: its image and its kernel; `sign_toThree`: it respects the signature;
* `existsUnique_inV`: `I` is a `V(I)`-torsor;
* `exists_affineEquiv`: every permutation of the plane `𝔽₂²` is affine; `affine_unique`: hence `I`
  has only one structure of affine plane over `𝔽₂`;
* `dbl`, `exists_dbl`, `toThree_dbl`: the bijection (33);
* `label`, `existsUnique_label`, `label_toThree`, `existsUnique_stabilizer`: (34), (35), (36);
* `label_eq_label`: (37).

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-2, pp. 550, 551, 553; cote 148, p. 19;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_2AffinePlane

open Equiv Folder140_2

/-- The number of the partition `{{a, b}, {a, b}ᶜ}`, for `a ≠ b`; (34) of page 550, with `a = i`. -/
@[montpellier "140-2, 550"]
def label (a b : Fin 4) : Fin 3 := ⟨(a.val ^^^ b.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- The element with which `0` is paired in the partition `k`. -/
def mate : Fin 3 → Fin 4 := ![3, 1, 2]

/-- The three partitions of type `(2, 2)` of `I = {0, 1, 2, 3}`: the set `Ĩ` of page 553. -/
@[montpellier "140-2, 553"]
def part (k : Fin 3) : Finset (Finset (Fin 4)) := {{0, mate k}, {0, mate k}ᶜ}

theorem part_injective : Function.Injective part := by decide

/-- `part` numbers all the partitions of `I` in two pairs, and `label` is the number of a partition
given by one of its pairs. -/
theorem exists_part : ∀ a b : Fin 4, a ≠ b → part (label a b) = {{a, b}, {a, b}ᶜ} := by decide

/-! ## The homomorphism `𝔖_I → 𝔖_Ĩ` -/

/-- The homomorphism (32), page 553: `𝔖_I → 𝔖_Ĩ`. -/
@[montpellier "140-2, 553"]
def toThree : Perm (Fin 4) →* Perm (Fin 3) where
  toFun σ := ⟨fun k => label (σ 0) (σ (mate k)), fun k => label (σ⁻¹ 0) (σ⁻¹ (mate k)),
    by revert σ; decide, by revert σ; decide⟩
  map_one' := by decide
  map_mul' := by decide

/-- `toThree σ` is the action of `σ` on the partitions. -/
theorem part_toThree : ∀ (σ : Perm (Fin 4)) (k : Fin 3),
    part (toThree σ k) = (part k).image (Finset.image σ) := by decide

/-- Page 553: `𝔖_I → 𝔖_Ĩ` is surjective. -/
@[montpellier "140-2, 553", montpellier "148, 19"]
theorem toThree_surjective : Function.Surjective toThree := by decide

/-- Page 553: the kernel of `𝔖_I → 𝔖_Ĩ` is `V(I)`; page 19 of folder 148 writes `V(J)`, `J` being
`Ĩ`. -/
@[montpellier "140-2, 553", montpellier "148, 19"]
theorem mem_ker_toThree : ∀ σ : Perm (Fin 4), σ ∈ toThree.ker ↔ InV σ := by
  simp only [MonoidHom.mem_ker]
  decide

/-- Cote 148, page 19, `ω_I ≃ ω_J`: a permutation of `I` and its image in `𝔖_Ĩ` have the same
signature, so that `𝔖_I` acts in the same way on the two orientations of `I` and on those of `Ĩ`. -/
@[montpellier "148, 19"]
theorem sign_toThree : ∀ σ : Perm (Fin 4), Perm.sign (toThree σ) = Perm.sign σ := by decide

/-! ## The affine plane -/

/-- Page 553: `I` is a torsor under `V(I)`. -/
@[montpellier "140-2, 553"]
theorem existsUnique_inV : ∀ a b : Fin 4, ∃! σ : Perm (Fin 4), InV σ ∧ σ a = b := by
  unfold ExistsUnique
  decide

/-- The affine plane over `𝔽₂`. -/
abbrev Plane : Type := ZMod 2 × ZMod 2

lemma perm_plane_add : ∀ (π : Perm Plane) (x y : Plane), π (x + y) = π x + π y + π 0 := by decide

/-- Page 553: every permutation of an affine plane over `𝔽₂` is affine. -/
@[montpellier "140-2, 553"]
theorem exists_affineEquiv (π : Perm Plane) : ∃ e : Plane ≃ᵃ[ZMod 2] Plane, ∀ x, e x = π x := by
  have h2 : ∀ z : Plane, z + z = 0 := by decide
  let f : Plane →+ Plane :=
    { toFun := fun x => π x + π 0
      map_zero' := h2 _
      map_add' := fun x y => by
        rw [perm_plane_add]
        abel }
  have hf : Function.Bijective (f.toZModLinearMap 2) :=
    (Equiv.addRight (π 0)).bijective.comp π.bijective
  refine ⟨AffineEquiv.mk' π (LinearEquiv.ofBijective _ hf) 0 fun x => ?_, fun x => rfl⟩
  change π x = (π (x - 0) + π 0) + π 0
  rw [sub_zero, add_assoc, h2, add_zero]

/-- Page 553: on a set of four elements there is one structure of affine plane over `𝔽₂`, and only
one: two bijections with `𝔽₂²` differ by an affine automorphism. -/
@[montpellier "140-2, 553"]
theorem affine_unique (f g : Fin 4 ≃ Plane) :
    ∃ e : Plane ≃ᵃ[ZMod 2] Plane, ∀ i, g i = e (f i) := by
  obtain ⟨e, he⟩ := exists_affineEquiv (f.symm.trans g)
  exact ⟨e, fun i => by rw [he, Equiv.trans_apply, Equiv.symm_apply_apply]⟩

/-! ## `Ĩ` and `V(I) ∖ {0}` -/

/-- The bijection (33), page 550, of `Ĩ` with `V(I) ∖ {0}`: the double transposition that exchanges
the two elements of each pair. -/
@[montpellier "140-2, 550"]
def dbl : Fin 3 → Perm (Fin 4) :=
  ![swap 0 3 * swap 1 2, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3]

/-- `dbl k` is the only permutation that preserves the pairs of `part k` and is not trivial on any
of them. -/
theorem eq_dbl_iff : ∀ (k : Fin 3) (σ : Perm (Fin 4)),
    σ = dbl k ↔ ∀ a, σ a ≠ a ∧ label a (σ a) = k := by decide

/-- (33): `dbl` is a bijection of `Ĩ` with the elements `≠ 1` of `V(I)`. -/
@[montpellier "140-2, 550"]
theorem exists_dbl : ∀ σ : Perm (Fin 4), (InV σ ∧ σ ≠ 1) ↔ ∃! k, σ = dbl k := by
  unfold ExistsUnique
  decide

/-- (33) is compatible with the actions of `𝔖_I`. -/
theorem toThree_dbl : ∀ (σ : Perm (Fin 4)) (k : Fin 3),
    dbl (toThree σ k) = σ * dbl k * σ⁻¹ := by decide

/-! ## The stabilisers -/

/-- (34), page 550: `j ↦ {{i, j}, {i, j}ᶜ}` is a bijection of `I ∖ {i}` with `Ĩ`. -/
@[montpellier "140-2, 550"]
theorem existsUnique_label : ∀ (i : Fin 4) (k : Fin 3), ∃! j, j ≠ i ∧ label i j = k := by
  unfold ExistsUnique
  decide

/-- (35), (36), page 550: for `σ` in the stabiliser of `i`, the action of `σ` on `I ∖ {i}`
corresponds by (34) to the image of `σ` in `𝔖_Ĩ`. -/
@[montpellier "140-2, 550"]
theorem label_toThree : ∀ (σ : Perm (Fin 4)) (i j : Fin 4), σ i = i → j ≠ i →
    toThree σ (label i j) = label i (σ j) := by decide

/-- (35), page 550: the stabiliser of `i` is isomorphic to `𝔖_Ĩ` by `𝔖_I → 𝔖_Ĩ`. -/
@[montpellier "140-2, 550"]
theorem existsUnique_stabilizer : ∀ (i : Fin 4) (τ : Perm (Fin 3)),
    ∃! σ : Perm (Fin 4), σ i = i ∧ toThree σ = τ := by
  unfold ExistsUnique
  decide

/-- (37), page 551: the bijection `I ∖ {i} → Ĩ → I ∖ {j}` sends `j` to `i`, and is the transposition
of the two elements of `I ∖ {i, j}`. -/
@[montpellier "140-2, 551"]
theorem label_eq_label : ∀ i j k l : Fin 4, i ≠ j → k ≠ i → l ≠ j →
    (label i k = label j l ↔ (k = j ∧ l = i) ∨ (k ≠ j ∧ l ≠ i ∧ l ≠ k)) := by decide

end Grothendieck.Folder140_2AffinePlane
