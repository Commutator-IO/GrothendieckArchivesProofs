/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Geometry.Folder161_6
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Data.Set.Card
import Grothendieck.Attr

/-!
# Folder 161-6, pages 7, 8 and 18: the rotation group `Γ′` of the icosahedron

A complement to `Folder161_6.lean`, whose twelve vertices `vert` (in doubled coordinates over
`ℤ√5`: `±(0, 2, 2φ)`, `±(2, ±2φ, 0)`, `±(±2φ, 0, 2)`) and edge relation `Edge` (squared distance
`16`, the minimal one) are used here.

## What the pages say (transcription `transcripts/161-6/batch-01.fr.tex`)

Page 7 defines `Γ = Γ_I` as the subgroup of `O(E)` leaving the icosahedron `I` invariant and
`Γ′ = Γ ∩ SO(E)`, the rotations of `Γ`. Its theorem: `Γ′` acts transitively on the vertices of
`I` and simply transitively on the couples `(x, d)` of a vertex and an edge issued from it, that
is on the oriented edges; `Γ` acts simply transitively on the ordered triples forming a face.
Page 8, corollary: `Γ′` has order `60` (thirty edges, sixty oriented edges), `Γ` order `120`.
Page 18: a group `G` of order `60` (here `Γ′`) acts on the fifteen pairs of opposite edges; an
automorphism `α` of order `3` commuting with `G` groups them into five classes `J` (the
triples `P, Q = α P, R = α Q` of the page); hence `G → 𝔖₅`, and if `G` acts faithfully on `J`,
`G` is a subgroup of index `2` of `𝔖₅`, so `G ≃ 𝔄₅`. The page stops before proving the
faithfulness.

## Main results

In `ℝ³`, the icosahedron is `icosa`, the image of the twelve vertices under `ι : ℤ√5 → ℝ`,
`√5 ↦ √5` (the page's icosahedron up to a similarity), and `Γ'` is, as on page 7, the subgroup
of `Matrix.specialOrthogonalGroup (Fin 3) ℝ` of the rotations `A` with `A '' icosa = icosa`.

* `existsUnique_orientedEdge` (page 7): for any two oriented edges `(x′, y′)` and `(x, y)`,
  there is exactly one `g ∈ Γ′` with `g x′ = x`, `g y′ = y`.
* `exists_vertex` (page 7): `Γ′` is transitive on the twelve vertices.
* `card_Γ'` (page 8): `|Γ′| = 60`.
* `frame_iff`, `card_frame` (the reading's description of the five classes `J` of page 18,
  which the page obtains through `α`; no attribute): each edge gets a `frame : Fin 5`;
  two edges have the same frame iff their midpoint axes are orthogonal or equal
  (`B = 0` or `B² = Q Q′` for `B` the scalar product of the midpoints); each frame has six
  edges, i.e. three mutually orthogonal axes through midpoints of opposite edges.
* `Γ'EquivAlternating`, `frame_equivariant` (page 18): `Γ′ ≃* 𝔄₅`, the isomorphism being the
  action of `Γ′` on the five frames. The image is identified, as on the page, as a subgroup of
  index `2` of `𝔖₅` (`Equiv.Perm.eq_alternatingGroup_of_index_eq_two`); the faithfulness the
  page leaves unproved is a finite check (`frame_rigid`).

## Method

The page's proof is followed. An element of `Γ′` permutes the vertices (`img`) and preserves the
scalar product and the determinant; so it sends the base face `(u, x₀, x₁) = (vert 0, vert 2,
vert 4)` to a face `(a, b, c)` with the same Gram matrix and the same orientation (`OFace`), and
it is determined by it, `u, x₀, x₁` being linearly independent (`eq_of_img`). For each oriented
edge `(a, b)` there is exactly one such `c` (`exists_unique_oface`, a kernel check over `ℤ√5`).
Conversely, for each of the sixty oriented faces the matrix `d₀⁻¹ C(a, b, c) adj(C₀)` is checked
over `ℤ√5` to be orthogonal of determinant `1` and to permute the vertices (`rotZ_spec`).

## Not formalised

The statements on `Γ` (simple transitivity on the `120` ordered faces, `|Γ| = 120`,
`Γ ≃ μ₂ × Γ′`); the automorphism `α` of order `3` of page 18 and the stabilisers of order `12`;
the Sylow argument the page starts for faithfulness (replaced by the finite check). The
remark of pages 8–9 that every automorphism of the edge graph is in `Γ′` is false as written (the
antipody `−1` is one, and is not a rotation; see `Folder161_6.lean`).

## References

* A. Grothendieck, Folder 161-6, pp. 7, 8, 18 (reading `transcripts/161-6/161-6.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder161_6

open Matrix Equiv

/-! ## `3 × 3` matrices, written out -/

section ThreeByThree

variable {R : Type*} [CommRing R]

/-- The `3 × 3` matrix with columns `x, y, z`. -/
def cols (x y z : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R := Matrix.of fun r k => ![x, y, z] k r

/-- The determinant of a `3 × 3` matrix, written out as in `Matrix.det_fin_three`. -/
def mdet (M : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
    M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0

/-- The product of two `3 × 3` matrices, written out. -/
def mmul (M N : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j

/-- An entry of a `3 × 3` matrix (typed in `R`, for instance search). -/
def ent (M : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) : R := M i j

/-- A `3 × 3` matrix applied to a vector, written out. -/
def mvec (M : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) : Fin 3 → R :=
  fun i => M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2

theorem det_eq_mdet (M : Matrix (Fin 3) (Fin 3) R) : M.det = mdet M := by
  rw [det_fin_three]; rfl

theorem mmul_eq (M N : Matrix (Fin 3) (Fin 3) R) : mmul M N = M * N := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; rfl

theorem mvec_eq (M : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) : mvec M v = M *ᵥ v := by
  ext i; simp [mvec, mulVec, dotProduct, Fin.sum_univ_three]

theorem mul_cols (A : Matrix (Fin 3) (Fin 3) R) (x y z : Fin 3 → R) :
    A * cols x y z = cols (A *ᵥ x) (A *ᵥ y) (A *ᵥ z) := by
  ext r k; fin_cases k <;> rfl

theorem dot_add_add (x y z w : Fin 3 → R) :
    dot (x + y) (z + w) = dot x z + dot x w + dot y z + dot y w := by
  simp only [dot, Pi.add_apply]; ring

end ThreeByThree

/-! ## The finite computations, over `ℤ√5` -/

/-- The scalar product of the two ends of an edge. -/
def e0 : ℤ√5 := dot (vert 0) (vert 2)

/-- The determinant of the base face `(u, x₀, x₁) = (vert 0, vert 2, vert 4)`. -/
def d0 : ℤ√5 := mdet (cols (vert 0) (vert 2) (vert 4))

/-- `(a, b, c)` is a face, with the Gram matrix and the orientation of the base face. -/
def OFace (a b c : Fin 12) : Prop :=
  dot (vert a) (vert b) = e0 ∧ dot (vert a) (vert c) = e0 ∧ dot (vert b) (vert c) = e0 ∧
    mdet (cols (vert a) (vert b) (vert c)) = d0

instance (a b c : Fin 12) : Decidable (OFace a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The adjugate of the base matrix `C₀ = (vert 0 | vert 2 | vert 4)`. -/
def adj0 : Matrix (Fin 3) (Fin 3) (ℤ√5) :=
  !![⟨2, 2⟩, ⟨-4, 0⟩, ⟨-6, -2⟩; ⟨-4, 0⟩, ⟨-6, -2⟩, ⟨2, 2⟩; ⟨-6, -2⟩, ⟨2, 2⟩, ⟨-4, 0⟩]

/-- `d₀` times the linear map sending the base face to `(a, b, c)`: `C(a, b, c) adj(C₀)`. -/
def rotZ (a b c : Fin 12) : Matrix (Fin 3) (Fin 3) (ℤ√5) :=
  mmul (cols (vert a) (vert b) (vert c)) adj0

theorem d0_ne_zero : d0 ≠ 0 := by decide +kernel

theorem vert_injective : Function.Injective vert := by
  unfold Function.Injective; decide +kernel

theorem edge_iff_dot : ∀ a b, Edge a b ↔ dot (vert a) (vert b) = e0 := by decide +kernel

theorem oface_base : OFace 0 2 4 := by decide +kernel

/-- For each oriented edge `(a, b)` there is exactly one `c` with `(a, b, c)` an oriented face. -/
theorem exists_unique_oface : ∀ a b, dot (vert a) (vert b) = e0 →
    ∃ c, OFace a b c ∧ ∀ c', OFace a b c' → c' = c := by
  decide +kernel

/-- The checks on `rotZ a b c`, for an oriented face `(a, b, c)`. -/
def RotOK (a b c : Fin 12) : Prop :=
  (∀ i j, ent (mmul (rotZ a b c)ᵀ (rotZ a b c)) i j = if i = j then d0 * d0 else 0) ∧
    mdet (rotZ a b c) = d0 ^ 3 ∧ (∀ r, mvec (rotZ a b c) (vert 0) r = d0 * vert a r) ∧
    (∀ r, mvec (rotZ a b c) (vert 2) r = d0 * vert b r) ∧
    ∀ k, ∃ l, ∀ r, mvec (rotZ a b c) (vert k) r = d0 * vert l r

instance (a b c : Fin 12) : Decidable (RotOK a b c) := by unfold RotOK; infer_instance

/-- The predicate checked in `rotZ_spec`. -/
def RotSpec (a b c : Fin 12) : Prop := OFace a b c → RotOK a b c

instance (a b c : Fin 12) : Decidable (RotSpec a b c) := by unfold RotSpec; infer_instance

theorem rotZ_spec' : ∀ a b c, RotSpec a b c := by
  decide +kernel

/-- For each oriented face `(a, b, c)`, `R = C(a, b, c) adj(C₀)` satisfies `RᵀR = d₀² 1`,
`det R = d₀³`, sends `u, x₀` to `d₀ a, d₀ b`, and every vertex to `d₀` times a vertex. -/
theorem rotZ_spec (a b c : Fin 12) (h : OFace a b c) : RotOK a b c := rotZ_spec' a b c h

/-! ### The five frames of page 18 -/

/-- The frame of an edge `{i, j}` (meaningful for `Edge i j` only): the index of the triple of
mutually orthogonal edge axes that contains the axis through its midpoint. -/
def frame (i j : Fin 12) : Fin 5 :=
  ![![0, 0, 0, 0, 1, 2, 0, 3, 0, 4, 0, 0], ![0, 0, 1, 0, 0, 0, 3, 0, 0, 2, 4, 0],
    ![0, 1, 0, 0, 2, 0, 0, 0, 0, 3, 0, 4], ![0, 0, 0, 0, 0, 0, 4, 2, 3, 0, 0, 1],
    ![1, 0, 2, 0, 0, 0, 0, 4, 0, 0, 0, 3], ![2, 0, 0, 0, 0, 0, 0, 0, 4, 1, 3, 0],
    ![0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 1, 2], ![3, 0, 0, 2, 4, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 3, 0, 4, 0, 1, 0, 0, 2, 0], ![4, 2, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 4, 0, 0, 0, 3, 1, 0, 2, 0, 0, 0], ![0, 0, 4, 1, 3, 0, 2, 0, 0, 0, 0, 0]] i j

/-- The axes through the midpoints of the edges `{i, j}` and `{k, l}` are orthogonal or equal:
`B = 0` or `B² = Q Q′`, for `B` the scalar product of the (doubled) midpoints. -/
def OrthOrEq (i j k l : Fin 12) : Prop :=
  dot (vert i + vert j) (vert k + vert l) = 0 ∨
    dot (vert i + vert j) (vert k + vert l) * dot (vert i + vert j) (vert k + vert l) =
      dot (vert i + vert j) (vert i + vert j) * dot (vert k + vert l) (vert k + vert l)

instance (i j k l : Fin 12) : Decidable (OrthOrEq i j k l) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Two edges have the same frame iff their midpoint axes are orthogonal or equal. -/
theorem frame_iff : ∀ i j k l, Edge i j → Edge k l →
    (frame i j = frame k l ↔ OrthOrEq i j k l) := by
  decide +kernel

/-- Each frame has six edges: three mutually orthogonal axes, each through the midpoints of two
opposite edges. -/
theorem card_frame : ∀ c : Fin 5, (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
    p.1 < p.2 ∧ Edge p.1 p.2 ∧ frame p.1 p.2 = c).card = 6 := by
  decide +kernel

/-- The five edges at `u = vert 0`. -/
def nb : Fin 5 → Fin 12 := ![2, 4, 5, 7, 9]

theorem frame_nb : ∀ c : Fin 5, Edge 0 (nb c) ∧ frame 0 (nb c) = c := by decide +kernel

/-- An oriented face whose three edges have the frames of those of the base face is the base
face. -/
def Rigid (a b c : Fin 12) : Prop :=
  OFace a b c → frame a b = 0 → frame a c = 1 → frame b c = 2 → a = 0 ∧ b = 2 ∧ c = 4

instance (a b c : Fin 12) : Decidable (Rigid a b c) := by unfold Rigid; infer_instance

theorem frame_rigid' : ∀ a b c, Rigid a b c := by
  decide +kernel

theorem frame_rigid (a b c : Fin 12) (h : OFace a b c) (h1 : frame a b = 0) (h2 : frame a c = 1)
    (h3 : frame b c = 2) : a = 0 ∧ b = 2 ∧ c = 4 :=
  frame_rigid' a b c h h1 h2 h3

/-! ## The icosahedron in `ℝ³` and its rotation group -/

/-- `ℤ√5 → ℝ`, `√5 ↦ √5`. -/
noncomputable def ι : ℤ√5 →+* ℝ := Zsqrtd.lift ⟨√5, Real.mul_self_sqrt (by norm_num)⟩

theorem ι_injective : Function.Injective ι := by
  refine Zsqrtd.lift_injective _ fun n h => ?_
  have h1 : n ≤ 2 := by nlinarith
  have h2 : -2 ≤ n := by nlinarith
  interval_cases n <;> omega

/-- The twelve vertices in `ℝ³`. -/
noncomputable def pt (i : Fin 12) : Fin 3 → ℝ := fun k => ι (vert i k)

/-- The icosahedron `I`: the set of its twelve vertices. -/
noncomputable def icosa : Set (Fin 3 → ℝ) := Set.range pt

theorem pt_injective : Function.Injective pt := fun _ _ h =>
  vert_injective (funext fun k => ι_injective (congrFun h k))

theorem dot_pt (i j : Fin 12) : pt i ⬝ᵥ pt j = ι (dot (vert i) (vert j)) := by
  simp [dotProduct, Fin.sum_univ_three, dot, pt]

theorem cols_pt (a b c : Fin 12) :
    cols (pt a) (pt b) (pt c) = (cols (vert a) (vert b) (vert c)).map ι := by
  ext r k; fin_cases k <;> rfl

theorem det_cols_pt (a b c : Fin 12) :
    (cols (pt a) (pt b) (pt c)).det = ι (mdet (cols (vert a) (vert b) (vert c))) := by
  rw [cols_pt, ← det_eq_mdet, RingHom.map_det]; rfl

theorem ι_d0_ne_zero : ι d0 ≠ 0 := (map_ne_zero_iff ι ι_injective).2 d0_ne_zero

theorem transpose_mul_self (A : specialOrthogonalGroup (Fin 3) ℝ) : A.valᵀ * A.val = 1 := by
  have h : A.val ∈ unitaryGroup (Fin 3) ℝ := (mem_specialUnitaryGroup_iff.1 A.property).1
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  exact h

theorem det_val (A : specialOrthogonalGroup (Fin 3) ℝ) : A.val.det = 1 :=
  (mem_specialUnitaryGroup_iff.1 A.property).2

/-- `Γ′` (page 7): the rotations of `ℝ³` leaving the icosahedron invariant. -/
def Γ' : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) where
  carrier := {A | (fun x => A.val *ᵥ x) '' icosa = icosa}
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq] at *
    have : (fun x => (A * B).val *ᵥ x) = (fun x => A.val *ᵥ x) ∘ (fun x => B.val *ᵥ x) :=
      funext fun x => (mulVec_mulVec x A.val B.val).symm
    rw [this, Set.image_comp, hB, hA]
  inv_mem' := by
    intro A hA
    simp only [Set.mem_ofPred_eq] at *
    have key : (fun x => (A⁻¹).val *ᵥ x) ∘ (fun x => A.val *ᵥ x) = id := funext fun x => by
      rw [Function.comp_apply, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
        OneMemClass.coe_one, one_mulVec, id]
    calc (fun x => (A⁻¹).val *ᵥ x) '' icosa
        = (fun x => (A⁻¹).val *ᵥ x) '' ((fun x => A.val *ᵥ x) '' icosa) := by rw [hA]
      _ = icosa := by rw [← Set.image_comp, key, Set.image_id]

/-- The matrix of `g ∈ Γ′`. -/
def mat (g : Γ') : Matrix (Fin 3) (Fin 3) ℝ := g.val.val

theorem mat_mul (g h : Γ') : mat (g * h) = mat g * mat h := rfl

theorem mat_one : mat 1 = 1 := rfl

theorem mat_injective : Function.Injective mat := fun _ _ e => Subtype.ext (Subtype.ext e)

theorem dotProduct_mat (g : Γ') (x y : Fin 3 → ℝ) : (mat g *ᵥ x) ⬝ᵥ (mat g *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mat, transpose_mul_self, one_mulVec]

theorem exists_img (g : Γ') (i : Fin 12) : ∃ j, mat g *ᵥ pt i = pt j := by
  have : mat g *ᵥ pt i ∈ icosa := by
    rw [← g.property]; exact Set.mem_image_of_mem _ (Set.mem_range_self i)
  obtain ⟨j, hj⟩ := this
  exact ⟨j, hj.symm⟩

/-- The permutation of the vertices induced by `g ∈ Γ′`. -/
noncomputable def img (g : Γ') (i : Fin 12) : Fin 12 := (exists_img g i).choose

theorem img_spec (g : Γ') (i : Fin 12) : mat g *ᵥ pt i = pt (img g i) :=
  (exists_img g i).choose_spec

theorem img_eq_iff (g : Γ') (i j : Fin 12) : mat g *ᵥ pt i = pt j ↔ img g i = j := by
  rw [img_spec]; exact pt_injective.eq_iff

theorem img_mul (g h : Γ') (i : Fin 12) : img (g * h) i = img g (img h i) := by
  rw [← img_eq_iff, mat_mul, ← mulVec_mulVec, img_spec, img_spec]

theorem img_one (i : Fin 12) : img 1 i = i := by
  rw [← img_eq_iff, mat_one, one_mulVec]

theorem dot_img (g : Γ') (i j : Fin 12) :
    dot (vert (img g i)) (vert (img g j)) = dot (vert i) (vert j) := by
  apply ι_injective
  rw [← dot_pt, ← dot_pt, ← img_spec, ← img_spec, dotProduct_mat]

theorem edge_img (g : Γ') {i j : Fin 12} : Edge (img g i) (img g j) ↔ Edge i j := by
  rw [edge_iff_dot, edge_iff_dot, dot_img]

theorem oface_img (g : Γ') : OFace (img g 0) (img g 2) (img g 4) := by
  refine ⟨by rw [dot_img]; rfl, by rw [dot_img]; exact oface_base.2.1,
    by rw [dot_img]; exact oface_base.2.2.1, ?_⟩
  apply ι_injective
  rw [← det_cols_pt, ← img_spec, ← img_spec, ← img_spec, ← mul_cols, det_mul, mat,
    det_val, one_mul, det_cols_pt]
  rfl

/-- An element of `Γ′` is determined by the images of `u, x₀, x₁`. -/
theorem eq_of_img {g h : Γ'} (h0 : img g 0 = img h 0) (h2 : img g 2 = img h 2)
    (h4 : img g 4 = img h 4) : g = h := by
  apply mat_injective
  have hu : IsUnit (cols (pt 0) (pt 2) (pt 4)) := by
    rw [isUnit_iff_isUnit_det, det_cols_pt]
    exact ι_d0_ne_zero.isUnit
  apply hu.mul_left_injective
  change mat g * _ = mat h * _
  rw [mul_cols, mul_cols, img_spec, img_spec, img_spec, img_spec, img_spec, img_spec, h0, h2, h4]

/-- The oriented edges: ordered pairs of vertices at minimal distance. -/
abbrev OrientedEdge : Type := {p : Fin 12 × Fin 12 // Edge p.1 p.2}

/-- The image of the base oriented edge `(u, x₀)`. -/
noncomputable def edgeOf (g : Γ') : OrientedEdge :=
  ⟨(img g 0, img g 2), (edge_img g).2 (by decide +kernel)⟩

theorem edgeOf_injective : Function.Injective edgeOf := by
  intro g h e
  have e' := congrArg Subtype.val e
  simp only [edgeOf, Prod.mk.injEq] at e'
  obtain ⟨h0, h2⟩ := e'
  obtain ⟨c, -, hc⟩ := exists_unique_oface (img h 0) (img h 2) (oface_img h).1
  have h4 : img g 4 = img h 4 := by
    have hg := oface_img g
    rw [h0, h2] at hg
    rw [hc _ hg, hc _ (oface_img h)]
  exact eq_of_img h0 h2 h4

/-- The rotation `d₀⁻¹ C(a, b, c) adj(C₀)` of `ℝ³`. -/
noncomputable def rot (a b c : Fin 12) : Matrix (Fin 3) (Fin 3) ℝ := (ι d0)⁻¹ • (rotZ a b c).map ι

theorem rot_pt {a b c k l : Fin 12} (h : ∀ r, mvec (rotZ a b c) (vert k) r = d0 * vert l r) :
    rot a b c *ᵥ pt k = pt l := by
  ext r
  have := congrArg ι (h r)
  rw [mvec_eq, RingHom.map_mulVec] at this
  rw [rot, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  change (ι d0)⁻¹ * ((rotZ a b c).map ι *ᵥ (ι ∘ vert k)) r = ι (vert l r)
  rw [this, map_mul, ← mul_assoc, inv_mul_cancel₀ ι_d0_ne_zero,
    one_mul]

theorem rot_mem {a b c : Fin 12} (h : OFace a b c) :
    rot a b c ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  obtain ⟨horth, hdet, -, -, -⟩ := rotZ_spec a b c h
  have hd := ι_d0_ne_zero
  refine mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    have hM : ((rotZ a b c).map ι)ᵀ * (rotZ a b c).map ι = (ι d0 * ι d0) • (1 : Matrix _ _ ℝ) := by
      ext i j
      rw [← transpose_map, ← Matrix.map_mul, map_apply, ← mmul_eq]
      change ι (ent (mmul (rotZ a b c)ᵀ (rotZ a b c)) i j) = _
      rw [horth i j]
      by_cases hij : i = j <;> simp [hij]
    rw [rot, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hM, smul_smul, smul_smul]
    rw [show (ι d0)⁻¹ * (ι d0)⁻¹ * (ι d0 * ι d0) = 1 by field_simp, one_smul]
  · rw [rot, det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_mdet, hdet, map_pow,
      Fintype.card_fin]
    field_simp

theorem mem_Γ'_of {A : specialOrthogonalGroup (Fin 3) ℝ} (h : ∀ i, ∃ j, A.val *ᵥ pt i = pt j) :
    A ∈ Γ' := by
  change (fun x => A.val *ᵥ x) '' icosa = icosa
  have hsub : (fun x => A.val *ᵥ x) '' icosa ⊆ icosa := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := h i
    exact ⟨j, hj.symm⟩
  have hinj : Function.Injective (fun x => A.val *ᵥ x) := by
    intro x y hxy
    have := congrArg (fun z => A.valᵀ *ᵥ z) hxy
    simpa [mulVec_mulVec, transpose_mul_self] using this
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_range pt)
  rw [Set.ncard_image_of_injective _ hinj]

theorem edgeOf_surjective : Function.Surjective edgeOf := by
  rintro ⟨⟨a, b⟩, hab⟩
  obtain ⟨c, hc, -⟩ := exists_unique_oface a b ((edge_iff_dot a b).1 hab)
  obtain ⟨-, -, h0, h2, hk⟩ := rotZ_spec a b c hc
  have hA : (⟨rot a b c, rot_mem hc⟩ : specialOrthogonalGroup (Fin 3) ℝ) ∈ Γ' :=
    mem_Γ'_of fun k => by
      obtain ⟨l, hl⟩ := hk k
      exact ⟨l, rot_pt hl⟩
  refine ⟨⟨_, hA⟩, Subtype.ext ?_⟩
  simp only [edgeOf, Prod.mk.injEq]
  exact ⟨(img_eq_iff _ _ _).1 (rot_pt h0), (img_eq_iff _ _ _).1 (rot_pt h2)⟩

/-! ## Pages 7 and 8 -/

/-- Page 7: `Γ′` acts simply transitively on the oriented edges. -/
@[montpellier "161-6, 7"]
theorem existsUnique_orientedEdge {i j i' j' : Fin 12} (h : Edge i j) (h' : Edge i' j') :
    ∃! g : Γ', mat g *ᵥ pt i' = pt i ∧ mat g *ᵥ pt j' = pt j := by
  obtain ⟨g, hg⟩ := edgeOf_surjective ⟨(i, j), h⟩
  obtain ⟨g', hg'⟩ := edgeOf_surjective ⟨(i', j'), h'⟩
  have e := congrArg Subtype.val hg
  have e' := congrArg Subtype.val hg'
  simp only [edgeOf, Prod.mk.injEq] at e e'
  simp only [img_eq_iff]
  refine ⟨g * g'⁻¹, ⟨?_, ?_⟩, ?_⟩
  · rw [← e'.1, img_mul, ← img_mul g'⁻¹ g', inv_mul_cancel, img_one, e.1]
  · rw [← e'.2, img_mul, ← img_mul g'⁻¹ g', inv_mul_cancel, img_one, e.2]
  · rintro k ⟨hk1, hk2⟩
    have : k * g' = g := edgeOf_injective (Subtype.ext (by
      simp only [edgeOf, img_mul, e'.1, e'.2, hk1, hk2, e.1, e.2]))
    rw [← this, mul_inv_cancel_right]

/-- Page 7: `Γ′` acts transitively on the vertices. -/
@[montpellier "161-6, 7"]
theorem exists_vertex (i j : Fin 12) : ∃ g : Γ', mat g *ᵥ pt i = pt j := by
  have hn : ∀ i : Fin 12, ∃ k, Edge i k := by decide +kernel
  obtain ⟨k, hk⟩ := hn i
  obtain ⟨l, hl⟩ := hn j
  obtain ⟨g, hg, -⟩ := existsUnique_orientedEdge hl hk
  exact ⟨g, hg.1⟩

/-- Page 8: `|Γ′| = 60`. -/
@[montpellier "161-6, 8"]
theorem card_Γ' : Nat.card Γ' = 60 := by
  rw [Nat.card_congr (Equiv.ofBijective edgeOf ⟨edgeOf_injective, edgeOf_surjective⟩),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-! ## Page 18: `Γ′ ≃ 𝔄₅` -/

theorem orthOrEq_img (g : Γ') (i j k l : Fin 12) :
    OrthOrEq (img g i) (img g j) (img g k) (img g l) ↔ OrthOrEq i j k l := by
  simp only [OrthOrEq, dot_add_add, dot_img]

/-- The action of `g ∈ Γ′` on the five frames. -/
noncomputable def tau (g : Γ') (c : Fin 5) : Fin 5 := frame (img g 0) (img g (nb c))

theorem frame_img (g : Γ') {i j : Fin 12} (hij : Edge i j) :
    frame (img g i) (img g j) = tau g (frame i j) := by
  obtain ⟨h0, h1⟩ := frame_nb (frame i j)
  have hrel : OrthOrEq i j 0 (nb (frame i j)) := (frame_iff i j 0 _ hij h0).1 h1.symm
  rw [← orthOrEq_img g] at hrel
  exact (frame_iff _ _ _ _ ((edge_img g).2 hij) ((edge_img g).2 h0)).2 hrel

theorem tau_mul (g h : Γ') (c : Fin 5) : tau (g * h) c = tau g (tau h c) := by
  rw [tau, img_mul, img_mul, frame_img g ((edge_img h).2 (frame_nb c).1)]
  rfl

theorem tau_one (c : Fin 5) : tau 1 c = c := by
  rw [tau, img_one, img_one]; exact (frame_nb c).2

/-- The action of `Γ′` on the five frames, as a morphism `Γ′ → 𝔖₅`. -/
noncomputable def frameAct : Γ' →* Perm (Fin 5) where
  toFun g := ⟨tau g, tau g⁻¹, fun c => by rw [← tau_mul, inv_mul_cancel, tau_one],
    fun c => by rw [← tau_mul, mul_inv_cancel, tau_one]⟩
  map_one' := Perm.ext tau_one
  map_mul' g h := Perm.ext (tau_mul g h)

theorem frameAct_apply (g : Γ') (c : Fin 5) : frameAct g c = tau g c := rfl

/-- `Γ′` acts faithfully on the five frames. -/
theorem frameAct_injective : Function.Injective frameAct := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have ht : ∀ c, tau g c = c := fun c => by rw [← frameAct_apply, hg]; rfl
  have h02 : frame (img g 0) (img g 2) = 0 := by
    rw [frame_img g (by decide +kernel), ht]; rfl
  have h04 : frame (img g 0) (img g 4) = 1 := by
    rw [frame_img g (by decide +kernel), ht]; rfl
  have h24 : frame (img g 2) (img g 4) = 2 := by
    rw [frame_img g (by decide +kernel), ht]; rfl
  obtain ⟨ha, hb, hc⟩ := frame_rigid _ _ _ (oface_img g) h02 h04 h24
  exact eq_of_img (h := 1) (by rw [ha, img_one]) (by rw [hb, img_one]) (by rw [hc, img_one])

theorem range_frameAct : frameAct.range = alternatingGroup (Fin 5) := by
  apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
  have h1 := frameAct.range.index_mul_card
  have h2 : Nat.card frameAct.range = 60 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective frameAct_injective).toEquiv, card_Γ']
  rw [h2, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  have h3 : Nat.factorial 5 = 120 := rfl
  omega

/-- Page 18: `Γ′ ≃ 𝔄₅`, through the action on the five triples of mutually orthogonal axes. -/
@[montpellier "161-6, 18"]
noncomputable def Γ'EquivAlternating : Γ' ≃* alternatingGroup (Fin 5) :=
  (MonoidHom.ofInjective frameAct_injective).trans (MulEquiv.subgroupCongr range_frameAct)

/-- The isomorphism `Γ′ ≃ 𝔄₅` is the action on the frames. -/
@[montpellier "161-6, 18"]
theorem frame_equivariant (g : Γ') {i j : Fin 12} (h : Edge i j) :
    frame (img g i) (img g j) = (Γ'EquivAlternating g : Perm (Fin 5)) (frame i j) :=
  frame_img g h

end Grothendieck.Folder161_6
