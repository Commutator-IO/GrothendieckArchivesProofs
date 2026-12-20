/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Geometry.Folder161_6Group
import Grothendieck.Attr

/-!
# Folder 161-6, pages 7, 8 and 18: the full group `Γ` and the fifteen edge axes

A complement to `Folder161_6Group.lean`, which proves that the rotation group `Γ′` of the
icosahedron acts simply transitively on the `60` oriented edges, `|Γ′| = 60` and `Γ′ ≃ 𝔄₅`.
The icosahedron is the same: `icosa`, the twelve vertices `pt` in `ℝ³`, images of the doubled
coordinates `vert` over `ℤ√5`.

## What the pages say (transcription `transcripts/161-6/batch-01.fr.tex`)

Page 7: `Γ = Γ_I` is the subgroup of `O(E)` leaving `I` invariant, `Γ′ = Γ ∩ G′` its rotations;
`Γ′` has index `2` in `Γ` (« N.B. `−1 ∈ Γ ∩ ∁Γ′` ») and `Γ ≃ μ₂ × Γ′`. Theorem: `Γ` acts simply
transitively on the triples `(x, y, z)` of points of `I` forming a face. Page 8, corollary:
`|Γ| = 120`, by `Γ ≃ Γ′ × μ₂`, or by counting `6 × 20 = 120` ordered triples forming a face.
Page 18: `G` of order `60` (`Γ′`) acts transitively on a set `I` of `15` elements (the pairs of
opposite edges, i.e. the axes through the midpoints of the edges); an automorphism `α` of order
`3` of `I` commutes with `G` (the page's chain `P`, `Q = α P`, `R = α Q`, `α R = α³ P = P`);
`J = I/α` has `5` elements, `G` acts transitively on `J`, and the stabiliser of an element of
`J` is a subgroup of order `12` of `G`.

## Main results

* `Γ` (page 7): the subgroup of `Matrix.orthogonalGroup (Fin 3) ℝ` of the `A` with
  `A '' icosa = icosa`; `incl : Γ′ →* Γ`.
* `mem_range_incl_iff` (page 7): `Γ′ = Γ ∩ SO(3)`; `neg_one_mem` (page 7): `−1 ∈ Γ`, of
  determinant `−1`; `index_range_incl` (page 7): `Γ′` has index `2` in `Γ`.
* `prodEquiv`, `matO_prodEquiv` (page 7): `μ₂ × Γ′ ≃* Γ`, `(ε, g) ↦ ε g`, `μ₂ = ℤˣ` acting by
  the homotheties `±1` (so `−1 ↦` the antipody).
* `card_Γ`, `card_orderedFace` (page 8): `|Γ| = 120`, and there are `120` ordered faces.
* `existsUnique_orderedFace` (page 7): `Γ` acts simply transitively on the ordered faces.
* `alpha`, `orderOf_alpha`, `alpha_commute` (page 18): the fifteen axes are `Fin 15`
  (`axisOf i j` is the axis of the edge `{i, j}`, characterised by `axisOf_iff`, and each axis
  carries exactly two edges, `card_axis`); `α` sends the axis of an edge to the axis parallel
  to that edge (`alpha_iff`), so it commutes with every isometry preserving `I`; it has order
  `3`, and `D, α D, α² D` are mutually orthogonal (`alpha_orth`).
* `axFrame_iff` (page 18): the classes of `α` are the five frames `J` of
  `Folder161_6Group.lean` (`frame_eq_axFrame`).
* `exists_axisAct` (page 18): `Γ′` is transitive on the fifteen axes; `exists_frameAct`
  (page 18): transitive on `J`; `card_stabJ` (page 18): the stabiliser of each element of `J`
  has order `12`.

## Method

Pages 7–8: the page reduces simple transitivity of `Γ` to that of `Γ′` and the plane symmetry
through `u, v`; here, an element of `Γ` is determined by the images of the base face
`(vert 0, vert 2, vert 4)` (linear independence, as on page 8), so the map from `Γ` to the
ordered faces is injective, and it is bijective by the count `|Γ| = 120 = 6 × 20` of page 8.
`|Γ| = 120` comes from `Γ ≃ μ₂ × Γ′`, proved as on page 7: an element of `Γ` of determinant `−1`
is `−1` times a rotation, because `−1` preserves `I` (`vert_neg`). Page 18: the page does not
say how `α` is defined; the reading (`161-6.modern.tex`) describes it as a `G`-invariant circular
order on each triple of mutually orthogonal axes. The choice made here, `α(D)` = the axis
parallel to the edges lying on `D`, is one such order, defined by scalar products only, which
gives the commutation with `Γ′`. All incidences are kernel checks over `ℤ√5`.

## Not formalised

The page-8 argument through the plane symmetry `(u, v)` (replaced by the count); the identification
of the page's letters `A, …, S` in `P, Q, R` (they are not on the figure); the Sylow argument of
page 18, which stops at the edge of the sheet (faithfulness is `frameAct_injective` in
`Folder161_6Group.lean`); the stabiliser of order `12` is not identified with `𝔄₄`.

## References

* A. Grothendieck, Folder 161-6, pp. 7, 8, 18 (reading `transcripts/161-6/161-6.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder161_6

open Matrix Equiv

/-! ## The full group `Γ` (pages 7 and 8) -/

theorem transpose_mul_self_O (A : orthogonalGroup (Fin 3) ℝ) : A.valᵀ * A.val = 1 :=
  (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 A.property

/-- `Γ = Γ_I` (page 7): the orthogonal transformations of `ℝ³` leaving the icosahedron
invariant. -/
@[montpellier "161-6, 7"]
def Γ : Subgroup (orthogonalGroup (Fin 3) ℝ) where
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

/-- The matrix of `g ∈ Γ`. -/
def matO (g : Γ) : Matrix (Fin 3) (Fin 3) ℝ := g.val.val

theorem matO_mul (g h : Γ) : matO (g * h) = matO g * matO h := rfl

theorem matO_one : matO 1 = 1 := rfl

theorem matO_injective : Function.Injective matO := fun _ _ e => Subtype.ext (Subtype.ext e)

theorem dotProduct_matO (g : Γ) (x y : Fin 3 → ℝ) :
    (matO g *ᵥ x) ⬝ᵥ (matO g *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, matO, transpose_mul_self_O,
    one_mulVec]

theorem exists_imgO (g : Γ) (i : Fin 12) : ∃ j, matO g *ᵥ pt i = pt j := by
  have : matO g *ᵥ pt i ∈ icosa := by
    rw [← g.property]; exact Set.mem_image_of_mem _ (Set.mem_range_self i)
  obtain ⟨j, hj⟩ := this
  exact ⟨j, hj.symm⟩

/-- The permutation of the vertices induced by `g ∈ Γ`. -/
noncomputable def imgO (g : Γ) (i : Fin 12) : Fin 12 := (exists_imgO g i).choose

theorem imgO_spec (g : Γ) (i : Fin 12) : matO g *ᵥ pt i = pt (imgO g i) :=
  (exists_imgO g i).choose_spec

theorem imgO_eq_iff (g : Γ) (i j : Fin 12) : matO g *ᵥ pt i = pt j ↔ imgO g i = j := by
  rw [imgO_spec]; exact pt_injective.eq_iff

theorem imgO_mul (g h : Γ) (i : Fin 12) : imgO (g * h) i = imgO g (imgO h i) := by
  rw [← imgO_eq_iff, matO_mul, ← mulVec_mulVec, imgO_spec, imgO_spec]

theorem imgO_one (i : Fin 12) : imgO 1 i = i := by
  rw [← imgO_eq_iff, matO_one, one_mulVec]

theorem dot_imgO (g : Γ) (i j : Fin 12) :
    dot (vert (imgO g i)) (vert (imgO g j)) = dot (vert i) (vert j) := by
  apply ι_injective
  rw [← dot_pt, ← dot_pt, ← imgO_spec, ← imgO_spec, dotProduct_matO]

theorem edge_imgO (g : Γ) {i j : Fin 12} : Edge (imgO g i) (imgO g j) ↔ Edge i j := by
  rw [edge_iff_dot, edge_iff_dot, dot_imgO]

/-- An element of `Γ` is determined by the images of `u, x₀, x₁` (page 8). -/
theorem eqO_of_img {g h : Γ} (h0 : imgO g 0 = imgO h 0) (h2 : imgO g 2 = imgO h 2)
    (h4 : imgO g 4 = imgO h 4) : g = h := by
  apply matO_injective
  have hu : IsUnit (cols (pt 0) (pt 2) (pt 4)) := by
    rw [isUnit_iff_isUnit_det, det_cols_pt]
    exact ι_d0_ne_zero.isUnit
  apply hu.mul_left_injective
  change matO g * _ = matO h * _
  rw [mul_cols, mul_cols, imgO_spec, imgO_spec, imgO_spec, imgO_spec, imgO_spec, imgO_spec,
    h0, h2, h4]

theorem mem_Γ_of {A : orthogonalGroup (Fin 3) ℝ} (h : ∀ i, ∃ j, A.val *ᵥ pt i = pt j) :
    A ∈ Γ := by
  change (fun x => A.val *ᵥ x) '' icosa = icosa
  have hsub : (fun x => A.val *ᵥ x) '' icosa ⊆ icosa := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := h i
    exact ⟨j, hj.symm⟩
  have hinj : Function.Injective (fun x => A.val *ᵥ x) := by
    intro x y hxy
    have := congrArg (fun z => A.valᵀ *ᵥ z) hxy
    simpa [mulVec_mulVec, transpose_mul_self_O] using this
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_range pt)
  rw [Set.ncard_image_of_injective _ hinj]

/-! ### `Γ′ = Γ ∩ SO(3)` and `Γ ≃ μ₂ × Γ′` (page 7) -/

/-- The inclusion `Γ′ ⊆ Γ`. -/
def incl : Γ' →* Γ where
  toFun g := ⟨⟨mat g, (mem_specialOrthogonalGroup_iff.1 g.val.property).1⟩, g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem matO_incl (g : Γ') : matO (incl g) = mat g := rfl

/-- The sign `ε ∈ ℤˣ = μ₂` as a real number. -/
def sgn (ε : ℤˣ) : ℝ := ((ε : ℤ) : ℝ)

theorem sgn_cases (ε : ℤˣ) : (ε = 1 ∧ sgn ε = 1) ∨ (ε = -1 ∧ sgn ε = -1) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl ⟨rfl, by simp [sgn]⟩
  · exact Or.inr ⟨rfl, by simp [sgn]⟩

theorem sgn_mul_self (ε : ℤˣ) : sgn ε * sgn ε = 1 := by
  rcases sgn_cases ε with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num

theorem sgn_mul (ε ε' : ℤˣ) : sgn (ε * ε') = sgn ε * sgn ε' := by
  simp [sgn]

/-- `±1` preserves the vertices: `vert_neg`. -/
theorem smul_pt (ε : ℤˣ) (i : Fin 12) : ∃ j, sgn ε • pt i = pt j := by
  rcases sgn_cases ε with ⟨-, h⟩ | ⟨-, h⟩
  · exact ⟨i, by rw [h, one_smul]⟩
  · obtain ⟨j, hj, -⟩ := vert_neg i
    refine ⟨j, ?_⟩
    rw [h, neg_one_smul]
    ext k
    simp [pt, hj]

theorem smul_mem_O {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ * M = 1) (ε : ℤˣ) :
    sgn ε • M ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_iff', transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hM, smul_smul,
    sgn_mul_self, one_smul]

theorem smul_mulVec_pt {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : ∀ i, ∃ j, M *ᵥ pt i = pt j)
    (ε : ℤˣ) (i : Fin 12) : ∃ j, (sgn ε • M) *ᵥ pt i = pt j := by
  obtain ⟨j, hj⟩ := hM i
  rw [smul_mulVec, hj]
  exact smul_pt ε j

theorem transpose_mul_mat (g : Γ') : (mat g)ᵀ * mat g = 1 := transpose_mul_self g.val

/-- `(ε, g) ↦ ε g`, `μ₂ × Γ′ → Γ`. -/
noncomputable def toΓ : ℤˣ × Γ' →* Γ where
  toFun p := ⟨⟨sgn p.1 • mat p.2, smul_mem_O (transpose_mul_mat p.2) p.1⟩,
    mem_Γ_of (smul_mulVec_pt (fun i => ⟨img p.2 i, img_spec p.2 i⟩) p.1)⟩
  map_one' := matO_injective (by
    change sgn 1 • mat 1 = matO 1
    rw [mat_one, matO_one]
    simp [sgn])
  map_mul' p q := matO_injective (by
    change sgn (p.1 * q.1) • mat (p.2 * q.2) = (sgn p.1 • mat p.2) * (sgn q.1 • mat q.2)
    rw [sgn_mul, mat_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul])

theorem matO_toΓ (ε : ℤˣ) (g : Γ') : matO (toΓ (ε, g)) = sgn ε • mat g := rfl

theorem det_matO_toΓ (ε : ℤˣ) (g : Γ') : (matO (toΓ (ε, g))).det = sgn ε := by
  rw [matO_toΓ, det_smul, Fintype.card_fin, mat, det_val]
  linear_combination sgn ε * sgn_mul_self ε

theorem toΓ_injective : Function.Injective toΓ := by
  rw [injective_iff_map_eq_one]
  rintro ⟨ε, g⟩ h
  have hd := det_matO_toΓ ε g
  rw [h, matO_one, det_one] at hd
  rcases sgn_cases ε with ⟨rfl, -⟩ | ⟨-, h'⟩
  · have hm := congrArg matO h
    rw [matO_toΓ, matO_one] at hm
    simp only [sgn, Units.val_one, Int.cast_one, one_smul] at hm
    rw [Prod.mk_eq_one]
    exact ⟨rfl, mat_injective (hm.trans mat_one.symm)⟩
  · rw [h'] at hd
    norm_num at hd

theorem det_matO_sq (A : Γ) : (matO A).det * (matO A).det = 1 := by
  have h := congrArg det (transpose_mul_self_O A.val)
  rw [det_mul, det_transpose, det_one] at h
  exact h

theorem toΓ_surjective : Function.Surjective toΓ := by
  intro A
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (matO A).det = sgn ε := by
    rcases mul_self_eq_one_iff.1 (det_matO_sq A) with h | h
    · exact ⟨1, by simp [h, sgn]⟩
    · exact ⟨-1, by simp [h, sgn]⟩
  have hO : sgn ε • matO A ∈ orthogonalGroup (Fin 3) ℝ :=
    smul_mem_O (transpose_mul_self_O A.val) ε
  have hdet : (sgn ε • matO A).det = 1 := by
    rw [det_smul, Fintype.card_fin, hε]
    linear_combination (sgn ε * sgn ε + 1) * sgn_mul_self ε
  let B : specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨sgn ε • matO A, mem_specialOrthogonalGroup_iff.2 ⟨hO, hdet⟩⟩
  have hB : B ∈ Γ' := mem_Γ'_of
    (smul_mulVec_pt (fun i => ⟨imgO A i, imgO_spec A i⟩) ε)
  refine ⟨(ε, ⟨B, hB⟩), matO_injective ?_⟩
  change sgn ε • (sgn ε • matO A) = matO A
  rw [smul_smul, sgn_mul_self, one_smul]

/-- Page 7: `Γ ≃ μ₂ × Γ′`, `μ₂ = ℤˣ` acting by the homotheties `±1`. -/
@[montpellier "161-6, 7"]
noncomputable def prodEquiv : ℤˣ × Γ' ≃* Γ :=
  MulEquiv.ofBijective toΓ ⟨toΓ_injective, toΓ_surjective⟩

/-- The isomorphism `μ₂ × Γ′ ≃ Γ` is `(ε, g) ↦ ε g`: the factor `−1` is the antipody. -/
@[montpellier "161-6, 7"]
theorem matO_prodEquiv (ε : ℤˣ) (g : Γ') :
    matO (prodEquiv (ε, g)) = ((ε : ℤ) : ℝ) • mat g := rfl

/-- Page 7: `−1 ∈ Γ`, and it is not a rotation. -/
@[montpellier "161-6, 7"]
theorem neg_one_mem : ∃ A : Γ, matO A = -1 ∧ (matO A).det = -1 := by
  refine ⟨prodEquiv (-1, 1), ?_, ?_⟩
  · rw [matO_prodEquiv, mat_one]; simp
  · rw [show prodEquiv (-1, 1) = toΓ (-1, 1) from rfl, det_matO_toΓ]
    simp [sgn]

/-- Page 7: `Γ′ = Γ ∩ SO(E)`. -/
@[montpellier "161-6, 7"]
theorem mem_range_incl_iff (A : Γ) : A ∈ incl.range ↔ (matO A).det = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact det_val g.val
  · intro h
    obtain ⟨⟨ε, g⟩, rfl⟩ := toΓ_surjective A
    rw [det_matO_toΓ] at h
    rcases sgn_cases ε with ⟨rfl, -⟩ | ⟨-, h'⟩
    · refine ⟨g, matO_injective ?_⟩
      rw [matO_incl, matO_toΓ]
      simp [sgn]
    · rw [h'] at h
      norm_num at h

/-- Page 8: `|Γ| = 120`. -/
@[montpellier "161-6, 8"]
theorem card_Γ : Nat.card Γ = 120 := by
  rw [← Nat.card_congr prodEquiv.toEquiv, Nat.card_prod, card_Γ', Nat.card_eq_fintype_card,
    Fintype.card_units_int]

/-- Page 7: `Γ′` has index `2` in `Γ`. -/
@[montpellier "161-6, 7"]
theorem index_range_incl : incl.range.index = 2 := by
  have h1 := incl.range.index_mul_card
  have h2 : Nat.card incl.range = 60 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective (f := incl) fun _ _ e =>
      mat_injective (congrArg matO e)).toEquiv, card_Γ']
  rw [h2, card_Γ] at h1
  omega

/-! ### Simple transitivity on the ordered faces (pages 7 and 8) -/

/-- The ordered faces: ordered triples of vertices pairwise joined by an edge. -/
abbrev OrderedFace : Type :=
  {t : Fin 12 × Fin 12 × Fin 12 // Edge t.1 t.2.1 ∧ Edge t.1 t.2.2 ∧ Edge t.2.1 t.2.2}

/-- Page 8: `6 × 20 = 120` ordered triples forming a face. -/
@[montpellier "161-6, 8"]
theorem card_orderedFace : Nat.card OrderedFace = 120 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

theorem edge_base : Edge 0 2 ∧ Edge 0 4 ∧ Edge 2 4 := by decide +kernel

/-- The image of the base face `(u, x₀, x₁)`. -/
noncomputable def faceOf (g : Γ) : OrderedFace :=
  ⟨(imgO g 0, imgO g 2, imgO g 4), (edge_imgO g).2 edge_base.1, (edge_imgO g).2 edge_base.2.1,
    (edge_imgO g).2 edge_base.2.2⟩

theorem faceOf_injective : Function.Injective faceOf := by
  intro g h e
  have e' := congrArg Subtype.val e
  simp only [faceOf, Prod.mk.injEq] at e'
  exact eqO_of_img e'.1 e'.2.1 e'.2.2

theorem faceOf_bijective : Function.Bijective faceOf :=
  faceOf_injective.bijective_of_nat_card_le (card_orderedFace.trans card_Γ.symm).le

/-- Page 7: `Γ` acts simply transitively on the ordered triples `(x, y, z)` forming a face. -/
@[montpellier "161-6, 7"]
theorem existsUnique_orderedFace {a b c a' b' c' : Fin 12}
    (h : Edge a b ∧ Edge a c ∧ Edge b c) (h' : Edge a' b' ∧ Edge a' c' ∧ Edge b' c') :
    ∃! g : Γ, matO g *ᵥ pt a' = pt a ∧ matO g *ᵥ pt b' = pt b ∧ matO g *ᵥ pt c' = pt c := by
  obtain ⟨g, hg⟩ := faceOf_bijective.2 ⟨(a, b, c), h⟩
  obtain ⟨g', hg'⟩ := faceOf_bijective.2 ⟨(a', b', c'), h'⟩
  have e := congrArg Subtype.val hg
  have e' := congrArg Subtype.val hg'
  simp only [faceOf, Prod.mk.injEq] at e e'
  simp only [imgO_eq_iff]
  refine ⟨g * g'⁻¹, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← e'.1, imgO_mul, ← imgO_mul g'⁻¹ g', inv_mul_cancel, imgO_one, e.1]
  · rw [← e'.2.1, imgO_mul, ← imgO_mul g'⁻¹ g', inv_mul_cancel, imgO_one, e.2.1]
  · rw [← e'.2.2, imgO_mul, ← imgO_mul g'⁻¹ g', inv_mul_cancel, imgO_one, e.2.2]
  · rintro k ⟨hk1, hk2, hk3⟩
    have : k * g' = g := faceOf_injective (Subtype.ext (by
      simp only [faceOf, imgO_mul, e'.1, e'.2.1, e'.2.2, hk1, hk2, hk3, e.1, e.2.1, e.2.2]))
    rw [← this, mul_inv_cancel_right]

/-! ## Page 18: the fifteen axes, `α` and the stabilisers of order `12` -/

/-- The axis of the edge `{i, j}` (meaningful for `Edge i j` only): the index of the line
through its midpoint. -/
def axisOf (i j : Fin 12) : Fin 15 :=
  ![![0, 0, 0, 0, 1, 2, 0, 3, 0, 4, 0, 0], ![0, 0, 5, 0, 0, 0, 3, 0, 0, 6, 7, 8],
    ![0, 5, 0, 0, 9, 0, 0, 0, 0, 10, 0, 11], ![0, 0, 0, 0, 12, 0, 4, 6, 10, 0, 0, 13],
    ![1, 0, 9, 12, 0, 0, 0, 7, 0, 0, 0, 14], ![2, 0, 0, 0, 0, 0, 0, 8, 11, 13, 14, 0],
    ![0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 1, 2], ![3, 0, 0, 6, 7, 8, 0, 0, 5, 0, 0, 0],
    ![0, 0, 0, 10, 0, 11, 0, 5, 0, 0, 9, 0], ![4, 6, 10, 0, 0, 13, 0, 0, 0, 0, 12, 0],
    ![0, 7, 0, 0, 0, 14, 1, 0, 9, 12, 0, 0], ![0, 8, 11, 13, 14, 0, 2, 0, 0, 0, 0, 0]] i j

/-- A representative edge of each axis. -/
def axisRep : Fin 15 → Fin 12 × Fin 12 :=
  ![(0, 2), (0, 4), (0, 5), (0, 7), (0, 9), (1, 2), (1, 9), (1, 10), (1, 11), (2, 4), (2, 9),
    (2, 11), (3, 4), (3, 11), (4, 11)]

/-- The frame (element of `J`) of each axis. -/
def axFrame : Fin 15 → Fin 5 := ![0, 1, 2, 3, 4, 1, 2, 4, 0, 2, 3, 4, 0, 1, 3]

/-- The table of `α`. -/
def alphaFun : Fin 15 → Fin 15 := ![8, 13, 9, 10, 7, 1, 2, 11, 12, 6, 14, 4, 0, 5, 3]

theorem alphaFun_three : ∀ D, alphaFun (alphaFun (alphaFun D)) = D := by decide +kernel

/-- The automorphism `α` of the set of the fifteen axes. -/
def alpha : Perm (Fin 15) :=
  ⟨alphaFun, alphaFun ∘ alphaFun, alphaFun_three, alphaFun_three⟩

theorem alpha_apply (D : Fin 15) : alpha D = alphaFun D := rfl

/-- The axes through the midpoints of the edges `{i, j}` and `{k, l}` are equal: `B² = Q Q′`
(equality in Cauchy–Schwarz) for `B` the scalar product of the doubled midpoints. -/
def SameAxis (i j k l : Fin 12) : Prop :=
  dot (vert i + vert j) (vert k + vert l) * dot (vert i + vert j) (vert k + vert l) =
    dot (vert i + vert j) (vert i + vert j) * dot (vert k + vert l) (vert k + vert l)

instance (i j k l : Fin 12) : Decidable (SameAxis i j k l) :=
  inferInstanceAs (Decidable (_ = _))

/-- The axis through the midpoint of `{k, l}` is parallel to the edge `{i, j}`. -/
def Par (i j k l : Fin 12) : Prop :=
  dot (vert i - vert j) (vert k + vert l) * dot (vert i - vert j) (vert k + vert l) =
    dot (vert i - vert j) (vert i - vert j) * dot (vert k + vert l) (vert k + vert l)

instance (i j k l : Fin 12) : Decidable (Par i j k l) :=
  inferInstanceAs (Decidable (_ = _))

theorem axisRep_spec : ∀ D, Edge (axisRep D).1 (axisRep D).2 ∧
    axisOf (axisRep D).1 (axisRep D).2 = D := by decide +kernel

/-- Two edges have the same axis iff their midpoints are on one line through the centre. -/
theorem axisOf_iff : ∀ i j k l, Edge i j → Edge k l →
    (axisOf i j = axisOf k l ↔ SameAxis i j k l) := by
  decide +kernel

/-- Each axis carries exactly two edges, a pair of opposite edges. -/
theorem card_axis : ∀ D : Fin 15, (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
    p.1 < p.2 ∧ Edge p.1 p.2 ∧ axisOf p.1 p.2 = D).card = 2 := by
  decide +kernel

/-- `α` sends the axis of an edge to the axis parallel to that edge. -/
theorem alpha_iff : ∀ i j k l, Edge i j → Edge k l →
    (axisOf k l = alphaFun (axisOf i j) ↔ Par i j k l) := by
  decide +kernel

/-- `D` and `α D` are orthogonal. -/
theorem alpha_orth : ∀ D, dot (vert (axisRep D).1 + vert (axisRep D).2)
    (vert (axisRep (alphaFun D)).1 + vert (axisRep (alphaFun D)).2) = 0 := by
  decide +kernel

/-- The frames of `Folder161_6Group.lean` are those of the axes. -/
theorem frame_eq_axFrame : ∀ i j, Edge i j → frame i j = axFrame (axisOf i j) := by
  decide +kernel

theorem axFrame_iff' : ∀ D D', axFrame D' = axFrame D ↔
    D' = D ∨ D' = alphaFun D ∨ D' = alphaFun (alphaFun D) := by
  decide +kernel

/-- Page 18: the classes of `α` are the five elements of `J = I/α`. -/
@[montpellier "161-6, 18"]
theorem axFrame_iff (D D' : Fin 15) :
    axFrame D' = axFrame D ↔ D' = D ∨ D' = alpha D ∨ D' = alpha (alpha D) :=
  axFrame_iff' D D'

/-- Page 18: `α` has order `3` (`α³ P = P`, `α P ≠ P`). -/
@[montpellier "161-6, 18"]
theorem orderOf_alpha : orderOf alpha = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine orderOf_eq_prime (Perm.ext fun D => ?_) fun h => ?_
  · rw [pow_succ, pow_two, Perm.mul_apply, Perm.mul_apply, Perm.one_apply]
    exact alphaFun_three D
  · have := congrArg (fun σ : Perm (Fin 15) => σ 0) h
    simp only [Perm.one_apply, alpha_apply] at this
    exact absurd this (by decide)

theorem dot_sub_add (x y z w : Fin 3 → ℤ√5) :
    dot (x - y) (z + w) = dot x z + dot x w - dot y z - dot y w := by
  simp only [dot, Pi.add_apply, Pi.sub_apply]; ring

theorem dot_sub_sub (x y : Fin 3 → ℤ√5) :
    dot (x - y) (x - y) = dot x x - dot x y - dot y x + dot y y := by
  simp only [dot, Pi.sub_apply]; ring

theorem sameAxis_img (g : Γ') (i j k l : Fin 12) :
    SameAxis (img g i) (img g j) (img g k) (img g l) ↔ SameAxis i j k l := by
  simp only [SameAxis, dot_add_add, dot_img]

theorem par_img (g : Γ') (i j k l : Fin 12) :
    Par (img g i) (img g j) (img g k) (img g l) ↔ Par i j k l := by
  simp only [Par, dot_sub_add, dot_sub_sub, dot_add_add, dot_img]

/-- The action of `g ∈ Γ′` on the fifteen axes. -/
noncomputable def axAct (g : Γ') (D : Fin 15) : Fin 15 :=
  axisOf (img g (axisRep D).1) (img g (axisRep D).2)

theorem axisOf_img (g : Γ') {i j : Fin 12} (hij : Edge i j) :
    axisOf (img g i) (img g j) = axAct g (axisOf i j) := by
  obtain ⟨h0, h1⟩ := axisRep_spec (axisOf i j)
  have hrel : SameAxis i j (axisRep (axisOf i j)).1 (axisRep (axisOf i j)).2 :=
    (axisOf_iff _ _ _ _ hij h0).1 h1.symm
  rw [← sameAxis_img g] at hrel
  exact (axisOf_iff _ _ _ _ ((edge_img g).2 hij) ((edge_img g).2 h0)).2 hrel

theorem axAct_mul (g h : Γ') (D : Fin 15) : axAct (g * h) D = axAct g (axAct h D) := by
  rw [axAct, img_mul, img_mul, axisOf_img g ((edge_img h).2 (axisRep_spec D).1)]
  rfl

theorem axAct_one (D : Fin 15) : axAct 1 D = D := by
  rw [axAct, img_one, img_one]; exact (axisRep_spec D).2

/-- The action of `Γ′` on the fifteen axes, as a morphism `Γ′ → 𝔖₁₅`. -/
noncomputable def axisAct : Γ' →* Perm (Fin 15) where
  toFun g := ⟨axAct g, axAct g⁻¹, fun c => by rw [← axAct_mul, inv_mul_cancel, axAct_one],
    fun c => by rw [← axAct_mul, mul_inv_cancel, axAct_one]⟩
  map_one' := Perm.ext axAct_one
  map_mul' g h := Perm.ext (axAct_mul g h)

theorem axisAct_apply (g : Γ') (D : Fin 15) : axisAct g D = axAct g D := rfl

/-- Page 18: `α` commutes with `G = Γ′`. -/
@[montpellier "161-6, 18"]
theorem alpha_commute (g : Γ') : axisAct g * alpha = alpha * axisAct g := by
  refine Perm.ext fun D => ?_
  rw [Perm.mul_apply, Perm.mul_apply, axisAct_apply, axisAct_apply, alpha_apply, alpha_apply]
  obtain ⟨h0, h1⟩ := axisRep_spec D
  obtain ⟨h2, h3⟩ := axisRep_spec (alphaFun D)
  have hp : Par (axisRep D).1 (axisRep D).2 (axisRep (alphaFun D)).1 (axisRep (alphaFun D)).2 :=
    (alpha_iff _ _ _ _ h0 h2).1 (by rw [h1, h3])
  rw [← par_img g] at hp
  have := (alpha_iff _ _ _ _ ((edge_img g).2 h0) ((edge_img g).2 h2)).2 hp
  rw [axisOf_img g h2, axisOf_img g h0, h1, h3] at this
  exact this

/-- Page 18: `Γ′` acts transitively on the fifteen axes. -/
@[montpellier "161-6, 18"]
theorem exists_axisAct (D D' : Fin 15) : ∃ g : Γ', axisAct g D = D' := by
  obtain ⟨h0, h1⟩ := axisRep_spec D
  obtain ⟨h2, h3⟩ := axisRep_spec D'
  obtain ⟨g, hg, -⟩ := existsUnique_orientedEdge h2 h0
  rw [img_eq_iff, img_eq_iff] at hg
  refine ⟨g, ?_⟩
  rw [axisAct_apply, axAct, hg.1, hg.2, h3]

/-- The action on the axes lifts the action on the frames. -/
theorem axFrame_axisAct (g : Γ') (D : Fin 15) :
    axFrame (axisAct g D) = frameAct g (axFrame D) := by
  obtain ⟨h0, h1⟩ := axisRep_spec D
  have hi := (edge_img g).2 h0
  rw [axisAct_apply, axAct, ← frame_eq_axFrame _ _ hi, frameAct_apply, frame_img g h0,
    frame_eq_axFrame _ _ h0, h1]

/-- Page 18: `Γ′` acts transitively on the five elements of `J`. -/
@[montpellier "161-6, 18"]
theorem exists_frameAct (c d : Fin 5) : ∃ g : Γ', frameAct g c = d := by
  obtain ⟨h0, h1⟩ := frame_nb c
  obtain ⟨h2, h3⟩ := frame_nb d
  obtain ⟨g, hg, -⟩ := existsUnique_orientedEdge h2 h0
  rw [img_eq_iff, img_eq_iff] at hg
  refine ⟨g, ?_⟩
  rw [frameAct_apply, ← h1, ← frame_img g h0, hg.1, hg.2, h3]

/-- The stabiliser in `Γ′` of an element `c` of `J`. -/
noncomputable def stabJ (c : Fin 5) : Subgroup Γ' :=
  (MulAction.stabilizer (Perm (Fin 5)) c).comap frameAct

/-- Page 18: the stabiliser of an element of `J` has order `12`. -/
@[montpellier "161-6, 18"]
theorem card_stabJ (c : Fin 5) : Nat.card (stabJ c) = 12 := by
  let : MulAction Γ' (Fin 5) := MulAction.compHom (Fin 5) frameAct
  have hs : stabJ c = MulAction.stabilizer Γ' c := Subgroup.ext fun _ => Iff.rfl
  have ho : MulAction.orbit Γ' c = Set.univ :=
    Set.eq_univ_of_forall fun d => exists_frameAct c d
  have hi := MulAction.index_stabilizer Γ' c
  rw [ho, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, ← hs] at hi
  have h := (stabJ c).index_mul_card
  rw [hi, card_Γ'] at h
  omega

end Grothendieck.Folder161_6
