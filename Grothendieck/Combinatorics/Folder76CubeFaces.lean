/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.KalaiD5.Examples.Cube
public import LeanPool.KalaiD5.Geometry.AffineTransport
public import Mathlib
import Grothendieck.Attr

/-!
# Folder 76, pages 49–53 and 61–62: the faces of the `n`-cube

The Proposition of page 49 identifies the nonempty faces of the cube `C(𝔹, σ)` with the partial
sections of `𝔹` over `I = 𝔹/σ`, reversing the order. Pages 52 and 53 of folder 76 take for the
standard cube `C_n` the combinatorial model
`𝔹 = [1, n] × {±1}`: a face of the cube is a « section partielle » of `𝔹` over `I = [1, n]`
(over each `i`, no point, or one of the two points `(i, ±1)`), the symmetry `σ = -id` acts on
them by `I' ↦ σ I'`, and every face other than `C` is disjoint from its image under `σ`. Page 53
then counts the faces of dimension `d`,
`c_d = C(n, d) 2^{n-d}`, and checks the Euler–Poincaré formula `∑ (-1)^d c_d = 1`.

The faces here are the geometric faces of lean-pool's KalaiD5 library (lean-pool #1495): convex
extreme subsets (`KalaiD5.IsFaceOf`), with their rank (`KalaiD5.Face.rank`, the affine dimension
plus one) and the count of nonempty faces (`KalaiD5.faceCount`). The cube is
`[-1, 1]ⁿ ⊆ Fin n → ℝ`, and a partial section is a map `Fin n → Option Bool` (`none`: no point
over `i`; `some true`, `some false`: the point `+1`, `-1`).

## Main results

* `isFaceOf_cube_iff`: a nonempty subset of the cube is a face if and only if it is the set
  `faceSet s` of a partial section `s` (the coordinates where `s` is defined fixed to `±1`), and
  `faceEquiv`: this is a bijection between the partial sections and the nonempty faces.
* `faceCount_cube`: the cube has `3ⁿ` nonempty faces.
* `rank_eq`: the face of `s` has dimension the number of `i` over which `s` has no point.
* `faceCountDim_eq`: `c_d = C(n, d) 2^{n-d}`, and `sum_neg_one_pow_mul_faceCountDim`: the
  Euler–Poincaré formula `∑_{d=0}^{n} (-1)^d c_d = 1`.
* `faceSet_subset_faceSet_iff`: the bijection reverses the order (page 49): the face of `t` lies
  in the face of `s` iff `t` extends `s`. Here faces are closed; the page's `F(I')` is the open
  face, whose closure is `faceSet`.
* `faceSet_facetSection_injective`, `card_facetSection`, `exists_facetSection`: the elements of
  `𝔹` are the facets (margin of page 49), and `disjoint_faceSet_facetSection_iff`: `σ F` is the
  unique facet not meeting the facet `F`.
* `faceEmbed_injective_and_image`: the faces of a cube are cubes (the Corollary of page 50).
* `neg_mem_faceSet_iff`: `σ = -id` maps the face of `s` to the face of `σ s` (the two points over
  each `i` exchanged), and `neg_notMem_of_ne_cube`: a face other than the cube does not meet its
  image under `σ`.
* `injOn_span_singleton`: for a face `F̄ ≠ C`, `F̄ → P(E)` is injective (page 61, NB).
* `image_span_singleton_subset_iff`: `p(F̄) ⊂ p(F̄')` iff `F̄ ⊂ F̄'` or `F̄ ⊂ σ F̄'`, the corrected
  form of page 62 (as written, without `σ F̄'`, it fails: `Folder76Projective.page62`).

## Not formalised

The count of flags `2ⁿ n!` of page 51 (the number of faces of dimension `d + 1` containing a face
of dimension `d` is `n - d`) and the remark of page 53 that the Euler–Poincaré formula holds for
every convex polytope of dimension `n`.

## References

* A. Grothendieck, folder 76, pp. 49–53, 61–62; modernised reading `transcripts/76/76.modern.tex`
* J. A. De Loera et al., KalaiD5 (lean-pool, `LeanPool/KalaiD5/Geometry/Face.lean`,
  `Geometry/FaceProd.lean`, `Geometry/AffineTransport.lean`, `Examples/Cube.lean`)
-/

@[expose] public section

namespace Grothendieck.Folder76CubeFaces

open Set KalaiD5

/-- The standard `n`-cube `[-1, 1]ⁿ`. -/
def cube (n : ℕ) : Set (Fin n → ℝ) :=
  univ.pi fun _ ↦ Icc (-1) 1

/-- A partial section of `𝔹 = [1, n] × {±1}` over `[1, n]`: over each `i`, no point (`none`) or
one of the two points `(i, +1)` (`some true`) and `(i, -1)` (`some false`). -/
abbrev PartialSection (n : ℕ) : Type :=
  Fin n → Option Bool

/-- The face of the segment `[-1, 1]` that an option picks: the segment or one of its ends. -/
def side : Option Bool → Set ℝ
  | none => Icc (-1) 1
  | some true => {1}
  | some false => {-1}

/-- A point of `side o`: the middle `0` of the segment, or the end. -/
def centre : Option Bool → ℝ
  | none => 0
  | some true => 1
  | some false => -1

theorem centre_mem_side (o : Option Bool) : centre o ∈ side o := by
  rcases o with _ | ⟨_ | _⟩ <;> norm_num [centre, side]

theorem eq_centre_of_mem_side {b : Bool} {x : ℝ} (hx : x ∈ side (some b)) :
    x = centre (some b) := by
  rcases b with _ | _ <;> exact hx

/-- `side o` is a face of the segment `[-1, 1]`. -/
theorem isFaceOf_side (o : Option Bool) : IsFaceOf (side o) (Icc (-1) 1) := by
  refine (isFaceOf_Icc_iff (by norm_num) ⟨_, centre_mem_side o⟩).2 ?_
  rcases o with _ | ⟨_ | _⟩
  · exact .inr (.inr rfl)
  · exact .inl rfl
  · exact .inr (.inl rfl)

/-- Every nonempty face of the segment `[-1, 1]` is some `side o`. -/
theorem exists_side_eq {A : Set ℝ} (hA : IsFaceOf A (Icc (-1) 1)) (hne : A.Nonempty) :
    ∃ o, side o = A := by
  rcases (isFaceOf_Icc_iff (by norm_num) hne).1 hA with rfl | rfl | rfl
  · exact ⟨some false, rfl⟩
  · exact ⟨some true, rfl⟩
  · exact ⟨none, rfl⟩

theorem side_injective : Function.Injective side := by
  intro o o' h
  have h1 : (1 : ℝ) ∈ side o ↔ (1 : ℝ) ∈ side o' := by rw [h]
  have h2 : (-1 : ℝ) ∈ side o ↔ (-1 : ℝ) ∈ side o' := by rw [h]
  rcases o with _ | ⟨_ | _⟩ <;> rcases o' with _ | ⟨_ | _⟩ <;>
    first | rfl | (exfalso; revert h1 h2; norm_num [side])

variable {n : ℕ}

/-- The face of the cube of a partial section `s`: over the `i` where `s` has a point, the
coordinate is fixed to that point `±1`; elsewhere it ranges over `[-1, 1]`. -/
def faceSet (s : PartialSection n) : Set (Fin n → ℝ) :=
  univ.pi fun i ↦ side (s i)

theorem faceSet_nonempty (s : PartialSection n) : (faceSet s).Nonempty :=
  ⟨fun i ↦ centre (s i), fun _ _ ↦ centre_mem_side _⟩

theorem faceSet_injective : Function.Injective (faceSet (n := n)) := by
  intro s t h
  funext i
  apply side_injective
  have hs := eval_image_univ_pi (i := i) (faceSet_nonempty s)
  have ht := eval_image_univ_pi (i := i) (faceSet_nonempty t)
  exact hs.symm.trans ((congrArg (fun S ↦ (fun f : Fin n → ℝ ↦ f i) '' S) h).trans ht)

/-- A product of faces of segments is a face of the product of the segments. -/
theorem isFaceOf_pi {ι : Type*} {P F : ι → Set ℝ} (h : ∀ i, IsFaceOf (F i) (P i)) :
    IsFaceOf (univ.pi F) (univ.pi P) := by
  refine ⟨convex_pi fun i _ ↦ (h i).convex, pi_mono fun i _ ↦ (h i).isExtreme.subset, ?_⟩
  rintro x hx y hy _ hz ⟨a, b, ha, hb, hab, rfl⟩ i -
  refine (h i).isExtreme.left_mem_of_mem_openSegment (hx i trivial) (hy i trivial)
    (hz i trivial) ⟨a, b, ha, hb, hab, ?_⟩
  simp

theorem isFaceOf_faceSet (s : PartialSection n) : IsFaceOf (faceSet s) (cube n) :=
  isFaceOf_pi fun i ↦ isFaceOf_side (s i)

/-- `x ↦ (x 0, (x 1, …, x n))`, identifying `ℝⁿ⁺¹` with `ℝ × ℝⁿ`. -/
noncomputable def splitFirst (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵃ[ℝ] ℝ × (Fin n → ℝ) :=
  (Fin.consLinearEquiv ℝ fun _ ↦ ℝ).symm.toAffineEquiv

theorem splitFirst_image_pi (S : Fin (n + 1) → Set ℝ) :
    splitFirst n '' univ.pi S = S 0 ×ˢ univ.pi fun i ↦ S i.succ := by
  ext ⟨a, p⟩
  change (a, p) ∈ (splitFirst n).toEquiv '' _ ↔ _
  rw [Equiv.image_eq_preimage_symm]
  change (Fin.cons a p : Fin (n + 1) → ℝ) ∈ univ.pi S ↔ _
  simp only [mem_univ_pi, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_prod]

/-- Every nonempty face of the cube is the face of a partial section. -/
theorem exists_faceSet_eq : ∀ {n : ℕ} {F : Set (Fin n → ℝ)}, IsFaceOf F (cube n) →
    F.Nonempty → ∃ s : PartialSection n, faceSet s = F
  | 0, F, _, ⟨x, hx⟩ =>
    ⟨fun i ↦ i.elim0, Set.ext fun y ↦ ⟨fun _ ↦ Subsingleton.elim x y ▸ hx, fun _ i ↦ i.elim0⟩⟩
  | n + 1, F, hF, hne => by
    have hH : IsFaceOf (splitFirst n '' F) (Icc (-1) 1 ×ˢ cube n) := by
      have hc : splitFirst n '' cube (n + 1) = Icc (-1) 1 ×ˢ cube n := splitFirst_image_pi _
      rw [← hc]
      exact (isFaceOf_image_iff _).2 hF
    obtain ⟨o, ho⟩ := exists_side_eq hH.fst_image ((hne.image _).image _)
    obtain ⟨t, ht⟩ := exists_faceSet_eq hH.snd_image ((hne.image _).image _)
    have h1 : splitFirst n '' faceSet (Fin.cons o t : PartialSection (n + 1)) =
        side o ×ˢ faceSet t := by
      rw [faceSet, splitFirst_image_pi]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rfl
    refine ⟨Fin.cons o t, (splitFirst n).injective.image_injective ?_⟩
    rw [h1, ho, ht]
    exact hH.eq_prod.symm

/-- Page 49 (the Proposition): the nonempty faces of the cube are the faces of the partial
sections. -/
@[montpellier "76, 49"]
theorem isFaceOf_cube_iff {F : Set (Fin n → ℝ)} (hne : F.Nonempty) :
    IsFaceOf F (cube n) ↔ ∃ s : PartialSection n, faceSet s = F :=
  ⟨fun hF ↦ exists_faceSet_eq hF hne, fun ⟨s, hs⟩ ↦ hs ▸ isFaceOf_faceSet s⟩

/-- The bijection between the partial sections and the nonempty faces of the cube. -/
noncomputable def faceEquiv (n : ℕ) :
    PartialSection n ≃ {F : Face (cube n) // (F : Set (Fin n → ℝ)).Nonempty} :=
  Equiv.ofBijective (fun s ↦ ⟨⟨faceSet s, isFaceOf_faceSet s⟩, faceSet_nonempty s⟩)
    ⟨fun _ _ h ↦ faceSet_injective (congrArg
        (fun G : {G : Face (cube n) // (G : Set (Fin n → ℝ)).Nonempty} ↦
          (G.val : Set (Fin n → ℝ))) h),
      fun F ↦
        let ⟨s, hs⟩ := exists_faceSet_eq F.val.isFaceOf F.property
        ⟨s, Subtype.ext (SetLike.coe_injective hs)⟩⟩

theorem coe_faceEquiv (s : PartialSection n) :
    ((faceEquiv n s).val : Set (Fin n → ℝ)) = faceSet s :=
  rfl

/-- The `n`-cube has `3ⁿ` nonempty faces. -/
theorem faceCount_cube (n : ℕ) : faceCount (cube n) = 3 ^ n := by
  rw [faceCount, ← Nat.card_congr (faceEquiv n), Nat.card_eq_fintype_card]
  simp

theorem single_eq_smul (i : Fin n) (r : ℝ) :
    (Pi.single i r : Fin n → ℝ) = r • Pi.single i 1 := by
  ext j
  rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- The direction of the face of `s` is spanned by the coordinate vectors `eᵢ` of the `i` over
which `s` has no point. -/
theorem vectorSpan_faceSet (s : PartialSection n) :
    vectorSpan ℝ (faceSet s) =
      Submodule.span ℝ (range fun i : {i // s i = none} ↦ (Pi.single i.val 1 : Fin n → ℝ)) := by
  have hc : (fun i ↦ centre (s i)) ∈ faceSet s := fun i _ ↦ centre_mem_side _
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [vectorSpan_eq_span_vsub_set_right ℝ hc, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change x - (fun i ↦ centre (s i)) ∈ _
    rw [← Finset.univ_sum_single (x - fun i ↦ centre (s i))]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases hs : s i with _ | b
    · rw [single_eq_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hs⟩, rfl⟩)
    · have hxi : x i = centre (some b) := eq_centre_of_mem_side (hs ▸ hx i trivial)
      have h0 : (x - fun i ↦ centre (s i)) i = 0 := by
        rw [Pi.sub_apply, hxi, hs, sub_self]
      rw [h0, Pi.single_zero]
      exact zero_mem _
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    have hp : Pi.single i 1 + (fun i ↦ centre (s i)) ∈ faceSet s := by
      intro j _
      change _ ∈ side (s j)
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.add_apply, Pi.single_eq_same, hi]
        norm_num [centre, side]
      · rw [Pi.add_apply, Pi.single_eq_of_ne hj, zero_add]
        exact centre_mem_side _
    have := vsub_mem_vectorSpan ℝ hp hc
    rwa [vsub_eq_sub, add_sub_cancel_right] at this

open Finset in
/-- The rank of the face of `s` is one more than the number of `i` over which `s` has no point:
the face has dimension `#{i | s i = none}`. -/
theorem rank_eq (F : Face (cube n)) {s : PartialSection n}
    (hs : (F : Set (Fin n → ℝ)) = faceSet s) :
    F.rank = #{i | s i = none} + 1 := by
  rw [Face.rank_eq_finrank_vectorSpan_add_one F (hs ▸ faceSet_nonempty s), hs, vectorSpan_faceSet,
    finrank_span_eq_card (b := fun i : {i // s i = none} ↦ (Pi.single i.val 1 : Fin n → ℝ))
      ((Pi.linearIndependent_single_one (Fin n) ℝ).comp Subtype.val Subtype.val_injective),
    Fintype.card_subtype]

/-- `c_d`, the number of faces of dimension `d` of the `n`-cube (the faces of rank `d + 1`). -/
noncomputable def faceCountDim (n d : ℕ) : ℕ :=
  Nat.card {F : Face (cube n) // (F : Set (Fin n → ℝ)).Nonempty ∧ F.rank = d + 1}

open Finset in
/-- The number of partial sections with no point over exactly `d` indices. -/
theorem card_partialSection (n d : ℕ) :
    Fintype.card {s : PartialSection n // #{i | s i = none} = d} = n.choose d * 2 ^ (n - d) := by
  open Polynomial in
  have hX : (X + C 2 : ℕ[X]) = ∑ o : Option Bool, if o = none then X else 1 := by
    rw [Fintype.sum_option]
    norm_num
  have hprod (s : PartialSection n) :
      ∏ i, (if s i = none then (X : ℕ[X]) else 1) = X ^ #{i | s i = none} := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hpoly : ∑ s : PartialSection n, (X : ℕ[X]) ^ #{i | s i = none} = (X + C 2) ^ n := by
    rw [hX, ← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun s _ ↦ (hprod s).symm
  have h := congrArg (fun p : ℕ[X] ↦ p.coeff d) hpoly
  simp only [finsetSum_coeff, coeff_X_pow, coeff_X_add_C_pow, Finset.sum_boole,
    Nat.cast_id] at h
  rw [Fintype.card_subtype, mul_comm, ← h]
  simp only [eq_comm]

/-- Page 53: the `n`-cube has `c_d = C(n, d) 2^{n-d}` faces of dimension `d`. -/
@[montpellier "76, 53"]
theorem faceCountDim_eq (n d : ℕ) : faceCountDim n d = n.choose d * 2 ^ (n - d) := by
  rw [← card_partialSection, ← Nat.card_eq_fintype_card, faceCountDim]
  refine Nat.card_congr ((Equiv.subtypeEquiv (faceEquiv n) fun s ↦ ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _)).symm
  rw [rank_eq _ (coe_faceEquiv s)]
  omega

/-- Page 53: `∑_{d=0}^{n} (-1)^d C(n, d) 2^{n-d} = (2 - 1)ⁿ = 1`. -/
theorem sum_neg_one_pow_mul_choose (n : ℕ) :
    ∑ d ∈ Finset.range (n + 1), (-1 : ℤ) ^ d * (n.choose d * 2 ^ (n - d) : ℕ) = 1 := by
  have h := (add_pow (-1 : ℤ) 2 n).symm
  rw [show (-1 : ℤ) + 2 = 1 by norm_num, one_pow] at h
  refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans h
  push_cast
  ring

/-- Page 53, the Euler–Poincaré formula for the cube: `∑_{d=0}^{n} (-1)^d c_d = 1`. -/
@[montpellier "76, 53"]
theorem sum_neg_one_pow_mul_faceCountDim (n : ℕ) :
    ∑ d ∈ Finset.range (n + 1), (-1 : ℤ) ^ d * faceCountDim n d = 1 := by
  simp only [faceCountDim_eq]
  exact sum_neg_one_pow_mul_choose n

/-- `σ s`: the partial section with the two points over each `i` exchanged. -/
def flip (s : PartialSection n) : PartialSection n :=
  fun i ↦ (s i).map not

/-- Page 53: the symmetry `σ = -id` of the cube maps the face of `s` to the face of `σ s`. -/
@[montpellier "76, 53"]
theorem neg_mem_faceSet_iff {s : PartialSection n} {x : Fin n → ℝ} :
    -x ∈ faceSet s ↔ x ∈ faceSet (flip s) := by
  simp only [faceSet, mem_univ_pi, Pi.neg_apply, flip]
  refine forall_congr' fun i ↦ ?_
  rcases s i with _ | ⟨_ | _⟩
  · simp only [Option.map_none, side, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · simp only [Option.map_some, Bool.not_false, side, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  · simp only [Option.map_some, Bool.not_true, side, mem_singleton_iff]
    constructor <;> intro h <;> linarith

/-- Page 53: a face `F` of the cube other than the cube itself does not meet `σ F`. -/
@[montpellier "76, 53"]
theorem neg_notMem_of_ne_cube (F : Face (cube n)) (hF : (F : Set (Fin n → ℝ)) ≠ cube n)
    {x : Fin n → ℝ} (hx : x ∈ F) : -x ∉ F := by
  obtain ⟨s, hs⟩ := exists_faceSet_eq F.isFaceOf ⟨x, hx⟩
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ none := by
    by_contra h
    refine hF ?_
    have hs' : s = fun _ ↦ none := funext fun i ↦ not_not.1 fun hi ↦ h ⟨i, hi⟩
    change F.carrier = cube n
    rw [← hs, hs']
    rfl
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hi
  have hmem (y : Fin n → ℝ) (hy : y ∈ F) : y i = centre (some b) := by
    have hy' : y ∈ faceSet s := by
      rw [hs]
      exact hy
    have hyi : y i ∈ side (s i) := hy' i trivial
    rw [hb] at hyi
    exact eq_centre_of_mem_side hyi
  intro hnx
  have h1 := hmem x hx
  have h2 := hmem (-x) hnx
  rw [Pi.neg_apply] at h2
  rcases b with _ | _ <;> norm_num [centre] at h1 h2 <;> linarith

/-! ### Page 49: the order, the facets; page 50: faces are cubes; pages 61–62: `P(E)` -/

theorem side_subset_Icc (o : Option Bool) : side o ⊆ Icc (-1) 1 := by
  rcases o with _ | ⟨_ | _⟩
  · exact Subset.rfl
  · exact singleton_subset_iff.2 ⟨le_refl _, by norm_num⟩
  · exact singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩

theorem eq_some_of_centre_mem_side {o : Option Bool} {b : Bool}
    (h : centre o ∈ side (some b)) : o = some b := by
  have h' := eq_centre_of_mem_side h
  rcases o with _ | ⟨_ | _⟩ <;> rcases b with _ | _ <;>
    first | rfl | (exfalso; norm_num [centre] at h')

/-- The face of `s` lies in the face of `t` as soon as the centre of the face of `s` does. -/
theorem faceSet_subset_iff_centre_mem {s t : PartialSection n} :
    faceSet s ⊆ faceSet t ↔ (fun i ↦ centre (s i)) ∈ faceSet t := by
  refine ⟨fun h ↦ h fun i _ ↦ centre_mem_side _, fun h x hx i _ ↦ ?_⟩
  change x i ∈ side (t i)
  rcases ht : t i with _ | b
  · exact side_subset_Icc _ (hx i trivial)
  · have hc : centre (s i) ∈ side (some b) := ht ▸ h i trivial
    rw [← eq_some_of_centre_mem_side hc]
    exact hx i trivial

/-- **The Proposition of page 49**, the order: `I' ↦ F(I')` reverses the order. The face of `t`
lies in the face of `s` if and only if `t` extends `s` (`I' ⊂ I''`). With `faceEquiv`, the map
from partial sections to nonempty (closed) faces is an order-reversing bijection. -/
@[montpellier "76, 49"]
theorem faceSet_subset_faceSet_iff {s t : PartialSection n} :
    faceSet t ⊆ faceSet s ↔ ∀ i b, s i = some b → t i = some b := by
  rw [faceSet_subset_iff_centre_mem]
  refine ⟨fun h i b hb ↦ eq_some_of_centre_mem_side (hb ▸ h i trivial), fun h i _ ↦ ?_⟩
  change centre (t i) ∈ side (s i)
  rcases hs : s i with _ | b
  · exact side_subset_Icc _ (centre_mem_side _)
  · rw [h i b hs]
    exact centre_mem_side _

/-- The partial section `{(i, b)}`: one point of `𝔹`, over `i`. Its face is a facet. -/
def facetSection (i : Fin n) (b : Bool) : PartialSection n :=
  Function.update (fun _ ↦ none) i (some b)

theorem facetSection_self (i : Fin n) (b : Bool) : facetSection i b i = some b :=
  Function.update_self i _ _

theorem facetSection_of_ne {i j : Fin n} (b : Bool) (h : j ≠ i) : facetSection i b j = none :=
  Function.update_of_ne h _ _

/-- Page 49, margin: distinct elements of `𝔹` give distinct facets. -/
@[montpellier "76, 49"]
theorem faceSet_facetSection_injective {i j : Fin n} {b c : Bool}
    (h : faceSet (facetSection i b) = faceSet (facetSection j c)) : i = j ∧ b = c := by
  have h1 := congrFun (faceSet_injective h) i
  rw [facetSection_self] at h1
  by_cases hij : i = j
  · subst hij
    rw [facetSection_self, Option.some_inj] at h1
    exact ⟨rfl, h1⟩
  · rw [facetSection_of_ne c hij] at h1
    exact absurd h1 (Option.some_ne_none b)

open Finset in
/-- The face of `{(i, b)}` has dimension `n - 1`: it is a facet. -/
theorem card_facetSection (i : Fin n) (b : Bool) :
    #{j | facetSection i b j = none} + 1 = n := by
  have h : ({j | facetSection i b j = none} : Finset (Fin n)) = univ.erase i := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [facetSection_self]
    · simp [facetSection_of_ne b hj, hj]
  rw [h, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have := i.isLt
  omega

open Finset in
/-- Every facet comes from one element of `𝔹`: a partial section with no point over exactly
`n - 1` indices is some `{(i, b)}`. -/
@[montpellier "76, 49"]
theorem exists_facetSection {s : PartialSection n} (h : #{j | s j = none} + 1 = n) :
    ∃ i b, s = facetSection i b := by
  have hc : #{j | ¬ s j = none} = 1 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j ↦ s j = none)
    rw [card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨i, hi⟩ := card_eq_one.1 hc
  have hmem : i ∈ ({j | ¬ s j = none} : Finset (Fin n)) := by
    rw [hi]
    exact mem_singleton_self i
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hmem).2
  refine ⟨i, b, funext fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj
    rw [hb, facetSection_self]
  · rw [facetSection_of_ne b hj]
    by_contra hsj
    have hmem' : j ∈ ({j | ¬ s j = none} : Finset (Fin n)) := mem_filter.2 ⟨mem_univ j, hsj⟩
    rw [hi, Finset.mem_singleton] at hmem'
    exact hj hmem'

/-- **Page 49, margin NB.** For the facet `F` of `(i, b) ∈ 𝔹`, the facets not meeting `F` are
exactly one, `σ F`, the facet of `(i, ¬b)`. -/
@[montpellier "76, 49"]
theorem disjoint_faceSet_facetSection_iff {i j : Fin n} {b c : Bool} :
    Disjoint (faceSet (facetSection i b)) (faceSet (facetSection j c)) ↔ j = i ∧ c = !b := by
  constructor
  · intro h
    by_cases hji : j = i
    · subst hji
      refine ⟨rfl, ?_⟩
      by_contra hc
      have hcb : c = b := by
        rcases b with _ | _ <;> rcases c with _ | _ <;> first | rfl | exact absurd rfl hc
      subst hcb
      obtain ⟨x, hx⟩ := faceSet_nonempty (facetSection j c)
      exact (Set.disjoint_left.1 h hx) hx
    · let u : PartialSection n := Function.update (facetSection j c) i (some b)
      have hui : faceSet u ⊆ faceSet (facetSection i b) := by
        refine faceSet_subset_faceSet_iff.2 fun k d hk ↦ ?_
        by_cases hki : k = i
        · subst hki
          rw [facetSection_self] at hk
          rw [← hk]
          exact Function.update_self k _ _
        · rw [facetSection_of_ne b hki] at hk
          exact absurd hk (Option.some_ne_none d).symm
      have huj : faceSet u ⊆ faceSet (facetSection j c) := by
        refine faceSet_subset_faceSet_iff.2 fun k d hk ↦ ?_
        by_cases hkj : k = j
        · subst hkj
          rw [facetSection_self] at hk
          rw [← hk]
          exact (Function.update_of_ne hji _ _).trans (facetSection_self k c)
        · rw [facetSection_of_ne c hkj] at hk
          exact absurd hk (Option.some_ne_none d).symm
      obtain ⟨x, hx⟩ := faceSet_nonempty u
      exact ((Set.disjoint_left.1 h (hui hx)) (huj hx)).elim
  · rintro ⟨rfl, rfl⟩
    refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
    have h1 : x j ∈ side (some b) := facetSection_self j b ▸ hx j trivial
    have h2 : x j ∈ side (some !b) := facetSection_self j (!b) ▸ hx' j trivial
    rw [eq_centre_of_mem_side h1] at h2
    have h3 := eq_centre_of_mem_side h2
    rcases b with _ | _ <;> norm_num [centre] at h3

/-- `σ` maps the facet of `(i, b)` to the facet of `(i, ¬b)`. -/
theorem flip_facetSection (i : Fin n) (b : Bool) :
    flip (facetSection i b) = facetSection i (!b) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [flip, facetSection_self, Option.map_some]
  · simp only [flip, facetSection_of_ne _ hj, Option.map_none]

/-- The affine map that embeds the cube on the indices where `s` has no point as the face of
`s`: those coordinates are free, the others are fixed to the point `±1` of `s`. -/
def faceEmbed (s : PartialSection n) : ({i // s i = none} → ℝ) →ᵃ[ℝ] (Fin n → ℝ) where
  toFun y i := if h : s i = none then y ⟨i, h⟩ else centre (s i)
  linear := LinearMap.pi fun i ↦ if h : s i = none then LinearMap.proj ⟨i, h⟩ else 0
  map_vadd' p v := by
    funext i
    by_cases h : s i = none
    · simp [h]
    · simp [h]

theorem faceEmbed_apply_of_none {s : PartialSection n} (y : {i // s i = none} → ℝ) {i : Fin n}
    (h : s i = none) : faceEmbed s y i = y ⟨i, h⟩ := by
  simp [faceEmbed, h]

theorem faceEmbed_apply_of_ne_none {s : PartialSection n} (y : {i // s i = none} → ℝ)
    {i : Fin n} (h : ¬ s i = none) : faceEmbed s y i = centre (s i) := by
  simp [faceEmbed, h]

/-- **The Corollary of page 50.** The faces of a cube are cubes: the face of `s` is the image of
the cube `[-1, 1]^d`, `d = #{i | s i = none}` its dimension (`rank_eq`), by an injective affine
map. -/
@[montpellier "76, 50"]
theorem faceEmbed_injective_and_image (s : PartialSection n) :
    Function.Injective (faceEmbed s) ∧
      faceEmbed s '' univ.pi (fun _ ↦ Icc (-1) 1) = faceSet s := by
  refine ⟨fun y y' h ↦ funext fun j ↦ ?_, Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
  · have := congrFun h j
    rwa [faceEmbed_apply_of_none _ j.property, faceEmbed_apply_of_none _ j.property] at this
  · rintro ⟨y, hy, rfl⟩ i -
    by_cases h : s i = none
    · change faceEmbed s y i ∈ side (s i)
      rw [faceEmbed_apply_of_none _ h, show side (s i) = Icc (-1) 1 by rw [h]; rfl]
      exact hy _ trivial
    · rw [faceEmbed_apply_of_ne_none _ h]
      exact centre_mem_side _
  · refine ⟨fun j ↦ x j, fun j _ ↦ ?_, funext fun i ↦ ?_⟩
    · have := hx j trivial
      change x j ∈ side (s j) at this
      rwa [show side (s j) = Icc (-1) 1 by rw [j.property]; rfl] at this
    · by_cases h : s i = none
      · exact faceEmbed_apply_of_none _ h
      · rw [faceEmbed_apply_of_ne_none _ h]
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
        have hxi : x i ∈ side (some b) := hb ▸ hx i trivial
        rw [hb, eq_centre_of_mem_side hxi]

/-- On a face other than the cube, one coordinate is constant, equal to `1` or `-1`. -/
theorem exists_coord_of_ne_cube (F : Face (cube n)) (hF : (F : Set (Fin n → ℝ)) ≠ cube n)
    (hne : (F : Set (Fin n → ℝ)).Nonempty) :
    ∃ i, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ y ∈ F, y i = c := by
  obtain ⟨s, hs⟩ := exists_faceSet_eq F.isFaceOf hne
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ none := by
    by_contra h
    refine hF ?_
    have hs' : s = fun _ ↦ none := funext fun i ↦ not_not.1 fun hi ↦ h ⟨i, hi⟩
    change F.carrier = cube n
    rw [← hs, hs']
    rfl
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hi
  refine ⟨i, centre (some b), by rcases b with _ | _ <;> norm_num [centre], fun y hy ↦ ?_⟩
  have hy' : y ∈ faceSet s := by
    rw [hs]
    exact hy
  have hyi : y i ∈ side (s i) := hy' i trivial
  rw [hb] at hyi
  exact eq_centre_of_mem_side hyi

/-- **Page 61, NB.** For a face `F̄ ≠ C`, the map `F̄ → P(E)`, `x ↦ ℝ x`, is injective: two
points of `F̄` on one line through the origin are equal. -/
@[montpellier "76, 61"]
theorem injOn_span_singleton (F : Face (cube n)) (hF : (F : Set (Fin n → ℝ)) ≠ cube n) :
    InjOn (fun x ↦ ℝ ∙ x) (F : Set (Fin n → ℝ)) := by
  intro x hx y hy hxy
  obtain ⟨i, c, hc, hci⟩ := exists_coord_of_ne_cube F hF ⟨x, hx⟩
  have hy' : y ∈ ℝ ∙ x := by
    change ℝ ∙ x = ℝ ∙ y at hxy
    rw [hxy]
    exact Submodule.mem_span_singleton_self y
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy'
  have h1 := hci x hx
  have h2 := hci _ hy
  rw [Pi.smul_apply, smul_eq_mul, h1] at h2
  have ha : a = 1 := by
    rcases hc with rfl | rfl
    · linarith
    · linarith
  rw [ha, one_smul]

/-- **Page 62, corrected.** `p(F̄) ⊂ p(F̄')` if and only if `F̄ ⊂ F̄'` or `F̄ ⊂ σ F̄'`: the
statement of page 62 holds for faces up to `σ`, the cells of `∂C/σ`. As written, without
`σ F̄'`, it fails (`Folder76Projective.page62`). -/
theorem image_span_singleton_subset_iff (s t : PartialSection n) :
    (fun x ↦ ℝ ∙ x) '' faceSet s ⊆ (fun x ↦ ℝ ∙ x) '' faceSet t ↔
      faceSet s ⊆ faceSet t ∨ faceSet s ⊆ faceSet (flip t) := by
  constructor
  · intro h
    by_cases ht : ∃ i, t i ≠ none
    swap
    · refine .inl (faceSet_subset_faceSet_iff.2 fun i b hb ↦ absurd hb ?_)
      rw [not_not.1 (not_exists.1 ht i)]
      exact (Option.some_ne_none b).symm
    obtain ⟨i, hi⟩ := ht
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hi
    set c : Fin n → ℝ := fun i ↦ centre (s i) with hc_def
    have hc : c ∈ faceSet s := fun i _ ↦ centre_mem_side _
    obtain ⟨y, hy, hyc⟩ := h ⟨c, hc, rfl⟩
    have hyc' : y ∈ ℝ ∙ c := by
      change ℝ ∙ y = ℝ ∙ c at hyc
      rw [← hyc]
      exact Submodule.mem_span_singleton_self y
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hyc'
    have hyi : (a • c) i ∈ side (some b) := hb ▸ hy i trivial
    have hyi' := eq_centre_of_mem_side hyi
    rw [Pi.smul_apply, smul_eq_mul] at hyi'
    have ha : a = 1 ∨ a = -1 := by
      rcases hs : s i with _ | ⟨_ | _⟩ <;> rcases b with _ | _ <;>
        simp only [hc_def, hs, centre] at hyi' <;>
        first | (left; linarith) | (right; linarith)
    rcases ha with rfl | rfl
    · rw [one_smul] at hy
      exact .inl (faceSet_subset_iff_centre_mem.2 hy)
    · rw [neg_one_smul, neg_mem_faceSet_iff] at hy
      exact .inr (faceSet_subset_iff_centre_mem.2 hy)
  · rintro (h | h)
    · exact image_mono h
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨-x, neg_mem_faceSet_iff.2 (h hx), ?_⟩
      change ℝ ∙ (-x) = ℝ ∙ x
      rw [← Set.neg_singleton, Submodule.span_neg]

end Grothendieck.Folder76CubeFaces
