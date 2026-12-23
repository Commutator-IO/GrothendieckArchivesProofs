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
# Folder 76, pages 52–53: the faces of the `n`-cube

Pages 52 and 53 of folder 76 take for the standard cube `C_n` the combinatorial model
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
* `neg_mem_faceSet_iff`: `σ = -id` maps the face of `s` to the face of `σ s` (the two points over
  each `i` exchanged), and `neg_notMem_of_ne_cube`: a face other than the cube does not meet its
  image under `σ`.

## Not formalised

The count of flags `2ⁿ n!` of page 51 (the number of faces of dimension `d + 1` containing a face
of dimension `d` is `n - d`) and the remark of page 53 that the Euler–Poincaré formula holds for
every convex polytope of dimension `n`.

## References

* A. Grothendieck, folder 76, pp. 51–53; modernised reading `transcripts/76/76.modern.tex`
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

/-- Pages 52–53: the nonempty faces of the cube are the faces of the partial sections. -/
@[montpellier "76, 52–53"]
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

end Grothendieck.Folder76CubeFaces
