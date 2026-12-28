/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: a curve with infinitely many copies of a point

Let `S` be a scheme and `U` an open subscheme. We glue a family of copies of `S`, indexed by a set
`J`, along `U`. For `S` a curve, `U = S ∖ {s₀}` and `J = ℤ`, the result is connected and locally of
finite type over `S`, and neither separated nor quasi-compact.

## Main results

* `Buffalo.AG.Part07.multiGlueData`: the copies of `S` glued along `U`.
* `Buffalo.AG.Part07.multiMap`: the projection onto `S`.
* `Buffalo.AG.Part07.ex_22316`: the properties for `J = ℤ`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (6:11:56)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace Buffalo.AG.Part07

variable (J : Type u) {S : Scheme.{u}} (U : S.Opens)

/-- Gluing data outside the diagonal: copies of `S` indexed by `J`, whose intersections are `U`. -/
@[implicit_reducible]
noncomputable def multiPreGlueData : CategoryTheory.GlueData' Scheme.{u} where
  J := J
  U _ := S
  V _ _ _ := U.toScheme
  f _ _ _ := U.ι
  f_hasPullback := by intros; infer_instance
  t _ _ _ := 𝟙 _
  t' _ _ _ _ _ _ := 𝟙 _
  t_fac _ _ _ _ _ _ := by
    rw [Category.id_comp, Category.comp_id]
    exact (fst_eq_snd_of_mono_eq U.ι).symm
  t_inv _ _ _ := Category.comp_id _
  cocycle _ _ _ _ _ _ := by simp only [Category.comp_id]

/-- The gluing data for copies of `S` indexed by `J`, identified along the open subscheme `U`. -/
@[implicit_reducible]
noncomputable def multiGlueData : Scheme.GlueData.{u} where
  toGlueData := CategoryTheory.GlueData.ofGlueData' (multiPreGlueData J U)
  f_open i j := by
    dsimp [CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f', multiPreGlueData]
    split_ifs <;> infer_instance

/-- The scheme obtained by gluing copies of `S` indexed by `J` along `U`. -/
noncomputable abbrev multiScheme : Scheme.{u} := (multiGlueData J U).glued

variable {J}

/-- The inclusion of the copy of `S` of index `i`. -/
@[implicit_reducible]
noncomputable def multiChart (i : J) : S ⟶ multiScheme J U := (multiGlueData J U).ι i

instance (i : J) : IsOpenImmersion (multiChart U i) :=
  Scheme.GlueData.ι_isOpenImmersion (multiGlueData J U) i

/-- Two different copies of `S` meet along `U`. -/
theorem multiGlueData_f {i j : J} (h : i ≠ j) :
    ∃ e : (multiGlueData J U).V (i, j) ≅ U.toScheme,
      (multiGlueData J U).f i j = e.hom ≫ U.ι ∧
      (multiGlueData J U).t i j ≫ (multiGlueData J U).f j i = e.hom ≫ U.ι := by
  refine ⟨eqToIso (dite_eq_right h), ?_, ?_⟩ <;>
    simp [multiGlueData, GlueData.ofGlueData', multiPreGlueData, GlueData'.f', h, h.symm]

/-- The projection of the glued scheme onto `S`, which is the identity on each copy. -/
noncomputable def multiMapData :
    {f : multiScheme J U ⟶ S // ∀ i : J, multiChart U i ≫ f = 𝟙 S} := by
  classical
  let D := multiGlueData J U
  have hcompat : ∀ a : D.toGlueData.J × D.toGlueData.J,
      D.toGlueData.diagram.fst a ≫ (fun _ => 𝟙 _) _ =
        D.toGlueData.diagram.snd a ≫ (fun _ => 𝟙 _) _ := by
    rintro ⟨i, j⟩
    change D.f i j ≫ 𝟙 S = D.t i j ≫ D.f j i ≫ 𝟙 S
    by_cases h : i = j
    · subst h
      rw [D.t_id, Category.id_comp]
    · obtain ⟨e, h₁, h₂⟩ := multiGlueData_f U h
      exact (congrArg (· ≫ 𝟙 S) (h₁.trans h₂.symm)).trans (Category.assoc _ _ _)
  exact ⟨Multicoequalizer.desc D.toGlueData.diagram _ (fun _ => 𝟙 _) hcompat, fun i =>
    Multicoequalizer.π_desc D.toGlueData.diagram _ (fun _ => 𝟙 _) hcompat i⟩

/-- The projection of the glued scheme onto `S`. -/
noncomputable abbrev multiMap : multiScheme J U ⟶ S := (multiMapData U).val

@[reassoc (attr := simp)]
theorem multiChart_multiMap (i : J) : multiChart U i ≫ multiMap U = 𝟙 S :=
  (multiMapData U).property i

@[simp]
theorem multiMap_multiChart_apply (i : J) (x : S) : multiMap U (multiChart U i x) = x := by
  rw [← Scheme.Hom.comp_apply, multiChart_multiMap]
  rfl

/-- The copies of `S` coincide on `U`. -/
theorem ι_multiChart (i j : J) : U.ι ≫ multiChart U i = U.ι ≫ multiChart U j := by
  by_cases h : i = j
  · rw [h]
  obtain ⟨e, h₁, h₂⟩ := multiGlueData_f U h
  have h₃ := (multiGlueData J U).glue_condition i j
  rw [reassoc_of% h₂, h₁] at h₃
  have h₄ : e.hom ≫ U.ι ≫ multiChart U j = e.hom ≫ U.ι ≫ multiChart U i :=
    ((Category.assoc _ _ _).symm.trans h₃).trans (Category.assoc _ _ _)
  exact ((cancel_epi e.hom).1 h₄).symm

/-- A point of the copy `i` which lies in another copy lies in `U`. -/
theorem mem_of_multiChart_eq {i j : J} (h : i ≠ j) {x y : S}
    (hxy : multiChart U i x = multiChart U j y) : x ∈ U := by
  obtain ⟨z, hz, -⟩ := ((multiGlueData J U).ι_eq_iff i j x y).1 hxy
  obtain ⟨e, h₁, -⟩ := multiGlueData_f U h
  have hz' : (e.hom ≫ U.ι) z = x := (congrArg (fun f : _ ⟶ S => f z) h₁).symm.trans hz
  rw [Scheme.Hom.comp_apply] at hz'
  rw [← hz']
  exact (e.hom z).property

theorem exists_multiChart_eq (z : multiScheme J U) : ∃ (i : J) (x : S), multiChart U i x = z :=
  (multiGlueData J U).ι_jointly_surjective z

/-- The projection of the glued scheme onto `S` is locally of finite type. -/
instance locallyOfFiniteType_multiMap : LocallyOfFiniteType (multiMap (J := J) U) := by
  have : IsZariskiLocalAtSource (@LocallyOfFiniteType) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType)
    (multiGlueData J U).openCover).2 fun i => ?_
  change LocallyOfFiniteType (multiChart U i ≫ multiMap U)
  rw [multiChart_multiMap]
  infer_instance

/-- The glued scheme is connected if `S` is connected and `U` is not empty. -/
theorem connectedSpace_multiScheme [Nonempty J] [ConnectedSpace S] (hU : (U : Set S).Nonempty) :
    ConnectedSpace (multiScheme J U) := by
  obtain ⟨x, hx⟩ := hU
  have i₀ : J := Classical.arbitrary J
  have key : ∀ i : J, multiChart U i x = multiChart U i₀ x := fun i => by
    have h := congrArg (fun f : U.toScheme ⟶ _ => f ⟨x, hx⟩) (ι_multiChart U i i₀)
    exact h
  have h : _root_.IsPreconnected (⋃ i : J, Set.range (multiChart U i)) :=
    isPreconnected_iUnion ⟨multiChart U i₀ x, Set.mem_iInter.2 fun i => ⟨x, key i⟩⟩
      fun i => isPreconnected_range (multiChart U i).continuous
  have hun : (⋃ i : J, Set.range (multiChart U i)) = Set.univ :=
    Set.eq_univ_of_forall fun z => by
      obtain ⟨i, y, hy⟩ := exists_multiChart_eq U z
      exact Set.mem_iUnion.2 ⟨i, y, hy⟩
  rw [hun] at h
  exact { isPreconnected_univ := h, toNonempty := ⟨multiChart U i₀ x⟩ }

/-- The glued scheme is not quasi-compact if there are infinitely many copies and `U ≠ S`. -/
theorem not_compactSpace_multiScheme [Infinite J] {s : S} (hs : s ∉ U) :
    ¬ CompactSpace (multiScheme J U) := by
  intro _
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i : J => Set.range (multiChart U i)) (fun i => (multiChart U
i).isOpenEmbedding.isOpen_range)     fun z _ => by
      obtain ⟨i, y, hy⟩ := exists_multiChart_eq U z
      exact Set.mem_iUnion.2 ⟨i, y, hy⟩
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset t
  obtain ⟨j, hj, y, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (multiChart U i s)))
  exact hs (mem_of_multiChart_eq U (fun h => hi (by rw [h]; exact hj)) hy.symm)

/-- The glued scheme is not separated over `S` if there are at least two copies, `S` is reduced and
`U ≠ S` is dense. -/
theorem not_isSeparated_multiMap [Nontrivial J] [IsReduced S] (hU : Dense (U : Set S)) {s : S}
    (hs : s ∉ U) : ¬ IsSeparated (multiMap (J := J) U) := by
  intro _
  obtain ⟨i, j, hij⟩ := exists_pair_ne J
  have : IsDominant U.ι := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
    exact hU
  have h : multiChart U i = multiChart U j :=
    ext_of_isDominant_of_isSeparated (multiMap U)
      ((multiChart_multiMap U i).trans (multiChart_multiMap U j).symm) U.ι (ι_multiChart U i j)
  exact hs (mem_of_multiChart_eq U hij (congrArg (fun f : S ⟶ _ => f s) h))

/-- Oqhr-Gt66es-22316 (6:11:56) [ex] Let `S` be a reduced connected scheme (a curve) and `s₀` a
closed point of `S` whose complement is dense. The scheme obtained by gluing copies of `S` indexed
by `ℤ` along `S ∖ {s₀}` is connected and locally of finite type over `S`; it is not separated over
`S`, and it is not quasi-compact. -/
@[buffalo "Oqhr-Gt66es-22316"]
theorem ex_22316 [IsReduced S] [ConnectedSpace S] (s₀ : S) (hs : IsClosed {s₀})
    (hd : Dense ({s₀}ᶜ : Set S)) :
    let U : S.Opens := ⟨{s₀}ᶜ, hs.isOpen_compl⟩
    ConnectedSpace (multiScheme (ULift.{u} ℤ) U) ∧
      LocallyOfFiniteType (multiMap (J := ULift.{u} ℤ) U) ∧
      ¬ IsSeparated (multiMap (J := ULift.{u} ℤ) U) ∧
      ¬ CompactSpace (multiScheme (ULift.{u} ℤ) U) := by
  intro U
  have hs₀ : s₀ ∉ U := fun h => h rfl
  exact ⟨connectedSpace_multiScheme U hd.nonempty, inferInstance,
    not_isSeparated_multiMap U hd hs₀, not_compactSpace_multiScheme U hs₀⟩

end Buffalo.AG.Part07
