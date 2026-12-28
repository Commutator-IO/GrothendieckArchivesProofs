/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the sheaf of Radon measures

Let `X` be a locally compact Hausdorff space. A Radon measure on an open set `U` is a linear form
`μ` on the space of the continuous real functions with compact support contained in `U`, such that,
for every compact `K ⊆ U`, there is a constant `M` with `|μ f| ≤ M ‖f‖` for the functions `f` with
support in `K`. The Radon measures on the open sets of `X` form a sheaf
(`radonPresheaf_isSheaf`): the gluing uses finite continuous partitions of unity.

A function on `U` with compact support is identified with its extension by zero to `X`.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 0:34:59
* N. Bourbaki, *Intégration*, III, § 1 and § 2
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite Set

namespace Buffalo.Topos.Radon

variable {X : Type u} [TopologicalSpace X]

/-- The continuous real functions with compact support contained in `U`. -/
def CptSupp (U : Opens X) : Submodule ℝ C(X, ℝ) where
  carrier := {f | HasCompactSupport f ∧ tsupport f ⊆ U}
  zero_mem' := by
    refine ⟨HasCompactSupport.zero, ?_⟩
    rw [ContinuousMap.coe_zero, tsupport_zero]
    exact empty_subset _
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1,
    (tsupport_add f g).trans (union_subset hf.2 hg.2)⟩
  smul_mem' := fun c f hf => by
    have h : tsupport (c • f : C(X, ℝ)) ⊆ tsupport f :=
      closure_mono (Function.support_const_smul_subset c f)
    exact ⟨hf.1.mono (Function.support_const_smul_subset c f), h.trans hf.2⟩

lemma CptSupp.mono {U V : Opens X} (h : U ≤ V) : CptSupp U ≤ CptSupp V :=
  fun _ hf => ⟨hf.1, hf.2.trans h⟩

lemma mul_mem_cptSupp {U : Opens X} {φ : C(X, ℝ)} (hφ : φ ∈ CptSupp U) (f : C(X, ℝ)) :
    φ * f ∈ CptSupp U :=
  ⟨HasCompactSupport.mul_right hφ.1, (tsupport_mul_subset_left (f := φ) (g := f)).trans hφ.2⟩

/-- A linear form is a Radon measure if its restriction to the functions with support in a given
compact set is continuous for the uniform convergence. -/
def IsRadon {U : Opens X} (μ : CptSupp U →ₗ[ℝ] ℝ) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ U → ∃ M : ℝ, ∀ f : CptSupp U, tsupport f.val ⊆ K →
    ∀ c : ℝ, (∀ x, |f.val x| ≤ c) → |μ f| ≤ M * c

/-- The Radon measures on the open set `U`. -/
abbrev RadonMeasure (U : Opens X) : Type u := {μ : CptSupp U →ₗ[ℝ] ℝ // IsRadon μ}

/-- The restriction of a Radon measure to a smaller open set. -/
def RadonMeasure.restrict {U V : Opens X} (h : U ≤ V) (μ : RadonMeasure V) : RadonMeasure U :=
  ⟨μ.val ∘ₗ Submodule.inclusion (CptSupp.mono h), fun K hK hKU => by
    obtain ⟨M, hM⟩ := μ.property K hK (hKU.trans h)
    exact ⟨M, fun f hf c hc => hM _ hf c hc⟩⟩

section Partition

variable {ι : Type*} (U : ι → Opens X) (K : Set X)

/-- A finite partition of unity on `K`, subordinate to the open sets `U i`. -/
structure Partition where
  /-- the number of functions -/
  n : ℕ
  /-- the function `φ k` has its support in `U (i k)` -/
  i : Fin n → ι
  /-- the functions -/
  φ : Fin n → C(X, ℝ)
  mem : ∀ k, φ k ∈ CptSupp (U (i k))
  sum_eq : ∀ x ∈ K, ∑ k, φ k x = 1
  le_one : ∀ k x, |φ k x| ≤ 1

variable {U K}

lemma exists_partition [T2Space X] [LocallyCompactSpace X] (hK : IsCompact K)
    (h : K ⊆ ⋃ i, (U i : Set X)) : Nonempty (Partition U K) := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i => (U i : Set X)) (fun i => (U i).isOpen) h
  let i : Fin t.card → ι := fun k => (t.equivFin.symm k).val
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun k => (U (i k) : Set X)) (fun k => (U (i k)).isOpen) hK (fun x hx => by
      obtain ⟨j, hj, hx'⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨t.equivFin ⟨j, hj⟩, by simpa [i] using hx'⟩)
  exact ⟨⟨_, i, φ, fun k => ⟨h4 k, h1 k⟩, fun x hx => by simpa using h2 hx, fun k x => by
    rw [abs_of_nonneg (h3 k x).1]; exact (h3 k x).2⟩⟩

lemma Partition.sum_mul (P : Partition U K) {f : C(X, ℝ)} (hf : tsupport f ⊆ K) :
    ∑ k, P.φ k * f = f := by
  ext x
  rw [ContinuousMap.sum_apply]
  simp only [ContinuousMap.mul_apply]
  rw [← Finset.sum_mul]
  by_cases hx : x ∈ K
  · rw [P.sum_eq x hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hf h), mul_zero]

end Partition

section Gluing

variable {ι : Type*} {U : ι → Opens X} (s : ∀ i, RadonMeasure (U i))

open Classical in
/-- The value of the measure `s i` on a function, zero if the support is not in `U i`. -/
noncomputable def ev (i : ι) (f : C(X, ℝ)) : ℝ :=
  if h : f ∈ CptSupp (U i) then (s i).val ⟨f, h⟩ else 0

lemma ev_eq {i : ι} {f : C(X, ℝ)} (h : f ∈ CptSupp (U i)) : ev s i f = (s i).val ⟨f, h⟩ :=
  dite_eq_left h

lemma ev_sum {i : ι} {n : ℕ} (f : Fin n → C(X, ℝ)) (h : ∀ k, f k ∈ CptSupp (U i)) :
    ev s i (∑ k, f k) = ∑ k, ev s i (f k) := by
  rw [ev_eq s (Submodule.sum_mem _ fun k _ => h k)]
  simp only [ev_eq s (h _)]
  rw [← map_sum]
  congr 1
  exact Subtype.ext (by simp)

lemma ev_add {i : ι} {f g : C(X, ℝ)} (hf : f ∈ CptSupp (U i)) (hg : g ∈ CptSupp (U i)) :
    ev s i (f + g) = ev s i f + ev s i g := by
  rw [ev_eq s hf, ev_eq s hg, ev_eq s (add_mem hf hg), ← map_add]
  rfl

lemma ev_smul {i : ι} {f : C(X, ℝ)} (c : ℝ) (hf : f ∈ CptSupp (U i)) :
    ev s i (c • f) = c * ev s i f := by
  rw [ev_eq s hf, ev_eq s (Submodule.smul_mem _ c hf), ← smul_eq_mul, ← map_smul]
  rfl

/-- The compatibility of a family of measures. -/
def Compat : Prop := ∀ i j (f : C(X, ℝ)), f ∈ CptSupp (U i) → f ∈ CptSupp (U j) →
  ev s i f = ev s j f

variable {s} (hs : Compat s)

/-- The value obtained with a partition of unity. -/
noncomputable def Partition.val (s : ∀ i, RadonMeasure (U i)) {K : Set X} (P : Partition U K)
    (f : C(X, ℝ)) : ℝ := ∑ k, ev s (P.i k) (P.φ k * f)

include hs in
lemma Partition.val_eq {K K' : Set X} (P : Partition U K) (P' : Partition U K') {f : C(X, ℝ)}
    (h : tsupport f ⊆ K) (h' : tsupport f ⊆ K') : P.val s f = P'.val s f := by
  have key : ∀ {K K' : Set X} (P : Partition U K) (P' : Partition U K'), tsupport f ⊆ K' →
      P.val s f = ∑ k, ∑ l, ev s (P.i k) (P.φ k * (P'.φ l * f)) := fun P P' h' =>
    Finset.sum_congr rfl fun k _ => by
      rw [← ev_sum s _ fun l => mul_mem_cptSupp (P.mem k) _, ← Finset.mul_sum, P'.sum_mul h']
  rw [key P P' h', key P' P h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  have e : P.φ k * (P'.φ l * f) = P'.φ l * (P.φ k * f) := mul_left_comm _ _ _
  rw [hs _ (P'.i l) _ (mul_mem_cptSupp (P.mem k) _) (e ▸ mul_mem_cptSupp (P'.mem l) _), e]

variable [T2Space X] [LocallyCompactSpace X]

omit [T2Space X] [LocallyCompactSpace X] in
lemma subset_iUnion_of_mem {f : C(X, ℝ)} (hf : f ∈ CptSupp (iSup U)) :
    tsupport f ⊆ ⋃ i, (U i : Set X) := hf.2.trans (Opens.coe_iSup U).subset

/-- The linear form glued from a compatible family of measures. -/
noncomputable def glueLin : CptSupp (iSup U) →ₗ[ℝ] ℝ where
  toFun f := (exists_partition f.property.1 (subset_iUnion_of_mem f.property)).some.val s f.val
  map_add' f g := by
    obtain ⟨P⟩ := exists_partition (U := U) (f.property.1.isCompact.union g.property.1.isCompact)
      (union_subset (subset_iUnion_of_mem f.property) (subset_iUnion_of_mem g.property))
    rw [Partition.val_eq hs _ P subset_rfl (tsupport_add f.val g.val),
      Partition.val_eq hs _ P subset_rfl subset_union_left,
      Partition.val_eq hs _ P subset_rfl subset_union_right, Partition.val, Partition.val,
      Partition.val, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ev_add s (mul_mem_cptSupp (P.mem k) _) (mul_mem_cptSupp (P.mem k) _), ← mul_add]
    rfl
  map_smul' c f := by
    obtain ⟨P⟩ := exists_partition (U := U) f.property.1.isCompact
      (subset_iUnion_of_mem f.property)
    rw [Partition.val_eq hs _ P subset_rfl
      (closure_mono (Function.support_const_smul_subset c f.val)),
      Partition.val_eq hs _ P subset_rfl subset_rfl, Partition.val, Partition.val,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ev_smul s c (mul_mem_cptSupp (P.mem k) _), ← mul_smul_comm]
    rfl

lemma glueLin_eq {K : Set X} (P : Partition U K) (f : CptSupp (iSup U))
    (h : tsupport f.val ⊆ K) : glueLin hs f = P.val s f.val :=
  Partition.val_eq hs _ P subset_rfl h

lemma glueLin_isRadon : IsRadon (glueLin hs) := by
  intro K hK hKU
  obtain ⟨P⟩ := exists_partition (U := U) hK (hKU.trans (Opens.coe_iSup U).subset)
  choose M hM using fun k => (s (P.i k)).property (tsupport (P.φ k)) (P.mem k).1 (P.mem k).2
  refine ⟨∑ k, M k, fun f hf c hc => ?_⟩
  rw [glueLin_eq hs P f hf, Partition.val, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [ev_eq s (mul_mem_cptSupp (P.mem k) _)]
  refine hM k _ (tsupport_mul_subset_left (f := P.φ k) (g := f.val)) c fun x => ?_
  rw [ContinuousMap.mul_apply, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (P.le_one k x)).trans (hc x)

lemma glueLin_of_mem {i : ι} (f : CptSupp (U i)) :
    glueLin hs ⟨f.val, CptSupp.mono (le_iSup U i) f.property⟩ = (s i).val f := by
  let P : Partition U (tsupport f.val) := (exists_partition f.property.1
    (subset_iUnion_of_mem (CptSupp.mono (le_iSup U i) f.property))).some
  rw [glueLin_eq hs P _ subset_rfl, Partition.val, ← ev_eq s f.property]
  conv_rhs => rw [← P.sum_mul (subset_rfl : tsupport f.val ⊆ _)]
  have h : ∀ k, P.φ k * f.val ∈ CptSupp (U i) := fun k => by
    rw [mul_comm]; exact mul_mem_cptSupp f.property _
  rw [ev_sum s _ h]
  exact Finset.sum_congr rfl fun k _ => hs _ _ _ (mul_mem_cptSupp (P.mem k) _) (h k)

omit hs in
/-- A measure is determined by its restrictions to the open sets of a covering. -/
lemma radonMeasure_ext {μ ν : RadonMeasure (iSup U)}
    (h : ∀ i, μ.restrict (le_iSup U i) = ν.restrict (le_iSup U i)) : μ = ν := by
  refine Subtype.ext (LinearMap.ext fun f => ?_)
  obtain ⟨P⟩ := exists_partition (U := U) f.property.1.isCompact (subset_iUnion_of_mem f.property)
  let g : Fin P.n → CptSupp (iSup U) := fun k =>
    ⟨P.φ k * f.val, CptSupp.mono (le_iSup U (P.i k)) (mul_mem_cptSupp (P.mem k) _)⟩
  have hf : f = ∑ k, g k := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]; exact (P.sum_mul subset_rfl).symm)
  rw [hf, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => congrArg
    (fun ρ : RadonMeasure (U (P.i k)) => ρ.val ⟨P.φ k * f.val, mul_mem_cptSupp (P.mem k) _⟩)
    (h (P.i k))

end Gluing

/-- The presheaf of the Radon measures on the open sets of a space. -/
def radonPresheaf (X : TopCat.{u}) : TopCat.Presheaf (Type u) X where
  obj U := RadonMeasure U.unop
  map f := ↾(RadonMeasure.restrict f.unop.le)

/-- URU5jgTvjhU-2099 (0:34:59) [ex] On a locally compact (Hausdorff) space, the Radon measures on
the open sets, that is the real linear forms on the continuous functions with compact support which
are continuous on the functions with support in a given compact set, form a sheaf. -/
@[buffalo "URU5jgTvjhU-2099"]
theorem radonPresheaf_isSheaf (X : TopCat.{u}) [T2Space X] [LocallyCompactSpace X] :
    (radonPresheaf X).IsSheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun ι U s h => ?_
  have hs : Compat (U := U) s := fun i j f hi hj => by
    have h1 : f ∈ CptSupp (U i ⊓ U j) := ⟨hi.1, fun x hx => ⟨hi.2 hx, hj.2 hx⟩⟩
    refine (ev_eq _ hi).trans (Eq.trans ?_ (ev_eq _ hj).symm)
    exact congrArg (fun ρ : RadonMeasure (U i ⊓ U j) => ρ.val ⟨f, h1⟩) (h i j)
  refine ⟨⟨glueLin hs, glueLin_isRadon hs⟩, fun i => ?_, fun μ hμ => ?_⟩
  · exact Subtype.ext (LinearMap.ext fun f => glueLin_of_mem hs f)
  · refine radonMeasure_ext fun i => (hμ i).trans ?_
    exact (Subtype.ext (LinearMap.ext fun f => glueLin_of_mem hs f)).symm

end Buffalo.Topos.Radon
