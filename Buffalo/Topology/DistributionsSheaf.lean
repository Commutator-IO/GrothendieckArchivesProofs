/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the sheaf of distributions on a manifold

Let `M` be a differentiable manifold (smooth, without boundary, of finite dimension, separated and
countable at infinity). A distribution on an open set `U` of `M` is a real linear form on the smooth
functions with compact support in `U` which, on the functions with support in a given compact set
`K` contained in the domain of a chart, is bounded by the derivatives up to some order, read in the
chart (`IsDistribution`). The distributions on the open sets of `M` form a sheaf
(`distributionPresheaf_isSheaf`): they are glued by smooth partitions of unity, and the estimates
follow from the Leibniz formula.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 0:36:04
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Set Opposite Manifold ContDiff

namespace Buffalo.Topos.Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

/-! ## Smooth functions with compact support -/

variable (E) in
/-- The smooth functions with compact support contained in `U`. -/
def CptSupp (U : Opens M) : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ where
  carrier := {f | HasCompactSupport f ∧ tsupport f ⊆ U}
  zero_mem' := by
    refine ⟨HasCompactSupport.zero, ?_⟩
    rw [ContMDiffMap.coe_zero, tsupport_zero]
    exact empty_subset _
  add_mem' {f g} hf hg :=
    ⟨hf.1.add hg.1, (tsupport_add (f := f) (g := g)).trans (union_subset hf.2 hg.2)⟩
  smul_mem' c f hf := ⟨hf.1.mono (Function.support_const_smul_subset c f),
    (closure_mono (Function.support_const_smul_subset c f)).trans hf.2⟩

lemma CptSupp.mono {U V : Opens M} (h : U ≤ V) : CptSupp E U ≤ CptSupp E V :=
  fun _ hf => ⟨hf.1, hf.2.trans h⟩

lemma tsupport_mul_left (φ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : tsupport ⇑(φ * f) ⊆ tsupport φ :=
  tsupport_mul_subset_left (f := φ) (g := f)

lemma tsupport_mul_right (φ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : tsupport ⇑(φ * f) ⊆ tsupport f :=
  tsupport_mul_subset_right (f := φ) (g := f)

lemma mul_mem_cptSupp {U : Opens M} {φ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hφ : tsupport φ ⊆ U)
    (hf : HasCompactSupport f) : φ * f ∈ CptSupp E U :=
  ⟨HasCompactSupport.mul_left hf, (tsupport_mul_left φ f).trans hφ⟩

/-- The derivatives of order at most `N` of the function `f`, read in the chart at `x`, are bounded
by `c` on `K`. -/
def DerivBound (x : M) (K : Set M) (N : ℕ) (f : M → ℝ) (c : ℝ) : Prop :=
  ∀ n ≤ N, ∀ p ∈ K, ‖iteratedFDerivWithin ℝ n (f ∘ (chartAt E x).symm) (chartAt E x).target
    (chartAt E x p)‖ ≤ c

/-- A linear form on the smooth functions with compact support in `U` is a distribution if, on the
functions with support in a compact set `K` contained in the domain of a chart, it is bounded by the
derivatives up to some order, read in the chart. -/
def IsDistribution {U : Opens M} (T : CptSupp E U →ₗ[ℝ] ℝ) : Prop :=
  ∀ (x : M) (K : Set M), IsCompact K → K ⊆ (chartAt E x).source → K ⊆ U →
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f : CptSupp E U, tsupport f.val ⊆ K → ∀ c : ℝ,
      DerivBound (E := E) x K N f.val c → |T f| ≤ C * c

variable (E) in
/-- The distributions on the open set `U`. -/
abbrev Distr (U : Opens M) : Type _ := {T : CptSupp E U →ₗ[ℝ] ℝ // IsDistribution T}

/-- The restriction of a distribution to a smaller open set. -/
noncomputable def Distr.restrict {U V : Opens M} (h : U ≤ V) (T : Distr E V) : Distr E U :=
  ⟨T.val ∘ₗ Submodule.inclusion (CptSupp.mono h), fun x K hK hKx hKU => by
    obtain ⟨N, C, hC, hT⟩ := T.property x K hK hKx (hKU.trans h)
    exact ⟨N, C, hC, fun f hf c hc => hT _ hf c hc⟩⟩

/-! ## The Leibniz estimate -/

lemma contDiffOn_chart [IsManifold 𝓘(ℝ, E) ∞ M] (x : M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ContDiffOn ℝ ∞ (f ∘ (chartAt E x).symm) (chartAt E x).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact f.contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)))

/-- The multiplication by a smooth function is bounded for the derivatives of order at most `N` on a
compact set contained in the domain of a chart. -/
lemma exists_mul_bound [IsManifold 𝓘(ℝ, E) ∞ M] (x : M) {K : Set M} (hK : IsCompact K)
    (hKx : K ⊆ (chartAt E x).source) (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (c : ℝ), DerivBound (E := E) x K N f c →
      DerivBound (E := E) x K N (φ * f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (C * c) := by
  let e := chartAt E x
  have hu : UniqueDiffOn ℝ e.target := e.open_target.uniqueDiffOn
  have h1 : ∀ n : ℕ, ∃ B : ℝ, ∀ p ∈ K,
      ‖iteratedFDerivWithin ℝ n (φ ∘ e.symm) e.target (e p)‖ ≤ B := fun n =>
    hK.exists_bound_of_continuousOn (((contDiffOn_chart x φ).continuousOn_iteratedFDerivWithin
      (by exact_mod_cast le_top) hu).comp (e.continuousOn.mono hKx)
        fun p hp => e.map_source (hKx hp))
  choose B hB using h1
  let A : ℝ := ∑ i ∈ Finset.range (N + 1), |B i|
  have hA : ∀ i ≤ N, ∀ p ∈ K, ‖iteratedFDerivWithin ℝ i (φ ∘ e.symm) e.target (e p)‖ ≤ A :=
    fun i hi p hp => ((hB i p hp).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 ^ N * A, by positivity, fun f c hf n hn p hp => ?_⟩
  have hc : 0 ≤ c := (norm_nonneg _).trans (hf 0 (Nat.zero_le _) p hp)
  have h2 := norm_iteratedFDerivWithin_mul_le (contDiffOn_chart x φ) (contDiffOn_chart x f) hu
    (e.map_source (hKx hp)) (n := n) (by exact_mod_cast le_top)
  refine h2.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * c := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hA i (hi'.trans hn) p hp) (by positivity))
          (hf (n - i) ((Nat.sub_le _ _).trans hn) p hp) (norm_nonneg _) (by positivity)
    _ = 2 ^ n * A * c := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose n
    _ ≤ 2 ^ N * A * c := by
        gcongr
        exact one_le_two

/-! ## Partitions of unity -/

section Partition

variable {ι : Type*} (U : ι → Opens M) (K : Set M)

variable (E) in
/-- A smooth partition of unity on `K`, subordinate to the open sets `U i`, finite on `K`. -/
structure Partition where
  /-- the indices used on `K` -/
  t : Finset ι
  /-- the functions -/
  φ : ι → C^∞⟮𝓘(ℝ, E), M; ℝ⟯
  mem : ∀ i, tsupport (φ i) ⊆ U i
  sum_eq : ∀ x ∈ K, ∑ i ∈ t, φ i x = 1

variable {U K}

lemma exists_partition [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (hK : IsCompact K) (h : K ⊆ ⋃ i, (U i : Set M)) :
    Nonempty (Partition E U K) := by
  obtain ⟨P, hP⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK.isClosed
    (fun i => (U i : Set M)) (fun i => (U i).isOpen) h
  have hfin := P.locallyFinite.finite_nonempty_inter_compact hK
  refine ⟨⟨hfin.toFinset, P, hP, fun x hx => ?_⟩⟩
  rw [← P.sum_eq_one hx]
  refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
  exact hfin.mem_toFinset.2 ⟨x, hi, hx⟩

lemma Partition.sum_mul (P : Partition E U K) {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hf : tsupport f ⊆ K) :
    ∑ i ∈ P.t, P.φ i * f = f := by
  rw [← Finset.sum_mul]
  ext x
  rw [ContMDiffMap.coe_mul, Pi.mul_apply]
  by_cases hx : x ∈ K
  · have h1 : (∑ i ∈ P.t, P.φ i) x = 1 := by
      rw [← P.sum_eq x hx]
      exact map_sum (ContMDiffMap.evalRingHom (I := 𝓘(ℝ, E)) (n := ∞) (R := ℝ) x) _ _
    rw [h1, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hf h), mul_zero]

end Partition

/-! ## Gluing -/

section Gluing

variable {ι : Type*} {U : ι → Opens M} (s : ∀ i, Distr E (U i))

open Classical in
/-- The value of the distribution `s i` on a function, zero if the support is not in `U i`. -/
noncomputable def ev (i : ι) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : ℝ :=
  if h : f ∈ CptSupp E (U i) then (s i).val ⟨f, h⟩ else 0

lemma ev_eq {i : ι} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (h : f ∈ CptSupp E (U i)) :
    ev s i f = (s i).val ⟨f, h⟩ :=
  dite_eq_left h

lemma ev_sum {i : ι} {κ : Type*} (t : Finset κ) (f : κ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h : ∀ k, f k ∈ CptSupp E (U i)) : ev s i (∑ k ∈ t, f k) = ∑ k ∈ t, ev s i (f k) := by
  rw [ev_eq s (Submodule.sum_mem _ fun k _ => h k)]
  simp only [ev_eq s (h _)]
  rw [← map_sum]
  congr 1
  exact Subtype.ext (by simp)

lemma ev_add {i : ι} {f g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hf : f ∈ CptSupp E (U i))
    (hg : g ∈ CptSupp E (U i)) : ev s i (f + g) = ev s i f + ev s i g := by
  rw [ev_eq s hf, ev_eq s hg, ev_eq s (add_mem hf hg), ← map_add]
  rfl

lemma ev_smul {i : ι} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (c : ℝ) (hf : f ∈ CptSupp E (U i)) :
    ev s i (c • f) = c * ev s i f := by
  rw [ev_eq s hf, ev_eq s (Submodule.smul_mem _ c hf), ← smul_eq_mul, ← map_smul]
  rfl

/-- The compatibility of a family of distributions. -/
def Compat : Prop := ∀ i j (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯), f ∈ CptSupp E (U i) →
  f ∈ CptSupp E (U j) → ev s i f = ev s j f

variable {s} (hs : Compat s)

/-- The value obtained with a partition of unity. -/
noncomputable def Partition.val (s : ∀ i, Distr E (U i)) {K : Set M} (P : Partition E U K)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : ℝ := ∑ i ∈ P.t, ev s i (P.φ i * f)

include hs in
lemma Partition.val_eq {K K' : Set M} (P : Partition E U K) (P' : Partition E U K')
    {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hf : HasCompactSupport f)
    (h : tsupport f ⊆ K) (h' : tsupport f ⊆ K') : P.val s f = P'.val s f := by
  have hc : ∀ φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, HasCompactSupport ⇑(φ * f) := fun φ =>
    HasCompactSupport.mul_left hf
  have key : ∀ {K K' : Set M} (P : Partition E U K) (P' : Partition E U K'), tsupport f ⊆ K' →
      P.val s f = ∑ k ∈ P.t, ∑ l ∈ P'.t, ev s k (P.φ k * (P'.φ l * f)) := fun P P' h' =>
    Finset.sum_congr rfl fun k _ => by
      rw [← ev_sum s _ _ fun l => mul_mem_cptSupp (P.mem k) (hc _), ← Finset.mul_sum,
        P'.sum_mul h']
  rw [key P P' h', key P' P h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  have e : P.φ k * (P'.φ l * f) = P'.φ l * (P.φ k * f) := mul_left_comm _ _ _
  rw [hs _ l _ (mul_mem_cptSupp (P.mem k) (hc _)) (e ▸ mul_mem_cptSupp (P'.mem l) (hc _)), e]

lemma subset_iUnion_of_mem {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hf : f ∈ CptSupp E (iSup U)) :
    tsupport f ⊆ ⋃ i, (U i : Set M) := hf.2.trans (Opens.coe_iSup U).subset

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The linear form glued from a compatible family of distributions. -/
noncomputable def glueLin : CptSupp E (iSup U) →ₗ[ℝ] ℝ where
  toFun f := (exists_partition f.property.1 (subset_iUnion_of_mem f.property)).some.val s f.val
  map_add' f g := by
    obtain ⟨P⟩ := exists_partition (E := E) (U := U)
      (f.property.1.isCompact.union g.property.1.isCompact)
      (union_subset (subset_iUnion_of_mem f.property) (subset_iUnion_of_mem g.property))
    rw [Partition.val_eq hs _ P (f + g).property.1 subset_rfl (tsupport_add (f := f.val)
        (g := g.val)),
      Partition.val_eq hs _ P f.property.1 subset_rfl subset_union_left,
      Partition.val_eq hs _ P g.property.1 subset_rfl subset_union_right, Partition.val,
      Partition.val, Partition.val, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ev_add s (mul_mem_cptSupp (P.mem k) f.property.1)
      (mul_mem_cptSupp (P.mem k) g.property.1), ← mul_add]
    rfl
  map_smul' c f := by
    obtain ⟨P⟩ := exists_partition (E := E) (U := U) f.property.1.isCompact
      (subset_iUnion_of_mem f.property)
    rw [Partition.val_eq hs _ P (c • f).property.1 subset_rfl
      (closure_mono (Function.support_const_smul_subset c f.val)),
      Partition.val_eq hs _ P f.property.1 subset_rfl subset_rfl, Partition.val, Partition.val,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ev_smul s c (mul_mem_cptSupp (P.mem k) f.property.1), ← mul_smul_comm]
    rfl

lemma glueLin_eq {K : Set M} (P : Partition E U K) (f : CptSupp E (iSup U))
    (h : tsupport f.val ⊆ K) : glueLin hs f = P.val s f.val :=
  Partition.val_eq hs _ P f.property.1 subset_rfl h

lemma glueLin_isDistribution : IsDistribution (glueLin hs) := by
  intro x K hK hKx hKU
  obtain ⟨P⟩ := exists_partition (E := E) (U := U) hK (hKU.trans (Opens.coe_iSup U).subset)
  have hKi : ∀ i, IsCompact (tsupport (P.φ i) ∩ K) := fun i => hK.inter_left (isClosed_tsupport _)
  choose N C hC hN using fun i => (s i).property x (tsupport (P.φ i) ∩ K) (hKi i)
    (inter_subset_right.trans hKx) (inter_subset_left.trans (P.mem i))
  choose D hD hDb using fun i => exists_mul_bound x (hKi i) (inter_subset_right.trans hKx)
    (P.φ i) (N i)
  refine ⟨P.t.sup N, ∑ i ∈ P.t, C i * D i,
    Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (hD i), fun f hf c hc => ?_⟩
  rw [glueLin_eq hs P f hf, Partition.val, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [ev_eq s (mul_mem_cptSupp (P.mem i) f.property.1), mul_assoc]
  refine hN i _ (subset_inter (tsupport_mul_left _ _) ((tsupport_mul_right _ _).trans hf)) _
    (hDb i f.val c fun n hn p hp => hc n (hn.trans (Finset.le_sup hi)) p hp.2)

lemma glueLin_of_mem {i : ι} (f : CptSupp E (U i)) :
    glueLin hs ⟨f.val, CptSupp.mono (le_iSup U i) f.property⟩ = (s i).val f := by
  let P : Partition E U (tsupport f.val) := (exists_partition f.property.1
    (subset_iUnion_of_mem (CptSupp.mono (le_iSup U i) f.property))).some
  rw [glueLin_eq hs P _ subset_rfl, Partition.val, ← ev_eq s f.property]
  conv_rhs => rw [← P.sum_mul (subset_rfl : tsupport f.val ⊆ _)]
  have h : ∀ k, P.φ k * f.val ∈ CptSupp E (U i) := fun k =>
    ⟨HasCompactSupport.mul_left f.property.1, (tsupport_mul_right _ _).trans f.property.2⟩
  rw [ev_sum s _ _ h]
  exact Finset.sum_congr rfl fun k _ => hs _ _ _ (mul_mem_cptSupp (P.mem k) f.property.1) (h k)

omit hs in
/-- A distribution is determined by its restrictions to the open sets of a covering. -/
lemma distr_ext {S T : Distr E (iSup U)}
    (h : ∀ i, S.restrict (le_iSup U i) = T.restrict (le_iSup U i)) : S = T := by
  refine Subtype.ext (LinearMap.ext fun f => ?_)
  obtain ⟨P⟩ := exists_partition (E := E) (U := U) f.property.1.isCompact
    (subset_iUnion_of_mem f.property)
  let g : ι → CptSupp E (iSup U) := fun k =>
    ⟨P.φ k * f.val, CptSupp.mono (le_iSup U k) (mul_mem_cptSupp (P.mem k) f.property.1)⟩
  have hf : f = ∑ k ∈ P.t, g k := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]; exact (P.sum_mul subset_rfl).symm)
  rw [hf, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => congrArg
    (fun R : Distr E (U k) => R.val ⟨P.φ k * f.val, mul_mem_cptSupp (P.mem k) f.property.1⟩) (h k)

end Gluing

variable (E M) in
/-- The presheaf of the distributions on the open sets of a manifold. -/
noncomputable def distributionPresheaf : TopCat.Presheaf (Type u) (TopCat.of M) where
  obj U := Distr E (M := M) U.unop
  map f := ↾(Distr.restrict f.unop.le)

variable (E M) in
/-- URU5jgTvjhU-2164 (0:36:04) [ex] On a differentiable manifold (smooth, without boundary, of
finite dimension, separated and countable at infinity), the distributions on the open sets, that is
the real linear forms on the smooth functions with compact support which are bounded by finitely
many derivatives on the functions with support in a given compact subset of a chart, form a
sheaf. -/
@[buffalo "URU5jgTvjhU-2164"]
theorem distributionPresheaf_isSheaf [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SigmaCompactSpace M] : (distributionPresheaf E M).IsSheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun ι U s h => ?_
  have hs : Compat (E := E) (M := M) (U := U) s := fun i j f hi hj => by
    have h1 : f ∈ CptSupp E (M := M) (U i ⊓ U j) := ⟨hi.1, fun x hx => ⟨hi.2 hx, hj.2 hx⟩⟩
    refine (ev_eq _ hi).trans (Eq.trans ?_ (ev_eq _ hj).symm)
    exact congrArg (fun R : Distr E (M := M) (U i ⊓ U j) => R.val ⟨f, h1⟩) (h i j)
  refine ⟨⟨glueLin hs, glueLin_isDistribution hs⟩, fun i => ?_, fun T hT => ?_⟩
  · exact Subtype.ext (LinearMap.ext fun f => glueLin_of_mem hs f)
  · refine distr_ext fun i => (hT i).trans ?_
    exact (Subtype.ext (LinearMap.ext fun f => glueLin_of_mem hs f)).symm

end Buffalo.Topos.Distribution
