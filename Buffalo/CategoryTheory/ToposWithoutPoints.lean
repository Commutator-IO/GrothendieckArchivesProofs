/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposObjectSubtopoi
public import Buffalo.CategoryTheory.ToposPart07c
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Grothendieck.Attr

/-!
# Buffalo, topos theory: topoi without points

## Main results

* `booleanTopology_noPoint`: the topos of sheaves on a complete Boolean algebra without atoms has no
  point;
* `measureTopology_noPoint`: let `μ` be a measure on a separable metric space for which the points
  are null sets; the topos of sheaves on the Borel sets modulo null sets, for the countable
  coverings up to null sets, has no point;
* `unitInterval_noPoint`: the case of the Lebesgue measure on `[0, 1]`.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 4:35:21–4:36:27
-/

@[expose] public section

universe v

open CategoryTheory Limits Opposite MeasureTheory

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

section Preorder

variable {C : Type v} [Preorder C] [HasFiniteLimits C]

/-- A point of a topos of sheaves on a preordered set gives a filter which meets the covering
families of its elements. -/
theorem exists_filter {J : GrothendieckTopology C} (φ : InvIm (Sheaf J (Type v)) (Type v)) :
    ∃ P : C → Prop, (∀ c d, c ≤ d → P c → P d) ∧ (∀ c, (∀ d, d ≤ c) → P c) ∧
      (∀ a b m, m ≤ a → m ≤ b → (∀ c, c ≤ a → c ≤ b → c ≤ m) → P a → P b → P m) ∧
      ∀ (a : C) (S : Sieve a), S ∈ J a → P a → ∃ (b : C) (f : b ⟶ a), S f ∧ P b := by
  let F := (sheafClassifies J point_isGiraudTopos).functor.obj φ
  have h1 := F.property.1
  refine ⟨fun c => Nonempty (F.obj.obj c), fun c d h ⟨x⟩ => ⟨F.obj.map (homOfLE h) x⟩,
    fun c hc => ?_, fun a b m ha hb hm ⟨x⟩ ⟨y⟩ => ?_,
    fun a S hS ⟨x⟩ => ?_⟩
  · have h2 : IsTerminal c := IsTerminal.ofUniqueHom (fun d => homOfLE (hc d))
      fun _ _ => Subsingleton.elim _ _
    exact ⟨(h2.isTerminalObj F.obj _).from PUnit.{v + 1} PUnit.unit⟩
  · have h2 : IsLimit (BinaryFan.mk (homOfLE ha) (homOfLE hb)) :=
      BinaryFan.IsLimit.mk _ (fun f g => homOfLE (hm _ (leOfHom f) (leOfHom g)))
        (fun _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
        fun _ _ _ _ _ => Subsingleton.elim _ _
    have h3 := mapIsLimitOfPreservesOfIsLimit F.obj _ _ h2
    exact ⟨h3.lift (BinaryFan.mk (P := PUnit.{v + 1}) (↾fun _ => x) (↾fun _ => y)) PUnit.unit⟩
  · by_contra hne
    push Not at hne
    have h2 := F.property.2 S hS (Z := ULift.{v} Bool) (↾fun _ => ⟨true⟩) (↾fun _ => ⟨false⟩)
      fun b f hf => by
        ext y
        exact ((hne b f hf).false y).elim
    have h3 := ConcreteCategory.congr_hom h2 x
    have h4 : (⟨true⟩ : ULift.{v} Bool) = ⟨false⟩ := h3
    simp at h4

end Preorder

/-! ## Complete Boolean algebras -/

section Boolean

variable (B : Type v) [CompleteBooleanAlgebra B]

/-- The topology of a complete Boolean algebra: a family of elements smaller than `b` is covering if
its supremum is `b`. -/
def booleanTopology : GrothendieckTopology B where
  sieves b := {S | b ≤ sSup {a | ∃ f : a ⟶ b, S f}}
  top_mem' b := le_sSup ⟨𝟙 b, trivial⟩
  pullback_stable' b c S f hS := by
    have h1 : c ≤ c ⊓ sSup {a | ∃ f : a ⟶ b, S f} := le_inf le_rfl ((leOfHom f).trans hS)
    refine h1.trans ?_
    rw [inf_sSup_eq]
    refine iSup₂_le fun a ⟨g, hg⟩ => le_sSup ⟨homOfLE inf_le_left, ?_⟩
    change S _
    have h2 := S.downward_closed hg (homOfLE inf_le_right : c ⊓ a ⟶ a)
    exact (Subsingleton.elim _ _ : _ = homOfLE inf_le_left ≫ f) ▸ h2
  transitive' b S hS R hR := by
    refine le_trans hS (sSup_le fun a ⟨g, hg⟩ => le_trans (hR hg) (sSup_le fun c ⟨k, hk⟩ => ?_))
    exact le_sSup ⟨k ≫ g, hk⟩

/-- ORG14LNb5gE-16521 (4:35:21) [prop] There exist topoi without points: the topos of sheaves on a
complete Boolean algebra without atoms has no point. -/
@[buffalo "ORG14LNb5gE-16521"]
theorem booleanTopology_noPoint (h : ∀ a : B, ¬ IsAtom a) :
    IsEmpty (InvIm (Sheaf (booleanTopology B) (Type v)) (Type v)) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨P, hm, h1, h2, h3⟩ := exists_filter φ
  obtain ⟨a, ha, -⟩ := Part07.completelyPrime_atom {b | P b}
    (fun a b ha hb => h2 a b _ inf_le_left inf_le_right (fun _ => le_inf) ha hb)
    (h1 _ fun _ => le_top) (fun hP => by
      obtain ⟨b, f, hf, -⟩ := h3 ⊥ (⊥ : Sieve (⊥ : B)) bot_le hP
      exact hf) fun s hs => by
      let S : Sieve (sSup s) := ⟨fun c _ => ∃ b ∈ s, c ≤ b,
        fun {c d f} ⟨b, hb, hc⟩ g => ⟨b, hb, (leOfHom g).trans hc⟩⟩
      obtain ⟨c, f, ⟨b, hb, hcb⟩, hc⟩ := h3 _ S
        (sSup_le fun b hb => le_sSup ⟨homOfLE (le_sSup hb), b, hb, le_rfl⟩) hs
      exact ⟨b, hb, hm c b hcb hc⟩
  exact h a ha

end Boolean

/-! ## Measurable sets modulo null sets -/

section Measure

variable {X : Type v} [MeasurableSpace X]

/-- The measurable sets, preordered by the inclusion up to a null set. (The associated ordered set
is that of the measurable sets modulo null sets.) -/
structure MeasAlg (_μ : Measure X) where
  /-- The underlying set. -/
  set : Set X
  measurable : MeasurableSet set

namespace MeasAlg

variable {μ : Measure X}

instance : Preorder (MeasAlg μ) where
  le s t := μ (s.set \ t.set) = 0
  le_refl s := by simp
  le_trans s t u hst htu := measure_mono_null (fun x hx => by
    by_cases h : x ∈ t.set
    · exact .inr ⟨h, hx.2⟩
    · exact .inl ⟨hx.1, h⟩) (measure_union_null hst htu)

lemma le_iff {s t : MeasAlg μ} : s ≤ t ↔ μ (s.set \ t.set) = 0 := Iff.rfl

lemma le_of_subset {s t : MeasAlg μ} (h : s.set ⊆ t.set) : s ≤ t := by
  rw [le_iff, Set.sdiff_eq_empty.2 h, measure_empty]

/-- The intersection. -/
def inter (s t : MeasAlg μ) : MeasAlg μ := ⟨s.set ∩ t.set, s.measurable.inter t.measurable⟩

lemma le_inter {s t u : MeasAlg μ} (hs : u ≤ s) (ht : u ≤ t) : u ≤ s.inter t :=
  measure_mono_null (fun x hx => by
    by_cases h : x ∈ s.set
    · exact .inr ⟨hx.1, fun h' => hx.2 ⟨h, h'⟩⟩
    · exact .inl ⟨hx.1, h⟩) (measure_union_null hs ht)

lemma inter_le_left (s t : MeasAlg μ) : s.inter t ≤ s := le_of_subset Set.inter_subset_left

lemma inter_le_right (s t : MeasAlg μ) : s.inter t ≤ t := le_of_subset Set.inter_subset_right

instance : HasFiniteLimits (MeasAlg μ) := by
  have h1 : HasTerminal (MeasAlg μ) := IsTerminal.hasTerminal (X := ⟨Set.univ, .univ⟩)
    (IsTerminal.ofUniqueHom (fun _ => homOfLE (le_of_subset (Set.subset_univ _)))
      fun _ _ => Subsingleton.elim _ _)
  have h2 : HasPullbacks (MeasAlg μ) := by
    have h2 : ∀ {s t u : MeasAlg μ} {f : s ⟶ u} {g : t ⟶ u}, HasLimit (cospan f g) := ?_
    · exact hasPullbacks_of_hasLimit_cospan _
    intro s t u f g
    exact ⟨⟨⟨PullbackCone.mk (homOfLE (inter_le_left s t)) (homOfLE (inter_le_right s t))
      (Subsingleton.elim _ _), PullbackCone.IsLimit.mk _
        (fun c => homOfLE (le_inter (leOfHom c.fst) (leOfHom c.snd)))
        (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
        fun _ _ _ _ => Subsingleton.elim _ _⟩⟩⟩
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

end MeasAlg

variable (μ : Measure X)

/-- The topology of the countable coverings up to a null set. -/
def measureTopology : GrothendieckTopology (MeasAlg μ) where
  sieves s := {S | ∃ T : Set (MeasAlg μ), T.Countable ∧ (∀ t ∈ T, ∃ f : t ⟶ s, S f) ∧
    μ (s.set \ ⋃ t ∈ T, t.set) = 0}
  top_mem' s := ⟨{s}, Set.countable_singleton _, fun t ht => ⟨homOfLE (by rw [ht]), trivial⟩,
    by simp⟩
  pullback_stable' s u S f := by
    rintro ⟨T, hT, hS, h0⟩
    refine ⟨(fun t => u.inter t) '' T, hT.image _, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨g, hg⟩ := hS t ht
      refine ⟨homOfLE (u.inter_le_left t), ?_⟩
      have h2 := S.downward_closed hg (homOfLE (u.inter_le_right t))
      change S _
      exact (Subsingleton.elim _ _ : _ = homOfLE (u.inter_le_left t) ≫ f) ▸ h2
    · refine measure_mono_null (fun x hx => ?_) (measure_union_null (leOfHom f) h0)
      by_cases h : x ∈ s.set
      · refine .inr ⟨h, fun h' => hx.2 ?_⟩
        obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 h'
        exact Set.mem_iUnion₂.2 ⟨_, ⟨t, ht, rfl⟩, hx.1, hxt⟩
      · exact .inl ⟨hx.1, h⟩
  transitive' s S := by
    rintro ⟨T, hT, hS, h0⟩ R hR
    have h1 : ∀ t : T, ∃ T' : Set (MeasAlg μ), T'.Countable ∧ (∀ u ∈ T', ∃ f : u ⟶ s, R f) ∧
        μ (t.val.set \ ⋃ u ∈ T', u.set) = 0 := by
      rintro ⟨t, ht⟩
      obtain ⟨f, hf⟩ := hS t ht
      obtain ⟨T', h2, h3, h4⟩ := hR hf
      exact ⟨T', h2, fun u hu => let ⟨g, hg⟩ := h3 u hu; ⟨g ≫ f, hg⟩, h4⟩
    choose T' h2 h3 h4 using h1
    have := hT.to_subtype
    refine ⟨⋃ t, T' t, Set.countable_iUnion h2, fun u hu => ?_, ?_⟩
    · obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hu
      exact h3 t u ht
    · refine measure_mono_null (fun x hx => ?_) (measure_union_null h0 (measure_iUnion_null h4))
      by_cases h : x ∈ ⋃ t ∈ T, t.set
      · obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 h
        refine .inr (Set.mem_iUnion.2 ⟨⟨t, ht⟩, hxt, fun h' => hx.2 ?_⟩)
        obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.1 h'
        exact Set.mem_iUnion₂.2 ⟨u, Set.mem_iUnion.2 ⟨_, hu⟩, hxu⟩
      · exact .inl ⟨hx.1, h⟩

end Measure

section NoPoint

variable {X : Type v} [MetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [NullSingletonClass μ]

/-- ORG14LNb5gE-16587 (4:36:27) [ex] Let `μ` be a measure on a separable metric space for
which the points are null sets. The topos of sheaves on the Borel sets modulo null sets, for the
countable coverings up to null sets, has no point. -/
@[buffalo "ORG14LNb5gE-16587"]
theorem measureTopology_noPoint :
    IsEmpty (InvIm (Sheaf (measureTopology μ) (Type v)) (Type v)) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨P, hm, h1, h2, h3⟩ := exists_filter φ
  -- the element `s` of the filter meets every countable covering of `s`
  have key : ∀ (T : Set (MeasAlg μ)), T.Countable → μ (⋃ t ∈ T, t.set)ᶜ = 0 → ∃ t ∈ T, P t := by
    intro T hT h0
    let e : MeasAlg μ := ⟨Set.univ, .univ⟩
    have he : ∀ d : MeasAlg μ, d ≤ e := fun d => MeasAlg.le_of_subset (Set.subset_univ _)
    let S : Sieve e := ⟨fun c _ => ∃ t ∈ T, c ≤ t,
      fun {c d f} ⟨b, hb, hc⟩ g => ⟨b, hb, (leOfHom g).trans hc⟩⟩
    obtain ⟨c, f, ⟨t, ht, hct⟩, hc⟩ := h3 e S ⟨T, hT, fun t ht => ⟨homOfLE (he t), t, ht, le_rfl⟩,
      by rwa [← Set.compl_eq_univ_sdiff]⟩ (h1 e he)
    exact ⟨t, ht, hm c t hct hc⟩
  have hempty : ¬ P ⟨∅, .empty⟩ := fun hP => by
    obtain ⟨_, _, hf, -⟩ := h3 _ (⊥ : Sieve (⟨∅, .empty⟩ : MeasAlg μ))
      ⟨∅, Set.countable_empty, fun _ h => h.elim, by simp⟩ hP
    exact hf
  -- small balls belonging to the filter
  have hball : ∀ n : ℕ, ∃ x : X, P ⟨Metric.ball x (1 / (n + 1)), measurableSet_ball⟩ := by
    intro n
    obtain ⟨D, hD, hD'⟩ := TopologicalSpace.exists_countable_dense X
    obtain ⟨t, ⟨x, -, rfl⟩, ht⟩ := key
      ((fun x => ⟨Metric.ball x (1 / (n + 1)), measurableSet_ball⟩) '' D) (hD.image _) (by
        rw [Set.biUnion_image, Set.compl_empty_iff.2 ?_, measure_empty]
        refine Set.eq_univ_of_forall fun y => ?_
        obtain ⟨x, hx, hxy⟩ := hD'.exists_dist_lt y (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
        exact Set.mem_iUnion₂.2 ⟨x, hx, hxy⟩)
    exact ⟨x, ht⟩
  choose x hx using hball
  -- their intersection has at most one point
  have hsub : (⋂ n : ℕ, Metric.ball (x n) (1 / ((n : ℝ) + 1))).Subsingleton := by
    intro a ha b hb
    refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    have h4 := Metric.mem_ball.1 (Set.mem_iInter.1 ha n)
    have h5 := Metric.mem_ball.1 (Set.mem_iInter.1 hb n)
    have := dist_triangle_right a b (x n)
    linarith
  obtain ⟨t, ⟨n, rfl⟩, ht⟩ := key
    (Set.range fun n => ⟨(Metric.ball (x n) (1 / ((n : ℝ) + 1)))ᶜ, measurableSet_ball.compl⟩)
    (Set.countable_range _) (by
      rw [Set.biUnion_range, ← Set.compl_iInter, compl_compl]
      exact hsub.measure_zero μ)
  refine hempty (h2 _ _ _ (MeasAlg.le_of_subset (Set.empty_subset _))
    (MeasAlg.le_of_subset (Set.empty_subset _)) (fun c hc hc' => ?_) (hx n) ht)
  refine (MeasAlg.le_inter hc hc').trans (MeasAlg.le_of_subset ?_)
  exact fun y hy => hy.2 hy.1

end NoPoint

/-- ORG14LNb5gE-16587 (4:36:27) [ex] The topos of the Borel sets of `[0, 1]` modulo null sets, for
the countable coverings up to null sets, has no point. -/
@[buffalo "ORG14LNb5gE-16587"]
theorem unitInterval_noPoint :
    IsEmpty (InvIm (Sheaf (measureTopology (volume : Measure unitInterval)) (Type 0)) (Type 0)) :=
  measureTopology_noPoint _

end Buffalo.Topos.Classify
