/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.RCLike
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Topology.Sheaves.LocalPredicate
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the sheaf of meromorphic functions is not constant

The meromorphic functions on the open subsets of `ℂ` form a sheaf (`meroSheaf`); as usual, two
functions which agree outside a discrete closed set are not distinguished, and here each class is
represented by its normal form. A section of a constant sheaf over a connected open set extends to
the whole space (`constantSheaf_map_surjective`). But the square root of `z` on the disc of centre
`1` and radius `1` is not the restriction of a function meromorphic on `ℂ`: such a function would
have at `0` an order whose double is `1`. So the sheaf of meromorphic functions is not isomorphic to
a constant sheaf (`meroSheaf_not_constant`).

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 6:22:14
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite Topology Filter

namespace Buffalo.Topos.Rational

noncomputable section

/-- The restriction of a section of a constant sheaf from the whole space to a connected open set is
surjective. -/
lemma constantSheaf_map_surjective {Z : TopCat.{u}} (K : Type u) (D : Opens Z)
    (hD : IsConnected (D : Set Z)) :
    Function.Surjective (((constantSheaf (Opens.grothendieckTopology Z) (Type u)).obj K).obj.map
      (homOfLE (le_top : D ≤ ⊤)).op) := by
  let J := Opens.grothendieckTopology Z
  let P : (Opens Z)ᵒᵖ ⥤ Type u := (Functor.const _).obj K
  let F := (constantSheaf J (Type u)).obj K
  let η : P ⟶ F.obj := CategoryTheory.toSheafify J P
  have hη : J.W η := J.W_toSheafify P
  rw [J.W_iff_isLocallyBijective] at hη
  obtain ⟨hinj, hsurj⟩ := hη
  have hnat : ∀ {U V : Opens Z} (h : V ≤ U) (k : K),
      F.obj.map (homOfLE h).op (η.app (op U) k) = η.app (op V) k := fun h k =>
    (ConcreteCategory.congr_hom (η.naturality (homOfLE h).op) k).symm
  intro s
  let A : K → Set Z := fun k => {x | ∃ (W : Opens Z) (h : W ≤ D), x ∈ W ∧
    F.obj.map (homOfLE h).op s = η.app (op W) k}
  have hA : ∀ k, IsOpen (A k) := fun k => isOpen_iff_forall_mem_open.2 fun x ⟨W, h, hx, hW⟩ =>
    ⟨W, fun y hy => ⟨W, h, hy, hW⟩, W.isOpen, hx⟩
  have hcov : ∀ x ∈ D, ∃ k, x ∈ A k := fun x hx => by
    obtain ⟨W, i, ⟨k, hk⟩, hxW⟩ := hsurj.imageSieve_mem s x hx
    exact ⟨k, W, leOfHom i, hxW, hk.symm⟩
  have hdisj : ∀ k k' x, x ∈ A k → x ∈ A k' → k = k' := by
    rintro k k' x ⟨W, h, hx, hW⟩ ⟨W', h', hx', hW'⟩
    have h1 : η.app (op (W ⊓ W')) k = η.app (op (W ⊓ W')) k' := by
      rw [← hnat inf_le_left k, ← hnat inf_le_right k', ← hW, ← hW']
      change (F.obj.map _ ≫ F.obj.map _) s = (F.obj.map _ ≫ F.obj.map _) s
      rw [← F.obj.map_comp, ← F.obj.map_comp]
      rfl
    obtain ⟨V, i, hV, -⟩ := hinj.equalizerSieve_mem (X := op (W ⊓ W')) (k : K) k' h1 x ⟨hx, hx'⟩
    exact hV
  obtain ⟨x₀, hx₀⟩ := hD.nonempty
  obtain ⟨k, hk⟩ := hcov x₀ hx₀
  have hall : ∀ x ∈ D, x ∈ A k := fun x hx => by
    by_contra hxk
    obtain ⟨y, -, hy, hy'⟩ := hD.isPreconnected (A k) (⋃ k' ∈ {k' | k' ≠ k}, A k') (hA k)
      (isOpen_biUnion fun k' _ => hA k') (fun y hy => by
        obtain ⟨k', hk'⟩ := hcov y hy
        by_cases h : k' = k
        · exact .inl (h ▸ hk')
        · exact .inr (Set.mem_biUnion h hk')) ⟨x₀, hx₀, hk⟩ (by
        obtain ⟨k', hk'⟩ := hcov x hx
        exact ⟨x, hx, Set.mem_biUnion (show k' ≠ k from fun h => hxk (h ▸ hk')) hk'⟩)
    obtain ⟨k', h1, h2⟩ := Set.mem_iUnion₂.1 hy'
    exact h1 (hdisj _ _ y h2 hy)
  refine ⟨η.app (op ⊤) k, (hnat le_top k).trans ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' F (fun x : D => (hall x.val x.property).choose) D
    (fun x => homOfLE (hall x.val x.property).choose_spec.choose)
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, (hall x hx).choose_spec.choose_spec.1⟩) _ _ fun x => ?_
  exact (hnat _ k).trans (hall x.val x.property).choose_spec.choose_spec.2.symm

/-- The predicate “`f` is the restriction to `U` of a function meromorphic in normal form at each
point of `U`”. -/
def meroPredicate : TopCat.LocalPredicate (X := TopCat.of ℂ) fun _ => ℂ where
  pred {U} f := ∀ x : U, ∃ g : ℂ → ℂ, MeromorphicNFAt g x.val ∧
    ∃ V : Opens (TopCat.of ℂ), x.val ∈ V ∧ ∀ y : U, y.val ∈ V → f y = g y.val
  res {U V} i f hf x := by
    obtain ⟨g, hg, W, hW, h⟩ := hf ⟨x.val, leOfHom i x.property⟩
    exact ⟨g, hg, W, hW, fun y hy => h ⟨y.val, leOfHom i y.property⟩ hy⟩
  locality {U} f hf x := by
    obtain ⟨V, hxV, i, h⟩ := hf x
    obtain ⟨g, hg, W, hW, h'⟩ := h ⟨x.val, hxV⟩
    exact ⟨g, hg, W ⊓ V, ⟨hW, hxV⟩, fun y hy => h' ⟨y.val, hy.2⟩ hy.1⟩

/-- The sheaf of meromorphic functions on `ℂ`, each being given by its normal form. -/
def meroSheaf : TopCat.Sheaf Type (TopCat.of ℂ) := TopCat.subsheafToTypes meroPredicate

/-- No function meromorphic at `0` has the square `z` near `0`. -/
lemma sq_ne_id {f : ℂ → ℂ} (hf : MeromorphicAt f 0) : ¬ (f ^ 2 =ᶠ[𝓝[≠] 0] id) := fun h => by
  have h1 := meromorphicOrderAt_congr h
  rw [meromorphicOrderAt_id, meromorphicOrderAt_pow hf] at h1
  cases h2 : meromorphicOrderAt f 0 with
  | top => rw [h2] at h1; exact absurd h1 (by decide)
  | coe n =>
    rw [h2] at h1
    have h3 : (2 : ℤ) * n = 1 := WithTop.coe_injective h1
    omega

/-- URU5jgTvjhU-22934 (6:22:14) [prop], second clause: the sheaf of the meromorphic functions on
`ℂ` is not a constant sheaf, even as a sheaf of sets. -/
@[buffalo "URU5jgTvjhU-22934"]
theorem meroSheaf_not_constant (K : Type) :
    IsEmpty (meroSheaf ≅
      (constantSheaf (Opens.grothendieckTopology (TopCat.of ℂ)) Type).obj K) := by
  refine ⟨fun e => ?_⟩
  let D : Opens (TopCat.of ℂ) := ⟨Metric.ball (1 : ℂ) 1, Metric.isOpen_ball⟩
  have hD : IsConnected (D : Set (TopCat.of ℂ)) :=
    (convex_ball (1 : ℂ) 1).isConnected (Metric.nonempty_ball.2 one_pos)
  have hslit : ∀ z ∈ Metric.ball (1 : ℂ) 1, z ∈ Complex.slitPlane := fun z hz =>
    Complex.ball_one_subset_slitPlane hz
  have hpow : ∀ z ∈ Metric.ball (1 : ℂ) 1, AnalyticAt ℂ (fun z : ℂ => z ^ (2⁻¹ : ℂ)) z :=
    fun z hz => analyticAt_id.cpow analyticAt_const (hslit z hz)
  let r : meroSheaf.obj.obj (op D) := ⟨fun z : D => (z.val : ℂ) ^ (2⁻¹ : ℂ), fun x =>
    ⟨_, (hpow x.val x.property).meromorphicNFAt, D, x.property, fun _ _ => rfl⟩⟩
  obtain ⟨t, ht⟩ : ∃ t : meroSheaf.obj.obj (op ⊤),
      meroSheaf.obj.map (homOfLE (le_top : D ≤ ⊤)).op t = r := by
    obtain ⟨t, ht⟩ := constantSheaf_map_surjective K D hD (e.hom.hom.app (op D) r)
    refine ⟨e.inv.hom.app _ t, ?_⟩
    have h1 := ConcreteCategory.congr_hom (e.inv.hom.naturality (homOfLE (le_top : D ≤ ⊤)).op) t
    refine h1.symm.trans ((congrArg (e.inv.hom.app (op D)) ht).trans ?_)
    exact congrArg (fun k : meroSheaf ⟶ meroSheaf => k.hom.app (op D) r) e.hom_inv_id
  let f : ℂ → ℂ := fun z => t.val ⟨z, trivial⟩
  have hf : ∀ z, MeromorphicAt f z := fun z => by
    obtain ⟨g, hg, V, hV, h⟩ := t.property ⟨z, trivial⟩
    refine hg.meromorphicAt.congr (Filter.EventuallyEq.symm ?_)
    exact (Filter.eventually_of_mem (V.isOpen.mem_nhds hV)
      fun y hy => h ⟨y, trivial⟩ hy : f =ᶠ[𝓝 z] g).filter_mono nhdsWithin_le_nhds
  have hsq : ∀ z ∈ Metric.ball (1 : ℂ) 1, f z ^ 2 = z := fun z hz => by
    have h1 : f z = z ^ (2⁻¹ : ℂ) := congrFun (congrArg Subtype.val ht) ⟨z, hz⟩
    rw [h1]
    exact Complex.cpow_nat_inv_pow z two_ne_zero
  let g : ℂ → ℂ := f ^ 2 - id
  have hg : MeromorphicOn g Set.univ := fun z _ => ((hf z).pow 2).sub (analyticAt_id.meromorphicAt)
  have h1 : meromorphicOrderAt g 1 = ⊤ := meromorphicOrderAt_eq_top_iff.2
    ((Filter.eventually_of_mem (Metric.ball_mem_nhds 1 one_pos)
      fun z hz => sub_eq_zero.2 (hsq z hz) : ∀ᶠ z in 𝓝 (1 : ℂ), g z = 0).filter_mono
        nhdsWithin_le_nhds)
  have h2 := hg.meromorphicOrderAt_eq_top_of_isPreconnected (y := 0) isPreconnected_univ trivial
    trivial h1
  rw [meromorphicOrderAt_eq_top_iff] at h2
  exact sq_ne_id (hf 0) (h2.mono fun z hz => sub_eq_zero.1 hz)

end

end Buffalo.Topos.Rational
