/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.FiniteLimitStructures
public import Buffalo.Topology.SoberSheaves
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
import Grothendieck.Attr

/-!
# Buffalo, topos theory: examples and counterexamples on sheaves of sets

## Main results

* `contMDiffSheaf`: the sheaf of maps of class `C^n` between manifolds, `n ≤ ∞` or `n = ω`;
* `closedSubsets`: the sheaf of the closed subsets of the open sets of a space;
* `coequalizer_not_sheaf`, `filteredColimit_not_sheaf`: the sheaves of sets are not stable in the
  presheaves under coequalizers, nor under filtered colimits;
* `pushforward_not_epi`: `f_*` does not preserve epimorphisms, for `f : ℝ → pt`;
* `piComparison_stalk_not_isIso`: the arrow from the stalk of a product to the product of the
  stalks is not an isomorphism in general.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Buffalo.Topos.Examples

open Buffalo.Topos Buffalo.Topos.Torsor Buffalo.Topos.Field

/-! ### Differentiable and analytic maps -/

section Manifolds

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners 𝕜 EM HM)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (n : ℕ∞ω)
  (M : Type u) [TopologicalSpace M] [ChartedSpace HM M]
  (N : Type u) [TopologicalSpace N] [ChartedSpace H N]

/-- URU5jgTvjhU-1643 (0:27:23) [ex] The sheaf on the manifold `M` of the maps of class `C^n` to
the manifold `N`; for `n = ω` it is the sheaf of analytic maps. -/
@[buffalo "URU5jgTvjhU-1643"]
def contMDiffSheaf : TopCat.Sheaf (Type u) (TopCat.of M) :=
  (contDiffWithinAt_localInvariantProp (I := IM) (I' := I) n).sheaf M N

/-- The sections of `contMDiffSheaf` over `U` are the maps `U → N` of class `C^n`. -/
@[buffalo "URU5jgTvjhU-1643"]
theorem contMDiffSheaf_sections (U : (Opens (TopCat.of M))ᵒᵖ) :
    (contMDiffSheaf IM I n M N).presheaf.obj U = {f : U.unop → N // ContMDiff IM I n f} := rfl

end Manifolds

/-! ### Closed subsets -/

section Closed

variable (X : TopCat.{u})

/-- The local predicate « the subset `{x | f x}` of `U` is closed in `U` ». -/
def closedPredicate : TopCat.LocalPredicate fun _ : X => Prop where
  pred {U} f := IsClosed {x : U | f x}
  res {U V} i f h := h.preimage (continuous_inclusion (leOfHom i))
  locality {U} f w := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨V, hxV, i, hV⟩ := w x
    have h1 : Topology.IsOpenEmbedding (Set.inclusion (leOfHom i)) :=
      Opens.isOpenEmbedding_of_le (leOfHom i)
    have h2 := h1.isOpenMap _ hV.isOpen_compl
    refine Filter.mem_of_superset (h2.mem_nhds ⟨⟨x, hxV⟩, hx, rfl⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy

/-- URU5jgTvjhU-2164 (0:36:04) [ex] The sheaf `U ↦ {closed subsets of U}`, with restriction by
intersection; it is a subsheaf of the sheaf of all subsets. -/
@[buffalo "URU5jgTvjhU-2164"]
def closedSubsets : TopCat.Sheaf (Type u) X := TopCat.subsheafToTypes (closedPredicate X)

end Closed

/-! ### Colimits of sheaves in the presheaves -/

section Colimits

/-- URU5jgTvjhU-6469 (1:47:49) [cex] The sheaves of sets are not stable under coequalizers in the
category of presheaves. -/
@[buffalo "URU5jgTvjhU-6469"]
theorem coequalizer_not_sheaf : ∃ (R F : TopCat.Sheaf Type (TopCat.of ℝ)) (a b : R ⟶ F)
    (c : Cofork a.hom b.hom), Nonempty (IsColimit c) ∧ ¬ TopCat.Presheaf.IsSheaf c.pt := by
  obtain ⟨F, G, φ, hφ, hs⟩ := Part01.epi_not_surjective_global
  let a : pullback φ φ ⟶ F := pullback.fst φ φ
  let b : pullback φ φ ⟶ F := pullback.snd φ φ
  refine ⟨pullback φ φ, F, a, b, Cofork.ofπ _ (coequalizer.condition a.hom b.hom),
    ⟨coequalizerIsCoequalizer a.hom b.hom⟩, fun hc => hs ?_⟩
  let π := coequalizer.π a.hom b.hom
  have hw : a.hom ≫ φ.hom = b.hom ≫ φ.hom :=
    congrArg (fun k => k.hom) (pullback.condition (f := φ) (g := φ))
  let ψ : coequalizer a.hom b.hom ⟶ G.obj := coequalizer.desc φ.hom hw
  have hπψ : π ≫ ψ = φ.hom := coequalizer.π_desc _ _
  have hsurj (U : (Opens (TopCat.of ℝ))ᵒᵖ) : Function.Surjective (π.app U) :=
    (epi_iff_surjective _).1 inferInstance
  have hmono (U : (Opens (TopCat.of ℝ))ᵒᵖ) : Function.Injective (ψ.app U) := by
    intro x y hxy
    obtain ⟨s, rfl⟩ := hsurj U x
    obtain ⟨t, rfl⟩ := hsurj U y
    have h1 (z : F.obj.obj U) : ψ.app U (π.app U z) = φ.hom.app U z :=
      ConcreteCategory.congr_hom (congrArg (fun k => NatTrans.app k U) hπψ) z
    have h2 : φ.hom.app U s = φ.hom.app U t := (h1 s).symm.trans (hxy.trans (h1 t))
    have : PreservesLimitsOfSize.{0, 0} (Structure.secAt (TopCat.of ℝ) U.unop) :=
      Structure.preservesLimits_secAt U.unop
    have h3 := (IsPullback.of_hasPullback φ φ).map (Structure.secAt (TopCat.of ℝ) U.unop)
    obtain ⟨r, hr₁, hr₂⟩ : ∃ r : (pullback φ φ).obj.obj U, a.hom.app U r = s ∧
        b.hom.app U r = t := Types.exists_of_isPullback h3 s t h2
    rw [← hr₁, ← hr₂]
    exact ConcreteCategory.congr_hom
      (congrArg (fun k => NatTrans.app k U) (coequalizer.condition a.hom b.hom)) r
  let C : TopCat.Sheaf Type (TopCat.of ℝ) := ⟨coequalizer a.hom b.hom, hc⟩
  let π' : F ⟶ C := ObjectProperty.homMk π
  let ψ' : C ⟶ G := ObjectProperty.homMk ψ
  have h1 : π' ≫ ψ' = φ := ObjectProperty.hom_ext _ hπψ
  have h2 : Mono ψ' := (Sheaf.Hom.mono_iff_presheaf_mono _ _ _).2
    ((NatTrans.mono_iff_mono_app _).2 fun U => (mono_iff_injective _).2 (hmono U))
  have h3 : Epi ψ' := by
    have : Epi (π' ≫ ψ') := h1 ▸ hφ
    exact epi_of_epi π' ψ'
  have h4 : IsIso ψ' := isIso_of_mono_of_epi ψ'
  have h5 : IsIso ψ := inferInstanceAs (IsIso ((TopCat.Sheaf.forget _ _).map ψ'))
  have h6 : Function.Surjective (ψ.app (op ⊤)) := ((isIso_iff_bijective _).1 inferInstance).2
  intro z
  obtain ⟨y, rfl⟩ := h6 z
  obtain ⟨x, rfl⟩ := hsurj _ y
  exact ⟨x, (ConcreteCategory.congr_hom (congrArg (fun k => NatTrans.app k (op ⊤)) hπψ) x).symm⟩

/-- The local predicate « `f ≤ n` » on the functions to `ℕ`. -/
def boundPredicate (n : ℕ) : TopCat.LocalPredicate fun _ : TopCat.of ℕ => ℕ where
  pred f := ∀ x, f x ≤ n
  res i f h x := h ⟨x.val, leOfHom i x.property⟩
  locality f w x := by
    obtain ⟨V, hxV, i, h⟩ := w x
    exact h ⟨x, hxV⟩

/-- The presheaf of bounded functions to `ℕ`. -/
def boundedPresheaf : TopCat.Presheaf Type (TopCat.of ℕ) where
  obj U := {f : U.unop → ℕ // ∃ n, ∀ x, f x ≤ n}
  map i := ↾fun f => ⟨fun x => f.val ⟨x.val, leOfHom i.unop x.property⟩,
    f.property.imp fun _ h x => h _⟩

/-- The increasing sequence of the sheaves of the functions `≤ n` to `ℕ`. -/
def boundSheaves : ℕ ⥤ TopCat.Sheaf Type (TopCat.of ℕ) where
  obj n := TopCat.subsheafToTypes (boundPredicate n)
  map {n m} i := ObjectProperty.homMk
    { app _ := ↾fun f => ⟨f.val, fun x => (f.property x).trans (leOfHom i)⟩ }

/-- The union of the sheaves of the functions `≤ n`, in the category of presheaves. -/
def boundCocone : Cocone (boundSheaves ⋙ TopCat.Sheaf.forget Type (TopCat.of ℕ)) where
  pt := boundedPresheaf
  ι := { app n := { app _ := ↾fun f => ⟨f.val, n, f.property⟩ } }

/-- URU5jgTvjhU-6469 (1:47:49) [cex] The sheaves of sets are not stable under filtered colimits in
the category of presheaves: on the discrete space `ℕ`, the union of the sheaves of the functions
`≤ n` to `ℕ` is the presheaf of bounded functions, which is not a sheaf. -/
@[buffalo "URU5jgTvjhU-6469"]
theorem filteredColimit_not_sheaf : Nonempty (IsColimit boundCocone) ∧
    ¬ TopCat.Presheaf.IsSheaf boundCocone.pt := by
  constructor
  · refine ⟨evaluationJointlyReflectsColimits _ fun U => ?_⟩
    refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
    · rintro ⟨f, n, hn⟩
      exact ⟨n, ⟨f, hn⟩, rfl⟩
    · intro n m f g h
      exact ⟨max n m, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _),
        Subtype.ext (show f.val = g.val from
          congrArg (fun k : boundedPresheaf.obj U => k.val) h)⟩
  · intro h
    let U : ℕ → Opens (TopCat.of ℕ) := fun n => ⟨{n}, trivial⟩
    let s : ∀ n, boundedPresheaf.obj (op (U n)) := fun n => ⟨fun _ => n, n, fun _ => le_rfl⟩
    obtain ⟨⟨f, n, hn⟩, hf, -⟩ := h.isSheafUniqueGluing_types (U := U) s (by
      intro i j
      refine Subtype.ext (funext fun x => ?_)
      have h1 : x.val = i := x.property.1
      have h2 : x.val = j := x.property.2
      exact h1.symm.trans h2)
    have h1 := congrArg Subtype.val (hf (n + 1))
    have h2 := congrFun h1 ⟨n + 1, rfl⟩
    have h3 := hn ⟨n + 1, Opens.mem_iSup.2 ⟨n + 1, rfl⟩⟩
    have h4 : f ⟨n + 1, Opens.mem_iSup.2 ⟨n + 1, rfl⟩⟩ = n + 1 := h2
    omega

end Colimits

/-! ### Direct images and stalks -/

/-- URU5jgTvjhU-13162 (3:39:22) [cex] For `f : ℝ → pt`, the functor `f_*`, that is `Γ(ℝ, -)`, does
not preserve epimorphisms. -/
@[buffalo "URU5jgTvjhU-13162"]
theorem pushforward_not_epi (f : TopCat.of ℝ ⟶ TopCat.of PUnit.{1}) :
    ¬ (TopCat.Sheaf.pushforward Type f).PreservesEpimorphisms := by
  intro h
  obtain ⟨F, G, φ, hφ, hs⟩ := Part01.epi_not_surjective_global
  have h1 := h.preserves φ
  rw [Part01.sheaf_epi_iff_local_lift] at h1
  refine hs fun t => ?_
  obtain ⟨V, i, hV, s, hst⟩ := h1 ⊤ t PUnit.unit trivial
  have hV' : V = ⊤ := by ext ⟨⟩; simpa using hV
  subst hV'
  exact ⟨s, hst.trans (ConcreteCategory.congr_hom (G.obj.map_id _) t)⟩

/-- URU5jgTvjhU-24714 (6:51:54) [prop] The canonical arrow `(∏ F_i)_x → ∏ (F_i)_x` is not an
isomorphism in general: at the point `0` of `ℝ` there is a family of sheaves for which it is
not. -/
@[buffalo "URU5jgTvjhU-24714"]
theorem piComparison_stalk_not_isIso : ∃ (ι : Type) (F : ι → TopCat.Sheaf Type (TopCat.of ℝ)),
    ¬ IsIso (piComparison (Sober.stalkAt (X := TopCat.of ℝ) (0 : ℝ)) F) := by
  by_contra! h
  have h1 := (Sober.stalk_products_iff_isolated (X := TopCat.of ℝ) (0 : ℝ)).1 fun ι => by
    refine ⟨⟨fun {K} => ?_⟩⟩
    have := h ι fun i => K.obj ⟨i⟩
    have : PreservesLimit (Discrete.functor fun i => K.obj ⟨i⟩)
        (Sober.stalkAt (X := TopCat.of ℝ) (0 : ℝ)) :=
      PreservesProduct.of_iso_comparison _ _
    exact preservesLimit_of_iso_diagram _ (Discrete.natIso fun i => Iso.refl (K.obj i) :
      (Discrete.functor fun i => K.obj ⟨i⟩) ≅ K)
  exact not_isOpen_singleton (0 : ℝ) h1

end Buffalo.Topos.Examples
