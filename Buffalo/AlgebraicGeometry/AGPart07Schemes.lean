/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07a
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: reduced subschemes, immersions, limits of connected schemes

Four entries of `docs/buffalo-ag/index.tex` which `AGPart07a` proves in an affine form, for
arbitrary schemes.

## Main results

* `Buffalo.AG.Part07.prop_23161_scheme`: the ideal of the sections vanishing on a closed subset, and
  the reduced subscheme structure.
* `Buffalo.AG.Part07.prop_22896_reduced`: surjective immersions with target `Y` which are not
  isomorphisms exist if and only if `Y` is not reduced.
* `Buffalo.AG.Part07.prop_23353_scheme`, `Buffalo.AG.Part07.cex_23353`: immersions which are open
  maps.
* `Buffalo.AG.Part07.prop_23618_iff`: characterization of coherent (quasi-compact and
  quasi-separated) schemes.
* `Buffalo.AG.Part07.prop_21188_scheme`: a cofiltered limit of connected schemes affine over a
  quasi-compact and quasi-separated scheme is connected.

## Implementation notes

The entry 21188 supposes only that `X` is quasi-compact. The statement is then false. Let `V` be a
valuation ring whose maximal ideal `m` is the union of an increasing sequence of primes `p_n ≠ m`,
and `X` the scheme obtained by gluing two copies of `Spec V` along the complement of the closed
point (which is not quasi-compact, so `X` is not quasi-separated). The closure `Z_n` in `X` of the
point `p_n` is irreducible and `Z_n ⟶ X` is a closed immersion, but the limit of the `Z_n` is their
intersection, which consists of the two closed points. This counterexample is not formalised here.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (5:53:08 to 6:33:38)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace Buffalo.AG.Part07

variable {X Y : Scheme.{u}}

/-- Oqhr-Gt66es-23161 (6:26:01) [prop] Let `T` be a closed subset of `X`. The sections vanishing at
every point of `T` form a quasi-coherent ideal `J_T`; it is the largest ideal defining `T`, and
`V(J_T)` is the unique reduced closed subscheme with underlying space `T`. -/
@[buffalo "Oqhr-Gt66es-23161"]
theorem prop_23161_scheme (T : Closeds X) :
    ∃ J : X.IdealSheafData,
      (∀ (U : X.affineOpens) (s : Γ(X, U)),
        s ∈ J.ideal U ↔ ∀ x ∈ T, x ∈ U.val → x ∉ X.basicOpen s) ∧
      J.support = T ∧ (∀ I : X.IdealSheafData, I.support = T → I ≤ J) ∧
      IsReduced J.subscheme ∧
      ∀ I : X.IdealSheafData, I.support = T → IsReduced I.subscheme → I = J := by
  refine ⟨.vanishingIdeal T, fun U s => ?_, ?_, fun I hI => ?_, 
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal T, fun I hI _ =>
    Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme I T hI⟩
  · change s ∈ PrimeSpectrum.vanishingIdeal (U.property.fromSpec ⁻¹' T) ↔ _
    rw [PrimeSpectrum.mem_vanishingIdeal]
    have key : ∀ p : Spec Γ(X, U), s ∈ p.asIdeal ↔ U.property.fromSpec p ∉ X.basicOpen s := by
      intro p
      have h := U.property.fromSpec_preimage_basicOpen s
      have h' : U.property.fromSpec p ∈ X.basicOpen s ↔ p ∈ PrimeSpectrum.basicOpen s := by
        rw [← h]; rfl
      rw [h']
      exact (not_not (a := s ∈ p.asIdeal)).symm
    constructor
    · intro H x hx hxU
      obtain ⟨p, rfl⟩ : x ∈ Set.range U.property.fromSpec := by
        rwa [U.property.range_fromSpec]
      exact (key p).1 (H p hx)
    · intro H p hp
      refine (key p).2 (H _ hp ?_)
      have := Set.mem_range_self (f := U.property.fromSpec) p
      rwa [U.property.range_fromSpec] at this
  · exact Closeds.ext (Scheme.IdealSheafData.coe_support_vanishingIdeal T)
  · exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.1 hI.ge

/-- A scheme whose nilradical is zero is reduced. -/
theorem isReduced_iff_nilradical_eq_bot (X : Scheme.{u}) : IsReduced X ↔ X.nilradical = ⊥ := by
  refine ⟨fun _ => X.nilradical_eq_bot, fun h => ?_⟩
  have : IsIso X.nilradical.subschemeι := (Scheme.isIso_subschemeι_iff_eq_bot _).2 h
  have : IsReduced X.nilradical.subscheme := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_top]
    exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  exact isReduced_of_isOpenImmersion (inv X.nilradical.subschemeι)

theorem surjective_nilradical_subschemeι (X : Scheme.{u}) :
    Surjective X.nilradical.subschemeι := by
  refine ⟨fun x => ?_⟩
  have : x ∈ Set.range X.nilradical.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, X.support_nilradical]
    trivial
  exact this

/-- Oqhr-Gt66es-22896 (6:21:36) [prop] A surjective immersion is an open immersion if and only if
it is an isomorphism (`prop_22896`), and there exist surjective immersions with target `Y` which are
not isomorphisms if and only if `Y` is not reduced. -/
@[buffalo "Oqhr-Gt66es-22896"]
theorem prop_22896_reduced (Y : Scheme.{u}) :
    (∀ (X : Scheme.{u}) (f : X ⟶ Y), IsImmersion f → Surjective f →
        (IsOpenImmersion f ↔ IsIso f)) ∧
      ((∃ (X : Scheme.{u}) (f : X ⟶ Y), IsImmersion f ∧ Surjective f ∧ ¬ IsIso f) ↔
        ¬ IsReduced Y) := by
  refine ⟨fun X f _ _ => ⟨fun _ => (isIso_iff_isOpenImmersion_and_surjective f).2 ⟨‹_›, ‹_›⟩,
    fun _ => inferInstance⟩, ?_, fun h => ?_⟩
  · rintro ⟨X, f, _, _, hf⟩ _
    have : IsClosedImmersion f := .of_isPreimmersion f (by
      rw [f.surjective.range_eq]; exact isClosed_univ)
    exact hf (isIso_of_isClosedImmersion_of_surjective f)
  · refine ⟨_, Y.nilradical.subschemeι, inferInstance, surjective_nilradical_subschemeι Y,
      fun h' => h ?_⟩
    exact (isReduced_iff_nilradical_eq_bot Y).2 ((Scheme.isIso_subschemeι_iff_eq_bot _).1 h')

/-- Oqhr-Gt66es-23353 (6:29:13) [prop] An immersion `f : X ⟶ Y` whose underlying map is open is a
closed immersion, defined by a nil ideal, into an open subscheme `U` of `Y` (its image). -/
@[buffalo "Oqhr-Gt66es-23353"]
theorem prop_23353_scheme (f : X ⟶ Y) [IsImmersion f] (hf : IsOpenMap f) :
    ∃ (U : Y.Opens) (j : X ⟶ U), j ≫ U.ι = f ∧ (U : Set Y) = Set.range f ∧ IsClosedImmersion j ∧
      j.ker ≤ U.toScheme.nilradical := by
  let U : Y.Opens := ⟨Set.range f, hf.isOpen_range⟩
  let j : X ⟶ U := IsOpenImmersion.lift U.ι f (by rw [Scheme.Opens.range_ι]; rfl)
  have hj : j ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have : IsImmersion (j ≫ U.ι) := by rw [hj]; infer_instance
  have : IsImmersion j := IsImmersion.of_comp j U.ι
  have hs : Surjective j := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, hx⟩ : U.ι y ∈ Set.range f := by
      have h1 := Set.mem_range_self (f := U.ι) y
      rwa [Scheme.Opens.range_ι] at h1
    refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hj, hx]
  have hc : IsClosedImmersion j := .of_isPreimmersion j (by
    rw [j.surjective.range_eq]; exact isClosed_univ)
  refine ⟨U, j, hj, rfl, hc, ?_⟩
  rw [← Scheme.IdealSheafData.vanishingIdeal_top,
    ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
  intro x _
  exact j.range_subset_ker_support (j.surjective x)

/-- Oqhr-Gt66es-23353 (6:29:13) [prop] (second sentence) An immersion whose underlying map is open
is not an open immersion in general: for every non-reduced `Y`, the immersion of `Y_red` is a
homeomorphism and is not an open immersion; `Y = Spec ℤ/4` is not reduced. -/
@[buffalo "Oqhr-Gt66es-23353"]
theorem cex_23353 :
    (∀ Y : Scheme.{u}, ¬ IsReduced Y →
      IsImmersion Y.nilradical.subschemeι ∧ IsHomeomorph Y.nilradical.subschemeι ∧
        ¬ IsOpenImmersion Y.nilradical.subschemeι) ∧
      ¬ IsReduced (Spec (.of (ZMod 4))) := by
  refine ⟨fun Y hY => ⟨inferInstance, ?_, fun h => hY ?_⟩, fun h => ?_⟩
  · have := surjective_nilradical_subschemeι Y
    exact (isHomeomorph_iff_continuous_isClosedMap_bijective).2 ⟨Scheme.Hom.continuous _,
      Y.nilradical.subschemeι.isClosedEmbedding.isClosedMap,
      Y.nilradical.subschemeι.isClosedEmbedding.injective, Y.nilradical.subschemeι.surjective⟩
  · have := surjective_nilradical_subschemeι Y
    have : IsIso Y.nilradical.subschemeι := (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨h, this⟩
    exact (isReduced_iff_nilradical_eq_bot Y).2 ((Scheme.isIso_subschemeι_iff_eq_bot _).1 this)
  · have h1 : _root_.IsReduced (ZMod 4) := (affine_isReduced_iff _).1 h
    have h2 : IsNilpotent (2 : ZMod 4) := ⟨2, by decide⟩
    exact absurd h2.eq_zero (by decide)

/-- Oqhr-Gt66es-23618 (6:33:38) [prop] A scheme is coherent (quasi-compact and quasi-separated) if
and only if it is a finite union of affine open sets `X_i` whose intersections `X_i ∩ X_j` are
quasi-compact. -/
@[buffalo "Oqhr-Gt66es-23618"]
theorem prop_23618_iff (X : Scheme.{u}) :
    (CompactSpace X ∧ QuasiSeparatedSpace X) ↔
      ∃ s : Finset X.affineOpens, (⋃ U ∈ s, (U : Set X)) = Set.univ ∧
        ∀ U ∈ s, ∀ V ∈ s, IsCompact ((U : Set X) ∩ V) := by
  refine ⟨fun ⟨_, _⟩ => prop_23618 X, ?_⟩
  rintro ⟨s, hs, hc⟩
  refine ⟨⟨hs ▸ s.isCompact_biUnion fun U _ => U.property.isCompact⟩, ?_⟩
  -- a compact open subset is a finite union of compact open subsets lying in the `X_i`
  have key : ∀ V : Set X, IsOpen V → IsCompact V → ∀ T : Set X,
      (∀ W : Set X, IsOpen W → IsCompact W → W ⊆ V → (∃ U ∈ s, W ⊆ (U : Set X)) →
        IsCompact (W ∩ T)) → IsCompact (V ∩ T) := by
    intro V hV hVc T hT
    have hx : ∀ x : V, ∃ W : X.Opens, IsCompact (W : Set X) ∧ x.val ∈ W ∧ (W : Set X) ⊆ V ∧
        ∃ U ∈ s, (W : Set X) ⊆ (U : Set X) := by
      intro x
      obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.1 (hs.ge (Set.mem_univ x.val))
      obtain ⟨W, hW, hxW, hWs⟩ := exists_isAffineOpen_mem_and_subset (x := x.val)
        (U := U.val ⊓ ⟨V, hV⟩) ⟨hxU, x.property⟩
      exact ⟨W, hW.isCompact, hxW, fun _ h => (hWs h).2, U, hU, fun _ h => (hWs h).1⟩
    choose W hWc hxW hWV hWU using hx
    obtain ⟨t, ht⟩ := hVc.elim_finite_subcover (fun x => (W x : Set X)) (fun x => (W x).isOpen)
      fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxW _⟩
    have : V ∩ T = ⋃ x ∈ t, (W x : Set X) ∩ T := by
      refine subset_antisymm (fun x ⟨hx, hxT⟩ => ?_) (Set.iUnion₂_subset fun x _ =>
        Set.inter_subset_inter_left _ (hWV x))
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact Set.mem_iUnion₂.2 ⟨y, hy, hxy, hxT⟩
    rw [this]
    exact t.isCompact_biUnion fun x _ => hT _ (W x).isOpen (hWc x) (hWV x) (hWU x)
  refine ⟨fun V₁ V₂ h₁ h₁c h₂ h₂c => key V₁ h₁ h₁c V₂ ?_⟩
  rintro W₁ hW₁ hW₁c - ⟨U₁, hU₁, hWU₁⟩
  rw [Set.inter_comm]
  refine key V₂ h₂ h₂c W₁ ?_
  rintro W₂ hW₂ hW₂c - ⟨U₂, hU₂, hWU₂⟩
  have hq₁ := U₁.property.isQuasiSeparated
  have hq₂ := U₂.property.isQuasiSeparated
  have ho := U₁.val.isOpen.inter U₂.val.isOpen
  have h3 := hq₁ _ _ hWU₁ hW₁ hW₁c Set.inter_subset_left ho (hc _ hU₁ _ hU₂)
  have h4 := hq₂ _ _ hWU₂ hW₂ hW₂c Set.inter_subset_right ho (hc _ hU₁ _ hU₂)
  have h5 := hq₁ _ _ (Set.inter_subset_right.trans Set.inter_subset_left) (hW₂.inter ho) h4
    hWU₁ hW₁ hW₁c
  convert h5 using 1
  ext x
  exact ⟨fun ⟨a, b⟩ => ⟨⟨a, hWU₁ b, hWU₂ a⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩

/-- Oqhr-Gt66es-21188 (5:53:08) [prop] Let `X` be a quasi-compact and quasi-separated scheme. A
filtered projective limit of connected schemes affine over `X` is connected.

The entry asks only that `X` be quasi-compact, which is not enough: see the module docstring. -/
@[buffalo "Oqhr-Gt66es-21188"]
theorem prop_21188_scheme {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] (p : D ⟶ (Functor.const I).obj X)
    [∀ i, IsAffineHom (p.app i)] [∀ i, ConnectedSpace (D.obj i)] (c : Cone D) (hc : IsLimit c) :
    ConnectedSpace c.pt := by
  have haff : ∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f) := fun {i j} f => by
    have h : D.map f ≫ p.app j = p.app i := (p.naturality f).trans (Category.comp_id _)
    have : IsAffineHom (D.map f ≫ p.app j) := h ▸ inferInstance
    exact MorphismProperty.of_postcomp (W' := @IsSeparated) _ (D.map f) (p.app j)
      (inferInstanceAs (IsSeparated (p.app j))) this
  have : ∀ i, CompactSpace (D.obj i) := fun i =>
    QuasiCompact.compactSpace_of_compactSpace (Y := X) (p.app i)
  have : ∀ i, QuasiSeparatedSpace (D.obj i) := fun i =>
    quasiSeparatedSpace_of_quasiSeparated (Y := X) (p.app i)
  have := Scheme.compactSpace_of_isLimit D c hc
  have hne := Scheme.nonempty_of_isLimit D c hc
  refine { toNonempty := hne, isPreconnected_univ := fun U V hU hV hUV hUn hVn => ?_ }
  by_contra hemp
  rw [Set.univ_inter] at hUn hVn hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hUV' : U ∪ V = Set.univ := Set.eq_univ_of_univ_subset hUV
  have hcl : ∀ {A B : Set c.pt}, IsOpen B → A ∪ B = Set.univ → A ∩ B = ∅ → IsCompact A :=
    fun {A B} hB h1 h2 => by
      have : A = Bᶜ := subset_antisymm (Set.disjoint_iff_inter_eq_empty.2 h2).subset_compl_right
        fun x hx => (h1.ge (Set.mem_univ x)).resolve_right hx
      exact this ▸ hB.isClosed_compl.isCompact
  have hUc := hcl hV hUV' hemp
  have hVc := hcl hU (Set.union_comm U V ▸ hUV') (Set.inter_comm U V ▸ hemp)
  obtain ⟨i, U₀, hU₀, hU₀'⟩ := exists_preimage_eq D c hc ⟨U, hU⟩ hUc
  obtain ⟨j, V₀, hV₀, hV₀'⟩ := exists_preimage_eq D c hc ⟨V, hV⟩ hVc
  obtain ⟨k, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs i j
  let U₁ := D.map a ⁻¹ᵁ U₀
  let V₁ := D.map b ⁻¹ᵁ V₀
  have hU₁ : c.π.app k ⁻¹ᵁ U₁ = ⟨U, hU⟩ := by
    rw [← hU₀', ← Scheme.Hom.comp_preimage, c.w]
  have hV₁ : c.π.app k ⁻¹ᵁ V₁ = ⟨V, hV⟩ := by
    rw [← hV₀', ← Scheme.Hom.comp_preimage, c.w]
  have hU₁c : IsCompact (U₁ : Set (D.obj k)) :=
    QuasiCompact.isCompact_preimage (f := D.map a) _ U₀.isOpen hU₀
  have hV₁c : IsCompact (V₁ : Set (D.obj k)) :=
    QuasiCompact.isCompact_preimage (f := D.map b) _ V₀.isOpen hV₀
  obtain ⟨l, e, he⟩ := exists_map_eq_top D c hc (U₁ ⊔ V₁) (by
    rw [Scheme.Hom.preimage_sup, hU₁, hV₁]
    exact Opens.ext hUV')
  obtain ⟨m, e', he'⟩ := exists_map_preimage_le_map_preimage D c hc (U := U₁ ⊓ V₁) (V := ⊥)
    (hU₁c.inter_of_isOpen hV₁c U₁.isOpen V₁.isOpen) (by
      rw [Scheme.Hom.preimage_inf, hU₁, hV₁]
      exact hemp.le)
  obtain ⟨n, f, f', -⟩ := IsCofilteredOrEmpty.cone_objs l m
  obtain ⟨n', h, hh⟩ := IsCofilteredOrEmpty.cone_maps (f ≫ e) (f' ≫ e')
  let q := h ≫ f ≫ e
  have hq : q = h ≫ f' ≫ e' := hh
  have h1 : (D.map q ⁻¹ᵁ U₁ : Set (D.obj n')) ∪ (D.map q ⁻¹ᵁ V₁ : Set (D.obj n')) = Set.univ := by
    refine Set.eq_univ_of_univ_subset fun x _ => ?_
    have : D.map (h ≫ f) x ∈ D.map e ⁻¹ᵁ (U₁ ⊔ V₁) := he ▸ trivial
    change D.map e (D.map (h ≫ f) x) ∈ U₁ ⊔ V₁ at this
    rwa [← Scheme.Hom.comp_apply, ← D.map_comp, Category.assoc] at this
  have h2 : ∀ x : D.obj n', D.map q x ∈ U₁ → D.map q x ∈ V₁ → False := by
    intro x hx hx'
    have h3 : D.map q x = D.map e' (D.map (h ≫ f') x) := by
      rw [← Scheme.Hom.comp_apply, ← D.map_comp, Category.assoc, ← hq]
    rw [h3] at hx hx'
    exact he' (show D.map (h ≫ f') x ∈ D.map e' ⁻¹ᵁ (U₁ ⊓ V₁) from ⟨hx, hx'⟩)
  have hpt : ∀ x : c.pt, D.map q (c.π.app n' x) = c.π.app k x := fun x => by
    rw [← Scheme.Hom.comp_apply, c.w]
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨y, hy⟩ := hVn
  obtain ⟨z, -, hz, hz'⟩ := (isPreconnected_univ (α := D.obj n')) _ _ (D.map q ⁻¹ᵁ U₁).isOpen
    (D.map q ⁻¹ᵁ V₁).isOpen h1.ge
    ⟨c.π.app n' x, trivial, by
      change D.map q (c.π.app n' x) ∈ U₁
      rw [hpt]
      exact hU₁.ge hx⟩
    ⟨c.π.app n' y, trivial, by
      change D.map q (c.π.app n' y) ∈ V₁
      rw [hpt]
      exact hV₁.ge hy⟩
  exact h2 z hz hz'

end Buffalo.AG.Part07
