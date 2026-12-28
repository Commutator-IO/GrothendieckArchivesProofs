/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02n
public import Buffalo.AlgebraicGeometry.GroupesPart02Stacks
import Grothendieck.Attr
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedSeparablyClosed

/-!
# Buffalo, algebraic groups, Parts 02 and 03: the étale scheme of connected components

`k` is a field, `Ω` a separable closure of `k`, `π = Gal(Ω/k)`. Entries `3ULFIl_2Wis-4764`, `-4828`,
`-5017`, `-5082`, `-7205`, `-7396`, `-7500`, `-7565` of `docs/buffalo-groupes/index.tex`.

## Main results

* `IsEtalePiZero q`: `q : X → T` makes the étale `k`-scheme `T` the scheme `π₀(X/k)`.
* `exists_piZero`: existence, when the connected components of `X_Ω` are open.
* `IsEtalePiZero.existsUnique_desc`, `IsEtalePiZero.existsUnique_iso`: universal property
  and uniqueness.
* `IsEtalePiZero.prod`, `IsEtalePiZero.baseChange`: products and extensions of the base field.
* `IsEtalePiZero.residueField_largest`: `κ(t)` is the largest étale subalgebra of the functions
  on `X_t`.
* `IsEtalePiZero.exists_grpObj`, `IsEtalePiZero.kernel_eq`, `IsEtalePiZero.quotient`: for a group
  `G`, `π₀(G/k)` is an étale group and the quotient of `G` by its neutral component.

## Implementation notes

Over a separably closed field, a connected scheme is geometrically connected: this comes from the
Lean library of the Stacks project (tag 0363).

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
* [Stacks Project](https://stacks.math.columbia.edu), tag 0363
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory hiding ConnectedComponents ConnectedComponents.mk isIso_iff_bijective
  tensorHom_def
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace TensorProduct Buffalo.Groupes.Part02 Buffalo.Groupes.Part02.EtalePi

universe u

variable {k : Type u} [Field k]

/-! ## Generalities -/

/-- If `g ∘ f` has a property satisfied by open immersions, and `g` is étale, so does `f`. -/
theorem of_comp_etale (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [P.IsMultiplicative] (hP : (@IsOpenImmersion : MorphismProperty Scheme.{u}) ≤ P)
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) [Etale g] (h : P (f ≫ g)) : P f := by
  have : P.HasOfPostcompProperty @Etale :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr fun X Y f hf ↦ by
      have : Etale f := hf
      exact hP _ (inferInstance : IsOpenImmersion (pullback.diagonal f))
  exact P.of_postcomp (W' := @Etale) f g ‹_› h

/-- A base change of `s : X → W`, for `W` over `T` and `S → T`. -/
theorem isPullback_lift_fst {X W T S : Scheme.{u}} (s : X ⟶ W) (p : W ⟶ T) (r : X ⟶ T)
    (hr : s ≫ p = r) (t : S ⟶ T) :
    IsPullback (pullback.fst r t) (pullback.lift (pullback.fst r t ≫ s) (pullback.snd r t) (by
      rw [Category.assoc, hr, pullback.condition])) s (pullback.fst p t) := by
  subst hr
  refine (IsPullback.of_right (h₁₂ := pullback.snd p t) (h₂₂ := p) (v₁₃ := t) ?_ ?_ ?_).flip
  · rw [pullback.lift_snd]
    exact (IsPullback.of_hasPullback _ _).flip
  · rw [pullback.lift_fst]
  · exact (IsPullback.of_hasPullback _ _).flip

/-- A base change of `s : X → W`, on the other side. -/
theorem isPullback_lift_snd {X W T S : Scheme.{u}} (s : X ⟶ W) (p : W ⟶ T) (r : X ⟶ T)
    (hr : s ≫ p = r) (t : S ⟶ T) :
    IsPullback (pullback.snd t r) (pullback.lift (pullback.fst t r) (pullback.snd t r ≫ s) (by
      rw [Category.assoc, hr, pullback.condition])) s (pullback.snd t p) := by
  subst hr
  refine (IsPullback.of_right (h₁₂ := pullback.fst t p) (h₂₂ := p) (v₁₃ := t) ?_ ?_ ?_).flip
  · rw [pullback.lift_fst]
    exact IsPullback.of_hasPullback _ _
  · rw [pullback.lift_snd]
  · exact IsPullback.of_hasPullback _ _

/-- The image of a connected space under a surjective morphism is connected. -/
theorem connectedSpace_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f]
    [ConnectedSpace X] : ConnectedSpace Y :=
  f.surjective.connectedSpace f.continuous

/-! ## The property characterizing the scheme of components -/

/-- `q : X → T` makes `T` the scheme `π₀(X/k)`: `T` is étale over `k` and `q` is surjective with
geometrically connected fibres (Mathlib's `GeometricallyConnected`, which contains the
surjectivity). -/
structure IsEtalePiZero {X T : Over (Spec (.of k))} (q : X ⟶ T) : Prop where
  etale : Etale T.hom
  connected : GeometricallyConnected q.left

/-- If `X → W → T` is geometrically connected and surjective on `W`, with `W` and `T` étale, then
`W ≅ T`. -/
theorem isIso_of_geometricallyConnected {X W T : Over (Spec (.of k))} (s : X ⟶ W) (p : W ⟶ T)
    [Etale W.hom] [Etale T.hom] [Surjective s.left] (h : GeometricallyConnected (s ≫ p).left) :
    IsIso p := by
  let Ω := SeparableClosure k
  have hsp : Surjective (s ≫ p).left := inferInstance
  rw [EtalePi.isIso_iff_bijective Ω]
  constructor
  · intro w₁ w₂ hw
    let t : Spec (.of Ω) ⟶ T.left := (w₁ ≫ p).left
    have ht₁ : w₁.left ≫ p.left = 𝟙 _ ≫ t := (Category.id_comp _).symm
    have ht₂ : w₂.left ≫ p.left = 𝟙 _ ≫ t :=
      (congrArg CommaMorphism.left hw).symm.trans (Category.id_comp _).symm
    let Y : Over (Spec (.of Ω)) := Over.mk (pullback.snd p.left t)
    have hp : Etale p.left := by
      have h1 : Etale (p.left ≫ T.hom) := by rw [Over.w]; infer_instance
      exact MorphismProperty.of_postcomp @Etale (W' := @Etale) p.left T.hom inferInstance h1
    have hY : Etale Y.hom := (inferInstance : Etale (pullback.snd p.left t))
    have h1 : ConnectedSpace ↥(pullback (s ≫ p).left t) :=
      pullback_of_geometrically h.geometrically_connectedSpace Ω t
    have h2 := (isPullback_lift_fst s.left p.left (s ≫ p).left rfl t).flip
    have h3 : Surjective (pullback.lift (pullback.fst (s ≫ p).left t ≫ s.left)
        (pullback.snd (s ≫ p).left t) (by
          rw [Category.assoc, ← Over.comp_left, pullback.condition])) :=
      MorphismProperty.of_isPullback (P := @Surjective) h2.flip ‹_›
    have h4 : ConnectedSpace Y.left := @connectedSpace_of_surjective _ _ _ h3 h1
    have h5 : DiscreteTopology Y.left := discrete_of_etale Y
    have h6 : Subsingleton Y.left := PreconnectedSpace.trivial_of_discrete
    let a₁ : sp Ω Ω ⟶ Y := Over.homMk (pullback.lift w₁.left (𝟙 _) ht₁)
      ((pullback.lift_snd _ _ _).trans (Spec.map_id _).symm)
    let a₂ : sp Ω Ω ⟶ Y := Over.homMk (pullback.lift w₂.left (𝟙 _) ht₂)
      ((pullback.lift_snd _ _ _).trans (Spec.map_id _).symm)
    obtain ⟨σ, hσ⟩ := (under_eq_iff Y a₁ a₂).mp (Subsingleton.elim _ _)
    have h7 : σ = 1 := AlgEquiv.ext fun x ↦ σ.commutes x
    rw [h7, one_smul] at hσ
    ext : 1
    have h8 : pullback.lift w₂.left (𝟙 _) ht₂ = pullback.lift w₁.left (𝟙 _) ht₁ :=
      congrArg CommaMorphism.left hσ
    have h9 := congr($h8 ≫ pullback.fst _ _)
    rw [pullback.lift_fst, pullback.lift_fst] at h9
    exact h9.symm
  · intro t
    obtain ⟨x, hx⟩ := (s ≫ p).left.surjective (under t)
    obtain ⟨w, hw⟩ := under_surjective Ω W (s.left x)
    have h1 : under t = under (w ≫ p) := by
      rw [under_comp, hw, ← hx]
      rfl
    obtain ⟨σ, hσ⟩ := (under_eq_iff T t (w ≫ p)).mp h1
    exact ⟨σ • w, by dsimp only; rw [smul_comp, hσ]⟩

namespace IsEtalePiZero

variable {X T : Over (Spec (.of k))} {q : X ⟶ T}

/-- `X → π₀(X/k)` is universally open. -/
theorem universallyOpen (hq : IsEtalePiZero q) : UniversallyOpen q.left := by
  have := hq.etale
  refine of_comp_etale @UniversallyOpen (fun _ _ _ _ ↦ inferInstance) q.left T.hom ?_
  exact universallyOpen_over_field _

/-- `X → π₀(X/k)` is flat. -/
theorem flat (hq : IsEtalePiZero q) : Flat q.left := by
  have := hq.etale
  refine of_comp_etale @Flat (fun _ _ _ _ ↦ inferInstance) q.left T.hom ?_
  rw [Over.w]
  infer_instance

/-- 3ULFIl_2Wis-5082 (1:24:42) [prop] **Universal property**: every `k`-morphism from `X` to an
étale `k`-scheme factors uniquely through `X → π₀(X/k)`. -/
@[buffalo "3ULFIl_2Wis-5082"]
theorem existsUnique_desc (hq : IsEtalePiZero q) {E : Over (Spec (.of k))} [Etale E.hom]
    (f : X ⟶ E) :
    ∃! g : T ⟶ E, q ≫ g = f := by
  have := hq.etale
  have := hq.connected
  have hs : Surjective q.left := inferInstance
  have hd : DiscreteTopology (T ⊗ E).left := discrete_of_etale _
  let r : X ⟶ T ⊗ E := lift q f
  let U : (T ⊗ E).left.Opens := ⟨Set.range r.left, isOpen_discrete _⟩
  let W : Over (Spec (.of k)) := Over.mk (U.ι ≫ (T ⊗ E).hom)
  have hW : Etale W.hom := (inferInstance : Etale (U.ι ≫ (T ⊗ E).hom))
  let i : W ⟶ T ⊗ E := Over.homMk U.ι rfl
  have hr : Set.range r.left ⊆ Set.range U.ι := by rw [Scheme.Opens.range_ι]; rfl
  have hfac : IsOpenImmersion.lift U.ι r.left hr ≫ U.ι = r.left := IsOpenImmersion.lift_fac _ _ _
  let s : X ⟶ W := Over.homMk (IsOpenImmersion.lift U.ι r.left hr) (by
    change _ ≫ U.ι ≫ _ = _
    rw [← Category.assoc, hfac, Over.w])
  have hsi : s ≫ i = r := Over.OverMorphism.ext hfac
  have hsurj : Surjective s.left := by
    refine ⟨fun w ↦ ?_⟩
    obtain ⟨x, hx⟩ : U.ι w ∈ Set.range r.left := w.property
    refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
    rw [← hx]
    exact congr($hfac x)
  have hp : IsIso (i ≫ fst T E) := by
    refine isIso_of_geometricallyConnected s (i ≫ fst T E) ?_
    rw [← Category.assoc, hsi, lift_fst]
    exact hq.connected
  refine ⟨inv (i ≫ fst T E) ≫ i ≫ snd T E, ?_, fun g hg ↦ ?_⟩
  · have h1 : q = s ≫ i ≫ fst T E := by rw [← Category.assoc, hsi, lift_fst]
    dsimp only
    rw [h1, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, hsi, lift_snd]
  · refine hom_ext_of_surjective q (hg.trans ?_)
    have h1 : q = s ≫ i ≫ fst T E := by rw [← Category.assoc, hsi, lift_fst]
    rw [h1, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, hsi, lift_snd]

/-- 3ULFIl_2Wis-5017 (1:23:37) [prop] The property characterizes `π₀(X/k)`: two factorizations of
`X → Spec k` as a surjective morphism with geometrically connected fibres followed by an étale
morphism are related by a unique isomorphism. -/
@[buffalo "3ULFIl_2Wis-5017"]
theorem existsUnique_iso (hq : IsEtalePiZero q) {T' : Over (Spec (.of k))} {q' : X ⟶ T'}
    (hq' : IsEtalePiZero q') : ∃! e : T ≅ T', q ≫ e.hom = q' := by
  have := hq.etale
  have := hq'.etale
  have := hq.connected
  have := hq'.connected
  obtain ⟨g, hg, hu⟩ := hq.existsUnique_desc q'
  obtain ⟨g', hg', -⟩ := hq'.existsUnique_desc q
  refine ⟨⟨g, g', ?_, ?_⟩, hg, fun e he ↦ ?_⟩
  · refine hom_ext_of_surjective q ?_
    rw [← Category.assoc, hg, hg', Category.comp_id]
  · refine hom_ext_of_surjective q' ?_
    rw [← Category.assoc, hg', hg, Category.comp_id]
  · ext : 1
    exact hu e.hom he

/-! ## Products and extensions of the base field -/

/-- 3ULFIl_2Wis-7396 (2:03:16) [prop] The formation of `π₀(X/k)` commutes with products:
`π₀(X × Y/k) = π₀(X/k) × π₀(Y/k)`. -/
@[buffalo "3ULFIl_2Wis-7396"]
theorem prod (hq : IsEtalePiZero q) {Y T' : Over (Spec (.of k))} {q' : Y ⟶ T'}
    (hq' : IsEtalePiZero q') :
    IsEtalePiZero (q ⊗ₘ q') := by
  have := hq.etale
  have := hq'.etale
  refine ⟨inferInstance, ?_⟩
  have h1 : IsPullback (pullback.fst X.hom Y.hom) (q ▷ Y).left q.left (pullback.fst T.hom Y.hom) :=
    isPullback_lift_fst q.left T.hom X.hom (Over.w q) Y.hom
  have h2 : IsPullback (pullback.snd T.hom Y.hom) (T ◁ q').left q'.left
      (pullback.snd T.hom T'.hom) :=
    isPullback_lift_snd q'.left T'.hom Y.hom (Over.w q') T.hom
  have a1 : GeometricallyConnected (q ▷ Y).left :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) h1 hq.connected
  have a2 : GeometricallyConnected (T ◁ q').left :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) h2 hq'.connected
  have b1 : UniversallyOpen (q ▷ Y).left :=
    MorphismProperty.of_isPullback (P := @UniversallyOpen) h1 hq.universallyOpen
  have b2 : UniversallyOpen (T ◁ q').left :=
    MorphismProperty.of_isPullback (P := @UniversallyOpen) h2 hq'.universallyOpen
  rw [MonoidalCategory.tensorHom_def, Over.comp_left]
  exact GeometricallyConnected.comp _ _

/-- 3ULFIl_2Wis-7396 (2:03:16) [prop] The formation of `π₀(X/k)` commutes with the extension of the
base field: `π₀(X_K/K) = π₀(X/k)_K`. -/
@[buffalo "3ULFIl_2Wis-7396"]
theorem baseChange (hq : IsEtalePiZero q) (K : Type u) [Field K] [Algebra k K] :
    IsEtalePiZero ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).map q) := by
  have := hq.etale
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  refine ⟨(inferInstance : Etale (pullback.snd T.hom g)), ?_⟩
  exact MorphismProperty.of_isPullback (P := @GeometricallyConnected)
    (isPullback_lift_fst q.left T.hom X.hom (Over.w q) g) hq.connected

/-- `π₀` of the part of `X` above an étale `T' → π₀(X/k)` is `T'`. -/
theorem restrict (hq : IsEtalePiZero q) {T' : Over (Spec (.of k))} [Etale T'.hom] (j : T' ⟶ T) :
    IsEtalePiZero (X := Over.mk (pullback.fst q.left j.left ≫ X.hom)) (T := T')
      (Over.homMk (pullback.snd q.left j.left) (by
        dsimp only [Over.mk_hom]
        rw [← Over.w j, ← pullback.condition_assoc, Over.w])) := by
  refine ⟨inferInstance, ?_⟩
  exact MorphismProperty.of_isPullback (P := @GeometricallyConnected)
    (IsPullback.of_hasPullback q.left j.left) hq.connected

end IsEtalePiZero

/-! ## Residue fields -/

/-- The spectrum of the residue field of a point of an étale `k`-scheme is étale over `k`. -/
theorem etale_residueField (T : Over (Spec (.of k))) [Etale T.hom] (t : T.left) :
    Etale (T.left.fromSpecResidueField t ≫ T.hom) := by
  let Ω := SeparableClosure k
  let j : Spec (.of (chartField Ω T t)) ⟶ T.left := (chart Ω T t).left
  have hj : IsOpenImmersion j := (inferInstance : IsOpenImmersion (chart Ω T t).left)
  have hrj : Set.range j = {t} := range_chart T t
  obtain ⟨⟨t', φ⟩, hφ⟩ := (Scheme.SpecToEquivOfField _ _).symm.surjective j
  have hφ' : Spec.map φ ≫ T.left.fromSpecResidueField t' = j := hφ
  have ht : t' = t := by
    have h1 : j default = t := by
      have : j default ∈ Set.range j := ⟨_, rfl⟩
      rwa [hrj] at this
    rw [← h1, ← hφ']
    exact (T.left.fromSpecResidueField_apply t' _).symm
  subst ht
  have hr : Set.range (T.left.fromSpecResidueField t') ⊆ Set.range j := by
    rw [hrj, Scheme.range_fromSpecResidueField]
  let m := IsOpenImmersion.lift j (T.left.fromSpecResidueField t') hr
  have hm : m ≫ j = T.left.fromSpecResidueField t' := IsOpenImmersion.lift_fac _ _ _
  have h1 : m ≫ Spec.map φ = 𝟙 _ := by
    rw [← cancel_mono (T.left.fromSpecResidueField t'), Category.assoc, hφ', hm, Category.id_comp]
  have h2 : Spec.map φ ≫ m = 𝟙 _ := by
    rw [← cancel_mono j, Category.assoc, hm, hφ', Category.id_comp]
  have h3 : IsIso m := ⟨Spec.map φ, h1, h2⟩
  rw [← hm]
  infer_instance

/-- 3ULFIl_2Wis-7205 (2:00:05) [prop] The residue field `κ(t)` of a point `t` of `π₀(X/k)` is the
largest étale subalgebra of the algebra of functions on the fibre `X_t`: it is étale, and for every
étale `k`-algebra `B`, a `k`-homomorphism `B → Γ(X_t, 𝒪)` factors uniquely through `κ(t)`. -/
@[buffalo "3ULFIl_2Wis-7205"]
theorem IsEtalePiZero.residueField_largest {X T : Over (Spec (.of k))} {q : X ⟶ T}
    (hq : IsEtalePiZero q)
    (t : T.left) :
    Etale (T.left.fromSpecResidueField t ≫ T.hom) ∧
    ∀ (B : CommRingCat.{u}) (b : CommRingCat.of k ⟶ B), Etale (Spec.map b) →
      ∀ φ : B ⟶ Γ(pullback q.left (T.left.fromSpecResidueField t), ⊤),
        Scheme.toSpecΓ _ ≫ Spec.map φ ≫ Spec.map b =
          pullback.fst q.left (T.left.fromSpecResidueField t) ≫ X.hom →
        ∃! ψ : B ⟶ T.left.residueField t, φ = ψ ≫ (Scheme.ΓSpecIso _).inv ≫
          (pullback.snd q.left (T.left.fromSpecResidueField t)).appTop := by
  have := hq.etale
  have h0 := etale_residueField T t
  refine ⟨h0, fun B b hb φ hφ ↦ ?_⟩
  let i := T.left.fromSpecResidueField t
  let T' : Over (Spec (.of k)) := Over.mk (i ≫ T.hom)
  have hT' : Etale T'.hom := h0
  let E : Over (Spec (.of k)) := Over.mk (Spec.map b)
  have hE : Etale E.hom := hb
  have hr := hq.restrict (T' := T') (Over.homMk i rfl)
  let f : Over.mk (pullback.fst q.left i ≫ X.hom) ⟶ E :=
    Over.homMk (Scheme.toSpecΓ _ ≫ Spec.map φ) ((Category.assoc _ _ _).trans hφ)
  have key : ∀ ψ : B ⟶ T.left.residueField t, φ = ψ ≫ (Scheme.ΓSpecIso _).inv ≫
      (pullback.snd q.left i).appTop ↔ pullback.snd q.left i ≫ Spec.map ψ =
        Scheme.toSpecΓ _ ≫ Spec.map φ := by
    intro ψ
    have h1 : pullback.snd q.left i ≫ Spec.map ψ = Scheme.toSpecΓ _ ≫
        Spec.map (ψ ≫ (Scheme.ΓSpecIso _).inv ≫ (pullback.snd q.left i).appTop) := by
      rw [Spec.map_comp, Spec.map_comp, Category.assoc, ← Scheme.toSpecΓ_naturality_assoc,
        ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id,
        Category.id_comp]
    rw [h1]
    refine ⟨fun h ↦ by rw [← h], fun h ↦ ?_⟩
    exact ((ΓSpec.adjunction.homEquiv _ (Opposite.op B)).injective.eq_iff
      (a := φ.op) (b := (ψ ≫ (Scheme.ΓSpecIso _).inv ≫ (pullback.snd q.left i).appTop).op)).mp
      h.symm |> Quiver.Hom.op_inj
  obtain ⟨g, hg, hu⟩ := hr.existsUnique_desc f
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective g.left
  refine ⟨ψ, (key ψ).mpr ?_, fun ψ' hψ' ↦ Spec.map_injective ?_⟩
  · rw [hψ]
    exact congrArg CommaMorphism.left hg
  · have h1 : pullback.snd q.left i ≫ Spec.map ψ' = Scheme.toSpecΓ _ ≫ Spec.map φ :=
      (key ψ').mp hψ'
    let g' : T' ⟶ E := Over.homMk (Spec.map ψ') (by
      have hs := hq.connected
      have hs' : Surjective (pullback.snd q.left i) := MorphismProperty.of_isPullback
        (P := @Surjective) (IsPullback.of_hasPullback q.left i) inferInstance
      have hfl : Flat (pullback.snd q.left i) := MorphismProperty.of_isPullback
        (P := @Flat) (IsPullback.of_hasPullback q.left i) hq.flat
      have := Flat.epi_of_flat_of_surjective (pullback.snd q.left i)
      rw [← cancel_epi (pullback.snd q.left i), ← Category.assoc, h1, Category.assoc]
      refine hφ.trans ?_
      change _ = pullback.snd q.left i ≫ i ≫ T.hom
      rw [← pullback.condition_assoc, Over.w])
    have h2 : g' = g := hu g' (by
      ext : 1
      exact h1)
    rw [hψ, ← h2]
    rfl

/-! ## Groups -/

section Groups

variable {G T : Over (Spec (.of k))} [GrpObj G] {q : G ⟶ T}

/-- 3ULFIl_2Wis-7500 (2:05:00) [prop] If `G` is a group scheme over `k` for which `π₀(G/k)` exists
(for instance `G` locally of finite type), then `π₀(G/k)` is an étale group scheme and
`G → π₀(G/k)` is a homomorphism. -/
@[buffalo "3ULFIl_2Wis-7500"]
theorem IsEtalePiZero.exists_grpObj (hq : IsEtalePiZero q) :
    Etale T.hom ∧ ∃ _ : GrpObj T, IsMonHom q := by
  have := hq.etale
  have := hq.connected
  have hq2 := hq.prod hq
  have := hq2.connected
  have hq3 := hq2.prod hq
  have := hq3.connected
  obtain ⟨m, hm, -⟩ := hq2.existsUnique_desc (μ[G] ≫ q)
  obtain ⟨i, hi, -⟩ := hq.existsUnique_desc (ι[G] ≫ q)
  have hl : Surjective (𝟙_ (Over (Spec (.of k))) ◁ q).left := MorphismProperty.of_isPullback
    (P := @Surjective) (isPullback_lift_snd q.left T.hom G.hom (Over.w q) (𝟙 _)) inferInstance
  have hr : Surjective (q ▷ 𝟙_ (Over (Spec (.of k)))).left := MorphismProperty.of_isPullback
    (P := @Surjective) (isPullback_lift_fst q.left T.hom G.hom (Over.w q) (𝟙 _)) inferInstance
  let M : MonObj T :=
    { one := η[G] ≫ q
      mul := m
      one_mul := by
        refine hom_ext_of_surjective (𝟙_ _ ◁ q) ?_
        rw [comp_whiskerRight, ← Category.assoc, ← Category.assoc, whisker_exchange,
          Category.assoc, Category.assoc, ← tensorHom_def'_assoc, hm, ← Category.assoc,
          MonObj.one_mul, leftUnitor_naturality]
      mul_one := by
        refine hom_ext_of_surjective (q ▷ 𝟙_ _) ?_
        rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← Category.assoc,
          ← whisker_exchange, Category.assoc, Category.assoc, ← tensorHom_def_assoc, hm,
          ← Category.assoc, MonObj.mul_one, rightUnitor_naturality]
      mul_assoc := by
        refine hom_ext_of_surjective ((q ⊗ₘ q) ⊗ₘ q) ?_
        have h1 : ((q ⊗ₘ q) ⊗ₘ q) ≫ m ▷ T ≫ m = μ[G] ▷ G ≫ μ[G] ≫ q := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hm, Category.comp_id, ← hm,
            ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, hm]
        have h2 : (q ⊗ₘ (q ⊗ₘ q)) ≫ T ◁ m ≫ m = G ◁ μ[G] ≫ μ[G] ≫ q := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, hm, Category.comp_id, ← hm,
            ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, hm]
        rw [h1, associator_naturality_assoc, h2, MonObj.mul_assoc_assoc] }
  have hone : (η[T] : 𝟙_ _ ⟶ T) = η[G] ≫ q := rfl
  have hmul : (μ[T] : T ⊗ T ⟶ T) = m := rfl
  let N : GrpObj T :=
    { M with
      inv := i
      left_inv := by
        refine hom_ext_of_surjective q ?_
        have h1 : q ≫ lift i (𝟙 T) = lift ι[G] (𝟙 G) ≫ (q ⊗ₘ q) := by
          rw [comp_lift, hi, lift_map, Category.comp_id, Category.id_comp]
        rw [← Category.assoc, h1, Category.assoc]
        refine (congrArg (lift ι[G] (𝟙 G) ≫ ·) hm).trans ?_
        change lift ι[G] (𝟙 G) ≫ μ[G] ≫ q = q ≫ toUnit T ≫ η[G] ≫ q
        rw [← Category.assoc _ μ[G] q, GrpObj.left_inv, Category.assoc,
          ← Category.assoc q (toUnit T), comp_toUnit]
      right_inv := by
        refine hom_ext_of_surjective q ?_
        have h1 : q ≫ lift (𝟙 T) i = lift (𝟙 G) ι[G] ≫ (q ⊗ₘ q) := by
          rw [comp_lift, hi, lift_map, Category.comp_id, Category.id_comp]
        rw [← Category.assoc, h1, Category.assoc]
        refine (congrArg (lift (𝟙 G) ι[G] ≫ ·) hm).trans ?_
        change lift (𝟙 G) ι[G] ≫ μ[G] ≫ q = q ≫ toUnit T ≫ η[G] ≫ q
        rw [← Category.assoc _ μ[G] q, GrpObj.right_inv, Category.assoc,
          ← Category.assoc q (toUnit T), comp_toUnit] }
  exact ⟨hq.etale, N, ⟨rfl, hm.symm⟩⟩

/-- 3ULFIl_2Wis-7565 (2:06:05) [prop] The homomorphism `G → π₀(G/k)` is flat and surjective, and
its kernel (the fibre of the neutral element) is the open subscheme of `G` carried by the neutral
component `G⁰`. -/
@[buffalo "3ULFIl_2Wis-7565"]
theorem IsEtalePiZero.kernel_eq (hq : IsEtalePiZero q) [GrpObj T] [IsMonHom q] :
    Flat q.left ∧ Surjective q.left ∧ IsOpenImmersion (pullback.fst q.left η[T].left) ∧
      Set.range (pullback.fst q.left η[T].left) =
        connectedComponent (η[G].left (default : Spec (.of k))) := by
  have := hq.etale
  have hc := hq.connected
  have hη : IsOpenImmersion η[T].left := by
    refine of_comp_etale @IsOpenImmersion le_rfl η[T].left T.hom ?_
    rw [Over.w]
    exact (inferInstance : IsOpenImmersion (𝟙 (Spec (.of k))))
  have hd : DiscreteTopology T.left := discrete_of_etale T
  refine ⟨hq.flat, inferInstance, inferInstance, ?_⟩
  have h1 : ConnectedSpace ↥(pullback q.left η[T].left) :=
    pullback_of_geometrically hc.geometrically_connectedSpace k η[T].left
  have hr := Scheme.Pullback.range_fst (f := q.left) (g := η[T].left)
  have h2 : η[G].left (default : Spec (.of k)) ∈
      Set.range (pullback.fst q.left η[T].left) := by
    rw [hr]
    refine ⟨(default : Spec (.of k)), ?_⟩
    have h3 : (η[G] ≫ q).left (default : Spec (.of k)) = η[T].left (default : Spec (.of k)) := by
      rw [IsMonHom.one_hom]
    exact h3.symm
  refine le_antisymm ?_ ?_
  · exact (isPreconnected_range (pullback.fst q.left η[T].left).continuous
      ).subset_connectedComponent h2
  · refine IsClopen.connectedComponent_subset ?_ h2
    rw [hr]
    exact (isClopen_discrete _).preimage q.left.continuous

/-- 3ULFIl_2Wis-7565 (2:06:05) [prop] If `G` is locally of finite type, `π₀(G/k)` is the quotient
`G/G⁰`: a morphism of `k`-schemes from `G` which is invariant under right translations by the kernel
`G⁰` of `G → π₀(G/k)` factors uniquely through `π₀(G/k)`. -/
@[buffalo "3ULFIl_2Wis-7565"]
theorem IsEtalePiZero.quotient (hq : IsEtalePiZero q) [GrpObj T] [IsMonHom q]
    [LocallyOfFiniteType G.hom]
    {Z : Over (Spec (.of k))} (f : G ⟶ Z)
    (hf : ∀ (W : Over (Spec (.of k))) (g n : W ⟶ G), n ≫ q = 1 → (g * n) ≫ f = g ≫ f) :
    ∃! f' : T ⟶ Z, q ≫ f' = f := by
  have := hq.etale
  have := hq.connected
  have := hq.flat
  have hs : Surjective q.left := inferInstance
  have hT : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  have h1 : LocallyOfFiniteType q.left := by
    have : LocallyOfFiniteType (q.left ≫ T.hom) := by rwa [Over.w]
    exact locallyOfFiniteType_of_comp q.left T.hom
  have h2 : LocallyOfFinitePresentation q.left :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr h1
  have key : ∀ {Z' : Scheme.{u}} (g₁ g₂ : Z' ⟶ G.left),
      g₁ ≫ q.left = g₂ ≫ q.left → g₁ ≫ f.left = g₂ ≫ f.left := by
    intro Z' g₁ g₂ h
    let W : Over (Spec (.of k)) := Over.mk (g₁ ≫ G.hom)
    let a : W ⟶ G := Over.homMk g₁ rfl
    let b : W ⟶ G := Over.homMk g₂ (by
      change g₂ ≫ G.hom = g₁ ≫ G.hom
      rw [← Over.w q, ← Category.assoc, ← h, Category.assoc])
    have hab : a ≫ q = b ≫ q := by
      ext : 1
      exact h
    have hn : (a⁻¹ * b) ≫ q = 1 := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, hab, inv_mul_cancel]
    have h3 := hf W a (a⁻¹ * b) hn
    rw [mul_inv_cancel_left] at h3
    exact (congrArg CommaMorphism.left h3).symm
  let g₀ := EffectiveEpi.desc q.left f.left key
  have hg₀ : q.left ≫ g₀ = f.left := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk g₀ ?_, ?_, fun g hg ↦ ?_⟩
  · rw [← cancel_epi q.left, ← Category.assoc, hg₀, Over.w f, Over.w]
  · ext : 1
    exact hg₀
  · ext : 1
    rw [← cancel_epi q.left]
    exact (congrArg CommaMorphism.left hg).trans hg₀.symm

end Groups

/-! ## Existence -/

section Existence

variable {Ω : Type u} [Field Ω] [Algebra k Ω]

/-- The map on connected components induced by a morphism. -/
noncomputable def compMap {Y Z : Over (Spec (.of k))} (f : Y ⟶ Z) :
    ConnectedComponents Y.left → ConnectedComponents Z.left :=
  f.left.continuous.connectedComponentsMap

theorem compMap_mk {Y Z : Over (Spec (.of k))} (f : Y ⟶ Z) (y : Y.left) :
    compMap f (ConnectedComponents.mk y) = ConnectedComponents.mk (f.left y) := rfl

/-- The automorphism of `X_Ω` defined by `σ ∈ π`. -/
noncomputable def twist (X : Over (Spec (.of k))) (σ : Gal(Ω/k)) : X ⊗ sp k Ω ⟶ X ⊗ sp k Ω :=
  X ◁ spMap σ.toAlgHom

theorem twist_one (X : Over (Spec (.of k))) : twist X (1 : Gal(Ω/k)) = 𝟙 _ := by
  change X ◁ spMap (AlgHom.id k Ω) = _
  rw [spMap_id, MonoidalCategory.whiskerLeft_id]

theorem twist_mul (X : Over (Spec (.of k))) (σ τ : Gal(Ω/k)) :
    twist X (σ * τ) = twist X σ ≫ twist X τ := by
  change X ◁ spMap (σ.toAlgHom.comp τ.toAlgHom) = _
  rw [spMap_comp, MonoidalCategory.whiskerLeft_comp]
  rfl

/-- `π` acts on the connected components of `X_Ω`. -/
noncomputable instance componentsAction (X : Over (Spec (.of k))) :
    MulAction Gal(Ω/k) (ConnectedComponents (X ⊗ sp k Ω).left) where
  smul σ C := compMap (twist X σ⁻¹) C
  one_smul C := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
    change compMap (twist X (1 : Gal(Ω/k))⁻¹) _ = _
    rw [inv_one, twist_one]
    rfl
  mul_smul σ τ C := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
    change compMap (twist X (σ * τ)⁻¹) _ = compMap (twist X σ⁻¹) (compMap (twist X τ⁻¹) _)
    rw [mul_inv_rev, twist_mul]
    rfl

theorem smul_mk (X : Over (Spec (.of k))) (σ : Gal(Ω/k)) (y : (X ⊗ sp k Ω).left) :
    σ • (ConnectedComponents.mk y) = ConnectedComponents.mk ((twist X σ⁻¹).left y) := rfl

/-- An element of `A ⊗ Ω` is fixed by an open subgroup of `π`. -/
theorem exists_open_fixing [Algebra.IsIntegral k Ω] {A : Type u} [CommRing A] [Algebra k A]
    (e : A ⊗[k] Ω) : ∃ H : Subgroup Gal(Ω/k), IsOpen (H : Set Gal(Ω/k)) ∧
      ∀ σ ∈ H, Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom e = e := by
  induction e using TensorProduct.inductionOn with
  | tmul a w =>
    refine ⟨MulAction.stabilizer Gal(Ω/k) w, stabilizer_isOpen_of_isIntegral w,
      fun σ hσ ↦ ?_⟩
    rw [Algebra.TensorProduct.map_tmul]
    exact congrArg (a ⊗ₜ[k] ·) (MulAction.mem_stabilizer_iff.mp hσ)
  | add x y hx hy =>
    obtain ⟨H, hH, h1⟩ := hx
    obtain ⟨H', hH', h2⟩ := hy
    refine ⟨H ⊓ H', hH.inter hH', fun σ hσ ↦ ?_⟩
    rw [map_add, h1 σ hσ.1, h2 σ hσ.2]

/-- **`π` acts continuously on the connected components of `X_Ω`**, if these are open. -/
theorem isOpen_stabilizer_component [Algebra.IsIntegral k Ω] (X : Over (Spec (.of k)))
    (y : (X ⊗ sp k Ω).left) (hopen : IsOpen (connectedComponent y)) :
    IsOpen (MulAction.stabilizer Gal(Ω/k) (ConnectedComponents.mk y) : Set Gal(Ω/k)) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := (fst X (sp k Ω)).left y) trivial
  let A := Γ(X.left, U)
  let j : Spec A ⟶ X.left := hU.fromSpec
  obtain ⟨a, ha⟩ := Spec.map_surjective (j ≫ X.hom)
  let _ : Algebra k A := a.hom.toAlgebra
  have haA : CommRingCat.ofHom (algebraMap k A) = a := rfl
  let B := A ⊗[k] Ω
  let SB : Over (Spec (.of k)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B)))
  let iA : (A : Type u) →ₐ[k] B := Algebra.TensorProduct.includeLeft
  let iΩ : Ω →ₐ[k] B := Algebra.TensorProduct.includeRight
  let gA : SB ⟶ X := Over.homMk (Spec.map (CommRingCat.ofHom iA.toRingHom) ≫ j) (by
    rw [Category.assoc, ← ha, ← haA, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) iA.comp_algebraMap)
  let gΩ : SB ⟶ sp k Ω := Over.homMk (Spec.map (CommRingCat.ofHom iΩ.toRingHom)) (by
    dsimp only [Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) iΩ.comp_algebraMap)
  let g : SB ⟶ X ⊗ sp k Ω := lift gA gΩ
  -- a point of `Spec B` above `y`
  obtain ⟨d, hd⟩ : ∃ d : PrimeSpectrum B, g.left d = y := by
    obtain ⟨F, _, _, i, hi⟩ := exists_residue_point (X ⊗ sp k Ω) y
    have hr : Set.range (i ≫ fst X (sp k Ω)).left ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum F) z default, hU.range_fromSpec]
      change (fst X (sp k Ω)).left (i.left (default : PrimeSpectrum F)) ∈ U
      rwa [hi]
    obtain ⟨l, hl⟩ := Spec.map_surjective (IsOpenImmersion.lift j _ hr)
    have hlj : Spec.map l ≫ j = (i ≫ fst X (sp k Ω)).left := by
      rw [hl]
      exact IsOpenImmersion.lift_fac _ _ _
    have hla : a ≫ l = CommRingCat.ofHom (algebraMap k F) := by
      apply Spec.map_injective
      rw [Spec.map_comp, ha, ← Category.assoc, hlj]
      exact Over.w (i ≫ fst X (sp k Ω))
    let l' : (A : Type u) →ₐ[k] F := { l.hom with commutes' := fun r ↦ congr($hla r) }
    obtain ⟨m, hm⟩ := spMap_surjective (i ≫ snd X (sp k Ω))
    let p : B →ₐ[k] F := Algebra.TensorProduct.productMap l' m
    let P : sp k F ⟶ SB := Over.homMk (Spec.map (CommRingCat.ofHom p.toRingHom)) (by
      dsimp only [SB, Over.mk_hom]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) p.comp_algebraMap)
    have h1 : P ≫ g = i := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst]
        ext : 1
        rw [← hlj]
        change Spec.map _ ≫ Spec.map _ ≫ j = _
        rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
        ext r
        exact (Algebra.TensorProduct.productMap_left_apply l' m r)
      · rw [Category.assoc, lift_snd, ← hm]
        ext : 1
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
        ext r
        exact (Algebra.TensorProduct.productMap_right_apply l' m r)
    exact ⟨P.left (default : PrimeSpectrum F), by rw [← hi, ← h1]; rfl⟩
  have hcl : IsClopen (g.left ⁻¹' connectedComponent y) :=
    IsClopen.preimage ⟨isClosed_connectedComponent, hopen⟩ g.left.continuous
  obtain ⟨e, -, he⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hcl
  obtain ⟨H, hH, hfix⟩ := exists_open_fixing (k := k) (Ω := Ω) e
  refine Subgroup.isOpen_mono (H₁ := H) (fun σ hσ ↦ ?_) hH
  rw [MulAction.mem_stabilizer_iff, ← eq_inv_smul_iff, smul_mk, inv_inv]
  let θ : B →ₐ[k] B := Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom
  let Θ : SB ⟶ SB := Over.homMk (Spec.map (CommRingCat.ofHom θ.toRingHom)) (by
    dsimp only [SB, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) θ.comp_algebraMap)
  have hΘ : Θ ≫ g = g ≫ twist X σ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, twist, whiskerLeft_fst, lift_fst]
      ext : 1
      change Spec.map _ ≫ Spec.map _ ≫ j = Spec.map _ ≫ j
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      ext r
      change θ (r ⊗ₜ 1) = r ⊗ₜ 1
      rw [Algebra.TensorProduct.map_tmul, map_one]
      rfl
    · rw [Category.assoc, Category.assoc, twist, whiskerLeft_snd, lift_snd, ← Category.assoc,
        lift_snd]
      ext : 1
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
  have h1 : d ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum B)) := by
    rw [← he]
    change g.left d ∈ connectedComponent y
    rw [hd]
    exact mem_connectedComponent
  have h2 : Θ.left d ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum B)) := by
    change θ e ∉ d.asIdeal
    rw [hfix σ hσ]
    exact h1
  rw [← he] at h2
  have h3 : (twist X σ).left y = g.left (Θ.left d) := by
    rw [← hd]
    exact congr(($hΘ).left d).symm
  rw [h3]
  exact (ConnectedComponents.coe_eq_coe'.mpr h2).symm

/-- To check that `q : X → T`, `T` étale, is geometrically connected, it is enough to consider the
geometric fibres above the points of `T(Ω)`. -/
theorem geometricallyConnected_of_points [IsSepClosed Ω] {X T : Over (Spec (.of k))} [Etale T.hom]
    (q : X ⟶ T) (h : ∀ p : sp k Ω ⟶ T, ConnectedSpace ↥(pullback q.left p.left)) :
    GeometricallyConnected q.left := by
  rw [geometricallyConnected_iff, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K _ y
  obtain ⟨p, hp⟩ := under_surjective Ω T (y default)
  let p' : Spec (.of Ω) ⟶ T.left := p.left
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := y) (g := p') default
    (default : PrimeSpectrum Ω) hp.symm
  let R := pullback y p'
  let M := R.residueField z
  let a : Spec M ⟶ Spec (.of K) := R.fromSpecResidueField z ≫ pullback.fst y p'
  let b : Spec M ⟶ Spec (.of Ω) := R.fromSpecResidueField z ≫ pullback.snd y p'
  have hab : b ≫ p' = a ≫ y := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have h1 : ConnectedSpace ↥(pullback q.left p') := h p
  have h2 : GeometricallyConnected (pullback.snd q.left p') :=
    (geometricallyConnected_iff_connectedSpace Ω _).mpr h1
  have h3 : ConnectedSpace ↥(pullback (pullback.snd q.left p') b) :=
    pullback_of_geometrically h2.geometrically_connectedSpace (R.residueField z) b
  have h4 : ConnectedSpace ↥(pullback q.left (b ≫ p')) :=
    connectedSpace_of_surjective (pullbackLeftPullbackSndIso q.left p' b).hom
  rw [hab] at h4
  have h5 : ConnectedSpace ↥(pullback (pullback.snd q.left y) a) :=
    connectedSpace_of_surjective (pullbackLeftPullbackSndIso q.left y a).inv
  have h6 : Surjective a := ⟨fun x ↦ ⟨default, Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩
  exact connectedSpace_of_surjective (pullback.fst (pullback.snd q.left y) a)

variable (Ω) in
/-- 3ULFIl_2Wis-4764 (1:19:24) [prop] **Existence of `π₀(X/k)`.** Suppose that the connected
components of `X_Ω` are open (the case if `X_Ω` is locally connected, or locally noetherian). Then
`π` acts continuously on the set of these components, and the corresponding étale `k`-scheme
`T = π₀(X/k)`, with `T(Ω) = π₀(X_Ω)`, receives a morphism `q : X → T`.

3ULFIl_2Wis-4828 (1:20:28) [prop] This morphism is surjective, with geometrically connected fibres.
The restriction to the component `C` of `X_Ω` of the morphism `X_Ω → T` is the point of `T(Ω)`
defined by `C`. -/
@[buffalo "3ULFIl_2Wis-4764", buffalo "3ULFIl_2Wis-4828"]
theorem exists_piZero [IsSepClosed Ω] [IsGalois k Ω] (X : Over (Spec (.of k)))
    (hopen : ∀ y : (X ⊗ sp k Ω).left, IsOpen (connectedComponent y)) :
    (∀ C : ConnectedComponents (X ⊗ sp k Ω).left,
      IsOpen (MulAction.stabilizer Gal(Ω/k) C : Set Gal(Ω/k))) ∧
    ∃ (T : Over (Spec (.of k))) (q : X ⟶ T)
      (e : ConnectedComponents (X ⊗ sp k Ω).left ≃ (sp k Ω ⟶ T)),
      IsEtalePiZero q ∧ (∀ (σ : Gal(Ω/k)) C, e (σ • C) = σ • e C) ∧
      ∀ {Z : Over (Spec (.of k))} (u : Z ⟶ X ⊗ sp k Ω) (C : ConnectedComponents (X ⊗ sp k Ω).left),
        (∀ z, ConnectedComponents.mk (u.left z) = C) →
          u ≫ fst _ _ ≫ q = u ≫ snd _ _ ≫ e C := by
  have hst : ∀ C : ConnectedComponents (X ⊗ sp k Ω).left,
      IsOpen (MulAction.stabilizer Gal(Ω/k) C : Set Gal(Ω/k)) := by
    intro C
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
    exact isOpen_stabilizer_component X y (hopen y)
  refine ⟨hst, ?_⟩
  obtain ⟨T, hT, e, he⟩ := exists_scheme_of_action (k := k) (Ω := Ω) _ hst
  -- the open subschemes of `X_Ω` defined by the components
  let V : ConnectedComponents (X ⊗ sp k Ω).left → (X ⊗ sp k Ω).left.Opens := fun C ↦
    ⟨ConnectedComponents.mk ⁻¹' {C}, by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
      rw [connectedComponents_preimage_singleton]
      exact hopen y⟩
  obtain ⟨hc⟩ : Nonempty (IsColimit (Cofan.mk (X ⊗ sp k Ω).left fun C ↦ (V C).ι)) := by
    refine nonempty_isColimit_cofanMk_of _ ?_ ?_
    · rw [eq_top_iff]
      intro y _
      refine Opens.mem_iSup.mpr ⟨ConnectedComponents.mk y, ?_⟩
      rw [Scheme.Opens.opensRange_ι]
      rfl
    · intro C C' hCC'
      change Disjoint (V C).ι.opensRange (V C').ι.opensRange
      rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
      refine Opens.coe_disjoint.mp (Set.disjoint_left.mpr fun z hz hz' ↦ hCC' ?_)
      have h1 : ConnectedComponents.mk z = C := hz
      have h2 : ConnectedComponents.mk z = C' := hz'
      exact h1.symm.trans h2
  let F₀ : (X ⊗ sp k Ω).left ⟶ T.left :=
    hc.desc (Cofan.mk _ fun C ↦ (V C).ι ≫ (snd X (sp k Ω) ≫ e C).left)
  have hF₀ : ∀ C, (V C).ι ≫ F₀ = (V C).ι ≫ (snd X (sp k Ω) ≫ e C).left := fun C ↦ hc.fac _ ⟨C⟩
  let F : X ⊗ sp k Ω ⟶ T := Over.homMk F₀ (by
    refine hc.hom_ext fun ⟨C⟩ ↦ ?_
    change (V C).ι ≫ F₀ ≫ T.hom = (V C).ι ≫ (X ⊗ sp k Ω).hom
    rw [← Category.assoc, hF₀, Category.assoc, Over.w])
  have hF : ∀ {Z : Over (Spec (.of k))} (u : Z ⟶ X ⊗ sp k Ω)
      (C : ConnectedComponents (X ⊗ sp k Ω).left),
      (∀ z, ConnectedComponents.mk (u.left z) = C) → u ≫ F = u ≫ snd _ _ ≫ e C := by
    intro Z u C hu
    have hr : Set.range u.left ⊆ Set.range (V C).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      exact hu z
    have hl : IsOpenImmersion.lift (V C).ι u.left hr ≫ (V C).ι = u.left :=
      IsOpenImmersion.lift_fac _ _ _
    ext : 1
    change u.left ≫ F₀ = u.left ≫ (snd X (sp k Ω) ≫ e C).left
    rw [← hl, Category.assoc, hF₀, Category.assoc]
  have hpt : ∀ {K : Type u} [Field K] [Algebra k K] (i : sp k K ⟶ X ⊗ sp k Ω),
      ∀ z, ConnectedComponents.mk (i.left z) =
        ConnectedComponents.mk (i.left (default : PrimeSpectrum K)) := by
    intro K _ _ i z
    exact congrArg (fun w : (sp k K).left ↦ ConnectedComponents.mk (i.left w))
      (Subsingleton.elim (α := PrimeSpectrum K) _ _)
  have hinv : ∀ σ : Gal(Ω/k), X ◁ spMap σ.toAlgHom ≫ F = F := by
    intro σ
    refine hom_ext_of_cover _ _ fun z ↦ ?_
    obtain ⟨K, _, _, i, hi⟩ := exists_residue_point _ z
    refine ⟨_, i.left, (default : PrimeSpectrum K), hi, ?_⟩
    have h1 : i ≫ F = i ≫ snd _ _ ≫ e (ConnectedComponents.mk z) :=
      hF i _ fun w ↦ (hpt i w).trans (congrArg ConnectedComponents.mk hi)
    have h2 : (i ≫ twist X σ) ≫ F =
        (i ≫ twist X σ) ≫ snd _ _ ≫ e (σ⁻¹ • ConnectedComponents.mk z) := by
      refine hF _ _ fun w ↦ (hpt (i ≫ twist X σ) w).trans ?_
      rw [smul_mk, inv_inv, ← hi]
      rfl
    have h3 : i ≫ X ◁ spMap σ.toAlgHom ≫ F = i ≫ F := by
      rw [← Category.assoc]
      refine h2.trans ?_
      rw [h1, he, twist, Category.assoc, whiskerLeft_snd_assoc, ← smul_def, smul_inv_smul]
    exact congrArg CommaMorphism.left h3
  obtain ⟨q, hq, -⟩ := exists_hom_of_invariant F hinv
  refine ⟨T, q, e, ⟨hT, ?_⟩, he, fun u C hu ↦ by rw [hq]; exact hF u C hu⟩
  refine geometricallyConnected_of_points (Ω := Ω) q fun p ↦ ?_
  obtain ⟨C, rfl⟩ := e.surjective p
  have hcomm : ((V C).ι ≫ (fst X (sp k Ω)).left) ≫ q.left =
      ((V C).ι ≫ (snd X (sp k Ω)).left) ≫ (e C).left := by
    have h1 := hF₀ C
    rw [Over.comp_left] at h1
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (h1.trans (Category.assoc _ _ _).symm))
    exact congrArg (fun f : X ⊗ sp k Ω ⟶ T ↦ (V C).ι ≫ f.left) hq
  let v : (V C : Scheme.{u}) ⟶ pullback q.left (e C).left := pullback.lift _ _ hcomm
  have hV0 : _root_.IsConnected (V C : Set (X ⊗ sp k Ω).left) := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
    change _root_.IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk y})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  have hV : ConnectedSpace ↥(V C : Scheme.{u}) := Subtype.connectedSpace hV0
  suffices hv : Surjective v from connectedSpace_of_surjective v
  refine ⟨fun z ↦ ?_⟩
  let P : Over (Spec (.of k)) := Over.mk (pullback.fst q.left (e C).left ≫ X.hom)
  let a : P ⟶ X := Over.homMk (pullback.fst q.left (e C).left) rfl
  let b : P ⟶ sp k Ω := Over.homMk (pullback.snd q.left (e C).left) (by
    change _ = pullback.fst q.left (e C).left ≫ X.hom
    rw [← Over.w (e C), ← pullback.condition_assoc, Over.w q])
  have hab : a ≫ q = b ≫ e C := by
    ext : 1
    exact pullback.condition
  obtain ⟨K, _, _, i, hi⟩ := exists_residue_point P z
  let u : sp k K ⟶ X ⊗ sp k Ω := i ≫ lift a b
  obtain ⟨β, hβ⟩ := spMap_surjective (i ≫ b)
  have h1 : ConnectedComponents.mk (u.left (default : PrimeSpectrum K)) = C := by
    have h2 := hF u _ (hpt u)
    have h3 : u ≫ snd _ _ = spMap β := by
      change (i ≫ lift a b) ≫ snd _ _ = _
      rw [Category.assoc, lift_snd, hβ]
    have h4 : u ≫ F = spMap β ≫ e C := by
      change (i ≫ lift a b) ≫ F = _
      rw [← hq, Category.assoc, lift_fst_assoc, hab, ← Category.assoc, hβ]
    rw [h4, ← Category.assoc, h3] at h2
    have h5 : Surjective (spMap β).left :=
      ⟨fun _ ↦ ⟨(default : PrimeSpectrum K), Subsingleton.elim (α := PrimeSpectrum Ω) _ _⟩⟩
    exact (e.injective (hom_ext_of_surjective (spMap β) h2)).symm
  have hr : Set.range u.left ⊆ Set.range (V C).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    exact (hpt u w).trans h1
  have hl : IsOpenImmersion.lift (V C).ι u.left hr ≫ (V C).ι = u.left :=
    IsOpenImmersion.lift_fac _ _ _
  have h2 : IsOpenImmersion.lift (V C).ι u.left hr ≫ v = i.left := by
    change _ ≫ pullback.lift _ _ hcomm = _
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hl]
      exact congrArg CommaMorphism.left
        ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) (lift_fst a b)))
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hl]
      exact congrArg CommaMorphism.left
        ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) (lift_snd a b)))
  refine ⟨IsOpenImmersion.lift (V C).ι u.left hr (default : PrimeSpectrum K), ?_⟩
  rw [← hi]
  exact congr($h2 (default : PrimeSpectrum K))

/-- 3ULFIl_2Wis-4764 (1:19:24) [prop] `π₀(X/k)` exists for every `X` locally of finite type over
`k`. -/
@[buffalo "3ULFIl_2Wis-4764"]
theorem exists_piZero_of_locallyOfFiniteType (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] : ∃ (T : Over (Spec (.of k))) (q : X ⟶ T), IsEtalePiZero q := by
  let Ω := SeparableClosure k
  let g : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  have : LocallyOfFiniteType (pullback.snd X.hom g) := inferInstance
  have h1 : IsLocallyNoetherian (X ⊗ sp k Ω).left :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd X.hom g)
  obtain ⟨-, T, q, -, hq, -⟩ := exists_piZero Ω X fun y ↦
    isOpen_connectedComponent_of_locallyNoetherian (exists_noetherian_nhd _) y
  exact ⟨T, q, hq⟩

end Existence

end Buffalo.Groupes.Part03
