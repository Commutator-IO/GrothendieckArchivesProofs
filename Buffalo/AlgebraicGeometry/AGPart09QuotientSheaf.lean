/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.Descent
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: quotients in the sense of fpqc sheaves

Let `d₀, d₁ : R ⟶ X` be an equivalence relation of schemes and `p : X ⟶ Y` a morphism. In the
topos of fpqc sheaves, `Y` is the quotient of `X` by `R` if `X ⟶ Y` is an epimorphism of sheaves
(every section of `Y` lifts to `X` locally for the fpqc topology) and `R` is the relation
`X ×_Y X`.

## Main results

* `Buffalo.AG.Part09.IsFpqcQuotient`: `Y` is the quotient of `X` by `R` as an fpqc sheaf.
* `Buffalo.AG.Part09.isLocallySurjective_iff_bijective`: the first condition means that `Y` is the
  coequalizer of `R ⇉ X` for the fpqc sheaves of sets.
* `Buffalo.AG.Part09.prop_24213_sheaf`: if the projections of `R` are faithfully flat and
  quasi-compact, `Y` is the quotient of `X` by `R` if and only if `X ⟶ Y` is faithfully flat and
  quasi-compact and `R = X ×_Y X`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `3ULFIl_2Wis` (6:43:33)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe v u

namespace Buffalo.AG.Part09

variable {R X Y : Scheme.{u}} (d₀ d₁ : R ⟶ X) (p : X ⟶ Y)

/-- The scheme `Y` is the quotient of `X` by the relation `d₀, d₁ : R ⟶ X` in the sense of fpqc
sheaves: `X ⟶ Y` is an epimorphism of fpqc sheaves, that is every section of `Y` lifts to `X`
locally for the fpqc topology, and `R` is the relation `X ×_Y X`. -/
structure IsFpqcQuotient : Prop where
  /-- Every section of `Y` lifts to `X` locally for the fpqc topology. -/
  isLocallySurjective : Presheaf.IsLocallySurjective Scheme.fpqcTopology (yoneda.map p)
  /-- The relation `R` is `X ×_Y X`. -/
  isPullback : IsPullback d₀ d₁ p p

variable {d₀ d₁ p}

/-- The inverse image of a section of a presheaf by a composite morphism. -/
theorem map_comp_op (F : Scheme.{u}ᵒᵖ ⥤ Type v) {A B C : Scheme.{u}} (f : A ⟶ B) (h : B ⟶ C)
    (x : F.obj (op C)) : F.map (f ≫ h).op x = F.map f.op (F.map h.op x) := by
  rw [op_comp, CategoryTheory.Functor.map_comp]
  rfl

theorem map_id_op (F : Scheme.{u}ᵒᵖ ⥤ Type v) {A : Scheme.{u}} (x : F.obj (op A)) :
    F.map (𝟙 A).op x = x := by
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Local surjectivity of `X ⟶ Y`: the morphisms `T ⟶ Y` which lift to `X` cover every section. -/
theorem mem_imageSieve_iff {T Z : Scheme.{u}} (s : T ⟶ Y) (f : Z ⟶ T) :
    Presheaf.imageSieve (yoneda.map p) (U := T) s f ↔ ∃ t : Z ⟶ X, t ≫ p = f ≫ s :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- If `X ⟶ Y` is an epimorphism of fpqc sheaves, every affine open subset `V` of `Y` has a
faithfully flat covering by an affine scheme on which `X ⟶ Y` has a section. -/
theorem exists_affine_cover_lift
    (h : Presheaf.IsLocallySurjective Scheme.fpqcTopology (yoneda.map p)) {V : Y.Opens}
    (hV : IsAffineOpen V) :
    ∃ (T : Scheme.{u}) (_ : IsAffine T) (t : T ⟶ V) (s : T ⟶ X),
      Flat t ∧ Surjective t ∧ s ≫ p = t ≫ V.ι := by
  have h₁ := Presheaf.imageSieve_mem Scheme.fpqcTopology (yoneda.map p) (U := op Y) (𝟙 Y)
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at h₁
  obtain ⟨S, hS, hle⟩ := h₁
  obtain ⟨𝒰, h𝒰, rfl⟩ := Scheme.mem_propQCPrecoverage_iff_exists_quasiCompactCover.1 hS
  have hlift (i : 𝒰.I₀) : ∃ s : 𝒰.X i ⟶ X, s ≫ p = 𝒰.f i := by
    obtain ⟨t, ht⟩ := (mem_imageSieve_iff (𝟙 Y) (𝒰.f i)).1 (hle _ _ ⟨i⟩)
    exact ⟨t, ht.trans (Category.comp_id _)⟩
  choose s hs using hlift
  have hflat (i : 𝒰.I₀) : Flat (𝒰.f i) := 𝒰.map_prop i
  obtain ⟨n, a, W, hW, hWV⟩ :=
    QuasiCompactCover.exists_isAffineOpen_of_isCompact 𝒰.toPreZeroHypercover hV.isCompact
  have hr (j : Fin n) : Set.range ((W j).ι ≫ 𝒰.f (a j)) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι, ← hWV]
    rintro _ ⟨w, rfl⟩
    exact Set.mem_iUnion.2 ⟨j, w.val, w.property, rfl⟩
  let q (j : Fin n) : (W j).toScheme ⟶ V := IsOpenImmersion.lift V.ι ((W j).ι ≫ 𝒰.f (a j)) (hr j)
  have hq (j : Fin n) : q j ≫ V.ι = (W j).ι ≫ 𝒰.f (a j) := IsOpenImmersion.lift_fac _ _ _
  have hqf (j : Fin n) : Flat (q j) := by
    refine MorphismProperty.of_postcomp @Flat (W' := @IsOpenImmersion) (q j) V.ι
      inferInstance ?_
    rw [hq]
    infer_instance
  have haff (j : Fin n) : IsAffine (W j).toScheme := hW j
  refine ⟨∐ fun j => (W j).toScheme, inferInstance, Sigma.desc q,
    Sigma.desc fun j => (W j).ι ≫ s (a j), IsZariskiLocalAtSource.sigmaDesc (P := @Flat) hqf,
    ⟨fun v => ?_⟩, ?_⟩
  · have hv : V.ι v ∈ (V : Set Y) := v.property
    rw [← hWV] at hv
    obtain ⟨j, w, hw, hwv⟩ := Set.mem_iUnion.1 hv
    refine ⟨Sigma.ι (fun j => (W j).toScheme) j ⟨w, hw⟩, ?_⟩
    apply V.ι.isOpenEmbedding.injective
    have e : Sigma.ι (fun j => (W j).toScheme) j ≫ Sigma.desc q ≫ V.ι = (W j).ι ≫ 𝒰.f (a j) := by
      rw [Sigma.ι_comp_desc_assoc, hq]
    exact (congrArg (fun g : (W j).toScheme ⟶ Y => g ⟨w, hw⟩) e).trans hwv
  · refine Sigma.hom_ext _ _ fun j => ?_
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.assoc, hs, hq]

set_option backward.isDefEq.respectTransparency.types false in
/-- If the first projection of `X ×_Y X` is faithfully flat and quasi-compact and `X ⟶ Y` is an
epimorphism of fpqc sheaves, then `X ⟶ Y` is faithfully flat and quasi-compact. -/
theorem flat_surjective_quasiCompact_of_isLocallySurjective (H : IsPullback d₀ d₁ p p) [Flat d₀]
    [Surjective d₀] [QuasiCompact d₀]
    (h : Presheaf.IsLocallySurjective Scheme.fpqcTopology (yoneda.map p)) :
    Flat p ∧ Surjective p ∧ QuasiCompact p := by
  have key (V : Y.affineOpens) :
      Flat (p ∣_ V.val) ∧ Surjective (p ∣_ V.val) ∧ QuasiCompact (p ∣_ V.val) := by
    obtain ⟨V, hV⟩ := V
    have hV : IsAffineOpen V := hV
    obtain ⟨T, _, t, s, _, _, hst⟩ := exists_affine_cover_lift h hV
    have hsq := (IsPullback.of_hasPullback s d₀).flip.paste_horiz H.flip
    rw [hst] at hsq
    have sq := hsq.of_right' (isPullback_morphismRestrict p V).flip
    set c := (isPullback_morphismRestrict p V).flip.lift _ _ _ with hc
    have hcf : Flat c := MorphismProperty.of_isPullback (P := @Flat) sq.flip ‹_›
    have hcs : Surjective c := MorphismProperty.of_isPullback (P := @Surjective) sq.flip ‹_›
    have hVa : IsAffine V.toScheme := hV
    refine ⟨?_, ?_, ?_⟩
    · have : Flat (c ≫ p ∣_ V) := by
        rw [sq.w]
        infer_instance
      exact flat_of_comp_of_surjective_flat c (p ∣_ V)
    · have : Surjective (c ≫ p ∣_ V) := by
        rw [sq.w]
        infer_instance
      exact Surjective.of_comp c (p ∣_ V)
    · have : CompactSpace ↥(pullback s d₀) :=
        (quasiCompact_iff_compactSpace (pullback.fst s d₀)).1 inferInstance
      exact (quasiCompact_iff_compactSpace (p ∣_ V)).2
        (c.surjective.compactSpace c.continuous)
  have htop := iSup_affineOpens_eq_top Y
  exact ⟨IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Flat) _ htop fun V => (key V).1,
    IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Surjective) _ htop fun V => (key V).2.1,
    IsZariskiLocalAtTarget.of_iSup_eq_top (P := @QuasiCompact) _ htop fun V => (key V).2.2⟩

/-- A faithfully flat quasi-compact morphism is an epimorphism of fpqc sheaves. -/
theorem isLocallySurjective_of_flat (p : X ⟶ Y) [Flat p] [Surjective p] [QuasiCompact p] :
    Presheaf.IsLocallySurjective Scheme.fpqcTopology (yoneda.map p) := by
  constructor
  intro T s
  change T ⟶ Y at s
  refine Scheme.fpqcTopology.superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck
      (Scheme.Hom.singleton_mem_fpqcPrecoverage (pullback.fst s p)))
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  exact (mem_imageSieve_iff s _).2 ⟨pullback.snd s p, pullback.condition.symm⟩

/-- 3ULFIl_2Wis-24213 (6:43:33) [prop] Let `R ⇉ X` be a relation whose projections are faithfully
flat and quasi-compact. A scheme `Y` under `X` is the quotient of `X` by `R` in the sense of fpqc
sheaves if and only if `X ⟶ Y` is faithfully flat and quasi-compact and `R = X ×_Y X`. -/
@[buffalo "3ULFIl_2Wis-24213"]
theorem prop_24213_sheaf [Flat d₀] [Surjective d₀] [QuasiCompact d₀] :
    IsFpqcQuotient d₀ d₁ p ↔
      (Flat p ∧ Surjective p ∧ QuasiCompact p) ∧ IsPullback d₀ d₁ p p :=
  ⟨fun h => ⟨flat_surjective_quasiCompact_of_isLocallySurjective h.isPullback
    h.isLocallySurjective, h.isPullback⟩, fun ⟨⟨_, _, _⟩, h⟩ => ⟨isLocallySurjective_of_flat p, h⟩⟩

/-! ### The quotient is a coequalizer -/

/-- The quotient of `X` by `R` in the sense of fpqc sheaves has the universal property of a
coequalizer: for every fpqc sheaf of sets `F`, the sections of `F` over `Y` are the sections over
`X` with the same inverse images on `R`. -/
theorem IsFpqcQuotient.bijective (h : IsFpqcQuotient d₀ d₁ p) (F : Scheme.{u}ᵒᵖ ⥤ Type v)
    (hF : Presieve.IsSheaf Scheme.fpqcTopology F) :
    Function.Bijective fun y : F.obj (op Y) =>
      (⟨F.map p.op y, by
        rw [← map_comp_op, ← map_comp_op, h.isPullback.w]⟩ :
        {x : F.obj (op X) // F.map d₀.op x = F.map d₁.op x}) := by
  have := h.isLocallySurjective
  let S : Sieve Y := Presheaf.imageSieve (yoneda.map p) (U := Y) (𝟙 Y)
  have hS : S ∈ Scheme.fpqcTopology Y :=
    Presheaf.imageSieve_mem Scheme.fpqcTopology (yoneda.map p) (U := op Y) (𝟙 Y)
  have hlift {T : Scheme.{u}} {g : T ⟶ Y} (hg : S g) : ∃ s : T ⟶ X, s ≫ p = g := by
    obtain ⟨t, ht⟩ := (mem_imageSieve_iff (𝟙 Y) g).1 hg
    exact ⟨t, ht.trans (Category.comp_id _)⟩
  constructor
  · intro y y' hy
    have hy : F.map p.op y = F.map p.op y' := congrArg Subtype.val hy
    refine (hF S hS).isSeparatedFor.ext fun T g hg => ?_
    obtain ⟨s, rfl⟩ := hlift hg
    rw [map_comp_op, map_comp_op, hy]
  · rintro ⟨x, hx⟩
    have hx' {T : Scheme.{u}} (s s' : T ⟶ X) (e : s ≫ p = s' ≫ p) :
        F.map s.op x = F.map s'.op x := by
      rw [← h.isPullback.lift_fst s s' e, map_comp_op, hx, ← map_comp_op, h.isPullback.lift_snd]
    let ξ : Presieve.FamilyOfElements F S.arrows := fun T g hg => F.map (hlift hg).choose.op x
    have hξ : ξ.Compatible := by
      intro T₁ T₂ T g₁ g₂ f₁ f₂ h₁ h₂ e
      change F.map g₁.op (F.map _ x) = F.map g₂.op (F.map _ x)
      rw [← map_comp_op, ← map_comp_op]
      refine hx' _ _ ?_
      rw [Category.assoc, Category.assoc, (hlift h₁).choose_spec, (hlift h₂).choose_spec, e]
    obtain ⟨y, hy, -⟩ := hF S hS ξ hξ
    have hpS : S p := (mem_imageSieve_iff (𝟙 Y) p).2
      ⟨𝟙 X, (Category.id_comp p).trans (Category.comp_id p).symm⟩
    refine ⟨y, Subtype.ext ((hy p hpS).trans ?_)⟩
    change F.map (hlift hpS).choose.op x = x
    rw [hx' _ (𝟙 X) (by rw [(hlift hpS).choose_spec, Category.id_comp]), map_id_op]

/-- If `R = X ×_Y X`, the scheme `Y` is the quotient of `X` by `R` in the sense of fpqc sheaves if
and only if it is the coequalizer of `R ⇉ X` for the fpqc sheaves of sets. -/
theorem isLocallySurjective_iff_bijective (H : IsPullback d₀ d₁ p p) :
    IsFpqcQuotient d₀ d₁ p ↔ ∀ F : Scheme.{u}ᵒᵖ ⥤ Type u,
      Presieve.IsSheaf Scheme.fpqcTopology F →
        Function.Injective (fun y : F.obj (op Y) => F.map p.op y) ∧
          ∀ x : F.obj (op X), F.map d₀.op x = F.map d₁.op x → ∃ y, F.map p.op y = x := by
  constructor
  · intro h F hF
    refine ⟨fun y y' e => (h.bijective F hF).1 (Subtype.ext e), fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := (h.bijective F hF).2 ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · intro h
    refine ⟨⟨fun {T} s => ?_⟩, H⟩
    change T ⟶ Y at s
    let G := (Subfunctor.range (yoneda.map p)).sheafify Scheme.fpqcTopology
    have hY : Presieve.IsSheaf Scheme.fpqcTopology (yoneda.obj Y) :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
    have hG := (Subfunctor.range (yoneda.map p)).sheafify_isSheaf (J := Scheme.fpqcTopology) hY
    let x : G.toFunctor.obj (op X) :=
      ⟨p, Subfunctor.le_sheafify Scheme.fpqcTopology (Subfunctor.range (yoneda.map p)) _
        ⟨𝟙 X, Category.id_comp p⟩⟩
    obtain ⟨y, hy⟩ := (h G.toFunctor hG).2 x (Subtype.ext H.w)
    have hy' : y.val = 𝟙 Y := by
      apply (h (yoneda.obj Y) hY).1
      exact (congrArg Subtype.val hy).trans (Category.comp_id p).symm
    have hmem := y.property
    rw [hy'] at hmem
    refine Scheme.fpqcTopology.superset_covering ?_
      (Scheme.fpqcTopology.pullback_stable s hmem)
    rintro Z g ⟨t, ht⟩
    have ht : t ≫ p = (g ≫ s) ≫ 𝟙 Y := ht
    exact (mem_imageSieve_iff s g).2 ⟨t, ht.trans (Category.comp_id _)⟩

end Buffalo.AG.Part09
