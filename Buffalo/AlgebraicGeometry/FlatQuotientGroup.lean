/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.FlatQuotientOver
public import Buffalo.AlgebraicGeometry.FlatQuotientScheme

/-!
# The quotient of an algebraic group by a left invariant relation

Let `G` be a group scheme of finite type over a field `k`, and let `t s : R ⟶ G` be a flat
equivalence relation in `G`, stable under left translations. The theorem `exists_isFlatQuotient`
gives a scheme `Y` of finite type over `k` and a morphism `q : G ⟶ Y` which is a flat quotient of
`G` by `R` in the sense of `Buffalo.IsFlatQuotient`: `Y` represents the quotient sheaf for the
fppf topology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

namespace Buffalo.FlatQuotient

section Points

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An object of the site, as a scheme over `S`. -/
abbrev toOver (T : BigFppfOver B S hS) : Over S := Over.mk (B.inclusion.map T.hom)

/-- The points of an object `G` of the site are the points of the corresponding scheme. -/
def pointsEquiv {G : Over S} (hG : B.Contains G.left) (T : BigFppfOver B S hS) :
    (T ⟶ siteObject B S hS hG G.hom) ≃ (toOver T ⟶ G) where
  toFun f := Over.homMk f.left.hom (congrArg (fun φ ↦ φ.hom) (Over.w f))
  invFun f := Over.homMk (ObjectProperty.homMk f.left) (ObjectProperty.hom_ext _ (Over.w f))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The group structure on the points of a group scheme with values in the objects of the
site. -/
@[instance_reducible]
noncomputable def pointGroup (G : Over S) [GrpObj G] (hG : B.Contains G.left) :
    PointGroup (siteObject B S hS hG G.hom) where
  grp T := (pointsEquiv hG T).group
  comp_mul {T T'} f x y := by
    let _ : Group (T ⟶ siteObject B S hS hG G.hom) := (pointsEquiv hG T).group
    let _ : Group (T' ⟶ siteObject B S hS hG G.hom) := (pointsEquiv hG T').group
    let f' : toOver T' ⟶ toOver T := Over.homMk f.left.hom (congrArg (fun φ ↦ φ.hom) (Over.w f))
    have hf (z : T ⟶ siteObject B S hS hG G.hom) :
        pointsEquiv hG T' (f ≫ z) = f' ≫ pointsEquiv hG T z := rfl
    apply (pointsEquiv hG T').injective
    refine (hf _).trans ?_
    refine (congrArg (f' ≫ ·) (Equiv.apply_symm_apply (pointsEquiv hG T) _)).trans ?_
    refine Eq.trans ?_ (Equiv.apply_symm_apply (pointsEquiv hG T') _).symm
    exact comp_mul f' _ _

end Points

variable {k : Type u} [Field k]

/-- **The quotient of an algebraic group by an invariant relation.** Let `G` be a group scheme of
finite type over a field `k` and let `t s : R ⟶ G` be an equivalence relation, `t` and `s` being
flat and locally of finite presentation and `R ⟶ G ×_k G` being quasi-compact. Assume that `R` is
stable under left translations: if `x` and `y` are equivalent, then so are `g x` and `g y`. There
is a scheme `Y` of finite type over `k` and a morphism `q : G ⟶ Y` over `k` which is flat,
surjective and locally of finite presentation, with `R = G ×_Y G`: the quotient of `G` by `R`,
in the sense of sheaves for the fppf topology, exists and is a scheme of finite type. -/
theorem exists_isFlatQuotient (G : Over (Spec (.of k))) [GrpObj G] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] {R : Over (Spec (.of k))} (t s : R ⟶ G) [hrel : IsEquivalenceRelation t s]
    [ht : Flat t.left] [hs : Flat s.left] [ht' : LocallyOfFinitePresentation t.left]
    [hs' : LocallyOfFinitePresentation s.left]
    (hqc : QuasiCompact (pullback.lift t.left s.left ((Over.w t).trans (Over.w s).symm)))
    (hinv : ∀ (T : Over (Spec (.of k))) (r : T ⟶ R) (g : T ⟶ G),
      ∃ r' : T ⟶ R, r' ≫ t = g * (r ≫ t) ∧ r' ≫ s = g * (r ≫ s)) :
    ∃ (Y : Over (Spec (.of k))) (q : G ⟶ Y), LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom ∧
      IsFlatQuotient t s q := by
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing
    {⊤_ Scheme.{u}, Spec (.of k), Spec (.of (AlgebraicClosure k)), G.left, R.left}
  have hS : B.Contains (Spec (.of k)) := hB _ (by simp)
  have : HasSheafify (BigFppfOver.topology B _ hS) (Type u) := hasSheafify_bigFppfOver B _ hS
  let G' : BigFppfOver B _ hS := siteObject B _ hS (hB G.left (by simp)) G.hom
  let R' : BigFppfOver B _ hS := siteObject B _ hS (hB R.left (by simp)) R.hom
  let t' : R' ⟶ G' := Over.homMk (ObjectProperty.homMk t.left) (ObjectProperty.hom_ext _ (Over.w t))
  let s' : R' ⟶ G' := Over.homMk (ObjectProperty.homMk s.left) (ObjectProperty.hom_ext _ (Over.w s))
  let _ : PointGroup G' := pointGroup G (hB G.left (by simp))
  have h : IsFlatRelation t' s' := ⟨isEquivalenceRelation_left t s hrel, ht, hs, ht', hs'⟩
  have hinv' : IsInvariant t' s' := by
    intro T r g
    let r₀ : toOver T ⟶ R := Over.homMk r.left.hom (congrArg (fun φ ↦ φ.hom) (Over.w r))
    obtain ⟨r₁, h₁, h₂⟩ := hinv _ r₀ (pointsEquiv (hB G.left (by simp)) T g)
    refine ⟨Over.homMk (ObjectProperty.homMk r₁.left) (ObjectProperty.hom_ext _ (Over.w r₁)),
      ?_, ?_⟩
    · apply (pointsEquiv (hB G.left (by simp)) T).injective
      exact h₁.trans (Equiv.apply_symm_apply (pointsEquiv (hB G.left (by simp)) T) _).symm
    · apply (pointsEquiv (hB G.left (by simp)) T).injective
      exact h₂.trans (Equiv.apply_symm_apply (pointsEquiv (hB G.left (by simp)) T) _).symm
  obtain ⟨D, p₁, p₂, ⟨hD⟩, hsq⟩ := exists_square G'
  replace hsq : IsPullback ((BigFppfOver.toScheme B _ hS).map p₁)
    ((BigFppfOver.toScheme B _ hS).map p₂) G.hom G.hom := hsq
  obtain ⟨d, hd₁, hd₂⟩ := BinaryFan.IsLimit.lift' hD t' s'
  have hqs : IsQuasiSeparatedOver B _ hS (quotientSpace t' s') := by
    refine isQuasiSeparatedOver_quotientSpace h hD hd₁ hd₂ ?_
    have hd : (BigFppfOver.toScheme B _ hS).map d ≫ hsq.isoPullback.hom =
        pullback.lift t.left s.left ((Over.w t).trans (Over.w s).symm) := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hsq.isoPullback_hom_fst, pullback.lift_fst, ← Functor.map_comp]
        exact congrArg _ hd₁
      · rw [Category.assoc, hsq.isoPullback_hom_snd, pullback.lift_snd, ← Functor.map_comp]
        exact congrArg _ hd₂
    rw [← hd] at hqc
    have : MorphismProperty.RespectsIso (@QuasiCompact : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact (MorphismProperty.cancel_right_of_respectsIso
      (@QuasiCompact : MorphismProperty Scheme.{u}) _ _).1 hqc
  have hsurj : Surjective t.left := by
    obtain ⟨⟨e⟩⟩ := hrel
    have he : e.r.left ≫ t.left = 𝟙 _ := congrArg CommaMorphism.left e.reflexivity₁
    exact ⟨fun x ↦ ⟨e.r.left x, by rw [← Scheme.Hom.comp_apply, he]; rfl⟩⟩
  have hGc : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have hGn : Nonempty G.left :=
    ⟨(η[G] : 𝟙_ _ ⟶ G).left (IsLocalRing.closedPoint k)⟩
  have hrep := isRepresentable_quotientSpace h hinv' hsurj (hB _ (by simp)) (hB _ (by simp)) hqs
    (inferInstanceAs (LocallyOfFiniteType G.hom)) hGc hGn
  let T₀ := BigFppfOver.toScheme B _ hS
  let e : yoneda.obj (quotientSpace t' s').reprX ≅ quotientSpace t' s' :=
    (quotientSpace t' s').reprW
  let Y' : BigFppfOver B _ hS := (quotientSpace t' s').reprX
  let q' : G' ⟶ Y' := yoneda.preimage (quotientMap t' s' ≫ e.inv)
  have hq' : yoneda.map q' = quotientMap t' s' ≫ e.inv := yoneda.map_preimage _
  have hpb : IsPullback t' s' q' q' := by
    refine IsPullback.of_map_of_faithful yoneda ?_
    rw [hq']
    exact (isPullback_quotientMap h).flip.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm
      (by simp) (by simp) (by simp) (by simp)
  have hprop (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      [P.IsLocalAtTarget Scheme.fppfPrecoverage] (hP : P (T₀.map t')) : P (T₀.map q') := by
    refine (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B _ hS P q').1 ?_
    rw [hq']
    exact MorphismProperty.RespectsIso.postcomp _ e.inv _ (prop_quotientMap h P hP)
  have : MorphismProperty.IsLocalAtTarget (@Flat : MorphismProperty Scheme.{u})
      Scheme.fppfPrecoverage := Stacks.Descent.isLocalAtTarget_fppfPrecoverage _
  have : MorphismProperty.IsLocalAtTarget (@LocallyOfFinitePresentation :
      MorphismProperty Scheme.{u}) Scheme.fppfPrecoverage :=
    Stacks.Descent.isLocalAtTarget_fppfPrecoverage _
  have h₁ : Flat (T₀.map q') := hprop @Flat ht
  have h₂ : LocallyOfFinitePresentation (T₀.map q') := hprop @LocallyOfFinitePresentation ht'
  have h₃ : Surjective (T₀.map q') := hprop @Surjective hsurj
  let Y : Over (Spec (.of k)) := toOver Y'
  have hw : T₀.map q' ≫ Y.hom = G.hom := congrArg (fun φ ↦ φ.hom) (Over.w q')
  have h₄ : LocallyOfFiniteType Y.hom := by
    have : LocallyOfFiniteType (T₀.map q' ≫ Y.hom) := by rw [hw]; infer_instance
    exact locallyOfFiniteType_of_comp_of_fppf (T₀.map q') _
  have h₅ : CompactSpace Y.left :=
    have : CompactSpace (T₀.obj G') := hGc
    h₃.surj.compactSpace (T₀.map q').continuous
  refine ⟨Y, Over.homMk (T₀.map q') hw, h₄, ?_, h₁, h₂, h₃, hpb.map T₀⟩
  exact (quasiCompact_iff_compactSpace Y.hom).2 h₅


end Buffalo.FlatQuotient
