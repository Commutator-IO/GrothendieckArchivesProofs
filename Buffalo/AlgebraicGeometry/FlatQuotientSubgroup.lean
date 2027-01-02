/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.FlatQuotientGroup
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# The quotient of an algebraic group by a subgroup

Let `G` be a group scheme of finite type over a field `k` and `j : H ⟶ G` a monomorphism of group
schemes, `H` being of finite type over `k`; for instance `H` is a closed subgroup scheme of `G`.
Two points `x` and `y` of `G` with values in a scheme `T` are equivalent when `y = x h` for a point
`h` of `H` with values in `T`: the classes are the left cosets `x H`. The theorem
`exists_quotient_subgroup` gives the quotient `G/H`, a scheme of finite type over `k`, with the
action of `G` by left translations. It is the quotient in the sense of sheaves for the fppf
topology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry

universe u

namespace Buffalo

section Over

variable {S : Scheme.{u}} {X Y : Over S}

theorem isPullback_whiskerLeft (A : Over S) (f : X ⟶ Y) :
    IsPullback (A ◁ f) (snd A X) (snd A Y) f := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ lift (c.fst ≫ fst A Y) c.snd)
    (fun c ↦ ?_) (fun c ↦ by simp) fun c m h₁ h₂ ↦ ?_⟩⟩
  · ext1
    · simp
    · simpa using c.condition.symm
  · ext1
    · simpa using congrArg (· ≫ fst A Y) h₁
    · simpa using h₂

theorem isPullback_whiskerRight (A : Over S) (f : X ⟶ Y) :
    IsPullback (f ▷ A) (fst X A) (fst Y A) f := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ lift c.snd (c.fst ≫ snd Y A))
    (fun c ↦ ?_) (fun c ↦ by simp) fun c m h₁ h₂ ↦ ?_⟩⟩
  · ext1
    · simpa using c.condition.symm
    · simp
  · ext1
    · simpa using h₂
    · simpa using congrArg (· ≫ snd Y A) h₁

/-- A property stable under base change passes from `f` to `A × f`. -/
theorem prop_whiskerLeft (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (A : Over S) (f : X ⟶ Y) (hf : P f.left) : P (A ◁ f).left :=
  MorphismProperty.of_isPullback ((isPullback_whiskerLeft A f).map (Over.forget S)).flip hf

/-- A property stable under base change passes from `f` to `f × A`. -/
theorem prop_whiskerRight (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (A : Over S) (f : X ⟶ Y) (hf : P f.left) : P (f ▷ A).left :=
  MorphismProperty.of_isPullback ((isPullback_whiskerRight A f).map (Over.forget S)).flip hf

/-- **The diagonal of a quotient.** A property which descends along flat, surjective and
quasi-compact morphisms passes from `R ⟶ X × X` to the diagonal of `Y`. -/
theorem IsFlatQuotient.prop_diagonal (P : MorphismProperty Scheme.{u})
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] {R : Over S} {t s : R ⟶ X} {q : X ⟶ Y}
    (h : IsFlatQuotient t s q) [QuasiCompact q.left] (hR : P (lift t s).left) :
    P (pullback.diagonal Y.hom) := by
  have := h.flat
  have := h.surj
  have hq : t ≫ q = s ≫ q := Over.OverMorphism.ext h.isPullback.w
  have hsq : IsPullback (t ≫ q) (lift t s) (lift (𝟙 Y) (𝟙 Y)) (q ⊗ₘ q) := by
    have hc (c : PullbackCone (lift (𝟙 Y) (𝟙 Y)) (q ⊗ₘ q)) :
        ∃ r, r ≫ t = c.snd ≫ fst X X ∧ r ≫ s = c.snd ≫ snd X X := by
      refine (h.comp_eq_iff _ _).1 ?_
      have h₁ := congrArg (· ≫ fst Y Y) c.condition
      have h₂ := congrArg (· ≫ snd Y Y) c.condition
      simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id, tensorHom_fst,
        tensorHom_snd] at h₁ h₂ ⊢
      exact h₁.symm.trans h₂
    have hm {T : Over S} (r r' : T ⟶ R) (h₁ : r ≫ lift t s = r' ≫ lift t s) : r = r' := by
      refine Over.OverMorphism.ext (h.isPullback.hom_ext ?_ ?_)
      · simpa using congrArg (fun f ↦ (f ≫ fst X X).left) h₁
      · simpa using congrArg (fun f ↦ (f ≫ snd X X).left) h₁
    have h₁ (c : PullbackCone (lift (𝟙 Y) (𝟙 Y)) (q ⊗ₘ q)) :
        (hc c).choose ≫ lift t s = c.snd := by
      ext1
      · simpa using (hc c).choose_spec.1
      · simpa using (hc c).choose_spec.2
    refine ⟨⟨by ext1 <;> simp [hq]⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ (hc c).choose)
      (fun c ↦ ?_) h₁ fun c m _ h₂ ↦ hm _ _ (h₂.trans (h₁ c).symm)⟩⟩
    have h₂ := congrArg (· ≫ fst Y Y) c.condition
    simp only [Category.assoc, lift_fst, Category.comp_id, tensorHom_fst] at h₂
    rw [reassoc_of% (hc c).choose_spec.1, h₂]
  have hsq' := hsq.map (Over.forget S)
  have hqq : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) (q ⊗ₘ q).left := by
    rw [MonoidalCategory.tensorHom_def, Over.comp_left]
    have h₁ := prop_whiskerRight @Flat X q inferInstance
    have h₂ := prop_whiskerRight @Surjective X q inferInstance
    have h₃ := prop_whiskerRight @QuasiCompact X q inferInstance
    have h₁' := prop_whiskerLeft @Flat Y q inferInstance
    have h₂' := prop_whiskerLeft @Surjective Y q inferInstance
    have h₃' := prop_whiskerLeft @QuasiCompact Y q inferInstance
    exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hΔ' : (lift (𝟙 Y) (𝟙 Y)).left = pullback.diagonal Y.hom := by
    refine pullback.hom_ext ?_ ?_
    · simp
    · simp
  rw [← hΔ']
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := P)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq'.flip hqq hR

/-- **Separated quotients.** The quotient `Y` is separated when `R` is closed in `X × X`. -/
theorem IsFlatQuotient.isSeparated {R : Over S} {t s : R ⟶ X} {q : X ⟶ Y}
    (h : IsFlatQuotient t s q) [QuasiCompact q.left] (hR : IsClosedImmersion (lift t s).left) :
    IsSeparated Y.hom := by
  have := h.prop_diagonal @UniversallyClosed inferInstance
  exact ⟨.of_isPreimmersion _ (pullback.diagonal Y.hom).isClosedMap.isClosed_range⟩

end Over

/-! ## The relation defined by a subgroup -/

section Subgroup

variable {k : Type u} [Field k] {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H]

/-- The second projection of the relation defined by a subgroup `j : H ⟶ G`: the relation is
`G × H`, and the pair `(g, h)` gives the two equivalent points `g` and `g h`. -/
noncomputable abbrev cosetMap (j : H ⟶ G) : G ⊗ H ⟶ G := fst G H * (snd G H ≫ j)

omit [GrpObj H] in
theorem comp_cosetMap (j : H ⟶ G) {T : Over (Spec (.of k))} (r : T ⟶ G ⊗ H) :
    r ≫ cosetMap j = (r ≫ fst G H) * (r ≫ snd G H ≫ j) := comp_mul _ _ _

/-- The relation "`y = x h` for some `h` in `H`" is an equivalence relation. -/
theorem isEquivalenceRelation_coset (j : H ⟶ G) [IsMonHom j] [Mono j] :
    IsEquivalenceRelation (fst G H) (cosetMap j) := by
  let c : PullbackCone (cosetMap j) (fst G H) := pullback.cone (cosetMap j) (fst G H)
  refine ⟨⟨{
    right_cancellation := fun _ a b h₁ h₂ ↦ ?_
    r := lift (𝟙 G) 1
    reflexivity₁ := by simp
    reflexivity₂ := ?_
    s := lift (cosetMap j) (snd G H)⁻¹
    symmetry₁ := by simp
    symmetry₂ := ?_
    t := lift (c.fst ≫ fst G H) ((c.fst ≫ snd G H) * (c.snd ≫ snd G H))
    c := c
    isLimit := pullback.isLimit _ _
    transitivity₁ := by simp
    transitivity₂ := ?_ }⟩⟩
  · rw [comp_cosetMap, comp_cosetMap, h₁, mul_right_inj, ← Category.assoc, ← Category.assoc,
      cancel_mono] at h₂
    ext1
    · exact h₁
    · exact h₂
  · rw [comp_cosetMap, lift_fst, lift_snd_assoc, one_comp, _root_.mul_one]
  · rw [comp_cosetMap, lift_fst, lift_snd_assoc, GrpObj.inv_comp, mul_inv_cancel_right]
  · have hc : (c.fst ≫ fst G H) * (c.fst ≫ snd G H ≫ j) = c.snd ≫ fst G H :=
      (comp_cosetMap j c.fst).symm.trans c.condition
    rw [comp_cosetMap, comp_cosetMap, lift_fst, lift_snd_assoc, MonObj.mul_comp, ← hc,
      Category.assoc, Category.assoc, _root_.mul_assoc]

omit [GrpObj H] in
/-- The translation `(g, h) ↦ (g h, h)` of `G × H`. -/
theorem exists_cosetIso (j : H ⟶ G) : ∃ θ : G ⊗ H ≅ G ⊗ H, θ.hom ≫ fst G H = cosetMap j := by
  refine ⟨⟨lift (cosetMap j) (snd G H), lift (fst G H * (snd G H ≫ j)⁻¹) (snd G H), ?_, ?_⟩, ?_⟩
  · ext1
    · rw [Category.assoc, lift_fst, comp_mul, lift_fst, GrpObj.comp_inv, lift_snd_assoc,
        mul_inv_cancel_right, Category.id_comp]
    · simp
  · ext1
    · rw [Category.assoc, lift_fst, comp_mul, lift_fst, lift_snd_assoc, inv_mul_cancel_right,
        Category.id_comp]
    · simp
  · simp

omit [GrpObj H] in
/-- A property stable under base change passes from `j : H ⟶ G` to the relation
`G × H ⟶ G × G`, `(g, h) ↦ (g, g h)`. -/
theorem prop_lift_cosetMap (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [P.RespectsIso] (j : H ⟶ G) (hj : P j.left) : P (lift (fst G H) (cosetMap j)).left := by
  obtain ⟨τ, hτ⟩ : ∃ τ : G ⊗ G ≅ G ⊗ G, τ.hom = lift (fst G G) (fst G G * snd G G) :=
    ⟨⟨lift (fst G G) (fst G G * snd G G), lift (fst G G) ((fst G G)⁻¹ * snd G G), by
      ext1
      · simp
      · rw [Category.assoc, lift_snd, comp_mul, GrpObj.comp_inv, lift_fst, lift_snd,
          inv_mul_cancel_left, Category.id_comp], by
      ext1
      · simp
      · rw [Category.assoc, lift_snd, comp_mul, lift_fst, lift_snd,
          mul_inv_cancel_left, Category.id_comp]⟩, rfl⟩
  have h : lift (fst G H) (cosetMap j) = G ◁ j ≫ τ.hom := by
    ext1
    · simp [hτ]
    · simp only [hτ, lift_snd, Category.assoc, comp_mul, whiskerLeft_fst, whiskerLeft_snd]
  rw [h, Over.comp_left]
  exact (P.cancel_right_of_respectsIso _ _).2 (prop_whiskerLeft P G j hj)

/-- **The quotient of an algebraic group by a subgroup.** Let `G` be a group scheme of finite type
over a field `k`, and let `j : H ⟶ G` be a monomorphism of group schemes over `k`, `H` being of
finite type. The quotient `Y = G/H` exists: it is a scheme of finite type over `k`, with a
projection `q : G ⟶ Y` which is flat, surjective and locally of finite presentation, and with
`G ×_k H = G ×_Y G` by `(g, h) ↦ (g, g h)`. So `Y` is the quotient of `G` by `H` acting on the
right, in the sense of sheaves for the fppf topology, and `q x = q y` when `x` and `y` are in the
same left coset. If `H` is closed in `G`, then `Y` is separated. The group `G` acts on `Y` by
`g • q(x) = q(g x)`, and this action is transitive for the fppf topology: `Y` is a homogeneous
space under `G`. -/
theorem exists_quotient_subgroup [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    [LocallyOfFiniteType H.hom] [QuasiCompact H.hom] (j : H ⟶ G) [IsMonHom j] [Mono j] :
    ∃ (Y : Over (Spec (.of k))) (q : G ⟶ Y) (a : G ⊗ Y ⟶ Y),
      LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom ∧
      (IsClosedImmersion j.left → IsSeparated Y.hom) ∧
      IsFlatQuotient (fst G H) (cosetMap j) q ∧
      (∀ (T : Over (Spec (.of k))) (x y : T ⟶ G),
        x ≫ q = y ≫ q ↔ ∃ h : T ⟶ H, y = x * (h ≫ j)) ∧
      (∀ (T : Over (Spec (.of k))) (g x : T ⟶ G), lift g (x ≫ q) ≫ a = (g * x) ≫ q) ∧
      (∀ (T : Over (Spec (.of k))) (y : T ⟶ Y), lift (1 : T ⟶ G) y ≫ a = y) ∧
      (∀ (T : Over (Spec (.of k))) (g g' : T ⟶ G) (y : T ⟶ Y),
        lift g (lift g' y ≫ a) ≫ a = lift (g * g') y ≫ a) ∧
      ∀ (T : Over (Spec (.of k))) (y y' : T ⟶ Y), ∃ (T' : Over (Spec (.of k))) (c : T' ⟶ T)
        (g : T' ⟶ G), Flat c.left ∧ Surjective c.left ∧ LocallyOfFinitePresentation c.left ∧
        lift g (c ≫ y) ≫ a = c ≫ y' := by
  have hrel := isEquivalenceRelation_coset j
  obtain ⟨θ, hθ⟩ := exists_cosetIso j
  have : IsLocallyNoetherian (Spec (.of k)) := isLocallyNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have ht : LocallyOfFiniteType (fst G H).left :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst G.hom H.hom))
  have ht₁ : Flat (fst G H).left := inferInstanceAs (Flat (pullback.fst G.hom H.hom))
  have ht₂ : LocallyOfFinitePresentation (fst G H).left :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 ht
  have hs : (cosetMap j).left = θ.hom.left ≫ (fst G H).left := by rw [← hθ, Over.comp_left]
  have hs₁ : Flat (cosetMap j).left := by rw [hs]; infer_instance
  have hs₂ : LocallyOfFinitePresentation (cosetMap j).left := by rw [hs]; infer_instance
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have : CompactSpace (G ⊗ H).left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst G.hom H.hom)
  have : IsLocallyNoetherian (G ⊗ H).left :=
    LocallyOfFiniteType.isLocallyNoetherian (fst G H).left
  have : IsNoetherian (G ⊗ H).left := {}
  have : IsNoetherian G.left := {}
  have hinv : ∀ (T : Over (Spec (.of k))) (r : T ⟶ G ⊗ H) (g : T ⟶ G),
      ∃ r' : T ⟶ G ⊗ H, r' ≫ fst G H = g * (r ≫ fst G H) ∧
        r' ≫ cosetMap j = g * (r ≫ cosetMap j) := fun T r g ↦
    ⟨lift (g * (r ≫ fst G H)) (r ≫ snd G H), by simp, by
      rw [comp_cosetMap, comp_cosetMap, lift_fst, lift_snd_assoc, Category.assoc,
        _root_.mul_assoc]⟩
  obtain ⟨Y, q, h₁, h₂, hq⟩ := FlatQuotient.exists_isFlatQuotient G (fst G H) (cosetMap j)
    inferInstance hinv
  obtain ⟨a, ha⟩ := hq.exists_action hinv
  refine ⟨Y, q, a, h₁, h₂, fun hj ↦ hq.isSeparated ?_, hq, fun T x y ↦ ?_, ha⟩
  · exact prop_lift_cosetMap @IsClosedImmersion j hj
  · rw [hq.comp_eq_iff]
    constructor
    · rintro ⟨r, rfl, rfl⟩
      exact ⟨r ≫ snd G H, by rw [comp_cosetMap, Category.assoc]⟩
    · rintro ⟨h, rfl⟩
      exact ⟨lift x h, by simp, by rw [comp_cosetMap, lift_fst, lift_snd_assoc]⟩

end Subgroup

end Buffalo
