/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart04b
public import Buffalo.AlgebraicGeometry.AGPart04d
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.RingTheory.LocalProperties.Invertible
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 04: gluing of morphisms, invertible quotients

* morphisms from a scheme to a locally ringed space glue on an open covering;
* a morphism of ringed spaces between affine schemes that is not a morphism of schemes;
* an ideal that is locally free of rank `1` and not free;
* the invertible quotients of a free module of rank `n` are the quotients by the direct summands of
  rank `n - 1`.

## References

* the Buffalo lectures on algebraic geometry (1973), 13 June 1973, video `thSz9ZHDK9o`
  (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace Module

universe u

namespace Buffalo.AG.Part04

noncomputable section

/-! ### Gluing of morphisms -/

section GlueMorphisms

variable {X : Scheme.{u}} (𝒰 : Scheme.OpenCover.{u} X)

/-- The gluing of the `X_i` in the category of locally ringed spaces is `X`. -/
def gluedToLRS : 𝒰.gluedCover.toLocallyRingedSpaceGlueData.toGlueData.glued ⟶
    X.toLocallyRingedSpace :=
  𝒰.gluedCover.isoLocallyRingedSpace.inv ≫ 𝒰.fromGlued.toLRSHom

instance : IsIso (gluedToLRS 𝒰) := by
  have : IsIso (𝒰.fromGlued.toLRSHom) :=
    inferInstanceAs (IsIso (Scheme.forgetToLocallyRingedSpace.map 𝒰.fromGlued))
  exact IsIso.comp_isIso

theorem ι_gluedToLRS (i : 𝒰.I₀) :
    𝒰.gluedCover.toLocallyRingedSpaceGlueData.toGlueData.ι i ≫ gluedToLRS 𝒰 =
      (𝒰.f i).toLRSHom := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ 𝒰.fromGlued.toLRSHom)
    (𝒰.gluedCover.ι_isoLocallyRingedSpace_inv i)).trans ?_
  exact congrArg Scheme.Hom.toLRSHom (𝒰.ι_fromGlued i)

/-- thSz9ZHDK9o-13648 (3:47:28) [prop] For an open covering `(X_i)` of a scheme `X` and a locally
ringed space `Y`, `Hom(X, Y) → ∏ Hom(X_i, Y) ⇉ ∏ Hom(X_{ij}, Y)` is exact
(`X_{ij} = X_i ×_X X_j = X_i ∩ X_j`), the morphisms being those of locally ringed spaces. -/
@[buffalo "thSz9ZHDK9o-13648"]
theorem prop_13648_locallyRingedSpace {Y : LocallyRingedSpace.{u}} :
    (∀ g g' : X.toLocallyRingedSpace ⟶ Y,
      (∀ i, (𝒰.f i).toLRSHom ≫ g = (𝒰.f i).toLRSHom ≫ g') → g = g') ∧
    ∀ f : ∀ i, (𝒰.X i).toLocallyRingedSpace ⟶ Y,
      (∀ i j, (pullback.fst (𝒰.f i) (𝒰.f j)).toLRSHom ≫ f i =
        (pullback.snd (𝒰.f i) (𝒰.f j)).toLRSHom ≫ f j) →
      ∃ g : X.toLocallyRingedSpace ⟶ Y, ∀ i, (𝒰.f i).toLRSHom ≫ g = f i := by
  let D := 𝒰.gluedCover.toLocallyRingedSpaceGlueData.toGlueData
  refine ⟨fun g g' h => ?_, fun f hf => ?_⟩
  · rw [← cancel_epi (gluedToLRS 𝒰)]
    refine Multicoequalizer.hom_ext D.diagram _ _ fun i => ?_
    have h1 : D.ι i ≫ gluedToLRS 𝒰 = (𝒰.f i).toLRSHom := ι_gluedToLRS 𝒰 i
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) h1).trans ((h i).trans ?_))
    exact (congrArg (· ≫ g') h1).symm.trans (Category.assoc _ _ _)
  · let k : D.glued ⟶ Y := Multicoequalizer.desc D.diagram Y (fun i => f i) (by
      rintro ⟨i, j⟩
      refine (hf i j).trans ?_
      have h1 : (pullback.snd (𝒰.f i) (𝒰.f j)) =
          (pullbackSymmetry (𝒰.f i) (𝒰.f j)).hom ≫ pullback.fst (𝒰.f j) (𝒰.f i) :=
        (pullbackSymmetry_hom_comp_fst _ _).symm
      rw [h1]
      rfl)
    have hk : ∀ i, D.ι i ≫ k = f i := fun i => Multicoequalizer.π_desc D.diagram Y _ _ i
    refine ⟨inv (gluedToLRS 𝒰) ≫ k, fun i => ?_⟩
    have h1 : D.ι i ≫ gluedToLRS 𝒰 = (𝒰.f i).toLRSHom := ι_gluedToLRS 𝒰 i
    refine (congrArg (· ≫ inv (gluedToLRS 𝒰) ≫ k) h1).symm.trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (D.ι i ≫ ·) (IsIso.hom_inv_id_assoc _ k)).trans (hk i)

end GlueMorphisms

/-! ### A morphism of ringed spaces that is not local -/

/-- A morphism of ringed spaces `X ⟶ Y` with constant value `y` on points, defined by a ring
homomorphism from the local ring of `Y` at `y` to the global sections of `X`. -/
def constHom (X Y : SheafedSpace CommRingCat.{u}) (y : Y)
    (ρ : Y.presheaf.stalk y ⟶ X.presheaf.obj (op ⊤)) : X ⟶ Y :=
  let b : X.carrier ⟶ Y.carrier := TopCat.ofHom (ContinuousMap.const X y)
  have hterm : ∀ U : (Opens Y)ᵒᵖ, y ∉ U.unop → (Opens.map b).obj U.unop = ⊥ := fun _ h =>
    Opens.ext (Set.eq_empty_of_forall_notMem fun _ hx => h hx)
  open scoped Classical in
  InducedCategory.homMk
    { base := b
      c :=
        { app := fun U =>
            if h : y ∈ U.unop then
              Y.presheaf.germ U.unop y h ≫ ρ ≫
                X.presheaf.map (homOfLE (le_top : (Opens.map b).obj U.unop ≤ ⊤)).op
            else (X.sheaf.isTerminalOfEqEmpty (hterm U h)).from _
          naturality := fun U V f => by
            by_cases hV : y ∈ V.unop
            · have hU : y ∈ U.unop := f.unop.le hV
              rw [dite_eq_left hV, dite_eq_left hU]
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ _) (Y.presheaf.germ_res f.unop y hV)).trans ?_
              refine Eq.trans ?_ (Category.assoc _ _ _).symm
              refine congrArg (Y.presheaf.germ U.unop y hU ≫ ·) ?_
              refine Eq.trans ?_ (Category.assoc _ _ _).symm
              exact congrArg (ρ ≫ ·) (X.presheaf.map_comp _ _)
            · exact (X.sheaf.isTerminalOfEqEmpty (hterm V hV)).hom_ext _ _ } }

theorem constHom_app (X Y : SheafedSpace CommRingCat.{u}) (y : Y)
    (ρ : Y.presheaf.stalk y ⟶ X.presheaf.obj (op ⊤)) :
    ((constHom X Y y ρ).hom.c.app (op ⊤) : Y.presheaf.obj (op ⊤) ⟶ X.presheaf.obj (op ⊤)) =
      Y.presheaf.germ ⊤ y trivial ≫ ρ := by
  refine (dite_eq_left (show y ∈ (⊤ : Opens Y) from trivial)).trans ?_
  refine congrArg (Y.presheaf.germ ⊤ y trivial ≫ ·) ?_
  exact (congrArg (ρ ≫ ·) (X.presheaf.map_id (op ⊤))).trans (Category.comp_id _)

/-- thSz9ZHDK9o-12148 (3:22:28) [cex] For `V` a discrete valuation ring with fraction field `K`,
there is a morphism of ringed spaces `φ : Spec K ⟶ Spec V` that sends the point to the closed
point and induces the inclusion `V → K` on global sections. It is not local, and it is not of the
form `Spec u` for a ring homomorphism `u : V → K` (nor any morphism of schemes). -/
@[buffalo "thSz9ZHDK9o-12148"]
theorem cex_12148_ringedSpace (V K : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] :
    ∃ φ : (Spec (.of K)).toSheafedSpace ⟶ (Spec (.of V)).toSheafedSpace,
      (∀ x, φ.hom.base x = IsLocalRing.closedPoint V) ∧
      (Scheme.ΓSpecIso (.of V)).inv ≫
          (φ.hom.c.app (op ⊤) : Γ(Spec (.of V), ⊤) ⟶ Γ(Spec (.of K), ⊤)) =
        CommRingCat.ofHom (algebraMap V K) ≫ (Scheme.ΓSpecIso (.of K)).inv ∧
      (¬ ∀ x, IsLocalHom (φ.hom.stalkMap x).hom) ∧
      (¬ ∃ g : Spec (.of K) ⟶ Spec (.of V), g.toLRSHom.toShHom = φ) ∧
      ¬ ∃ u : V →+* K, (Spec.map (CommRingCat.ofHom u)).toLRSHom.toShHom = φ := by
  let ρ : (Spec (.of V)).presheaf.stalk (IsLocalRing.closedPoint V) ⟶ Γ(Spec (.of K), ⊤) :=
    (stalkClosedPointIso (.of V)).hom ≫ CommRingCat.ofHom (algebraMap V K) ≫
      (Scheme.ΓSpecIso (.of K)).inv
  let φ := constHom (Spec (.of K)).toSheafedSpace (Spec (.of V)).toSheafedSpace
    (IsLocalRing.closedPoint V) ρ
  have hb : ∀ x, φ.hom.base x = IsLocalRing.closedPoint V := fun _ => rfl
  have hc : (Scheme.ΓSpecIso (.of V)).inv ≫
      (φ.hom.c.app (op ⊤) : Γ(Spec (.of V), ⊤) ⟶ Γ(Spec (.of K), ⊤)) =
        CommRingCat.ofHom (algebraMap V K) ≫ (Scheme.ΓSpecIso (.of K)).inv := by
    have h1 : (φ.hom.c.app (op ⊤) : Γ(Spec (.of V), ⊤) ⟶ Γ(Spec (.of K), ⊤)) =
        (Scheme.ΓSpecIso (.of V)).hom ≫ CommRingCat.ofHom (algebraMap V K) ≫
          (Scheme.ΓSpecIso (.of K)).inv := by
      refine (constHom_app _ _ _ ρ).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact congrArg (· ≫ (CommRingCat.ofHom (algebraMap V K) ≫ (Scheme.ΓSpecIso (.of K)).inv))
        (germ_stalkClosedPointIso_hom (.of V))
    refine (congrArg ((Scheme.ΓSpecIso (.of V)).inv ≫ ·) h1).trans ?_
    exact Iso.inv_hom_id_assoc _ _
  have hg : ¬ ∃ g : Spec (.of K) ⟶ Spec (.of V), g.toLRSHom.toShHom = φ := by
    rintro ⟨g, hg⟩
    obtain ⟨u, rfl⟩ := Spec.map_surjective g
    have h1 : u = CommRingCat.ofHom (algebraMap V K) := by
      rw [← cancel_mono (Scheme.ΓSpecIso (.of K)).inv, ← hc]
      refine (Scheme.ΓSpecIso_inv_naturality u).trans ?_
      refine congrArg ((Scheme.ΓSpecIso (.of V)).inv ≫ ·) ?_
      rw [← hg]
      rfl
    let x : PrimeSpectrum K := ⊥
    have h2 : PrimeSpectrum.comap u.hom x = IsLocalRing.closedPoint V := by
      have h3 := hb x
      rw [← hg] at h3
      exact h3
    rw [h1] at h2
    exact ((cex_12148 V K).2 x).2 (((cex_12148 V K).2 x).1.symm.trans
      (congrArg PrimeSpectrum.asIdeal h2))
  refine ⟨φ, hb, hc, fun h => hg ⟨⟨⟨φ.hom, h⟩⟩, rfl⟩, hg, ?_⟩
  rintro ⟨u, hu⟩
  exact hg ⟨_, hu⟩

/-! ### An ideal that is locally free and not free -/

/-- If a homomorphism `φ : A → L` is injective and `f L ⊂ φ(A)`, then `L_f` is free of
rank `1`. -/
theorem nonempty_localizedModule_equiv {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    (f : A) (φ : A →ₗ[A] L) (hφ : Function.Injective φ) (h : ∀ x : L, ∃ a, φ a = f • x) :
    Nonempty (LocalizedModule (Submonoid.powers f) L ≃ₗ[Localization (Submonoid.powers f)]
      Localization (Submonoid.powers f)) := by
  let S := Submonoid.powers f
  let g := IsLocalizedModule.map S (Algebra.linearMap A (Localization S))
    (LocalizedModule.mkLinearMap S L) φ
  have hg1 : Function.Injective g := IsLocalizedModule.map_injective S _ _ φ hφ
  have hg2 : Function.Surjective g := by
    intro y
    obtain ⟨⟨x, s⟩, rfl⟩ :=
      IsLocalizedModule.mk'_surjective S (LocalizedModule.mkLinearMap S L) y
    obtain ⟨a, ha⟩ := h x
    refine ⟨IsLocalizedModule.mk' (Algebra.linearMap A (Localization S)) a
      (s * ⟨f, 1, pow_one f⟩), ?_⟩
    refine (IsLocalizedModule.map_mk' S _ _ φ a _).trans ?_
    rw [ha]
    refine (IsLocalizedModule.mk'_eq_mk'_iff _ _ _ _ _).2 ⟨1, ?_⟩
    rw [one_smul, one_smul, mul_smul]
    rfl
  exact ⟨((LinearEquiv.ofBijective g ⟨hg1, hg2⟩).extendScalarsOfIsLocalization S
    (Localization S)).symm⟩

/-- The ideal `(2, 1 + √-5)` of `ℤ[√-5]`. -/
abbrev idealL : Ideal (ℤ√(-5)) := Ideal.span {(2 : ℤ√(-5)), 1 + Zsqrtd.sqrtd}

theorem mul_eq_zero_left {a b : ℤ√(-5)} (hb : b ≠ 0) (h : a * b = 0) : a = 0 := by
  have h1 := congrArg Zsqrtd.norm h
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero] at h1
  have h2 : b.norm ≠ 0 := fun h3 => hb ((Zsqrtd.norm_eq_zero_iff (by norm_num) b).1 h3)
  exact (Zsqrtd.norm_eq_zero_iff (by norm_num) a).1 ((mul_eq_zero.1 h1).resolve_right h2)

/-- thSz9ZHDK9o-23642 (6:34:02) [cex] Being free of rank `1` is not local on the spectrum: in
`k' = ℤ[√-5]`, the elements `2, 3` generate the unit ideal, and for `L = (2, 1 + √-5)` the
localizations `L_2` and `L_3` are free of rank `1` over `k'_2` and `k'_3`, but `L` is not free of
rank `1` over `k'`. -/
@[buffalo "thSz9ZHDK9o-23642"]
theorem cex_23642_locallyFree :
    Ideal.span {(2 : ℤ√(-5)), 3} = ⊤ ∧
      (∀ f ∈ ({2, 3} : Set (ℤ√(-5))),
        Nonempty (LocalizedModule (Submonoid.powers f) idealL ≃ₗ[Localization (Submonoid.powers f)]
          Localization (Submonoid.powers f))) ∧
      ¬ Nonempty (idealL ≃ₗ[ℤ√(-5)] ℤ√(-5)) := by
  have hinj : ∀ y : idealL, y.val ≠ 0 →
      Function.Injective (LinearMap.toSpanSingleton (ℤ√(-5)) idealL y) := by
    intro y hy
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    exact mul_eq_zero_left hy (congrArg Subtype.val ha)
  have h2 : (2 : ℤ√(-5)) ∈ idealL := Ideal.subset_span (Set.mem_insert _ _)
  have h6 : (1 + Zsqrtd.sqrtd : ℤ√(-5)) ∈ idealL :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  refine ⟨?_, ?_, ?_⟩
  · refine (Ideal.eq_top_iff_one _).2 (Ideal.mem_span_pair.2 ⟨-1, 1, ?_⟩)
    norm_num
  · rintro f (rfl | rfl)
    · refine nonempty_localizedModule_equiv _
        (LinearMap.toSpanSingleton (ℤ√(-5)) idealL ⟨2, h2⟩) (hinj _ ?_) fun x => ?_
      · exact fun h => absurd (congrArg Zsqrtd.re h)
          (show ¬ (2 : ℤ√(-5)).re = (0 : ℤ√(-5)).re by decide)
      · exact ⟨x.val, Subtype.ext (mul_comm _ _)⟩
    · refine nonempty_localizedModule_equiv _
        (LinearMap.toSpanSingleton (ℤ√(-5)) idealL ⟨_, h6⟩) (hinj _ ?_) fun x => ?_
      · exact fun h => absurd (congrArg Zsqrtd.im h)
          (show ¬ (1 + Zsqrtd.sqrtd : ℤ√(-5)).im = (0 : ℤ√(-5)).im by decide)
      · obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 x.property
        refine ⟨a * (1 - Zsqrtd.sqrtd) + 3 * b, Subtype.ext ?_⟩
        have h5 : (Zsqrtd.sqrtd * Zsqrtd.sqrtd : ℤ√(-5)) = -5 := by decide
        change (a * (1 - Zsqrtd.sqrtd) + 3 * b) * (1 + Zsqrtd.sqrtd) = 3 * x.val
        rw [← hab]
        linear_combination (-a) * h5
  · rintro ⟨e⟩
    refine cex_23642 ⟨(e.symm 1).val, le_antisymm (fun x hx => ?_) ?_⟩
    · refine Submodule.mem_span_singleton.2 ⟨e ⟨x, hx⟩, ?_⟩
      have h1 : e ⟨x, hx⟩ • e.symm 1 = ⟨x, hx⟩ := by
        rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
      exact congrArg Subtype.val h1
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 (e.symm 1).property

/-! ### Invertible quotients and direct summands -/

section Quotients

variable {A V : Type u} [CommRing A] [AddCommGroup V] [Module A V]

theorem rankAtStalk_eq_one (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (p : PrimeSpectrum A) : rankAtStalk L p = 1 := by
  have : Module.Free (Localization.AtPrime p.asIdeal)
    (LocalizedModule p.asIdeal.primeCompl L) := Module.free_of_flat_of_isLocalRing
  exact Module.Invertible.finrank_eq_one _ _

theorem invertible_of_rankAtStalk_eq_one (L : Type u) [AddCommGroup L] [Module A L]
    [Module.Finite A L] [Module.Projective A L] (h : ∀ p : PrimeSpectrum A, rankAtStalk L p = 1) :
    Module.Invertible A L := by
  refine Module.Invertible.of_localized_maximal fun m _ => ?_
  have : Module.Free (Localization.AtPrime m) (LocalizedModule m.primeCompl L) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq_one (h ⟨m, inferInstance⟩)
  exact Module.Invertible.congr e

variable [Module.Free A V] [Module.Finite A V]

/-- thSz9ZHDK9o-24039 (6:40:39) [prop] For `V` free of rank `n` over `A` (the ring `k'` of the
entry, `V` standing for `V_{k'}`), the invertible quotients `V ⟶ L` correspond to the submodules
`K = Ker(V ⟶ L)` of `V` which are direct summands and have rank `n - 1` at every prime of `A`:
`V/K` is invertible if and only if `K` has a complement and `rk_𝔭 K + 1 = n` for all `𝔭`. -/
@[buffalo "thSz9ZHDK9o-24039"]
theorem prop_24039_iff (K : Submodule A V) :
    Module.Invertible A (V ⧸ K) ↔
      (∃ C : Submodule A V, IsCompl K C) ∧
        ∀ p : PrimeSpectrum A, rankAtStalk K p + 1 = finrank A V := by
  have key : ∀ C : Submodule A V, IsCompl K C → Module.Finite A K ∧ Module.Projective A K ∧
      Module.Finite A C ∧ Module.Projective A C ∧
      ∀ p : PrimeSpectrum A, rankAtStalk K p + rankAtStalk (V ⧸ K) p = finrank A V := by
    intro C h
    have aux : ∀ K C : Submodule A V, IsCompl K C → Module.Finite A K ∧ Module.Projective A K := by
      intro K C h
      have h1 : Function.Surjective (K.projectionOnto C h) := by
        intro x
        exact ⟨x, Submodule.projectionOnto_apply_left h x⟩
      refine ⟨Module.Finite.of_surjective _ h1, Module.Projective.of_split K.subtype
        (K.projectionOnto C h) ?_⟩
      ext x
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_left h x)
    obtain ⟨h1, h2⟩ := aux K C h
    obtain ⟨h3, h4⟩ := aux C K h.symm
    refine ⟨h1, h2, h3, h4, fun p => ?_⟩
    rw [rankAtStalk_eq_of_equiv (Submodule.quotientEquivOfIsCompl K C h)]
    have h5 := congrFun (rankAtStalk_prod (R := A) K C) p
    rw [rankAtStalk_eq_of_equiv (Submodule.prodEquivOfIsCompl K C h),
      rankAtStalk_eq_finrank_of_free] at h5
    exact h5.symm
  constructor
  · intro hL
    obtain ⟨C, hC⟩ := prop_24039 K.mkQ K.mkQ_surjective
    rw [Submodule.ker_mkQ] at hC
    refine ⟨⟨C, hC⟩, fun p => ?_⟩
    rw [← rankAtStalk_eq_one (V ⧸ K) p]
    exact (key C hC).2.2.2.2 p
  · rintro ⟨⟨C, hC⟩, hr⟩
    obtain ⟨-, -, h3, h4, h5⟩ := key C hC
    let e := Submodule.quotientEquivOfIsCompl K C hC
    have : Module.Finite A (V ⧸ K) := Module.Finite.equiv e.symm
    have : Module.Projective A (V ⧸ K) := Module.Projective.of_equiv e.symm
    refine invertible_of_rankAtStalk_eq_one _ fun p => ?_
    have h6 := h5 p
    have h7 := hr p
    omega

/-- The condition of being a direct summand cannot be omitted in `prop_24039_iff`: `2ℤ × 0 ⊂ ℤ²`
has rank `1` at every prime, but the quotient is not invertible. -/
theorem prop_24039_needs_summand :
    ∃ K : Submodule ℤ (Fin 2 → ℤ), (∀ p : PrimeSpectrum ℤ, rankAtStalk K p + 1 = 2) ∧
      ¬ Module.Invertible ℤ ((Fin 2 → ℤ) ⧸ K) := by
  let v : Fin 2 → ℤ := ![2, 0]
  have hv : Function.Injective (LinearMap.toSpanSingleton ℤ (Fin 2 → ℤ) v) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h1 : a * 2 = 0 := congrFun ha 0
    omega
  refine ⟨LinearMap.range (LinearMap.toSpanSingleton ℤ (Fin 2 → ℤ) v), fun p => ?_, fun h => ?_⟩
  · rw [← rankAtStalk_eq_of_equiv (LinearEquiv.ofInjective _ hv), rankAtStalk_self]
    rfl
  · let K := LinearMap.range (LinearMap.toSpanSingleton ℤ (Fin 2 → ℤ) v)
    let x : (Fin 2 → ℤ) ⧸ K := K.mkQ ![1, 0]
    have h1 : (2 : ℤ) • x = 0 := by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨1, ?_⟩
      ext i
      fin_cases i <;> rfl
    have h2 : x = 0 := (smul_eq_zero.1 h1).resolve_left two_ne_zero
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero K).1 h2
    have h3 : a * 2 = 1 := congrFun ha 0
    omega

end Quotients

end

end Buffalo.AG.Part04
