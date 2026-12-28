/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07SegreBundleStacks
public import Buffalo.AlgebraicGeometry.AGPart07ProjectiveStacks
public import StacksFrontier.AlgebraicGeometry.Divisors.NormalSheafEvaluation

/-!
# Buffalo, algebraic geometry, part 07: the Segre morphism on a product of two bundles

Let `E` and `F` be quasi-coherent modules on `Y`, and let `i₁ : X ⟶ ℙ(E)` and `i₂ : X ⟶ ℙ(F)` be
given by invertible quotients `α : f^*E ⟶ L` and `β : f^*F ⟶ N`. If `(i₁, i₂)` is an immersion into
`ℙ(E) ×_Y ℙ(F)`, the morphism `X ⟶ ℙ(E ⊗ F)` given by `α ⊗ β` is an immersion. No hypothesis is
made on `i₁` or `i₂` alone. This file also has two functorial properties of the bundles: a quotient
`E ⟶ E'` with `E'` of finite type defines a closed immersion `ℙ(E') ⟶ ℙ(E)`, and `ℙ(g^*G)` is the
inverse image of `ℙ(G)`, in the form used for the composition of very ample modules.

## Main results

* `Buffalo.AG.Part07.isImmersion_of_classifies_tensor_of_lift`: the Segre morphism.
* `Buffalo.AG.Part07.exists_isClosedImmersion_of_epi`: `ℙ(E') ⟶ ℙ(E)` for a quotient `E ⟶ E'`.
* `Buffalo.AG.Part07.isImmersion_lift_of_classifies_pullback`: from `ℙ(g^*G)` to `ℙ(G) ×_Z Y`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (7:21:51, 8:59:58)
* [EGA II] 4.1.4, 4.3.3
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.RelativeProj Stacks.Divisors Buffalo.AG.Part07.BundleQuotient
open Buffalo.AG.Part07.TensorQuotient
open Stacks.NonvanishingLocusRestrict (nonvanishingLocusOn)

universe u

namespace Buffalo.AG.Part07

section Swap

variable {X X' : Scheme.{u}}

/-- Two morphisms from `M ⊗ K` which agree on the sections `x ⊗ y` are equal. -/
theorem twist_hom_ext {M K H : X.Modules} {a b : (twistFunctor K).obj M ⟶ H}
    (h : ∀ (U : X.Opens) (x : M.val.obj (op U)) (y : K.val.obj (op U)),
      a.val.app (op U) (tmulSection M K U x y) = b.val.app (op U) (tmulSection M K U x y)) :
    a = b := by
  let A := Stacks.SheafOfModules.Invertible.structureSheafificationAdjunction X.sheaf.obj
    X.ringCatSheaf.property
  apply (A.homEquiv (PresheafOfModules.tensorObj (O := X.sheaf.obj) M.val K.val) H).injective
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  exact h U.unop

/-- The isomorphism `M ⊗ K ≅ K ⊗ M`. -/
def swapIso (M K : X.Modules) : (twistFunctor K).obj M ≅ (twistFunctor M).obj K :=
  Stacks.SheafOfModules.tensorSheafBraiding X.sheaf.obj X.ringCatSheaf.property M K

theorem swapIso_app (M K : X.Modules) (U : X.Opens) (x : M.val.obj (op U)) (y : K.val.obj (op U)) :
    (swapIso M K).hom.val.app (op U) (tmulSection M K U x y) = tmulSection K M U y x :=
  Stacks.SheafOfModules.tensorSheafBraiding_hom_toSheafify X.sheaf.obj X.ringCatSheaf.property
    M K (op U) x y

theorem tensorMor_swapIso {M M' K K' : X.Modules} (a : M ⟶ M') (b : K ⟶ K') :
    tensorMor a b ≫ (swapIso M' K').hom = (swapIso M K).hom ≫ tensorMor b a := by
  refine twist_hom_ext fun U x y => ?_
  change (swapIso M' K').hom.val.app _ ((tensorMor a b).val.app _ _) =
    (tensorMor b a).val.app _ ((swapIso M K).hom.val.app _ _)
  rw [tensorMor_app, swapIso_app, swapIso_app, tensorMor_app]

theorem pullbackTwistIso_swapIso (h : X' ⟶ X) (M K : X.Modules) :
    (Scheme.Modules.pullback h).map (swapIso M K).hom ≫ (pullbackTwistIso h K M).hom =
      (pullbackTwistIso h M K).hom ≫ (swapIso _ _).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _).injective
  refine twist_hom_ext fun U x y => ?_
  change (pullbackTwistIso h K M).hom.val.app _
      (((Scheme.Modules.pullback h).map (swapIso M K).hom).val.app _
        (pullbackSection h _ U (tmulSection M K U x y))) =
    (swapIso _ _).hom.val.app _ ((pullbackTwistIso h M K).hom.val.app _
      (pullbackSection h _ U (tmulSection M K U x y)))
  rw [map_pullbackSection, swapIso_app, pullbackTwistIso_pullbackSection,
    pullbackTwistIso_pullbackSection, swapIso_app]

end Swap

section Quotients

variable {A B C D : Scheme.{u}}

theorem pullbackQuotient_map {M M' : C.Modules} {N : B.Modules} (k : A ⟶ B) {h : B ⟶ C}
    {h' : A ⟶ C} (hk : k ≫ h = h') (u : M ⟶ M') (q : (Scheme.Modules.pullback h).obj M' ⟶ N) :
    pullbackQuotient k hk ((Scheme.Modules.pullback h).map u ≫ q) =
      (Scheme.Modules.pullback h').map u ≫ pullbackQuotient k hk q := by
  have h₀ := (compIso k h h' hk).inv.naturality u
  rw [pullbackQuotient, pullbackQuotient, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact eq_whisker h₀.symm _

theorem pullbackQuotient_compIso_hom {M : D.Modules} {N : B.Modules} (a : A ⟶ B) (b : B ⟶ C)
    (c : C ⟶ D) {ab : A ⟶ C} (hab : a ≫ b = ab) {bc : B ⟶ D} (hbc : b ≫ c = bc) {abc : A ⟶ D}
    (h₁ : a ≫ bc = abc) (h₂ : ab ≫ c = abc) (t : (Scheme.Modules.pullback bc).obj M ⟶ N) :
    pullbackQuotient a hab ((compIso b c bc hbc).hom.app M ≫ t) =
      (compIso ab c abc h₂).hom.app M ≫ pullbackQuotient a h₁ t := by
  have h := compIso_assoc a b c ab hab bc hbc abc h₁ h₂ M
  have k : (compIso a b ab hab).inv.app ((Scheme.Modules.pullback c).obj M) ≫
      (Scheme.Modules.pullback a).map ((compIso b c bc hbc).hom.app M) =
        (compIso ab c abc h₂).hom.app M ≫ (compIso a bc abc h₁).inv.app M := by
    rw [← cancel_mono ((compIso a bc abc h₁).hom.app M), Category.assoc, h, Category.assoc,
      Iso.inv_hom_id_app]
    exact (Iso.inv_hom_id_app_assoc _ _ _).trans (Category.comp_id _).symm
  rw [pullbackQuotient, pullbackQuotient, Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker k _).trans (Category.assoc _ _ _))

variable {Y T : Scheme.{u}} {E E' : Y.Modules} [E.IsQuasicoherent] [E'.IsQuasicoherent]

/-- If `s : ℙ(E') ⟶ ℙ(E)` is given by a morphism `u : E ⟶ E'` and `r` by the quotient `q` of
`f^*E'`, then `r ≫ s` is given by the composite of `f^*u` and `q`. -/
theorem Classifies.comp_map {f : T ⟶ Y} {r : T ⟶ projectiveBundle Y E'} {N : T.Modules}
    {q : (Scheme.Modules.pullback f).obj E' ⟶ N} (hr : Classifies E' r f q) (u : E ⟶ E')
    {s : projectiveBundle Y E' ⟶ projectiveBundle Y E}
    (hs : Classifies E s (projectiveBundleToBase Y E')
      ((Scheme.Modules.pullback _).map u ≫ (tautologicalDatum E').univ)) :
    Classifies E (r ≫ s) f ((Scheme.Modules.pullback f).map u ≫ q) := by
  obtain ⟨e, ι, rfl⟩ := hr
  have h := (hs.pullback r e).comp_iso ι
  rw [pullbackQuotient_map, Category.assoc] at h
  exact h

/-- A quotient `u : E ⟶ E'` defines a monomorphism `ℙ(E') ⟶ ℙ(E)`. -/
theorem Classifies.eq_of_comp_map (u : E ⟶ E') [Epi u]
    {s : projectiveBundle Y E' ⟶ projectiveBundle Y E}
    (hs : Classifies E s (projectiveBundleToBase Y E')
      ((Scheme.Modules.pullback _).map u ≫ (tautologicalDatum E').univ))
    {f : T ⟶ Y} {a a' : T ⟶ projectiveBundle Y E'} {N N' : T.Modules}
    {q : (Scheme.Modules.pullback f).obj E' ⟶ N} {q' : (Scheme.Modules.pullback f).obj E' ⟶ N'}
    (h : Classifies E' a f q) (h' : Classifies E' a' f q') (haa : a ≫ s = a' ≫ s) : a = a' := by
  have h₃ : Classifies E (a ≫ s) f ((Scheme.Modules.pullback f).map u ≫ q') := by
    rw [haa]
    exact h'.comp_map u hs
  obtain ⟨j, hj⟩ := (h.comp_map u hs).exists_iso h₃
  have hj' : q ≫ j.hom = q' :=
    (cancel_epi ((Scheme.Modules.pullback f).map u)).1 ((Category.assoc _ _ _).symm.trans hj)
  have h₄ := h.comp_iso j
  rw [hj'] at h₄
  exact h₄.eq h'

/-- A quotient `u : E ⟶ E'` with `E'` of finite type defines a closed immersion
`ℙ(E') ⟶ ℙ(E)`. -/
theorem exists_isClosedImmersion_of_epi (u : E ⟶ E') [Epi u] [E'.IsFiniteType] :
    ∃ s : projectiveBundle Y E' ⟶ projectiveBundle Y E, IsClosedImmersion s ∧
      Classifies E s (projectiveBundleToBase Y E')
        ((Scheme.Modules.pullback _).map u ≫ (tautologicalDatum E').univ) := by
  have := (tautologicalDatum E').epi_univ
  obtain ⟨s, hs⟩ := exists_classifies (projectiveBundleToBase Y E')
    (tautologicalDatum E').invertible
    ((Scheme.Modules.pullback _).map u ≫ (tautologicalDatum E').univ)
  refine ⟨s, ?_, hs⟩
  have hmono : Mono s := by
    refine ⟨fun {T} a a' h => ?_⟩
    have hb : a' ≫ projectiveBundleToBase Y E' = a ≫ projectiveBundleToBase Y E' := by
      rw [← hs.choose, ← Category.assoc, ← Category.assoc, h]
    exact Classifies.eq_of_comp_map u hs (f := a ≫ projectiveBundleToBase Y E')
      (q := pullbackQuotient a rfl (tautologicalDatum E').univ)
      (q' := pullbackQuotient a' hb (tautologicalDatum E').univ)
      ⟨rfl, Iso.refl _, Category.comp_id _⟩ ⟨hb, Iso.refl _, Category.comp_id _⟩ h
  have hc : IsClosedImmersion (bundlePresentationIso E').inv := by
    have := Iso.isIso_inv (bundlePresentationIso E')
    infer_instance
  have hp : IsProjective (projectiveBundleToBase Y E') :=
    ⟨E', inferInstance, inferInstance,
      Stacks.SymGraded.isQuasicoherentPieces_of_isQuasicoherent E', (bundlePresentationIso E').inv,
      hc, bundlePresentationIso_inv_comp_toBase E'⟩
  have hp' := hp.isProper
  have hsep : IsSeparated (projectiveBundleToBase Y E) := by
    have h₁ := Stacks.AlgebraicGeometry.RelativeProjSeparated.isSeparated_toBase _
      (symGradedBundle E)
    have h₂ := Iso.isIso_inv (bundlePresentationIso E)
    rw [← bundlePresentationIso_inv_comp_toBase E]
    infer_instance
  have : IsProper (s ≫ projectiveBundleToBase Y E) := by
    rw [hs.choose]
    exact hp'
  have : IsProper s := IsProper.of_comp s (projectiveBundleToBase Y E)
  exact (IsClosedImmersion.iff_isProper_and_mono s).2 ⟨inferInstance, hmono⟩

/-- Let `g : Y ⟶ Z`, let `G` be a quasi-coherent module on `Z`, and let `c` be an invertible
quotient of `(f ≫ g)^*G`. If the morphism `X ⟶ ℙ(g^*G)` given by `c` is an immersion, so is the
morphism `X ⟶ ℙ(G) ×_Z Y`. -/
theorem isImmersion_lift_of_classifies_pullback {X Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {h : X ⟶ Z} (hh : f ≫ g = h) (G : Z.Modules) [G.IsQuasicoherent]
    [((Scheme.Modules.pullback g).obj G).IsQuasicoherent] {N : X.Modules}
    (c : (Scheme.Modules.pullback h).obj G ⟶ N)
    {b : X ⟶ projectiveBundle Y ((Scheme.Modules.pullback g).obj G)} [hb : IsImmersion b]
    (hbc : Classifies _ b f ((compIso f g h hh).hom.app G ≫ c))
    {i : X ⟶ projectiveBundle Z G} (hi : Classifies G i h c) :
    IsImmersion (pullback.lift (f := projectiveBundleToBase Z G) (g := g) i f
      (hi.choose.trans hh.symm)) := by
  let p₁ := pullback.fst (projectiveBundleToBase Z G) g
  let p₂ := pullback.snd (projectiveBundleToBase Z G) g
  let l := pullback.lift (f := projectiveBundleToBase Z G) (g := g) i f (hi.choose.trans hh.symm)
  have hl₁ : l ≫ p₁ = i := pullback.lift_fst _ _ _
  have hl₂ : l ≫ p₂ = f := pullback.lift_snd _ _ _
  obtain ⟨hih, ι, hι⟩ := hi
  let D := tautologicalDatum G
  have := D.epi_univ
  let t := pullbackQuotient p₁ (pullback.condition : p₁ ≫ _ = p₂ ≫ g) D.univ
  let w := (compIso p₂ g (p₂ ≫ g) rfl).hom.app G ≫ t
  have : Epi w := epi_comp _ _
  obtain ⟨v, hv⟩ := exists_classifies p₂ (isInvertible_pullback' p₁ _ D.invertible) w
  have h₁ := hv.pullback l hl₂
  have e₁ : l ≫ p₂ ≫ g = h := by rw [← Category.assoc, hl₂, hh]
  rw [pullbackQuotient_compIso_hom l p₂ g hl₂ rfl e₁ hh t,
    pullbackQuotient_pullbackQuotient l p₁ hl₁ _ e₁ hih] at h₁
  have h₂ := h₁.comp_iso ((compIso l p₁ i hl₁).app _ ≪≫ ι)
  have h₃ : ((compIso f g h hh).hom.app G ≫ pullbackQuotient i hih D.univ ≫
      (compIso l p₁ i hl₁).inv.app D.twist) ≫ ((compIso l p₁ i hl₁).app D.twist ≪≫ ι).hom =
        (compIso f g h hh).hom.app G ≫ c := by
    rw [← hι, Iso.trans_hom, Category.assoc, Category.assoc]
    exact whisker_eq _ (whisker_eq _ (Iso.inv_hom_id_app_assoc _ _ _))
  rw [h₃] at h₂
  have : IsImmersion (l ≫ v) := by rwa [h₂.eq hbc]
  exact IsImmersion.of_comp l v

end Quotients

section Segre

variable {Y : Scheme.{u}} {E F : Y.Modules} [E.IsQuasicoherent] [F.IsQuasicoherent]
  [((twistFunctor F).obj E).IsQuasicoherent]

omit [F.IsQuasicoherent] in
/-- Locally on `ℙ(E ⊗ F)` there is a morphism to `ℙ(E)` which recovers the first factor of the
points given by a tensor product of quotients. -/
theorem exists_left_chart (x : projectiveBundle Y ((twistFunctor F).obj E)) :
    ∃ (W : (projectiveBundle Y ((twistFunctor F).obj E)).Opens) (_ : x ∈ W)
      (y : W.toScheme ⟶ projectiveBundle Y E)
      (_ : y ≫ projectiveBundleToBase Y E = W.ι ≫ projectiveBundleToBase Y _),
      ∀ {X : Scheme.{u}} {f : X ⟶ Y} {L N : X.Modules}
        (_ : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
        (α : (Scheme.Modules.pullback f).obj E ⟶ L) (β : (Scheme.Modules.pullback f).obj F ⟶ N)
        (i : X ⟶ projectiveBundle Y E) (_ : Classifies E i f α)
        (r : X ⟶ projectiveBundle Y ((twistFunctor F).obj E))
        (_ : Classifies ((twistFunctor F).obj E) r f
          ((pullbackTwistIso f E F).hom ≫ tensorMor α β)) {X' : Scheme.{u}} (u : X' ⟶ X)
        (k : X' ⟶ W), k ≫ W.ι = u ≫ r → k ≫ y = u ≫ i := by
  let P := projectiveBundle Y ((twistFunctor F).obj E)
  let π : P ⟶ Y := projectiveBundleToBase Y ((twistFunctor F).obj E)
  let O : P.Modules := (tautologicalDatum ((twistFunctor F).obj E)).twist
  let τ : (Scheme.Modules.pullback π).obj ((twistFunctor F).obj E) ⟶ O :=
    (tautologicalDatum ((twistFunctor F).obj E)).univ
  have hO := (tautologicalDatum ((twistFunctor F).obj E)).invertible
  have hO' : Stacks.Ample.IsInvertibleModule P O := (isInvertibleModule_iff O).2 hO
  have : Epi τ := (tautologicalDatum ((twistFunctor F).obj E)).epi_univ
  obtain ⟨V, e, g, hx⟩ := exists_mem_nonvanishingLocusOn_tmul π τ x
  let W : P.Opens := ⟨_, Stacks.SectionPowerOpen.isOpen_nonvanishingLocusOn O (π ⁻¹ᵁ V)
    (τ.val.app (op (π ⁻¹ᵁ V)) (pullbackSection π _ V (tmulSection E F V e g)))⟩
  let p : W.toScheme ⟶ V := IsOpenImmersion.lift V.ι (W.ι ≫ π) (by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact w.property.1)
  have hp : p ≫ V.ι = W.ι ≫ π := IsOpenImmersion.lift_fac _ _ _
  have hOW := isInvertible_pullback' W.ι O hO
  have hOW' : Stacks.Ample.IsInvertibleModule _ ((Scheme.Modules.pullback W.ι).obj O) :=
    (isInvertibleModule_iff _).2 hOW
  let q := pullbackQuotient W.ι (rfl : W.ι ≫ π = W.ι ≫ π) τ
  let φ := transport p hp (tmulSectionHom V.ι E F (openSection V F g)) ≫ q
  have hφ : Epi φ := by
    refine epi_transport V p hp e g q fun w => ?_
    have h₁ := pullbackQuotient_app W.ι π τ V (tmulSection E F V e g)
    have h₂ := (Set.ext_iff.1 (Stacks.NonvanishingLocusRestrict.preimage_nonvanishingLocusOn
      W.ι O (τ.val.app (op (π ⁻¹ᵁ V)) (pullbackSection π _ V (tmulSection E F V e g)))) w).1
      w.property
    exact (congrArg (fun s => w ∈ nonvanishingLocusOn _ ((W.ι ≫ π) ⁻¹ᵁ V) s) h₁).mpr h₂
  obtain ⟨y, hy⟩ := exists_classifies (E := E) (W.ι ≫ π) hOW φ
  refine ⟨W, hx, y, hy.choose, ?_⟩
  intro X f L N hL α β i hiα r hr X' u k hku
  have hrπ : r ≫ π = f := hr.choose
  have hk : k ≫ W.ι ≫ π = u ≫ f := by rw [reassoc_of% hku, hrπ]
  have hy' := hy.pullback k hk
  have hq : Classifies _ W.ι (W.ι ≫ π) q := ⟨rfl, Iso.refl _, Category.comp_id _⟩
  have hq' := hq.pullback k hk
  have hr' := hr.pullback u (rfl : u ≫ f = u ≫ f)
  rw [hku] at hq'
  obtain ⟨j, hj⟩ := hr'.exists_iso hq'
  rw [pullbackQuotient_tensor] at hj
  have hkp : (k ≫ p) ≫ V.ι = u ≫ f := by rw [Category.assoc, hp, hk]
  obtain ⟨m, hm⟩ := transport_comp_tensor (k ≫ p) hkp (openSection V F g)
    (pullbackQuotient u rfl α) (pullbackQuotient u rfl β)
  let m' := m ≫ (pullbackTwistIso u L N).inv ≫ j.hom
  have key : pullbackQuotient k hk φ = pullbackQuotient u rfl α ≫ m' := by
    refine (pullbackQuotient_transport k p hp rfl hk hkp _ q).trans ?_
    rw [← hj]
    simp only [Category.assoc] at hm ⊢
    rw [reassoc_of% hm]
  have : Epi (pullbackQuotient u rfl α ≫ m') := by
    rw [← key]
    infer_instance
  have hm' : Epi m' := epi_of_epi (pullbackQuotient u rfl α) m'
  have h₁ := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
    (isInvertible_pullback' u L hL)
  have h₂ := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
    (isInvertible_pullback' k _ hOW)
  have : IsIso m' := @Stacks.AlgebraicGeometry.ProjTwistMono.isIso_of_epi_of_isInvertible
    _ _ _ m' hm' h₁ h₂
  rw [key] at hy'
  exact hy'.eq ((hiα.pullback u rfl).comp_iso (asIso m'))

/-- Locally on `ℙ(E ⊗ F)` there is a morphism to `ℙ(F)` which recovers the second factor of the
points given by a tensor product of quotients. -/
theorem exists_right_chart (x : projectiveBundle Y ((twistFunctor F).obj E)) :
    ∃ (W : (projectiveBundle Y ((twistFunctor F).obj E)).Opens) (_ : x ∈ W)
      (y : W.toScheme ⟶ projectiveBundle Y F)
      (_ : y ≫ projectiveBundleToBase Y F = W.ι ≫ projectiveBundleToBase Y _),
      ∀ {X : Scheme.{u}} {f : X ⟶ Y} {L N : X.Modules}
        (_ : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N)
        (α : (Scheme.Modules.pullback f).obj E ⟶ L) (β : (Scheme.Modules.pullback f).obj F ⟶ N)
        (i : X ⟶ projectiveBundle Y F) (_ : Classifies F i f β)
        (r : X ⟶ projectiveBundle Y ((twistFunctor F).obj E))
        (_ : Classifies ((twistFunctor F).obj E) r f
          ((pullbackTwistIso f E F).hom ≫ tensorMor α β)) {X' : Scheme.{u}} (u : X' ⟶ X)
        (k : X' ⟶ W), k ≫ W.ι = u ≫ r → k ≫ y = u ≫ i := by
  have hFE : ((twistFunctor E).obj F).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_tensorObj F E inferInstance inferInstance
  have := (tautologicalDatum ((twistFunctor F).obj E)).epi_univ
  obtain ⟨s, hs⟩ := exists_classifies (E := (twistFunctor E).obj F)
    (projectiveBundleToBase Y ((twistFunctor F).obj E))
    (tautologicalDatum ((twistFunctor F).obj E)).invertible
    ((Scheme.Modules.pullback _).map (swapIso F E).hom ≫
      (tautologicalDatum ((twistFunctor F).obj E)).univ)
  obtain ⟨W, hx, y, hyb, hy⟩ := exists_left_chart (s x)
  refine ⟨s ⁻¹ᵁ W, hx, (s ∣_ W) ≫ y, ?_, ?_⟩
  · rw [Category.assoc, hyb, morphismRestrict_ι_assoc, hs.choose]
  intro X f L N hN α β i hi r hr X' u k hku
  rw [← Category.assoc]
  have h₁ := hr.comp_map (swapIso F E).hom hs
  rw [← Category.assoc, pullbackTwistIso_swapIso, Category.assoc, ← tensorMor_swapIso,
    ← Category.assoc] at h₁
  have h₂ := h₁.comp_iso (swapIso N L).symm
  rw [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h₂
  refine hy hN β α i hi (r ≫ s) h₂ u _ ?_
  rw [Category.assoc, morphismRestrict_ι, reassoc_of% hku]

/-- Let `i₁ : X ⟶ ℙ(E)` and `i₂ : X ⟶ ℙ(F)` be given by the quotients `α` and `β`. If `(i₁, i₂)` is
an immersion into the fibre product, the morphism `X ⟶ ℙ(E ⊗ F)` given by `α ⊗ β` is an
immersion. -/
theorem isImmersion_of_classifies_tensor_of_lift {X : Scheme.{u}} {f : X ⟶ Y} {L N : X.Modules}
    (hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
    (hN : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N)
    (α : (Scheme.Modules.pullback f).obj E ⟶ L) (β : (Scheme.Modules.pullback f).obj F ⟶ N)
    {i₁ : X ⟶ projectiveBundle Y E} (hi₁ : Classifies E i₁ f α)
    {i₂ : X ⟶ projectiveBundle Y F} (hi₂ : Classifies F i₂ f β)
    (r : X ⟶ projectiveBundle Y ((twistFunctor F).obj E))
    (hr : Classifies ((twistFunctor F).obj E) r f ((pullbackTwistIso f E F).hom ≫ tensorMor α β))
    (l : X ⟶ pullback (projectiveBundleToBase Y E) (projectiveBundleToBase Y F))
    (hl₁ : l ≫ pullback.fst _ _ = i₁) (hl₂ : l ≫ pullback.snd _ _ = i₂) [IsImmersion l] :
    IsImmersion r := by
  suffices H : ∀ x : projectiveBundle Y ((twistFunctor F).obj E),
      ∃ W : (projectiveBundle Y ((twistFunctor F).obj E)).Opens, x ∈ W ∧ IsImmersion (r ∣_ W) by
    choose W hW h using H
    exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsImmersion) W
      (top_le_iff.1 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hW x⟩) h
  intro x
  obtain ⟨W₁, hx₁, y₁, hb₁, hy₁⟩ := exists_left_chart x
  obtain ⟨W₂, hx₂, y₂, hb₂, hy₂⟩ := exists_right_chart x
  let W := W₁ ⊓ W₂
  refine ⟨W, ⟨hx₁, hx₂⟩, ?_⟩
  let k := r ∣_ W
  let u := (r ⁻¹ᵁ W).ι
  have hku : k ≫ W.ι = u ≫ r := morphismRestrict_ι r W
  let a₁ := Scheme.homOfLE _ (inf_le_left : W ≤ W₁) ≫ y₁
  let a₂ := Scheme.homOfLE _ (inf_le_right : W ≤ W₂) ≫ y₂
  have h₁ : k ≫ a₁ = u ≫ i₁ := by
    rw [← Category.assoc]
    exact hy₁ hL α β i₁ hi₁ r hr u _ (by rw [Category.assoc, Scheme.homOfLE_ι, hku])
  have h₂ : k ≫ a₂ = u ≫ i₂ := by
    rw [← Category.assoc]
    exact hy₂ hN α β i₂ hi₂ r hr u _ (by rw [Category.assoc, Scheme.homOfLE_ι, hku])
  let a : W.toScheme ⟶ pullback (projectiveBundleToBase Y E) (projectiveBundleToBase Y F) :=
    pullback.lift a₁ a₂ (by
      rw [Category.assoc, Category.assoc, hb₁, hb₂, ← Category.assoc, ← Category.assoc,
        Scheme.homOfLE_ι, Scheme.homOfLE_ι])
  have ha : k ≫ a = u ≫ l := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, hl₁, h₁]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, hl₂, h₂]
  have : IsImmersion (k ≫ a) := by
    rw [ha]
    infer_instance
  exact IsImmersion.of_comp k a

end Segre

end Buffalo.AG.Part07

end
