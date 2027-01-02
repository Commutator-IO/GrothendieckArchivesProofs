/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart08QuotientDescent
public import Buffalo.AlgebraicGeometry.AGPart08SubmoduleDescentStacks
public import Buffalo.AlgebraicGeometry.AGPart08VeryAmpleDescentStacks
public import Buffalo.AlgebraicGeometry.AGPart09AmpleDescentStacks
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.FpqcEffectiveUnconditional
public import StacksFrontier.AlgebraicGeometry.PicardScheme.PicardSequenceSplitExact.DescentGluing
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: descent of schemes with an ample module

Let `g : S' ⟶ S` be faithfully flat and quasi-compact. We consider pairs `(X, L)` of a scheme over
`S` and an invertible module on it which is very ample relative to `S`. The inverse image functor
from these pairs to the pairs `(X', L')` over `S'` with a descent datum is fully faithful, and every
descent datum on such a pair is effective.

## Main definitions

* `Buffalo.AG.Part09.cocycleDatum`: the descent datum defined by an isomorphism on `X' ×_X X'`.
* `Buffalo.AG.Part09.IsCompatible`: the compatibility of an isomorphism `p^*L ≅ L'` with a gluing
  isomorphism of `L'`.
* `Buffalo.AG.Part09.squareIso`: the canonical isomorphism `p^*u^*M ≅ u'^*q^*M`.

## Main results

* `Buffalo.AG.Part09.exists_module_of_isCocycle`: descent of a quasi-coherent module given by one
  gluing isomorphism with the cocycle condition.
* `Buffalo.AG.Part09.exists_descended_pair_of_isRelativelyAmple`: effectivity for ample modules.
* `Buffalo.AG.Part09.thm_18808`: effectivity for very ample modules.
* `Buffalo.AG.Part09.thm_18808_hom`: descent of the morphisms of pairs.

## Implementation notes

The scheme descends by `Buffalo.AG.Part09.prop_18281`; the module then descends along `X' ⟶ X`,
since `X' ×_S S'` is `X' ×_X X'`. A morphism of pairs `(X, L) ⟶ (Y, M)` is a morphism `u : X ⟶ Y`
with a morphism `u^*M ⟶ L`; ampleness plays no role in the descent of the morphisms.

## References

* Buffalo lectures, algebraic geometry (1973)
* SGA 1, VIII, 7.8
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat (pullHom)
open Stacks.Ample (IsInvertibleModule)
open Stacks.Tag01VMVeryAmple (IsRelativelyVeryAmple)
open Buffalo.AG.Part08

universe u

namespace Buffalo.AG.Part09

section Datum

open Bicategory Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type*} [Category* C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
  {X X' R : C} {p : X' ⟶ X} {r₁ r₂ : R ⟶ X'} {M : F.obj (.mk (op X'))}

theorem isIso_pullHom (e : (F.map r₁.op.toLoc).toFunctor.obj M ≅
      (F.map r₂.op.toLoc).toFunctor.obj M) {T : C} (t : T ⟶ R) (f₁ f₂ : T ⟶ X')
    (h₁ : t ≫ r₁ = f₁) (h₂ : t ≫ r₂ = f₂) : IsIso (pullHom e.hom t f₁ f₂ h₁ h₂) := by
  unfold Pseudofunctor.LocallyDiscreteOpToCat.pullHom
  infer_instance

/-- An isomorphism `r₁^*M ≅ r₂^*M` with the cocycle condition, where `r₁` and `r₂` are the
projections of `X' ×_X X'`, defines a descent datum on `M` relative to `p : X' ⟶ X`. -/
def cocycleDatum (sq : IsPullback r₁ r₂ p p)
    (e : (F.map r₁.op.toLoc).toFunctor.obj M ≅ (F.map r₂.op.toLoc).toFunctor.obj M)
    (he : ∀ {T : C} (a₁₂ a₂₃ a₁₃ : T ⟶ R) (t₁ t₂ t₃ : T ⟶ X')
      (h₁₂₁ : a₁₂ ≫ r₁ = t₁) (h₁₂₂ : a₁₂ ≫ r₂ = t₂) (h₂₃₁ : a₂₃ ≫ r₁ = t₂)
      (h₂₃₂ : a₂₃ ≫ r₂ = t₃) (h₁₃₁ : a₁₃ ≫ r₁ = t₁) (h₁₃₂ : a₁₃ ≫ r₂ = t₃),
      pullHom e.hom a₁₂ t₁ t₂ h₁₂₁ h₁₂₂ ≫ pullHom e.hom a₂₃ t₂ t₃ h₂₃₁ h₂₃₂ =
        pullHom e.hom a₁₃ t₁ t₃ h₁₃₁ h₁₃₂) :
    F.DescentData (fun _ : PUnit.{1} => p) where
  obj _ := M
  hom _ _ _ _ f₁ f₂ h₁ h₂ := pullHom e.hom (sq.lift f₁ f₂ (h₁.trans h₂.symm)) f₁ f₂
    (sq.lift_fst _ _ _) (sq.lift_snd _ _ _)
  pullHom_hom Y' Y t q q' hq _ _ f₁ f₂ h₁ h₂ gf₁ gf₂ hg₁ hg₂ := by
    rw [pullHom_pullHom _ _ _ _ _ _ _ _ _ hg₁ hg₂]
    have : t ≫ sq.lift f₁ f₂ (h₁.trans h₂.symm) = sq.lift gf₁ gf₂ (by
        rw [← hg₁, ← hg₂, Category.assoc, Category.assoc, h₁, h₂]) :=
      sq.hom_ext (by simpa using hg₁) (by simpa using hg₂)
    congr 1
  hom_self Y q _ t h := by
    have := isIso_pullHom e (sq.lift t t rfl) t t (sq.lift_fst _ _ _) (sq.lift_snd _ _ _)
    rw [← cancel_epi (pullHom e.hom (sq.lift t t rfl) t t (sq.lift_fst _ _ _)
      (sq.lift_snd _ _ _)), Category.comp_id]
    exact he _ _ _ _ _ _ _ _ _ _ _ _
  hom_comp _ _ _ _ _ _ _ _ _ _ _ := he _ _ _ _ _ _ _ _ _ _ _ _

theorem cocycleDatum_hom (sq : IsPullback r₁ r₂ p p)
    (e : (F.map r₁.op.toLoc).toFunctor.obj M ≅ (F.map r₂.op.toLoc).toFunctor.obj M) (he) :
    (cocycleDatum sq e he).hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (r₁ ≫ p) r₁ r₂ rfl sq.w.symm = e.hom := by
  have h : sq.lift r₁ r₂ sq.w = 𝟙 R := sq.hom_ext (by simp) (by simp)
  change pullHom e.hom (sq.lift r₁ r₂ sq.w) r₁ r₂ (sq.lift_fst _ _ _) (sq.lift_snd _ _ _) = _
  have : ∀ (a : R ⟶ R) (ha : a = 𝟙 R) (h₁ : a ≫ r₁ = r₁) (h₂ : a ≫ r₂ = r₂),
      pullHom e.hom a r₁ r₂ h₁ h₂ = e.hom := by
    rintro a rfl h₁ h₂
    exact pullHom_id _
  exact this _ h _ _

theorem map_hom_comp_of_eq {A B : Type*} [Category* A] [Category* B] (G : A ⥤ B) {a b : A}
    (e : a ≅ b) {c : B} {x : G.obj b ⟶ c} {y : G.obj a ⟶ c} (h : x = G.map e.inv ≫ y) :
    G.map e.hom ≫ x = y := by
  rw [h, ← Category.assoc, ← G.map_comp, e.hom_inv_id, G.map_id, Category.id_comp]

end Datum

section Modules

variable {X X' R : Scheme.{u}} {p : X' ⟶ X} {r₁ r₂ : R ⟶ X'}

/-- Let `r₁`, `r₂` be morphisms to `X'` equalized by `p : X' ⟶ X` and `κ : r₁^*L' ≅ r₂^*L'`. An
isomorphism `e : p^*L ≅ L'` is compatible with `κ` if it carries the canonical isomorphism
`r₁^*p^*L ≅ r₂^*p^*L` to `κ`: the module `L`, with `e`, is then a descent of `(L', κ)`. -/
def IsCompatible (w : r₁ ≫ p = r₂ ≫ p) {L' : X'.Modules}
    (κ : (Scheme.Modules.pullback r₁).obj L' ≅ (Scheme.Modules.pullback r₂).obj L')
    {L : X.Modules} (e : (Scheme.Modules.pullback p).obj L ≅ L') : Prop :=
  (Scheme.Modules.pullback r₁).map e.hom ≫ κ.hom =
    canonicalIso (F := modulePullbackPseudofunctor) p L (r₁ ≫ p) r₁ r₂ rfl w.symm ≫
      (Scheme.Modules.pullback r₂).map e.hom

/-- A quasi-coherent module on `X'` with an isomorphism between its two inverse images on
`X' ×_X X'` satisfying the cocycle condition comes from a quasi-coherent module on `X`. -/
theorem exists_module_of_isCocycle [Flat p] [Surjective p] [QuasiCompact p]
    (sq : IsPullback r₁ r₂ p p) (L' : X'.Modules) [L'.IsQuasicoherent]
    {κ : (Scheme.Modules.pullback r₁).obj L' ≅ (Scheme.Modules.pullback r₂).obj L'}
    (hκ : IsCocycle κ) :
    ∃ (L : X.Modules) (_ : L.IsQuasicoherent) (e : (Scheme.Modules.pullback p).obj L ≅ L'),
      IsCompatible sq.w κ e := by
  let D : QuasicoherentDescentData (fun _ : PUnit.{1} => p) :=
    ⟨cocycleDatum (F := modulePullbackPseudofunctor) sq κ hκ, fun _ => ‹_›⟩
  have hD : D.IsEffective := QuasicoherentDescentData.isEffective_fpqcPrecoverage ⟨_, _, _⟩
    (by
      change Presieve.ofArrows _ _ ∈ _
      rw [Presieve.ofArrows_pUnit]
      exact p.singleton_mem_fpqcPrecoverage) D
  obtain ⟨L, φ, hφ⟩ := D.isEffective_iff_exists_iso.mp hD
  refine ⟨L.obj, L.property, φ ⟨⟩, ?_⟩
  refine map_hom_comp_of_eq (Scheme.Modules.pullback r₁) (φ ⟨⟩) ?_
  have h := hφ (i₁ := ⟨⟩) (i₂ := ⟨⟩) (r₁ ≫ p) r₁ r₂ rfl sq.w.symm
  exact (cocycleDatum_hom (F := modulePullbackPseudofunctor) sq κ hκ).symm.trans h

/-- Invertibility of a quasi-coherent module descends along a faithfully flat quasi-compact
morphism. -/
theorem isInvertibleModule_of_pullback [Flat p] [Surjective p] [QuasiCompact p] (L : X.Modules)
    [hL : L.IsQuasicoherent] [h : IsInvertibleModule X' ((Scheme.Modules.pullback p).obj L)] :
    IsInvertibleModule X L := by
  let 𝒰 : X.Cover.{0} Scheme.fpqcPrecoverage :=
    { toPreZeroHypercover := ⟨PUnit, fun _ => X', fun _ => p⟩
      mem₀ := by
        change Presieve.ofArrows _ _ ∈ _
        rw [Presieve.ofArrows_pUnit]
        exact p.singleton_mem_fpqcPrecoverage }
  exact (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ _).mp
    (Stacks.Picard.isInvertible_of_pullback_fpqcCover L hL 𝒰 fun _ =>
      (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ _).mpr h)

end Modules

section Pairs

variable {S S' : Scheme.{u}} {g : S' ⟶ S} [Flat g] [Surjective g] [QuasiCompact g]

/-- A scheme over `S'` with a relatively ample module and descent data on both comes from a scheme
over `S` with a relatively ample module. -/
theorem exists_descended_pair_of_isRelativelyAmple (D : DescentDatum g) (L' : D.over.left.Modules)
    [IsInvertibleModule D.over.left L']
    (hL' : Stacks.RelativeAmple.IsRelativelyAmple D.over.hom L') (Φ : ModuleDatum D L') :
    ∃ (Q : D.Descended) (L : Q.base.left.Modules) (_ : IsInvertibleModule Q.base.left L)
      (_ : IsInvertibleModule D.over.left ((Scheme.Modules.pullback Q.proj).obj L))
      (e : (Scheme.Modules.pullback Q.proj).obj L ≅ L'),
      Stacks.RelativeAmple.IsRelativelyAmple Q.base.hom L ∧
        IsCompatible Q.isPullback_legs.w Φ.iso e := by
  obtain ⟨Q⟩ := DescentDatum.nonempty_descended_of_isEffective (prop_18281 D L' hL' Φ)
  have : L'.IsQuasicoherent := inferInstance
  obtain ⟨L, hL, e, he⟩ := exists_module_of_isCocycle Q.isPullback_legs L' Φ.cocycle
  have h₁ : IsInvertibleModule D.over.left ((Scheme.Modules.pullback Q.proj).obj L) :=
    Stacks.SheafOfModules.Invertible.isInvertible_of_iso _ _ e.symm
  have h₂ : IsInvertibleModule Q.base.left L := isInvertibleModule_of_pullback (p := Q.proj) L
  exact ⟨Q, L, h₂, h₁, e, (prop_15139 Q.isPullback.flip L).1.mpr
    ((Stacks.RelativeVeryAmple.isRelativelyAmple_congr _ _ _ e).mpr hL'), he⟩

/-- vuys5SNs2eQ-18808 (5:13:28) [thm] (effectivity) Let `g : S' ⟶ S` be faithfully flat and
quasi-compact, `X'` a quasi-compact scheme over `S'` and `L'` an invertible module on `X'`, very
ample relative to `S'`. Every descent datum on the pair `(X', L')` is effective: there are a scheme
`X` over `S` with `X' ≅ X ×_S S'` and an invertible module `L` on `X` whose inverse image is `L'`,
compatibly with the descent data, and `L` is very ample relative to `S`. -/
@[buffalo "vuys5SNs2eQ-18808"]
theorem thm_18808 (D : DescentDatum g) [QuasiCompact D.over.hom] (L' : D.over.left.Modules)
    [IsInvertibleModule D.over.left L'] (hL' : IsRelativelyVeryAmple D.over.hom L')
    (Φ : ModuleDatum D L') :
    ∃ (Q : D.Descended) (L : Q.base.left.Modules) (_ : IsInvertibleModule Q.base.left L)
      (_ : IsInvertibleModule D.over.left ((Scheme.Modules.pullback Q.proj).obj L))
      (e : (Scheme.Modules.pullback Q.proj).obj L ≅ L'),
      IsRelativelyVeryAmple Q.base.hom L ∧ IsCompatible Q.isPullback_legs.w Φ.iso e := by
  obtain ⟨Q, L, hL, hpL, e, h, he⟩ := exists_descended_pair_of_isRelativelyAmple D L'
    (Stacks.RelativeAmple.isRelativelyAmple_of_isRelativelyVeryAmple _ L' inferInstance hL') Φ
  have : QuasiCompact Q.base.hom := h.1
  obtain ⟨E, hE, i, hi, hf, ⟨e'⟩⟩ := hL'
  exact ⟨Q, L, hL, hpL, e, ((prop_15139 Q.isPullback.flip L).2).mpr
    ⟨E, hE, i, hi, hf, ⟨e ≪≫ e'⟩⟩, he⟩

end Pairs

section Hom

variable {S S' X X' Y Y' : Scheme.{u}} {g : S' ⟶ S} {f : X ⟶ S} {f' : X' ⟶ S'} {h : Y ⟶ S}
  {h' : Y' ⟶ S'} {p : X' ⟶ X} {q : Y' ⟶ Y}

/-- The canonical isomorphism `p^*u^*M ≅ u'^*q^*M` for `p ≫ u = u' ≫ q`. -/
def squareIso {u : X ⟶ Y} {u' : X' ⟶ Y'} (w : p ≫ u = u' ≫ q) (M : QCohOn Y) :
    (qcohPullback p).obj ((qcohPullback u).obj M) ≅
      (qcohPullback u').obj ((qcohPullback q).obj M) :=
  (Cat.Hom.toNatIso (Stacks.Descent.qcohPseudofunctor.isoMapOfCommSq
    (t := u.op.toLoc) (r := p.op.toLoc) (l := q.op.toLoc) (b := u'.op.toLoc)
    ⟨congrArg (fun k => k.op.toLoc) w⟩)).app M

/-- vuys5SNs2eQ-18808 (5:13:28) [thm] (morphisms) Let `g : S' ⟶ S` be faithfully flat and
quasi-compact, `X` and `Y` schemes over `S` with quasi-coherent modules `L` and `M`, and `(X', L')`,
`(Y', M')` their inverse images over `S'`. Let `u' : X' ⟶ Y'` be an `S'`-morphism and
`φ' : u'^*M' ⟶ L'` a morphism of modules, both compatible with the descent data. Then `u'` comes
from a unique `S`-morphism `u : X ⟶ Y`, and `φ'` from a unique morphism `u^*M ⟶ L`. -/
@[buffalo "vuys5SNs2eQ-18808"]
theorem thm_18808_hom [Flat g] [Surjective g] [QuasiCompact g] (hX : IsPullback p f' f g)
    (hY : IsPullback q h' h g) (u' : X' ⟶ Y') (hu' : u' ≫ h' = f')
    (hr : pullback.fst p p ≫ u' ≫ q = pullback.snd p p ≫ u' ≫ q)
    (L : QCohOn X) (M : QCohOn Y)
    (φ' : (qcohPullback u').obj ((qcohPullback q).obj M) ⟶ (qcohPullback p).obj L) :
    ∃ (u : X ⟶ Y) (w : p ≫ u = u' ≫ q), u ≫ h = f ∧ (∀ v : X ⟶ Y, p ≫ v = u' ≫ q → v = u) ∧
      (InverseImagesAgree p ((squareIso w M).hom ≫ φ') →
        ∃! φ : (qcohPullback u).obj M ⟶ L, (qcohPullback p).map φ = (squareIso w M).hom ≫ φ') := by
  have : Flat p := MorphismProperty.of_isPullback hX.flip inferInstance
  have : Surjective p := MorphismProperty.of_isPullback hX.flip inferInstance
  have : QuasiCompact p := MorphismProperty.of_isPullback hX.flip inferInstance
  have hd : ∀ {W : Scheme.{u}} (a b : W ⟶ X'), a ≫ p = b ≫ p → a ≫ u' ≫ q = b ≫ u' ≫ q :=
    fun a b hab => by
      have := congrArg (pullback.lift a b hab ≫ ·) hr
      simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using this
  have w : p ≫ EffectiveEpi.desc p (u' ≫ q) hd = u' ≫ q := EffectiveEpi.fac p _ hd
  refine ⟨EffectiveEpi.desc p (u' ≫ q) hd, w, ?_, fun v hv => ?_, fun hφ => ?_⟩
  · rw [← cancel_epi p, reassoc_of% w, hY.w, reassoc_of% hu', hX.w]
  · rw [← cancel_epi p, hv, w]
  · obtain ⟨hi, hs⟩ := (prop_6408_scheme p ((qcohPullback _).obj M) L).2
    obtain ⟨φ, h⟩ := hs _ hφ
    exact ⟨φ, h, fun ψ hψ => hi (hψ.trans h.symm)⟩

end Hom

end Buffalo.AG.Part09
