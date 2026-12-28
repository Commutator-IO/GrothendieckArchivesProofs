/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EffectiveDescentData
import StacksFrontier.AlgebraicGeometry.Descent.Germs.PullbackFullyFaithful
public import StacksFrontier.AlgebraicGeometry.Descent.Scheme.SingleMorphismAction
import Grothendieck.Attr

/-!
# Descent data of schemes relative to a morphism `g : S' ⟶ S`

This file fixes, for the Buffalo courses, the category of descent data of schemes. Mathlib has
descent data for an abstract pseudofunctor (`CategoryTheory/Sites/Descent`), but it has not
instantiated them on schemes; AxiomMath/Stacks (Apache-2.0) has them (Stacks 023V), and this is
the notion used in the whole project:

* `AlgebraicGeometry.DescentDatum g`: the category of `S'`-schemes `X'` equipped with an
  isomorphism `X' ×_S S' ≅ S' ×_S X'` over `S' ×_S S'` which satisfies the cocycle condition over
  the triple product;
* `AlgebraicGeometry.DescentDatum.canonical g : Over S ⥤ DescentDatum g`: an `S`-scheme `X` gives
  `X ×_S S'` with its canonical datum;
* `AlgebraicGeometry.DescentData.IsEffective D`: `D` is isomorphic to a canonical datum;
* `AlgebraicGeometry.DescentDatum.act D v x`: the datum on generalized points. For `v : T ⟶ X'` and
  `x : T ⟶ S'` over `S`, `D.act v x` is the point of `X'` over `x` glued to `v`.

## Main results

Here `g` is flat, surjective and quasi-compact (faithfully flat quasi-compact, as in the lectures).

* `Buffalo.AG.baseChange_injective`, `Buffalo.AG.exists_baseChange_eq_iff`: the sequence
  `Hom_S(X, Y) → Hom_{S'}(X', Y') ⇉ Hom_{S''}(X'', Y'')` is exact (entry 11483).
* `Buffalo.AG.canonical_fullyFaithful`, `Buffalo.AG.existsUnique_descends`: `X ↦ X'` with its
  datum is fully faithful (entries 12082 and 11824).
* `Buffalo.AG.subobject_le_of_baseChange`: inclusions of subobjects descend (entry 10967).
* `Buffalo.AG.isDescentDatum_iff_equivalence`: a gluing datum is a descent datum if and only if it
  defines an equivalence relation on `X'` (entry 15735), for any `g`.

## Implementation notes

The exactness of the sequence of the `Hom` sets is proved from Mathlib alone: a flat surjective
quasi-compact morphism of schemes is an effective epimorphism. The inverse images of
`φ : X' ⟶ Y'` by the two projections `S'' ⇉ S'` are written `pullbackLeft φ` and
`pullbackRight φ`; both go from `X'' = X ×_S S''` to `Y'' = Y ×_S S''`.

## References

* the Buffalo lectures on algebraic geometry (1973), 10 July 1973, video `vuys5SNs2eQ`
* Stacks Project, tags 023V, 02W0
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace Buffalo.AG

/-! ### The exact sequence of the `Hom` sets -/

section Hom

variable {S S' : Scheme.{u}} (g : S' ⟶ S) {X Y : Over S}

/-- The base change `X' = X ×_S S'` of an `S`-scheme. -/
noncomputable abbrev bc (X : Over S) : Over S' := (Over.pullback g).obj X

/-- `X'' = X ×_S S''`, with `S'' = S' ×_S S'`. -/
noncomputable abbrev bc₂ (X : Over S) : Over (pullback g g) :=
  (Over.pullback (pullback.fst g g ≫ g)).obj X

/-- The projection `X'' ⟶ X'` over the first projection `S'' ⟶ S'`. -/
noncomputable def proj₁ (X : Over S) : (bc₂ g X).left ⟶ (bc g X).left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst g g)
    (by simpa using pullback.condition)

/-- The projection `X'' ⟶ X'` over the second projection `S'' ⟶ S'`. -/
noncomputable def proj₂ (X : Over S) : (bc₂ g X).left ⟶ (bc g X).left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd g g)
    (by simpa [pullback.condition (f := g) (g := g)] using
      pullback.condition (f := X.hom) (g := pullback.fst g g ≫ g))

variable {g}

/-- The inverse image `p₁^* φ : X'' ⟶ Y''` of `φ : X' ⟶ Y'` by the first projection. -/
noncomputable def pullbackLeft (φ : bc g X ⟶ bc g Y) : bc₂ g X ⟶ bc₂ g Y :=
  Over.homMk (pullback.lift (proj₁ g X ≫ φ.left ≫ pullback.fst Y.hom g) (pullback.snd _ _) (by
    have h : φ.left ≫ pullback.snd Y.hom g = pullback.snd X.hom g := Over.w φ
    simp only [Category.assoc]
    rw [pullback.condition, reassoc_of% h]
    simp [proj₁])) (by simp)

/-- The inverse image `p₂^* φ : X'' ⟶ Y''` of `φ : X' ⟶ Y'` by the second projection. -/
noncomputable def pullbackRight (φ : bc g X ⟶ bc g Y) : bc₂ g X ⟶ bc₂ g Y :=
  Over.homMk (pullback.lift (proj₂ g X ≫ φ.left ≫ pullback.fst Y.hom g) (pullback.snd _ _) (by
    have h : φ.left ≫ pullback.snd Y.hom g = pullback.snd X.hom g := Over.w φ
    simp only [Category.assoc]
    rw [pullback.condition, reassoc_of% h]
    simp [proj₂, pullback.condition (f := g) (g := g)])) (by simp)

theorem pullbackLeft_eq_iff (φ : bc g X ⟶ bc g Y) :
    pullbackLeft φ = pullbackRight φ ↔
      proj₁ g X ≫ φ.left ≫ pullback.fst Y.hom g = proj₂ g X ≫ φ.left ≫ pullback.fst Y.hom g := by
  constructor
  · intro h
    simpa [pullbackLeft, pullbackRight] using
      congrArg (fun ψ => ψ.left ≫ pullback.fst Y.hom (pullback.fst g g ≫ g)) h
  · intro h
    simp only [pullbackLeft, pullbackRight]
    congr 2

variable (g)

/-- vuys5SNs2eQ-11483 (3:11:23) [thm], first arrow. If `g : S' ⟶ S` is faithfully flat and
quasi-compact, `Hom_S(X, Y) → Hom_{S'}(X', Y')` is injective. -/
@[buffalo "vuys5SNs2eQ-11483"]
theorem baseChange_injective [Flat g] [Surjective g] [QuasiCompact g] :
    Function.Injective fun ψ : X ⟶ Y => (Over.pullback g).map ψ :=
  (Over.pullback g).map_injective

/-- vuys5SNs2eQ-11483 (3:11:23) [thm] If `g : S' ⟶ S` is faithfully flat and quasi-compact and
`X`, `Y` are `S`-schemes, an `S'`-morphism `φ : X' ⟶ Y'` comes from an `S`-morphism `X ⟶ Y` if and
only if its two inverse images over `S'' = S' ×_S S'` coincide. With `baseChange_injective`, the
sequence `Hom_S(X, Y) → Hom_{S'}(X', Y') ⇉ Hom_{S''}(X'', Y'')` is exact. -/
@[buffalo "vuys5SNs2eQ-11483"]
theorem exists_baseChange_eq_iff [Flat g] [Surjective g] [QuasiCompact g]
    (φ : bc g X ⟶ bc g Y) :
    (∃ ψ : X ⟶ Y, (Over.pullback g).map ψ = φ) ↔ pullbackLeft φ = pullbackRight φ := by
  rw [pullbackLeft_eq_iff]
  constructor
  · rintro ⟨ψ, rfl⟩
    simp [proj₁, proj₂]
  · intro h
    have key : ∀ {Z : Scheme.{u}} (a b : Z ⟶ pullback X.hom g),
        a ≫ pullback.fst X.hom g = b ≫ pullback.fst X.hom g →
          a ≫ φ.left ≫ pullback.fst Y.hom g = b ≫ φ.left ≫ pullback.fst Y.hom g := by
      intro Z a b hab
      have hs : (a ≫ pullback.snd X.hom g) ≫ g = (b ≫ pullback.snd X.hom g) ≫ g := by
        simp only [Category.assoc, ← pullback.condition]
        rw [reassoc_of% hab]
      let t : Z ⟶ pullback X.hom (pullback.fst g g ≫ g) :=
        pullback.lift (a ≫ pullback.fst X.hom g) (pullback.lift _ _ hs)
          (by simpa [pullback.condition] using hs)
      have ha : t ≫ proj₁ g X = a := by
        apply pullback.hom_ext <;> simp [t, proj₁]
      have hb : t ≫ proj₂ g X = b := by
        apply pullback.hom_ext <;> simp [t, proj₂, hab]
      have h' := congrArg (t ≫ ·) h
      simp only [← Category.assoc] at h' ⊢
      rwa [ha, hb] at h'
    let u : X.left ⟶ Y.left := EffectiveEpi.desc (pullback.fst X.hom g) _ key
    have hu : pullback.fst X.hom g ≫ u = φ.left ≫ pullback.fst Y.hom g :=
      EffectiveEpi.fac (pullback.fst X.hom g) _ key
    have hw : φ.left ≫ pullback.snd Y.hom g = pullback.snd X.hom g := Over.w φ
    refine ⟨Over.homMk u ?_, ?_⟩
    · rw [← cancel_epi (pullback.fst X.hom g), reassoc_of% hu, pullback.condition,
        reassoc_of% hw, pullback.condition]
    · ext1
      apply pullback.hom_ext
      · simpa using hu
      · simpa using hw.symm

/-- vuys5SNs2eQ-10967 (3:02:47) [prop] Subobjects of `S` in the category of schemes, that is schemes
`T₁`, `T₂` with a monomorphism to `S`. If `g` is faithfully flat and quasi-compact, then
`T₁' ⊂ T₂'` implies `T₁ ⊂ T₂`. -/
@[buffalo "vuys5SNs2eQ-10967"]
theorem subobject_le_of_baseChange [Flat g] [Surjective g] [QuasiCompact g] (T₁ T₂ : Over S)
    [Mono T₂.hom] (h : Nonempty (bc g T₁ ⟶ bc g T₂)) : Nonempty (T₁ ⟶ T₂) := by
  obtain ⟨φ⟩ := h
  obtain ⟨ψ, -⟩ := (exists_baseChange_eq_iff g φ).2 (by
    have : Mono (bc₂ g T₂).hom :=
      inferInstanceAs (Mono (pullback.snd T₂.hom (pullback.fst g g ≫ g)))
    ext1
    rw [← cancel_mono (bc₂ g T₂).hom, Over.w, Over.w])
  exact ⟨ψ⟩

/-- vuys5SNs2eQ-10967 (3:02:47) [prop], equality: subobjects of `S` whose inverse images in `S'`
are isomorphic over `S'` are isomorphic over `S`. -/
@[buffalo "vuys5SNs2eQ-10967"]
theorem subobject_iso_of_baseChange [Flat g] [Surjective g] [QuasiCompact g] (T₁ T₂ : Over S)
    [Mono T₁.hom] [Mono T₂.hom] (h : Nonempty (bc g T₁ ≅ bc g T₂)) : Nonempty (T₁ ≅ T₂) := by
  obtain ⟨e⟩ := h
  obtain ⟨a⟩ := subobject_le_of_baseChange g T₁ T₂ ⟨e.hom⟩
  obtain ⟨b⟩ := subobject_le_of_baseChange g T₂ T₁ ⟨e.inv⟩
  refine ⟨⟨a, b, ?_, ?_⟩⟩
  · ext1; rw [← cancel_mono T₁.hom, Over.w, Over.w]
  · ext1; rw [← cancel_mono T₂.hom, Over.w, Over.w]

end Hom

/-! ### The functor to schemes with descent data -/

section Canonical

variable {S S' : Scheme.{u}} (g : S' ⟶ S)

/-- vuys5SNs2eQ-12082 (3:21:22) [prop] If `g : S' ⟶ S` is faithfully flat and quasi-compact, the
functor from `S`-schemes to `S'`-schemes with descent data is fully faithful. Stacks 02W0. -/
@[buffalo "vuys5SNs2eQ-12082"]
theorem canonical_fullyFaithful [Flat g] [Surjective g] [QuasiCompact g] :
    Nonempty (DescentDatum.canonical g).FullyFaithful := by
  let e : (DescentData.trivialFunctor S).FullyFaithful :=
    { preimage := fun φ => φ.hom ()
      map_preimage := fun φ => by ext i; rfl
      preimage_map := fun _ => rfl }
  obtain ⟨h⟩ := pullbackFunctor_fullyFaithful_of_fpqc
    (DescentData.pullbackFunctor (𝟙 S) g (𝟙 S) g (by simp)) g.singleton_mem_fpqcPrecoverage
  exact ⟨e.comp h⟩

/-- vuys5SNs2eQ-11824 (3:17:04) [prop] If `g` is faithfully flat and quasi-compact, a morphism
`X' ⟶ Y'` compatible with the descent data descends to one and only one `S`-morphism `X ⟶ Y`. The
lecture assumes `Y` quasi-separated over `S`, because it descends the graph; the hypothesis is not
needed. -/
@[buffalo "vuys5SNs2eQ-11824"]
theorem existsUnique_descends [Flat g] [Surjective g] [QuasiCompact g] {X Y : Over S}
    (φ : (DescentDatum.canonical g).obj X ⟶ (DescentDatum.canonical g).obj Y) :
    ∃! ψ : X ⟶ Y, (DescentDatum.canonical g).map ψ = φ := by
  obtain ⟨h⟩ := canonical_fullyFaithful g
  exact ⟨h.preimage φ, h.map_preimage φ, fun ψ hψ => by rw [← hψ, h.preimage_map]⟩

end Canonical

/-! ### Descent data and equivalence relations -/

section Equivalence

variable {S S' : Scheme.{u}} {g : S' ⟶ S} (V : Over S')
  (φ : Over.mk (prod.map (structureMap g V) (𝟙 (Over.mk g))) ≅
    Over.mk (prod.map (𝟙 (Over.mk g)) (structureMap g V)))

/-- The first projection `X'' ⟶ X'` attached to a gluing datum, `X'' = X' ×_S S'`. -/
noncomputable abbrev relFst : (Over.map g).obj V ⨯ Over.mk g ⟶ (Over.map g).obj V := prod.fst

/-- The second projection `X'' ⟶ X'` attached to a gluing datum `φ`: the gluing isomorphism
followed by `S' ×_S X' ⟶ X'`. -/
noncomputable abbrev relSnd : (Over.map g).obj V ⨯ Over.mk g ⟶ (Over.map g).obj V :=
  φ.hom.left ≫ prod.snd

/-- The relation on the `T`-points of `X'` over `S` defined by `X'' ⇉ X'`. -/
def Rel (T : Over S) (a b : T ⟶ (Over.map g).obj V) : Prop :=
  ∃ z : T ⟶ (Over.map g).obj V ⨯ Over.mk g, z ≫ relFst V = a ∧ z ≫ relSnd V φ = b

private theorem h₁ : φ.hom.left ≫ prod.fst = prod.fst ≫ structureMap g V := by
  simpa using congrArg (fun t => t ≫ prod.fst) (Over.w φ.hom)

private theorem h₂ : φ.hom.left ≫ prod.snd ≫ structureMap g V = prod.snd := by
  simpa using congrArg (fun t => t ≫ prod.snd) (Over.w φ.hom)

theorem rel_iff (T : Over S) (a b : T ⟶ (Over.map g).obj V) :
    Rel V φ T a b ↔
      gluingAction V φ.hom.left a (b ≫ structureMap g V) = b := by
  constructor
  · rintro ⟨z, rfl, rfl⟩
    have h : z ≫ prod.snd = (z ≫ relSnd V φ) ≫ structureMap g V := by
      simp only [relSnd, Category.assoc, h₂]
    rw [← h, gluingAction]
    have : prod.lift (z ≫ prod.fst) (z ≫ prod.snd) = z := by apply prod.hom_ext <;> simp
    rw [this]
  · intro h
    exact ⟨prod.lift a (b ≫ structureMap g V), by simp, h⟩

/-- The two projections `X'' ⇉ X'` of a gluing datum are jointly monomorphic: the points of `X''`
are pairs of points of `X'`. -/
theorem rel_jointlyMono {T : Over S} (z z' : T ⟶ (Over.map g).obj V ⨯ Over.mk g)
    (h : z ≫ relFst V = z' ≫ relFst V) (h' : z ≫ relSnd V φ = z' ≫ relSnd V φ) : z = z' := by
  apply prod.hom_ext h
  have h'' := congrArg (· ≫ structureMap g V) h'
  simpa only [relSnd, Category.assoc, h₂] using h''

/-- vuys5SNs2eQ-15735 (4:22:15) [prop] Let `φ` be a gluing datum on the `S'`-scheme `X'`: an
isomorphism of the two inverse images of `X'` over `S'' = S' ×_S S'`. It is a descent datum (it
satisfies the cocycle condition) if and only if `X'' ⇉ X'` is an equivalence relation, that is, an
equivalence relation on the `T`-points of `X'` for every `S`-scheme `T`; the projections are
jointly monomorphic by `rel_jointlyMono`. No hypothesis on `g`. -/
@[buffalo "vuys5SNs2eQ-15735"]
theorem isDescentDatum_iff_equivalence :
    prod.map φ.hom.left (𝟙 (Over.mk g)) ≫ prodMapLastTwo φ.hom.left =
        prodMapFirstThird φ.hom.left ↔
      ∀ T : Over S, Equivalence (Rel V φ T) := by
  constructor
  · intro hc T
    let D : DescentDatum g := DescentDatum.mk' V φ hc
    have hact : ∀ {T : Over S} (v : T ⟶ (Over.map g).obj V) (x : T ⟶ Over.mk g),
        gluingAction V φ.hom.left v x = D.act v x := fun _ _ => rfl
    have hself : ∀ v : T ⟶ (Over.map g).obj V, D.act v (v ≫ structureMap g V) = v := D.act_self
    have haa : ∀ (v : T ⟶ (Over.map g).obj V) (x y : T ⟶ Over.mk g),
        D.act (D.act v x) y = D.act v y := D.act_act
    refine ⟨fun a => (rel_iff ..).2 ((hact _ _).trans (hself a)), fun {a b} h => ?_,
      fun {a b c} h h' => ?_⟩
    · rw [rel_iff, hact] at h ⊢
      calc D.act b (a ≫ structureMap g V)
          = D.act (D.act a (b ≫ structureMap g V)) (a ≫ structureMap g V) := by rw [h]
        _ = a := by rw [haa, hself]
    · rw [rel_iff, hact] at h h' ⊢
      calc D.act a (c ≫ structureMap g V)
          = D.act (D.act a (b ≫ structureMap g V)) (c ≫ structureMap g V) := (haa _ _ _).symm
        _ = c := by rw [h, h']
  · intro H
    rw [cocycle_iff_gluingAction_act_act V φ.hom.left (h₁ V φ) (h₂ V φ)]
    intro T v x y
    have hx : ∀ (w : T ⟶ (Over.map g).obj V) (z : T ⟶ Over.mk g),
        Rel V φ T w (gluingAction V φ.hom.left w z) := fun w z => by
      rw [rel_iff, gluingAction_comp_structureMap V φ.hom.left (h₂ V φ)]
    have h := (rel_iff ..).1 ((H T).trans (hx v x) (hx _ y))
    rw [gluingAction_comp_structureMap V φ.hom.left (h₂ V φ)] at h
    exact h.symm

end Equivalence

end Buffalo.AG
