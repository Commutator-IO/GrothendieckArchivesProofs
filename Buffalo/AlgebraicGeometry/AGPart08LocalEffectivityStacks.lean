/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart08ModuleDescentStacks
public import StacksFrontier.CategoryTheory.Sites.Descent.LocalEffectivity
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: effectivity is local on the base

Let `g : S' ⟶ S` be a morphism of schemes which is of descent of rank `1` over every open subset of
`S`: the quasi-coherent modules over an open `U` embed fully faithfully in the quasi-coherent
modules over the inverse image of `U` with a descent datum. Then the effectiveness of a descent
datum may be checked on an open covering `U k` of `S`: two modules over `U k` and `U l` from which
the datum comes have a unique comparison over `U k ∩ U l` compatible with the datum, by the full
faithfulness; these comparisons satisfy
the cocycle condition
by uniqueness, so that the modules glue; the glued module
gives the datum, since it does so locally.

The argument is written for a pseudofunctor `F` which is a prestack for a topology on a category, a
morphism `g` and a covering family of effective descent. No hypothesis is made on `g` other than the
rank `1`; in particular `g` is not supposed to be a covering for the topology.

## Main definitions

* `Buffalo.AG.Part08.RankOneOver`: descent of rank `1` over an object above the base.
* `Buffalo.AG.Part08.glueDatum`: the descent datum obtained by gluing the local solutions.
* `Buffalo.AG.Part08.restrictDatum`: the restriction of a descent datum to an open subset.

## Main results

* `Buffalo.AG.Part08.exists_iso_of_identifications`: the general statement.
* `Buffalo.AG.Part08.prop_8629`: the statement for the quasi-coherent modules on schemes.
* `Buffalo.AG.Part08.essImage_restrictDatum`: the converse.

The identifications of an object with a descent datum and their extension from a covering sieve come
from `StacksFrontier.CategoryTheory.Sites.Descent.LocalEffectivity` (Apache 2.0), which treats the
case of a covering `g` and of groupoids.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open CategoryTheory.Pseudofunctor.DescentData
open CategoryTheory.Pseudofunctor.DescentData.Identification

universe v' u' v u

namespace Buffalo.AG.Part08

section Generic

variable {C : Type u} [Category.{v} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {S S' : C} {g : S' ⟶ S}

/-- The descent data relative to `g`. -/
abbrev Datum (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) (g : S' ⟶ S) :=
  F.DescentData (fun _ : PUnit.{1} => g)

section Chart

variable (D : Datum F g) {V V' : C} {a : V ⟶ S} {gV : V' ⟶ V} {p : V' ⟶ S'}
  (w : p ≫ g = gV ≫ a) {y : F.obj (.mk (op V))}
  (e : (F.toDescentData (fun _ : PUnit.{1} => gV)).obj y ≅
    (pullFunctor F (f := fun _ : PUnit.{1} => g) (f' := fun _ : PUnit.{1} => gV) (p := a)
      (α := id) (p' := fun _ => p) (fun _ => w)).obj D)

/-- The component of an isomorphism with a restricted descent datum. -/
def component : (F.map gV.op.toLoc).toFunctor.obj y ≅ (F.map p.op.toLoc).toFunctor.obj (D.obj ⟨⟩) :=
  ⟨e.hom.hom ⟨⟩, e.inv.hom ⟨⟩, congrArg (fun φ => φ.hom ⟨⟩) e.hom_inv_id,
    congrArg (fun φ => φ.hom ⟨⟩) e.inv_hom_id⟩

/-- The comparison of the inverse images of `y` and of the module of `D`, over `ℓ : Y ⟶ V'`. -/
def chart {Y : C} (ℓ : Y ⟶ V') (t : Y ⟶ V) (h : Y ⟶ S') (h₁ : ℓ ≫ gV = t) (h₂ : ℓ ≫ p = h) :
    (F.map t.op.toLoc).toFunctor.obj y ≅ (F.map h.op.toLoc).toFunctor.obj (D.obj ⟨⟩) :=
  mapCompIso h₁ y ≪≫ (F.map ℓ.op.toLoc).toFunctor.mapIso (component D w e) ≪≫
    (mapCompIso h₂ (D.obj ⟨⟩)).symm

theorem pullHom_chart {Y Y' : C} (s : Y' ⟶ Y) (ℓ : Y ⟶ V') (t : Y ⟶ V) (h : Y ⟶ S')
    (h₁ : ℓ ≫ gV = t) (h₂ : ℓ ≫ p = h) (ℓ' : Y' ⟶ V') (t' : Y' ⟶ V) (h' : Y' ⟶ S')
    (hℓ : s ≫ ℓ = ℓ') (ht : s ≫ t = t') (hh : s ≫ h = h') :
    pullHom (chart D w e ℓ t h h₁ h₂).hom s t' h' ht hh =
      (chart D w e ℓ' t' h' (by rw [← hℓ, ← ht, ← h₁, Category.assoc])
        (by rw [← hℓ, ← hh, ← h₂, Category.assoc])).hom := by
  have k₁ : ℓ' ≫ gV = t' := by rw [← hℓ, ← ht, ← h₁, Category.assoc]
  have k₂ : ℓ' ≫ p = h' := by rw [← hℓ, ← hh, ← h₂, Category.assoc]
  change pullHom ((mapCompIso h₁ y).hom ≫ (F.map ℓ.op.toLoc).toFunctor.map (component D w e).hom ≫
    (mapCompIso h₂ (D.obj ⟨⟩)).inv) s t' h' ht hh = (mapCompIso k₁ y).hom ≫
      (F.map ℓ'.op.toLoc).toFunctor.map (component D w e).hom ≫ (mapCompIso k₂ (D.obj ⟨⟩)).inv
  rw [Pseudofunctor.pullHom_comp (F := F) _ _ s t' ℓ' h' ht hℓ hh,
    Pseudofunctor.pullHom_comp (F := F) _ _ s ℓ' ℓ' h' hℓ hℓ hh,
    pullHom_mapCompIso_hom (F := F) _ y s hℓ ht, Pseudofunctor.pullHom_map,
    pullHom_inv_eq (F := F) _ s hh hℓ (pullHom_mapCompIso_hom (F := F) _ _ s hℓ hh)]

theorem chart_comm {Y : C} (t : Y ⟶ V) (ℓ₁ ℓ₂ : Y ⟶ V') (h₁ h₂ : Y ⟶ S') (k₁ : ℓ₁ ≫ gV = t)
    (k₂ : ℓ₂ ≫ gV = t) (m₁ : ℓ₁ ≫ p = h₁) (m₂ : ℓ₂ ≫ p = h₂) (n₁ : h₁ ≫ g = t ≫ a)
    (n₂ : h₂ ≫ g = t ≫ a) :
    (chart D w e ℓ₁ t h₁ k₁ m₁).hom ≫ D.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (t ≫ a) h₁ h₂ n₁ n₂ =
      (chart D w e ℓ₂ t h₂ k₂ m₂).hom := by
  have h := e.hom.comm (i₁ := ⟨⟩) (i₂ := ⟨⟩) t ℓ₁ ℓ₂ k₁ k₂
  have h' : (F.map ℓ₁.op.toLoc).toFunctor.map (component D w e).hom ≫
      ((mapCompIso m₁ (D.obj ⟨⟩)).inv ≫ D.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (t ≫ a) h₁ h₂ n₁ n₂ ≫
        (mapCompIso m₂ (D.obj ⟨⟩)).hom) = ((mapCompIso k₁ y).inv ≫ (mapCompIso k₂ y).hom) ≫
          (F.map ℓ₂.op.toLoc).toFunctor.map (component D w e).hom := by
    have h₀ := pullFunctorObjHom_eq (f := fun _ : PUnit.{1} => g) (f' := fun _ : PUnit.{1} => gV)
      (α := id) (p' := fun _ : PUnit.{1} => p) (fun _ => w) D t (j₁ := ⟨⟩) (j₂ := ⟨⟩) ℓ₁ ℓ₂
      (t ≫ a) h₁ h₂ k₁ k₂ rfl m₁ m₂
    have h₃ : (mapCompIso m₁ (D.obj ⟨⟩)).inv ≫ D.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (t ≫ a) h₁ h₂ n₁ n₂ ≫
        (mapCompIso m₂ (D.obj ⟨⟩)).hom = pullFunctorObjHom (f := fun _ : PUnit.{1} => g)
          (f' := fun _ : PUnit.{1} => gV) (α := id) (p' := fun _ : PUnit.{1} => p) (fun _ => w) D t
          (j₁ := ⟨⟩) (j₂ := ⟨⟩) ℓ₁ ℓ₂ k₁ k₂ := h₀.symm
    have h₄ : pullFunctorObjHom (f := fun _ : PUnit.{1} => g)
          (f' := fun _ : PUnit.{1} => gV) (α := id) (p' := fun _ : PUnit.{1} => p) (fun _ => w) D t
          (j₁ := ⟨⟩) (j₂ := ⟨⟩) ℓ₁ ℓ₂ k₁ k₂ = ((pullFunctor F (f := fun _ : PUnit.{1} => g)
            (f' := fun _ : PUnit.{1} => gV) (p := a) (α := id) (p' := fun _ => p)
              (fun _ => w)).obj D).hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) t ℓ₁ ℓ₂ k₁ k₂ := by
      subst k₁
      rfl
    have h₅ : ((F.toDescentData (fun _ : PUnit.{1} => gV)).obj y).hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) t ℓ₁ ℓ₂
        k₁ k₂ = (mapCompIso k₁ y).inv ≫ (mapCompIso k₂ y).hom := rfl
    have h₆ : (component D w e).hom = e.hom.hom ⟨⟩ := rfl
    rw [h₆]
    exact ((congrArg (_ ≫ ·) (h₃.trans h₄)).trans h).trans (congrArg (· ≫ _) h₅)
  change ((mapCompIso k₁ y).hom ≫ (F.map ℓ₁.op.toLoc).toFunctor.map (component D w e).hom ≫
    (mapCompIso m₁ (D.obj ⟨⟩)).inv) ≫ _ = (mapCompIso k₂ y).hom ≫
      (F.map ℓ₂.op.toLoc).toFunctor.map (component D w e).hom ≫ (mapCompIso m₂ (D.obj ⟨⟩)).inv
  rw [← cancel_epi (mapCompIso k₁ y).inv, ← cancel_mono (mapCompIso m₂ (D.obj ⟨⟩)).hom]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'

/-- An isomorphism of the canonical datum of `y` with the restriction of `D` to `V`, as an
identification of `y` with `D`. -/
def ofChart (sq : IsPullback p gV g a) : Identification D a ⊤ y where
  ψ _ t _ _ h hh := (chart D w e (sq.lift h t hh) t h (sq.lift_snd _ _ _) (sq.lift_fst _ _ _)).hom
  pullHom_ψ _ _ s t _ t' ht' _ h h' hh' hh :=
    pullHom_chart D w e s _ t h _ _ _ t' h' (sq.hom_ext (by simp [hh']) (by simp [ht'])) ht' hh'
  ψ_hom _ t _ _ _ h₁ h₂ hh₁ hh₂ := chart_comm D w e t _ _ h₁ h₂ _ _ _ _ hh₁ hh₂

/-- The components of `ofChart` are isomorphisms. -/
theorem isIsoId_ofChart (sq : IsPullback p gV g a) ⦃Y : C⦄ (t : Y ⟶ V) (h : Y ⟶ S')
    (hh : h ≫ g = t ≫ a) : IsIso ((ofChart D w e sq).ψ t trivial (i := ⟨⟩) h hh) :=
  inferInstanceAs (IsIso (chart D w e (sq.lift h t hh) t h _ _).hom)

end Chart

section Comparison

variable {D : Datum F g} {V : C} {a : V ⟶ S} {y₁ y₂ : F.obj (.mk (op V))}

/-- A morphism compatible with two identifications along the same morphism. -/
def CompatOn (G₁ : Identification D a ⊤ y₁) (G₂ : Identification D a ⊤ y₂) (φ : y₁ ⟶ y₂) : Prop :=
  ∀ ⦃Y : C⦄ (t : Y ⟶ V) (h : Y ⟶ S') (hh : h ≫ g = t ≫ a),
    (F.map t.op.toLoc).toFunctor.map φ ≫ G₂.ψ t trivial (i := ⟨⟩) h hh =
      G₁.ψ t trivial (i := ⟨⟩) h hh

/-- The components of an identification are isomorphisms. -/
def IsIsoId (G : Identification D a ⊤ y₁) : Prop :=
  ∀ ⦃Y : C⦄ (t : Y ⟶ V) (h : Y ⟶ S') (hh : h ≫ g = t ≫ a),
    IsIso (G.ψ t trivial (i := ⟨⟩) h hh)

/-- The morphism `g` is of descent of rank `1` over `a : V ⟶ S`: the inverse image `gV` of `g` is
such that the functor to the descent data relative to `gV` is fully faithful. -/
def RankOneOver (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) (g : S' ⟶ S)
    (a : V ⟶ S) : Prop :=
  ∃ (V' : C) (p : V' ⟶ S') (gV : V' ⟶ V), IsPullback p gV g a ∧
    Nonempty (F.toDescentData (fun _ : PUnit.{1} => gV)).FullyFaithful

/-- The comparison of two identifications does not depend on the morphism to `S'`. -/
theorem comp_inv_eq (G₁ : Identification D a ⊤ y₁) (G₂ : Identification D a ⊤ y₂)
    (hG₂ : IsIsoId G₂) {Y : C} (t : Y ⟶ V) (h h' : Y ⟶ S') (hh : h ≫ g = t ≫ a)
    (hh' : h' ≫ g = t ≫ a) :
    G₁.ψ t trivial (i := ⟨⟩) h hh ≫
        @inv _ _ _ _ (G₂.ψ t trivial (i := ⟨⟩) h hh) (hG₂ t h hh) =
      G₁.ψ t trivial (i := ⟨⟩) h' hh' ≫
        @inv _ _ _ _ (G₂.ψ t trivial (i := ⟨⟩) h' hh') (hG₂ t h' hh') := by
  have := hG₂ t h hh
  have := hG₂ t h' hh'
  rw [IsIso.comp_inv_eq, ← G₁.ψ_hom t trivial (i₁ := ⟨⟩) (i₂ := ⟨⟩) h' h hh' hh,
    ← G₂.ψ_hom t trivial (i₁ := ⟨⟩) (i₂ := ⟨⟩) h' h hh' hh, Category.assoc,
    IsIso.inv_hom_id_assoc]

/-- If `g` is of descent of rank `1` over `a : V ⟶ S`, there is a unique morphism compatible with
two given identifications along `a`. -/
theorem existsUnique_compatOn (ha : RankOneOver F g a) (G₁ : Identification D a ⊤ y₁)
    (G₂ : Identification D a ⊤ y₂) (hG₂ : IsIsoId G₂) : ∃! φ : y₁ ⟶ y₂, CompatOn G₁ G₂ φ := by
  obtain ⟨V', p, gV, sq, ⟨hff⟩⟩ := ha
  have i₀ := hG₂ gV p sq.w
  let χ : (F.map gV.op.toLoc).toFunctor.obj y₁ ⟶ (F.map gV.op.toLoc).toFunctor.obj y₂ :=
    G₁.ψ gV trivial (i := ⟨⟩) p sq.w ≫ inv (G₂.ψ gV trivial (i := ⟨⟩) p sq.w)
  have hχ : ∀ ⦃Y : C⦄ (ℓ : Y ⟶ V') (t : Y ⟶ V) (h₁ : ℓ ≫ gV = t),
      pullHom χ ℓ t t h₁ h₁ ≫ G₂.ψ t trivial (i := ⟨⟩) (ℓ ≫ p)
          (by rw [← h₁, Category.assoc, sq.w, Category.assoc]) =
        G₁.ψ t trivial (i := ⟨⟩) (ℓ ≫ p)
          (by rw [← h₁, Category.assoc, sq.w, Category.assoc]) := by
    intro Y ℓ t h₁
    rw [← G₂.pullHom_ψ ℓ gV trivial t h₁ (i := ⟨⟩) p (ℓ ≫ p) rfl sq.w,
      ← G₁.pullHom_ψ ℓ gV trivial t h₁ (i := ⟨⟩) p (ℓ ≫ p) rfl sq.w,
      ← Pseudofunctor.pullHom_comp (F := F)]
    simp only [χ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hχ' : ∀ ⦃Y : C⦄ (ℓ ℓ' : Y ⟶ V') (t : Y ⟶ V) (h₁ : ℓ ≫ gV = t) (h₂ : ℓ' ≫ gV = t),
      pullHom χ ℓ t t h₁ h₁ = pullHom χ ℓ' t t h₂ h₂ := by
    intro Y ℓ ℓ' t h₁ h₂
    have e₁ := (@IsIso.eq_comp_inv _ _ _ _ _ _ (hG₂ _ _ _) _ _).2 (hχ ℓ t h₁)
    have e₂ := (@IsIso.eq_comp_inv _ _ _ _ _ _ (hG₂ _ _ _) _ _).2 (hχ ℓ' t h₂)
    rw [e₁, e₂]
    exact comp_inv_eq G₁ G₂ hG₂ t _ _ _ _
  let Φ : (F.toDescentData (fun _ : PUnit.{1} => gV)).obj y₁ ⟶
      (F.toDescentData (fun _ : PUnit.{1} => gV)).obj y₂ :=
    { hom := fun _ => χ
      comm := fun Y q _ _ r₁ r₂ h₁ h₂ => by
        change (F.map r₁.op.toLoc).toFunctor.map χ ≫
          (mapCompIso h₁ y₂).inv ≫ (mapCompIso h₂ y₂).hom =
            ((mapCompIso h₁ y₁).inv ≫ (mapCompIso h₂ y₁).hom) ≫
              (F.map r₂.op.toLoc).toFunctor.map χ
        have k₁ : (F.map r₁.op.toLoc).toFunctor.map χ = (mapCompIso h₁ y₁).inv ≫
          pullHom χ r₁ q q h₁ h₁ ≫ (mapCompIso h₁ y₂).hom := map_eq_pullHom χ r₁ q q h₁ h₁
        have k₂ : (F.map r₂.op.toLoc).toFunctor.map χ = (mapCompIso h₂ y₁).inv ≫
          pullHom χ r₂ q q h₂ h₂ ≫ (mapCompIso h₂ y₂).hom := map_eq_pullHom χ r₂ q q h₂ h₂
        rw [k₁, k₂, hχ' r₁ r₂ q h₁ h₂]
        simp only [Category.assoc, Iso.hom_inv_id_assoc] }
  refine ⟨hff.preimage Φ, ?_, fun φ' h' => hff.map_injective ?_⟩
  · intro Y t h hh
    have e₀ : (F.map gV.op.toLoc).toFunctor.map (hff.preimage Φ) = χ :=
      congrArg (fun x => x.hom ⟨⟩) (hff.map_preimage Φ)
    obtain ⟨ℓ, h₁, h₂⟩ : ∃ ℓ : Y ⟶ V', ℓ ≫ gV = t ∧ ℓ ≫ p = h :=
      ⟨sq.lift h t hh, sq.lift_snd _ _ _, sq.lift_fst _ _ _⟩
    subst h₂
    refine (congrArg (· ≫ _) ?_).trans (hχ ℓ t h₁)
    rw [← Pseudofunctor.pullHom_map (F := F) _ ℓ t h₁, e₀]
  · rw [hff.map_preimage]
    refine Pseudofunctor.DescentData.hom_ext fun _ => ?_
    exact (@IsIso.eq_comp_inv _ _ _ _ _ _ i₀ _ _).2 (h' gV p sq.w)

/-- The compatibility with two identifications, along two morphisms, is a compatibility with the
restricted identifications. -/
theorem isCompatible_iff_compatOn {U₁ U₂ : C} {v₁ : U₁ ⟶ S} {v₂ : U₂ ⟶ S}
    {m₁ : F.obj (.mk (op U₁))} {m₂ : F.obj (.mk (op U₂))} (G₁ : Identification D v₁ ⊤ m₁)
    (G₂ : Identification D v₂ ⊤ m₂) (f₁ : V ⟶ U₁) (f₂ : V ⟶ U₂) (h₁ : f₁ ≫ v₁ = a)
    (h₂ : f₂ ≫ v₂ = a)
    (φ : (F.map f₁.op.toLoc).toFunctor.obj m₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj m₂) :
    IsCompatible G₁ G₂ f₁ f₂ φ ↔
      CompatOn ((G₁.restrict f₁).ofEq h₁) ((G₂.restrict f₂).ofEq h₂) φ := by
  have key : ∀ ⦃Y : C⦄ (t : Y ⟶ V), (F.map t.op.toLoc).toFunctor.map φ =
      (mapCompIso (rfl : t ≫ f₁ = t ≫ f₁) m₁).inv ≫ pullHom φ t (t ≫ f₁) (t ≫ f₂) rfl rfl ≫
        (mapCompIso (rfl : t ≫ f₂ = t ≫ f₂) m₂).hom :=
    fun Y t => map_eq_pullHom φ t _ _ rfl rfl
  constructor
  · intro H Y t h hh
    have hh₁ : h ≫ g = (t ≫ f₁) ≫ v₁ := by rw [hh, ← h₁, Category.assoc]
    have hh₂ : h ≫ g = (t ≫ f₂) ≫ v₂ := by rw [hh, ← h₂, Category.assoc]
    change (F.map t.op.toLoc).toFunctor.map φ ≫ (mapCompIso (rfl : t ≫ f₂ = t ≫ f₂) m₂).inv ≫
      G₂.ψ (t ≫ f₂) trivial (i := ⟨⟩) h hh₂ = (mapCompIso (rfl : t ≫ f₁ = t ≫ f₁) m₁).inv ≫
        G₁.ψ (t ≫ f₁) trivial (i := ⟨⟩) h hh₁
    rw [key, ← H t (t ≫ f₁) (t ≫ f₂) rfl rfl (i := ⟨⟩) h hh₁ hh₂]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  · intro H Y t s₁ s₂ e₁ e₂ _ h hh₁ hh₂
    subst e₁ e₂
    have H' : (F.map t.op.toLoc).toFunctor.map φ ≫
      (mapCompIso (rfl : t ≫ f₂ = t ≫ f₂) m₂).inv ≫ G₂.ψ (t ≫ f₂) trivial (i := ⟨⟩) h hh₂ =
        (mapCompIso (rfl : t ≫ f₁ = t ≫ f₁) m₁).inv ≫ G₁.ψ (t ≫ f₁) trivial (i := ⟨⟩) h hh₁ :=
      H t h (by rw [hh₁, ← h₁, Category.assoc])
    rw [key, ← cancel_epi (mapCompIso (rfl : t ≫ f₁ = t ≫ f₁) m₁).hom] at H'
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using H'

/-- If `g` is of descent of rank `1` over `V`, two identified objects have a unique compatible
comparison over `V`. -/
theorem existsUnique_isCompatible_of_rankOne (ha : RankOneOver F g a) {U₁ U₂ : C} {v₁ : U₁ ⟶ S}
    {v₂ : U₂ ⟶ S} {m₁ : F.obj (.mk (op U₁))} {m₂ : F.obj (.mk (op U₂))}
    (G₁ : Identification D v₁ ⊤ m₁) (G₂ : Identification D v₂ ⊤ m₂) (hG₂ : IsIsoId G₂)
    (f₁ : V ⟶ U₁) (f₂ : V ⟶ U₂) (h₁ : f₁ ≫ v₁ = a) (h₂ : f₂ ≫ v₂ = a) :
    ∃! φ : (F.map f₁.op.toLoc).toFunctor.obj m₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj m₂,
      IsCompatible G₁ G₂ f₁ f₂ φ := by
  simp only [isCompatible_iff_compatOn G₁ G₂ f₁ f₂ h₁ h₂]
  refine existsUnique_compatOn ha _ _ fun Y t h hh => ?_
  have hh₂ : h ≫ g = (t ≫ f₂) ≫ v₂ := by rw [hh, ← h₂, Category.assoc]
  have := hG₂ (t ≫ f₂) h hh₂
  exact inferInstanceAs (IsIso ((mapCompIso (rfl : t ≫ f₂ = t ≫ f₂) m₂).inv ≫
    G₂.ψ (t ≫ f₂) trivial (i := ⟨⟩) h hh₂))

end Comparison

section Glue

variable {D : Datum F g} {κ : Type*} {U : κ → C} {v : ∀ k, U k ⟶ S}
  {y : ∀ k, F.obj (.mk (op (U k)))}
  (G : ∀ k, Identification D (v k) ⊤ (y k)) (hG : ∀ k, IsIsoId (G k))
  {W : κ → κ → C} {p₁ : ∀ k l, W k l ⟶ U k} {p₂ : ∀ k l, W k l ⟶ U l}
  (sq : ∀ k l, IsPullback (p₁ k l) (p₂ k l) (v k) (v l))
  {T : κ → κ → κ → C} {t₁ : ∀ k l m, T k l m ⟶ W k l} {t₂ : ∀ k l m, T k l m ⟶ U m}
  (sq' : ∀ k l m, IsPullback (t₁ k l m) (t₂ k l m) (p₁ k l ≫ v k) (v m))
  (hv : ∀ k, RankOneOver F g (v k))
  (hT : ∀ k l m, RankOneOver F g (t₁ k l m ≫ p₁ k l ≫ v k))
  {φ : ∀ k l, (F.map (p₁ k l).op.toLoc).toFunctor.obj (y k) ⟶
    (F.map (p₂ k l).op.toLoc).toFunctor.obj (y l)}
  (hφ : ∀ k l, IsCompatible (G k) (G l) (p₁ k l) (p₂ k l) (φ k l))

variable (φ) in
/-- The gluing morphisms, by inverse image from the fibre products `U k ×_S U l`. -/
def glueHom {Y : C} (q : Y ⟶ S) {k l : κ} (f₁ : Y ⟶ U k) (f₂ : Y ⟶ U l) (h₁ : f₁ ≫ v k = q)
    (h₂ : f₂ ≫ v l = q) : (F.map f₁.op.toLoc).toFunctor.obj (y k) ⟶
      (F.map f₂.op.toLoc).toFunctor.obj (y l) :=
  pullHom (φ k l) ((sq k l).lift f₁ f₂ (h₁.trans h₂.symm)) f₁ f₂ ((sq k l).lift_fst _ _ _)
    ((sq k l).lift_snd _ _ _)

theorem pullHom_glueHom {Y Y' : C} (s : Y' ⟶ Y) (q : Y ⟶ S) (q' : Y' ⟶ S) (hq : s ≫ q = q')
    {k l : κ} (f₁ : Y ⟶ U k) (f₂ : Y ⟶ U l) (h₁ : f₁ ≫ v k = q) (h₂ : f₂ ≫ v l = q)
    (f₁' : Y' ⟶ U k) (f₂' : Y' ⟶ U l) (e₁ : s ≫ f₁ = f₁') (e₂ : s ≫ f₂ = f₂') :
    pullHom (glueHom sq φ q f₁ f₂ h₁ h₂) s f₁' f₂' e₁ e₂ =
      glueHom sq φ q' f₁' f₂' (by rw [← e₁, Category.assoc, h₁, hq])
        (by rw [← e₂, Category.assoc, h₂, hq]) := by
  unfold glueHom
  rw [pullHom_pullHom]
  exact pullHom_congr_left _ ((sq k l).hom_ext (by simp [e₁]) (by simp [e₂])) _ _ _ _ _ _

include hφ in
theorem isCompatible_glueHom {Y : C} (q : Y ⟶ S) {k l : κ} (f₁ : Y ⟶ U k) (f₂ : Y ⟶ U l)
    (h₁ : f₁ ≫ v k = q) (h₂ : f₂ ≫ v l = q) :
    IsCompatible (G k) (G l) f₁ f₂ (glueHom sq φ q f₁ f₂ h₁ h₂) :=
  isCompatible_pullHom (hφ k l) _ _ _ _ _

include hφ hG hv in
theorem glueHom_self {Y : C} (q : Y ⟶ S) (k : κ) (f : Y ⟶ U k) (h : f ≫ v k = q) :
    glueHom sq φ q f f h h = 𝟙 _ := by
  have e : glueHom sq φ (v k) (𝟙 (U k)) (𝟙 (U k)) (Category.id_comp _) (Category.id_comp _) =
      𝟙 _ := by
    refine (existsUnique_isCompatible_of_rankOne (hv k) (G k) (G k) (hG k) (𝟙 _) (𝟙 _)
      (Category.id_comp _) (Category.id_comp _)).unique (isCompatible_glueHom G sq hφ _ _ _ _ _)
      fun Y' s s₁ s₂ e₁ e₂ _ h hh₁ hh₂ => ?_
    subst e₁ e₂
    rw [pullHom_id']
    exact Category.id_comp _
  rw [← pullHom_glueHom sq f (v k) q h (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _) f f
    (Category.comp_id _) (Category.comp_id _), e, pullHom_id']

include hφ hG hT sq' in
theorem glueHom_comp {Y : C} (q : Y ⟶ S) (k l m : κ) (f₁ : Y ⟶ U k) (f₂ : Y ⟶ U l) (f₃ : Y ⟶ U m)
    (h₁ : f₁ ≫ v k = q) (h₂ : f₂ ≫ v l = q) (h₃ : f₃ ≫ v m = q) :
    glueHom sq φ q f₁ f₂ h₁ h₂ ≫ glueHom sq φ q f₂ f₃ h₂ h₃ = glueHom sq φ q f₁ f₃ h₁ h₃ := by
  have c₁ : (t₁ k l m ≫ p₁ k l) ≫ v k = t₁ k l m ≫ p₁ k l ≫ v k := Category.assoc _ _ _
  have c₂ : (t₁ k l m ≫ p₂ k l) ≫ v l = t₁ k l m ≫ p₁ k l ≫ v k := by
    rw [Category.assoc, (sq k l).w]
  have c₃ : t₂ k l m ≫ v m = t₁ k l m ≫ p₁ k l ≫ v k := (sq' k l m).w.symm
  have e : glueHom sq φ _ _ _ c₁ c₂ ≫ glueHom sq φ _ _ _ c₂ c₃ = glueHom sq φ _ _ _ c₁ c₃ := by
    refine (existsUnique_isCompatible_of_rankOne (hT k l m) (G k) (G m) (hG m) _ _ c₁ c₃).unique
      (fun Y' s s₁ s₃ e₁ e₃ _ h hh₁ hh₃ => ?_) (isCompatible_glueHom G sq hφ _ _ _ _ _)
    have hh₂ : h ≫ g = (s ≫ t₁ k l m ≫ p₂ k l) ≫ v l := by
      rw [hh₁, ← e₁, Category.assoc, c₁, Category.assoc, c₂]
    rw [Pseudofunctor.pullHom_comp (F := F) _ _ s s₁ (s ≫ t₁ k l m ≫ p₂ k l) s₃ e₁ rfl e₃,
      Category.assoc, isCompatible_glueHom G sq hφ _ _ _ c₂ c₃ s _ s₃ rfl e₃ h hh₂ hh₃,
      isCompatible_glueHom G sq hφ _ _ _ c₁ c₂ s s₁ _ e₁ rfl h hh₁ hh₂]
  let b : Y ⟶ W k l := (sq k l).lift f₁ f₂ (h₁.trans h₂.symm)
  have hb₁ : b ≫ p₁ k l = f₁ := (sq k l).lift_fst _ _ _
  have hb₂ : b ≫ p₂ k l = f₂ := (sq k l).lift_snd _ _ _
  let c : Y ⟶ T k l m := (sq' k l m).lift b f₃ (by rw [← Category.assoc, hb₁, h₁, h₃])
  have hc₁ : c ≫ t₁ k l m = b := (sq' k l m).lift_fst _ _ _
  have hc₂ : c ≫ t₂ k l m = f₃ := (sq' k l m).lift_snd _ _ _
  have d₁ : c ≫ t₁ k l m ≫ p₁ k l = f₁ := by rw [← Category.assoc, hc₁, hb₁]
  have d₂ : c ≫ t₁ k l m ≫ p₂ k l = f₂ := by rw [← Category.assoc, hc₁, hb₂]
  have hq : c ≫ t₁ k l m ≫ p₁ k l ≫ v k = q := by rw [← c₁, ← Category.assoc, d₁, h₁]
  rw [← pullHom_glueHom sq c _ q hq _ _ c₁ c₂ f₁ f₂ d₁ d₂,
    ← pullHom_glueHom sq c _ q hq _ _ c₂ c₃ f₂ f₃ d₂ hc₂,
    ← pullHom_glueHom sq c _ q hq _ _ c₁ c₃ f₁ f₃ d₁ hc₂,
    ← Pseudofunctor.pullHom_comp (F := F), e]

/-- The descent datum relative to `v` obtained by gluing. -/
def glueDatum : F.DescentData v where
  obj := y
  hom _ q _ _ f₁ f₂ h₁ h₂ := glueHom sq φ q f₁ f₂ h₁ h₂
  pullHom_hom _ _ s q q' hq _ _ f₁ f₂ h₁ h₂ f₁' f₂' e₁ e₂ :=
    pullHom_glueHom sq s q q' hq f₁ f₂ h₁ h₂ f₁' f₂' e₁ e₂
  hom_self _ q k f h := glueHom_self G hG sq hv hφ q k f h
  hom_comp _ q k l m f₁ f₂ f₃ h₁ h₂ h₃ := glueHom_comp G hG sq sq' hT hφ q k l m f₁ f₂ f₃ h₁ h₂ h₃

variable {y' : F.obj (.mk (op S))}
  (θ : (F.toDescentData v).obj y' ≅ glueDatum G hG sq sq' hv hT hφ)

/-- The components of an isomorphism with the glued datum. -/
def glueComponent (k : κ) : (F.map (v k).op.toLoc).toFunctor.obj y' ≅ y k :=
  ⟨θ.hom.hom k, θ.inv.hom k, congrArg (fun x => x.hom k) θ.hom_inv_id,
    congrArg (fun x => x.hom k) θ.inv_hom_id⟩

/-- The comparison of `y'` with `D` over a morphism which factors through `U k`. -/
def globalChart {Y : C} (q : Y ⟶ S) (k : κ) (r : Y ⟶ U k) (h₁ : r ≫ v k = q) (h : Y ⟶ S')
    (hh : h ≫ g = r ≫ v k) :
    (F.map q.op.toLoc).toFunctor.obj y' ⟶ (F.map h.op.toLoc).toFunctor.obj (D.obj ⟨⟩) :=
  (mapCompIso h₁ y').hom ≫
    (F.map r.op.toLoc).toFunctor.map (glueComponent G hG sq sq' hv hT hφ θ k).hom ≫
      (G k).ψ r trivial (i := ⟨⟩) h hh

theorem globalChart_eq {Y : C} (q : Y ⟶ S) (k l : κ) (r₁ : Y ⟶ U k) (r₂ : Y ⟶ U l)
    (h₁ : r₁ ≫ v k = q) (h₂ : r₂ ≫ v l = q) (h : Y ⟶ S') (hh₁ : h ≫ g = r₁ ≫ v k)
    (hh₂ : h ≫ g = r₂ ≫ v l) :
    globalChart G hG sq sq' hv hT hφ θ q k r₁ h₁ h hh₁ =
      globalChart G hG sq sq' hv hT hφ θ q l r₂ h₂ h hh₂ := by
  have e₁ : (F.map r₁.op.toLoc).toFunctor.map (glueComponent G hG sq sq' hv hT hφ θ k).hom ≫
      glueHom sq φ q r₁ r₂ h₁ h₂ = ((mapCompIso h₁ y').inv ≫ (mapCompIso h₂ y').hom) ≫
        (F.map r₂.op.toLoc).toFunctor.map (glueComponent G hG sq sq' hv hT hφ θ l).hom :=
    θ.hom.comm q r₁ r₂ h₁ h₂
  have e₂ := isCompatible_glueHom G sq hφ q r₁ r₂ h₁ h₂ (𝟙 Y) r₁ r₂ (Category.id_comp _)
    (Category.id_comp _) (i := ⟨⟩) h hh₁ hh₂
  rw [pullHom_id] at e₂
  unfold globalChart
  rw [← e₂, reassoc_of% e₁]
  simp only [Iso.hom_inv_id_assoc]

/-- The comparison of `y'` with `D` over the sieve generated by the `v k`. -/
def globalIdentification : Identification D (𝟙 S) (Sieve.ofArrows U v) y' where
  ψ _ t ht _ h hh := globalChart G hG sq sq' hv hT hφ θ t (Sieve.ofArrows.i ht)
    (Sieve.ofArrows.h ht) (Sieve.ofArrows.fac ht) h
      (by rw [Sieve.ofArrows.fac]; exact hh.trans (Category.comp_id _))
  pullHom_ψ Y Y' s t ht t' ht' _ h h' hh' hh := by
    have e : h' ≫ g = (s ≫ Sieve.ofArrows.h ht) ≫ v (Sieve.ofArrows.i ht) := by
      rw [Category.assoc, Sieve.ofArrows.fac, ht', ← hh', Category.assoc, ← ht']
      exact congrArg (s ≫ ·) (hh.trans (Category.comp_id _))
    refine Eq.trans ?_ (globalChart_eq G hG sq sq' hv hT hφ θ t' _ _ (s ≫ Sieve.ofArrows.h ht) _
      (by rw [Category.assoc, Sieve.ofArrows.fac, ht']) _ h' e _)
    unfold globalChart
    rw [Pseudofunctor.pullHom_comp (F := F) _ _ s t' (s ≫ Sieve.ofArrows.h ht) h' ht' rfl hh',
      Pseudofunctor.pullHom_comp (F := F) _ _ s (s ≫ Sieve.ofArrows.h ht)
        (s ≫ Sieve.ofArrows.h ht) h' rfl rfl hh',
      pullHom_mapCompIso_hom (F := F) _ y' s rfl ht', Pseudofunctor.pullHom_map,
      (G _).pullHom_ψ s _ trivial _ rfl h h' hh']
  ψ_hom Y t ht _ _ h₁ h₂ hh₁ hh₂ := by
    have e₀ : t ≫ 𝟙 S = Sieve.ofArrows.h ht ≫ v (Sieve.ofArrows.i ht) :=
      (Category.comp_id _).trans (Sieve.ofArrows.fac ht).symm
    have e := (G (Sieve.ofArrows.i ht)).ψ_hom (Sieve.ofArrows.h ht) trivial (i₁ := ⟨⟩)
      (i₂ := ⟨⟩) h₁ h₂ (hh₁.trans e₀) (hh₂.trans e₀)
    rw [D.hom_congr e₀.symm h₁ h₂ _ _ hh₁ hh₂] at e
    unfold globalChart
    rw [Category.assoc, Category.assoc, e]

end Glue

section Iso

variable {J : GrothendieckTopology C} [F.IsPrestack J]

/-- In a prestack, a morphism is an isomorphism if it is so over a covering sieve. -/
theorem isIso_of_sieve {Y : C} {N₁ N₂ : F.obj (.mk (op Y))} (c : N₁ ⟶ N₂) (K : Sieve Y)
    (hK : K ∈ J Y) (h : ∀ ⦃Y' : C⦄ (s : Y' ⟶ Y), K s → IsIso ((F.map s.op.toLoc).toFunctor.map c)) :
    IsIso c := by
  obtain ⟨d, hd, -⟩ := existsUnique_map_eq_of_isPrestack (J := J) N₂ N₁ K hK
    (fun Y' s hs => @inv _ _ _ _ ((F.map s.op.toLoc).toFunctor.map c) (h s hs))
    (fun Y' Y'' s hs t s' hs' => by
      have i₁ := h s hs
      have i₂ := h s' (hs' ▸ K.downward_closed hs t)
      rw [← cancel_epi ((F.map s'.op.toLoc).toFunctor.map c), IsIso.hom_inv_id,
        ← Pseudofunctor.pullHom_map (F := F) c t s' hs', ← Pseudofunctor.pullHom_comp (F := F),
        IsIso.hom_inv_id, pullHom_id'])
  have huniq : ∀ {N : F.obj (.mk (op Y))} (x : N ⟶ N), (∀ ⦃Y' : C⦄ (s : Y' ⟶ Y), K s →
      (F.map s.op.toLoc).toFunctor.map x = 𝟙 _) → x = 𝟙 N := fun {N} x hx =>
    (existsUnique_map_eq_of_isPrestack (J := J) N N K hK (fun _ s _ => 𝟙 _)
      (fun _ _ s _ t s' hs' => pullHom_id' N t hs')).unique hx
        fun _ s _ => CategoryTheory.Functor.map_id _ _
  refine ⟨d, huniq _ fun Y' s hs => ?_, huniq _ fun Y' s hs => ?_⟩
  · have := h s hs
    rw [Functor.map_comp, hd s hs, IsIso.hom_inv_id]
  · have := h s hs
    rw [Functor.map_comp, hd s hs, IsIso.inv_hom_id]

/-- **Effectivity is local on the base.** Let `v k : U k ⟶ S` be a covering family of effective
descent. If `g` is of descent of rank `1` over the `U k` and their double and triple intersections,
and if over each `U k` the descent datum `D` relative to `g` is identified with an object, then `D`
is effective. -/
theorem exists_iso_of_identifications (D : Datum F g) {κ : Type*} {U : κ → C}
    {v : ∀ k, U k ⟶ S} (hv' : Sieve.ofArrows U v ∈ J S) [(F.toDescentData v).EssSurj]
    {W : κ → κ → C} {p₁ : ∀ k l, W k l ⟶ U k} {p₂ : ∀ k l, W k l ⟶ U l}
    (sq : ∀ k l, IsPullback (p₁ k l) (p₂ k l) (v k) (v l))
    {T : κ → κ → κ → C} {t₁ : ∀ k l m, T k l m ⟶ W k l} {t₂ : ∀ k l m, T k l m ⟶ U m}
    (sq' : ∀ k l m, IsPullback (t₁ k l m) (t₂ k l m) (p₁ k l ≫ v k) (v m))
    (hv : ∀ k, RankOneOver F g (v k)) (hW : ∀ k l, RankOneOver F g (p₁ k l ≫ v k))
    (hT : ∀ k l m, RankOneOver F g (t₁ k l m ≫ p₁ k l ≫ v k)) (y : ∀ k, F.obj (.mk (op (U k))))
    (G : ∀ k, Identification D (v k) ⊤ (y k)) (hG : ∀ k, IsIsoId (G k)) :
    ∃ y' : F.obj (.mk (op S)),
      Nonempty ((F.toDescentData (fun _ : PUnit.{1} => g)).obj y' ≅ D) := by
  choose φ hφ using fun k l => (existsUnique_isCompatible_of_rankOne (hW k l) (G k) (G l) (hG l)
    (p₁ k l) (p₂ k l) rfl (sq k l).w.symm).exists
  let y' := (F.toDescentData v).objPreimage (glueDatum G hG sq sq' hv hT hφ)
  let θ : (F.toDescentData v).obj y' ≅ glueDatum G hG sq sq' hv hT hφ :=
    (F.toDescentData v).objObjPreimageIso _
  let H := (globalIdentification G hG sq sq' hv hT hφ θ).extend hv'
  have hc : IsIso (isoOfIdComponent H ⟨⟩) := by
    refine isIso_of_sieve _ ((Sieve.ofArrows U v).pullback g) (J.pullback_stable g hv')
      fun Y s hs => ?_
    have e₁ : (F.map s.op.toLoc).toFunctor.map (isoOfIdComponent H ⟨⟩) =
      (mapCompIso (rfl : s ≫ g = s ≫ g) y').inv ≫ H.ψ (s ≫ g) trivial (i := ⟨⟩) s _ :=
        map_isoOfIdComponent H (s ≫ g) (i := ⟨⟩) s rfl
    have e₂ : H.ψ (s ≫ g) trivial (i := ⟨⟩) s (by simp) =
        (globalIdentification G hG sq sq' hv hT hφ θ).ψ (s ≫ g) hs (i := ⟨⟩) s (by simp) :=
      (pullHom_id _).symm.trans (extendψ_spec hv'
        (globalIdentification G hG sq sq' hv hT hφ θ) (s ≫ g)
        (i := ⟨⟩) s
        (by simp) (𝟙 Y) (s ≫ g) s
        (Category.id_comp _) (Category.id_comp _) hs)
    have i₁ := hG (Sieve.ofArrows.i hs) (Sieve.ofArrows.h hs) s (Sieve.ofArrows.fac hs).symm
    have i₂ : IsIso ((globalIdentification G hG sq sq' hv hT hφ θ).ψ (s ≫ g) hs (i := ⟨⟩) s
        (by simp)) :=
      inferInstanceAs (IsIso ((mapCompIso (Sieve.ofArrows.fac hs) y').hom ≫
        (F.map (Sieve.ofArrows.h hs).op.toLoc).toFunctor.map
          (glueComponent G hG sq sq' hv hT hφ θ (Sieve.ofArrows.i hs)).hom ≫
            (G (Sieve.ofArrows.i hs)).ψ (Sieve.ofArrows.h hs) trivial (i := ⟨⟩) s
              (Sieve.ofArrows.fac hs).symm))
    rw [e₁, e₂]
    infer_instance
  refine ⟨y', ⟨DescentData.isoMk (fun _ => @asIso _ _ _ _ (isoOfIdComponent H ⟨⟩) hc) ?_⟩⟩
  intro Y q i₁ i₂ f₁ f₂ h₁ h₂
  change (F.map f₁.op.toLoc).toFunctor.map (isoOfIdComponent H ⟨⟩) ≫ _ =
    ((mapCompIso h₁ y').inv ≫ (mapCompIso h₂ y').hom) ≫
      (F.map f₂.op.toLoc).toFunctor.map (isoOfIdComponent H ⟨⟩)
  rw [map_isoOfIdComponent H q (i := ⟨⟩) f₁ h₁, map_isoOfIdComponent H q (i := ⟨⟩) f₂ h₂,
    Category.assoc, ← H.ψ_hom q trivial (i₁ := ⟨⟩) (i₂ := ⟨⟩) f₁ f₂ (by simp [h₁]) (by simp [h₂]),
    D.hom_congr (Category.comp_id q).symm f₁ f₂ h₁ h₂ (by simp [h₁]) (by simp [h₂])]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end Iso

end Generic

section Scheme

open AlgebraicGeometry Stacks.Descent

/-- The morphism `g` is of descent of rank `1` over every open subset of the base: over each open
`U`, the functor from the quasi-coherent modules to the quasi-coherent modules with a descent datum
relative to the restriction of `g` is fully faithful. -/
def IsDescentRankOneOverOpens {S S' : Scheme.{u}} (g : S' ⟶ S) : Prop :=
  ∀ U : S.Opens, (descentFunctor (g ∣_ U)).Full ∧ (descentFunctor (g ∣_ U)).Faithful

/-- The restriction to an open subset `U` of the base of a quasi-coherent module with a descent
datum relative to `g`; it is a descent datum relative to the restriction of `g`. -/
def restrictDatum {S S' : Scheme.{u}} (g : S' ⟶ S) (U : S.Opens) :
    qcohPseudofunctor.{u}.DescentData (fun _ : PUnit.{1} => g) ⥤
      qcohPseudofunctor.{u}.DescentData (fun _ : PUnit.{1} => g ∣_ U) :=
  pullFunctor qcohPseudofunctor.{u} (f := fun _ : PUnit.{1} => g)
    (f' := fun _ : PUnit.{1} => g ∣_ U) (p := U.ι) (α := id) (p' := fun _ => (g ⁻¹ᵁ U).ι)
    (fun _ => (isPullback_morphismRestrict g U).w.symm)

theorem rankOneOver_ι {S S' : Scheme.{u}} {g : S' ⟶ S} (hg : IsDescentRankOneOverOpens g)
    (U : S.Opens) : RankOneOver qcohPseudofunctor.{u} g U.ι :=
  have := (hg U).1
  have := (hg U).2
  ⟨_, _, _, (isPullback_morphismRestrict g U).flip, ⟨Functor.FullyFaithful.ofFullyFaithful _⟩⟩

/-- vuys5SNs2eQ-8629 (2:23:49) [prop] Let `g : S' ⟶ S` be of descent of rank `1` over every open
subset of `S`. The effectiveness of a descent datum relative to `g` is local on `S`: if, for an open
covering `U k` of `S`, the restriction of the datum to each `U k` comes from a quasi-coherent module
on `U k`, then the datum comes from a quasi-coherent module on `S`. -/
@[buffalo "vuys5SNs2eQ-8629"]
theorem prop_8629 {S S' : Scheme.{u}} (g : S' ⟶ S) (hg : IsDescentRankOneOverOpens g)
    (D : qcohPseudofunctor.{u}.DescentData (fun _ : PUnit.{1} => g)) {κ : Type*}
    (U : κ → S.Opens) (hU : ⨆ k, U k = ⊤)
    (h : ∀ k, (descentFunctor (g ∣_ U k)).essImage ((restrictDatum g (U k)).obj D)) :
    (descentFunctor g).essImage D := by
  have hcov : Sieve.ofArrows (fun k => (U k).toScheme) (fun k => (U k).ι) ∈
      Scheme.fpqcTopology.{u} S :=
    Scheme.zariskiTopology_le_fpqcTopology _
      (S.openCoverOfIsOpenCover U hU).mem_grothendieckTopology
  have : (qcohPseudofunctor.{u}.toDescentData (fun k => (U k).ι)).IsEquivalence := by
    rw [← Pseudofunctor.isStackFor_ofArrows_iff]
    exact qcohPseudofunctor.{u}.isStackFor _ hcov
  choose y e using h
  have w := fun k => (isPullback_morphismRestrict g (U k)).w.symm
  refine exists_iso_of_identifications (J := Scheme.fpqcTopology.{u}) D hcov
    (fun k l => isPullback_opens_inf (U k) (U l))
    (T := fun k l m => ((U k ⊓ U l) ⊓ U m).toScheme) (t₁ := fun k l m => S.homOfLE inf_le_left)
    (t₂ := fun k l m => S.homOfLE inf_le_right)
    (fun k l m => ?_) (fun k => rankOneOver_ι hg _) (fun k l => ?_) (fun k l m => ?_) y
    (fun k => ofChart D (w k) (e k).some (isPullback_morphismRestrict g (U k)).flip)
    (fun k => isIsoId_ofChart D (w k) (e k).some (isPullback_morphismRestrict g (U k)).flip)
  · rw [Scheme.homOfLE_ι]
    exact isPullback_opens_inf (U k ⊓ U l) (U m)
  · rw [Scheme.homOfLE_ι]
    exact rankOneOver_ι hg _
  · rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]
    exact rankOneOver_ι hg _

/-- Conversely, the restriction to an open subset of an effective datum is effective. -/
theorem essImage_restrictDatum {S S' : Scheme.{u}} (g : S' ⟶ S)
    (D : qcohPseudofunctor.{u}.DescentData (fun _ : PUnit.{1} => g)) (U : S.Opens)
    (h : (descentFunctor g).essImage D) :
    (descentFunctor (g ∣_ U)).essImage ((restrictDatum g U).obj D) := by
  obtain ⟨M, ⟨e⟩⟩ := h
  exact ⟨(qcohPullback U.ι).obj M, ⟨((toDescentDataCompPullFunctorIso qcohPseudofunctor.{u}
    (f := fun _ : PUnit.{1} => g) (f' := fun _ : PUnit.{1} => g ∣_ U) (p := U.ι) (α := id)
    (p' := fun _ => (g ⁻¹ᵁ U).ι) (fun _ => (isPullback_morphismRestrict g U).w.symm)).app M).symm ≪≫
      (restrictDatum g U).mapIso e⟩⟩

end Scheme

end Buffalo.AG.Part08
