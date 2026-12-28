/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Limits.VanKampen
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.RegularEpi
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: exactness properties of categories of sheaves

In the category of sheaves of sets on a site the colimits are universal: they are preserved by every
change of base. Stability of the epimorphisms under base change and distributivity of the sums are
the particular cases of the coequalizers and of the coproducts.

## Main results

* `Buffalo.AG.Part09.isUniversalColimit_type`, `isUniversalColimit_presheaf`,
  `isUniversalColimit_sheaf`: every colimit of sets, of presheaves or of sheaves is universal.
* `Buffalo.AG.Part09.prop_22691_universal`: the four exactness properties of the entry.

## References

* the Buffalo lectures on algebraic geometry (1973), video `3ULFIl_2Wis` (6:18:11)
* SGA 4, II 4.3
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u v' u'

namespace Buffalo.AG.Part09

variable {I : Type u'} [Category.{v'} I]

/-- Every colimit of sets is universal. -/
theorem isUniversalColimit_type {F : I ⥤ Type w} (c : Cocone F) (hc : IsColimit c) :
    IsUniversalColimit c := by
  intro F' c' α f h _ hpb
  have hcT := (Types.isColimit_iff_coconeTypesIsColimit c).1 ⟨hc⟩
  have hnat (i : I) (y : F'.obj i) : f (c'.ι.app i y) = c.ι.app i (α.app i y) :=
    (ConcreteCategory.congr_hom (congr_app h i) y).symm
  have hex (t : c'.pt) : ∃ (i : I) (y : F'.obj i), c'.ι.app i y = t := by
    obtain ⟨i, x, hx⟩ := hcT.ι_jointly_surjective (f t)
    obtain ⟨y, hy, -⟩ := Types.exists_of_isPullback (hpb i) t x hx.symm
    exact ⟨i, y, hy⟩
  have key (s : Cocone F') (t : c'.pt) (p q : Σ i, F.obj i)
      (hpq : Relation.EqvGen F.ColimitTypeRel p q) :
      ∀ (y : F'.obj p.1) (z : F'.obj q.1), c'.ι.app p.1 y = t → c'.ι.app q.1 z = t →
        α.app p.1 y = p.2 → α.app q.1 z = q.2 → s.ι.app p.1 y = s.ι.app q.1 z := by
    have hcc {p q : Σ i, F.obj i} (h : Relation.EqvGen F.ColimitTypeRel p q) :
        c.ι.app p.1 p.2 = c.ι.app q.1 q.2 := by
      induction h with
      | rel p q h =>
        obtain ⟨g, hg⟩ := h
        rw [hg]
        exact (ConcreteCategory.congr_hom (c.w g) p.2).symm
      | refl p => rfl
      | symm p q _ ih => exact ih.symm
      | trans p q r _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    induction hpq with
    | rel p q h =>
      intro y z hy hz hy' hz'
      obtain ⟨g, hg⟩ := h
      have e : z = F'.map g y := by
        refine Types.ext_of_isPullback (hpb q.1) ?_ ?_
        · rw [hz, ← hy]
          exact (ConcreteCategory.congr_hom (c'.w g) y).symm
        · rw [hz', hg, ← hy']
          exact (ConcreteCategory.congr_hom (α.naturality g) y).symm
      rw [e]
      exact (ConcreteCategory.congr_hom (s.w g) y).symm
    | refl p =>
      intro y z hy hz hy' hz'
      rw [Types.ext_of_isPullback (hpb p.1) (hy.trans hz.symm) (hy'.trans hz'.symm)]
    | symm p q _ ih => exact fun y z hy hz hy' hz' => (ih z y hz hy hz' hy').symm
    | trans p q r h₁ _ ih₁ ih₂ =>
      intro y z hy hz hy' hz'
      obtain ⟨w, hw, hw'⟩ := Types.exists_of_isPullback (hpb q.1) t q.2 (by
        rw [← hcc h₁, ← hy', ← hnat, hy])
      exact (ih₁ y w hy hw hy' hw').trans (ih₂ w z hw hz hw' hz')
  have huniq (s : Cocone F') (i j : I) (y : F'.obj i) (z : F'.obj j)
      (hyz : c'.ι.app i y = c'.ι.app j z) : s.ι.app i y = s.ι.app j z := by
    refine key s _ ⟨i, α.app i y⟩ ⟨j, α.app j z⟩ ?_ y z hyz rfl rfl rfl
    rw [← F.ιColimitType_eq_iff]
    apply hcT.bijective.1
    change c.ι.app i (α.app i y) = c.ι.app j (α.app j z)
    rw [← hnat, ← hnat, hyz]
  choose i y hy using hex
  exact ⟨{
    desc s := ↾fun t => s.ι.app (i t) (y t)
    fac s j := by
      ext z
      exact huniq s _ _ _ _ (hy _)
    uniq s m hm := by
      ext t
      change m t = s.ι.app (i t) (y t)
      rw [← hm (i t)]
      exact congrArg m (hy t).symm }⟩

/-- Every colimit of presheaves of sets is universal. -/
theorem isUniversalColimit_presheaf {C : Type u} [Category.{v} C] {F : I ⥤ Cᵒᵖ ⥤ Type w}
    [HasColimitsOfShape I (Type w)] (c : Cocone F) (hc : IsColimit c) :
    IsUniversalColimit c := by
  intro F' c' α f h hα hpb
  refine ⟨evaluationJointlyReflectsColimits c' fun U => ?_⟩
  let ev := (evaluation Cᵒᵖ (Type w)).obj U
  refine (isUniversalColimit_type (ev.mapCocone c) (isColimitOfPreserves ev hc) (ev.mapCocone c')
    (Functor.whiskerRight α ev) (ev.map f) ?_ (hα.whiskerRight ev) fun i => (hpb i).map ev).some
  ext i y
  exact ConcreteCategory.congr_hom (congrArg ev.map (congr_app h i)) y

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- Every colimit of sheaves of sets is universal: it is preserved by every change of base. -/
theorem isUniversalColimit_sheaf [HasSheafify J (Type w)] {F : I ⥤ Sheaf J (Type w)}
    [HasColimitsOfShape I (Type w)] (c : Cocone F) (hc : IsColimit c) : IsUniversalColimit c := by
  let Gl := presheafToSheaf J (Type w)
  let Gr := sheafToPresheaf J (Type w)
  let adj : Gl ⊣ Gr := sheafificationAdjunction J (Type w)
  let e : (F ⋙ Gr) ⋙ Gl ≅ F :=
    Functor.associator F Gr Gl ≪≫ Functor.isoWhiskerLeft F (asIso adj.counit) ≪≫ F.rightUnitor
  have hu := ((isUniversalColimit_presheaf (colimit.cocone (F ⋙ Gr))
    (colimit.isColimit _)).map_reflective adj).precompose_isIso e.inv
  exact hu.of_iso (hu.isColimit.uniqueUpToIso hc)

/-- 3ULFIl_2Wis-22691 (6:18:11) [prop] In the category of sheaves of sets on a site, every
epimorphism is effective, that is the coequalizer of its kernel pair; the epimorphisms are stable
under base change; the sums, and more generally all the inductive limits, commute with base
change. -/
@[buffalo "3ULFIl_2Wis-22691"]
theorem prop_22691_universal [HasSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)] :
    (∀ {X Y : Sheaf J (Type w)} (f : X ⟶ Y) [Epi f], EffectiveEpi f) ∧
    (∀ {X Y X' Y' : Sheaf J (Type w)} {p : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y},
      IsPullback p f' f g → Epi f → Epi f') ∧
    (∀ {ι : Type w} {X : ι → Sheaf J (Type w)} (c : Cofan X), IsColimit c →
      IsUniversalColimit c) ∧
    ∀ {I : Type w} [SmallCategory I] {F : I ⥤ Sheaf J (Type w)} (c : Cocone F), IsColimit c →
      IsUniversalColimit c := by
  refine ⟨fun f _ => (isRegularEpi_iff_effectiveEpi f).1
    (IsRegularEpiCategory.regularEpiOfEpi f), fun {X Y X' Y' p f' f g} sq _ => ?_,
    fun c hc => isUniversalColimit_sheaf J c hc, fun c hc => isUniversalColimit_sheaf J c hc⟩
  have h : Sheaf.IsLocallySurjective f := (Sheaf.isLocallySurjective_iff_epi' _ f).2 ‹_›
  refine (Sheaf.isLocallySurjective_iff_epi' _ f').1 ⟨fun {U} y => ?_⟩
  refine J.superset_covering ?_ (Presheaf.imageSieve_mem J f.hom (g.hom.app (.op U) y))
  rintro V q ⟨x, hx⟩
  have sq' := (sq.map (sheafToPresheaf J (Type w))).map ((evaluation _ _).obj (.op V))
  obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback sq' x (Y'.obj.map q.op y) (by
    refine hx.trans ?_
    exact (ConcreteCategory.congr_hom (g.hom.naturality q.op) y).symm)
  exact ⟨z, hz⟩

end Buffalo.AG.Part09
