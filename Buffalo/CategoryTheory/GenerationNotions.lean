/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.SaturatedClasses
public import Buffalo.CategoryTheory.GroupGeneration
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
public import Mathlib.CategoryTheory.SingleObj
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the notions of generation, in a topos and in general

For a full subcategory `i : A ⥤ E`, the functor `E ⥤ Hom(Aᵒᵖ, Set)`, `X ↦ Hom(i(-), X)`, can be
fully faithful, faithful, conservative, or conservative on monomorphisms. We prove that these four
conditions are equivalent when `E` is the topos of sheaves of sets on a small site
(`generation_tfae`), and that no two of them are equivalent in general (`faithful_not_conservative`,
`conservative_not_faithful`, `conservativeOnMono_not_conservative`,
`faithful_conservative_not_full`).
This is entry 4gynb9uTEE4-22960 of `docs/buffalo-topos/index.tex`. The four counterexamples are
ours, except the group `ℤ` in the category of groups, which is in the course.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 6:22:40
-/

@[expose] public section

universe w w' v u u₁

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

section Sheaf

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}

/-- An epimorphic family of sheaves is effective. -/
theorem effectiveEpiFamily_of_isEpiFamily {ι : Type w} {B : Sheaf J (Type u)}
    {X : ι → Sheaf J (Type u)} (π : ∀ i, X i ⟶ B) (hπ : IsEpiFamily π) :
    EffectiveEpiFamily X π := by
  refine ⟨⟨?_⟩⟩
  suffices h : ∀ {W : Sheaf J (Type u)} (e : ∀ i, X i ⟶ W),
      (∀ {Z : Sheaf J (Type u)} (a₁ a₂ : ι) (g₁ : Z ⟶ X a₁) (g₂ : Z ⟶ X a₂),
        g₁ ≫ π _ = g₂ ≫ π _ → g₁ ≫ e _ = g₂ ≫ e _) → ∃ d : B ⟶ W, ∀ i, π i ≫ d = e i by
    choose desc fac using @h
    exact
      { desc := desc
        fac := fac
        uniq := fun e he m hm => hπ _ _ (fun i => (hm i).trans (fac e he i).symm) }
  intro W e he
  have hW := (isSheaf_iff_isSheaf_of_type J _).1 W.property
  -- the values of `e` on elements of `X` with the same image in `B`
  have hwd (c : Cᵒᵖ) (a₁ a₂ : ι) (z₁ : (X a₁).obj.obj c) (z₂ : (X a₂).obj.obj c)
      (h : (π a₁).hom.app c z₁ = (π a₂).hom.app c z₂) :
      (e a₁).hom.app c z₁ = (e a₂).hom.app c z₂ := by
    have sq := (IsPullback.of_hasPullback (π a₁) (π a₂)).map
      (sheafToPresheaf J (Type u) ⋙ (evaluation _ _).obj c)
    obtain ⟨p, rfl, rfl⟩ := Types.exists_of_isPullback sq z₁ z₂ h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun t => t.hom) (he a₁ a₂ _ _ (pullback.condition (f := π a₁) (g := π a₂)))) c) p
  -- the graph of the arrow to be constructed
  let R (c : Cᵒᵖ) (b : B.obj.obj c) (y : W.obj.obj c) : Prop :=
    ∃ T ∈ J c.unop, ∀ ⦃d⦄ (f : d ⟶ c.unop), T f → ∃ i z, (π i).hom.app (op d) z =
      B.obj.map f.op b ∧ (e i).hom.app (op d) z = W.obj.map f.op y
  have huniq (c b y y') (h : R c b y) (h' : R c b y') : y = y' := by
    obtain ⟨T, hT, h⟩ := h
    obtain ⟨T', hT', h'⟩ := h'
    refine (hW.isSeparated _ (J.intersection_covering hT hT')).ext (fun d f hf => ?_)
    obtain ⟨i, z, hz, hz'⟩ := h f hf.1
    obtain ⟨j, t, ht, ht'⟩ := h' f hf.2
    rw [← hz', ← ht']
    exact hwd _ _ _ _ _ (hz.trans ht.symm)
  have hmap (c c') (f : c ⟶ c') (b y) (h : R c b y) : R c' (B.obj.map f b) (W.obj.map f y) := by
    obtain ⟨T, hT, h⟩ := h
    refine ⟨T.pullback f.unop, J.pullback_stable _ hT, fun d g hg => ?_⟩
    obtain ⟨i, z, hz, hz'⟩ := h (g ≫ f.unop) hg
    refine ⟨i, z, hz.trans ?_, hz'.trans ?_⟩
    · exact ConcreteCategory.congr_hom (B.obj.map_comp f g.op) b
    · exact ConcreteCategory.congr_hom (W.obj.map_comp f g.op) y
  have hex (c) (b : B.obj.obj c) : ∃ y, R c b y := by
    obtain ⟨T, hT, h⟩ := mem_of_isEpiFamily hπ b
    choose i z hz using h
    let x : Presieve.FamilyOfElements W.obj T.arrows := fun d f hf => (e _).hom.app _ (z f hf)
    have hx : x.Compatible := by
      intro d₁ d₂ d g₁ g₂ f₁ f₂ h₁ h₂ hg
      change W.obj.map g₁.op ((e _).hom.app _ (z f₁ h₁)) =
        W.obj.map g₂.op ((e _).hom.app _ (z f₂ h₂))
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
      apply hwd
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hz, hz]
      refine (ConcreteCategory.congr_hom (B.obj.map_comp f₁.op g₁.op) b).symm.trans
        (Eq.trans ?_ (ConcreteCategory.congr_hom (B.obj.map_comp f₂.op g₂.op) b))
      rw [← op_comp, hg, op_comp]
    obtain ⟨y, hy, _⟩ := hW T hT x hx
    exact ⟨y, T, hT, fun d f hf => ⟨i f hf, z f hf, hz f hf, (hy f hf).symm⟩⟩
  choose l hl using hex
  let d : B.obj ⟶ W.obj :=
    { app := fun c => ↾l c
      naturality := fun c c' f => ConcreteCategory.hom_ext _ _
        (fun b => huniq _ _ _ _ (hl _ _) (hmap _ _ f _ _ (hl c b))) }
  refine ⟨ObjectProperty.homMk d, fun i => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun c =>
      ConcreteCategory.hom_ext _ _ (fun z => huniq _ _ _ _ (hl _ _) ?_)))⟩
  refine ⟨⊤, J.top_mem _, fun d f _ => ⟨i, (X i).obj.map f.op z, ?_, ?_⟩⟩
  · exact NatTrans.naturality_apply _ _ _
  · exact NatTrans.naturality_apply _ _ _

/-- 4gynb9uTEE4-22960 (6:22:40) [rem] In the topos `E` of sheaves of sets on a small site, let
`i : A ⥤ E` be (the inclusion of) a full subcategory. The functor `E ⥤ Hom(Aᵒᵖ, Set)` is fully
faithful iff it is faithful, iff it is conservative, iff it is conservative on monomorphisms. -/
@[buffalo "4gynb9uTEE4-22960"]
theorem generation_tfae {A : Type w} [Category.{w'} A] (i : A ⥤ Sheaf J (Type u)) [i.Full]
    [i.Faithful] : List.TFAE [
      (Presheaf.restrictedYoneda i).Full ∧ (Presheaf.restrictedYoneda i).Faithful,
      (Presheaf.restrictedYoneda i).Faithful,
      (Presheaf.restrictedYoneda i).ReflectsIsomorphisms,
      ∀ ⦃X Y : Sheaf J (Type u)⦄ (f : X ⟶ Y) [Mono f],
        IsIso ((Presheaf.restrictedYoneda i).map f) → IsIso f] := by
  let N := Presheaf.restrictedYoneda i
  tfae_have 1 → 2 := fun h => h.2
  tfae_have 2 → 3 := fun h => by
    refine ⟨fun f hf => ?_⟩
    have : Mono f := N.mono_of_mono_map inferInstance
    have : Epi f := N.epi_of_epi_map inferInstance
    exact isIso_of_mono_of_epi f
  tfae_have 3 → 4 := fun h X Y f _ hf => isIso_of_reflects_iso f N
  tfae_have 4 → 2 := fun h => by
    refine ⟨fun {X Y f g} hfg => ?_⟩
    have hi (a : Aᵒᵖ) : IsIso ((N.map (equalizer.ι f g)).app a) := by
      refine (isIso_iff_bijective _).2 ⟨fun x y hxy => ?_, fun x => ?_⟩
      · exact (cancel_mono (equalizer.ι f g)).1 hxy
      · exact ⟨equalizer.lift x (ConcreteCategory.congr_hom (NatTrans.congr_app hfg a) x),
          equalizer.lift_ι (f := f) (g := g) x _⟩
    have : IsIso (equalizer.ι f g) := h _ (NatIso.isIso_of_isIso_app _)
    exact eq_of_epi_equalizer
  tfae_have 2 → 1 := fun h => by
    refine ⟨⟨fun {X Y} φ => ?_⟩, h⟩
    have hsep {Z T : Sheaf J (Type u)} {a b : Z ⟶ T} (hab : ∀ (c : A) (t : i.obj c ⟶ Z),
        t ≫ a = t ≫ b) : a = b :=
      N.map_injective (NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _
        (fun t => hab c.unop t)))
    let π (p : Σ a : A, (i.obj a ⟶ X)) : i.obj p.1 ⟶ X := p.2
    have hπ : IsEpiFamily π := fun Z a b hab => hsep (fun c t => hab ⟨c, t⟩)
    have := effectiveEpiFamily_of_isEpiFamily π hπ
    refine ⟨EffectiveEpiFamily.desc _ π (fun p => φ.app (op p.1) p.2) ?_, ?_⟩
    · intro Z a₁ a₂ g₁ g₂ hg
      refine hsep (fun c t => ?_)
      obtain ⟨k₁, hk₁⟩ := i.map_surjective (t ≫ g₁)
      obtain ⟨k₂, hk₂⟩ := i.map_surjective (t ≫ g₂)
      rw [← Category.assoc, ← Category.assoc, ← hk₁, ← hk₂]
      have h₁ : φ.app (op c) (i.map k₁ ≫ a₁.2) = i.map k₁ ≫ φ.app (op a₁.1) a₁.2 :=
        NatTrans.naturality_apply φ k₁.op a₁.2
      have h₂ : φ.app (op c) (i.map k₂ ≫ a₂.2) = i.map k₂ ≫ φ.app (op a₂.1) a₂.2 :=
        NatTrans.naturality_apply φ k₂.op a₂.2
      refine h₁.symm.trans (Eq.trans ?_ h₂)
      rw [hk₁, hk₂, Category.assoc, Category.assoc]
      exact congrArg (fun s => φ.app (op c) (t ≫ s)) hg
    · refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ (fun t => ?_))
      exact EffectiveEpiFamily.fac _ π _ _ ⟨c.unop, t⟩
  tfae_finish

/-- In a topos, a full subcategory is dense as soon as it is separating. -/
theorem isDense_of_faithful_restrictedYoneda {A : Type w} [Category.{w'} A]
    (i : A ⥤ Sheaf J (Type u)) [i.Full] [i.Faithful]
    (h : (Presheaf.restrictedYoneda i).Faithful) : i.IsDense := by
  obtain ⟨_, _⟩ := ((generation_tfae i).out 2 1).1 h
  exact IsDense.of_full_of_faithful_restrictedYoneda

end Sheaf

/-! ## Counterexamples in general categories -/

section Distinct

/-- The inclusion of the empty subcategory. -/
abbrev emptyIncl (E : Type u₁) [Category.{v} E] : Discrete PEmpty.{1} ⥤ E := Functor.empty E

instance (E : Type u₁) [Category.{v} E] : (emptyIncl E).Full := ⟨fun {X} => X.as.elim⟩
instance (E : Type u₁) [Category.{v} E] : (emptyIncl E).Faithful := ⟨fun {X} => X.as.elim⟩

theorem isIso_restrictedYoneda_empty {E : Type u₁} [Category.{v} E] {X Y : E} (f : X ⟶ Y) :
    IsIso ((Presheaf.restrictedYoneda (emptyIncl E)).map f) := by
  have h (a : (Discrete PEmpty.{1})ᵒᵖ) :
      IsIso (((Presheaf.restrictedYoneda (emptyIncl E)).map f).app a) := a.unop.as.elim
  exact NatIso.isIso_of_isIso_app _

/-- Faithful but not conservative (even on monomorphisms): the empty subcategory of `0 → 1`. -/
theorem faithful_not_conservative :
    (Presheaf.restrictedYoneda (emptyIncl (Fin 2))).Faithful ∧
    ∃ (X Y : Fin 2) (f : X ⟶ Y), Mono f ∧
      IsIso ((Presheaf.restrictedYoneda (emptyIncl (Fin 2))).map f) ∧ ¬ IsIso f :=
  ⟨⟨fun _ => Subsingleton.elim _ _⟩, 0, 1, homOfLE (by decide), inferInstance,
    isIso_restrictedYoneda_empty _, fun h => by
      have := leOfHom (@inv _ _ _ _ _ h)
      exact absurd this (by decide)⟩

/-- Conservative but not faithful: the empty subcategory of the category with one object defined
by the group with two elements. -/
theorem conservative_not_faithful :
    (Presheaf.restrictedYoneda
      (emptyIncl (SingleObj (Multiplicative (ZMod 2))))).ReflectsIsomorphisms ∧
    ¬ (Presheaf.restrictedYoneda (emptyIncl (SingleObj (Multiplicative (ZMod 2))))).Faithful := by
  refine ⟨⟨fun _ _ => inferInstance⟩, fun h => ?_⟩
  let a : SingleObj.star (Multiplicative (ZMod 2)) ⟶ SingleObj.star _ :=
    (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))
  have : a = 𝟙 _ := h.map_injective (NatTrans.ext (funext fun c => c.unop.as.elim))
  have h' : (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := this
  exact absurd h' (by decide)

/-- Conservative on monomorphisms but not conservative: the empty subcategory of the category with
one object defined by the multiplicative monoid `{0, 1}`. -/
theorem conservativeOnMono_not_conservative :
    (∀ ⦃X Y : SingleObj (ZMod 2)⦄ (f : X ⟶ Y) [Mono f],
      IsIso ((Presheaf.restrictedYoneda (emptyIncl (SingleObj (ZMod 2)))).map f) → IsIso f) ∧
    ¬ (Presheaf.restrictedYoneda (emptyIncl (SingleObj (ZMod 2)))).ReflectsIsomorphisms := by
  constructor
  · intro X Y f hf _
    have key : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases key f with h | h
    · have h₁ : (𝟙 X : X ⟶ X) = (show X ⟶ X from (0 : ZMod 2)) := by
        rw [← cancel_mono f]
        change (show ZMod 2 from f) * 1 = (show ZMod 2 from f) * 0
        have h : (show ZMod 2 from f) = 0 := h
        rw [h, zero_mul, zero_mul]
      exact absurd (show (1 : ZMod 2) = 0 from h₁) (by decide)
    · have : f = 𝟙 (SingleObj.star (ZMod 2)) := h
      exact this ▸ inferInstanceAs (IsIso (𝟙 (SingleObj.star (ZMod 2))))
  · intro h
    let e : SingleObj.star (ZMod 2) ⟶ SingleObj.star (ZMod 2) := (0 : ZMod 2)
    have : IsIso e := by
      have := isIso_restrictedYoneda_empty e
      exact isIso_of_reflects_iso e (Presheaf.restrictedYoneda (emptyIncl (SingleObj (ZMod 2))))
    have h' : (0 : ZMod 2) * (show ZMod 2 from inv e) = 1 := IsIso.inv_hom_id e
    rw [zero_mul] at h'
    exact absurd h' (by decide)

/-- Faithful and conservative but not fully faithful: the full subcategory of the groups with one
object `ℤ` (its isomorphism class). -/
theorem faithful_conservative_not_full :
    (Presheaf.restrictedYoneda isInt.ι).Faithful ∧
    (Presheaf.restrictedYoneda isInt.ι).ReflectsIsomorphisms ∧
    ¬ (Presheaf.restrictedYoneda isInt.ι).Full := by
  let Z : isInt.FullSubcategory := ⟨GrpCat.of (Multiplicative ℤ), ⟨MulEquiv.refl _⟩⟩
  let g₁ : isInt.ι.obj Z := (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ)
  let el {G : GrpCat.{0}} (x : G) : isInt.ι.obj Z ⟶ G := GrpCat.ofHom (zpowersHom G x)
  have hel {G : GrpCat.{0}} (x : G) : el x g₁ = x := zpow_one (G := G) x
  have hext {G : GrpCat.{0}} (a b : isInt.ι.obj Z ⟶ G)
      (h : a g₁ = b g₁) : a = b :=
    GrpCat.hom_ext (MonoidHom.ext_mint h)
  have hf : (Presheaf.restrictedYoneda isInt.ι).Faithful := by
    refine ⟨fun {X Y f g} h => ?_⟩
    ext x
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h (op Z)) (el x)
    have := ConcreteCategory.congr_hom this g₁
    change f (el x _) = g (el x _) at this
    rwa [hel] at this
  refine ⟨hf, ⟨fun {X Y} f hf => ?_⟩, fun h =>
    not_isDense_isInt IsDense.of_full_of_faithful_restrictedYoneda⟩
  have hb := (isIso_iff_bijective
    (((Presheaf.restrictedYoneda isInt.ι).map f).app (op Z))).1 inferInstance
  have : IsIso ((forget GrpCat).map f) := by
    refine (isIso_iff_bijective _).2 ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have : el x = el y := hb.1 (hext _ _ (by
        change f (el x _) = f (el y _)
        rw [hel, hel]
        exact hxy))
      rw [← hel x, ← hel y, this]
    · obtain ⟨t, ht⟩ := hb.2 (el y)
      refine ⟨(show isInt.ι.obj Z ⟶ X from t) g₁, ?_⟩
      exact (ConcreteCategory.congr_hom ht g₁).trans (hel y)
  exact isIso_of_reflects_iso f (forget GrpCat)

end Distinct

end

end Buffalo.Topos.Envelope
