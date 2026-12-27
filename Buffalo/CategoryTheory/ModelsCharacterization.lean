/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ModelsExact
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Presentable.Limits
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the characterization of the categories of models of algebraic theories

Let `S` be a category with small limits and colimits in which the equivalence relations are
effective, and `b_i`, `i ∈ I`, a small family of finitely presentable objects which detects the
effective epimorphisms: `f` is one if and only if the maps `Hom(b_i, f)` are surjective. We prove
that `S` is equivalent to the category of the models in sets of a theory defined by finite products
with base objects indexed by `I`, the `b_i` corresponding to the free models. Together with
`models_exactness` this characterizes these categories (`models_characterization`): entry
4gynb9uTEE4-24044 of `docs/buffalo-topos/index.tex`.

The entry mentions the small limits only. The small colimits, which exist in a category of models,
are here part of the conditions; they do not follow from the others, see
`Buffalo.CategoryTheory.LimitsNotSufficient`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 6:40:44
-/

@[expose] public section

universe v u u₁

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

namespace AlgebraicCharacterization

section Setup

variable {S : Type u₁} [Category.{u} S] {A : Type u} [SmallCategory A] {j : A ⥤ S} {I : Type u}
  {β : I → A}

variable (j β) in
/-- `A` is, through the fully faithful functor `j`, the category of the finite coproducts of the
objects `j(β i)`. -/
structure IsFiniteCoproducts : Prop where
  exists_coproduct : ∀ {T : Type u} [Finite T] (a : T → I), ∃ (o : A) (e : ∀ t, β (a t) ⟶ o),
    Nonempty (IsColimit (Cofan.mk (j.obj o) (fun t => j.map (e t))))
  exists_presentation : ∀ o : A, ∃ (n : ℕ) (a : Fin n → I) (e : ∀ k, β (a k) ⟶ o),
    Nonempty (IsColimit (Cofan.mk (j.obj o) (fun k => j.map (e k))))

/-- A cofan of `A` which is a colimit in `S` is a colimit in `A`. -/
def isColimitOfMap [j.Full] [j.Faithful] {T : Type v} {X : T → A} {o : A} {e : ∀ t, X t ⟶ o}
    (h : IsColimit (Cofan.mk (j.obj o) (fun t => j.map (e t)))) : IsColimit (Cofan.mk o e) :=
  isColimitOfReflects j ((isColimitMapCoconeCofanMkEquiv j X e).symm h)

/-- The corresponding limit in `Aᵒᵖ`. -/
def isLimitOfMap [j.Full] [j.Faithful] {T : Type v} {X : T → A} {o : A} {e : ∀ t, X t ⟶ o}
    (h : IsColimit (Cofan.mk (j.obj o) (fun t => j.map (e t)))) :
    IsLimit (Fan.mk (op o) (fun t => (e t).op)) :=
  Cofan.IsColimit.op (isColimitOfMap h)

variable [j.Full] [j.Faithful] (hA : IsFiniteCoproducts j β)

include hA

theorem isBase : IsBase (fun i => op (β i)) := fun r => by
  obtain ⟨n, a, e, ⟨h⟩⟩ := hA.exists_presentation r.unop
  exact ⟨n, a, fun k => (e k).op, ⟨isLimitOfMap h⟩⟩

omit [j.Faithful] in
theorem exists_coproduct_objects {n : ℕ} (X : Fin n → A) : ∃ (o : A) (e : ∀ k, X k ⟶ o),
    Nonempty (IsColimit (Cofan.mk (j.obj o) (fun k => j.map (e k)))) := by
  choose m a e h using fun k => hA.exists_presentation (X k)
  obtain ⟨o, e', ⟨h'⟩⟩ := hA.exists_coproduct
    (fun t : ULift.{u} (Σ k, Fin (m k)) => a t.down.1 t.down.2)
  let g (k : Fin n) : j.obj (X k) ⟶ j.obj o :=
    Cofan.IsColimit.desc (h k).some (fun l => j.map (e' ⟨k, l⟩))
  have hg (k l) : j.map (e k l) ≫ g k = j.map (e' ⟨k, l⟩) :=
    Cofan.IsColimit.fac (h k).some (fun l => j.map (e' ⟨k, l⟩)) l
  refine ⟨o, fun k => j.preimage (g k), ⟨?_⟩⟩
  simp only [j.map_preimage]
  refine Cofan.IsColimit.mk _
    (fun s => Cofan.IsColimit.desc h' (fun t => j.map (e t.down.1 t.down.2) ≫ s.inj t.down.1))
    (fun s k => ?_) (fun s f hf => ?_)
  · refine Cofan.IsColimit.hom_ext (h k).some _ _ (fun l => ?_)
    change j.map (e k l) ≫ g k ≫ _ = j.map (e k l) ≫ s.inj k
    rw [← Category.assoc, hg]
    exact Cofan.IsColimit.fac h' _ ⟨k, l⟩
  · refine Cofan.IsColimit.hom_ext h' _ _ (fun t => ?_)
    refine Eq.trans ?_ (Cofan.IsColimit.fac h' _ t).symm
    change j.map (e' ⟨t.down.1, t.down.2⟩) ≫ f = _
    rw [← hg, Category.assoc]
    exact congrArg (fun s => j.map (e t.down.1 t.down.2) ≫ s) (hf t.down.1)

theorem hasFiniteCoproducts : HasFiniteCoproducts A := ⟨fun n => ⟨fun K => by
  obtain ⟨o, e, ⟨h⟩⟩ := exists_coproduct_objects hA (K.obj ∘ Discrete.mk)
  have : HasColimit (Discrete.functor (K.obj ∘ Discrete.mk)) := ⟨⟨_, isColimitOfMap h⟩⟩
  exact hasColimit_of_iso (Discrete.natIsoFunctor (F := K))⟩⟩

theorem preservesFiniteCoproducts : PreservesFiniteCoproducts j := ⟨fun n => ⟨fun {K} => by
  obtain ⟨o, e, ⟨h⟩⟩ := exists_coproduct_objects hA (K.obj ∘ Discrete.mk)
  have : PreservesColimit (Discrete.functor (K.obj ∘ Discrete.mk)) j :=
    preservesColimit_of_preserves_colimit_cocone (isColimitOfMap h)
      ((isColimitMapCoconeCofanMkEquiv j _ e).symm h)
  exact preservesColimit_of_iso_diagram j (Discrete.natIsoFunctor (F := K)).symm⟩⟩

theorem isModel_restrictedYoneda (X : S) : IsModel ((Presheaf.restrictedYoneda j).obj X) := by
  have := preservesFiniteCoproducts hA
  have : PreservesFiniteProducts j.op := preservesFiniteProducts_op j
  exact inferInstanceAs (PreservesFiniteProducts (j.op ⋙ yoneda.obj X))

/-- The functor `S ⥤ ModelCat Aᵒᵖ`, `X ↦ Hom(j(-), X)`. -/
abbrev toModels : S ⥤ ModelCat Aᵒᵖ :=
  IsModel.lift (Presheaf.restrictedYoneda j) (isModel_restrictedYoneda hA)

/-- Two morphisms of models are equal if they are so on the base objects. -/
theorem model_hom_ext {M N : Aᵒᵖ ⥤ Type u} (hN : IsModel N) {φ ψ : M ⟶ N}
    (h : ∀ i x, φ.app (op (β i)) x = ψ.app _ x) : φ = ψ := by
  refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ (fun x => ?_))
  obtain ⟨n, a, p, ⟨hp⟩⟩ := isBase hA r
  refine hN.ext_elem hp (fun k => ?_)
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h]

section Finite

variable {T : Type u} [Finite T] {a : T → I} {G : S} {ι : ∀ t, j.obj (β (a t)) ⟶ G}
  (hG : IsColimit (Cofan.mk G ι)) {M : Aᵒᵖ ⥤ Type u} (hM : IsModel M)

include hG hM

/-- Maps from `Hom(j(-), G)`, for `G` a finite coproduct of base objects, to a model. -/
theorem finite_ext {φ ψ : (Presheaf.restrictedYoneda j).obj G ⟶ M}
    (h : ∀ t, φ.app (op (β (a t))) (ι t) = ψ.app _ (ι t)) : φ = ψ := by
  obtain ⟨o, e, ⟨he⟩⟩ := hA.exists_coproduct a
  let k : j.obj o ⟶ G := Cofan.IsColimit.desc he ι
  let k' : G ⟶ j.obj o := Cofan.IsColimit.desc hG (fun t => j.map (e t))
  have hk (t) : j.map (e t) ≫ k = ι t := Cofan.IsColimit.fac he _ t
  have hk' (t) : ι t ≫ k' = j.map (e t) := Cofan.IsColimit.fac hG _ t
  have hkk : k' ≫ k = 𝟙 G := Cofan.IsColimit.hom_ext hG _ _ (fun t => by
    change ι t ≫ k' ≫ k = ι t ≫ 𝟙 G
    rw [← Category.assoc, hk', hk, Category.comp_id])
  have key : φ.app (op o) k = ψ.app (op o) k := by
    refine hM.ext_elem (isLimitOfMap he) (fun t => ?_)
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    change φ.app _ (j.map (e t) ≫ k) = ψ.app _ (j.map (e t) ≫ k)
    rw [hk, h]
  refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ (fun x => ?_))
  have hx : ((Presheaf.restrictedYoneda j).obj G).map (j.preimage (x ≫ k')).op k = x := by
    change j.map (j.preimage (x ≫ k')) ≫ k = x
    rw [j.map_preimage, Category.assoc, hkk, Category.comp_id]
  rw [← hx, NatTrans.naturality_apply, NatTrans.naturality_apply, key]

theorem finite_exists (m : ∀ t, M.obj (op (β (a t)))) :
    ∃ φ : (Presheaf.restrictedYoneda j).obj G ⟶ M, ∀ t, φ.app (op (β (a t))) (ι t) = m t := by
  obtain ⟨o, e, ⟨he⟩⟩ := hA.exists_coproduct a
  obtain ⟨y, hy⟩ := hM.exists_elem (isLimitOfMap he) m
  let k' : G ⟶ j.obj o := Cofan.IsColimit.desc hG (fun t => j.map (e t))
  have hk' (t) : ι t ≫ k' = j.map (e t) := Cofan.IsColimit.fac hG _ t
  refine ⟨{ app := fun r => ↾fun x => M.map (j.preimage (x ≫ k')).op y,
            naturality := fun r r' f => ConcreteCategory.hom_ext _ _ (fun x => ?_) }, fun t => ?_⟩
  · change M.map (j.preimage ((j.map f.unop ≫ x) ≫ k')).op y =
      M.map f (M.map (j.preimage (x ≫ k')).op y)
    have : j.preimage ((j.map f.unop ≫ x) ≫ k') = f.unop ≫ j.preimage (x ≫ k') := by
      apply j.map_injective
      rw [j.map_preimage, j.map_comp, j.map_preimage, Category.assoc]
    rw [this, op_comp, M.map_comp]
    rfl
  · change M.map (j.preimage (ι t ≫ k')).op y = _
    rw [hk', j.preimage_map, hy]

end Finite

section Free

variable [HasColimits S] (hfp : ∀ i, IsFinitelyPresentable.{u} (j.obj (β i)))

include hfp

omit [j.Full] [j.Faithful] [HasColimits S] in
theorem isFinitelyPresentable_obj (o : A) : IsFinitelyPresentable.{u} (j.obj o) := by
  obtain ⟨n, a, e, ⟨h⟩⟩ := hA.exists_presentation o
  have (k : Discrete (Fin n)) : IsCardinalPresentable
      ((Discrete.functor fun k => j.obj (β (a k))).obj k) (Cardinal.aleph0 : Cardinal.{u}) := hfp _
  exact isCardinalPresentable_of_isColimit' _ h (Cardinal.aleph0 : Cardinal.{u})
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)

variable {T : Type u} (a : T → I) {M : Aᵒᵖ ⥤ Type u} (hM : IsModel M)

omit [j.Full] [j.Faithful] in
/-- The functor `X ↦ Hom(j(-), X)` transforms a coproduct of base objects into the filtered colimit
of the finite partial coproducts. -/
theorem nonempty_isColimit : Nonempty (IsColimit ((Presheaf.restrictedYoneda j).mapCocone
    (CoproductsFromFiniteFiltered.finiteSubcoproductsCocone (fun t => j.obj (β (a t)))))) := by
  classical
  have : PreservesColimitsOfShape (Finset (Discrete T)) (Presheaf.restrictedYoneda j) := by
    refine preservesColimitsOfShape_of_evaluation _ _ (fun r => ?_)
    have := isFinitelyPresentable_obj hA hfp r.unop
    have h : PreservesFilteredColimitsOfSize.{u, u} (coyoneda.obj (op (j.obj r.unop))) :=
      inferInstance
    have := h.preserves_filtered_colimits (Finset (Discrete T))
    exact inferInstanceAs
      (PreservesColimitsOfShape (Finset (Discrete T)) (coyoneda.obj (op (j.obj r.unop))))
  exact ⟨isColimitOfPreserves _ (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone _)⟩

include hM

/-- Maps from `Hom(j(-), F)`, for `F` a coproduct of base objects, to a model. -/
theorem free_ext {φ ψ : (Presheaf.restrictedYoneda j).obj (∐ fun t => j.obj (β (a t))) ⟶ M}
    (h : ∀ t, φ.app (op (β (a t))) (Sigma.ι (fun t => j.obj (β (a t))) t) =
      ψ.app _ (Sigma.ι (fun t => j.obj (β (a t))) t)) : φ = ψ := by
  obtain ⟨hc⟩ := nonempty_isColimit hA hfp a
  refine hc.hom_ext (fun s => ?_)
  refine finite_ext hA (a := fun x : s => a x.val.as)
    (coproductIsCoproduct (fun x : s => j.obj (β (a x.val.as)))) hM (fun t => ?_)
  have ht : Sigma.ι (fun x : s => j.obj (β (a x.val.as))) t ≫
      (CoproductsFromFiniteFiltered.finiteSubcoproductsCocone (fun t => j.obj (β (a t)))).ι.app s =
        Sigma.ι (fun t => j.obj (β (a t))) t.val.as := Sigma.ι_comp_desc _ _
  exact (congrArg (φ.app _) ht).trans ((h t.val.as).trans (congrArg (ψ.app _) ht.symm))

theorem free_exists (m : ∀ t, M.obj (op (β (a t)))) :
    ∃ φ : (Presheaf.restrictedYoneda j).obj (∐ fun t => j.obj (β (a t))) ⟶ M,
      ∀ t, φ.app (op (β (a t))) (Sigma.ι (fun t => j.obj (β (a t))) t) = m t := by
  classical
  obtain ⟨hc⟩ := nonempty_isColimit hA hfp a
  let D := CoproductsFromFiniteFiltered.liftToFinsetObj
    (Discrete.functor (fun t => j.obj (β (a t))))
  let G (s : Finset (Discrete T)) (x : s) : j.obj (β (a x.val.as)) ⟶ D.obj s :=
    Sigma.ι (fun x : s => j.obj (β (a x.val.as))) x
  have hG (s) : IsColimit (Cofan.mk (D.obj s) (G s)) :=
    coproductIsCoproduct (fun x : s => j.obj (β (a x.val.as)))
  choose θ hθ using fun s : Finset (Discrete T) => finite_exists hA
    (a := fun x : s => a x.val.as) (hG s) hM (fun x => m x.val.as)
  let c : Cocone (D ⋙ Presheaf.restrictedYoneda j) :=
    { pt := M
      ι :=
        { app := θ
          naturality := fun s s' f => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine finite_ext hA (a := fun x : s => a x.val.as) (hG s) hM (fun x => ?_)
            refine Eq.trans ?_ (hθ s x).symm
            refine Eq.trans ?_ (hθ s' ⟨x.val, f.down.down x.property⟩)
            change (θ s').app _ (G s x ≫ D.map f) = _
            exact congrArg _ (Sigma.ι_comp_desc _ _) } }
  refine ⟨hc.desc c, fun t => ?_⟩
  let x : ({⟨t⟩} : Finset (Discrete T)) := ⟨⟨t⟩, Finset.mem_singleton_self _⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hc.fac c {⟨t⟩}) (op (β (a t)))) (G _ x)
  refine Eq.trans ?_ (h.trans (hθ _ x))
  have ht : G _ x ≫
      (CoproductsFromFiniteFiltered.finiteSubcoproductsCocone
        (fun t => j.obj (β (a t)))).ι.app {⟨t⟩} =
        Sigma.ι (fun t => j.obj (β (a t))) t := Sigma.ι_comp_desc _ _
  exact congrArg ((hc.desc c).app (op (β (a t)))) ht.symm

end Free

omit [j.Full] [j.Faithful] hA in
/-- The kernel pair of an arrow is an equivalence relation. -/
theorem isEquivRel_pullback {X Y : S} (g : X ⟶ Y) [HasPullback g g] :
    IsEquivRel (pullback.fst g g) (pullback.snd g g) where
  ext T a b h₁ h₂ := pullback.hom_ext h₁ h₂
  equiv T := by
    have key (x y : T ⟶ X) : (∃ a : T ⟶ pullback g g, a ≫ pullback.fst g g = x ∧
        a ≫ pullback.snd g g = y) ↔ x ≫ g = y ≫ g :=
      ⟨by rintro ⟨a, rfl, rfl⟩; rw [Category.assoc, Category.assoc, pullback.condition],
        fun h => ⟨pullback.lift x y h, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩⟩
    simp only [key]
    exact ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩

omit [j.Full] [j.Faithful] hA in
/-- The quotient by an effective equivalence relation. -/
theorem exists_quotient [HasColimits S] (h : HasEffectiveEquivRel S) {E X : S} {p q : E ⟶ X}
    (hpq : IsEquivRel p q) : ∃ (Y : S) (f : X ⟶ Y), IsPullback p q f f ∧ EffectiveEpi f := by
  obtain ⟨Y', f', h'⟩ := h p q hpq
  refine ⟨coequalizer p q, coequalizer.π p q, ⟨⟨coequalizer.condition p q⟩, ⟨?_⟩⟩,
    (coequalizerRegular p q).effectiveEpi⟩
  have hf : coequalizer.π p q ≫ coequalizer.desc f' h'.w = f' := coequalizer.π_desc _ _
  have hs (s : PullbackCone (coequalizer.π p q) (coequalizer.π p q)) :
      s.fst ≫ f' = s.snd ≫ f' := by
    rw [← hf, ← Category.assoc, s.condition, Category.assoc]
  exact PullbackCone.IsLimit.mk _ (fun s => h'.lift s.fst s.snd (hs s))
    (fun s => h'.lift_fst _ _ _) (fun s => h'.lift_snd _ _ _)
    (fun s m h₁ h₂ => h'.hom_ext (h₁.trans (h'.lift_fst _ _ _).symm)
      (h₂.trans (h'.lift_snd _ _ _).symm))

/-- Two quotients of a model with the same kernel on the base objects are isomorphic. -/
theorem nonempty_iso_of_surjective {G M N : Aᵒᵖ ⥤ Type u} (hG : IsModel G) (hM : IsModel M)
    (hN : IsModel N) (s : G ⟶ M) (t : G ⟶ N)
    (hs : ∀ i, Function.Surjective (s.app (op (β i))))
    (ht : ∀ i, Function.Surjective (t.app (op (β i))))
    (h : ∀ i x y, s.app (op (β i)) x = s.app _ y ↔ t.app (op (β i)) x = t.app _ y) :
    Nonempty (M ≅ N) := by
  have hsurj {M : Aᵒᵖ ⥤ Type u} (hM : IsModel M) (s : G ⟶ M)
      (hs : ∀ i, Function.Surjective (s.app (op (β i)))) (r) : Function.Surjective (s.app r) := by
    intro y
    obtain ⟨n, a, p, ⟨hp⟩⟩ := isBase hA r
    choose z hz using fun k => hs (a k) (M.map (p k) y)
    obtain ⟨x, hx⟩ := hG.exists_elem hp z
    exact ⟨x, hM.ext_elem hp (fun k => by rw [← NatTrans.naturality_apply, hx, hz])⟩
  have hker (r x y) : s.app r x = s.app _ y ↔ t.app r x = t.app _ y := by
    obtain ⟨n, a, p, ⟨hp⟩⟩ := isBase hA r
    have h₁ : s.app r x = s.app _ y ↔
        ∀ k, s.app _ (G.map (p k) x) = s.app _ (G.map (p k) y) := by
      simp only [NatTrans.naturality_apply]
      exact ⟨fun h k => by rw [h], fun h => hM.ext_elem hp h⟩
    have h₂ : t.app r x = t.app _ y ↔
        ∀ k, t.app _ (G.map (p k) x) = t.app _ (G.map (p k) y) := by
      simp only [NatTrans.naturality_apply]
      exact ⟨fun h k => by rw [h], fun h => hN.ext_elem hp h⟩
    rw [h₁, h₂]
    exact forall_congr' (fun k => h _ _ _)
  choose l hl using hsurj hM s hs
  let φ : M ⟶ N :=
    { app := fun r => ↾fun y => t.app r (l r y)
      naturality := fun r r' f => ConcreteCategory.hom_ext _ _ (fun y => by
        change t.app r' (l r' (M.map f y)) = N.map f (t.app r (l r y))
        rw [← NatTrans.naturality_apply, ← hker, hl, NatTrans.naturality_apply, hl]) }
  have hφ (r) : IsIso (φ.app r) := by
    refine (isIso_iff_bijective _).2 ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have := (hker r _ _).2 hxy
      rwa [hl, hl] at this
    · obtain ⟨x, rfl⟩ := hsurj hN t ht r y
      exact ⟨s.app r x, (hker r _ _).1 (hl _ _)⟩
  have : IsIso φ := NatIso.isIso_of_isIso_app _
  exact ⟨asIso φ⟩

section Main

variable [HasColimits S]
  (heff : ∀ {X Y : S} (f : X ⟶ Y),
    EffectiveEpi f ↔ ∀ i, Function.Surjective (fun g : j.obj (β i) ⟶ X => g ≫ f))

section

omit [j.Full] [j.Faithful] hA
include heff

/-- Every object is an effective quotient of a coproduct of base objects. -/
theorem effectiveEpi_desc (X : S) : EffectiveEpi
    (Sigma.desc (fun p : Σ i, (j.obj (β i) ⟶ X) => p.2)) :=
  (heff _).2 (fun i t => ⟨Sigma.ι (fun p : Σ i, (j.obj (β i) ⟶ X) => j.obj (β p.1)) ⟨i, t⟩,
    Sigma.ι_comp_desc _ _⟩)

theorem hom_ext_base {X Y : S} {f g : X ⟶ Y} (h : ∀ i (t : j.obj (β i) ⟶ X), t ≫ f = t ≫ g) :
    f = g := by
  have := effectiveEpi_desc heff X
  rw [← cancel_epi (Sigma.desc (fun p : Σ i, (j.obj (β i) ⟶ X) => p.2))]
  refine Sigma.hom_ext _ _ (fun p => ?_)
  rw [← Category.assoc, ← Category.assoc, Sigma.ι_comp_desc]
  exact h _ _

omit [HasColimits S] in
theorem isIso_of_mono_of_surjective {X Y : S} (m : X ⟶ Y) [Mono m]
    (h : ∀ i, Function.Surjective (fun g : j.obj (β i) ⟶ X => g ≫ m)) : IsIso m := by
  have := (heff m).2 h
  have hm {Z : S} (g₁ g₂ : Z ⟶ X) (h : g₁ ≫ m = g₂ ≫ m) : g₁ ≫ 𝟙 X = g₂ ≫ 𝟙 X := by
    rw [(cancel_mono m).1 h]
  refine ⟨EffectiveEpi.desc m (𝟙 X) hm, EffectiveEpi.fac m _ _, ?_⟩
  rw [← cancel_epi m, ← Category.assoc, EffectiveEpi.fac, Category.id_comp, Category.comp_id]

omit [HasColimits S] in
theorem exists_factor [HasPullbacks S] {E P T : S} (m : E ⟶ P) [Mono m] (h : T ⟶ P)
    (H : ∀ i (t : j.obj (β i) ⟶ T), ∃ s, s ≫ m = t ≫ h) : ∃ a : T ⟶ E, a ≫ m = h := by
  have : IsIso (pullback.snd m h) := isIso_of_mono_of_surjective heff _ (fun i t => by
    obtain ⟨s, hs⟩ := H i t
    exact ⟨pullback.lift s t hs, pullback.lift_snd _ _ _⟩)
  exact ⟨inv (pullback.snd m h) ≫ pullback.fst m h, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

end

variable (hfp : ∀ i, IsFinitelyPresentable.{u} (j.obj (β i)))

include heff

omit [j.Full] [j.Faithful] hA in
theorem faithful_restrictedYoneda : (Presheaf.restrictedYoneda j).Faithful :=
  ⟨fun h => hom_ext_base heff (fun i t =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op (β i))) t)⟩

include hfp

theorem full_restrictedYoneda : (Presheaf.restrictedYoneda j).Full := by
  refine ⟨fun {X Y} φ => ?_⟩
  let e := Sigma.desc (fun p : Σ i, (j.obj (β i) ⟶ X) => p.2)
  let d := Sigma.desc (fun p : Σ i, (j.obj (β i) ⟶ X) => φ.app (op (β p.1)) p.2)
  have he (p) : Sigma.ι (fun p : Σ i, (j.obj (β i) ⟶ X) => j.obj (β p.1)) p ≫ e = p.2 :=
    Sigma.ι_comp_desc _ _
  have hd (p) : Sigma.ι (fun p : Σ i, (j.obj (β i) ⟶ X) => j.obj (β p.1)) p ≫ d =
    φ.app (op (β p.1)) p.2 := Sigma.ι_comp_desc _ _
  have key : (Presheaf.restrictedYoneda j).map d = (Presheaf.restrictedYoneda j).map e ≫ φ :=
    free_ext hA hfp (fun p : Σ i, (j.obj (β i) ⟶ X) => p.1) (isModel_restrictedYoneda hA Y)
      (fun p => (hd p).trans (congrArg (φ.app (op (β p.1))) (he p)).symm)
  have key' (i) (t : j.obj (β i) ⟶ _) : t ≫ d = φ.app (op (β i)) (t ≫ e) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app key (op (β i))) t
  have : EffectiveEpi e := effectiveEpi_desc heff X
  have hc {Z : S} (g₁ g₂ : Z ⟶ _) (h : g₁ ≫ e = g₂ ≫ e) : g₁ ≫ d = g₂ ≫ d :=
    hom_ext_base heff (fun i t => by
      rw [← Category.assoc, ← Category.assoc, key', key', Category.assoc, Category.assoc, h])
  refine ⟨EffectiveEpi.desc e d hc, ?_⟩
  refine model_hom_ext hA (isModel_restrictedYoneda hA Y) (fun i x => ?_)
  change x ≫ EffectiveEpi.desc e d hc = φ.app _ x
  have hx : (Sigma.ι (fun p : Σ i, (j.obj (β i) ⟶ X) => j.obj (β p.1)) ⟨i, x⟩ ≫ e) ≫
      EffectiveEpi.desc e d hc = φ.app _ x := by
    rw [Category.assoc, EffectiveEpi.fac, hd]
  rwa [he] at hx

theorem exists_iso_restrictedYoneda [HasFiniteLimits S] (heq : HasEffectiveEquivRel S)
    {M : Aᵒᵖ ⥤ Type u} (hM : IsModel M) :
    ∃ Y : S, Nonempty ((Presheaf.restrictedYoneda j).obj Y ≅ M) := by
  let P := Presheaf.restrictedYoneda j
  -- the free object on the elements of `M`
  let F₀ := ∐ fun t : Σ i, M.obj (op (β i)) => j.obj (β t.1)
  obtain ⟨π, hπ⟩ := free_exists hA hfp (fun t : Σ i, M.obj (op (β i)) => t.1) hM (fun t => t.2)
  -- the free object on the relations
  let T₁ := Σ i, {p : (j.obj (β i) ⟶ F₀) × (j.obj (β i) ⟶ F₀) //
    π.app (op (β i)) p.1 = π.app (op (β i)) p.2}
  let F₁ := ∐ fun t : T₁ => j.obj (β t.1)
  let g : F₁ ⟶ F₀ ⨯ F₀ := Sigma.desc fun t => prod.lift t.2.val.1 t.2.val.2
  have hg (t : T₁) : Sigma.ι (fun t : T₁ => j.obj (β t.1)) t ≫ g =
    prod.lift t.2.val.1 t.2.val.2 := Sigma.ι_comp_desc _ _
  -- the image of `g`
  obtain ⟨E, q, hq, _⟩ := exists_quotient heq (isEquivRel_pullback g)
  have hqg {Z : S} (g₁ g₂ : Z ⟶ F₁) (h : g₁ ≫ q = g₂ ≫ q) : g₁ ≫ g = g₂ ≫ g := by
    have h' : (hq.lift g₁ g₂ h ≫ pullback.fst g g) ≫ g =
        (hq.lift g₁ g₂ h ≫ pullback.snd g g) ≫ g := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    rwa [hq.lift_fst, hq.lift_snd] at h'
  let m : E ⟶ F₀ ⨯ F₀ := EffectiveEpi.desc q g hqg
  have hm : q ≫ m = g := EffectiveEpi.fac q g hqg
  have : Mono m := ⟨fun {Z} a b h => hom_ext_base heff (fun i t => by
    obtain ⟨u, hu⟩ := (heff q).1 inferInstance i (t ≫ a)
    obtain ⟨v, hv⟩ := (heff q).1 inferInstance i (t ≫ b)
    change u ≫ q = _ at hu
    change v ≫ q = _ at hv
    have huv : u ≫ g = v ≫ g := by
      rw [← hm, ← Category.assoc, ← Category.assoc, hu, hv, Category.assoc, Category.assoc, h]
    rw [← hu, ← hv, ← pullback.lift_fst u v huv, Category.assoc, hq.w, ← Category.assoc,
      pullback.lift_snd])⟩
  have hgπ : P.map (g ≫ prod.fst) ≫ π = P.map (g ≫ prod.snd) ≫ π :=
    free_ext hA hfp (fun t : T₁ => t.1) hM (fun t => by
      change π.app _ (Sigma.ι (fun t : T₁ => j.obj (β t.1)) t ≫ g ≫ prod.fst) =
        π.app _ (Sigma.ι (fun t : T₁ => j.obj (β t.1)) t ≫ g ≫ prod.snd)
      rw [← Category.assoc, ← Category.assoc, hg, prod.lift_fst, prod.lift_snd]
      exact t.2.property)
  have hrel (i) (x y : j.obj (β i) ⟶ F₀) : (∃ s, s ≫ m = prod.lift x y) ↔
      π.app (op (β i)) x = π.app (op (β i)) y := by
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨s, rfl⟩ := (heff q).1 inferInstance i s
      change (s ≫ q) ≫ m = _ at hs
      rw [Category.assoc, hm] at hs
      have := ConcreteCategory.congr_hom (NatTrans.congr_app hgπ (op (β i))) s
      change π.app _ (s ≫ g ≫ prod.fst) = π.app _ (s ≫ g ≫ prod.snd) at this
      rwa [← Category.assoc, ← Category.assoc, hs, prod.lift_fst, prod.lift_snd] at this
    · intro h
      refine ⟨Sigma.ι (fun t : T₁ => j.obj (β t.1)) ⟨i, (x, y), h⟩ ≫ q, ?_⟩
      rw [Category.assoc, hm, hg]
  have hrel' {T : S} (x y : T ⟶ F₀) : (∃ a : T ⟶ E, a ≫ m ≫ prod.fst = x ∧
      a ≫ m ≫ prod.snd = y) ↔ ∀ i (t : j.obj (β i) ⟶ T),
        π.app (op (β i)) (t ≫ x) = π.app (op (β i)) (t ≫ y) := by
    have h₁ : (∃ a : T ⟶ E, a ≫ m ≫ prod.fst = x ∧ a ≫ m ≫ prod.snd = y) ↔
        ∃ a : T ⟶ E, a ≫ m = prod.lift x y := by
      refine exists_congr (fun a => ⟨?_, fun h => ?_⟩)
      · rintro ⟨rfl, rfl⟩
        refine Limits.prod.hom_ext ?_ ?_
        · rw [prod.lift_fst, Category.assoc]
        · rw [prod.lift_snd, Category.assoc]
      · rw [← Category.assoc, ← Category.assoc, h, prod.lift_fst, prod.lift_snd]
        exact ⟨rfl, rfl⟩
    rw [h₁]
    constructor
    · rintro ⟨a, ha⟩ i t
      exact (hrel i _ _).1 ⟨t ≫ a, by rw [Category.assoc, ha, prod.comp_lift]⟩
    · intro h
      exact exists_factor heff m _ (fun i t => by
        obtain ⟨s, hs⟩ := (hrel i _ _).2 (h i t)
        exact ⟨s, by rw [hs, prod.comp_lift]⟩)
  -- the quotient of `F₀` by the relation
  have hE : IsEquivRel (m ≫ prod.fst) (m ≫ prod.snd) := by
    refine ⟨fun T a b h₁ h₂ => ?_, fun T => ?_⟩
    · rw [← cancel_mono m]
      refine Limits.prod.hom_ext ?_ ?_
      · rwa [Category.assoc, Category.assoc]
      · rwa [Category.assoc, Category.assoc]
    · simp only [hrel']
      exact ⟨fun _ _ _ => rfl, fun h i t => (h i t).symm,
        fun h h' i t => (h i t).trans (h' i t)⟩
  obtain ⟨Y, f, hf, hf'⟩ := exists_quotient heq hE
  refine ⟨Y, nonempty_iso_of_surjective hA (isModel_restrictedYoneda hA F₀)
    (isModel_restrictedYoneda hA Y) hM (P.map f) π ((heff f).1 hf')
    (fun i x => ⟨_, hπ ⟨i, x⟩⟩) (fun i x y => ?_)⟩
  refine Iff.trans ?_ (hrel i x y)
  constructor
  · intro h
    refine ⟨hf.lift x y h, ?_⟩
    refine Limits.prod.hom_ext ?_ ?_
    · rw [prod.lift_fst, Category.assoc]
      exact hf.lift_fst _ _ _
    · rw [prod.lift_snd, Category.assoc]
      exact hf.lift_snd _ _ _
  · rintro ⟨s, hs⟩
    have h₁ : x = s ≫ m ≫ prod.fst := by rw [← Category.assoc, hs, prod.lift_fst]
    have h₂ : y = s ≫ m ≫ prod.snd := by rw [← Category.assoc, hs, prod.lift_snd]
    change x ≫ f = y ≫ f
    rw [h₁, h₂, Category.assoc, hf.w]
    exact (Category.assoc _ _ _).symm

theorem isEquivalence_toModels [HasFiniteLimits S] (heq : HasEffectiveEquivRel S) :
    (toModels hA).IsEquivalence where
  faithful := have := faithful_restrictedYoneda heff; inferInstance
  full := have := full_restrictedYoneda hA heff hfp; inferInstance
  essSurj := ⟨fun M => by
    obtain ⟨Y, ⟨e⟩⟩ := exists_iso_restrictedYoneda hA heff hfp heq M.property
    exact ⟨Y, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

end Main

/-- The free model `Hom(b_i, -)` is the image of `j(β i)`. -/
def toModelsIso (i : I) : (toModels hA).obj (j.obj (β i)) ≅ freeModel (op (β i)) :=
  let e (r : Aᵒᵖ) : (j.obj r.unop ⟶ j.obj (β i)) ≃ (op (β i) ⟶ r) :=
    (Functor.FullyFaithful.ofFullyFaithful j).homEquiv.symm.trans (opEquiv (op (β i)) r).symm
  let k : ((toModels hA).obj (j.obj (β i))).obj ≅ (freeModel (op (β i))).obj :=
    NatIso.ofComponents (fun r => (e r).toIso) (fun {r r'} f => by
      ext x
      refine Quiver.Hom.unop_inj (j.map_injective ?_)
      change j.map (j.preimage (j.map f.unop ≫ x)) = j.map (f.unop ≫ j.preimage x)
      rw [j.map_preimage, j.map_comp, j.map_preimage])
  ObjectProperty.isoMk _ k

end Setup

section Concrete

variable {S : Type u₁} [Category.{u} S] {I : Type u} (b : I → S) [HasFiniteCoproducts S]

/-- The base objects and their finite coproducts. -/
abbrev sumObj : I ⊕ (Σ n : ℕ, Fin n → I) → S := Sum.elim b (fun p => ∐ fun k => b (p.2 k))

/-- The dual of the theory defined by the objects `b i`. -/
abbrev SumCat := InducedCategory S (sumObj b)

/-- The base objects of the theory. -/
abbrev sumBase (i : I) : SumCat b := Sum.inl i

theorem isFiniteCoproducts_sumCat : IsFiniteCoproducts (inducedFunctor (sumObj b)) (sumBase b) where
  exists_coproduct {T _} a := by
    obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin T
    let k : (∐ fun t => b (a t)) ≅ ∐ fun l => b (a (ε.symm l)) :=
      (Sigma.reindex ε.symm (fun t => b (a t))).symm
    refine ⟨Sum.inr ⟨n, a ∘ ε.symm⟩,
      fun t => InducedCategory.homMk (Sigma.ι (fun t => b (a t)) t ≫ k.hom), ⟨?_⟩⟩
    exact IsColimit.ofIsoColimit (coproductIsCoproduct (fun t => b (a t)))
      (Cofan.ext k (fun _ => rfl))
  exists_presentation := by
    rintro (i | ⟨n, a⟩)
    · refine ⟨1, fun _ => i, fun _ => 𝟙 _, ⟨Cofan.IsColimit.mk _ (fun s => s.inj 0)
        (fun s k => ?_) (fun s m hm => ?_)⟩⟩
      · obtain rfl : k = 0 := Subsingleton.elim _ _
        exact Category.id_comp _
      · exact (Category.id_comp m).symm.trans (hm 0)
    · exact ⟨n, a, fun k => InducedCategory.homMk (Sigma.ι (fun k => b (a k)) k),
        ⟨coproductIsCoproduct (fun k => b (a k))⟩⟩

end Concrete

end AlgebraicCharacterization

open AlgebraicCharacterization

/-- 4gynb9uTEE4-24044 (6:40:44) [thm] Let `S` be a locally small category and `b_i`, `i ∈ I`, a
small family of objects of `S`. Then `S` is equivalent to the category of models in sets of a small
category `R` with finite products with base objects indexed by `I`, the `b_i` corresponding to the
free models, if and only if `S` has small limits and colimits, its equivalence relations are
effective, the `b_i` are finitely presentable, and `f` is an effective epimorphism if and only if
all the maps `Hom(b_i, f)` are surjective. -/
@[buffalo "4gynb9uTEE4-24044"]
theorem models_characterization {S : Type u₁} [Category.{u} S] {I : Type u} (b : I → S) :
    (∃ (R : Type u) (_ : SmallCategory R) (_ : HasFiniteProducts R) (b' : I → R) (_ : IsBase b')
      (e : S ≌ ModelCat R), ∀ i, Nonempty (e.functor.obj (b i) ≅ freeModel (b' i))) ↔
    HasLimits S ∧ HasColimits S ∧ HasEffectiveEquivRel S ∧
      (∀ i, IsFinitelyPresentable.{u} (b i)) ∧
      ∀ {X Y : S} (f : X ⟶ Y),
        EffectiveEpi f ↔ ∀ i, Function.Surjective (fun g : b i ⟶ X => g ≫ f) := by
  constructor
  · rintro ⟨R, _, _, b', hb, e, he⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := models_exactness hb
    let _ : Reflective (IsModel (R := R) : ObjectProperty (R ⥤ Type u)).ι :=
      ⟨_, Adjunction.ofIsRightAdjoint _⟩
    have : HasColimits (ModelCat R) := hasColimits_of_reflective IsModel.ι
    refine ⟨Adjunction.has_limits_of_equivalence e.functor,
      Adjunction.has_colimits_of_equivalence e.functor, h₂.of_equivalence e, fun i => ?_,
      fun {X Y} f => ?_⟩
    · have := h₃ i
      have : IsFinitelyPresentable.{u} (e.functor.obj (b i)) :=
        isCardinalPresentable_of_iso (he i).some.symm _
      exact (isCardinalPresentable_iff_of_isEquivalence (b i) _ e.functor).1 this
    · have h : EffectiveEpi f ↔ EffectiveEpi (e.functor.map f) :=
        ⟨fun _ => inferInstance, fun h => e.functor.effectiveEpi_of_map f h⟩
      rw [h, h₄]
      refine forall_congr' (fun i => ?_)
      let k : (b i ⟶ X) ≃ (freeModel (b' i) ⟶ e.functor.obj X) :=
        e.fullyFaithfulFunctor.homEquiv.trans (he i).some.homFromEquiv
      let k' : (b i ⟶ Y) ≃ (freeModel (b' i) ⟶ e.functor.obj Y) :=
        e.fullyFaithfulFunctor.homEquiv.trans (he i).some.homFromEquiv
      have hk (g : b i ⟶ X) : k' (g ≫ f) = k g ≫ e.functor.map f := by
        change (he i).some.inv ≫ e.functor.map (g ≫ f) =
          ((he i).some.inv ≫ e.functor.map g) ≫ e.functor.map f
        rw [e.functor.map_comp, Category.assoc]
      constructor
      · intro H y
        obtain ⟨g, hg⟩ := H (k' y)
        refine ⟨k.symm g, k'.injective ?_⟩
        change k' (k.symm g ≫ f) = k' y
        rw [hk, k.apply_symm_apply]
        exact hg
      · intro H y
        obtain ⟨g, hg⟩ := H (k'.symm y)
        refine ⟨k g, ?_⟩
        change k g ≫ e.functor.map f = y
        rw [← hk]
        exact (congrArg k' hg).trans (k'.apply_symm_apply y)
  · rintro ⟨_, _, h₂, h₃, h₄⟩
    have hA := isFiniteCoproducts_sumCat b
    have := hasFiniteCoproducts hA
    have := isEquivalence_toModels hA h₄ h₃ h₂
    exact ⟨(SumCat b)ᵒᵖ, inferInstance, inferInstance, _, isBase hA,
      (AlgebraicCharacterization.toModels hA).asEquivalence, fun i => ⟨toModelsIso hA i⟩⟩

end

end Buffalo.Topos.Envelope
