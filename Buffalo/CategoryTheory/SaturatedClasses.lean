/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.SubtopoiSites
import Grothendieck.Attr

/-!
# Buffalo, topos theory: subtopoi and saturated classes of arrows

A class `W` of arrows of a topos `E` is called saturated here if it contains the isomorphisms, has
the "two out of three" property, is stable under base change and is local on the target: `f : X ⟶ Y`
is in `W` as soon as its base changes to the members of an epimorphic family `Y_i ⟶ Y` are. We
prove, for the topos `E` of sheaves of sets on a small site, that the subtopoi of `E` correspond
bijectively to the saturated classes: to a subtopos `i` corresponds the class of the arrows
inverted by `i^*`. This is entry ORG14LNb5gE-736 of `docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 0:12:16
* [SGA 4], exposé IV, 9.1
-/

@[expose] public section

universe w v u u₁

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

open LeanPool.ToposTheoreticBridges

noncomputable section

section Def

variable {E : Type u₁} [Category.{v} E]

/-- The family `g` is epimorphic. -/
def IsEpiFamily {ι : Type w} {Y : E} {X : ι → E} (g : ∀ i, X i ⟶ Y) : Prop :=
  ∀ ⦃Z : E⦄ (a b : Y ⟶ Z), (∀ i, g i ≫ a = g i ≫ b) → a = b

/-- A saturated class of arrows: it contains the isomorphisms, has the "two out of three" property,
is stable under base change and is local on the target. -/
structure IsSaturatedClass (W : MorphismProperty E) : Prop where
  iso : MorphismProperty.isomorphisms E ≤ W
  twoOutOfThree : W.HasTwoOutOfThreeProperty
  baseChange : W.IsStableUnderBaseChange
  local_target : ∀ {X Y : E} (f : X ⟶ Y) {ι : Type v} (Y' : ι → E) (g : ∀ i, Y' i ⟶ Y),
    IsEpiFamily g → (∀ i, ∃ (X' : E) (g' : X' ⟶ X) (f' : X' ⟶ Y' i),
      IsPullback g' f' f (g i) ∧ W f') → W f

end Def

variable {C : Type u} [SmallCategory C]

/-! ## Presheaves -/

section Presheaf

/-- A commutative square of presheaves of sets is cartesian if it is so argumentwise. -/
theorem isPullback_presheaf {P X Y Z : Cᵒᵖ ⥤ Type u} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (w : fst ≫ f = snd ≫ g) (h : ∀ c (x : X.obj c) (y : Y.obj c),
      f.app c x = g.app c y → ∃! p : P.obj c, fst.app c p = x ∧ snd.app c p = y) :
    IsPullback fst snd f g := by
  have hc (s : PullbackCone f g) (c : Cᵒᵖ) (z : s.pt.obj c) :
      f.app c (s.fst.app c z) = g.app c (s.snd.app c z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app s.condition c) z
  choose l hl hl' using fun s c z => h c _ _ (hc s c z)
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => { app := fun c => ↾l s c, naturality := fun c c' φ => ?_ }) (fun s => ?_)
    (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · ext z
    refine (hl' s c' _ _ ⟨?_, ?_⟩).symm
    · change fst.app c' (P.map φ (l s c z)) = _
      rw [NatTrans.naturality_apply, (hl s c z).1]
      exact (NatTrans.naturality_apply s.fst φ z).symm
    · change snd.app c' (P.map φ (l s c z)) = _
      rw [NatTrans.naturality_apply, (hl s c z).2]
      exact (NatTrans.naturality_apply s.snd φ z).symm
  · ext c z
    exact (hl s c z).1
  · ext c z
    exact (hl s c z).2
  · ext c z
    exact hl' s c z _ ⟨ConcreteCategory.congr_hom (NatTrans.congr_app h₁ c) z,
      ConcreteCategory.congr_hom (NatTrans.congr_app h₂ c) z⟩

/-- The subpresheaf of `Hom(-, c)` defined by a sieve. -/
def sieveSub {c : C} (S : Sieve c) : Cᵒᵖ ⥤ Type u where
  obj d := {f : d.unop ⟶ c // S f}
  map φ := ↾fun f => ⟨φ.unop ≫ f.val, S.downward_closed f.property _⟩

/-- The inclusion of `sieveSub S`. -/
def sieveSubι {c : C} (S : Sieve c) : sieveSub S ⟶ yoneda.obj c where
  app d := ↾fun f => f.val

/-- A saturated class of arrows of presheaves, with a weaker locality condition. -/
structure IsPresheafSaturated (V : MorphismProperty (Cᵒᵖ ⥤ Type u)) : Prop where
  iso : MorphismProperty.isomorphisms _ ≤ V
  twoOutOfThree : V.HasTwoOutOfThreeProperty
  baseChange : V.IsStableUnderBaseChange
  local_target : ∀ {X Y : Cᵒᵖ ⥤ Type u} (f : X ⟶ Y) {ι : Type u} (Y' : ι → Cᵒᵖ ⥤ Type u)
    (g : ∀ i, Y' i ⟶ Y), (∀ c (y : Y.obj c), ∃ i z, (g i).app c z = y) →
    (∀ i, ∃ (X' : Cᵒᵖ ⥤ Type u) (g' : X' ⟶ X) (f' : X' ⟶ Y' i),
      IsPullback g' f' f (g i) ∧ V f') → V f

variable {V : MorphismProperty (Cᵒᵖ ⥤ Type u)} (hV : IsPresheafSaturated V)

/-- The base change of a monomorphism to a representable presheaf is the inclusion of a sieve. -/
theorem exists_isPullback_sieve {F G : Cᵒᵖ ⥤ Type u} (m : F ⟶ G)
    (hm : ∀ c, Function.Injective (m.app c)) {c : C} (s : G.obj (op c)) :
    ∃ g' : sieveSub (Presheaf.imageSieve m s) ⟶ F,
      IsPullback g' (sieveSubι (Presheaf.imageSieve m s)) m (yonedaEquiv.symm s) := by
  choose t ht using fun (d : Cᵒᵖ) (f : (sieveSub (Presheaf.imageSieve m s)).obj d) => f.property
  refine ⟨{ app := fun d => ↾t d, naturality := fun d d' φ => ?_ }, isPullback_presheaf ?_ ?_⟩
  · ext f
    apply hm
    change m.app d' (t d' _) = m.app d' (F.map φ (t d f))
    rw [NatTrans.naturality_apply, ht, ht]
    exact (ConcreteCategory.congr_hom (G.map_comp f.val.op φ) s)
  · ext d f
    exact ht d f
  · intro d x f h
    have hf : G.map f.op s = m.app d x := h.symm
    refine ⟨⟨f, x, h⟩, ⟨hm _ ((ht d _).trans hf), rfl⟩, ?_⟩
    rintro ⟨f', _⟩ ⟨_, h'⟩
    exact Subtype.ext h'

include hV in
theorem mono_iff {F G : Cᵒᵖ ⥤ Type u} (m : F ⟶ G) (hm : ∀ c, Function.Injective (m.app c)) :
    V m ↔ ∀ (c : C) (s : G.obj (op c)), V (sieveSubι (Presheaf.imageSieve m s)) := by
  constructor
  · intro h c s
    obtain ⟨g', hg⟩ := exists_isPullback_sieve m hm s
    exact hV.baseChange.of_isPullback hg h
  · intro h
    refine hV.local_target m (ι := Σ c : C, G.obj (op c)) (fun i => yoneda.obj i.1)
      (fun i => yonedaEquiv.symm i.2) (fun c y => ⟨⟨c.unop, y⟩, 𝟙 _, ?_⟩) (fun i => ?_)
    · exact ConcreteCategory.congr_hom (G.map_id c) y
    · obtain ⟨g', hg⟩ := exists_isPullback_sieve m hm i.2
      exact ⟨_, g', _, hg, h _ _⟩

theorem imageSieve_sieveSubι {c d : C} (S : Sieve c) (f : d ⟶ c) :
    Presheaf.imageSieve (sieveSubι S) (U := d) f = S.pullback f := by
  ext e g
  constructor
  · rintro ⟨⟨t, ht⟩, rfl⟩
    exact ht
  · intro h
    exact ⟨⟨g ≫ f, h⟩, rfl⟩

/-- The inclusion of two sieves. -/
def sieveSubLE {c : C} {S T : Sieve c} (h : S ≤ T) : sieveSub S ⟶ sieveSub T where
  app d := ↾fun f => ⟨f.val, h _ f.property⟩

/-- The topology defined by a saturated class of arrows of presheaves. -/
def saturatedTopology : GrothendieckTopology C where
  sieves c := {S | V (sieveSubι S)}
  top_mem' c := by
    have : IsIso (sieveSubι (⊤ : Sieve c)) := by
      have h (d : Cᵒᵖ) : IsIso ((sieveSubι (⊤ : Sieve c)).app d) :=
        (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun f => ⟨⟨f, trivial⟩, rfl⟩⟩
      have := h
      exact NatIso.isIso_of_isIso_app _
    exact hV.iso _ this
  pullback_stable' c d S f hS := by
    have := (mono_iff hV (sieveSubι S) (fun _ => Subtype.val_injective)).1 hS d f
    rwa [imageSieve_sieveSubι] at this
  transitive' := by
    intro c S hS R hR
    have := hV.twoOutOfThree
    have hS' : V (sieveSubι S) := hS
    have hp (d) (f : d ⟶ c) : V (sieveSubι (S.pullback f)) := by
      have := (mono_iff hV (sieveSubι S) (fun _ => Subtype.val_injective)).1 hS' d f
      rwa [imageSieve_sieveSubι] at this
    have key {T T' : Sieve c} (h : T ≤ T')
        (hT : ∀ d (f : d ⟶ c), T' f → V (sieveSubι (T.pullback f))) : V (sieveSubLE h) := by
      refine (mono_iff hV _ (fun d x y h' => ?_)).2 ?_
      · exact Subtype.ext (congrArg (fun t : (sieveSub T').obj d => t.val) h')
      rintro d ⟨f, hf⟩
      have : Presheaf.imageSieve (sieveSubLE h) (U := d) ⟨f, hf⟩ = T.pullback f := by
        ext e g
        constructor
        · rintro ⟨⟨t, ht⟩, h'⟩
          have : t = g ≫ f := congrArg Subtype.val h'
          subst this
          exact ht
        · intro h
          exact ⟨⟨g ≫ f, h⟩, rfl⟩
      rw [this]
      exact hT d f hf
    have h₁ : V (sieveSubLE (inf_le_left : S ⊓ R ≤ S)) := key _ (fun d f hf => by
      have : (S ⊓ R).pullback f = R.pullback f := by
        rw [Sieve.pullback_inter, Sieve.pullback_eq_top_of_mem S hf, top_inf_eq]
      rw [this]
      exact hR hf)
    have h₂ : V (sieveSubLE (inf_le_right : S ⊓ R ≤ R)) := key _ (fun d f hf => by
      have : (S ⊓ R).pullback f = S.pullback f := by
        rw [Sieve.pullback_inter, Sieve.pullback_eq_top_of_mem R hf, inf_top_eq]
      rw [this]
      exact hp d f)
    have h₃ : V (sieveSubLE (inf_le_left : S ⊓ R ≤ S) ≫ sieveSubι S) := V.comp_mem _ _ h₁ hS'
    exact V.of_precomp (sieveSubLE inf_le_right) (sieveSubι R) h₂ h₃

/-- A saturated class of arrows of presheaves is the class of the arrows which become isomorphisms
after sheafification, for the topology it defines. -/
theorem saturatedTopology_W {F G : Cᵒᵖ ⥤ Type u} (φ : F ⟶ G) :
    (saturatedTopology hV).W φ ↔ V φ := by
  have := hV.twoOutOfThree
  -- the kernel pair, the diagonal and the image
  let K : Cᵒᵖ ⥤ Type u :=
    { obj := fun c => {p : F.obj c × F.obj c // φ.app c p.1 = φ.app c p.2}
      map := fun f => ↾fun p => ⟨(F.map f p.val.1, F.map f p.val.2), by
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, p.property]⟩ }
  let p₁ : K ⟶ F := { app := fun c => ↾fun p => p.val.1 }
  let p₂ : K ⟶ F := { app := fun c => ↾fun p => p.val.2 }
  let δ : F ⟶ K := { app := fun c => ↾fun x => ⟨(x, x), rfl⟩ }
  let I : Cᵒᵖ ⥤ Type u :=
    { obj := fun c => Set.range (φ.app c)
      map := fun f => ↾fun y => ⟨G.map f y.val, by
        obtain ⟨_, x, rfl⟩ := y
        exact ⟨F.map f x, NatTrans.naturality_apply _ _ _⟩⟩ }
  let e : F ⟶ I :=
    { app := fun c => ↾fun x => ⟨φ.app c x, x, rfl⟩
      naturality := fun c c' f => ConcreteCategory.hom_ext _ _ (fun x =>
        Subtype.ext (NatTrans.naturality_apply φ f x)) }
  let i : I ⟶ G := { app := fun c => ↾fun y => y.val }
  have hei : e ≫ i = φ := rfl
  have hδ : δ ≫ p₁ = 𝟙 F := rfl
  have h₁ : IsPullback p₁ p₂ φ φ := by
    refine isPullback_presheaf ?_ (fun c x y h => ⟨⟨(x, y), h⟩, ⟨rfl, rfl⟩, ?_⟩)
    · ext c p
      exact p.property
    · rintro ⟨⟨x', y'⟩, _⟩ ⟨rfl, rfl⟩
      rfl
  have h₂ : IsPullback p₁ p₂ e e := by
    refine isPullback_presheaf ?_ (fun c x y h => ⟨⟨(x, y), congrArg Subtype.val h⟩,
      ⟨rfl, rfl⟩, ?_⟩)
    · refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ (fun p => ?_))
      exact Subtype.ext p.property
    · rintro ⟨⟨x', y'⟩, _⟩ ⟨rfl, rfl⟩
      rfl
  have he (h : V p₂) : V e := hV.local_target e (ι := PUnit.{u + 1}) (fun _ => F) (fun _ => e)
    (fun c => by
      rintro ⟨_, x, rfl⟩
      exact ⟨⟨⟩, x, rfl⟩) (fun _ => ⟨K, p₁, p₂, h₂, h⟩)
  have hδ' : V δ ↔ V p₂ := by
    have h : V (δ ≫ p₂) := hV.iso _ (inferInstanceAs (IsIso (𝟙 F)))
    exact ⟨fun h' => V.of_precomp _ _ h' h, fun h' => V.of_postcomp _ _ h' h⟩
  have key : V φ ↔ V δ ∧ V i := by
    rw [hδ']
    constructor
    · intro h
      have h' : V p₂ := hV.baseChange.of_isPullback h₁ h
      exact ⟨h', V.of_precomp e i (he h') h⟩
    · rintro ⟨h, h'⟩
      exact V.comp_mem e i (he h) h'
  rw [key, mono_iff hV δ (fun c x y h => congrArg (fun p => p.val.1) h),
    mono_iff hV i (fun c => Subtype.val_injective),
    GrothendieckTopology.W_iff_isLocallyBijective]
  have a₁ (c : C) (x y : F.obj (op c)) (h : φ.app _ x = φ.app _ y) :
        Presheaf.imageSieve δ (U := c) ⟨(x, y), h⟩ =
          Presheaf.equalizerSieve (F := F) (X := op c) x y := by
    ext d f
    constructor
    · rintro ⟨t, ht⟩
      have h₁ : t = F.map f.op x := congrArg (fun p => p.val.1) ht
      have h₂ : t = F.map f.op y := congrArg (fun p => p.val.2) ht
      exact h₁.symm.trans h₂
    · intro h
      exact ⟨F.map f.op x, Subtype.ext (Prod.ext rfl h)⟩
  have a₂ (c : C) (s : G.obj (op c)) : Presheaf.imageSieve i (U := c) s =
      Presheaf.imageSieve φ s := by
    ext d f
    constructor
    · rintro ⟨⟨_, x, rfl⟩, h⟩
      exact ⟨x, h⟩
    · rintro ⟨x, h⟩
      exact ⟨⟨_, x, rfl⟩, h⟩
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨?_, fun c s => ?_⟩
    · rintro c ⟨⟨x, y⟩, hxy⟩
      rw [a₁]
      exact Presheaf.equalizerSieve_mem (saturatedTopology hV) φ (X := op c) x y hxy
    · rw [a₂]
      exact Presheaf.imageSieve_mem (saturatedTopology hV) φ (U := op c) s
  · rintro ⟨h, h'⟩
    refine ⟨⟨fun {c} x y hxy => ?_⟩, ⟨fun {c} s => ?_⟩⟩
    · have := h c.unop ⟨(x, y), hxy⟩
      rwa [a₁] at this
    · have := h' c s
      rwa [a₂] at this

end Presheaf

/-! ## Sheaves -/

section Sheaf

variable {J : GrothendieckTopology C}

/-- An epimorphic family of sheaves is locally surjective. -/
theorem mem_of_isEpiFamily {ι : Type w} {Y : Sheaf J (Type u)} {X : ι → Sheaf J (Type u)}
    {g : ∀ i, X i ⟶ Y} (hg : IsEpiFamily g) {c : Cᵒᵖ} (y : Y.obj.obj c) :
    ∃ T ∈ J c.unop, ∀ ⦃d⦄ (f : d ⟶ c.unop), T f →
      ∃ i z, (g i).hom.app (op d) z = Y.obj.map f.op y := by
  let G : Subfunctor Y.obj :=
    { obj := fun c => {y | ∃ i z, (g i).hom.app c z = y}
      map := fun f => by
        rintro _ ⟨i, z, rfl⟩
        exact ⟨i, (X i).obj.map f z, NatTrans.naturality_apply _ _ _⟩ }
  have hY := (isSheaf_iff_isSheaf_of_type J _).1 Y.property
  let Z : Sheaf J (Type u) := ⟨(G.sheafify J).toFunctor,
    (isSheaf_iff_isSheaf_of_type J _).2 (G.sheafify_isSheaf hY)⟩
  let j : Z ⟶ Y := ObjectProperty.homMk (G.sheafify J).ι
  let l (i) : X i ⟶ Z := ObjectProperty.homMk
    { app := fun c => ↾fun z => ⟨(g i).hom.app c z, G.le_sheafify J c ⟨i, z, rfl⟩⟩
      naturality := fun c c' f => ConcreteCategory.hom_ext _ _ (fun z =>
        Subtype.ext (NatTrans.naturality_apply (g i).hom f z)) }
  have hl (i) : l i ≫ j = g i := rfl
  have : Epi j := ⟨fun a b h => hg a b (fun i => by
    rw [← hl, Category.assoc, Category.assoc, h])⟩
  have : Mono j := ⟨fun a b h => ObjectProperty.hom_ext _ (by
    have : Mono (G.sheafify J).ι := inferInstance
    exact (cancel_mono (G.sheafify J).ι).1 (congrArg (fun t => t.hom) h))⟩
  have : IsIso j := isIso_of_mono_of_epi j
  have : IsIso (j.hom.app c) :=
    inferInstanceAs (IsIso ((sheafToPresheaf J (Type u) ⋙ (evaluation _ _).obj c).map j))
  obtain ⟨⟨_, hy⟩, rfl⟩ := ((isIso_iff_bijective _).1 this).2 y
  exact ⟨_, hy, fun d f hf => hf⟩

/-- For a topology `J'` finer than `J`, the arrows orthogonal to the `J'`-sheaves are those which
become isomorphisms after `J'`-sheafification. -/
theorem isLocal_iff_W {S : Subtopos (Sheaf J (Type u))} {J' : GrothendieckTopology C} (hJ : J ≤ J')
    (hS : ∀ F, S.prop F ↔ Presheaf.IsSheaf J' F.obj) {X Y : Sheaf J (Type u)} (m : X ⟶ Y) :
    S.prop.isLocal m ↔ J'.W m.hom := by
  have key (Z : Sheaf J (Type u)) : Function.Bijective (fun g : Y ⟶ Z => m ≫ g) ↔
      Function.Bijective (fun g : Y.obj ⟶ Z.obj => m.hom ≫ g) := by
    rw [← isOrthogonal_iff_bijective, ← isOrthogonal_iff_bijective]
    exact (isOrthogonal_map_iff (fullyFaithfulSheafToPresheaf J (Type u)) m Z).symm
  exact ⟨fun h Z hZ => (key ⟨Z, hZ.of_le hJ⟩).1 (h _ ((hS _).2 hZ)),
    fun h Z hZ => (key Z).2 (h _ ((hS Z).1 hZ))⟩

theorem exists_topology_of_subtopos (S : Subtopos (Sheaf J (Type u))) :
    ∃ J', J ≤ J' ∧ ∀ F, S.prop F ↔ Presheaf.IsSheaf J' F.obj := by
  refine ⟨(OrderDual.ofDual ((subtoposOrderIso J).symm S)).val,
    (OrderDual.ofDual ((subtoposOrderIso J).symm S)).property, fun F => ?_⟩
  have h := subtoposOrderIso_apply_prop_iff ((subtoposOrderIso J).symm S) F
  rwa [OrderIso.apply_symm_apply] at h

/-- The class of the arrows inverted by `i^*`, for a subtopos `i`, is saturated. -/
theorem isSaturatedClass_isLocal (S : Subtopos (Sheaf J (Type u))) :
    IsSaturatedClass S.prop.isLocal := by
  obtain ⟨J', hJ, hS⟩ := exists_topology_of_subtopos S
  refine ⟨fun X Y f hf => ?_, inferInstance, ⟨fun {X Y Y' Z f g f' g'} sq hg => ?_⟩, ?_⟩
  · have : IsIso f := hf
    exact ObjectProperty.isLocal_of_isIso _ f
  · rw [isLocal_iff_W hJ hS, J'.W_iff] at hg ⊢
    have : IsIso ((sheafToPresheaf J (Type u) ⋙ presheafToSheaf J' (Type u)).map g) := hg
    exact (sq.map (sheafToPresheaf J (Type u) ⋙ presheafToSheaf J' (Type u))).isIso_snd_of_isIso
  · intro X Y f ι Y' g hg h
    rw [isLocal_iff_W hJ hS, J'.W_iff_isLocallyBijective]
    choose X' g' f' sq hf' using h
    have hf'' (i) := (J'.W_iff_isLocallyBijective _).1 ((isLocal_iff_W hJ hS _).1 (hf' i))
    -- the elements of the fibre products
    have hex (i) (c : Cᵒᵖ) (x : X.obj.obj c) (y : (Y' i).obj.obj c)
        (hxy : f.hom.app c x = (g i).hom.app c y) :
        ∃ z, (g' i).hom.app c z = x ∧ (f' i).hom.app c z = y := by
      have sq' := (sq i).map (sheafToPresheaf J (Type u) ⋙ (evaluation _ _).obj c)
      exact Types.exists_of_isPullback sq' x y hxy
    constructor
    · refine ⟨fun {c} x y hxy => ?_⟩
      obtain ⟨T, hT, hT'⟩ := mem_of_isEpiFamily hg (f.hom.app c x)
      refine J'.transitive (hJ _ hT) _ (fun d φ hφ => ?_)
      obtain ⟨i, z, hz⟩ := hT' φ hφ
      obtain ⟨a, ha, ha'⟩ := hex i (op d) (X.obj.map φ.op x) z (by
        rw [hz, NatTrans.naturality_apply])
      obtain ⟨b, hb, hb'⟩ := hex i (op d) (X.obj.map φ.op y) z (by
        rw [hz, NatTrans.naturality_apply, hxy])
      have := (hf'' i).1
      refine J'.superset_covering ?_ (Presheaf.equalizerSieve_mem J' (f' i).hom (X := op d) a b
        (ha'.trans hb'.symm))
      intro e ψ hψ
      have hψ : (X' i).obj.map ψ.op a = (X' i).obj.map ψ.op b := hψ
      have := congrArg ((g' i).hom.app (op e)) hψ
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, ha, hb] at this
      change X.obj.map (ψ ≫ φ).op x = X.obj.map (ψ ≫ φ).op y
      rw [op_comp, X.obj.map_comp]
      exact this
    · refine ⟨fun {c} s => ?_⟩
      obtain ⟨T, hT, hT'⟩ := mem_of_isEpiFamily hg s
      refine J'.transitive (hJ _ hT) _ (fun d φ hφ => ?_)
      obtain ⟨i, z, hz⟩ := hT' φ hφ
      have := (hf'' i).2
      refine J'.superset_covering ?_ (Presheaf.imageSieve_mem J' (f' i).hom (U := op d) z)
      rintro e ψ ⟨a, ha⟩
      refine ⟨(g' i).hom.app _ a, ?_⟩
      have h₁ : f.hom.app (op e) ((g' i).hom.app _ a) = (g i).hom.app _ ((f' i).hom.app _ a) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (congrArg (fun t => t.hom) (sq i).w) (op e)) a
      rw [h₁, ha, NatTrans.naturality_apply, hz]
      exact (ConcreteCategory.congr_hom (Y.obj.map_comp φ.op ψ.op) s).symm

/-- The inverse image by the sheafification functor of a saturated class. -/
theorem isPresheafSaturated {W : MorphismProperty (Sheaf J (Type u))} (hW : IsSaturatedClass W) :
    IsPresheafSaturated (W.inverseImage (presheafToSheaf J (Type u))) where
  iso X Y f hf := by
    have : IsIso f := hf
    exact hW.iso _ (inferInstanceAs (IsIso ((presheafToSheaf J (Type u)).map f)))
  twoOutOfThree := by
    have := hW.twoOutOfThree
    infer_instance
  baseChange := by
    have := hW.baseChange
    exact ⟨fun sq hg => W.of_isPullback (sq.map (presheafToSheaf J (Type u))) hg⟩
  local_target {X Y} f ι Y' g hg h := by
    refine hW.local_target _ (fun i => (presheafToSheaf J (Type u)).obj (Y' i))
      (fun i => (presheafToSheaf J (Type u)).map (g i)) (fun Z a b hab => ?_) (fun i => ?_)
    · let adj := sheafificationAdjunction J (Type u)
      apply (adj.homEquiv _ _).injective
      ext c y
      obtain ⟨i, z, rfl⟩ := hg c y
      have := congrArg (adj.homEquiv _ _) (hab i)
      rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_left] at this
      exact ConcreteCategory.congr_hom (NatTrans.congr_app this c) z
    · obtain ⟨X', g', f', sq, hf'⟩ := h i
      exact ⟨_, _, _, sq.map (presheafToSheaf J (Type u)), hf'⟩

/-- Every saturated class is the class of the arrows inverted by a subtopos. -/
theorem exists_subtopos_of_isSaturatedClass {W : MorphismProperty (Sheaf J (Type u))}
    (hW : IsSaturatedClass W) : ∃ S : Subtopos (Sheaf J (Type u)), S.prop.isLocal = W := by
  let a := presheafToSheaf J (Type u)
  have hV := isPresheafSaturated hW
  let J' := saturatedTopology hV
  have hJ' {F G : Cᵒᵖ ⥤ Type u} (φ : F ⟶ G) : J'.W φ ↔ W (a.map φ) := saturatedTopology_W hV φ
  have := hW.twoOutOfThree
  have : W.RespectsIso := MorphismProperty.respectsIso_of_isStableUnderComposition hW.iso
  have hJ : J ≤ J' := by
    intro c T hT
    refine hW.iso _ ((J.W_iff _).1 ?_)
    rw [J.W_iff_isLocallyBijective]
    refine ⟨Presheaf.isLocallyInjective_of_injective J _ (fun _ => Subtype.val_injective),
      ⟨fun {d} (f : d ⟶ c) => ?_⟩⟩
    have := imageSieve_sieveSubι T f
    exact this ▸ J.pullback_stable f hT
  refine ⟨subtoposOfLE hJ, ?_⟩
  ext X Y m
  rw [isLocal_iff_W hJ (subtoposOfLE_prop_iff hJ), hJ']
  exact MorphismProperty.arrow_mk_iso_iff W
    (Arrow.isoMk (asIso ((sheafificationAdjunction J (Type u)).counit.app X))
      (asIso ((sheafificationAdjunction J (Type u)).counit.app Y))
      ((sheafificationAdjunction J (Type u)).counit.naturality m).symm)

/-- A subtopos is determined by the arrows which it inverts. -/
theorem subtopos_le_of_isLocal_le {E : Type u₁} [Category.{v} E] {S T : Subtopos E}
    (h : T.prop.isLocal ≤ S.prop.isLocal) : S ≤ T := by
  intro X hX
  obtain ⟨L, ⟨adj⟩, _⟩ := T.exists_leftAdjoint
  have hη : T.prop.isLocal (adj.unit.app X) := fun Z hZ =>
    ObjectProperty.isLocal_adj_unit_app adj X Z ⟨⟨Z, hZ⟩, rfl⟩
  obtain ⟨r, hr⟩ := (h _ hη X hX).2 (𝟙 X)
  have hr' : r ≫ adj.unit.app X = 𝟙 _ := by
    refine (hη _ (L.obj X).property).1 ?_
    change adj.unit.app X ≫ r ≫ adj.unit.app X = adj.unit.app X ≫ 𝟙 _
    rw [← Category.assoc]
    refine (congrArg (fun t => t ≫ adj.unit.app X) hr).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have := T.isClosedUnderIsomorphisms
  exact T.prop.prop_of_iso (⟨r, adj.unit.app X, hr', hr⟩ : T.prop.ι.obj (L.obj X) ≅ X)
    (L.obj X).property

variable (J) in
/-- ORG14LNb5gE-736 (0:12:16) [prop] The subtopoi of `𝓔 = Sh(C, J)` correspond bijectively to the
saturated classes of arrows of `𝓔`: to `S ⊂ 𝓔` corresponds the class of the arrows `m` such that
`Hom(m, X)` is bijective for every `X` in `S`, that is, of the arrows inverted by the left adjoint
of the inclusion (`subtopos_isLocal_iff`). A larger class corresponds to a smaller subtopos. -/
@[buffalo "ORG14LNb5gE-736"]
def subtoposSaturatedOrderIso : (Subtopos (Sheaf J (Type u)))ᵒᵈ ≃o
    {W : MorphismProperty (Sheaf J (Type u)) // IsSaturatedClass W} :=
  have key (S T : Subtopos (Sheaf J (Type u))) : T.prop.isLocal ≤ S.prop.isLocal ↔ S ≤ T :=
    ⟨subtopos_le_of_isLocal_le, fun h _ _ _ hm X hX => hm X (h X hX)⟩
  { toEquiv := Equiv.ofBijective
      (fun S => ⟨(OrderDual.ofDual S).prop.isLocal, isSaturatedClass_isLocal _⟩)
      ⟨fun S T h => OrderDual.ofDual.injective
          (le_antisymm ((key _ _).1 (congrArg Subtype.val h).ge)
            ((key _ _).1 (congrArg Subtype.val h).le)),
        fun W => by
          obtain ⟨S, hS⟩ := exists_subtopos_of_isSaturatedClass W.property
          exact ⟨OrderDual.toDual S, Subtype.ext hS⟩⟩
    map_rel_iff' := fun {S T} => key _ _ }

/-- The class of arrows attached to a subtopos is the class of the arrows inverted by the inverse
image functor; it is stable under finite limits. -/
theorem subtopos_isLocal_iff {E : Type u₁} [Category.{v} E] (S : Subtopos E)
    {L : E ⥤ S.prop.FullSubcategory} (adj : L ⊣ S.prop.ι) {X Y : E} (m : X ⟶ Y) :
    S.prop.isLocal m ↔ IsIso (L.map m) := by
  rw [← ObjectProperty.isLocal_iff_isIso_map adj m]
  constructor
  · rintro h _ ⟨Z, rfl⟩
    exact h _ Z.property
  · exact fun h Z hZ => h Z ⟨⟨Z, hZ⟩, rfl⟩

/-- A saturated class of arrows of `Sh(C, J)` is stable under finite limits. -/
theorem IsSaturatedClass.isStableUnderLimitsOfShape {W : MorphismProperty (Sheaf J (Type u))}
    (hW : IsSaturatedClass W) (K : Type) [SmallCategory K] [FinCategory K] :
    W.IsStableUnderLimitsOfShape K := by
  obtain ⟨S, rfl⟩ := exists_subtopos_of_isSaturatedClass hW
  obtain ⟨L, ⟨adj⟩, _⟩ := S.exists_leftAdjoint
  refine ⟨fun X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ => (subtopos_isLocal_iff S adj _).2 ?_⟩
  have hj (j : K) : IsIso ((whiskerRight f L).app j) := (subtopos_isLocal_iff S adj _).1 (hf j)
  have : IsIso (whiskerRight f L) := NatIso.isIso_of_isIso_app _
  let e := IsLimit.conePointsIsoOfNatIso (isLimitOfPreserves L h₁) (isLimitOfPreserves L h₂)
    (asIso (whiskerRight f L))
  have he : L.map φ = e.hom := (isLimitOfPreserves L h₂).hom_ext (fun j => by
    refine Eq.trans ?_ (IsLimit.conePointsIsoOfNatIso_hom_comp (isLimitOfPreserves L h₁)
      (isLimitOfPreserves L h₂) (asIso (whiskerRight f L)) j).symm
    change L.map _ ≫ L.map _ = L.map _ ≫ L.map _
    rw [← L.map_comp, hφ, L.map_comp])
  rw [he]
  infer_instance

end Sheaf

end

end Buffalo.Topos.Envelope
