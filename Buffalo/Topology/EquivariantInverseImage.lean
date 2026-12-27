/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.FibreFunctors
import Grothendieck.Attr

/-!
# Buffalo, topos theory: functoriality of `Top(X, G)` in `(X, G)`

## Main results

* `EquivMap`: the equivariant maps `(X, G) → (X', G')`, and `invFunctor`, the inverse image
  `Y' ↦ Y' ×_{X'} X`;
* `invMor`: the inverse image commutes with colimits and finite limits, and is the inverse image of
  a morphism of topoi `Top(X, G) → Top(X', G')`;
* `forgetMor`: the morphism `Top(X) → Top(X, G)`, and `retraction_iff`: it has a retraction if and
  only if `G` acts trivially (`X` a T₀ space);
* `EquivMap.IsFreeQuotient`, `invFunctor_isEquivalence`: if `(X', G')` is the quotient of `(X, G)`
  by a normal subgroup acting freely and properly discontinuously, the inverse image is an
  equivalence `Top(X', G') ≃ Top(X, G)`;
* `quotientEquivariant`, `quotientEquiv`: the cases of `(X/N, G/N)` and of `X/G`;
* `selfEquiv`: `Top(G, G) ≃ Set`.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 0:40:25, 0:43:35, 0:45:41,
  0:52:16
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite TypeCat

namespace Buffalo.Topos.Equivariant

open Buffalo.Topos.Part01 Buffalo.Topos.Part02 Buffalo.Topos.Part03 Buffalo.Topos.Etale

noncomputable section

variable {X : Type u} [TopologicalSpace X] {G : Type u} [Group G] [MulAction G X]
  {X' : Type u} [TopologicalSpace X'] {G' : Type u} [Group G'] [MulAction G' X']

/-! ## Base change of étale spaces -/

section Base

variable {Y Y' : TopCat.{u}} (f : Y ⟶ Y')

instance pullFunctor_preservesColimits : PreservesColimitsOfSize.{u, u} (pullFunctor f) := by
  have h1 : PreservesColimitsOfSize.{u, u} (TopCat.Sheaf.pullback (Type u) f) :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction _ _).leftAdjoint_preservesColimits
  have h2 : PreservesColimitsOfSize.{u, u} (secFunctor Y') :=
    (etaleEquivSheaf Y').toAdjunction.leftAdjoint_preservesColimits
  have h3 : PreservesColimitsOfSize.{u, u} (pullFunctor f ⋙ secFunctor Y) :=
    preservesColimits_of_natIso (pullbackNatIso f)
  exact preservesColimits_of_reflects_of_preserves (pullFunctor f) (secFunctor Y)

instance pullFunctor_preservesFiniteLimits : PreservesFiniteLimits (pullFunctor f) := by
  have h1 := pullback_preservesFiniteLimits f
  have h2 : PreservesFiniteLimits (secFunctor Y') :=
    ⟨fun _ _ _ => (etaleEquivSheaf Y').symm.toAdjunction.rightAdjoint_preservesLimits
      |>.preservesLimitsOfShape⟩
  have h3 : PreservesFiniteLimits (secFunctor Y' ⋙ TopCat.Sheaf.pullback (Type u) f) :=
    comp_preservesFiniteLimits _ _
  refine ⟨fun J _ _ => ?_⟩
  have h4 : PreservesLimitsOfShape J (pullFunctor f ⋙ secFunctor Y) :=
    preservesLimitsOfShape_of_natIso (pullbackNatIso f)
  exact preservesLimitsOfShape_of_reflects_of_preserves (pullFunctor f) (secFunctor Y)

end Base

/-! ## The special adjoint functor theorem for `Top(X, G)` -/

section Adjoint

variable [ContinuousConstSMul G X]

/-- An epimorphism of `Top(X, G)` is surjective. -/
lemma surjective_of_epi {A B : EquivEtale X G} (f : A ⟶ B) [Epi f] :
    Function.Surjective (fn f) := fun b => by
  obtain ⟨⟨_⟩, _⟩ := (fibre_exact_conservative (G := G)).1 (B.p b)
  have := preservesColimitsOfSize_shrink.{0, u, 0, u} (fibre G (B.p b))
  obtain ⟨a, ha⟩ := (epi_iff_surjective ((fibre G (B.p b)).map f)).1 inferInstance ⟨b, rfl⟩
  exact ⟨a.val, congrArg Subtype.val ha⟩

/-- A morphism which is constant on the fibres of an epimorphism factors through it. -/
lemma exists_factor_epi {A B D : EquivEtale X G} (f : A ⟶ B) [Epi f] (g : A ⟶ D)
    (h : ∀ a a', fn f a = fn f a' → fn g a = fn g a') : ∃ d : B ⟶ D, f ≫ d = g := by
  have hs := surjective_of_epi f
  let d : B.E → D.E := fun b => fn g (hs b).choose
  have hd : ∀ a, d (fn f a) = fn g a := fun a => h _ _ (hs (fn f a)).choose_spec
  have hq : IsQuotientMap (fn f) :=
    (isLocalHomeomorph_fn f).isOpenMap.isQuotientMap (continuous_fn f) hs
  refine ⟨homMk d (hq.continuous_iff.2 ?_) (fun b => ?_) (fun s b => ?_), hom_ext hd⟩
  · exact (continuous_fn g).congr fun a => (hd a).symm
  · obtain ⟨a, rfl⟩ := hs b
    rw [hd, p_fn, p_fn]
  · obtain ⟨a, rfl⟩ := hs b
    rw [← fn_smul, hd, hd, fn_smul]

/-- The quotients of an object of `Top(X, G)` form a small set. -/
instance wellPowered_op : WellPowered.{u} (EquivEtale X G)ᵒᵖ where
  subobject_small A := by
    let r : Subobject A → Set (A.unop.E × A.unop.E) := fun Q =>
      {z | fn Q.arrow.unop z.1 = fn Q.arrow.unop z.2}
    refine small_of_injective (f := r) fun Q Q' h => ?_
    have key : ∀ Q Q' : Subobject A, r Q = r Q' → Q' ≤ Q := by
      intro Q Q' h
      obtain ⟨d, hd⟩ := exists_factor_epi Q.arrow.unop Q'.arrow.unop fun a b hab => by
        have : (a, b) ∈ r Q := hab
        rw [h] at this
        exact this
      exact Subobject.le_of_comm d.op (Quiver.Hom.unop_inj hd)
    exact le_antisymm (key _ _ h.symm) (key _ _ h)

/-- The objects `G × U`, `U` open in `X`, generate `Top(X, G)`. -/
lemma freeOpen_isSeparating : (ObjectProperty.ofObj (freeOpen (X := X) G)).IsSeparating := by
  intro A B f g h
  refine hom_ext fun a => ?_
  obtain ⟨U, hU, s, hs, hp, ha⟩ := exists_section A a
  have h1 := congrArg (fun k => fn k (fmk 1 ⟨_, hU⟩)) (h _ ⟨U⟩ (freeSec A s hs hp))
  have h2 : fn (freeSec A s hs hp) (fmk 1 ⟨_, hU⟩) = a := (one_smul G _).trans ha
  change fn f (fn (freeSec A s hs hp) _) = fn g (fn (freeSec A s hs hp) _) at h1
  rwa [h2] at h1

/-- A functor out of `Top(X, G)` commuting with small colimits has a right adjoint. -/
theorem isLeftAdjoint_of_preservesColimits {D : Type*} [Category.{u} D]
    (F : EquivEtale X G ⥤ D) [PreservesColimitsOfSize.{u, u} F] : F.IsLeftAdjoint :=
  isLeftAdjoint_of_preservesColimits_of_isSeparating freeOpen_isSeparating F

/-- The morphism of topoi `E → Top(X, G)` defined by a functor `Top(X, G) → E` commuting with small
colimits and finite limits. -/
def morOfExact {D : Type*} [Category.{u} D] (F : EquivEtale X G ⥤ D)
    [PreservesColimitsOfSize.{u, u} F] [PreservesFiniteLimits F] : TopMor D (EquivEtale X G) :=
  have := isLeftAdjoint_of_preservesColimits F
  { inv := F
    dir := F.rightAdjoint
    adj := Adjunction.ofIsLeftAdjoint F
    lex := inferInstance }

end Adjoint

/-! ## The inverse image -/

/-- An equivariant map `(X, G) → (X', G')`: a continuous map and a homomorphism of groups,
compatible with the actions. -/
structure EquivMap (X : Type u) [TopologicalSpace X] (G : Type u) [Group G] [MulAction G X]
    (X' : Type u) [TopologicalSpace X'] (G' : Type u) [Group G'] [MulAction G' X'] where
  /-- The continuous map. -/
  toFun : X → X'
  /-- The homomorphism of groups. -/
  hom : G →* G'
  continuous_toFun : Continuous toFun
  map_smul : ∀ (g : G) (x : X), toFun (g • x) = hom g • toFun x

variable (m : EquivMap X G X' G')

/-- The fibre product `X ×_{X'} Y'`. -/
abbrev InvTot (A : EquivEtale X' G') : Type u := {q : X × A.E // m.toFun q.1 = A.p q.2}

/-- The action `g (x, y) = (g x, φ(g) y)` of `G` on `X ×_{X'} Y'`. -/
instance (A : EquivEtale X' G') : MulAction G (InvTot m A) where
  smul g q := ⟨(g • q.val.1, m.hom g • q.val.2), by
    rw [m.map_smul, A.equivariant, q.property]⟩
  one_smul q := Subtype.ext (Prod.ext (one_smul _ _) (by
    change m.hom 1 • q.val.2 = _
    rw [map_one, one_smul]))
  mul_smul g h q := Subtype.ext (Prod.ext (mul_smul _ _ _) (by
    change m.hom (g * h) • q.val.2 = m.hom g • m.hom h • q.val.2
    rw [map_mul, mul_smul]))

/-- The action of `G` on `X ×_{X'} Y'` is the only one for which the two projections are
equivariant. -/
lemma invTot_action_unique (A : EquivEtale X' G') (act : G → InvTot m A → InvTot m A)
    (h₁ : ∀ g q, (act g q).val.1 = g • q.val.1) (h₂ : ∀ g q, (act g q).val.2 = m.hom g • q.val.2) :
    act = fun g q => g • q :=
  funext fun g => funext fun q => Subtype.ext (Prod.ext (h₁ g q) (h₂ g q))

variable [ContinuousConstSMul G X]

/-- The inverse image `X ×_{X'} Y'` of an equivariant étale space. -/
def invObj (A : EquivEtale X' G') : EquivEtale X G where
  E := InvTot m A
  p q := q.val.1
  etale := isLocalHomeomorph_pullback m.toFun m.continuous_toFun A.p A.etale
  cont g := (((continuous_const_smul g).comp (continuous_fst.comp continuous_subtypeVal)).prodMk
    ((A.cont (m.hom g)).comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _
  equivariant _ _ := rfl

/-- The inverse image functor `Top(X', G') → Top(X, G)`. -/
def invFunctor : EquivEtale X' G' ⥤ EquivEtale X G where
  obj := invObj m
  map {A B} f := homMk (A := invObj m A) (B := invObj m B)
    (fun q : InvTot m A => (⟨(q.val.1, fn f q.val.2), q.property.trans (p_fn f _).symm⟩ :
      InvTot m B))
    (((continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_fn f).comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _)
    (fun _ => rfl) fun g q => Subtype.ext (Prod.ext rfl (fn_smul f (m.hom g) q.val.2))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inverse image is, on the underlying étale spaces, the base change along `X → X'`. -/
def invFunctorForgetIso : invFunctor m ⋙ forgetAct X G ≅
    forgetAct X' G' ⋙ pullFunctor (TopCat.ofHom ⟨m.toFun, m.continuous_toFun⟩) := Iso.refl _

/-- PqCQM3Pcl6Q-2425 (0:40:25) [prop], exactness: the inverse image functor
`Top(X', G') → Top(X, G)` commutes with small colimits. -/
instance invFunctor_preservesColimits [ContinuousConstSMul G' X'] :
    PreservesColimitsOfSize.{u, u} (invFunctor m) := by
  have : PreservesColimitsOfSize.{u, u} (invFunctor m ⋙ forgetAct X G) :=
    preservesColimits_of_natIso (invFunctorForgetIso m).symm
  have : ReflectsColimitsOfSize.{u, u} (forgetAct X G) := reflectsColimits_of_reflectsIsomorphisms
  exact preservesColimits_of_reflects_of_preserves (invFunctor m) (forgetAct X G)

/-- PqCQM3Pcl6Q-2425 (0:40:25) [prop], exactness: the inverse image functor
`Top(X', G') → Top(X, G)` commutes with finite limits. -/
instance invFunctor_preservesFiniteLimits [ContinuousConstSMul G' X'] :
    PreservesFiniteLimits (invFunctor m) := by
  refine ⟨fun J _ _ => ?_⟩
  have h0 : PreservesFiniteLimits (forgetAct X' G') :=
    ⟨fun _ _ _ => (freeAdj X' G').rightAdjoint_preservesLimits.preservesLimitsOfShape⟩
  have h1 : PreservesFiniteLimits
      (forgetAct X' G' ⋙ pullFunctor (TopCat.ofHom ⟨m.toFun, m.continuous_toFun⟩)) :=
    comp_preservesFiniteLimits _ _
  have h2 : PreservesLimitsOfShape J (invFunctor m ⋙ forgetAct X G) :=
    preservesLimitsOfShape_of_natIso (invFunctorForgetIso m).symm
  have h3 : HasLimitsOfShape J (EquivEtale X G) := inferInstance
  have h4 : PreservesLimitsOfShape J (forgetAct X G) :=
    (freeAdj X G).rightAdjoint_preservesLimits.preservesLimitsOfShape
  have h5 : ReflectsLimitsOfShape J (forgetAct X G) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  exact preservesLimitsOfShape_of_reflects_of_preserves (invFunctor m) (forgetAct X G)

/-- PqCQM3Pcl6Q-2425 (0:40:25) [prop] An equivariant map `(X, G) → (X', G')` defines a morphism of
topoi `Top(X, G) → Top(X', G')`, whose inverse image sends `Y' → X'` to `Y' ×_{X'} X` with its
unique compatible action of `G` (`invTot_action_unique`), and commutes with colimits and finite
limits. -/
@[buffalo "PqCQM3Pcl6Q-2425"]
def invMor [ContinuousConstSMul G' X'] : TopMor (EquivEtale X G) (EquivEtale X' G') :=
  morOfExact (invFunctor m)

/-! ## The morphism `Top(X) → Top(X, G)` -/

section Forget

variable (X G) in
/-- PqCQM3Pcl6Q-2741 (0:45:41) [prop] The morphism of topoi `Top(X) → Top(X, G)` whose inverse image
forgets the action of `G`. -/
@[buffalo "PqCQM3Pcl6Q-2741"]
def forgetMor : TopMor (Et (TopCat.of X)) (EquivEtale X G) :=
  have : PreservesFiniteLimits (forgetAct X G) :=
    ⟨fun _ _ _ => (freeAdj X G).rightAdjoint_preservesLimits.preservesLimitsOfShape⟩
  morOfExact (forgetAct X G)

omit [ContinuousConstSMul G X] in
/-- An étale space with the trivial action of `G`, if `G` acts trivially on `X`. -/
def trivObj (h : ∀ (g : G) (x : X), g • x = x) (E : Et (TopCat.of X)) : EquivEtale X G :=
  { E := E.Tot
    act := { smul := fun _ e => e, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    p := E.proj
    etale := E.isLocalHomeomorph
    cont := fun _ => continuous_id
    equivariant := fun g e => (h g (E.proj e)).symm }

omit [ContinuousConstSMul G X] in
/-- The functor `Top(X) → Top(X, G)` giving the trivial action, if `G` acts trivially on `X`. -/
def trivFunctor (h : ∀ (g : G) (x : X), g • x = x) : Et (TopCat.of X) ⥤ EquivEtale X G where
  obj := trivObj h
  map {E E'} f := homMk (A := trivObj h E) (B := trivObj h E') (Et.fn f) (Et.continuous_fn f)
    (Et.proj_fn f) fun _ _ => rfl
  map_id _ := rfl
  map_comp _ _ := rfl

omit [ContinuousConstSMul G X] in
/-- PqCQM3Pcl6Q-2741 (0:45:41) [prop] For `X` a T₀ space, there is a functor `Top(X) → Top(X, G)`
which is a section of the functor forgetting the action (for instance the inverse image of a
morphism of topoi `Top(X, G) → Top(X)` which is a retraction of `forgetMor`) if and only if `G`
acts trivially on `X`. -/
@[buffalo "PqCQM3Pcl6Q-2741"]
theorem retraction_iff [T0Space X] :
    (∃ F : Et (TopCat.of X) ⥤ EquivEtale X G, Nonempty (F ⋙ forgetAct X G ≅ 𝟭 _)) ↔
      ∀ (g : G) (x : X), g • x = x := by
  constructor
  · rintro ⟨F, ⟨α⟩⟩ g x
    have e : fibreEt (X := TopCat.of X) x ≅ fibreEt (X := TopCat.of X) (g • x : X) :=
      (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight α.symm _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (transport G g rfl) ≪≫
        (Functor.associator F (forgetAct X G) (fibreEt (X := TopCat.of X) (g • x : X))).symm ≪≫
        Functor.isoWhiskerRight α _ ≪≫ Functor.leftUnitor _
    refine (Inseparable.eq (inseparable_iff_forall_isOpen.2 fun U hU => ?_)).symm
    constructor
    · intro hx
      let u : (fibreEt (X := TopCat.of X) x).obj (openEt ⟨U, hU⟩) := ⟨⟨x, hx⟩, rfl⟩
      let v := e.hom.app _ u
      have hv : v.val.val = g • x := v.property
      exact hv ▸ v.val.property
    · intro hx
      let u : (fibreEt (X := TopCat.of X) (g • x : X)).obj (openEt ⟨U, hU⟩) := ⟨⟨g • x, hx⟩, rfl⟩
      let v := e.inv.app _ u
      have hv : v.val.val = x := v.property
      exact hv ▸ v.val.property
  · intro h
    exact ⟨trivFunctor h, ⟨Iso.refl _⟩⟩

section Trivial

variable [Subsingleton G]

omit [ContinuousConstSMul G X] in
lemma smul_eq_self {T : Type*} [MulAction G T] (g : G) (t : T) : g • t = t := by
  rw [Subsingleton.elim g 1, one_smul]

instance : (forgetAct X G).Full where
  map_surjective {_ B} k := ⟨homMk (Et.fn k) (Et.continuous_fn k) (Et.proj_fn k) fun g e =>
    (congrArg (Et.fn k) (smul_eq_self g e)).trans (smul_eq_self (T := B.E) g _).symm, rfl⟩

instance : (forgetAct X G).EssSurj where
  mem_essImage E := ⟨trivObj smul_eq_self E, ⟨Iso.refl _⟩⟩

instance : (forgetAct X G).IsEquivalence where

variable (X G) in
/-- PqCQM3Pcl6Q-2741 (0:45:41) [prop] For `G` trivial, `Top(X, G) = Top(X)`. -/
@[buffalo "PqCQM3Pcl6Q-2741"]
def trivialGroupEquiv : EquivEtale X G ≌ Et (TopCat.of X) := (forgetAct X G).asEquivalence

end Trivial

end Forget

/-! ## Quotients by a normal subgroup acting freely and properly discontinuously -/

/-- `(X', G')` is the quotient of `(X, G)` by a normal subgroup `N` (the kernel of `G → G'`) acting
freely and properly discontinuously: `G → G'` is surjective, `X → X'` is open and surjective, its
fibres are the orbits of `N`, and each point of `X` has an open neighbourhood `U` such that
`n U ∩ U` is empty for `n ≠ 1` in `N`. -/
structure EquivMap.IsFreeQuotient : Prop where
  hom_surjective : Function.Surjective m.hom
  surjective : Function.Surjective m.toFun
  isOpenMap : IsOpenMap m.toFun
  exists_smul : ∀ x y, m.toFun x = m.toFun y → ∃ n ∈ m.hom.ker, n • x = y
  free : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ n ∈ m.hom.ker, ∀ u ∈ U, n • u ∈ U → n = 1

namespace EquivMap.IsFreeQuotient

variable {m}

omit [ContinuousConstSMul G X] in
lemma isLocalHomeomorph (h : m.IsFreeQuotient) : IsLocalHomeomorph m.toFun := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ?_
  obtain ⟨U, hU, hx, hf⟩ := h.free x
  refine ⟨U, hU.mem_nhds hx, .of_continuous_injective_isOpenMap
    (m.continuous_toFun.comp continuous_subtypeVal) (fun u v huv => ?_)
    (h.isOpenMap.comp hU.isOpenMap_subtypeVal)⟩
  obtain ⟨n, hn, hnu⟩ := h.exists_smul u.val v.val huv
  have h1 := hf n hn u.val u.property (hnu ▸ v.property)
  exact Subtype.ext (by rw [← hnu, h1, one_smul])

omit [ContinuousConstSMul G X] in
lemma smul_eq (h : m.IsFreeQuotient) {n : G} (hn : n ∈ m.hom.ker) {x : X} (hx : n • x = x) :
    n = 1 := by
  obtain ⟨U, -, hxU, hf⟩ := h.free x
  exact hf n hn x hxU (hx.symm ▸ hxU)

omit [ContinuousConstSMul G X] in
/-- The projection `X ×_{X'} Y' → Y'` is open and surjective. -/
lemma isQuotientMap_snd (h : m.IsFreeQuotient) (A : EquivEtale X' G') :
    IsQuotientMap fun q : InvTot m A => q.val.2 := by
  have h1 : IsOpenMap fun q : InvTot m A => q.val.2 := by
    have h2 := (isLocalHomeomorph_pullback A.p A.etale.continuous m.toFun
      h.isLocalHomeomorph).isOpenMap
    let σ : InvTot m A ≃ₜ {q : A.E × X // A.p q.1 = m.toFun q.2} :=
      { toFun := fun q => ⟨(q.val.2, q.val.1), q.property.symm⟩
        invFun := fun q => ⟨(q.val.2, q.val.1), q.property.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact h2.comp σ.isOpenMap
  refine h1.isQuotientMap (continuous_snd.comp continuous_subtypeVal) fun a => ?_
  obtain ⟨x, hx⟩ := h.surjective (A.p a)
  exact ⟨⟨(x, a), hx⟩, rfl⟩

lemma faithful (h : m.IsFreeQuotient) : (invFunctor m).Faithful where
  map_injective {A B} f g hfg := hom_ext fun a => by
    obtain ⟨q, rfl⟩ := (h.isQuotientMap_snd A).surjective a
    exact congrArg (fun k : invObj m A ⟶ invObj m B => (fn k q).val.2) hfg

lemma full (h : m.IsFreeQuotient) : (invFunctor m).Full where
  map_surjective {A B} k := by
    let k' : InvTot m A → InvTot m B := fn (A := invObj m A) (B := invObj m B) k
    have hk : Continuous k' := continuous_fn (A := invObj m A) (B := invObj m B) k
    have hk1 : ∀ q, (k' q).val.1 = q.val.1 := p_fn (A := invObj m A) (B := invObj m B) k
    have hks : ∀ (g : G) q, k' (g • q) = g • k' q :=
      fn_smul (A := invObj m A) (B := invObj m B) k
    have hq := h.isQuotientMap_snd A
    have key : ∀ q q' : InvTot m A, q.val.2 = q'.val.2 → (k' q).val.2 = (k' q').val.2 := by
      intro q q' hqq'
      obtain ⟨n, hn, hnq⟩ := h.exists_smul q.val.1 q'.val.1
        (q.property.trans ((congrArg A.p hqq').trans q'.property.symm))
      have h1 : m.hom n = 1 := hn
      have h2 : n • q = q' := Subtype.ext (Prod.ext hnq (by
        change m.hom n • q.val.2 = _
        rw [h1, one_smul, hqq']))
      rw [← h2, hks]
      change _ = m.hom n • (k' q).val.2
      rw [h1, one_smul]
    let d : A.E → B.E := fun a => (k' (hq.surjective a).choose).val.2
    have hd : ∀ q : InvTot m A, d q.val.2 = (k' q).val.2 := fun q =>
      key _ _ (hq.surjective q.val.2).choose_spec
    refine ⟨homMk d (hq.continuous_iff.2 ?_) (fun a => ?_) (fun g a => ?_), ?_⟩
    · exact ((continuous_snd.comp continuous_subtypeVal).comp hk).congr fun q => (hd q).symm
    · obtain ⟨q, rfl⟩ := hq.surjective a
      change B.p (d q.val.2) = A.p q.val.2
      rw [hd, ← (k' q).property, hk1, q.property]
    · obtain ⟨g, rfl⟩ := h.hom_surjective g
      obtain ⟨q, rfl⟩ := hq.surjective a
      change d (m.hom g • q.val.2) = m.hom g • d q.val.2
      rw [hd]
      exact (hd (g • q)).trans (congrArg (fun z => z.val.2) (hks g q))
    · exact hom_ext (A := invObj m A) (B := invObj m B) fun (q : InvTot m A) =>
        Subtype.ext (Prod.ext (hk1 q).symm (hd q))

/-! ### The quotient of an equivariant étale space -/

variable (m) in
/-- The projection `(n, e) ↦ e` on `N × E`. -/
def relFst (B : EquivEtale X G) (y : Σ _ : m.hom.ker, B.E) : B.E := y.2

variable (m) in
/-- The action `(n, e) ↦ n e` on `N × E`. -/
def relSnd (B : EquivEtale X G) (y : Σ _ : m.hom.ker, B.E) : B.E := (y.1 : G) • y.2

variable (m) in
/-- The quotient of `E` by the kernel `N` of `G → G'`. -/
abbrev QuotN (B : EquivEtale X G) : Type u :=
  Quot (Function.Coequalizer.Rel (relFst m B) (relSnd m B))

variable (m) in
/-- The class of `e` in `E/N`. -/
def quotMk (B : EquivEtale X G) (e : B.E) : QuotN m B := Quot.mk _ e

omit [ContinuousConstSMul G X] in
lemma quotMk_eq_iff (B : EquivEtale X G) (e e' : B.E) :
    quotMk m B e = quotMk m B e' ↔ ∃ n ∈ m.hom.ker, n • e = e' := by
  constructor
  · intro h
    have h1 := Quot.eqvGen_exact h
    clear h
    induction h1 with
    | rel x y hxy =>
      obtain ⟨n, e⟩ := hxy
      exact ⟨n, n.property, rfl⟩
    | refl x => exact ⟨1, one_mem _, one_smul _ _⟩
    | symm x y _ ih =>
      obtain ⟨n, hn, rfl⟩ := ih
      exact ⟨n⁻¹, inv_mem hn, inv_smul_smul _ _⟩
    | trans x y z _ _ ih ih' =>
      obtain ⟨n, hn, rfl⟩ := ih
      obtain ⟨n', hn', rfl⟩ := ih'
      exact ⟨n' * n, mul_mem hn' hn, mul_smul _ _ _⟩
  · rintro ⟨n, hn, rfl⟩
    exact Quot.sound (Function.Coequalizer.Rel.intro (f := relFst m B) (g := relSnd m B)
      ⟨⟨n, hn⟩, e⟩)

omit [ContinuousConstSMul G X] in
lemma quotMk_smul_congr (_ : m.IsFreeQuotient) (B : EquivEtale X G) {g g' : G}
    (hg : m.hom g = m.hom g') {e e' : B.E} (he : quotMk m B e = quotMk m B e') :
    quotMk m B (g • e) = quotMk m B (g' • e') := by
  obtain ⟨n, hn, rfl⟩ := (quotMk_eq_iff B e e').1 he
  refine (quotMk_eq_iff B _ _).2 ⟨g' * n * g⁻¹, ?_, ?_⟩
  · rw [MonoidHom.mem_ker] at hn ⊢
    rw [map_mul, map_mul, map_inv, hn, hg, mul_one, mul_inv_cancel]
  · rw [mul_smul, inv_smul_smul, mul_smul]

/-- The action of `G' = G/N` on `E/N`. -/
@[instance_reducible]
def quotAct (h : m.IsFreeQuotient) (B : EquivEtale X G) : MulAction G' (QuotN m B) where
  smul g := Quot.lift (fun e => quotMk m B ((h.hom_surjective g).choose • e))
    fun e e' hee' => quotMk_smul_congr h B rfl (Quot.sound hee')
  one_smul := by
    rintro ⟨e⟩
    have h1 := quotMk_smul_congr h B (e := e)
      ((h.hom_surjective 1).choose_spec.trans (map_one m.hom).symm) rfl
    exact h1.trans (congrArg (quotMk m B) (one_smul G e))
  mul_smul := by
    rintro a b ⟨e⟩
    have h1 := quotMk_smul_congr h B (e := e) ((h.hom_surjective (a * b)).choose_spec.trans
      (((map_mul m.hom _ _).trans (congrArg₂ (· * ·) (h.hom_surjective a).choose_spec
        (h.hom_surjective b).choose_spec)).symm)) rfl
    exact h1.trans (congrArg (quotMk m B) (mul_smul _ _ e))

omit [ContinuousConstSMul G X] in
lemma quotAct_smul (h : m.IsFreeQuotient) (B : EquivEtale X G) (g : G) (e : B.E) :
    (h.quotAct B).toSMul.smul (m.hom g) (quotMk m B e) = quotMk m B (g • e) :=
  quotMk_smul_congr h B (h.hom_surjective (m.hom g)).choose_spec rfl

variable (m) in
/-- The map `E/N → X'`. -/
def quotP (B : EquivEtale X G) : QuotN m B → X' :=
  Quot.lift (fun e => m.toFun (B.p e)) (by
    rintro _ _ ⟨n, e⟩
    change m.toFun (B.p e) = m.toFun (B.p ((n : G) • e))
    rw [B.equivariant, m.map_smul, show m.hom (n : G) = 1 from n.property, one_smul])

/-- The quotient `E/N` of an equivariant étale space over `X`, as an equivariant étale space over
`X'`. -/
def quotEtale (h : m.IsFreeQuotient) (B : EquivEtale X G) : EquivEtale X' G' :=
  letI := h.quotAct B
  have hq : IsLocalHomeomorph fun e => m.toFun (B.p e) := h.isLocalHomeomorph.comp B.etale
  have ha : Continuous (relFst m B) := continuous_sigma fun _ => continuous_id
  have hb : Continuous (relSnd m B) := continuous_sigma fun n => B.cont (n : G)
  have hab : ∀ y, m.toFun (B.p (relFst m B y)) = m.toFun (B.p (relSnd m B y)) := fun y =>
    congrArg (quotP m B) (Quot.sound (Function.Coequalizer.Rel.intro (f := relFst m B)
      (g := relSnd m B) y))
  have h1 : IsLocalHomeomorph (relFst m B) :=
    sigma_isLocalHomeomorph (fun (_ : m.hom.ker) (e : B.E) => e) fun _ =>
      (Homeomorph.refl _).isLocalHomeomorph
  have h2 : IsLocalHomeomorph (relSnd m B) :=
    sigma_isLocalHomeomorph (fun (n : m.hom.ker) (e : B.E) => (n : G) • e) fun n =>
      (Homeomorph.mk (MulAction.toPerm (n : G)) (B.cont n) (B.cont (n : G)⁻¹)).isLocalHomeomorph
  { E := QuotN m B
    p := quotP m B
    etale := quot_isLocalHomeomorph _ hq _ _ ha hb h1.isOpenMap h2.isOpenMap hab
    cont := fun g => continuous_quot_lift _ (continuous_quot_mk.comp (B.cont _))
    equivariant := by
      rintro g ⟨e⟩
      obtain ⟨g, rfl⟩ := h.hom_surjective g
      refine (congrArg (quotP m B) (h.quotAct_smul B g e)).trans ?_
      change m.toFun (B.p (g • e)) = m.hom g • m.toFun (B.p e)
      rw [B.equivariant, m.map_smul] }

/-- The isomorphism `E ≅ X ×_{X'} E/N`. -/
def toPull (h : m.IsFreeQuotient) (B : EquivEtale X G) : B ⟶ invObj m (h.quotEtale B) :=
  homMk (B := invObj m (h.quotEtale B))
    (fun e => (⟨(B.p e, quotMk m B e), rfl⟩ : InvTot m (h.quotEtale B)))
    ((B.etale.continuous.prodMk continuous_quot_mk).subtype_mk _) (fun _ => rfl)
    fun g e => Subtype.ext (Prod.ext (B.equivariant g e) (h.quotAct_smul B g e).symm)

lemma isIso_toPull (h : m.IsFreeQuotient) (B : EquivEtale X G) : IsIso (h.toPull B) := by
  refine (isIso_iff_bijective _).2 ⟨fun e e' hee' => ?_, ?_⟩
  · have h1 : B.p e = B.p e' :=
      congrArg (fun q : InvTot m (h.quotEtale B) => q.val.1) hee'
    have h2 : quotMk m B e = quotMk m B e' :=
      congrArg (fun q : InvTot m (h.quotEtale B) => q.val.2) hee'
    obtain ⟨n, hn, rfl⟩ := (quotMk_eq_iff B e e').1 h2
    rw [B.equivariant] at h1
    rw [h.smul_eq hn h1.symm, one_smul]
  · rintro ⟨⟨x, ⟨e⟩⟩, hx⟩
    obtain ⟨n, hn, hnx⟩ := h.exists_smul (B.p e) x hx.symm
    exact ⟨n • e, Subtype.ext (Prod.ext ((B.equivariant n e).trans hnx)
      ((quotMk_eq_iff B _ _).2 ⟨n⁻¹, inv_mem hn, inv_smul_smul n e⟩))⟩

lemma essSurj (h : m.IsFreeQuotient) : (invFunctor m).EssSurj where
  mem_essImage B := ⟨h.quotEtale B, ⟨@asIso _ _ _ _ _ (h.isIso_toPull B) |>.symm⟩⟩

end EquivMap.IsFreeQuotient

/-- PqCQM3Pcl6Q-2615 (0:43:35) [prop] If `(X', G')` is the quotient of `(X, G)` by a normal subgroup
`N` of `G` acting freely and properly discontinuously on `X`, the inverse image functor is an
equivalence `Top(X', G') ≌ Top(X, G)`. -/
@[buffalo "PqCQM3Pcl6Q-2615"]
def freeQuotientEquiv (h : m.IsFreeQuotient) : EquivEtale X' G' ≌ EquivEtale X G :=
  have := h.faithful
  have := h.full
  have := h.essSurj
  have : (invFunctor m).IsEquivalence := {}
  (invFunctor m).asEquivalence

/-! ### The quotient `X/N` -/

section Quotient

variable (X) in
/-- The space `X/N`. -/
abbrev OrbitSpace (N : Subgroup G) : Type u := MulAction.orbitRel.Quotient N X

/-- The class of `x` in `X/N`. -/
def orbMk (N : Subgroup G) (x : X) : OrbitSpace X N := Quotient.mk'' x

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
lemma orbMk_eq_iff (N : Subgroup G) (x y : X) :
    orbMk N x = orbMk N y ↔ ∃ n ∈ N, n • x = y := by
  refine Quotient.eq''.trans ?_
  rw [MulAction.orbitRel_apply]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n⁻¹, inv_mem n.property, by rw [← hn]; exact inv_smul_smul (n : G) y⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n⁻¹, inv_mem hn⟩, inv_smul_smul n x⟩

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
lemma orbMk_smul (N : Subgroup G) [N.Normal] {g g' : G} (hg : (g : G ⧸ N) = g') {x x' : X}
    (hx : orbMk N x = orbMk N x') : orbMk N (g • x) = orbMk N (g' • x') := by
  obtain ⟨n, hn, rfl⟩ := (orbMk_eq_iff N x x').1 hx
  refine (orbMk_eq_iff N _ _).2 ⟨g' * n * g⁻¹, ?_, by rw [mul_smul, inv_smul_smul, mul_smul]⟩
  have h1 : g' * n * g⁻¹ = (g' * n * g'⁻¹) * (g' * g⁻¹) := by group
  rw [h1]
  refine mul_mem (‹N.Normal›.conj_mem n hn g') ?_
  have h2 := inv_mem (‹N.Normal›.conj_mem _ (QuotientGroup.eq.1 hg) g)
  have h3 : (g * (g⁻¹ * g') * g⁻¹) = g' * g⁻¹ := by group
  rw [h3] at h2
  simpa using inv_mem h2

/-- The action of `G/N` on `X/N`. -/
instance (N : Subgroup G) [N.Normal] : MulAction (G ⧸ N) (OrbitSpace X N) where
  smul := Quotient.map₂ (fun (g : G) (x : X) => g • x) fun g g' hg x x' hx =>
    Quotient.exact (orbMk_smul N (Quotient.sound hg) (Quotient.sound hx))
  one_smul := by rintro ⟨x⟩; exact congrArg (orbMk N) (one_smul G x)
  mul_smul := by rintro ⟨g⟩ ⟨h⟩ ⟨x⟩; exact congrArg (orbMk N) (mul_smul g h x)

instance (N : Subgroup G) [N.Normal] : ContinuousConstSMul (G ⧸ N) (OrbitSpace X N) := ⟨by
  rintro ⟨g⟩
  exact continuous_quot_lift _ (continuous_quot_mk.comp (continuous_const_smul g))⟩

variable (X) in
/-- The equivariant map `(X, G) → (X/N, G/N)`. -/
def orbMap (N : Subgroup G) [N.Normal] : EquivMap X G (OrbitSpace X N) (G ⧸ N) where
  toFun := orbMk N
  hom := QuotientGroup.mk' N
  continuous_toFun := continuous_quot_mk
  map_smul _ _ := rfl

/-- The action of `N` on `X` is free and properly discontinuous: each point has an open
neighbourhood `U` such that `n U ∩ U` is empty for `n ≠ 1` in `N`. -/
def IsFreeProper (X : Type u) [TopologicalSpace X] [MulAction G X] (N : Subgroup G) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ n ∈ N, ∀ u ∈ U, n • u ∈ U → n = 1

omit [ContinuousConstSMul G X] in
lemma isFreeQuotient_orbMap [ContinuousConstSMul G X] (N : Subgroup G) [N.Normal]
    (h : IsFreeProper X N) : (orbMap X N).IsFreeQuotient where
  hom_surjective := QuotientGroup.mk'_surjective N
  surjective := Quotient.mk''_surjective
  isOpenMap := by
    have : ContinuousConstSMul N X := ⟨fun n => continuous_const_smul (n : G)⟩
    exact (MulAction.isOpenQuotientMap_quotientMk (Γ := N)).isOpenMap
  exists_smul x y hxy := by
    obtain ⟨n, hn, h'⟩ := (orbMk_eq_iff N x y).1 hxy
    exact ⟨n, by rwa [show (orbMap X N).hom = QuotientGroup.mk' N from rfl,
      QuotientGroup.ker_mk'], h'⟩
  free x := by
    rw [show (orbMap X N).hom = QuotientGroup.mk' N from rfl, QuotientGroup.ker_mk']
    exact h x

/-- PqCQM3Pcl6Q-2615 (0:43:35) [prop] If a normal subgroup `N` of `G` acts freely and properly
discontinuously on `X`, then `Top(X/N, G/N) ≌ Top(X, G)`, by inverse image along `X → X/N`. -/
@[buffalo "PqCQM3Pcl6Q-2615"]
def quotientEquivariant (N : Subgroup G) [N.Normal] (h : IsFreeProper X N) :
    EquivEtale (OrbitSpace X N) (G ⧸ N) ≌ EquivEtale X G :=
  freeQuotientEquiv _ (isFreeQuotient_orbMap N h)

/-- PqCQM3Pcl6Q-3136 (0:52:16) [rem] If `G` acts freely and properly discontinuously on `X`, then
`Top(X, G)` is the topos of sheaves on `X/G`. -/
@[buffalo "PqCQM3Pcl6Q-3136"]
def quotientEquiv (h : IsFreeProper X (⊤ : Subgroup G)) :
    EquivEtale X G ≌ TopCat.Sheaf (Type u) (TopCat.of (OrbitSpace X (⊤ : Subgroup G))) :=
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  (quotientEquivariant ⊤ h).symm.trans ((trivialGroupEquiv _ _).trans (etaleEquivSheaf _))

end Quotient

/-! ### `Top(G, G)` -/

section Self

variable (G : Type u) [Group G]

/-- The map from `G`, with the action by left translations, to a point. -/
def selfMap [TopologicalSpace G] : EquivMap G G PUnit.{u + 1} PUnit.{u + 1} where
  toFun _ := PUnit.unit
  hom := 1
  continuous_toFun := continuous_const
  map_smul _ _ := rfl

lemma isFreeQuotient_selfMap [TopologicalSpace G] [DiscreteTopology G] :
    (selfMap G).IsFreeQuotient where
  hom_surjective _ := ⟨1, rfl⟩
  surjective _ := ⟨1, rfl⟩
  isOpenMap _ _ := isOpen_discrete _
  exists_smul x y _ := ⟨y * x⁻¹, rfl, by rw [smul_eq_mul, inv_mul_cancel_right]⟩
  free x := ⟨{x}, isOpen_discrete _, rfl, fun n _ u hu hnu => by
    rw [Set.mem_singleton_iff] at hu hnu
    rw [hu, smul_eq_mul] at hnu
    exact mul_eq_right.1 hnu⟩

/-- PqCQM3Pcl6Q-2615 (0:43:35) [cex] For `G` discrete acting on itself by left translations,
`Top(G, G)` is the category of sets. -/
@[buffalo "PqCQM3Pcl6Q-2615"]
def selfEquiv [TopologicalSpace G] [DiscreteTopology G] : EquivEtale G G ≌ Type u :=
  (freeQuotientEquiv _ (isFreeQuotient_selfMap G)).symm.trans
    ((trivialGroupEquiv PUnit.{u + 1} PUnit.{u + 1}).trans
      ((etaleEquivSheaf _).trans sheafPtEquiv))

/-- PqCQM3Pcl6Q-2615 (0:43:35) [cex] The pair `(X, G)` is not determined by the topos `Top(X, G)`:
for every discrete group `G`, the topos `Top(G, G)` is equivalent to that of a point with the
action of the trivial group. -/
@[buffalo "PqCQM3Pcl6Q-2615"]
theorem self_equiv_point [TopologicalSpace G] [DiscreteTopology G] :
    Nonempty (EquivEtale G G ≌ EquivEtale PUnit.{u + 1} PUnit.{u + 1}) :=
  ⟨(freeQuotientEquiv _ (isFreeQuotient_selfMap G)).symm⟩

end Self

section Point

/-- The equivariant map from a point, with the trivial group, to `(X, G)` with value `x`. -/
def atPoint (G : Type u) [Group G] [MulAction G X] (x : X) :
    EquivMap PUnit.{u + 1} PUnit.{u + 1} X G where
  toFun _ := x
  hom := 1
  continuous_toFun := continuous_const
  map_smul _ _ := (one_smul G x).symm

omit [ContinuousConstSMul G X] in
lemma invTot_atPoint (g : G) (x : X) (A : EquivEtale X G) (q : InvTot (atPoint G x) A) :
    (atPoint G (g • x)).toFun q.val.1 = A.p (g • q.val.2) := by
  rw [A.equivariant, ← q.property]
  rfl

/-- The map `e ↦ g e` from the inverse image at `x` to the inverse image at `g x`. -/
def pointHom (g : G) (x : X) (A : EquivEtale X G) :
    (invFunctor (atPoint G x)).obj A ⟶ (invFunctor (atPoint G (g • x))).obj A :=
  homMk (A := invObj (atPoint G x) A) (B := invObj (atPoint G (g • x)) A)
    (fun q => (⟨(q.val.1, g • q.val.2), invTot_atPoint g x A q⟩ : InvTot (atPoint G (g • x)) A))
    (((continuous_fst.comp continuous_subtypeVal).prodMk
      ((A.cont g).comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _)
    (fun _ => rfl) fun _ q => Subtype.ext (Prod.ext rfl (by
      change g • (1 : G) • q.val.2 = (1 : G) • g • q.val.2
      rw [one_smul, one_smul]))

instance (g : G) (x : X) (A : EquivEtale X G) : IsIso (pointHom g x A) := by
  refine (isIso_iff_bijective _).2 ⟨fun q q' h => ?_, fun q => ?_⟩
  · have h1 := congrArg (fun z : InvTot (atPoint G (g • x)) A => z.val.2) h
    exact Subtype.ext (Prod.ext rfl (MulAction.injective g h1))
  · let q : InvTot (atPoint G (g • x)) A := q
    refine ⟨(⟨(q.val.1, g⁻¹ • q.val.2), ?_⟩ : InvTot (atPoint G x) A),
      Subtype.ext (Prod.ext rfl (smul_inv_smul g q.val.2))⟩
    rw [A.equivariant, ← q.property]
    exact (inv_smul_smul g x).symm

/-- PqCQM3Pcl6Q-2615 (0:43:35) [cex] The functor `(X, G) ↦ Top(X, G)` is not faithful, even up to
isomorphism of inverse images: the maps from a point to `X` with values `x` and `g x`, which are
different if `g x ≠ x`, have isomorphic inverse images. -/
@[buffalo "PqCQM3Pcl6Q-2615"]
def atPointIso (g : G) (x : X) :
    invFunctor (atPoint G x) ≅ invFunctor (atPoint G (g • x)) :=
  NatIso.ofComponents (fun A => asIso (pointHom g x A)) fun {A B} f =>
    hom_ext (A := invObj (atPoint G x) A) (B := invObj (atPoint G (g • x)) B)
      fun (q : InvTot (atPoint G x) A) => Subtype.ext (Prod.ext rfl (fn_smul f g q.val.2).symm)

end Point

end

end Buffalo.Topos.Equivariant
