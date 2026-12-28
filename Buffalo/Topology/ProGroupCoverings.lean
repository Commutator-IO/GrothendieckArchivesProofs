/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.CoveringProGroup
public import Mathlib.CategoryTheory.Action.Basic
public import TauCeti.CategoryTheory.Groupoid.SingleObj
public import TauCeti.Topology.Covering.Category
import Grothendieck.Attr

/-!
# The coverings of a connected and locally connected space

Let `X` be a connected and locally connected space, and `U` a choice of connected open
neighbourhoods of its points. A covering of `X` is split by `U` if it is trivial over each `U x`,
that is if there is a continuous section over `U x` through every point above `U x`. The category
of the coverings split by `U` is equivalent to the category of the sets with an action of the
discrete group `π U x₀`, by the fibre at `x₀`. Every covering is split by some `U`, and
the equivalences are compatible with the transition morphisms of the pro-group `proπ x₀`. No
hypothesis of local simple connectedness, nor of local path-connectedness, is made.

## Main definitions

* `IsSplit`: the coverings split by `U`;
* `fibres U`: the functor to the functors from `Pi U` to the sets;
* `fibreAt U x₀`: the fibre at `x₀`, with its action of `π U x₀`.

## Main results

* `exists_isSplit`: every covering is split by some `U`;
* `fibres_isEquivalence`, `fibreAt_isEquivalence`: the two functors are equivalences;
* `fibreAtRes`: the compatibility with the transition morphisms.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:26:21
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Topology TauCeti

namespace Buffalo.Topos.ProGroup

namespace Rep

variable {X : Type u} [TopologicalSpace X] {U : Nbhds X} {R R' : Rep U}

/-- The maps between the sets attached to the points defined by a morphism of functors. -/
def comp (ν : R.functor ⟶ R'.functor) (x : X) (s : R.S x) : R'.S x := ν.app (Pi.ob U x) s

lemma comp_τ (ν : R.functor ⟶ R'.functor) {x z : X} (hz : z ∈ U.nh x) (s : R.S x) :
    comp ν z (R.τ hz s) = R'.τ hz (comp ν x s) :=
  (congrArg (comp ν z) (R.functor_g hz s)).symm.trans
    ((ConcreteCategory.congr_hom (ν.naturality (Pi.g U hz)) s).trans (R'.functor_g hz _))

lemma comp_ext {ν ν' : R.functor ⟶ R'.functor} (h : ∀ x s, comp ν x s = comp ν' x s) : ν = ν' :=
  NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ (h (Pi.pt U a)))

/-- The morphism of functors defined by maps which commute with the generators. -/
def homOf (φ : ∀ x, R.S x → R'.S x)
    (h : ∀ {x z : X} (hz : z ∈ U.nh x) (s : R.S x), φ z (R.τ hz s) = R'.τ hz (φ x s)) :
    R.functor ⟶ R'.functor :=
  homMk φ fun {_ z} hz s => (congrArg (φ z) (R.functor_g hz s)).trans
    ((h hz s).trans (R'.functor_g hz _).symm)

lemma functor_res (R : Rep U) {V : Nbhds X} (h : V ≤ U) {x z : X} (hz : z ∈ V.nh x) (s : R.S x) :
    (Pi.res h ⋙ R.functor).map (Pi.g V hz) s = R.τ (h x hz) s :=
  (ConcreteCategory.congr_hom (congrArg (fun k : Pi.ob U x ⟶ Pi.ob U z => R.functor.map k)
    (Pi.res_g h hz)) s).trans (R.functor_g (h x hz) s)

end Rep

section Sections

variable {X E F : Type u} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F]
  {U V : Nbhds X}

/-- The covering `p` is split by `U`: there is a section over `U x` through every point
above `U x`. -/
def IsSplit (U : Nbhds X) (p : E → X) : Prop :=
  ∀ (x : X) (e : E) (he : p e ∈ U.nh x), ∃ s : U.nh x → E, Continuous s ∧ (∀ z, p (s z) = z) ∧
    s ⟨p e, he⟩ = e

lemma IsSplit.mono {p : E → X} (h : IsSplit U p) (hV : V ≤ U) : IsSplit V p := fun x e he => by
  obtain ⟨s, h₁, h₂, h₃⟩ := h x e (hV x he)
  exact ⟨fun z => s ⟨z, hV x z.property⟩, h₁.comp (by fun_prop), fun z => h₂ _, h₃⟩

/-- Two sections over a connected set which agree at a point are equal. -/
lemma sec_unique {p : E → X} (hp : IsCoveringMap p) {A : Set X} (hA : IsPreconnected A)
    {s t : A → E} (hs : Continuous s) (ht : Continuous t) (hs' : ∀ z, p (s z) = z)
    (ht' : ∀ z, p (t z) = z) (a : A) (h : s a = t a) (b : A) : s b = t b := by
  have := isPreconnected_iff_preconnectedSpace.1 hA
  exact congrFun (hp.eq_of_comp_eq hs ht (funext fun z => (hs' z).trans (ht' z).symm) a h) b

/-- The fibre at `x`. -/
abbrev Fib (p : E → X) (x : X) : Type u := {e : E // p e = x}

variable {p : E → X} {q : F → X} (hp : IsCoveringMap p) (h : IsSplit U p)

include h in
lemma exists_sec {x a : X} (ha : a ∈ U.nh x) (e : Fib p a) :
    ∃ s : U.nh x → E, Continuous s ∧ (∀ z, p (s z) = z) ∧ s ⟨a, ha⟩ = e.val := by
  obtain ⟨e, rfl⟩ := e
  exact h x e ha

/-- The transport of the fibres along the sections over `U x`. -/
noncomputable def tr {x a b : X} (ha : a ∈ U.nh x) (hb : b ∈ U.nh x) (e : Fib p a) : Fib p b :=
  ⟨(exists_sec h ha e).choose ⟨b, hb⟩, (exists_sec h ha e).choose_spec.2.1 _⟩

include hp in
lemma tr_eq {x a b : X} (ha : a ∈ U.nh x) (hb : b ∈ U.nh x) (e : Fib p a) {s : U.nh x → E}
    (hs : Continuous s) (hs' : ∀ z, p (s z) = z) (h' : s ⟨a, ha⟩ = e.val) :
    (tr h ha hb e).val = s ⟨b, hb⟩ :=
  sec_unique hp (U.conn x) (exists_sec h ha e).choose_spec.1 hs (exists_sec h ha e).choose_spec.2.1
    hs' ⟨a, ha⟩ ((exists_sec h ha e).choose_spec.2.2.trans h'.symm) ⟨b, hb⟩

include hp in
lemma tr_tr {x a b : X} (ha : a ∈ U.nh x) (hb : b ∈ U.nh x) (e : Fib p a) :
    tr h hb ha (tr h ha hb e) = e := by
  obtain ⟨s, h₁, h₂, h₃⟩ := exists_sec h ha e
  exact Subtype.ext ((tr_eq hp h hb ha _ h₁ h₂ (tr_eq hp h ha hb e h₁ h₂ h₃).symm).trans h₃)

include hp in
/-- The transports for smaller neighbourhoods are the same. -/
lemma tr_res (hV : V ≤ U) {x a b : X} (ha : a ∈ V.nh x) (hb : b ∈ V.nh x) (e : Fib p a) :
    (tr (h.mono hV) ha hb e).val = (tr h (hV x ha) (hV x hb) e).val := by
  obtain ⟨s, h₁, h₂, h₃⟩ := exists_sec h (hV x ha) e
  exact (tr_eq hp (h.mono hV) ha hb e (s := fun z => s ⟨z, hV x z.property⟩)
    (h₁.comp (by fun_prop)) (fun _ => h₂ _) h₃).trans (tr_eq hp h _ _ e h₁ h₂ h₃).symm

/-- The functor from `Pi U` to the sets defined by a covering split by `U`: the fibres, with the
transport along the sections. -/
noncomputable def rep : Rep U where
  S := Fib p
  τ {x _} hz :=
    { toFun := tr h (U.mem x) hz
      invFun := tr h hz (U.mem x)
      left_inv := tr_tr hp h _ _
      right_inv := tr_tr hp h _ _ }
  refl x e := by
    obtain ⟨s, h₁, h₂, h₃⟩ := exists_sec h (U.mem x) e
    exact Subtype.ext ((tr_eq hp h _ _ e h₁ h₂ h₃).trans h₃)
  sq {x y z z'} hx hy hx' hy' A hA hAx hAy hz hz' e := by
    obtain ⟨s, h₁, h₂, h₃⟩ := exists_sec h (U.mem x) e
    obtain ⟨t, t₁, t₂, t₃⟩ := exists_sec h hy (tr h (U.mem x) hx e)
    have k₁ : s ⟨z, hx⟩ = t ⟨z, hy⟩ := (tr_eq hp h _ hx e h₁ h₂ h₃).symm.trans t₃.symm
    have k₂ : s ⟨z', hx'⟩ = t ⟨z', hy'⟩ :=
      sec_unique hp hA (s := fun a : A => s ⟨a, hAx a.property⟩)
        (t := fun a : A => t ⟨a, hAy a.property⟩) (h₁.comp (by fun_prop)) (t₁.comp (by fun_prop))
        (fun _ => h₂ _) (fun _ => t₂ _) ⟨z, hz⟩ k₁ ⟨z', hz'⟩
    refine Subtype.ext ?_
    refine (tr_eq hp h hy (U.mem y) _ t₁ t₂ t₃).trans (tr_eq hp h hy' (U.mem y) _ t₁ t₂ ?_).symm
    exact k₂.symm.trans (tr_eq hp h _ hx' e h₁ h₂ h₃).symm

/-- A continuous map over `X` commutes with the transports. -/
lemma map_tr (hq : IsCoveringMap q) (h' : IsSplit U q) {f : E → F} (hf : Continuous f)
    (hfp : ∀ e, q (f e) = p e) {x a b : X} (ha : a ∈ U.nh x) (hb : b ∈ U.nh x) (e : Fib p a)
    (e' : Fib q a) (he : f e.val = e'.val) : f (tr h ha hb e).val = (tr h' ha hb e').val := by
  obtain ⟨h₁, h₂, h₃⟩ := (exists_sec h ha e).choose_spec
  exact (tr_eq hq h' ha hb e' (s := f ∘ _) (hf.comp h₁) (fun z => (hfp _).trans (h₂ z))
    ((congrArg f h₃).trans he)).symm

include hp in
/-- A map over `X` which commutes with the transports is continuous. -/
lemma continuous_of_tr (hq : IsCoveringMap q) (h' : IsSplit U q) {f : E → F}
    (hfp : ∀ e, q (f e) = p e) (hf : ∀ {x z : X} (hz : z ∈ U.nh x) (e : Fib p x),
      f (tr h (U.mem x) hz e).val =
        (tr h' (U.mem x) hz ⟨f e.val, (hfp _).trans e.property⟩).val) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun e => ?_
  let x := p e
  let e₀ : Fib p x := ⟨e, rfl⟩
  let f₀ : Fib q x := ⟨f e, hfp e⟩
  obtain ⟨s, h₁, h₂, h₃⟩ := exists_sec h (U.mem x) e₀
  obtain ⟨t, t₁, t₂, t₃⟩ := exists_sec h' (U.mem x) f₀
  obtain ⟨φ, hφ, hpφ⟩ := hp.isLocalHomeomorph e
  have hval : IsOpenMap (Subtype.val : U.nh x → X) := (U.nh x).isOpen.isOpenMap_subtypeVal
  refine tendsto_nhds.2 fun M hM heM => ?_
  have hW : IsOpen (Subtype.val '' (s ⁻¹' φ.source ∩ t ⁻¹' M) : Set X) :=
    hval _ ((φ.open_source.preimage h₁).inter (hM.preimage t₁))
  refine Filter.mem_of_superset (((φ.open_source).inter (hW.preimage hp.continuous)).mem_nhds
    ⟨hφ, ⟨x, U.mem x⟩, ⟨?_, ?_⟩, rfl⟩) ?_
  · exact (congrArg (· ∈ φ.source) h₃).mpr hφ
  · exact (congrArg (· ∈ M) t₃).mpr heM
  · rintro e' ⟨he', z, ⟨hz, hz'⟩, hze⟩
    have h₄ : s z = e' := by
      refine φ.injOn hz he' ?_
      rw [← hpφ]
      exact (h₂ z).trans hze
    have h₅ := hf z.property e₀
    rw [tr_eq hp h _ _ e₀ h₁ h₂ h₃] at h₅
    have h₆ : f e' = t z := (congrArg f h₄).symm.trans (h₅.trans (tr_eq hq h' _ _ f₀ t₁ t₂ t₃))
    change f e' ∈ M
    rw [h₆]
    exact hz'

include hp in
/-- Every covering of a locally connected space is split by a choice of connected open
neighbourhoods. -/
theorem exists_isSplit [LocallyConnectedSpace X] : ∃ U : Nbhds X, IsSplit U p := by
  choose _ W hxW hWo _ H hH using hp
  obtain ⟨U, hU⟩ := Nbhds.exists_le (fun x => ⟨W x, hWo x⟩) hxW
  refine ⟨U, fun x e he => ?_⟩
  let i := (H x ⟨e, hU x he⟩).2
  refine ⟨fun z => ((H x).symm (⟨z, hU x z.property⟩, i)).val,
    continuous_subtypeVal.comp ((H x).symm.continuous.comp (by fun_prop)), fun z => ?_, ?_⟩
  · rw [← hH, (H x).apply_symm_apply]
  · have h₁ : ((⟨p e, hU x he⟩, i) : W x × _) = H x ⟨e, hU x he⟩ :=
      Prod.ext (Subtype.ext (hH x ⟨e, hU x he⟩).symm) rfl
    change ((H x).symm (⟨p e, hU x he⟩, i)).val = e
    rw [h₁, (H x).symm_apply_apply]

end Sections

section Functor

variable {X : TopCat.{u}} (U : Nbhds X)

/-- The coverings of `X` which are split by `U`. -/
def isSplitCov : ObjectProperty (CoveringSpace X) := fun p => IsSplit U p.proj

/-- The category of the coverings of `X` which are split by `U`. -/
abbrev SplitCov := (isSplitCov U).FullSubcategory

variable {U}

/-- The map underlying a morphism of coverings. -/
abbrev fn {p q : SplitCov U} (f : p ⟶ q) : p.obj.obj.left → q.obj.obj.left :=
  f.hom.hom.left

lemma proj_fn {p q : SplitCov U} (f : p ⟶ q) (e : p.obj.obj.left) :
    q.obj.proj (fn f e) = p.obj.proj e :=
  congrFun (CoveringSpace.proj_hom_comp_hom_left_hom f.hom) e

/-- The fibres of a covering split by `U`, with the transports. -/
noncomputable abbrev repC (p : SplitCov U) : Rep U := rep p.obj.isCoveringMap_proj p.property

variable (U) in
/-- The functor which sends a covering split by `U` to its fibres, with the transports. -/
noncomputable def fibres : SplitCov U ⥤ (Pi U ⥤ Type u) where
  obj p := (repC p).functor
  map {p q} f := Rep.homOf (R := repC p) (R' := repC q)
    (fun x (e : Fib p.obj.proj x) =>
      (⟨fn f e.val, (proj_fn f _).trans e.property⟩ : Fib q.obj.proj x)) fun {x _} hz e =>
    Subtype.ext (map_tr p.property q.obj.isCoveringMap_proj q.property
      f.hom.hom.left.hom.continuous (proj_fn f) (U.mem x) hz e _ rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (fibres U).Faithful where
  map_injective {p q f f'} h := by
    refine ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (TopCat.hom_ext (ContinuousMap.ext fun e => ?_))))
    have h₁ := congrArg (fun ν : (repC p).functor ⟶ (repC q).functor =>
      Rep.comp ν (p.obj.proj e) (⟨e, rfl⟩ : Fib p.obj.proj _)) h
    exact congrArg (Subtype.val (p := fun e' => q.obj.proj e' = p.obj.proj e)) h₁

instance : (fibres U).Full where
  map_surjective {p q} (ν : (repC p).functor ⟶ (repC q).functor) := by
    let c (x : X) (e : Fib p.obj.proj x) : Fib q.obj.proj x := Rep.comp ν x e
    let f (e : p.obj.obj.left) : q.obj.obj.left := (c _ ⟨e, rfl⟩).val
    have hf {x : X} (e : Fib p.obj.proj x) : f e.val = (c x e).val := by
      obtain ⟨e, rfl⟩ := e
      rfl
    have hfp (e : p.obj.obj.left) : q.obj.proj (f e) = p.obj.proj e := (c _ ⟨e, rfl⟩).property
    have hc : Continuous f := by
      refine continuous_of_tr p.obj.isCoveringMap_proj p.property q.obj.isCoveringMap_proj
        q.property hfp fun {x z} hz e => ?_
      refine (hf _).trans ((congrArg Subtype.val (Rep.comp_τ ν hz e)).trans ?_)
      exact congrArg (fun k => (tr q.property (U.mem x) hz k).val) (Subtype.ext (hf e).symm)
    refine ⟨ObjectProperty.homMk (ObjectProperty.homMk (Over.homMk (U := p.obj.obj)
      (V := q.obj.obj) (TopCat.ofHom ⟨f, hc⟩) (TopCat.hom_ext (ContinuousMap.ext hfp)))), ?_⟩
    exact Rep.comp_ext (R := repC p) (R' := repC q) fun x e => Subtype.ext (hf (x := x) e)

end Functor

/-! ### The covering defined by a functor -/

section Total

variable {X : Type u} [TopologicalSpace X] {U : Nbhds X} (R : Rep U)

/-- The disjoint union of the sets attached to the points. -/
def Tot : Type u := Σ x, R.S x

/-- The projection. -/
def Tot.p (e : Tot R) : X := e.1

/-- The section over `U x` defined by an element of the set attached to `x`. -/
def σ (x : X) (s : R.S x) (z : U.nh x) : Tot R := ⟨z, R.τ z.property s⟩

/-- The finest topology for which the sections are continuous. -/
instance : TopologicalSpace (Tot R) :=
  ⨆ (x : X) (s : R.S x), TopologicalSpace.coinduced (σ R x s) inferInstance

lemma isOpen_tot {W : Set (Tot R)} : IsOpen W ↔ ∀ x s, IsOpen (σ R x s ⁻¹' W) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

lemma continuous_σ (x : X) (s : R.S x) : Continuous (σ R x s) :=
  continuous_def.2 fun _ hW => (isOpen_tot R).1 hW x s

lemma continuous_p : Continuous (Tot.p R) :=
  continuous_def.2 fun _ hW => (isOpen_tot R).2 fun _ _ => hW.preimage continuous_subtypeVal

lemma isOpenMap_σ [LocallyConnectedSpace X] (x : X) (s : R.S x) : IsOpenMap (σ R x s) := by
  intro O hO
  refine (isOpen_tot R).2 fun y t => isOpen_iff_mem_nhds.2 ?_
  rintro ⟨w', hwy⟩ ⟨⟨w, hwx⟩, hw, hwz⟩
  obtain rfl : w = w' := congrArg (Tot.p R) hwz
  let B : Set X := (U.nh y : Set X) ∩ Subtype.val '' O
  have hB : IsOpen B := (U.nh y).isOpen.inter ((U.nh x).isOpen.isOpenMap_subtypeVal O hO)
  let A : Set X := connectedComponentIn B w
  have hAB : A ⊆ B := connectedComponentIn_subset _ _
  have hwA : w ∈ A := mem_connectedComponentIn ⟨hwy, ⟨w, hwx⟩, hw, rfl⟩
  have hAx : A ⊆ U.nh x := fun a ha => by
    obtain ⟨b, -, rfl⟩ := (hAB ha).2
    exact b.property
  refine Filter.mem_of_superset ((hB.connectedComponentIn.preimage
    continuous_subtypeVal).mem_nhds hwA) fun z hz => ?_
  obtain ⟨b, hb, hbz⟩ := (hAB hz).2
  refine ⟨b, hb, ?_⟩
  obtain ⟨b, hbx⟩ := b
  obtain ⟨z, hzy⟩ := z
  obtain rfl : b = z := hbz
  have h₁ := R.sq hwx hwy hbx hzy A isPreconnected_connectedComponentIn hAx
    (fun _ ha => (hAB ha).1) hwA hz s
  have h₂ : R.τ hwx s = R.τ hwy t := eq_of_heq (Sigma.mk.inj hwz).2
  rw [h₂, Equiv.symm_apply_apply] at h₁
  exact congrArg (Sigma.mk b) ((Equiv.eq_symm_apply _).1 h₁).symm

/-- The projection is a covering, which is trivial over `U x`. -/
theorem isCoveringMap_p [LocallyConnectedSpace X] : IsCoveringMap (Tot.p R) := by
  intro x
  let _ : TopologicalSpace (R.S x) := ⊥
  have : DiscreteTopology (R.S x) := ⟨rfl⟩
  let Φ₀ : U.nh x × R.S x → Tot R := fun a => σ R x a.2 a.1
  have h₁ : IsOpenMap Φ₀ := fun O hO => by
    have h₂ : Φ₀ '' O = ⋃ s : R.S x, σ R x s '' {z | (z, s) ∈ O} := by
      ext e
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq, Prod.exists]
      exact ⟨fun ⟨z, s, h, h'⟩ => ⟨s, z, h, h'⟩, fun ⟨s, z, h, h'⟩ => ⟨z, s, h, h'⟩⟩
    rw [h₂]
    exact isOpen_iUnion fun s => isOpenMap_σ R x s _ (hO.preimage (by fun_prop))
  let Φ : U.nh x × R.S x ≃ (Tot.p R ⁻¹' (U.nh x : Set X) : Set (Tot R)) :=
    { toFun := fun a => ⟨Φ₀ a, a.1.property⟩
      invFun := fun e => (⟨e.val.1, e.property⟩, (R.τ e.property).symm e.val.2)
      left_inv := fun a => Prod.ext rfl ((R.τ a.1.property).symm_apply_apply a.2)
      right_inv := fun e => Subtype.ext
        (congrArg (Sigma.mk e.val.1) ((R.τ e.property).apply_symm_apply _)) }
  have h₃ : Continuous Φ := Continuous.subtype_mk
    (continuous_prod_of_discrete_right.2 fun s => continuous_σ R x s) _
  have h₄ : IsOpenMap Φ := fun O hO => isOpen_induced_iff.2 ⟨Φ₀ '' O, h₁ O hO, by
    ext e
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨a, ha, Subtype.ext h⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩⟩
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := R.S x) ⟨inferInstance, U.nh x, U.mem x,
    (U.nh x).isOpen, (U.nh x).isOpen.preimage (continuous_p R),
    (Φ.toHomeomorphOfContinuousOpen h₃ h₄).symm, fun e => rfl⟩

lemma isSplit_p : IsSplit U (Tot.p R) := fun x e he =>
  ⟨σ R x ((R.τ he).symm e.2), continuous_σ R x _, fun _ => rfl,
    congrArg (Sigma.mk e.1) ((R.τ he).apply_symm_apply _)⟩

end Total

/-! ### The equivalences -/

section Equivalence

variable {X : TopCat.{u}} (U : Nbhds X)

section Fibres

variable {U} [LocallyConnectedSpace X] (R : Rep U)

/-- The covering defined by a functor from `Pi U` to the sets. -/
def cov : SplitCov U :=
  ⟨CoveringSpace.mk (E := TopCat.of (Tot R)) (TopCat.ofHom ⟨Tot.p R, continuous_p R⟩)
    (isCoveringMap_p R), isSplit_p R⟩

/-- The fibre at `x` of the covering defined by `R` is the set attached to `x`. -/
def covFib (x : X) : R.S x ≃ Fib (Tot.p R) x where
  toFun s := ⟨⟨x, s⟩, rfl⟩
  invFun e := e.property ▸ e.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨x, s⟩, rfl⟩; rfl

/-- The fibres of the covering defined by `R` are the sets attached to the points by `R`. -/
theorem exists_iso_fibres : Nonempty ((fibres U).obj (cov R) ≅ R.functor) := by
  let ν : R.functor ⟶ (repC (cov R)).functor :=
    Rep.homOf (R := R) (R' := repC (cov R)) (fun x => covFib R x) fun {x z} hz s =>
      Subtype.ext (tr_eq (isCoveringMap_p R) (isSplit_p R) (U.mem x) hz (covFib R x s)
        (continuous_σ R x s) (fun _ => rfl) (congrArg (Sigma.mk x) (R.refl x s))).symm
  have h₁ (a : Pi U) : IsIso (ν.app a) :=
    (isIso_iff_bijective _).2 (covFib R (Pi.pt U a)).bijective
  have h₂ : IsIso ν := NatIso.isIso_of_isIso_app ν
  exact ⟨(asIso ν).symm⟩

omit [LocallyConnectedSpace X] in
/-- A functor is isomorphic to the one defined by the images of the generators. -/
theorem exists_iso_ofFunctor (F : Pi U ⥤ Type u) : Nonempty ((Rep.ofFunctor F).functor ≅ F) := by
  let ν : (Rep.ofFunctor F).functor ⟶ F :=
    Rep.homMk (fun _ s => s) fun hz s => Rep.functor_g (Rep.ofFunctor F) hz s
  have h₁ (a : Pi U) : IsIso (ν.app a) := (isIso_iff_bijective _).2 Function.bijective_id
  have h₂ : IsIso ν := NatIso.isIso_of_isIso_app ν
  exact ⟨asIso ν⟩

end Fibres

/-- For a locally connected space, the coverings split by `U` are the functors from the groupoid
`Pi U` to the sets. -/
instance fibres_isEquivalence [LocallyConnectedSpace X] : (fibres U).IsEquivalence where
  essSurj := ⟨fun F => by
    obtain ⟨i⟩ := exists_iso_fibres (Rep.ofFunctor F)
    obtain ⟨j⟩ := exists_iso_ofFunctor F
    exact ⟨_, ⟨i ≪≫ j⟩⟩⟩

variable (x₀ : X)

/-- The fibre at `x₀` of a covering split by `U`, with the action of the group `π U x₀`. -/
noncomputable def fibreAt : SplitCov U ⥤ Action (Type u) (π U x₀) :=
  fibres U ⋙ (Functor.whiskeringLeft _ _ _).obj (TauCeti.Groupoid.singleObjFunctor (Pi.ob U x₀)) ⋙
    Action.FunctorCategoryEquivalence.inverse

/-- The set underlying `fibreAt` is the fibre at `x₀`. -/
lemma fibreAt_V (p : SplitCov U) : ((fibreAt U x₀).obj p).V = Fib p.obj.proj x₀ := rfl

/-- URU5jgTvjhU-26781 (7:26:21) [prop] For a connected and locally connected space `X`, the
fibre at `x₀` is an equivalence from the category of the coverings split by `U` to the category of
the sets with an action of `π U x₀`. -/
@[buffalo "URU5jgTvjhU-26781"]
instance fibreAt_isEquivalence [PreconnectedSpace X] [LocallyConnectedSpace X] :
    (fibreAt U x₀).IsEquivalence := by
  have := TauCeti.Groupoid.isEquivalence_singleObjFunctor (C := Pi U) (Pi.ob U x₀)
    fun a => Pi.nonempty_hom U _ a
  unfold fibreAt
  infer_instance

variable {U} {V : Nbhds X}

/-- A covering split by `U` is split by smaller neighbourhoods. -/
abbrev incl (h : V ≤ U) : SplitCov U ⥤ SplitCov V :=
  ObjectProperty.ιOfLE fun _ hp => IsSplit.mono hp h

/-- URU5jgTvjhU-26781 (7:26:21) [prop] For smaller neighbourhoods, the action on the fibre is
obtained by the transition morphism of the pro-group. -/
@[buffalo "URU5jgTvjhU-26781"]
noncomputable def fibreAtRes (h : V ≤ U) :
    incl h ⋙ fibreAt V x₀ ≅ fibreAt U x₀ ⋙ Action.res (Type u) (resπ h x₀) :=
  let ν (p : SplitCov U) : (fibres V).obj ((incl h).obj p) ⟶ Pi.res h ⋙ (fibres U).obj p :=
    Rep.homMk (fun _ e => e) fun {x z} hz e => by
      refine (Rep.functor_g (repC ((incl h).obj p)) hz e).trans
        (Eq.trans ?_ (Rep.functor_res (repC p) h hz e).symm)
      exact Subtype.ext (tr_res p.obj.isCoveringMap_proj p.property h (V.mem x) hz e)
  NatIso.ofComponents (fun p => Action.mkIso (Iso.refl _) fun k => by
      exact ((ν p).naturality k.asHom))
    fun _ => rfl

end Equivalence

/-- URU5jgTvjhU-26781 (7:26:21) [prop] Every covering of a locally connected space belongs to one of
the categories `SplitCov U`. -/
@[buffalo "URU5jgTvjhU-26781"]
theorem exists_isSplitCov {X : TopCat.{u}} [LocallyConnectedSpace X] (p : CoveringSpace X) :
    ∃ U : Nbhds X, isSplitCov U p := exists_isSplit p.isCoveringMap_proj

end Buffalo.Topos.ProGroup
