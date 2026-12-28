/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposClassifiedPoints
public import Buffalo.CategoryTheory.ToposGiraudExact
public import Buffalo.Topology.EquivariantEtale
import Grothendieck.Attr

/-!
# Buffalo, topos theory: sheaves with descent data relative to an equivalence relation

Let `R` be an equivalence relation on a space `X`, its graph being given the topology induced by
`X × X`. A sheaf on `X` with a descent datum relative to `R` is an étalé space `p : E → X` with a
transport `E ×_X R → E`, `(e, (p e, x)) ↦ e·x ∈ E_x`, which is continuous and satisfies the cocycle
conditions `e·(p e) = e` and `(e·x)·y = e·y`. No hypothesis is made on `R`, nor on `X/R`.

## Main definitions

* `DescData r p`: the descent data on `p : E → X`; `DescEtale r`: the category of the étalé spaces
  with descent data; `DescEtale.forget r`: the functor forgetting the descent datum.

## Main results

* `DescEtale.isGiraudTopos`: the category of the sheaves with descent data is a topos;
* `DescEtale.forget_exact`: the forgetful functor is faithful, conservative, commutes with small
  colimits and finite limits, and is thus the inverse image of a morphism of topoi, the passage
  from `Sh(X)` to the quotient topos.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Topology

namespace Buffalo.Topos.Descent

open Buffalo.Topos.Classify Buffalo.Topos.Part01 Buffalo.Topos.Part02
  Buffalo.Topos.Etale Buffalo.Topos.Exactness

noncomputable section

variable {X : Type u} [TopologicalSpace X] (r : Setoid X)

/-- The fibre product `E ×_X R`. -/
abbrev Tot {E : Type u} (p : E → X) : Type u := {q : E × X // r (p q.1) q.2}

/-- A descent datum relative to `r` on `p : E → X`. -/
structure DescData {E : Type u} [TopologicalSpace E] (p : E → X) where
  /-- The transport of `e` to the fibre over `x`. -/
  act : ∀ (e : E) (x : X), r (p e) x → E
  p_act : ∀ e x h, p (act e x h) = x
  act_self : ∀ e h, act e (p e) h = e
  act_act : ∀ e x y h h' h'', act (act e x h) y h' = act e y h''
  continuous_act : Continuous fun q : Tot r p => act q.val.1 q.val.2 q.property

/-- An étalé space over `X` with a descent datum relative to `r`. -/
structure DescEtale where
  /-- The total space. -/
  E : Type u
  [top : TopologicalSpace E]
  /-- The projection. -/
  p : E → X
  etale : IsLocalHomeomorph p
  /-- The descent datum. -/
  desc : DescData r p

attribute [instance] DescEtale.top

namespace DescEtale

variable {r}

/-- The transport. -/
abbrev act (A : DescEtale r) (e : A.E) (x : X) (h : r (A.p e) x) : A.E := A.desc.act e x h

/-- A morphism: a continuous map over `X` compatible with the transports. -/
@[ext]
structure DHom (A B : DescEtale r) where
  /-- The underlying map. -/
  fn : A.E → B.E
  continuous_fn : Continuous fn
  p_fn : ∀ e, B.p (fn e) = A.p e
  fn_act : ∀ (e : A.E) (x : X) (h : r (A.p e) x),
    fn (A.act e x h) = B.act (fn e) x ((p_fn e).symm ▸ h)

instance : Category (DescEtale r) where
  Hom A B := DHom A B
  id A := ⟨id, continuous_id, fun _ => rfl, fun _ _ _ => rfl⟩
  comp f g := ⟨g.fn ∘ f.fn, g.continuous_fn.comp f.continuous_fn,
    fun e => (g.p_fn _).trans (f.p_fn e),
    fun e x h => (congrArg g.fn (f.fn_act e x h)).trans (g.fn_act _ x _)⟩

variable {A B D : DescEtale r}

/-- The map underlying a morphism. -/
abbrev fn (f : A ⟶ B) : A.E → B.E := DHom.fn f

lemma continuous_fn (f : A ⟶ B) : Continuous (fn f) := DHom.continuous_fn f

lemma p_fn (f : A ⟶ B) (e : A.E) : B.p (fn f e) = A.p e := DHom.p_fn f e

lemma fn_act (f : A ⟶ B) (e : A.E) (x : X) (h : r (A.p e) x) :
    fn f (A.act e x h) = B.act (fn f e) x ((p_fn f e).symm ▸ h) := DHom.fn_act f e x h

lemma act_congr {e e' : A.E} (he : e = e') {x : X} (h : r (A.p e) x) (h' : r (A.p e') x) :
    A.act e x h = A.act e' x h' := by subst he; rfl

/-- A morphism, from a compatible continuous map over `X`. -/
def homMk (f : A.E → B.E) (hf : Continuous f) (h : ∀ e, B.p (f e) = A.p e)
    (ha : ∀ (e : A.E) (x : X) (h₁ : r (A.p e) x) (h₂ : r (B.p (f e)) x),
      f (A.act e x h₁) = B.act (f e) x h₂) : A ⟶ B :=
  (⟨f, hf, h, fun e x h₁ => ha e x h₁ _⟩ : DHom A B)

@[simp] lemma fn_homMk (f : A.E → B.E) (hf : Continuous f) (h : ∀ e, B.p (f e) = A.p e) (ha) :
    fn (homMk f hf h ha) = f := rfl

lemma hom_ext {f g : A ⟶ B} (h : ∀ e, fn f e = fn g e) : f = g := DHom.ext (funext h)

@[simp] lemma fn_comp (f : A ⟶ B) (g : B ⟶ D) (e : A.E) : fn (f ≫ g) e = fn g (fn f e) := rfl

@[simp] lemma fn_id (e : A.E) : fn (𝟙 A) e = e := rfl

variable (r) in
/-- The functor forgetting the descent datum. -/
def forget : DescEtale r ⥤ Et (TopCat.of X) where
  obj A := Et.mk (X := TopCat.of X) A.p A.etale
  map {A B} f := Et.homMk (X := TopCat.of X) (E := Et.mk (X := TopCat.of X) A.p A.etale)
    (E' := Et.mk (X := TopCat.of X) B.p B.etale) (fn f) (continuous_fn f) (p_fn f)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget r).Faithful where
  map_injective {A B} _ _ h := hom_ext fun e =>
    congrArg (fun k : (forget r).obj A ⟶ (forget r).obj B => Et.fn k e) h

lemma isLocalHomeomorph_fn (f : A ⟶ B) : IsLocalHomeomorph (fn f) :=
  Et.isLocalHomeomorph_fn ((forget r).map f)

/-- A bijective morphism is an isomorphism. -/
lemma isIso_of_bijective (f : A ⟶ B) (h : Function.Bijective (fn f)) : IsIso f := by
  let e := (isLocalHomeomorph_fn f).toHomeomorphOfBijective h
  have he : ∀ x, fn f (e.symm x) = x := e.apply_symm_apply
  refine ⟨homMk e.symm e.symm.continuous (fun x => ?_) (fun x y h₁ h₂ => h.1 ?_), ?_, ?_⟩
  · rw [← p_fn f, he]
  · rw [he, fn_act]
    exact act_congr (he x).symm _ _
  · exact hom_ext fun x => e.symm_apply_apply x
  · exact hom_ext fun x => he x

instance : (forget r).ReflectsIsomorphisms where
  reflects f h := isIso_of_bijective f
    ((Et.isIso_iff_bijective ((forget r).map f)).1 h)

/-! ## Colimits -/

/-- Continuity on `E' ×_X R` is tested on a family of open maps `E i → E'` which covers `E'`. -/
lemma continuous_tot {ι : Type*} {E : ι → Type u} [∀ i, TopologicalSpace (E i)] {E' : Type u}
    [TopologicalSpace E'] {p : ∀ i, E i → X} {p' : E' → X} (h : ∀ i, E i → E')
    (ho : ∀ i, IsOpenMap (h i)) (hs : ∀ e', ∃ i e, h i e = e') (hp : ∀ i e, p' (h i e) = p i e)
    {Z : Type*} [TopologicalSpace Z] (a : Tot r p' → Z)
    (ha : ∀ i, Continuous fun q : Tot r (p i) =>
      a ⟨(h i q.val.1, q.val.2), (hp i q.val.1).symm ▸ q.property⟩) : Continuous a := by
  refine ⟨fun V hV => ?_⟩
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨⟨e', x⟩, hx⟩ hq
  obtain ⟨i, e, rfl⟩ := hs e'
  obtain ⟨W, hW, hW'⟩ := isOpen_induced_iff.1 (hV.preimage (ha i))
  have hx' : r (p i e) x := hp i e ▸ hx
  refine ⟨Subtype.val ⁻¹' (Prod.map (h i) id '' W), ?_,
    ((ho i).prodMap IsOpenMap.id _ hW).preimage continuous_subtypeVal, ⟨(e, x), ?_, rfl⟩⟩
  · rintro ⟨_, hy⟩ ⟨⟨f, y⟩, hf, rfl⟩
    have : (⟨(f, y), hp i f ▸ hy⟩ : Tot r (p i)) ∈ Subtype.val ⁻¹' W := hf
    rw [hW'] at this
    exact this
  · have : (⟨(e, x), hx'⟩ : Tot r (p i)) ∈ Subtype.val ⁻¹' W := by
      rw [hW']; exact hq
    exact this

/-- The disjoint sum. -/
def sigmaObj {ι : Type u} (A : ι → DescEtale r) : DescEtale r where
  E := Σ i, (A i).E
  p x := (A x.1).p x.2
  etale := sigma_isLocalHomeomorph (fun i => (A i).p) fun i => (A i).etale
  desc :=
    { act := fun e x h => ⟨e.1, (A e.1).act e.2 x h⟩
      p_act := fun e _ _ => (A e.1).desc.p_act _ _ _
      act_self := fun e _ => Sigma.ext rfl (heq_of_eq ((A e.1).desc.act_self _ _))
      act_act := fun e _ _ _ _ _ =>
        Sigma.ext rfl (heq_of_eq ((A e.1).desc.act_act _ _ _ _ _ _))
      continuous_act := continuous_tot (fun i => Sigma.mk (β := fun i => (A i).E) i)
        (fun _ => isOpenMap_sigmaMk) (fun e => ⟨e.1, e.2, rfl⟩) (p := fun i => (A i).p)
        (fun _ _ => rfl) _ fun i =>
          (continuous_sigmaMk (σ := fun i => (A i).E)).comp (A i).desc.continuous_act }

/-- The canonical injections. -/
def sigmaι {ι : Type u} (A : ι → DescEtale r) (i : ι) : A i ⟶ sigmaObj A :=
  homMk (B := sigmaObj A) (Sigma.mk (β := fun i => (A i).E) i)
    (continuous_sigmaMk (σ := fun i => (A i).E)) (fun _ => rfl) fun _ _ _ _ => rfl

/-- The disjoint sum is the coproduct. -/
def sigmaColimit {ι : Type u} (A : ι → DescEtale r) :
    IsColimit (Cofan.mk (sigmaObj A) (sigmaι A)) :=
  Cofan.IsColimit.mk _ (fun s => homMk (A := sigmaObj A) (B := s.pt)
      (fun x : Σ i, (A i).E => fn (s.inj x.1) x.2)
      (continuous_sigma fun i => continuous_fn (s.inj i))
      (fun x => p_fn (s.inj x.1) x.2) fun e x h _ => fn_act (s.inj e.1) e.2 x h)
    (fun _ _ => rfl)
    fun s m h => hom_ext (A := sigmaObj A) (by
      rintro ⟨i, e⟩
      exact congrArg (fun k : A i ⟶ s.pt => fn k e) (h i))

section Coequalizer

variable (a b : A ⟶ B)

/-- The total space of the quotient. -/
abbrev QuotTot : Type u := Quot (Function.Coequalizer.Rel (fn a) (fn b))

/-- The projection of the quotient. -/
def quotP : QuotTot a b → X :=
  Quot.lift B.p (by rintro _ _ ⟨e⟩; exact (p_fn a e).trans (p_fn b e).symm)

lemma isLocalHomeomorph_quotP : IsLocalHomeomorph (quotP a b) :=
  quot_isLocalHomeomorph B.p B.etale (fn a) (fn b) (continuous_fn a) (continuous_fn b)
    (isLocalHomeomorph_fn a).isOpenMap (isLocalHomeomorph_fn b).isOpenMap
    fun e => (p_fn a e).trans (p_fn b e).symm

/-- The transport on the quotient. -/
def quotAct (e : QuotTot a b) : ∀ x : X, r (quotP a b e) x → QuotTot a b :=
  Quot.hrecOn (motive := fun e => ∀ x : X, r (quotP a b e) x → QuotTot a b) e
    (fun e x h => Quot.mk _ (B.act e x h)) (by
      rintro _ _ ⟨e⟩
      refine Function.hfunext rfl ?_
      rintro x _ ⟨⟩
      have h1 : quotP a b (Quot.mk _ (fn a e)) = quotP a b (Quot.mk _ (fn b e)) :=
        congrArg _ (Quot.sound (Function.Coequalizer.Rel.intro e))
      refine Function.hfunext (by rw [h1]) fun h h' _ => heq_of_eq ?_
      have h2 : r (A.p e) x := (p_fn a e) ▸ h
      have h3 := Quot.sound (Function.Coequalizer.Rel.intro (f := fn a) (g := fn b) (A.act e x h2))
      rw [fn_act, fn_act] at h3
      exact h3)

/-- The quotient of `B` by the relation generated by `a` and `b`. -/
def quotObj : DescEtale r where
  E := QuotTot a b
  p := quotP a b
  etale := isLocalHomeomorph_quotP a b
  desc :=
    { act := quotAct a b
      p_act := by rintro ⟨e⟩ x h; exact B.desc.p_act e x h
      act_self := by rintro ⟨e⟩ h; exact congrArg (Quot.mk _) (B.desc.act_self e h)
      act_act := by
        rintro ⟨e⟩ x y h h' h''
        exact congrArg (Quot.mk _) (B.desc.act_act e x y h h' h'')
      continuous_act := continuous_tot (ι := Unit)
        (fun _ => Quot.mk (Function.Coequalizer.Rel (fn a) (fn b)))
        (fun _ => IsLocalHomeomorph.isOpenMap (.of_comp (g := quotP a b) B.etale
          (isLocalHomeomorph_quotP a b) continuous_quot_mk))
        (fun e => ⟨(), Quot.exists_rep e⟩) (p := fun _ => B.p)
        (fun _ _ => rfl) _ fun _ =>
          Continuous.congr (f := fun q : Tot r B.p =>
            (Quot.mk _ (B.act q.val.1 q.val.2 q.property) : QuotTot a b))
            (continuous_quot_mk.comp B.desc.continuous_act) fun _ => rfl }

/-- The projection to the quotient. -/
def quotπ : B ⟶ quotObj a b :=
  homMk (B := quotObj a b) (Quot.mk (Function.Coequalizer.Rel (fn a) (fn b)))
    continuous_quot_mk (fun _ => rfl) fun _ _ _ _ => rfl

lemma quotπ_condition : a ≫ quotπ a b = b ≫ quotπ a b :=
  hom_ext (B := quotObj a b) fun e => Quot.sound (Function.Coequalizer.Rel.intro e)

/-- The quotient is the coequalizer. -/
def quotColimit : IsColimit (Cofork.ofπ (quotπ a b) (quotπ_condition a b)) :=
  Cofork.IsColimit.mk _ (fun s => homMk (A := quotObj a b) (B := s.pt)
      (Quot.lift (fn s.π) (by
        rintro _ _ ⟨e⟩
        exact congrArg (fun k : A ⟶ s.pt => fn k e) s.condition))
      (continuous_quot_lift _ (continuous_fn s.π))
      (by rintro ⟨e⟩; exact p_fn s.π e)
      (by rintro ⟨e⟩ x h _; exact fn_act s.π e x h))
    (fun _ => rfl)
    fun s m h => hom_ext (A := quotObj a b) (by
      rintro ⟨e⟩
      exact congrArg (fun k : B ⟶ s.pt => fn k e) h)

end Coequalizer

instance hasCoproducts : HasCoproducts.{u} (DescEtale r) :=
  hasCoproducts_of_colimit_cofans _ fun A => sigmaColimit A

instance hasCoequalizers : HasCoequalizers (DescEtale r) :=
  have (A B : DescEtale r) (a b : A ⟶ B) : HasColimit (parallelPair a b) :=
    ⟨⟨_, quotColimit a b⟩⟩
  hasCoequalizers_of_hasColimit_parallelPair _

instance hasColimits : HasColimitsOfSize.{u, u} (DescEtale r) :=
  has_colimits_of_hasCoequalizers_and_coproducts

instance preservesCoproducts (ι : Type u) :
    PreservesColimitsOfShape (Discrete ι) (forget r) :=
  have (A : ι → DescEtale r) : PreservesColimit (Discrete.functor A) (forget r) :=
    preservesColimit_of_preserves_colimit_cocone (sigmaColimit A)
      ((isColimitMapCoconeCofanMkEquiv (forget r) A (sigmaι A)).symm
        (sigmaIsColimitEt fun i => (forget r).obj (A i)))
  preservesColimitsOfShape_of_discrete _

instance preservesCoequalizers :
    PreservesColimitsOfShape WalkingParallelPair (forget r) where
  preservesColimit {K} := by
    have : PreservesColimit (parallelPair (K.map WalkingParallelPairHom.left)
        (K.map WalkingParallelPairHom.right)) (forget r) :=
      preservesColimit_of_preserves_colimit_cocone (quotColimit _ _)
        ((isColimitMapCoconeCoforkEquiv (forget r) (quotπ_condition _ _)).symm
          (quotIsColimitEt _ _))
    exact preservesColimit_of_iso_diagram _ (diagramIsoParallelPair K).symm

instance preservesColimits_forget : PreservesColimitsOfSize.{u, u} (forget r) :=
  preservesColimits_of_preservesCoequalizers_and_coproducts _

/-! ## Finite limits -/

variable (r) in
/-- The space `X` itself. -/
def topObj : DescEtale r where
  E := X
  p := id
  etale := (Homeomorph.refl X).isLocalHomeomorph
  desc :=
    { act := fun _ x _ => x
      p_act := fun _ _ _ => rfl
      act_self := fun _ _ => rfl
      act_act := fun _ _ _ _ _ _ => rfl
      continuous_act := continuous_snd.comp continuous_subtypeVal }

variable (r) in
/-- `X` is the terminal object. -/
def topIsTerminal : IsTerminal (topObj r) :=
  IsTerminal.ofUniqueHom (fun A => homMk (B := topObj r) A.p A.etale.continuous (fun _ => rfl)
    fun _ _ _ _ => A.desc.p_act _ _ _) fun _ f => hom_ext (B := topObj r) (p_fn f)

instance : HasTerminal (DescEtale r) := (topIsTerminal r).hasTerminal

variable (X) in
/-- `X` is the terminal étalé space. -/
def topIsTerminalEt :
    IsTerminal (Et.mk (X := TopCat.of X) (id : X → X) (Homeomorph.refl X).isLocalHomeomorph) :=
  let T := Et.mk (X := TopCat.of X) (id : X → X) (Homeomorph.refl X).isLocalHomeomorph
  IsTerminal.ofUniqueHom (fun A => Et.homMk (E' := T) A.proj A.continuous_proj fun _ => rfl)
    fun _ f => Et.hom_ext (E' := T) (Et.proj_fn f)

instance : PreservesLimit (Functor.empty.{0} (DescEtale r)) (forget r) :=
  preservesTerminal_of_iso (forget r)
    (((forget r).mapIso (terminalIsTerminal.uniqueUpToIso (topIsTerminal r))).trans
      ((topIsTerminalEt X).uniqueUpToIso terminalIsTerminal))

section Pullback

variable (f : A ⟶ D) (g : B ⟶ D)

/-- The total space of the fibre product. -/
abbrev PbTot : Type u := {q : A.E × B.E // fn f q.1 = fn g q.2}

lemma pbTot_p (q : PbTot f g) : B.p q.val.2 = A.p q.val.1 := by
  rw [← p_fn f, ← p_fn g, q.property]

lemma isLocalHomeomorph_pb : IsLocalHomeomorph fun q : PbTot f g => A.p q.val.1 :=
  A.etale.comp (isLocalHomeomorph_pullback (fn f) (continuous_fn f) (fn g)
    (isLocalHomeomorph_fn g))

/-- The fibre product. -/
def pbObj : DescEtale r where
  E := PbTot f g
  p q := A.p q.val.1
  etale := isLocalHomeomorph_pb f g
  desc :=
    { act := fun q x h => ⟨(A.act q.val.1 x h, B.act q.val.2 x ((pbTot_p f g q).symm ▸ h)), by
        rw [fn_act, fn_act]
        exact act_congr q.property _ _⟩
      p_act := fun _ _ _ => A.desc.p_act _ _ _
      act_self := fun q h => Subtype.ext (Prod.ext (A.desc.act_self _ _) (by
        have : ∀ x (h : r (B.p q.val.2) x), x = B.p q.val.2 → B.act q.val.2 x h = q.val.2 := by
          rintro x h rfl
          exact B.desc.act_self _ _
        exact this _ _ (pbTot_p f g q).symm))
      act_act := fun _ _ _ _ _ _ =>
        Subtype.ext (Prod.ext (A.desc.act_act _ _ _ _ _ _) (B.desc.act_act _ _ _ _ _ _))
      continuous_act := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact A.desc.continuous_act.comp (f := fun q : Tot r fun q : PbTot f g => A.p q.val.1 =>
            (⟨(q.val.1.val.1, q.val.2), q.property⟩ : Tot r A.p)) (by fun_prop)
        · exact B.desc.continuous_act.comp (f := fun q : Tot r fun q : PbTot f g => A.p q.val.1 =>
            (⟨(q.val.1.val.2, q.val.2), (pbTot_p f g q.val.1).symm ▸ q.property⟩ : Tot r B.p))
            (by fun_prop) }

/-- The first projection. -/
def pbFst : pbObj f g ⟶ A :=
  homMk (A := pbObj f g) (fun q : PbTot f g => q.val.1)
    (continuous_fst.comp continuous_subtypeVal) (fun _ => rfl) fun _ _ _ _ => rfl

/-- The second projection. -/
def pbSnd : pbObj f g ⟶ B :=
  homMk (A := pbObj f g) (fun q : PbTot f g => q.val.2)
    (continuous_snd.comp continuous_subtypeVal) (pbTot_p f g) fun _ _ _ _ => rfl

lemma pb_condition : pbFst f g ≫ f = pbSnd f g ≫ g :=
  hom_ext (A := pbObj f g) fun q : PbTot f g => q.property

lemma isPullback_pb : IsPullback (pbFst f g) (pbSnd f g) f g :=
  ⟨⟨pb_condition f g⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => homMk (B := pbObj f g)
      (fun e => (⟨(fn s.fst e, fn s.snd e),
        congrArg (fun k : s.pt ⟶ D => fn k e) s.condition⟩ : PbTot f g))
      (((continuous_fn s.fst).prodMk (continuous_fn s.snd)).subtype_mk _)
      (fun e => p_fn s.fst e)
      fun e x _ _ => Subtype.ext (Prod.ext (fn_act s.fst e x _) (fn_act s.snd e x _)))
    (fun _ => rfl) (fun _ => rfl)
    fun s _ h₁ h₂ => hom_ext (B := pbObj f g) fun e => Subtype.ext (Prod.ext
      (congrArg (fun k : s.pt ⟶ A => fn k e) h₁) (congrArg (fun k : s.pt ⟶ B => fn k e) h₂))⟩⟩

lemma isPullback_forget :
    IsPullback ((forget r).map (pbFst f g)) ((forget r).map (pbSnd f g)) ((forget r).map f)
      ((forget r).map g) :=
  ⟨⟨by rw [← Functor.map_comp, pb_condition, Functor.map_comp]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => Et.homMk (E' := (forget r).obj (pbObj f g))
      (fun e => (⟨(Et.fn s.fst e, Et.fn s.snd e),
        congrArg (fun k : s.pt ⟶ (forget r).obj D => Et.fn k e) s.condition⟩ : PbTot f g))
      (((Et.continuous_fn s.fst).prodMk (Et.continuous_fn s.snd)).subtype_mk _)
      (fun e => Et.proj_fn s.fst e))
    (fun _ => rfl) (fun _ => rfl)
    fun _ _ h₁ h₂ => Et.hom_ext (E' := (forget r).obj (pbObj f g)) fun e =>
      Subtype.ext (Prod.ext
        (congrArg (fun k : _ ⟶ (forget r).obj A => Et.fn k e) h₁)
        (congrArg (fun k : _ ⟶ (forget r).obj B => Et.fn k e) h₂))⟩⟩

end Pullback

instance : HasPullbacks (DescEtale r) :=
  have (A B D : DescEtale r) (f : A ⟶ D) (g : B ⟶ D) : HasLimit (cospan f g) :=
    (isPullback_pb f g).hasPullback
  hasPullbacks_of_hasLimit_cospan _

instance : HasFiniteLimits (DescEtale r) := hasFiniteLimits_of_hasTerminal_and_pullbacks

instance : PreservesLimitsOfShape WalkingCospan (forget r) where
  preservesLimit {K} := by
    have : PreservesLimit (cospan (K.map WalkingCospan.Hom.inl) (K.map WalkingCospan.Hom.inr))
        (forget r) :=
      preservesLimit_of_preserves_limit_cone (isPullback_pb _ _).isLimit
        ((isLimitMapConePullbackConeEquiv (forget r) (pb_condition _ _)).symm
          (isPullback_forget _ _).isLimit)
    exact preservesLimit_of_iso_diagram _ (diagramIsoCospan K).symm

instance preservesFiniteLimits_forget : PreservesFiniteLimits (forget r) :=
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (forget r) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

/-! ## Generators -/

variable (r) in
/-- The structures of étalé space with descent datum on a set `Q`. -/
structure On (Q : Type u) where
  /-- The topology. -/
  top : TopologicalSpace Q
  /-- The projection. -/
  p : Q → X
  etale : IsLocalHomeomorph p
  /-- The descent datum. -/
  desc : DescData r p

/-- The object defined by a structure on `Q`. -/
def On.obj {Q : Type u} (S : On r Q) : DescEtale r :=
  letI := S.top
  { E := Q, p := S.p, etale := S.etale, desc := S.desc }

/-- An open subset stable under the transports is a subobject. -/
lemma exists_on (A : DescEtale r) {Q : Type u} (j : Q → A.E) (hj : Function.Injective j)
    (ho : IsOpen (Set.range j))
    (ha : ∀ q x h, ∃ q', j q' = A.act (j q) x h) :
    ∃ (S : On r Q) (i : S.obj ⟶ A), ∀ q : Q, fn i q = j q := by
  let _ : TopologicalSpace Q := .induced j inferInstance
  have hj' : IsOpenEmbedding j := ⟨⟨⟨rfl⟩, hj⟩, ho⟩
  choose a ha' using ha
  refine ⟨⟨inferInstance, A.p ∘ j, A.etale.comp hj'.isLocalHomeomorph,
    { act := a
      p_act := fun q x h => ?_
      act_self := fun q h => hj ?_
      act_act := fun q x y h h' h'' => hj ?_
      continuous_act := ?_ }⟩, homMk (A := On.obj _) j hj'.continuous (fun _ => rfl) ?_, ?_⟩
  · rw [Function.comp_apply, ha']; exact A.desc.p_act _ _ _
  · rw [ha']; exact A.desc.act_self _ _
  · have h3 : r (A.p (A.act (j q) x h)) y := ha' q x h ▸ h'
    exact (ha' _ _ _).trans ((act_congr (ha' q x h) _ h3).trans
      ((A.desc.act_act _ _ _ _ _ _).trans (ha' _ _ _).symm))
  · rw [hj'.isInducing.continuous_iff]
    have : (fun q : Tot r (A.p ∘ j) => A.act (j q.val.1) q.val.2 q.property) =
        j ∘ fun q : Tot r (A.p ∘ j) => a q.val.1 q.val.2 q.property :=
      funext fun q => (ha' _ _ _).symm
    rw [← this]
    exact A.desc.continuous_act.comp (f := fun q : Tot r (A.p ∘ j) =>
      (⟨(j q.val.1, q.val.2), q.property⟩ : Tot r A.p))
      (((hj'.continuous.comp continuous_fst).prodMk continuous_snd |>.comp
        continuous_subtypeVal).subtype_mk _)
  · exact fun q x h _ => ha' q x h
  · exact fun _ => rfl

open Classical in
/-- Every point belongs to an open subset, stable under the transports, which is a quotient of the
set of the finite words in `Bool × X`: such a subset is obtained by applying to the point finitely
many transports and moves along local sections. -/
lemma exists_small (A : DescEtale r) (e₀ : A.E) :
    ∃ w : List (Bool × X) → A.E, (∃ l, w l = e₀) ∧ IsOpen (Set.range w) ∧
      ∀ l x h, ∃ l', w l' = A.act (w l) x h := by
  choose U hU heU hinj using A.etale.isLocallyInjective
  let step (s : Bool × X) (e : A.E) : A.E :=
    if s.1 then (if h : r (A.p e) s.2 then A.act e s.2 h else e)
    else (if h : ∃ e' ∈ U e, A.p e' = s.2 then h.choose else e)
  let w (l : List (Bool × X)) : A.E := l.foldr step e₀
  refine ⟨w, ⟨[], rfl⟩, ?_, fun l x h => ⟨(true, x) :: l, ?_⟩⟩
  · rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨l, rfl⟩
    refine ⟨U (w l), fun e' he' => ⟨(false, A.p e') :: l, ?_⟩, hU _, heU _⟩
    have h : ∃ e'' ∈ U (w l), A.p e'' = A.p e' := ⟨e', he', rfl⟩
    change (if h : ∃ e'' ∈ U (w l), A.p e'' = A.p e' then h.choose else w l) = e'
    rw [dite_eq_left h]
    exact hinj _ h.choose_spec.1 he' h.choose_spec.2
  · change (if h : r (A.p (w l)) x then A.act (w l) x h else w l) = _
    rw [dite_eq_left h]

variable (r) in
/-- The étalé spaces with descent data whose total space is a quotient of the set of the finite
words in `Bool × X` form a small separating family. -/
lemma exists_separating : ∃ (ι : Type u) (K : ι → DescEtale r), IsSeparatingFamily K := by
  refine ⟨Σ s : Setoid (List (Bool × X)), On r (Quotient s), fun i => i.2.obj,
    fun A B f g hfg => hom_ext fun e₀ => ?_⟩
  obtain ⟨w, ⟨l₀, hl₀⟩, ho, ha⟩ := exists_small A e₀
  let j : Quotient (Setoid.ker w) → A.E := Setoid.kerLift w
  have hr : Set.range j = Set.range w := by
    ext e
    constructor
    · rintro ⟨⟨l⟩, rfl⟩; exact ⟨l, rfl⟩
    · rintro ⟨l, rfl⟩; exact ⟨Quotient.mk _ l, rfl⟩
  obtain ⟨S, i, hi⟩ := exists_on A j (Setoid.kerLift_injective w) (hr ▸ ho) (by
    rintro ⟨l⟩ x h
    obtain ⟨l', hl'⟩ := ha l x h
    exact ⟨Quotient.mk _ l', hl'⟩)
  have h1 := congrArg (fun k : S.obj ⟶ B => fn k (Quotient.mk _ l₀ : Quotient (Setoid.ker w)))
    (hfg ⟨_, S⟩ i)
  have h2 : fn i (Quotient.mk _ l₀ : Quotient (Setoid.ker w)) = e₀ := (hi _).trans hl₀
  exact (congrArg (fn f) h2).symm.trans (h1.trans (congrArg (fn g) h2))

/-! ## The topos -/

variable (r) in
/-- URU5jgTvjhU-28331 (7:52:11) [prop] For every equivalence relation `r` on a space `X`, the
category of the sheaves on `X` (as étalé spaces) with a descent datum relative to `r` is a topos: it
satisfies Giraud's axioms. Nothing is assumed on `r`, nor on the quotient space. -/
@[buffalo "URU5jgTvjhU-28331"]
theorem isGiraudTopos : IsGiraudTopos (DescEtale r) :=
  isGiraudTopos_of_leftExact (forget r) (exists_separating r)
    (Equivariant.et_isGiraudTopos (TopCat.of X))

variable (r) in
/-- URU5jgTvjhU-28331 (7:52:11) [prop] This topos is a quotient of `Sh(X)`: the functor forgetting
the descent datum is faithful and conservative, commutes with small colimits and finite limits, and
has a right adjoint. It is thus the inverse image of a morphism of topoi whose source is `Sh(X)`,
and whose inverse image functor is faithful. -/
@[buffalo "URU5jgTvjhU-28331"]
theorem forget_exact : (forget r).Faithful ∧ (forget r).ReflectsIsomorphisms ∧
    PreservesFiniteLimits (forget r) ∧ PreservesColimitsOfSize.{u, u} (forget r) ∧
    (forget r).IsLeftAdjoint :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    isLeftAdjoint_of_cocontinuous (isGiraudTopos r) _⟩

end DescEtale

end

end Buffalo.Topos.Descent
