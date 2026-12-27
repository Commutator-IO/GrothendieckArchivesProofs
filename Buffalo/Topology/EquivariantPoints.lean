/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.FibreFunctors
import Grothendieck.Attr

/-!
# Buffalo, topos theory: every point of `Top(X, G)` comes from a point of `X`, for `X` sober

## Main results

* `exists_iso_fibre`: for `X` quasi-sober, a functor `Top(X, G) → Set` commuting with colimits and
  finite limits is isomorphic to the fibre functor at some `x ∈ X`;
* `pointsEquiv`: for `X` sober, the isomorphism classes of fibre functors of `Top(X, G)` are the
  orbits of `G` in `X`.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 0:50:15
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite TypeCat

namespace Buffalo.Topos.Equivariant

open Buffalo.Topos.Part01 Buffalo.Topos.Part02 Buffalo.Topos.Part03 Buffalo.Topos.Etale

noncomputable section

variable {X : Type u} [TopologicalSpace X] {G : Type u} [Group G] [MulAction G X]
  [ContinuousConstSMul G X]

section

variable (φ : EquivEtale X G ⥤ Type u) [PreservesFiniteLimits φ]
  [PreservesColimitsOfSize.{u, u} φ]

omit [ContinuousConstSMul G X] in
lemma epi_of_surjective {A B : EquivEtale X G} (f : A ⟶ B) (h : Function.Surjective (fn f)) :
    Epi f := ⟨fun a b hab => hom_ext fun e => by
      obtain ⟨e, rfl⟩ := h e
      exact congrArg (fun k : A ⟶ _ => fn k e) hab⟩

omit [ContinuousConstSMul G X] [PreservesFiniteLimits φ] [PreservesColimitsOfSize.{u, u} φ] in
lemma map_map {A B C : EquivEtale X G} (f : A ⟶ B) (g : B ⟶ C) (a : φ.obj A) :
    φ.map g (φ.map f a) = φ.map (f ≫ g) a :=
  (ConcreteCategory.congr_hom (φ.map_comp f g) a).symm

omit [ContinuousConstSMul G X] [PreservesFiniteLimits φ] in
/-- A fibre functor sends a jointly surjective family to a jointly surjective family. -/
lemma jointly_surjective {ι : Type u} {A : ι → EquivEtale X G} {B : EquivEtale X G}
    (f : ∀ i, A i ⟶ B) (h : ∀ b, ∃ i a, fn (f i) a = b) (b : φ.obj B) :
    ∃ i a, φ.map (f i) a = b := by
  let q : sigmaObj A ⟶ B := (sigmaColimit A).desc (Cofan.mk B f)
  have hq (i) : sigmaι A i ≫ q = f i := (sigmaColimit A).fac (Cofan.mk B f) ⟨i⟩
  have : Epi q := epi_of_surjective q fun b => by
    obtain ⟨i, a, rfl⟩ := h b
    exact ⟨_, congrArg (fun k : A i ⟶ B => fn k a) (hq i)⟩
  have := preservesColimitsOfSize_shrink.{0, u, 0, u} φ
  have h1 : Epi (φ.map q) := inferInstance
  obtain ⟨c, rfl⟩ := (epi_iff_surjective _).1 h1 b
  have h2 := isColimitCofanMkObjOfIsColimit φ _ _ (sigmaColimit A)
  obtain ⟨⟨i⟩, a, rfl⟩ := Types.jointly_surjective _ h2 c
  refine ⟨i, a, ?_⟩
  rw [← hq, φ.map_comp]
  rfl

omit [PreservesColimitsOfSize.{u, u} φ] in
/-- The elements `(a, b)` of the image of a product. -/
lemma pair_iff (A B : EquivEtale X G) :
    (∀ c c' : φ.obj (A ⨯ B), φ.map prod.fst c = φ.map prod.fst c' ∧
      φ.map prod.snd c = φ.map prod.snd c' → c = c') ∧
    ∀ (a : φ.obj A) (b : φ.obj B), ∃ c : φ.obj (A ⨯ B), φ.map prod.fst c = a ∧
      φ.map prod.snd c = b := by
  let l := isLimitOfHasBinaryProductOfPreservesLimit φ A B
  obtain ⟨h1, h2⟩ := ((Types.isPullback_iff _ _ _ _).1
    (IsPullback.of_isLimit_binaryFan_of_isTerminal l Types.isTerminalPUnit)).2
  exact ⟨h1, fun a b => h2 a b rfl⟩

/-- Two points of a product with the same components are equal. -/
lemma prod_ext {A B : EquivEtale X G} {t t' : (A ⨯ B).E}
    (h1 : fn (prod.fst : A ⨯ B ⟶ A) t = fn (prod.fst : A ⨯ B ⟶ A) t')
    (h2 : fn (prod.snd : A ⨯ B ⟶ B) t = fn (prod.snd : A ⨯ B ⟶ B) t') : t = t' := by
  have hp : (A ⨯ B).p t = (A ⨯ B).p t' := by
    rw [← p_fn (prod.fst : A ⨯ B ⟶ A) t, h1, p_fn]
  obtain ⟨_, ⟨_⟩⟩ := (fibre_exact_conservative (G := G)).1 ((A ⨯ B).p t')
  exact congrArg Subtype.val ((pair_iff (fibre G ((A ⨯ B).p t')) A B).1 ⟨t, hp⟩ ⟨t', rfl⟩
    ⟨Subtype.ext h1, Subtype.ext h2⟩)

/-- A monomorphism of equivariant étale spaces is injective. -/
lemma injective_of_mono {A B : EquivEtale X G} (f : A ⟶ B) [Mono f] :
    Function.Injective (fn f) := fun a a' h => by
  have hp : A.p a = A.p a' := by rw [← p_fn f, h, p_fn]
  obtain ⟨_, ⟨_⟩⟩ := (fibre_exact_conservative (G := G)).1 (A.p a')
  have h1 := (mono_iff_injective ((fibre G (A.p a')).map f)).1 inferInstance
  exact congrArg Subtype.val (@h1 ⟨a, hp⟩ ⟨a', rfl⟩ (Subtype.ext h))

instance {U V : Opens X} (h : U ≤ V) : Mono (incl G h) := by
  refine ⟨fun a b hab => hom_ext fun w => ?_⟩
  obtain ⟨g, u, ha, -⟩ := eq_fmk (fn a w)
  obtain ⟨g', u', hb, -⟩ := eq_fmk (fn b w)
  have h1 : fn (incl G h) (fn a w) = fn (incl G h) (fn b w) :=
    congrArg (fun k : _ ⟶ freeOpen G V => fn k w) hab
  rw [ha, hb, incl_apply, incl_apply] at h1
  rw [ha, hb]
  obtain ⟨rfl, h2⟩ := Sigma.ext_iff.1 h1
  have h3 := congrArg Subtype.val (eq_of_heq h2)
  exact congrArg (fmk g) (Subtype.ext h3)

/-- Morphisms from `G × U` agree if they agree on the `(1, u)`. -/
lemma freeOpen_ext {U : Opens X} {A : EquivEtale X G} {f f' : freeOpen G U ⟶ A}
    (h : ∀ u : U, fn f (fmk 1 u) = fn f' (fmk 1 u)) : f = f' := hom_ext fun z => by
  obtain ⟨g, u, rfl, -⟩ := eq_fmk z
  have : fmk g u = g • (fmk 1 u : (freeOpen G U).E) := congrArg (fun a => fmk a u) (mul_one g).symm
  rw [this, fn_smul, fn_smul, h]

/-- The automorphism `(g, x) ↦ (g h, h⁻¹ x)`, restricted to a morphism `G × U → G × h⁻¹ U`. -/
def rho (h : G) {U V : Opens X} (hU : ∀ u ∈ U, h⁻¹ • u ∈ V) : freeOpen G U ⟶ freeOpen G V :=
  freeSec (freeOpen G V) (fun u => fmk h ⟨h⁻¹ • u.val, hU _ u.property⟩)
    ((continuous_sigmaMk (σ := fun _ : G => V) (i := h)).comp
      (((continuous_const_smul h⁻¹).comp continuous_subtypeVal).subtype_mk _))
    fun u => smul_inv_smul h u.val

lemma rho_apply (h : G) {U V : Opens X} (hU : ∀ u ∈ U, h⁻¹ • u ∈ V) (g : G) (u : U) :
    fn (rho h hU) (fmk g u) = fmk (g * h) ⟨h⁻¹ • u.val, hU _ u.property⟩ := rfl

omit [PreservesFiniteLimits φ] [PreservesColimitsOfSize.{u, u} φ] [ContinuousConstSMul G X] in
lemma map_congr {A B : EquivEtale X G} {f f' : A ⟶ B} (h : f = f') (a : φ.obj A) :
    φ.map f a = φ.map f' a := by rw [h]

lemma incl_comp {U V W : Opens X} (h : U ≤ V) (h' : V ≤ W) :
    incl G h ≫ incl G h' = incl G (h.trans h') :=
  freeOpen_ext fun u => by rw [fn_comp, incl_apply, incl_apply, incl_apply]

/-- The value of a fibre functor on `G × X` is acted upon transitively by `G`. -/
lemma exists_rho (e₀ e : φ.obj (freeOpen G (⊤ : Opens X))) :
    ∃ h : G, φ.map (rho h (fun _ _ => Opens.mem_top _)) e₀ = e := by
  obtain ⟨c, h1, h2⟩ := (pair_iff φ (freeOpen G (⊤ : Opens X)) (freeOpen G (⊤ : Opens X))).2 e₀ e
  let m : G → (freeOpen G (⊤ : Opens X) ⟶ freeOpen G (⊤ : Opens X) ⨯ freeOpen G (⊤ : Opens X)) :=
    fun h => prod.lift (𝟙 _) (rho h (fun _ _ => Opens.mem_top _))
  obtain ⟨h, a, ha⟩ := jointly_surjective φ m (fun t => by
    obtain ⟨g, u, hg, hgp⟩ := eq_fmk (fn prod.fst t)
    obtain ⟨g', u', hg', hgp'⟩ := eq_fmk (fn prod.snd t)
    rw [p_fn] at hgp hgp'
    refine ⟨g⁻¹ * g', fmk g u, prod_ext ?_ ?_⟩
    · rw [← fn_comp, prod.lift_fst, hg]; rfl
    · rw [← fn_comp, prod.lift_snd, hg', rho_apply]
      have h3 : (g⁻¹ * g')⁻¹ • u.val = u'.val := by
        rw [mul_inv_rev, inv_inv, mul_smul, ← hgp, hgp', inv_smul_smul]
      exact Sigma.ext (mul_inv_cancel_left g g') (heq_of_eq (Subtype.ext h3))) c
  refine ⟨h, ?_⟩
  have h4 : a = e₀ := by
    rw [← h1, ← ha, map_map, prod.lift_fst, φ.map_id]; rfl
  rw [← h2, ← ha, map_map, prod.lift_snd, h4]

variable (e : φ.obj (freeOpen G (⊤ : Opens X)))

/-- The open sets `U` such that `e` belongs to the value of `φ` on `G × U ⊆ G × X`. -/
def Nbhd (U : Opens X) : Prop := ∃ c : φ.obj (freeOpen G U), φ.map (incl G le_top) c = e

/-- Each element of `φ(A)` is given by a section of `A` on some `U` such that `Nbhd φ e U`. -/
lemma exists_lift (A : EquivEtale X G) (a : φ.obj A) :
    ∃ (W : Opens X) (s : W → A.E) (hs : Continuous s) (h : ∀ u, A.p (s u) = u.val)
      (c : φ.obj (freeOpen G W)), φ.map (incl G le_top) c = e ∧ φ.map (freeSec A s hs h) c = a := by
  choose U hU s hs hp hse using exists_section A
  obtain ⟨i, c₀, hc₀⟩ := jointly_surjective φ (fun i => freeSec A (s i) (hs i) (hp i))
    (fun b => ⟨b, fmk 1 ⟨A.p b, hU b⟩, by rw [freeSec_apply, one_smul, hse]⟩) a
  obtain ⟨h, hh⟩ := exists_rho φ (φ.map (incl G le_top) c₀) e
  let W : Opens X := ⟨(h • ·) ⁻¹' (U i), (U i).isOpen.preimage (continuous_const_smul h)⟩
  have hW : ∀ u ∈ U i, h⁻¹ • u ∈ W := fun u hu => by
    change h • h⁻¹ • u ∈ U i
    rwa [smul_inv_smul]
  refine ⟨W, fun v => h⁻¹ • s i ⟨h • v.val, v.property⟩, (A.cont h⁻¹).comp ((hs i).comp
    (((continuous_const_smul h).comp continuous_subtypeVal).subtype_mk _)), fun v => ?_,
    φ.map (rho h hW) c₀, ?_, ?_⟩
  · rw [A.equivariant, hp, inv_smul_smul]
  · rw [← hh, map_map, map_map]
    refine map_congr φ (freeOpen_ext fun u => ?_) _
    rw [fn_comp, fn_comp, rho_apply, incl_apply, incl_apply, rho_apply]
  · rw [← hc₀, map_map]
    refine map_congr φ (freeOpen_ext fun u => ?_) _
    rw [fn_comp, rho_apply, freeSec_apply, freeSec_apply, one_mul, smul_inv_smul, one_smul]
    exact congrArg (s i) (Subtype.ext (smul_inv_smul h u.val))

/-- If two sections `t, t'` on `W` define the same element of `φ(B)`, then `e` belongs to the
locus where they agree. -/
lemma nbhd_eqLocus {B : EquivEtale X G} {W : Opens X} (c : φ.obj (freeOpen G W))
    (hc : φ.map (incl G le_top) c = e) (f f' : freeOpen G W ⟶ B) (hf : φ.map f c = φ.map f' c) :
    ∃ W' : Opens X, (∀ w ∈ W', ∃ hw : w ∈ W, fn f (fmk 1 ⟨w, hw⟩) = fn f' (fmk 1 ⟨w, hw⟩)) ∧
      Nbhd φ e W' := by
  let j : W → (freeOpen G W).E := fun w => fmk 1 w
  have hj : Continuous j := continuous_sigmaMk (σ := fun _ : G => W) (i := 1)
  have ho : IsOpen {w : W | fn f (j w) = fn f' (j w)} :=
    (B.etale.isLocallyInjective.isOpen_eqLocus (continuous_fn f) (continuous_fn f')
      (funext fun z => (p_fn f z).trans (p_fn f' z).symm)).preimage hj
  let W' : Opens X := ⟨_, W.isOpen.isOpenMap_subtypeVal _ ho⟩
  have hW' : ∀ w ∈ W', ∃ hw : w ∈ W, fn f (fmk 1 ⟨w, hw⟩) = fn f' (fmk 1 ⟨w, hw⟩) := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.property, hw⟩
  refine ⟨W', hW', ?_⟩
  have hle : W' ≤ W := fun w hw => (hW' w hw).choose
  have heq : incl G hle ≫ f = incl G hle ≫ f' := freeOpen_ext fun u => by
    rw [fn_comp, fn_comp, incl_apply]
    exact (hW' u.val u.property).choose_spec
  let l := isLimitForkMapOfIsLimit φ (equalizer.condition f f') (equalizerIsEqualizer f f')
  obtain ⟨q, hq⟩ : ∃ q : φ.obj (equalizer f f'), φ.map (equalizer.ι f f') q = c := by
    obtain ⟨q, hq, -⟩ := (Types.type_equalizer_iff_unique _ _).1 ⟨l⟩ c hf
    exact ⟨q, hq⟩
  obtain ⟨⟨⟩, c', hc'⟩ := jointly_surjective φ (ι := PUnit)
    (fun _ => equalizer.lift (incl G hle) heq) (fun q => by
      obtain ⟨g, w, hw, -⟩ := eq_fmk (fn (equalizer.ι f f') q)
      have h1 : fn f (fmk g w) = fn f' (fmk g w) := by
        rw [← hw, ← fn_comp, ← fn_comp, equalizer.condition]
      have h2 : fmk g w = g • (fmk 1 w : (freeOpen G W).E) :=
        congrArg (fun a => fmk a w) (mul_one g).symm
      rw [h2, fn_smul, fn_smul] at h1
      have h3 : w.val ∈ W' := ⟨w, MulAction.injective g h1, rfl⟩
      refine ⟨⟨⟩, fmk g ⟨w.val, h3⟩, injective_of_mono (equalizer.ι f f') ?_⟩
      rw [← fn_comp, equalizer.lift_ι, incl_apply, hw]) q
  refine ⟨c', ?_⟩
  rw [← hc, ← hq, map_map, ← hc', map_map, ← Category.assoc, equalizer.lift_ι, incl_comp]

omit [PreservesFiniteLimits φ] [PreservesColimitsOfSize.{u, u} φ] in
lemma nbhd_mono {U V : Opens X} (h : U ≤ V) (hU : Nbhd φ e U) : Nbhd φ e V := by
  obtain ⟨c, hc⟩ := hU
  refine ⟨φ.map (incl G h) c, ?_⟩
  rw [map_map, ← hc, incl_comp]

omit [PreservesFiniteLimits φ] [PreservesColimitsOfSize.{u, u} φ] in
lemma nbhd_top : Nbhd φ e ⊤ := by
  refine ⟨e, ?_⟩
  have : incl G (le_top : (⊤ : Opens X) ≤ ⊤) = 𝟙 _ := freeOpen_ext fun u => incl_apply _ _ _
  rw [this, φ.map_id]
  rfl

lemma nbhd_inf {U V : Opens X} (hU : Nbhd φ e U) (hV : Nbhd φ e V) : Nbhd φ e (U ⊓ V) := by
  obtain ⟨a, ha⟩ := hU
  obtain ⟨b, hb⟩ := hV
  obtain ⟨d, hd₁, hd₂⟩ := (pair_iff φ (freeOpen G U) (freeOpen G V)).2 a b
  obtain ⟨W, s, hs, h, c, hc, hc'⟩ := exists_lift φ e _ d
  let f := freeSec _ s hs h
  obtain ⟨W', hW', n⟩ := nbhd_eqLocus φ e c hc
    (prod.lift (f ≫ prod.fst ≫ incl G (le_top : U ≤ ⊤)) (f ≫ prod.snd ≫ incl G (le_top : V ≤ ⊤)))
    (prod.lift (incl G le_top) (incl G le_top))
    ((pair_iff φ (freeOpen G (⊤ : Opens X)) (freeOpen G (⊤ : Opens X))).1 _ _ (by
      rw [map_map, map_map, map_map, map_map, prod.lift_fst, prod.lift_fst, prod.lift_snd,
        prod.lift_snd, hc, ← map_map, ← map_map, ← map_map, ← map_map, hc', hd₁, hd₂, ha, hb]
      exact ⟨rfl, rfl⟩))
  refine nbhd_mono φ e (fun w hw => ?_) n
  obtain ⟨hwW, hw'⟩ := hW' w hw
  have h1 := congrArg (fn prod.fst) hw'
  have h2 := congrArg (fn prod.snd) hw'
  rw [← fn_comp, ← fn_comp, prod.lift_fst, prod.lift_fst, incl_apply, fn_comp, fn_comp] at h1
  rw [← fn_comp, ← fn_comp, prod.lift_snd, prod.lift_snd, incl_apply, fn_comp, fn_comp] at h2
  obtain ⟨g, u, hu, -⟩ := eq_fmk (fn prod.fst (fn f (fmk 1 ⟨w, hwW⟩)))
  obtain ⟨g', v, hv, -⟩ := eq_fmk (fn prod.snd (fn f (fmk 1 ⟨w, hwW⟩)))
  rw [hu, incl_apply] at h1
  rw [hv, incl_apply] at h2
  have h3 : u.val = w := congrArg (fun z : (freeOpen G (⊤ : Opens X)).E => z.2.val) h1
  have h4 : v.val = w := congrArg (fun z : (freeOpen G (⊤ : Opens X)).E => z.2.val) h2
  exact ⟨h3 ▸ u.property, h4 ▸ v.property⟩

omit [PreservesFiniteLimits φ] in
lemma nbhd_iSup {ι : Type u} (U : ι → Opens X) (h : Nbhd φ e (⨆ i, U i)) :
    ∃ i, Nbhd φ e (U i) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨i, a, rfl⟩ := jointly_surjective φ (fun i => incl G (le_iSup U i)) (fun z => by
    obtain ⟨g, u, rfl, -⟩ := eq_fmk z
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 u.property
    exact ⟨i, fmk g ⟨u.val, hi⟩, incl_apply _ _ _⟩) c
  exact ⟨i, a, by rw [← hc, map_map, incl_comp]⟩

/-- For `X` quasi-sober, the open sets `U` such that `Nbhd φ e U` are the neighbourhoods of a
point. -/
lemma exists_point [QuasiSober X] : ∃ x : X, ∀ U : Opens X, Nbhd φ e U ↔ x ∈ U := by
  let O : Opens X := ⨆ U : {U : Opens X // ¬ Nbhd φ e U}, U.val
  have hO : ¬ Nbhd φ e O := fun h => by
    obtain ⟨U, hU⟩ := nbhd_iSup φ e _ h
    exact U.property hU
  have hle (U : Opens X) : Nbhd φ e U ↔ ¬ U ≤ O :=
    ⟨fun h h' => hO (nbhd_mono φ e h' h), fun h => by
      by_contra hU
      exact h (le_iSup (fun U : {U : Opens X // ¬ Nbhd φ e U} => U.val) ⟨U, hU⟩)⟩
  have hirr : IsIrreducible ((O : Set X)ᶜ) := by
    constructor
    · obtain ⟨x, -, hx⟩ := Set.not_subset.1 ((hle ⊤).1 (nbhd_top φ e))
      exact ⟨x, hx⟩
    · rintro U V hU hV ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
      have h1 : Nbhd φ e ⟨U, hU⟩ := (hle _).2 fun h => hx (h hxU)
      have h2 : Nbhd φ e ⟨V, hV⟩ := (hle _).2 fun h => hy (h hyV)
      obtain ⟨z, hz, hz'⟩ := Set.not_subset.1 ((hle _).1 (nbhd_inf φ e h1 h2))
      exact ⟨z, hz', hz⟩
  obtain ⟨x, hx⟩ := QuasiSober.sober hirr O.isOpen.isClosed_compl
  refine ⟨x, fun U => ?_⟩
  rw [hle, ← SetLike.mem_coe, hx.mem_open_set_iff U.isOpen]
  constructor
  · intro h
    obtain ⟨z, hz, hz'⟩ := Set.not_subset.1 h
    exact ⟨z, hz', hz⟩
  · rintro ⟨z, hz', hz⟩ h
    exact hz' (h hz)

/-- `e` as an element of the value of `φ` on `G × U ⊆ G × X`. -/
def nbhdElt {U : Opens X} (h : Nbhd φ e U) : φ.obj (freeOpen G U) := h.choose

omit [PreservesFiniteLimits φ] [PreservesColimitsOfSize.{u, u} φ] in
lemma nbhdElt_spec {U : Opens X} (h : Nbhd φ e U) : φ.map (incl G le_top) (nbhdElt φ e h) = e :=
  h.choose_spec

omit [PreservesColimitsOfSize.{u, u} φ] in
lemma nbhdElt_eq {U : Opens X} (h : Nbhd φ e U) (c : φ.obj (freeOpen G U))
    (hc : φ.map (incl G le_top) c = e) : c = nbhdElt φ e h :=
  (mono_iff_injective (φ.map (incl G (le_top : U ≤ ⊤)))).1 inferInstance
    (hc.trans (nbhdElt_spec φ e h).symm)

omit [PreservesColimitsOfSize.{u, u} φ] in
lemma nbhdElt_incl {U V : Opens X} (h : U ≤ V) (hU : Nbhd φ e U) (hV : Nbhd φ e V) :
    φ.map (incl G h) (nbhdElt φ e hU) = nbhdElt φ e hV :=
  nbhdElt_eq φ e hV _ (by rw [map_map, incl_comp, nbhdElt_spec])

variable {φ e}

/-- The value of `φ` on a section near `x`. -/
def secVal {A : EquivEtale X G} {U : Opens X} (hU : Nbhd φ e U) (s : U → A.E) (hs : Continuous s)
    (h : ∀ u, A.p (s u) = u.val) : φ.obj A := φ.map (freeSec A s hs h) (nbhdElt φ e hU)

lemma secVal_eq_iff {x : X} (hx : ∀ U : Opens X, Nbhd φ e U ↔ x ∈ U) {A : EquivEtale X G}
    {U V : Opens X} (hU : x ∈ U) (hV : x ∈ V) (s : U → A.E) (hs : Continuous s)
    (h : ∀ u, A.p (s u) = u.val) (t : V → A.E) (ht : Continuous t)
    (h' : ∀ u, A.p (t u) = u.val) :
    secVal ((hx U).2 hU) s hs h = secVal ((hx V).2 hV) t ht h' ↔ s ⟨x, hU⟩ = t ⟨x, hV⟩ := by
  have hW : ∀ W : Opens X, (hxW : x ∈ W) → (hWU : W ≤ U) → (hWV : W ≤ V) →
      (secVal ((hx U).2 hU) s hs h = φ.map (incl G hWU ≫ freeSec A s hs h)
        (nbhdElt φ e ((hx W).2 hxW)) ∧
      secVal ((hx V).2 hV) t ht h' = φ.map (incl G hWV ≫ freeSec A t ht h')
        (nbhdElt φ e ((hx W).2 hxW))) := fun W hxW hWU hWV => by
    rw [← map_map, ← map_map, nbhdElt_incl φ e hWU _ ((hx U).2 hU),
      nbhdElt_incl φ e hWV _ ((hx V).2 hV)]
    exact ⟨rfl, rfl⟩
  constructor
  · intro heq
    obtain ⟨h1, h2⟩ := hW (U ⊓ V) ⟨hU, hV⟩ inf_le_left inf_le_right
    rw [h1, h2] at heq
    obtain ⟨W', hW', n⟩ := nbhd_eqLocus φ e _ (nbhdElt_spec φ e _) _ _ heq
    obtain ⟨_, h3⟩ := hW' x ((hx W').1 n)
    rw [fn_comp, fn_comp, incl_apply, incl_apply, freeSec_apply, freeSec_apply, one_smul,
      one_smul] at h3
    exact h3
  · intro heq
    have ho : IsOpen {w : (U ⊓ V : Opens X) | s ⟨w.val, w.property.1⟩ = t ⟨w.val, w.property.2⟩} :=
      A.etale.isLocallyInjective.isOpen_eqLocus
        (hs.comp (continuous_inclusion (inf_le_left : U ⊓ V ≤ U)))
        (ht.comp (continuous_inclusion (inf_le_right : U ⊓ V ≤ V)))
        (funext fun z => (h ⟨z.val, z.property.1⟩).trans (h' ⟨z.val, z.property.2⟩).symm)
    let W : Opens X := ⟨_, (U ⊓ V).isOpen.isOpenMap_subtypeVal _ ho⟩
    have hWU : W ≤ U := by rintro _ ⟨w, -, rfl⟩; exact w.property.1
    have hWV : W ≤ V := by rintro _ ⟨w, -, rfl⟩; exact w.property.2
    obtain ⟨h1, h2⟩ := hW W ⟨⟨x, hU, hV⟩, heq, rfl⟩ hWU hWV
    rw [h1, h2]
    refine map_congr φ (freeOpen_ext fun u => ?_) _
    rw [fn_comp, fn_comp, incl_apply, incl_apply, freeSec_apply, freeSec_apply, one_smul, one_smul]
    obtain ⟨_, w, hw, rfl⟩ := u
    exact hw

omit [ContinuousConstSMul G X] in
lemma exists_section_fibre {x : X} (A : EquivEtale X G) (a : (fibre G x).obj A) :
    ∃ (U : Opens X) (hU : x ∈ U) (s : U → A.E) (_ : Continuous s) (_ : ∀ u, A.p (s u) = u.val),
      s ⟨x, hU⟩ = a.val := by
  obtain ⟨e, rfl⟩ := a
  obtain ⟨U, hU, s, hs, h, he⟩ := exists_section A e
  exact ⟨U, hU, s, hs, h, he⟩

/-- The map from the fibre at `x` to the value of `φ`. -/
def fromFibre {x : X} (hx : ∀ U : Opens X, Nbhd φ e U ↔ x ∈ U) (A : EquivEtale X G)
    (a : (fibre G x).obj A) : φ.obj A :=
  let h := exists_section_fibre A a
  secVal ((hx h.choose).2 h.choose_spec.choose) h.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose

lemma fromFibre_eq {x : X} (hx : ∀ U : Opens X, Nbhd φ e U ↔ x ∈ U) (A : EquivEtale X G)
    {U : Opens X} (hU : x ∈ U) (s : U → A.E) (hs : Continuous s) (h : ∀ u, A.p (s u) = u.val)
    (a : (fibre G x).obj A) (ha : s ⟨x, hU⟩ = a.val) :
    fromFibre hx A a = secVal ((hx U).2 hU) s hs h :=
  (secVal_eq_iff hx _ hU _ _ _ s hs h).2
    ((exists_section_fibre A a).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.trans
      ha.symm)

lemma fromFibre_bijective {x : X} (hx : ∀ U : Opens X, Nbhd φ e U ↔ x ∈ U)
    (A : EquivEtale X G) : Function.Bijective (fromFibre hx A) := by
  constructor
  · intro a a' h
    obtain ⟨U, hU, s, hs, hp, ha⟩ := exists_section_fibre A a
    obtain ⟨V, hV, t, ht, hq, ha'⟩ := exists_section_fibre A a'
    rw [fromFibre_eq hx A hU s hs hp a ha, fromFibre_eq hx A hV t ht hq a' ha'] at h
    exact Subtype.ext (ha.symm.trans
      (((secVal_eq_iff hx hU hV s hs hp t ht hq).1 h).trans ha'))
  · intro b
    obtain ⟨W, s, hs, h, c, hc, rfl⟩ := exists_lift φ e A b
    have hW : x ∈ W := (hx W).1 ⟨c, hc⟩
    let a : (fibre G x).obj A := ⟨s ⟨x, hW⟩, h _⟩
    refine ⟨a, (fromFibre_eq hx A hW s hs h a rfl).trans ?_⟩
    rw [secVal, ← nbhdElt_eq φ e _ c hc]

/-- If the open sets `U` with `Nbhd φ e U` are the neighbourhoods of `x`, then `φ` is the fibre
functor at `x`. -/
def fibreIsoOfPoint {x : X} (hx : ∀ U : Opens X, Nbhd φ e U ↔ x ∈ U) : fibre G x ≅ φ :=
  NatIso.ofComponents (fun A => (Equiv.ofBijective _ (fromFibre_bijective hx A)).toIso)
    fun {A B} f => by
      ext (a : (fibre G x).obj A)
      obtain ⟨U, hU, s, hs, h, ha⟩ := exists_section_fibre A a
      change fromFibre hx B ((fibre G x).map f a) = φ.map f (fromFibre hx A a)
      rw [fromFibre_eq hx A hU s hs h a ha, fromFibre_eq hx B hU (fn f ∘ s)
        ((continuous_fn f).comp hs) (fun u => (p_fn f _).trans (h u))
        ((fibre G x).map f a) (congrArg (fn f) ha), secVal, secVal, map_map]
      refine map_congr φ (freeOpen_ext fun u => ?_) _
      rw [fn_comp, freeSec_apply, freeSec_apply, one_smul, one_smul]
      rfl

variable (φ)

/-- PqCQM3Pcl6Q-3015 (0:50:15) [prop], all the points: for `X` quasi-sober (every irreducible closed
set has a generic point), each fibre functor of `Top(X, G)`, that is each functor to the sets which
commutes with colimits and finite limits, is isomorphic to the fibre functor at a point of `X`. -/
@[buffalo "PqCQM3Pcl6Q-3015"]
theorem exists_iso_fibre [QuasiSober X] : ∃ x : X, Nonempty (fibre G x ≅ φ) := by
  let t : freeOpen G (⊤ : Opens X) ⟶ ⊤_ (EquivEtale X G) := terminal.from _
  have h1 : IsTerminal (φ.obj (⊤_ _)) := terminalIsTerminal.isTerminalObj φ
  let b : φ.obj (⊤_ (EquivEtale X G)) :=
    (h1.uniqueUpToIso Types.isTerminalPUnit).inv PUnit.unit
  obtain ⟨-, e, -⟩ := jointly_surjective φ (ι := PUnit) (fun _ => t) (fun z => by
    let x := (⊤_ (EquivEtale X G)).p z
    obtain ⟨_, ⟨_⟩⟩ := (fibre_exact_conservative (G := G)).1 x
    have h2 : IsTerminal ((fibre G x).obj (⊤_ _)) := terminalIsTerminal.isTerminalObj (fibre G x)
    have h3 := (Types.isTerminalEquivUnique _ h2).instSubsingleton
    let y : (freeOpen G (⊤ : Opens X)).E := fmk 1 ⟨x, trivial⟩
    exact ⟨⟨⟩, y, congrArg Subtype.val
      (h3.elim ⟨fn t y, (p_fn t y).trans (one_smul G x)⟩ ⟨z, rfl⟩)⟩) b
  obtain ⟨x, hx⟩ := exists_point φ e
  exact ⟨x, ⟨fibreIsoOfPoint hx⟩⟩

end

/-! ## The set of points -/

/-- A fibre functor on `Top(X, G)`: a functor to the category of sets which commutes with small
colimits and with finite limits. -/
structure FibreFunctor (X : Type u) [TopologicalSpace X] (G : Type u) [Group G]
    [MulAction G X] where
  /-- The underlying functor. -/
  functor : EquivEtale X G ⥤ Type u
  finiteLimits : PreservesFiniteLimits functor
  colimits : PreservesColimitsOfSize.{u, u} functor

/-- Two fibre functors are equivalent if they are isomorphic. -/
def isoSetoid (X : Type u) [TopologicalSpace X] (G : Type u) [Group G] [MulAction G X] :
    Setoid (FibreFunctor X G) where
  r φ ψ := Nonempty (φ.functor ≅ ψ.functor)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨α⟩ => ⟨α.symm⟩, fun ⟨α⟩ ⟨β⟩ => ⟨α ≪≫ β⟩⟩

/-- The fibre functor at `x`. -/
def fibreFunctor (G : Type u) [Group G] [MulAction G X] [ContinuousConstSMul G X] (x : X) :
    FibreFunctor X G where
  functor := fibre G x
  finiteLimits := ((fibre_exact_conservative (G := G)).1 x).2.some
  colimits := ((fibre_exact_conservative (G := G)).1 x).1.some

/-- PqCQM3Pcl6Q-3015 (0:50:15) [prop] For `X` sober, `x ↦ ε_x` induces a bijection from the set
`X/G` of the orbits to the set of isomorphism classes of points (fibre functors) of
`Top(X, G)`. -/
@[buffalo "PqCQM3Pcl6Q-3015"]
def pointsEquiv [QuasiSober X] [T0Space X] :
    MulAction.orbitRel.Quotient G X ≃ Quotient (isoSetoid X G) :=
  Equiv.ofBijective
    (Quotient.map' (fibreFunctor G) fun x y h =>
      (nonempty_iso_iff x y).2 (MulAction.mem_orbit_symm.1 (MulAction.orbitRel_apply.1 h)))
    ⟨by
      rintro ⟨x⟩ ⟨y⟩ h
      have h1 : Nonempty (fibre G x ≅ fibre G y) := Quotient.exact' h
      exact Quotient.sound' (MulAction.orbitRel_apply.2
        (MulAction.mem_orbit_symm.1 ((nonempty_iso_iff x y).1 h1))), by
      rintro ⟨φ⟩
      have := φ.finiteLimits
      have := φ.colimits
      obtain ⟨x, hx⟩ := exists_iso_fibre φ.functor
      exact ⟨Quotient.mk'' x, Quotient.sound' hx⟩⟩

end

end Buffalo.Topos.Equivariant
