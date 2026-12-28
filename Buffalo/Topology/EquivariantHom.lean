/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.EtaleSubobjects
import Grothendieck.Attr

/-!
# Buffalo, topos theory: internal `Hom` and power objects of equivariant sheaves

Let `G` be a discrete group acting on `X`. In the topos `Sh(X, G)` of the étale spaces over `X` with
an action of `G`, the internal `Hom` and the power objects are those of `Sh(X)`, with an action of
`G`: the functor which forgets the action commutes with them. The proof uses its left adjoint
`E ↦ G × E` and the isomorphism `G × (T × M) ≅ (G × T) × M`, `(g, (t, m)) ↦ ((g, t), g m)`.

## Main results

* `prodObj`, `Et.prodObj`: the fibre products over `X`, which are the products of the two topoi;
* `IsHomObj.forget`: the internal `Hom`;
* `IsPowerObj.forget`: the power objects; `isOpen_smul_iff_exists_mono`: the subobjects.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace

namespace Buffalo.Topos.Equivariant

open Buffalo.Topos.Etale Buffalo.Topos.Part03 Buffalo.Topos.Part01

noncomputable section

variable {X : Type u} [TopologicalSpace X] {G : Type u} [Group G] [MulAction G X]

/-! ## Products -/

/-- The fibre product of two spaces over `X`. -/
abbrev FibTot {E F : Type u} (p : E → X) (q : F → X) : Type u := {z : E × F // p z.1 = q z.2}

lemma isLocalHomeomorph_fibTot {E F : Type u} [TopologicalSpace E] [TopologicalSpace F] {p : E → X}
    {q : F → X} (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q) :
    IsLocalHomeomorph fun z : FibTot p q => p z.val.1 :=
  hp.comp (isLocalHomeomorph_pullback p hp.continuous q hq)

/-- The product of two étale spaces over `X`. -/
def etProd (T M : Et (TopCat.of X)) : Et (TopCat.of X) :=
  Et.mk (E := FibTot (X := X) T.proj M.proj) (X := TopCat.of X) (fun z => T.proj z.val.1)
    (isLocalHomeomorph_fibTot (X := X) T.isLocalHomeomorph M.isLocalHomeomorph)

instance fibAct (T M : EquivEtale X G) : MulAction G (FibTot T.p M.p) where
  smul g z := ⟨(g • z.val.1, g • z.val.2),
    (T.equivariant _ _).trans ((congrArg (g • ·) z.property).trans (M.equivariant _ _).symm)⟩
  one_smul _ := Subtype.ext (Prod.ext (one_smul _ _) (one_smul _ _))
  mul_smul _ _ _ := Subtype.ext (Prod.ext (mul_smul _ _ _) (mul_smul _ _ _))

/-- The product of two equivariant étale spaces over `X`. -/
def prodObj (T M : EquivEtale X G) : EquivEtale X G where
  E := FibTot T.p M.p
  p z := T.p z.val.1
  etale := isLocalHomeomorph_fibTot T.etale M.etale
  cont g := (((T.cont g).comp (continuous_fst.comp continuous_subtypeVal)).prodMk
    ((M.cont g).comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _
  equivariant g z := T.equivariant g z.val.1

/-- A point of the product. -/
def pt {T M : EquivEtale X G} (t : T.E) (m : M.E) (h : T.p t = M.p m) : (prodObj T M).E :=
  ⟨(t, m), h⟩

/-- A point of the product, in `Sh(X)`. -/
def ept {T M : Et (TopCat.of X)} (t : T.Tot) (m : M.Tot) (h : T.proj t = M.proj m) :
    (etProd T M).Tot := ⟨(t, m), h⟩

lemma smul_pt {T M : EquivEtale X G} (g : G) (t : T.E) (m : M.E) (h : T.p t = M.p m) :
    g • pt t m h = pt (g • t) (g • m) (by rw [T.equivariant, M.equivariant, h]) := rfl

/-- The product of a morphism and of an object. -/
def prodMap {T T' : EquivEtale X G} (h : T ⟶ T') (M : EquivEtale X G) :
    prodObj T M ⟶ prodObj T' M :=
  homMk (A := prodObj T M) (B := prodObj T' M)
    (fun z => pt (fn h z.val.1) z.val.2 ((p_fn h _).trans z.property))
    ((((continuous_fn h).comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      (continuous_snd.comp continuous_subtypeVal)).subtype_mk _)
    (fun z => p_fn h z.val.1) fun g z => Subtype.ext (Prod.ext (fn_smul h g z.val.1) rfl)

/-- The product of a morphism and of an object, in `Sh(X)`. -/
def etProdMap {T T' : Et (TopCat.of X)} (h : T ⟶ T') (M : Et (TopCat.of X)) :
    etProd T M ⟶ etProd T' M :=
  Et.homMk (E := etProd T M) (E' := etProd T' M)
    (fun z : FibTot (X := X) T.proj M.proj =>
      ept (Et.fn h z.val.1) z.val.2 ((Et.proj_fn h _).trans z.property))
    ((((Et.continuous_fn h).comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      (continuous_snd.comp continuous_subtypeVal)).subtype_mk _)
    fun z => Et.proj_fn h z.val.1

/-- `prodObj T M` is the product of `T` and `M` in `Sh(X, G)`. -/
theorem prodObj_isLimit (T M : EquivEtale X G) :
    ∃ (p₁ : prodObj T M ⟶ T) (p₂ : prodObj T M ⟶ M), (∀ t m h, fn p₁ (pt t m h) = t) ∧
      (∀ t m h, fn p₂ (pt t m h) = m) ∧ Nonempty (IsLimit (BinaryFan.mk p₁ p₂)) := by
  let p₁ : prodObj T M ⟶ T := homMk (A := prodObj T M) (fun z => z.val.1)
    (continuous_fst.comp continuous_subtypeVal) (fun _ => rfl) fun _ _ => rfl
  let p₂ : prodObj T M ⟶ M := homMk (A := prodObj T M) (fun z => z.val.2)
    (continuous_snd.comp continuous_subtypeVal) (fun z => z.property.symm) fun _ _ => rfl
  refine ⟨p₁, p₂, fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨BinaryFan.isLimitMk
    (fun s => homMk (B := prodObj T M) (fun a => pt (fn s.fst a) (fn s.snd a)
      ((p_fn s.fst a).trans (p_fn s.snd a).symm))
      (((continuous_fn s.fst).prodMk (continuous_fn s.snd)).subtype_mk _)
      (fun a => p_fn s.fst a)
      fun g a => Subtype.ext (Prod.ext (fn_smul s.fst g a) (fn_smul s.snd g a)))
    (fun _ => rfl) (fun _ => rfl) fun s m h₁ h₂ => hom_ext (B := prodObj T M) fun a => ?_⟩⟩
  exact Subtype.ext (Prod.ext (congrArg (fun k => fn k a) h₁) (congrArg (fun k => fn k a) h₂))

/-- `etProd T M` is the product of `T` and `M` in `Sh(X)`. -/
theorem etProd_isLimit (T M : Et (TopCat.of X)) :
    ∃ (p₁ : etProd T M ⟶ T) (p₂ : etProd T M ⟶ M), (∀ t m h, Et.fn p₁ (ept t m h) = t) ∧
      (∀ t m h, Et.fn p₂ (ept t m h) = m) ∧ Nonempty (IsLimit (BinaryFan.mk p₁ p₂)) := by
  let p₁ : etProd T M ⟶ T := Et.homMk (E := etProd T M)
    (fun z : FibTot (X := X) T.proj M.proj => z.val.1)
    (continuous_fst.comp continuous_subtypeVal) (fun _ => rfl)
  let p₂ : etProd T M ⟶ M := Et.homMk (E := etProd T M)
    (fun z : FibTot (X := X) T.proj M.proj => z.val.2)
    (continuous_snd.comp continuous_subtypeVal) (fun z => z.property.symm)
  refine ⟨p₁, p₂, fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨BinaryFan.isLimitMk
    (fun s => Et.homMk (E' := etProd T M) (fun a => ept (Et.fn s.fst a) (Et.fn s.snd a)
      ((Et.proj_fn s.fst a).trans (Et.proj_fn s.snd a).symm))
      (((Et.continuous_fn s.fst).prodMk (Et.continuous_fn s.snd)).subtype_mk _)
      (fun a => Et.proj_fn s.fst a))
    (fun _ => rfl) (fun _ => rfl) fun s m h₁ h₂ => Et.hom_ext (E' := etProd T M) fun a => ?_⟩⟩
  exact Subtype.ext (Prod.ext (congrArg (fun k => Et.fn k a) h₁)
    (congrArg (fun k => Et.fn k a) h₂))

/-! ## The free action and the products -/

variable [ContinuousConstSMul G X]

/-- The morphism `G × (T × M) ⟶ (G × T) × M`, `(g, (t, m)) ↦ ((g, t), g m)`. -/
def frob (T : Et (TopCat.of X)) (M : EquivEtale X G) :
    freeObj G (etProd T ((forgetAct X G).obj M)) ⟶ prodObj (freeObj G T) M :=
  (freeEquiv _ _).symm (Et.homMk (E := etProd T ((forgetAct X G).obj M))
    (E' := (forgetAct X G).obj (prodObj (freeObj G T) M))
    (fun z : FibTot (X := X) T.proj M.p => pt (T := freeObj G T)
      (⟨1, z.val.1⟩ : FreeTot G T.Tot) z.val.2 ((one_smul G (T.proj z.val.1 : X)).trans z.property))
    ((((continuous_sigmaMk (σ := fun _ : G => T.Tot)).comp
      (continuous_fst.comp continuous_subtypeVal)).prodMk
        (continuous_snd.comp continuous_subtypeVal)).subtype_mk _)
    fun z => one_smul G (T.proj z.val.1 : X))

lemma fn_frob (T : Et (TopCat.of X)) (M : EquivEtale X G) (g : G) (t : T.Tot) (m : M.E)
    (h : T.proj t = M.p m) (h' : g • (T.proj t : X) = M.p (g • m)) :
    fn (frob T M) (⟨g, ept (M := (forgetAct X G).obj M) t m h⟩ : FreeTot G _) =
      pt (T := freeObj G T) (⟨g, t⟩ : FreeTot G T.Tot) (g • m) h' :=
  Subtype.ext (Prod.ext (Sigma.ext (mul_one g) HEq.rfl) rfl)

omit [ContinuousConstSMul G X] in
lemma proj_smul {T : Et (TopCat.of X)} {M : EquivEtale X G} {t : T.Tot} {m : M.E}
    (h : T.proj t = M.p m) (g : G) : g • (T.proj t : X) = M.p (g • m) := by
  rw [M.equivariant]
  exact congrArg _ h

lemma exists_frob (T : Et (TopCat.of X)) (M : EquivEtale X G) (z : (prodObj (freeObj G T) M).E) :
    ∃ (g : G) (t : T.Tot) (m : M.E) (h : T.proj t = M.p m),
      z = pt (T := freeObj G T) (⟨g, t⟩ : FreeTot G T.Tot) (g • m) (proj_smul h g) := by
  obtain ⟨⟨⟨g, t⟩, m⟩, h⟩ := z
  have h1 : (T.proj t : X) = M.p (g⁻¹ • m) := by
    rw [M.equivariant, eq_inv_smul_iff]
    exact h
  exact ⟨g, t, g⁻¹ • m, h1, Subtype.ext (Prod.ext rfl (smul_inv_smul g m).symm)⟩

instance (T : Et (TopCat.of X)) (M : EquivEtale X G) : IsIso (frob T M) := by
  refine (isIso_iff_bijective _).2 ⟨?_, fun z => ?_⟩
  · rintro ⟨g, ⟨⟨t, (m : M.E)⟩, h⟩⟩ ⟨g', ⟨⟨t', (m' : M.E)⟩, h'⟩⟩ H
    have H' := (fn_frob T M g t m h (proj_smul h g)).symm.trans
      (H.trans (fn_frob T M g' t' m' h' (proj_smul h' g')))
    have h1 := congrArg (fun z : (prodObj (freeObj G T) M).E => z.val.1) H'
    obtain ⟨rfl, h2⟩ := Sigma.ext_iff.1 h1
    obtain rfl : t = t' := eq_of_heq h2
    have h3 : g • m = g • m' := congrArg (fun z : (prodObj (freeObj G T) M).E => z.val.2) H'
    obtain rfl : m = m' := smul_left_cancel g h3
    rfl
  · obtain ⟨g, t, m, h, rfl⟩ := exists_frob T M z
    exact ⟨_, fn_frob T M g t m h (proj_smul h g)⟩

/-! ## The internal `Hom` -/

omit [ContinuousConstSMul G X] in
/-- `H`, with the evaluation `ev : H × M ⟶ N`, is the internal `Hom(M, N)` of `Sh(X, G)`: every
morphism `T × M ⟶ N` comes from a unique morphism `T ⟶ H`. -/
def IsHomObj {M N H : EquivEtale X G} (ev : prodObj H M ⟶ N) : Prop :=
  ∀ (T : EquivEtale X G) (f : prodObj T M ⟶ N), ∃! h : T ⟶ H, prodMap h M ≫ ev = f

/-- `H`, with the evaluation `ev : H × M ⟶ N`, is the internal `Hom(M, N)` of `Sh(X)`. -/
def IsEtHomObj {M N H : Et (TopCat.of X)} (ev : etProd H M ⟶ N) : Prop :=
  ∀ (T : Et (TopCat.of X)) (f : etProd T M ⟶ N), ∃! h : T ⟶ H, etProdMap h M ≫ ev = f

/-- URU5jgTvjhU-36307 (10:05:07) [prop] The internal `Hom` of `Sh(X, G)` is computed in `Sh(X)`,
with the induced action of `G`: if `H`, with `ev : H × M ⟶ N`, is the internal `Hom(M, N)` in
`Sh(X, G)`, then, forgetting the actions, `H` is the internal `Hom(M, N)` in `Sh(X)`. The action of
`G` on `H` is the one induced by those of `M` and `N`: `ev(g h, g m) = g ev(h, m)`, see
`IsHomObj.smul_ev`. -/
@[buffalo "URU5jgTvjhU-36307"]
theorem IsHomObj.forget {M N H : EquivEtale X G} {ev : prodObj H M ⟶ N} (hH : IsHomObj ev) :
    IsEtHomObj (M := (forgetAct X G).obj M) (N := (forgetAct X G).obj N)
      (H := (forgetAct X G).obj H) ((forgetAct X G).map ev) := by
  intro T f
  let f₁ : freeObj G (etProd T ((forgetAct X G).obj M)) ⟶ N := (freeEquiv _ _).symm f
  let f' : prodObj (freeObj G T) M ⟶ N := inv (frob T M) ≫ f₁
  have hf' : ∀ z, fn f' (fn (frob T M) z) = fn f₁ z := fun z =>
    congrArg (fun k => fn k z) (IsIso.hom_inv_id_assoc (frob T M) f₁)
  have hf₁ : ∀ z, fn f₁ (⟨1, z⟩ : FreeTot G _) = Et.fn f z := fun z =>
    one_smul (α := N.E) G (Et.fn f z)
  obtain ⟨h, hh, hu⟩ := hH (freeObj G T) f'
  refine ⟨freeEquiv T H h, ?_, fun k hk => ?_⟩
  · refine Et.hom_ext (E := etProd T ((forgetAct X G).obj M)) ?_
    rintro ⟨⟨t, (m : M.E)⟩, hz⟩
    have h1 := (hf' (⟨1, ept (M := (forgetAct X G).obj M) t m hz⟩ : FreeTot G _)).trans (hf₁ _)
    rw [fn_frob T M 1 t m hz (proj_smul hz 1), ← hh] at h1
    refine Eq.trans (congrArg (fn ev) ?_) h1
    exact Subtype.ext (Prod.ext rfl (one_smul (α := M.E) G m).symm)
  · refine (Equiv.symm_apply_eq _).1 (hu _ ?_)
    refine hom_ext (A := prodObj (freeObj G T) M) fun z => ?_
    obtain ⟨g, t, m, hz, rfl⟩ := exists_frob T M z
    have h1 : fn ev (pt (T := H) (Et.fn k t) m ((Et.proj_fn k t).trans hz)) =
        Et.fn f (ept (M := (forgetAct X G).obj M) t m hz) :=
      congrArg (fun k => Et.fn k (ept (M := (forgetAct X G).obj M) t m hz)) hk
    have h2 := hf' (⟨g, ept (M := (forgetAct X G).obj M) t m hz⟩ : FreeTot G _)
    rw [fn_frob T M g t m hz (proj_smul hz g)] at h2
    refine Eq.trans ?_ h2.symm
    refine Eq.trans ?_ (congrArg (g • ·) h1)
    exact fn_smul ev g (pt (T := H) (Et.fn k t) m ((Et.proj_fn k t).trans hz))

omit [ContinuousConstSMul G X] in
/-- The action of `G` on the internal `Hom` is determined by those of `M` and `N`. -/
lemma IsHomObj.smul_ev {M N H : EquivEtale X G} (ev : prodObj H M ⟶ N) (g : G) (h : H.E) (m : M.E)
    (e : H.p h = M.p m) (e' : H.p (g • h) = M.p (g • m)) :
    fn ev (pt (g • h) (g • m) e') = g • fn ev (pt h m e) := fn_smul ev g (pt h m e)

/-! ## The power objects -/

omit [ContinuousConstSMul G X] in
/-- The subobjects of an equivariant étale space are the open subsets which are stable under `G`. -/
theorem isOpen_smul_iff_exists_mono [ContinuousConstSMul G X] {A : EquivEtale X G} (S : Set A.E) :
    (IsOpen S ∧ ∀ (g : G), ∀ a ∈ S, g • a ∈ S) ↔
      ∃ (B : EquivEtale X G) (i : B ⟶ A), Mono i ∧ Set.range (fn i) = S := by
  constructor
  · rintro ⟨hS, hG⟩
    let B : EquivEtale X G :=
      { E := S
        act := { smul := fun g a => ⟨g • a.val, hG g _ a.property⟩
                 one_smul := fun a => Subtype.ext (one_smul _ _)
                 mul_smul := fun _ _ a => Subtype.ext (mul_smul _ _ _) }
        p := fun a => A.p a.val
        etale := A.etale.comp hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph
        cont := fun g => ((A.cont g).comp continuous_subtypeVal).subtype_mk _
        equivariant := fun g a => A.equivariant g a.val }
    let i : B ⟶ A := homMk (A := B) (fun a => a.val) continuous_subtypeVal (fun _ => rfl)
      fun _ _ => rfl
    refine ⟨B, i, ⟨fun u w huw => hom_ext (B := B) fun e => Subtype.ext ?_⟩, Subtype.range_val⟩
    exact congrArg (fun k => fn k e) huw
  · rintro ⟨B, i, -, rfl⟩
    refine ⟨(isLocalHomeomorph_fn i).isOpenMap.isOpen_range, ?_⟩
    rintro g _ ⟨b, rfl⟩
    exact ⟨g • b, fn_smul i g b⟩

omit [ContinuousConstSMul G X] in
/-- `P`, with a subobject `mem` of `P × M`, is the power object `P(M)` of `Sh(X, G)`: every
subobject of `T × M` is the inverse image of `mem` by a unique morphism `T ⟶ P`. The subobjects are
the open subsets stable under `G`. -/
def IsPowerObj {M P : EquivEtale X G} (mem : Set (prodObj P M).E) : Prop :=
  (IsOpen mem ∧ ∀ (g : G), ∀ z ∈ mem, g • z ∈ mem) ∧
    ∀ (T : EquivEtale X G) (S : Set (prodObj T M).E), IsOpen S → (∀ (g : G), ∀ z ∈ S, g • z ∈ S) →
      ∃! h : T ⟶ P, fn (prodMap h M) ⁻¹' mem = S

/-- `P`, with a subobject `mem` of `P × M`, is the power object `P(M)` of `Sh(X)`; the subobjects
are the open subsets. -/
def IsEtPowerObj {M P : Et (TopCat.of X)} (mem : Set (etProd P M).Tot) : Prop :=
  IsOpen mem ∧ ∀ (T : Et (TopCat.of X)) (S : Set (etProd T M).Tot), IsOpen S →
    ∃! h : T ⟶ P, Et.fn (etProdMap h M) ⁻¹' mem = S

/-- URU5jgTvjhU-36307 (10:05:07) [prop] The power objects of `Sh(X, G)` are computed in `Sh(X)`,
with the induced action of `G`: if `P`, with `mem ⊂ P × M`, is the power object of `M` in
`Sh(X, G)`, then, forgetting the actions, it is the power object of `M` in `Sh(X)`. -/
@[buffalo "URU5jgTvjhU-36307"]
theorem IsPowerObj.forget {M P : EquivEtale X G} {mem : Set (prodObj P M).E}
    (hP : IsPowerObj mem) : IsEtPowerObj (M := (forgetAct X G).obj M) (P := (forgetAct X G).obj P)
      mem := by
  refine ⟨hP.1.1, fun T S hS => ?_⟩
  let S₁ : Set (freeObj G (etProd T ((forgetAct X G).obj M))).E :=
    {z : FreeTot G (etProd T ((forgetAct X G).obj M)).Tot | z.2 ∈ S}
  have hS₁ : IsOpen S₁ := isOpen_sigma_iff.2 fun _ => hS
  let S' : Set (prodObj (freeObj G T) M).E := fn (frob T M) '' S₁
  have hb := (isIso_iff_bijective (frob T M)).1 inferInstance
  have hS' : IsOpen S' := (isLocalHomeomorph_fn (frob T M)).isOpenMap _ hS₁
  have key : ∀ (g : G) (t : T.Tot) (m : M.E) (hz : T.proj t = M.p m),
      pt (T := freeObj G T) (⟨g, t⟩ : FreeTot G T.Tot) (g • m) (proj_smul hz g) ∈ S' ↔
        ept (M := (forgetAct X G).obj M) t m hz ∈ S := fun g t m hz => by
    rw [← fn_frob T M g t m hz (proj_smul hz g)]
    exact hb.1.mem_set_image
  obtain ⟨h, hh, hu⟩ := hP.2 (freeObj G T) S' hS' (by
    rintro g _ ⟨⟨g', z⟩, hz, rfl⟩
    exact ⟨(⟨g * g', z⟩ : FreeTot G _), hz, fn_smul (frob T M) g (⟨g', z⟩ : FreeTot G _)⟩)
  refine ⟨freeEquiv T P h, ?_, fun k hk => ?_⟩
  · ext ⟨⟨t, (m : M.E)⟩, hz⟩
    refine Iff.trans ?_ (key 1 t m hz)
    rw [← hh]
    refine iff_of_eq (congrArg (· ∈ mem) ?_)
    exact Subtype.ext (Prod.ext rfl (one_smul (α := M.E) G m).symm)
  · refine (Equiv.symm_apply_eq _).1 (hu _ ?_)
    ext z
    obtain ⟨g, t, m, hz, rfl⟩ := exists_frob T M z
    rw [key g t m hz, ← hk]
    have h2 : ∀ (g : G) (z : (prodObj P M).E), g • z ∈ mem ↔ z ∈ mem := fun g z =>
      ⟨fun h => by simpa using hP.1.2 g⁻¹ _ h, hP.1.2 g z⟩
    exact h2 g (pt (T := P) (Et.fn k t) m ((Et.proj_fn k t).trans hz))

end

end Buffalo.Topos.Equivariant
