/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.EquivariantEtale
import Grothendieck.Attr

/-!
# Buffalo, topos theory: `Top(Z, H) ≃ Top(Z, G)/(Z × G/H)`

Let `G` be a discrete group acting on a space `Z` and `H` a subgroup of `G`.

## Main results

* `res`: restriction of the action from `G` to `H`, `Top(Z, G) → Top(Z, H)`;
* `part`: the functor sending an object over `Z × G/H` to its part over `Z × {e}`;
* `contracted`: the contracted product `G ×^H F` of an object `F` of `Top(Z, H)`;
* `localizationEquiv`: `part` is an equivalence `Top(Z, G)/(Z × G/H) ≌ Top(Z, H)`, with
  quasi-inverse `F ↦ G ×^H F`;
* `starIsoRes`: through it, the inverse image of the localization morphism is `res`;
* `actionEquiv`, `BG_over_quotient`: the case of a point, `B_G/(G/H) ≌ B_H` for sets.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 3:01:29, 3:04:38, 3:36:57
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Topology

namespace Buffalo.Topos.Equivariant

open Buffalo.Topos.Part01 Buffalo.Topos.Part02 Buffalo.Topos.Part03 Buffalo.Topos.Etale

noncomputable section

variable {Z : Type u} [TopologicalSpace Z] {G : Type u} [Group G] [MulAction G Z]

/-- An equivariant étale space, with the restricted action of a subgroup `H`. -/
def resObj (H : Subgroup G) (A : EquivEtale Z G) : EquivEtale Z H where
  E := A.E
  p := A.p
  etale := A.etale
  cont h := A.cont h
  equivariant h := A.equivariant h

/-- Restriction of the action of `G` to a subgroup `H`. -/
def res (H : Subgroup G) : EquivEtale Z G ⥤ EquivEtale Z H where
  obj := resObj H
  map {A B} f := homMk (A := resObj H A) (B := resObj H B)
    (fn (A := A) (B := B) f) (continuous_fn (A := A) (B := B) f) (p_fn (A := A) (B := B) f)
    fun h e => fn_smul (A := A) (B := B) f (h : G) e
  map_id _ := rfl
  map_comp _ _ := rfl

variable [ContinuousConstSMul G Z] (H : Subgroup G)

/-- The space `Z × G/H`, with `G/H` discrete. -/
def LocTot (Z : Type u) {G : Type u} [Group G] (H : Subgroup G) : Type u := Σ _ : G ⧸ H, Z

instance : TopologicalSpace (LocTot Z H) := inferInstanceAs (TopologicalSpace (Σ _ : G ⧸ H, Z))

/-- The diagonal action of `G` on `Z × G/H`. -/
instance : MulAction G (LocTot Z H) where
  smul g x := ⟨g • x.1, g • x.2⟩
  one_smul _ := Sigma.ext (one_smul _ _) (heq_of_eq (one_smul _ _))
  mul_smul _ _ _ := Sigma.ext (mul_smul _ _ _) (heq_of_eq (mul_smul _ _ _))

variable (Z) in
/-- The object `Z × G/H` of `Top(Z, G)`, with the diagonal action. -/
def locObj : EquivEtale Z G where
  E := LocTot Z H
  p x := x.2
  etale := sigma_isLocalHomeomorph (fun _ (z : Z) => z) fun _ =>
    (Homeomorph.refl Z).isLocalHomeomorph
  cont g := continuous_sigma fun c =>
    (continuous_sigmaMk (σ := fun _ : G ⧸ H => Z) (i := g • c)).comp (continuous_const_smul g)
  equivariant _ _ := rfl

variable {H}

/-- The component in `G/H` of a point of an object over `Z × G/H`. -/
def coset (A : Over (locObj Z H)) (e : A.left.E) : G ⧸ H := (fn A.hom e : LocTot Z H).1

lemma coset_smul (A : Over (locObj Z H)) (g : G) (e : A.left.E) :
    coset A (g • e) = g • coset A e :=
  congrArg Sigma.fst (fn_smul A.hom g e)

lemma coset_map {A A' : Over (locObj Z H)} (f : A ⟶ A') (e : A.left.E) :
    coset A' (fn f.left e) = coset A e :=
  congrArg (fun k : A.left ⟶ locObj Z H => (fn k e : LocTot Z H).1) (Over.w f)

lemma isOpen_coset (A : Over (locObj Z H)) (c : G ⧸ H) : IsOpen {e : A.left.E | coset A e = c} := by
  have h : IsOpen (Set.range (Sigma.mk (β := fun _ : G ⧸ H => Z) c)) := isOpen_range_sigmaMk
  convert h.preimage (continuous_fn A.hom) using 1
  ext e
  constructor
  · intro he
    exact ⟨(fn A.hom e : LocTot Z H).2, Sigma.ext (Eq.symm he) HEq.rfl⟩
  · rintro ⟨z, hz⟩
    exact (congrArg Sigma.fst hz).symm

lemma subgroup_smul_one (h : H) : (h : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
  rw [MulAction.Quotient.smul_mk]
  exact (QuotientGroup.eq.2 (by simp)).symm

/-- The total space of the part over `Z × {e}` of an object over `Z × G/H`. -/
abbrev PartTot (A : Over (locObj Z H)) : Type u := {e : A.left.E // coset A e = ((1 : G) : G ⧸ H)}

instance (A : Over (locObj Z H)) : MulAction H (PartTot A) where
  smul h e := ⟨(h : G) • e.val, by rw [coset_smul, e.property, subgroup_smul_one]⟩
  one_smul _ := Subtype.ext (one_smul G _)
  mul_smul h h' _ := Subtype.ext (mul_smul (h : G) (h' : G) _)

/-- The part over `Z × {e}` of an object over `Z × G/H`, with the induced action of `H`. -/
def partObj (A : Over (locObj Z H)) : EquivEtale Z H where
  E := PartTot A
  p e := A.left.p e.val
  etale := A.left.etale.comp (isOpen_coset A _).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  cont h := ((A.left.cont h).comp continuous_subtypeVal).subtype_mk _
  equivariant h e := A.left.equivariant h e.val

/-- The inclusion of the part over `Z × {e}`. -/
def partι (A : Over (locObj Z H)) : partObj A ⟶ resObj H A.left :=
  homMk (A := partObj A) (B := resObj H A.left) Subtype.val continuous_subtypeVal
    (fun _ => rfl) fun _ _ => rfl

variable (Z H) in
/-- The functor sending an object of `Top(Z, G)` over `Z × G/H` to its part over `Z × {e}`, an
object of `Top(Z, H)`. -/
def part : Over (locObj Z H) ⥤ EquivEtale Z H where
  obj := partObj
  map {A A'} f := homMk (A := partObj A) (B := partObj A')
    (fun e => ⟨fn f.left e.val, (coset_map f _).trans e.property⟩)
    (((continuous_fn f.left).comp continuous_subtypeVal).subtype_mk _)
    (fun e => p_fn f.left e.val) fun h e => Subtype.ext (fn_smul f.left h e.val)
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## The adjunction with the restriction -/

section Extend

variable (A : Over (locObj Z H)) {B : EquivEtale Z G} (k : partObj A ⟶ resObj H B)

lemma coset_inv_smul {g : G} {e : A.left.E} (hg : (g : G ⧸ H) = coset A e) :
    coset A (g⁻¹ • e) = ((1 : G) : G ⧸ H) := by
  rw [coset_smul, ← hg, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]

/-- A map defined on the part over `Z × {e}`, as a map of sets. -/
abbrev partFn (e : PartTot A) : B.E := fn (A := partObj A) (B := resObj H B) k e

lemma partFn_smul (h : H) (e : PartTot A) : partFn A k (h • e) = (h : G) • partFn A k e :=
  fn_smul (A := partObj A) (B := resObj H B) k h e

/-- The extension to `A` of a map defined on the part over `Z × {e}`. -/
def extendFn (e : A.left.E) : B.E :=
  (coset A e).out • partFn A k
    ⟨(coset A e).out⁻¹ • e, coset_inv_smul A (QuotientGroup.out_eq' _)⟩

lemma extendFn_eq (g : G) (e : A.left.E) (hg : (g : G ⧸ H) = coset A e) :
    extendFn A k e = g • partFn A k ⟨g⁻¹ • e, coset_inv_smul A hg⟩ := by
  have hg' := QuotientGroup.out_eq' (coset A e)
  let h : H := ⟨(coset A e).out⁻¹ * g, QuotientGroup.eq.1 (hg'.trans hg.symm)⟩
  have h1 : (⟨(coset A e).out⁻¹ • e, coset_inv_smul A hg'⟩ : PartTot A) =
      h • ⟨g⁻¹ • e, coset_inv_smul A hg⟩ := Subtype.ext (by
    change _ = ((coset A e).out⁻¹ * g) • g⁻¹ • e
    rw [mul_smul, smul_inv_smul])
  rw [extendFn, h1, partFn_smul, ← mul_smul]
  change ((coset A e).out * ((coset A e).out⁻¹ * g)) • _ = _
  rw [mul_inv_cancel_left]

lemma continuous_extendFn : Continuous (extendFn A k) := by
  rw [continuous_iff_continuousAt]
  intro e
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (coset A e)
  have ho := isOpen_coset A (coset A e)
  have hc : ContinuousOn (extendFn A k) {e' | coset A e' = coset A e} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Set.domRestrict {e' | coset A e' = coset A e} (extendFn A k) = fun e' =>
        g • partFn A k ⟨g⁻¹ • e'.val, coset_inv_smul A (hg.trans e'.property.symm)⟩ :=
      funext fun e' => extendFn_eq A k g e'.val (hg.trans e'.property.symm)
    rw [h]
    exact (B.cont g).comp ((continuous_fn k).comp
      (((A.left.cont g⁻¹).comp continuous_subtypeVal).subtype_mk _))
  exact hc.continuousAt (ho.mem_nhds rfl)

/-- The extension to `A` of an `H`-equivariant map defined on the part over `Z × {e}`. -/
def extend : A.left ⟶ B :=
  homMk (extendFn A k) (continuous_extendFn A k)
    (fun e => by
      rw [extendFn, B.equivariant]
      have h := p_fn (A := partObj A) (B := resObj H B) k
        ⟨(coset A e).out⁻¹ • e, coset_inv_smul A (QuotientGroup.out_eq' _)⟩
      change _ • B.p _ = _
      refine (congrArg _ h).trans ?_
      change _ • A.left.p _ = _
      rw [A.left.equivariant, smul_inv_smul])
    fun g e => by
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (coset A e)
      have hga : ((g * a : G) : G ⧸ H) = coset A (g • e) := by
        rw [coset_smul, ← ha]; rfl
      rw [extendFn_eq A k a e ha, extendFn_eq A k (g * a) (g • e) hga, mul_smul]
      congr 3
      refine Subtype.ext ?_
      change (g * a)⁻¹ • g • e = a⁻¹ • e
      rw [← mul_smul, mul_inv_rev, inv_mul_cancel_right]

lemma extendFn_part (e : PartTot A) : extendFn A k e.val = partFn A k e := by
  rw [extendFn_eq A k 1 e.val e.property.symm, one_smul]
  congr 2
  rw [inv_one, one_smul]

/-- Two morphisms on `A` which agree on the part over `Z × {e}` are equal. -/
lemma ext_of_part {f f' : A.left ⟶ B} (h : ∀ e : PartTot A, fn f e.val = fn f' e.val) :
    f = f' := hom_ext fun e => by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (coset A e)
  have h1 := h ⟨g⁻¹ • e, coset_inv_smul A hg⟩
  rw [fn_smul, fn_smul] at h1
  exact MulAction.injective _ h1

end Extend

/-- Equivariant maps `A → B` for `G` are the `H`-equivariant maps to `B` on the part of `A` over
`Z × {e}`. -/
def extendEquiv (A : Over (locObj Z H)) (B : EquivEtale Z G) :
    (A.left ⟶ B) ≃ (partObj A ⟶ (res H).obj B) where
  toFun f := partι A ≫ (res H).map f
  invFun k := extend A k
  left_inv _ := ext_of_part A fun e => extendFn_part A _ e
  right_inv k := hom_ext (A := partObj A) (B := resObj H B) fun e => extendFn_part A k e

/-! ## The equivalence -/

instance : (part Z H).Faithful where
  map_injective {A A'} _ _ h := Over.OverMorphism.ext (ext_of_part A fun e =>
    congrArg (fun k : partObj A ⟶ partObj A' => (fn k e).val) h)

instance : (part Z H).Full where
  map_surjective {A A'} k := by
    have hw : extend A (k ≫ partι A') ≫ A'.hom = A.hom := by
      refine ext_of_part A fun e => ?_
      change fn A'.hom (extendFn A (k ≫ partι A') e.val) = _
      rw [extendFn_part]
      let e' : PartTot A' := fn (A := partObj A) (B := partObj A') k e
      have h1 : A'.left.p e'.val = A.left.p e.val := p_fn (A := partObj A) (B := partObj A') k e
      exact Sigma.ext (e'.property.trans e.property.symm)
        (heq_of_eq ((p_fn A'.hom e'.val).trans (h1.trans (p_fn A.hom e.val).symm)))
    exact ⟨Over.homMk (extend A (k ≫ partι A')) hw,
      hom_ext (A := partObj A) (B := partObj A') fun e => Subtype.ext (extendFn_part A _ e)⟩

/-! ## Contracted products -/

section Contracted

variable (F : EquivEtale Z H)

/-- The map `(h, g, x) ↦ (g h⁻¹, h x)` on `G × F`. -/
def twist (y : Σ _ : H, FreeTot G F.E) : FreeTot G F.E :=
  ⟨y.2.1 * (y.1 : G)⁻¹, y.1 • y.2.2⟩

/-- The projection `(h, g, x) ↦ (g, x)`. -/
def untwist (y : Σ _ : H, FreeTot G F.E) : FreeTot G F.E := y.2

/-- The total space of the contracted product `G ×^H F`: the quotient of `G × F` by the relation
generated by `(g, x) ~ (g h⁻¹, h x)`. -/
abbrev ContrTot : Type u := Quot (Function.Coequalizer.Rel (untwist F) (twist F))

/-- The class of `(g, x)` in `G ×^H F`. -/
def contrMk (g : G) (x : F.E) : ContrTot F := Quot.mk _ (⟨g, x⟩ : FreeTot G F.E)

omit [ContinuousConstSMul G Z] in
lemma contrMk_smul (g : G) (h : H) (x : F.E) : contrMk F (g * h) x = contrMk F g (h • x) := by
  have := Quot.sound (Function.Coequalizer.Rel.intro (f := untwist F) (g := twist F)
    ⟨h, (⟨g * h, x⟩ : FreeTot G F.E)⟩)
  refine this.trans ?_
  change contrMk F (g * h * (h : G)⁻¹) (h • x) = _
  rw [mul_inv_cancel_right]

omit [ContinuousConstSMul G Z] in
lemma contrMk_surjective (y : ContrTot F) : ∃ g x, contrMk F g x = y := by
  obtain ⟨⟨g, x⟩, rfl⟩ := Quot.exists_rep y
  exact ⟨g, x, rfl⟩

/-- Descent of a map to the contracted product. -/
def contrLift {T : Type*} (f : G → F.E → T) (hf : ∀ g (h : H) x, f (g * h) x = f g (h • x)) :
    ContrTot F → T :=
  Quot.lift (fun y : FreeTot G F.E => f y.1 y.2) (by
    rintro _ _ ⟨h, g, x⟩
    change f g x = f (g * (h : G)⁻¹) (h • x)
    rw [← hf, inv_mul_cancel_right])

instance : MulAction G (ContrTot F) where
  smul g := contrLift F (fun a x => contrMk F (g * a) x) fun a h x => by
    rw [← mul_assoc, contrMk_smul]
  one_smul y := by
    obtain ⟨g, x, rfl⟩ := contrMk_surjective F y
    exact congrArg (fun a => contrMk F a x) (one_mul g)
  mul_smul a b y := by
    obtain ⟨g, x, rfl⟩ := contrMk_surjective F y
    exact congrArg (fun a => contrMk F a x) (mul_assoc a b g)

omit [ContinuousConstSMul G Z] in
lemma smul_contrMk (a g : G) (x : F.E) : a • contrMk F g x = contrMk F (a * g) x := rfl

omit [ContinuousConstSMul G Z] in
lemma continuous_contrMk (g : G) : Continuous (contrMk F g) :=
  continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : G => F.E))

omit [ContinuousConstSMul G Z] in
lemma continuous_contr {T : Type*} [TopologicalSpace T] {f : ContrTot F → T}
    (hf : ∀ g : G, Continuous fun x => f (contrMk F g x)) : Continuous f :=
  isQuotientMap_quot_mk.continuous_iff.2 (continuous_sigma hf)

/-- The structure map `(g, x) ↦ g • p x` of `G × F` over `Z`. -/
def contrP (y : FreeTot G F.E) : Z := y.1 • F.p y.2

omit [ContinuousConstSMul G Z] in
lemma contrP_untwist (y : Σ _ : H, FreeTot G F.E) :
    contrP F (untwist F y) = contrP F (twist F y) := by
  obtain ⟨h, g, x⟩ := y
  change g • F.p x = (g * (h : G)⁻¹) • F.p (h • x)
  rw [F.equivariant, mul_smul]
  exact congrArg (g • ·) (inv_smul_smul (h : G) (F.p x)).symm

lemma isLocalHomeomorph_contrP : IsLocalHomeomorph (contrP F) :=
  sigma_isLocalHomeomorph (fun (g : G) (x : F.E) => g • F.p x) fun g =>
    (Homeomorph.smul (α := Z) g).isLocalHomeomorph.comp F.etale

omit [ContinuousConstSMul G Z] in
lemma continuous_twist : Continuous (twist F) :=
  continuous_sigma fun h => continuous_sigma fun g =>
    (continuous_sigmaMk (σ := fun _ : G => F.E) (i := g * (h : G)⁻¹)).comp (F.cont h)

/-- The contracted product `G ×^H F`, as an equivariant étale space for `G`. -/
def contrObj : EquivEtale Z G where
  E := ContrTot F
  p := Quot.lift (contrP F) (by rintro _ _ ⟨e⟩; exact contrP_untwist F e)
  etale := by
    have h1 : Continuous (untwist F) := continuous_sigma fun _ => continuous_id
    have h2 : IsLocalHomeomorph fun y => contrP F (untwist F y) :=
      sigma_isLocalHomeomorph (fun (_ : H) (y : FreeTot G F.E) => contrP F y)
        fun _ => isLocalHomeomorph_contrP F
    refine quot_isLocalHomeomorph (contrP F) (isLocalHomeomorph_contrP F) (untwist F) (twist F)
      h1 (continuous_twist F) ?_ ?_ (contrP_untwist F)
    · exact (IsLocalHomeomorph.of_comp (g := contrP F) h2 (isLocalHomeomorph_contrP F) h1).isOpenMap
    · refine (IsLocalHomeomorph.of_comp (g := contrP F) ?_ (isLocalHomeomorph_contrP F)
        (continuous_twist F)).isOpenMap
      have : contrP F ∘ twist F = fun y => contrP F (untwist F y) :=
        funext fun y => (contrP_untwist F y).symm
      rw [this]
      exact h2
  cont g := continuous_contr F fun a => continuous_contrMk F (g * a)
  equivariant g y := by
    obtain ⟨a, x, rfl⟩ := contrMk_surjective F y
    exact mul_smul g a (F.p x)

lemma contrObj_p (g : G) (x : F.E) : (contrObj F).p (contrMk F g x) = g • F.p x := rfl

/-- The map `G ×^H F → G/H`. -/
def contrCoset : ContrTot F → G ⧸ H :=
  contrLift F (fun g _ => (g : G ⧸ H)) fun g h _ => QuotientGroup.eq.2 (by simp)

/-- The contracted product `G ×^H F`, over `Z × G/H`. -/
def contracted : Over (locObj Z H) :=
  Over.mk (Y := contrObj F) (homMk (A := contrObj F) (B := locObj Z H)
    (fun y => (⟨contrCoset F y, (contrObj F).p y⟩ : LocTot Z H))
    (continuous_contr F fun g => (continuous_sigmaMk (σ := fun _ : G ⧸ H => Z)
        (i := (g : G ⧸ H))).comp ((continuous_const_smul g).comp F.etale.continuous))
    (fun _ => rfl) fun g y => by
      obtain ⟨a, x, rfl⟩ := contrMk_surjective F y
      exact Sigma.ext rfl (heq_of_eq (mul_smul g a (F.p x))))

/-- The map `x ↦ (1, x)` from `F` to the part of `G ×^H F` over `Z × {e}`. -/
def toContracted : F ⟶ partObj (contracted F) :=
  homMk (B := partObj (contracted F)) (fun x => ⟨contrMk F 1 x, rfl⟩)
    ((continuous_contrMk F 1).subtype_mk _) (fun x => one_smul G (F.p x)) fun h x =>
    Subtype.ext (by
      change contrMk F 1 (h • x) = contrMk F ((h : G) * 1) x
      rw [← contrMk_smul, one_mul, mul_one])

instance : IsIso (toContracted F) := by
  refine (isIso_iff_bijective _).2 ⟨fun x x' h => ?_, ?_⟩
  · have h1 : contrMk F 1 x = contrMk F 1 x' := congrArg Subtype.val h
    classical
    let r : ContrTot F → Option F.E := contrLift F
      (fun g x => if hg : g ∈ H then some ((⟨g, hg⟩ : H) • x) else none) fun g h x => by
        by_cases hg : g ∈ H
        · rw [dite_eq_left hg, dite_eq_left (H.mul_mem hg h.property), ← mul_smul]; rfl
        · rw [dite_eq_right hg,
            dite_eq_right fun hh => hg ((H.mul_mem_cancel_right h.property).1 hh)]
    have h2 : ∀ x, r (contrMk F 1 x) = some x := fun x => by
      change (if hg : (1 : G) ∈ H then some ((⟨1, hg⟩ : H) • x) else none) = _
      rw [dite_eq_left H.one_mem]
      exact congrArg some (one_smul H x)
    exact Option.some_injective _ ((h2 x).symm.trans ((congrArg r h1).trans (h2 x')))
  · rintro ⟨y, hy⟩
    obtain ⟨g, x, rfl⟩ := contrMk_surjective F y
    have hg : g ∈ H := by simpa using QuotientGroup.eq.1 (Eq.symm hy)
    refine ⟨(⟨g, hg⟩ : H) • x, Subtype.ext ?_⟩
    change contrMk F 1 _ = contrMk F g x
    rw [← contrMk_smul, one_mul]

end Contracted

instance : (part Z H).EssSurj where
  mem_essImage F := ⟨contracted F, ⟨(asIso (toContracted F)).symm⟩⟩

instance : (part Z H).IsEquivalence where

variable (Z H) in
/-- PqCQM3Pcl6Q-13017 (3:36:57) [thm] For a discrete group `G` acting by homeomorphisms on a space
`Z` and a subgroup `H`, `Top(Z, G)/(Z × G/H) ≌ Top(Z, H)`, where `G` acts diagonally on `Z × G/H`:
the equivalence sends an object over `Z × G/H` to its part over `Z × {e}` with the induced action
of `H`. (`starIsoRes`: through it, `Top(Z, H) → Top(Z, G)` is the localization morphism.) -/
@[buffalo "PqCQM3Pcl6Q-13017"]
def localizationEquiv : Over (locObj Z H) ≌ EquivEtale Z H := (part Z H).asEquivalence

/-- The object `F` of `Top(Z, H)` is the part over `Z × {e}` of the corresponding object. -/
def counitInv (F : EquivEtale Z H) : F ⟶ partObj ((localizationEquiv Z H).inverse.obj F) :=
  (localizationEquiv Z H).counitIso.inv.app F

instance (F : EquivEtale Z H) : IsIso (counitInv F) :=
  inferInstanceAs (IsIso ((localizationEquiv Z H).counitIso.inv.app F))

lemma counitInv_naturality {F F' : EquivEtale Z H} (f : F ⟶ F') :
    f ≫ counitInv F' = counitInv F ≫ (part Z H).map ((localizationEquiv Z H).inverse.map f) :=
  (localizationEquiv Z H).counitIso.inv.naturality f

/-- The bijection of the adjunction `localizationAdj`. -/
def locHomEquiv (F : EquivEtale Z H) (B : EquivEtale Z G) :
    (((localizationEquiv Z H).inverse.obj F).left ⟶ B) ≃ (F ⟶ (res H).obj B) :=
  (extendEquiv _ B).trans (asIso (counitInv F)).symm.homFromEquiv

lemma locHomEquiv_apply (F : EquivEtale Z H) (B : EquivEtale Z G)
    (f : ((localizationEquiv Z H).inverse.obj F).left ⟶ B) :
    locHomEquiv F B f = counitInv F ≫ partι _ ≫ (res H).map f := rfl

variable (Z H) in
/-- The forgetful functor of `Top(Z, G)/(Z × G/H)` is, through `localizationEquiv`, left adjoint to
the restriction of the action to `H`. -/
def localizationAdj : (localizationEquiv Z H).inverse ⋙ Over.forget _ ⊣ res H :=
  Adjunction.mkOfHomEquiv
    { homEquiv := locHomEquiv
      homEquiv_naturality_left_symm := fun {F F' B} f g => by
        obtain ⟨g, rfl⟩ := (locHomEquiv F' B).surjective g
        rw [Equiv.symm_apply_eq, Equiv.symm_apply_apply, locHomEquiv_apply, locHomEquiv_apply,
          ← Category.assoc, counitInv_naturality]
        rfl
      homEquiv_naturality_right := fun _ _ => rfl }

variable (Z H) in
/-- PqCQM3Pcl6Q-13017 (3:36:57) [thm], the localization morphism: the inverse image `B ↦ B × (Z ×
G/H)` of the localization of `Top(Z, G)` at `Z × G/H` is, through `localizationEquiv`, the
restriction of the action from `G` to `H`. -/
@[buffalo "PqCQM3Pcl6Q-13017"]
def starIsoRes : Over.star (locObj Z H) ⋙ (localizationEquiv Z H).functor ≅ res H :=
  ((localizationEquiv Z H).symm.toAdjunction.comp (Over.forgetAdjStar _)).rightAdjointUniq
    (localizationAdj Z H)

/-! ## The case of a point: sets with an action of `G` -/

section Point

variable {G : Type u} [Group G]

instance : ContinuousConstSMul G PUnit.{u + 1} := ⟨fun _ => continuous_const⟩

lemma discrete_of_point (A : EquivEtale PUnit.{u + 1} G) : DiscreteTopology A.E := by
  refine discreteTopology_iff_isOpen_singleton.2 fun e => ?_
  obtain ⟨φ, he, hφ⟩ := A.etale e
  convert φ.open_source using 1
  ext e'
  exact ⟨fun h => h ▸ he, fun h => φ.injOn h he (Subsingleton.elim _ _)⟩

variable (G) in
/-- The set underlying an equivariant étale space over a point, with its action of `G`. -/
def toAction : EquivEtale PUnit.{u + 1} G ⥤ BG G where
  obj A := Action.ofMulAction G A.E
  map {A B} f :=
    { hom := ↾(fn f)
      comm := fun g => by ext e; exact fn_smul f g e }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A `G`-set, with the discrete topology, as an equivariant étale space over a point. -/
def ofAction (A : BG G) : EquivEtale PUnit.{u + 1} G :=
  letI : TopologicalSpace A.V := ⊥
  haveI : DiscreteTopology A.V := ⟨rfl⟩
  letI : MulAction G A.V := Action.instMulAction A
  { E := A.V
    p := fun _ => PUnit.unit
    etale := isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun e =>
      ⟨{e}, (isOpen_discrete _).mem_nhds rfl, .of_continuous_injective_isOpenMap
        continuous_const (fun x y _ => Subtype.ext (x.property.trans y.property.symm))
        fun _ _ => isOpen_discrete _⟩
    cont := fun _ => continuous_of_discreteTopology
    equivariant := fun _ _ => rfl }

instance : (toAction G).Faithful where
  map_injective {_ _} _ _ h := hom_ext fun e =>
    ConcreteCategory.congr_hom (congrArg Action.Hom.hom h) e

instance : (toAction G).Full where
  map_surjective {A B} k := by
    have := discrete_of_point A
    exact ⟨homMk k.hom continuous_of_discreteTopology (fun _ => rfl)
      fun g e => ConcreteCategory.congr_hom (k.comm g) e, rfl⟩

instance : (toAction G).EssSurj where
  mem_essImage A := ⟨ofAction A, ⟨Action.mkIso (Iso.refl _) fun _ => rfl⟩⟩

instance : (toAction G).IsEquivalence where

/-- PqCQM3Pcl6Q-10889 (3:01:29) [thm], the topoi over a point: `Top(pt, G)` is the category `B_G` of
sets with an action of `G`. -/
def actionEquiv (G : Type u) [Group G] : EquivEtale PUnit.{u + 1} G ≌ BG G :=
  (toAction G).asEquivalence

variable (H : Subgroup G)

/-- The `G`-set `G/H`, with `G` acting by left translations. -/
abbrev quotAction : BG G := Action.ofMulAction G (G ⧸ H)

variable {H}

/-- The fibre over the class `e` of `H` of a `G`-set over `G/H`. -/
abbrev FibreTot (A : Over (quotAction H)) : Type u :=
  {x : A.left.V // A.hom.hom x = ((1 : G) : G ⧸ H)}

instance (A : Over (quotAction H)) : MulAction H (FibreTot A) where
  smul h x := ⟨A.left.ρ (h : G) x.val, by
    have h1 := ConcreteCategory.congr_hom (A.hom.comm (h : G)) x.val
    exact h1.trans ((congrArg (fun c : G ⧸ H => (h : G) • c) x.property).trans
      (subgroup_smul_one h))⟩
  one_smul x := Subtype.ext (@one_smul G A.left.V _ (Action.instMulAction A.left) x.val)
  mul_smul h h' x := Subtype.ext
    (@mul_smul G A.left.V _ (Action.instMulAction A.left).toSemigroupAction (h : G) (h' : G) x.val)

variable (H) in
/-- The functor sending a `G`-set over `G/H` to its fibre over `e`, with the induced action
of `H`. -/
def fibreAction : Over (quotAction H) ⥤ BG H where
  obj A := Action.ofMulAction H (FibreTot A)
  map {A A'} f :=
    { hom := ↾fun x : FibreTot A => (⟨f.left.hom x.val,
        (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (Over.w f)) x.val).trans
          x.property⟩ : FibreTot A')
      comm := fun h => by
        ext (x : FibreTot A)
        have h1 := ConcreteCategory.congr_hom (f.left.comm (h : G)) x.val
        exact Subtype.ext h1 }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (H) in
/-- The object `pt × G/H` of `Top(pt, G)` corresponds to the `G`-set `G/H`. -/
def locObjIso : (toAction G).obj (locObj PUnit.{u + 1} H) ≅ quotAction H :=
  Action.mkIso (Equiv.toIso
    { toFun := fun x : LocTot PUnit.{u + 1} H => x.1
      invFun := fun c => (⟨c, PUnit.unit⟩ : LocTot PUnit.{u + 1} H)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl

variable (H) in
/-- `Top(pt, G)/(pt × G/H)` is the category of `G`-sets over `G/H`. -/
def overActionEquiv : Over (locObj PUnit.{u + 1} H) ≌ Over (quotAction H) :=
  (Over.postEquiv _ (actionEquiv G)).trans (Over.mapIso (locObjIso H))

variable (H) in
/-- The two constructions of the fibre over `e` agree. -/
def fibreActionIso : (overActionEquiv H).functor ⋙ fibreAction H ≅
    part PUnit.{u + 1} H ⋙ toAction H :=
  NatIso.ofComponents (fun _ => Action.mkIso (Iso.refl _) fun _ => rfl) fun _ => rfl

instance : (fibreAction H).IsEquivalence := by
  have : ((overActionEquiv H).functor ⋙ fibreAction H).IsEquivalence :=
    Functor.isEquivalence_of_iso (fibreActionIso H).symm
  exact Functor.isEquivalence_of_comp_left (overActionEquiv H).functor _

/-- PqCQM3Pcl6Q-10889 (3:01:29) [thm] and PqCQM3Pcl6Q-11078 (3:04:38) [prop], the case of the topos
of sets: for a subgroup `H` of a group `G`, `B_G/(G/H) ≌ B_H`, where `G` acts on `G/H` by left
translations; the equivalence sends a `G`-set over `G/H` to its fibre over the class of the unit,
with the induced action of `H`. -/
@[buffalo "PqCQM3Pcl6Q-10889"]
def BG_over_quotient (H : Subgroup G) : Over (quotAction H) ≌ BG H := (fibreAction H).asEquivalence

/-- The restriction functor `B_G → B_H` of the point case is the restriction of actions. -/
def resActionIso (H : Subgroup G) :
    (res H ⋙ toAction H : EquivEtale PUnit.{u + 1} G ⥤ _) ≅
      toAction G ⋙ Action.res (Type u) H.subtype :=
  NatIso.ofComponents (fun _ => Action.mkIso (Iso.refl _) fun _ => rfl) fun _ => rfl

/-- The contracted product `G ×^H F` of a set `F` with an action of `H`, as a `G`-set over
`G/H`. -/
def contractedAction (F : BG H) : Over (quotAction H) :=
  (overActionEquiv H).functor.obj (contracted (ofAction F))

/-- PqCQM3Pcl6Q-11078 (3:04:38) [prop], the case of the topos of sets: the quasi-inverse of the
equivalence `B_G/(G/H) ≌ B_H` sends an `H`-set `F` to the contracted product `G ×^H F` over
`G/H`. -/
@[buffalo "PqCQM3Pcl6Q-11078"]
def BG_over_quotient_inverse (F : BG H) :
    (BG_over_quotient H).inverse.obj F ≅ contractedAction F :=
  (BG_over_quotient H).inverse.mapIso
    (show F ≅ (BG_over_quotient H).functor.obj (contractedAction F) from
      (Action.mkIso (Iso.refl _) fun _ => rfl : F ≅ (toAction H).obj (ofAction F)) ≪≫
        (toAction H).mapIso (asIso (toContracted (ofAction F))) ≪≫
        (fibreActionIso H).symm.app (contracted (ofAction F))) ≪≫
    (BG_over_quotient H).unitIso.symm.app _

end Point

end

end Buffalo.Topos.Equivariant
