/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.TensorDirectFactor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.LocalPredicate
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the sections of a tensor product of sheaves of modules

For sheaves of modules `M` and `A` on a ringed space `(X, k)`, the sheaf `M ⊗_k A` is the sheaf
associated with `U ↦ M(U) ⊗_{k(U)} A(U)`. We give an example on the real line where the morphism
`M(X) ⊗_{k(X)} A(X) → (M ⊗_k A)(X)` is neither injective nor surjective. All the sheaves are direct
images: for a continuous map `p : Y → X`, let `F_p(U)` be the ring of the locally constant functions
`p⁻¹(U) → ℤ`. We take `k = F_id`, `M = F_i` and `A = F_p`, where `i` is the inclusion of `{1, 2}`,
and `p : ℝ ⊔ {pt} → ℝ` is `x ↦ x²` on `ℝ` and sends `pt` to `2`.

## Main results

* `locConst`, `locConst_isSheaf`: the sheaf `F_p`;
* `tensor_sections_not_injective`, `tensor_sections_not_surjective`: the example.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite

namespace Buffalo.Topos.Tensor

noncomputable section

variable {X : TopCat.{0}} {Y : Type} [TopologicalSpace Y] (p : C(Y, X))

/-- The inverse image of an open set. -/
abbrev PreTot (U : Opens X) : Type := {y : Y // p y ∈ U}

/-- The inclusion of the inverse images. -/
def preIncl {U V : Opens X} (h : V ≤ U) : C(PreTot p V, PreTot p U) where
  toFun y := ⟨y.val, h y.property⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

/-- The presheaf of rings `U ↦ {locally constant functions p⁻¹(U) → ℤ}`. As `ℤ` is discrete, these
are the continuous functions. -/
def locConst : X.Presheaf CommRingCat.{0} where
  obj U := CommRingCat.of C(PreTot p U.unop, ℤ)
  map f := CommRingCat.ofHom
    { toFun := fun a => a.comp (preIncl p (leOfHom f.unop))
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-- `locConst p` is the direct image of the sheaf of the continuous functions with values in `ℤ`. -/
def locConstIso : locConst p ⋙ forget CommRingCat ≅
    ((TopCat.Sheaf.pushforward _ (TopCat.ofHom p : TopCat.of Y ⟶ X)).obj
      (TopCat.sheafToTop (X := TopCat.of Y) (TopCat.of ℤ))).obj :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun a : C(PreTot p U.unop, ℤ) => TopCat.ofHom a
      invFun := fun a => TopCat.Hom.hom a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl

/-- The rings of locally constant functions on the inverse images form a sheaf. -/
theorem locConst_isSheaf : (locConst p).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat) _).2
    (TopCat.Presheaf.isSheaf_of_iso (locConstIso p).symm
      (ObjectProperty.FullSubcategory.property _))

variable (X) in
/-- The sheaf `k` of the locally constant functions on `X`. -/
abbrev baseRing : X.Presheaf CommRingCat.{0} := locConst (ContinuousMap.id X)

/-- The structure of `k`-algebra of `locConst p`. -/
def algMap : baseRing X ⟶ locConst p where
  app U := CommRingCat.ofHom
    { toFun := fun f => f.comp
        ⟨fun y : PreTot p U.unop => (⟨p y.val, y.property⟩ : PreTot (ContinuousMap.id X) U.unop),
          (p.continuous.comp continuous_subtypeVal).subtype_mk _⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-- The presheaf of `k`-modules underlying the `k`-algebra `locConst p`. -/
def algModule : PresheafOfModulesOfCommRing.{0} (baseRing X) :=
  (PresheafOfModules.restrictScalars (Functor.whiskerRight (algMap p)
    (forget₂ CommRingCat RingCat))).obj (PresheafOfModules.unit _)

/-- `locConst p` is a sheaf of `k`-modules. -/
theorem algModule_isSheaf :
    IsSheafOfModules (Opens.grothendieckTopology X) (algModule p) := by
  refine (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab)).2 ?_
  exact (Presheaf.isSheaf_iff_isSheaf_forget (Opens.grothendieckTopology X) (locConst p)
    (forget CommRingCat)).1 (locConst_isSheaf p)

variable {Z : Type} [TopologicalSpace Z] (q : C(Z, X))

/-- The presheaf of abelian groups `U ↦ F_p(U) ⊗_{k(U)} F_q(U)`. -/
abbrev tensorPresheaf : X.Presheaf Ab.{0} :=
  (PresheafOfModules.toPresheaf _).obj (algModule p ⊗ algModule q)

/-- The element `m ⊗ a`. -/
def tm {U : Opens X} (m : C(PreTot p U, ℤ)) (a : C(PreTot q U, ℤ)) :
    (tensorPresheaf p q).obj (op U) :=
  TensorProduct.tmul ((baseRing X).obj (op U)) (M := (algModule p).obj (op U))
    (N := (algModule q).obj (op U)) m a

lemma map_tm {U V : Opens X} (h : V ≤ U) (m : C(PreTot p U, ℤ)) (a : C(PreTot q U, ℤ)) :
    (tensorPresheaf p q).map (homOfLE h).op (tm p q m a) =
      tm p q (m.comp (preIncl p h)) (a.comp (preIncl q h)) := rfl

lemma tm_induction {U : Opens X} {C : (tensorPresheaf p q).obj (op U) → Prop}
    (ht : ∀ m a, C (tm p q m a)) (ha : ∀ x y, C x → C y → C (x + y)) (x) : C x :=
  TensorProduct.inductionOn (motive := C) x ht ha

/-- The additive map `m ⊗ a ↦ m(y) a(z)`, for `y ∈ p⁻¹(U)` and `z ∈ q⁻¹(U)` whose images are not
separated by the sections of `k` over `U`. -/
def val {U : Opens X} (y : PreTot p U) (z : PreTot q U)
    (h : ∀ f : C(PreTot (ContinuousMap.id X) U, ℤ), f ⟨p y.val, y.property⟩ =
      f ⟨q z.val, z.property⟩) : (tensorPresheaf p q).obj (op U) →+ ℤ :=
  TensorProduct.liftAddHom (R := (baseRing X).obj (op U)) (M := (algModule p).obj (op U))
    (N := (algModule q).obj (op U))
    (AddMonoidHom.mk' (fun m : C(PreTot p U, ℤ) =>
      (AddMonoidHom.mk' (fun a : C(PreTot q U, ℤ) => m y * a z) fun _ _ => mul_add _ _ _))
      fun _ _ => AddMonoidHom.ext fun _ => add_mul _ _ _)
    fun (r : C(PreTot (ContinuousMap.id X) U, ℤ)) (m : C(PreTot p U, ℤ))
      (a : C(PreTot q U, ℤ)) => by
      have key : ∀ s t u w : ℤ, s = t → s * u * w = u * (t * w) := fun s t u w hst => by
        rw [hst, mul_comm t u, mul_assoc]
      exact key _ _ _ _ (h r)

lemma val_tm {U : Opens X} (y : PreTot p U) (z : PreTot q U) (h) (m : C(PreTot p U, ℤ))
    (a : C(PreTot q U, ℤ)) : val p q y z h (tm p q m a) = m y * a z := rfl

/-! ## The example -/

/-- The real line. -/
abbrev line : TopCat.{0} := TopCat.of ℝ

/-- The inclusion of the two points `1` and `2` in the line. -/
def twoPoints : C(Bool, line) := ⟨fun b => (if b then 2 else 1 : ℝ), continuous_of_discreteTopology⟩

/-- The map `ℝ ⊔ {pt} → ℝ` which is `x ↦ x²` on `ℝ` and which sends `pt` to `2`. -/
def squareMap : C(ℝ ⊕ Unit, line) :=
  ⟨Sum.elim (fun x : ℝ => (x ^ 2 : ℝ)) fun _ => (2 : ℝ),
    continuous_sumElim.2 ⟨by fun_prop, continuous_const⟩⟩

/-- The morphism `M(U) ⊗_{k(U)} A(U) → (M ⊗_k A)(U)`, for `M = locConst twoPoints` and
`A = locConst squareMap`: the sheaf `M ⊗_k A` is the sheaf associated with the presheaf
`U ↦ M(U) ⊗_{k(U)} A(U)`. -/
abbrev toTensorSheaf (U : Opens line) :=
  (toSheafify (Opens.grothendieckTopology line) (tensorPresheaf twoPoints squareMap)).app (op U)

/-- The function on `{1, 2}` with values `1` at `1` and `0` at `2`. -/
def atOne (U : Opens line) : C(PreTot twoPoints U, ℤ) :=
  ⟨fun y => if y.val then 0 else 1, continuous_of_discreteTopology⟩

/-- The function on `ℝ ⊔ {pt}` with values `1` at `pt` and `0` on `ℝ`. -/
def atPt (U : Opens line) : C(PreTot squareMap U, ℤ) :=
  ⟨fun y => Sum.elim (fun _ : ℝ => (0 : ℤ)) (fun _ => 1) y.val,
    (continuous_sumElim.2 ⟨continuous_const, continuous_const⟩).comp continuous_subtypeVal⟩

/-- A locally constant function on the line is constant. -/
lemma const_of_connected {W : Type} [TopologicalSpace W] [PreconnectedSpace W] (f : C(W, ℤ))
    (x y : W) : f x = f y := f.continuous.isConst_of_preconnectedSpace x y

lemma compl_sup (a b : ℝ) (h : a ≠ b) :
    (⊤ : Opens line) ≤
      (⟨{a}ᶜ, isOpen_compl_singleton⟩ : Opens ℝ) ⊔ ⟨{b}ᶜ, isOpen_compl_singleton⟩ :=
  fun x _ => by
    by_cases hx : x = a
    · exact .inr fun h' => h (hx.symm.trans h')
    · exact .inl hx

lemma base_const {y : ℝ} {z : ℝ} (hy hz)
    (f : C(PreTot (ContinuousMap.id line) ⊤, ℤ)) : f ⟨y, hy⟩ = f ⟨z, hz⟩ :=
  const_of_connected (f.comp ⟨fun x : ℝ => (⟨x, trivial⟩ : PreTot (ContinuousMap.id line) ⊤),
    continuous_id.subtype_mk _⟩) y z

/-- The sheaf of abelian groups underlying `M ⊗_k A`. -/
abbrev tensorSheaf : TopCat.Sheaf Ab.{0} line :=
  (presheafToSheaf (Opens.grothendieckTopology line) Ab).obj (tensorPresheaf twoPoints squareMap)

lemma toTensorSheaf_naturality {U V : Opens line} (h : V ≤ U)
    (x : (tensorPresheaf twoPoints squareMap).obj (op U)) :
    tensorSheaf.obj.map (homOfLE h).op (toTensorSheaf U x) =
      toTensorSheaf V ((tensorPresheaf twoPoints squareMap).map (homOfLE h).op x) :=
  (ConcreteCategory.congr_hom ((toSheafify (Opens.grothendieckTopology line)
    (tensorPresheaf twoPoints squareMap)).naturality (homOfLE h).op) x).symm

lemma atOne_eq_zero {V : Opens line} (hV : (1 : ℝ) ∉ V) : atOne V = 0 := by
  ext ⟨b, hb⟩
  rcases b with _ | _
  · exact absurd hb hV
  · rfl

lemma atPt_eq_zero {V : Opens line} (hV : (2 : ℝ) ∉ V) : atPt V = 0 := by
  ext ⟨b, hb⟩
  rcases b with _ | _
  · rfl
  · exact absurd hb hV

lemma zero_tm {U : Opens line} (a) : tm twoPoints squareMap (U := U) 0 a = 0 :=
  TensorProduct.zero_tmul _ _

lemma tm_zero {U : Opens line} (a) : tm twoPoints squareMap (U := U) a 0 = 0 :=
  TensorProduct.tmul_zero _ _

/-- URU5jgTvjhU-19999 (5:33:19) [cex], first part: `M(X) ⊗_{k(X)} A(X) → (M ⊗_k A)(X)` is in general
not injective. Here `X` is the real line, `k`, `M` and `A` are the sheaves of the locally constant
functions with values in `ℤ` on the inverse images by the identity, by the inclusion of `{1, 2}`,
and by `squareMap`; they are sheaves by `locConst_isSheaf` and `algModule_isSheaf`. -/
@[buffalo "URU5jgTvjhU-19999"]
theorem tensor_sections_not_injective : ¬ Function.Injective (toTensorSheaf ⊤) := by
  intro hinj
  let x := tm twoPoints squareMap (atOne ⊤) (atPt ⊤)
  have hx : x = 0 := by
    refine hinj ((TopCat.Sheaf.eq_of_locally_eq₂ tensorSheaf (homOfLE le_top) (homOfLE le_top)
      (compl_sup 1 2 (by norm_num)) _ _ ?_ ?_).trans (map_zero _).symm)
    · rw [toTensorSheaf_naturality, map_tm]
      have h : (atOne ⊤).comp (preIncl twoPoints (le_top : (⟨({1} : Set ℝ)ᶜ,
          isOpen_compl_singleton⟩ : Opens line) ≤ ⊤)) = 0 :=
        atOne_eq_zero (V := ⟨({1} : Set ℝ)ᶜ, isOpen_compl_singleton⟩) fun h => h rfl
      rw [h, zero_tm, map_zero, map_zero]
    · rw [toTensorSheaf_naturality, map_tm]
      have h : (atPt ⊤).comp (preIncl squareMap (le_top : (⟨({2} : Set ℝ)ᶜ,
          isOpen_compl_singleton⟩ : Opens line) ≤ ⊤)) = 0 :=
        atPt_eq_zero (V := ⟨({2} : Set ℝ)ᶜ, isOpen_compl_singleton⟩) fun h => h rfl
      rw [h, tm_zero, map_zero, map_zero]
  have h1 := congrArg (val twoPoints squareMap (U := ⊤) ⟨false, trivial⟩ ⟨.inr (), trivial⟩
    fun f => base_const _ _ f) hx
  rw [val_tm, map_zero] at h1
  exact one_ne_zero h1

/-- The points with positive square. -/
def posOpen : Opens line := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩

/-- The set of the `x > 0` in the inverse image of `{x > 0}` by `squareMap`. -/
def posSet : Set (PreTot squareMap posOpen) := {y | ∃ x : ℝ, 0 < x ∧ y.val = .inl x}

lemma isClopen_posSet : IsClopen posSet := by
  have h1 : posSet = Subtype.val ⁻¹' (Sum.inl '' Set.Ioi (0 : ℝ) : Set (ℝ ⊕ Unit)) := by
    ext y
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
  have h2 : posSetᶜ = Subtype.val ⁻¹' (Sum.inl '' Set.Iio (0 : ℝ) ∪ Set.range Sum.inr :
      Set (ℝ ⊕ Unit)) := by
    ext ⟨y, hy⟩
    rcases y with x | ⟨⟩
    · have hx : x ≠ 0 := by
        rintro rfl
        exact lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < 0 ^ 2 from hy))
      constructor
      · intro h
        exact .inl ⟨x, lt_of_le_of_ne (not_lt.1 fun h' => h ⟨x, h', rfl⟩) hx, rfl⟩
      · rintro (⟨x', hx', h⟩ | ⟨_, h⟩)
        · obtain rfl := Sum.inl.inj h
          rintro ⟨x'', hx'', h''⟩
          obtain rfl := Sum.inl.inj h''
          exact lt_asymm hx' hx''
        · cases h
    · exact ⟨fun _ => .inr ⟨(), rfl⟩, fun _ ⟨_, _, h⟩ => by cases h⟩
  refine ⟨⟨?_⟩, ?_⟩
  · rw [h2]
    exact ((isOpenMap_inl _ isOpen_Iio).union isOpen_range_inr).preimage continuous_subtypeVal
  · rw [h1]
    exact (isOpenMap_inl _ isOpen_Ioi).preimage continuous_subtypeVal

/-- The function which is `1` at the `x > 0` and `0` at the other points of the inverse image of
`{x > 0}` by `squareMap`. -/
def posFun : C(PreTot squareMap posOpen, ℤ) :=
  ⟨LocallyConstant.charFn ℤ isClopen_posSet, (LocallyConstant.charFn ℤ isClopen_posSet).continuous⟩

/-- The difference of the values at `(1, 1)` and at `(1, -1)`. -/
def valDiff (V : Opens line) (hV : (1 : ℝ) ∈ V) :
    (tensorPresheaf twoPoints squareMap).obj (op V) →+ ℤ :=
  val twoPoints squareMap ⟨false, hV⟩ ⟨.inl 1, by
      change ((1 : ℝ) ^ 2 : ℝ) ∈ V
      rwa [one_pow]⟩ (fun f => congrArg f (Subtype.ext (one_pow (M := ℝ) 2).symm)) -
    val twoPoints squareMap ⟨false, hV⟩ ⟨.inl (-1), by
      change ((-1 : ℝ) ^ 2 : ℝ) ∈ V
      rwa [neg_one_sq]⟩ (fun f => congrArg f (Subtype.ext (neg_one_sq (R := ℝ)).symm))

lemma valDiff_restrict {V : Opens line} (hV : (1 : ℝ) ∈ V)
    (x : (tensorPresheaf twoPoints squareMap).obj (op ⊤)) :
    valDiff V hV ((tensorPresheaf twoPoints squareMap).map (homOfLE le_top).op x) = 0 := by
  induction x using tm_induction with
  | ha x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | ht m a =>
    rw [map_tm]
    refine sub_eq_zero.2 (congrArg (fun n : ℤ => m ⟨false, trivial⟩ * n) ?_)
    exact const_of_connected (a.comp ⟨fun x : ℝ => (⟨.inl x, trivial⟩ : PreTot squareMap ⊤),
      continuous_inl.subtype_mk _⟩) 1 (-1)

/-- URU5jgTvjhU-19999 (5:33:19) [cex], second part: `M(X) ⊗_{k(X)} A(X) → (M ⊗_k A)(X)` is in
general not surjective. The example is that of `tensor_sections_not_injective`. -/
@[buffalo "URU5jgTvjhU-19999"]
theorem tensor_sections_not_surjective : ¬ Function.Surjective (toTensorSheaf ⊤) := by
  intro hsurj
  let W : Opens line := ⟨({1} : Set ℝ)ᶜ, isOpen_compl_singleton⟩
  let O : Bool → Opens line := fun b => if b then posOpen else W
  let c : ∀ b, C(PreTot squareMap (O b), ℤ) := fun b => match b with
    | true => posFun
    | false => 0
  let t : ∀ b, (tensorPresheaf twoPoints squareMap).obj (op (O b)) := fun b =>
    tm twoPoints squareMap (atOne (O b)) (c b)
  have hW : (1 : ℝ) ∉ W := fun h => h rfl
  have hcomp : TopCat.Presheaf.IsCompatible tensorSheaf.obj O
      fun b => toTensorSheaf (O b) (t b) := by
    intro b b'
    refine (toTensorSheaf_naturality inf_le_left (t b)).trans
      (Eq.trans ?_ (toTensorSheaf_naturality inf_le_right (t b')).symm)
    refine congrArg _ ?_
    rw [map_tm, map_tm]
    rcases b with _ | _ <;> rcases b' with _ | _
    · rfl
    · have h : (atOne (O true)).comp
          (preIncl twoPoints (inf_le_right : O false ⊓ O true ≤ _)) = 0 :=
        atOne_eq_zero (V := O false ⊓ O true) fun h => hW h.1
      rw [h, zero_tm]
      exact tm_zero _
    · have h : (atOne (O true)).comp
          (preIncl twoPoints (inf_le_left : O true ⊓ O false ≤ _)) = 0 :=
        atOne_eq_zero (V := O true ⊓ O false) fun h => hW h.2
      rw [h, zero_tm]
      exact (tm_zero _).symm
    · rfl
  obtain ⟨s, hs, -⟩ := tensorSheaf.existsUnique_gluing' O ⊤ (fun _ => homOfLE le_top)
    (fun x _ => by
      by_cases hx : x = (1 : ℝ)
      · exact Opens.mem_iSup.2 ⟨true, by subst hx; exact zero_lt_one (α := ℝ)⟩
      · exact Opens.mem_iSup.2 ⟨false, hx⟩) _ hcomp
  obtain ⟨x, rfl⟩ := hsurj s
  have h1 := (toTensorSheaf_naturality (le_top : O true ≤ ⊤) x).symm.trans (hs true)
  have h2 := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology line)
    (toSheafify _ (tensorPresheaf twoPoints squareMap)) _ _ h1
  obtain ⟨V, f, hf, hV⟩ := h2 1 (zero_lt_one (α := ℝ))
  have h3 := congrArg (valDiff V hV) hf
  have h4 : valDiff V hV ((tensorPresheaf twoPoints squareMap).map f.op
      ((tensorPresheaf twoPoints squareMap).map (homOfLE le_top).op x)) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact valDiff_restrict hV x
  have h5 : valDiff V hV ((tensorPresheaf twoPoints squareMap).map f.op (t true)) = 1 := by
    have h6 : ∀ h, posFun ⟨.inl 1, h⟩ = 1 := fun h =>
      Set.indicator_of_mem (⟨1, zero_lt_one, rfl⟩ : _ ∈ posSet) _
    have h7 : ∀ h, posFun ⟨.inl (-1), h⟩ = 0 := fun h =>
      Set.indicator_of_notMem (s := posSet) (a := ⟨.inl (-1), h⟩) (by
        rintro ⟨x, hx, hx'⟩
        obtain rfl := Sum.inl.inj hx'
        exact absurd hx (by norm_num)) _
    have hV' : ((1 : ℝ) ^ 2 : ℝ) ∈ posOpen := by simp [posOpen]
    have hV'' : ((-1 : ℝ) ^ 2 : ℝ) ∈ posOpen := by simp [posOpen]
    change (1 : ℤ) * posFun ⟨.inl 1, hV'⟩ - 1 * posFun ⟨.inl (-1), hV''⟩ = 1
    exact congrArg₂ (fun a b : ℤ => 1 * a - 1 * b) (h6 hV') (h7 hV'')
  exact zero_ne_one (h4.symm.trans (h3.trans h5))

end

end Buffalo.Topos.Tensor
