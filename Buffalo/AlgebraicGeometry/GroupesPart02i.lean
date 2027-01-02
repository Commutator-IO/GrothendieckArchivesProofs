/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02c
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 02 (i): representations of `D(M)` and graded modules

Entries `_lTf_L0yvrU-29057`, 29272, 29334 (representations of `D(M)`), 30047 (characters of
`D(M)`) and 31461 (homomorphisms to `𝔾_m` as group-like sections) of
`docs/buffalo-groupes/index.tex`.

## Main results

* `gradingEquiv`: comodule structures over `k[M]` are the gradings of type `M`.
* `gradedFunctor`: the category of `M`-graded modules is equivalent to that of representations.
* `gradOf_tensor`: the grading of a tensor product.
* `partitionEquiv`: group-like elements of `k[M]` are the partitions of `Spec k` indexed by `M`.
* `gmHomEquiv`: homomorphisms `Spec A → 𝔾_m` are the group-like elements of `A`.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section


namespace Buffalo.Groupes.Part02

open TensorProduct WithConv Part01

universe u

variable {k : Type u} [CommRing k] {M : Type u}

/-! ## Gradings -/

section Grad

variable [DecidableEq M] {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Coactions of `k[M]` on `V`. -/
abbrev Coact (k M V : Type u) [CommRing k] [AddCommGroup V] [Module k V] : Type u :=
  V →ₗ[k] V ⊗[k] AddMonoidAlgebra k M

/-- The component `V_m = {x | δ(x) = x ⊗ e^m}` (`mem_gradOf`), the image of `p_m`. -/
noncomputable def gradOf (δ : Coact k M V) (m : M) : Submodule k V := LinearMap.range (proj δ m)

omit [DecidableEq M] in
theorem proj_of_homog {δ : Coact k M V} {m : M} {x : V}
    (h : δ x = x ⊗ₜ AddMonoidAlgebra.single m 1) (n : M) [Decidable (m = n)] :
    proj δ n x = if m = n then x else 0 := by
  classical
  change TensorProduct.rid k V (((eb (k := k) (M := M)).coord n).lTensor V (δ x)) = _
  rw [h, LinearMap.lTensor_tmul, eb_coord_single, TensorProduct.rid_tmul]
  split_ifs <;> simp

omit [DecidableEq M] in
theorem mem_gradOf {δ : Coact k M V} (hδ : IsComodule k (AddMonoidAlgebra k M) V δ) {m : M}
    {x : V} : x ∈ gradOf δ m ↔ δ x = x ⊗ₜ AddMonoidAlgebra.single m 1 := by
  classical
  constructor
  · rintro ⟨y, rfl⟩
    exact delta_of_mem hδ m y
  · intro h
    exact ⟨x, by rw [proj_of_homog h]; simp⟩

omit [DecidableEq M] in
/-- A coaction for which the homogeneous elements generate `V` is a comodule structure. -/
theorem isComodule_of_homog {δ : Coact k M V}
    (h : ⨆ m, LinearMap.eqLocus δ ((TensorProduct.mk k V _).flip (AddMonoidAlgebra.single m 1)) =
      ⊤) : IsComodule k (AddMonoidAlgebra k M) V δ := by
  have key : ∀ (P : V → Prop), (∀ m x, δ x = x ⊗ₜ AddMonoidAlgebra.single m 1 → P x) → P 0 →
      (∀ x y, P x → P y → P (x + y)) → ∀ x, P x := by
    intro P h1 h0 ha x
    have hx : x ∈ ⨆ m, LinearMap.eqLocus δ
        ((TensorProduct.mk k V _).flip (AddMonoidAlgebra.single m 1)) := h ▸ Submodule.mem_top
    exact Submodule.iSup_induction _ (motive := P) hx (fun m x hx ↦ h1 m x hx) h0 ha
  constructor
  · refine LinearMap.ext (key _ (fun m x hx ↦ ?_) (by simp only [map_zero]) fun x y hx hy ↦ ?_)
    · simp [hx]
    · simp only [map_add, hx, hy]
  · refine LinearMap.ext (key _ (fun m x hx ↦ ?_) (by simp only [map_zero]) fun x y hx hy ↦ ?_)
    · simp [hx]
    · simp only [map_add, hx, hy]

/-- The components `V_m` of a representation of `D(M)` form a grading of `V`. -/
theorem gradOf_isInternal {δ : Coact k M V} (hδ : IsComodule k (AddMonoidAlgebra k M) V δ) :
    DirectSum.IsInternal (gradOf δ) := by
  have h1 : ∀ n, proj δ n ∘ₗ DirectSum.coeLinearMap (gradOf δ) =
      (gradOf δ n).subtype ∘ₗ DirectSum.component k M (fun m ↦ gradOf δ m) n := by
    intro n
    refine DirectSum.linearMap_ext _ fun m ↦ LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, Submodule.subtype_apply]
    rw [proj_of_homog ((mem_gradOf hδ).mp x.property), DirectSum.component.of]
    by_cases h : m = n
    · subst h
      simp
    · simp [h]
  constructor
  · intro y z hyz
    refine DFinsupp.ext fun n ↦ Subtype.ext ?_
    have hy := LinearMap.congr_fun (h1 n) y
    have hz := LinearMap.congr_fun (h1 n) z
    refine (Eq.trans hy.symm ?_).trans hz
    exact congrArg (proj δ n) hyz
  · intro x
    have : x ∈ LinearMap.range (DirectSum.coeLinearMap (gradOf δ)) := by
      rw [DirectSum.range_coeLinearMap, ← sum_proj hδ x]
      exact Submodule.sum_mem _ fun m _ ↦ Submodule.mem_iSup_of_mem m ⟨x, rfl⟩
    exact this

/-- The coaction `x ↦ x ⊗ e^m` for `x ∈ G m`, attached to a grading `G` of `V`. -/
noncomputable def coactOf (G : M → Submodule k V) (hG : DirectSum.IsInternal G) : Coact k M V :=
  (DirectSum.toModule k M _ fun m ↦ (TensorProduct.mk k V (AddMonoidAlgebra k M)).flip
    (AddMonoidAlgebra.single m 1) ∘ₗ (G m).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hG).symm.toLinearMap

theorem coactOf_of_mem {G : M → Submodule k V} (hG : DirectSum.IsInternal G) {m : M} {x : V}
    (hx : x ∈ G m) : coactOf G hG x = x ⊗ₜ AddMonoidAlgebra.single m 1 := by
  have : (LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hG).symm x =
      DirectSum.lof k M (fun m ↦ G m) m ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof G m ⟨x, hx⟩).symm
  rw [coactOf, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this, DirectSum.toModule_lof]
  rfl

theorem coactOf_isComodule (G : M → Submodule k V) (hG : DirectSum.IsInternal G) :
    IsComodule k (AddMonoidAlgebra k M) V (coactOf G hG) := by
  refine isComodule_of_homog (eq_top_iff.mpr ?_)
  rw [← hG.submodule_iSup_eq_top]
  exact iSup_mono fun m x hx ↦ coactOf_of_mem hG hx

theorem gradOf_coactOf (G : M → Submodule k V) (hG : DirectSum.IsInternal G) :
    gradOf (coactOf G hG) = G := by
  funext n
  apply le_antisymm
  · have : LinearMap.range (proj (coactOf G hG) n) ≤ G n := by
      rw [LinearMap.range_eq_map, ← hG.submodule_iSup_eq_top, Submodule.map_iSup]
      refine iSup_le fun m ↦ ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [proj_of_homog (coactOf_of_mem hG hx)]
      split_ifs with h
      · exact h ▸ hx
      · exact zero_mem _
    exact this
  · intro x hx
    exact (mem_gradOf (coactOf_isComodule G hG)).mpr (coactOf_of_mem hG hx)

/-- _lTf_L0yvrU-29057 (8:04:17) [thm] An action of `D(M)` on the `k`-module `V` (a comodule
structure over `k[M]`) is the same thing as a grading `V = ⨁ V_m` of type `M`: `V_m` is the set of
`x` with `δ(x) = x ⊗ e^m`. -/
@[buffalo "_lTf_L0yvrU-29057"]
noncomputable def gradingEquiv :
    {δ : Coact k M V // IsComodule k (AddMonoidAlgebra k M) V δ} ≃
      {G : M → Submodule k V // DirectSum.IsInternal G} where
  toFun δ := ⟨gradOf δ.val, gradOf_isInternal δ.property⟩
  invFun G := ⟨coactOf G.val G.property, coactOf_isComodule G.val G.property⟩
  left_inv δ := by
    apply Subtype.ext
    refine LinearMap.ext fun x ↦ ?_
    have hG := gradOf_isInternal δ.property
    have hx : x ∈ ⨆ m, gradOf δ.val m := hG.submodule_iSup_eq_top ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun x ↦ coactOf (gradOf δ.val) hG x = δ.val x) hx
      (fun m x hx ↦ ?_) (by simp only [map_zero]) fun x y hx hy ↦ by simp only [map_add, hx, hy]
    rw [coactOf_of_mem hG hx, (mem_gradOf δ.property).mp hx]
  right_inv G := Subtype.ext (gradOf_coactOf G.val G.property)

omit [DecidableEq M] in
/-- A linear map is a morphism of representations iff it respects the degrees. -/
theorem hom_iff_graded {δ : Coact k M V} {δ' : Coact k M W}
    (hδ : IsComodule k (AddMonoidAlgebra k M) V δ) (hδ' : IsComodule k (AddMonoidAlgebra k M) W δ')
    (f : V →ₗ[k] W) :
    f.rTensor (AddMonoidAlgebra k M) ∘ₗ δ = δ' ∘ₗ f ↔ ∀ m, ∀ x ∈ gradOf δ m, f x ∈ gradOf δ' m := by
  classical
  constructor
  · intro h m x hx
    rw [mem_gradOf hδ', ← LinearMap.comp_apply, ← h, LinearMap.comp_apply, (mem_gradOf hδ).mp hx,
      LinearMap.rTensor_tmul]
  · intro h
    refine LinearMap.ext fun x ↦ ?_
    have hx : x ∈ ⨆ m, gradOf δ m :=
      (gradOf_isInternal hδ).submodule_iSup_eq_top ▸ Submodule.mem_top
    refine Submodule.iSup_induction _
      (motive := fun x ↦ (f.rTensor (AddMonoidAlgebra k M) ∘ₗ δ) x = (δ' ∘ₗ f) x) hx
      (fun m x hx ↦ ?_) (by simp only [map_zero]) fun x y hx hy ↦ by simp only [map_add, hx, hy]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, (mem_gradOf hδ).mp hx,
      (mem_gradOf hδ').mp (h m x hx), LinearMap.rTensor_tmul]

end Grad

/-! ## The equivalence of categories -/

section Cat

open CategoryTheory

variable (k M)

/-- Representations of `D(M)` on `k`-modules. -/
structure RepD where
  /-- the module -/
  V : Type u
  [grp : AddCommGroup V]
  [mod : Module k V]
  /-- the coaction -/
  δ : Coact k M V
  isComodule : IsComodule k (AddMonoidAlgebra k M) V δ

attribute [instance] RepD.grp RepD.mod

/-- `M`-graded `k`-modules. -/
structure GrMod [DecidableEq M] where
  /-- the module -/
  V : Type u
  [grp : AddCommGroup V]
  [mod : Module k V]
  /-- the components -/
  G : M → Submodule k V
  isInternal : DirectSum.IsInternal G

attribute [instance] GrMod.grp GrMod.mod

variable {k M}

/-- Morphisms of representations. -/
@[ext]
structure RepD.Hom (X Y : RepD k M) where
  /-- the linear map -/
  f : X.V →ₗ[k] Y.V
  comm : f.rTensor (AddMonoidAlgebra k M) ∘ₗ X.δ = Y.δ ∘ₗ f

/-- The category of representations of `D(M)` on `k`-modules. -/
instance : Category (RepD k M) where
  Hom := RepD.Hom
  id X := ⟨LinearMap.id, by rw [LinearMap.rTensor_id]; rfl⟩
  comp f g := ⟨g.f ∘ₗ f.f, by
    rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm]
    rfl⟩

variable [DecidableEq M]

/-- Morphisms of graded modules (of degree `0`). -/
@[ext]
structure GrMod.Hom (X Y : GrMod k M) where
  /-- the linear map -/
  f : X.V →ₗ[k] Y.V
  mem : ∀ m, ∀ x ∈ X.G m, f x ∈ Y.G m

/-- The category of `M`-graded `k`-modules. -/
instance : Category (GrMod k M) where
  Hom := GrMod.Hom
  id X := ⟨LinearMap.id, fun _ _ h ↦ h⟩
  comp f g := ⟨g.f ∘ₗ f.f, fun m x h ↦ g.mem m _ (f.mem m x h)⟩

/-- The functor from graded modules to representations of `D(M)`: `δ(x) = x ⊗ e^m` in degree
`m`. -/
noncomputable def gradedFunctor : GrMod k M ⥤ RepD k M where
  obj X := ⟨X.V, coactOf X.G X.isInternal, coactOf_isComodule X.G X.isInternal⟩
  map {X Y} f := ⟨f.f, (hom_iff_graded (coactOf_isComodule X.G X.isInternal)
    (coactOf_isComodule Y.G Y.isInternal) f.f).mpr (by
      rw [gradOf_coactOf, gradOf_coactOf]
      exact f.mem)⟩

/-- _lTf_L0yvrU-29272 (8:07:52) [thm] The category of representations of `D(M)` on `k`-modules is
equivalent to the category of `M`-graded `k`-modules. -/
@[buffalo "_lTf_L0yvrU-29272"]
theorem gradedFunctor_isEquivalence : (gradedFunctor (k := k) (M := M)).IsEquivalence where
  faithful := ⟨fun {X Y f g} h ↦ GrMod.Hom.ext (congrArg RepD.Hom.f h)⟩
  full := ⟨fun {X Y} f ↦ ⟨⟨f.f, by
    have := (hom_iff_graded (coactOf_isComodule X.G X.isInternal)
      (coactOf_isComodule Y.G Y.isInternal) f.f).mp f.comm
    rwa [gradOf_coactOf, gradOf_coactOf] at this⟩, rfl⟩⟩
  essSurj := ⟨fun X ↦ by
    have hG := gradOf_isInternal X.isComodule
    have h : coactOf (gradOf X.δ) hG = X.δ :=
      congrArg Subtype.val (gradingEquiv.symm_apply_apply ⟨X.δ, X.isComodule⟩)
    have hid : ∀ d : Coact k M X.V,
        (LinearMap.id : X.V →ₗ[k] X.V).rTensor (AddMonoidAlgebra k M) ∘ₗ d = d := fun d ↦ by
      rw [LinearMap.rTensor_id, LinearMap.id_comp]
    refine ⟨⟨X.V, gradOf X.δ, hG⟩, ⟨⟨⟨LinearMap.id, ?_⟩, ⟨LinearMap.id, ?_⟩, rfl, rfl⟩⟩⟩
    · exact (hid _).trans (h.trans (LinearMap.comp_id X.δ).symm)
    · exact (hid _).trans (h.symm.trans (LinearMap.comp_id _).symm)⟩

end Cat

/-! ## Tensor products -/

section Tensor

variable [AddCommGroup M] {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- The diagonal coaction on `V ⊗ W`: `x ⊗ y ↦ ∑ x₀ ⊗ y₀ ⊗ x₁ y₁`, i.e. `g(x ⊗ y) = gx ⊗ gy`. -/
noncomputable def tensorCoact (δ : Coact k M V) (δ' : Coact k M W) : Coact k M (V ⊗[k] W) :=
  (LinearMap.mul' k (AddMonoidAlgebra k M)).lTensor (V ⊗[k] W) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k V _ W _).toLinearMap ∘ₗ TensorProduct.map δ δ'

theorem tensorCoact_homog {δ : Coact k M V} {δ' : Coact k M W} {m m' : M} {x : V} {y : W}
    (hx : δ x = x ⊗ₜ AddMonoidAlgebra.single m 1) (hy : δ' y = y ⊗ₜ AddMonoidAlgebra.single m' 1) :
    tensorCoact δ δ' (x ⊗ₜ y) = (x ⊗ₜ y) ⊗ₜ AddMonoidAlgebra.single (m + m') 1 := by
  simp only [tensorCoact, LinearMap.comp_apply, TensorProduct.map_tmul, hx, hy,
    LinearEquiv.coe_toLinearMap, TensorProduct.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply, AddMonoidAlgebra.single_mul_single, mul_one]

/-- `V_m ⊗ W_{m'}`, as a submodule of `V ⊗ W`. -/
noncomputable def tensorPart (G : M → Submodule k V) (G' : M → Submodule k W) (m m' : M) :
    Submodule k (V ⊗[k] W) :=
  LinearMap.range (TensorProduct.map (G m).subtype (G' m').subtype)

omit [AddCommGroup M] in
theorem iSup_tensorPart [DecidableEq M] {G : M → Submodule k V} {G' : M → Submodule k W}
    (hG : DirectSum.IsInternal G) (hG' : DirectSum.IsInternal G') :
    ⨆ p : M × M, tensorPart G G' p.1 p.2 = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have hx : x ∈ ⨆ m, G m := hG.submodule_iSup_eq_top ▸ Submodule.mem_top
    have hy : y ∈ ⨆ m, G' m := hG'.submodule_iSup_eq_top ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun x ↦ x ⊗ₜ y ∈ ⨆ p : M × M, tensorPart G G' p.1
      p.2) hx (fun m x hx ↦ ?_) (by simp) fun a b ha hb ↦ by rw [add_tmul]; exact add_mem ha hb
    refine Submodule.iSup_induction _ (motive := fun y ↦ x ⊗ₜ y ∈ ⨆ p : M × M, tensorPart G G' p.1
      p.2) hy (fun m' y hy ↦ ?_) (by simp) fun a b ha hb ↦ by rw [tmul_add]; exact add_mem ha hb
    exact Submodule.mem_iSup_of_mem (m, m') ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, rfl⟩
  | add x y hx hy => exact add_mem hx hy

theorem tensorCoact_of_mem {δ : Coact k M V} {δ' : Coact k M W}
    (hδ : IsComodule k (AddMonoidAlgebra k M) V δ) (hδ' : IsComodule k (AddMonoidAlgebra k M) W δ')
    {m m' : M} {z : V ⊗[k] W} (hz : z ∈ tensorPart (gradOf δ) (gradOf δ') m m') :
    tensorCoact δ δ' z = z ⊗ₜ AddMonoidAlgebra.single (m + m') 1 := by
  obtain ⟨w, rfl⟩ := hz
  induction w using TensorProduct.inductionOn with
  | tmul x y =>
    exact tensorCoact_homog ((mem_gradOf hδ).mp x.property) ((mem_gradOf hδ').mp y.property)
  | add x y hx hy => simp only [map_add, hx, hy, add_tmul]

/-- _lTf_L0yvrU-29334 (8:08:54) [prop] The tensor product of two representations of `D(M)` is a
representation, and its grading is that of the tensor product of graded modules:
`(V ⊗ W)_n = ∑_{m + m' = n} V_m ⊗ W_{m'}`. -/
@[buffalo "_lTf_L0yvrU-29334"]
theorem gradOf_tensor {δ : Coact k M V} {δ' : Coact k M W}
    (hδ : IsComodule k (AddMonoidAlgebra k M) V δ)
    (hδ' : IsComodule k (AddMonoidAlgebra k M) W δ') :
    IsComodule k (AddMonoidAlgebra k M) (V ⊗[k] W) (tensorCoact δ δ') ∧
      ∀ n, gradOf (tensorCoact δ δ') n =
        ⨆ p : {p : M × M // p.1 + p.2 = n}, tensorPart (gradOf δ) (gradOf δ') p.val.1 p.val.2 := by
  classical
  have htop := iSup_tensorPart (gradOf_isInternal hδ) (gradOf_isInternal hδ')
  have hc : IsComodule k (AddMonoidAlgebra k M) (V ⊗[k] W) (tensorCoact δ δ') := by
    refine isComodule_of_homog (eq_top_iff.mpr ?_)
    rw [← htop]
    refine iSup_le fun p ↦ le_trans ?_ (le_iSup _ (p.1 + p.2))
    exact fun z hz ↦ tensorCoact_of_mem hδ hδ' hz
  refine ⟨hc, fun n ↦ le_antisymm ?_ (iSup_le fun p z hz ↦ ?_)⟩
  · have : LinearMap.range (proj (tensorCoact δ δ') n) ≤ ⨆ p : {p : M × M // p.1 + p.2 = n},
        tensorPart (gradOf δ) (gradOf δ') p.val.1 p.val.2 := by
      rw [LinearMap.range_eq_map, ← htop, Submodule.map_iSup]
      refine iSup_le fun p ↦ ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [proj_of_homog (tensorCoact_of_mem hδ hδ' hx)]
      split_ifs with h
      · exact Submodule.mem_iSup_of_mem ⟨p, h⟩ hx
      · exact zero_mem _
    exact this
  · rw [mem_gradOf hc, tensorCoact_of_mem hδ hδ' hz, p.property]

end Tensor

/-! ## Group-like elements -/

section GroupLike

/-- _lTf_L0yvrU-30047 (8:20:47) [thm] (affine `S = Spec k`) Conversely a family `(c_m)` of
orthogonal idempotents of `k`, almost all zero, of sum `1`, gives a homomorphism `D(M) → 𝔾_m`,
that is a group-like element `∑ c_m e^m` of `k[M]`. -/
@[buffalo "_lTf_L0yvrU-30047"]
theorem grouplike_of_partition (c : M →₀ k) (h1 : ∀ m, IsIdempotentElem (c m))
    (h2 : ∀ m n, m ≠ n → c m * c n = 0) (h3 : (c.sum fun _ a ↦ a) = 1) :
    IsGroupLikeElem k (c.sum fun m a ↦ AddMonoidAlgebra.single m a : AddMonoidAlgebra k M) := by
  classical
  have hs : ∀ (m : M) (a : k), (AddMonoidAlgebra.single m a : AddMonoidAlgebra k M) =
      a • AddMonoidAlgebra.single m 1 := fun m a ↦ by simp
  constructor
  · rw [Finsupp.sum, map_sum]
    simp only [AddMonoidAlgebra.counit_single, CommSemiring.counit_apply]
    exact h3
  · rw [Finsupp.sum, map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [TensorProduct.tmul_sum]
    by_cases hm : m ∈ c.support
    · rw [Finset.sum_eq_single_of_mem m hm]
      · have : Coalgebra.comul (R := k) (AddMonoidAlgebra.single m 1 : AddMonoidAlgebra k M) =
            AddMonoidAlgebra.single m 1 ⊗ₜ AddMonoidAlgebra.single m 1 := by simp
        rw [hs, map_smul, this, TensorProduct.smul_tmul_smul, (h1 m).eq]
      · intro n _ hn
        rw [hs m, hs n, TensorProduct.smul_tmul_smul, h2 m n (Ne.symm hn), zero_smul]
    · rw [Finsupp.notMem_support_iff.mp hm]
      simp

/-- _lTf_L0yvrU-30047 (8:20:47) [thm] (affine `S = Spec k`) The homomorphisms `D(M) → 𝔾_m` over
`S`, i.e. the group-like elements of `k[M]`, correspond bijectively to the partitions of `S` into
open and closed `S_m`, `m ∈ M`, given by orthogonal idempotents of sum `1`. -/
@[buffalo "_lTf_L0yvrU-30047"]
noncomputable def partitionEquiv : {u : AddMonoidAlgebra k M // IsGroupLikeElem k u} ≃
    {c : M →₀ k // (∀ m, IsIdempotentElem (c m)) ∧ (∀ m n, m ≠ n → c m * c n = 0) ∧
      (c.sum fun _ a ↦ a) = 1} where
  toFun u := ⟨u.val.coeff, grouplike_partition u.property⟩
  invFun c := ⟨_, grouplike_of_partition c.val c.property.1 c.property.2.1 c.property.2.2⟩
  left_inv u := Subtype.ext (AddMonoidAlgebra.sum_coeff_single u.val)
  right_inv c := by
    classical
    apply Subtype.ext
    change (c.val.sum fun m a ↦ (AddMonoidAlgebra.single m a : AddMonoidAlgebra k M)).coeff = _
    conv_rhs => rw [← Finsupp.sum_single c.val]
    rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum]
    rfl

/-- For a monoid `N` and a bialgebra `A`, the bialgebra maps `k[N] → A` are the homomorphisms from
`N` to the monoid of group-like elements of `A`. -/
noncomputable def bialgHomEquiv (N : Type u) [Monoid N] (A : Type u) [Semiring A] [Bialgebra k A] :
    (MonoidAlgebra k N →ₐc[k] A) ≃ (N →* GroupLike k A) where
  toFun f :=
    { toFun n := ⟨f (MonoidAlgebra.single n 1), (MonoidAlgebra.isGroupLikeElem_single_one n).map f⟩
      map_one' := GroupLike.ext (by
        change f (MonoidAlgebra.single 1 1) = 1
        rw [← MonoidAlgebra.one_def, map_one])
      map_mul' m n := GroupLike.ext (by
        change f (MonoidAlgebra.single (m * n) 1) = f _ * f _
        rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one]) }
  invFun χ := (MonoidAlgebra.liftGroupLikeBialgHom).comp (MonoidAlgebra.mapDomainBialgHom k χ)
  left_inv f := by
    refine MonoidAlgebra.bialgHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)
    simp
  right_inv χ := by
    ext n
    simp

/-- _lTf_L0yvrU-31461 (8:44:21) [prop] For `G = Spec A` over `S' = Spec k`, `D(G)(S')`, the set of
homomorphisms `G → 𝔾_m` over `S'`, i.e. of bialgebra maps `k[ℤ] → A`, is the set of `u ∈ A` with
`ε(u) = 1` and `π(u) = u ⊗ u`. (For `S' → S` arbitrary, apply this to `A_{S'}`.) -/
@[buffalo "_lTf_L0yvrU-31461"]
noncomputable def gmHomEquiv (A : Type u) [CommRing A] [HopfAlgebra k A] :
    (MonoidAlgebra k (ULift.{u} (Multiplicative ℤ)) →ₐc[k] A) ≃
      {u : A // Coalgebra.counit (R := k) u = 1 ∧ Coalgebra.comul (R := k) u = u ⊗ₜ u} :=
  (bialgHomEquiv (ULift.{u} (Multiplicative ℤ)) A).trans
    ((MulEquiv.ulift.monoidHomCongrLeftEquiv).trans ((zpowersHom (GroupLike k A)).symm.trans
      { toFun u := ⟨u.val, u.isGroupLikeElem_val.counit_eq_one,
          u.isGroupLikeElem_val.comul_eq_tmul_self⟩
        invFun u := ⟨u.val, ⟨u.property.1, u.property.2⟩⟩
        left_inv _ := rfl
        right_inv _ := rfl }))

end GroupLike

end Buffalo.Groupes.Part02
