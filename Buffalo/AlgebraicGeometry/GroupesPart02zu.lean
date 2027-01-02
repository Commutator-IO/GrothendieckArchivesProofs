/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02a
public import TauCeti.Algebra.HopfAlgebra.Antipode
public import TauCeti.Algebra.HopfAlgebra.Subalgebra
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 02 (zu): affine groups as limits of groups of finite type

Entries `_lTf_L0yvrU-23061`, `_lTf_L0yvrU-23196` and `_lTf_L0yvrU-23455` of
`docs/buffalo-groupes/index.tex`. Let `k` be a field.

## Main results

* `exists_fg_subcoalgebra`: every element of a coalgebra over `k` lies in a finite-dimensional
  subcoalgebra, and the subcoalgebras of this kind form a directed family (`IsSubcoalg.sup`).
* `toDualLimit_bijective`, `restrict_surjective`: the dual algebra of a coalgebra is the projective
  limit of the finite-dimensional algebras `D^∨`, with surjective transition maps.
* `exists_fg_subbialgebra`, `exists_fg_hopfSubalgebra`: every finite subset of a bialgebra (of a
  Hopf algebra) lies in a sub-bialgebra (a Hopf subalgebra) of finite type.
* `monoid_limit`, `group_limit`: hence an affine monoid (group) is the filtered projective limit of
  its quotients of finite type.

## Implementation notes

The Hopf algebra structure on a Hopf subalgebra and the behaviour of the antipode with respect to
the coproduct come from Tau Ceti.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

open TensorProduct Coalgebra

universe u

variable {k : Type u} [Field k]

section Coalg

variable {C : Type u} [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- `D ⊆ C` is a subcoalgebra: `Δ(D) ⊆ D ⊗ D`. -/
def IsSubcoalg (D : Submodule k C) : Prop :=
  ∀ c ∈ D, comul (R := k) c ∈ LinearMap.range (TensorProduct.map D.subtype D.subtype)

omit [Coalgebra k C] in
theorem range_map_mono {D D' : Submodule k C} (h : D ≤ D') :
    LinearMap.range (TensorProduct.map D.subtype D.subtype) ≤
      LinearMap.range (TensorProduct.map D'.subtype D'.subtype) := by
  rintro _ ⟨w, rfl⟩
  refine ⟨TensorProduct.map (Submodule.inclusion h) (Submodule.inclusion h) w, ?_⟩
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rfl

theorem IsSubcoalg.sup {D D' : Submodule k C} (h : IsSubcoalg D) (h' : IsSubcoalg D') :
    IsSubcoalg (D ⊔ D') := by
  intro c hc
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add]
  exact add_mem (range_map_mono le_sup_left (h a ha)) (range_map_mono le_sup_right (h' b hb))

/-- _lTf_L0yvrU-23061 (6:24:21) [prop] Over a field, every element of a coalgebra lies in a
finite-dimensional subcoalgebra. -/
@[buffalo "_lTf_L0yvrU-23061"]
theorem exists_fg_subcoalgebra (x : C) :
    ∃ D : Submodule k C, D.FG ∧ IsSubcoalg D ∧ x ∈ D := by
  obtain ⟨N, hN, hsub, hx⟩ := exists_fg_subcomodule (Module.Free.chooseBasis k C)
    (δ := comul (R := k) (A := C)) regular_isComodule x
  have : Module.Finite k N := Module.Finite.iff_fg.2 hN
  let n := Module.finBasis k N
  -- linear forms on `C` which extend the coordinates of `N`
  choose f hf using fun l ↦ LinearMap.exists_extend (n.coord l)
  have hfn (l i) : f l (n i : C) = if i = l then 1 else 0 := by
    have := LinearMap.congr_fun (hf l) (n i)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply] at this
    exact this.trans (if_congr eq_comm rfl rfl)
  let φ (l) : C ⊗[k] C →ₗ[k] C := (TensorProduct.lid k C).toLinearMap ∘ₗ (f l).rTensor C
  let c (l i) : C := φ l (comul (n i : C))
  have hΔ (i) : comul (R := k) (n i : C) = ∑ l, (n l : C) ⊗ₜ[k] c l i := by
    obtain ⟨w, hw⟩ := hsub (n i) (n i).property
    have key (w : N ⊗[k] C) :
        w = ∑ l, n l ⊗ₜ[k] φ l (LinearMap.rTensor C N.subtype w) := by
      induction w using TensorProduct.inductionOn with
      | tmul y z =>
        have hl (l) : φ l (LinearMap.rTensor C N.subtype (y ⊗ₜ[k] z)) = n.repr y l • z := by
          have := LinearMap.congr_fun (hf l) y
          simp only [LinearMap.comp_apply, Module.Basis.coord_apply] at this
          simp [φ, ← this]
        simp only [hl, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, n.sum_repr]
      | add y z hy hz =>
        nth_rw 1 [hy, hz]
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    have := congrArg (LinearMap.rTensor C N.subtype) (key w)
    rw [hw, map_sum] at this
    exact this
  have hcomul (l j) : comul (R := k) (c l j) = ∑ i, c l i ⊗ₜ[k] c i j := by
    have h1 : comul (R := k) (A := C) ∘ₗ φ l = (TensorProduct.lid k (C ⊗[k] C)).toLinearMap ∘ₗ
        (f l).rTensor (C ⊗[k] C) ∘ₗ (comul (R := k) (A := C)).lTensor C :=
      TensorProduct.ext' fun a b ↦ by simp [φ]
    have h2 : (TensorProduct.lid k (C ⊗[k] C)).toLinearMap ∘ₗ (f l).rTensor (C ⊗[k] C) ∘ₗ
        (TensorProduct.assoc k C C C).toLinearMap = (φ l).rTensor C := by
      ext a b d
      simp [φ, TensorProduct.smul_tmul']
    have h3 := LinearMap.congr_fun h1 (comul (n j : C))
    simp only [LinearMap.comp_apply] at h3
    rw [← Coalgebra.coassoc_apply] at h3
    have h4 := LinearMap.congr_fun h2 ((comul (R := k) (A := C)).rTensor C (comul (n j : C)))
    simp only [LinearMap.comp_apply] at h4
    refine (h3.trans h4).trans ?_
    rw [hΔ j]
    simp only [map_sum, LinearMap.rTensor_tmul]
    rfl
  refine ⟨Submodule.span k (Set.range fun p : _ × _ ↦ c p.1 p.2),
    Submodule.fg_span (Set.finite_range _), fun d hd ↦ ?_, ?_⟩
  · have hmem (l i) : c l i ∈ Submodule.span k (Set.range fun p : _ × _ ↦ c p.1 p.2) :=
      Submodule.subset_span ⟨(l, i), rfl⟩
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨⟨l, j⟩, rfl⟩ := hd
      rw [hcomul]
      exact sum_mem fun i _ ↦ ⟨⟨_, hmem l i⟩ ⊗ₜ ⟨_, hmem i j⟩, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  · have hn (j) : (n j : C) ∈ Submodule.span k (Set.range fun p : _ × _ ↦ c p.1 p.2) := by
      have h1 := Coalgebra.rTensor_counit_comul (R := k) (n j : C)
      rw [hΔ j, map_sum] at h1
      have h2 := congrArg (TensorProduct.lid k C) h1
      simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, one_smul] at h2
      rw [← h2]
      exact sum_mem fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, j), rfl⟩)
    have h1 : x = ∑ j, n.repr ⟨x, hx⟩ j • (n j : C) := by
      have := congrArg N.subtype (n.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      exact this.symm
    rw [h1]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (hn j)

/-- _lTf_L0yvrU-23061 (6:24:21) [prop] Every finite subset lies in a finite-dimensional
subcoalgebra: `C` is the filtered union of its finite-dimensional subcoalgebras. -/
@[buffalo "_lTf_L0yvrU-23061"]
theorem exists_fg_subcoalgebra_finset (s : Finset C) :
    ∃ D : Submodule k C, D.FG ∧ IsSubcoalg D ∧ (s : Set C) ⊆ D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, Submodule.fg_bot, fun c hc ↦ by simp [(Submodule.mem_bot k).1 hc], by simp⟩
  | insert x s _ ih =>
    obtain ⟨D, h1, h2, h3⟩ := ih
    obtain ⟨D', h1', h2', h3'⟩ := exists_fg_subcoalgebra (k := k) x
    refine ⟨D' ⊔ D, h1'.sup h1, h2'.sup h2, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨Submodule.mem_sup_left h3', h3.trans fun _ h ↦ Submodule.mem_sup_right h⟩

/-! ### The dual algebra as a projective limit -/

variable (k C) in
/-- The finite-dimensional subcoalgebras of `C`. -/
def FinSubcoalg : Type u := {D : Submodule k C // D.FG ∧ IsSubcoalg D}

namespace FinSubcoalg

instance : PartialOrder (FinSubcoalg k C) := inferInstanceAs (PartialOrder (Subtype _))

instance : IsDirectedOrder (FinSubcoalg k C) :=
  ⟨fun D D' ↦ ⟨⟨D.val ⊔ D'.val, D.property.1.sup D'.property.1, D.property.2.sup D'.property.2⟩,
    show D.val ≤ _ from le_sup_left, show D'.val ≤ _ from le_sup_right⟩⟩

/-- The coalgebra structure on a subcoalgebra (Tau Ceti). -/
noncomputable instance (D : FinSubcoalg k C) : Coalgebra k D.val :=
  (TauCeti.Subcoalgebra.mk D.val D.property.2).coalgebra

theorem map_comul (D : FinSubcoalg k C) (x : D.val) :
    TensorProduct.map D.val.subtype D.val.subtype (comul (R := k) x) = comul (R := k) (x : C) :=
  (congrArg _ ((TauCeti.Subcoalgebra.mk D.val D.property.2).comul_apply x)).trans
    ((TauCeti.Subcoalgebra.mk D.val D.property.2).map_subtype_comulLinearMap x)

theorem counit_eq (D : FinSubcoalg k C) (x : D.val) :
    counit (R := k) x = counit (R := k) (x : C) :=
  (TauCeti.Subcoalgebra.mk D.val D.property.2).counit_apply x

/-- The inclusion `D → C` as a morphism of coalgebras. -/
noncomputable def incl (D : FinSubcoalg k C) : D.val →ₗc[k] C where
  __ := D.val.subtype
  counit_comp := LinearMap.ext fun x ↦ (D.counit_eq x).symm
  map_comp_comul := LinearMap.ext fun x ↦ D.map_comul x

/-- The inclusion `D → D'` as a morphism of coalgebras. -/
noncomputable def inclOfLE {D D' : FinSubcoalg k C} (h : D ≤ D') : D.val →ₗc[k] D'.val where
  __ := Submodule.inclusion h
  counit_comp := LinearMap.ext fun x ↦ (D'.counit_eq _).trans (D.counit_eq x).symm
  map_comp_comul := by
    refine LinearMap.ext fun x ↦ ?_
    apply TensorProduct.map_injective_of_flat_flat D'.val.subtype D'.val.subtype
      Subtype.val_injective Subtype.val_injective
    rw [LinearMap.comp_apply, LinearMap.comp_apply, map_comul, ← LinearMap.comp_apply,
      ← TensorProduct.map_comp]
    exact D.map_comul x

end FinSubcoalg

/-- The transition maps `D'^∨ → D^∨`, homomorphisms of algebras. -/
noncomputable def restrict {D D' : FinSubcoalg k C} (h : D ≤ D') :
    WithConv (D'.val →ₗ[k] k) →ₐ[k] WithConv (D.val →ₗ[k] k) :=
  (FinSubcoalg.inclOfLE h).convPrecomp

variable (k C) in
/-- The projective limit of the finite-dimensional algebras `D^∨`. -/
noncomputable def dualLimit : Subalgebra k (∀ D : FinSubcoalg k C, WithConv (D.val →ₗ[k] k)) where
  carrier := {u | ∀ (D D' : FinSubcoalg k C) (h : D ≤ D'), restrict h (u D') = u D}
  mul_mem' hu hv D D' h := by rw [Pi.mul_apply, map_mul, hu D D' h, hv D D' h]; rfl
  add_mem' hu hv D D' h := by rw [Pi.add_apply, map_add, hu D D' h, hv D D' h]; rfl
  algebraMap_mem' r D D' h := (restrict h).commutes r

variable (k C) in
/-- The map from the dual algebra `H = C^∨` to the projective limit. -/
noncomputable def toDualLimit : WithConv (C →ₗ[k] k) →ₐ[k] dualLimit k C :=
  (AlgHom.pi fun D ↦ D.incl.convPrecomp).codRestrict _ fun _ _ _ _ ↦ rfl

/-- _lTf_L0yvrU-23061 (6:24:21) [prop] The transition maps are surjective. -/
@[buffalo "_lTf_L0yvrU-23061"]
theorem restrict_surjective {D D' : FinSubcoalg k C} (h : D ≤ D') :
    Function.Surjective (restrict h) := fun u ↦ by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (p := D.val) u.ofConv
  exact ⟨WithConv.toConv (g ∘ₗ D'.val.subtype), WithConv.ofConv_injective hg⟩

variable (k C) in
/-- _lTf_L0yvrU-23061 (6:24:21) [prop] The dual algebra `H = C^∨` of a coalgebra over a field is the
projective limit of the finite-dimensional algebras `D^∨`. -/
@[buffalo "_lTf_L0yvrU-23061"]
theorem toDualLimit_bijective : Function.Bijective (toDualLimit k C) := by
  have hex (x : C) : ∃ D : FinSubcoalg k C, x ∈ D.val := by
    obtain ⟨D, h1, h2, h3⟩ := exists_fg_subcoalgebra (k := k) x
    exact ⟨⟨D, h1, h2⟩, h3⟩
  constructor
  · intro u v h
    apply WithConv.ofConv_injective
    ext x
    obtain ⟨D, hD⟩ := hex x
    have := congrFun (congrArg Subtype.val h) D
    exact LinearMap.congr_fun (congrArg WithConv.ofConv this) ⟨x, hD⟩
  · rintro ⟨u, hu⟩
    choose D hD using hex
    have key (x : C) (E : FinSubcoalg k C) (hx : x ∈ E.val) :
        (u E).ofConv ⟨x, hx⟩ = (u (D x)).ofConv ⟨x, hD x⟩ := by
      obtain ⟨F, h1, h2⟩ := exists_ge_ge E (D x)
      have e1 := LinearMap.congr_fun (congrArg WithConv.ofConv (hu _ _ h1)) ⟨x, hx⟩
      have e2 := LinearMap.congr_fun (congrArg WithConv.ofConv (hu _ _ h2)) ⟨x, hD x⟩
      exact e1.symm.trans e2
    refine ⟨WithConv.toConv
      { toFun x := (u (D x)).ofConv ⟨x, hD x⟩
        map_add' x y := ?_
        map_smul' r x := ?_ }, Subtype.ext (funext fun E ↦ WithConv.ofConv_injective
          (LinearMap.ext fun x ↦ (key x E x.property).symm))⟩
    · obtain ⟨F, h1, h2⟩ := exists_ge_ge (D x) (D y)
      rw [← key x F (h1 (hD x)), ← key y F (h2 (hD y)),
        ← key (x + y) F (add_mem (h1 (hD x)) (h2 (hD y))), ← map_add]
      rfl
    · rw [← key (r • x) (D x) (Submodule.smul_mem _ r (hD x))]
      exact map_smul (u (D x)).ofConv r ⟨x, hD x⟩

end Coalg

/-! ## Monoids and groups -/

section Algebras

variable {A : Type u} [CommRing A] [Algebra k A]

/-- An algebra which is the directed union of a family of subalgebras: its points are the
compatible families of points of the subalgebras. -/
theorem points_limit {ι : Type*} [Preorder ι] [IsDirectedOrder ι] (B : ι → Subalgebra k A)
    (hB : Monotone B) (hU : ∀ a : A, ∃ i, a ∈ B i) (R : Type*) [CommRing R] [Algebra k R]
    (φ : ∀ i, B i →ₐ[k] R)
    (hφ : ∀ i j (h : i ≤ j), (φ j).comp (Subalgebra.inclusion (hB h)) = φ i) :
    ∃! ψ : A →ₐ[k] R, ∀ i, ψ.comp (B i).val = φ i := by
  choose D hD using hU
  have key (x : A) (i : ι) (hx : x ∈ B i) : φ i ⟨x, hx⟩ = φ (D x) ⟨x, hD x⟩ := by
    obtain ⟨F, h1, h2⟩ := exists_ge_ge i (D x)
    exact (DFunLike.congr_fun (hφ _ _ h1) ⟨x, hx⟩).symm.trans
      (DFunLike.congr_fun (hφ _ _ h2) ⟨x, hD x⟩)
  let ψ : A →ₐ[k] R :=
    { toFun x := φ (D x) ⟨x, hD x⟩
      map_one' := (key 1 (D 1) (one_mem _)).symm.trans (map_one _)
      map_zero' := (key 0 (D 0) (zero_mem _)).symm.trans (map_zero _)
      map_mul' x y := ?_
      map_add' x y := ?_
      commutes' r := (key _ (D 1) ((B (D 1)).algebraMap_mem r)).symm.trans ((φ _).commutes r) }
  · exact ⟨ψ, fun i ↦ AlgHom.ext fun x ↦ (key x i x.property).symm, fun ψ hψ ↦ AlgHom.ext fun x ↦
      DFunLike.congr_fun (hψ (D x)) ⟨x, hD x⟩⟩
  · obtain ⟨F, h1, h2⟩ := exists_ge_ge (D x) (D y)
    rw [← key x F (hB h1 (hD x)), ← key y F (hB h2 (hD y)),
      ← key (x * y) F (mul_mem (hB h1 (hD x)) (hB h2 (hD y))), ← map_mul]
    rfl
  · obtain ⟨F, h1, h2⟩ := exists_ge_ge (D x) (D y)
    rw [← key x F (hB h1 (hD x)), ← key y F (hB h2 (hD y)),
      ← key (x + y) F (add_mem (hB h1 (hD x)) (hB h2 (hD y))), ← map_add]
    rfl

end Algebras

section Monoids

variable {A : Type u} [CommRing A] [Bialgebra k A]

/-- _lTf_L0yvrU-23196 (6:26:36) [prop] Over a field, every finite subset of a commutative bialgebra
lies in a sub-bialgebra of finite type. -/
@[buffalo "_lTf_L0yvrU-23196"]
theorem exists_fg_subbialgebra (s : Finset A) : ∃ B : Subalgebra k A, B.FG ∧ (s : Set A) ⊆ B ∧
    ∀ b ∈ B, comul (R := k) b ∈ (Algebra.TensorProduct.map B.val B.val).range := by
  obtain ⟨D, ⟨t, ht⟩, h2, h3⟩ := exists_fg_subcoalgebra_finset (k := k) s
  refine ⟨Algebra.adjoin k (D : Set A), ⟨t, ?_⟩, h3.trans Algebra.subset_adjoin,
    fun b hb ↦ comul_adjoin_mem D h2 hb⟩
  rw [← ht, Algebra.adjoin_span]

variable (k A) in
/-- The sub-bialgebras of finite type of `A`: the quotients of finite type of the monoid
`Spec A`. -/
def FinSubbialg : Type u := {B : Subalgebra k A // B.FG ∧
  ∀ b ∈ B, comul (R := k) b ∈ (Algebra.TensorProduct.map B.val B.val).range}

namespace FinSubbialg

instance : PartialOrder (FinSubbialg k A) := inferInstanceAs (PartialOrder (Subtype _))

instance : IsDirectedOrder (FinSubbialg k A) := ⟨fun ⟨B, ⟨s, hs⟩, _⟩ ⟨B', ⟨s', hs'⟩, _⟩ ↦ by
  classical
  obtain ⟨F, h1, h2, h3⟩ := exists_fg_subbialgebra (k := k) (s ∪ s')
  rw [Finset.coe_union, Set.union_subset_iff] at h2
  refine ⟨⟨F, h1, h3⟩, show B ≤ F from ?_, show B' ≤ F from ?_⟩
  · rw [← hs]; exact Algebra.adjoin_le h2.1
  · rw [← hs']; exact Algebra.adjoin_le h2.2⟩

end FinSubbialg

/-- _lTf_L0yvrU-23196 (6:26:36) [prop] Over a field, an affine monoid `G = Spec A` is the filtered
projective limit of its quotient monoids of finite type `G_i = Spec B_i`: the points of `G` with
values in `R` are the compatible families of points of the `G_i`. -/
@[buffalo "_lTf_L0yvrU-23196"]
theorem monoid_limit (R : Type*) [CommRing R] [Algebra k R]
    (φ : ∀ B : FinSubbialg k A, B.val →ₐ[k] R)
    (hφ : ∀ (B B' : FinSubbialg k A) (h : B ≤ B'),
      (φ B').comp (Subalgebra.inclusion h) = φ B) :
    ∃! ψ : A →ₐ[k] R, ∀ B : FinSubbialg k A, ψ.comp B.val.val = φ B := by
  refine points_limit (fun B : FinSubbialg k A ↦ B.val) (fun _ _ h ↦ h) (fun a ↦ ?_) R φ hφ
  obtain ⟨B, h1, h2, h3⟩ := exists_fg_subbialgebra (k := k) {a}
  exact ⟨⟨B, h1, h3⟩, h2 (by simp)⟩

end Monoids

section Groups

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- _lTf_L0yvrU-23455 (6:30:55) [prop] If `M` is a subcoalgebra of a commutative Hopf algebra with
antipode `σ`, then `M + σ(M)` is a subcoalgebra stable under `σ`. -/
@[buffalo "_lTf_L0yvrU-23455"]
theorem sup_antipode {M : Submodule k A} (hM : IsSubcoalg M) :
    IsSubcoalg (M ⊔ M.map (HopfAlgebra.antipode k)) ∧
      ∀ x ∈ M ⊔ M.map (HopfAlgebra.antipode k),
        HopfAlgebra.antipode k x ∈ M ⊔ M.map (HopfAlgebra.antipode k) := by
  constructor
  · refine hM.sup ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := hM x hx
    let σ : M →ₗ[k] M.map (HopfAlgebra.antipode k) :=
      (HopfAlgebra.antipode k).restrict fun y hy ↦ Submodule.mem_map_of_mem hy
    refine ⟨TensorProduct.map σ σ (TensorProduct.comm k M M w), ?_⟩
    rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← hw]
    clear hw
    induction w using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  · intro x hx
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add, TauCeti.HopfAlgebra.antipode_antipode]
    exact add_mem (Submodule.mem_sup_right (Submodule.mem_map_of_mem ha))
      (Submodule.mem_sup_left hb)

/-- _lTf_L0yvrU-23455 (6:30:55) [prop] Over a field, every finite subset of a commutative Hopf
algebra lies in a Hopf subalgebra of finite type. -/
@[buffalo "_lTf_L0yvrU-23455"]
theorem exists_fg_hopfSubalgebra (s : Finset A) :
    ∃ B : Subalgebra k A, B.FG ∧ (s : Set A) ⊆ B ∧ B.IsHopfSubalgebra := by
  obtain ⟨D, h1, h2, h3⟩ := exists_fg_subcoalgebra_finset (k := k) s
  obtain ⟨h4, h5⟩ := sup_antipode h2
  obtain ⟨t, ht⟩ := h1.sup (h1.map (HopfAlgebra.antipode k))
  refine ⟨Algebra.adjoin k ((D ⊔ D.map (HopfAlgebra.antipode k) : Submodule k A) : Set A), ⟨t, ?_⟩,
    (h3.trans fun x hx ↦ Submodule.mem_sup_left hx).trans Algebra.subset_adjoin,
    ⟨fun b hb ↦ ?_, fun b hb ↦ antipode_mem_adjoin _ h5 hb⟩⟩
  · rw [← ht, Algebra.adjoin_span]
  · obtain ⟨w, hw⟩ := comul_adjoin_mem _ h4 hb
    exact ⟨w, hw⟩

variable (k A) in
/-- The Hopf subalgebras of finite type of `A`: the quotients of finite type of the group
`Spec A`. -/
def FinHopfSub : Type u := {B : Subalgebra k A // B.FG ∧ B.IsHopfSubalgebra}

namespace FinHopfSub

instance : PartialOrder (FinHopfSub k A) := inferInstanceAs (PartialOrder (Subtype _))

instance : IsDirectedOrder (FinHopfSub k A) := ⟨fun ⟨B, ⟨s, hs⟩, _⟩ ⟨B', ⟨s', hs'⟩, _⟩ ↦ by
  classical
  obtain ⟨F, h1, h2, h3⟩ := exists_fg_hopfSubalgebra (k := k) (s ∪ s')
  rw [Finset.coe_union, Set.union_subset_iff] at h2
  refine ⟨⟨F, h1, h3⟩, show B ≤ F from ?_, show B' ≤ F from ?_⟩
  · rw [← hs]; exact Algebra.adjoin_le h2.1
  · rw [← hs']; exact Algebra.adjoin_le h2.2⟩

/-- The Hopf algebra structure of a Hopf subalgebra (Tau Ceti). -/
noncomputable instance (B : FinHopfSub k A) : HopfAlgebra k B.val := B.property.2.hopfAlgebra

/-- The inclusion, as a morphism of bialgebras: the quotient map `Spec A → Spec B`. -/
noncomputable def incl (B : FinHopfSub k A) : B.val →ₐc[k] A := B.property.2.valBialgHom

theorem incl_apply (B : FinHopfSub k A) (b : B.val) : B.incl b = b := rfl

theorem exists_mem (a : A) : ∃ B : FinHopfSub k A, a ∈ B.val := by
  obtain ⟨B, h1, h2, h3⟩ := exists_fg_hopfSubalgebra (k := k) {a}
  exact ⟨⟨B, h1, h3⟩, h2 (by simp)⟩

end FinHopfSub

variable (k A) in
/-- The homomorphism `G(R) → G_B(R)` for a Hopf subalgebra `B` of finite type. -/
noncomputable def toQuot (R : Type*) [CommRing R] [Algebra k R] (B : FinHopfSub k A) :
    WithConv (A →ₐ[k] R) →* WithConv (B.val →ₐ[k] R) where
  toFun ψ := WithConv.toConv (ψ.ofConv.comp (B.incl : B.val →ₐ[k] A))
  map_one' := WithConv.ofConv_injective (AlgHom.ext fun b ↦
    congrArg (algebraMap k R) (CoalgHomClass.counit_comp_apply B.incl b))
  map_mul' ψ ψ' := congrArg WithConv.toConv (AlgHom.convMul_comp_bialgHom_distrib ψ ψ' B.incl)

/-- _lTf_L0yvrU-23455 (6:30:55) [prop] Over a field, an affine group `G = Spec A` is the filtered
projective limit of its quotient groups of finite type `G_B`: the homomorphisms of groups
`G(R) → G_B(R)` identify `G(R)` with the compatible families. -/
@[buffalo "_lTf_L0yvrU-23455", buffalo "_lTf_L0yvrU-23196"]
theorem group_limit (R : Type*) [CommRing R] [Algebra k R]
    (φ : ∀ B : FinHopfSub k A, WithConv (B.val →ₐ[k] R))
    (hφ : ∀ (B B' : FinHopfSub k A) (h : B ≤ B'),
      (φ B').ofConv.comp (Subalgebra.inclusion h) = (φ B).ofConv) :
    ∃! ψ : WithConv (A →ₐ[k] R), ∀ B : FinHopfSub k A, toQuot k A R B ψ = φ B := by
  obtain ⟨ψ, h1, h2⟩ := points_limit (fun B : FinHopfSub k A ↦ B.val) (fun _ _ h ↦ h)
    FinHopfSub.exists_mem R (fun B ↦ (φ B).ofConv) hφ
  exact ⟨WithConv.toConv ψ, fun B ↦ WithConv.ofConv_injective (h1 B), fun ψ' h ↦
    WithConv.ofConv_injective (h2 ψ'.ofConv fun B ↦ congrArg WithConv.ofConv (h B))⟩

end Groups

end Buffalo.Groupes.Part02
