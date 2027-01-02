/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.GeometricCharacter
public import TauCeti.Algebra.Bialgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 3: tori over a field and their character lattices

Entry `3ULFIl_2Wis-25487` of `docs/buffalo-groupes/index.tex` (session of 11 July 1973): over an
arbitrary field, a torus is determined by its character lattice, equipped with the action of the
Galois group. Let `Ω` be a separable closure of `k` and `π = Gal(Ω/k)`. Affine groups are given by
their commutative Hopf algebras `H`; the characters of the group over `Ω` are the group-like
elements of `Ω ⊗ H`, on which `π` acts through `Ω`.

## Main definitions

* `IsTorusAlg k Ω H`: over `Ω`, the group becomes isomorphic to `𝔾_m^r`.
* `PiLattice π`: the free abelian groups of finite type with a continuous action of `π`.
* `TorusAlg k Ω`: the category of the Hopf algebras of the tori, opposite to that of the tori.
* `charFunctor k Ω : TorusAlg k Ω ⥤ PiLattice Gal(Ω/k)`: the character lattice.

## Main results

* `exists_bialgHom_of_equivariant`: an equivariant homomorphism between the groups of characters
  comes from a unique homomorphism of groups, for all groups diagonalizable over `Ω`.
* `exists_torus_of_lattice`: every lattice with a continuous action is a character lattice.
* `charFunctor_isEquivalence`: the character lattice is an equivalence of categories.
* `torus_iso_iff`: two tori are isomorphic if and only if their character lattices are, as groups
  with an action of `π`.

The construction of the torus of a lattice split by a finite Galois extension is in the Tau Ceti
library (`TauCeti.GaloisDescent`).

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory TensorProduct TauCeti

universe u

section Descent

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]

/-- An element of `Ω ⊗ V` fixed by the Galois group comes from `V`. -/
theorem exists_one_tmul_of_fixed {V : Type u} [AddCommGroup V] [Module k V] (z : Ω ⊗[k] V)
    (hz : ∀ σ : Gal(Ω/k), σ.toLinearMap.rTensor V z = z) : ∃ v : V, 1 ⊗ₜ[k] v = z := by
  let b := Module.Basis.ofVectorSpace k V
  let B := Algebra.TensorProduct.basis Ω b
  have h1 : ∀ (σ : Gal(Ω/k)) (z : Ω ⊗[k] V) i,
      B.repr (σ.toLinearMap.rTensor V z) i = σ (B.repr z i) := by
    intro σ z i
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.basis_repr_tmul,
        Algebra.TensorProduct.basis_repr_tmul]
      simp
    | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  have h2 : ∀ i, ∃ c : k, algebraMap k Ω c = B.repr z i := fun i ↦
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ by rw [← h1, hz]
  choose c hc using h2
  refine ⟨∑ i ∈ (B.repr z).support, c i • b i, ?_⟩
  rw [TensorProduct.tmul_sum]
  conv_rhs => rw [← B.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.TensorProduct.basis_apply, ← hc, TensorProduct.tmul_smul, algebraMap_smul]

variable {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']

/-- A homomorphism of bialgebras over `Ω` which commutes with the Galois group is defined over
`k`. -/
theorem exists_bialgHom_of_smul (F : Ω ⊗[k] H →ₐc[Ω] Ω ⊗[k] H')
    (hF : ∀ (σ : Gal(Ω/k)) x, F (σ • x) = σ • F x) :
    ∃ f : H →ₐc[k] H', ∀ x, Bialgebra.TensorProduct.map (BialgHom.id Ω Ω) f x = F x := by
  have hinj : ∀ {V : Type u} [AddCommGroup V] [Module k V],
      Function.Injective fun v : V ↦ (1 : Ω) ⊗ₜ[k] v := fun {V} _ _ ↦
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := Ω) V
  have h1 : ∀ x : H, ∃ y : H', (1 : Ω) ⊗ₜ[k] y = F (1 ⊗ₜ x) := fun x ↦
    exists_one_tmul_of_fixed _ fun σ ↦ (hF σ (1 ⊗ₜ x)).symm.trans <| by
      congr 1
      rw [ScalarAut.smul_def, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
      exact congrArg (· ⊗ₜ[k] x) (map_one σ)
  choose f hf using h1
  let g : H →ₐ[k] H' :=
    { toFun := f
      map_one' := hinj ((hf 1).trans (map_one F))
      map_mul' := fun x y ↦ hinj <| by
        change (1 : Ω) ⊗ₜ[k] f (x * y) = 1 ⊗ₜ (f x * f y)
        rw [hf, ← mul_one (1 : Ω), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, mul_one,
          ← hf, ← hf, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := hinj <| by
        change (1 : Ω) ⊗ₜ[k] f 0 = 1 ⊗ₜ 0
        rw [hf, tmul_zero, map_zero, tmul_zero]
      map_add' := fun x y ↦ hinj <| by
        change (1 : Ω) ⊗ₜ[k] f (x + y) = 1 ⊗ₜ (f x + f y)
        rw [hf, tmul_add, map_add, tmul_add, hf, hf]
      commutes' := fun r ↦ hinj <| by
        change (1 : Ω) ⊗ₜ[k] f (algebraMap k H r) = 1 ⊗ₜ algebraMap k H' r
        rw [hf, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← mul_one (r • (1 : Ω)),
          ← smul_eq_mul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul]
        exact congrArg _ (map_one F) }
  have hg : ∀ x, (1 : Ω) ⊗ₜ[k] g x = F (1 ⊗ₜ x) := hf
  have h2 : ∀ t : H ⊗[k] H, TensorProduct.map (F : Ω ⊗[k] H →ₗ[Ω] Ω ⊗[k] H') F
      (TensorProduct.AlgebraTensorModule.distribBaseChange k Ω H H (1 ⊗ₜ t)) =
      TensorProduct.AlgebraTensorModule.distribBaseChange k Ω H' H'
        (1 ⊗ₜ Algebra.TensorProduct.map g g t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        hg, hg]
      rfl
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  refine ⟨BialgHom.ofAlgHom g (AlgHom.ext fun x ↦ ?_) (AlgHom.ext fun x ↦ ?_), fun z ↦ ?_⟩
  · apply FaithfulSMul.algebraMap_injective k Ω
    have h3 := CoalgHomClass.counit_comp_apply F ((1 : Ω) ⊗ₜ[k] x)
    rw [← hg, TensorProduct.counit_tmul, TensorProduct.counit_tmul] at h3
    simpa [Algebra.smul_def] using h3
  · apply hinj
    apply (TensorProduct.AlgebraTensorModule.distribBaseChange k Ω H' H').injective
    have h3 := (CoalgHomClass.map_comp_comul_apply F ((1 : Ω) ⊗ₜ[k] x)).symm
    rw [← hg] at h3
    have h4 := TensorProduct.comulAlgHom_baseChange (R := k) (T := Ω) (G := H) (1 ⊗ₜ x)
    have h5 := TensorProduct.comulAlgHom_baseChange (R := k) (T := Ω) (G := H') (1 ⊗ₜ g x)
    rw [Algebra.TensorProduct.map_tmul] at h4 h5
    exact (h2 _).symm.trans ((congrArg _ h4.symm).trans (h3.symm.trans h5))
  · induction z using TensorProduct.inductionOn with
    | tmul a x =>
      have h3 : a ⊗ₜ[k] x = a • ((1 : Ω) ⊗ₜ[k] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h3, map_smul, map_smul, ← hg]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]

end Descent

section Characters

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]

/-- The affine group of Hopf algebra `H` is a torus: over `Ω` it is isomorphic to `𝔾_m^r`. -/
def IsTorusAlg (H : Type u) [CommRing H] [HopfAlgebra k H] : Prop :=
  ∃ r : ℕ, Nonempty (MonoidAlgebra Ω (Multiplicative (Fin r → ℤ)) ≃ₐc[Ω] Ω ⊗[k] H)

/-- The group of characters over `Ω`. -/
abbrev Characters (H : Type u) [CommRing H] [HopfAlgebra k H] := GroupLike Ω (Ω ⊗[k] H)

variable {k Ω} {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']

/-- A group is diagonalizable over `Ω` if its algebra is generated by its characters. This is the
case of a group isomorphic to `D(M)` over `Ω`. -/
theorem span_characters_of_equiv {M : Type*} [CommGroup M]
    (e : MonoidAlgebra Ω M ≃ₐc[Ω] Ω ⊗[k] H) :
    Submodule.span Ω (Set.range (GroupLike.val : Characters k Ω H → _)) = ⊤ := by
  refine top_unique fun z _ ↦ ?_
  obtain ⟨x, rfl⟩ := (EquivLike.surjective e) z
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)
  | single m a =>
    have h1 : MonoidAlgebra.single m a = a • MonoidAlgebra.single m (1 : Ω) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, (MonoidAlgebra.isGroupLikeElem_of (R := Ω) (A := Ω) m).map e⟩, rfl⟩)

/-- 3ULFIl_2Wis-25487 (7:04:47) [prop] Let `G` and `G'` be two affine groups over `k`, with `G'`
diagonalizable over `Ω`. Every equivariant homomorphism from the characters of `G'` to those of `G`
comes from a unique homomorphism of groups `G → G'`. -/
@[buffalo "3ULFIl_2Wis-25487"]
theorem exists_bialgHom_of_equivariant [IsGalois k Ω]
    (hH : Submodule.span Ω (Set.range (GroupLike.val : Characters k Ω H → _)) = ⊤)
    (m : Characters k Ω H →* Characters k Ω H')
    (hm : ∀ (σ : Gal(Ω/k)) x, m (σ • x) = σ • m x) :
    ∃! f : H →ₐc[k] H', (Bialgebra.TensorProduct.map (BialgHom.id Ω Ω) f).mapGroupLike = m := by
  let F : Ω ⊗[k] H →ₐc[Ω] Ω ⊗[k] H' :=
    (MonoidAlgebra.liftGroupLikeBialgHom.comp (MonoidAlgebra.mapDomainBialgHom Ω m)).comp
      (TauCeti.GroupLike.evaluationBialgEquiv Ω (Ω ⊗[k] H) hH).symm.toBialgHom
  have h1 : ∀ x : Characters k Ω H, F x.val = (m x).val := fun x ↦ by
    have h2 : (TauCeti.GroupLike.evaluationBialgEquiv Ω (Ω ⊗[k] H) hH).symm x.val =
        MonoidAlgebra.single x 1 := by
      apply EquivLike.injective (TauCeti.GroupLike.evaluationBialgEquiv Ω (Ω ⊗[k] H) hH)
      rw [BialgEquiv.apply_symm_apply, TauCeti.GroupLike.evaluationBialgEquiv_apply,
        MonoidAlgebra.liftGroupLikeBialgHom_single, one_smul]
    change MonoidAlgebra.liftGroupLikeBialgHom (MonoidAlgebra.mapDomainBialgHom Ω m
      ((TauCeti.GroupLike.evaluationBialgEquiv Ω (Ω ⊗[k] H) hH).symm x.val)) = _
    rw [h2, MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.liftGroupLikeBialgHom_single,
      one_smul]
  have h3 : F.mapGroupLike = m := MonoidHom.ext fun x ↦ GroupLike.val_injective
    ((BialgHom.val_mapGroupLike _ _).trans (h1 x))
  obtain ⟨f, hf⟩ := exists_bialgHom_of_smul F fun σ ↦
    (BialgHom.map_smul_iff_groupLike F hH σ).2 fun x ↦ by rw [h3, hm]
  refine ⟨f, MonoidHom.ext fun x ↦ GroupLike.val_injective
    ((BialgHom.val_mapGroupLike _ _).trans ((hf _).trans (h1 x))), fun g hg ↦ ?_⟩
  have h4 : ∀ z, Bialgebra.TensorProduct.map (BialgHom.id Ω Ω) g z =
      Bialgebra.TensorProduct.map (BialgHom.id Ω Ω) f z := fun z ↦ by
    have hz : z ∈ Submodule.span Ω (Set.range (GroupLike.val : Characters k Ω H → _)) :=
      hH ▸ trivial
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := hz
      rw [hf, h1, ← hg, BialgHom.val_mapGroupLike]
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, map_smul, hx]
  ext x
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := Ω) H' (h4 (1 ⊗ₜ x))

/-- The Galois group acts continuously on the characters: the stabilizers are open. -/
theorem isOpen_stabilizer_character [IsGalois k Ω] (x : Characters k Ω H) :
    IsOpen (MulAction.stabilizer Gal(Ω/k) x : Set Gal(Ω/k)) := by
  have h1 : ∀ z : Ω ⊗[k] H, ∀ᶠ σ : Gal(Ω/k) in nhds 1, σ • z = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a h =>
      have h2 : FiniteDimensional k (IntermediateField.adjoin k {a}) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
      refine Filter.mem_of_superset ((IntermediateField.fixingSubgroup_isOpen
        (IntermediateField.adjoin k {a})).mem_nhds (one_mem _)) fun σ hσ ↦ ?_
      change σ • a ⊗ₜ[k] h = a ⊗ₜ h
      rw [ScalarAut.smul_def, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
      exact congrArg (· ⊗ₜ[k] h) (hσ ⟨a, IntermediateField.mem_adjoin_simple_self k a⟩)
    | add x y hx hy => filter_upwards [hx, hy] with σ h h' using by rw [smul_add, h, h']
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [h1 x.val] with σ hσ using GroupLike.val_injective hσ

/-- A group is a torus if and only if it is diagonalizable over `Ω` and its group of characters is
free of finite type. -/
theorem isTorusAlg_iff : IsTorusAlg k Ω H ↔
    Submodule.span Ω (Set.range (GroupLike.val : Characters k Ω H → _)) = ⊤ ∧
      ∃ r : ℕ, Nonempty (Characters k Ω H ≃* Multiplicative (Fin r → ℤ)) := by
  constructor
  · rintro ⟨r, ⟨e⟩⟩
    exact ⟨span_characters_of_equiv e, r,
      ⟨e.symm.mapGroupLike.trans (TauCeti.MonoidAlgebra.groupLikeEquiv (R := Ω))⟩⟩
  · rintro ⟨h, r, ⟨e⟩⟩
    exact ⟨r, ⟨(MonoidAlgebra.domCongrBialgEquiv Ω Ω e.symm).trans
      (TauCeti.GroupLike.evaluationBialgEquiv Ω (Ω ⊗[k] H) h)⟩⟩

/-- If the characters over an extension `L ⊆ Ω` generate `L ⊗ H`, the characters over `Ω` generate
`Ω ⊗ H`. -/
theorem span_characters_of_tower {L : Type u} [Field L] [Algebra k L] [Algebra L Ω]
    [IsScalarTower k L Ω]
    (h2 : Submodule.span L (Set.range (GroupLike.val : Characters k L H → _)) = ⊤) :
    Submodule.span Ω (Set.range (GroupLike.val : Characters k Ω H → _)) = ⊤ := by
  have h3 : ∀ z : L ⊗[k] H, Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L Ω)
      (AlgHom.id k H) z ∈
        Submodule.span Ω (Set.range (GroupLike.val : Characters k Ω H → _)) := fun z ↦ by
    have hz : z ∈ Submodule.span L (Set.range (GroupLike.val : Characters k L H → _)) :=
      h2 ▸ trivial
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := hz
      exact Submodule.subset_span ⟨groupLikeScalarTowerHom (K := Ω) x,
        val_groupLikeScalarTowerHom x⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      have h4 : c • x = (c ⊗ₜ[k] (1 : H)) * x := by
        rw [Algebra.smul_def]
        rfl
      have h5 : Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L Ω) (AlgHom.id k H) (c • x) =
          algebraMap L Ω c •
            Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L Ω) (AlgHom.id k H) x := by
        rw [h4, map_mul, Algebra.TensorProduct.map_tmul, Algebra.smul_def, map_one]
        rfl
      rw [h5]
      exact Submodule.smul_mem _ _ hx
  refine top_unique fun z _ ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul c h =>
    have h6 : c ⊗ₜ[k] h = c • ((1 : Ω) ⊗ₜ[k] h) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h7 := h3 (1 ⊗ₜ h)
    rw [Algebra.TensorProduct.map_tmul, map_one] at h7
    rw [h6]
    exact Submodule.smul_mem _ _ h7
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

theorem baseChange_comp_apply {H'' : Type u} [CommRing H''] [HopfAlgebra k H''] (f : H →ₐc[k] H')
    (g : H' →ₐc[k] H'') (z : Ω ⊗[k] H) :
    Bialgebra.TensorProduct.map (BialgHom.id Ω Ω) (g.comp f) z =
      Bialgebra.TensorProduct.map (BialgHom.id Ω Ω) g
        (Bialgebra.TensorProduct.map (BialgHom.id Ω Ω) f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem baseChange_id_apply (z : Ω ⊗[k] H) :
    Bialgebra.TensorProduct.map (BialgHom.id Ω Ω) (BialgHom.id k H) z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => rw [map_add, hx, hy]

/-- A lattice with a continuous action of `π`: a free abelian group of finite type, written
multiplicatively, on which `π` acts by automorphisms with open stabilizers. -/
structure PiLattice (π : Type u) [Group π] [TopologicalSpace π] where
  /-- The abelian group, written multiplicatively. -/
  grp : Type u
  [commGroup : CommGroup grp]
  /-- The action of `π`. -/
  [action : MulDistribMulAction π grp]
  isLattice : ∃ r : ℕ, Nonempty (grp ≃* Multiplicative (Fin r → ℤ))
  isOpen_stabilizer (x : grp) : IsOpen (MulAction.stabilizer π x : Set π)

namespace PiLattice

variable {π : Type u} [Group π] [TopologicalSpace π]

attribute [instance] commGroup action

/-- A homomorphism which commutes with the actions of `π`. -/
@[ext]
structure Hom (A B : PiLattice π) where
  /-- The homomorphism of groups. -/
  hom : A.grp →* B.grp
  smul (σ : π) (a : A.grp) : hom (σ • a) = σ • hom a

instance : Category (PiLattice π) where
  Hom := Hom
  id A := ⟨MonoidHom.id A.grp, fun _ _ ↦ rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun σ a ↦ (congrArg g.hom (f.smul σ a)).trans (g.smul σ _)⟩

theorem hom_ext {A B : PiLattice π} {f g : A ⟶ B} (h : ∀ a, f.hom a = g.hom a) : f = g :=
  Hom.ext (MonoidHom.ext h)

/-- An equivariant isomorphism of groups. -/
def isoMk {A B : PiLattice π} (e : A.grp ≃* B.grp) (he : ∀ (σ : π) a, e (σ • a) = σ • e a) :
    A ≅ B where
  hom := ⟨e.toMonoidHom, he⟩
  inv := ⟨e.symm.toMonoidHom, fun σ b ↦ e.injective (by
    refine (e.apply_symm_apply _).trans ((he σ _).trans ?_).symm
    exact congrArg (σ • ·) (e.apply_symm_apply b))⟩
  hom_inv_id := hom_ext fun a ↦ e.symm_apply_apply a
  inv_hom_id := hom_ext fun b ↦ e.apply_symm_apply b

/-- The elements of `π` which act trivially form a neighbourhood of `1`. -/
theorem eventually_smul_eq (Γ : PiLattice π) : ∀ᶠ σ : π in nhds 1, ∀ x : Γ.grp, σ • x = x := by
  obtain ⟨r, ⟨e⟩⟩ := Γ.isLattice
  have : Group.FG Γ.grp := Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  obtain ⟨S, hS, hf⟩ := Group.fg_iff.1 this
  have h1 : ∀ᶠ σ : π in nhds 1, ∀ x ∈ S, σ • x = x := (Set.Finite.eventually_all hf).2 fun x _ ↦
    (Γ.isOpen_stabilizer x).mem_nhds (one_mem (MulAction.stabilizer π x))
  filter_upwards [h1] with σ hσ x
  have hx : x ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact hσ x hx
  | one => exact smul_one σ
  | mul x y _ _ hx hy => rw [smul_mul', hx, hy]
  | inv x _ hx => rw [smul_inv', hx]

end PiLattice

/-- 3ULFIl_2Wis-25487 (7:04:47) [prop] Every lattice with a continuous action of the Galois group is
the character lattice of a torus over `k`. -/
@[buffalo "3ULFIl_2Wis-25487"]
theorem exists_torus_of_lattice [IsGalois k Ω] (Γ : PiLattice Gal(Ω/k)) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H), IsTorusAlg k Ω H ∧
      ∃ e : Characters k Ω H ≃* Γ.grp, ∀ (σ : Gal(Ω/k)) x, e (σ • x) = σ • e x := by
  -- the action factors through a finite Galois extension `L`
  obtain ⟨L, hL, hLn, hLU⟩ := (krullTopology_mem_nhds_one_iff_of_normal k Ω _).1
    Γ.eventually_smul_eq
  have hLs : Algebra.IsSeparable k L := Algebra.isSeparable_tower_bot_of_isSeparable k L Ω
  have : IsGalois k L := ⟨⟩
  let a : Gal(Ω/k) →* MulAut Γ.grp := MulDistribMulAction.toMulAut _ _
  have hs : Function.Surjective (AlgEquiv.restrictNormalHom (F := k) (K₁ := Ω) L) :=
    AlgEquiv.restrictNormalHom_surjective Ω
  let ρ₀ : Gal(L/k) →* MulAut Γ.grp := MonoidHom.liftOfSurjective _ hs ⟨a, fun σ hσ ↦ by
    rw [L.restrictNormalHom_ker] at hσ
    exact MulEquiv.ext (hLU hσ)⟩
  have hρ₀ : ∀ σ : Gal(Ω/k), ρ₀ (AlgEquiv.restrictNormalHom L σ) = a σ := fun σ ↦
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ σ
  let ρ : Representation ℤ Gal(L/k) (Additive Γ.grp) :=
    { toFun := fun τ ↦ (MonoidHom.toAdditive (ρ₀ τ).toMonoidHom).toIntLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun x y ↦ by rw [map_mul]; rfl }
  let H := GaloisDescent.groupAlgebraInvariants ρ
  let e : Characters k Ω H ≃* Γ.grp :=
    (GaloisDescent.groupAlgebraInvariantsGeometricCharacterEquiv (K := Ω) ρ).trans
      (MulEquiv.multiplicativeAdditive Γ.grp)
  have he : ∀ (σ : Gal(Ω/k)) x, e (σ • x) = σ • e x := fun σ x ↦ by
    have h1 := GaloisDescent.groupAlgebraInvariantsGeometricCharacterEquiv_smul (K := Ω) ρ σ
      (AlgEquiv.restrictNormalHom L σ) (fun a ↦ (AlgEquiv.restrictNormal_commutes σ L a).symm) x
    refine (congrArg (MulEquiv.multiplicativeAdditive Γ.grp) h1).trans ?_
    change ρ₀ (AlgEquiv.restrictNormalHom L σ) (e x) = _
    rw [hρ₀]
    rfl
  obtain ⟨r, ⟨f⟩⟩ := Γ.isLattice
  refine ⟨H, _, _, isTorusAlg_iff.2 ⟨?_, r, ⟨e.trans f⟩⟩, e, he⟩
  exact span_characters_of_tower (L := L) (span_characters_of_equiv (k := k) (Ω := L)
    (GaloisDescent.groupAlgebraInvariantsBaseChangeBialgEquiv ρ).symm)

end Characters

section Equivalence

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]

/-- The category of the Hopf algebras of the tori over `k`. It is opposite to the category of the
tori, `Spec` being fully faithful on commutative Hopf algebras. -/
abbrev TorusAlg := ObjectProperty.FullSubcategory fun H : CommHopfAlgCat.{u} k ↦ IsTorusAlg k Ω H

variable [IsGalois k Ω]

/-- 3ULFIl_2Wis-25487 (7:04:47) [prop] The character lattice of a torus, with its Galois action. -/
@[buffalo "3ULFIl_2Wis-25487"]
noncomputable def charFunctor : TorusAlg k Ω ⥤ PiLattice Gal(Ω/k) where
  obj H :=
    { grp := Characters k Ω H.obj
      isLattice := (isTorusAlg_iff.1 H.property).2
      isOpen_stabilizer := isOpen_stabilizer_character }
  map f :=
    { hom := (Bialgebra.TensorProduct.map (BialgHom.id Ω Ω) f.hom.hom).mapGroupLike
      smul := BialgHom.mapGroupLike_baseChangeMap_smul f.hom.hom }
  map_id _ := PiLattice.hom_ext fun x ↦ GroupLike.val_injective <|
    (BialgHom.val_mapGroupLike _ _).trans (baseChange_id_apply x.val)
  map_comp f g := PiLattice.hom_ext fun x ↦ GroupLike.val_injective <|
    (BialgHom.val_mapGroupLike _ _).trans <|
      (baseChange_comp_apply f.hom.hom g.hom.hom x.val).trans <|
        ((BialgHom.val_mapGroupLike _ _).trans (congrArg _ (BialgHom.val_mapGroupLike _ _))).symm

instance : (charFunctor k Ω).Faithful where
  map_injective {H H' f g} h := by
    ext : 2
    exact (exists_bialgHom_of_equivariant (isTorusAlg_iff.1 H.property).1 _
      (BialgHom.mapGroupLike_baseChangeMap_smul f.hom.hom)).unique rfl
      (congrArg PiLattice.Hom.hom h).symm

instance : (charFunctor k Ω).Full where
  map_surjective {H H'} m := by
    obtain ⟨f, hf, -⟩ := exists_bialgHom_of_equivariant (isTorusAlg_iff.1 H.property).1 m.hom m.smul
    exact ⟨ObjectProperty.homMk (CommHopfAlgCat.ofHom f), PiLattice.Hom.ext hf⟩

instance : (charFunctor k Ω).EssSurj where
  mem_essImage Γ := by
    obtain ⟨H, _, _, hH, e, he⟩ := exists_torus_of_lattice Γ
    exact ⟨⟨.of k H, hH⟩, ⟨PiLattice.isoMk e he⟩⟩

/-- 3ULFIl_2Wis-25487 (7:04:47) [prop] **Let `Ω` be a separable closure of `k`. The tori over `k`
correspond to the free abelian groups of finite type with a continuous action of `Gal(Ω/k)`: the
character lattice is an equivalence from the category of the Hopf algebras of the tori, opposite to
the category of the tori.** -/
@[buffalo "3ULFIl_2Wis-25487"]
instance charFunctor_isEquivalence : (charFunctor k Ω).IsEquivalence where

/-- 3ULFIl_2Wis-25487 (7:04:47) [prop] Two tori over `k` are isomorphic as group schemes if and only
if there is an isomorphism between their character lattices which commutes with the action of the
Galois group. -/
@[buffalo "3ULFIl_2Wis-25487"]
theorem torus_iso_iff (H H' : TorusAlg k Ω) :
    Nonempty ((AlgebraicGeometry.hopfSpec (.of k)).obj (.op H.obj) ≅
        (AlgebraicGeometry.hopfSpec (.of k)).obj (.op H'.obj)) ↔
      ∃ e : Characters k Ω H.obj ≃* Characters k Ω H'.obj,
        ∀ (σ : Gal(Ω/k)) x, e (σ • x) = σ • e x := by
  constructor
  · rintro ⟨i⟩
    let j : H' ≅ H := ObjectProperty.isoMk _
      (AlgebraicGeometry.hopfSpec.fullyFaithful.preimageIso i).unop
    let l := (charFunctor k Ω).mapIso j.symm
    refine ⟨{ toFun := l.hom.hom
              invFun := l.inv.hom
              left_inv := fun x ↦ DFunLike.congr_fun (congrArg PiLattice.Hom.hom l.hom_inv_id) x
              right_inv := fun x ↦ DFunLike.congr_fun (congrArg PiLattice.Hom.hom l.inv_hom_id) x
              map_mul' := l.hom.hom.map_mul }, l.hom.smul⟩
  · rintro ⟨e, he⟩
    let l : (charFunctor k Ω).obj H ≅ (charFunctor k Ω).obj H' := PiLattice.isoMk e he
    let j : H ≅ H' := (charFunctor k Ω).preimageIso l
    exact ⟨(AlgebraicGeometry.hopfSpec (.of k)).mapIso
      ((ObjectProperty.ι _).mapIso j.symm).op⟩

end Equivalence

end Buffalo.Groupes.Part03
