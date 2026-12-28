/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart04h
public import Buffalo.AlgebraicGeometry.AGPart05e
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 05: morphisms to projective space, flag bundles

The morphisms from a scheme to the projective space `ℙⁿ` are the invertible quotients of
`𝒪ⁿ⁺¹`, that is, the invertible sheaves with `n + 1` sections that generate them. Over an affine
base, the functor of flags of locally free quotients is representable.

## Implementation notes

A quotient on a scheme `T` over `Spec R` is given by its restrictions to the affine schemes over
`T` (`QuotientFamily`). For two submodules `N₁`, `N₂` of `P`, the inclusion `N₁ ≤ N₂` is expressed
as the invariance of `N₁ × N₂ ⊂ P × P` under the automorphism `(a, b) ↦ (a, a + b)`, so the scheme
of flags is an equalizer of morphisms to Grassmannian bundles.

## References

* the Buffalo lectures on algebraic geometry (1973), 21 June 1973, video `thSz9ZHDK9o`, 8:49:07 and
  10:19:44 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian

universe u

namespace Buffalo.AG.Part05

noncomputable section

open QuotientFamily

/-! ### Morphisms to the projective space -/

section Sections

variable {R : Type u} [CommRing R] {n : ℕ}

variable (R n) in
/-- The projective space `ℙⁿ` over `R`: the scheme of the invertible quotients of `Rⁿ⁺¹`. -/
abbrev projectiveSpace : Scheme.{u} := scheme R (Fin (n + 1) → R) 1

section

variable {A : Type u} [CommRing A] [Algebra R A]

/-- The section number `i` of the invertible quotient `L` of `Aⁿ⁺¹`: the class of `1 ⊗ e_i`. -/
def quotSection (N : Module.Grassmannian A (A ⊗[R] (Fin (n + 1) → R)) 1) (i : Fin (n + 1)) :
    (A ⊗[R] (Fin (n + 1) → R)) ⧸ N.toSubmodule :=
  Submodule.Quotient.mk (1 ⊗ₜ Pi.single i 1)

theorem span_tmul_single : Submodule.span A (Set.range fun i : Fin (n + 1) =>
    (1 : A) ⊗ₜ[R] (Pi.single i 1 : Fin (n + 1) → R)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul a v =>
    have h1 : a ⊗ₜ[R] v = ∑ i, (v i • a) • (1 : A) ⊗ₜ[R] (Pi.single i 1 : Fin (n + 1) → R) := by
      conv_lhs => rw [← Finset.univ_sum_single v, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul,
        ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h1]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem span_quotSection (N : Module.Grassmannian A (A ⊗[R] (Fin (n + 1) → R)) 1) :
    Submodule.span A (Set.range (quotSection N)) = ⊤ := by
  have h1 : Set.range (quotSection N) = N.toSubmodule.mkQ '' (Set.range fun i : Fin (n + 1) =>
      (1 : A) ⊗ₜ[R] (Pi.single i 1 : Fin (n + 1) → R)) := by
    rw [← Set.range_comp]
    rfl
  rw [h1, ← Submodule.map_span, span_tmul_single, Submodule.map_top, Submodule.range_mkQ]

/-- An invertible module `L` with sections `s₀, …, sₙ` that generate it is an invertible quotient of
`Aⁿ⁺¹`, in a unique way. -/
theorem existsUnique_grassmannian (L : Type u) [AddCommGroup L] [Module A L]
    [Module.Invertible A L] (s : Fin (n + 1) → L) (hs : Submodule.span A (Set.range s) = ⊤) :
    ∃! N : Module.Grassmannian A (A ⊗[R] (Fin (n + 1) → R)) 1,
      ∃ e : ((A ⊗[R] (Fin (n + 1) → R)) ⧸ N.toSubmodule) ≃ₗ[A] L,
        ∀ i, e (quotSection N i) = s i := by
  let _ : Module R L := Module.compHom L (algebraMap R A)
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let φ : A ⊗[R] (Fin (n + 1) → R) →ₗ[A] L :=
    LinearMap.liftBaseChange A (Fintype.linearCombination R s)
  have hφ : ∀ i, φ ((1 : A) ⊗ₜ[R] (Pi.single i 1 : Fin (n + 1) → R)) = s i := by
    intro i
    have h1 : φ ((1 : A) ⊗ₜ[R] (Pi.single i 1 : Fin (n + 1) → R)) =
        (1 : A) • Fintype.linearCombination R s (Pi.single i 1) :=
      LinearMap.liftBaseChange_tmul _ _ _ _
    rw [h1, Fintype.linearCombination_apply_single, one_smul, one_smul]
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hφ i⟩
  refine ⟨ofSurjective φ hsurj (Part04.rankAtStalk_eq_one L),
    ⟨(Submodule.quotEquivOfEq _ _ (toSubmodule_ofSurjective _ _ _)).trans
      (φ.quotKerEquivOfSurjective hsurj), hφ⟩, ?_⟩
  rintro N ⟨e, he⟩
  refine Module.Grassmannian.ext ?_
  have h1 : e.toLinearMap ∘ₗ N.toSubmodule.mkQ = φ := by
    refine LinearMap.ext_on (s := Set.range fun i : Fin (n + 1) =>
      (1 : A) ⊗ₜ[R] (Pi.single i 1 : Fin (n + 1) → R)) span_tmul_single ?_
    rintro _ ⟨i, rfl⟩
    exact (he i).trans (hφ i).symm
  rw [toSubmodule_ofSurjective, ← h1, LinearEquiv.ker_comp, Submodule.ker_mkQ]

end

/-- thSz9ZHDK9o-31747 (8:49:07) [prop] For a scheme `t : T ⟶ Spec R`, the morphisms `T ⟶ ℙⁿ` over
`R` are the invertible quotients of `𝒪_Tⁿ⁺¹`. (`T` is arbitrary; for an absolute scheme `T`, take
`R = ℤ`.) The description by sections is `prop_31747_sections`. -/
@[buffalo "thSz9ZHDK9o-31747"]
def prop_31747_homEquiv {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    {h : T ⟶ projectiveSpace R n // h ≫ toSpec R (Fin (n + 1) → R) 1 = t} ≃
      QuotientFamily (Fin (n + 1) → R) 1 t :=
  homEquiv _ _ t

/-- thSz9ZHDK9o-31747 (8:49:07) [prop] The invertible quotients of `𝒪ⁿ⁺¹` are the invertible sheaves
`L` with `n + 1` sections which generate `L`: on `Spec A`, a quotient of `Aⁿ⁺¹` of rank `1` is an
invertible module, generated by the classes of the `e_i`; and an invertible module `L` with sections
`s_i` that generate it is isomorphic to a unique quotient, by an isomorphism that sends the class of
`e_i` to `s_i`. -/
@[buffalo "thSz9ZHDK9o-31747"]
theorem prop_31747_sections (A : Type u) [CommRing A] [Algebra R A] :
    (∀ N : Module.Grassmannian A (A ⊗[R] (Fin (n + 1) → R)) 1,
      Module.Invertible A ((A ⊗[R] (Fin (n + 1) → R)) ⧸ N.toSubmodule) ∧
        Submodule.span A (Set.range (quotSection N)) = ⊤) ∧
    ∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] (s : Fin (n + 1) → L),
      Submodule.span A (Set.range s) = ⊤ →
        ∃! N : Module.Grassmannian A (A ⊗[R] (Fin (n + 1) → R)) 1,
          ∃ e : ((A ⊗[R] (Fin (n + 1) → R)) ⧸ N.toSubmodule) ≃ₗ[A] L,
            ∀ i, e (quotSection N i) = s i :=
  ⟨fun N => ⟨Part04.invertible_of_rankAtStalk_eq_one _ N.rankAtStalk_eq, span_quotSection N⟩,
    fun L _ _ _ s hs => existsUnique_grassmannian L s hs⟩

end Sections

/-! ### Flags -/

section Flags

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {k l : ℕ}

section

variable {A : Type u} [CommRing A] [Algebra R A]

/-- The components of an element of `A ⊗ (M × M)`. -/
abbrev splitTensor : A ⊗[R] (M × M) ≃ₗ[A] (A ⊗[R] M) × (A ⊗[R] M) :=
  TensorProduct.prodRight R A A M M

/-- The quotient `L × L'` of `A ⊗ (M × M)` defined by two quotients `L`, `L'` of `A ⊗ M`. -/
def prodPoint (N : Module.Grassmannian A (A ⊗[R] M) k) (N' : Module.Grassmannian A (A ⊗[R] M) l) :
    Module.Grassmannian A (A ⊗[R] (M × M)) (k + l) :=
  ofSurjective ((N.toSubmodule.mkQ.prodMap N'.toSubmodule.mkQ) ∘ₗ splitTensor.toLinearMap)
    ((Prod.map_surjective.2 ⟨Submodule.mkQ_surjective _, Submodule.mkQ_surjective _⟩).comp
      splitTensor.surjective) fun p => by
    rw [Module.rankAtStalk_prod, Pi.add_apply, N.rankAtStalk_eq, N'.rankAtStalk_eq]

theorem mem_prodPoint {N : Module.Grassmannian A (A ⊗[R] M) k}
    {N' : Module.Grassmannian A (A ⊗[R] M) l} {z : A ⊗[R] (M × M)} :
    z ∈ (prodPoint N N').toSubmodule ↔
      (splitTensor z).1 ∈ N.toSubmodule ∧ (splitTensor z).2 ∈ N'.toSubmodule := by
  have h1 : (prodPoint N N').toSubmodule = LinearMap.ker
      ((N.toSubmodule.mkQ.prodMap N'.toSubmodule.mkQ) ∘ₗ splitTensor.toLinearMap) :=
    toSubmodule_ofSurjective _ _ _
  rw [h1, LinearMap.mem_ker, Prod.ext_iff]
  exact and_congr (Submodule.Quotient.mk_eq_zero _) (Submodule.Quotient.mk_eq_zero _)

theorem splitTensor_rTensor {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (z : A ⊗[R] (M × M)) : splitTensor (f.toLinearMap.rTensor (M × M) z) =
      (f.toLinearMap.rTensor M (splitTensor z).1, f.toLinearMap.rTensor M (splitTensor z).2) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Prod.fst_add, Prod.snd_add, map_add,
      map_add, Prod.mk_add_mk]
  | tmul a m => rfl

theorem map_prodPoint {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (N : Module.Grassmannian A (A ⊗[R] M) k) (N' : Module.Grassmannian A (A ⊗[R] M) l) :
    map f (prodPoint N N') = prodPoint (map f N) (map f N') := by
  refine grassmannian_eq_of_le ?_
  rw [map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := mem_prodPoint.1 hz
  refine mem_prodPoint.2 ?_
  rw [splitTensor_rTensor]
  exact ⟨rTensor_mem_map f h1, rTensor_mem_map f h2⟩

variable (R M) in
/-- The automorphism `(a, b) ↦ (a, a + b)` of `M × M`. -/
def shear : M × M →ₗ[R] M × M :=
  (LinearMap.fst R M M).prod (LinearMap.fst R M M + LinearMap.snd R M M)

theorem shear_surjective : Function.Surjective (shear R M) := fun z =>
  ⟨(z.1, z.2 - z.1), Prod.ext rfl (add_sub_cancel _ _)⟩

theorem splitTensor_shear (z : A ⊗[R] (M × M)) : splitTensor ((shear R M).baseChange A z) =
    ((splitTensor z).1, (splitTensor z).1 + (splitTensor z).2) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    exact Prod.ext rfl (add_add_add_comm _ _ _ _)
  | tmul a m =>
    exact Prod.ext rfl (TensorProduct.tmul_add a m.1 m.2)

/-- `N ≤ N'` if and only if `N × N'` is invariant under `(a, b) ↦ (a, a + b)`. -/
theorem le_iff_shear (N : Module.Grassmannian A (A ⊗[R] M) k)
    (N' : Module.Grassmannian A (A ⊗[R] M) l) (h : IsGeneratedBy (shear R M) (prodPoint N N')) :
    N.toSubmodule ≤ N'.toSubmodule ↔
      prodPoint N N' = comapPoint (shear R M) (prodPoint N N') h := by
  constructor
  · intro hle
    refine grassmannian_eq_of_le fun z hz => ?_
    obtain ⟨h1, h2⟩ := mem_prodPoint.1 hz
    rw [mem_comapPoint, mem_prodPoint, splitTensor_shear]
    exact ⟨h1, add_mem (hle h1) h2⟩
  · intro heq x hx
    have h1 : splitTensor.symm (x, 0) ∈ (prodPoint N N').toSubmodule := by
      rw [mem_prodPoint, LinearEquiv.apply_symm_apply]
      exact ⟨hx, zero_mem _⟩
    rw [heq, mem_comapPoint, mem_prodPoint, splitTensor_shear, LinearEquiv.apply_symm_apply,
      add_zero] at h1
    exact h1.2

end

variable {T T' : Scheme.{u}} {t : T ⟶ Spec (.of R)} {t' : T' ⟶ Spec (.of R)}

/-- The quotient `L × L'` of `(M × M)_T` defined by two quotients of `M_T`. -/
def prodFamily (y : QuotientFamily M k t) (z : QuotientFamily M l t) :
    QuotientFamily (M × M) (k + l) t where
  pt A _ _ a ha := prodPoint (y.pt A a ha) (z.pt A a ha)
  map_pt A B _ _ _ _ f a ha hb := by
    rw [map_prodPoint, y.map_pt A B f a ha hb, z.map_pt A B f a ha hb]

/-- The transform of a quotient of `(M × M)_T` by `(a, b) ↦ (a, a + b)`. -/
def shearFamily (y : QuotientFamily (M × M) k t) : QuotientFamily (M × M) k t :=
  comapFamily (shear R M) y fun _ _ _ _ _ => isGeneratedBy_of_surjective shear_surjective _

/-- The relation `M_T → L → L'` between two quotients `L`, `L'` of `M_T`: the kernel of the first is
contained in the kernel of the second, on every affine scheme over `T`. -/
def FamilyLE (y : QuotientFamily M k t) (z : QuotientFamily M l t) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ T) (ha : a ≫ t = specStr R A),
    (y.pt A a ha).toSubmodule ≤ (z.pt A a ha).toSubmodule

theorem familyLE_iff (y : QuotientFamily M k t) (z : QuotientFamily M l t) :
    FamilyLE y z ↔ (prodFamily y z).toHom = (shearFamily (prodFamily y z)).toHom := by
  constructor
  · intro h
    congr 1
    ext A _ _ a ha : 6
    exact (le_iff_shear _ _ (isGeneratedBy_of_surjective shear_surjective _)).1 (h A a ha)
  · intro h A _ _ a ha
    have h1 : prodFamily y z = shearFamily (prodFamily y z) :=
      (ofHom_toHom _).symm.trans ((ofHom_congr h (toHom_toSpec _) (toHom_toSpec _)).trans
        (ofHom_toHom _))
    refine (le_iff_shear _ _ (isGeneratedBy_of_surjective shear_surjective _)).2 ?_
    exact congrArg (fun w : QuotientFamily (M × M) (k + l) t => w.pt A a ha) h1

variable (M) in
/-- The flags of locally free quotients of `M_T`, of ranks `n 0, n 1, …`:
`M_T → L₀ → L₁ → ⋯ → L_{r-1}`. -/
def FlagFamily {r : ℕ} (n : Fin r → ℕ) (t : T ⟶ Spec (.of R)) : Type _ :=
  {y : ∀ i, QuotientFamily M (n i) t // ∀ i j, i ≤ j → FamilyLE (y i) (y j)}

/-- The inverse image of a flag. -/
def FlagFamily.comap {r : ℕ} {n : Fin r → ℕ} (y : FlagFamily M n t) (g : T' ⟶ T)
    (hg : g ≫ t = t') : FlagFamily M n t' :=
  ⟨fun i => (y.val i).comap g hg, fun i j h A _ _ a ha =>
    y.property i j h A (a ≫ g) (by rw [Category.assoc, hg, ha])⟩

section Construction

variable (R M) {r : ℕ} (n : Fin r → ℕ)

/-- The Grassmannian bundle of `M`, as a scheme over `Spec R`. -/
abbrev bundleOver (P : Type u) [AddCommGroup P] [Module R P] (k : ℕ) : Over (Spec (.of R)) :=
  Over.mk (toSpec R P k)

/-- The product of the Grassmannian bundles of `M` for the ranks `n i`. -/
abbrev bundleProd : Over (Spec (.of R)) := ∏ᶜ fun i => bundleOver R M (n i)

/-- The universal quotient number `i` on the product. -/
def prodUniv (i : Fin r) : QuotientFamily M (n i) (bundleProd R M n).hom :=
  ofHom (Pi.π (fun i => bundleOver R M (n i)) i).left (Over.w _)

/-- The product of the Grassmannian bundles of `M × M` for the ranks `n i + n j`. -/
abbrev pairProd : Over (Spec (.of R)) :=
  ∏ᶜ fun p : {p : Fin r × Fin r // p.1 ≤ p.2} => bundleOver R (M × M) (n p.val.1 + n p.val.2)

/-- The quotients `L_i × L_j`, `i ≤ j`. -/
def pairHom : bundleProd R M n ⟶ pairProd R M n :=
  Pi.lift fun p => Over.homMk
    (prodFamily (prodUniv R M n p.val.1) (prodUniv R M n p.val.2)).toHom (toHom_toSpec _)

/-- The transforms of the quotients `L_i × L_j`, `i ≤ j`, by `(a, b) ↦ (a, a + b)`. -/
def pairShearHom : bundleProd R M n ⟶ pairProd R M n :=
  Pi.lift fun p => Over.homMk
    (shearFamily (prodFamily (prodUniv R M n p.val.1) (prodUniv R M n p.val.2))).toHom
      (toHom_toSpec _)

/-- The flag bundle of `M` for the ranks `n i`. -/
def flagBundle : Over (Spec (.of R)) := equalizer (pairHom R M n) (pairShearHom R M n)

/-- The morphism of the flag bundle to the product of Grassmannian bundles. -/
def flagι : flagBundle R M n ⟶ bundleProd R M n := equalizer.ι _ _

variable {R M n}

theorem comap_prodUniv {Z : Over (Spec (.of R))} (h : Z ⟶ bundleProd R M n) (i : Fin r) :
    (prodUniv R M n i).comap h.left (Over.w h) =
      ofHom (h ≫ Pi.π (fun i => bundleOver R M (n i)) i).left (Over.w _) := by
  rw [prodUniv, ofHom_comap]
  rfl

/-- A morphism to the product factors through the flag bundle if and only if the quotients that it
defines form a flag. -/
theorem comp_pairHom_iff {Z : Over (Spec (.of R))} (h : Z ⟶ bundleProd R M n) :
    h ≫ pairHom R M n = h ≫ pairShearHom R M n ↔
      ∀ i j, i ≤ j → FamilyLE ((prodUniv R M n i).comap h.left (Over.w h))
        ((prodUniv R M n j).comap h.left (Over.w h)) := by
  have h1 : ∀ p : {p : Fin r × Fin r // p.1 ≤ p.2},
      (h ≫ pairHom R M n) ≫ Pi.π _ p = (h ≫ pairShearHom R M n) ≫ Pi.π _ p ↔
        FamilyLE ((prodUniv R M n p.val.1).comap h.left (Over.w h))
          ((prodUniv R M n p.val.2).comap h.left (Over.w h)) := by
    intro p
    let y := prodFamily (prodUniv R M n p.val.1) (prodUniv R M n p.val.2)
    rw [familyLE_iff, Category.assoc, Category.assoc, pairHom, pairShearHom, Pi.lift_comp_π,
      Pi.lift_comp_π]
    have e1 : (prodFamily ((prodUniv R M n p.val.1).comap h.left (Over.w h))
        ((prodUniv R M n p.val.2).comap h.left (Over.w h))).toHom = h.left ≫ y.toHom :=
      toHom_comap y h.left (Over.w h)
    have e2 : (shearFamily (prodFamily ((prodUniv R M n p.val.1).comap h.left (Over.w h))
        ((prodUniv R M n p.val.2).comap h.left (Over.w h)))).toHom =
          h.left ≫ (shearFamily y).toHom :=
      toHom_comap (shearFamily y) h.left (Over.w h)
    rw [e1, e2]
    exact ⟨fun e => congrArg CommaMorphism.left e, fun e => Over.OverMorphism.ext e⟩
  constructor
  · intro e i j hij
    exact (h1 ⟨(i, j), hij⟩).1 (congrArg (· ≫ Pi.π _ _) e)
  · intro e
    exact Pi.hom_ext _ _ fun p => (h1 p).2 (e _ _ p.property)

variable (R M n) in
/-- The universal flag. -/
def flagUniv : FlagFamily M n (flagBundle R M n).hom :=
  ⟨fun i => (prodUniv R M n i).comap (flagι R M n).left (Over.w _),
    (comp_pairHom_iff (flagι R M n)).1 (equalizer.condition _ _)⟩

/-- Every flag is the inverse image of the universal flag by a unique morphism. -/
theorem bijective_flagUniv (t : T ⟶ Spec (.of R)) : Function.Bijective
    fun h : {h : T ⟶ (flagBundle R M n).left // h ≫ (flagBundle R M n).hom = t} =>
      (flagUniv R M n).comap h.val h.property := by
  have key : ∀ (h : T ⟶ (flagBundle R M n).left) (hh : h ≫ (flagBundle R M n).hom = t) (i : Fin r),
      (((flagUniv R M n).comap h hh).val i) = ofHom ((Over.homMk h hh : Over.mk t ⟶ _) ≫
        flagι R M n ≫ Pi.π (fun i => bundleOver R M (n i)) i).left (Over.w _) := fun h hh i =>
    (comap_prodUniv ((Over.homMk h hh : Over.mk t ⟶ _) ≫ flagι R M n) i).trans
      (ofHom_congr (congrArg CommaMorphism.left (Category.assoc _ _ _)) _ _)
  constructor
  · rintro ⟨h, hh⟩ ⟨h', hh'⟩ e
    refine Subtype.ext ?_
    suffices e' : (Over.homMk h hh : Over.mk t ⟶ flagBundle R M n) = Over.homMk h' hh' from
      congrArg CommaMorphism.left e'
    refine equalizer.hom_ext (Pi.hom_ext _ _ fun i => ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Over.OverMorphism.ext ?_
    have e1 := congrFun (congrArg Subtype.val e) i
    have e2 := (key h hh i).symm.trans (e1.trans (key h' hh' i))
    let a : Over.mk t ⟶ bundleOver R M (n i) :=
      Over.homMk h hh ≫ flagι R M n ≫ Pi.π (fun i => bundleOver R M (n i)) i
    let b : Over.mk t ⟶ bundleOver R M (n i) :=
      Over.homMk h' hh' ≫ flagι R M n ≫ Pi.π (fun i => bundleOver R M (n i)) i
    exact congrArg Subtype.val ((homEquiv M (n i) t).injective
      (a₁ := ⟨a.left, Over.w a⟩) (a₂ := ⟨b.left, Over.w b⟩) e2)
  · intro y
    let l : Over.mk t ⟶ bundleProd R M n :=
      Pi.lift fun i => Over.homMk (y.val i).toHom (toHom_toSpec _)
    have hl : ∀ i, (prodUniv R M n i).comap l.left (Over.w l) = y.val i := by
      intro i
      refine (comap_prodUniv l i).trans ?_
      have h1 : (l ≫ Pi.π (fun i => bundleOver R M (n i)) i).left = (y.val i).toHom := by
        have h0 : l ≫ Pi.π (fun i => bundleOver R M (n i)) i =
            Over.homMk (y.val i).toHom (toHom_toSpec _) := Pi.lift_comp_π _ i
        rw [h0]
        rfl
      exact (ofHom_congr h1 _ (toHom_toSpec _)).trans (ofHom_toHom _)
    have hle : l ≫ pairHom R M n = l ≫ pairShearHom R M n := by
      refine (comp_pairHom_iff l).2 fun i j hij => ?_
      rw [hl, hl]
      exact y.property i j hij
    let m : Over.mk t ⟶ flagBundle R M n := equalizer.lift l hle
    have hm : m ≫ flagι R M n = l := equalizer.lift_ι _ _
    refine ⟨⟨m.left, Over.w m⟩, Subtype.ext (funext fun i => ?_)⟩
    refine (key m.left (Over.w m) i).trans ?_
    refine Eq.trans ?_ (hl i)
    refine Eq.trans (ofHom_congr ?_ _ (Over.w _)) (comap_prodUniv l i).symm
    exact congrArg CommaMorphism.left ((Category.assoc m _ _).symm.trans
      (congrArg (· ≫ Pi.π (fun i => bundleOver R M (n i)) i) hm))

end Construction

/-- thSz9ZHDK9o-37184 (10:19:44) [prop] Over an affine base `S = Spec R`: for a module `M` and
given ranks `n₀, …, n_{r-1}`, the functor of the flags `M_T → L₀ → L₁ → ⋯` of locally free quotients
of these ranks is representable, naturally in the scheme `T` over `S`. Partial: the base is
affine. -/
@[buffalo "thSz9ZHDK9o-37184"]
theorem prop_37184_affine (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
    {r : ℕ} (n : Fin r → ℕ) :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (.of R))
      (e : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)),
        {h : T ⟶ P // h ≫ p = t} ≃ FlagFamily M n t),
      ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (.of R)) (g : T' ⟶ T) (h : {h : T ⟶ P // h ≫ p = t}),
        e (g ≫ t) ⟨g ≫ h.val, by rw [Category.assoc, h.property]⟩ = (e t h).comap g rfl := by
  refine ⟨(flagBundle R M n).left, (flagBundle R M n).hom,
    fun t => Equiv.ofBijective _ (bijective_flagUniv t), ?_⟩
  rintro T T' t g ⟨h, rfl⟩
  refine Subtype.ext (funext fun i => ?_)
  ext A _ _ a ha : 6
  have key : ∀ (b b' : Spec (.of A) ⟶ (flagBundle R M n).left) (_ : b = b')
      (hb : b ≫ (flagBundle R M n).hom = specStr R A)
      (hb' : b' ≫ (flagBundle R M n).hom = specStr R A),
      ((flagUniv R M n).val i).pt A b hb = ((flagUniv R M n).val i).pt A b' hb' := by
    rintro b _ rfl _ _
    rfl
  exact key (a ≫ g ≫ h) ((a ≫ g) ≫ h) (Category.assoc _ _ _).symm
    ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (Category.assoc _ _ _)).trans ha))
    ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ha))

end Flags

end

end Buffalo.AG.Part05
