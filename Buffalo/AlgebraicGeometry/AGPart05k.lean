/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart05e
public import Buffalo.AlgebraicGeometry.AGPart05f
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 05: projective bundles over an arbitrary base

For a quasi-coherent module `𝓜` on a scheme `S`, the functor of the locally free quotients of rank
`k` of `𝓜_T` on the schemes `T` over `S` is a Zariski sheaf and is representable. For `k = 1` this
is the projective bundle `𝐏(𝓜)`.

## Implementation notes

A quasi-coherent module on `S` is given here by its modules of sections on the affine schemes over
`S` (`QCoh`): an `A`-module for each morphism `Spec A ⟶ S`, with transition homomorphisms which are
base changes. This description of the quasi-coherent sheaves is not compared here with Mathlib's
`Scheme.Modules`. A quotient of `𝓜_T` is given in the same way (`QFam`). The reduction to the affine
case (`AGPart05e`) is by localization on `S` (`prop_27788_base`).

## References

* the Buffalo lectures on algebraic geometry (1973), 21 June 1973, video `thSz9ZHDK9o`,
  7:47:23–8:10:12 and 10:18:38 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct Module.Grassmannian

universe u

namespace Buffalo.AG.Part05

open Buffalo.AG.Part04 (zariskiOver coverObj coverMap exists_cover_of_mem_zariskiOver)

noncomputable section

/-- The morphism `Spec B ⟶ Spec A` of a ring homomorphism. -/
abbrev specRing {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom f)

theorem specRing_id (A : Type u) [CommRing A] : specRing (RingHom.id A) = 𝟙 _ :=
  Spec.map_id _

theorem specRing_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : specRing (g.comp f) = specRing g ≫ specRing f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- A quasi-coherent module on a scheme `S`, given by its sections on the affine schemes over `S`:
an `A`-module for each morphism `Spec A ⟶ S`, compatible with base change. -/
structure QCoh (S : Scheme.{u}) where
  /-- The sections on `a : Spec A ⟶ S`. -/
  obj (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) : Type u
  /-- The sections form a group. -/
  [addCommGroup (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) : AddCommGroup (obj A a)]
  /-- The sections on `Spec A` form an `A`-module. -/
  [module (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) : Module A (obj A a)]
  /-- The inverse image of sections along `Spec B ⟶ Spec A`. -/
  res {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {a : Spec (.of A) ⟶ S}
    {b : Spec (.of B) ⟶ S} (h : specRing f ≫ a = b) : obj A a →ₛₗ[f] obj B b
  /-- The inverse image along the identity. -/
  res_id {A : Type u} [CommRing A] {a : Spec (.of A) ⟶ S}
    (h : specRing (RingHom.id A) ≫ a = a) (x : obj A a) : res (RingHom.id A) h x = x
  /-- The inverse image along a composite. -/
  res_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)
    {a : Spec (.of A) ⟶ S} {b : Spec (.of B) ⟶ S} {c : Spec (.of C) ⟶ S}
    (h : specRing f ≫ a = b) (h' : specRing g ≫ b = c) (h'' : specRing (g.comp f) ≫ a = c)
    (x : obj A a) : res g h' (res f h x) = res (g.comp f) h'' x
  /-- The sections on `Spec B` are the base change of the sections on `Spec A`. -/
  exists_equiv {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {a : Spec (.of A) ⟶ S}
    {b : Spec (.of B) ⟶ S} (h : specStr A B ≫ a = b) :
    ∃ e : B ⊗[A] obj A a ≃ₗ[B] obj B b, ∀ x, e (1 ⊗ₜ x) = res (algebraMap A B) h x

attribute [instance] QCoh.addCommGroup QCoh.module

namespace QCoh

variable {S : Scheme.{u}} (𝓜 : QCoh S)

theorem res_congr {A B : Type u} [CommRing A] [CommRing B] {f g : A →+* B} (e : f = g)
    {a : Spec (.of A) ⟶ S} {b : Spec (.of B) ⟶ S} (h : specRing f ≫ a = b)
    (h' : specRing g ≫ a = b) (x : 𝓜.obj A a) : 𝓜.res f h x = 𝓜.res g h' x := by
  subst e
  rfl

section Affine

variable {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S)

/-- The sections on `Spec A ⟶ Spec R ⟶ S` are the base change of the sections on `Spec R`. -/
def compEquiv (A : Type u) [CommRing A] [Algebra R A] (s : Spec (.of A) ⟶ S)
    (hs : specStr R A ≫ f = s) : A ⊗[R] 𝓜.obj R f ≃ₗ[A] 𝓜.obj A s :=
  (𝓜.exists_equiv hs).choose

theorem compEquiv_tmul (A : Type u) [CommRing A] [Algebra R A] (s : Spec (.of A) ⟶ S)
    (hs : specStr R A ≫ f = s) (x : A) (m : 𝓜.obj R f) :
    𝓜.compEquiv f A s hs (x ⊗ₜ m) = x • 𝓜.res (algebraMap R A) hs m := by
  rw [← (𝓜.exists_equiv hs).choose_spec m, compEquiv, ← map_smul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

theorem res_compEquiv {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) {s : Spec (.of A) ⟶ S} {s' : Spec (.of B) ⟶ S} (hs : specStr R A ≫ f = s)
    (hs' : specStr R B ≫ f = s') (h : specRing (φ : A →+* B) ≫ s = s') (z : A ⊗[R] 𝓜.obj R f) :
    𝓜.res (φ : A →+* B) h (𝓜.compEquiv f A s hs z) =
      𝓜.compEquiv f B s' hs' (φ.toLinearMap.rTensor _ z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x m =>
    have h2 : specRing ((φ : A →+* B).comp (algebraMap R A)) ≫ f = s' := by
      rw [specRing_comp, Category.assoc, hs, h]
    rw [compEquiv_tmul, LinearMap.map_smulₛₗ, 𝓜.res_comp _ _ hs h h2, LinearMap.rTensor_tmul,
      compEquiv_tmul, 𝓜.res_congr φ.comp_algebraMap h2 hs']
    rfl

end Affine

/-- The inverse image of a quasi-coherent module along a morphism `S' ⟶ S`. -/
def pull {S' : Scheme.{u}} (g : S' ⟶ S) : QCoh S' where
  obj A _ a := 𝓜.obj A (a ≫ g)
  res f _ _ h := 𝓜.res f (by rw [← Category.assoc, h])
  res_id _ x := 𝓜.res_id _ x
  res_comp f f' _ _ _ _ _ _ x := 𝓜.res_comp f f' _ _ _ x
  exists_equiv h := 𝓜.exists_equiv (by rw [← Category.assoc, h])

/-- The quasi-coherent module on `Spec R` of an `R`-module. -/
def ofModule (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] :
    QCoh (Spec (.of R)) where
  obj A _ a := letI : Algebra R A := (Spec.preimage a).hom.toAlgebra; A ⊗[R] M
  addCommGroup A _ a := letI : Algebra R A := (Spec.preimage a).hom.toAlgebra; inferInstance
  module A _ a := letI : Algebra R A := (Spec.preimage a).hom.toAlgebra; inferInstance
  res {A B} _ _ f a b h :=
    letI : Algebra R A := (Spec.preimage a).hom.toAlgebra
    letI : Algebra R B := (Spec.preimage b).hom.toAlgebra
    let φ : A →ₐ[R] B := { f with
      commutes' := fun r => by
        have h1 : Spec.preimage b = Spec.preimage a ≫ CommRingCat.ofHom f := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, h]
        exact (ConcreteCategory.congr_hom h1 r).symm }
    { φ.toLinearMap.rTensor M with
      map_smul' := fun c z => by
        change φ.toLinearMap.rTensor M (c • z) = f c • φ.toLinearMap.rTensor M z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => simp only [smul_add, map_add, hx, hy]
        | tmul x m =>
          rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
            TensorProduct.smul_tmul']
          exact congrArg (· ⊗ₜ[R] m) (map_mul f c x) }
  res_id {A} _ a _ x := by
    let _ : Algebra R A := (Spec.preimage a).hom.toAlgebra
    exact LinearMap.congr_fun (LinearMap.rTensor_id M A) x
  res_comp {A B C} _ _ _ f g a b c h h' h'' x := by
    let _ : Algebra R A := (Spec.preimage a).hom.toAlgebra
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul x m => rfl
  exists_equiv {A B} _ _ i a b h := by
    let _ : Algebra R A := (Spec.preimage a).hom.toAlgebra
    let _ : Algebra R B := (Spec.preimage b).hom.toAlgebra
    have h1 : Spec.preimage b = Spec.preimage a ≫ CommRingCat.ofHom (algebraMap A B) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, h]
    have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r =>
      ConcreteCategory.congr_hom h1 r
    refine ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M, fun x => ?_⟩
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, map_add]
    | tmul x m =>
      change (x • (1 : B)) ⊗ₜ[R] m = _
      rw [Algebra.smul_def, mul_one]
      rfl

end QCoh

/-! ### Locally free quotients -/

variable {S : Scheme.{u}} (𝓜 : QCoh S) (k : ℕ)

/-- A locally free quotient of rank `k` of `𝓜_T`, for `t : T ⟶ S`, given by its restrictions to the
affine schemes over `T`. (`s` is the composite `Spec A ⟶ T ⟶ S`.) -/
structure QFam {T : Scheme.{u}} (t : T ⟶ S) where
  /-- The quotient on `b : Spec A ⟶ T`. -/
  pt (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) :
    Module.Grassmannian A (𝓜.obj A s) k
  /-- Compatibility with base change. -/
  map_pt {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {b : Spec (.of A) ⟶ T}
    {c : Spec (.of B) ⟶ T} (hc : specRing f ≫ b = c) {s : Spec (.of A) ⟶ S}
    {s' : Spec (.of B) ⟶ S} (h : b ≫ t = s) (h' : c ≫ t = s') (hs : specRing f ≫ s = s') :
    (pt B c s' h').toSubmodule =
      Submodule.span B (𝓜.res f hs '' ((pt A b s h).toSubmodule : Set (𝓜.obj A s)))

namespace QFam

variable {𝓜 k} {T T' T'' : Scheme.{u}} {t : T ⟶ S} {t' : T' ⟶ S} {t'' : T'' ⟶ S}

theorem ext {y z : QFam 𝓜 k t} (H : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T)
    (s : Spec (.of A) ⟶ S) (h : b ≫ t = s), y.pt A b s h = z.pt A b s h) : y = z := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨z, hz⟩ := z
  obtain rfl : @y = @z := by
    funext A _ b s h
    exact H A b s h
  rfl

theorem pt_congr (y : QFam 𝓜 k t) {A : Type u} [CommRing A] {b b' : Spec (.of A) ⟶ T}
    (e : b = b') (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) (h' : b' ≫ t = s) :
    y.pt A b s h = y.pt A b' s h' := by
  subst e
  rfl

/-- The inverse image of a quotient along a morphism `T' ⟶ T` over `S`. -/
def comap (y : QFam 𝓜 k t) (g : T' ⟶ T) (hg : g ≫ t = t') : QFam 𝓜 k t' where
  pt A _ b s h := y.pt A (b ≫ g) s (by rw [Category.assoc, hg, h])
  map_pt f _ _ hc _ _ h h' hs :=
    y.map_pt f (by rw [← Category.assoc, hc]) (by rw [Category.assoc, hg, h])
      (by rw [Category.assoc, hg, h']) hs

theorem comap_comap (y : QFam 𝓜 k t) (g : T' ⟶ T) (hg : g ≫ t = t') (g' : T'' ⟶ T')
    (hg' : g' ≫ t' = t'') (h : (g' ≫ g) ≫ t = t'') :
    (y.comap g hg).comap g' hg' = y.comap (g' ≫ g) h :=
  ext fun _ _ _ s _ => y.pt_congr (Category.assoc _ _ _) s _ _

theorem comap_congr (y : QFam 𝓜 k t) {g g' : T' ⟶ T} (e : g = g') (hg : g ≫ t = t')
    (hg' : g' ≫ t = t') : y.comap g hg = y.comap g' hg' := by
  subst e
  rfl

theorem comap_id (y : QFam 𝓜 k t) (h : 𝟙 T ≫ t = t) : y.comap (𝟙 T) h = y :=
  ext fun _ _ _ s _ => y.pt_congr (Category.comp_id _) s _ _

/-- The value of a quotient at `b : Spec A ⟶ T` is that of its inverse image on `Spec A`. -/
theorem comap_pt_id (y : QFam 𝓜 k t) {A : Type u} [CommRing A] (b : Spec (.of A) ⟶ T)
    (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) :
    (y.comap b h).pt A (𝟙 _) s (Category.id_comp _) = y.pt A b s h :=
  y.pt_congr (Category.id_comp _) s _ _

/-- A quotient on `Spec A` is determined by its value at the identity. -/
theorem ext_id {A : Type u} [CommRing A] {s : Spec (.of A) ⟶ S} {y z : QFam 𝓜 k s}
    (H : y.pt A (𝟙 _) s (Category.id_comp _) = z.pt A (𝟙 _) s (Category.id_comp _)) : y = z := by
  refine ext fun B _ b s' h => Module.Grassmannian.ext ?_
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  have hc : specRing φ.hom ≫ 𝟙 _ = Spec.map φ := Category.comp_id _
  rw [y.map_pt φ.hom hc (Category.id_comp _) h h, z.map_pt φ.hom hc (Category.id_comp _) h h, H]

end QFam

/-! ### Comparison with the affine case -/

section Affine

variable {𝓜 k} {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S) {T T' : Scheme.{u}} {t : T ⟶ S}
  {t' : T' ⟶ S} (v : T ⟶ Spec (.of R)) (hv : v ≫ f = t)

/-- For `T ⟶ Spec R ⟶ S`, a quotient of `𝓜_T` is a quotient of the inverse image of the `R`-module
`𝓜(Spec R)`. -/
def toFamily (y : QFam 𝓜 k t) : QuotientFamily (𝓜.obj R f) k v where
  pt A _ _ a ha := (𝓜.compEquiv f A (specStr R A ≫ f) rfl).symm.grassmannianCongr
    (y.pt A a (specStr R A ≫ f) (by rw [← hv, ← Category.assoc, ha]))
  map_pt A B _ _ _ _ φ a ha hb := by
    refine (grassmannian_eq_of_le ?_).symm
    have hs : specRing (φ : A →+* B) ≫ specStr R A ≫ f = specStr R B ≫ f := by
      rw [← Category.assoc, specHom_str]
    rw [map_toSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    rw [LinearEquiv.toSubmodule_grassmannianCongr_apply] at hz ⊢
    obtain ⟨w, hw, rfl⟩ := hz
    refine ⟨𝓜.res (φ : A →+* B) hs w, ?_, ?_⟩
    · have ha' : a ≫ t = specStr R A ≫ f := by rw [← hv, ← Category.assoc, ha]
      have hb' : (specHom φ ≫ a) ≫ t = specStr R B ≫ f := by rw [← hv, ← Category.assoc, hb]
      have h1 := y.map_pt (φ : A →+* B) (c := specHom φ ≫ a) rfl ha' hb' hs
      have h2 : 𝓜.res (φ : A →+* B) hs w ∈
          (y.pt B (specHom φ ≫ a) (specStr R B ≫ f) hb').toSubmodule := by
        rw [h1]
        exact Submodule.subset_span ⟨w, hw, rfl⟩
      exact h2
    · refine (LinearEquiv.symm_apply_eq _).2 ?_
      refine Eq.trans ?_ (𝓜.res_compEquiv f φ rfl rfl hs _)
      exact congrArg _ ((LinearEquiv.apply_symm_apply _ w).symm)

theorem toFamily_comap (y : QFam 𝓜 k t) (g : T' ⟶ T) (hg : g ≫ t = t') (v' : T' ⟶ Spec (.of R))
    (hv' : v' ≫ f = t') (hg' : g ≫ v = v') :
    toFamily f v' hv' (y.comap g hg) = (toFamily f v hv y).comap g hg' :=
  rfl

theorem toFamily_injective : Function.Injective (toFamily (𝓜 := 𝓜) (k := k) f v hv) := by
  intro y z e
  refine QFam.ext fun A _ b s h => ?_
  let _ : Algebra R A := (Spec.preimage (b ≫ v)).hom.toAlgebra
  have hb : b ≫ v = specStr R A := (Spec.map_preimage _).symm
  obtain rfl : specStr R A ≫ f = s := by rw [← h, ← hv, ← Category.assoc, hb]
  have h1 := congrArg (fun w : QuotientFamily (𝓜.obj R f) k v => w.pt A b hb) e
  exact (LinearEquiv.grassmannianCongr _).injective h1

/-- The value of a family at `b`, for the structure of algebra defined by `b`. -/
def familyPt (z : QuotientFamily (𝓜.obj R f) k v) (A : Type u) [CommRing A]
    (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) :
    Module.Grassmannian A (𝓜.obj A s) k :=
  letI : Algebra R A := (Spec.preimage (b ≫ v)).hom.toAlgebra
  have hb : b ≫ v = specStr R A := (Spec.map_preimage _).symm
  (𝓜.compEquiv f A s (by rw [← h, ← hv, ← Category.assoc, hb])).grassmannianCongr (z.pt A b hb)

theorem familyPt_eq (z : QuotientFamily (𝓜.obj R f) k v) (A : Type u) [CommRing A]
    [i : Algebra R A] (b : Spec (.of A) ⟶ T) (hb : b ≫ v = specStr R A) (s : Spec (.of A) ⟶ S)
    (h : b ≫ t = s) (hs : specStr R A ≫ f = s) : familyPt f v hv z A b s h =
      (𝓜.compEquiv f A s hs).grassmannianCongr (z.pt A b hb) := by
  have hi : i = (Spec.preimage (b ≫ v)).hom.toAlgebra := by
    refine Algebra.algebra_ext _ _ fun r => ?_
    have h1 : Spec.preimage (b ≫ v) = CommRingCat.ofHom (algebraMap R A) := by
      rw [hb, Spec.preimage_map]
    exact (ConcreteCategory.congr_hom h1 r).symm
  subst hi
  rfl

theorem toFamily_surjective : Function.Surjective (toFamily (𝓜 := 𝓜) (k := k) f v hv) := by
  intro z
  refine ⟨⟨fun A _ b s h => familyPt f v hv z A b s h, ?_⟩, ?_⟩
  · intro A B _ _ φ b c hc s s' h h' hs
    let _ : Algebra R A := (Spec.preimage (b ≫ v)).hom.toAlgebra
    let _ : Algebra R B := (φ.comp (algebraMap R A)).toAlgebra
    let ψ : A →ₐ[R] B := { φ with commutes' := fun _ => rfl }
    have hb : b ≫ v = specStr R A := (Spec.map_preimage _).symm
    have hc' : (specHom ψ ≫ b) ≫ v = specStr R B := by rw [Category.assoc, hb, specHom_str]
    have hsA : specStr R A ≫ f = s := by rw [← h, ← hv, ← Category.assoc, hb]
    obtain rfl : specHom ψ ≫ b = c := hc
    have hsB : specStr R B ≫ f = s' := by rw [← h', ← hv, ← Category.assoc, hc']
    rw [familyPt_eq f v hv z A b hb s h hsA, familyPt_eq f v hv z B _ hc' s' h' hsB,
      z.map_pt A B ψ b hb hc', LinearEquiv.toSubmodule_grassmannianCongr_apply,
      LinearEquiv.toSubmodule_grassmannianCongr_apply, map_toSubmodule_eq_span, Submodule.map_span]
    congr 1
    ext w
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, 𝓜.res_compEquiv f ψ hsA hsB hs x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, (𝓜.res_compEquiv f ψ hsA hsB hs x).symm⟩
  · ext A _ _ a ha : 6
    have h1 : a ≫ t = specStr R A ≫ f := by rw [← hv, ← Category.assoc, ha]
    change (𝓜.compEquiv f A (specStr R A ≫ f) rfl).symm.grassmannianCongr
      (familyPt f v hv z A a (specStr R A ≫ f) h1) = z.pt A a ha
    rw [familyPt_eq f v hv z A a ha _ h1 rfl, ← LinearEquiv.grassmannianCongr_symm,
      Equiv.symm_apply_apply]

/-- For `T ⟶ Spec R ⟶ S`, the quotients of `𝓜_T` are those of the inverse image of the `R`-module
`𝓜(Spec R)`. -/
def familyEquiv : QFam 𝓜 k t ≃ QuotientFamily (𝓜.obj R f) k v :=
  Equiv.ofBijective _ ⟨toFamily_injective f v hv, toFamily_surjective f v hv⟩

theorem familyEquiv_comap (y : QFam 𝓜 k t) (g : T' ⟶ T) (hg : g ≫ t = t') (v' : T' ⟶ Spec (.of R))
    (hv' : v' ≫ f = t') (hg' : g ≫ v = v') :
    familyEquiv f v' hv' (y.comap g hg) = (familyEquiv f v hv y).comap g hg' :=
  rfl

include f v hv in
/-- Gluing of quotients on a scheme over an affine scheme over `S`. -/
theorem existsUnique_glue_affine (𝒰 : T.OpenCover) (x : ∀ i, QFam 𝓜 k (𝒰.f i ≫ t))
    (hx : ∀ i j, (x i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) rfl =
      (x j).comap (pullback.snd (𝒰.f i) (𝒰.f j)) (by
        rw [← Category.assoc, ← pullback.condition, Category.assoc])) :
    ∃! y : QFam 𝓜 k t, ∀ i, y.comap (𝒰.f i) rfl = x i := by
  have hvi : ∀ i, (𝒰.f i ≫ v) ≫ f = 𝒰.f i ≫ t := fun i => by rw [Category.assoc, hv]
  let z i := familyEquiv f (𝒰.f i ≫ v) (hvi i) (x i)
  have hz : ∀ i j, (z i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) rfl =
      (z j).comap (pullback.snd (𝒰.f i) (𝒰.f j)) (by
        rw [← Category.assoc, ← pullback.condition, Category.assoc]) := by
    intro i j
    have h1 : (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ v) ≫ f =
        pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ t := by rw [Category.assoc, hvi]
    exact congrArg (familyEquiv f _ h1) (hx i j)
  obtain ⟨y, hy, hy'⟩ := existsUnique_quotientFamily v 𝒰 z hz
  refine ⟨(familyEquiv f v hv).symm y, fun i => ?_, fun w hw => ?_⟩
  · apply (familyEquiv f (𝒰.f i ≫ v) (hvi i)).injective
    rw [familyEquiv_comap f v hv _ _ rfl _ _ rfl, Equiv.apply_symm_apply, hy]
  · rw [Equiv.eq_symm_apply]
    refine hy' _ fun i => ?_
    rw [← familyEquiv_comap f v hv w (𝒰.f i) rfl _ (hvi i) rfl, hw]

end Affine

/-! ### The Zariski sheaf of quotients -/

section Glue

variable {𝓜 k} {T : Scheme.{u}} {t : T ⟶ S} (𝒰 : T.OpenCover)

/-- Gluing of quotients of `𝓜_T` along an open covering of `T`. -/
theorem existsUnique_glue (x : ∀ i, QFam 𝓜 k (𝒰.f i ≫ t))
    (hx : ∀ (i j) (W : Scheme.{u}) (g : W ⟶ 𝒰.X i) (g' : W ⟶ 𝒰.X j) (h : g ≫ 𝒰.f i = g' ≫ 𝒰.f j),
      (x i).comap g rfl = (x j).comap g' (by rw [← Category.assoc, ← h, Category.assoc])) :
    ∃! y : QFam 𝓜 k t, ∀ i, y.comap (𝒰.f i) rfl = x i := by
  -- the restrictions to the affine schemes over `T`
  have key : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T), ∃! y : QFam 𝓜 k (b ≫ t),
      ∀ i, y.comap (pullback.fst b (𝒰.f i)) rfl = (x i).comap (pullback.snd b (𝒰.f i)) (by
        rw [← Category.assoc, ← pullback.condition, Category.assoc]) := by
    intro A _ b
    have hw : ∀ i, pullback.snd b (𝒰.f i) ≫ 𝒰.f i ≫ t =
        pullback.fst b (𝒰.f i) ≫ b ≫ t := fun i => by
      rw [← Category.assoc, ← pullback.condition, Category.assoc]
    have glue : ∀ (i j : 𝒰.I₀) (W : Scheme.{u}) (a : W ⟶ pullback b (𝒰.f i))
        (a' : W ⟶ pullback b (𝒰.f j)) (_ : a ≫ pullback.fst b (𝒰.f i) = a' ≫ pullback.fst b (𝒰.f j))
        (h4 : a' ≫ pullback.fst b (𝒰.f j) ≫ b ≫ t = a ≫ pullback.fst b (𝒰.f i) ≫ b ≫ t),
        ((x i).comap (pullback.snd b (𝒰.f i)) (hw i)).comap a rfl =
          ((x j).comap (pullback.snd b (𝒰.f j)) (hw j)).comap a' h4 := by
      intro i j W a a' h1 h4
      have h2 : (a ≫ pullback.snd b (𝒰.f i)) ≫ 𝒰.f i = (a' ≫ pullback.snd b (𝒰.f j)) ≫ 𝒰.f j := by
        rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition,
          ← Category.assoc, h1, Category.assoc]
      have h3 : (a ≫ pullback.snd b (𝒰.f i)) ≫ 𝒰.f i ≫ t = a ≫ pullback.fst b (𝒰.f i) ≫ b ≫ t := by
        rw [Category.assoc, hw]
      have h3' : (a' ≫ pullback.snd b (𝒰.f j)) ≫ 𝒰.f j ≫ t =
          a ≫ pullback.fst b (𝒰.f i) ≫ b ≫ t := by
        rw [Category.assoc, hw, h4]
      refine (QFam.comap_comap _ _ _ _ _ h3).trans
        (Eq.trans ?_ (QFam.comap_comap _ _ _ _ _ h3').symm)
      have h5 := congrArg (fun w => QFam.comap w (𝟙 _) (Category.id_comp _ |>.trans h3))
        (hx i j _ _ _ h2)
      refine Eq.trans ?_ (h5.trans ?_)
      · refine Eq.trans ?_ (QFam.comap_comap _ _ _ _ _ (by rw [Category.id_comp, h3])).symm
        exact QFam.comap_congr _ (Category.id_comp _).symm _ _
      · refine (QFam.comap_comap _ _ _ _ _ (by rw [Category.id_comp, h3'])).trans ?_
        exact QFam.comap_congr _ (Category.id_comp _) _ _
    exact existsUnique_glue_affine (b ≫ t) (𝟙 _) (Category.id_comp _) (𝒰.pullback₁ b)
      (fun i => (x i).comap (pullback.snd b (𝒰.f i)) (hw i)) fun i j =>
        glue i j _ (pullback.fst _ _) (pullback.snd _ _) pullback.condition _
  choose loc hloc hloc' using fun (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) => key A b
  have hcomp : ∀ {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (b : Spec (.of A) ⟶ T)
      (c : Spec (.of B) ⟶ T) (hc : specRing f ≫ b = c),
      (loc A b).comap (specRing f) (by rw [← Category.assoc, hc]) = loc B c := by
    rintro A B _ _ f b _ rfl
    refine hloc' B _ _ fun i => ?_
    let l : pullback (specRing f ≫ b) (𝒰.f i) ⟶ pullback b (𝒰.f i) :=
      pullback.lift (pullback.fst _ _ ≫ specRing f) (pullback.snd _ _) (by
        rw [Category.assoc, pullback.condition])
    have e1 : l ≫ pullback.fst b (𝒰.f i) = pullback.fst _ _ ≫ specRing f := pullback.lift_fst _ _ _
    have e2 : l ≫ pullback.snd b (𝒰.f i) = pullback.snd _ _ := pullback.lift_snd _ _ _
    have e3 : l ≫ pullback.fst b (𝒰.f i) ≫ b ≫ t =
        pullback.fst (specRing f ≫ b) (𝒰.f i) ≫ (specRing f ≫ b) ≫ t := by
      rw [← Category.assoc, e1]
      simp only [Category.assoc]
    have h1 := congrArg (fun w => QFam.comap w l e3) (hloc A b i)
    refine (QFam.comap_comap _ _ _ _ _ (by rw [← e1, Category.assoc, e3])).trans ?_
    refine Eq.trans (QFam.comap_congr _ e1.symm _ (by rw [Category.assoc, e3])) ?_
    refine Eq.trans (QFam.comap_comap _ _ _ _ _ _).symm (h1.trans ?_)
    have e4 : pullback.snd (specRing f ≫ b) (𝒰.f i) ≫ 𝒰.f i ≫ t =
        pullback.fst (specRing f ≫ b) (𝒰.f i) ≫ (specRing f ≫ b) ≫ t := by
      rw [← Category.assoc, ← pullback.condition, Category.assoc]
    refine (QFam.comap_comap _ _ _ _ _ (by rw [e2, e4])).trans ?_
    exact QFam.comap_congr _ e2 _ _
  refine ⟨⟨fun A _ b s h => (loc A b).pt A (𝟙 _) s ((Category.id_comp _).trans h), ?_⟩, ?_, ?_⟩
  · intro A B _ _ f b c hc s s' h h' hs
    rw [← hcomp f b c hc]
    refine Eq.trans ?_ ((loc A b).map_pt f (c := specRing f) (Category.comp_id _)
      ((Category.id_comp _).trans h) (by rw [← Category.assoc, hc, h']) hs)
    exact congrArg _ ((loc A b).pt_congr (Category.id_comp _) s' _ _)
  · intro i
    refine QFam.ext fun A _ b s h => ?_
    have h1 : (x i).comap b (Category.assoc b (𝒰.f i) t).symm = loc A (b ≫ 𝒰.f i) := by
      refine hloc' A _ _ fun j => ?_
      have e : (pullback.fst (b ≫ 𝒰.f i) (𝒰.f j) ≫ b) ≫ 𝒰.f i =
          pullback.snd (b ≫ 𝒰.f i) (𝒰.f j) ≫ 𝒰.f j := by
        rw [Category.assoc, pullback.condition]
      have e1 : (pullback.fst (b ≫ 𝒰.f i) (𝒰.f j) ≫ b) ≫ 𝒰.f i ≫ t =
          pullback.fst (b ≫ 𝒰.f i) (𝒰.f j) ≫ (b ≫ 𝒰.f i) ≫ t := by
        simp only [Category.assoc]
      refine (QFam.comap_comap _ _ _ _ _ e1).trans ?_
      have h5 := congrArg (fun w => QFam.comap w (𝟙 _) (Category.id_comp _ |>.trans e1))
        (hx i j _ _ _ e)
      refine Eq.trans ?_ (h5.trans ?_)
      · refine Eq.trans ?_ (QFam.comap_comap _ _ _ _ _ (by rw [Category.id_comp, e1])).symm
        exact QFam.comap_congr _ (Category.id_comp _).symm _ _
      · refine (QFam.comap_comap _ _ _ _ _ (by
          rw [Category.id_comp, ← Category.assoc, ← e, Category.assoc, e1])).trans ?_
        exact QFam.comap_congr _ (Category.id_comp _) _ _
    change (loc A (b ≫ 𝒰.f i)).pt A (𝟙 _) s _ = (x i).pt A b s h
    rw [← h1]
    exact (x i).pt_congr (Category.id_comp _) s _ _
  · intro y hy
    refine QFam.ext fun A _ b s h => ?_
    have h1 : y.comap b rfl = loc A b := by
      refine hloc' A _ _ fun i => ?_
      have e1 : (pullback.fst b (𝒰.f i) ≫ b) ≫ t = pullback.fst b (𝒰.f i) ≫ b ≫ t :=
        Category.assoc _ _ _
      have e2 : pullback.snd b (𝒰.f i) ≫ 𝒰.f i ≫ t = pullback.fst b (𝒰.f i) ≫ b ≫ t := by
        rw [← Category.assoc, ← pullback.condition, Category.assoc]
      refine (QFam.comap_comap _ _ _ _ _ e1).trans ?_
      rw [← hy i]
      refine Eq.trans ?_ (QFam.comap_comap _ _ _ _ _ (by rw [Category.assoc, e2])).symm
      exact QFam.comap_congr _ pullback.condition _ _
    change y.pt A b s h = (loc A b).pt A (𝟙 _) s _
    rw [← h1]
    exact (y.pt_congr (Category.id_comp _) s _ _).symm

/-- Two quotients which agree on an open covering are equal. -/
theorem QFam.ext_cover {y z : QFam 𝓜 k t}
    (h : ∀ i, y.comap (𝒰.f i) rfl = z.comap (𝒰.f i) rfl) : y = z := by
  refine (existsUnique_glue 𝒰 (fun i => z.comap (𝒰.f i) rfl) ?_).unique h fun _ => rfl
  intro i j W g g' e
  have h1 : (g' ≫ 𝒰.f j) ≫ t = g ≫ 𝒰.f i ≫ t := by rw [← e, Category.assoc]
  refine (QFam.comap_comap _ _ _ _ _ (Category.assoc _ _ _)).trans ?_
  exact (QFam.comap_congr _ e _ h1).trans (QFam.comap_comap _ _ _ _ _ _).symm

instance (t : T ⟶ S) : Small.{u} (QFam 𝓜 k t) := by
  let 𝒱 := T.affineOpenCover
  let a (i : 𝒱.I₀) : Spec (.of (𝒱.X i)) ⟶ T := 𝒱.f i
  let F : QFam 𝓜 k t → ∀ i : 𝒱.I₀, Module.Grassmannian (𝒱.X i) (𝓜.obj (𝒱.X i) (a i ≫ t)) k :=
    fun y i => y.pt (𝒱.X i) (a i) (a i ≫ t) rfl
  refine small_of_injective (f := F) fun y z e => ?_
  refine QFam.ext_cover 𝒱.openCover fun i => ?_
  refine QFam.ext_id (A := 𝒱.X i) ?_
  refine (y.pt_congr (Category.id_comp _) _ _ _).trans ((congrFun e i).trans ?_)
  exact (z.pt_congr (Category.id_comp _) _ _ _).symm

end Glue

/-- The presheaf of the locally free quotients of rank `k` of `𝓜` on the schemes over `S`. -/
def quotPresheaf : (Over S)ᵒᵖ ⥤ Type u where
  obj X := Shrink.{u} (QFam 𝓜 k X.unop.hom)
  map g := ↾fun y => equivShrink _
    (((equivShrink _).symm y).comap g.unop.left (Over.w g.unop))
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun y => ?_
    refine (equivShrink _).symm.injective ?_
    refine ((equivShrink _).symm_apply_apply _).trans ?_
    exact QFam.comap_id _ (Category.id_comp _)
  map_comp g g' := by
    refine ConcreteCategory.hom_ext _ _ fun y => ?_
    refine (equivShrink _).symm.injective ?_
    refine ((equivShrink _).symm_apply_apply _).trans ?_
    refine Eq.trans ?_ ((equivShrink _).symm_apply_apply _).symm
    refine Eq.trans ?_ (congrArg (fun w => QFam.comap w g'.unop.left (Over.w g'.unop))
      ((equivShrink _).symm_apply_apply _)).symm
    exact (QFam.comap_comap _ _ _ _ _ _).symm

variable {𝓜 k} in
theorem symm_quotPresheaf_map {X Y : (Over S)ᵒᵖ} (g : X ⟶ Y) (y : (quotPresheaf 𝓜 k).obj X) :
    (equivShrink (QFam 𝓜 k Y.unop.hom)).symm ((quotPresheaf 𝓜 k).map g y) =
      ((equivShrink _).symm y).comap g.unop.left (Over.w g.unop) :=
  (equivShrink _).symm_apply_apply _

/-- The presheaf of the locally free quotients of `𝓜` is a Zariski sheaf. -/
theorem isSheaf_quotPresheaf : Presheaf.IsSheaf (zariskiOver S) (quotPresheaf 𝓜 k) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X R hR x hx
  obtain ⟨𝒰, h𝒰⟩ := exists_cover_of_mem_zariskiOver hR
  let y (i : 𝒰.I₀) : QFam 𝓜 k (𝒰.f i ≫ X.hom) := (equivShrink _).symm (x _ (h𝒰 i))
  have hxy : ∀ {Z : Over S} (i : 𝒰.I₀) (g : Z ⟶ coverObj X 𝒰 i) (q : Z ⟶ X) (hq : R q),
      g ≫ coverMap X 𝒰 i = q → (y i).comap g.left (Over.w g) = (equivShrink _).symm (x q hq) := by
    rintro Z i g _ hq rfl
    have h1 := hx g (𝟙 Z) (h𝒰 i) hq (Category.id_comp _).symm
    refine (symm_quotPresheaf_map g.op _).symm.trans (congrArg _ (h1.trans ?_))
    exact ConcreteCategory.congr_hom ((quotPresheaf 𝓜 k).map_id (op Z)) _
  have hy : ∀ (i j) (W : Scheme.{u}) (g : W ⟶ 𝒰.X i) (g' : W ⟶ 𝒰.X j)
      (h : g ≫ 𝒰.f i = g' ≫ 𝒰.f j), (y i).comap g rfl =
        (y j).comap g' (by rw [← Category.assoc, ← h, Category.assoc]) := by
    intro i j W g g' h
    let Z : Over S := Over.mk (g ≫ 𝒰.f i ≫ X.hom)
    let γ : Z ⟶ coverObj X 𝒰 i := Over.homMk g rfl
    let γ' : Z ⟶ coverObj X 𝒰 j := Over.homMk g' (by
      change g' ≫ 𝒰.f j ≫ X.hom = g ≫ 𝒰.f i ≫ X.hom
      rw [← Category.assoc, ← h, Category.assoc])
    have hq : γ' ≫ coverMap X 𝒰 j = γ ≫ coverMap X 𝒰 i := Over.OverMorphism.ext h.symm
    have hR' : R (γ ≫ coverMap X 𝒰 i) := R.downward_closed (h𝒰 i) γ
    exact (hxy i γ _ hR' rfl).trans (hxy j γ' _ hR' hq).symm
  obtain ⟨z, hz, hz'⟩ := existsUnique_glue 𝒰 y hy
  refine ⟨equivShrink _ z, ?_, ?_⟩
  · intro Z q hq
    refine (equivShrink _).symm.injective ?_
    refine (symm_quotPresheaf_map q.op _).trans ?_
    rw [Equiv.symm_apply_apply]
    change z.comap q.left (Over.w q) = _
    refine QFam.ext_cover (𝒰.pullback₁ q.left) fun i => ?_
    let W : Over S := Over.mk (pullback.fst q.left (𝒰.f i) ≫ Z.hom)
    let α : W ⟶ Z := Over.homMk (pullback.fst q.left (𝒰.f i)) rfl
    let γ : W ⟶ coverObj X 𝒰 i := Over.homMk (pullback.snd q.left (𝒰.f i)) (by
      change pullback.snd q.left (𝒰.f i) ≫ 𝒰.f i ≫ X.hom = pullback.fst q.left (𝒰.f i) ≫ Z.hom
      rw [← Category.assoc, ← pullback.condition, Category.assoc, Over.w])
    have h1 : γ ≫ coverMap X 𝒰 i = α ≫ q := Over.OverMorphism.ext pullback.condition.symm
    have h2 := hxy i γ (α ≫ q) (R.downward_closed hq α) h1
    have h3 : (equivShrink _).symm (x (α ≫ q) (R.downward_closed hq α)) =
        ((equivShrink _).symm (x q hq)).comap α.left (Over.w α) := by
      have h4 := hx (𝟙 W) α (R.downward_closed hq α) hq (Category.id_comp _)
      refine Eq.trans (congrArg _ ?_) (symm_quotPresheaf_map α.op _)
      exact (ConcreteCategory.congr_hom ((quotPresheaf 𝓜 k).map_id (op W)) _).symm.trans h4
    refine Eq.trans ?_ (h2.trans h3)
    rw [← hz i]
    have e1 : (pullback.fst q.left (𝒰.f i) ≫ q.left) ≫ X.hom = W.hom := by
      rw [Category.assoc, Over.w]
      rfl
    refine (QFam.comap_comap _ _ _ _ _ e1).trans ?_
    refine Eq.trans ?_ (QFam.comap_comap _ _ _ _ _ (by
      rw [← e1, pullback.condition]; rfl)).symm
    exact QFam.comap_congr _ pullback.condition _ _
  · intro w hw
    refine (equivShrink _).symm.injective ?_
    rw [Equiv.symm_apply_apply]
    refine hz' _ fun i => ?_
    refine (symm_quotPresheaf_map (coverMap X 𝒰 i).op w).symm.trans ?_
    exact congrArg _ (hw _ (h𝒰 i))

/-- The restriction of the sheaf of quotients to the schemes over an affine scheme over `S` is
represented by a Grassmannian bundle. -/
def representableByAffine {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S) :
    ((Over.map f).op ⋙ quotPresheaf 𝓜 k).RepresentableBy
      (Over.mk (toSpec R (𝓜.obj R f) k)) where
  homEquiv {X} :=
    ((Equiv.mk (fun g => ⟨g.left, Over.w g⟩) (fun h => Over.homMk h.val h.property)
      (fun _ => rfl) (fun _ => rfl) : (X ⟶ Over.mk (toSpec R (𝓜.obj R f) k)) ≃
        {h : X.left ⟶ scheme R (𝓜.obj R f) k // h ≫ toSpec R (𝓜.obj R f) k = X.hom}).trans
      (QuotientFamily.homEquiv (𝓜.obj R f) k X.hom)).trans
      ((familyEquiv (t := X.hom ≫ f) f X.hom rfl).symm.trans (equivShrink _))
  homEquiv_comp {X X'} g h := by
    refine (equivShrink _).symm.injective ?_
    refine Eq.trans ?_ (symm_quotPresheaf_map ((Over.map f).map g).op _).symm
    refine ((equivShrink _).symm_apply_apply _).trans ?_
    refine Eq.trans ?_ (congrArg (fun w => QFam.comap w g.left _)
      ((equivShrink _).symm_apply_apply _)).symm
    refine (familyEquiv (t := X.hom ≫ f) f X.hom rfl).injective ?_
    refine (Equiv.apply_symm_apply _ _).trans ?_
    refine Eq.trans ?_ (familyEquiv_comap f X'.hom rfl _ g.left _ X.hom rfl (Over.w g)).symm
    refine Eq.trans ?_ (congrArg (fun w => QuotientFamily.comap w g.left (Over.w g))
      (Equiv.apply_symm_apply _ _)).symm
    exact (QuotientFamily.ofHom_comap h.left (Over.w h) g.left (Over.w g)).symm

/-- The sheaf of quotients is representable. -/
theorem isRepresentable_quotPresheaf : (quotPresheaf 𝓜 k).IsRepresentable :=
  prop_27788_base ⟨quotPresheaf 𝓜 k, isSheaf_quotPresheaf 𝓜 k⟩ S.affineOpenCover.openCover
    fun i => (representableByAffine 𝓜 k (R := S.affineOpenCover.X i)
      (S.affineOpenCover.f i)).isRepresentable

/-- The Grassmannian bundle of the locally free quotients of rank `k` of `𝓜`, as a scheme over `S`;
for `k = 1`, the projective bundle `𝐏(𝓜)`. -/
def bundle : Over S := (isRepresentable_quotPresheaf 𝓜 k).has_representation.choose

/-- The functor represented by the Grassmannian bundle. -/
def bundleRep : (quotPresheaf 𝓜 k).RepresentableBy (bundle 𝓜 k) :=
  (isRepresentable_quotPresheaf 𝓜 k).has_representation.choose_spec.some

section Bundle

variable {𝓜 k} {T T' : Scheme.{u}}

variable (𝓜 k) in
/-- The morphisms `T ⟶ 𝐏(𝓜)` over `S` are the locally free quotients of `𝓜_T`. -/
def bundleEquiv (t : T ⟶ S) :
    {h : T ⟶ (bundle 𝓜 k).left // h ≫ (bundle 𝓜 k).hom = t} ≃ QFam 𝓜 k t :=
  ((Equiv.mk (fun h => Over.homMk h.val h.property) (fun g => ⟨g.left, Over.w g⟩)
    (fun _ => rfl) (fun _ => rfl) :
      {h : T ⟶ (bundle 𝓜 k).left // h ≫ (bundle 𝓜 k).hom = t} ≃ (Over.mk t ⟶ bundle 𝓜 k)).trans
    (bundleRep 𝓜 k).homEquiv).trans (equivShrink _).symm

theorem bundleEquiv_comp (t : T ⟶ S) (g : T' ⟶ T) (t' : T' ⟶ S) (hg : g ≫ t = t')
    (h : T ⟶ (bundle 𝓜 k).left) (hh : h ≫ (bundle 𝓜 k).hom = t)
    (hh' : (g ≫ h) ≫ (bundle 𝓜 k).hom = t') :
    bundleEquiv 𝓜 k t' ⟨g ≫ h, hh'⟩ = (bundleEquiv 𝓜 k t ⟨h, hh⟩).comap g hg := by
  let γ : Over.mk t' ⟶ Over.mk t := Over.homMk g hg
  let η : Over.mk t ⟶ bundle 𝓜 k := Over.homMk h hh
  have h1 := (bundleRep 𝓜 k).homEquiv_comp γ η
  exact (congrArg (equivShrink _).symm h1).trans (symm_quotPresheaf_map γ.op _)

/-- thSz9ZHDK9o-28043 (7:47:23) [prop] For `𝓜` quasi-coherent on a scheme `S`, the functor `𝐏(𝓜)`
of invertible quotients of `𝓜_{S'}`, on the schemes `S'` over `S`, is a Zariski sheaf: invertible
quotients given on an open covering, which agree on the intersections, come from a unique invertible
quotient. (The same for the locally free quotients of a given rank.) -/
@[buffalo "thSz9ZHDK9o-28043"]
theorem prop_28043_scheme (𝓜 : QCoh S) (k : ℕ) :
    Presheaf.IsSheaf (zariskiOver S) (quotPresheaf 𝓜 k) ∧
    ∀ {T : Scheme.{u}} {t : T ⟶ S} (𝒰 : T.OpenCover) (x : ∀ i, QFam 𝓜 k (𝒰.f i ≫ t)),
      (∀ (i j) (W : Scheme.{u}) (g : W ⟶ 𝒰.X i) (g' : W ⟶ 𝒰.X j) (h : g ≫ 𝒰.f i = g' ≫ 𝒰.f j),
        (x i).comap g rfl =
          (x j).comap g' (by rw [← Category.assoc, ← h, Category.assoc])) →
        ∃! y : QFam 𝓜 k t, ∀ i, y.comap (𝒰.f i) rfl = x i :=
  ⟨isSheaf_quotPresheaf 𝓜 k, fun 𝒰 x hx => existsUnique_glue 𝒰 x hx⟩

/-- thSz9ZHDK9o-28112 (7:48:32) [thm] and thSz9ZHDK9o-37118 (10:18:38) [prop] For `𝓜`
quasi-coherent on an arbitrary scheme `S`, the functor of the locally free quotients of rank `k` of
`𝓜_T` is representable by a scheme over `S`, naturally in the scheme `T` over `S`: the Grassmannian
bundle, and for `k = 1` the projective bundle `𝐏(𝓜)`. -/
@[buffalo "thSz9ZHDK9o-28112", buffalo "thSz9ZHDK9o-37118"]
theorem thm_28112_scheme (𝓜 : QCoh S) (k : ℕ) :
    ∃ (P : Scheme.{u}) (p : P ⟶ S)
      (e : ∀ {T : Scheme.{u}} (t : T ⟶ S), {h : T ⟶ P // h ≫ p = t} ≃ QFam 𝓜 k t),
      ∀ {T T' : Scheme.{u}} (t : T ⟶ S) (g : T' ⟶ T) (h : {h : T ⟶ P // h ≫ p = t}),
        e (g ≫ t) ⟨g ≫ h.val, by rw [Category.assoc, h.property]⟩ = (e t h).comap g rfl :=
  ⟨(bundle 𝓜 k).left, (bundle 𝓜 k).hom, fun t => bundleEquiv 𝓜 k t,
    fun t g h => bundleEquiv_comp t g _ rfl h.val h.property _⟩

variable (𝓜 k) in
/-- thSz9ZHDK9o-29283 (8:08:03) [prop] The universal quotient on `P = 𝐏(𝓜)`, corresponding to the
identity of `P`; for `k = 1`, the universal invertible quotient `𝓜_P → 𝒪_P(1)`. -/
@[buffalo "thSz9ZHDK9o-29283"]
def univ : QFam 𝓜 k (bundle 𝓜 k).hom :=
  bundleEquiv 𝓜 k _ ⟨𝟙 _, Category.id_comp _⟩

theorem bundleEquiv_eq (t : T ⟶ S) (h : T ⟶ (bundle 𝓜 k).left) (hh : h ≫ (bundle 𝓜 k).hom = t) :
    bundleEquiv 𝓜 k t ⟨h, hh⟩ = (univ 𝓜 k).comap h hh := by
  rw [univ, ← bundleEquiv_comp _ h t hh (𝟙 _) (Category.id_comp _) (by
    rw [Category.comp_id, hh])]
  exact congrArg _ (Subtype.ext (Category.comp_id h).symm)

/-- thSz9ZHDK9o-29412 (8:10:12) [prop] Every invertible quotient of `𝓜_T`, `t : T ⟶ S`, is the
inverse image of the universal quotient by a unique morphism `T ⟶ 𝐏(𝓜)` over `S`. (The same for the
locally free quotients of a given rank.) -/
@[buffalo "thSz9ZHDK9o-29412"]
theorem prop_29412_scheme (t : T ⟶ S) (y : QFam 𝓜 k t) :
    ∃! h : T ⟶ (bundle 𝓜 k).left, ∃ hh : h ≫ (bundle 𝓜 k).hom = t,
      (univ 𝓜 k).comap h hh = y := by
  obtain ⟨⟨h, hh⟩, he⟩ := (bundleEquiv 𝓜 k t).surjective y
  rw [bundleEquiv_eq] at he
  refine ⟨h, ⟨hh, he⟩, ?_⟩
  rintro h' ⟨hh', he'⟩
  rw [← he, ← bundleEquiv_eq, ← bundleEquiv_eq] at he'
  exact congrArg Subtype.val ((bundleEquiv 𝓜 k t).injective he')

end Bundle

end

end Buffalo.AG.Part05
