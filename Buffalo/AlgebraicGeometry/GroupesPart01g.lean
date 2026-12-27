/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart01e
public import Buffalo.AlgebraicGeometry.GroupesPart01d
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 01 (g): actions on schemes; `D(M)` for `M` finitely generated

Entries of `docs/buffalo-groupes/index.tex` (video `_lTf_L0yvrU`): 8234 (`D(ℤ/n) = μ_n`, finitely
generated `M`), 11141, 11270, 13362, 18372 (actions on affine schemes) and 11541 (actions as
homomorphisms to automorphisms).

## Main results

* `natOpEquiv`: natural maps `G(R) × X(R) → X(R)` are the algebra maps `B → A ⊗ B`.
* `leftAct_assoc_iff`, `leftAct_unit_iff`, `rightAct_iff_isComodule`: the axioms of an action.
* `actionEquivHom`: actions of `G` on `X` as homomorphisms `G → Aut(X)`.
* `D_fg`: `D(M)` is a finite product of copies of `𝔾_m` and of groups `μ_n`.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section


namespace Buffalo.Groupes.Part01

open TensorProduct WithConv

universe u v

/-! ## Actions of `Spec A` on `Spec B` -/

section Act

variable {k : Type u} [CommRing k] {A B : Type u} [CommRing A] [CommRing B] [Algebra k B]

section Alg

variable [Algebra k A]

variable (k A B) in
/-- Natural maps `G(R) × X(R) → X(R)`, for `G = Spec A` and `X = Spec B`. -/
structure NatOp where
  /-- the map on points with values in `R` -/
  app : ∀ (R : Type u) [CommRing R] [Algebra k R], (A →ₐ[k] R) → (B →ₐ[k] R) → (B →ₐ[k] R)
  /-- naturality in `R` -/
  natural : ∀ {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (h : R →ₐ[k] S)
    (f : A →ₐ[k] R) (x : B →ₐ[k] R), app S (h.comp f) (h.comp x) = h.comp (app R f x)

/-- The point `(f, x)` of `Spec (A ⊗ B)`. -/
noncomputable abbrev pt {R : Type u} [CommRing R] [Algebra k R] (f : A →ₐ[k] R) (x : B →ₐ[k] R) :
    A ⊗[k] B →ₐ[k] R :=
  Algebra.TensorProduct.lift f x fun _ _ ↦ Commute.all _ _

/-- The natural map attached to `ω : B → A ⊗ B`. -/
noncomputable def NatOp.of (ω : B →ₐ[k] A ⊗[k] B) : NatOp k A B where
  app _ _ _ f x := (pt f x).comp ω
  natural h f x := by
    rw [← AlgHom.comp_assoc]
    congr 1
    ext <;> simp

/-- Natural maps `G × X → X` are the algebra homomorphisms `ω : B → A ⊗ B` (Yoneda). -/
noncomputable def natOpEquiv : NatOp k A B ≃ (B →ₐ[k] A ⊗[k] B) where
  toFun a := a.app _ Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
  invFun := NatOp.of
  left_inv a := by
    obtain ⟨app, nat⟩ := a
    simp only [NatOp.of, NatOp.mk.injEq]
    funext R _ _ f x
    rw [← nat]
    congr 1 <;> ext <;> simp
  right_inv ω := by
    change (pt _ _).comp ω = ω
    have : pt (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)
        Algebra.TensorProduct.includeRight = AlgHom.id k _ := by
      ext <;> simp
    rw [this, AlgHom.id_comp]

theorem NatOp.app_eq (a : NatOp k A B) {R : Type u} [CommRing R] [Algebra k R] (f : A →ₐ[k] R)
    (x : B →ₐ[k] R) : a.app R f x = (pt f x).comp (natOpEquiv a) := by
  conv_lhs => rw [← natOpEquiv.symm_apply_apply a]
  rfl

end Alg

variable [Bialgebra k A]

/-- The product of two points of the monoid `G = Spec A`. -/
noncomputable def pmul {R : Type u} [CommRing R] [Algebra k R] (f g : A →ₐ[k] R) : A →ₐ[k] R :=
  (toConv f * toConv g).ofConv

/-- The neutral point of the monoid `G = Spec A`. -/
noncomputable def pone (R : Type u) [CommRing R] [Algebra k R] : A →ₐ[k] R :=
  (1 : WithConv (A →ₐ[k] R)).ofConv

theorem pmul_eq {R : Type u} [CommRing R] [Algebra k R] (f g : A →ₐ[k] R) :
    pmul f g = (pt f g).comp (Bialgebra.comulAlgHom k A) := by
  ext a
  simp only [pmul, AlgHom.convMul_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]

theorem pone_eq (R : Type u) [CommRing R] [Algebra k R] :
    pone R = (Algebra.ofId k R).comp (Bialgebra.counitAlgHom k A) := rfl

/-- _lTf_L0yvrU-11141 (3:05:41) [prop] Associativity `g(g'x) = (gg')x` of the law on points is
the identity `(id ⊗ ω) ∘ ω = (π ⊗ id) ∘ ω`, `π` the comultiplication of `A`. -/
@[buffalo "_lTf_L0yvrU-11141"]
theorem leftAct_assoc_iff (a : NatOp k A B) :
    (∀ (R : Type u) [CommRing R] [Algebra k R] (g g' : A →ₐ[k] R) (x : B →ₐ[k] R),
      a.app R g (a.app R g' x) = a.app R (pmul g g') x) ↔
    (Algebra.TensorProduct.map (AlgHom.id k A) (natOpEquiv a)).comp (natOpEquiv a) =
      (Algebra.TensorProduct.assoc k k k A A B).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k B)).comp
          (natOpEquiv a)) := by
  have e1 : ∀ (R : Type u) [CommRing R] [Algebra k R] (g g' : A →ₐ[k] R) (x : B →ₐ[k] R),
      a.app R g (a.app R g' x) = (pt g (pt g' x)).comp
        ((Algebra.TensorProduct.map (AlgHom.id k A) (natOpEquiv a)).comp (natOpEquiv a)) := by
    intro R _ _ g g' x
    rw [a.app_eq, a.app_eq, ← AlgHom.comp_assoc]
    congr 1
    ext <;> simp
  have e2 : ∀ (R : Type u) [CommRing R] [Algebra k R] (g g' : A →ₐ[k] R) (x : B →ₐ[k] R),
      a.app R (pmul g g') x = (pt g (pt g' x)).comp
        ((Algebra.TensorProduct.assoc k k k A A B).toAlgHom.comp
          ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k B)).comp
            (natOpEquiv a))) := by
    intro R _ _ g g' x
    rw [a.app_eq, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
    congr 1
    apply Algebra.TensorProduct.ext'
    intro p b
    rw [pmul_eq]
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Bialgebra.comulAlgHom_apply]
    generalize Coalgebra.comul (R := k) p = z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [mul_assoc]
    | add x y hx hy => simp only [map_add, add_mul, add_tmul, hx, hy]
  constructor
  · intro h
    have h' := h (A ⊗[k] (A ⊗[k] B)) Algebra.TensorProduct.includeLeft
      (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
      (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)
    have hid : pt (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] (A ⊗[k] B))
        (pt (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
          (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)) =
        AlgHom.id k _ := by
      ext <;> simp
    rwa [e1, e2, hid, AlgHom.id_comp, AlgHom.id_comp] at h'
  · intro h R _ _ g g' x
    rw [e1, e2, h]

/-- _lTf_L0yvrU-11270 (3:07:50) [prop] The axiom `1 · x = x` is `(ε ⊗ id) ∘ ω = id_B`. -/
@[buffalo "_lTf_L0yvrU-11270"]
theorem leftAct_unit_iff (a : NatOp k A B) :
    (∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R), a.app R (pone R) x = x) ↔
    (Algebra.TensorProduct.lid k B).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) (AlgHom.id k B)).comp
        (natOpEquiv a)) = AlgHom.id k B := by
  have e1 : ∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R),
      a.app R (pone R) x = x.comp ((Algebra.TensorProduct.lid k B).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) (AlgHom.id k B)).comp
          (natOpEquiv a))) := by
    intro R _ _ x
    rw [a.app_eq, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
    congr 1
    apply Algebra.TensorProduct.ext'
    intro p b
    rw [pone_eq]
    simp [Algebra.smul_def, Algebra.ofId_apply]
  constructor
  · intro h
    have := h B (AlgHom.id k B)
    rwa [e1, AlgHom.id_comp] at this
  · intro h R _ _ x
    rw [e1, h, AlgHom.comp_id]

/-- _lTf_L0yvrU-13362 (3:42:42) [prop] Left actions of `G = Spec A` on `X = Spec B` correspond
bijectively to the left comodule structures `ω : B → A ⊗ B` that are homomorphisms of
`k`-algebras. -/
@[buffalo "_lTf_L0yvrU-13362"]
noncomputable def leftActEquiv :
    {a : NatOp k A B //
      (∀ (R : Type u) [CommRing R] [Algebra k R] (g g' : A →ₐ[k] R) (x : B →ₐ[k] R),
        a.app R g (a.app R g' x) = a.app R (pmul g g') x) ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R), a.app R (pone R) x = x} ≃
    {ω : B →ₐ[k] A ⊗[k] B //
      (Algebra.TensorProduct.map (AlgHom.id k A) ω).comp ω =
        (Algebra.TensorProduct.assoc k k k A A B).toAlgHom.comp
          ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k B)).comp ω) ∧
      (Algebra.TensorProduct.lid k B).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) (AlgHom.id k B)).comp ω) =
          AlgHom.id k B} :=
  natOpEquiv.subtypeEquiv fun a ↦ and_congr (leftAct_assoc_iff a) (leftAct_unit_iff a)

/-- The coaction `B → B ⊗ A` of a natural map `G × X → X`, with the group on the right. -/
noncomputable def natOpEquivRight : NatOp k A B ≃ (B →ₐ[k] B ⊗[k] A) :=
  natOpEquiv.trans
    { toFun ω := (Algebra.TensorProduct.comm k A B).toAlgHom.comp ω
      invFun ω := (Algebra.TensorProduct.comm k B A).toAlgHom.comp ω
      left_inv ω := by ext b; exact (TensorProduct.comm k A B).symm_apply_apply (ω b)
      right_inv ω := by ext b; exact (TensorProduct.comm k B A).symm_apply_apply (ω b) }

theorem NatOp.app_eq_right (a : NatOp k A B) {R : Type u} [CommRing R] [Algebra k R]
    (f : A →ₐ[k] R) (x : B →ₐ[k] R) :
    a.app R f x = (pt x f).comp (natOpEquivRight a) := by
  rw [a.app_eq]
  change _ = ((pt x f).comp (Algebra.TensorProduct.comm k A B).toAlgHom).comp (natOpEquiv a)
  congr 1
  ext <;> simp

/-- _lTf_L0yvrU-18372 (5:06:12) [prop] _lTf_L0yvrU-13362 (3:42:42) [prop] Right actions
`(x, g) ↦ xg` of `G = Spec A` on `X = Spec B` are the algebra homomorphisms `ω : B → B ⊗ A`
satisfying the two axioms (unit, associativity) of a comodule structure on the module `B`. (`x g`
is written `a.app R g x`; an action of `G` on the algebra `B` of functions, on the left, is an
action on `X` on the right.) -/
@[buffalo "_lTf_L0yvrU-18372", buffalo "_lTf_L0yvrU-13362"]
theorem rightAct_iff_isComodule (a : NatOp k A B) :
    ((∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R), a.app R (pone R) x = x) ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] (g g' : A →ₐ[k] R) (x : B →ₐ[k] R),
        a.app R g' (a.app R g x) = a.app R (pmul g g') x) ↔
    IsComodule k A B (natOpEquivRight a).toLinearMap := by
  let ω := natOpEquivRight a
  let c : B →ₐ[k] B := (Algebra.TensorProduct.rid k k B).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.counitAlgHom k A)).comp ω)
  let l : B →ₐ[k] B ⊗[k] (A ⊗[k] A) :=
    (Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k A)).comp ω
  let r : B →ₐ[k] B ⊗[k] (A ⊗[k] A) := (Algebra.TensorProduct.assoc k k k B A A).toAlgHom.comp
    ((Algebra.TensorProduct.map ω (AlgHom.id k A)).comp ω)
  have e0 : ∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R),
      a.app R (pone R) x = x.comp c := by
    intro R _ _ x
    rw [a.app_eq_right, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
    congr 1
    apply Algebra.TensorProduct.ext'
    intro b p
    rw [pone_eq]
    simp [Algebra.smul_def, Algebra.ofId_apply, mul_comm]
  have e1 : ∀ (R : Type u) [CommRing R] [Algebra k R] (g g' : A →ₐ[k] R) (x : B →ₐ[k] R),
      a.app R g' (a.app R g x) = (pt x (pt g g')).comp r := by
    intro R _ _ g g' x
    rw [a.app_eq_right, a.app_eq_right, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
    congr 1
    apply Algebra.TensorProduct.ext'
    intro b p
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]
    change pt x g (ω b) * g' p = _
    generalize ω b = z
    induction z using TensorProduct.inductionOn with
    | tmul y q => simp [mul_assoc]
    | add y z hy hz => simp only [map_add, add_mul, add_tmul, hy, hz]
  have e2 : ∀ (R : Type u) [CommRing R] [Algebra k R] (g g' : A →ₐ[k] R) (x : B →ₐ[k] R),
      a.app R (pmul g g') x = (pt x (pt g g')).comp l := by
    intro R _ _ g g' x
    rw [a.app_eq_right, ← AlgHom.comp_assoc]
    congr 1
    apply Algebra.TensorProduct.ext'
    intro b p
    rw [pmul_eq]
    simp
  have h1 : (∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R),
      a.app R (pone R) x = x) ↔ c = AlgHom.id k B := by
    constructor
    · intro h
      have := h B (AlgHom.id k B)
      rwa [e0, AlgHom.id_comp] at this
    · intro h R _ _ x
      rw [e0, h, AlgHom.comp_id]
  have h2 : (∀ (R : Type u) [CommRing R] [Algebra k R] (g g' : A →ₐ[k] R) (x : B →ₐ[k] R),
      a.app R g' (a.app R g x) = a.app R (pmul g g') x) ↔ l = r := by
    constructor
    · intro h
      have h' := h (B ⊗[k] (A ⊗[k] A))
        (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
        (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)
        Algebra.TensorProduct.includeLeft
      have hid : pt (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] (A ⊗[k] A))
          (pt (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
            (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)) =
          AlgHom.id k _ := by
        ext <;> simp
      rw [e1, e2, hid, AlgHom.id_comp, AlgHom.id_comp] at h'
      exact h'.symm
    · intro h R _ _ g g' x
      rw [e1, e2, h]
  rw [h1, h2]
  constructor
  · rintro ⟨hc, hl⟩
    exact ⟨congrArg AlgHom.toLinearMap hc, congrArg AlgHom.toLinearMap hl⟩
  · rintro ⟨hc, hl⟩
    exact ⟨AlgHom.toLinearMap_injective hc, AlgHom.toLinearMap_injective hl⟩

end Act

/-! ## Actions as homomorphisms to automorphisms -/

section Aut

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (X : C)

/-- The `T`-endomorphisms of `T × X`: morphisms `T × X → X`. -/
def EndT (T : C) : Type v := T ⊗ X ⟶ X

theorem lift_fst_assoc {T : C} (f g h : T ⊗ X ⟶ X) :
    lift (fst T X) h ≫ lift (fst T X) g ≫ f = lift (fst T X) (lift (fst T X) h ≫ g) ≫ f := by
  rw [← Category.assoc, comp_lift, lift_fst]

theorem lift_fst_one {T : C} (f : T ⊗ X ⟶ X) : lift (fst T X) (snd T X) ≫ f = f := by
  rw [lift_fst_snd, Category.id_comp]

/-- `EndT X T` with the composition of `T`-endomorphisms of `T × X`. -/
instance (T : C) : Monoid (EndT X T) where
  one := snd T X
  mul f g := lift (fst T X) g ≫ f
  one_mul f := lift_snd (fst T X) f
  mul_one f := lift_fst_one X f
  mul_assoc f g h := lift_fst_assoc X f g h

theorem EndT.mul_def {T : C} (f g : EndT X T) : f * g = lift (fst T X) g ≫ f := rfl

theorem EndT.one_def {T : C} : (1 : EndT X T) = snd T X := rfl

/-- The identification with the morphisms `T × X → T × X` over `T`, compatible with
composition. -/
theorem EndT.lift_mul {T : C} (f g : EndT X T) :
    lift (fst T X) (f * g : EndT X T) = lift (fst T X) g ≫ lift (fst T X) f := by
  have h : ∀ f g : T ⊗ X ⟶ X, lift (fst T X) g ≫ lift (fst T X) f =
      lift (fst T X) (lift (fst T X) g ≫ f) := fun f g ↦ by rw [comp_lift, lift_fst]
  exact (h f g).symm

/-- Base change of `T`-endomorphisms along `s : T' → T`. -/
def EndT.pull {T T' : C} (s : T' ⟶ T) (f : EndT X T) : EndT X T' := (s ▷ X) ≫ f

/-- `c : G × X → X` is an action: `1 · x = x` and `(gh) x = g (h x)`. -/
structure IsAction (G : C) [MonObj G] (c : G ⊗ X ⟶ X) : Prop where
  one : η[G] ▷ X ≫ c = (λ_ X).hom
  mul : μ[G] ▷ X ≫ c = (α_ G G X).hom ≫ G ◁ c ≫ c

/-- Homomorphisms from (the functor of points of) `G` to the group functor `Aut(X)`,
`T ↦ Aut_T(T × X)`. -/
@[ext]
structure HomToAut (G : C) [MonObj G] where
  /-- the map on `T`-points -/
  app : ∀ T : C, (T ⟶ G) →* (EndT X T)ˣ
  /-- naturality in `T` -/
  natural : ∀ {T T' : C} (s : T' ⟶ T) (g : T ⟶ G),
    (app T' (s ≫ g)).val = EndT.pull X s (app T g).val

variable {X}

theorem whisker_lift {G T : C} (c : G ⊗ X ⟶ X) (g g' : T ⟶ G) :
    lift (fst T X) (g' ▷ X ≫ c) ≫ g ▷ X ≫ c = (lift g g' ▷ X ≫ (α_ G G X).hom) ≫ G ◁ c ≫ c := by
  simp only [← Category.assoc]
  congr 1
  ext
  · simp
  · have h2 : lift g g' ▷ X ≫ (α_ G G X).hom ≫ snd G (G ⊗ X) = g' ▷ X := by ext <;> simp
    simp [← h2]

theorem action_mul {G : C} [MonObj G] {c : G ⊗ X ⟶ X} (h : IsAction X G c) {T : C} (g g' : T ⟶ G) :
    (g * g') ▷ X ≫ c = lift (fst T X) (g' ▷ X ≫ c) ≫ g ▷ X ≫ c := by
  rw [Hom.mul_def, comp_whiskerRight, Category.assoc, h.mul, whisker_lift, Category.assoc]

theorem action_one {G : C} [MonObj G] {c : G ⊗ X ⟶ X} (h : IsAction X G c) (T : C) :
    (1 : T ⟶ G) ▷ X ≫ c = snd T X := by
  rw [Hom.one_def, comp_whiskerRight, Category.assoc, h.one]
  rw [leftUnitor_hom, whiskerRight_snd]

/-- _lTf_L0yvrU-11541 (3:12:21) [prop] In a category with finite products, the actions of a group
object `G` on `X` correspond bijectively to the homomorphisms of group functors `G → Aut(X)`. -/
@[buffalo "_lTf_L0yvrU-11541"]
def actionEquivHom (G : C) [GrpObj G] : {c : G ⊗ X ⟶ X // IsAction X G c} ≃ HomToAut X G where
  toFun c :=
    { app T := MonoidHom.toHomUnits
        { toFun g := (g ▷ X ≫ c.val : T ⊗ X ⟶ X)
          map_one' := action_one c.property T
          map_mul' g g' := action_mul c.property g g' }
      natural s g := by
        change (s ≫ g) ▷ X ≫ c.val = s ▷ X ≫ g ▷ X ≫ c.val
        rw [comp_whiskerRight, Category.assoc] }
  invFun ρ := ⟨(ρ.app G (𝟙 G)).val, by
    have key : ∀ {T : C} (g : T ⟶ G), (ρ.app T g).val = g ▷ X ≫ (ρ.app G (𝟙 G)).val := by
      intro T g
      have := ρ.natural g (𝟙 G)
      rw [Category.comp_id] at this
      exact this
    generalize (ρ.app G (𝟙 G)).val = c at key
    change G ⊗ X ⟶ X at c
    constructor
    · have h1 := key (1 : 𝟙_ C ⟶ G)
      rw [map_one, ← MonObj.one_eq_one] at h1
      refine h1.symm.trans ?_
      change snd _ X = _
      rw [leftUnitor_hom]
    · have h1 := key (fst G G * snd G G)
      rw [map_mul, ← MonObj.mul_eq_mul] at h1
      refine h1.symm.trans ?_
      change lift (fst _ X) (ρ.app _ (snd G G)).val ≫ (ρ.app _ (fst G G)).val = _
      rw [key (fst G G), key (snd G G)]
      refine (whisker_lift c _ _).trans ?_
      rw [lift_fst_snd, id_whiskerRight, Category.id_comp]⟩
  left_inv c := by
    apply Subtype.ext
    change 𝟙 G ▷ X ≫ c.val = c.val
    rw [id_whiskerRight, Category.id_comp]
  right_inv ρ := by
    ext T g : 4
    change g ▷ X ≫ (ρ.app G (𝟙 G)).val = _
    have := ρ.natural g (𝟙 G)
    rw [Category.comp_id] at this
    exact this.symm

end Aut

/-! ## `D(M)` for finitely generated `M` -/

section DFG

/-- _lTf_L0yvrU-8234 (2:17:14) [prop] `D(ℤ/n) = μ_n`: the homomorphisms `ℤ/n → Aˣ` are the `n`-th
roots of unity of `A`. -/
@[buffalo "_lTf_L0yvrU-8234"]
def D_zmod (n : ℕ) (A : Type*) [CommRing A] : D (ZMod n) A ≃* rootsOfUnity n A where
  toFun φ := ⟨φ (Multiplicative.ofAdd 1), by
    rw [mem_rootsOfUnity, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero,
      map_one]⟩
  invFun ζ := AddMonoidHom.toMultiplicativeLeft (ZMod.lift n
    ⟨(zmultiplesHom (Additive Aˣ) (Additive.ofMul ζ.val)), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, (mem_rootsOfUnity n _).mp ζ.property,
        ofMul_one]⟩)
  left_inv φ := by
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective x.toAdd
    have hx : x = Multiplicative.ofAdd (m : ZMod n) := by
      rw [hm]
      rfl
    rw [hx]
    change Additive.toMul (ZMod.lift n _ (m : ZMod n)) = _
    rw [ZMod.lift_coe]
    change (φ (Multiplicative.ofAdd 1)) ^ m = _
    rw [← map_zpow, ← ofAdd_zsmul, zsmul_one]
  right_inv ζ := by
    apply Subtype.ext
    change (Additive.toMul (ZMod.lift n _ (1 : ZMod n)) : Aˣ) = _
    have : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := by simp
    rw [this, ZMod.lift_coe]
    simp
  map_mul' φ ψ := rfl

/-- `D` of a finite direct sum is the product. -/
def D_directSum {ι : Type*} [DecidableEq ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)] (A : Type*)
    [CommRing A] : D (DirectSum ι M) A ≃* ((i : ι) → D (M i) A) where
  toFun φ i := φ.comp (DirectSum.of M i).toMultiplicative
  invFun φ := AddMonoidHom.toMultiplicativeLeft
    (DirectSum.toAddMonoid fun i ↦
      (AddMonoidHom.toMultiplicativeLeft.symm (φ i) : M i →+ Additive Aˣ))
  left_inv φ := by
    refine AddMonoidHom.toMultiplicativeLeft.symm.injective ?_
    rw [Equiv.symm_apply_apply]
    refine DirectSum.addHom_ext fun i y ↦ ?_
    rw [DirectSum.toAddMonoid_of]
    rfl
  right_inv φ := by
    funext i
    refine MonoidHom.ext fun y ↦ ?_
    exact congrArg Additive.toMul (DirectSum.toAddMonoid_of
      (fun i ↦ (AddMonoidHom.toMultiplicativeLeft.symm (φ i) : M i →+ Additive Aˣ)) i y.toAdd)
  map_mul' _ _ := rfl

/-- `D` of a power of `ℤ`. -/
noncomputable def D_free (r : ℕ) (A : Type*) [CommRing A] : D (Fin r →₀ ℤ) A ≃* (Fin r → Aˣ) where
  toFun φ i := φ (Multiplicative.ofAdd (Finsupp.single i 1))
  invFun u := AddMonoidHom.toMultiplicativeLeft
    (Finsupp.liftAddHom fun i ↦ zmultiplesHom (Additive Aˣ) (Additive.ofMul (u i)))
  left_inv φ := by
    refine AddMonoidHom.toMultiplicativeLeft.symm.injective ?_
    rw [Equiv.symm_apply_apply]
    ext i
    simp
  right_inv u := by
    funext i
    change Additive.toMul (Finsupp.liftAddHom _ (Finsupp.single i (1 : ℤ))) = _
    simp
  map_mul' _ _ := rfl

/-- `D` of a product, as a group. -/
def D_prodMul (M N : Type*) [AddCommGroup M] [AddCommGroup N] (A : Type*) [CommRing A] :
    D (M × N) A ≃* D M A × D N A where
  toFun φ := (φ.comp (AddMonoidHom.inl M N).toMultiplicative,
    φ.comp (AddMonoidHom.inr M N).toMultiplicative)
  invFun p := (p.1.comp (AddMonoidHom.fst M N).toMultiplicative) *
    (p.2.comp (AddMonoidHom.snd M N).toMultiplicative)
  left_inv φ := by
    refine MonoidHom.ext fun x ↦ ?_
    change φ (Multiplicative.ofAdd (x.toAdd.1, 0)) * φ (Multiplicative.ofAdd (0, x.toAdd.2)) = φ x
    rw [← map_mul]
    congr 1
    change Multiplicative.ofAdd ((x.toAdd.1, 0) + (0, x.toAdd.2)) = x
    simp
  right_inv p := by
    refine Prod.ext ?_ ?_
    · refine MonoidHom.ext fun x ↦ ?_
      change p.1 x * p.2 1 = _
      rw [map_one, mul_one]
    · refine MonoidHom.ext fun x ↦ ?_
      change p.1 1 * p.2 x = _
      rw [map_one, one_mul]
  map_mul' _ _ := rfl

/-- `D(e)` for an isomorphism `e`. -/
def D_congr {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) (A : Type*) [CommRing A] :
    D N A ≃* D M A where
  toFun φ := φ.comp e.toAddMonoidHom.toMultiplicative
  invFun φ := φ.comp e.symm.toAddMonoidHom.toMultiplicative
  left_inv φ := by
    refine MonoidHom.ext fun x ↦ ?_
    exact congrArg φ (e.apply_symm_apply x.toAdd)
  right_inv φ := by
    refine MonoidHom.ext fun x ↦ ?_
    exact congrArg φ (e.symm_apply_apply x.toAdd)
  map_mul' _ _ := rfl

/-- _lTf_L0yvrU-8234 (2:17:14) [prop] For `M` finitely generated, `D(M)` is a finite product of
copies of `𝔾_m` and of groups `μ_n`, naturally in the ring `A`. -/
@[buffalo "_lTf_L0yvrU-8234"]
theorem D_fg (M : Type u) [AddCommGroup M] [AddGroup.FG M] :
    ∃ (r : ℕ) (ι : Type) (_ : Fintype ι) (n : ι → ℕ), (∀ i, n i ≠ 0) ∧
      ∃ e : ∀ (A : Type u) [CommRing A], D M A ≃* (Fin r → Aˣ) × ((i : ι) → rootsOfUnity (n i) A),
        ∀ (A B : Type u) [CommRing A] [CommRing B] (f : A →+* B) (φ : D M A),
          (∀ j, (e B ((Units.map f.toMonoidHom).comp φ)).1 j =
            Units.map f.toMonoidHom ((e A φ).1 j)) ∧
          ∀ i, ((e B ((Units.map f.toMonoidHom).comp φ)).2 i).val =
            Units.map f.toMonoidHom ((e A φ).2 i).val := by
  classical
  obtain ⟨r, ι, hι, p, hp, m, ⟨h⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod M
  refine ⟨r, ι, hι, fun i ↦ p i ^ m i, fun i ↦ pow_ne_zero _ (hp i).ne_zero,
    fun A _ ↦ (D_congr h.symm A).trans ((D_prodMul _ _ A).trans
      (MulEquiv.prodCongr (D_free r A) ((D_directSum _ A).trans
        (MulEquiv.piCongrRight fun i ↦ D_zmod _ A)))), fun A B _ _ f φ ↦ ⟨fun j ↦ rfl, fun i ↦ rfl⟩⟩

end DFG

end Buffalo.Groupes.Part01
