/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.Functor.KanExtension.Dense
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.Basic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the group `ℤ` and the generation of the category of groups

The course calls a class `P` of objects of `E` strictly generating if every object of `E` is the
colimit of a diagram of objects of `P` (4gynb9uTEE4-386), and, later, if the functor
`E ⥤ Hom(Pᵒᵖ, Set)` is fully faithful (4gynb9uTEE4-20626, Mathlib's `Functor.IsDense`). We show
that `ℤ` is strictly generating in the free groups and the free groups in the groups, in the first
sense, but that `ℤ` is not strictly generating in the groups, in either sense: `ℤ/3 × ℤ/3` is not
the colimit of a diagram of copies of `ℤ` in the category of groups. The argument, which is ours,
is that the group `ℤ/3 × ℤ/3 × ℤ/3` and the non commutative group of order `27` and exponent `3`
have the same power maps.

This is the counterexample to the transitivity of strict generation, and to the statement that the
base objects of an algebraic theory are strictly cogenerating. Entries 4gynb9uTEE4-13056, -13185,
-648, -712 and -848 of `docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 0:10:48–0:14:08 and
  3:37:36–3:40:49
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

/-- A class `P` of objects of `E` is strictly generating, in the sense of 4gynb9uTEE4-386, if every
object of `E` is the colimit of a small diagram of objects of `P`. -/
def StrictlyGenerating {E : Type u} [Category.{v} E] (P : ObjectProperty E) : Prop :=
  ∀ X : E, ∃ (J : Type w) (_ : SmallCategory J), P.colimitsOfShape J X

/-! ## The non commutative group of order `27` and exponent `3` -/

/-- The set `(ℤ/3)³` with the law `x * y = x + y + (0, 0, x₁ y₂ - x₂ y₁)`. -/
@[ext]
structure Heis where
  /-- The first coordinate. -/
  a : ZMod 3
  /-- The second coordinate. -/
  b : ZMod 3
  /-- The central coordinate. -/
  c : ZMod 3
deriving DecidableEq

namespace Heis

instance : Mul Heis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + (x.a * y.b - x.b * y.a)⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩

theorem mul_def (x y : Heis) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + (x.a * y.b - x.b * y.a)⟩ := rfl
theorem one_def : (1 : Heis) = ⟨0, 0, 0⟩ := rfl
theorem inv_def (x : Heis) : x⁻¹ = ⟨-x.a, -x.b, -x.c⟩ := rfl

instance : Group Heis :=
  Group.ofLeftAxioms
    (fun x y z => by simp only [mul_def]; ext <;> dsimp <;> ring)
    (fun x => by simp only [mul_def, one_def]; ext <;> dsimp <;> ring)
    (fun x => by simp only [mul_def, one_def, inv_def]; ext <;> dsimp <;> ring)

/-- The commutative group `(ℤ/3)³`. -/
abbrev Comm : Type := Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)

/-- The identity map of `(ℤ/3)³`. -/
def ofComm : Comm ≃ Heis where
  toFun x := ⟨x.toAdd.1, x.toAdd.2.1, x.toAdd.2.2⟩
  invFun x := .ofAdd (x.a, x.b, x.c)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite Comm := inferInstanceAs (Finite (ZMod 3 × ZMod 3 × ZMod 3))

instance : Finite Heis := Finite.of_equiv _ ofComm

theorem ofComm_mul (x y : Comm) (h : x.toAdd.1 * y.toAdd.2.1 = x.toAdd.2.1 * y.toAdd.1) :
    ofComm (x * y) = ofComm x * ofComm y := by
  rw [mul_def]
  ext
  · rfl
  · rfl
  · change _ = _ + (x.toAdd.1 * y.toAdd.2.1 - x.toAdd.2.1 * y.toAdd.1)
    rw [h, sub_self, add_zero]
    rfl

/-- `ofComm` commutes with the products of powers of an element. -/
theorem ofComm_zpow_mul (x : Comm) (m n : ℤ) :
    ofComm (x ^ m * x ^ n) = ofComm (x ^ m) * ofComm (x ^ n) := by
  apply ofComm_mul
  rw [toAdd_zpow, toAdd_zpow]
  simp only [Prod.smul_fst, Prod.smul_snd]
  simp only [zsmul_eq_mul]
  ring

/-- If `Z` is a cyclic group, a homomorphism from `Z` to `(ℤ/3)³` is also one to `Heis`. -/
def twist {Z : Type} [Group Z] [IsCyclic Z] (f : Z →* Comm) : Z →* Heis :=
  MonoidHom.mk' (fun z => ofComm (f z)) (fun x y => by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Z)
    obtain ⟨m, rfl⟩ := hg x
    obtain ⟨n, rfl⟩ := hg y
    simp only [map_mul, map_zpow]
    exact ofComm_zpow_mul (f g) m n)

end Heis

/-- The objects isomorphic to the group `ℤ`. -/
def isInt : ObjectProperty GrpCat.{0} := fun G => Nonempty (Multiplicative ℤ ≃* G)

/-- The group `ℤ/3 × ℤ/3`. -/
abbrev V : Type := Multiplicative (ZMod 3 × ZMod 3)

/-- The homomorphism `(s, t) ↦ s x + t y`. -/
def homOfPair (p : Heis.Comm × Heis.Comm) : V →* Heis.Comm :=
  AddMonoidHom.toMultiplicative
    { toFun := fun s => s.1 • p.1.toAdd + s.2 • p.2.toAdd
      map_zero' := by simp
      map_add' := fun s t => by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel }

/-- `ℤ/3 × ℤ/3` is not the colimit of a diagram of copies of `ℤ` in the category of groups. -/
theorem not_colimitsOfShape_isInt (J : Type w) [Category.{v} J] :
    ¬ isInt.colimitsOfShape J (GrpCat.of V) := by
  rintro ⟨p⟩
  have hcyc (j : J) : IsCyclic (p.diag.obj j) := by
    obtain ⟨e⟩ := p.prop_diag_obj j
    exact isCyclic_of_surjective e e.surjective
  let s (u : V →* Heis.Comm) : Cocone p.diag :=
    { pt := GrpCat.of Heis
      ι :=
        { app := fun j => GrpCat.ofHom (Heis.twist (u.comp (p.ι.app j).hom))
          naturality := fun i j f => by
            ext z
            exact congrArg (fun t => Heis.ofComm (u (t z)))
              (congrArg GrpCat.Hom.hom (p.ι.naturality f)) } }
  let T (u : V →* Heis.Comm) : V →* Heis := (p.isColimit.desc (s u)).hom
  have hT (u) (j : J) (z : p.diag.obj j) :
      T u ((p.ι.app j).hom z) = Heis.ofComm (u ((p.ι.app j).hom z)) :=
    ConcreteCategory.congr_hom (p.isColimit.fac (s u) j) z
  have hTinj : Function.Injective T := by
    intro u u' h
    have : GrpCat.ofHom u = GrpCat.ofHom u' := by
      refine p.isColimit.hom_ext (fun j => ?_)
      ext z
      refine Heis.ofComm.injective ((hT u j z).symm.trans (Eq.trans ?_ (hT u' j z)))
      rw [h]
    exact congrArg GrpCat.Hom.hom this
  let e₁ : V := .ofAdd (1, 0)
  let e₂ : V := .ofAdd (0, 1)
  let Φ (q : Heis.Comm × Heis.Comm) : Heis × Heis := (T (homOfPair q) e₁, T (homOfPair q) e₂)
  have hΦ : Function.Injective Φ := by
    intro q q' h
    have h' : homOfPair q = homOfPair q' := by
      apply hTinj
      have hgen' : ∀ a b : ZMod 3, ∃ m n : Fin 3,
          (a, b) = m.val • ((1, 0) : ZMod 3 × ZMod 3) + n.val • ((0, 1) : ZMod 3 × ZMod 3) := by
        decide
      have hgen (x : V) : ∃ m n : Fin 3, x = e₁ ^ m.val * e₂ ^ n.val := hgen' x.toAdd.1 x.toAdd.2
      have h₁ : T (homOfPair q) e₁ = T (homOfPair q') e₁ := (Prod.ext_iff.1 h).1
      have h₂ : T (homOfPair q) e₂ = T (homOfPair q') e₂ := (Prod.ext_iff.1 h).2
      refine MonoidHom.ext (fun x => ?_)
      obtain ⟨m, n, rfl⟩ := hgen x
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      rw [h₁, h₂]
    have h₁ : homOfPair q e₁ = homOfPair q' e₁ := by rw [h']
    have h₂ : homOfPair q e₂ = homOfPair q' e₂ := by rw [h']
    simpa [homOfPair, e₁, e₂, Prod.ext_iff] using And.intro h₁ h₂
  have hsurj : Function.Surjective Φ := by
    have := Finite.injective_iff_surjective_of_equiv
      (Equiv.prodCongr Heis.ofComm Heis.ofComm) (f := Φ)
    exact this.1 hΦ
  obtain ⟨q, hq⟩ := hsurj (⟨1, 0, 0⟩, ⟨0, 1, 0⟩)
  have hc : T (homOfPair q) e₁ * T (homOfPair q) e₂ = T (homOfPair q) e₂ * T (homOfPair q) e₁ := by
    exact ((T (homOfPair q)).map_mul e₁ e₂).symm.trans
      ((congrArg _ (mul_comm e₁ e₂)).trans ((T (homOfPair q)).map_mul e₂ e₁))
  have h₁ : T (homOfPair q) e₁ = ⟨1, 0, 0⟩ := (Prod.ext_iff.1 hq).1
  have h₂ : T (homOfPair q) e₂ = ⟨0, 1, 0⟩ := (Prod.ext_iff.1 hq).2
  rw [h₁, h₂] at hc
  exact absurd hc (by decide)

/-- 4gynb9uTEE4-13056 (3:37:36) [cex] The base object of the theory of groups (relative to all
limits: it is represented by `Grpᵒᵖ`, with base object `ℤ`) is not strictly cogenerating: not every
group is a colimit of a diagram of copies of `ℤ` ... -/
@[buffalo "4gynb9uTEE4-13056"]
theorem not_strictlyGenerating_isInt : ¬ StrictlyGenerating.{w} isInt := fun h => by
  obtain ⟨J, _, hJ⟩ := h (GrpCat.of V)
  exact not_colimitsOfShape_isInt J hJ

/-- ... and `ℤ` is not dense in the category of groups either: a map between groups which commutes
with the maps `x ↦ xⁿ` need not be a homomorphism. -/
@[buffalo "4gynb9uTEE4-13056"]
theorem not_isDense_isInt : ¬ isInt.ι.IsDense := fun h => by
  let p : isInt.ColimitOfShape (CostructuredArrow isInt.ι (GrpCat.of V)) (GrpCat.of V) :=
    { diag := CostructuredArrow.proj isInt.ι (GrpCat.of V) ⋙ isInt.ι
      ι := (LeftExtension.coconeAt (LeftExtension.mk _ (rightUnitor isInt.ι).inv)
        (GrpCat.of V)).ι
      isColimit := isInt.ι.denseAt (GrpCat.of V)
      prop_diag_obj := fun Y => Y.left.property }
  exact not_colimitsOfShape_isInt _ ⟨p⟩

/-- The free groups. -/
def isFreeGrp : ObjectProperty GrpCat.{0} := fun G => ∃ X : Type, Nonempty (FreeGroup X ≃* G)

/-- The free group on `X` is the coproduct of `X` copies of `ℤ`. -/
theorem isFreeGrp_colimit (G : GrpCat.{0}) (hG : isFreeGrp G) :
    ∃ X : Type, isInt.colimitsOfShape (Discrete X) G := by
  obtain ⟨X, ⟨e⟩⟩ := hG
  let c : Cofan (fun _ : X => GrpCat.of (Multiplicative ℤ)) :=
    Cofan.mk G (fun x => GrpCat.ofHom (zpowersHom G (e (.of x))))
  have hc (x : X) : (c.inj x).hom (.ofAdd (1 : ℤ)) = e (.of x) := by
    change zpowersHom G (e (.of x)) (.ofAdd (1 : ℤ)) = _
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  let d (s : Cofan (fun _ : X => GrpCat.of (Multiplicative ℤ))) : G →* s.pt :=
    (FreeGroup.lift (fun x => (s.inj x).hom (.ofAdd (1 : ℤ)))).comp e.symm.toMonoidHom
  have hd (s) (x : X) : d s (e (.of x)) = (s.inj x).hom (.ofAdd (1 : ℤ)) := by simp [d]
  have hcol : IsColimit c := by
    refine Cofan.IsColimit.mk c (fun s => GrpCat.ofHom (d s)) (fun s x => ?_) (fun s m hm => ?_)
    · refine GrpCat.hom_ext (MonoidHom.ext_mint ?_)
      exact (congrArg (d s) (hc x)).trans (hd s x)
    · ext g
      obtain ⟨g, rfl⟩ := e.surjective g
      have : m.hom.comp e.toMonoidHom = (d s).comp e.toMonoidHom := by
        ext x
        refine Eq.trans ?_ (hd s x).symm
        rw [← hm x]
        exact congrArg m.hom (hc x).symm
      exact DFunLike.congr_fun this g
  exact ⟨X, ⟨
    { diag := _
      ι := c.ι
      isColimit := hcol
      prop_diag_obj := fun x => ⟨MulEquiv.refl _⟩ }⟩⟩

/-- Every group is the coequalizer of two homomorphisms between free groups. -/
theorem isFreeGrp_presentation (G : GrpCat.{0}) :
    isFreeGrp.colimitsOfShape WalkingParallelPair G := by
  let π : FreeGroup G →* G := FreeGroup.lift id
  have hπ (x : G) : π (.of x) = x := by simp [π]
  let f : FreeGroup π.ker →* FreeGroup G := FreeGroup.lift (fun x => x.val)
  let F : GrpCat.of (FreeGroup π.ker) ⟶ GrpCat.of (FreeGroup G) := GrpCat.ofHom f
  let E : GrpCat.of (FreeGroup π.ker) ⟶ GrpCat.of (FreeGroup G) := GrpCat.ofHom 1
  let P : GrpCat.of (FreeGroup G) ⟶ G := GrpCat.ofHom π
  have hf (x : π.ker) : f (.of x) = x.val := by simp [f]
  have w : F ≫ P = E ≫ P := by
    ext x
    refine Eq.trans ?_ (map_one π).symm
    exact (congrArg π (hf x)).trans x.property
  have hsurj : Function.Surjective π := fun x => ⟨.of x, hπ x⟩
  have hker (s : Cofork F E) : π.ker ≤ s.π.hom.ker := fun x hx => by
    have h := ConcreteCategory.congr_hom s.condition (FreeGroup.of (⟨x, hx⟩ : π.ker))
    exact ((congrArg s.π.hom (hf ⟨x, hx⟩)).symm.trans h).trans (map_one s.π.hom)
  let d (s : Cofork F E) : G →* s.pt := π.liftOfSurjective hsurj ⟨s.π.hom, hker s⟩
  have hd (s) (x) : d s (π x) = s.π.hom x := by
    exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨s.π.hom, hker s⟩ x
  have hcol : IsColimit (Cofork.ofπ P w) := by
    refine Cofork.IsColimit.mk _ (fun s => GrpCat.ofHom (d s)) (fun s => ?_) (fun s m hm => ?_)
    · ext x
      exact hd s _
    · ext x
      obtain ⟨x, rfl⟩ := hsurj x
      exact (ConcreteCategory.congr_hom hm x).trans (hd s x).symm
  refine ⟨
    { diag := parallelPair F E
      ι := (Cofork.ofπ P w).ι
      isColimit := hcol
      prop_diag_obj := ?_ }⟩
  rintro (_ | _)
  · exact ⟨_, ⟨MulEquiv.refl _⟩⟩
  · exact ⟨_, ⟨MulEquiv.refl _⟩⟩

/-- 4gynb9uTEE4-13185 (3:39:45) [cex] Strict generation (in the sense of 4gynb9uTEE4-386) is not
transitive: `ℤ` is strictly generating in the category of free groups, the free groups are strictly
generating in the category of groups, and `ℤ` is not strictly generating there. This refutes the
statements 4gynb9uTEE4-648, -712 and -848, retracted by the lecturer. -/
@[buffalo "4gynb9uTEE4-13185"]
theorem strictlyGenerating_not_transitive :
    StrictlyGenerating.{0} (isInt.inverseImage isFreeGrp.ι) ∧ StrictlyGenerating.{0} isFreeGrp ∧
      ¬ StrictlyGenerating.{0} isInt := by
  refine ⟨fun G => ?_, fun G => ⟨_, _, isFreeGrp_presentation G⟩, not_strictlyGenerating_isInt⟩
  obtain ⟨X, ⟨p⟩⟩ := isFreeGrp_colimit G.obj G.property
  have hZ (x) : isFreeGrp (p.diag.obj x) := by
    obtain ⟨e⟩ := p.prop_diag_obj x
    exact ⟨Unit, ⟨FreeGroup.mulEquivIntOfUnique.trans e⟩⟩
  let F : Discrete X ⥤ isFreeGrp.FullSubcategory := isFreeGrp.lift p.diag hZ
  exact ⟨Discrete X, inferInstance, ⟨{
    diag := F
    ι := { app := fun x => ObjectProperty.homMk (p.ι.app x)
           naturality := fun x y f => ObjectProperty.hom_ext _ (p.ι.naturality f) }
    isColimit := isColimitOfReflects isFreeGrp.ι p.isColimit
    prop_diag_obj := p.prop_diag_obj }⟩⟩

end

end Buffalo.Topos.Envelope
