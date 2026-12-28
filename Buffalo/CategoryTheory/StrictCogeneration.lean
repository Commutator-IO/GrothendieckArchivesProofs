/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.SetNotAlgebraic
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Grothendieck.Attr

/-!
# Families of vector spaces, and strict cogeneration

A family of objects of a category with small limits is strictly cogenerating if every object is the
limit of a small diagram of objects of the family (`IsStrictlyCogenerating`). We consider the
opposites of the categories of the families of vector spaces, over the field with two elements,
indexed by `0, …, n`, and the transition functors which repeat the last space (`stages`). They
commute with small limits and carry the constant line to the constant line.

* `isStrictlyCogenerating_const`: at each stage the constant line is strictly cogenerating.
* `exists_isBicolimitD`: the 2-colimit of the stages exists in the 2-category of the categories
  with small limits.

`Buffalo.CategoryTheory.StrictCogenerationColimit` shows that the constant line is not strictly
cogenerating in the 2-colimit.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 0:06:26 and 0:07:31
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe v u

open CategoryTheory Limits Opposite Functor

namespace Buffalo.RelativeLimits

noncomputable section

/-- The family `i` is strictly cogenerating in `R`: every object is the limit of a small diagram of
objects of the family, up to isomorphism (4gynb9uTEE4-386, for limits). -/
def IsStrictlyCogenerating {R : Type u} [Category.{v} R] {I : Type v} (i : I → R) : Prop :=
  ∀ X : R, ∃ (K : Type v) (_ : SmallCategory K) (F : K ⥤ R) (c : Cone F),
    (∀ k, ∃ x, Nonempty (F.obj k ≅ i x)) ∧ Nonempty (IsLimit c) ∧ Nonempty (c.pt ≅ X)

namespace Chain

/-! ## The chain -/

/-- The vector spaces over the field with two elements. -/
abbrev Vect : Type 1 := ModuleCat.{0} (ZMod 2)

/-- The one-dimensional space. -/
abbrev line : Vect := ModuleCat.of (ZMod 2) (ZMod 2)

/-- The integers at most `n`; `n` stands for all the integers from `n` on, and for infinity. -/
def Pt (n : ℕ) : Type := {x : ℕ // x ≤ n}

/-- The families of vector spaces indexed by a set. -/
abbrev Fam (S : Type) : Type 1 := Discrete S ⥤ Vect

/-- A map, as a functor between discrete categories; `discMap (g ∘ f)` is by definition the
composite of `discMap f` and `discMap g`. -/
@[simps]
def discMap {S S' : Type} (f : S' → S) : Discrete S' ⥤ Discrete S where
  obj x := ⟨f x.as⟩
  map h := ⟨congrArg f h.eq⟩

/-- The change of indices. -/
abbrev pull {S S' : Type} (f : S' → S) : Fam S ⥤ Fam S' :=
  (whiskeringLeft _ _ Vect).obj (discMap f)

/-- The transition maps. -/
def restr {m n : ℕ} (x : Pt n) : Pt m := ⟨min x.val m, min_le_right _ _⟩

theorem restr_self (n : ℕ) : (restr : Pt n → Pt n) = id :=
  funext fun x => Subtype.ext (min_eq_left x.property)

theorem restr_restr {l m n : ℕ} (h : l ≤ m) :
    (restr : Pt n → Pt l) = restr ∘ (restr : Pt n → Pt m) :=
  funext fun x => Subtype.ext (by simp [restr, min_assoc, min_eq_right h])

/-- The stage `n` is the opposite of the category of the families of vector spaces indexed by
`0, …, n`; the transition functors repeat the last space. -/
def stages : ℕ ⥤ Cat.{0, 1} where
  obj n := Cat.of (Fam (Pt n))ᵒᵖ
  map _ := (pull restr).op.toCatHom
  map_id n := by
    rw [restr_self]
    rfl
  map_comp f g := by
    rw [restr_restr (leOfHom f)]
    rfl

theorem stages_isDFunctor {m n : ℕ} (f : m ⟶ n) :
    IsDFunctor ShapeClass.limits.{0} (stages.map f).toFunctor := by
  change IsDFunctor ShapeClass.limits.{0} (pull (restr : Pt n → Pt m)).op
  have : PreservesColimitsOfSize.{0, 0} (pull (restr : Pt n → Pt m)) := inferInstance
  exact (isDFunctor_limits_iff _).2 (preservesLimitsOfSize_op _)

/-- The object at the stage `n` given by a vector space. -/
abbrev const (n : ℕ) (V : Vect) : stages.obj n := op ((Functor.const _).obj V)

theorem stages_map_const {m n : ℕ} (f : m ⟶ n) (V : Vect) :
    (stages.map f).toFunctor.obj (const m V) = const n V := rfl

/-! ## Presentability -/

/-- The map from the line given by a vector. -/
abbrev vec {V : Vect} (x : V) : line ⟶ V := ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) V x)

theorem vec_one {V : Vect} (x : V) : vec x (1 : ZMod 2) = x := by simp [vec]

theorem line_hom_ext {V : Vect} {f g : line ⟶ V} (h : f (1 : ZMod 2) = g (1 : ZMod 2)) :
    f = g := by
  ext
  exact h

theorem vec_comp {V W : Vect} (x : V) (f : V ⟶ W) : vec x ≫ f = vec (f x) :=
  line_hom_ext (by simp [vec])

instance : IsCardinalPresentable line Cardinal.aleph0.{0} := by
  let e : coyoneda.obj (op line) ≅ forget Vect := NatIso.ofComponents (fun V => Equiv.toIso
    { toFun (f : line ⟶ V) := f (1 : ZMod 2)
      invFun x := vec x
      left_inv _ := line_hom_ext (vec_one _)
      right_inv x := vec_one x }) (fun f => by ext; rfl)
  have : (forget Vect).IsCardinalAccessible Cardinal.aleph0.{0} :=
    ⟨fun J _ hJ => by
      have := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{0}
      infer_instance⟩
  exact Functor.isCardinalAccessible_of_natIso e.symm _

/-- The families of vector spaces are a locally presentable category. -/
instance (S : Type) : IsLocallyPresentable.{0} (Fam S) := by
  refine ⟨Cardinal.aleph0.{0}, inferInstance,
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2
      ⟨.ofObj fun s : S => (evaluationLeftAdjoint Vect (⟨s⟩ : Discrete S)).obj line,
        inferInstance, ObjectProperty.isStrongGenerator_iff.2 ⟨?_, ?_⟩, ?_⟩⟩
  · intro A B f g h
    ext ⟨s⟩ x
    let u := ((evaluationAdjunctionRight Vect (⟨s⟩ : Discrete S)).homEquiv line A).symm (vec x)
    have h₁ := congrArg ((evaluationAdjunctionRight Vect (⟨s⟩ : Discrete S)).homEquiv line B)
      (h _ (ObjectProperty.ofObj_apply _ s) u)
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply] at h₁
    have h₂ := congrArg (fun m => m (1 : ZMod 2)) h₁
    simpa using h₂
  · intro A B i _ h
    have hi := (NatTrans.mono_iff_mono_app i).1 inferInstance
    have (x : Discrete S) : IsIso (i.app x) := by
      obtain ⟨s⟩ := x
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨(ModuleCat.mono_iff_injective _).1 (hi ⟨s⟩), fun y => ?_⟩
      obtain ⟨u, hu⟩ := h _ (ObjectProperty.ofObj_apply _ s)
        (((evaluationAdjunctionRight Vect (⟨s⟩ : Discrete S)).homEquiv line B).symm (vec y))
      have h₁ := congrArg ((evaluationAdjunctionRight Vect (⟨s⟩ : Discrete S)).homEquiv line B) hu
      dsimp only at h₁
      rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply] at h₁
      exact ⟨_, (congrArg (fun m => m (1 : ZMod 2)) h₁).trans (vec_one y)⟩
    exact NatIso.isIso_of_isIso_app i
  · rintro _ ⟨s⟩
    exact (evaluationAdjunctionRight Vect (⟨s⟩ : Discrete S)).isCardinalPresentable_leftAdjoint_obj
      Cardinal.aleph0.{0} line

instance (n : ℕ) : IsLocallyPresentable.{0} (stages.obj n)ᵒᵖ :=
  isLocallyPresentable_op_of_equiv CategoryTheory.Equivalence.refl

/-- The 2-colimit of the chain exists. -/
theorem exists_isBicolimitD : ∃ (R : Type 1) (_ : Category.{0} R) (G : Grothendieck stages ⥤ R),
    IsBicolimitD ShapeClass.limits.{0} stages R G := by
  have {i j : ℕ} (f : i ⟶ j) : (stages.map f).toFunctor.op.IsLeftAdjoint :=
    ((isDFunctor_op_iff _).1 (stages_isDFunctor f)).isLeftAdjoint
  exact ⟨_, _, _, opposite_isBicolimitD stages⟩

/-! ## Strict cogeneration at each stage -/

section Stage

open Classical in
/-- The map from the constant line to `A` given by a vector of `A s`, and `0` at the other
indices. -/
def single {S : Type} {A : Fam S} (s : S) (a : A.obj ⟨s⟩) :
    (Functor.const (Discrete S)).obj line ⟶ A where
  app x := vec (Function.update (β := fun x : S => A.obj ⟨x⟩) (fun _ => 0) s a x.as)
  naturality := by
    rintro ⟨x⟩ ⟨y⟩ ⟨h⟩
    obtain rfl : x = y := h
    exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (A.map_id _).symm))

theorem single_self {S : Type} {A : Fam S} (s : S) (a : A.obj ⟨s⟩) :
    (single s a).app ⟨s⟩ (1 : ZMod 2) = a := by
  simp [single]

theorem single_of_ne {S : Type} {A : Fam S} {s x : S} (a : A.obj ⟨s⟩) (h : x ≠ s) :
    (single s a).app ⟨x⟩ = 0 := by
  refine line_hom_ext ?_
  simp [single, h]

theorem const_hom_ext {S : Type} {A : Fam S} {f g : (Functor.const (Discrete S)).obj line ⟶ A}
    (h : ∀ x, f.app ⟨x⟩ (1 : ZMod 2) = g.app ⟨x⟩ (1 : ZMod 2)) : f = g := by
  ext ⟨x⟩ : 2
  exact line_hom_ext (h x)

/-- The projection of the constant line to the index `s`. -/
abbrev proj {S : Type} (s : S) :
    (Functor.const (Discrete S)).obj line ⟶ (Functor.const (Discrete S)).obj line :=
  single s (1 : ZMod 2)

theorem proj_single {S : Type} {A : Fam S} (s : S) (a : A.obj ⟨s⟩) :
    proj s ≫ single s a = single s a := by
  refine const_hom_ext fun x => ?_
  by_cases h : x = s
  · subst h
    exact congrArg ((single x a).app ⟨x⟩) (single_self (A := (Functor.const _).obj line) x _)
  · simp [single_of_ne _ h]

variable {S : Type} (A : Fam S)

/-- The vectors of chosen bases of the spaces `A s`. -/
abbrev Gen : Type := Σ s : S, Module.Basis.ofVectorSpaceIndex (ZMod 2) (A.obj ⟨s⟩)

/-- The diagram: one constant line for each basis vector, with its projection. -/
abbrev genIndex : MulticospanIndex (MulticospanShape.mk (L := Gen A) (R := Gen A) id id)
    (Fam S)ᵒᵖ where
  left _ := op ((Functor.const _).obj line)
  right _ := op ((Functor.const _).obj line)
  fst _ := 𝟙 _
  snd l := (proj l.1).op

/-- The cone given by the basis vectors. -/
def genFork : Multifork (genIndex A) :=
  Multifork.ofι _ (op A) (fun l => (single l.1 l.2.val).op) fun l =>
    (Category.comp_id _).trans (Quiver.Hom.unop_inj (proj_single l.1 l.2.val).symm)

/-- `A` is the limit of this diagram in the opposite category. -/
def genForkIsLimit : IsLimit (genFork A) := by
  refine Multifork.IsLimit.mk _ (fun E => (Discrete.natTrans fun ⟨x⟩ => ModuleCat.ofHom
    ((Module.Basis.ofVectorSpace (ZMod 2) (A.obj ⟨x⟩)).constr (ZMod 2)
      fun b => (E.ι ⟨x, b⟩).unop.app ⟨x⟩ (1 : ZMod 2))).op) (fun E l => ?_) (fun E m hm => ?_)
  · obtain ⟨s, b⟩ := l
    refine Quiver.Hom.unop_inj (const_hom_ext fun x => ?_)
    have hc := congrArg Quiver.Hom.unop (E.condition ⟨s, b⟩)
    have hc : (E.ι ⟨s, b⟩).unop = proj s ≫ (E.ι ⟨s, b⟩).unop :=
      (Category.id_comp _).symm.trans hc
    by_cases h : x = s
    · subst h
      let B := Module.Basis.ofVectorSpace (ZMod 2) (A.obj ⟨x⟩)
      let φ := B.constr (ZMod 2) fun b => (E.ι ⟨x, b⟩).unop.app ⟨x⟩ (1 : ZMod 2)
      refine (congrArg φ (single_self x b.val)).trans ?_
      refine (congrArg φ (Module.Basis.ofVectorSpace_apply_self _ _ b).symm).trans ?_
      exact B.constr_basis (ZMod 2) _ b
    · have h₁ : (E.ι ⟨s, b⟩).unop.app ⟨x⟩ (1 : ZMod 2) = 0 := by
        rw [hc, NatTrans.comp_app, single_of_ne _ h]
        simp
      refine Eq.trans ?_ h₁.symm
      change (Module.Basis.ofVectorSpace (ZMod 2) (A.obj ⟨x⟩)).constr (ZMod 2) (fun b =>
        (E.ι ⟨x, b⟩).unop.app ⟨x⟩ (1 : ZMod 2)) ((single s b.val).app ⟨x⟩ (1 : ZMod 2)) = 0
      rw [single_of_ne _ h]
      exact map_zero _
  · refine Quiver.Hom.unop_inj ?_
    ext ⟨x⟩ : 2
    refine ModuleCat.hom_ext ((Module.Basis.ofVectorSpace (ZMod 2) (A.obj ⟨x⟩)).ext fun b => ?_)
    refine Eq.trans ?_ (Module.Basis.constr_basis _ _ _ _).symm
    rw [← hm ⟨x, b⟩]
    change _ = m.unop.app ⟨x⟩ ((single x b.val).app ⟨x⟩ (1 : ZMod 2))
    rw [single_self, Module.Basis.ofVectorSpace_apply_self]
    rfl

/-- In the opposite of the category of the families of vector spaces, every object is the limit of a
small diagram of copies of the constant line. -/
theorem isStrictlyCogenerating_const :
    IsStrictlyCogenerating (fun _ : PUnit.{1} => op ((Functor.const (Discrete S)).obj line)) :=
  fun ⟨A⟩ => ⟨_, inferInstance, (genIndex A).multicospan, genFork A, fun k => ⟨⟨⟩, by
    rcases k with _ | _ <;> exact ⟨Iso.refl _⟩⟩, ⟨genForkIsLimit A⟩, ⟨Iso.refl _⟩⟩

end Stage

end Chain

end

end Buffalo.RelativeLimits
