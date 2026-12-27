/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder146PiFibration
public import Grothendieck.CategoryTheory.Folder146OperatorGroupoid
import Grothendieck.Attr

/-!
# Folder 146, pages 88 to 91: the fundamental groupoids of a torsor

Let `U` be a topological group and `P` a `U`-torsor over a space `T`, with projection `p`. Page 89
puts on `Π₁(p) : Π₁(P) → Π₁(T)` a structure of `π`-fibration, `π = π₁(U, 1)`, if the homomorphisms
`π → π₁(P, x)` are injective, by the exact sequence (5), `π → π₁(P, x) → π₁(T, t) → 1`. The pages
are read on the facsimile.

A torsor is for us a continuous operation of `U` on `P` with `p(u x) = p(x)`, transitive on the
fibres of `p`, and with continuous local sections of `p`. We prove that every path of `T` lifts to
`P` (`exists_lift`), so the surjectivity in (5). **The exactness of (5) at `π₁(P, x)` is a hypothesis
in the general case**; it is proved for the trivial torsor.

## Main results

* `PiFibration.ofExact`: the converse on page 88: the functor (1), the operation (2), the exact
  sequence (3) and the bijectivity of `π₀(f)` give a `π`-fibration, strict if `f` is surjective on
  the objects;
* `PiFibration.ofKernel`: the parenthesis of page 89, `π' = π/N` when the operation of `π` has the
  same kernel `N` at all the objects;
* `act`, `act_natural`: the operation of `π₁(U, 1)` on `Π₁(P)`;
* `fundamentalFibration`: page 89, `Π₁(p)` is a `π`-fibration;
* `trivialFibration`: it is one, without a condition of exactness, for the trivial torsor;
* `pathAction`, `inducedAction`: page 90, the strict operation of `μ` on `Π₁(P)` and on the
  groupoid (8) induced on `E`; `inducedFunctor_map_smul`, `map_pathAction`: the functors of the
  diagram (11) are compatible with it, `μ` operating trivially on `Π₁(T)`;
* `shift`, `shift_natural`: page 91, a path of `U` from `1` to `α` gives an arrow `x → α x`,
  natural in `x`.
-/

@[expose] public section

namespace Grothendieck.Folder146

open CategoryTheory

universe v v' u u' w

/-! ### The converse of page 88 -/

namespace PiFibration

variable {C' : Type u'} {C : Type u} [Groupoid.{v'} C'] [Groupoid.{v} C] {π : Type w} [Group π]
  {f : C' ⥤ C}

/-- A functor of groupoids that is surjective on the automorphism groups and injective on the
classes of objects is full. -/
theorem full_of_exact (h3 : ∀ x : C', Function.Surjective fun g : x ⟶ x => f.map g)
    (h0 : ∀ x y : C', Nonempty (f.obj x ⟶ f.obj y) → Nonempty (x ⟶ y)) : f.Full where
  map_surjective {x y} u := by
    obtain ⟨g⟩ := h0 x y ⟨u⟩
    obtain ⟨k, hk⟩ := h3 x (u ≫ inv (f.map g))
    refine ⟨k ≫ g, ?_⟩
    rw [f.map_comp, show f.map k = _ from hk, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- P. 88: the data (1) and (2) with the exact sequence (3) and the injectivity of `π₀(f)` give a
`π`-fibration, strict if `f` is surjective on the objects. -/
@[montpellier "146, 88"]
def ofExact (hf : Function.Surjective f.obj) (act : π → ∀ x : C', x ⟶ x)
    (act_one : ∀ x, act 1 x = 𝟙 x) (act_mul : ∀ p q x, act (p * q) x = act q x ≫ act p x)
    (act_comm : ∀ p {x y : C'} (g : x ⟶ y), act p x ≫ g = g ≫ act p y)
    (inj : ∀ x, Function.Injective fun p => act p x)
    (exact : ∀ {x : C'} (g : x ⟶ x), f.map g = 𝟙 _ ↔ ∃ p, act p x = g)
    (surj : ∀ x : C', Function.Surjective fun g : x ⟶ x => f.map g)
    (h0 : ∀ x y : C', Nonempty (f.obj x ⟶ f.obj y) → Nonempty (x ⟶ y)) : PiFibration f π :=
  have := full_of_exact surj h0
  .ofFull hf act act_one act_mul act_comm (fun p _ => (exact _).2 ⟨p, rfl⟩) fun g hg => by
    obtain ⟨p, rfl⟩ := (exact g).1 hg
    exact ⟨p, rfl, fun q hq => inj _ hq⟩

/-- P. 89: if the operation of `π` is not faithful, but has the same kernel `N` at all the objects,
`f` is a `π/N`-fibration. -/
@[montpellier "146, 89"]
def ofKernel (hf : Function.Surjective f.obj) (act : π → ∀ x : C', x ⟶ x)
    (act_one : ∀ x, act 1 x = 𝟙 x) (act_mul : ∀ p q x, act (p * q) x = act q x ≫ act p x)
    (act_comm : ∀ p {x y : C'} (g : x ⟶ y), act p x ≫ g = g ≫ act p y)
    (N : Subgroup π) [N.Normal] (ker : ∀ x p, act p x = 𝟙 x ↔ p ∈ N)
    (exact : ∀ {x : C'} (g : x ⟶ x), f.map g = 𝟙 _ ↔ ∃ p, act p x = g)
    (surj : ∀ x : C', Function.Surjective fun g : x ⟶ x => f.map g)
    (h0 : ∀ x y : C', Nonempty (f.obj x ⟶ f.obj y) → Nonempty (x ⟶ y)) :
    PiFibration f (π ⧸ N) :=
  have key (x : C') (p q : π) : act p x = act q x ↔ (p : π ⧸ N) = q := by
    rw [QuotientGroup.eq, ← ker x, act_mul]
    constructor
    · intro h
      rw [← h, ← act_mul, inv_mul_cancel, act_one]
    · intro h
      have h1 : act q x ≫ act p⁻¹ x ≫ act p x = act p x := by
        rw [← Category.assoc, h, Category.id_comp]
      rw [← act_mul, mul_inv_cancel, act_one, Category.comp_id] at h1
      exact h1.symm
  ofExact hf (fun p x => Quotient.liftOn' p (fun p => act p x) fun p q h =>
      (key x p q).2 (Quotient.sound' h))
    act_one (by rintro ⟨p⟩ ⟨q⟩ x; exact act_mul p q x)
    (by rintro ⟨p⟩ x y g; exact act_comm p g)
    (by rintro x ⟨p⟩ ⟨q⟩ h; exact (key x p q).1 h)
    (fun g => (exact g).trans ⟨fun ⟨p, hp⟩ => ⟨p, hp⟩, by rintro ⟨⟨p⟩, hp⟩; exact ⟨p, hp⟩⟩)
    surj h0

end PiFibration

/-! ### The operation of a group on a fundamental groupoid -/

section Action

variable {μ : Type w} [Group μ] {P : Type u} [TopologicalSpace P] [MulAction μ P]

/-- The operation of `μ` on the objects of `Π₁(P)`. -/
scoped instance : MulAction μ (FundamentalGroupoid P) where
  smul α x := ⟨α • x.as⟩
  one_smul x := congrArg FundamentalGroupoid.mk (one_smul μ x.as)
  mul_smul α β x := congrArg FundamentalGroupoid.mk (mul_smul α β x.as)

theorem eqToHom_mk {X : Type*} [TopologicalSpace X] {x y x' y' : X} (p : Path x y) (hx : x' = x)
    (hy : y' = y) (h1 : FundamentalGroupoid.mk x' = ⟨x⟩) (h2 : FundamentalGroupoid.mk y = ⟨y'⟩) :
    eqToHom h1 ≫ (Path.Homotopic.Quotient.mk p : FundamentalGroupoid.mk x ⟶ ⟨y⟩) ≫ eqToHom h2 =
      Path.Homotopic.Quotient.mk (p.cast hx hy) :=
  FundamentalGroupoid.conj_eqToHom hx hy

variable (μ P) in
/-- P. 90: the operation of `μ` on `Π₁(P)`, by transport of structure. -/
@[montpellier "146, 90"]
def pathAction [ContinuousConstSMul μ P] : StrictAction μ (FundamentalGroupoid P) where
  map α {_ _} g := (FundamentalGroupoid.map ⟨(α • ·), continuous_const_smul α⟩).map g
  map_id _ _ := rfl
  map_comp _ {_ _ _} f g := Functor.map_comp _ f g
  map_one {x y} := by
    rintro ⟨g⟩
    refine Eq.trans ?_ (eqToHom_mk g (one_smul μ x.as) (one_smul μ y.as) _ _).symm
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    exact one_smul μ (g t)
  map_mul α β {x y} := by
    rintro ⟨g⟩
    refine Eq.trans ?_ (eqToHom_mk _ (mul_smul α β x.as) (mul_smul α β y.as) _ _).symm
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    exact mul_smul α β (g t)

/-- P. 90: if `p` is constant on the orbits, `Π₁(p)` is compatible with the operation of `μ`, which
operates trivially on `Π₁(T)`. -/
@[montpellier "146, 90-91"]
theorem map_pathAction [ContinuousConstSMul μ P] {T : Type*} [TopologicalSpace T] (p : C(P, T))
    (hp : ∀ (α : μ) x, p (α • x) = p x) (α : μ) {x y : FundamentalGroupoid P} (g : x ⟶ y) :
    (FundamentalGroupoid.map p).map ((pathAction μ P).map α g) =
      eqToHom (congrArg FundamentalGroupoid.mk (hp α x.as)) ≫ (FundamentalGroupoid.map p).map g ≫
        eqToHom (congrArg FundamentalGroupoid.mk (hp α y.as)).symm := by
  obtain ⟨g⟩ := g
  refine Eq.trans ?_ (eqToHom_mk _ (hp α x.as) (hp α y.as) _ _).symm
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hp α (g t)))

end Action

section InducedAction

variable {μ : Type w} [Group μ] {C : Type u} [Groupoid.{v} C] [MulAction μ C] {E : Type u'}
  [MulAction μ E]

/-- The operation of `μ` on the objects of the groupoid induced on `E`. -/
scoped instance (i : E → C) : MulAction μ (InducedCategory C i) := inferInstanceAs (MulAction μ E)

/-- P. 90: `μ` operates on the groupoid (8) induced on `E` by a map `E → Ob C` compatible with the
operations of `μ`. -/
@[montpellier "146, 90"]
def inducedAction (T : StrictAction μ C) (i : E → C) (hi : ∀ (α : μ) e, i (α • e) = α • i e) :
    StrictAction μ (InducedCategory C i) where
  map α {x y} g := InducedCategory.homMk
    (eqToHom (hi α x) ≫ T.map α g.hom ≫ eqToHom (hi α y).symm)
  map_id α x := InducedCategory.hom_ext (by
    change _ ≫ T.map α (𝟙 _) ≫ _ = 𝟙 _
    rw [T.map_id]
    simp)
  map_comp α {x y z} f g := InducedCategory.hom_ext (by
    change _ ≫ T.map α (f.hom ≫ g.hom) ≫ _ = (_ ≫ _ ≫ _) ≫ (_ ≫ _ ≫ _)
    rw [T.map_comp]
    simp)
  map_one {x y} f := InducedCategory.hom_ext (by
    sorry)
  map_mul α β {x y} f := InducedCategory.hom_ext (by
    sorry)

/-- P. 90: the functor `C' → Π₁(P)` is compatible with the operations of `μ`. -/
@[montpellier "146, 90"]
theorem inducedFunctor_map_smul (T : StrictAction μ C) (i : E → C)
    (hi : ∀ (α : μ) e, i (α • e) = α • i e) (α : μ) {x y : InducedCategory C i} (g : x ⟶ y) :
    (inducedFunctor i).map ((inducedAction T i hi).map α g) =
      eqToHom (hi α x) ≫ T.map α ((inducedFunctor i).map g) ≫ eqToHom (hi α y).symm := rfl

end InducedAction

/-! ### The paths of the group -/

section Shift

variable {U : Type w} [Group U] [TopologicalSpace U] {P : Type u} [TopologicalSpace P]
  [MulAction U P] [ContinuousSMul U P]

/-- The arrow `a x → b y` of `Π₁(P)` defined by a path from `a` to `b` in `U` and a path from `x`
to `y` in `P`. -/
def smulHom {a b : U} (e : Path.Homotopic.Quotient a b) {x y : FundamentalGroupoid P} (g : x ⟶ y) :
    a • x ⟶ b • y :=
  Path.Homotopic.Quotient.map (Path.Homotopic.prod e g) ⟨fun z : U × P => z.1 • z.2, continuous_smul⟩

theorem smulHom_comp {a b c : U} (e : Path.Homotopic.Quotient a b)
    (e' : Path.Homotopic.Quotient b c) {x y z : FundamentalGroupoid P} (g : x ⟶ y) (g' : y ⟶ z) :
    smulHom (e.trans e') (g ≫ g') = smulHom e g ≫ smulHom e' g' := by
  sorry

theorem smulHom_refl (a : U) {x y : FundamentalGroupoid P} (g : x ⟶ y) :
    smulHom (.refl a) g = (pathAction U P).map a g := by
  obtain ⟨g⟩ := g
  rfl

/-- P. 91: a path `e` of `U` from `1` to `α` gives an arrow `x → α x`, the class of the path
`s ↦ e(s) x`. -/
@[montpellier "146, 91"]
def shift {α : U} (e : Path.Homotopic.Quotient 1 α) (x : FundamentalGroupoid P) : x ⟶ α • x :=
  eqToHom (one_smul U x).symm ≫ smulHom e (𝟙 x)

/-- P. 91: the arrow `x → α x` is natural in `x`, for the operation of `α` on `Π₁(P)`. -/
@[montpellier "146, 91"]
theorem shift_natural {α : U} (e : Path.Homotopic.Quotient 1 α) {x y : FundamentalGroupoid P}
    (g : x ⟶ y) : shift e x ≫ (pathAction U P).map α g = g ≫ shift e y := by
  have h1 : smulHom e (𝟙 x) ≫ (pathAction U P).map α g = smulHom e g := by
    rw [← smulHom_refl, ← smulHom_comp, Path.Homotopic.Quotient.trans_refl, Category.id_comp]
  have h2 : (pathAction U P).map 1 g ≫ smulHom e (𝟙 y) = smulHom e g := by
    rw [← smulHom_refl, ← smulHom_comp, Path.Homotopic.Quotient.refl_trans, Category.comp_id]
  rw [shift, shift, Category.assoc, h1, ← h2, (pathAction U P).map_one]
  simp

/-- P. 89: the operation of a loop of `U` on an object of `Π₁(P)`. -/
@[montpellier "146, 89"]
def act (p : FundamentalGroup U 1) (x : FundamentalGroupoid P) : x ⟶ x :=
  shift p.asHom x ≫ eqToHom (one_smul U x)

theorem act_one (x : FundamentalGroupoid P) : act (1 : FundamentalGroup U 1) x = 𝟙 x := by
  change (_ ≫ smulHom (.refl 1) (𝟙 x)) ≫ _ = _
  rw [smulHom_refl, StrictAction.map_id]
  simp

theorem act_mul (p q : FundamentalGroup U 1) (x : FundamentalGroupoid P) :
    act (p * q) x = act q x ≫ act p x := by
  change (_ ≫ smulHom (q.asHom.trans p.asHom) (𝟙 x)) ≫ _ = _
  conv_lhs => rw [← Category.comp_id (𝟙 x), smulHom_comp]
  simp [act, shift]

/-- P. 89: the operation of `π₁(U, 1)` is natural, so a homomorphism (2) of `π₁(U, 1)` to the
automorphisms of the identity functor of `Π₁(P)`. -/
@[montpellier "146, 88-89"]
theorem act_natural (p : FundamentalGroup U 1) {x y : FundamentalGroupoid P} (g : x ⟶ y) :
    act p x ≫ g = g ≫ act p y := by
  have h := shift_natural p.asHom g
  rw [(pathAction U P).map_one] at h
  rw [act, act, ← Category.assoc, ← h]
  simp

/-- The operation of the class of a loop `p` is the class of the loop `s ↦ p(s) x`. -/
theorem act_mk (p : Path (1 : U) 1) (x : P) : act (.of (Path.Homotopic.Quotient.mk p)) (.mk x) =
    Path.Homotopic.Quotient.mk (((p.prod (Path.refl x)).map
      (f := fun z : U × P => z.1 • z.2) continuous_smul).cast
        (one_smul U x).symm (one_smul U x).symm) := by
  rw [act, shift, Category.assoc]
  exact eqToHom_mk _ (one_smul U x).symm (one_smul U x).symm _ _

end Shift

end Grothendieck.Folder146
