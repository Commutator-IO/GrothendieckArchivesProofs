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

A torsor is for us a free operation of `U` on `P`, continuous, with the fibres of `p` as orbits,
with a continuous local section of `p` at every point of `T`, and such that the element of `U` that
sends `x` to `y` in the same fibre depends continuously on `(x, y)`. We prove that the paths and the
homotopies of `T` lift to `P`, so the exactness of (5) (`IsTorsor.full`, `IsTorsor.exact`), which
the page takes as known. The injectivity of `π → π₁(P, x)` is a hypothesis, as on the page;
it holds for the trivial torsor. The page allows in general a kernel, independent of `x`:
`PiFibration.ofKernel`.

## Main results

* `PiFibration.ofExact`: the converse on page 88: the functor (1), the operation (2), the exact
  sequence (3) and the bijectivity of `π₀(f)` give a `π`-fibration, strict if `f` is surjective on
  the objects;
* `PiFibration.ofKernel`: the parenthesis of page 89, `π' = π/N` when the operation of `π` has the
  same kernel `N` at all the objects;
* `act`, `act_natural`: the operation of `π₁(U, 1)` on `Π₁(P)`;
* `IsTorsor.exists_lift`, `IsTorsor.exists_lift_homotopy`, `IsTorsor.full`, `IsTorsor.exact`: the
  exact sequence (5);
* `fundamentalFibration`: page 89, `Π₁(p)` is a `π`-fibration if `π → π₁(P, x)` is injective;
* `trivialFibration`: it is one, without a condition, for the trivial torsor;
* `pathAction`, `inducedAction`: page 90, the strict operation of `μ` on `Π₁(P)` and on the
  groupoid (8) induced on `E`; `inducedFunctor_map_smul`, `map_pathAction`: the functors of the
  diagram (11) are compatible with it, `μ` operating trivially on `Π₁(T)`;
* `shift`, `shift_natural`: page 91, a path of `U` from `1` to `α` gives an arrow `x → α x`,
  natural in `x`.
-/

@[expose] public section

noncomputable section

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

omit [Group μ] [MulAction μ C] [MulAction μ E] in
theorem hom_eqToHom {i : E → C} {x y : InducedCategory C i} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg i h) := by
  subst h
  rfl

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
    change eqToHom _ ≫ T.map 1 f.hom ≫ eqToHom _ = _ ≫ f.hom ≫ _
    rw [T.map_one, hom_eqToHom, hom_eqToHom]
    simp)
  map_mul α β {x y} f := InducedCategory.hom_ext (by
    change eqToHom _ ≫ T.map (α * β) f.hom ≫ eqToHom _ =
      _ ≫ (eqToHom _ ≫ T.map α (eqToHom _ ≫ T.map β f.hom ≫ eqToHom _) ≫ eqToHom _) ≫ _
    rw [T.map_mul, T.map_comp, T.map_comp, T.map_eqToHom, T.map_eqToHom, hom_eqToHom, hom_eqToHom]
    simp)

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
  Path.Homotopic.Quotient.map (Path.Homotopic.prod e g)
    ⟨fun z : U × P => z.1 • z.2, continuous_smul⟩

theorem smulHom_comp {a b c : U} (e : Path.Homotopic.Quotient a b)
    (e' : Path.Homotopic.Quotient b c) {x y z : FundamentalGroupoid P} (g : x ⟶ y) (g' : y ⟶ z) :
    smulHom (e.trans e') (g ≫ g') = smulHom e g ≫ smulHom e' g' := by
  refine Eq.trans ?_ ((FundamentalGroupoid.map
    ⟨fun z : U × P => z.1 • z.2, continuous_smul⟩).map_comp (X := ⟨(a, x.as)⟩) (Y := ⟨(b, y.as)⟩)
      (Z := ⟨(c, z.as)⟩) (Path.Homotopic.prod e g) (Path.Homotopic.prod e' g'))
  exact congrArg (fun q => Path.Homotopic.Quotient.map q _)
    (Path.Homotopic.comp_prod_eq_prod_comp e g e' g').symm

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

/-- The projection of the arrow `shift e x`, if `p` is constant on the orbits. -/
theorem map_shift {T : Type*} [TopologicalSpace T] (p : C(P, T)) (hp : ∀ (u : U) x, p (u • x) = p x)
    {α : U} (e : Path.Homotopic.Quotient 1 α) (x : FundamentalGroupoid P) :
    (FundamentalGroupoid.map p).map (shift e x) =
      eqToHom (congrArg FundamentalGroupoid.mk (hp α x.as)).symm := by
  obtain ⟨e⟩ := e
  have h1 : (FundamentalGroupoid.map p).map (smulHom (.mk e) (𝟙 x)) =
      eqToHom (congrArg FundamentalGroupoid.mk ((hp 1 x.as).trans (hp α x.as).symm)) := by
    rw [FundamentalGroupoid.eqToHom_eq ((hp 1 x.as).trans (hp α x.as).symm)]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    exact (hp (e t) x.as).trans (hp α x.as).symm
  change (FundamentalGroupoid.map p).map (_ ≫ smulHom (.mk e) (𝟙 x)) = _
  rw [Functor.map_comp, h1, eqToHom_map]
  exact eqToHom_trans _ _

theorem map_act {T : Type*} [TopologicalSpace T] (p : C(P, T)) (hp : ∀ (u : U) x, p (u • x) = p x)
    (q : FundamentalGroup U 1) (x : FundamentalGroupoid P) :
    (FundamentalGroupoid.map p).map (act q x) = 𝟙 _ := by
  rw [act, Functor.map_comp, map_shift p hp, eqToHom_map]
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

end Shift

/-- For the trivial torsor, the operation of `π₁(U, 1)` is faithful: the hypothesis is that `P` has
a continuous map to `U` compatible with the operations. -/
theorem act_injective_of_trivial {U : Type w} [Group U] [TopologicalSpace U]
    [ContinuousMul U] {P : Type u} [TopologicalSpace P] [MulAction U P] [ContinuousSMul U P]
    (r : C(P, U)) (hr : ∀ (u : U) x, r (u • x) = u * r x) (x : FundamentalGroupoid P) :
    Function.Injective fun q : FundamentalGroup U 1 => act q x := by
  obtain ⟨x⟩ := x
  let ρ : C(P, U) := ⟨fun y => r y * (r x)⁻¹, r.continuous.mul continuous_const⟩
  have hρ (u : U) : ρ (u • x) = u := by
    change r (u • x) * (r x)⁻¹ = u
    rw [hr, mul_inv_cancel_right]
  have hx : (1 : U) = ρ x := by rw [← hρ 1, one_smul]
  have key (q : FundamentalGroup U 1) :
      (Path.Homotopic.Quotient.map (act q (.mk x) : Path.Homotopic.Quotient x x) ρ).cast hx hx =
        q.asHom := by
    obtain ⟨⟨q⟩⟩ := q
    change Path.Homotopic.Quotient.cast (.map (act (.of (.mk q)) (.mk x)) ρ) hx hx = .mk q
    rw [act_mk]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hρ (q t)))
  intro q q' h
  have h : act q (.mk x) = act q' (.mk x) := h
  exact End.ext ((key q).symm.trans (Eq.trans (by rw [h]) (key q')))

/-! ### Lifting of paths and homotopies -/

section Lift

open unitInterval

/-- The lifting of paths, for a map `p` with continuous local sections, such that two points of the
same fibre are exchanged by a continuous transformation of `P` above `T`. -/
theorem exists_lift_aux {P T : Type*} [TopologicalSpace P] [TopologicalSpace T] (p : P → T)
    (trans : ∀ x y, p x = p y → ∃ φ : P → P, Continuous φ ∧ (∀ z, p (φ z) = p z) ∧ φ x = y)
    (loc : ∀ t : T, ∃ V : Set T, IsOpen V ∧ t ∈ V ∧ ∃ s : T → P, ContinuousOn s V ∧
      ∀ z ∈ V, p (s z) = z)
    (γ : C(I, T)) (x : P) (hx : p x = γ 0) :
    ∃ γ' : C(I, P), γ' 0 = x ∧ ∀ t, p (γ' t) = γ t := by
  choose V hV hVt s hs hps using loc
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun a : T => γ ⁻¹' V a) (fun a => (hV a).preimage γ.continuous)
    (fun r _ => Set.mem_iUnion.2 ⟨γ r, hVt _⟩)
  have key (n : ℕ) : ∃ f : I → P, ContinuousOn f (Set.Icc 0 (t n)) ∧ f 0 = x ∧
      ∀ r ∈ Set.Icc 0 (t n), p (f r) = γ r := by
    induction n with
    | zero =>
      refine ⟨fun _ => x, continuousOn_const, rfl, fun r hr => ?_⟩
      rw [ht0] at hr
      rw [hx, le_antisymm hr.2 hr.1]
    | succ n ih =>
      obtain ⟨f, hf, hf0, hfp⟩ := ih
      obtain ⟨a, ha⟩ := ht n
      have hn : t n ∈ γ ⁻¹' V a := ha ⟨le_rfl, htm (Nat.le_succ n)⟩
      -- we move the local section so that it starts at the end of the lift already obtained
      obtain ⟨φ, hφ, hφp, hu⟩ := trans (s a (γ (t n))) (f (t n)) (by
        rw [hps a _ hn, hfp _ ⟨bot_le, le_rfl⟩])
      refine ⟨fun r => if r ≤ t n then f r else φ (s a (γ r)), ?_, ?_, fun r hr => ?_⟩
      · refine ContinuousOn.if ?_ ?_ ?_
        · rintro r ⟨-, hr⟩
          have hr : r = t n := by
            have := frontier_le_subset_eq continuous_id (continuous_const (y := t n)) hr
            exact this
          rw [hr, hu]
        · refine hf.mono fun r hr => ⟨hr.1.1, ?_⟩
          have := closure_le_eq continuous_id (continuous_const (y := t n)) ▸ hr.2
          exact this
        · refine hφ.comp_continuousOn
            ((hs a).comp γ.continuous.continuousOn fun r hr => ha ⟨?_, hr.1.2⟩)
          have h1 : closure {r | ¬ r ≤ t n} ⊆ {r | t n ≤ r} :=
            closure_minimal (fun r hr => (not_le.1 hr).le)
              (isClosed_le continuous_const continuous_id)
          exact h1 hr.2
      · change (if _ then _ else _) = _
        rw [ite_eq_left (show (0 : I) ≤ t n from bot_le), hf0]
      · change p (if _ then _ else _) = _
        split_ifs with h
        · exact hfp r ⟨hr.1, h⟩
        · rw [hφp, hps a _ (ha ⟨(not_le.1 h).le, hr.2⟩)]
  obtain ⟨f, hf, hf0, hfp⟩ := key N
  rw [hN N le_rfl] at hf hfp
  have h1 (r : I) : r ∈ Set.Icc (0 : I) 1 := ⟨r.property.1, r.property.2⟩
  exact ⟨⟨f, continuousOn_univ.1 (hf.mono fun r _ => h1 r)⟩, hf0, fun r => hfp r (h1 r)⟩

end Lift

/-! ### The torsors -/

section Torsor

open unitInterval

variable (U : Type w) [Group U] [TopologicalSpace U] {P : Type u} [TopologicalSpace P]
  [MulAction U P] {T : Type u'} [TopologicalSpace T] (p : C(P, T))

/-- P. 88, (4): `P` is a torsor over `T` under the group `U`: `U` operates freely on `P`, its orbits
are the fibres of `p`, the element of `U` that sends a point to another point of the same fibre
depends continuously on the two points, and `p` has continuous local sections. -/
@[montpellier "146, 88"]
structure IsTorsor : Prop where
  smul : ∀ (u : U) x, p (u • x) = p x
  free : ∀ (u : U) (x : P), u • x = x → u = 1
  translation : ∃ τ : P × P → U, ContinuousOn τ {z | p z.1 = p z.2} ∧
    ∀ z, p z.1 = p z.2 → τ z • z.1 = z.2
  section_ : ∀ t : T, ∃ V : Set T, IsOpen V ∧ t ∈ V ∧ ∃ s : T → P, ContinuousOn s V ∧
    ∀ z ∈ V, p (s z) = z

variable {U p}

theorem IsTorsor.surjective (hP : IsTorsor U p) : Function.Surjective p := fun t => by
  obtain ⟨V, -, ht, s, -, hs⟩ := hP.section_ t
  exact ⟨s t, hs t ht⟩

theorem IsTorsor.trans (hP : IsTorsor U p) (x y : P) (h : p x = p y) : ∃ u : U, u • x = y := by
  obtain ⟨τ, -, hτ⟩ := hP.translation
  exact ⟨_, hτ (x, y) h⟩

variable [ContinuousSMul U P] (hP : IsTorsor U p)
include hP

/-- P. 89: every path of `T` lifts to `P`, with a given origin. -/
@[montpellier "146, 89"]
theorem IsTorsor.exists_lift (γ : C(I, T)) (x : P) (hx : p x = γ 0) :
    ∃ γ' : C(I, P), γ' 0 = x ∧ ∀ t, p (γ' t) = γ t :=
  exists_lift_aux p (fun x y h => by
    obtain ⟨u, hu⟩ := hP.trans x y h
    exact ⟨(u • ·), continuous_const_smul u, hP.smul u, hu⟩) hP.section_ γ x hx

/-- The map `C(I, P) → C(I, T)` has continuous local sections. -/
theorem IsTorsor.exists_section (h : C(I, T)) : ∃ W : Set C(I, T), IsOpen W ∧ h ∈ W ∧
    ∃ S : C(I, T) → C(I, P), ContinuousOn S W ∧ ∀ z ∈ W, p.comp (S z) = z := by
  obtain ⟨τ, hτ, hτs⟩ := hP.translation
  choose V hV hVt s hs hps using hP.section_
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun a : T => h ⁻¹' V a) (fun a => (hV a).preimage h.continuous)
    (fun r _ => Set.mem_iUnion.2 ⟨h r, hVt _⟩)
  have ev : Continuous fun z : C(I, T) × I => z.1 z.2 := continuous_eval
  have key (n : ℕ) : ∃ W : Set C(I, T), IsOpen W ∧ h ∈ W ∧ ∃ f : C(I, T) × I → P,
      ContinuousOn f (W ×ˢ Set.Icc 0 (t n)) ∧
        ∀ z ∈ W ×ˢ Set.Icc 0 (t n), p (f z) = z.1 z.2 := by
    induction n with
    | zero =>
      refine ⟨{g | g 0 ∈ V (h 0)}, (hV _).preimage (continuous_eval_const 0), hVt _,
        fun z => s (h 0) (z.1 0), ?_, ?_⟩
      · exact (hs (h 0)).comp ((continuous_eval_const (0 : I)).comp continuous_fst).continuousOn
          fun z hz => hz.1
      · rintro ⟨g, r⟩ ⟨hg, hr⟩
        rw [ht0] at hr
        obtain rfl : r = 0 := le_antisymm hr.2 hr.1
        exact hps (h 0) _ hg
    | succ n ih =>
      obtain ⟨W, hW, hhW, f, hf, hfp⟩ := ih
      obtain ⟨a, ha⟩ := ht n
      let W' : Set C(I, T) := W ∩ {g | Set.MapsTo g (Set.Icc (t n) (t (n + 1))) (V a)}
      have hn : t n ∈ Set.Icc (t n) (t (n + 1)) := ⟨le_rfl, htm (Nat.le_succ n)⟩
      have hn' : t n ∈ Set.Icc 0 (t n) := ⟨bot_le, le_rfl⟩
      let g (z : C(I, T) × I) : P := τ (s a (z.1 (t n)), f (z.1, t n)) • s a (z.1 z.2)
      have hg : ContinuousOn g (W' ×ˢ Set.Icc (t n) (t (n + 1))) := by
        have e1 : ContinuousOn (fun z : C(I, T) × I => s a (z.1 (t n)))
            (W' ×ˢ Set.Icc (t n) (t (n + 1))) :=
          (hs a).comp ((continuous_eval_const (t n)).comp continuous_fst).continuousOn
            fun z hz => hz.1.2 hn
        have e2 : ContinuousOn (fun z : C(I, T) × I => f (z.1, t n))
            (W' ×ˢ Set.Icc (t n) (t (n + 1))) :=
          hf.comp (f := fun z : C(I, T) × I => (z.1, t n))
            (continuous_fst.prodMk continuous_const).continuousOn fun z hz =>
              Set.mk_mem_prod hz.1.1 hn'
        refine ContinuousOn.smul (hτ.comp (e1.prodMk e2) fun z hz => ?_)
          ((hs a).comp ev.continuousOn fun z hz => hz.1.2 hz.2)
        change p (s a (z.1 (t n))) = p (f (z.1, t n))
        rw [hps a _ (hz.1.2 hn), hfp (z.1, t n) ⟨hz.1.1, hn'⟩]
      refine ⟨W', hW.inter (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (hV a)), ⟨hhW, ha⟩,
        fun z => if z.2 ≤ t n then f z else g z, ?_, ?_⟩
      · refine ContinuousOn.if ?_ ?_ ?_
        · rintro ⟨k, r⟩ ⟨hz, hr⟩
          have hr : r = t n := by
            have := frontier_le_subset_eq (α := I) (β := C(I, T) × I) continuous_snd
              (continuous_const (y := t n)) hr
            exact this
          subst hr
          refine (hτs (s a (k (t n)), f (k, t n)) ?_).symm
          change p (s a _) = p (f _)
          rw [hps a _ (hz.1.2 hn), hfp _ ⟨hz.1.1, hn'⟩]
        · refine hf.mono fun z hz => ⟨hz.1.1.1, hz.1.2.1, ?_⟩
          have h1 : closure {z : C(I, T) × I | z.2 ≤ t n} ⊆ {z | z.2 ≤ t n} :=
            closure_minimal subset_rfl (isClosed_le continuous_snd continuous_const)
          exact h1 hz.2
        · refine hg.mono fun z hz => ⟨hz.1.1, ?_, hz.1.2.2⟩
          have h1 : closure {z : C(I, T) × I | ¬ z.2 ≤ t n} ⊆ {z | t n ≤ z.2} :=
            closure_minimal (fun r hr => (not_le.1 hr).le)
              (isClosed_le continuous_const continuous_snd)
          exact h1 hz.2
      · intro z hz
        change p (if _ then _ else _) = _
        split_ifs with h
        · exact hfp z ⟨hz.1.1, hz.2.1, h⟩
        · rw [hP.smul, hps a _ (hz.1.2 ⟨(not_le.1 h).le, hz.2.2⟩)]
  obtain ⟨W, hW, hhW, f, hf, hfp⟩ := key N
  have h1 (r : I) : r ∈ Set.Icc 0 (t N) := by
    rw [hN N le_rfl]
    exact ⟨r.property.1, r.property.2⟩
  have hc : Continuous fun z : W × I => f (z.1.val, z.2) :=
    hf.comp_continuous (by fun_prop) fun z => ⟨z.1.property, h1 _⟩
  classical
  obtain ⟨x₀, -⟩ := hP.surjective (h 0)
  let S (g : C(I, T)) : C(I, P) :=
    if hg : g ∈ W then ⟨fun r => f (g, r),
      hc.comp (continuous_const.prodMk continuous_id : Continuous fun r : I => ((⟨g, hg⟩ : W), r))⟩
    else .const _ x₀
  have hS (g : W) (r : I) : S g.val r = f (g.val, r) := by
    change (if hg : g.val ∈ W then _ else _ : C(I, P)) r = _
    rw [dite_eq_left g.property]
    rfl
  refine ⟨W, hW, hhW, S, continuousOn_iff_continuous_domRestrict.2 ?_, fun g hg => ?_⟩
  · refine ContinuousMap.continuous_of_continuous_uncurry _ (hc.congr fun z => ?_)
    exact (hS z.1 z.2).symm
  · ext r
    change p (S g r) = g r
    rw [hS ⟨g, hg⟩, hfp _ ⟨hg, h1 r⟩]

/-- Homotopies lift: a map `I × I → T`, with a lift on `{0} × I`, lifts to `P`. -/
theorem IsTorsor.exists_lift_homotopy (H : C(I × I, T)) (g : C(I, P))
    (hg : ∀ r, p (g r) = H (0, r)) :
    ∃ K : C(I × I, P), (∀ r, K (0, r) = g r) ∧ ∀ z, p (K z) = H z := by
  obtain ⟨τ, hτ, hτs⟩ := hP.translation
  obtain ⟨K, hK, hK'⟩ := exists_lift_aux (P := C(I, P)) (T := C(I, T)) (fun f => p.comp f)
    (fun f f' h => by
      have h (r : I) : p (f r) = p (f' r) := DFunLike.congr_fun h r
      have hc : Continuous fun r => τ (f r, f' r) :=
        hτ.comp_continuous (f.continuous.prodMk f'.continuous) h
      refine ⟨fun k => ⟨fun r => τ (f r, f' r) • k r, hc.smul k.continuous⟩, ?_, fun k => ?_, ?_⟩
      · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact (hc.comp continuous_snd).smul continuous_eval
      · ext r
        exact hP.smul _ _
      · ext r
        exact hτs (f r, f' r) (h r))
    hP.exists_section H.curry g (ContinuousMap.ext hg)
  refine ⟨K.uncurry, fun r => ?_, fun z => ?_⟩
  · change K 0 r = _
    rw [hK]
  · exact DFunLike.congr_fun (hK' z.1) z.2

/-- P. 89, (5): if `U` is path connected, `Π₁(p)` is full; in particular the homomorphism
`π₁(P, x) → π₁(T, t)` is surjective. -/
@[montpellier "146, 89"]
theorem IsTorsor.full [PathConnectedSpace U] : (FundamentalGroupoid.map p).Full where
  map_surjective {x y} := by
    rintro ⟨γ⟩
    obtain ⟨γ', h0, h1⟩ := hP.exists_lift γ.toContinuousMap x.as γ.source.symm
    obtain ⟨u, hu⟩ := hP.trans (γ' 1) y.as ((h1 1).trans γ.target)
    let δ : Path x.as (γ' 1) := ⟨γ', h0, rfl⟩
    let e : Path (1 : U) u := PathConnectedSpace.somePath 1 u
    refine ⟨(Path.Homotopic.Quotient.mk δ : x ⟶ ⟨γ' 1⟩) ≫
      shift (.mk e) (FundamentalGroupoid.mk (γ' 1)) ≫
        eqToHom (congrArg FundamentalGroupoid.mk hu), ?_⟩
    rw [Functor.map_comp, Functor.map_comp, map_shift p hP.smul, eqToHom_map]
    have h2 := eqToHom_mk (δ.map p.continuous) rfl (γ.target.symm.trans (h1 1).symm) rfl
      (congrArg FundamentalGroupoid.mk ((h1 1).trans γ.target))
    rw [eqToHom_refl, Category.id_comp] at h2
    refine (congrArg (CategoryStruct.comp _) (eqToHom_trans _ _)).trans (h2.trans ?_)
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext h1))

/-- **P. 89, (5).** The sequence `π₁(U, 1) → π₁(P, x) → π₁(T, t)` is exact. -/
@[montpellier "146, 89"]
theorem IsTorsor.exact [IsTopologicalGroup U] (x : FundamentalGroupoid P) (g : x ⟶ x) :
    (FundamentalGroupoid.map p).map g = 𝟙 _ ↔ ∃ q : FundamentalGroup U 1, act q x = g := by
  refine ⟨?_, by rintro ⟨q, rfl⟩; exact map_act p hP.smul q x⟩
  obtain ⟨x⟩ := x
  obtain ⟨γ⟩ := g
  intro h
  obtain ⟨H⟩ : (γ.map p.continuous).Homotopic (Path.refl (p x)) :=
    Path.Homotopic.Quotient.exact h
  obtain ⟨τ, hτ, hτs⟩ := hP.translation
  obtain ⟨K, hK0, hKp⟩ := hP.exists_lift_homotopy H.toContinuousMap γ.toContinuousMap
    fun r => (H.apply_zero r).symm
  -- the ends of the lifted homotopy move in the fibre of `x`
  have hK1 (z : I × I) (hz : z.2 = 0 ∨ z.2 = 1) : p x = p (K z) := by
    rw [hKp]
    obtain ⟨a, b⟩ := z
    obtain rfl | rfl := hz
    · exact (H.source a).symm
    · exact (H.target a).symm
  let a (r s : I) : U := τ (x, K (s, r))
  have ha (r : I) (hr : r = 0 ∨ r = 1) : Continuous (a r) :=
    hτ.comp_continuous (by fun_prop) fun s => hK1 (s, r) hr
  have ha' (r : I) (hr : r = 0 ∨ r = 1) (s : I) : a r s • x = K (s, r) :=
    hτs (x, K (s, r)) (hK1 (s, r) hr)
  have ha0 (r : I) (hr : r = 0 ∨ r = 1) : a r 0 = 1 := by
    refine hP.free _ x ?_
    rw [ha' r hr, hK0]
    obtain rfl | rfl := hr
    · exact γ.source
    · exact γ.target
  -- we correct the homotopy so that its ends are fixed
  let m (s r : I) : I := Set.projIcc 0 1 zero_le_one (s.val - 2 * r.val)
  have hm : Continuous fun z : I × I => m z.1 z.2 := continuous_projIcc.comp (by fun_prop)
  have hm0 (s : I) : m s 0 = s := by
    change Set.projIcc _ _ _ (s.val - 2 * 0) = s
    rw [mul_zero, sub_zero, Set.projIcc_val]
  have hm1 (s r : I) (h : s.val ≤ 2 * r.val) : m s r = 0 :=
    Set.projIcc_of_le_left _ (by linarith)
  let L : C(I × I, P) := ⟨fun z => ((a 0 (m z.1 z.2))⁻¹ * (a 1 (m z.1 (σ z.2)))⁻¹) • K z, by
    have h0 : Continuous fun z : I × I => a 0 (m z.1 z.2) := (ha 0 (.inl rfl)).comp hm
    have h1 : Continuous fun z : I × I => a 1 (m z.1 (σ z.2)) :=
      (ha 1 (.inr rfl)).comp
        (hm.comp (continuous_fst.prodMk (continuous_symm.comp continuous_snd)))
    exact (h0.inv.mul h1.inv).smul K.continuous⟩
  have hs1 (s : I) : s.val ≤ 2 * (1 : I).val := by
    have := s.property.2
    change _ ≤ 2 * (1 : ℝ)
    linarith
  have L0 (s : I) : L (s, 0) = x := by
    change ((a 0 (m s 0))⁻¹ * (a 1 (m s (σ 0)))⁻¹) • K (s, 0) = x
    rw [symm_zero, hm0, hm1 s 1 (hs1 s), ha0 1 (.inr rfl), inv_one, mul_one, ← ha' 0 (.inl rfl) s,
      inv_smul_smul]
  have L1 (s : I) : L (s, 1) = x := by
    change ((a 0 (m s 1))⁻¹ * (a 1 (m s (σ 1)))⁻¹) • K (s, 1) = x
    rw [symm_one, hm0, hm1 s 1 (hs1 s), ha0 0 (.inl rfl), inv_one, one_mul, ← ha' 1 (.inr rfl) s,
      inv_smul_smul]
  have L2 (r : I) : L (0, r) = γ r := by
    have h2 (r : I) : m 0 r = 0 := hm1 0 r (by
      have := r.property.1
      change (0 : ℝ) ≤ _
      linarith)
    change ((a 0 (m 0 r))⁻¹ * (a 1 (m 0 (σ r)))⁻¹) • K (0, r) = _
    rw [h2, h2, ha0 0 (.inl rfl), ha0 1 (.inr rfl), inv_one, one_mul, one_smul, hK0]
    rfl
  -- at the end, the path is in the fibre of `x`
  have hp (r : I) : p x = p (L (1, r)) := by
    refine Eq.trans ?_ (hP.smul _ _).symm
    rw [hKp]
    exact (H.apply_one r).symm
  have hq (r : I) : τ (x, L (1, r)) • x = L (1, r) := hτs (x, L (1, r)) (hp r)
  let q : Path (1 : U) 1 :=
    { toFun := fun r => τ (x, L (1, r))
      continuous_toFun := hτ.comp_continuous (by fun_prop) hp
      source' := hP.free _ x ((hq 0).trans (L0 1))
      target' := hP.free _ x ((hq 1).trans (L1 1)) }
  refine ⟨.of (.mk q), ?_⟩
  rw [act_mk]
  refine (Path.Homotopic.Quotient.eq.2 ⟨?_⟩).symm
  exact
    { toFun := L
      continuous_toFun := L.continuous
      map_zero_left := L2
      map_one_left := fun r => (hq r).symm
      prop' := by
        rintro s r (rfl | rfl)
        · exact (L0 s).trans γ.source.symm
        · exact (L1 s).trans γ.target.symm }

/-- **P. 89.** Let `P` be a `U`-torsor over `T`, `U` path connected, and `π = π₁(U, 1)`. If the
homomorphisms `π → π₁(P, x)` are injective, `Π₁(p) : Π₁(P) → Π₁(T)` is a `π`-fibration. -/
@[montpellier "146, 89"]
def fundamentalFibration [IsTopologicalGroup U] [PathConnectedSpace U]
    (inj : ∀ x : FundamentalGroupoid P,
      Function.Injective fun q : FundamentalGroup U 1 => act q x) :
    PiFibration (FundamentalGroupoid.map p) (FundamentalGroup U 1) :=
  have := hP.full
  .ofFull (fun t => by
      obtain ⟨x, hx⟩ := hP.surjective t.as
      exact ⟨⟨x⟩, congrArg FundamentalGroupoid.mk hx⟩)
    act act_one act_mul act_natural (map_act p hP.smul) fun g hg => by
      obtain ⟨q, rfl⟩ := (hP.exact _ g).1 hg
      exact ⟨q, rfl, fun r hr => inj _ hr⟩

/-- P. 89: for the trivial torsor `T × U`, up to isomorphism, with `U` path connected, `Π₁(p)` is a
`π₁(U, 1)`-fibration, without a condition. -/
@[montpellier "146, 89"]
def trivialFibration [IsTopologicalGroup U] [PathConnectedSpace U] (r : C(P, U))
    (hr : ∀ (u : U) x, r (u • x) = u * r x) :
    PiFibration (FundamentalGroupoid.map p) (FundamentalGroup U 1) :=
  fundamentalFibration hP (act_injective_of_trivial r hr)

end Torsor

end Grothendieck.Folder146
