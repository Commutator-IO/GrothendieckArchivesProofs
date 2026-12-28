/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.StrictCogeneration
import Grothendieck.Attr

/-!
# A sheaf of vector spaces, as a functor on the stages

The points of the projective limit of the sets `0, …, n` are the integers and infinity (`point`). A
point gives a stalk functor on the stages of `Buffalo.CategoryTheory.StrictCogeneration` (`ev`). For
a sequence `u` of vectors of a space `W` of dimension three, we consider the sheaf with stalk `W` at
infinity and `W / u n` at `n`; the maps from the families of vector spaces to this sheaf are a
functor on the stages (`maps`). These functors are pseudo-cocones in the 2-category of the
categories with small limits (`ev_isPseudoCoconeD`, `maps_isPseudoCoconeD`), so they extend to the
2-colimit of the stages.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 0:07:31
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open CategoryTheory Limits Opposite Functor

namespace Buffalo.RelativeLimits

noncomputable section

namespace Chain

/-! ## The points -/

/-- A point of the projective limit of the sets `0, …, n`. -/
structure Point where
  /-- The image of the point at the stage `m`. -/
  val (m : ℕ) : Pt m
  compat {m n : ℕ} (h : m ≤ n) : restr (val n) = val m

/-- The points: the integers, and infinity. -/
def point : Option ℕ → Point
  | some k => ⟨fun m => ⟨min k m, min_le_right _ _⟩, fun h => Subtype.ext (by
      simp [restr, min_assoc, min_eq_right h])⟩
  | none => ⟨fun m => ⟨m, le_rfl⟩, fun h => Subtype.ext (min_eq_right h)⟩

/-- The family given by an object of the Grothendieck construction. -/
abbrev fam (p : Grothendieck stages) : Fam (Pt p.base) := p.fiber.unop

/-- The map of families given by an arrow of the Grothendieck construction. -/
abbrev fib {p q : Grothendieck stages} (f : p ⟶ q) : fam q ⟶ (pull restr).obj (fam p) :=
  f.fiber.unop

theorem eqToHom_app_pull {S S' : Type} {φ ψ : S' → S} (h : φ = ψ) (A : Fam S)
    (e : (pull φ).obj A = (pull ψ).obj A) (y : S') :
    (eqToHom e).app ⟨y⟩ = A.map ⟨congrFun h y⟩ := by
  subst h
  exact (A.map_id _).symm

theorem fib_id (p : Grothendieck stages) (y : Pt p.base) :
    (fib (𝟙 p)).app ⟨y⟩ = (fam p).map ⟨(congrFun (restr_self p.base) y).symm⟩ := by
  have h : fib (𝟙 p) = eqToHom (congrArg (fun φ => (pull φ).obj (fam p))
      (restr_self p.base).symm) := by
    change (Grothendieck.Hom.fiber (𝟙 p)).unop = _
    rw [Grothendieck.id_fiber, eqToHom_unop]
  rw [h]
  exact eqToHom_app_pull (restr_self p.base).symm (fam p) _ y

theorem fib_comp {p q r : Grothendieck stages} (f : p ⟶ q) (g : q ⟶ r) (y : Pt r.base) :
    (fib (f ≫ g)).app ⟨y⟩ = (fib g).app ⟨y⟩ ≫ (fib f).app ⟨restr y⟩ ≫
      (fam p).map ⟨(congrFun (restr_restr (leOfHom f.base)) y).symm⟩ := by
  have h : fib (f ≫ g) = fib g ≫ (pull restr).map (fib f) ≫ eqToHom (congrArg (fun φ => (pull φ).obj
      (fam p)) (restr_restr (leOfHom f.base)).symm) := by
    change (Grothendieck.Hom.fiber (f ≫ g)).unop = _
    rw [Grothendieck.comp_fiber, unop_comp, unop_comp, eqToHom_unop, Category.assoc]
    rfl
  rw [h, NatTrans.comp_app, NatTrans.comp_app]
  exact congrArg (fun t => (fib g).app ⟨y⟩ ≫ (fib f).app ⟨restr y⟩ ≫ t)
    (eqToHom_app_pull (restr_restr (leOfHom f.base)).symm (fam p) _ y)

theorem fib_ι {m : ℕ} {A B : stages.obj m} (f : A ⟶ B) (y : Pt m) :
    (fib ((Grothendieck.ι stages m).map f)).app ⟨y⟩ =
      f.unop.app ⟨y⟩ ≫ A.unop.map ⟨(congrFun (restr_self m) y).symm⟩ := by
  have h : fib ((Grothendieck.ι stages m).map f) = f.unop ≫ eqToHom (congrArg (fun φ =>
      (pull φ).obj A.unop) (restr_self m).symm) := by
    change (Grothendieck.Hom.fiber ((Grothendieck.ι stages m).map f)).unop = _
    refine unop_comp.trans ?_
    rw [eqToHom_unop]
  rw [h, NatTrans.comp_app]
  exact congrArg (f.unop.app ⟨y⟩ ≫ ·) (eqToHom_app_pull (restr_self m).symm A.unop _ y)

theorem map_disc_comp {S : Type} (A : Fam S) {x y z : S} (h : x = y) (h' : y = z) :
    A.map (⟨h⟩ : Discrete.mk x ⟶ ⟨y⟩) ≫ A.map (⟨h'⟩ : Discrete.mk y ⟶ ⟨z⟩) =
      A.map ⟨h.trans h'⟩ :=
  (A.map_comp _ _).symm

/-- The value of `ev` on an arrow. -/
def evMap (x : Point) {p q : Grothendieck stages} (f : p ⟶ q) :
    (fam q).obj ⟨x.val q.base⟩ ⟶ (fam p).obj ⟨x.val p.base⟩ :=
  (fib f).app ⟨x.val q.base⟩ ≫ (fam p).map (⟨x.compat (leOfHom f.base)⟩ :
    Discrete.mk (restr (x.val q.base)) ⟶ ⟨x.val p.base⟩)

/-- The stalk of a family at a point, as a functor to the opposite of the category of vector
spaces. -/
def ev (x : Point) : Grothendieck stages ⥤ Vectᵒᵖ where
  obj p := op ((fam p).obj ⟨x.val p.base⟩)
  map f := (evMap x f).op
  map_id p := by
    refine Quiver.Hom.unop_inj ?_
    refine (congrArg (· ≫ _) (fib_id p _)).trans ?_
    exact (map_disc_comp _ _ _).trans ((fam p).map_id _)
  map_comp {p q r} f g := by
    refine Quiver.Hom.unop_inj ?_
    change evMap x (f ≫ g) = evMap x g ≫ evMap x f
    have h := (fib f).naturality (⟨x.compat (leOfHom g.base)⟩ :
      Discrete.mk (restr (x.val r.base)) ⟶ ⟨x.val q.base⟩)
    unfold evMap
    rw [fib_comp, Category.assoc, Category.assoc, Category.assoc, reassoc_of% h, map_disc_comp]
    exact congrArg (fun t => (fib g).app _ ≫ (fib f).app _ ≫ t) (map_disc_comp _ _ _).symm

theorem ev_isPseudoCoconeD (x : Point) :
    IsPseudoCoconeD ShapeClass.limits.{0} stages (ev x) := by
  refine ⟨fun {p q} f hf => ?_, fun m => ?_⟩
  · have h₁ : IsIso (fib f) := isIso_unop f.fiber
    have h₂ : IsIso (evMap x f) := IsIso.comp_isIso' (NatIso.isIso_app_of_isIso _ _) inferInstance
    exact isIso_op _
  · have h₁ : PreservesColimitsOfSize.{0, 0} ((evaluation (Discrete (Pt m)) Vect).obj ⟨x.val m⟩) :=
      inferInstance
    have h₂ : IsDFunctor ShapeClass.limits.{0}
        ((evaluation (Discrete (Pt m)) Vect).obj ⟨x.val m⟩).op :=
      (isDFunctor_limits_iff _).2 (preservesLimitsOfSize_op _)
    let e : ((evaluation (Discrete (Pt m)) Vect).obj ⟨x.val m⟩).op ≅
        Grothendieck.ι stages m ⋙ ev x :=
      NatIso.ofComponents (fun A => Iso.refl _) fun {A B} f => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        refine Quiver.Hom.unop_inj ?_
        change f.unop.app ⟨x.val m⟩ = evMap x ((Grothendieck.ι stages m).map f)
        unfold evMap
        rw [fib_ι, Category.assoc]
        exact ((congrArg (f.unop.app _ ≫ ·) ((map_disc_comp A.unop _ _).trans
          (A.unop.map_id _))).trans (Category.comp_id _)).symm
    exact h₂.of_iso _ e

/-! ## The sections of a sheaf of vector spaces -/

/-- The space of dimension three. -/
abbrev W : Vect := ModuleCat.of (ZMod 2) (Fin 3 → ZMod 2)

theorem exists_enumeration : ∃ u : ℕ → W, ∀ w N, ∃ n ≥ N, u n = w := by
  obtain ⟨g, hg⟩ := exists_surjective_nat W
  refine ⟨fun n => g n.unpair.1, fun w N => ?_⟩
  obtain ⟨k, rfl⟩ := hg w
  exact ⟨Nat.pair k N, Nat.right_le_pair k N, by simp⟩

variable (u : ℕ → W)

/-- The stalks: `W` at infinity, and at `n` the quotient of `W` by the vector `u n`. -/
def stalk : Option ℕ → Vect
  | none => W
  | some n => ModuleCat.of (ZMod 2) (W ⧸ Submodule.span (ZMod 2) {u n})

/-- The projection of `W` onto the stalk at `n`. -/
def quot (n : ℕ) : W ⟶ stalk u (some n) :=
  ModuleCat.ofHom (Submodule.mkQ (Submodule.span (ZMod 2) {u n}))

variable {u} in
/-- A family of linear maps from the stalks of a family of vector spaces to the spaces `stalk u x`
is a map of sheaves if, for each vector `a` at infinity, the image of `a` at `n` is the projection
of its image at infinity, for `n` large enough. -/
def IsGerm (p : Grothendieck stages)
    (h : ∀ x, (fam p).obj ⟨(point x).val p.base⟩ ⟶ stalk u x) : Prop :=
  ∀ a : (fam p).obj ⟨(point none).val p.base⟩, ∃ N, ∀ n ≥ N,
    ∀ e : (point none).val p.base = (point (some n)).val p.base,
      h (some n) ((fam p).map ⟨e⟩ a) = quot u n (h none a)

theorem evMap_map {p q : Grothendieck stages} (f : p ⟶ q) {x y : Point}
    (e : x.val q.base = y.val q.base) (e' : x.val p.base = y.val p.base) :
    (fam q).map (⟨e⟩ : Discrete.mk (x.val q.base) ⟶ ⟨y.val q.base⟩) ≫ evMap y f =
      evMap x f ≫ (fam p).map ⟨e'⟩ := by
  have h := (fib f).naturality (⟨e⟩ : Discrete.mk (x.val q.base) ⟶ ⟨y.val q.base⟩)
  unfold evMap
  rw [reassoc_of% h, Category.assoc, map_disc_comp]
  exact congrArg ((fib f).app _ ≫ ·) (map_disc_comp _ _ _)

theorem point_eq {m n : ℕ} (h : m ≤ n) : (point none).val m = (point (some n)).val m :=
  Subtype.ext (min_eq_right h).symm

theorem isGerm_comp {p q : Grothendieck stages} (f : p ⟶ q)
    {h : ∀ x, (fam p).obj ⟨(point x).val p.base⟩ ⟶ stalk u x} (hh : IsGerm p h) :
    IsGerm q fun x => evMap (point x) f ≫ h x := by
  intro a
  obtain ⟨N, hN⟩ := hh (evMap (point none) f a)
  refine ⟨max N p.base, fun n hn e => ?_⟩
  have e' := point_eq ((le_max_right N p.base).trans hn)
  have h₁ := congrArg (fun m => m a) (evMap_map f e e')
  refine (congrArg (h (some n)) h₁).trans ?_
  exact hN n ((le_max_left _ _).trans hn) e'

theorem isGerm_of_comp {p q : Grothendieck stages} (f : p ⟶ q) (hf : ∀ x, IsIso (evMap x f))
    {h : ∀ x, (fam p).obj ⟨(point x).val p.base⟩ ⟶ stalk u x}
    (hh : IsGerm q fun x => evMap (point x) f ≫ h x) : IsGerm p h := by
  intro a
  obtain ⟨a, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 (hf (point none))).2 a
  obtain ⟨N, hN⟩ := hh a
  refine ⟨max N q.base, fun n hn e => ?_⟩
  have e' := point_eq ((le_max_right N q.base).trans hn)
  have h₁ := congrArg (fun m => m a) (evMap_map f e' e)
  refine (congrArg (h (some n)) h₁).symm.trans ?_
  exact hN n ((le_max_left _ _).trans hn) e'

/-- The maps of sheaves from a family of vector spaces to the sheaf with stalks `stalk u`. -/
def maps : Grothendieck stages ⥤ Type where
  obj p := {h : ∀ x, (fam p).obj ⟨(point x).val p.base⟩ ⟶ stalk u x // IsGerm p h}
  map f := ↾fun h => ⟨fun x => evMap (point x) f ≫ h.val x, isGerm_comp u f h.property⟩
  map_id p := by
    refine ConcreteCategory.hom_ext _ _ fun h => ?_
    refine Subtype.ext (funext fun x => ?_)
    refine (congrArg (· ≫ h.val x) (congrArg Quiver.Hom.unop ((ev (point x)).map_id p))).trans ?_
    exact Category.id_comp _
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun h => ?_
    refine Subtype.ext (funext fun x => ?_)
    refine (congrArg (· ≫ h.val x) (congrArg Quiver.Hom.unop
      ((ev (point x)).map_comp f g))).trans ?_
    exact Category.assoc _ _ _

/-- The value at a point. -/
def value (x : Option ℕ) : maps u ⟶ ev (point x) ⋙ yoneda.obj (stalk u x) where
  app _ := ↾fun h => h.val x
  naturality _ _ _ := rfl

theorem ev_yoneda_isDFunctor (x : Point) (V : Vect) (m : ℕ) :
    IsDFunctor ShapeClass.limits.{0} (Grothendieck.ι stages m ⋙ ev x ⋙ yoneda.obj V) :=
  ((ev_isPseudoCoconeD x).2 m).comp _ ((isDFunctor_limits_iff (yoneda.obj V)).2 inferInstance)

/-- The vectors at infinity at which a family of maps has the property of `IsGerm`. -/
def germs {p : Grothendieck stages} (h : ∀ x, (fam p).obj ⟨(point x).val p.base⟩ ⟶ stalk u x) :
    Submodule (ZMod 2) ((fam p).obj ⟨(point none).val p.base⟩) where
  carrier := {a | ∃ N, ∀ n ≥ N, ∀ e : (point none).val p.base = (point (some n)).val p.base,
    h (some n) ((fam p).map ⟨e⟩ a) = quot u n (h none a)}
  zero_mem' := ⟨0, fun n _ e => by simp⟩
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨max N N', fun n hn e => ?_⟩
    simp only [_root_.map_add]
    rw [hN n ((le_max_left _ _).trans hn), hN' n ((le_max_right _ _).trans hn)]
  smul_mem' := by
    rintro r a ⟨N, hN⟩
    refine ⟨N, fun n hn e => ?_⟩
    simp only [_root_.map_smul]
    rw [hN n hn]

theorem maps_isPseudoCoconeD : IsPseudoCoconeD ShapeClass.limits.{0} stages (maps u) := by
  refine ⟨fun {p q} f hf => ?_, fun m => ⟨fun J => ⟨fun {F} => ⟨fun {c} hc => ?_⟩⟩,
    fun J => J.elim⟩⟩
  · have hf (x : Point) : IsIso (evMap x f) := by
      have := (ev_isPseudoCoconeD x).1 f hf
      exact isIso_unop ((ev x).map f)
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun h h' e => Subtype.ext (funext fun x => ?_), fun h => ?_⟩
    · exact (cancel_epi (evMap (point x) f)).1 (congrFun (congrArg Subtype.val e) x)
    · refine ⟨⟨fun x => inv (evMap (point x) f) ≫ h.val x, isGerm_of_comp u f hf ?_⟩, ?_⟩
      · simpa using h.property
      · exact Subtype.ext (funext fun x => IsIso.hom_inv_id_assoc _ _)
  · have hF (x : Point) (V : Vect) := (Types.isLimit_iff _).1 (⟨
        have := (ev_yoneda_isDFunctor x V m).1 J
        isLimitOfPreserves (Grothendieck.ι stages m ⋙ ev x ⋙ yoneda.obj V) hc⟩ : Nonempty _)
    rw [Types.isLimit_iff]
    intro s hs
    have key (x : Option ℕ) : ∃! k : (fam ((Grothendieck.ι stages m).obj c.pt)).obj
        ⟨(point x).val m⟩ ⟶ stalk u x, ∀ j, evMap (point x)
          ((Grothendieck.ι stages m).map (c.π.app j)) ≫ k = (s j).val x :=
      hF (point x) (stalk u x) (fun j => (s j).val x) (fun {j j'} f =>
        congrFun (congrArg Subtype.val (hs f)) x)
    choose h h₁ h₂ using key
    have hg : germs u (p := (Grothendieck.ι stages m).obj c.pt) h = ⊤ := by
      let T := germs u (p := (Grothendieck.ι stages m).obj c.pt) h
      let π : (fam ((Grothendieck.ι stages m).obj c.pt)).obj ⟨(point none).val m⟩ ⟶
        ModuleCat.of (ZMod 2) (_ ⧸ T) := ModuleCat.ofHom T.mkQ
      obtain ⟨_, _, h₃⟩ := hF (point none) (ModuleCat.of (ZMod 2) (_ ⧸ T)) (fun j =>
          (0 : (fam ((Grothendieck.ι stages m).obj (F.obj j))).obj ⟨(point none).val m⟩ ⟶ _))
        (fun {j j'} f => comp_zero (f := evMap (point none)
          ((Grothendieck.ι stages m).map (F.map f))))
      have h₄ : π = 0 := by
        refine (h₃ π fun j => ?_).trans (h₃ (0 : (fam ((Grothendieck.ι stages m).obj
          c.pt)).obj ⟨(point none).val m⟩ ⟶ _) fun j => comp_zero (f := evMap (point none)
            ((Grothendieck.ι stages m).map (c.π.app j)))).symm
        change evMap (point none) ((Grothendieck.ι stages m).map (c.π.app j)) ≫ π = 0
        ext b
        refine (Submodule.Quotient.mk_eq_zero T).2 ?_
        obtain ⟨N, hN⟩ := (s j).property b
        refine ⟨max N m, fun n hn e => ?_⟩
        have e' := point_eq ((le_max_right N m).trans hn)
        have h₅ := congrArg (fun m => m b)
          (evMap_map ((Grothendieck.ι stages m).map (c.π.app j)) e' e)
        refine (congrArg (h (some n)) h₅).symm.trans ?_
        refine (congrArg (fun t => t ((fam ((Grothendieck.ι stages m).obj
          (F.obj j))).map ⟨e'⟩ b)) (h₁ (some n) j)).trans ?_
        refine (hN n ((le_max_left _ _).trans hn) e').trans ?_
        exact congrArg (fun t => quot u n (t b)) (h₁ none j).symm
      have h₅ : T.mkQ = 0 := congrArg ModuleCat.Hom.hom h₄
      exact (Submodule.ker_mkQ T).symm.trans ((congrArg LinearMap.ker h₅).trans LinearMap.ker_zero)
    refine ⟨⟨h, fun a => ?_⟩, fun j => Subtype.ext (funext fun x => h₁ x j), fun k hk =>
      Subtype.ext (funext fun x => h₂ x _ fun j => congrFun (congrArg Subtype.val (hk j)) x)⟩
    exact (hg.symm ▸ Submodule.mem_top : a ∈ germs u _)

end Chain

end

end Buffalo.RelativeLimits
