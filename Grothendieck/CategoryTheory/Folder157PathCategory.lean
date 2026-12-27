/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Algebra.Group.Even
public import Mathlib.Order.Lattice
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Order.Hom.Basic
import Grothendieck.Attr

/-!
# Folder 157-2, chapter V: the path category `Φ`

Issue #414. Pages are our numbering of folder 157-2 (Montpellier PDF page − 1), checked on
the facsimile.

* p. 2: `Φ` has objects `ℤ` and, besides identities, one arrow `u_α` for each `α ∈ ℤ`; it is an
  ordered set, a zigzag `⋯ -1 ← 0 → 1 ← 2 → ⋯`. We take the order in which the even `α` lies below
  `α - 1` and `α + 1` (`Phi`), as in the picture of `Φ₁ = {-1 ← 0 → 1}` and in the diagram `(*)`
  of p. 3, where `u_α` goes from `A_{α+1}` to `A_α` for `α` odd. On p. 2 the source/target
  formula for `α` odd reads `b(u_α) = α - 1`.
* p. 2: `Φ_n` is the full subcategory of the `α` with `-n ≤ α ≤ n` (`Phi.Sub`).
* p. 3: the retraction `ρ_{n,m}` sends `i` to `i` if `|i| ≤ n`, to `n` if `i ≥ n`, to `-n` if
  `i ≤ -n`; we define it on all of `Φ` (`Phi.clamp`). It is order preserving
  (`Phi.clamp_monotone`), a retraction onto `Φ_n` (`Phi.clamp_of_mem`), hence surjective on
  objects and on arrows.
* p. 3: the degeneracy functor `Hom(Φ_n, X) → Hom(Φ_m, X)` induced by `ρ_{n,m}` is fully faithful
  (`Phi.degeneracy_full`, `Phi.degeneracy_faithful`). The page explains this by the surjectivity
  of `ρ_{n,m}` on objects and arrows; the proof here also uses that each fibre of `ρ_{n,m}` is
  connected by arrows inside the fibre (`whiskeringLeft_full_of_retraction`).
* p. 5: the symmetry `{i} ↦ {-i}` is an automorphism of `Φ` and of each `Φ_n` (`Phi.neg`,
  `Phi.neg_le_neg_iff`, `Phi.neg_neg`), commuting with `ρ_{n,m}` (`Phi.clamp_neg`), and it is not
  the identity of `Φ_n` for `n ≥ 1` (`Phi.neg_ne_self`, `Phi.negIso`). The parenthesis of the page:
  the automorphism group of `Φ_n` has two elements, the symmetry being the only non-trivial one;
  every automorphism is the identity or the symmetry (`Phi.orderIso_eq_id_or_neg`, any `n`; for
  `n = 0` the two coincide).
* p. 5: the inclusions `α_n : ε → Φ_n` of the discrete `ε = {-1, +1}`, `α_n(±1) = ±n`, are
  compatible with the `ρ_{n,m}` (`Phi.alpha`, `Phi.clamp_alpha`). We take `ε = ℤˣ`.
* p. 18, Lemme, NB: the functors `Φ_k → Φ_l` sending source to source and target to target exist
  iff `k ≥ l` (`Phi.exists_srcTgt_iff`). The connectedness of the category they form, the
  Lemme itself, is not formalised.
* p. 20, Lemme (immédiat): an automorphism of `Φ_l` fixing the source (or the target) is the
  identity (`Phi.orderIso_eq_self_of_src`, `Phi.orderIso_eq_self_of_tgt`).
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory

/-- The path category `Φ` of 157-2, p. 2: the objects are the integers. -/
def Phi : Type := ℤ

namespace Phi

open Functor

/-- The object `{α}` of `Φ`. -/
def of (a : ℤ) : Phi := a

/-- The integer of an object of `Φ`. -/
def toInt (a : Phi) : ℤ := a

@[simp] lemma toInt_of (a : ℤ) : toInt (of a) = a := rfl

@[simp] lemma of_toInt (a : Phi) : of (toInt a) = a := rfl

/-- The order of `Φ`: `α ≤ β` iff `α = β`, or `α` is even and `β = α ± 1`. -/
@[montpellier "157-2, 2"]
instance : PartialOrder Phi where
  le a b := toInt a = toInt b ∨ (Even (toInt a) ∧ (toInt b = toInt a + 1 ∨ toInt b = toInt a - 1))
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with h | ⟨⟨r, hr⟩, h⟩
    · rw [h]; exact hbc
    · rcases hbc with h' | ⟨⟨s, hs⟩, _⟩
      · exact Or.inr ⟨⟨r, hr⟩, by omega⟩
      · omega
  le_antisymm a b hab hba := by
    change toInt a = toInt b
    rcases hab with h | ⟨⟨r, hr⟩, h⟩
    · exact h
    · rcases hba with h' | ⟨⟨s, hs⟩, _⟩ <;> omega

lemma le_def (a b : Phi) : a ≤ b ↔
    toInt a = toInt b ∨ (Even (toInt a) ∧ (toInt b = toInt a + 1 ∨ toInt b = toInt a - 1)) :=
  Iff.rfl

/-- `Φ₁ = {-1 ← 0 → 1}` (p. 2). -/
@[montpellier "157-2, 2"]
theorem phi1 : of 0 ≤ of 1 ∧ of 0 ≤ of (-1) ∧ ¬ of 1 ≤ of 0 ∧ ¬ of (-1) ≤ of 0 := by
  simp only [le_def, toInt_of]
  refine ⟨Or.inr ⟨⟨0, rfl⟩, by omega⟩, Or.inr ⟨⟨0, rfl⟩, by omega⟩, ?_, ?_⟩ <;>
    rintro (h | ⟨⟨r, hr⟩, _⟩) <;> omega

/-- `Φ_n` (p. 2): the full subcategory of the `α` with `-n ≤ α ≤ n`. -/
@[montpellier "157-2, 2"]
abbrev Sub (n : ℕ) : Type := {a : Phi // -(n : ℤ) ≤ toInt a ∧ toInt a ≤ n}

/-- The retraction `ρ_{n,m}` of p. 3, defined on all of `Φ`. -/
@[montpellier "157-2, 3"]
def clamp (n : ℕ) (a : Phi) : Phi := of (max (-(n : ℤ)) (min n (toInt a)))

lemma toInt_clamp (n : ℕ) (a : Phi) : toInt (clamp n a) = max (-(n : ℤ)) (min n (toInt a)) :=
  rfl

/-- `ρ_{n,m}` is a functor: it preserves the order of `Φ` (p. 3). -/
@[montpellier "157-2, 3"]
theorem clamp_monotone (n : ℕ) : Monotone (clamp n) := by
  intro a b hab
  rw [le_def, toInt_clamp, toInt_clamp]
  by_cases h : max (-(n : ℤ)) (min n (toInt a)) = max (-(n : ℤ)) (min n (toInt b))
  · exact Or.inl h
  · rcases hab with hab | ⟨⟨r, hr⟩, hab⟩
    · exact absurd (by rw [hab]) h
    · have ha : max (-(n : ℤ)) (min n (toInt a)) = toInt a := by omega
      have hb : max (-(n : ℤ)) (min n (toInt b)) = toInt b := by omega
      rw [ha, hb]
      exact Or.inr ⟨⟨r, hr⟩, hab⟩

/-- `ρ_{n,m}` lands in `Φ_n`. -/
theorem clamp_mem (n : ℕ) (a : Phi) :
    -(n : ℤ) ≤ toInt (clamp n a) ∧ toInt (clamp n a) ≤ n := by
  rw [toInt_clamp]; omega

/-- `ρ_{n,m}` is a retraction onto `Φ_n` (p. 3). -/
@[montpellier "157-2, 3"]
theorem clamp_of_mem (n : ℕ) (a : Phi) (h : -(n : ℤ) ≤ toInt a ∧ toInt a ≤ n) :
    clamp n a = a := by
  change of _ = of (toInt a)
  rw [show max (-(n : ℤ)) (min n (toInt a)) = toInt a by omega]

/-- `ρ_{n,m} ∘ ρ_{m,l} = ρ_{n,l}` for `n ≤ m`: the `Φ_n` form a projective system (p. 3). -/
@[montpellier "157-2, 3"]
theorem clamp_clamp {n m : ℕ} (h : n ≤ m) (a : Phi) : clamp n (clamp m a) = clamp n a := by
  change of _ = of _
  rw [toInt_clamp]
  congr 1
  omega

/-- The symmetry `{i} ↦ {-i}` of `Φ` (p. 5). -/
@[montpellier "157-2, 5"]
def neg (a : Phi) : Phi := of (-toInt a)

@[simp] lemma toInt_neg (a : Phi) : toInt (neg a) = -toInt a := rfl

@[simp] lemma neg_neg (a : Phi) : neg (neg a) = a := by
  change of (- -toInt a) = of (toInt a)
  rw [Int.neg_neg]

/-- The symmetry preserves and reflects the order of `Φ` (p. 5). -/
@[montpellier "157-2, 5"]
theorem neg_le_neg_iff (a b : Phi) : neg a ≤ neg b ↔ a ≤ b := by
  simp only [le_def, toInt_neg]
  constructor
  · rintro (h | ⟨⟨r, hr⟩, h⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨⟨-r, by omega⟩, by omega⟩
  · rintro (h | ⟨⟨r, hr⟩, h⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨⟨-r, by omega⟩, by omega⟩

/-- The symmetry commutes with `ρ_{n,m}`. -/
theorem clamp_neg (n : ℕ) (a : Phi) : clamp n (neg a) = neg (clamp n a) := by
  change of _ = of _
  simp only [toInt_neg, toInt_clamp]
  congr 1
  omega

/-- The symmetry is not the identity of `Φ_n` for `n ≥ 1` (p. 5). -/
@[montpellier "157-2, 5"]
theorem neg_ne_self {n : ℕ} (hn : 1 ≤ n) : neg (of n) ≠ of n := by
  intro h
  have := congrArg toInt h
  simp only [toInt_neg, toInt_of] at this
  omega

/-- `α_n : ε → Φ_n`, `α_n(±1) = ±n` (p. 5), with `ε = ℤˣ = {-1, +1}`. -/
@[montpellier "157-2, 5"]
def alpha (n : ℕ) (e : ℤˣ) : Phi := of (e * n)

/-- The `α_n` are compatible with the `ρ_{n,m}` (p. 5). -/
@[montpellier "157-2, 5"]
theorem clamp_alpha {n m : ℕ} (h : n ≤ m) (e : ℤˣ) : clamp n (alpha m e) = alpha n e := by
  change of _ = of _
  simp only [alpha, toInt_of]
  congr 1
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, one_mul, neg_mul] <;> omega

/-- The objects of `Φ_n` sit in `Φ_m` for `n ≤ m`. -/
def subIncl {n m : ℕ} (h : n ≤ m) : Sub n ⥤ Sub m :=
  Monotone.functor (f := fun y => ⟨y.val, (by have := y.property; omega),
    (by have := y.property; omega)⟩) fun _ _ hab => hab

/-- `ρ_{n,m} : Φ_m → Φ_n` as a functor. -/
@[montpellier "157-2, 3"]
def rho (n m : ℕ) : Sub m ⥤ Sub n :=
  Monotone.functor (f := fun x => ⟨clamp n x.val, clamp_mem n x.val⟩)
    fun _ _ hab => clamp_monotone n hab

lemma rho_subIncl {n m : ℕ} (h : n ≤ m) (y : Sub n) : (rho n m).obj ((subIncl h).obj y) = y :=
  Subtype.ext (clamp_of_mem n y.val y.property)

section Retraction

variable {C D : Type*} [Preorder C] [Preorder D] {X : Type*} [Category X]
  (ρ : C ⥤ D) (i : D ⥤ C) (hi : ∀ y, ρ.obj (i.obj y) = y)

/-- Two comparable objects with the same image under `ρ`. -/
abbrev SameFibreStep (a b : C) : Prop := (a ≤ b ∨ b ≤ a) ∧ ρ.obj a = ρ.obj b

lemma obj_eq_of_reflTransGen {a b : C} (h : Relation.ReflTransGen (SameFibreStep ρ) a b) :
    ρ.obj a = ρ.obj b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans hbc.2

lemma app_eq_of_reflTransGen {F G : D ⥤ X} (τ : ρ ⋙ F ⟶ ρ ⋙ G) {a b : C}
    (h : Relation.ReflTransGen (SameFibreStep ρ) a b) :
    τ.app a = F.map (eqToHom (obj_eq_of_reflTransGen ρ h)) ≫ τ.app b ≫
      G.map (eqToHom (obj_eq_of_reflTransGen ρ h).symm) := by
  induction h with
  | refl => simp
  | @tail b c hab hbc ih =>
    have step : τ.app b = F.map (eqToHom hbc.2) ≫ τ.app c ≫ G.map (eqToHom hbc.2.symm) := by
      rcases hbc.1 with hle | hle
      · have nat := τ.naturality (homOfLE hle)
        rw [Functor.comp_map, Functor.comp_map,
          show ρ.map (homOfLE hle) = eqToHom hbc.2 from Subsingleton.elim _ _] at nat
        rw [reassoc_of% nat, ← G.map_comp, eqToHom_trans, eqToHom_refl, G.map_id,
          Category.comp_id]
      · have nat := τ.naturality (homOfLE hle)
        rw [Functor.comp_map, Functor.comp_map,
          show ρ.map (homOfLE hle) = eqToHom hbc.2.symm from Subsingleton.elim _ _] at nat
        rw [← nat, ← F.map_comp_assoc, eqToHom_trans, eqToHom_refl, F.map_id,
          Category.id_comp]
    rw [ih, step]
    simp only [eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

include hi in
/-- If `ρ` has a section `i` and every `x` is joined to `i (ρ x)` inside its fibre, then
precomposition with `ρ` is full. -/
theorem whiskeringLeft_full_of_retraction
    (hconn : ∀ x, Relation.ReflTransGen (SameFibreStep ρ) x (i.obj (ρ.obj x))) :
    ((whiskeringLeft C D X).obj ρ).Full where
  map_surjective {F G} τ := by
    refine ⟨{ app := (fun y => F.map (eqToHom (hi y).symm) ≫ τ.app (i.obj y) ≫
        G.map (eqToHom (hi y))), naturality := fun y y' f => ?_ }, ?_⟩
    · have nat := τ.naturality (i.map f)
      change F.map (ρ.map (i.map f)) ≫ _ = _ ≫ G.map (ρ.map (i.map f)) at nat
      rw [show ρ.map (i.map f) = eqToHom (hi y) ≫ f ≫ eqToHom (hi y').symm from
          Subsingleton.elim _ _] at nat
      simp only [Functor.map_comp, eqToHom_map, Category.assoc] at nat
      simp only [eqToHom_map, Category.assoc]
      rw [← cancel_epi (eqToHom (congrArg F.obj (hi y)))]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% nat]
      simp
    · refine NatTrans.ext (funext fun x => ?_)
      change F.map _ ≫ τ.app _ ≫ G.map _ = τ.app x
      rw [app_eq_of_reflTransGen ρ τ (hconn x)]

include hi in
/-- If `ρ` has a section `i`, precomposition with `ρ` is faithful. -/
theorem whiskeringLeft_faithful_of_retraction : ((whiskeringLeft C D X).obj ρ).Faithful where
  map_injective {F G} a b h := by
    refine NatTrans.ext (funext fun y => ?_)
    have key (c : F ⟶ G) :
        c.app y = F.map (eqToHom (hi y).symm) ≫ c.app (ρ.obj (i.obj y)) ≫
          G.map (eqToHom (hi y)) := by
      rw [c.naturality_assoc, ← G.map_comp, eqToHom_trans, eqToHom_refl, G.map_id,
        Category.comp_id]
    rw [key a, key b]
    have := NatTrans.congr_app h (i.obj y)
    simp only [whiskeringLeft_obj_map, whiskerLeft_app] at this
    rw [this]

end Retraction

lemma rho_toInt (n m : ℕ) (x : Sub m) :
    toInt ((rho n m).obj x).val = max (-(n : ℤ)) (min n (toInt x.val)) := rfl

/-- Adjacent integers are comparable in `Φ`. -/
lemma le_or_le_succ (a : ℤ) : of a ≤ of (a + 1) ∨ of (a + 1) ≤ of a := by
  rcases Int.emod_two_eq_zero_or_one a with hr | hr
  · exact Or.inl (Or.inr ⟨⟨a / 2, (by simp only [toInt_of]; omega)⟩, Or.inl rfl⟩)
  · exact Or.inr (Or.inr ⟨⟨a / 2 + 1, (by simp only [toInt_of]; omega)⟩, Or.inr (by simp)⟩)

/-- An object of `Φ_m` given by an integer. -/
def subMk (m : ℕ) (a : ℤ) (h1 : -(m : ℤ) ≤ a) (h2 : a ≤ m) : Sub m :=
  ⟨of a, h1, h2⟩

lemma rho_subMk {n m : ℕ} (a : ℤ) (h1 : -(m : ℤ) ≤ a) (h2 : a ≤ m) :
    (rho n m).obj (subMk m a h1 h2) = ⟨of (max (-(n : ℤ)) (min n a)), clamp_mem n (of a)⟩ :=
  rfl

lemma subMk_eq {m : ℕ} {a b : ℤ} (h1 : -(m : ℤ) ≤ a) (h2 : a ≤ m) (h1' : -(m : ℤ) ≤ b)
    (h2' : b ≤ m) (h : a = b) : subMk m a h1 h2 = subMk m b h1' h2' := by
  subst h
  rfl

lemma step_succ {n m : ℕ} (a : ℤ) (h1 : -(m : ℤ) ≤ a) (h2 : a + 1 ≤ m)
    (hρ : max (-(n : ℤ)) (min n a) = max (-(n : ℤ)) (min n (a + 1))) :
    SameFibreStep (rho n m) (subMk m a h1 (by omega)) (subMk m (a + 1) (by omega) h2) := by
  exact ⟨le_or_le_succ a, Subtype.ext (congrArg of hρ)⟩

/-- Each object of `Φ_m` is joined to `ρ_{n,m}` of itself inside its fibre. -/
lemma reflTransGen_rho {n m : ℕ} (h : n ≤ m) (x : Sub m) :
    Relation.ReflTransGen (SameFibreStep (rho n m)) x ((subIncl h).obj ((rho n m).obj x)) := by
  obtain ⟨xv, hx⟩ := x
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, of a = xv := ⟨toInt xv, rfl⟩
  have hx1 : -(m : ℤ) ≤ a := hx.1
  have hx2 : a ≤ m := hx.2
  change Relation.ReflTransGen _ (subMk m a hx1 hx2)
    (subMk m (max (-(n : ℤ)) (min n a)) (by omega) (by omega))
  -- Walk from `a` to its clamp one step at a time.
  have up : ∀ k : ℕ, ∀ b : ℤ, ∀ (hb1 : -(m : ℤ) ≤ b) (hb2 : b ≤ m), b = n + k →
      Relation.ReflTransGen (SameFibreStep (rho n m)) (subMk m b hb1 hb2)
        (subMk m n (by omega) (by omega)) := by
    intro k
    induction k with
    | zero =>
      intro b hb1 hb2 hb
      rw [subMk_eq hb1 hb2 (by omega) (by omega) (by omega : b = n)]
    | succ k ih =>
      intro b hb1 hb2 hb
      push_cast at hb
      refine Relation.ReflTransGen.head ?_ (ih (b - 1) (by omega) (by omega) (by omega))
      have := step_succ (n := n) (m := m) (b - 1) (by omega) (by omega) (by omega)
      rw [subMk_eq (a := b - 1 + 1) (b := b) (by omega) (by omega) hb1 hb2 (by omega)] at this
      exact ⟨this.1.symm, this.2.symm⟩
  have down : ∀ k : ℕ, ∀ b : ℤ, ∀ (hb1 : -(m : ℤ) ≤ b) (hb2 : b ≤ m), b = -n - k →
      Relation.ReflTransGen (SameFibreStep (rho n m)) (subMk m b hb1 hb2)
        (subMk m (-n) (by omega) (by omega)) := by
    intro k
    induction k with
    | zero =>
      intro b hb1 hb2 hb
      rw [subMk_eq hb1 hb2 (by omega) (by omega) (by omega : b = -n)]
    | succ k ih =>
      intro b hb1 hb2 hb
      push_cast at hb
      refine Relation.ReflTransGen.head ?_ (ih (b + 1) (by omega) (by omega) (by omega))
      exact step_succ (n := n) (m := m) b hb1 (by omega) (by omega)
  by_cases h1 : (n : ℤ) ≤ a
  · have e : max (-(n : ℤ)) (min n a) = n := by omega
    rw [subMk_eq (b := (n : ℤ)) (by omega) (by omega) (by omega) (by omega) e]
    exact up (a - n).toNat a hx1 hx2 (by omega)
  · by_cases h2 : a ≤ -(n : ℤ)
    · have e : max (-(n : ℤ)) (min n a) = -n := by omega
      rw [subMk_eq (b := -(n : ℤ)) (by omega) (by omega) (by omega) (by omega) e]
      exact down (-n - a).toNat a hx1 hx2 (by omega)
    · have e : max (-(n : ℤ)) (min n a) = a := by omega
      rw [subMk_eq (b := a) (by omega) (by omega) hx1 hx2 e]

/-- The degeneracy functor `Hom(Φ_n, X) → Hom(Φ_m, X)` of p. 3 is full. -/
@[montpellier "157-2, 3"]
theorem degeneracy_full {n m : ℕ} (h : n ≤ m) (X : Type*) [Category X] :
    ((whiskeringLeft (Sub m) (Sub n) X).obj (rho n m)).Full :=
  whiskeringLeft_full_of_retraction (rho n m) (subIncl h) (rho_subIncl h) (reflTransGen_rho h)

/-- The degeneracy functor `Hom(Φ_n, X) → Hom(Φ_m, X)` of p. 3 is faithful. -/
@[montpellier "157-2, 3"]
theorem degeneracy_faithful {n m : ℕ} (h : n ≤ m) (X : Type*) [Category X] :
    ((whiskeringLeft (Sub m) (Sub n) X).obj (rho n m)).Faithful :=
  whiskeringLeft_faithful_of_retraction (rho n m) (subIncl h) (rho_subIncl h)

/-! ### Monotone maps between the `Φ_n` (pp. 5, 18, 20) -/

/-- The source `{-k}` of `Φ_k`. -/
def src (k : ℕ) : Sub k :=
  ⟨of (-(k : ℤ)), (show -(k : ℤ) ≤ -(k : ℤ) from le_rfl), (show -(k : ℤ) ≤ k by omega)⟩

/-- The target `{k}` of `Φ_k`. -/
def tgt (k : ℕ) : Sub k :=
  ⟨of (k : ℤ), (show -(k : ℤ) ≤ k by omega), (show (k : ℤ) ≤ k from le_rfl)⟩

/-- The object of `Φ_k` nearest to the integer `j`. -/
def pt (k : ℕ) (j : ℤ) : Sub k := ⟨clamp k (of j), clamp_mem k (of j)⟩

lemma toInt_pt (k : ℕ) (j : ℤ) : toInt (pt k j).val = max (-(k : ℤ)) (min k j) := rfl

lemma pt_val {k : ℕ} (x : Sub k) : pt k (toInt x.val) = x :=
  Subtype.ext (clamp_of_mem k x.val x.property)

lemma pt_eq_of_toInt_eq {k : ℕ} (j : ℤ) (x : Sub k) (h : max (-(k : ℤ)) (min k j) = toInt x.val) :
    pt k j = x :=
  Subtype.ext (congrArg of h)

/-- Comparable objects of `Φ` have integers at distance at most `1`. -/
lemma toInt_le_of_le {a b : Phi} (h : a ≤ b) : toInt a - 1 ≤ toInt b ∧ toInt b ≤ toInt a + 1 := by
  rcases h with h | ⟨_, h | h⟩ <;> omega

lemma pt_comparable (k : ℕ) (j : ℤ) : pt k j ≤ pt k (j + 1) ∨ pt k (j + 1) ≤ pt k j :=
  (le_or_le_succ j).imp (fun h => clamp_monotone k h) (fun h => clamp_monotone k h)

/-- The integer of the image of `pt k j`. -/
def trace {k l : ℕ} (f : Sub k → Sub l) (j : ℤ) : ℤ := toInt (f (pt k j)).val

lemma trace_step {k l : ℕ} {f : Sub k → Sub l} (hf : Monotone f) (j : ℤ) :
    trace f j - 1 ≤ trace f (j + 1) ∧ trace f (j + 1) ≤ trace f j + 1 := by
  unfold trace
  rcases pt_comparable k j with h | h
  · exact toInt_le_of_le (hf h)
  · have := toInt_le_of_le (hf h)
    omega

lemma trace_bound {k l : ℕ} {f : Sub k → Sub l} (hf : Monotone f) (j : ℤ) (i : ℕ) :
    trace f (j + i) ≤ trace f j + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := trace_step hf (j + i)
    push_cast
    rw [← add_assoc]
    omega

/-- NB of the Lemme of p. 18: there is a functor `Φ_k → Φ_l` sending source to source and
target to target iff `k ≥ l`. -/
@[montpellier "157-2, 18"]
theorem exists_srcTgt_iff (k l : ℕ) :
    (∃ f : Sub k →o Sub l, f (src k) = src l ∧ f (tgt k) = tgt l) ↔ l ≤ k := by
  constructor
  · rintro ⟨f, hs, ht⟩
    have h1 : trace f (-(k : ℤ)) = -(l : ℤ) := by
      unfold trace
      rw [show pt k (-(k : ℤ)) = src k from pt_eq_of_toInt_eq _ _ (by
        change _ = -(k : ℤ); omega), hs]
      rfl
    have h2 : trace f (-(k : ℤ) + ((2 * k : ℕ) : ℤ)) = l := by
      unfold trace
      rw [show pt k (-(k : ℤ) + ((2 * k : ℕ) : ℤ)) = tgt k from pt_eq_of_toInt_eq _ _ (by
        change _ = (k : ℤ); omega), ht]
      rfl
    have := trace_bound f.monotone (-(k : ℤ)) (2 * k)
    omega
  · intro h
    refine ⟨⟨fun x => ⟨clamp l x.val, clamp_mem l x.val⟩, fun _ _ hab => clamp_monotone l hab⟩,
      Subtype.ext ?_, Subtype.ext ?_⟩
    · change of (max (-(l : ℤ)) (min l (-(k : ℤ)))) = of (-(l : ℤ))
      congr 1
      omega
    · change of (max (-(l : ℤ)) (min l (k : ℤ))) = of (l : ℤ)
      congr 1
      omega

/-- The symmetry `{i} ↦ {-i}` as an automorphism of `Φ_n` (p. 5). -/
@[montpellier "157-2, 5"]
def negIso (n : ℕ) : Sub n ≃o Sub n where
  toFun x := ⟨neg x.val, (by rw [toInt_neg]; have := x.property; omega),
    (by rw [toInt_neg]; have := x.property; omega)⟩
  invFun x := ⟨neg x.val, (by rw [toInt_neg]; have := x.property; omega),
    (by rw [toInt_neg]; have := x.property; omega)⟩
  left_inv x := Subtype.ext (neg_neg x.val)
  right_inv x := Subtype.ext (neg_neg x.val)
  map_rel_iff' {a b} := neg_le_neg_iff a.val b.val

lemma trace_injective {n : ℕ} (σ : Sub n ≃o Sub n) {j j' : ℤ} (h1 : -(n : ℤ) ≤ j)
    (h2 : j ≤ n) (h1' : -(n : ℤ) ≤ j') (h2' : j' ≤ n) (h : trace σ j = trace σ j') : j = j' := by
  have e : σ (pt n j) = σ (pt n j') := by
    apply Subtype.ext
    rw [← of_toInt (σ (pt n j)).val, ← of_toInt (σ (pt n j')).val]
    exact congrArg of h
  have := congrArg (fun x : Sub n => toInt x.val) (σ.injective e)
  simp only [toInt_pt] at this
  omega

lemma trace_range {n : ℕ} (σ : Sub n ≃o Sub n) (j : ℤ) :
    -(n : ℤ) ≤ trace σ j ∧ trace σ j ≤ n :=
  (σ (pt n j)).property

/-- An automorphism of `Φ_n` going up from the source is the identity. -/
lemma orderIso_eq_self_of_step {n : ℕ} (σ : Sub n ≃o Sub n)
    (hs : trace σ (-(n : ℤ) + 1) = trace σ (-(n : ℤ)) + 1) (x : Sub n) : σ x = x := by
  have mono := σ.monotone
  -- `P i`: `trace σ (-n + i) = trace σ (-n) + i`
  have key : ∀ i : ℕ, i + 1 ≤ 2 * n →
      trace σ (-(n : ℤ) + i) = trace σ (-(n : ℤ)) + i ∧
      trace σ (-(n : ℤ) + i + 1) = trace σ (-(n : ℤ)) + i + 1 := by
    intro i
    induction i with
    | zero =>
      intro _
      constructor
      · simp
      · simpa using hs
    | succ i ih =>
      intro hi
      obtain ⟨_, h1⟩ := ih (by omega)
      refine ⟨by push_cast; rw [← add_assoc, ← add_assoc]; exact h1, ?_⟩
      have st := trace_step mono (-(n : ℤ) + i + 1)
      have ne1 : trace σ (-(n : ℤ) + i + 1 + 1) ≠ trace σ (-(n : ℤ) + i + 1) := fun h =>
        absurd (trace_injective σ (by omega) (by omega) (by omega) (by omega) h) (by omega)
      have ne2 : trace σ (-(n : ℤ) + i + 1 + 1) ≠ trace σ (-(n : ℤ) + i) := fun h =>
        absurd (trace_injective σ (by omega) (by omega) (by omega) (by omega) h) (by omega)
      have h0 := (ih (by omega)).1
      push_cast
      rw [show -(n : ℤ) + (i + 1) + 1 = -(n : ℤ) + i + 1 + 1 by omega]
      omega
  have hn : 1 ≤ n ∨ n = 0 := by omega
  rcases hn with hn | rfl
  · have hend := (key (2 * n - 1) (by omega)).2
    have r := trace_range σ (-(n : ℤ) + ((2 * n - 1 : ℕ) : ℤ) + 1)
    have r0 := trace_range σ (-(n : ℤ))
    have hlow : trace σ (-(n : ℤ)) = -(n : ℤ) := by
      have : ((2 * n - 1 : ℕ) : ℤ) = 2 * n - 1 := by omega
      omega
    obtain ⟨xv, hx⟩ := x
    have hxv := hx
    obtain ⟨a, rfl⟩ : ∃ a : ℤ, of a = xv := ⟨toInt xv, rfl⟩
    rw [toInt_of] at hxv
    obtain ⟨i, hi⟩ : ∃ i : ℕ, a = -(n : ℤ) + i := ⟨(a + n).toNat, by omega⟩
    have hpt : pt n a = ⟨of a, hx⟩ := pt_eq_of_toInt_eq _ _ (by rw [toInt_of]; omega)
    have ht : trace σ a = a := by
      rcases Nat.lt_or_ge i (2 * n) with hi' | hi'
      · rw [hi, (key i (by omega)).1]; omega
      · have := (key (2 * n - 1) (by omega)).2
        rw [hi, show -(n : ℤ) + (i : ℤ) = -(n : ℤ) + ((2 * n - 1 : ℕ) : ℤ) + 1 by omega, this]
        omega
    have e : σ (pt n a) = pt n a := Subtype.ext (by
      rw [← of_toInt (σ (pt n a)).val]
      change of (trace σ a) = _
      rw [ht, hpt])
    calc σ ⟨of a, hx⟩ = σ (pt n a) := by rw [hpt]
      _ = pt n a := e
      _ = ⟨of a, hx⟩ := hpt
  · apply Subtype.ext
    have h1 := (σ x).property
    have h2 := x.property
    rw [← of_toInt (σ x).val, ← of_toInt x.val]
    congr 1
    omega

/-- The parenthesis of p. 5: an automorphism of `Φ_n` is the identity or the symmetry
`{i} ↦ {-i}`. -/
@[montpellier "157-2, 5"]
theorem orderIso_eq_id_or_neg {n : ℕ} (σ : Sub n ≃o Sub n) :
    (∀ x, σ x = x) ∨ (∀ x, σ x = negIso n x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left
    intro x
    apply Subtype.ext
    have h1 := (σ x).property
    have h2 := x.property
    rw [← of_toInt (σ x).val, ← of_toInt x.val]
    congr 1
    omega
  · have st := trace_step σ.monotone (-(n : ℤ))
    have ne : trace σ (-(n : ℤ) + 1) ≠ trace σ (-(n : ℤ)) := fun h =>
      absurd (trace_injective σ (by omega) (by omega) (by omega) (by omega) h) (by omega)
    by_cases hs : trace σ (-(n : ℤ) + 1) = trace σ (-(n : ℤ)) + 1
    · exact Or.inl (orderIso_eq_self_of_step σ hs)
    · right
      have hs' : trace (σ.trans (negIso n)) (-(n : ℤ) + 1) =
          trace (σ.trans (negIso n)) (-(n : ℤ)) + 1 := by
        change -trace σ _ = -trace σ _ + 1
        omega
      intro x
      have h := orderIso_eq_self_of_step (σ.trans (negIso n)) hs' x
      apply Subtype.ext
      have := congrArg (fun y : Sub n => neg y.val) h
      change neg (neg (σ x).val) = neg x.val at this
      rw [neg_neg] at this
      exact this

/-- **Lemme (immédiat)** of p. 20: an automorphism of `Φ_l` fixing the source is the
identity. -/
@[montpellier "157-2, 20"]
theorem orderIso_eq_self_of_src {l : ℕ} (σ : Sub l ≃o Sub l) (h : σ (src l) = src l) (x : Sub l) :
    σ x = x := by
  rcases orderIso_eq_id_or_neg σ with h' | h'
  · exact h' x
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · rcases orderIso_eq_id_or_neg σ with h'' | _
      · exact h'' x
      · apply Subtype.ext
        have h1 := (σ x).property
        have h2 := x.property
        rw [← of_toInt (σ x).val, ← of_toInt x.val]
        congr 1
        omega
    · have := congrArg (fun y : Sub l => toInt y.val) ((h' (src l)).symm.trans h)
      change -toInt (of (-(l : ℤ))) = toInt (of (-(l : ℤ))) at this
      rw [toInt_of] at this
      omega

/-- **Lemme (immédiat)** of p. 20, with the target. -/
@[montpellier "157-2, 20"]
theorem orderIso_eq_self_of_tgt {l : ℕ} (σ : Sub l ≃o Sub l) (h : σ (tgt l) = tgt l) (x : Sub l) :
    σ x = x := by
  rcases orderIso_eq_id_or_neg σ with h' | h'
  · exact h' x
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · apply Subtype.ext
      have h1 := (σ x).property
      have h2 := x.property
      rw [← of_toInt (σ x).val, ← of_toInt x.val]
      congr 1
      omega
    · have := congrArg (fun y : Sub l => toInt y.val) ((h' (tgt l)).symm.trans h)
      change -toInt (of (l : ℤ)) = toInt (of (l : ℤ)) at this
      rw [toInt_of] at this
      omega

end Phi

end Grothendieck.Folder157
