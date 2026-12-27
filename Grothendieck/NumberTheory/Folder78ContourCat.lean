/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Programme
import Grothendieck.Attr

/-!
# Folder 78, pages 54–55: contours and admissible `𝔊₁`-sets

Pages 54–55 of folder 78 (transcription `transcripts/78/batch-03.fr.tex`) define a combinatorial
contour `(S, A, R)`: `R ⊂ S × A` with `R → A` and `R → S` of degree `2`. On the flags `R` there
are two fixed-point-free involutions: `σ₁` (the other flag at the same vertex, `R/σ₁ ≃ S`) and
`σ₀` (the other flag along the same edge, `R/σ₀ ≃ A`). So `R` is a set acted on by
`𝔊₁ = ⟨σ₀, σ₁ | σ₀² = σ₁² = 1⟩`, and it is *admissible*: `σ₀`, `σ₁` have no fixed point and
`σ₀x ≠ σ₁x`. The Proposition of p. 55 says that this functor is an equivalence of categories
(« c'est une tautologie »). The page numbers are those of the archive (our transcription).

The page does not say what the morphisms of contours are. We take pairs of maps `S → S'`,
`A → A'` that respect the incidence and are injective on the two flags at a vertex and on the two
flags along an edge (`Contour.Hom`). These are exactly the pairs whose map of flags commutes with
`σ₀` and `σ₁`. The morphisms of `𝔊₁`-sets are the equivariant maps. `𝔊₁ = D_∞` is
`Folder78Contours.G1` (mathlib's `DihedralGroup 0`, with `σ = σ₁`).

## Main results

* `functor`: the functor `(S, A, R) ↦ R`.
* `functor` is faithful and full (`preimage`, `map_preimage`).
* `functor` is essentially surjective: an admissible `R` is the set of flags of `contourOf R`,
  whose vertices are `R/σ₁` and whose edges are `R/σ₀` (`isoContourOf`).
* `prop55`: the functor is an equivalence of categories.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 54–55.
-/

@[expose] public section

universe u

namespace Grothendieck.Folder78ContourCat

open CategoryTheory Folder78Contours Folder78Programme

/-! ## Two-element types -/

section Two

variable {T : Type*} (h : Nat.card T = 2)

/-- The other element of a two-element type. -/
noncomputable def oth (t : T) : T := ((Nat.card_eq_two_iff' t).1 h).exists.choose

theorem oth_ne (t : T) : oth h t ≠ t := ((Nat.card_eq_two_iff' t).1 h).exists.choose_spec

theorem eq_oth {t t' : T} (hne : t' ≠ t) : t' = oth h t :=
  ((Nat.card_eq_two_iff' t).1 h).unique hne (oth_ne h t)

include h in
theorem nonempty_of_card : Nonempty T := (Nat.card_pos_iff.1 (by omega)).1

end Two

/-! ## Combinatorial contours (p. 54) -/

/-- **Page 54, (1.).** A combinatorial contour `(S, A, R)`: sets `S` (vertices) and `A` (edges)
and a relation `R ⊂ S × A` (the flags, « repères ») such that `R → A` and `R → S` are of degree
`2`. A combinatorial polygon is a connected contour. -/
structure Contour where
  /-- The vertices. -/
  S : Type u
  /-- The edges. -/
  A : Type u
  /-- The incidence relation `R ⊂ S × A`. -/
  R : S → A → Prop
  /-- `R → A` is of degree `2`: every edge has two ends. -/
  deg_A : ∀ a, Nat.card {s // R s a} = 2
  /-- `R → S` is of degree `2`: every vertex is on two edges. -/
  deg_S : ∀ s, Nat.card {a // R s a} = 2

namespace Contour

variable (X : Contour.{u})

/-- A flag (« repère ») of a contour: an element of `R`. -/
@[ext]
structure Flag where
  /-- The vertex. -/
  s : X.S
  /-- The edge. -/
  a : X.A
  mem : X.R s a

variable {X}

/-- `σ₁`: the other flag with the same vertex (`R/σ₁ ≃ S`). -/
noncomputable def sv (x : X.Flag) : X.Flag :=
  ⟨x.s, (oth (X.deg_S x.s) ⟨x.a, x.mem⟩).val, (oth (X.deg_S x.s) ⟨x.a, x.mem⟩).property⟩

/-- `σ₀`: the other flag with the same edge (`R/σ₀ ≃ A`). -/
noncomputable def se (x : X.Flag) : X.Flag :=
  ⟨(oth (X.deg_A x.a) ⟨x.s, x.mem⟩).val, x.a, (oth (X.deg_A x.a) ⟨x.s, x.mem⟩).property⟩

theorem sv_s (x : X.Flag) : (sv x).s = x.s := rfl

theorem se_a (x : X.Flag) : (se x).a = x.a := rfl

theorem sv_ne (x : X.Flag) : sv x ≠ x := fun h =>
  oth_ne (X.deg_S x.s) ⟨x.a, x.mem⟩ (Subtype.ext (congrArg Flag.a h))

theorem se_ne (x : X.Flag) : se x ≠ x := fun h =>
  oth_ne (X.deg_A x.a) ⟨x.s, x.mem⟩ (Subtype.ext (congrArg Flag.s h))

/-- A flag with the same vertex as `x` is `x` or `σ₁x`. -/
theorem eq_sv {x y : X.Flag} (hs : y.s = x.s) (hne : y ≠ x) : y = sv x := by
  obtain ⟨s, a, m⟩ := y
  subst hs
  refine Flag.ext rfl (congrArg Subtype.val (eq_oth (X.deg_S x.s) (t' := ⟨a, m⟩) fun h => ?_))
  exact hne (Flag.ext rfl (congrArg Subtype.val h))

/-- A flag with the same edge as `x` is `x` or `σ₀x`. -/
theorem eq_se {x y : X.Flag} (ha : y.a = x.a) (hne : y ≠ x) : y = se x := by
  obtain ⟨s, a, m⟩ := y
  subst ha
  refine Flag.ext (congrArg Subtype.val (eq_oth (X.deg_A x.a) (t' := ⟨s, m⟩) fun h => ?_)) rfl
  exact hne (Flag.ext (congrArg Subtype.val h) rfl)

theorem sv_sv (x : X.Flag) : sv (sv x) = x :=
  (eq_sv (x := sv x) (y := x) rfl (sv_ne x).symm).symm

theorem se_se (x : X.Flag) : se (se x) = x :=
  (eq_se (x := se x) (y := x) rfl (se_ne x).symm).symm

theorem se_ne_sv (x : X.Flag) : se x ≠ sv x := fun h =>
  sv_ne x (Flag.ext rfl (by rw [← h, se_a]))

/-- `σ₁` as a permutation of the flags. -/
noncomputable def svP : Equiv.Perm X.Flag := Function.Involutive.toPerm sv sv_sv

/-- `σ₀` as a permutation of the flags. -/
noncomputable def seP : Equiv.Perm X.Flag := Function.Involutive.toPerm se se_se

theorem svP_mul_self : (svP : Equiv.Perm X.Flag) * svP = 1 := Equiv.ext sv_sv

theorem seP_mul_self : (seP : Equiv.Perm X.Flag) * seP = 1 := Equiv.ext se_se

variable (X) in
/-- The action of `𝔊₁ = ⟨σ₀, σ₁⟩` on the flags. -/
noncomputable def act : G1 →* Equiv.Perm X.Flag := liftD svP seP svP_mul_self seP_mul_self

noncomputable instance : MulAction G1 X.Flag := MulAction.compHom _ X.act

theorem smul_def (g : G1) (x : X.Flag) : g • x = X.act g x := rfl

theorem σ_smul (x : X.Flag) : σ • x = sv x := by
  rw [smul_def, act, liftD_σ]; rfl

theorem σ₀_smul (x : X.Flag) : σ₀ • x = se x := by
  rw [smul_def, act, liftD_σ₀]; rfl

/-- The flags of a contour form an admissible `𝔊₁`-set. -/
theorem admissible : Admissible X.Flag := fun x => by
  rw [σ_smul, σ₀_smul]
  exact ⟨sv_ne x, se_ne x, se_ne_sv x⟩

/-- **Morphisms of contours.** Maps `S → S'`, `A → A'` respecting the incidence and injective on
the two flags at a vertex and on the two flags along an edge; equivalently, the induced map of
flags commutes with `σ₀` and `σ₁`. -/
@[ext]
structure Hom (X Y : Contour.{u}) where
  /-- The map of vertices. -/
  fS : X.S → Y.S
  /-- The map of edges. -/
  fA : X.A → Y.A
  map_R : ∀ s a, X.R s a → Y.R (fS s) (fA a)
  inj_S : ∀ s a a', X.R s a → X.R s a' → fA a = fA a' → a = a'
  inj_A : ∀ a s s', X.R s a → X.R s' a → fS s = fS s' → s = s'

instance : Category Contour.{u} where
  Hom := Hom
  id X := ⟨id, id, fun _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
  comp f g := ⟨g.fS ∘ f.fS, g.fA ∘ f.fA, fun s a h => g.map_R _ _ (f.map_R s a h),
    fun s a a' h h' e => f.inj_S s a a' h h'
      (g.inj_S _ _ _ (f.map_R _ _ h) (f.map_R _ _ h') e),
    fun a s s' h h' e => f.inj_A a s s' h h'
      (g.inj_A _ _ _ (f.map_R _ _ h) (f.map_R _ _ h') e)⟩

@[ext]
theorem hom_ext {X Y : Contour.{u}} {f g : X ⟶ Y} (h1 : Hom.fS f = Hom.fS g)
    (h2 : Hom.fA f = Hom.fA g) : f = g :=
  Hom.ext h1 h2

end Contour

/-! ## Admissible `𝔊₁`-sets (p. 54) -/

/-- An equivariant map between `𝔊₁`-sets which commutes with `σ = σ₁` and `σ₀` commutes with all
of `𝔊₁`. -/
theorem equivariant_of {R R' : Type*} [MulAction G1 R] [MulAction G1 R'] (f : R → R')
    (h1 : ∀ x, f (σ • x) = σ • f x) (h0 : ∀ x, f (σ₀ • x) = σ₀ • f x) (g : G1) (x : R) :
    f (g • x) = g • f x := by
  let H : Subgroup G1 :=
    { carrier := {g | ∀ x, f (g • x) = g • f x}
      mul_mem' := fun {a b} ha hb x => by
        rw [mul_smul, ha (b • x), hb x, mul_smul]
      one_mem' := fun x => by rw [one_smul, one_smul]
      inv_mem' := fun {a} ha x => by
        rw [eq_inv_smul_iff, ← ha (a⁻¹ • x), smul_inv_smul] }
  have hσ : σ ∈ H := h1
  have hσ₀ : σ₀ ∈ H := h0
  have hu : ∀ k : ℤ, ρ k ∈ H := fun k => by
    have : ρ k = (σ * σ₀) ^ k := by rw [← u_eq, u, ρ_zpow, one_mul]
    rw [this]
    exact H.zpow_mem (H.mul_mem hσ hσ₀) k
  suffices g ∈ H from this x
  rcases G1_cases g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact hu k
  · have : τ k = σ * ρ k := by rw [σ, τ_mul_ρ, zero_add]
    rw [this]
    exact H.mul_mem hσ (hu k)

/-- **Page 54.** The category of admissible `𝔊₁`-sets: `σ₀`, `σ₁` act without fixed point and
`σ₀x ≠ σ₁x`; the morphisms are the `𝔊₁`-equivariant maps. -/
structure AdmSet where
  /-- The underlying set (the flags). -/
  R : Type u
  [act : MulAction G1 R]
  adm : Admissible R

attribute [instance] AdmSet.act

instance : Category AdmSet.{u} where
  Hom X Y := X.R →[G1] Y.R
  id X := MulActionHom.id G1
  comp f g := g.comp f

instance {X Y : AdmSet.{u}} : FunLike (X ⟶ Y) X.R Y.R :=
  inferInstanceAs (FunLike (X.R →[G1] Y.R) X.R Y.R)

theorem AdmSet.map_smul {X Y : AdmSet.{u}} (f : X ⟶ Y) (g : G1) (x : X.R) : f (g • x) = g • f x :=
  MulActionHom.map_smul (f : X.R →[G1] Y.R) g x

@[ext]
theorem AdmSet.hom_ext {X Y : AdmSet.{u}} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  MulActionHom.ext h

/-! ## The functor (pp. 54–55) -/

namespace Contour

/-- The map of flags induced by a morphism of contours. -/
def Hom.flag {X Y : Contour.{u}} (f : X ⟶ Y) (x : X.Flag) : Y.Flag :=
  ⟨f.fS x.s, f.fA x.a, f.map_R _ _ x.mem⟩

theorem Hom.flag_sv {X Y : Contour.{u}} (f : X ⟶ Y) (x : X.Flag) :
    f.flag (sv x) = sv (f.flag x) := by
  refine eq_sv rfl fun h => sv_ne x ?_
  refine Flag.ext rfl (f.inj_S _ _ _ (sv x).mem x.mem (congrArg Flag.a h))

theorem Hom.flag_se {X Y : Contour.{u}} (f : X ⟶ Y) (x : X.Flag) :
    f.flag (se x) = se (f.flag x) := by
  refine eq_se rfl fun h => se_ne x ?_
  refine Flag.ext (f.inj_A _ _ _ (se x).mem x.mem (congrArg Flag.s h)) rfl

end Contour

open Contour

/-- **Pages 54–55.** The functor `(S, A, R) ↦ R` from combinatorial contours to admissible
`𝔊₁`-sets. -/
noncomputable def functor : Contour.{u} ⥤ AdmSet.{u} where
  obj X := ⟨X.Flag, admissible⟩
  map f :=
    { toFun := f.flag
      map_smul' := equivariant_of f.flag
        (fun x => by rw [σ_smul, σ_smul, Hom.flag_sv])
        (fun x => by rw [σ₀_smul, σ₀_smul, Hom.flag_se]) }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem functor_map_apply {X Y : Contour.{u}} (f : X ⟶ Y) (x : X.Flag) :
    functor.map f x = f.flag x := rfl

/-! ### Faithful and full -/

instance : functor.{u}.Faithful where
  map_injective {X Y} f g h := by
    have key : ∀ x : X.Flag, f.flag x = g.flag x := fun x => DFunLike.congr_fun h x
    refine hom_ext (funext fun s => ?_) (funext fun a => ?_)
    · obtain ⟨⟨a, m⟩⟩ := nonempty_of_card (X.deg_S s)
      exact congrArg Flag.s (key ⟨s, a, m⟩)
    · obtain ⟨⟨s, m⟩⟩ := nonempty_of_card (X.deg_A a)
      exact congrArg Flag.a (key ⟨s, a, m⟩)

section Full

variable {X Y : Contour.{u}} (φ : functor.obj X ⟶ functor.obj Y)

/-- A flag at the vertex `s`. -/
noncomputable def flagS (s : X.S) : X.Flag :=
  ⟨s, (nonempty_of_card (X.deg_S s)).some.val, (nonempty_of_card (X.deg_S s)).some.property⟩

/-- A flag along the edge `a`. -/
noncomputable def flagA (a : X.A) : X.Flag :=
  ⟨(nonempty_of_card (X.deg_A a)).some.val, a, (nonempty_of_card (X.deg_A a)).some.property⟩

/-- The equivariant map `φ` as a map of flags. -/
noncomputable def phi (x : X.Flag) : Y.Flag := φ x

theorem phi_sv (x : X.Flag) : phi φ (sv x) = sv (phi φ x) := by
  have h : phi φ (σ • x) = σ • phi φ x := AdmSet.map_smul φ σ x
  rwa [σ_smul, σ_smul] at h

theorem phi_se (x : X.Flag) : phi φ (se x) = se (phi φ x) := by
  have h : phi φ (σ₀ • x) = σ₀ • phi φ x := AdmSet.map_smul φ σ₀ x
  rwa [σ₀_smul, σ₀_smul] at h

theorem phi_s (x : X.Flag) : (phi φ x).s = (phi φ (flagS x.s)).s := by
  by_cases hx : x = flagS x.s
  · rw [← hx]
  · rw [eq_sv (x := flagS x.s) (y := x) rfl hx, phi_sv, sv_s]
    rfl

theorem phi_a (x : X.Flag) : (phi φ x).a = (phi φ (flagA x.a)).a := by
  by_cases hx : x = flagA x.a
  · rw [← hx]
  · rw [eq_se (x := flagA x.a) (y := x) rfl hx, phi_se, se_a]
    rfl

/-- The morphism of contours induced by an equivariant map of flags. -/
noncomputable def preimage : X ⟶ Y where
  fS s := (phi φ (flagS s)).s
  fA a := (phi φ (flagA a)).a
  map_R s a m := by
    have := (phi φ ⟨s, a, m⟩).mem
    rwa [phi_s, phi_a] at this
  inj_S s a a' m m' e := by
    by_contra hne
    have h : (⟨s, a', m'⟩ : X.Flag) = sv ⟨s, a, m⟩ :=
      eq_sv rfl fun h => hne (congrArg Flag.a h).symm
    refine sv_ne (phi φ ⟨s, a, m⟩) ?_
    rw [← phi_sv, ← h]
    refine Contour.Flag.ext ?_ ?_
    · rw [phi_s φ ⟨s, a', m'⟩, phi_s φ ⟨s, a, m⟩]
    · rw [phi_a φ ⟨s, a', m'⟩, phi_a φ ⟨s, a, m⟩]
      exact e.symm
  inj_A a s s' m m' e := by
    by_contra hne
    have h : (⟨s', a, m'⟩ : X.Flag) = se ⟨s, a, m⟩ :=
      eq_se rfl fun h => hne (congrArg Flag.s h).symm
    refine se_ne (phi φ ⟨s, a, m⟩) ?_
    rw [← phi_se, ← h]
    refine Contour.Flag.ext ?_ ?_
    · rw [phi_s φ ⟨s', a, m'⟩, phi_s φ ⟨s, a, m⟩]
      exact e.symm
    · rw [phi_a φ ⟨s', a, m'⟩, phi_a φ ⟨s, a, m⟩]

theorem map_preimage : functor.map (preimage φ) = φ := by
  refine AdmSet.hom_ext fun x => ?_
  change (preimage φ).flag x = phi φ x
  exact Contour.Flag.ext (phi_s φ x).symm (phi_a φ x).symm

end Full

instance : functor.{u}.Full where
  map_surjective φ := ⟨preimage φ, map_preimage φ⟩

/-! ### Essentially surjective -/

section EssSurj

variable {R : Type u} [MulAction G1 R]

theorem smul_smul_self {t : G1} (ht : t * t = 1) (x : R) : t • t • x = x := by
  rw [smul_smul, ht, one_smul]

/-- The orbits of an involution `t`. -/
def rel (t : G1) (ht : t * t = 1) : Setoid R where
  r x y := y = x ∨ y = t • x
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun {x y} h => by
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (smul_smul_self ht x).symm
      trans := fun {x y z} h h' => by
        rcases h with rfl | rfl <;> rcases h' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (smul_smul_self ht x) }

theorem σ₀_mul_σ₀ : σ₀ * σ₀ = 1 := mul_eq_one_iff_eq_inv.2 σ₀_inv.symm

/-- The fibres of `R → R/t` restricted to an orbit of `t'`. -/
theorem card_fibre {t t' : G1} (ht : t * t = 1) (ht' : t' * t' = 1)
    (h1 : ∀ x : R, t' • x ≠ x) (h2 : ∀ x : R, t' • x ≠ t • x) (x : R) :
    Nat.card {s : Quotient (rel t ht) //
      ∃ y : R, Quotient.mk _ y = s ∧ Quotient.mk (rel t' ht') y = Quotient.mk _ x} = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨⟨Quotient.mk _ x, x, rfl, rfl⟩,
    ⟨Quotient.mk _ (t' • x), t' • x, rfl, Quotient.sound (Or.inr (smul_smul_self ht' x).symm)⟩,
    fun h => ?_, Set.eq_univ_of_forall fun ⟨s, y, hy, hy'⟩ => ?_⟩
  · rcases Quotient.exact (congrArg Subtype.val h) with h | h
    · exact h1 x h
    · exact h2 x h
  · subst hy
    rcases Quotient.exact hy' with rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr (Set.mem_singleton_iff.2 (Subtype.ext ?_))
      exact Quotient.sound (Or.inl (smul_smul_self ht' y))

variable (Y : AdmSet.{u})

/-- **Page 54.** The contour of an admissible `𝔊₁`-set: `S = R/σ₁`, `A = R/σ₀`, `R → S × A`. -/
def contourOf : Contour.{u} where
  S := Quotient (rel (R := Y.R) σ σ_mul_σ)
  A := Quotient (rel (R := Y.R) σ₀ σ₀_mul_σ₀)
  R s a := ∃ x, Quotient.mk _ x = s ∧ Quotient.mk _ x = a
  deg_A a := by
    induction a using Quotient.ind with
    | _ x => exact card_fibre _ _ (fun x => (Y.adm x).2.1) (fun x => (Y.adm x).2.2) x
  deg_S s := by
    induction s using Quotient.ind with
    | _ x =>
      rw [← card_fibre σ₀_mul_σ₀ σ_mul_σ (fun x => (Y.adm x).1) (fun x => (Y.adm x).2.2.symm) x]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun a => exists_congr fun y => and_comm)

/-- The flag `(x mod σ₁, x mod σ₀)` of `contourOf Y`. -/
def toFlag (x : Y.R) : (contourOf Y).Flag := ⟨Quotient.mk _ x, Quotient.mk _ x, x, rfl, rfl⟩

theorem toFlag_injective : Function.Injective (toFlag Y) := fun x y h => by
  rcases Quotient.exact (congrArg Flag.s h) with h1 | h1 <;>
    rcases Quotient.exact (congrArg Flag.a h) with h0 | h0
  · exact h1.symm
  · exact h1.symm
  · exact h0.symm
  · exact absurd (h1.symm.trans h0) (Y.adm x).2.2.symm

theorem toFlag_surjective : Function.Surjective (toFlag Y) := fun ⟨_, _, y, hs, ha⟩ =>
  ⟨y, Contour.Flag.ext hs ha⟩

theorem toFlag_σ (x : Y.R) : toFlag Y (σ • x) = σ • toFlag Y x := by
  rw [σ_smul]
  refine eq_sv (Quotient.sound (Or.inr (smul_smul_self σ_mul_σ x).symm)) fun h => ?_
  rcases Quotient.exact (congrArg Flag.a h) with h | h
  · exact (Y.adm x).1 h.symm
  · have := congrArg (σ₀ • ·) h
    simp only [smul_smul_self σ₀_mul_σ₀] at this
    exact (Y.adm x).2.2 this

theorem toFlag_σ₀ (x : Y.R) : toFlag Y (σ₀ • x) = σ₀ • toFlag Y x := by
  rw [σ₀_smul]
  refine eq_se (Quotient.sound (Or.inr (smul_smul_self σ₀_mul_σ₀ x).symm)) fun h => ?_
  rcases Quotient.exact (congrArg Flag.s h) with h | h
  · exact (Y.adm x).2.1 h.symm
  · have := congrArg (σ • ·) h
    simp only [smul_smul_self σ_mul_σ] at this
    exact (Y.adm x).2.2 this.symm

/-- An admissible `𝔊₁`-set is isomorphic to the flags of its contour. -/
noncomputable def isoContourOf : functor.obj (contourOf Y) ≅ Y :=
  let e : Y.R ≃ (contourOf Y).Flag :=
    Equiv.ofBijective _ ⟨toFlag_injective Y, toFlag_surjective Y⟩
  have he : ∀ (g : G1) (x : Y.R), e (g • x) = g • e x :=
    equivariant_of (toFlag Y) (toFlag_σ Y) (toFlag_σ₀ Y)
  { hom := (⟨e.symm, fun g x => by
      rw [id, e.symm_apply_eq, he, e.apply_symm_apply]⟩ : (contourOf Y).Flag →[G1] Y.R)
    inv := (⟨e, he⟩ : Y.R →[G1] (contourOf Y).Flag)
    hom_inv_id := AdmSet.hom_ext fun x => e.apply_symm_apply x
    inv_hom_id := AdmSet.hom_ext fun x => e.symm_apply_apply x }

end EssSurj

instance : functor.{u}.EssSurj where
  mem_essImage Y := ⟨contourOf Y, ⟨isoContourOf Y⟩⟩

/-- **Page 55, Prop.** The functor `(Contours comb.) ⟶ 𝔊₁-ens. « admissibles »`,
`(S, A, R) ↦ R`, is an equivalence of categories (« c'est une tautologie »). -/
@[montpellier "78, 55"]
theorem prop55 : functor.{u}.IsEquivalence where

end Grothendieck.Folder78ContourCat
