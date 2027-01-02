/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart05m
public import Buffalo.AlgebraicGeometry.AGPart05n
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 05: the projective line over an arbitrary base

`𝐏(𝒪_S²)` is the projective line over `S`: it is covered by two open subschemes, which represent the
functor `T ↦ Γ(T, 𝒪_T)` of the affine line over `S`, and which are glued along the open sets where
the coordinate is invertible by `γ ↦ 1 / γ`.

## References

* the Buffalo lectures on algebraic geometry (1973), 21 June 1973, video `thSz9ZHDK9o`,
  9:11:26 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian

universe u

namespace Buffalo.AG.Part05

noncomputable section

variable {S : Scheme.{u}} {T T' : Scheme.{u}} {t : T ⟶ S} {t' : T' ⟶ S}

theorem evalRing_comp {A : Type u} [CommRing A] (b : Spec (.of A) ⟶ T') (g : T' ⟶ T)
    (γ : Γ(T, ⊤)) : evalRing (b ≫ g) γ = evalRing b (g.appTop γ) := by
  have h : (b ≫ g).appTop ≫ (Scheme.ΓSpecIso (.of A)).hom =
      g.appTop ≫ b.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom := by
    rw [Scheme.Hom.comp_appTop, Category.assoc]
  exact ConcreteCategory.congr_hom h γ

/-- A global section which is a unit on every affine scheme over `T` is a unit. -/
theorem isUnit_of_evalRing (α : Γ(T, ⊤))
    (h : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T), IsUnit (evalRing b α)) :
    IsUnit α := by
  choose i hi using fun (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) =>
    (h A b).exists_right_inv
  obtain ⟨β, hβ⟩ := exists_section (T := T) i (by
    intro A B _ _ f b
    have h1 : evalRing (specRing f ≫ b) α * f (i A b) = 1 := by
      rw [← evalRing_apply f rfl, ← map_mul, hi, map_one]
    exact left_inv_eq_right_inv ((mul_comm _ _).trans h1) (hi B (specRing f ≫ b)))
  refine IsUnit.of_mul_eq_one β (section_ext fun A _ b => ?_)
  rw [map_mul, hβ, hi, map_one]

/-- The image of the section `e` is a basis of `𝓜_T / Ker v` if and only if `v(e)` is a unit. -/
theorem isBasisAt_toQuot {𝓜 : QCoh S} (v : QSurj 𝓜 t) (e : 𝓜.Sections) (A : Type u) [CommRing A]
    (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (hb : b ≫ t = s) :
    IsBasisAt e A s (v.toQuot.pt A b s hb) ↔ IsUnit (v.app A b s hb (e.val A s)) := by
  let N := (v.toQuot.pt A b s hb).toSubmodule
  have hval : ∀ c : Fin 1 → A, (N.mkQ ∘ₗ Fintype.linearCombination A
      fun _ : Fin 1 => e.val A s) c = N.mkQ (c 0 • e.val A s) := by
    intro c
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply, Fin.sum_univ_one]
  have heq : ∀ x y, N.mkQ x = N.mkQ y ↔ v.app A b s hb x = v.app A b s hb y := by
    intro x y
    refine (Submodule.Quotient.eq N).trans ((v.mem_toQuot A b s hb _).trans ?_)
    rw [map_sub, sub_eq_zero]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := v.surj A b s hb 1
    obtain ⟨c, hc⟩ := h.2 (N.mkQ x)
    rw [hval, heq, hx, map_smul, smul_eq_mul] at hc
    exact IsUnit.of_mul_eq_one (c 0) ((mul_comm _ _).trans hc)
  · intro h
    constructor
    · intro c c' hc
      rw [hval, hval, heq, map_smul, map_smul] at hc
      funext j
      rw [Subsingleton.elim j 0]
      exact h.mul_right_cancel hc
    · intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨d, hd⟩ := h.exists_left_inv
      refine ⟨fun _ => v.app A b s hb x * d, ?_⟩
      rw [hval, heq, map_smul, smul_eq_mul, mul_assoc, hd, mul_one]

variable (S) in
/-- The module `𝒪_S²`. -/
abbrev twoUnit : QCoh S := (QCoh.unit S).prod (QCoh.unit S)

/-- The sections `(1, 0)` and `(0, 1)` of `𝒪_S²`. -/
def twoSection : Fin 2 → (twoUnit S).Sections :=
  ![{ val := fun A _ _ => ((1 : A), (0 : A))
      res_val := fun f _ _ _ => Prod.ext (map_one f) (map_zero f) },
    { val := fun A _ _ => ((0 : A), (1 : A))
      res_val := fun f _ _ _ => Prod.ext (map_zero f) (map_one f) }]

/-- The epimorphism `(x, y) ↦ α x + β y` from `𝒪_T²` to `𝒪_T`, for two sections `α`, `β` of `𝒪_T`
which generate it. -/
def lineSurj (t : T ⟶ S) (α β : Γ(T, ⊤))
    (h : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T),
      ∃ p q : A, p * evalRing b α + q * evalRing b β = 1) : QSurj (twoUnit S) t where
  app A _ b _ _ :=
    { toFun := fun x : A × A => x.1 * evalRing b α + x.2 * evalRing b β
      map_add' := fun x y : A × A => by
        change (x.1 + y.1) * evalRing b α + (x.2 + y.2) * evalRing b β = _
        ring
      map_smul' := fun a (x : A × A) => by
        change (a * x.1) * evalRing b α + (a * x.2) * evalRing b β =
          a * (x.1 * evalRing b α + x.2 * evalRing b β)
        ring }
  app_res {A B} _ _ f b c hc s s' _ _ _ (x : A × A) := by
    change f x.1 * evalRing c α + f x.2 * evalRing c β =
      f (x.1 * evalRing b α + x.2 * evalRing b β)
    rw [map_add, map_mul, map_mul, evalRing_apply f hc, evalRing_apply f hc]
  surj A _ b _ _ a := by
    obtain ⟨p, q, hpq⟩ := h A b
    refine ⟨((a * p, a * q) : A × A), ?_⟩
    change (a * p) * evalRing b α + (a * q) * evalRing b β = a
    rw [mul_assoc, mul_assoc, ← mul_add, hpq, mul_one]

theorem lineSurj_app {α β : Γ(T, ⊤)} (h) (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T)
    (s : Spec (.of A) ⟶ S) (hb : b ≫ t = s) (x : A × A) :
    (lineSurj t α β h).app A b s hb x = x.1 * evalRing b α + x.2 * evalRing b β :=
  rfl

/-- Every epimorphism `𝒪_T² → 𝒪_T` is of the form `(x, y) ↦ α x + β y`. -/
theorem exists_eq_lineSurj (v : QSurj (twoUnit S) t) : ∃ α β h, v = lineSurj t α β h := by
  have hs : ∀ {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (b : Spec (.of A) ⟶ T),
      specRing f ≫ b ≫ t = (specRing f ≫ b) ≫ t := fun f b => (Category.assoc _ _ _).symm
  obtain ⟨α, hα⟩ := exists_section (T := T)
    (fun A _ b => v.app A b (b ≫ t) rfl ((1 : A), (0 : A))) fun f b =>
      (v.app_res f rfl rfl rfl (hs f b) _).symm.trans
        (congrArg (v.app _ _ _ rfl) (Prod.ext (map_one f) (map_zero f)))
  obtain ⟨β, hβ⟩ := exists_section (T := T)
    (fun A _ b => v.app A b (b ≫ t) rfl ((0 : A), (1 : A))) fun f b =>
      (v.app_res f rfl rfl rfl (hs f b) _).symm.trans
        (congrArg (v.app _ _ _ rfl) (Prod.ext (map_zero f) (map_one f)))
  have key : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (x : A × A),
      v.app A b (b ≫ t) rfl x = x.1 * evalRing b α + x.2 * evalRing b β := by
    intro A _ b x
    have h1 : v.app A b (b ≫ t) rfl (x.1 • ((1 : A), (0 : A)) + x.2 • ((0 : A), (1 : A)) : A × A) =
        x.1 * v.app A b (b ≫ t) rfl ((1 : A), (0 : A)) +
          x.2 * v.app A b (b ≫ t) rfl ((0 : A), (1 : A)) :=
      ((v.app A b (b ≫ t) rfl).map_add _ _).trans (congrArg₂ (· + ·)
        ((v.app A b (b ≫ t) rfl).map_smul _ _) ((v.app A b (b ≫ t) rfl).map_smul _ _))
    rw [hα, hβ, ← h1]
    refine congrArg (v.app A b (b ≫ t) rfl) (Prod.ext ?_ ?_)
    · change x.1 = x.1 * 1 + x.2 * 0
      rw [mul_one, mul_zero, add_zero]
    · change x.2 = x.1 * 0 + x.2 * 1
      rw [mul_one, mul_zero, zero_add]
  refine ⟨α, β, fun A _ b => ?_, QSurj.ext_app fun A _ b s hb x => ?_⟩
  · obtain ⟨x, hx⟩ := v.surj A b (b ≫ t) rfl 1
    exact ⟨Prod.fst (α := A) (β := A) x, Prod.snd (α := A) (β := A) x, (key A b x).symm.trans hx⟩
  · subst hb
    exact key A b x

/-- Two epimorphisms `𝒪_T² → 𝒪_T` with the same kernel are proportional. -/
theorem exists_unit_of_toQuot_eq {α β α' β' : Γ(T, ⊤)} {h h'}
    (e : (lineSurj t α β h).toQuot = (lineSurj t α' β' h').toQuot) :
    ∃ γ : (Γ(T, ⊤))ˣ, (γ : Γ(T, ⊤)) * α = α' ∧ (γ : Γ(T, ⊤)) * β = β' := by
  obtain ⟨γ, hγ, -⟩ := QSurj.existsUnique_smul e
  have h1 : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (x : A × A),
      evalRing b (γ : Γ(T, ⊤)) * (x.1 * evalRing b α + x.2 * evalRing b β) =
        x.1 * evalRing b α' + x.2 * evalRing b β' := fun A _ b x =>
    congrArg (fun w : QSurj (twoUnit S) t => w.app A b (b ≫ t) rfl x) hγ
  refine ⟨γ, section_ext fun A _ b => ?_, section_ext fun A _ b => ?_⟩
  · have h2 := h1 A b (1, 0)
    rwa [one_mul, zero_mul, add_zero, one_mul, zero_mul, add_zero, ← map_mul] at h2
  · have h2 := h1 A b (0, 1)
    rwa [one_mul, zero_mul, zero_add, one_mul, zero_mul, zero_add, ← map_mul] at h2

theorem gen_left (γ : Γ(T, ⊤)) (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) :
    ∃ p q : A, p * evalRing b 1 + q * evalRing b γ = 1 :=
  ⟨1, 0, by rw [map_one, one_mul, zero_mul, add_zero]⟩

theorem gen_right (γ : Γ(T, ⊤)) (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) :
    ∃ p q : A, p * evalRing b γ + q * evalRing b 1 = 1 :=
  ⟨0, 1, by rw [map_one, one_mul, zero_mul, zero_add]⟩

/-- The point `(1 : γ)`, for `i = 0`, or `(γ : 1)`, for `i = 1`, of the projective line. -/
def linePt (t : T ⟶ S) : Fin 2 → Γ(T, ⊤) → QSurj (twoUnit S) t
  | 0, γ => lineSurj t 1 γ (gen_left γ)
  | 1, γ => lineSurj t γ 1 (gen_right γ)

theorem linePt_comap (g : T' ⟶ T) (hg : g ≫ t = t') (i : Fin 2) (γ : Γ(T, ⊤)) :
    (linePt t i γ).comap g hg = linePt t' i (g.appTop γ) := by
  refine QSurj.ext_app fun A _ b s hb (x : A × A) => ?_
  match i with
  | 0 =>
    change x.1 * evalRing (b ≫ g) 1 + x.2 * evalRing (b ≫ g) γ =
      x.1 * evalRing b 1 + x.2 * evalRing b (g.appTop γ)
    rw [map_one, map_one, evalRing_comp]
  | 1 =>
    change x.1 * evalRing (b ≫ g) γ + x.2 * evalRing (b ≫ g) 1 =
      x.1 * evalRing b (g.appTop γ) + x.2 * evalRing b 1
    rw [map_one, map_one, evalRing_comp]

variable (t) in
/-- The quotients of `𝒪_T²` of which the section number `i` is a basis. -/
def InChart (i : Fin 2) (y : QFam (twoUnit S) 1 t) : Prop :=
  ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (hb : b ≫ t = s),
    IsBasisAt (twoSection i) A s (y.pt A b s hb)

theorem inChart_zero_iff {α β : Γ(T, ⊤)} (h) :
    InChart t 0 (lineSurj t α β h).toQuot ↔ IsUnit α := by
  have h1 : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
      (hb : b ≫ t = s), (lineSurj t α β h).app A b s hb ((twoSection 0).val A s) =
        evalRing b α := fun A _ b s hb => by
    change 1 * evalRing b α + 0 * evalRing b β = _
    rw [one_mul, zero_mul, add_zero]
  constructor
  · exact fun H => isUnit_of_evalRing α fun A _ b =>
      h1 A b _ rfl ▸ (isBasisAt_toQuot _ _ A b _ rfl).1 (H A b _ rfl)
  · intro hα A _ b s hb
    refine (isBasisAt_toQuot _ _ A b s hb).2 ?_
    rw [h1]
    exact hα.map (evalRing b)

theorem inChart_one_iff {α β : Γ(T, ⊤)} (h) :
    InChart t 1 (lineSurj t α β h).toQuot ↔ IsUnit β := by
  have h1 : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
      (hb : b ≫ t = s), (lineSurj t α β h).app A b s hb ((twoSection 1).val A s) =
        evalRing b β := fun A _ b s hb => by
    change 0 * evalRing b α + 1 * evalRing b β = _
    rw [one_mul, zero_mul, zero_add]
  constructor
  · exact fun H => isUnit_of_evalRing β fun A _ b =>
      h1 A b _ rfl ▸ (isBasisAt_toQuot _ _ A b _ rfl).1 (H A b _ rfl)
  · intro hβ A _ b s hb
    refine (isBasisAt_toQuot _ _ A b s hb).2 ?_
    rw [h1]
    exact hβ.map (evalRing b)

theorem inChart_linePt (i : Fin 2) (γ : Γ(T, ⊤)) : InChart t i (linePt t i γ).toQuot := by
  match i with
  | 0 => exact (inChart_zero_iff (gen_left γ)).2 isUnit_one
  | 1 => exact (inChart_one_iff (gen_right γ)).2 isUnit_one

theorem linePt_injective (i : Fin 2) : Function.Injective fun γ => (linePt t i γ).toQuot := by
  intro γ γ' e
  match i with
  | 0 =>
    obtain ⟨δ, h1, h2⟩ := exists_unit_of_toQuot_eq (h := gen_left γ) (h' := gen_left γ') e
    rwa [← mul_one (δ : Γ(T, ⊤)), h1, one_mul] at h2
  | 1 =>
    obtain ⟨δ, h1, h2⟩ := exists_unit_of_toQuot_eq (h := gen_right γ) (h' := gen_right γ') e
    rwa [← mul_one (δ : Γ(T, ⊤)), h2, one_mul] at h1

theorem exists_linePt (i : Fin 2) (y : QFam (twoUnit S) 1 t) (hy : InChart t i y) :
    ∃ γ, (linePt t i γ).toQuot = y := by
  obtain ⟨v, rfl⟩ := exists_qsurj_of_basis y (fun A _ _ s _ => (twoSection i).val A s)
    (fun f _ _ _ _ _ _ _ hs => (twoSection i).res_val f hs) hy
  obtain ⟨α, β, h, rfl⟩ := exists_eq_lineSurj v
  match i with
  | 0 =>
    obtain ⟨u, rfl⟩ := (inChart_zero_iff h).1 hy
    refine ⟨((u⁻¹ : (Γ(T, ⊤))ˣ) : Γ(T, ⊤)) * β, Eq.trans ?_ (QSurj.toQuot_smul u⁻¹ _)⟩
    refine congrArg QSurj.toQuot (QSurj.ext_app fun A _ b s hb (x : A × A) => ?_)
    change x.1 * evalRing b 1 + x.2 * evalRing b (((u⁻¹ : (Γ(T, ⊤))ˣ) : Γ(T, ⊤)) * β) =
      evalRing b ((u⁻¹ : (Γ(T, ⊤))ˣ) : Γ(T, ⊤)) *
        (x.1 * evalRing b (u : Γ(T, ⊤)) + x.2 * evalRing b β)
    rw [← Units.inv_mul u, map_mul, map_mul]
    ring
  | 1 =>
    obtain ⟨u, rfl⟩ := (inChart_one_iff h).1 hy
    refine ⟨((u⁻¹ : (Γ(T, ⊤))ˣ) : Γ(T, ⊤)) * α, Eq.trans ?_ (QSurj.toQuot_smul u⁻¹ _)⟩
    refine congrArg QSurj.toQuot (QSurj.ext_app fun A _ b s hb (x : A × A) => ?_)
    change x.1 * evalRing b (((u⁻¹ : (Γ(T, ⊤))ˣ) : Γ(T, ⊤)) * α) + x.2 * evalRing b 1 =
      evalRing b ((u⁻¹ : (Γ(T, ⊤))ˣ) : Γ(T, ⊤)) *
        (x.1 * evalRing b α + x.2 * evalRing b (u : Γ(T, ⊤)))
    rw [← Units.inv_mul u, map_mul, map_mul]
    ring

/-- thSz9ZHDK9o-33086 (9:11:26) [ex] For `𝓜 = 𝒪_S²`, `𝐏(𝓜)` is the standard projective line over
`S`: it is covered by two open sets `U 0`, `U 1`; each of them represents the functor
`T ↦ Γ(T, 𝒪_T)`, i.e. is an affine line over `S`, by a coordinate `c i`; a point of `U 0` is in
`U 1` if and only if its coordinate `c 0` is invertible, and then `c 1 = 1 / c 0`. (`𝐏(0)` and
`𝐏(𝒪_S)`: `ex_33086_bundle`.) -/
@[buffalo "thSz9ZHDK9o-33086"]
theorem ex_33086_line (S : Scheme.{u}) :
    ∃ (U : Fin 2 → (bundle (twoUnit S) 1).left.Opens)
      (c : ∀ (i : Fin 2) {T : Scheme.{u}} (t : T ⟶ S),
        {h : T ⟶ (bundle (twoUnit S) 1).left // h ≫ (bundle (twoUnit S) 1).hom = t ∧
          ∃ g : T ⟶ (U i).toScheme, g ≫ (U i).ι = h} ≃ Γ(T, ⊤)),
      ⨆ i, U i = ⊤ ∧
      (∀ (i : Fin 2) {T T' : Scheme.{u}} (t : T ⟶ S) (g : T' ⟶ T) (h) (h'),
        c i (g ≫ t) ⟨g ≫ h.val, h'⟩ = g.appTop (c i t h)) ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ S) (h : T ⟶ (bundle (twoUnit S) 1).left)
        (hh : h ≫ (bundle (twoUnit S) 1).hom = t) (h0 : ∃ g, g ≫ (U 0).ι = h),
          ((∃ g, g ≫ (U 1).ι = h) ↔ IsUnit (c 0 t ⟨h, hh, h0⟩)) ∧
          ∀ h1 : ∃ g, g ≫ (U 1).ι = h, c 0 t ⟨h, hh, h0⟩ * c 1 t ⟨h, hh, h1⟩ = 1 := by
  let P := bundle (twoUnit S) 1
  obtain ⟨U, hU, hcov⟩ := prop_28503_scheme (twoUnit S) twoSection
  let F : ∀ (i : Fin 2) {T : Scheme.{u}} (t : T ⟶ S), Γ(T, ⊤) →
      {h : T ⟶ P.left // h ≫ P.hom = t ∧ ∃ g : T ⟶ (U i).toScheme, g ≫ (U i).ι = h} :=
    fun i {T} t γ =>
      let h := (bundleEquiv (twoUnit S) 1 t).symm (linePt t i γ).toQuot
      ⟨h.val, h.property, (hU i h.val h.property).2 (by
        have e : bundleEquiv (twoUnit S) 1 t ⟨h.val, h.property⟩ = (linePt t i γ).toQuot :=
          (bundleEquiv (twoUnit S) 1 t).apply_symm_apply _
        rw [e]
        exact inChart_linePt i γ)⟩
  have hF : ∀ (i : Fin 2) {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (F i t) := by
    intro i T t
    constructor
    · intro γ γ' e
      have e1 : (F i t γ).val = (F i t γ').val := congrArg Subtype.val e
      exact linePt_injective i ((bundleEquiv (twoUnit S) 1 t).symm.injective (Subtype.ext e1))
    · rintro ⟨h, hh, hg⟩
      obtain ⟨γ, hγ⟩ := exists_linePt i (bundleEquiv (twoUnit S) 1 t ⟨h, hh⟩) ((hU i h hh).1 hg)
      refine ⟨γ, Subtype.ext ?_⟩
      have e1 : ((bundleEquiv (twoUnit S) 1 t).symm (linePt t i γ).toQuot).val = h :=
        congrArg Subtype.val ((bundleEquiv (twoUnit S) 1 t).symm_apply_eq.2 hγ)
      exact e1
  let c := fun (i : Fin 2) {T : Scheme.{u}} (t : T ⟶ S) => (Equiv.ofBijective _ (hF i t)).symm
  have hc : ∀ (i : Fin 2) {T : Scheme.{u}} (t : T ⟶ S) (h),
      bundleEquiv (twoUnit S) 1 t ⟨h.val, h.property.1⟩ = (linePt t i (c i t h)).toQuot := by
    intro i T t h
    have h1 : F i t (c i t h) = h := (Equiv.ofBijective _ (hF i t)).apply_symm_apply h
    have h2 : (F i t (c i t h)).val = h.val := congrArg Subtype.val h1
    exact ((Equiv.symm_apply_eq _).1 (Subtype.ext h2)).symm
  refine ⟨U, c, hcov fun A _ a => ?_, fun i T T' t g h h' => ?_, fun {T} t h hh h0 => ?_⟩
  · refine eq_top_iff.2 fun (x : A × A) _ => ?_
    have h0 : (twoSection 0).val A a ∈ Submodule.span A (Set.range fun i =>
        (twoSection (S := S) i).val A a) := Submodule.subset_span ⟨0, rfl⟩
    have h1 : (twoSection 1).val A a ∈ Submodule.span A (Set.range fun i =>
        (twoSection (S := S) i).val A a) := Submodule.subset_span ⟨1, rfl⟩
    have h2 := add_mem (Submodule.smul_mem _ x.1 h0) (Submodule.smul_mem _ x.2 h1)
    refine (congrArg (· ∈ Submodule.span A (Set.range fun i =>
      (twoSection (S := S) i).val A a)) (Prod.ext ?_ ?_)).mp h2
    · change x.1 * 1 + x.2 * 0 = x.1
      rw [mul_one, mul_zero, add_zero]
    · change x.1 * 0 + x.2 * 1 = x.2
      rw [mul_one, mul_zero, zero_add]
  · refine linePt_injective (t := g ≫ t) i ?_
    refine (hc i (g ≫ t) ⟨g ≫ h.val, h'⟩).symm.trans ?_
    refine (bundleEquiv_comp t g (g ≫ t) rfl h.val h.property.1 h'.1).trans ?_
    rw [hc i t h, ← QSurj.toQuot_comap, linePt_comap]
  · have e0 := hc 0 t ⟨h, hh, h0⟩
    refine ⟨(hU 1 h hh).trans ?_, fun h1 => ?_⟩
    · change InChart t 1 (bundleEquiv (twoUnit S) 1 t ⟨h, hh⟩) ↔ _
      rw [e0]
      exact inChart_one_iff (gen_left _)
    · have e1 := hc 1 t ⟨h, hh, h1⟩
      obtain ⟨δ, h2, h3⟩ := exists_unit_of_toQuot_eq (h := gen_left _) (h' := gen_right _)
        (e0.symm.trans e1)
      rw [mul_one] at h2
      rw [← h2, mul_comm]
      exact h3

end

end Buffalo.AG.Part05
