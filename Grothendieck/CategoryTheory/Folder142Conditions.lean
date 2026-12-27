/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder142Orbits
import Grothendieck.Attr

/-!
# Folder 142, pages 89, 90, 94 and 100: three conditions on an automorphism of a groupoid

A group `Γ` acts on a connected groupoid `C` and fixes the objects.

* Page 90. Let `Q : C → X` be the passage to a quotient with the same objects (on the page,
  `Π̂₁(C, I) → Π̂₁(X, I)`). The action passes to the quotient if and only if, for *one* object `x₀`,
  the kernel of `π₁(C, x₀) → π₁(X, x₀)` is stable; it is then stable at the other objects.
* Page 89. For a covering `C` such that the set `I` of its rational points above `I₀` maps onto
  `I₀`, the page asks that `Θ` lift to an automorphism that fixes the objects. For a covering that
  is not supposed to have rational points, it asks this only of a power `Θⁿ`, `n ≥ 1`.
* Page 100, condition 4). Let `f : D₁ → D₂` be a morphism between two coverings of `C`, which is
  not supposed to be over `C`. The page asks that `f` commute with the lifts of `Θ` to `D₁` and
  `D₂`. For `D₁` connected it is enough to check this on `π₁(D₁, e)` and on one arrow from `e` to
  each object (`commute_iff_star`). When `f` is over `C` and the lifts agree at one object, the
  condition is satisfied (`comp_eq_of_over`), so that it has content only for the other morphisms.
  Both remarks are ours.

The groupoids are discrete here, while those of the pages are profinite. In the discrete case we
add a remark which is ours: when `π₁(C, x₀)` is finitely generated and `D` has finitely many
objects, the condition of page 89 taken for the single covering `D` is always satisfied
(`exists_pow_lift`). It has content only through what the page requires in addition, for example
the stability of the kernels.

## Main results

* `kernel_stable_iff`: the stability at one object is equivalent to the stability at another;
* `exists_descent_iff`: page 90, the action passes to the quotient;
* `action_eq_of_faithful`: pages 87 to 89, the action is determined by the action on `U_{0,3}`;
* `exists_pow_lift`: a power lifts;
* `commute_iff_star`, `comp_eq_of_over`: on condition 4) of page 100.
-/

@[expose] public section

open CategoryTheory Grothendieck.Folder138

namespace Grothendieck.Folder142

section Quotient

variable {C X : Type*} [Groupoid C] [Groupoid X] (Q : C ⥤ X)

/-- P. 90: the kernel of `π₁(C, x) → π₁(X, x)` is stable under `Θ`. -/
@[montpellier "142, 90"]
def KernelStable (Θ : ObjAut C) (x : C) : Prop :=
  ∀ g : x ⟶ x, Q.map g = 𝟙 _ → Q.map (Θ.map g) = 𝟙 _

variable {Q}

/-- If the kernel is stable at `x₀`, two arrows with the same image in `X` have transforms with the
same image. -/
theorem KernelStable.map_eq {Θ : ObjAut C} {x₀ : C} (h : KernelStable Q Θ x₀)
    (hC : ∀ y : C, Nonempty (x₀ ⟶ y)) {x y : C} {f f' : x ⟶ y} (hf : Q.map f = Q.map f') :
    Q.map (Θ.map f) = Q.map (Θ.map f') := by
  obtain ⟨v⟩ := hC x
  have h1 := h (v ≫ f ≫ inv f' ≫ inv v) (by simp [hf])
  simp only [ObjAut.map_comp, ObjAut.map_inv, Functor.map_comp, Functor.map_inv] at h1
  rw [← cancel_epi (Q.map (Θ.map v)), ← cancel_mono (inv (Q.map (Θ.map f'))),
    ← cancel_mono (inv (Q.map (Θ.map v)))]
  simpa using h1

/-- P. 90: for `C` connected, the kernel is stable at one object if and only if it is stable at any
other object. -/
@[montpellier "142, 90"]
theorem kernel_stable_iff (hC : ∀ x y : C, Nonempty (x ⟶ y)) (Θ : ObjAut C) (x y : C) :
    KernelStable Q Θ x ↔ KernelStable Q Θ y := by
  have h : ∀ x y, KernelStable Q Θ x → KernelStable Q Θ y := fun x y h g hg => by
    have h1 := h.map_eq (hC x) (f := g) (f' := 𝟙 y) (hg.trans (Q.map_id y).symm)
    rwa [ObjAut.map_id, Q.map_id] at h1
  exact ⟨h x y, h y x⟩

/-- The image in `X` of the action of `Θ`, when the kernels are stable. -/
theorem exists_descent_map [Q.Full] (hQ : Function.Bijective Q.obj) {Θ : ObjAut C} {x₀ : C}
    (hC : ∀ y : C, Nonempty (x₀ ⟶ y)) (h : KernelStable Q Θ x₀) {x y : X} (f : x ⟶ y) :
    ∃ f' : x ⟶ y, ∀ {a b : C} (k : a ⟶ b), Q.obj a = x → Q.obj b = y → HEq (Q.map k) f →
      HEq (Q.map (Θ.map k)) f' := by
  obtain ⟨a, rfl⟩ := hQ.2 x
  obtain ⟨b, rfl⟩ := hQ.2 y
  obtain ⟨k, rfl⟩ := Q.map_surjective f
  refine ⟨Q.map (Θ.map k), fun {a' b'} k' ha hb hk => ?_⟩
  obtain rfl := hQ.1 ha
  obtain rfl := hQ.1 hb
  exact heq_of_eq (h.map_eq hC (eq_of_heq hk))

/-- P. 90: let `Q : C → X` be full and bijective on the objects, `C` connected, and let `Γ` act on
`C` and fix the objects. The action passes to the quotient `X` if and only if, for one object
`x₀`, the action leaves stable the kernel of `π₁(C, x₀) → π₁(X, x₀)`. -/
@[montpellier "142, 90"]
theorem exists_descent_iff [Q.Full] (hQ : Function.Bijective Q.obj) {x₀ : C}
    (hC : ∀ y : C, Nonempty (x₀ ⟶ y)) {Γ : Type*} [Group Γ] (ρ : Γ →* ObjAut C) :
    (∃ ρ' : Γ →* ObjAut X, ∀ (u : Γ) {x y : C} (f : x ⟶ y),
      Q.map ((ρ u).map f) = (ρ' u).map (Q.map f)) ↔ ∀ u, KernelStable Q (ρ u) x₀ := by
  constructor
  · rintro ⟨ρ', h⟩ u g hg
    rw [h, hg, ObjAut.map_id]
  · intro h
    choose m hm using fun u => @exists_descent_map _ _ _ _ Q _ hQ (ρ u) x₀ hC (h u)
    have hmQ : ∀ (u : Γ) {a b : C} (k : a ⟶ b), m u (Q.map k) = Q.map ((ρ u).map k) :=
      fun u {a b} k => (eq_of_heq (hm u (Q.map k) k rfl rfl HEq.rfl)).symm
    have hmul : ∀ (u v : Γ) {x y : X} (f : x ⟶ y), m u (m v f) = m (u * v) f := by
      intro u v x y f
      obtain ⟨a, rfl⟩ := hQ.2 x
      obtain ⟨b, rfl⟩ := hQ.2 y
      obtain ⟨k, rfl⟩ := Q.map_surjective f
      rw [hmQ, hmQ, hmQ, map_mul, ObjAut.mul_map]
    have hone : ∀ {x y : X} (f : x ⟶ y), m 1 f = f := by
      intro x y f
      obtain ⟨a, rfl⟩ := hQ.2 x
      obtain ⟨b, rfl⟩ := hQ.2 y
      obtain ⟨k, rfl⟩ := Q.map_surjective f
      rw [hmQ, map_one, ObjAut.one_map]
    let r : Γ → ObjAut X := fun u =>
      { map := m u
        invMap := m u⁻¹
        invMap_map := fun f => by rw [hmul, inv_mul_cancel, hone]
        map_invMap := fun f => by rw [hmul, mul_inv_cancel, hone]
        map_comp := fun {x y z} f g => by
          obtain ⟨a, rfl⟩ := hQ.2 x
          obtain ⟨b, rfl⟩ := hQ.2 y
          obtain ⟨c, rfl⟩ := hQ.2 z
          obtain ⟨k, rfl⟩ := Q.map_surjective f
          obtain ⟨l, rfl⟩ := Q.map_surjective g
          rw [← Q.map_comp, hmQ, hmQ, hmQ, ObjAut.map_comp, Q.map_comp] }
    refine ⟨{ toFun := r, map_one' := ?_, map_mul' := fun u v => ?_ }, fun u {x y} f => ?_⟩
    · exact ObjAut.ext_map fun f => hone f
    · exact ObjAut.ext_map fun f => (hmul u v f).symm
    · exact (hmQ u f).symm

/-- Pp. 87 to 89: for a functor `P : C → U` injective on the arrows with given ends, the action of
`Θ` on `C` is determined by the action on `U`; and the action on the quotient `X` of `C` is
determined by the action on `C`. On the pages `U` is the groupoid of the projective line minus
three points. -/
@[montpellier "142, 88"]
theorem action_eq_of_faithful {U : Type*} [Groupoid U] (P : C ⥤ U) [P.Faithful] [Q.Full]
    (hQ : Function.Surjective Q.obj) {Θ : ObjAut U} {Ψ Ψ' : ObjAut C} {Φ Φ' : ObjAut X}
    (h : ∀ {x y : C} (f : x ⟶ y), P.map (Ψ.map f) = Θ.map (P.map f))
    (h' : ∀ {x y : C} (f : x ⟶ y), P.map (Ψ'.map f) = Θ.map (P.map f))
    (k : ∀ {x y : C} (f : x ⟶ y), Q.map (Ψ.map f) = Φ.map (Q.map f))
    (k' : ∀ {x y : C} (f : x ⟶ y), Q.map (Ψ'.map f) = Φ'.map (Q.map f)) : Ψ = Ψ' ∧ Φ = Φ' := by
  have h1 : Ψ = Ψ' := ObjAut.ext_map fun f => P.map_injective ((h f).trans (h' f).symm)
  refine ⟨h1, ObjAut.ext_map fun {x y} f => ?_⟩
  obtain ⟨a, rfl⟩ := hQ x
  obtain ⟨b, rfl⟩ := hQ y
  obtain ⟨f, rfl⟩ := Q.map_surjective f
  rw [← k, ← k', h1]

end Quotient

section Morphisms

variable {C D₁ D₂ : Type*} [Groupoid C] [Groupoid D₁] [Groupoid D₂]

/-- P. 100, condition 4): a functor `f : D₁ → D₂` commutes with the automorphisms `Θ₁`, `Θ₂`, which
fix the objects. -/
@[montpellier "142, 100"]
def Commutes (f : D₁ ⥤ D₂) (Θ₁ : ObjAut D₁) (Θ₂ : ObjAut D₂) : Prop :=
  ∀ {x y : D₁} (g : x ⟶ y), f.map (Θ₁.map g) = Θ₂.map (f.map g)

/-- For `D₁` connected, condition 4) of page 100 can be checked on the loops at one object `e` and
on one arrow from `e` to each object. This is ours. -/
theorem commute_iff_star {f : D₁ ⥤ D₂} {Θ₁ : ObjAut D₁} {Θ₂ : ObjAut D₂} {e : D₁}
    (v : ∀ d, e ⟶ d) :
    Commutes f Θ₁ Θ₂ ↔ (∀ g : e ⟶ e, f.map (Θ₁.map g) = Θ₂.map (f.map g)) ∧
      ∀ d, f.map (Θ₁.map (v d)) = Θ₂.map (f.map (v d)) := by
  refine ⟨fun h => ⟨fun g => h g, fun d => h (v d)⟩, fun ⟨h, h'⟩ x y g => ?_⟩
  have h1 : f.map (Θ₁.map (v x ≫ g)) = Θ₂.map (f.map (v x ≫ g)) := by
    have h2 : v x ≫ g = (v x ≫ g ≫ inv (v y)) ≫ v y := by simp
    rw [h2, Θ₁.map_comp, f.map_comp, h, h', f.map_comp _ (v y), Θ₂.map_comp]
  rw [Θ₁.map_comp, f.map_comp, f.map_comp, Θ₂.map_comp, h' x] at h1
  exact (cancel_epi _).1 h1

/-- If `f` is a morphism of coverings of `C`, with `D₁` connected, two lifts of `Θ` to `D₁` and `D₂`
that agree through `f` at one object commute with `f`. This is ours. The page says that `f` is not
supposed to be over `C`. -/
theorem comp_eq_of_over {P₁ : D₁ ⥤ C} {P₂ : D₂ ⥤ C} (hP : IsCovering P₂) {f : D₁ ⥤ D₂}
    (hf : f ⋙ P₂ = P₁) {Θ : ObjAut C} {F₁ : D₁ ⥤ D₁} {F₂ : D₂ ⥤ D₂} (h₁ : IsLift P₁ Θ F₁)
    (h₂ : IsLift P₂ Θ F₂) {e : D₁} (he : ∀ d, Nonempty (e ⟶ d))
    (h : f.obj (F₁.obj e) = F₂.obj (f.obj e)) : F₁ ⋙ f = f ⋙ F₂ := by
  subst hf
  have h0 : ∀ {a d : D₁} (_ : f.obj (F₁.obj a) = F₂.obj (f.obj a)) (φ : a ⟶ d),
      f.obj (F₁.obj d) = F₂.obj (f.obj d) ∧ HEq (f.map (F₁.map φ)) (F₂.map (f.map φ)) :=
    fun ha φ => hP.lift_ext ha ((h₁.obj _).trans (h₂.obj _).symm)
      ((h₁.map φ).trans (h₂.map (f.map φ)).symm)
  have h1 : ∀ d, f.obj (F₁.obj d) = F₂.obj (f.obj d) := fun d => (h0 h (he d).some).1
  exact Functor.hext h1 fun a _ φ => (h0 (h1 a) φ).2

end Morphisms

section Power

/-- The homomorphisms from a finitely generated group to a finite group are in finite number. -/
theorem finite_monoidHom (G H : Type*) [Group G] [Group H] [Group.FG G] [Finite H] :
    Finite (G →* H) := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 ‹Group.FG G›
  have := hfin.to_subtype
  refine Finite.of_injective (fun (f : G →* H) (s : S) => f s) fun f f' h => ?_
  exact MonoidHom.eq_of_eqOn_dense hS fun s hs => congrFun h ⟨s, hs⟩

/-- An automorphism `θ` of a finitely generated group `G` has a power that acts trivially on a given
finite `G`-set. -/
theorem exists_pow_smul_eq {G E : Type*} [Group G] [Group.FG G] [MulAction G E] [Finite E]
    (θ : MulAut G) : ∃ n, 0 < n ∧ ∀ (g : G) (e : E), (θ ^ n) g • e = g • e := by
  have : Finite (G →* Equiv.Perm E) := finite_monoidHom G _
  let σ : MulAut G →* Equiv.Perm (G →* Equiv.Perm E) :=
    { toFun := fun φ =>
        { toFun := fun f => f.comp φ⁻¹.toMonoidHom
          invFun := fun f => f.comp φ.toMonoidHom
          left_inv := fun f => MonoidHom.ext fun g => congrArg f (φ.symm_apply_apply g)
          right_inv := fun f => MonoidHom.ext fun g => congrArg f (φ.apply_symm_apply g) }
      map_one' := rfl
      map_mul' := fun φ ψ => by
        ext f : 1
        refine MonoidHom.ext fun g => ?_
        change f ((φ * ψ)⁻¹ g) = f (ψ⁻¹ (φ⁻¹ g))
        rw [mul_inv_rev, MulAut.mul_apply] }
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (σ θ⁻¹))
  refine ⟨n, hn, fun g e => ?_⟩
  rw [← map_pow, inv_pow] at h
  have h1 := DFunLike.congr_fun (DFunLike.congr_fun h (MulAction.toPermHom G E)) g
  have h2 := Equiv.congr_fun h1 e
  change ((θ ^ n)⁻¹⁻¹ g) • e = g • e at h2
  rwa [inv_inv] at h2

variable {C D : Type*} [Groupoid C] [Groupoid D] {P : D ⥤ C}

/-- A remark on the condition of page 89, which is ours. Let `D` be a covering of a connected
groupoid `C`, with finitely many objects, and suppose that `π₁(C, x₀)` is finitely generated. For
every automorphism `Θ` of `C` that fixes the objects there is `n ≥ 1` such that `Θⁿ` lifts to an
automorphism of `D` that fixes the objects. `D` is not supposed connected. -/
theorem exists_pow_lift (hP : IsCovering P) [Finite D] {x : C} (hC : ∀ y : C, Nonempty (x ⟶ y))
    [Group.FG (End x)] (Θ : ObjAut C) :
    ∃ n, 0 < n ∧ ∃ F, IsLift P (Θ ^ n) F ∧ F.IsIso ∧ ∀ d, F.obj d = d := by
  let := fibreAction hP (x := x)
  have : Finite (Fibre P x) := inferInstanceAs (Finite {d : D // P.obj d = x})
  obtain ⟨n, hn, h⟩ := exists_pow_smul_eq (E := Fibre P x) (ObjAut.vertex x Θ)
  have h1 : IsCompatible hP (Θ ^ n) (Equiv.refl (Fibre P x)) := fun g e => by
    rw [map_pow]
    exact (h g e).symm
  obtain ⟨F, hF, hiso, -⟩ := exists_isIso_lift_of_compatible hP hC h1
  -- a power of `F` fixes the objects
  let s : Equiv.Perm D := Equiv.ofBijective F.obj hiso.bijective_obj
  obtain ⟨m, hm, hs⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite s)
  have hpow : ∀ k : ℕ, ∃ G, IsLift P ((Θ ^ n) ^ k) G ∧ G.IsIso ∧ ∀ d, G.obj d = (s ^ k) d := by
    intro k
    induction k with
    | zero => exact ⟨𝟭 D, by rw [pow_zero]; exact IsLift.id, inferInstance, fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨G, hG, hGi, hGs⟩ := ih
      refine ⟨F ⋙ G, ?_, inferInstance, fun d => ?_⟩
      · rw [pow_succ]
        exact hF.comp hG
      · rw [pow_succ]
        exact hGs _
  obtain ⟨G, hG, hGi, hGs⟩ := hpow m
  refine ⟨n * m, Nat.mul_pos hn hm, G, ?_, hGi, fun d => ?_⟩
  · rw [pow_mul]
    exact hG
  · rw [hGs, hs]
    rfl

end Power

end Grothendieck.Folder142
