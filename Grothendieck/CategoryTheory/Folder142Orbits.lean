/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder142Covering
import Grothendieck.Attr

/-!
# Folder 142, pages 95 to 97 and 103: lifts to a covering that is not connected

Let `P : D → C` be a covering of a connected groupoid `C`, and `Θ` an automorphism of `C` that fixes
the objects. Pages 95 to 97 no longer suppose `D` connected. The fibre `E₀` at an object `x₀` is a
set with an action of `Π₀ = π₁(C, x₀)`, and the lifts of `Θ` correspond to the maps `Θ̃₀` of `E₀`
that satisfy (46). A point of `E₀` has a stabiliser (50), whence a map (51) from the set `E₀/Π₀` of
the connected components to the set `Σ` of the conjugacy classes of subgroups of `Π₀`.

Page 97 states the condition in an addition between the lines that ends in the margin: at two points
of `Σ` that correspond by `Θ`, the degree of (51) (« cardinal de la fibre »; the page writes (52), a
slip) must be the same. With the stability of the image, stated first, these are « les deux
conditions » that give the bijection (52). The stability is a consequence of the condition on the
degrees, and would not be enough by itself.

## Main results

* `subgroupClass`, `orbitClass`: the set `Σ` and the map (51);
* `exists_compatible_iff_orbit`: a bijection of the set of orbits comes from a compatible bijection
  of `E` if and only if it is compatible with `Θ` through (51);
* `exists_compatible_iff_fibres`: the condition on the fibres of (51);
* `compatible_ext`: a compatible map is determined by its value at one point in each orbit;
* `exists_lift_of_compatible`, `exists_isIso_lift_iff_fibres`: the same for the lifts to `D`;
* `iInf_stabilizer`, `forall_endpoint_eq_iff`: page 103, the kernel of the action on the fibre and
  the condition (55).
-/

@[expose] public section

open CategoryTheory Grothendieck.Folder138

namespace Grothendieck.Folder142

/-! ### Sets with operators -/

section Sets

variable (G : Type*) [Group G]

/-- Conjugate subgroups. -/
def conjSetoid : Setoid (Subgroup G) where
  r H K := ∃ g : G, K = H.map (MulAut.conj g).toMonoidHom
  iseqv :=
    { refl := fun H => ⟨1, by
        rw [map_one]
        exact (Subgroup.map_id H).symm⟩
      symm := by
        rintro H _ ⟨g, rfl⟩
        refine ⟨g⁻¹, ?_⟩
        rw [Subgroup.map_map]
        have h : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
            MonoidHom.id G := MonoidHom.ext fun k => by
          change g⁻¹ * (g * k * g⁻¹) * g⁻¹⁻¹ = k
          group
        rw [h, Subgroup.map_id]
      trans := by
        rintro H _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
        refine ⟨h * g, ?_⟩
        rw [Subgroup.map_map, map_mul]
        rfl }

/-- P. 96, (51): the set `Σ` of the conjugacy classes of subgroups of `G`. -/
@[montpellier "142, 96"]
def SubgroupClass : Type _ := Quotient (conjSetoid G)

variable {G}

/-- P. 96: the action of an automorphism of `G` on `Σ`, by transport of structure. -/
@[montpellier "142, 96"]
def classMap (θ : MulAut G) : SubgroupClass G → SubgroupClass G :=
  Quotient.map (fun H => H.map θ.toMonoidHom) <| by
    rintro H _ ⟨g, rfl⟩
    refine ⟨θ g, ?_⟩
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext k
    change θ (g * k * g⁻¹) = θ g * θ k * (θ g)⁻¹
    rw [map_mul, map_mul, map_inv]

theorem classMap_symm_classMap (θ : MulAut G) (s : SubgroupClass G) :
    classMap θ⁻¹ (classMap θ s) = s := by
  induction s using Quotient.ind with
  | _ H =>
    refine congrArg (Quotient.mk (conjSetoid G)) ?_
    change (H.map θ.toMonoidHom).map (θ⁻¹ : MulAut G).toMonoidHom = H
    rw [Subgroup.map_map]
    have h : (θ⁻¹ : MulAut G).toMonoidHom.comp θ.toMonoidHom = MonoidHom.id G :=
      MonoidHom.ext fun k => θ.symm_apply_apply k
    rw [h, Subgroup.map_id]

/-- The action on `Σ` as a permutation. -/
def classEquiv (θ : MulAut G) : SubgroupClass G ≃ SubgroupClass G where
  toFun := classMap θ
  invFun := classMap θ⁻¹
  left_inv := classMap_symm_classMap θ
  right_inv s := by simpa using classMap_symm_classMap θ⁻¹ s

variable {E : Type*} [MulAction G E]

theorem stabilizer_smul (g : G) (e : E) : MulAction.stabilizer G (g • e) =
    (MulAction.stabilizer G e).map (MulAut.conj g).toMonoidHom :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj g e

theorem mk_smul (g : G) (e : E) :
    (Quotient.mk'' (g • e) : MulAction.orbitRel.Quotient G E) = Quotient.mk'' e :=
  Quotient.sound' ⟨g, rfl⟩

variable (G E) in
/-- P. 96, (51): the map `E₀/Π₀ → Σ` that sends the orbit of `x'` to the class of its stabiliser,
defined from (50). -/
@[montpellier "142, 96"]
def orbitClass : MulAction.orbitRel.Quotient G E → SubgroupClass G :=
  Quotient.map' (MulAction.stabilizer G) <| by
    rintro _ e ⟨g, rfl⟩
    exact (conjSetoid G).symm ⟨g, stabilizer_smul g e⟩

/-- Pp. 92 and 97, (46): the maps `t` such that `t(g · x) = θ(g) · t(x)`. -/
@[montpellier "142, 97"]
def Compatible (θ : MulAut G) (t : E → E) : Prop := ∀ (g : G) (e : E), t (g • e) = θ g • t e

/-- P. 97: a compatible map is determined by its value at one point in each orbit. -/
@[montpellier "142, 97"]
theorem compatible_ext {θ : MulAut G} {t t' : E → E} (ht : Compatible θ t) (ht' : Compatible θ t')
    (h : ∀ o : MulAction.orbitRel.Quotient G E, ∃ e, Quotient.mk'' e = o ∧ t e = t' e) :
    t = t' := by
  funext e
  obtain ⟨e', he', h'⟩ := h (Quotient.mk'' e)
  obtain ⟨g, hg⟩ := Quotient.eq''.1 he'.symm
  have hg : g • e' = e := hg
  rw [← hg, ht, ht', h']

theorem stabilizer_compatible {θ : MulAut G} {t : E → E} (ht : Compatible θ t)
    (hinj : Function.Injective t) (e : E) :
    MulAction.stabilizer G (t e) = (MulAction.stabilizer G e).map θ.toMonoidHom := by
  ext g
  constructor
  · intro hg
    refine ⟨θ⁻¹ g, hinj ?_, θ.apply_symm_apply g⟩
    rw [ht]
    exact (congrArg (· • t e) (θ.apply_symm_apply g)).trans hg
  · rintro ⟨k, hk, rfl⟩
    exact (ht k e).symm.trans (congrArg t hk)

/-- P. 97, (52): a bijection `σ` of the set `E₀/Π₀` of the orbits is induced by a compatible
bijection of `E₀` if and only if it is compatible, through (51), with the action of `θ` on `Σ`. -/
@[montpellier "142, 97"]
theorem exists_compatible_iff_orbit (θ : MulAut G)
    (σ : Equiv.Perm (MulAction.orbitRel.Quotient G E)) :
    (∃ t : Equiv.Perm E, Compatible θ t ∧ ∀ e, σ (Quotient.mk'' e) = Quotient.mk'' (t e)) ↔
      ∀ o, orbitClass G E (σ o) = classMap θ (orbitClass G E o) := by
  constructor
  · rintro ⟨t, ht, hσ⟩ o
    induction o using Quotient.inductionOn' with
    | _ e =>
      rw [hσ]
      exact congrArg (Quotient.mk (conjSetoid G)) (stabilizer_compatible ht t.injective e)
  · intro h
    have h1 : ∀ o, ∃ x y : E, Quotient.mk'' x = o ∧ Quotient.mk'' y = σ o ∧
        MulAction.stabilizer G y = (MulAction.stabilizer G x).map θ.toMonoidHom := by
      intro o
      obtain ⟨x, hx⟩ := Quotient.exists_rep o
      obtain ⟨y, hy⟩ := Quotient.exists_rep (σ o)
      have h2 := h o
      rw [← hy, ← hx] at h2
      obtain ⟨g, hg⟩ := Quotient.exact h2
      refine ⟨x, g • y, hx, (mk_smul g _).trans hy, ?_⟩
      rw [stabilizer_smul]
      exact hg.symm
    choose x y hx hy hxy using h1
    have h2 : ∀ e : E, ∃ g : G, g • x (Quotient.mk'' e) = e := fun e =>
      Quotient.eq''.1 (hx (Quotient.mk'' e)).symm
    choose c hc using h2
    let t : E → E := fun e => θ (c e) • y (Quotient.mk'' e)
    have hfix : ∀ o (g : G), θ g • y o = y o ↔ g • x o = x o := by
      intro o g
      have h3 : θ g ∈ MulAction.stabilizer G (y o) ↔ g ∈ MulAction.stabilizer G (x o) := by
        rw [hxy]
        exact Subgroup.mem_map_iff_mem θ.injective
      exact h3
    -- the value of `t` at `g • x o`
    have key : ∀ o (g : G), t (g • x o) = θ g • y o := by
      intro o g
      have ho : (Quotient.mk'' (g • x o) : MulAction.orbitRel.Quotient G E) = o :=
        (mk_smul g _).trans (hx o)
      have h3 := hc (g • x o)
      change θ (c (g • x o)) • y (Quotient.mk'' (g • x o)) = _
      rw [ho] at h3 ⊢
      have h4 : (g⁻¹ * c (g • x o)) • x o = x o := by rw [mul_smul, h3, inv_smul_smul]
      have h5 := (hfix o _).2 h4
      rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at h5
      exact h5
    have hrep : ∀ e, ∃ o g, e = g • x o := fun e => ⟨_, c e, (hc e).symm⟩
    have hcomp : Compatible θ t := by
      intro g e
      obtain ⟨o, k, rfl⟩ := hrep e
      rw [← mul_smul, key, key, map_mul, mul_smul]
    have horb : ∀ e, σ (Quotient.mk'' e) = Quotient.mk'' (t e) := fun e =>
      ((mk_smul (θ (c e)) _).trans (hy _)).symm
    have hbij : Function.Bijective t := by
      constructor
      · intro a b hab
        have h3 : (Quotient.mk'' a : MulAction.orbitRel.Quotient G E) = Quotient.mk'' b := by
          apply σ.injective
          rw [horb, horb, hab]
        have ha := hc a
        have hb := hc b
        rw [← ha, ← hb, h3] at hab ⊢
        rw [key, key, ← inv_smul_eq_iff, ← mul_smul, ← map_inv, ← map_mul, hfix, mul_smul,
          inv_smul_eq_iff] at hab
        exact hab
      · intro b
        let o := σ.symm (Quotient.mk'' b)
        have h3 : (Quotient.mk'' b : MulAction.orbitRel.Quotient G E) = Quotient.mk'' (y o) := by
          rw [hy, Equiv.apply_symm_apply]
        obtain ⟨g, hg⟩ := Quotient.eq''.1 h3
        refine ⟨θ⁻¹ g • x o, ?_⟩
        rw [key]
        exact (congrArg (· • y o) (θ.apply_symm_apply g)).trans hg
    exact ⟨Equiv.ofBijective t hbij, hcomp, horb⟩

/-- P. 97: there is a compatible bijection of `E₀` if and only if two points of `Σ` that correspond
by `θ` have fibres of the same cardinality under (51). -/
@[montpellier "142, 97"]
theorem exists_compatible_iff_fibres (θ : MulAut G) :
    (∃ t : Equiv.Perm E, Compatible θ t) ↔ ∀ s : SubgroupClass G,
      Nonempty ({o // orbitClass G E o = s} ≃ {o // orbitClass G E o = classMap θ s}) := by
  constructor
  · rintro ⟨t, ht⟩ s
    have hinv : Compatible θ⁻¹ t.symm := by
      intro g e
      rw [Equiv.symm_apply_eq, ht, Equiv.apply_symm_apply]
      exact (congrArg (· • e) (θ.apply_symm_apply g)).symm
    have hmap : ∀ {θ : MulAut G} {t : E → E}, Compatible θ t →
        ∀ a b : E, MulAction.orbitRel G E a b → MulAction.orbitRel G E (t a) (t b) := by
      rintro θ t ht _ b ⟨g, rfl⟩
      exact ⟨θ g, (ht g b).symm⟩
    let σ : Equiv.Perm (MulAction.orbitRel.Quotient G E) :=
      { toFun := Quotient.map' t (hmap ht)
        invFun := Quotient.map' t.symm (hmap hinv)
        left_inv := fun o => by
          induction o using Quotient.inductionOn' with
          | _ e => exact congrArg Quotient.mk'' (t.symm_apply_apply e)
        right_inv := fun o => by
          induction o using Quotient.inductionOn' with
          | _ e => exact congrArg Quotient.mk'' (t.apply_symm_apply e) }
    have hσ := (exists_compatible_iff_orbit θ σ).1 ⟨t, ht, fun _ => rfl⟩
    exact ⟨σ.subtypeEquiv fun o => by
      rw [hσ]
      exact (classEquiv θ).injective.eq_iff.symm⟩
  · intro h
    let σ : Equiv.Perm (MulAction.orbitRel.Quotient G E) :=
      (Equiv.sigmaFiberEquiv (orbitClass G E)).symm.trans <|
        (Equiv.sigmaCongr (classEquiv θ) fun s => (h s).some).trans <|
          Equiv.sigmaFiberEquiv (orbitClass G E)
    obtain ⟨t, ht, -⟩ := (exists_compatible_iff_orbit θ σ).2 fun o =>
      ((h (orbitClass G E o)).some ⟨o, rfl⟩).property
    exact ⟨t, ht⟩

/-- P. 103, margin: the intersection of the stabilisers of the points of a set with operators `E` is
the kernel of `π → 𝔖_E`. On the page `E` is the fibre of a covering, and the stabilisers are the
images of the `π₁` of the covering, the second member of (55). -/
@[montpellier "142, 103"]
theorem iInf_stabilizer : ⨅ e : E, MulAction.stabilizer G e = (MulAction.toPermHom G E).ker := by
  ext g
  rw [Subgroup.mem_iInf, MonoidHom.mem_ker, Equiv.ext_iff]
  rfl

end Sets

/-! ### Lifts to a covering -/

section Lifts

variable {C D : Type*} [Groupoid C] [Groupoid D] {P : D ⥤ C} (hP : IsCovering P)

include hP

/-- A functor that lifts `Θ` is constructed from its action on the objects as soon as every arrow
has an image. -/
theorem exists_lift_of_obj (Θ : ObjAut C) (b : D → D) (hb : ∀ d, P.obj (b d) = P.obj d)
    (h : ∀ {d d' : D} (φ : d ⟶ d'), ∃ ψ : b d ⟶ b d', HEq (P.map ψ) (Θ.map (P.map φ))) :
    ∃ F, IsLift P Θ F ∧ ∀ d, F.obj d = b d := by
  choose m hm using @h
  let F : D ⥤ D :=
    { obj := b
      map := m
      map_id := fun d => hP.map_injective <| by
        refine (hm (𝟙 d)).trans ?_
        rw [P.map_id, P.map_id, ObjAut.map_id]
        exact heq_id (hb d).symm
      map_comp := fun {x y z} φ ψ => hP.map_injective <| by
        refine (hm (φ ≫ ψ)).trans ?_
        rw [P.map_comp, P.map_comp, ObjAut.map_comp]
        exact (heq_comp (hb x) (hb y) (hb z) (hm φ) (hm ψ)).symm }
  exact ⟨F, IsLift.of_map hb hm, fun _ => rfl⟩

/-- Two lifts of `Θ` that have the same value at one object of each component are equal. -/
theorem lift_ext_components {Θ : ObjAut C} {F F' : D ⥤ D} (hF : IsLift P Θ F)
    (hF' : IsLift P Θ F') (h : ∀ d : D, ∃ e, Nonempty (e ⟶ d) ∧ F.obj e = F'.obj e) : F = F' := by
  have h0 : ∀ {a d : D} (_ : F.obj a = F'.obj a) (φ : a ⟶ d),
      F.obj d = F'.obj d ∧ HEq (F.map φ) (F'.map φ) := fun ha φ =>
    hP.lift_ext ha ((hF.obj _).trans (hF'.obj _).symm) ((hF.map φ).trans (hF'.map φ).symm)
  have h1 : ∀ d, F.obj d = F'.obj d := fun d => by
    obtain ⟨e, ⟨φ⟩, he⟩ := h d
    exact (h0 he φ).1
  exact Functor.hext h1 fun a _ φ => (h0 (h1 a) φ).2

/-- Every object of `D` is the end of an arrow that starts in the fibre at `x`. -/
theorem exists_from_fibre {x : C} (hC : ∀ y : C, Nonempty (x ⟶ y)) (d : D) :
    ∃ (e : Fibre P x) (φ : e.val ⟶ d), HEq (P.map φ) (hC (P.obj d)).some := by
  obtain ⟨d', φ, h1, h2⟩ := hP.exists_lift (d := d) rfl (inv (hC (P.obj d)).some)
  refine ⟨⟨d', h1⟩, inv φ, ?_⟩
  rw [P.map_inv]
  exact (heq_inv rfl h1 h2).trans (heq_of_eq IsIso.inv_inv)

/-- For `C` connected, a lift of `Θ` is determined by the map that it induces on one fibre. -/
theorem lift_eq_of_onFibre {x : C} (hC : ∀ y : C, Nonempty (x ⟶ y)) {Θ : ObjAut C} {F F' : D ⥤ D}
    (hF : IsLift P Θ F) (hF' : IsLift P Θ F')
    (h : ∀ e : Fibre P x, F.obj e.val = F'.obj e.val) : F = F' :=
  lift_ext_components hP hF hF' fun d => by
    obtain ⟨e, φ, -⟩ := exists_from_fibre hP hC d
    exact ⟨e.val, ⟨φ⟩, h e⟩

/-- P. 97: for `C` connected, and `D` not supposed connected, every map `Θ̃₀` of the fibre `E₀` that
satisfies (46) comes from a lift of `Θ`. -/
@[montpellier "142, 97"]
theorem exists_lift_of_compatible {x : C} (hC : ∀ y : C, Nonempty (x ⟶ y)) {Θ : ObjAut C}
    {t : Fibre P x → Fibre P x} (ht : IsCompatible hP Θ t) :
    ∃ F, IsLift P Θ F ∧ ∀ e : Fibre P x, F.obj e.val = (t e).val := by
  choose a v hv using exists_from_fibre hP hC
  let c : ∀ y : C, x ⟶ y := fun y => (hC y).some
  have hc : ∀ d, HEq (P.map (v d)) (c (P.obj d)) := hv
  choose b w hb hw using fun d => hP.exists_lift (t (a d)).property (Θ.map (c (P.obj d)))
  -- an arrow over a loop at `x` between points of the fibre has an image
  have loop : ∀ {e e' : Fibre P x} (φ : e.val ⟶ e'.val) (g : End x), HEq (P.map φ) g.asHom →
      ∃ ψ : (t e).val ⟶ (t e').val, HEq (P.map ψ) (Θ.map g.asHom) := by
    intro e e' φ g hφ
    have h1 := (endpoint_eq_iff hP g e e').2 ⟨φ, hφ⟩
    have h2 := ht g e
    rw [h1] at h2
    exact (endpoint_eq_iff hP _ _ _).1 h2.symm
  have key : ∀ {d d' : D} (φ : d ⟶ d'), ∃ ψ : b d ⟶ b d', HEq (P.map ψ) (Θ.map (P.map φ)) := by
    intro d d' φ
    have h1 : HEq (P.map (v d ≫ φ ≫ inv (v d'))) (c (P.obj d) ≫ P.map φ ≫ inv (c (P.obj d'))) := by
      rw [P.map_comp, P.map_comp, P.map_inv]
      exact heq_comp (a d).property rfl (a d').property (hc d)
        (heq_comp rfl rfl (a d').property HEq.rfl (heq_inv (a d').property rfl (hc d')))
    obtain ⟨γ, hγ⟩ := loop _ (.of (c (P.obj d) ≫ P.map φ ≫ inv (c (P.obj d')))) h1
    refine ⟨inv (w d) ≫ γ ≫ w d', ?_⟩
    have h2 : Θ.map (P.map φ) = inv (Θ.map (c (P.obj d))) ≫
        Θ.map (c (P.obj d) ≫ P.map φ ≫ inv (c (P.obj d'))) ≫ Θ.map (c (P.obj d')) := by
      simp only [ObjAut.map_comp, ObjAut.map_inv, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, IsIso.inv_hom_id_assoc]
    rw [h2, P.map_comp, P.map_comp, P.map_inv]
    exact heq_comp (hb d) (t _).property (hb d') (heq_inv (t _).property (hb d) (hw d))
      (heq_comp (t _).property (t _).property (hb d') hγ (hw d'))
  obtain ⟨F, hF, hFb⟩ := exists_lift_of_obj hP Θ b hb key
  refine ⟨F, hF, fun e => (hFb _).trans ?_⟩
  -- the value on the fibre: compare with the lift of the loop `c x`
  obtain ⟨y, rfl⟩ := e
  obtain ⟨γ, hγ⟩ := loop (e := a y) (e' := ⟨y, rfl⟩) (v y) (.of (c (P.obj y))) (hc y)
  exact (hP.lift_ext rfl ((hb y).trans (t _).property.symm) ((hw y).trans hγ.symm)).1

/-- P. 97: the lift of a bijective map of the fibre is an automorphism of `D`. -/
theorem exists_isIso_lift_of_compatible {x : C} (hC : ∀ y : C, Nonempty (x ⟶ y)) {Θ : ObjAut C}
    {t : Equiv.Perm (Fibre P x)} (ht : IsCompatible hP Θ t) :
    ∃ F, IsLift P Θ F ∧ F.IsIso ∧ ∀ e : Fibre P x, F.obj e.val = (t e).val := by
  have h1 : ∀ g, ObjAut.vertex x Θ (ObjAut.vertex x Θ⁻¹ g) = g := fun g => by
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  have ht' : IsCompatible hP Θ⁻¹ t.symm := by
    intro g e
    rw [Equiv.symm_apply_eq, ht, Equiv.apply_symm_apply, h1]
  obtain ⟨F, hF, hFt⟩ := exists_lift_of_compatible hP hC ht
  obtain ⟨G, hG, hGt⟩ := exists_lift_of_compatible hP hC ht'
  refine ⟨F, hF, ?_, hFt⟩
  have hFG : F ⋙ G = 𝟭 D := by
    refine lift_eq_of_onFibre hP hC (Θ := 1) ?_ IsLift.id fun e => ?_
    · rw [← inv_mul_cancel Θ]
      exact hF.comp hG
    · change G.obj (F.obj e.val) = e.val
      rw [hFt, hGt, Equiv.symm_apply_apply]
  have hGF : G ⋙ F = 𝟭 D := by
    refine lift_eq_of_onFibre hP hC (Θ := 1) ?_ IsLift.id fun e => ?_
    · rw [← mul_inv_cancel Θ]
      exact hG.comp hF
    · change F.obj (G.obj e.val) = e.val
      rw [hGt, hFt, Equiv.apply_symm_apply]
  exact (IsoCat.mk F G hFG.symm hGF).isIso_functor

/-- P. 97: let `C` be connected and `x₀` an object of `C`. The automorphism `Θ` lifts to an
automorphism of the covering `D`, not supposed connected, if and only if two points of `Σ` that
correspond by `Θ` have fibres of the same cardinality under (51). -/
@[montpellier "142, 97"]
theorem exists_isIso_lift_iff_fibres {x : C} (hC : ∀ y : C, Nonempty (x ⟶ y)) (Θ : ObjAut C) :
    letI := fibreAction hP (x := x)
    (∃ F, IsLift P Θ F ∧ F.IsIso) ↔ ∀ s : SubgroupClass (End x),
      Nonempty ({o // orbitClass (End x) (Fibre P x) o = s} ≃
        {o // orbitClass (End x) (Fibre P x) o = classMap (ObjAut.vertex x Θ) s}) := by
  let := fibreAction hP (x := x)
  rw [← exists_compatible_iff_fibres (E := Fibre P x) (ObjAut.vertex x Θ)]
  constructor
  · rintro ⟨F, hF, hiso⟩
    have hbij : Function.Bijective (hF.onFibre (x := x)) := by
      constructor
      · intro a b hab
        exact Subtype.ext (hiso.bijective_obj.1 (congrArg Subtype.val hab))
      · intro b
        obtain ⟨d, hd⟩ := hiso.bijective_obj.2 b.val
        exact ⟨⟨d, (hF.obj d).symm.trans ((congrArg P.obj hd).trans b.property)⟩, Subtype.ext hd⟩
    exact ⟨Equiv.ofBijective _ hbij, hF.isCompatible hP⟩
  · rintro ⟨t, ht⟩
    obtain ⟨F, hF, hiso, -⟩ := exists_isIso_lift_of_compatible hP hC (t := t) ht
    exact ⟨F, hF, hiso⟩

/-- P. 103, (55), with the marginal note: let `ℓ : x → y` be an arrow of `C` (on the page, the
`T`-horizontal path), and let `F` be an automorphism of `D` that lifts `Θ`. The loop
`g = Θ(ℓ) ∘ ℓ⁻¹` of (53) acts trivially on the fibre at `y`, that is, it belongs to the intersection
of the images of the `π₁` of the covering, if and only if `F` preserves the relation « `a'` is the
end of the lift of `ℓ` with source `a` ». -/
@[montpellier "142, 103"]
theorem forall_endpoint_eq_iff {Θ : ObjAut C} {F : D ⥤ D} (hF : IsLift P Θ F) [hiso : F.IsIso]
    {x y : C} (l : x ⟶ y) :
    (∀ e : Fibre P y, endpoint hP (.of (inv l ≫ Θ.map l)) e = e) ↔
      ∀ a a' : D, P.obj a = x → P.obj a' = y → (∃ φ : a ⟶ a', HEq (P.map φ) l) →
        ∃ ψ : F.obj a ⟶ F.obj a', HEq (P.map ψ) l := by
  constructor
  · rintro h a a' rfl rfl ⟨φ, hφ⟩
    obtain rfl := eq_of_heq hφ
    obtain ⟨γ, hγ⟩ := (endpoint_eq_iff hP _ _ _).1 (h ⟨F.obj a', hF.obj a'⟩)
    have hγ : HEq (P.map γ) (inv (P.map φ) ≫ Θ.map (P.map φ)) := hγ
    refine ⟨F.map φ ≫ inv γ, ?_⟩
    have h1 : P.map φ = Θ.map (P.map φ) ≫ inv (inv (P.map φ) ≫ Θ.map (P.map φ)) := by simp
    rw [P.map_comp, P.map_inv]
    exact (heq_comp (hF.obj a) (hF.obj a') (hF.obj a') (hF.map φ)
      (heq_inv (hF.obj a') (hF.obj a') hγ)).trans (heq_of_eq h1.symm)
  · rintro h ⟨e, rfl⟩
    obtain ⟨a', rfl⟩ := hiso.bijective_obj.2 e
    have ha' : P.obj (F.obj a') = P.obj a' := hF.obj a'
    obtain ⟨a, φ, ha, hφ⟩ := hP.exists_lift ha'.symm (inv l)
    have h1 : HEq (P.map (inv φ)) l := by
      rw [P.map_inv]
      exact (heq_inv ha'.symm ha hφ).trans (heq_of_eq IsIso.inv_inv)
    obtain ⟨ψ, hψ⟩ := h a a' ha ha'.symm ⟨inv φ, h1⟩
    refine (endpoint_eq_iff hP _ _ _).2 ⟨inv ψ ≫ F.map (inv φ), ?_⟩
    rw [P.map_comp, P.map_inv]
    have h2 : P.obj (F.obj a) = x := (hF.obj a).trans ha
    exact heq_comp rfl h2 rfl (heq_inv h2 rfl hψ)
      ((hF.map (inv φ)).trans (heq_map Θ ha ha'.symm h1))

end Lifts

end Grothendieck.Folder142
