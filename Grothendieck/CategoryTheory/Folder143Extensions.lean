/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 143, pages 16 to 18: extensions with a set of operators, and connected groupoids

Page 16 compares two kinds of data: an extension `1 → π → 𝓔 → G → 1` with a non-empty `𝓔`-set `Z`
on which `π` acts freely; and a connected groupoid `Π` with a universal covering `Π̃ → Π` and an
action `u : G → Aut(Π)`. Pages 17 and 18 define `α` from the first to the second and `β` from the
second to the first, and announce that they are quasi-inverse equivalences.

We construct `α` on the objects, and prove that `β(α(𝓔, G, π, Z))` gives back `(𝓔, G, π, Z)`. The
other composite `α ∘ β` is in `Folder143Equivalence`. The morphisms of the two categories
are in `Folder143Categories`.

The group `𝓔` is written `S`, and `π` is a normal subgroup `N` of `S`, so that `G = S ⧸ N`.

## Main results

* `OrbitGroupoid`, `Arrow`: the groupoid `Π`, with `Ob Π = Z/π` and
  `Isom(j, j') = Isom_π(Z_j, Z_j')`;
* `existsUnique_arrow`: one arrow of `Π` sends `z` to `z'`; so `Π` is connected;
* `Cover`, `proj`, `isCovering_proj`: the universal covering `Π̃`, with `Ob Π̃ = Z` and one arrow
  between two objects;
* `act`, `act_mul`: the action of `G` on `Π`;
* `beta`, `betaEquiv`: page 18, the group of the couples `(g, ḡ)` is `𝓔`.
-/

@[expose] public section

open CategoryTheory

namespace Grothendieck.Folder143

variable {S : Type*} [Group S] (N : Subgroup S) (Z : Type*) [MulAction S Z]

/-- P. 17: the set `J = Z/π` of the objects of `Π`. -/
@[montpellier "143, 17"]
def OrbitGroupoid : Type _ := MulAction.orbitRel.Quotient N Z

variable {N Z}

/-- The class of `z`. -/
def cls (z : Z) : OrbitGroupoid N Z := Quotient.mk'' z

theorem cls_eq_iff {z z' : Z} : cls (N := N) z = cls z' ↔ ∃ γ ∈ N, γ • z' = z := by
  refine Quotient.eq''.trans ⟨?_, ?_⟩
  · rintro ⟨γ, h⟩
    exact ⟨γ.val, γ.property, h⟩
  · rintro ⟨γ, hγ, h⟩
    exact ⟨⟨γ, hγ⟩, h⟩

theorem cls_smul {γ : S} (hγ : γ ∈ N) (z : Z) : cls (N := N) (γ • z) = cls z :=
  cls_eq_iff.2 ⟨γ, hγ, rfl⟩

/-- P. 17: the fibre `Z_j`. -/
@[montpellier "143, 17"]
abbrev Fib (j : OrbitGroupoid N Z) : Type _ := {z : Z // cls z = j}

/-- P. 17: the arrows of `Π`, `Isom(j, j') = Isom_π(Z_j, Z_j')`. -/
@[montpellier "143, 17", ext]
structure Arrow (j j' : OrbitGroupoid N Z) where
  /-- The bijection of the fibres. -/
  e : Fib j ≃ Fib j'
  /-- The compatibility with the action of `π`. -/
  smul : ∀ (γ : S) (hγ : γ ∈ N) (z : Fib j),
    (e ⟨γ • z.val, (cls_smul hγ _).trans z.property⟩).val = γ • (e z).val

/-- P. 17: the groupoid `Π`. -/
@[montpellier "143, 17"]
instance : Groupoid (OrbitGroupoid N Z) where
  Hom := Arrow
  id j := ⟨Equiv.refl _, fun _ _ _ => rfl⟩
  comp f g := ⟨f.e.trans g.e, fun γ hγ z => by
    refine Eq.trans ?_ (g.smul γ hγ (f.e z))
    exact congrArg (fun w => (g.e w).val) (Subtype.ext (f.smul γ hγ z))⟩
  inv f := ⟨f.e.symm, fun γ hγ z => by
    refine congrArg Subtype.val ((Equiv.symm_apply_eq _).2 (Subtype.ext ?_) :
      f.e.symm _ = ⟨γ • (f.e.symm z).val, (cls_smul hγ _).trans (f.e.symm z).property⟩)
    rw [f.smul γ hγ, Equiv.apply_symm_apply]⟩
  inv_comp f := Arrow.ext (Equiv.symm_trans_self _)
  comp_inv f := Arrow.ext (Equiv.self_trans_symm _)

/-- The value of an arrow of `Π` at a point of its source. -/
def ev {j j' : OrbitGroupoid N Z} (f : j ⟶ j') (z : Z) (hz : cls z = j) : Z :=
  (Arrow.e f ⟨z, hz⟩).val

theorem cls_ev {j j' : OrbitGroupoid N Z} (f : j ⟶ j') (z : Z) (hz : cls z = j) :
    cls (ev f z hz) = j' := (Arrow.e f ⟨z, hz⟩).property

theorem ev_smul {j j' : OrbitGroupoid N Z} (f : j ⟶ j') {γ : S} (hγ : γ ∈ N) (z : Z)
    (hz : cls z = j) : ev f (γ • z) ((cls_smul hγ z).trans hz) = γ • ev f z hz :=
  Arrow.smul f γ hγ ⟨z, hz⟩

theorem ev_comp {j j' j'' : OrbitGroupoid N Z} (f : j ⟶ j') (g : j' ⟶ j'') (z : Z)
    (hz : cls z = j) : ev (f ≫ g) z hz = ev g (ev f z hz) (cls_ev f z hz) := rfl

theorem ev_id (z : Z) : ev (𝟙 (cls (N := N) z)) z rfl = z := rfl

theorem heq_of_ev {j j' k k' : OrbitGroupoid N Z} (h : j = k) (h' : j' = k') {f : j ⟶ j'}
    {f' : k ⟶ k'} (H : ∀ z (hz : cls z = j) (hz' : cls z = k), ev f z hz = ev f' z hz') :
    HEq f f' := by
  subst h h'
  exact heq_of_eq (Arrow.ext (Equiv.ext fun z => Subtype.ext (H z.val z.property z.property)))

/-- Two arrows with the same value at one point are equal. -/
theorem arrow_ext {j j' : OrbitGroupoid N Z} {f f' : j ⟶ j'} (z : Z) (hz : cls z = j)
    (h : ev f z hz = ev f' z hz) : f = f' := by
  refine eq_of_heq (heq_of_ev rfl rfl fun w hw _ => ?_)
  obtain ⟨γ, hγ, rfl⟩ := cls_eq_iff.1 (hw.trans hz.symm)
  exact (ev_smul f hγ z hz).trans ((congrArg _ h).trans (ev_smul f' hγ z hz).symm)

/-! ### The action of `π` is free -/

variable (N Z) in
/-- P. 16: `π` acts freely on `Z`. -/
@[montpellier "143, 16"]
def IsFree : Prop := ∀ γ ∈ N, ∀ z : Z, γ • z = z → γ = 1

/-- P. 17: there is one and only one `π`-isomorphism `Z_j → Z_j'` that sends `z` to `z'`. -/
@[montpellier "143, 17"]
theorem existsUnique_arrow (hN : IsFree N Z) (z z' : Z) :
    ∃! f : cls (N := N) z ⟶ cls z', ev f z rfl = z' := by
  have h : ∀ (a b : Z), ∃ t : Fib (cls (N := N) a) → Fib (cls (N := N) b),
      ∀ γ (hγ : γ ∈ N), (t ⟨γ • a, cls_smul hγ a⟩).val = γ • b := by
    intro a b
    choose c hcN hc using fun w : Fib (cls (N := N) a) => cls_eq_iff.1 w.property
    refine ⟨fun w => ⟨c w • b, cls_smul (hcN w) b⟩, fun γ hγ => ?_⟩
    have h1 := hc ⟨γ • a, cls_smul hγ a⟩
    have h2 := hN _ (N.mul_mem (N.inv_mem hγ) (hcN ⟨γ • a, cls_smul hγ a⟩)) a
      (by rw [mul_smul, h1, inv_smul_smul])
    change c _ • b = γ • b
    rw [← inv_mul_eq_one.1 h2]
  obtain ⟨t, ht⟩ := h z z'
  obtain ⟨t', ht'⟩ := h z' z
  have hsurj : ∀ (a : Z) (w : Fib (cls (N := N) a)), ∃ γ, ∃ hγ : γ ∈ N,
      w = ⟨γ • a, cls_smul hγ a⟩ := fun a w => by
    obtain ⟨γ, hγ, h⟩ := cls_eq_iff.1 w.property
    exact ⟨γ, hγ, Subtype.ext h.symm⟩
  let f : Arrow (cls (N := N) z) (cls z') :=
    { e :=
        { toFun := t
          invFun := t'
          left_inv := fun w => by
            obtain ⟨γ, hγ, rfl⟩ := hsurj z w
            have h1 : t ⟨γ • z, cls_smul hγ z⟩ = ⟨γ • z', cls_smul hγ z'⟩ :=
              Subtype.ext (ht γ hγ)
            rw [h1]
            exact Subtype.ext (ht' γ hγ)
          right_inv := fun w => by
            obtain ⟨γ, hγ, rfl⟩ := hsurj z' w
            have h1 : t' ⟨γ • z', cls_smul hγ z'⟩ = ⟨γ • z, cls_smul hγ z⟩ :=
              Subtype.ext (ht' γ hγ)
            rw [h1]
            exact Subtype.ext (ht γ hγ) }
      smul := fun γ hγ w => by
        obtain ⟨δ, hδ, rfl⟩ := hsurj z w
        have h1 : (⟨γ • δ • z, (cls_smul hγ _).trans (cls_smul hδ z)⟩ : Fib (cls (N := N) z)) =
            ⟨(γ * δ) • z, cls_smul (N.mul_mem hγ hδ) z⟩ := Subtype.ext (mul_smul _ _ _).symm
        change (t ⟨γ • δ • z, _⟩).val = γ • (t _).val
        rw [h1, ht _ (N.mul_mem hγ hδ), ht _ hδ, mul_smul] }
  have hf : ev (show cls (N := N) z ⟶ cls z' from f) z rfl = z' := by
    exact (congrArg (fun w => (t w).val) (Subtype.ext (one_smul S z).symm)).trans
      ((ht 1 N.one_mem).trans (one_smul S z'))
  exact ⟨f, hf, fun f' hf' => arrow_ext z rfl (hf'.trans hf.symm)⟩

/-- The arrow of `Π` that sends `z` to `z'`. -/
noncomputable def arr (hN : IsFree N Z) (z z' : Z) : cls (N := N) z ⟶ cls z' :=
  (existsUnique_arrow hN z z').choose

theorem ev_arr (hN : IsFree N Z) (z z' : Z) : ev (arr hN z z') z rfl = z' :=
  (existsUnique_arrow hN z z').choose_spec.1

theorem eq_arr (hN : IsFree N Z) {z z' : Z} {f : cls (N := N) z ⟶ cls z'} (h : ev f z rfl = z') :
    f = arr hN z z' := arrow_ext z rfl (h.trans (ev_arr hN z z').symm)

/-- P. 16: the groupoid `Π` is connected. -/
@[montpellier "143, 16"]
theorem orbitGroupoid_connected (hN : IsFree N Z) (j j' : OrbitGroupoid N Z) :
    Nonempty (j ⟶ j') := by
  obtain ⟨z, rfl⟩ := Quotient.exists_rep j
  obtain ⟨z', rfl⟩ := Quotient.exists_rep j'
  exact ⟨arr hN z z'⟩

/-! ### The universal covering -/

variable (Z) in
/-- P. 17: the set `Z` as the set of objects of `Π̃`. -/
@[montpellier "143, 17"]
structure Cover where
  /-- The point of `Z`. -/
  pt : Z

/-- P. 17: in `Π̃` there is exactly one arrow between two objects. -/
@[montpellier "143, 17"]
instance : Groupoid (Cover Z) where
  Hom _ _ := PUnit.{1}
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  inv _ := ⟨⟩

instance (z z' : Cover Z) : Subsingleton (z ⟶ z') := inferInstanceAs (Subsingleton PUnit)

/-- P. 17: the functor `Π̃ → Π`, which sends the arrow from `z` to `z'` to the `π`-isomorphism that
sends `z` to `z'`. -/
@[montpellier "143, 17"]
noncomputable def proj (hN : IsFree N Z) : Cover Z ⥤ OrbitGroupoid N Z where
  obj z := cls z.pt
  map {z z'} _ := arr hN z.pt z'.pt
  map_id z := (eq_arr hN (ev_id z.pt)).symm
  map_comp {x y z} _ _ := by
    refine (eq_arr hN ?_).symm
    rw [ev_comp]
    have h : ∀ w (hw : cls w = cls y.pt), w = y.pt → ev (arr hN y.pt z.pt) w hw = z.pt := by
      rintro w hw rfl
      exact ev_arr hN _ _
    exact h _ _ (ev_arr hN _ _)

theorem ev_congr {j j' k' : OrbitGroupoid N Z} (h : j' = k') {f : j ⟶ j'} {f' : j ⟶ k'}
    (hf : HEq f f') (z : Z) (hz : cls z = j) : ev f z hz = ev f' z hz := by
  subst h
  rw [eq_of_heq hf]

/-- P. 17: `Π̃ → Π` is a covering. As there is one arrow between two objects of `Π̃`, it is the
universal covering. -/
@[montpellier "143, 17"]
theorem isCovering_proj (hN : IsFree N Z) : (proj hN).toPrefunctor.IsCovering := by
  refine Prefunctor.isCovering_of_bijective_star _ fun z => ⟨?_, ?_⟩
  · rintro ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩ h
    obtain ⟨h1, h2⟩ := Sigma.ext_iff.1 h
    have h3 := ev_congr (f := arr hN z.pt a.pt) (f' := arr hN z.pt b.pt) h1 h2 z.pt rfl
    have h4 : a.pt = b.pt := (ev_arr hN z.pt a.pt).symm.trans (h3.trans (ev_arr hN z.pt b.pt))
    obtain ⟨a⟩ := a
    obtain rfl : a = b.pt := h4
    rfl
  · rintro ⟨j, f⟩
    have h : ∀ w (_ : cls w = j), w = ev f z.pt rfl → HEq (arr hN z.pt w) f := by
      rintro w rfl h
      exact heq_of_eq (eq_arr hN h.symm).symm
    have h1 := cls_ev f z.pt rfl
    exact ⟨⟨⟨ev f z.pt rfl⟩, ⟨⟩⟩, Sigma.ext h1 (h _ h1 rfl)⟩

/-- A permutation of `Z` as an automorphism of `Π̃`. -/
def permFunctor (s : Equiv.Perm Z) : Cover Z ⥤ Cover Z where
  obj z := ⟨s z.pt⟩
  map _ := ⟨⟩

/-! ### The action of `G` -/

variable [hNn : N.Normal]

/-- The action of `S` on the objects of `Π`. -/
def objAct (σ : S) : OrbitGroupoid N Z → OrbitGroupoid N Z :=
  Quotient.map' (σ • ·) <| by
    rintro _ z ⟨γ, rfl⟩
    refine ⟨⟨σ * γ * σ⁻¹, hNn.conj_mem _ γ.property σ⟩, ?_⟩
    change (σ * γ.val * σ⁻¹) • σ • z = σ • γ.val • z
    rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]

theorem objAct_cls (σ : S) (z : Z) : objAct σ (cls (N := N) z) = cls (σ • z) := rfl

/-- The bijection `Z_j → Z_{σ j}` given by `σ`. -/
def fibAct (σ : S) (j : OrbitGroupoid N Z) : Fib j ≃ Fib (objAct σ j) where
  toFun z := ⟨σ • z.val, by rw [← objAct_cls, z.property]⟩
  invFun z := ⟨σ⁻¹ • z.val, by
    obtain ⟨w, rfl⟩ := Quotient.exists_rep j
    obtain ⟨γ, hγ, h⟩ := cls_eq_iff.1 (z.property : cls z.val = cls (σ • w))
    refine cls_eq_iff.2 ⟨σ⁻¹ * γ * σ⁻¹⁻¹, hNn.conj_mem _ hγ σ⁻¹, ?_⟩
    rw [← h, inv_inv, mul_smul, mul_smul]⟩
  left_inv z := Subtype.ext (inv_smul_smul _ _)
  right_inv z := Subtype.ext (smul_inv_smul _ _)

/-- P. 17: the action of `σ ∈ 𝓔` on `Π`: the arrow `f` goes to `σ ∘ f ∘ σ⁻¹`. -/
@[montpellier "143, 17"]
def actS (σ : S) : OrbitGroupoid N Z ⥤ OrbitGroupoid N Z where
  obj := objAct σ
  map {j j'} f := Arrow.mk ((fibAct σ j).symm.trans ((Arrow.e f).trans (fibAct σ j')))
    fun γ hγ z => by
      change σ • ev f (σ⁻¹ • γ • z.val) _ = γ • σ • ev f (σ⁻¹ • z.val) _
      have h : ∀ w (hw : cls w = j), w = (σ⁻¹ * γ * σ⁻¹⁻¹) • σ⁻¹ • z.val →
          σ • ev f w hw = γ • σ • ev f (σ⁻¹ • z.val) ((fibAct σ j).symm z).property := by
        rintro w hw rfl
        refine (congrArg (σ • ·) (ev_smul f (hNn.conj_mem _ hγ σ⁻¹) _
          ((fibAct σ j).symm z).property)).trans ?_
        rw [← mul_smul, ← mul_smul]
        congr 1
        group
      refine h _ _ ?_
      rw [← mul_smul, ← mul_smul]
      congr 1
      group
  map_id j := Arrow.ext <| Equiv.ext fun z => (fibAct σ j).apply_symm_apply z
  map_comp {i j k} f g := Arrow.ext <| Equiv.ext fun z => by
    change fibAct σ k (Arrow.e g (Arrow.e f _)) =
      fibAct σ k (Arrow.e g ((fibAct σ j).symm (fibAct σ j (Arrow.e f _))))
    rw [Equiv.symm_apply_apply]

theorem ev_actS (σ : S) {j j' : OrbitGroupoid N Z} (f : j ⟶ j') (z : Z) (hz : cls z = j)
    (hz' : cls (σ • z) = objAct σ j) : ev ((actS σ).map f) (σ • z) hz' = σ • ev f z hz := by
  change σ • ev f (σ⁻¹ • σ • z) _ = σ • ev f z hz
  have h : ∀ w (hw : cls w = j), w = z → σ • ev f w hw = σ • ev f z hz := by
    rintro w hw rfl
    rfl
  exact h _ _ (inv_smul_smul _ _)

theorem actS_mul (σ τ : S) : actS (N := N) (Z := Z) (σ * τ) = actS τ ⋙ actS σ := by
  have h0 : ∀ j : OrbitGroupoid N Z, objAct (σ * τ) j = objAct σ (objAct τ j) := fun j => by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep j
    exact congrArg cls (mul_smul σ τ z)
  refine Functor.hext h0 fun j j' f => heq_of_ev (h0 j) (h0 j') fun z hz hz' => ?_
  obtain ⟨w, rfl⟩ : ∃ w, z = (σ * τ) • w := ⟨(σ * τ)⁻¹ • z, (smul_inv_smul _ _).symm⟩
  have hw : cls w = j := by
    have h1 := ((fibAct (σ * τ) j).symm ⟨_, hz⟩).property
    exact (congrArg cls (inv_smul_smul (σ * τ) w)).symm.trans h1
  refine (ev_actS (σ * τ) f w hw hz).trans ?_
  have h2 : ∀ y (hy : cls y = objAct σ (objAct τ j)), y = σ • τ • w →
      ev ((actS σ).map ((actS τ).map f)) y hy = (σ * τ) • ev f w hw := by
    rintro y hy rfl
    have h3 : cls (N := N) (τ • w) = objAct τ j := by rw [← hw, objAct_cls]
    refine (ev_actS σ ((actS τ).map f) (τ • w) h3 hy).trans ?_
    rw [mul_smul]
    exact congrArg (σ • ·) (ev_actS τ f w hw h3)
  exact (h2 _ hz' (mul_smul _ _ _)).symm

/-- P. 17: `π` acts trivially on `Π`. -/
@[montpellier "143, 17"]
theorem actS_of_mem {γ : S} (hγ : γ ∈ N) : actS (N := N) (Z := Z) γ = 𝟭 _ := by
  have h0 : ∀ j : OrbitGroupoid N Z, objAct γ j = j := fun j => by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep j
    exact cls_smul hγ z
  refine Functor.hext h0 fun j j' f => heq_of_ev (h0 j) (h0 j') fun z hz hz' => ?_
  obtain ⟨w, rfl⟩ : ∃ w, z = γ • w := ⟨γ⁻¹ • z, (smul_inv_smul _ _).symm⟩
  have hw : cls w = j := (cls_smul hγ w).symm.trans hz'
  exact (ev_actS γ f w hw hz).trans (ev_smul f hγ w hw).symm

/-- P. 17: the action of `G = 𝓔/π` on `Π`, by passage to the quotient. -/
@[montpellier "143, 17"]
def act : S ⧸ N → (OrbitGroupoid N Z ⥤ OrbitGroupoid N Z) :=
  Quotient.lift actS fun σ τ h => by
    have h1 : σ⁻¹ * τ ∈ N := QuotientGroup.leftRel_apply.1 h
    have h2 : actS (N := N) (Z := Z) τ = actS (σ⁻¹ * τ) ⋙ actS σ := by
      rw [← actS_mul, mul_inv_cancel_left]
    rw [h2, actS_of_mem h1, Functor.id_comp]

theorem act_mk (σ : S) : act (N := N) (Z := Z) (σ : S ⧸ N) = actS σ := rfl

/-- P. 17: `act` is an action of the group `G`. -/
@[montpellier "143, 17"]
theorem act_mul (g h : S ⧸ N) : act (N := N) (Z := Z) (g * h) = act h ⋙ act g := by
  induction g using QuotientGroup.induction_on with
  | _ σ =>
    induction h using QuotientGroup.induction_on with
    | _ τ => exact actS_mul σ τ

/-! ### The reconstruction of `𝓔` -/

/-- P. 18: the automorphism `ḡ` of `Π̃`, given by the permutation `s` of `Z`, is compatible with the
action of `g` on `Π`. -/
@[montpellier "143, 18"]
def IsCompat (hN : IsFree N Z) (g : S ⧸ N) (s : Equiv.Perm Z) : Prop :=
  permFunctor s ⋙ proj hN = proj hN ⋙ act g

theorem isCompat_mk (hN : IsFree N Z) (σ : S) : IsCompat hN (σ : S ⧸ N) (MulAction.toPerm σ) := by
  refine Functor.hext (fun _ => rfl) fun z z' _ => heq_of_eq ?_
  refine (eq_arr hN ?_).symm
  have h := ev_actS σ (arr hN z.pt z'.pt) z.pt rfl rfl
  rw [ev_arr] at h
  exact h

theorem IsCompat.mul {hN : IsFree N Z} {g h : S ⧸ N} {s t : Equiv.Perm Z} (hs : IsCompat hN g s)
    (ht : IsCompat hN h t) : IsCompat hN (g * h) (s * t) := by
  have h1 : permFunctor (s * t) = permFunctor t ⋙ permFunctor s := rfl
  have hs : permFunctor s ⋙ proj hN = proj hN ⋙ act g := hs
  have ht : permFunctor t ⋙ proj hN = proj hN ⋙ act h := ht
  change permFunctor (s * t) ⋙ proj hN = proj hN ⋙ act (g * h)
  rw [h1, act_mul, Functor.assoc, hs, ← Functor.assoc, ht, Functor.assoc]

/-- P. 18, `π = Aut(Π̃/Π)`: a permutation of `Z` compatible with the identity of `Π` is the action
of an element of `π`. -/
@[montpellier "143, 18"]
theorem exists_of_isCompat_one (hN : IsFree N Z) [Nonempty Z] {s : Equiv.Perm Z}
    (hs : IsCompat hN 1 s) : ∃ γ ∈ N, ∀ z, s z = γ • z := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have hs : permFunctor s ⋙ proj hN = proj hN ⋙ actS 1 := hs
  rw [actS_of_mem N.one_mem, Functor.comp_id] at hs
  have h0 : ∀ z, cls (N := N) (s z) = cls z := fun z => Functor.congr_obj hs ⟨z⟩
  obtain ⟨γ, hγ, h⟩ := cls_eq_iff.1 (h0 z₀)
  refine ⟨γ, hγ, fun z => ?_⟩
  have h1 : HEq (arr hN (s z₀) (s z)) (arr hN z₀ z) :=
    Functor.hcongr_hom hs (X := ⟨z₀⟩) (Y := ⟨z⟩) ⟨⟩
  have h2 : ∀ {j j' : OrbitGroupoid N Z} (f : j ⟶ j') (_ : j = cls z₀) (_ : j' = cls z)
      (_ : HEq f (arr hN z₀ z)) (w : Z) (hw : cls w = j), w = γ • z₀ → ev f w hw = γ • z := by
    rintro j j' f rfl rfl hf w hw rfl
    rw [eq_of_heq hf, ev_smul _ hγ z₀ rfl, ev_arr]
  rw [← h2 _ (h0 z₀) (h0 z) h1 (s z₀) rfl h.symm, ev_arr]

/-- P. 18: the group of the couples `(g, ḡ)`, `g ∈ G`, `ḡ ∈ Aut(Π̃)` compatible with `g`. -/
@[montpellier "143, 18"]
def beta (hN : IsFree N Z) : Subgroup ((S ⧸ N) × Equiv.Perm Z) where
  carrier := {x | IsCompat hN x.1 x.2}
  one_mem' := by
    have h := isCompat_mk hN (1 : S)
    rwa [show MulAction.toPerm (1 : S) = (1 : Equiv.Perm Z) from map_one (MulAction.toPermHom S Z)]
      at h
  mul_mem' hx hy := IsCompat.mul hx hy
  inv_mem' := by
    rintro ⟨g, s⟩ hx
    have hx : permFunctor s ⋙ proj hN = proj hN ⋙ act g := hx
    change permFunctor s⁻¹ ⋙ proj hN = proj hN ⋙ act g⁻¹
    have h1 : permFunctor s⁻¹ ⋙ permFunctor s = 𝟭 _ :=
      Functor.hext (fun z => congrArg Cover.mk (s.apply_symm_apply z.pt)) fun _ _ _ =>
        Subsingleton.helim rfl _ _
    have h2 : act g ⋙ act g⁻¹ = 𝟭 (OrbitGroupoid N Z) := by
      rw [← act_mul, inv_mul_cancel]
      exact actS_of_mem N.one_mem
    calc permFunctor s⁻¹ ⋙ proj hN = permFunctor s⁻¹ ⋙ (proj hN ⋙ act g) ⋙ act g⁻¹ := by
          rw [Functor.assoc, h2, Functor.comp_id]
      _ = (permFunctor s⁻¹ ⋙ permFunctor s) ⋙ proj hN ⋙ act g⁻¹ := by
          rw [← hx, Functor.assoc, Functor.assoc]
      _ = proj hN ⋙ act g⁻¹ := by rw [h1, Functor.id_comp]

/-- The homomorphism from `𝓔` to the group of the couples `(g, ḡ)`. -/
def toBeta (hN : IsFree N Z) : S →* beta hN where
  toFun σ := ⟨(σ, MulAction.toPerm σ), isCompat_mk hN σ⟩
  map_one' := Subtype.ext (Prod.ext rfl (map_one (MulAction.toPermHom S Z)))
  map_mul' σ τ := Subtype.ext (Prod.ext rfl (map_mul (MulAction.toPermHom S Z) σ τ))

/-- Pp. 16 to 18: `β(α(𝓔, G, π, Z))` is `(𝓔, G, π, Z)`. The group `𝓔` is isomorphic to the group of
the couples `(g, ḡ)` by `σ ↦ (σ mod π, action of σ on Z)`. -/
@[montpellier "143, 18"]
noncomputable def betaEquiv (hN : IsFree N Z) [Nonempty Z] : S ≃* beta hN :=
  MulEquiv.ofBijective (toBeta hN) <| by
    constructor
    · refine (injective_iff_map_eq_one _).2 fun σ h => ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
      obtain ⟨z⟩ := ‹Nonempty Z›
      exact hN σ ((QuotientGroup.eq_one_iff σ).1 h1) z (Equiv.congr_fun h2 z)
    · rintro ⟨⟨g, s⟩, hx⟩
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
      have h1 := (beta hN).mul_mem ((beta hN).inv_mem (toBeta hN σ).property) hx
      have h2 : IsCompat hN 1 ((MulAction.toPerm σ)⁻¹ * s) := by
        have h3 : IsCompat hN ((σ : S ⧸ N)⁻¹ * σ) ((MulAction.toPerm σ)⁻¹ * s) := h1
        rwa [inv_mul_cancel] at h3
      obtain ⟨γ, hγ, h⟩ := exists_of_isCompat_one hN h2
      refine ⟨σ * γ, Subtype.ext (Prod.ext ?_ (Equiv.ext fun z => ?_))⟩
      · exact QuotientGroup.mk_mul_of_mem σ hγ
      · change (σ * γ) • z = s z
        rw [mul_smul, ← h]
        exact smul_inv_smul σ (s z)

theorem betaEquiv_apply (hN : IsFree N Z) [Nonempty Z] (σ : S) :
    (betaEquiv hN σ).val = ((σ : S ⧸ N), MulAction.toPerm σ) := rfl

end Grothendieck.Folder143
