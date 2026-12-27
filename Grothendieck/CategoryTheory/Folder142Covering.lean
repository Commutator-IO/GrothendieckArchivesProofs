/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder142Lifting
import Grothendieck.Attr

/-!
# Folder 142, pages 90 to 93: the covering defined by a functor, and the lifts of an automorphism

Let `P : D → C` be a functor of groupoids. Page 91 factors it as `D → C̃ → C`, where `C̃` is a
« vrai revêtement » whose objects are the `π₀` of the fibres of `P` (first formula (45)). The
*Lemme* of pages 90 to 92 is stated for a functor of connected groupoids that is injective on the
`π₁` and for which `D → C̃` is injective, so that `D` is a full subgroupoid of `C̃`. This file
constructs `C̃`, proves these claims, and deduces the lemma from the case of a covering, which is in
`Folder142Lifting`. The last part is page 93.

The fibre of `P` at `x` is taken here in the homotopical sense: its objects are the pairs of an
object `d` of `D` and an arrow `P(d) → x`. With the strict fibres, made of the `d` with `P(d) = x`,
the groupoid `C̃` would not in general be a covering: an object `x` that is not of the form `P(d)`
would have no object above it. This reading is ours.

## Main results

* `cover`, `cover.proj`, `toCover`, `isCovering_proj`, `toCover_comp_proj`: the factorisation (45);
* `faithful_iff_injective`: for `D` connected, `P` is faithful if and only if it is injective on the
  `π₁` at one object;
* `isEquivalence_toCover`: then `D → C̃` is an equivalence of groupoids;
* `toCover_obj_injective_iff`: it is injective on the objects if and only if an arrow of `D` over an
  identity of `C` has equal ends;
* `exists_isIso_lift_iff_of_faithful`: the *Lemme* for `D`;
* `fibreEquiv`: (47); `exists_lift_iff_mem_transporter`: (48); `transporterEquiv`: (49).
-/

@[expose] public section

open CategoryTheory Grothendieck.Folder138

namespace Grothendieck.Folder142

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Groupoid.{v₁} C] [Groupoid.{v₂} D] (P : D ⥤ C)

/-! ### The factorisation (45) -/

/-- Two objects `(d, f : P(d) → x)`, `(d', f')` of the fibre at `x` are in the same component when
there is `φ : d → d'` with `f' ∘ P(φ) = f`. -/
def fibreSetoid (x : C) : Setoid (Σ d, P.obj d ⟶ x) where
  r a b := ∃ φ : a.1 ⟶ b.1, P.map φ ≫ b.2 = a.2
  iseqv :=
    { refl := fun a => ⟨𝟙 _, by simp⟩
      symm := fun {a b} ⟨φ, h⟩ => ⟨inv φ, by simp [← h]⟩
      trans := fun {a b c} ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨φ ≫ ψ, by simp [← h, ← h']⟩ }

/-- P. 91: the functor that sends `x` to the `π₀` of the fibre of `P` at `x`. -/
@[montpellier "142, 91"]
def fibrePi : C ⥤ Type (max u₂ v₁) where
  obj x := Quotient (fibreSetoid P x)
  map g := TypeCat.ofHom (Quotient.map (fun a => ⟨a.1, a.2 ≫ g⟩) fun _ _ ⟨φ, h⟩ =>
    ⟨φ, by simp [← h]⟩)
  map_id x := by
    ext a
    induction a using Quotient.ind
    exact congrArg (Quotient.mk _) (Sigma.ext rfl (heq_of_eq (Category.comp_id _)))
  map_comp g h := by
    ext a
    induction a using Quotient.ind
    exact congrArg (Quotient.mk _) (Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _).symm))

theorem fibrePi_map_id {x : C} (a : (fibrePi P).obj x) : (fibrePi P).map (𝟙 x) a = a :=
  congrArg (fun k : (fibrePi P).obj x ⟶ (fibrePi P).obj x => k a) ((fibrePi P).map_id x)

theorem fibrePi_map_comp {x y z : C} (g : x ⟶ y) (h : y ⟶ z) (a : (fibrePi P).obj x) :
    (fibrePi P).map h ((fibrePi P).map g a) = (fibrePi P).map (g ≫ h) a :=
  (congrArg (fun k : (fibrePi P).obj x ⟶ (fibrePi P).obj z => k a)
    ((fibrePi P).map_comp g h)).symm

/-- P. 91, (45): the covering `C̃` defined by `P`. Its objects are the pairs of an object `x` of `C`
and an element of the `π₀` of the fibre at `x`. -/
@[montpellier "142, 91"]
abbrev cover := (fibrePi P).Elements

/-- P. 91: the projection `C̃ → C`. -/
@[montpellier "142, 91"]
abbrev cover.proj : cover P ⥤ C := Functor.Elements.π (fibrePi P)

/-- P. 91, (45): the canonical functor `D → C̃`. -/
@[montpellier "142, 91"]
def toCover : D ⥤ cover P where
  obj d := (fibrePi P).elementsMk (P.obj d) (Quotient.mk _ ⟨d, 𝟙 _⟩)
  map φ := Functor.Elements.homMk (P.map φ) (Quotient.sound ⟨φ, by simp⟩)
  map_id d := Functor.Elements.hom_ext (P.map_id d)
  map_comp φ ψ := Functor.Elements.hom_ext (P.map_comp φ ψ)

/-- P. 91: `P` is the composite `D → C̃ → C`. -/
@[montpellier "142, 91"]
theorem toCover_comp_proj : toCover P ⋙ cover.proj P = P := rfl

/-- P. 91: `C̃ → C` is a covering. -/
@[montpellier "142, 91"]
theorem isCovering_proj : IsCovering (cover.proj P) := by
  constructor
  · intro a
    constructor
    · rintro ⟨⟨b⟩, ⟨f, hf⟩⟩ ⟨⟨b'⟩, ⟨f', hf'⟩⟩ h
      obtain ⟨h1, h2⟩ := Sigma.ext_iff.1 h
      cases h1
      cases eq_of_heq h2
      obtain rfl : b = b' := hf.symm.trans hf'
      rfl
    · rintro ⟨y, f⟩
      exact ⟨⟨(fibrePi P).elementsMk y ((fibrePi P).map f a.val),
        Functor.Elements.homMk f rfl⟩, rfl⟩
  · intro b
    constructor
    · rintro ⟨⟨a⟩, ⟨f, hf⟩⟩ ⟨⟨a'⟩, ⟨f', hf'⟩⟩ h
      obtain ⟨h1, h2⟩ := Sigma.ext_iff.1 h
      cases h1
      cases eq_of_heq h2
      have h3 := congrArg ((fibrePi P).map (inv f)) (hf.trans hf'.symm)
      rw [fibrePi_map_comp, fibrePi_map_comp, IsIso.hom_inv_id, fibrePi_map_id,
        fibrePi_map_id] at h3
      obtain rfl : a = a' := h3
      rfl
    · rintro ⟨y, f⟩
      refine ⟨⟨(fibrePi P).elementsMk y ((fibrePi P).map (inv f) b.val),
        Functor.Elements.homMk f ?_⟩, rfl⟩
      rw [fibrePi_map_comp, IsIso.inv_hom_id]
      exact fibrePi_map_id P b.val

/-- The canonical functor `D → C̃` is full, for every `P`. -/
instance : (toCover P).Full where
  map_surjective {d d'} f := by
    obtain ⟨φ, hφ⟩ := Quotient.exact f.map_val
    refine ⟨φ, Functor.Elements.hom_ext ?_⟩
    have h : P.map φ ≫ 𝟙 _ = 𝟙 _ ≫ f.hom := hφ
    rw [Category.comp_id, Category.id_comp] at h
    exact h

/-- Every object of `C̃` is isomorphic to the image of an object of `D`. -/
instance : (toCover P).EssSurj where
  mem_essImage c := by
    obtain ⟨⟨d, f⟩, h⟩ := Quotient.exists_rep c.val
    refine ⟨d, ⟨asIso (Functor.Elements.homMk (x := (toCover P).obj d) f ?_)⟩⟩
    rw [← h]
    exact congrArg (Quotient.mk _) (Sigma.ext rfl (heq_of_eq (Category.id_comp _)))

instance [P.Faithful] : (toCover P).Faithful where
  map_injective h := P.map_injective (congrArg Functor.Elements.Hom.hom h)

/-- P. 91: when `P` is faithful, `D` is equivalent to `C̃` by the canonical functor. -/
@[montpellier "142, 91"]
theorem isEquivalence_toCover [P.Faithful] : (toCover P).IsEquivalence where

variable {P} in
/-- P. 90: for `D` connected, `P` is faithful if and only if it is injective on the `π₁`; it is
enough to look at one object `e`. -/
@[montpellier "142, 90"]
theorem faithful_iff_injective {e : D} (he : ∀ d, Nonempty (e ⟶ d)) :
    P.Faithful ↔ Function.Injective (P.mapEnd (X := e)) := by
  constructor
  · intro _ a b h
    exact End.ext (P.map_injective (congrArg End.asHom h))
  · intro h
    refine ⟨fun {x y} f f' hf => ?_⟩
    obtain ⟨a⟩ := he x
    obtain ⟨b⟩ := he y
    have h1 : (.of (a ≫ f ≫ inv b) : End e) = .of (a ≫ f' ≫ inv b) := by
      refine h (End.ext ?_)
      change P.map (a ≫ f ≫ inv b) = P.map (a ≫ f' ≫ inv b)
      simp only [Functor.map_comp, hf]
    exact (cancel_mono _).1 ((cancel_epi _).1 (congrArg End.asHom h1))

/-- P. 91: the condition of the *Lemme* that `D → C̃` be injective on the objects means that an
arrow of `D` over an identity of `C` has equal ends. -/
@[montpellier "142, 91"]
theorem toCover_obj_injective_iff : Function.Injective (toCover P).obj ↔
    ∀ (d d' : D) (φ : d ⟶ d') (h : P.obj d = P.obj d'), P.map φ = eqToHom h → d = d' := by
  constructor
  · intro hinj d d' φ h hφ
    refine hinj (Functor.Elements.ext _ _ h ?_)
    exact Quotient.sound (s := fibreSetoid P _) (a := ⟨d, 𝟙 _ ≫ eqToHom h⟩) (b := ⟨d', 𝟙 _⟩)
      ⟨φ, by simp [hφ]⟩
  · intro H d d' h
    have h0 : P.obj d = P.obj d' := congrArg Functor.Elements.obj h
    have h1 : (fibrePi P).map (eqToHom h0) ((toCover P).obj d).val = ((toCover P).obj d').val := by
      have : ∀ {a b : cover P} (hab : a = b),
          (fibrePi P).map (eqToHom (congrArg Functor.Elements.obj hab)) a.val = b.val := by
        rintro a _ rfl
        rw [eqToHom_refl]
        exact fibrePi_map_id P a.val
      exact this h
    obtain ⟨φ, hφ⟩ := Quotient.exact h1
    have hφ : P.map φ ≫ 𝟙 _ = 𝟙 _ ≫ eqToHom h0 := hφ
    rw [Category.comp_id, Category.id_comp] at hφ
    exact H d d' φ h0 hφ

/-- P. 91: the subgroup `Π₀'` is the same for `P` and for the covering `C̃`. -/
theorem image_toCover (e : D) :
    image (cover.proj P) ((toCover P).obj e) = image P e := by
  ext g
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨.of ((toCover P).preimage γ.asHom), End.ext
      (congrArg Functor.Elements.Hom.hom ((toCover P).map_preimage γ.asHom))⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨.of ((toCover P).map γ.asHom), rfl⟩

/-! ### The lemma for `D` -/

/-- Transport of lifts along an isomorphism of groupoids over `C`. -/
theorem IsLift.transport {D₁ : Type*} [Groupoid D₁] {P₁ : D₁ ⥤ C} {P : D ⥤ C} (e : IsoCat D D₁)
    (h : e.functor ⋙ P₁ = P) {Θ : ObjAut C} {F : D ⥤ D} (hF : IsLift P Θ F) :
    IsLift P₁ Θ (e.inverse ⋙ F ⋙ e.functor) := by
  have hF : F ⋙ P = P ⋙ Θ.toFunctor := hF
  change (e.inverse ⋙ F ⋙ e.functor) ⋙ P₁ = P₁ ⋙ Θ.toFunctor
  rw [Functor.assoc, Functor.assoc, h, hF, ← h, Functor.assoc, ← Functor.assoc, e.counit_eq,
    Functor.id_comp]

/-- A fully faithful functor that is injective on the objects is an isomorphism onto the full
subgroupoid on its image. -/
theorem isIso_lift_range {D₁ : Type*} [Groupoid D₁] (j : D ⥤ D₁) [j.Full] [j.Faithful]
    (hj : Function.Injective j.obj) (S : ObjectProperty D₁)
    (hS : ∀ c, S c ↔ c ∈ Set.range j.obj) :
    (S.lift j fun d => (hS _).2 ⟨d, rfl⟩).IsIso where
  faithful := inferInstance
  full := inferInstance
  bijective_obj := by
    constructor
    · intro d d' h
      exact hj (congrArg ObjectProperty.FullSubcategory.obj h)
    · rintro ⟨c, hc⟩
      obtain ⟨d, rfl⟩ := (hS c).1 hc
      exact ⟨d, rfl⟩

/-- Pp. 90–92, *Lemme*: let `P : D → C` be a functor of groupoids with `D` connected, injective on
the `π₁` (`P` is faithful, see `faithful_iff_injective`), and such that `D → C̃` is injective on the
objects. An automorphism `Θ` of `C` that fixes the objects lifts to an automorphism of `D` that
fixes `x₀'` if and only if the image `Π₀'` of `π₁(D, x₀')` is stable by `Θ` and the set of objects
of `D`, seen in `C̃`, is stable by the lift `Θ̃` of `Θ` to `C̃` that fixes `x₀'`. This lift exists
by the first condition (`exists_isIso_lift_iff`) and is unique (`lift_unique`). -/
@[montpellier "142, 90–92"]
theorem exists_isIso_lift_iff_of_faithful [P.Faithful] (hinj : Function.Injective (toCover P).obj)
    (Θ : ObjAut C) {e : D} (he : ∀ d, Nonempty (e ⟶ d)) :
    (∃ F, IsLift P Θ F ∧ F.IsIso ∧ F.obj e = e) ↔
      (image P e).map (ObjAut.vertex (P.obj e) Θ).toMonoidHom = image P e ∧
        ∀ F, IsLift (cover.proj P) Θ F → F.obj ((toCover P).obj e) = (toCover P).obj e →
          ∀ c, F.obj c ∈ Set.range (toCover P).obj ↔ c ∈ Set.range (toCover P).obj := by
  let S : ObjectProperty (cover P) := fun c => c ∈ Set.range (toCover P).obj
  let k : D ⥤ S.FullSubcategory := S.lift (toCover P) fun d => ⟨d, rfl⟩
  have hk : k.IsIso := isIso_lift_range (toCover P) hinj S fun _ => Iff.rfl
  let i : IsoCat D S.FullSubcategory := k.asIsomorphism
  have hi : i.functor ⋙ (S.ι ⋙ cover.proj P) = P := rfl
  have hi' : i.inverse ⋙ P = S.ι ⋙ cover.proj P :=
    congrArg (fun G => G ⋙ (S.ι ⋙ cover.proj P)) i.counit_eq
  have hie : i.inverse.obj (k.obj e) = e := (Functor.congr_obj i.unit_eq e).symm
  have hcov := isCovering_proj P
  have hconn : ∀ c, Nonempty ((toCover P).obj e ⟶ c) := fun c => by
    obtain ⟨v⟩ := he ((toCover P).objPreimage c)
    exact ⟨(toCover P).map v ≫ ((toCover P).objObjPreimageIso c).hom⟩
  have hD : (∃ F, IsLift P Θ F ∧ F.IsIso ∧ F.obj e = e) ↔
      ∃ F', IsLift (S.ι ⋙ cover.proj P) Θ F' ∧ F'.IsIso ∧ F'.obj (k.obj e) = k.obj e := by
    constructor
    · rintro ⟨F, hF, _, hFe⟩
      refine ⟨_, hF.transport i hi, inferInstance, ?_⟩
      change k.obj (F.obj (i.inverse.obj (k.obj e))) = k.obj e
      rw [hie, hFe]
    · rintro ⟨F, hF, _, hFe⟩
      refine ⟨_, hF.transport i.symm hi', inferInstance, ?_⟩
      change i.inverse.obj (F.obj (k.obj e)) = e
      rw [hFe, hie]
  rw [hD, exists_isIso_lift_full_iff S hcov Θ (k.obj e) hconn, ← image_toCover P e]
  constructor
  · rintro ⟨F, hF, hiso, hFe, hS⟩
    refine ⟨(exists_isIso_lift_iff hcov Θ hconn).1 ⟨F, hF, hiso, hFe⟩, fun F' hF' hFe' => ?_⟩
    rw [lift_unique hcov hF' hF hconn (hFe'.trans hFe.symm)]
    exact hS
  · rintro ⟨h1, h2⟩
    obtain ⟨F, hF, hiso, hFe⟩ := (exists_isIso_lift_iff hcov Θ hconn).2 h1
    exact ⟨F, hF, hiso, hFe, h2 F hF hFe⟩

/-! ### Page 93: the lifts and the transporter -/

section Transporter

variable {P} (hP : IsCovering P) (e : D)

/-- The point `x₀'` of the fibre `E₀` at its image `x₀`. -/
def basePoint : Fibre P (P.obj e) := ⟨e, rfl⟩

theorem endpoint_one {x : C} (a : Fibre P x) : endpoint hP 1 a = a :=
  (fibreAction hP).one_smul a

theorem endpoint_mul {x : C} (g h : End x) (a : Fibre P x) :
    endpoint hP (g * h) a = endpoint hP g (endpoint hP h a) := (fibreAction hP).mul_smul g h a

/-- P. 93: `Π₀'` is the stabiliser of `x₀'` in `Π₀`. -/
@[montpellier "142, 93"]
theorem mem_image_iff (g : End (P.obj e)) :
    g ∈ image P e ↔ endpoint hP g (basePoint e) = basePoint e := by
  rw [endpoint_eq_iff]
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨γ.asHom, HEq.rfl⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨.of φ, End.ext (eq_of_heq hφ)⟩

theorem endpoint_basePoint_eq_iff (g h : End (P.obj e)) :
    endpoint hP g (basePoint e) = endpoint hP h (basePoint e) ↔ g⁻¹ * h ∈ image P e := by
  rw [mem_image_iff hP, endpoint_mul]
  constructor
  · intro h1
    rw [← h1, ← endpoint_mul, inv_mul_cancel, endpoint_one]
  · intro h1
    conv_lhs => rw [← h1, ← endpoint_mul, mul_inv_cancel, endpoint_one]

/-- P. 93, (47): `Π₀/Π₀' ≃ E₀`, the class of `g` going to `g · x₀'`, for `D` connected. -/
@[montpellier "142, 93"]
noncomputable def fibreEquiv (hD : ∀ d d' : D, Nonempty (d ⟶ d')) :
    End (P.obj e) ⧸ image P e ≃ Fibre P (P.obj e) :=
  Equiv.ofBijective (Quotient.lift (fun g => endpoint hP g (basePoint e)) fun g h hgh =>
    (endpoint_basePoint_eq_iff hP e g h).2 (QuotientGroup.leftRel_apply.1 hgh)) <| by
    constructor
    · intro a b
      induction a using Quotient.ind
      induction b using Quotient.ind
      exact fun h => Quotient.sound (QuotientGroup.leftRel_apply.2
        ((endpoint_basePoint_eq_iff hP e _ _).1 h))
    · intro a
      obtain ⟨g, hg⟩ := exists_endpoint_eq hP hD (basePoint e) a
      exact ⟨Quotient.mk _ g, hg⟩

theorem fibreEquiv_mk (hD : ∀ d d' : D, Nonempty (d ⟶ d')) (g : End (P.obj e)) :
    fibreEquiv hP e hD (g : End (P.obj e) ⧸ image P e) = endpoint hP g (basePoint e) := rfl

/-- P. 93, (47): the bijection is compatible with the actions of `Π₀`. -/
@[montpellier "142, 93"]
theorem fibreEquiv_smul (hD : ∀ d d' : D, Nonempty (d ⟶ d')) (g : End (P.obj e))
    (q : End (P.obj e) ⧸ image P e) :
    fibreEquiv hP e hD (g • q) = endpoint hP g (fibreEquiv hP e hD q) := by
  induction q using Quotient.ind with
  | _ h => exact endpoint_mul hP g h _

/-- P. 93, (48): the transporter `Transp(Π₀', Θ(Π₀'))` of the `g` in `Π₀` with
`g Π₀' g⁻¹ = Θ(Π₀')`. -/
@[montpellier "142, 93"]
def transporter (P : D ⥤ C) (e : D) (Θ : ObjAut C) : Set (End (P.obj e)) :=
  {g | (image P e).map (MulAut.conj g).toMonoidHom =
    (image P e).map (ObjAut.vertex (P.obj e) Θ).toMonoidHom}

theorem mem_map_conj_iff (g h : End (P.obj e)) :
    h ∈ (image P e).map (MulAut.conj g).toMonoidHom ↔
      endpoint hP h (endpoint hP g (basePoint e)) = endpoint hP g (basePoint e) := by
  rw [← endpoint_mul, eq_comm, endpoint_basePoint_eq_iff, ← mul_assoc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    change g⁻¹ * (g * k * g⁻¹) * g ∈ _
    have h1 : g⁻¹ * (g * k * g⁻¹) * g = k := by group
    rwa [h1]
  · intro hk
    refine ⟨_, hk, ?_⟩
    change g * (g⁻¹ * h * g) * g⁻¹ = h
    group

/-- The existence of a lift that sends `a` to `b`, two elements of the fibre at `x`, in terms of
their stabilisers. -/
theorem exists_lift_fibre_iff (hD : ∀ d d' : D, Nonempty (d ⟶ d')) (Θ : ObjAut C) {x : C}
    (a b : Fibre P x) : (∃ F, IsLift P Θ F ∧ F.obj a.val = b.val) ↔
      ∀ h : End x, endpoint hP h a = a → endpoint hP (ObjAut.vertex x Θ h) b = b := by
  constructor
  · rintro ⟨F, hF, hFa⟩ h ha
    have h1 : hF.onFibre a = b := Subtype.ext hFa
    have h2 := hF.isCompatible hP h a
    rwa [ha, h1, eq_comm] at h2
  · intro H
    refine (exists_lift_iff hP Θ (hD a.val) (b.property.trans a.property.symm)).2 fun γ => ?_
    let g : End x := .of (eqToHom a.property.symm ≫ P.map γ ≫ eqToHom a.property)
    have hg : HEq (P.map γ) g.asHom := by simp [g]
    obtain ⟨γ', hγ'⟩ := (endpoint_eq_iff hP _ _ _).1
      (H g ((endpoint_eq_iff hP g a a).2 ⟨γ, hg⟩))
    exact ⟨γ', hγ'.trans (heq_map Θ a.property a.property hg).symm⟩

/-- P. 93, (48): `Θ` lifts to an automorphism of `D` that sends `x₀'` to `g · x₀'` if and only if
`g Π₀' g⁻¹ = Θ(Π₀')`. -/
@[montpellier "142, 93"]
theorem exists_lift_iff_mem_transporter (hD : ∀ d d' : D, Nonempty (d ⟶ d')) (Θ : ObjAut C)
    (g : End (P.obj e)) :
    (∃ F, IsLift P Θ F ∧ F.IsIso ∧ F.obj e = (endpoint hP g (basePoint e)).val) ↔
      g ∈ transporter P e Θ := by
  have h1 : (∃ F, IsLift P Θ F ∧ F.obj e = (endpoint hP g (basePoint e)).val) ↔
      (image P e).map (ObjAut.vertex (P.obj e) Θ).toMonoidHom ≤
        (image P e).map (MulAut.conj g).toMonoidHom := by
    refine (exists_lift_fibre_iff hP hD Θ (basePoint e) (endpoint hP g (basePoint e))).trans ?_
    rw [Subgroup.map_le_iff_le_comap]
    refine forall_congr' fun h => ?_
    rw [← mem_image_iff, Subgroup.mem_comap, mem_map_conj_iff hP]
    rfl
  have h2 : (∃ G, IsLift P Θ⁻¹ G ∧ G.obj (endpoint hP g (basePoint e)).val = e) ↔
      (image P e).map (MulAut.conj g).toMonoidHom ≤
        (image P e).map (ObjAut.vertex (P.obj e) Θ).toMonoidHom := by
    refine (exists_lift_fibre_iff hP hD Θ⁻¹ (endpoint hP g (basePoint e)) (basePoint e)).trans ?_
    refine forall_congr' fun h => ?_
    rw [← mem_image_iff, ← mem_map_conj_iff]
    refine imp_congr_right fun _ => ⟨fun h' => ⟨_, h', ?_⟩, ?_⟩
    · change ObjAut.vertex _ Θ (ObjAut.vertex _ Θ⁻¹ h) = h
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    · rintro ⟨k, hk, rfl⟩
      change ObjAut.vertex _ Θ⁻¹ (ObjAut.vertex _ Θ k) ∈ _
      rwa [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  constructor
  · rintro ⟨F, hF, hiso, hFe⟩
    obtain ⟨G, hFG, -, hG⟩ := hF.exists_inverse
    exact le_antisymm (h2.1 ⟨G, hG, hFe ▸ Functor.congr_obj hFG e⟩) (h1.1 ⟨F, hF, hFe⟩)
  · intro hg
    obtain ⟨F, hF, hFe⟩ := h1.2 (le_of_eq hg.symm)
    obtain ⟨G, hG, hGe⟩ := h2.2 (le_of_eq hg)
    exact ⟨F, hF, isIso_of_lifts hP Θ hF hG (hD e) hFe hGe, hFe⟩

include hP in
/-- P. 93: `Θ` lifts to an automorphism of `D` if and only if `Θ(Π₀')` is conjugate to `Π₀'` in
`Π₀`. -/
@[montpellier "142, 93"]
theorem exists_isIso_lift_iff_conj (hD : ∀ d d' : D, Nonempty (d ⟶ d')) (Θ : ObjAut C) :
    (∃ F, IsLift P Θ F ∧ F.IsIso) ↔ ∃ g : End (P.obj e),
      (image P e).map (MulAut.conj g).toMonoidHom =
        (image P e).map (ObjAut.vertex (P.obj e) Θ).toMonoidHom := by
  constructor
  · rintro ⟨F, hF, hiso⟩
    obtain ⟨g, hg⟩ := exists_endpoint_eq hP hD (basePoint e) (hF.onFibre (basePoint e))
    exact ⟨g, (exists_lift_iff_mem_transporter hP e hD Θ g).1
      ⟨F, hF, hiso, (congrArg Subtype.val hg).symm⟩⟩
  · rintro ⟨g, hg⟩
    obtain ⟨F, hF, hiso, -⟩ := (exists_lift_iff_mem_transporter hP e hD Θ g).2 hg
    exact ⟨F, hF, hiso⟩

/-- P. 93, (49): `Π₀'` operates on the right on the transporter, by `g ↦ gα`. -/
@[montpellier "142, 93"]
theorem mul_mem_transporter {Θ : ObjAut C} {g α : End (P.obj e)} (hg : g ∈ transporter P e Θ)
    (hα : α ∈ image P e) : g * α ∈ transporter P e Θ := by
  refine Eq.trans ?_ hg
  rw [map_mul]
  change (image P e).map ((MulAut.conj g).toMonoidHom.comp (MulAut.conj α).toMonoidHom) = _
  rw [← Subgroup.map_map]
  congr 1
  ext h
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact mul_mem (mul_mem hα hk) (inv_mem hα)
  · intro hh
    refine ⟨α⁻¹ * h * α, mul_mem (mul_mem (inv_mem hα) hh) hα, ?_⟩
    change α * (α⁻¹ * h * α) * α⁻¹ = h
    group

/-- P. 93: when `Θ` is changed by an inner automorphism of `Π₀`, the transporter is translated; so
the condition of `exists_isIso_lift_iff_conj` only depends on the exterior action of `Θ`. -/
@[montpellier "142, 93"]
theorem mul_mem_transporter_iff {Θ Θ' : ObjAut C} (a : End (P.obj e))
    (h : ObjAut.vertex (P.obj e) Θ' = MulAut.conj a * ObjAut.vertex (P.obj e) Θ)
    (g : End (P.obj e)) : a * g ∈ transporter P e Θ' ↔ g ∈ transporter P e Θ := by
  have h1 : ∀ φ : MulAut (End (P.obj e)), (image P e).map (MulAut.conj a * φ).toMonoidHom =
      ((image P e).map φ.toMonoidHom).map (MulAut.conj a).toMonoidHom := fun φ => by
    rw [Subgroup.map_map]
    rfl
  change (image P e).map (MulAut.conj (a * g)).toMonoidHom = _ ↔ _
  rw [h, map_mul, h1, h1]
  exact (Subgroup.map_injective (MulAut.conj a).injective).eq_iff

/-- The equivalence relation defined on the transporter by the right action of `Π₀'`. -/
def transporterSetoid (P : D ⥤ C) (e : D) (Θ : ObjAut C) : Setoid (transporter P e Θ) :=
  (QuotientGroup.leftRel (image P e)).comap Subtype.val

/-- P. 93, (49): the automorphisms of `D` that lift `Θ` correspond to the elements of
`Transp(Π₀', Θ(Π₀'))/Π₀'`, the class of `g` going to the lift that sends `x₀'` to `g · x₀'`. -/
@[montpellier "142, 93"]
noncomputable def transporterEquiv (hD : ∀ d d' : D, Nonempty (d ⟶ d')) (Θ : ObjAut C) :
    Quotient (transporterSetoid P e Θ) ≃ {F : D ⥤ D // IsLift P Θ F ∧ F.IsIso} := by
  have H := fun g : transporter P e Θ =>
    (exists_lift_iff_mem_transporter hP e hD Θ g.val).2 g.property
  refine Equiv.ofBijective (Quotient.lift
    (fun g => ⟨(H g).choose, (H g).choose_spec.1, (H g).choose_spec.2.1⟩) ?_) ⟨?_, ?_⟩
  · intro g h hgh
    refine Subtype.ext (lift_unique hP (H g).choose_spec.1 (H h).choose_spec.1 (hD e) ?_)
    rw [(H g).choose_spec.2.2, (H h).choose_spec.2.2]
    exact congrArg Subtype.val ((endpoint_basePoint_eq_iff hP e _ _).2
      (QuotientGroup.leftRel_apply.1 hgh))
  · intro a b
    induction a using Quotient.ind with
    | _ g =>
      induction b using Quotient.ind with
      | _ h =>
        intro hgh
        have h1 : (H g).choose.obj e = (H h).choose.obj e :=
          congrArg (fun F => F.val.obj e) hgh
        rw [(H g).choose_spec.2.2, (H h).choose_spec.2.2] at h1
        exact Quotient.sound (QuotientGroup.leftRel_apply.2
          ((endpoint_basePoint_eq_iff hP e _ _).1 (Subtype.ext h1)))
  · rintro ⟨F, hF, hiso⟩
    obtain ⟨g, hg⟩ := exists_endpoint_eq hP hD (basePoint e) (hF.onFibre (basePoint e))
    have hFe : F.obj e = (endpoint hP g (basePoint e)).val := (congrArg Subtype.val hg).symm
    let g' : transporter P e Θ :=
      ⟨g, (exists_lift_iff_mem_transporter hP e hD Θ g).1 ⟨F, hF, hiso, hFe⟩⟩
    exact ⟨Quotient.mk _ g', Subtype.ext (lift_unique hP (H g').choose_spec.1 hF (hD e)
      ((H g').choose_spec.2.2.trans hFe.symm))⟩

/-- The lift attached to the class of `g` sends `x₀'` to `g · x₀'`. -/
theorem transporterEquiv_obj (hD : ∀ d d' : D, Nonempty (d ⟶ d')) (Θ : ObjAut C)
    (g : transporter P e Θ) :
    (transporterEquiv hP e hD Θ (Quotient.mk _ g)).val.obj e =
      (endpoint hP g.val (basePoint e)).val :=
  ((exists_lift_iff_mem_transporter hP e hD Θ g.val).2 g.property).choose_spec.2.2

end Transporter

end Grothendieck.Folder142
