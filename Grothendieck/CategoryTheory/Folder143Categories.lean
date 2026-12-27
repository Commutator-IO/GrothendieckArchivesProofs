/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder143Equivalence
import Grothendieck.Attr

/-!
# Folder 143, pages 16 to 18: the equivalence of the categories `C` and `C'`

Page 16 considers the systems `1 → π → 𝓔 → G → 1`, `Z`, where `Z` is a non-empty `𝓔`-set on which
`π` acts freely, and the systems `(Π, Π̃, p, G, u)`, where `Π` is a connected groupoid, `p : Π̃ → Π`
a universal covering and `u` an action of `G` on `Π`. It says that they form categories `C` and `C'`
and announces equivalences `α : C → C'`, `β : C' → C`, quasi-inverse to each other. Pages 17 and 18
define `α` and `β` on the objects.

The page does not say what the morphisms are. We take the evident ones:

* in `C`, a homomorphism `φ : 𝓔 → 𝓔'` with `φ(π) ⊂ π'` and a map `f : Z → Z'` compatible with `φ`;
* in `C'`, functors `Π → Π'` and `Π̃ → Π̃'` and a homomorphism `G → G'`, compatible with `p`, `p'`
  and with the actions.

The group `G` is `𝓔/π` in the objects of `C`. A universal covering of `Π` is a covering by a
groupoid that has one and only one arrow between two objects. The proofs are ours.

## Main results

* `ExtData`, `CovData`: the categories `C` and `C'`;
* `alpha`, `isEquivalence_alpha`: the functor `α` is an equivalence;
* `betaFunctor`, `betaAlpha`, `alphaBeta`: the functor `β`, given on the objects by the couples
  `(g, ḡ)` of page 18, is quasi-inverse to `α`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace Grothendieck.Folder143

/-! ### Coverings -/

section Covering

variable {P E Q : Type*} [Groupoid P] [Groupoid E] [Groupoid Q]

/-- Functors with values in a groupoid with at most one arrow between two objects are equal if they
are equal on the objects. -/
theorem functor_ext_of_subsingleton {F F' : P ⥤ E} (hE : ∀ x y : E, Subsingleton (x ⟶ y))
    (h : ∀ x, F.obj x = F'.obj x) : F = F' :=
  Functor.hext h fun x y f => by
    have := hE (F.obj x) (F.obj y)
    exact Subsingleton.helim (by rw [h x, h y]) _ _

/-- Two functors on `Π` with the same composite with a covering that is onto on the objects are
equal. -/
theorem functor_unique_of_covering {p : E ⥤ P} (hp : p.toPrefunctor.IsCovering)
    (hs : Function.Surjective p.obj) {F F' : P ⥤ Q} (h : p ⋙ F = p ⋙ F') : F = F' := by
  refine Functor.hext (fun x => ?_) fun x y f => ?_
  · obtain ⟨z, rfl⟩ := hs x
    exact Functor.congr_obj h z
  · obtain ⟨z, rfl⟩ := hs x
    obtain ⟨⟨z', e⟩, he⟩ := (hp.star_bijective z).2 ⟨y, f⟩
    obtain ⟨rfl, he⟩ := Sigma.ext_iff.1 he
    obtain rfl := eq_of_heq he
    exact Functor.hcongr_hom h e

/-- A covering of a connected groupoid by a non-empty groupoid is onto on the objects. -/
theorem obj_surjective {p : E ⥤ P} (hp : p.toPrefunctor.IsCovering) [hE : Nonempty E]
    (hP : ∀ x y : P, Nonempty (x ⟶ y)) : Function.Surjective p.obj := fun x => by
  obtain ⟨a⟩ := hE
  obtain ⟨f⟩ := hP (p.obj a) x
  obtain ⟨⟨z, e⟩, he⟩ := (hp.star_bijective a).2 ⟨x, f⟩
  exact ⟨z, (Sigma.ext_iff.1 he).1⟩

/-- A map `Y → Z` as a functor. -/
def coverMap {Y Z : Type*} (s : Y → Z) : Cover Y ⥤ Cover Z where
  obj z := ⟨s z.pt⟩
  map _ := ⟨⟩

/-- Two maps `Y → Z` with the same composite with `p` and the same value at one point are equal. -/
theorem coverMap_unique {Y Z : Type*} {p : Cover Z ⥤ P} (hp : p.toPrefunctor.IsCovering)
    {s s' : Y → Z} (h : coverMap s ⋙ p = coverMap s' ⋙ p) (a : Y) (ha : s a = s' a) :
    s = s' := by
  funext z
  have h1 : HEq (edge p (s a) (s z)) (edge p (s' a) (s' z)) :=
    Functor.hcongr_hom h (X := ⟨a⟩) (Y := ⟨z⟩) ⟨⟩
  have h2 : p.obj ⟨s z⟩ = p.obj ⟨s' z⟩ := Functor.congr_obj h ⟨z⟩
  rw [← ha] at h1
  exact lift_unique hp h2 h1

end Covering

/-! ### The category `C` -/

/-- P. 16: the systems `1 → π → 𝓔 → G → 1`, `Z`, where `Z` is a non-empty `𝓔`-set on which `π` acts
freely. Here `𝓔` is `S`, `π` is `N` and `G` is `S ⧸ N`. -/
@[montpellier "143, 16"]
structure ExtData where
  /-- The group `𝓔`. -/
  S : Type u
  [group : Group S]
  /-- The subgroup `π`. -/
  N : Subgroup S
  [normal : N.Normal]
  /-- The set `Z`. -/
  Z : Type u
  [action : MulAction S Z]
  [nonempty : Nonempty Z]
  free : IsFree N Z

attribute [instance] ExtData.group ExtData.normal ExtData.action ExtData.nonempty

namespace ExtData

/-- The morphisms of the category `C`; the page does not describe them. -/
@[ext]
structure Hom (X Y : ExtData.{u}) where
  /-- The homomorphism `𝓔 → 𝓔'`. -/
  φ : X.S →* Y.S
  map_mem : ∀ γ ∈ X.N, φ γ ∈ Y.N
  /-- The map `Z → Z'`. -/
  f : X.Z → Y.Z
  map_smul : ∀ (σ : X.S) (z : X.Z), f (σ • z) = φ σ • f z

/-- P. 16: the category `C`. -/
@[montpellier "143, 16"]
instance : Category ExtData.{u} where
  Hom := Hom
  id X := ⟨MonoidHom.id _, fun _ h => h, id, fun _ _ => rfl⟩
  comp a b := ⟨b.φ.comp a.φ, fun γ h => b.map_mem _ (a.map_mem γ h), b.f ∘ a.f, fun σ z =>
    (congrArg b.f (a.map_smul σ z)).trans (b.map_smul _ _)⟩

/-- A morphism of `C` is determined by the map `Z → Z'` and by the homomorphism `G → G'`. -/
theorem hom_ext {X Y : ExtData.{u}} {a b : Hom X Y} (hf : a.f = b.f)
    (h : ∀ σ, (a.φ σ : Y.S ⧸ Y.N) = b.φ σ) : a = b := by
  refine Hom.ext (MonoidHom.ext fun σ => ?_) hf
  obtain ⟨z⟩ := X.nonempty
  have h1 : (a.φ σ)⁻¹ * b.φ σ ∈ Y.N := QuotientGroup.eq.1 (h σ)
  refine inv_mul_eq_one.1 (Y.free _ h1 (a.f z) ?_)
  rw [mul_smul, inv_smul_eq_iff, ← a.map_smul, hf, b.map_smul]

end ExtData

/-! ### The category `C'` -/

/-- P. 16: the systems `(Π, Π̃, p, G, u)`, where `Π` is a connected groupoid, `p : Π̃ → Π` a
universal covering, and `u` an action of the group `G` on `Π`. Universal covering means here that
`Π̃` is not empty and has one and only one arrow between two objects. -/
@[montpellier "143, 16"]
structure CovData where
  /-- The groupoid `Π`. -/
  P : Type u
  [groupoidP : Groupoid.{u} P]
  connected : ∀ x y : P, Nonempty (x ⟶ y)
  /-- The groupoid `Π̃`. -/
  E : Type u
  [groupoidE : Groupoid.{0} E]
  [nonempty : Nonempty E]
  unique : ∀ x y : E, Nonempty (Unique (x ⟶ y))
  /-- The covering. -/
  p : E ⥤ P
  isCovering : p.toPrefunctor.IsCovering
  /-- The group `G`. -/
  G : Type u
  [group : Group G]
  /-- The action of `G` on `Π`. -/
  u : G → (P ⥤ P)
  u_one : u 1 = 𝟭 P
  u_mul : ∀ g h, u (g * h) = u h ⋙ u g

attribute [instance] CovData.groupoidP CovData.groupoidE CovData.nonempty CovData.group

namespace CovData

theorem subsingleton (X : CovData.{u}) (x y : X.E) : Subsingleton (x ⟶ y) :=
  (X.unique x y).elim fun _ => inferInstance

theorem surjective (X : CovData.{u}) : Function.Surjective X.p.obj :=
  obj_surjective X.isCovering X.connected

/-- The morphisms of the category `C'`; the page does not describe them. -/
@[ext]
structure Hom (X Y : CovData.{u}) where
  /-- The functor `Π → Π'`. -/
  F : X.P ⥤ Y.P
  /-- The functor `Π̃ → Π̃'`. -/
  Ft : X.E ⥤ Y.E
  /-- The homomorphism `G → G'`. -/
  ψ : X.G →* Y.G
  comm : Ft ⋙ Y.p = X.p ⋙ F
  equivariant : ∀ g, X.u g ⋙ F = F ⋙ Y.u (ψ g)

/-- P. 16: the category `C'`. -/
@[montpellier "143, 16"]
instance : Category CovData.{u} where
  Hom := Hom
  id X := ⟨𝟭 _, 𝟭 _, MonoidHom.id _, rfl, fun _ => rfl⟩
  comp a b := ⟨a.F ⋙ b.F, a.Ft ⋙ b.Ft, b.ψ.comp a.ψ, by
    rw [Functor.assoc, b.comm, ← Functor.assoc, a.comm, Functor.assoc], fun g => by
    rw [← Functor.assoc, a.equivariant, Functor.assoc, b.equivariant, Functor.assoc]
    rfl⟩

/-- A morphism of `C'` is determined by its values on the objects of `Π̃` and on `G`. -/
theorem hom_ext {X Y : CovData.{u}} {a b : Hom X Y} (h : ∀ x, a.Ft.obj x = b.Ft.obj x)
    (h' : a.ψ = b.ψ) : a = b := by
  have h1 : a.Ft = b.Ft := functor_ext_of_subsingleton Y.subsingleton h
  refine Hom.ext (functor_unique_of_covering X.isCovering X.surjective ?_) h1 h'
  rw [← a.comm, ← b.comm, h1]

end CovData

/-! ### The functor `α` -/

/-- P. 17: `α` on the objects. -/
@[montpellier "143, 17"]
noncomputable def alphaObj (X : ExtData.{u}) : CovData.{u} where
  P := OrbitGroupoid X.N X.Z
  connected := orbitGroupoid_connected X.free
  E := Cover X.Z
  nonempty := X.nonempty.map Cover.mk
  unique _ _ := ⟨⟨⟨PUnit.unit⟩, fun _ => Subsingleton.elim _ _⟩⟩
  p := proj X.free
  isCovering := isCovering_proj X.free
  G := X.S ⧸ X.N
  u := act
  u_one := actS_of_mem X.N.one_mem
  u_mul := act_mul

/-- The functor between the groupoids `Π` that comes from a morphism of `C`. -/
theorem exists_alphaMap {X Y : ExtData.{u}} (a : X ⟶ Y) :
    ∃ F : OrbitGroupoid X.N X.Z ⥤ OrbitGroupoid Y.N Y.Z,
      proj X.free ⋙ F = coverMap (ExtData.Hom.f a) ⋙ proj Y.free := by
  refine exists_factor (isCovering_proj X.free) (alphaObj X).surjective _
    fun x y x' y' hx hy h => ?_
  obtain ⟨γ, hγ, rfl, rfl⟩ := (edge_proj_heq_iff X.free x y x' y').1 ⟨hx, hy, h⟩
  exact (edge_proj_heq_iff Y.free _ _ _ _).2 ⟨ExtData.Hom.φ a γ, ExtData.Hom.map_mem a γ hγ,
    (ExtData.Hom.map_smul a γ x).symm, (ExtData.Hom.map_smul a γ y).symm⟩

/-- `α` on the morphisms. -/
noncomputable def alphaMap {X Y : ExtData.{u}} (a : X ⟶ Y) : alphaObj X ⟶ alphaObj Y where
  F := (exists_alphaMap a).choose
  Ft := coverMap (ExtData.Hom.f a)
  ψ := QuotientGroup.map _ _ (ExtData.Hom.φ a) (ExtData.Hom.map_mem a)
  comm := (exists_alphaMap a).choose_spec.symm
  equivariant g := by
    induction g using QuotientGroup.induction_on with
    | _ σ =>
      have hF := (exists_alphaMap a).choose_spec
      set F := (exists_alphaMap a).choose
      refine functor_unique_of_covering (isCovering_proj X.free) (alphaObj X).surjective ?_
      have h1 : permFunctor (MulAction.toPerm σ) ⋙ proj X.free =
          proj X.free ⋙ act (σ : X.S ⧸ X.N) := isCompat_mk X.free σ
      have h2 : permFunctor (MulAction.toPerm (ExtData.Hom.φ a σ)) ⋙ proj Y.free =
          proj Y.free ⋙ act (ExtData.Hom.φ a σ : Y.S ⧸ Y.N) := isCompat_mk Y.free _
      have h3 : permFunctor (MulAction.toPerm σ) ⋙ coverMap (ExtData.Hom.f a) =
          coverMap (ExtData.Hom.f a) ⋙ permFunctor (MulAction.toPerm (ExtData.Hom.φ a σ)) :=
        functor_ext_of_subsingleton (fun _ _ => inferInstance) fun z =>
          congrArg Cover.mk (ExtData.Hom.map_smul a σ z.pt)
      change proj X.free ⋙ act (σ : X.S ⧸ X.N) ⋙ F =
        proj X.free ⋙ F ⋙ act (ExtData.Hom.φ a σ : Y.S ⧸ Y.N)
      rw [← Functor.assoc, ← h1, Functor.assoc, hF, ← Functor.assoc, h3, Functor.assoc, h2,
        ← Functor.assoc, ← hF, Functor.assoc]

/-- Pp. 16 and 17: the functor `α : C → C'`. -/
@[montpellier "143, 16, 17"]
noncomputable def alpha : ExtData.{u} ⥤ CovData.{u} where
  obj := alphaObj
  map := alphaMap
  map_id _ := CovData.hom_ext (fun _ => rfl) (QuotientGroup.monoidHom_ext _ rfl)
  map_comp _ _ := CovData.hom_ext (fun _ => rfl) (QuotientGroup.monoidHom_ext _ rfl)

instance : alpha.{u}.Faithful where
  map_injective {X Y a b} h := by
    refine ExtData.hom_ext (funext fun z => ?_) fun σ => ?_
    · exact congrArg Cover.pt (Functor.congr_obj (congrArg CovData.Hom.Ft h) (⟨z⟩ : Cover X.Z))
    · exact DFunLike.congr_fun (congrArg CovData.Hom.ψ h) (σ : X.S ⧸ X.N)

/-- Let `f : Z → Z'` be the map given by a morphism `α(X) → α(Y)`. For each `σ` there is one and
only one element of `𝓔'` over the image of the class of `σ` that is compatible with `σ` through
`f`. -/
theorem existsUnique_lift {X Y : ExtData.{u}} (a : alphaObj X ⟶ alphaObj Y) (σ : X.S) :
    ∃! τ : Y.S, (τ : Y.S ⧸ Y.N) = CovData.Hom.ψ a (σ : X.S ⧸ X.N) ∧
      ∀ z : X.Z, (CovData.Hom.Ft a |>.obj (⟨σ • z⟩ : Cover X.Z)).pt =
        τ • (CovData.Hom.Ft a |>.obj (⟨z⟩ : Cover X.Z)).pt := by
  let f : X.Z → Y.Z := fun z => (CovData.Hom.Ft a |>.obj (⟨z⟩ : Cover X.Z)).pt
  obtain ⟨z₀⟩ := X.nonempty
  have hf : CovData.Hom.Ft a = coverMap f :=
    functor_ext_of_subsingleton (alphaObj Y).subsingleton fun _ => rfl
  let F : OrbitGroupoid X.N X.Z ⥤ OrbitGroupoid Y.N Y.Z := CovData.Hom.F a
  have hc : coverMap f ⋙ proj Y.free = proj X.free ⋙ F :=
    (congrArg (· ⋙ proj Y.free) hf).symm.trans (CovData.Hom.comm a)
  have key (τ : Y.S) (hτ : (τ : Y.S ⧸ Y.N) = CovData.Hom.ψ a (σ : X.S ⧸ X.N)) :
      coverMap (fun z => f (σ • z)) ⋙ proj Y.free =
        coverMap (fun z => τ • f z) ⋙ proj Y.free := by
    have h1 : permFunctor (MulAction.toPerm σ) ⋙ proj X.free =
        proj X.free ⋙ act (σ : X.S ⧸ X.N) := isCompat_mk X.free σ
    have h2 : permFunctor (MulAction.toPerm τ) ⋙ proj Y.free =
        proj Y.free ⋙ act (τ : Y.S ⧸ Y.N) := isCompat_mk Y.free _
    have h3 : act (σ : X.S ⧸ X.N) ⋙ F = F ⋙ act (τ : Y.S ⧸ Y.N) :=
      (CovData.Hom.equivariant a (σ : X.S ⧸ X.N)).trans (congrArg (fun k => F ⋙ act k) hτ.symm)
    change permFunctor (MulAction.toPerm σ) ⋙ coverMap f ⋙ proj Y.free =
      coverMap f ⋙ permFunctor (MulAction.toPerm τ) ⋙ proj Y.free
    rw [hc, ← Functor.assoc, h1, Functor.assoc, h3, h2, ← Functor.assoc, ← hc, Functor.assoc]
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (CovData.Hom.ψ a (σ : X.S ⧸ X.N))
  have h0 : cls (N := Y.N) (f (σ • z₀)) = cls (τ • f z₀) :=
    Functor.congr_obj (key τ hτ) (⟨z₀⟩ : Cover X.Z)
  obtain ⟨γ, hγ, h⟩ := cls_eq_iff.1 h0
  have hγτ : ((γ * τ : Y.S) : Y.S ⧸ Y.N) = CovData.Hom.ψ a (σ : X.S ⧸ X.N) := by
    rw [← hτ, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff γ).2 hγ, one_mul]
  refine ⟨γ * τ, ⟨hγτ, fun z => ?_⟩, ?_⟩
  · exact congrFun (coverMap_unique (isCovering_proj Y.free) (key _ hγτ) z₀
      (h.symm.trans (mul_smul _ _ _).symm)) z
  · rintro τ' ⟨h1, h2⟩
    have h3 : (γ * τ)⁻¹ * τ' ∈ Y.N := QuotientGroup.eq.1 (hγτ.trans h1.symm)
    refine (inv_mul_eq_one.1 (Y.free _ h3 (f z₀) ?_)).symm
    rw [mul_smul, inv_smul_eq_iff, mul_smul, h]
    exact (h2 z₀).symm

instance : alpha.{u}.Full where
  map_surjective {X Y} a := by
    choose φ hφ hu using existsUnique_lift a
    let b : ExtData.Hom X Y :=
      { φ := MonoidHom.mk' φ fun σ σ' => (hu (σ * σ') (φ σ * φ σ') ⟨by
          refine (congrArg₂ (· * ·) (hφ σ).1 (hφ σ').1).trans ?_
          exact (map_mul (CovData.Hom.ψ a) (σ : X.S ⧸ X.N) (σ' : X.S ⧸ X.N)).symm, fun z => by
          rw [mul_smul, (hφ σ).2, (hφ σ').2, mul_smul]⟩).symm
        map_mem := fun γ hγ => by
          refine (QuotientGroup.eq_one_iff _).1 ((hφ γ).1.trans ?_)
          rw [(QuotientGroup.eq_one_iff γ).2 hγ]
          exact map_one _
        f := fun z => (CovData.Hom.Ft a |>.obj (⟨z⟩ : Cover X.Z)).pt
        map_smul := fun σ z => (hφ σ).2 z }
    exact ⟨b, CovData.hom_ext (fun _ => rfl) (QuotientGroup.monoidHom_ext _
      (MonoidHom.ext fun σ => (hφ σ).1))⟩

/-! ### The functor `β` -/

namespace CovData

variable (X : CovData.{u})

/-- `Π̃` is isomorphic to the groupoid with the same objects and one arrow between two objects. -/
noncomputable def fromCover : Cover X.E ⥤ X.E where
  obj x := x.pt
  map {x y} _ := (X.unique x.pt y.pt).some.default
  map_id _ := (X.subsingleton _ _).elim _ _
  map_comp _ _ := (X.subsingleton _ _).elim _ _

/-- The functor in the other direction. -/
def toCover : X.E ⥤ Cover X.E where
  obj x := ⟨x⟩
  map _ := ⟨⟩

theorem toCover_fromCover : X.toCover ⋙ X.fromCover = 𝟭 _ :=
  functor_ext_of_subsingleton X.subsingleton fun _ => rfl

theorem isCovering_fromCover : (X.fromCover ⋙ X.p).toPrefunctor.IsCovering := by
  refine Prefunctor.isCovering_of_bijective_star _ fun z => ?_
  have h : Function.Bijective (X.fromCover.toPrefunctor.star z) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a⟩, ⟨⟩⟩ ⟨⟨b⟩, ⟨⟩⟩ h
      obtain rfl : a = b := (Sigma.ext_iff.1 h).1
      rfl
    · rintro ⟨a, f⟩
      exact ⟨⟨⟨a⟩, ⟨⟩⟩, Sigma.ext rfl (heq_of_eq ((X.subsingleton _ _).elim _ _))⟩
  exact (X.isCovering.star_bijective z.pt).comp h

/-- P. 18: `β` on the objects; `𝓔` is the group of the couples `(g, ḡ)`, `π = Aut(Π̃/Π)` and
`Z = Ob Π̃`. -/
@[montpellier "143, 18"]
noncomputable def betaObj : ExtData.{u} where
  S := couples (X.fromCover ⋙ X.p) X.u X.u_one X.u_mul
  N := deck (X.fromCover ⋙ X.p) X.u_one X.u_mul
  Z := X.E
  free := isFree_couples X.isCovering_fromCover X.u_one X.u_mul

/-- The isomorphism `G ≃ 𝓔/π`. -/
noncomputable def quotEquiv : X.betaObj.S ⧸ X.betaObj.N ≃* X.G :=
  QuotientGroup.quotientKerEquivOfSurjective _
    (toG_surjective X.isCovering_fromCover X.u_one X.u_mul X.connected)

/-- Pp. 16 to 18: the isomorphism of `α(β(X))` with `X`. It is the identity on the objects of
`Π̃`. -/
theorem exists_iso : ∃ e : alphaObj X.betaObj ≅ X,
    ∀ x : X.E, (Hom.Ft e.hom).obj (⟨x⟩ : Cover X.E) = x := by
  obtain ⟨F, ⟨hF, ⟨F', h1, h2⟩, h3⟩, -⟩ :=
    alpha_beta X.isCovering_fromCover X.u_one X.u_mul X.connected
  have hF' : proj X.betaObj.free ⋙ F' = X.fromCover ⋙ X.p := by
    refine (congrArg (· ⋙ F') hF.symm).trans ?_
    rw [Functor.assoc, h1, Functor.comp_id]
  let a : Hom (alphaObj X.betaObj) X :=
    { F := F'
      Ft := X.fromCover
      ψ := X.quotEquiv.toMonoidHom
      comm := hF'.symm
      equivariant := fun g => by
        induction g using QuotientGroup.induction_on with
        | _ γ =>
          change act (Z := X.betaObj.Z) (γ : X.betaObj.S ⧸ X.betaObj.N) ⋙ F' =
            F' ⋙ X.u (toG _ X.u_one X.u_mul γ)
          have h4 := congrArg (fun K => F' ⋙ K ⋙ F') (h3 γ)
          calc _ = (F' ⋙ F) ⋙ act (Z := X.E)
                (QuotientGroup.mk (s := deck (X.fromCover ⋙ X.p) X.u_one X.u_mul) γ) ⋙ F' := by
                rw [h2, Functor.id_comp]
                rfl
            _ = F' ⋙ X.u (toG _ X.u_one X.u_mul γ) ⋙ F ⋙ F' := h4.symm
            _ = _ := by rw [h1, Functor.comp_id] }
  let b : Hom X (alphaObj X.betaObj) :=
    { F := F
      Ft := X.toCover
      ψ := X.quotEquiv.symm.toMonoidHom
      comm := by
        have h5 : X.toCover ⋙ (X.fromCover ⋙ X.p) ⋙ F = X.p ⋙ F := by
          rw [← Functor.assoc, ← Functor.assoc, toCover_fromCover, Functor.id_comp]
        exact (congrArg (fun K => X.toCover ⋙ K) hF.symm).trans h5
      equivariant := fun g => by
        obtain ⟨γ, rfl⟩ := toG_surjective X.isCovering_fromCover X.u_one X.u_mul X.connected g
        have h4 : X.quotEquiv.symm (toG _ X.u_one X.u_mul γ) =
            QuotientGroup.mk (s := X.betaObj.N) γ :=
          X.quotEquiv.symm_apply_apply (QuotientGroup.mk (s := X.betaObj.N) γ)
        exact (h3 γ).trans (congrArg (fun k => F ⋙ act k) h4.symm) }
  exact ⟨⟨a, b, hom_ext (fun _ => rfl) (MonoidHom.ext fun g => X.quotEquiv.symm_apply_apply g),
    hom_ext (fun _ => rfl) (MonoidHom.ext fun g => X.quotEquiv.apply_symm_apply g)⟩, fun _ => rfl⟩

/-- Pp. 16 to 18: the isomorphism of `α(β(X))` with `X`. -/
noncomputable def iso : alpha.obj X.betaObj ≅ X := X.exists_iso.choose

end CovData

/-- Pp. 16 to 18: the functor `α : C → C'` is an equivalence of categories. -/
@[montpellier "143, 16–18"]
instance isEquivalence_alpha : alpha.{u}.IsEquivalence where
  essSurj := ⟨fun X => ⟨X.betaObj, ⟨X.iso⟩⟩⟩

/-- Pp. 16 and 18: the functor `β : C' → C`. On the objects it is the construction of page 18; the
page does not describe it on the morphisms, where it is given by the isomorphisms
`α(β(X)) ≃ X`. -/
@[montpellier "143, 16, 18"]
noncomputable def betaFunctor : CovData.{u} ⥤ ExtData.{u} where
  obj := CovData.betaObj
  map {X Y} a := alpha.preimage (X.iso.hom ≫ a ≫ Y.iso.inv)
  map_id X := alpha.map_injective (by simp)
  map_comp a b := alpha.map_injective (by simp)

/-- `β` is on the sets `Z = Ob Π̃` the map given by `Π̃ → Π̃'`. -/
theorem betaFunctor_map_f {X Y : CovData.{u}} (a : X ⟶ Y) (x : X.E) :
    ExtData.Hom.f (betaFunctor.map a) x = (CovData.Hom.Ft a).obj x := by
  have h : alpha.map (betaFunctor.map a) ≫ Y.iso.hom = X.iso.hom ≫ a := by simp [betaFunctor]
  have h1 := Functor.congr_obj (congrArg CovData.Hom.Ft h) (⟨x⟩ : Cover X.E)
  exact ((Y.exists_iso.choose_spec _).symm.trans h1).trans
    (congrArg (CovData.Hom.Ft a).obj (X.exists_iso.choose_spec x))

/-- Pp. 16 to 18: `α ∘ β` is isomorphic to the identity of `C'`. -/
@[montpellier "143, 16–18"]
noncomputable def alphaBeta : betaFunctor.{u} ⋙ alpha ≅ 𝟭 _ :=
  NatIso.ofComponents CovData.iso fun a => by simp [betaFunctor]

/-- Pp. 16 to 18: `β ∘ α` is isomorphic to the identity of `C`. -/
@[montpellier "143, 16–18"]
noncomputable def betaAlpha : alpha.{u} ⋙ betaFunctor ≅ 𝟭 _ :=
  Functor.fullyFaithfulCancelRight alpha
    (Functor.isoWhiskerLeft alpha alphaBeta : alpha ⋙ betaFunctor ⋙ alpha ≅ alpha ⋙ 𝟭 _)

end Grothendieck.Folder143
