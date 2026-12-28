/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.SchemeDescent
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Grothendieck.Attr

/-!
# Descent data and group actions

Let `g : S' ⟶ S` be a morphism of schemes and `G` a group scheme over `S` acting on `S'` on the
right, over `S`, in such a way that `S' ×_S G ≃ S' ×_S S'`. A descent datum on an `S'`-scheme `X'`
is then the same thing as an action of `G` on `X'` compatible with its action on `S'`.

## Main definitions

* `Buffalo.AG.PointAction G Z`: a right action of the group scheme `G` on the `S`-scheme `Z`, on
  points: an action of `G(T)` on `Z(T)` for every `S`-scheme `T`, natural in `T`. By Yoneda it is an
  action `Z ×_S G ⟶ Z`.
* `Buffalo.AG.PointAction.IsPseudoTorsor`: `G(T)` acts simply transitively on `Z(T)` whenever
  `Z(T)` is nonempty, that is `Z ×_S G ≃ Z ×_S Z`.
* `Buffalo.AG.CompatAction a V`: the actions of `G` on `X' = V` compatible with the action `a` on
  `S'`.
* `Buffalo.AG.DescentStructure V`: the descent data on the `S'`-scheme `V`.

## Main results

* `Buffalo.AG.descentStructureEquiv`: `DescentStructure V ≃ CompatAction a V` (entries 20176 of
  `vuys5SNs2eQ` and 19839 of `3ULFIl_2Wis`).
* `Buffalo.AG.hom_iff_equivariant`: under this bijection the morphisms of descent data are the
  equivariant morphisms.

## Implementation notes

Points are taken in all `S`-schemes, so that no hypothesis is needed on `g`. The torsor hypothesis
is only used through `S' ×_S G ≃ S' ×_S S'`; the local triviality of a torsor plays no role in this
statement (it makes `g` a descent morphism).

## References

* the Buffalo lectures on algebraic geometry (1973), videos `vuys5SNs2eQ` (5:36:16) and
  `3ULFIl_2Wis` (5:30:39)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry MonObj

universe u

namespace Buffalo.AG

variable {S S' : Scheme.{u}} {g : S' ⟶ S}

/-- The descent data on a given `S'`-scheme `V`: the gluing isomorphisms which satisfy the cocycle
condition. -/
def DescentStructure (V : Over S') : Type u :=
  {φ : Over.mk (prod.map (structureMap g V) (𝟙 (Over.mk g))) ≅
      Over.mk (prod.map (𝟙 (Over.mk g)) (structureMap g V)) //
    prod.map φ.hom.left (𝟙 (Over.mk g)) ≫ prodMapLastTwo φ.hom.left =
      prodMapFirstThird φ.hom.left}

namespace DescentStructure

variable {V : Over S'}

/-- The object of the category `DescentDatum g` defined by a descent datum on `V`. -/
noncomputable def datum (D : DescentStructure (g := g) V) : DescentDatum g :=
  DescentDatum.mk' V D.val D.property

/-- The point of `V` over `x` glued to the point `v`. -/
noncomputable def act (D : DescentStructure (g := g) V) {T : Over S}
    (v : T ⟶ (Over.map g).obj V) (x : T ⟶ Over.mk g) : T ⟶ (Over.map g).obj V :=
  D.datum.act v x

theorem comp_act (D : DescentStructure (g := g) V) {T U : Over S} (k : U ⟶ T)
    (v : T ⟶ (Over.map g).obj V) (x : T ⟶ Over.mk g) :
    k ≫ D.act v x = D.act (k ≫ v) (k ≫ x) := D.datum.comp_act k v x

theorem act_comp (D : DescentStructure (g := g) V) {T : Over S}
    (v : T ⟶ (Over.map g).obj V) (x : T ⟶ Over.mk g) : D.act v x ≫ structureMap g V = x :=
  D.datum.act_comp_structureMap v x

theorem act_act (D : DescentStructure (g := g) V) {T : Over S}
    (v : T ⟶ (Over.map g).obj V) (x y : T ⟶ Over.mk g) : D.act (D.act v x) y = D.act v y :=
  D.datum.act_act v x y

theorem act_self (D : DescentStructure (g := g) V) {T : Over S} (v : T ⟶ (Over.map g).obj V) :
    D.act v (v ≫ structureMap g V) = v := D.datum.act_self v

theorem ext_act {D E : DescentStructure (g := g) V}
    (h : ∀ {T : Over S} (v : T ⟶ (Over.map g).obj V) (x : T ⟶ Over.mk g), D.act v x = E.act v x) :
    D = E := by
  apply Subtype.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  refine (D.datum.transition_hom_left_eq).trans (Eq.trans ?_ E.datum.transition_hom_left_eq.symm)
  exact congrArg _ (h prod.fst prod.snd)

/-- A descent datum on `V` from its action on points. -/
noncomputable def ofAct
    (A : ∀ {T : Over S}, (T ⟶ (Over.map g).obj V) → (T ⟶ Over.mk g) → (T ⟶ (Over.map g).obj V))
    (hnat : ∀ {T U : Over S} (k : U ⟶ T) (v : T ⟶ (Over.map g).obj V) (x : T ⟶ Over.mk g),
      k ≫ A v x = A (k ≫ v) (k ≫ x))
    (hmap : ∀ {T : Over S} (v : T ⟶ (Over.map g).obj V) (x : T ⟶ Over.mk g),
      A v x ≫ structureMap g V = x)
    (hact : ∀ {T : Over S} (v : T ⟶ (Over.map g).obj V) (x y : T ⟶ Over.mk g),
      A (A v x) y = A v y)
    (hself : ∀ {T : Over S} (v : T ⟶ (Over.map g).obj V), A v (v ≫ structureMap g V) = v) :
    DescentStructure (g := g) V :=
  ⟨Over.isoMk
      { hom := prod.lift (prod.fst ≫ structureMap g V) (A prod.fst prod.snd)
        inv := prod.lift (A prod.snd prod.fst) (prod.snd ≫ structureMap g V)
        hom_inv_id := by
          apply prod.hom_ext
          · rw [Category.assoc, prod.lift_fst, hnat, prod.lift_fst, prod.lift_snd, hact, hself,
              Category.id_comp]
          · rw [Category.assoc, prod.lift_snd, prod.lift_snd_assoc, hmap, Category.id_comp]
        inv_hom_id := by
          apply prod.hom_ext
          · rw [Category.assoc, prod.lift_fst, prod.lift_fst_assoc, hmap, Category.id_comp]
          · rw [Category.assoc, prod.lift_snd, hnat, prod.lift_fst, prod.lift_snd, hact, hself,
              Category.id_comp] }
      (by
        apply prod.hom_ext
        · simp
        · simp [hmap]), by
    rw [cocycle_iff_gluingAction_act_act V _ (by simp) (by simp [hmap])]
    intro T v x y
    have key : ∀ (w : T ⟶ (Over.map g).obj V) (z : T ⟶ Over.mk g),
        gluingAction V (prod.lift (prod.fst ≫ structureMap g V) (A prod.fst prod.snd)) w z =
          A w z := fun w z => by
      rw [gluingAction, prod.lift_snd, hnat, prod.lift_fst, prod.lift_snd]
    simp only [Over.isoMk_hom_left, key, hact]⟩

theorem ofAct_act
    (A : ∀ {T : Over S}, (T ⟶ (Over.map g).obj V) → (T ⟶ Over.mk g) → (T ⟶ (Over.map g).obj V))
    (hnat hmap hact hself) {T : Over S} (v : T ⟶ (Over.map g).obj V) (x : T ⟶ Over.mk g) :
    (ofAct A hnat hmap hact hself).act v x = A v x := by
  change prod.lift v x ≫ prod.lift (prod.fst ≫ structureMap g V) (A prod.fst prod.snd) ≫
    prod.snd = A v x
  rw [prod.lift_snd, hnat, prod.lift_fst, prod.lift_snd]

end DescentStructure

section Torsor

variable [CartesianMonoidalCategory (Over S)] (G : Over S) [GrpObj G]

/-- A right action of a group scheme `G` over `S` on an `S`-scheme `Z`, on points: `G(T)` acts on
`Z(T)`, functorially in the `S`-scheme `T`. -/
@[ext]
structure PointAction (Z : Over S) where
  /-- The action of `G(T)` on `Z(T)`. -/
  smul : ∀ {T : Over S}, (T ⟶ Z) → (T ⟶ G) → (T ⟶ Z)
  comp_smul : ∀ {T U : Over S} (k : U ⟶ T) (v : T ⟶ Z) (γ : T ⟶ G),
    k ≫ smul v γ = smul (k ≫ v) (k ≫ γ)
  smul_one : ∀ {T : Over S} (v : T ⟶ Z), smul v 1 = v
  smul_mul : ∀ {T : Over S} (v : T ⟶ Z) (γ δ : T ⟶ G), smul v (γ * δ) = smul (smul v γ) δ

variable {G}

/-- `Z` is a pseudo-torsor under `G`: `Z ×_S G ≃ Z ×_S Z` by `(z, γ) ↦ (z, zγ)`, that is, two
`T`-points of `Z` are exchanged by one and only one element of `G(T)`. -/
def PointAction.IsPseudoTorsor {Z : Over S} (a : PointAction G Z) : Prop :=
  ∀ {T : Over S} (z z' : T ⟶ Z), ∃! γ : T ⟶ G, a.smul z γ = z'

/-- The element of `G(T)` which carries `z` to `z'`. -/
noncomputable def PointAction.IsPseudoTorsor.div {Z : Over S} {a : PointAction G Z}
    (ha : a.IsPseudoTorsor) {T : Over S} (z z' : T ⟶ Z) : T ⟶ G := (ha z z').choose

theorem PointAction.IsPseudoTorsor.smul_div {Z : Over S} {a : PointAction G Z}
    (ha : a.IsPseudoTorsor) {T : Over S} (z z' : T ⟶ Z) : a.smul z (ha.div z z') = z' :=
  (ha z z').choose_spec.1

theorem PointAction.IsPseudoTorsor.eq_div {Z : Over S} {a : PointAction G Z}
    (ha : a.IsPseudoTorsor) {T : Over S} {z z' : T ⟶ Z} {γ : T ⟶ G} (h : a.smul z γ = z') :
    γ = ha.div z z' := (ha z z').choose_spec.2 γ h

theorem PointAction.IsPseudoTorsor.comp_div {Z : Over S} {a : PointAction G Z}
    (ha : a.IsPseudoTorsor) {T U : Over S} (k : U ⟶ T) (z z' : T ⟶ Z) :
    k ≫ ha.div z z' = ha.div (k ≫ z) (k ≫ z') :=
  ha.eq_div (by rw [← a.comp_smul, ha.smul_div])

/-- An action of `G` on the `S'`-scheme `V`, over `S`, compatible with an action of `G` on `S'`. -/
@[ext]
structure CompatAction (a : PointAction G (Over.mk g)) (V : Over S') extends
    PointAction G ((Over.map g).obj V) where
  map_smul : ∀ {T : Over S} (v : T ⟶ (Over.map g).obj V) (γ : T ⟶ G),
    smul v γ ≫ structureMap g V = a.smul (v ≫ structureMap g V) γ

variable {a : PointAction G (Over.mk g)} {V : Over S'}

/-- The action of `G` on an `S'`-scheme defined by a descent datum: `vγ` is the point glued to `v`
over `sγ`, where `s` is the image of `v` in `S'`. -/
noncomputable def DescentStructure.toAction (a : PointAction G (Over.mk g))
    (D : DescentStructure (g := g) V) : CompatAction a V where
  smul v γ := D.act v (a.smul (v ≫ structureMap g V) γ)
  comp_smul k v γ := by rw [D.comp_act, a.comp_smul, Category.assoc]
  smul_one v := by rw [a.smul_one, D.act_self]
  smul_mul v γ δ := by rw [D.act_comp, D.act_act, a.smul_mul]
  map_smul v γ := D.act_comp _ _

/-- The descent datum defined by an action of `G` on `V` compatible with the action on `S'`, when
`S' ×_S G ≃ S' ×_S S'`: the point over `x` glued to `v` is `vγ`, where `γ` carries the image of `v`
in `S'` to `x`. -/
noncomputable def CompatAction.toDescent (ha : a.IsPseudoTorsor) (b : CompatAction a V) :
    DescentStructure (g := g) V :=
  .ofAct (fun v x => b.smul v (ha.div (v ≫ structureMap g V) x))
    (fun k v x => by rw [b.comp_smul, ha.comp_div, Category.assoc])
    (fun v x => by rw [b.map_smul, ha.smul_div])
    (fun v x y => by
      rw [← b.smul_mul]
      congr 1
      refine ha.eq_div ?_
      rw [a.smul_mul, ← b.map_smul, ha.smul_div])
    (fun v => by rw [← ha.eq_div (a.smul_one (v ≫ structureMap g V)), b.smul_one])

/-- vuys5SNs2eQ-20176 (5:36:16) [prop] Let the group scheme `G` act on `S'` over `S` with
`S' ×_S G ≃ S' ×_S S'`. A descent datum on an `S'`-scheme `X'` is equivalent to an action of `G` on
`X'` compatible with the projection to `S'`. -/
@[buffalo "vuys5SNs2eQ-20176"]
noncomputable def descentStructureEquiv (ha : a.IsPseudoTorsor) :
    DescentStructure (g := g) V ≃ CompatAction a V where
  toFun D := D.toAction a
  invFun b := b.toDescent ha
  left_inv D := by
    apply DescentStructure.ext_act
    intro T v x
    exact (DescentStructure.ofAct_act _ _ _ _ _ v x).trans
      (congrArg (D.act v) (ha.smul_div (v ≫ structureMap g V) x))
  right_inv b := by
    apply CompatAction.ext
    funext T v γ
    exact (DescentStructure.ofAct_act _ _ _ _ _ v _).trans
      (congrArg (b.smul v) (ha.eq_div rfl).symm)

/-- 3ULFIl_2Wis-19839 (5:30:39) [prop] If `S' ⟶ S` is a torsor under a group scheme `G`, a descent
datum on an `S'`-scheme `X'` is equivalent to an action of `G` on `X'` compatible with that on `S'`,
and the morphisms of descent data are the `G`-equivariant morphisms of `S'`-schemes. Only
`S' ×_S G ≃ S' ×_S S'` is used, so the local triviality of the torsor is not a hypothesis. -/
@[buffalo "3ULFIl_2Wis-19839"]
theorem hom_iff_equivariant (ha : a.IsPseudoTorsor) {V W : Over S'}
    (D : DescentStructure (g := g) V) (E : DescentStructure (g := g) W) (h : V ⟶ W) :
    (∃ ψ : D.datum ⟶ E.datum, ψ.hom () = h) ↔
      ∀ {T : Over S} (v : T ⟶ (Over.map g).obj V) (γ : T ⟶ G),
        (descentStructureEquiv ha D).smul v γ ≫ (Over.map g).map h =
          (descentStructureEquiv ha E).smul (v ≫ (Over.map g).map h) γ := by
  have hπ : (Over.map g).map h ≫ structureMap g W = structureMap g V :=
    Over.OverMorphism.ext (Over.w h)
  have h1 : (∃ ψ : D.datum ⟶ E.datum, ψ.hom () = h) ↔
      ∀ {T : Over S} (v : T ⟶ (Over.map g).obj V) (x : T ⟶ Over.mk g),
        D.act v x ≫ (Over.map g).map h = E.act (v ≫ (Over.map g).map h) x := by
    refine Iff.trans ?_ (DescentDatum.hom_comm_iff D.datum E.datum h)
    constructor
    · rintro ⟨ψ, rfl⟩
      exact ψ.comm () ()
    · intro hc
      exact ⟨{ hom := fun _ => h, comm := fun _ _ => hc }, rfl⟩
  rw [h1]
  constructor
  · intro H T v γ
    refine (H v _).trans ?_
    change _ = E.act _ (a.smul ((v ≫ (Over.map g).map h) ≫ structureMap g W) γ)
    rw [Category.assoc, hπ]
  · intro H T v x
    obtain ⟨γ, hγ, -⟩ := ha (v ≫ structureMap g V) x
    have h2 := H v γ
    change D.act v (a.smul (v ≫ structureMap g V) γ) ≫ _ =
      E.act _ (a.smul ((v ≫ (Over.map g).map h) ≫ structureMap g W) γ) at h2
    rwa [Category.assoc, hπ, hγ] at h2

end Torsor

end Buffalo.AG
