/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr
public import Grothendieck.GroupTheory.Folder141Bisets

/-!
# Folder 141, pages 12, 15: exact functors `Ens(π) ⥤ Ens(π′)`, torsors and bitorsors

Page 12 of folder 141 takes `C = Ens(π′)` in page 11: a `(π′, π)`-set `X` gives the functor `F_X :
Ens(π) ⥤ Ens(π′)`, `E ↦ X ×_π E`, and conversely every functor commuting with colimits comes from
`X = F(π_s)` (`Folder141Bisets`). The page states that `F_X` is left exact if and only if `X` is a
right `π`-torsor, and an equivalence if and only if moreover `π′ ⥲ Aut_π(X)`, « i.e. » `X` is a
bitorsor. Page 15 composes these functors and classifies the bitorsors.

A `(π′, π)`-set is here a right `π`-object of `Ens(π′)` (`BiSet`), as on page 11, and a torsor is
non-empty. The unbundled `IsBitorsor` of `Folder141` admits the empty set; it is not used here.

## Main results

* `tens_leftExact_iff`: the Proposition of page 12; `tens_isEquivalence_iff`,
  `tens_isEquivalence_iff_leftAut`: its Corollary, in its two forms;
* `resIso`: for a right torsor `X` with a point `x`, `F_X` is the restriction of operators along
  the homomorphism `φₓ : π′ ⟶ π`, `g′x = xφₓ(g′)`; this is the step of our proof, not of the page;
* `twist_bijective`, `twist_mul`: `X ×_π int(π) = Aut_π(X)`, with its group law;
* `evalBit_isEquivalence`: `Équiv(Ens(π), Ens(π′)) ≈ Bit(π′, π)`; `tens_swap`: the quasi-inverse is
  given by the opposite bitorsor;
* `tensComp` (page 15): `F_Y ∘ F_X = F_{Y ∧ X}`;
* `isomextEquiv` (page 15): `π₀(Bit(π′, π)) ≃ Isomext(π′, π)`; `pointed_iso_iff`: the pointed
  bitorsors are classified by `Isom(π′, π)`.

The page gives no proofs; those below are ours.

## Not formalised

The involutions of `Ens(π)` at the foot of page 15 (`F² ≅ id` with its compatibility) and
`Bit.invol(π) ≈ Ext(ℤ/2, π)` of page 13.

## References

* A. Grothendieck, cote 141, pp. 12, 15, read on the facsimile;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

open CategoryTheory Limits MulOpposite

universe u w

namespace Grothendieck.Folder141

section Compose

variable {G : Type u} [Group G] {C : Type w} [Category.{u} C] [HasColimitsOfSize.{u, u} C]

/-- A functor commuting with colimits is determined by its right `π`-object. -/
noncomputable def isoOfEval (F : Action (Type u) G ⥤ C) [hF : PreservesColimitsOfSize.{u, u} F]
    {X : Action C Gᵐᵒᵖ} (e : evalReg F ≅ X) : F ≅ tens X :=
  (IsCocontinuous G C).ι.mapIso ((evalCocont G C).preimageIso
    (X := ⟨F, hF⟩) (Y := ⟨tens X, tens_preserves X⟩) (e ≪≫ evalTens X))

variable {G' : Type u} [Group G']

/-- **Page 15.** `F_Y ∘ F_X = F_{Y ∧_{π′} X}`, where `Y ∧_{π′} X = Y ×_{π′} X` with the right
operation of `π` coming from the one on `X`. -/
@[montpellier "141, 15"]
noncomputable def tensComp (X : Action (Action (Type u) G') Gᵐᵒᵖ) (Y : Action C G'ᵐᵒᵖ) :
    tens X ⋙ tens Y ≅ tens (((tens Y).mapAction Gᵐᵒᵖ).obj X) :=
  isoOfEval (tens X ⋙ tens Y) (((tens Y).mapAction Gᵐᵒᵖ).mapIso (evalTens X).symm)

end Compose

section BiSet

variable {G' G : Type u} [Group G'] [Group G]

/-- The `(π′, π)`-sets: right `π`-objects of `Ens(π′)`. -/
@[montpellier "141, 12"]
abbrev BiSet (G' G : Type u) [Group G'] [Group G] : Type (u + 1) :=
  Action (Action (Type u) G') Gᵐᵒᵖ

namespace BiSet

/-- The set underlying a `(π′, π)`-set. -/
abbrev Pt (X : BiSet G' G) : Type u := X.V.V

/-- The left operation of `π′`. -/
def lact (X : BiSet G' G) (g : G') (x : X.Pt) : X.Pt := X.V.ρ g x

/-- The right operation of `π`. -/
def ract (X : BiSet G' G) (x : X.Pt) (g : G) : X.Pt := (X.ρ (op g)).asHom.hom x

variable (X : BiSet G' G)

lemma lact_one (x : X.Pt) : X.lact 1 x = x := act_one X.V x

lemma lact_mul (a b : G') (x : X.Pt) : X.lact (a * b) x = X.lact a (X.lact b x) :=
  act_mul X.V a b x

lemma ract_one (x : X.Pt) : X.ract x 1 = x := by
  unfold ract
  rw [op_one, map_one]
  rfl

lemma ract_mul (x : X.Pt) (a b : G) : X.ract x (a * b) = X.ract (X.ract x a) b := by
  unfold ract
  rw [op_mul, map_mul]
  rfl

lemma lact_ract (a : G') (x : X.Pt) (g : G) : X.lact a (X.ract x g) = X.ract (X.lact a x) g :=
  (hom_act (X.ρ (op g)).asHom a x).symm

variable {X} in
lemma map_lact {Y : BiSet G' G} (f : X ⟶ Y) (a : G') (x : X.Pt) :
    f.hom.hom (X.lact a x) = Y.lact a (f.hom.hom x) :=
  hom_act f.hom a x

variable {X} in
lemma map_ract {Y : BiSet G' G} (f : X ⟶ Y) (x : X.Pt) (g : G) :
    f.hom.hom (X.ract x g) = Y.ract (f.hom.hom x) g :=
  congrArg (fun k => k.hom x) (f.comm (op g))

/-- `X` is a right `π`-torsor: non-empty, and `π` operates freely and transitively. -/
@[montpellier "141, 12"]
structure IsRightTorsor : Prop where
  nonempty : Nonempty X.Pt
  existsUnique : ∀ x y : X.Pt, ∃! g : G, X.ract x g = y

/-- `X` is a `(π′, π)`-bitorsor: a torsor on both sides. -/
@[montpellier "141, 12", montpellier "141, 15"]
structure IsBit : Prop extends X.IsRightTorsor where
  left : ∀ x y : X.Pt, ∃! g : G', X.lact g x = y

variable {X}

lemma IsRightTorsor.of_iso {Y : BiSet G' G} (hX : X.IsRightTorsor) (e : X ≅ Y) :
    Y.IsRightTorsor where
  nonempty := hX.nonempty.map e.hom.hom.hom
  existsUnique x y := by
    have inv (y : Y.Pt) : e.hom.hom.hom (e.inv.hom.hom y) = y :=
      congrArg (fun k => k.hom.hom y) e.inv_hom_id
    obtain ⟨g, hg, hu⟩ := hX.existsUnique (e.inv.hom.hom x) (e.inv.hom.hom y)
    refine ⟨g, ?_, fun g' hg' => hu g' ?_⟩
    · have := congrArg e.hom.hom.hom hg
      rwa [map_ract, inv, inv] at this
    · change X.ract (e.inv.hom.hom x) g' = e.inv.hom.hom y
      rw [← map_ract]
      exact congrArg e.inv.hom.hom hg'

lemma IsBit.of_iso {Y : BiSet G' G} (hX : X.IsBit) (e : X ≅ Y) : Y.IsBit where
  toIsRightTorsor := hX.toIsRightTorsor.of_iso e
  left x y := by
    have inv (y : Y.Pt) : e.hom.hom.hom (e.inv.hom.hom y) = y :=
      congrArg (fun k => k.hom.hom y) e.inv_hom_id
    obtain ⟨g, hg, hu⟩ := hX.left (e.inv.hom.hom x) (e.inv.hom.hom y)
    refine ⟨g, ?_, fun g' hg' => hu g' ?_⟩
    · have := congrArg e.hom.hom.hom hg
      rwa [map_lact, inv, inv] at this
    · change X.lact g' (e.inv.hom.hom x) = e.inv.hom.hom y
      rw [← map_lact]
      exact congrArg e.inv.hom.hom hg'

/-- A point `x` of a right torsor gives the homomorphism `φₓ : π′ ⟶ π` with `g′x = xφₓ(g′)`. -/
@[montpellier "141, 12", montpellier "141, 15"]
theorem IsRightTorsor.exists_hom (hX : X.IsRightTorsor) (x : X.Pt) :
    ∃ φ : G' →* G, ∀ a, X.lact a x = X.ract x (φ a) := by
  choose φ hφ hu using fun a => hX.existsUnique x (X.lact a x)
  refine ⟨MonoidHom.mk' φ fun a b => (hu (a * b) (φ a * φ b) ?_).symm, fun a => (hφ a).symm⟩
  change X.ract x (φ a * φ b) = _
  rw [ract_mul]
  have ha : X.ract x (φ a) = X.lact a x := hφ a
  have hb : X.ract x (φ b) = X.lact b x := hφ b
  rw [ha, ← lact_ract, hb, lact_mul]

/-- The bijection `π ≃ X`, `g ↦ xg`, for a point `x` of a right torsor. -/
@[montpellier "141, 12"]
noncomputable def torsEquiv (hX : X.IsRightTorsor) (x : X.Pt) : G ≃ X.Pt :=
  Equiv.ofBijective (fun g : G => X.ract x g)
    ⟨fun _ b hab => (hX.existsUnique x (X.ract x b)).unique hab rfl,
      fun y => (hX.existsUnique x y).exists⟩

lemma torsEquiv_apply (hX : X.IsRightTorsor) (x : X.Pt) (g : G) :
    torsEquiv hX x g = X.ract x g := rfl

lemma torsEquiv_symm_ract (hX : X.IsRightTorsor) (x : X.Pt) (g : G) :
    (torsEquiv hX x).symm (X.ract x g) = g :=
  (torsEquiv hX x).symm_apply_apply g

lemma torsEquiv_symm_self (hX : X.IsRightTorsor) (x : X.Pt) :
    (torsEquiv hX x).symm x = 1 := by
  rw [Equiv.symm_apply_eq, torsEquiv_apply, ract_one]

end BiSet

open BiSet

/-- `F(π_s)` as a `(π′, π)`-set. -/
abbrev evB (F : Action (Type u) G ⥤ Action (Type u) G') : BiSet G' G := evalReg F

/-- The restriction of operators along `φ : π′ ⟶ π` commutes with colimits. -/
instance res_preservesColimits (φ : G' →* G) :
    PreservesColimitsOfSize.{u, u} (Action.res (Type u) φ) :=
  Action.preservesColimitsOfSize_of_preserves _
    (inferInstanceAs (PreservesColimitsOfSize.{u, u} (Action.forget (Type u) G)))

/-- The restriction of operators along `φ : π′ ⟶ π` commutes with limits. -/
instance res_preservesLimits (φ : G' →* G) :
    PreservesLimitsOfSize.{u, u} (Action.res (Type u) φ) :=
  Action.preservesLimitsOfSize_of_preserves _
    (inferInstanceAs (PreservesLimitsOfSize.{u, u} (Action.forget (Type u) G)))

/-- The `(π′, π)`-set `π`, where `π′` operates on the left through `φ` and `π` on the right by
translations. -/
@[montpellier "141, 15"]
def ofHom (φ : G' →* G) : BiSet G' G := evalReg (Action.res (Type u) φ)

/-- An element of `π`, seen in `ofHom φ`. -/
def pt (φ : G' →* G) (g : G) : (ofHom φ).Pt := g

lemma ofHom_lact (φ : G' →* G) (a : G') (g : G) : (ofHom φ).lact a (pt φ g) = pt φ (φ a * g) := rfl

lemma ofHom_ract (φ : G' →* G) (g h : G) : (ofHom φ).ract (pt φ g) h = pt φ (g * h) := rfl

/-- A right torsor with a point `x` is isomorphic to `ofHom φₓ`, by `g ↦ xg`. -/
@[montpellier "141, 15"]
noncomputable def ofHomIso {X : BiSet G' G} (hX : X.IsRightTorsor) (x : X.Pt) {φ : G' →* G}
    (h : ∀ a, X.lact a x = X.ract x (φ a)) : ofHom φ ≅ X :=
  Action.mkIso (Action.mkIso (M := (ofHom φ).V) (torsEquiv hX x).toIso
    (fun a => by
      ext (g : G)
      change X.ract x (φ a * g) = X.lact a (X.ract x g)
      rw [BiSet.ract_mul, lact_ract, h]))
    (fun b => by
      ext (g : G)
      exact X.ract_mul x g b.unop)

lemma ofHomIso_pt {X : BiSet G' G} (hX : X.IsRightTorsor) (x : X.Pt) {φ : G' →* G}
    (h : ∀ a, X.lact a x = X.ract x (φ a)) :
    (ofHomIso hX x h).hom.hom.hom (pt φ 1) = x :=
  X.ract_one x

lemma ofHomIso_inv {X : BiSet G' G} (hX : X.IsRightTorsor) (x : X.Pt) {φ : G' →* G}
    (h : ∀ a, X.lact a x = X.ract x (φ a)) :
    (ofHomIso hX x h).inv.hom.hom x = pt φ 1 :=
  torsEquiv_symm_self hX x

/-- When `X` is a right torsor, `F_X` is the restriction of operators along `φₓ : π′ ⟶ π`. -/
@[montpellier "141, 12"]
noncomputable def resIso {X : BiSet G' G} (hX : X.IsRightTorsor) (x : X.Pt) {φ : G' →* G}
    (h : ∀ a, X.lact a x = X.ract x (φ a)) : Action.res (Type u) φ ≅ tens X :=
  isoOfEval _ (ofHomIso hX x h)

lemma map_orb_surjective (F : Action (Type u) G ⥤ Action (Type u) G')
    [PreservesColimitsOfSize.{u, u} F] (E : Action (Type u) G) (y : (F.obj E).V) :
    ∃ (e : E.V) (x : (evB F).Pt), (F.map (orb E e)).hom x = y := by
  obtain ⟨e, x, h⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (Action.forget (Type u) G') (mapRegIsColimit F E)) y
  exact ⟨e.pt, x, h⟩

lemma map_rmul_eq (F : Action (Type u) G ⥤ Action (Type u) G') (x : (evB F).Pt) (g : G) :
    (evB F).ract x g = (F.map (rmul g)).hom x := rfl

lemma orb_reg (g : G) : orb (Action.leftRegular G) (reg g) = rmul g :=
  rfl

/-- If `F` commutes with colimits and finite limits, then `F(π_s)` is a right torsor. -/
theorem isRightTorsor_of_exact (F : Action (Type u) G ⥤ Action (Type u) G')
    [PreservesColimitsOfSize.{u, u} F] [PreservesFiniteLimits F] :
    (evB F).IsRightTorsor := by
  let R := Action.leftRegular G
  let Φ : Action (Type u) G ⥤ Type u := F ⋙ Action.forget (Type u) G'
  have : PreservesFiniteLimits Φ := comp_preservesFiniteLimits _ _
  have trans (x y : (evB F).Pt) : ∃ g, (evB F).ract x g = y := by
    obtain ⟨l, hl1, hl2⟩ := BinaryFan.IsLimit.lift'
      (mapIsLimitOfPreservesOfIsLimit Φ _ _ (prodIsProd R R))
      (↾fun _ : PUnit.{u + 1} => (x : Φ.obj R)) (↾fun _ => (y : Φ.obj R))
    obtain ⟨e, w, hw⟩ := map_orb_surjective F (R ⨯ R) (l PUnit.unit)
    let a : G := (prod.fst : R ⨯ R ⟶ R).hom e
    let b : G := (prod.snd : R ⨯ R ⟶ R).hom e
    have hx : (evB F).ract w a = x := by
      have h1 := congrArg (fun k => k PUnit.unit) hl1
      change (F.map prod.fst).hom (l PUnit.unit) = x at h1
      rw [← hw] at h1
      rw [← h1, map_rmul_eq, ← orb_reg]
      change _ = (F.map (orb (R ⨯ R) e) ≫ F.map prod.fst).hom w
      rw [← F.map_comp, orb_comp]
    have hy : (evB F).ract w b = y := by
      have h1 := congrArg (fun k => k PUnit.unit) hl2
      change (F.map prod.snd).hom (l PUnit.unit) = y at h1
      rw [← hw] at h1
      rw [← h1, map_rmul_eq, ← orb_reg]
      change _ = (F.map (orb (R ⨯ R) e) ≫ F.map prod.snd).hom w
      rw [← F.map_comp, orb_comp]
    refine ⟨a⁻¹ * b, ?_⟩
    rw [← hx, ← BiSet.ract_mul, mul_inv_cancel_left, hy]
  have free (x : (evB F).Pt) (g : G) (h : (evB F).ract x g = x) : g = 1 := by
    obtain ⟨l, -⟩ := Fork.IsLimit.lift'
      (isLimitOfHasEqualizerOfPreservesLimit Φ (rmul g) (𝟙 R))
      (↾fun _ : PUnit.{u + 1} => (x : Φ.obj R)) (by
        ext
        change (F.map (rmul g)).hom x = (F.map (𝟙 R)).hom x
        rw [F.map_id]
        exact h)
    obtain ⟨e, -⟩ := map_orb_surjective F (equalizer (rmul g) (𝟙 R)) (l PUnit.unit)
    have h1 := congrArg (fun k => k.hom e) (equalizer.condition (rmul g) (𝟙 R))
    let a : G := (equalizer.ι (rmul g) (𝟙 R)).hom e
    have h2 : a * g = a := h1
    exact mul_eq_left.1 h2
  refine ⟨?_, fun x y => ?_⟩
  · have t : IsTerminal (Φ.obj (⊤_ (Action (Type u) G))) :=
      IsTerminal.isTerminalObj Φ _ terminalIsTerminal
    obtain ⟨-, x, -⟩ := map_orb_surjective F _ ((t.from PUnit.{u + 1}) PUnit.unit)
    exact ⟨x⟩
  · obtain ⟨g, hg⟩ := trans x y
    refine ⟨g, hg, fun g' (hg' : _ = y) => ?_⟩
    have : (evB F).ract x (g' * g⁻¹) = x := by
      rw [BiSet.ract_mul, hg', ← hg, ← BiSet.ract_mul, mul_inv_cancel, BiSet.ract_one]
    exact mul_inv_eq_one.1 (free x _ this)

/-- **Proposition of page 12.** The functor `F_X : Ens(π) ⥤ Ens(π′)`, `E ↦ X ×_π E`, is left exact
if and only if `X` is a right `π`-torsor. -/
@[montpellier "141, 12"]
theorem tens_leftExact_iff (X : BiSet G' G) :
    PreservesFiniteLimits (tens X) ↔ X.IsRightTorsor := by
  constructor
  · intro h
    exact (isRightTorsor_of_exact (tens X)).of_iso (evalTens X).symm
  · intro h
    obtain ⟨x⟩ := h.nonempty
    obtain ⟨φ, hφ⟩ := h.exists_hom x
    have : PreservesFiniteLimits (Action.res (Type u) φ) :=
      PreservesLimitsOfSize.preservesFiniteLimits.{u, u} _
    exact preservesFiniteLimits_of_natIso (resIso h x hφ)

lemma isBit_iff {X : BiSet G' G} (hX : X.IsRightTorsor) (x : X.Pt) {φ : G' →* G}
    (h : ∀ a, X.lact a x = X.ract x (φ a)) : X.IsBit ↔ Function.Bijective φ := by
  constructor
  · intro hb
    constructor
    · intro a b hab
      refine (hb.left x (X.lact b x)).unique ?_ rfl
      rw [h, h, hab]
    · intro g
      obtain ⟨a, ha : X.lact a x = X.ract x g, -⟩ := hb.left x (X.ract x g)
      refine ⟨a, (hX.existsUnique x (X.ract x g)).unique ?_ rfl⟩
      rw [← h, ha]
  · intro hφ
    refine ⟨hX, fun y z => ?_⟩
    obtain ⟨b, hb : X.ract x b = y, -⟩ := hX.existsUnique x y
    obtain ⟨c, hc : X.ract x c = z, -⟩ := hX.existsUnique x z
    have key (a : G') : X.lact a y = X.ract x (φ a * b) := by
      rw [← hb, lact_ract, h, BiSet.ract_mul]
    obtain ⟨a, ha⟩ := hφ.2 (c * b⁻¹)
    refine ⟨a, ?_, fun a' (ha' : X.lact a' y = z) => hφ.1 ?_⟩
    · change X.lact a y = z
      rw [key, ha, inv_mul_cancel_right, hc]
    · rw [key, ← hc] at ha'
      have := (hX.existsUnique x (X.ract x c)).unique ha' rfl
      rw [ha, ← this, mul_inv_cancel_right]

/-- The restriction of operators along `φ` is an equivalence if and only if `φ` is bijective. -/
theorem res_isEquivalence_iff (φ : G' →* G) :
    (Action.res (Type u) φ).IsEquivalence ↔ Function.Bijective φ := by
  constructor
  · intro h
    constructor
    · rw [injective_iff_map_eq_one]
      intro a ha
      let e := (Action.res (Type u) φ).objObjPreimageIso (Action.leftRegular G')
      have h1 := hom_act e.hom a (e.inv.hom (reg 1))
      have h2 : ((Action.res (Type u) φ).obj ((Action.res (Type u) φ).objPreimage
          (Action.leftRegular G'))).ρ a (e.inv.hom (reg 1)) = e.inv.hom (reg 1) := by
        change ((Action.res (Type u) φ).objPreimage (Action.leftRegular G')).ρ (φ a) _ = _
        rw [ha]
        exact act_one _ _
      rw [h2] at h1
      have h3 : e.hom.hom (e.inv.hom (reg 1)) = reg 1 :=
        congrArg (fun k => k.hom (reg 1)) e.inv_hom_id
      rw [h3] at h1
      exact ((mul_one a).symm.trans h1.symm : a = 1)
    · intro g
      let Q := Action.ofMulAction G (G ⧸ φ.range)
      let f : (Action.res (Type u) φ).obj (Action.trivial G PUnit.{u + 1}) ⟶
          (Action.res (Type u) φ).obj Q :=
        { hom := ↾fun _ => cl φ.range 1
          comm a := by
            ext
            change cl φ.range 1 = cl φ.range (φ a * 1)
            rw [mul_one]
            exact (cl_mem φ.range ⟨a, rfl⟩).symm }
      obtain ⟨k, hk⟩ := (Action.res (Type u) φ).map_surjective f
      have h1 : k.hom PUnit.unit = cl φ.range 1 := congrArg (fun k => k.hom PUnit.unit) hk
      have h2 := hom_act k g PUnit.unit
      change k.hom PUnit.unit = Q.ρ g (k.hom PUnit.unit) at h2
      rw [h1] at h2
      have h3 : cl φ.range 1 = cl φ.range (g * 1) := h2
      have h4 := QuotientGroup.eq.1 h3
      simpa using h4
  · intro h
    exact (Action.resEquiv (Type u) (MulEquiv.ofBijective φ h)).isEquivalence_functor

/-- **Corollary of page 12.** `F_X : Ens(π) ⥤ Ens(π′)` is an equivalence if and only if `X` is a
bitorsor under `π′`, `π`. -/
@[montpellier "141, 12"]
theorem tens_isEquivalence_iff (X : BiSet G' G) : (tens X).IsEquivalence ↔ X.IsBit := by
  have main (hX : X.IsRightTorsor) : (tens X).IsEquivalence ↔ X.IsBit := by
    obtain ⟨x⟩ := hX.nonempty
    obtain ⟨φ, hφ⟩ := hX.exists_hom x
    rw [isBit_iff hX x hφ, ← res_isEquivalence_iff]
    exact ⟨fun _ => Functor.isEquivalence_of_iso (resIso hX x hφ).symm,
      fun _ => Functor.isEquivalence_of_iso (resIso hX x hφ)⟩
  constructor
  · intro h
    exact (main ((tens_leftExact_iff X).1 inferInstance)).1 h
  · intro h
    exact (main h.toIsRightTorsor).2 h

/-! ## The group `Aut_π(X)` -/

/-- The right `π`-set underlying a `(π′, π)`-set. -/
abbrev rset (X : BiSet G' G) : Action (Type u) Gᵐᵒᵖ :=
  ((Action.forget (Type u) G').mapAction Gᵐᵒᵖ).obj X

/-- The homomorphism `π′ ⟶ Aut_π(X)`. -/
@[montpellier "141, 12"]
def leftAut (X : BiSet G' G) : G' →* Aut (rset X) where
  toFun a := .of
    { hom := { hom := ↾X.lact a
               comm g := by
                ext x
                exact X.lact_ract a x g.unop }
      inv := { hom := ↾X.lact a⁻¹
               comm g := by
                ext x
                exact X.lact_ract a⁻¹ x g.unop }
      hom_inv_id := by
        ext x
        change X.lact a⁻¹ (X.lact a x) = x
        rw [← X.lact_mul, inv_mul_cancel, X.lact_one]
      inv_hom_id := by
        ext x
        change X.lact a (X.lact a⁻¹ x) = x
        rw [← X.lact_mul, mul_inv_cancel, X.lact_one] }
  map_one' := by
    ext x
    exact X.lact_one x
  map_mul' a b := by
    ext x
    exact X.lact_mul a b x

lemma aut_ract {X : Action (Type u) Gᵐᵒᵖ} (f : Aut X) (x : X.V) (g : Gᵐᵒᵖ) :
    f.asIso.hom.hom (X.ρ g x) = X.ρ g (f.asIso.hom.hom x) :=
  congrArg (fun k => k x) (f.asIso.hom.comm g)

lemma aut_ext {X : BiSet G' G} (hX : X.IsRightTorsor) {f f' : Aut (rset X)} (x : X.Pt)
    (h : f.asIso.hom.hom x = f'.asIso.hom.hom x) : f = f' := by
  ext y
  obtain ⟨g, rfl, -⟩ := hX.existsUnique x y
  exact (aut_ract f x (op g)).trans ((congrArg (X.ract · g) h).trans (aut_ract f' x (op g)).symm)

/-- The automorphism of the right torsor `X` sending `x` to `y`. -/
noncomputable def autOf {X : BiSet G' G} (hX : X.IsRightTorsor) (x y : X.Pt) : Aut (rset X) :=
  .of (Action.mkIso (M := rset X) (N := rset X)
    ((torsEquiv hX x).symm.trans (torsEquiv hX y)).toIso fun g => by
      ext z
      obtain ⟨b, rfl⟩ := (torsEquiv hX x).surjective z
      change X.ract y ((torsEquiv hX x).symm (X.ract (X.ract x b) g.unop)) =
        X.ract (X.ract y ((torsEquiv hX x).symm (X.ract x b))) g.unop
      rw [← X.ract_mul, torsEquiv_symm_ract, torsEquiv_symm_ract, X.ract_mul])

lemma autOf_apply {X : BiSet G' G} (hX : X.IsRightTorsor) (x y : X.Pt) :
    (autOf hX x y).asIso.hom.hom x = y := by
  change X.ract y ((torsEquiv hX x).symm x) = y
  rw [torsEquiv_symm_self, X.ract_one]

lemma autOf_ract {X : BiSet G' G} (hX : X.IsRightTorsor) (x y : X.Pt) (g : G) :
    (autOf hX x y).asIso.hom.hom (X.ract x g) = X.ract y g :=
  (aut_ract (autOf hX x y) x (op g)).trans (congrArg (X.ract · g) (autOf_apply hX x y))

/-- `int(π)`: the group `π`, on which `π` operates by inner automorphisms. -/
@[montpellier "141, 12"]
def intSet (G : Type u) [Group G] : Action (Type u) G where
  V := G
  ρ :=
    { toFun g := .of (↾fun a : G => g * a * g⁻¹)
      map_one' := by
        ext (a : G)
        change 1 * a * 1⁻¹ = a
        simp
      map_mul' g h := by
        ext (a : G)
        change g * h * a * (g * h)⁻¹ = g * (h * a * h⁻¹) * g⁻¹
        group }

/-- The map `X ×_π int(π) ⟶ Aut_π(X)` sending `(x, a)` to the automorphism `xh ↦ xah`. -/
@[montpellier "141, 12"]
noncomputable def twist {X : BiSet G' G} (hX : X.IsRightTorsor) :
    (tens (rset X)).obj (intSet G) ⟶ Aut (rset X) :=
  (tensHomEquiv (rset X) (intSet G) (Aut (rset X))).symm
    { hom := ↾fun a : G => (↾fun x : X.Pt => autOf hX x (X.ract x a) : X.Pt ⟶ Aut (rset X))
      comm g := by
        ext (a : G)
        apply ConcreteCategory.hom_ext
        intro (x : X.Pt)
        change autOf hX x (X.ract x (g * a * g⁻¹)) =
          autOf hX (X.ract x g) (X.ract (X.ract x g) a)
        apply aut_ext hX (X.ract x g)
        rw [autOf_apply, autOf_ract, ← X.ract_mul, ← X.ract_mul, inv_mul_cancel_right] }

lemma twist_inc {X : BiSet G' G} (hX : X.IsRightTorsor) (a : G) (x : X.Pt) :
    twist hX (inc (rset X) (intSet G) a x) = autOf hX x (X.ract x a) :=
  congrArg (fun k : X.Pt ⟶ Aut (rset X) => k x) (inc_symm (rset X) (intSet G) _ a)

/-- **Page 12.** `X ×_π int(π) = Aut_π(X)` for a right torsor `X`. -/
@[montpellier "141, 12"]
theorem twist_bijective {X : BiSet G' G} (hX : X.IsRightTorsor) :
    Function.Bijective (twist hX) := by
  obtain ⟨x⟩ := hX.nonempty
  have surj (z : (tens (rset X)).obj (intSet G)) :
      ∃ a : G, inc (rset X) (intSet G) a x = z := by
    obtain ⟨⟨(a : G)⟩, (y : X.Pt), rfl⟩ := Types.jointly_surjective_of_isColimit
      (colimit.isColimit (diag (rset X) (intSet G))) z
    obtain ⟨g, rfl, -⟩ := hX.existsUnique x y
    exact ⟨g * a * g⁻¹, congrArg (fun k : X.Pt ⟶ _ => k x) (inc_act (rset X) (intSet G) g a)⟩
  constructor
  · intro z z' h
    obtain ⟨a, rfl⟩ := surj z
    obtain ⟨b, rfl⟩ := surj z'
    rw [twist_inc, twist_inc] at h
    have h1 := congrArg (fun f : Aut (rset X) => f.asIso.hom.hom x) h
    change (autOf hX x _).asIso.hom.hom x = (autOf hX x _).asIso.hom.hom x at h1
    rw [autOf_apply, autOf_apply] at h1
    rw [(hX.existsUnique x (X.ract x b)).unique h1 rfl]
  · intro f
    obtain ⟨a, ha, -⟩ := hX.existsUnique x (f.asIso.hom.hom x)
    refine ⟨inc (rset X) (intSet G) a x, ?_⟩
    rw [twist_inc]
    exact aut_ext hX x ((autOf_apply hX x _).trans ha)

/-- The bijection of `twist_bijective` respects the group laws: `(x, a)(x, b) = (x, ab)`. -/
@[montpellier "141, 12"]
theorem twist_mul {X : BiSet G' G} (hX : X.IsRightTorsor) (a b : G) (x : X.Pt) :
    twist hX (inc (rset X) (intSet G) (a * b : G) x) =
      twist hX (inc (rset X) (intSet G) a x) * twist hX (inc (rset X) (intSet G) b x) := by
  rw [twist_inc, twist_inc, twist_inc]
  apply aut_ext hX x
  rw [autOf_apply]
  change _ = (autOf hX x (X.ract x a)).asIso.hom.hom
    ((autOf hX x (X.ract x b)).asIso.hom.hom x)
  rw [autOf_apply, autOf_ract, X.ract_mul]

/-- For a right torsor `X`, « i.e. »: `π′ ⥲ Aut_π(X)` if and only if `X` is a bitorsor. -/
@[montpellier "141, 12"]
theorem leftAut_bijective_iff {X : BiSet G' G} (hX : X.IsRightTorsor) :
    Function.Bijective (leftAut X) ↔ X.IsBit := by
  constructor
  · intro h
    refine ⟨hX, fun x y => ?_⟩
    obtain ⟨a, ha⟩ := h.2 (autOf hX x y)
    refine ⟨a, ?_, fun a' (ha' : X.lact a' x = y) => h.1 (aut_ext hX x ?_)⟩
    · have h1 := autOf_apply hX x y
      rw [← ha] at h1
      exact h1
    · rw [ha, autOf_apply]
      exact ha'
  · intro h
    obtain ⟨x⟩ := hX.nonempty
    constructor
    · intro a b hab
      exact (h.left x (X.lact b x)).unique
        (congrArg (fun f : Aut (rset X) => f.asIso.hom.hom x) hab) rfl
    · intro f
      obtain ⟨a, ha, -⟩ := h.left x (f.asIso.hom.hom x)
      exact ⟨a, aut_ext hX x ha⟩

/-- **Corollary of page 12**, first form: `F_X` is an equivalence if and only if `X` is a right
`π`-torsor and `π′ ⥲ Aut_π(X)`. -/
@[montpellier "141, 12"]
theorem tens_isEquivalence_iff_leftAut (X : BiSet G' G) :
    (tens X).IsEquivalence ↔ X.IsRightTorsor ∧ Function.Bijective (leftAut X) := by
  rw [tens_isEquivalence_iff]
  exact ⟨fun h => ⟨h.toIsRightTorsor, (leftAut_bijective_iff h.toIsRightTorsor).2 h⟩,
    fun h => (leftAut_bijective_iff h.1).1 h.2⟩

/-! ## `Équiv(Ens(π), Ens(π′)) ≈ Bit(π′, π)` -/

/-- The bitorsors among the `(π′, π)`-sets. -/
def BitProp (G' G : Type u) [Group G'] [Group G] : ObjectProperty (BiSet G' G) := IsBit

/-- The equivalences among the functors `Ens(π) ⥤ Ens(π′)`. -/
def EquivProp (G G' : Type u) [Group G'] [Group G] :
    ObjectProperty (Action (Type u) G ⥤ Action (Type u) G') := fun F => F.IsEquivalence

lemma isBit_of_isEquivalence (F : Action (Type u) G ⥤ Action (Type u) G') [F.IsEquivalence] :
    (evB F).IsBit := by
  have : (tens (evalReg F)).IsEquivalence := Functor.isEquivalence_of_iso (isoTens F)
  exact (tens_isEquivalence_iff _).1 this

/-- `F ↦ F(π_s)`, from the equivalences `Ens(π) ⥤ Ens(π′)` to the bitorsors. -/
@[montpellier "141, 12"]
def evalBit (G G' : Type u) [Group G'] [Group G] :
    (EquivProp G G').FullSubcategory ⥤ (BitProp G' G).FullSubcategory :=
  (BitProp G' G).lift ((EquivProp G G').ι ⋙ evalFunctor G (Action (Type u) G')) fun F => by
    have : F.obj.IsEquivalence := F.property
    exact isBit_of_isEquivalence F.obj

/-- **Page 12.** `Équiv(Ens(π), Ens(π′)) ≈ Bit(π′, π)`: `F ↦ F(π_s)` is an equivalence of
categories. The morphisms on the left are all the natural transformations, on the right all the
maps of `(π′, π)`-sets. -/
@[montpellier "141, 12"]
instance evalBit_isEquivalence : (evalBit G G').IsEquivalence where
  faithful :=
    { map_injective {F F'} a b h := by
        have : F.obj.IsEquivalence := F.property
        refine ObjectProperty.hom_ext _ ((evalFunctor_bijective F.obj F'.obj).1 ?_)
        exact congrArg (fun k => k.hom) h }
  full :=
    { map_surjective {F F'} h := by
        have : F.obj.IsEquivalence := F.property
        obtain ⟨η, hη⟩ := (evalFunctor_bijective F.obj F'.obj).2 h.hom
        exact ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ hη⟩ }
  essSurj :=
    { mem_essImage X := ⟨⟨tens X.obj, (tens_isEquivalence_iff X.obj).2 X.property⟩,
        ⟨(BitProp G' G).isoMk (evalTens X.obj).symm⟩⟩ }

/-- The `(π, π′)`-set opposite to a `(π′, π)`-set: `g · x = xg⁻¹`, `x · g′ = g′⁻¹x`. -/
@[montpellier "141, 12"]
def swap (X : BiSet G' G) : BiSet G G' where
  V :=
    { V := X.Pt
      ρ :=
        { toFun g := .of (↾fun x => X.ract x g⁻¹)
          map_one' := by
            ext x
            change X.ract x 1⁻¹ = x
            rw [inv_one, X.ract_one]
          map_mul' a b := by
            ext x
            change X.ract x (a * b)⁻¹ = X.ract (X.ract x b⁻¹) a⁻¹
            rw [mul_inv_rev, X.ract_mul] } }
  ρ :=
    { toFun a := .of
        { hom := ↾fun x => X.lact a.unop⁻¹ x
          comm g := by
            ext x
            exact X.lact_ract _ _ _ }
      map_one' := by
        ext x
        change X.lact 1⁻¹ x = x
        rw [inv_one, X.lact_one]
      map_mul' a b := by
        ext x
        change X.lact (b.unop * a.unop)⁻¹ x = X.lact a.unop⁻¹ (X.lact b.unop⁻¹ x)
        rw [mul_inv_rev, X.lact_mul] }

lemma swap_isBit {X : BiSet G' G} (hX : X.IsBit) : (swap X).IsBit where
  nonempty := hX.nonempty
  existsUnique x y := by
    obtain ⟨a, ha, hu⟩ := hX.left x y
    refine ⟨a⁻¹, ?_, fun b hb => ?_⟩
    · change X.lact a⁻¹⁻¹ x = y
      rwa [inv_inv]
    · rw [← hu b⁻¹ hb, inv_inv]
  left x y := by
    obtain ⟨a, ha, hu⟩ := hX.existsUnique x y
    refine ⟨a⁻¹, ?_, fun b hb => ?_⟩
    · change X.ract x a⁻¹⁻¹ = y
      rwa [inv_inv]
    · rw [← hu b⁻¹ hb, inv_inv]

/-- The equivalence of page 12 exchanges the passage to the quasi-inverse and the passage to the
opposite bitorsor: `F_{X°} ∘ F_X ≅ id`. -/
@[montpellier "141, 12"]
theorem tens_swap {X : BiSet G' G} (hX : X.IsBit) :
    Nonempty (tens X ⋙ tens (swap X) ≅ 𝟭 _) := by
  obtain ⟨x⟩ := hX.nonempty
  obtain ⟨φ, hφ⟩ := hX.exists_hom x
  let e := MulEquiv.ofBijective φ ((isBit_iff hX.toIsRightTorsor x hφ).1 hX)
  have h (g : G) : (swap X).lact g x = (swap X).ract x (e.symm.toMonoidHom g) := by
    change X.ract x g⁻¹ = X.lact (e.symm g)⁻¹ x
    rw [hφ, ← map_inv]
    congr 1
    exact (e.apply_symm_apply g⁻¹).symm
  refine ⟨Functor.isoWhiskerRight (resIso hX.toIsRightTorsor x hφ).symm _ ≪≫
    Functor.isoWhiskerLeft _ (resIso (swap_isBit hX).toIsRightTorsor x h).symm ≪≫ ?_⟩
  exact (Action.resEquiv (Type u) e).unitIso.symm

/-! ## Page 15: the classes of bitorsors -/

/-- Two isomorphisms `π′ ≃ π` are equivalent when they differ by an inner automorphism of `π`. -/
def innerSetoid (G' G : Type u) [Group G'] [Group G] : Setoid (G' ≃* G) where
  r φ ψ := ∃ c : G, ∀ a, ψ a = c * φ a * c⁻¹
  iseqv :=
    { refl φ := ⟨1, by simp⟩
      symm := by
        rintro φ ψ ⟨c, h⟩
        exact ⟨c⁻¹, fun a => by rw [h]; group⟩
      trans := by
        rintro φ ψ χ ⟨c, h⟩ ⟨d, k⟩
        exact ⟨d * c, fun a => by rw [k, h]; group⟩ }

/-- `Isomext(π′, π) = Isom(π′, π)/Int(π)`. -/
@[montpellier "141, 15"]
def Isomext (G' G : Type u) [Group G'] [Group G] : Type u := Quotient (innerSetoid G' G)

lemma ofHom_isRightTorsor (φ : G' →* G) : (ofHom φ).IsRightTorsor where
  nonempty := ⟨pt φ 1⟩
  existsUnique (x y : G) :=
    ⟨x⁻¹ * y, mul_inv_cancel_left x y, fun _ hg => eq_inv_mul_of_mul_eq hg⟩

/-- The bitorsor attached to an isomorphism `π′ ≃ π`. -/
@[montpellier "141, 15"]
def bitOf (φ : G' ≃* G) : (BitProp G' G).FullSubcategory :=
  ⟨ofHom φ.toMonoidHom, (isBit_iff (ofHom_isRightTorsor _) (pt φ.toMonoidHom 1) (φ := φ.toMonoidHom)
    fun a => by
      rw [ofHom_lact, ofHom_ract, mul_one, one_mul]).2 φ.bijective⟩

/-- `ofHom φ ≅ ofHom ψ` if and only if `φ` and `ψ` differ by an inner automorphism of `π`. -/
@[montpellier "141, 15"]
theorem ofHom_iso_iff (φ ψ : G' →* G) :
    Nonempty (ofHom φ ≅ ofHom ψ) ↔ ∃ c : G, ∀ a, ψ a = c * φ a * c⁻¹ := by
  constructor
  · rintro ⟨e⟩
    let c : G := e.hom.hom.hom (pt φ 1)
    refine ⟨c, fun a => ?_⟩
    have h1 := map_lact e.hom a (pt φ 1)
    have h2 := map_ract e.hom (pt φ 1) (φ a)
    rw [ofHom_lact, mul_one] at h1
    rw [ofHom_ract, one_mul] at h2
    have h3 : ψ a * c = c * φ a := h1.symm.trans h2
    exact eq_mul_inv_of_mul_eq h3
  · rintro ⟨c, h⟩
    refine ⟨ofHomIso (ofHom_isRightTorsor ψ) (pt ψ c) fun a => ?_⟩
    rw [ofHom_lact, ofHom_ract, h, inv_mul_cancel_right]

/-- **Page 15.** `π₀(Bit(π′, π)) ≃ Isomext(π′, π)`: the class of an isomorphism `φ` corresponds to
the class of the bitorsor `ofHom φ`. -/
@[montpellier "141, 15"]
noncomputable def isomextEquiv (G' G : Type u) [Group G'] [Group G] :
    Isomext G' G ≃ Quotient (isIsomorphicSetoid (BitProp G' G).FullSubcategory) :=
  Equiv.ofBijective
    (Quotient.map bitOf fun φ ψ h =>
      ((ofHom_iso_iff φ.toMonoidHom ψ.toMonoidHom).2 h).map (BitProp G' G).isoMk)
    ⟨by
      rintro ⟨φ⟩ ⟨ψ⟩ h
      obtain ⟨e⟩ : IsIsomorphic (bitOf φ) (bitOf ψ) := Quotient.exact h
      exact Quotient.sound ((ofHom_iso_iff φ.toMonoidHom ψ.toMonoidHom).1
        ⟨(BitProp G' G).ι.mapIso e⟩),
    by
      rintro ⟨X, hX⟩
      obtain ⟨x⟩ := hX.nonempty
      obtain ⟨φ, hφ⟩ := hX.exists_hom x
      refine ⟨Quotient.mk _ (MulEquiv.ofBijective φ
        ((isBit_iff hX.toIsRightTorsor x hφ).1 hX)), Quotient.sound ⟨?_⟩⟩
      exact (BitProp G' G).isoMk (ofHomIso hX.toIsRightTorsor x hφ)⟩

/-- Pointed bitorsors are classified by `Isom(π′, π)`: there is an isomorphism `X ≅ Y` sending `x`
to `y` if and only if `φₓ = φ_y`. -/
@[montpellier "141, 15"]
theorem pointed_iso_iff {X Y : BiSet G' G} (hX : X.IsRightTorsor) (hY : Y.IsRightTorsor)
    {x : X.Pt} {y : Y.Pt} {φ ψ : G' →* G} (hφ : ∀ a, X.lact a x = X.ract x (φ a))
    (hψ : ∀ a, Y.lact a y = Y.ract y (ψ a)) :
    (∃ e : X ≅ Y, e.hom.hom.hom x = y) ↔ φ = ψ := by
  constructor
  · rintro ⟨e, rfl⟩
    ext a
    refine (hY.existsUnique (e.hom.hom.hom x) (Y.lact a (e.hom.hom.hom x))).unique ?_ (hψ a).symm
    rw [← map_ract, ← map_lact, hφ]
  · rintro rfl
    refine ⟨(ofHomIso hX x hφ).symm ≪≫ ofHomIso hY y hψ, ?_⟩
    change (ofHomIso hY y hψ).hom.hom.hom ((ofHomIso hX x hφ).inv.hom.hom x) = y
    rw [ofHomIso_inv]
    exact ofHomIso_pt hY y hψ

end BiSet

end Grothendieck.Folder141
