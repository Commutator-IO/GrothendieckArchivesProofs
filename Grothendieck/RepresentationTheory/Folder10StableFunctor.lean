/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RepresentationTheory.Folder10FibreFunctors
import Grothendieck.Attr

/-!
# Folder 10, page 129: a braided ⊗-functor that is not faithful

At the foot of page 129 Grothendieck asks whether a ⊗-functor « compatible avec tout » between
⊗-categories satisfying all the axioms (rigidity included) is necessarily faithful and exact.
`Folder10FibreFunctors.lean` gives the answer on vectors: in characteristic `2`, `V ↦ Ker(g - 1) /
Im(g - 1)` on representations of `ℤ/2` commutes with ⊗ (`exists_stable_tensor_equiv`) and kills
the regular representation (`stable_swap_subsingleton`). Here it is packaged as a functor.

## Main results

* `stableFunctor`: `Action (ModuleCat k) (Multiplicative (ZMod 2)) ⥤ ModuleCat k`,
  `X ↦ Ker(g - 1) / Im(g - 1)` for `g` the action of the generator, by `Submodule.mapQ` on maps.
* `stableCoreMonoidal`: for `(2 : k) = 0`, its `Functor.CoreMonoidal` structure, with
  `μ([v] ⊗ [w]) = [v ⊗ w]` (`stableμ_cls`) and `ε(c) = [c]`; `stableBraided`: it is braided.
* `stableFunctor_not_faithful`: it is not faithful, since it kills the regular representation
  `regular`. This answers the question of the page in the negative. By Deligne–Milne (1982, 1.19)
  an exact ⊗-functor between rigid abelian ⊗-categories is faithful, so it is not exact either;
  that is not formalised here.

## Not formalised

Rigidity: `Action (ModuleCat k) G` contains infinite-dimensional representations and is not rigid.
The regular representation is finite-dimensional, so the counterexample lives in `FDRep k (ℤ/2)`,
but Mathlib has no braided structure on `(forget₂ _ _).mapAction G : FDRep k G ⥤ Rep k G`, and
the restriction is not packaged. Non-exactness is not proved directly.

## References

* A. Grothendieck, cote 10, p. 129; modernised reading `transcripts/10/10.modern.tex`
* P. Deligne, J. S. Milne, *Tannakian categories*, LNM 900 (1982), Prop. 1.19
-/

@[expose] public section

namespace Grothendieck.Folder10.StableFunctor

open CategoryTheory MonoidalCategory TensorProduct
open Grothendieck.Folder10.FibreFunctors

universe u

section Maps

variable {k V W U : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]

lemma map_mem_ker {g : Module.End k V} {g' : Module.End k W} {φ : V →ₗ[k] W}
    (h : φ ∘ₗ g = g' ∘ₗ φ) (x : V) (hx : x ∈ LinearMap.ker (g - 1)) :
    φ x ∈ LinearMap.ker (g' - 1) := by
  have hφ : φ (g x) = g' (φ x) := LinearMap.congr_fun h x
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hx ⊢
  rw [← hφ, hx]

/-- An intertwiner `φ ∘ g = g' ∘ φ` induces `Stable g → Stable g'`, `[v] ↦ [φ v]`. -/
noncomputable def stableMap (g : Module.End k V) (g' : Module.End k W) (φ : V →ₗ[k] W)
    (h : φ ∘ₗ g = g' ∘ₗ φ) : Stable g →ₗ[k] Stable g' :=
  Submodule.mapQ _ _ (φ.restrict (map_mem_ker h)) fun x hx => by
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
    refine LinearMap.mem_range.mpr ⟨φ y, ?_⟩
    have hφ : φ (g y) = g' (φ y) := LinearMap.congr_fun h y
    change (g' - 1) (φ y) = φ x
    rw [show (x : V) = (g - 1) y from hy.symm, LinearMap.sub_apply, LinearMap.sub_apply,
      one_apply_eq_self, one_apply_eq_self, map_sub, hφ]

lemma cls_congr (g : Module.End k V) {v w : V} {hv : g v = v} {hw : g w = w} (h : v = w) :
    cls g v hv = cls g w hw := by
  subst h
  rfl

lemma stableMap_cls (g : Module.End k V) (g' : Module.End k W) (φ : V →ₗ[k] W)
    (h : φ ∘ₗ g = g' ∘ₗ φ) (v : V) (hv : g v = v) :
    stableMap g g' φ h (cls g v hv) = cls g' (φ v) (by
      rw [← LinearMap.comp_apply, ← h, LinearMap.comp_apply, hv]) :=
  rfl

lemma stableMap_id (g : Module.End k V) :
    stableMap g g LinearMap.id (by rw [LinearMap.id_comp, LinearMap.comp_id]) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, hv, rfl⟩ := exists_cls g x
  rfl

lemma stableMap_comp (g : Module.End k V) (g' : Module.End k W) (g'' : Module.End k U)
    (φ : V →ₗ[k] W) (ψ : W →ₗ[k] U) (h : φ ∘ₗ g = g' ∘ₗ φ) (h' : ψ ∘ₗ g' = g'' ∘ₗ ψ) :
    stableMap g g'' (ψ ∘ₗ φ) (by rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, h',
      LinearMap.comp_assoc]) = stableMap g' g'' ψ h' ∘ₗ stableMap g g' φ h := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, hv, rfl⟩ := exists_cls g x
  rfl

end Maps

variable (k : Type u) [Field k]

/-- The category of representations of `ℤ/2` on `k`-modules. -/
abbrev Rep₂ : Type (u + 1) := Action (ModuleCat.{u} k) (Multiplicative (ZMod 2))

variable {k}

/-- The action of the generator of `ℤ/2`. -/
def gen (X : Rep₂ k) : Module.End k X.V :=
  (X.ρ (Multiplicative.ofAdd 1)).asHom.hom

lemma gen_mul_gen (X : Rep₂ k) : gen X * gen X = 1 := by
  have h : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  have := congrArg (fun e => e.asHom.hom) (congrArg X.ρ h)
  simp only [map_mul, map_one, End.mul_asHom, End.one_asHom, ModuleCat.hom_comp,
    ModuleCat.hom_id] at this
  rw [Module.End.mul_eq_comp, Module.End.one_eq_id]
  exact this

lemma gen_comm {X Y : Rep₂ k} (f : X ⟶ Y) : f.hom.hom ∘ₗ gen X = gen Y ∘ₗ f.hom.hom := by
  have := congrArg ModuleCat.Hom.hom (f.comm (Multiplicative.ofAdd 1))
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at this
  exact this

variable (k) in
/-- Page 129: `X ↦ Ker(g - 1) / Im(g - 1)` on representations of `ℤ/2`. -/
noncomputable def stableFunctor : Rep₂ k ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k (Stable (gen X))
  map f := ModuleCat.ofHom (stableMap _ _ f.hom.hom (gen_comm f))
  map_id X := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨v, hv, rfl⟩ := exists_cls _ x
    rfl
  map_comp f f' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨v, hv, rfl⟩ := exists_cls _ x
    rfl

lemma stableFunctor_map_cls {X Y : Rep₂ k} (f : X ⟶ Y) (v : X.V) (hv : gen X v = v) :
    ((stableFunctor k).map f).hom (cls (gen X) v hv) =
      cls (gen Y) (f.hom.hom v) (by
        rw [← LinearMap.comp_apply, ← gen_comm, LinearMap.comp_apply, hv]) :=
  rfl

lemma gen_tensor (X Y : Rep₂ k) : gen (X ⊗ Y) = TensorProduct.map (gen X) (gen Y) := rfl

lemma gen_unit : gen (𝟙_ (Rep₂ k)) = LinearMap.id := rfl

lemma gen_unit_apply (c : k) : gen (𝟙_ (Rep₂ k)) c = c := rfl

section Monoidal

variable (h2 : (2 : k) = 0)

include h2 in
lemma exists_μ (X Y : Rep₂ k) :
    ∃ e : (Stable (gen X) ⊗[k] Stable (gen Y)) ≃ₗ[k] Stable (gen (X ⊗ Y)),
      ∀ v (hv : gen X v = v) w (hw : gen Y w = w),
        e (cls _ v hv ⊗ₜ cls _ w hw) = cls _ (v ⊗ₜ w) (by
          rw [gen_tensor, map_tmul, hv, hw]) :=
  exists_stable_tensor_equiv h2 (gen X) (gen_mul_gen X) (gen Y) (gen_mul_gen Y)

/-- The tensorator `[v] ⊗ [w] ↦ [v ⊗ w]`. -/
noncomputable def stableμ (X Y : Rep₂ k) :
    (Stable (gen X) ⊗[k] Stable (gen Y)) ≃ₗ[k] Stable (gen (X ⊗ Y)) :=
  Classical.choose (exists_μ h2 X Y)

lemma stableμ_cls (X Y : Rep₂ k) (v : X.V) (hv : gen X v = v) (w : Y.V) (hw : gen Y w = w) :
    stableμ h2 X Y (cls _ v hv ⊗ₜ cls _ w hw) =
      cls _ (v ⊗ₜ w) (by rw [gen_tensor, map_tmul, hv, hw]) :=
  Classical.choose_spec (exists_μ h2 X Y) v hv w hw

/-- The unit `k ≅ Stable(id)`, `c ↦ [c]`. -/
noncomputable def stableε : k ≃ₗ[k] Stable (gen (𝟙_ (Rep₂ k))) :=
  LinearEquiv.ofBijective
    ((Submodule.mkQ _) ∘ₗ (LinearMap.id (R := k) (M := k)).codRestrict _ fun c => by
      rw [LinearMap.mem_ker, gen_unit, LinearMap.sub_apply, LinearMap.id_apply,
        one_apply_eq_self, sub_self])
    ⟨(injective_iff_map_eq_zero _).mpr fun c hc => by
      have h0 : cls (gen (𝟙_ (Rep₂ k))) c rfl = cls _ 0 rfl := hc
      obtain ⟨y, hy⟩ := (cls_eq_iff _ _ _).mp h0
      rw [gen_unit, LinearMap.id_apply, sub_self, sub_zero] at hy
      exact hy.symm, fun x => by
      obtain ⟨v, hv, rfl⟩ := exists_cls _ x
      exact ⟨v, rfl⟩⟩

lemma stableε_apply (c : k) : stableε (k := k) c = cls (gen (𝟙_ (Rep₂ k))) c (gen_unit_apply c) :=
  rfl

lemma cls_smul {V : Type*} [AddCommGroup V] [Module k V] (g : Module.End k V) (c : k) (v : V)
    (hv : g v = v) : cls g (c • v) (by rw [map_smul, hv]) = c • cls g v hv := rfl

set_option maxHeartbeats 400000 in
-- The defeq check of the `change` in `associativity` unfolds the three tensor products.
/-- `stableFunctor` is a ⊗-functor in characteristic `2`. -/
noncomputable def stableCoreMonoidal : (stableFunctor k).CoreMonoidal where
  εIso := stableε.toModuleIso
  μIso X Y := (stableμ h2 X Y).toModuleIso
  μIso_hom_natural_left {X Y} f X' := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    obtain ⟨v, hv, rfl⟩ := exists_cls _ x
    obtain ⟨w, hw, rfl⟩ := exists_cls _ y
    change stableμ h2 Y X' (stableMap _ _ f.hom.hom (gen_comm f) (cls _ v hv) ⊗ₜ cls _ w hw) =
      stableMap _ _ (f ▷ X').hom.hom (gen_comm (f ▷ X'))
        (stableμ h2 X X' (cls _ v hv ⊗ₜ cls _ w hw))
    rw [stableMap_cls, stableμ_cls, stableμ_cls, stableMap_cls]
    rfl
  μIso_hom_natural_right {X Y} X' f := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    obtain ⟨v, hv, rfl⟩ := exists_cls _ x
    obtain ⟨w, hw, rfl⟩ := exists_cls _ y
    change stableμ h2 X' Y (cls _ v hv ⊗ₜ stableMap _ _ f.hom.hom (gen_comm f) (cls _ w hw)) =
      stableMap _ _ (X' ◁ f).hom.hom (gen_comm (X' ◁ f))
        (stableμ h2 X' X (cls _ v hv ⊗ₜ cls _ w hw))
    rw [stableMap_cls, stableμ_cls, stableμ_cls, stableMap_cls]
    rfl
  associativity X Y Z := by
    refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z => ?_)
    obtain ⟨u, hu, rfl⟩ := exists_cls _ x
    obtain ⟨v, hv, rfl⟩ := exists_cls _ y
    obtain ⟨w, hw, rfl⟩ := exists_cls _ z
    change stableMap _ _ (α_ X Y Z).hom.hom.hom (gen_comm (α_ X Y Z).hom)
        (stableμ h2 (X ⊗ Y) Z (stableμ h2 X Y (cls _ u hu ⊗ₜ cls _ v hv) ⊗ₜ cls _ w hw)) =
      stableμ h2 X (Y ⊗ Z) (cls _ u hu ⊗ₜ stableμ h2 Y Z (cls _ v hv ⊗ₜ cls _ w hw))
    rw [stableμ_cls, stableμ_cls, stableμ_cls, stableμ_cls, stableMap_cls]
    exact cls_congr _ (ModuleCat.MonoidalCategory.associator_hom_apply u v w)
  left_unitality X := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun (c : k) y => ?_)
    obtain ⟨w, hw, rfl⟩ := exists_cls _ y
    change c • cls _ w hw = stableMap _ _ (λ_ X).hom.hom.hom (gen_comm (λ_ X).hom)
      (stableμ h2 (𝟙_ (Rep₂ k)) X (stableε c ⊗ₜ cls _ w hw))
    rw [stableε_apply, stableμ_cls, stableMap_cls]
    exact (cls_smul _ c w hw).symm
  right_unitality X := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun y (c : k) => ?_)
    obtain ⟨w, hw, rfl⟩ := exists_cls _ y
    change c • cls _ w hw = stableMap _ _ (ρ_ X).hom.hom.hom (gen_comm (ρ_ X).hom)
      (stableμ h2 X (𝟙_ (Rep₂ k)) (cls _ w hw ⊗ₜ stableε c))
    rw [stableε_apply, stableμ_cls, stableMap_cls]
    exact (cls_smul _ c w hw).symm

/-- `stableFunctor` is a braided ⊗-functor in characteristic `2`: it respects the symmetries. -/
@[instance_reducible]
noncomputable def stableBraided : (stableFunctor k).Braided :=
  letI : (stableFunctor k).Monoidal := (stableCoreMonoidal h2).toMonoidal
  { braided := fun X Y => by
      refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
      obtain ⟨v, hv, rfl⟩ := exists_cls _ x
      obtain ⟨w, hw, rfl⟩ := exists_cls _ y
      change stableMap _ _ (β_ X Y).hom.hom.hom (gen_comm (β_ X Y).hom)
          (stableμ h2 X Y (cls _ v hv ⊗ₜ cls _ w hw)) = stableμ h2 Y X (cls _ w hw ⊗ₜ cls _ v hv)
      rw [stableμ_cls, stableμ_cls, stableMap_cls]
      rfl }

end Monoidal

section Regular

/-- The action of `ℤ/2` on `k²` by the swap. -/
noncomputable def regularρ : Multiplicative (ZMod 2) →* End (ModuleCat.of k (k × k)) where
  toFun g := if g = 1 then 1 else .of (ModuleCat.ofHom (swap k))
  map_one' := ite_eq_left rfl
  map_mul' a b := by
    have hs : (End.of (ModuleCat.ofHom (swap k))) * End.of (ModuleCat.ofHom (swap k)) = 1 := by
      change End.of (_ ≫ _) = End.of (𝟙 _)
      congr 1
    have key (a : Multiplicative (ZMod 2)) : a = 1 ∨ a = Multiplicative.ofAdd 1 := by
      revert a
      decide
    have hσσ : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
    have hσ : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    rcases key a with rfl | rfl <;> rcases key b with rfl | rfl
    · rw [mul_one, ite_eq_left rfl, mul_one]
    · rw [one_mul, ite_eq_left rfl, one_mul]
    · rw [mul_one, ite_eq_left rfl, mul_one]
    · rw [hσσ, ite_eq_left rfl, ite_eq_right hσ, hs]

variable (k) in
/-- The regular representation of `ℤ/2`. -/
noncomputable def regular : Rep₂ k where
  V := ModuleCat.of k (k × k)
  ρ := regularρ

lemma gen_regular : gen (regular k) = swap k := rfl

/-- Page 129, question at the foot, answered in the negative: in characteristic `2` the braided
⊗-functor `X ↦ Ker(g - 1) / Im(g - 1)` on representations of `ℤ/2` is not faithful: it kills the
regular representation. -/
@[montpellier "10, 129"]
theorem stableFunctor_not_faithful (h2 : (2 : k) = 0) : ¬ (stableFunctor k).Faithful := by
  intro hF
  have hs : Subsingleton ((stableFunctor k).obj (regular k)) :=
    stable_swap_subsingleton (k := k) h2
  have h : (stableFunctor k).map (𝟙 (regular k)) = (stableFunctor k).map 0 := by
    ext x
    exact Subsingleton.elim _ _
  have h' := congrArg (fun f : regular k ⟶ regular k => f.hom.hom (1, 0))
    ((stableFunctor k).map_injective h)
  exact one_ne_zero (congrArg Prod.fst h')

end Regular

end Grothendieck.Folder10.StableFunctor
