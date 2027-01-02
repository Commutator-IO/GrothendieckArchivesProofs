/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 10, pages 120–122 and 165–168: the dictionary between ⊗ and the diagonal

Page 120 (typescript « ⊗-catégories », n° 6) takes an abelian `k`-linear category with an exact
faithful fibre functor, identified with the finite modules over an algebra `U` (dually the
comodules over its dual `A`), and states: a bilinear `⊗` for which the fibre functor is strictly
compatible (`F(X ⊗ Y) = F(X) ⊗ F(Y)`) is the same thing as a diagonal `U → U ⊗ U`; an
associativity, unit or commutativity constraint compatible with `F` and `c = id` is unique if it
exists, and exists iff `A` is associative, resp. unital, resp. commutative. The margin adds that
the endomorphisms of `F` compatible with `c = id` are the `g ∈ U` with `Δ g = g ⊗ g`, and that
compatibility with the unit adds `ε(g) = 1`. Page 122 (n° 9) repeats this for the
⊗-automorphisms, « indépendamment » of the constraints; page 168 shows `ε(s) = 1` for an
invertible `s` with `Δ s = s ⊗ s` from `ε(s)² = ε(s)`.

We state this at the level of the algebra `U` itself (no topology: the case where `U` is
finite-dimensional, or any `U` acting on modules). A module is an algebra map
`ρ : U →ₐ[k] End k V`. A *diagonal* is an arbitrary algebra map `Δ : U →ₐ[k] U ⊗ U` — no
coassociativity, counit or cocommutativity is assumed, which is the point of the page: the tensor
product of two modules is `V ⊗ W` with `u` acting by `Δ u` (`tens`), and this is a module for
every `Δ` (an algebra map by construction). Each constraint is the canonical map of vector spaces
(`c = id`), and we prove that it is `U`-linear for all modules iff the matching identity holds
for `Δ`:

* `assoc_intertwines_iff`: the associator of vector spaces is `U`-linear for all `V, W, X` iff
  `Δ` is coassociative;
* `unit_intertwines_iff`: for an algebra map `e : U → k` (the unit object `k`), the two unitors
  are `U`-linear for all `V` iff `e` is a counit for `Δ`; `counit_unique`: such an `e` is unique;
* `comm_intertwines_iff`: the flip `V ⊗ W ≃ W ⊗ V` is `U`-linear for all `V, W` iff `Δ` is
  cocommutative (dually: `A` is commutative);
* `acts_monoidally_iff`: `g ∈ U` acts on every `V ⊗ W` as `g ⊗ g` iff `Δ g = g ⊗ g`;
  `unitAct_eq_one_iff`: it acts trivially on the unit object iff `e g = 1`;
* `counit_eq_one_of_isUnit`: if `Δ s = s ⊗ s`, `e` is a counit and `s` is invertible, then
  `e s = 1` — by the page's argument, `e(s)² = e(s)` with `e(s)` a unit (p. 168);
* `diagonal_unique`: the action on `U ⊗ U` determines the diagonal (p. 164);
* `restrict_tens_iff`: restriction along an algebra map `φ : U' → U` is compatible with the
  tensor products iff `(φ ⊗ φ) ∘ Δ' = Δ ∘ φ` (p. 166);
* `contract_intertwines_iff`: for an anti-automorphism `S` (his `∨`), the evaluation
  `V' ⊗ V → k` is `U`-linear for all `V` iff `μ ∘ (S ⊗ 1) ∘ Δ = η ∘ e`, the antipode axiom
  (p. 166, written `= 1`, with `1` the unit `η ∘ e` of the convolution algebra, as p. 168 uses
  it to get `š s = 1`);
* `antipode_unique_of_total` (p. 168, boxed « Conclusion »): if the invertible group-like
  elements span `U` (« `G` total dans `U` », finite level), there is at most one linear `S` with
  `μ ∘ (S ⊗ 1) ∘ Δ = η ∘ e`, and it sends `s ∈ G` to `s⁻¹`.

Each « only if » is obtained, as is usual, from the regular module `U` and the vector `1 ⊗ 1`.

## Not formalised

The topological setting (`U` profinite, `U ⊗̂ U`, continuous modules), the identification of an
abelian category with exact faithful fibre functor with modules over `U = End(F)` (Lemme I of
p. 156; for `C = Mod(R)` Mathlib has `ModuleCat.ringEquivEndForget₂`, `End(forget) ≃ R`), the
uniqueness of a constraint among *all* isomorphisms compatible with `F` (here the constraint is
the canonical one), the correspondence between all functors over `Mod(k)` and algebra maps
`U' → U` (p. 159), the compatibility of `∨` with `Δ` (p. 165) and the right-hand evaluation; in
the « Conclusion » of p. 168, that the unique `∨` is a coalgebra automorphism and satisfies
`ε ∘ ∨ = ε` (for a Hopf algebra the anti-multiplicativity and `ε ∘ S = ε` are Mathlib's
`HopfAlgebra.antipode_mul_antidistrib`, `HopfAlgebra.counit_antipode`).

## References

* A. Grothendieck, cote 10, pp. 120, 122, 164, 166, 168; modernised reading
  `transcripts/10/10.modern.tex`
* N. Saavedra Rivano, *Catégories tannakiennes*, LNM 265, 1972, II.
-/

@[expose] public section

namespace Grothendieck.Folder10.Dictionary

open TensorProduct

universe u

variable {k : Type*} [CommRing k] {U : Type u} [Ring U] [Algebra k U]
variable {V W X : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X]

/-- The action of `U ⊗ U` on `V ⊗ W`: `a ⊗ b` acts by `ρ a ⊗ σ b`. -/
noncomputable def pairAct (ρ : U →ₐ[k] Module.End k V) (σ : U →ₐ[k] Module.End k W) :
    U ⊗[k] U →ₐ[k] Module.End k (V ⊗[k] W) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp (Algebra.TensorProduct.map ρ σ)

/-- The tensor product of two `U`-modules through the diagonal `Δ`: `u` acts by `Δ u`. -/
noncomputable def tens (Δ : U →ₐ[k] U ⊗[k] U) (ρ : U →ₐ[k] Module.End k V)
    (σ : U →ₐ[k] Module.End k W) : U →ₐ[k] Module.End k (V ⊗[k] W) :=
  (pairAct ρ σ).comp Δ

/-- The orbit map `u ↦ ρ u v`. -/
def orb (ρ : U →ₐ[k] Module.End k V) (v : V) : U →ₗ[k] V :=
  (LinearMap.applyₗ (R := k) v).comp ρ.toLinearMap

@[simp]
lemma orb_apply (ρ : U →ₐ[k] Module.End k V) (v : V) (u : U) : orb ρ v u = ρ u v := rfl

/-- A linear map `f : V → W` is `U`-linear for the actions `ρ`, `ρ'`. -/
def Intertwines (ρ : U →ₐ[k] Module.End k V) (ρ' : U →ₐ[k] Module.End k W)
    (f : V →ₗ[k] W) : Prop :=
  ∀ u, f ∘ₗ ρ u = ρ' u ∘ₗ f

/-- The regular module: `U` acting on itself by left multiplication. -/
noncomputable abbrev reg : U →ₐ[k] Module.End k U := Algebra.lmul k U

lemma orb_reg_one : orb (reg (k := k) (U := U)) 1 = LinearMap.id := by
  ext u; simp

lemma pairAct_tmul (ρ : U →ₐ[k] Module.End k V) (σ : U →ₐ[k] Module.End k W) (t : U ⊗[k] U)
    (v : V) (w : W) : pairAct ρ σ t (v ⊗ₜ w) = TensorProduct.map (orb ρ v) (orb σ w) t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [pairAct, Module.endTensorEndAlgHom_apply]
  | add s t hs ht => simp [map_add, LinearMap.add_apply, hs, ht]

lemma tens_tmul (Δ : U →ₐ[k] U ⊗[k] U) (ρ : U →ₐ[k] Module.End k V)
    (σ : U →ₐ[k] Module.End k W) (u : U) (v : V) (w : W) :
    tens Δ ρ σ u (v ⊗ₜ w) = TensorProduct.map (orb ρ v) (orb σ w) (Δ u) :=
  pairAct_tmul ρ σ (Δ u) v w

lemma orb_tens (Δ : U →ₐ[k] U ⊗[k] U) (ρ : U →ₐ[k] Module.End k V)
    (σ : U →ₐ[k] Module.End k W) (v : V) (w : W) :
    orb (tens Δ ρ σ) (v ⊗ₜ w) = TensorProduct.map (orb ρ v) (orb σ w) ∘ₗ Δ.toLinearMap := by
  ext u; simp [tens_tmul]

lemma tens_reg_one (Δ : U →ₐ[k] U ⊗[k] U) (u : U) :
    tens Δ reg reg u ((1 : U) ⊗ₜ[k] (1 : U)) = Δ u := by
  rw [tens_tmul, orb_reg_one, TensorProduct.map_id, LinearMap.id_apply]

lemma tens_tens_tmul (Δ : U →ₐ[k] U ⊗[k] U) (ρ : U →ₐ[k] Module.End k V)
    (σ : U →ₐ[k] Module.End k W) (τ : U →ₐ[k] Module.End k X) (u : U) (v : V) (w : W) (x : X) :
    tens Δ (tens Δ ρ σ) τ u ((v ⊗ₜ w) ⊗ₜ x) =
      TensorProduct.map (TensorProduct.map (orb ρ v) (orb σ w)) (orb τ x)
        (Δ.toLinearMap.rTensor U (Δ u)) := by
  rw [tens_tmul, orb_tens, LinearMap.map_rTensor]

lemma tens_tens_tmul' (Δ : U →ₐ[k] U ⊗[k] U) (ρ : U →ₐ[k] Module.End k V)
    (σ : U →ₐ[k] Module.End k W) (τ : U →ₐ[k] Module.End k X) (u : U) (v : V) (w : W) (x : X) :
    tens Δ ρ (tens Δ σ τ) u (v ⊗ₜ (w ⊗ₜ x)) =
      TensorProduct.map (orb ρ v) (TensorProduct.map (orb σ w) (orb τ x))
        (Δ.toLinearMap.lTensor U (Δ u)) := by
  rw [tens_tmul, orb_tens, LinearMap.map_lTensor]

/-- Page 164: the `U`-module structures on the `V ⊗ W` determine the diagonal (« un
`U → U ⊗̂ U` unique »): two diagonals giving the same action on `U ⊗ U` agree. -/
@[montpellier "10, 164"]
theorem diagonal_unique (Δ Δ' : U →ₐ[k] U ⊗[k] U)
    (h : tens Δ reg reg = tens Δ' (reg (k := k) (U := U)) reg) : Δ = Δ' := by
  ext u
  have := LinearMap.congr_fun (AlgHom.congr_fun h u) ((1 : U) ⊗ₜ[k] (1 : U))
  rwa [tens_reg_one, tens_reg_one] at this

/-- Page 120, a): the associativity isomorphism of vector spaces `(V ⊗ W) ⊗ X ≃ V ⊗ (W ⊗ X)`
is `U`-linear for all modules iff the diagonal is coassociative (dually: `A` is associative). -/
@[montpellier "10, 120"]
theorem assoc_intertwines_iff (Δ : U →ₐ[k] U ⊗[k] U) :
    (∀ (V W X : Type u) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
        [AddCommGroup X] [Module k X] (ρ : U →ₐ[k] Module.End k V)
        (σ : U →ₐ[k] Module.End k W) (τ : U →ₐ[k] Module.End k X),
        Intertwines (tens Δ (tens Δ ρ σ) τ) (tens Δ ρ (tens Δ σ τ))
          (TensorProduct.assoc k V W X).toLinearMap) ↔
      (TensorProduct.assoc k U U U).toLinearMap ∘ₗ Δ.toLinearMap.rTensor U ∘ₗ Δ.toLinearMap =
        Δ.toLinearMap.lTensor U ∘ₗ Δ.toLinearMap := by
  constructor
  · intro h
    ext u
    have := LinearMap.congr_fun (h U U U reg reg reg u) (((1 : U) ⊗ₜ[k] (1 : U)) ⊗ₜ[k] (1 : U))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
      tens_tens_tmul, tens_tens_tmul', orb_reg_one, TensorProduct.map_id,
      LinearMap.id_apply] at this
    simpa using this
  · intro h V W X _ _ _ _ _ _ ρ σ τ u
    refine TensorProduct.ext_threefold fun v w x => ?_
    have hu := LinearMap.congr_fun h u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply] at hu
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
      tens_tens_tmul, tens_tens_tmul']
    rw [← hu, TensorProduct.map_map_assoc]

/-- The unit object `k`, on which `u` acts by the scalar `e u`. -/
noncomputable def unitAct (e : U →ₐ[k] k) : U →ₐ[k] Module.End k k :=
  (Algebra.ofId k (Module.End k k)).comp e

lemma orb_unitAct_one (e : U →ₐ[k] k) : orb (unitAct e) 1 = e.toLinearMap := by
  ext u; simp [unitAct, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- Page 120, b): for an augmentation `e : U → k` (the unit object), the two unitors of vector
spaces are `U`-linear for all modules iff `e` is a counit for the diagonal. -/
@[montpellier "10, 120"]
theorem unit_intertwines_iff (Δ : U →ₐ[k] U ⊗[k] U) (e : U →ₐ[k] k) :
    (∀ (V : Type u) [AddCommGroup V] [Module k V] (ρ : U →ₐ[k] Module.End k V),
        Intertwines (tens Δ (unitAct e) ρ) ρ (TensorProduct.lid k V).toLinearMap ∧
        Intertwines (tens Δ ρ (unitAct e)) ρ (TensorProduct.rid k V).toLinearMap) ↔
      ((TensorProduct.lid k U).toLinearMap ∘ₗ e.toLinearMap.rTensor U ∘ₗ Δ.toLinearMap =
          LinearMap.id ∧
        (TensorProduct.rid k U).toLinearMap ∘ₗ e.toLinearMap.lTensor U ∘ₗ Δ.toLinearMap =
          LinearMap.id) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h U reg
    refine ⟨LinearMap.ext fun u => ?_, LinearMap.ext fun u => ?_⟩
    · have := LinearMap.congr_fun (h1 u) ((1 : k) ⊗ₜ[k] (1 : U))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tens_tmul, orb_unitAct_one,
        orb_reg_one] at this
      simpa [LinearMap.rTensor] using this
    · have := LinearMap.congr_fun (h2 u) ((1 : U) ⊗ₜ[k] (1 : k))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tens_tmul, orb_unitAct_one,
        orb_reg_one] at this
      simpa [LinearMap.lTensor] using this
  · rintro ⟨h1, h2⟩ V _ _ ρ
    refine ⟨fun u => TensorProduct.ext' fun c v => ?_, fun u => TensorProduct.ext' fun v c => ?_⟩
    · have hu := LinearMap.congr_fun h1 u
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
        AlgHom.toLinearMap_apply] at hu
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tens_tmul]
      conv_rhs => rw [← hu]
      induction Δ u using TensorProduct.inductionOn with
      | tmul a b => simp [unitAct, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
          mul_comm (e a) c, mul_smul]
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    · have hu := LinearMap.congr_fun h2 u
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
        AlgHom.toLinearMap_apply] at hu
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tens_tmul]
      conv_rhs => rw [← hu]
      induction Δ u using TensorProduct.inductionOn with
      | tmul a b => simp [unitAct, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
          mul_comm (e b) c, mul_smul]
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- Page 120: the unit datum is « uniquement déterminée, si elle existe »: two counits of the
same diagonal agree. -/
@[montpellier "10, 120"]
theorem counit_unique (Δ : U →ₐ[k] U ⊗[k] U) (e e' : U →ₐ[k] k)
    (he : (TensorProduct.lid k U).toLinearMap ∘ₗ e.toLinearMap.rTensor U ∘ₗ Δ.toLinearMap =
      LinearMap.id)
    (he' : (TensorProduct.rid k U).toLinearMap ∘ₗ e'.toLinearMap.lTensor U ∘ₗ Δ.toLinearMap =
      LinearMap.id) : e = e' := by
  have key : ∀ t : U ⊗[k] U,
      e ((TensorProduct.rid k U) (e'.toLinearMap.lTensor U t)) =
        e' ((TensorProduct.lid k U) (e.toLinearMap.rTensor U t)) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [mul_comm]
    | add s t hs ht => simp only [map_add, hs, ht]
  ext u
  have h1 := LinearMap.congr_fun he u
  have h2 := LinearMap.congr_fun he' u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
    AlgHom.toLinearMap_apply] at h1 h2
  calc e u = e ((TensorProduct.rid k U) (e'.toLinearMap.lTensor U (Δ u))) := by rw [h2]
    _ = e' ((TensorProduct.lid k U) (e.toLinearMap.rTensor U (Δ u))) := key _
    _ = e' u := by rw [h1]

/-- Page 120, c): the flip `V ⊗ W ≃ W ⊗ V` of vector spaces is `U`-linear for all modules iff the
diagonal is cocommutative (dually: `A` is commutative). -/
@[montpellier "10, 120"]
theorem comm_intertwines_iff (Δ : U →ₐ[k] U ⊗[k] U) :
    (∀ (V W : Type u) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
        (ρ : U →ₐ[k] Module.End k V) (σ : U →ₐ[k] Module.End k W),
        Intertwines (tens Δ ρ σ) (tens Δ σ ρ) (TensorProduct.comm k V W).toLinearMap) ↔
      (TensorProduct.comm k U U).toLinearMap ∘ₗ Δ.toLinearMap = Δ.toLinearMap := by
  constructor
  · intro h
    ext u
    have := LinearMap.congr_fun (h U U reg reg u) ((1 : U) ⊗ₜ[k] (1 : U))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
      tens_reg_one] at this
    simpa using this
  · intro h V W _ _ _ _ ρ σ u
    refine TensorProduct.ext' fun v w => ?_
    have hu := LinearMap.congr_fun h u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply] at hu
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
      tens_tmul]
    conv_rhs => rw [← hu]
    rw [TensorProduct.map_comm]

/-- Margin of page 120, and page 122 (9): an element `g ∈ U` acts on every `V ⊗ W` as `g ⊗ g`
(an endomorphism of the fibre functor compatible with `c = id`) iff `Δ g = g ⊗ g`; no
hypothesis on `Δ` (« indépendamment » of the constraints). -/
@[montpellier "10, 120"]
theorem acts_monoidally_iff (Δ : U →ₐ[k] U ⊗[k] U) (g : U) :
    (∀ (V W : Type u) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
        (ρ : U →ₐ[k] Module.End k V) (σ : U →ₐ[k] Module.End k W),
        tens Δ ρ σ g = TensorProduct.map (ρ g) (σ g)) ↔ Δ g = g ⊗ₜ[k] g := by
  constructor
  · intro h
    have := LinearMap.congr_fun (h U U reg reg) ((1 : U) ⊗ₜ[k] (1 : U))
    rw [tens_reg_one] at this
    simpa using this
  · intro h V W _ _ _ _ ρ σ
    refine TensorProduct.ext' fun v w => ?_
    rw [tens_tmul, h]
    simp

/-- Margin of page 120: such a `g` respects the unit object iff `e g = 1`. -/
@[montpellier "10, 120"]
theorem unitAct_eq_one_iff (e : U →ₐ[k] k) (g : U) : unitAct e g = 1 ↔ e g = 1 := by
  constructor
  · intro h
    have := LinearMap.congr_fun h 1
    simpa [unitAct, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one] using this
  · intro h
    simp [unitAct, h]

/-- Page 168: if `Δ s = s ⊗ s`, `e` is a counit and `s` is invertible, then `e s = 1`. As on the
page: `e(s)² = e(s)`, and `e(s)` is invertible. -/
@[montpellier "10, 168"]
theorem counit_eq_one_of_isUnit (Δ : U →ₐ[k] U ⊗[k] U) (e : U →ₐ[k] k)
    (he : (TensorProduct.lid k U).toLinearMap ∘ₗ e.toLinearMap.rTensor U ∘ₗ Δ.toLinearMap =
      LinearMap.id) {s : U} (hs : Δ s = s ⊗ₜ[k] s) (hu : IsUnit s) : e s = 1 := by
  have h1 := LinearMap.congr_fun he s
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, hs, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h1
  have hsq : e s * e s = e s := by
    have := congrArg e h1
    rwa [map_smul, smul_eq_mul] at this
  have hunit : IsUnit (e s) := hu.map e
  calc e s = (e s * e s) * (hunit.unit⁻¹ : kˣ) := by
        rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
    _ = 1 := by rw [hsq, IsUnit.mul_val_inv]

/-- Page 166: an algebra map `φ : U' → U` (a functor of restriction `k^U → k^{U'}`) is compatible
with the tensor products for all modules iff `φ` is compatible with the diagonals,
`(φ ⊗ φ) ∘ Δ' = Δ ∘ φ` (« il faut et il suffit »). -/
@[montpellier "10, 166"]
theorem restrict_tens_iff {U' : Type*} [Ring U'] [Algebra k U'] (Δ' : U' →ₐ[k] U' ⊗[k] U')
    (Δ : U →ₐ[k] U ⊗[k] U) (φ : U' →ₐ[k] U) :
    (∀ (V W : Type u) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
        (ρ : U →ₐ[k] Module.End k V) (σ : U →ₐ[k] Module.End k W),
        tens Δ' (ρ.comp φ) (σ.comp φ) = (tens Δ ρ σ).comp φ) ↔
      TensorProduct.map φ.toLinearMap φ.toLinearMap ∘ₗ Δ'.toLinearMap =
        Δ.toLinearMap ∘ₗ φ.toLinearMap := by
  have horb : ∀ {V : Type u} [AddCommGroup V] [Module k V] (ρ : U →ₐ[k] Module.End k V) (v : V),
      orb (ρ.comp φ) v = orb ρ v ∘ₗ φ.toLinearMap := fun _ _ => rfl
  constructor
  · intro h
    ext u
    have := LinearMap.congr_fun (AlgHom.congr_fun (h U U reg reg) u) ((1 : U) ⊗ₜ[k] (1 : U))
    rw [tens_tmul, AlgHom.comp_apply, tens_reg_one] at this
    simp only [horb, orb_reg_one, LinearMap.id_comp] at this
    simpa using this
  · intro h V W _ _ _ _ ρ σ
    ext u : 1
    refine TensorProduct.ext' fun v w => ?_
    have hu := LinearMap.congr_fun h u
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hu
    rw [AlgHom.comp_apply, tens_tmul, tens_tmul, horb, horb, ← TensorProduct.map_map, hu]

section Dual

variable {K : Type*} [Field K] {H : Type u} [Ring H] [Algebra K H]
variable {E : Type*} [AddCommGroup E] [Module K E]

/-- His `∨`, an anti-automorphism `S : H → Hᵒᵖ`, read as a linear map `H → H`. -/
def antipodeLin (S : H →ₐ[K] Hᵐᵒᵖ) : H →ₗ[K] H :=
  (MulOpposite.opLinearEquiv K).symm.toLinearMap ∘ₗ S.toLinearMap

/-- The dual module `E'` (pp. 160, 165): `u` acts on `E'` by the transpose of `S u`. -/
noncomputable def dualAct (S : H →ₐ[K] Hᵐᵒᵖ) (ρ : H →ₐ[K] Module.End K E) :
    H →ₐ[K] Module.End K (Module.Dual K E) :=
  AlgHom.ofLinearMap (Module.Dual.transpose (R := K) ∘ₗ ρ.toLinearMap ∘ₗ antipodeLin S)
    (by ext f v; simp [antipodeLin, Module.Dual.transpose])
    (by
      intro a b
      ext f v
      simp [antipodeLin, Module.Dual.transpose])

lemma contract_map_orb (S : H →ₐ[K] Hᵐᵒᵖ) (ρ : H →ₐ[K] Module.End K E)
    (f : Module.Dual K E) (v : E) :
    contractLeft K E ∘ₗ TensorProduct.map (orb (dualAct S ρ) f) (orb ρ v) =
      (f ∘ₗ orb ρ v) ∘ₗ LinearMap.mul' K H ∘ₗ (antipodeLin S).rTensor H := by
  refine TensorProduct.ext' fun a b => ?_
  simp [dualAct, antipodeLin, Module.Dual.transpose, contractLeft]

/-- Page 166 (« compatibilité combinée de `ε`, `∨`, `Δ` »): the evaluation `E' ⊗ E → K` is
`H`-linear for every module `E` (with `K` the unit object of augmentation `e`) iff
`μ ∘ (∨ ⊗ 1) ∘ Δ = η ∘ e` — the antipode axiom. The page writes `P(∨ ⊗ 1)Δ = 1`: read `1` as
`η ∘ e`, the unit of the convolution algebra, which is how p. 168 uses it (`š s = 1` for
`s ∈ G`). -/
@[montpellier "10, 166"]
theorem contract_intertwines_iff (Δ : H →ₐ[K] H ⊗[K] H) (e : H →ₐ[K] K) (S : H →ₐ[K] Hᵐᵒᵖ) :
    (∀ (E : Type u) [AddCommGroup E] [Module K E] (ρ : H →ₐ[K] Module.End K E),
        Intertwines (tens Δ (dualAct S ρ) ρ) (unitAct e) (contractLeft K E)) ↔
      LinearMap.mul' K H ∘ₗ (antipodeLin S).rTensor H ∘ₗ Δ.toLinearMap =
        Algebra.linearMap K H ∘ₗ e.toLinearMap := by
  constructor
  · intro h
    ext u
    have key : ∀ φ : Module.Dual K H,
        φ (LinearMap.mul' K H ((antipodeLin S).rTensor H (Δ u)) - algebraMap K H (e u)) = 0 := by
      intro φ
      have := LinearMap.congr_fun (h H reg u) (φ ⊗ₜ[K] (1 : H))
      simp only [LinearMap.comp_apply, tens_tmul] at this
      rw [← LinearMap.comp_apply (contractLeft K H), contract_map_orb] at this
      simp [unitAct, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, contractLeft] at this
      simp [this, Algebra.algebraMap_eq_smul_one]
    have := (Module.forall_dual_apply_eq_zero_iff K _).mp key
    simpa [sub_eq_zero] using this
  · intro h E _ _ ρ u
    refine TensorProduct.ext' fun f v => ?_
    have hu := LinearMap.congr_fun h u
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply] at hu
    simp only [LinearMap.comp_apply, tens_tmul]
    rw [← LinearMap.comp_apply (contractLeft K E), contract_map_orb]
    simp only [LinearMap.comp_apply, hu, orb_apply, AlgHom.commutes]
    simp [unitAct, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, contractLeft]

end Dual

/-- Page 168, the boxed « Conclusion », at the level of an algebra `U`: if the invertible `s`
with `Δ s = s ⊗ s` span `U` (« `G` total dans `U` »; here the span is all of `U`, not dense), a
linear `S` with `μ ∘ (S ⊗ 1) ∘ Δ = η ∘ e` is unique: on `G` the equation gives `S s · s = e s = 1`
(`counit_eq_one_of_isUnit`), so `S s = s⁻¹`. -/
@[montpellier "10, 168"]
theorem antipode_unique_of_total {K : Type*} [Field K] {H : Type*} [Ring H] [Algebra K H]
    (Δ : H →ₐ[K] H ⊗[K] H) (e : H →ₐ[K] K)
    (he : (TensorProduct.lid K H).toLinearMap ∘ₗ e.toLinearMap.rTensor H ∘ₗ Δ.toLinearMap =
      LinearMap.id)
    (hG : Submodule.span K {s : H | IsUnit s ∧ Δ s = s ⊗ₜ[K] s} = ⊤) (S S' : H →ₗ[K] H)
    (hS : LinearMap.mul' K H ∘ₗ S.rTensor H ∘ₗ Δ.toLinearMap =
      Algebra.linearMap K H ∘ₗ e.toLinearMap)
    (hS' : LinearMap.mul' K H ∘ₗ S'.rTensor H ∘ₗ Δ.toLinearMap =
      Algebra.linearMap K H ∘ₗ e.toLinearMap) : S = S' := by
  refine LinearMap.ext_on hG fun s ⟨hu, hs⟩ => ?_
  have he1 := counit_eq_one_of_isUnit Δ e he hs hu
  have h1 := LinearMap.congr_fun hS s
  have h2 := LinearMap.congr_fun hS' s
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hs, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, Algebra.linearMap_apply, he1, map_one] at h1 h2
  obtain ⟨u, rfl⟩ := hu
  calc S u = S u * u * u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = S' u * u * u⁻¹ := by rw [h1, h2]
    _ = S' u := by rw [mul_assoc, Units.mul_inv, mul_one]

end Grothendieck.Folder10.Dictionary
