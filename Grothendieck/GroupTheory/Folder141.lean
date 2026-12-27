/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 141, pages 11 and 15: complex conjugation on `π⁺`, and bitorsors

Page 11 of folder 141 (a folder of loose sheets next to *La Longue Marche*) writes, under the
generators `ρ₀, ρ₁, ρ_∞` of `π⁺`, the substitution `ρ₀ ↦ ρ₀⁻¹`, `ρ_∞ ↦ ρ_∞⁻¹`, `ρ₁ ↦ ρ_∞ρ₀`,
which is how complex conjugation acts on `π₁(ℙ¹ ∖ {0, 1, ∞})` for a real base point and
loops chosen symmetrically (the page does not say so in words). With the relation
`ρ_∞ρ₁ρ₀ = 1`, `π⁺` is free on `ρ₀`, `ρ_∞`, and the substitution is an involutive
automorphism.

## Main results

* `conj`: the endomorphism of the free group on `ρ₀`, `ρ_∞` with `ρ₀ ↦ ρ₀⁻¹`, `ρ_∞ ↦ ρ_∞⁻¹`;
* `conj_rho1`: it sends `ρ₁ = ρ_∞⁻¹ρ₀⁻¹` to `ρ_∞ρ₀`; `conj_relation`: it respects
  `ρ_∞ρ₁ρ₀ = 1`;
* `conj_conj`, `conjEquiv`: it is an involution, hence an automorphism.
* Page 15, bitorsors (`IsBitorsor`): a point `x` of a `(π′, π)`-bitorsor gives an isomorphism
  `φₓ : π′ ≃ π` (`phiEquiv`); changing `x` to `xh` composes it with `int(h⁻¹)`
  (`phi_op_smul`), and a morphism of bitorsors does not change it (`phi_map`), so a bitorsor
  defines a class in `Isomext(π′, π) = Isom(π′, π)/Int(π)`; its automorphisms are the
  translations by the centre of `π` (`aut_eq_center`).

## Not formalised

On page 15, the surjectivity of `π₀(Bit(π′, π)) → Isomext(π′, π)` (the bitorsor attached to an
isomorphism) and the composition `F_Y ∘ F_X = F_{Y ∧ X}` of the functors `Ens(π) → Ens(π′)` are in
`Folder141Bitorsors` (`isomextEquiv`, `tensComp`).

The identification of `π⁺` with the topological fundamental group of `ℙ¹(ℂ) ∖ {0, 1, ∞}` and of
the substitution with the action of complex conjugation. The index formula `d′ − 1 = n(d − 1)`
written above it on the same page (Schreier's formula) is in `Folder141Schreier`
(`schreier_formula`), from Tau Ceti; its topological reading, through coverings of a bouquet of
circles, is not formalised.

## References

* A. Grothendieck, cote 141, pp. 11, 15; `transcripts/141/batch-01.fr.tex`;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder141

/-- `π⁺`, free on `ρ₀` (`false`) and `ρ_∞` (`true`). -/
abbrev PiPlus : Type := FreeGroup Bool

/-- `ρ₀`. -/
def rho0 : PiPlus := FreeGroup.of false

/-- `ρ_∞`. -/
def rhoInf : PiPlus := FreeGroup.of true

/-- `ρ₁`, defined by `ρ_∞ρ₁ρ₀ = 1`. -/
def rho1 : PiPlus := rhoInf⁻¹ * rho0⁻¹

lemma relation : rhoInf * rho1 * rho0 = 1 := by
  simp [rho1]

/-- The substitution of page 11: `ρ₀ ↦ ρ₀⁻¹`, `ρ_∞ ↦ ρ_∞⁻¹`. -/
@[montpellier "141, 11"]
def conj : PiPlus →* PiPlus := FreeGroup.lift fun b => (FreeGroup.of b)⁻¹

@[montpellier "141, 11"]
theorem conj_rho0 : conj rho0 = rho0⁻¹ := by simp [conj, rho0]

@[montpellier "141, 11"]
theorem conj_rhoInf : conj rhoInf = rhoInf⁻¹ := by simp [conj, rhoInf]

/-- `ρ₁ ↦ ρ_∞ρ₀`. -/
@[montpellier "141, 11"]
theorem conj_rho1 : conj rho1 = rhoInf * rho0 := by
  simp [rho1, conj_rho0, conj_rhoInf]

/-- The substitution respects the relation `ρ_∞ρ₁ρ₀ = 1`. -/
@[montpellier "141, 11"]
theorem conj_relation : conj rhoInf * conj rho1 * conj rho0 = 1 := by
  rw [← map_mul, ← map_mul, relation, map_one]

/-- The substitution is an involution. -/
@[montpellier "141, 11"]
theorem conj_conj : conj.comp conj = MonoidHom.id PiPlus := by
  ext b
  simp [conj]

/-- The substitution as an automorphism of `π⁺`. -/
@[montpellier "141, 11"]
def conjEquiv : PiPlus ≃* PiPlus :=
  MonoidHom.toMulEquiv conj conj conj_conj conj_conj

/-! ## Page 15: bitorsors -/

section Bitorsor

open MulOpposite

variable {G' G X : Type*} [Group G'] [Group G] [MulAction G' X] [MulAction Gᵐᵒᵖ X]

/-- A `(G′, G)`-bitorsor: commuting left `G′`- and right `G`-actions, both free and
transitive. -/
@[montpellier "141, 15"]
structure IsBitorsor (G' G X : Type*) [Group G'] [Group G] [MulAction G' X]
    [MulAction Gᵐᵒᵖ X] : Prop where
  right : ∀ x y : X, ∃! g : G, op g • x = y
  left : ∀ x y : X, ∃! g' : G', g' • x = y

/-- For a point `x` of a bitorsor, `φₓ(g′)` is the `g` with `g′x = xg`. -/
noncomputable def phi (hX : IsBitorsor G' G X) (x : X) (g' : G') : G :=
  (hX.right x (g' • x)).exists.choose

lemma phi_spec (hX : IsBitorsor G' G X) (x : X) (g' : G') : op (phi hX x g') • x = g' • x :=
  (hX.right x (g' • x)).exists.choose_spec

lemma phi_unique (hX : IsBitorsor G' G X) {x : X} {g' : G'} {g : G} (h : op g • x = g' • x) :
    phi hX x g' = g :=
  (hX.right x (g' • x)).unique (phi_spec hX x g') h

lemma op_smul_op_smul (a b : G) (x : X) : op b • op a • x = op (a * b) • x := by
  rw [smul_smul, op_mul]

/-- `φₓ` is a group isomorphism `G′ ≃ G`: a pointed bitorsor defines an element of
`Isom(G′, G)`. -/
@[montpellier "141, 15"]
noncomputable def phiEquiv [SMulCommClass G' Gᵐᵒᵖ X] (hX : IsBitorsor G' G X) (x : X) :
    G' ≃* G :=
  MulEquiv.ofBijective
    ({ toFun := phi hX x
       map_one' := phi_unique hX (by simp)
       map_mul' := fun a b => phi_unique hX (by
         rw [← op_smul_op_smul, phi_spec, ← smul_comm, phi_spec, mul_smul]) } : G' →* G)
    ⟨fun a b hab => by
      have ha := phi_spec hX x a
      have hb := phi_spec hX x b
      change phi hX x a = phi hX x b at hab
      rw [hab] at ha
      exact (hX.left x (b • x)).unique (ha.symm.trans hb) rfl,
     fun g => by
      obtain ⟨g', hg', -⟩ := hX.left x (op g • x)
      exact ⟨g', phi_unique hX hg'.symm⟩⟩

@[simp] lemma phiEquiv_apply [SMulCommClass G' Gᵐᵒᵖ X] (hX : IsBitorsor G' G X) (x : X)
    (g' : G') : phiEquiv hX x g' = phi hX x g' := rfl

/-- Changing the point from `x` to `xh` changes `φ` by the inner automorphism `int(h⁻¹)`: the
class of `φₓ` in `Isomext(G′, G) = Isom(G′, G)/Int(G)` depends only on the bitorsor. -/
@[montpellier "141, 15"]
theorem phi_op_smul [SMulCommClass G' Gᵐᵒᵖ X] (hX : IsBitorsor G' G X) (x : X) (h : G)
    (g' : G') :
    phi hX (op h • x) g' = h⁻¹ * phi hX x g' * h := by
  apply phi_unique
  rw [op_smul_op_smul, smul_comm, ← phi_spec hX x g', op_smul_op_smul]
  congr 2
  group

/-- A morphism of bitorsors does not change `φ`: isomorphic bitorsors have the same class in
`Isomext(G′, G)`. -/
@[montpellier "141, 15"]
theorem phi_map {Y : Type*} [MulAction G' Y] [MulAction Gᵐᵒᵖ Y] (hX : IsBitorsor G' G X)
    (hY : IsBitorsor G' G Y) (f : X → Y) (hf' : ∀ (g' : G') x, f (g' • x) = g' • f x)
    (hf : ∀ (g : G) x, f (op g • x) = op g • f x) (x : X) (g' : G') :
    phi hY (f x) g' = phi hX x g' :=
  phi_unique hY (by rw [← hf, phi_spec, hf'])

/-- The automorphisms of a bitorsor are the right translations by the centre of `G`. -/
@[montpellier "141, 15"]
theorem aut_eq_center [SMulCommClass G' Gᵐᵒᵖ X] (hX : IsBitorsor G' G X) (f : X → X)
    (hf' : ∀ (g' : G') x, f (g' • x) = g' • f x)
    (hf : ∀ (g : G) x, f (op g • x) = op g • f x) (x : X) :
    ∃ c ∈ Subgroup.center G, ∀ y, f y = op c • y := by
  obtain ⟨c, hc, -⟩ := hX.right x (f x)
  have hcomm : ∀ g : G, c * g = g * c := by
    intro g
    obtain ⟨g', rfl⟩ := (phiEquiv hX x).surjective g
    rw [phiEquiv_apply]
    have e1 : f (g' • x) = op (phi hX x g' * c) • x := by
      rw [hf', ← hc, smul_comm, ← phi_spec hX x g', op_smul_op_smul]
    have e2 : f (g' • x) = op (c * phi hX x g') • x := by
      rw [← phi_spec hX x g', hf, ← hc, op_smul_op_smul]
    exact (hX.right x _).unique rfl (e1.symm.trans e2)
  refine ⟨c, Subgroup.mem_center_iff.2 fun g => (hcomm g).symm, fun y => ?_⟩
  obtain ⟨g, rfl, -⟩ := hX.right x y
  rw [hf, ← hc, op_smul_op_smul, op_smul_op_smul, hcomm]

end Bitorsor

end Grothendieck.Folder141
