/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Flags
public import Grothendieck.NumberTheory.Folder78Polygons
import Grothendieck.Attr

/-!
# Folder 78, pages 80–85: regular realisations of `Π_∞` and the reduction to `(α, β)`

Page 80 of folder 78 (transcription `transcripts/78/batch-04.fr.tex`) describes the regular
geometric realisations of the infinite polygon `Π_∞` in an affine plane `E` by triples
`(σ₀, σ₁, s₀)`: two affine involutions, `σ₁ s₀ = s₀`, and `s₀`, `s₁ = σ₀ s₀`, `s₋₁ = σ₁ s₁`
an affine frame. Pages 81–83 (`batch-05.fr.tex`) take that frame as coordinates, (15), find
`σ₀ (x, y) = (1 − x + α y, (1 + β) y)` (18) and `σ₁ (x, y) = (y, x)` (21), where
`σ₀ s₋₁ = s₂ = s₀ + (1 + α) e₁ + (1 + β) e₂` (16), and state the Proposition of p. 83: the
regular realisations « sont en corr. 1-1 » with the pairs `(α, β)` such that
`αβ = (β + 2)β = 0` (22). This is the reduction on which the earlier drafts (pp. 2–33) and the
universal coordinates of `Folder78`, `Folder78Polygons` and `Folder78Faithful` rest.

Here a realisation is the triple of p. 80 (`IsRealisation`), with c) in the form of (15):
`E` is a plane and `e₁ = s₁ − s₀`, `e₂ = s₋₁ − s₀` are independent. `HasCoords σ₀ σ₁ s₀ α β`
says that some affine isomorphism `E ≅ k²` sends `s₀` to `(0, 0)` and `σ₀`, `σ₁` to (18), (21).
Page numbers are those of the archive (our transcription).

## Main results

* `frameEquiv` (p. 81, (15)): the coordinates `s₀ + x e₁ + y e₂ ↦ (x, y)`;
  `IsRealisation.frameEquiv_conj` (pp. 81–83, (16)–(21)): in them `σ₀`, `σ₁` are (18), (21).
* `prop83` (p. 83, Proposition): a realisation has coordinates of a unique type `(α, β)`, and
  `(α, β)` satisfies (22); `iso_iff`: two realisations are isomorphic iff their types agree;
  `universal`: every `(α, β)` satisfying (22) is the type of a realisation, on `k²`.
* For realisations of `Π_∞` (p. 31, Remarque: Props 1–4 extend to the `∞`-polygons):
  `IsRealisation.zpow_eq_one_iff` (p. 22, Prop 4 (a): a rotation `uⁿ`, `u = σ₀σ₁`, is the
  identity iff it fixes `s₀`), `IsRealisation.zpow_mul_ne_one` (p. 24, Cor 1: no reflection
  acts trivially), `IsRealisation.rigid` (pp. 32–33, NB: a realisation has no automorphism but
  the identity).

## Regular polygons

For a finite regular polygon `IsRegular k φ u` of `Folder78Flags` (p. 2) and a vertex `s`, the
affinities extending the reflections fixing `s` and the edge `{s, u s}` form a realisation
(`IsRegular.isRealisation`), so the Proposition applies:

* `IsRegular.exists_coords` (p. 83): in the frame `(s, u s, u⁻¹ s)`, `u` and its extension act
  as `σ₀ σ₁ : (x, y) ↦ (1 − y + α x, (1 + β) x)` with (22), and the polygon is unimodular iff
  `β = 0` (pp. 2–3; the determinant is `1 + β`, (24), `det_of_conj`).
* `IsRegular.unimodular_vertex` (pp. 85, 111–112): a unimodular polygon has the vertices
  `s_n = u_αⁿ (0, 0)` of `Folder78`, its number `N` of vertices is the exact order of `u_α`
  (`F_m(α) = 0 ⟺ N ∣ m`, the Scholie of p. 31), and the extension of `u` has a unique fixed
  point (the centre, pp. 18–19, 87) iff `α ≠ 2`.
* `IsRegular.card_of_not_unimodular` (p. 3, « sauf »): a polygon that is not unimodular is the
  improper one of p. 85, in characteristic `p` an odd prime, with `2p` vertices.

## See also

The passage of pp. 74–80 from the realisations `(φ_G, φ_S, φ_A)` of `Π_∞` to the triples, the
Lemme of p. 79, the commutants of Prop 3 (pp. 18–19) and the reflections of pp. 2–3 are in
`Folder78Programme`.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 2–3, 18–33, 79–87, 111–112.
-/

@[expose] public section

namespace Grothendieck.Folder78Realisations

open Grothendieck.Folder78Flags

/-! ## Affine maps of `k²` -/

section Plane

variable {k : Type*} [Field k]

/-- An affine map of `k²` in terms of its values at `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
theorem affine_apply (f : (k × k) →ᵃ[k] (k × k)) (q : k × k) :
    f q = f (0, 0) + q.1 • (f (1, 0) - f (0, 0)) + q.2 • (f (0, 1) - f (0, 0)) := by
  have h : ∀ p : k × k, f p - f (0, 0) = f.linear p := fun p => by
    rw [← vsub_eq_sub, ← f.linear_apply_vsub, vsub_eq_sub, Prod.mk_zero_zero, sub_zero]
  have hq : q = q.1 • ((1 : k), (0 : k)) + q.2 • ((0 : k), (1 : k)) := by
    ext <;> simp
  calc f q = f (0, 0) + f.linear q := by rw [← h]; abel
    _ = f (0, 0) + f.linear (q.1 • ((1 : k), (0 : k)) + q.2 • ((0 : k), (1 : k))) := by
      rw [← hq]
    _ = _ := by rw [map_add, map_smul, map_smul, ← h, ← h, add_assoc]

/-- The affine map `σ₀ (x, y) = (1 − x + α y, (1 + β) y)` of (18). -/
def σ0Aff (α β : k) : (k × k) →ᵃ[k] (k × k) where
  toFun := Folder78Polygons.σ0 α β
  linear :=
    { toFun := fun v => (-v.1 + α * v.2, (1 + β) * v.2)
      map_add' := fun v w => by
        simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
        constructor <;> ring
      map_smul' := fun c v => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Prod.smul_mk,
          Prod.mk.injEq]
        constructor <;> ring }
  map_vadd' p v := by
    simp only [Folder78Polygons.σ0, vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add,
      Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring

theorem σ0Aff_apply (α β : k) (q : k × k) : σ0Aff α β q = Folder78Polygons.σ0 α β q := rfl

/-- Under (22), `σ₀` is an affine involution of `k²`. -/
noncomputable def σ0Equiv (α β : k) (h : α * β = 0 ∧ β * (β + 2) = 0) : (k × k) ≃ᵃ[k] (k × k) :=
  AffineEquiv.ofBijective (φ := σ0Aff α β)
    (Function.Involutive.bijective ((Folder78Polygons.σ0_sq_iff α β).2 h))

theorem σ0Equiv_apply (α β : k) (h : α * β = 0 ∧ β * (β + 2) = 0) (q : k × k) :
    σ0Equiv α β h q = Folder78Polygons.σ0 α β q := rfl

/-- The swap `σ₁ (x, y) = (y, x)` of (21), as an affinity. -/
def σ1Equiv : (k × k) ≃ᵃ[k] (k × k) := (LinearEquiv.prodComm k k k).toAffineEquiv

theorem σ1Equiv_apply (q : k × k) : (σ1Equiv : (k × k) ≃ᵃ[k] (k × k)) q =
    Folder78Polygons.σ1 q := rfl

end Plane

/-! ## The frame `(s₀, s₁, s₋₁)` (p. 81) -/

section Frame

variable {k : Type*} {V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- Three affinely independent points give the pair `(s₁ − s₀, s₋₁ − s₀)`, linearly
independent. -/
theorem linearIndependent_of_affineIndependent {a b c : P}
    (h : AffineIndependent k ![a, b, c]) : LinearIndependent k ![b -ᵥ a, c -ᵥ a] := by
  rw [affineIndependent_iff_linearIndependent_vsub k _ (0 : Fin 3)] at h
  have h2 := h.comp (fun i : Fin 2 => (⟨i.succ, Fin.succ_ne_zero i⟩ : {x : Fin 3 // x ≠ 0}))
    (fun i j hij => Fin.succ_injective _ (congrArg Subtype.val hij))
  convert h2 using 1
  ext i
  fin_cases i <;> rfl

/-- **Page 81, (15).** The coordinates attached to the frame: if `e₁ = s₁ − s₀`, `e₂ = s₋₁ − s₀`
form a basis of the plane `V`, the affine isomorphism `E ≅ k²`,
`s₀ + x e₁ + y e₂ ↦ (x, y)`. -/
noncomputable def frameEquiv (hV : Module.finrank k V = 2) {a b c : P}
    (h : LinearIndependent k ![b -ᵥ a, c -ᵥ a]) : P ≃ᵃ[k] k × k :=
  (AffineEquiv.vaddConst k a).symm.trans
    ((basisOfLinearIndependentOfCardEqFinrank h (by rw [Fintype.card_fin, hV])).equivFun.trans
      (LinearEquiv.finTwoArrow k k)).toAffineEquiv

theorem frameEquiv_apply (hV : Module.finrank k V = 2) {a b c : P}
    (h : LinearIndependent k ![b -ᵥ a, c -ᵥ a]) (x : P) :
    frameEquiv hV h x = ((basisOfLinearIndependentOfCardEqFinrank h
      (by rw [Fintype.card_fin, hV])).equivFun (x -ᵥ a) 0,
      (basisOfLinearIndependentOfCardEqFinrank h
      (by rw [Fintype.card_fin, hV])).equivFun (x -ᵥ a) 1) := rfl

theorem frameEquiv_frame (hV : Module.finrank k V = 2) {a b c : P}
    (h : LinearIndependent k ![b -ᵥ a, c -ᵥ a]) :
    frameEquiv hV h a = (0, 0) ∧ frameEquiv hV h b = (1, 0) ∧ frameEquiv hV h c = (0, 1) := by
  set B := basisOfLinearIndependentOfCardEqFinrank h (by rw [Fintype.card_fin, hV])
  have hB : ⇑B = ![b -ᵥ a, c -ᵥ a] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have e0 : ∀ j, B.equivFun (b -ᵥ a) j = if 0 = j then 1 else 0 := fun j => by
    rw [show b -ᵥ a = B 0 by rw [hB]; rfl, B.equivFun_self]
  have e1 : ∀ j, B.equivFun (c -ᵥ a) j = if 1 = j then 1 else 0 := fun j => by
    rw [show c -ᵥ a = B 1 by rw [hB]; rfl, B.equivFun_self]
  refine ⟨?_, ?_, ?_⟩
  · change (B.equivFun (a -ᵥ a) 0, B.equivFun (a -ᵥ a) 1) = (0, 0)
    simp
  · change (B.equivFun (b -ᵥ a) 0, B.equivFun (b -ᵥ a) 1) = (1, 0)
    simp [e0]
  · change (B.equivFun (c -ᵥ a) 0, B.equivFun (c -ᵥ a) 1) = (0, 1)
    simp [e1]

/-- An affinity of a plane fixing three points `a, b, c` with `b − a`, `c − a` independent is the
identity. -/
theorem eq_refl_of_frame (hV : Module.finrank k V = 2) {a b c : P}
    (h : LinearIndependent k ![b -ᵥ a, c -ᵥ a]) {f : P ≃ᵃ[k] P} (ha : f a = a) (hb : f b = b)
    (hc : f c = c) : f = AffineEquiv.refl k P := by
  set e := frameEquiv hV h
  obtain ⟨e0, e1, e2⟩ := frameEquiv_frame hV h
  have key : ((e.symm.trans f).trans e).toAffineMap = (AffineEquiv.refl k (k × k)).toAffineMap := by
    apply Folder78.affine_eq_of_frame <;>
      simp only [AffineEquiv.coe_toAffineMap, AffineEquiv.trans_apply, AffineEquiv.refl_apply]
    · rw [← e0, e.symm_apply_apply, ha]
    · rw [← e1, e.symm_apply_apply, hb]
    · rw [← e2, e.symm_apply_apply, hc]
  ext x
  have := congrArg (fun g : (k × k) →ᵃ[k] (k × k) => e.symm (g (e x))) key
  simpa only [AffineEquiv.coe_toAffineMap, AffineEquiv.trans_apply, AffineEquiv.symm_apply_apply,
    AffineEquiv.refl_apply] using this

end Frame

/-! ## Regular realisations of `Π_∞` (p. 80) and their invariant `(α, β)` (p. 83) -/

section Realisation

open Folder78Polygons

variable {k : Type*} {V P V' P' : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  [AddCommGroup V'] [Module k V'] [AddTorsor V' P']

/-- **Page 80, Proposition.** A regular geometric realisation of `Π_∞` in the affine plane `E`,
in the form of the page: a triple `(σ₀, σ₁, s₀)`, `σ₀, σ₁ ∈ Aff(E)`, `s₀ ∈ E`, with a)
`σ₀² = σ₁² = id`, b) `σ₁ s₀ = s₀`, c) `s₀`, `s₁ = σ₀ s₀`, `s₋₁ = σ₁ s₁` an affine frame of `E`
(here: `E` is a plane and `e₁ = s₁ − s₀`, `e₂ = s₋₁ − s₀` are independent, (15)). The
representation of `D_∞` is `σ₀ ↦ σ₀`, `σ₁ ↦ σ₁` (11), the vertices `s_n = uⁿ s₀`,
`u = σ₀ σ₁` (12), (14). -/
structure IsRealisation (σ₀ σ₁ : P ≃ᵃ[k] P) (s₀ : P) : Prop where
  plane : Module.finrank k V = 2
  invol₀ : ∀ x, σ₀ (σ₀ x) = x
  invol₁ : ∀ x, σ₁ (σ₁ x) = x
  fix : σ₁ s₀ = s₀
  frame : LinearIndependent k ![σ₀ s₀ -ᵥ s₀, σ₁ (σ₀ s₀) -ᵥ s₀]

/-- Coordinates of type `(α, β)` (p. 81–83): an affine isomorphism `E ≅ k²` sending `s₀` to
`(0, 0)` and `σ₀`, `σ₁` to `σ₀ (x, y) = (1 − x + α y, (1 + β) y)` (18) and `σ₁ (x, y) = (y, x)`
(21). -/
def HasCoords (σ₀ σ₁ : P ≃ᵃ[k] P) (s₀ : P) (α β : k) : Prop :=
  ∃ e : P ≃ᵃ[k] k × k, e s₀ = (0, 0) ∧ (∀ x, e (σ₀ x) = σ0 α β (e x)) ∧
    ∀ x, e (σ₁ x) = σ1 (e x)

/-- An isomorphism of realisations: an affinity carrying `s₀` to `s₀'` and `σᵢ` to `σᵢ'`. -/
def IsIso (f : P ≃ᵃ[k] P') (σ₀ σ₁ : P ≃ᵃ[k] P) (s₀ : P) (σ₀' σ₁' : P' ≃ᵃ[k] P') (s₀' : P') :
    Prop :=
  f s₀ = s₀' ∧ (∀ x, f (σ₀ x) = σ₀' (f x)) ∧ ∀ x, f (σ₁ x) = σ₁' (f x)

variable {σ₀ σ₁ : P ≃ᵃ[k] P} {s₀ : P}

/-- In coordinates of type `(α, β)`: `s₁ = (1, 0)`, `s₋₁ = (0, 1)` and
`σ₀ s₋₁ = s₂ = (1 + α, 1 + β)`, (16). -/
theorem HasCoords.frame {α β : k} {e : P ≃ᵃ[k] k × k} (h0 : e s₀ = (0, 0))
    (h1 : ∀ x, e (σ₀ x) = σ0 α β (e x)) (h2 : ∀ x, e (σ₁ x) = σ1 (e x)) :
    e (σ₀ s₀) = (1, 0) ∧ e (σ₁ (σ₀ s₀)) = (0, 1) ∧ e (σ₀ (σ₁ (σ₀ s₀))) = (1 + α, 1 + β) := by
  have a : e (σ₀ s₀) = (1, 0) := by rw [h1, h0]; simp [σ0]
  have b : e (σ₁ (σ₀ s₀)) = (0, 1) := by rw [h2, a]; rfl
  refine ⟨a, b, ?_⟩
  rw [h1, b]
  simp [σ0]

/-- **Pages 81–83, (16)–(21).** In the frame `(s₀, s₁, s₋₁)` of a realisation, `σ₀` and `σ₁`
are the maps (18) and (21), with `(1 + α, 1 + β)` the coordinates of `σ₀ s₋₁ = s₂`. -/
theorem IsRealisation.frameEquiv_conj (h : IsRealisation σ₀ σ₁ s₀) :
    let e := frameEquiv h.plane h.frame
    (∀ x, e (σ₀ x) = σ0 ((e (σ₀ (σ₁ (σ₀ s₀)))).1 - 1) ((e (σ₀ (σ₁ (σ₀ s₀)))).2 - 1) (e x)) ∧
      ∀ x, e (σ₁ x) = σ1 (e x) := by
  intro e
  obtain ⟨e0, e1, e2⟩ : e s₀ = (0, 0) ∧ e (σ₀ s₀) = (1, 0) ∧ e (σ₁ (σ₀ s₀)) = (0, 1) :=
    frameEquiv_frame h.plane h.frame
  have i0 : e.symm (0, 0) = s₀ := by rw [← e0, e.symm_apply_apply]
  have i1 : e.symm (1, 0) = σ₀ s₀ := by rw [← e1, e.symm_apply_apply]
  have i2 : e.symm (0, 1) = σ₁ (σ₀ s₀) := by rw [← e2, e.symm_apply_apply]
  have conj : ∀ g : P ≃ᵃ[k] P, ∀ x, e (g x) = e (g s₀) + (e x).1 • (e (g (σ₀ s₀)) - e (g s₀)) +
      (e x).2 • (e (g (σ₁ (σ₀ s₀))) - e (g s₀)) := fun g x => by
    have := affine_apply ((e.symm.trans g).trans e).toAffineMap (e x)
    simpa only [AffineEquiv.coe_toAffineMap, AffineEquiv.trans_apply, e.symm_apply_apply, i0, i1,
      i2] using this
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [conj σ₀ x, h.invol₀, e1, e0]
    ext <;> simp only [σ0, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
  · rw [conj σ₁ x, h.fix, h.invol₁, e0, e1, e2]
    ext <;> simp only [σ1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring

/-- Coordinates of a realisation are unique, and so is their type `(α, β)`. -/
theorem IsRealisation.hasCoords_unique (h : IsRealisation σ₀ σ₁ s₀) {α β α' β' : k}
    (hc : HasCoords σ₀ σ₁ s₀ α β) (hc' : HasCoords σ₀ σ₁ s₀ α' β') : α = α' ∧ β = β' := by
  obtain ⟨e, h0, h1, h2⟩ := hc
  obtain ⟨e', h0', h1', h2'⟩ := hc'
  obtain ⟨a, b, c⟩ := HasCoords.frame h0 h1 h2
  obtain ⟨a', b', c'⟩ := HasCoords.frame h0' h1' h2'
  have hee : e.trans e'.symm = AffineEquiv.refl k P := by
    refine eq_refl_of_frame h.plane h.frame ?_ ?_ ?_ <;>
      simp only [AffineEquiv.trans_apply, AffineEquiv.symm_apply_eq]
    · rw [h0, h0']
    · rw [a, a']
    · rw [b, b']
  have : e = e' := by
    refine AffineEquiv.ext fun x => ?_
    have := congrArg (fun f : P ≃ᵃ[k] P => e' (f x)) hee
    simpa only [AffineEquiv.trans_apply, AffineEquiv.apply_symm_apply,
      AffineEquiv.refl_apply] using this
  subst this
  rw [c] at c'
  simp only [Prod.mk.injEq, add_right_inj] at c'
  exact c'

/-- **Page 83, Proposition.** A regular realisation of `Π_∞` over `k` has coordinates of a
unique type `(α, β)`, and `(α, β)` satisfies (22): `αβ = (β + 2)β = 0`. -/
@[montpellier "78, 83"]
theorem prop83 (h : IsRealisation σ₀ σ₁ s₀) :
    ∃! ab : k × k, (ab.1 * ab.2 = 0 ∧ ab.2 * (ab.2 + 2) = 0) ∧ HasCoords σ₀ σ₁ s₀ ab.1 ab.2 := by
  obtain ⟨c0, c1⟩ := h.frameEquiv_conj
  set e := frameEquiv h.plane h.frame
  set α := (e (σ₀ (σ₁ (σ₀ s₀)))).1 - 1
  set β := (e (σ₀ (σ₁ (σ₀ s₀)))).2 - 1
  have hc : HasCoords σ₀ σ₁ s₀ α β := ⟨e, (frameEquiv_frame h.plane h.frame).1, c0, c1⟩
  refine ⟨(α, β), ⟨(σ0_sq_iff α β).1 fun q => ?_, hc⟩, fun ab hab => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective q
    rw [← c0, ← c0, h.invol₀]
  · obtain ⟨h1, h2⟩ := h.hasCoords_unique hab.2 hc
    exact Prod.ext h1 h2

/-- **Page 83, Proposition**, the correspondence is one-to-one on isomorphism classes: two
realisations are isomorphic iff their types `(α, β)` agree. -/
@[montpellier "78, 83"]
theorem iso_iff {σ₀' σ₁' : P' ≃ᵃ[k] P'} {s₀' : P'} (h : IsRealisation σ₀ σ₁ s₀) {α β α' β' : k}
    (hc : HasCoords σ₀ σ₁ s₀ α β) (hc' : HasCoords σ₀' σ₁' s₀' α' β') :
    (∃ f : P ≃ᵃ[k] P', IsIso f σ₀ σ₁ s₀ σ₀' σ₁' s₀') ↔ α = α' ∧ β = β' := by
  obtain ⟨e', h0', h1', h2'⟩ := hc'
  constructor
  · rintro ⟨f, f0, f1, f2⟩
    refine h.hasCoords_unique hc ⟨f.trans e', ?_, fun x => ?_, fun x => ?_⟩
    · rw [AffineEquiv.trans_apply, f0, h0']
    · rw [AffineEquiv.trans_apply, AffineEquiv.trans_apply, f1, h1']
    · rw [AffineEquiv.trans_apply, AffineEquiv.trans_apply, f2, h2']
  · rintro ⟨rfl, rfl⟩
    obtain ⟨e, h0, h1, h2⟩ := hc
    have back : ∀ (g : P' ≃ᵃ[k] P') (F : k × k → k × k), (∀ y, e' (g y) = F (e' y)) →
        ∀ q, e'.symm (F q) = g (e'.symm q) := fun g F hg q => by
      rw [AffineEquiv.symm_apply_eq, hg, AffineEquiv.apply_symm_apply]
    refine ⟨e.trans e'.symm, ?_, fun x => ?_, fun x => ?_⟩
    · rw [AffineEquiv.trans_apply, h0, AffineEquiv.symm_apply_eq, h0']
    · rw [AffineEquiv.trans_apply, AffineEquiv.trans_apply, h1, back _ _ h1']
    · rw [AffineEquiv.trans_apply, AffineEquiv.trans_apply, h2, back _ _ h2']

/-- **Page 83, Proposition**, every pair is reached: for `(α, β)` satisfying (22), the maps
(18), (21) on `k²` with `s₀ = (0, 0)` are a regular realisation of type `(α, β)`. -/
@[montpellier "78, 83"]
theorem universal (α β : k) (h22 : α * β = 0 ∧ β * (β + 2) = 0) :
    IsRealisation (σ0Equiv α β h22) σ1Equiv ((0 : k), (0 : k)) ∧
      HasCoords (σ0Equiv α β h22) σ1Equiv ((0 : k), (0 : k)) α β := by
  refine ⟨⟨?_, fun x => (σ0_sq_iff α β).2 h22 x, fun x => rfl, rfl, ?_⟩,
    AffineEquiv.refl k _, rfl, fun x => rfl, fun x => rfl⟩
  · rw [Module.finrank_prod, Module.finrank_self]
  · rw [LinearIndependent.pair_iff]
    intro a b hab
    simp only [σ0Equiv_apply, σ1Equiv_apply, σ0, σ1, vsub_eq_sub, mul_zero, sub_zero,
      add_zero] at hab
    exact ⟨by simpa using congrArg Prod.fst hab, by simpa using congrArg Prod.snd hab⟩

/-- Under a), `σ₀ σ₀ = 1` in `Aff(E)`. -/
theorem IsRealisation.mul_self₀ (h : IsRealisation σ₀ σ₁ s₀) : σ₀ * σ₀ = 1 :=
  AffineEquiv.ext h.invol₀

theorem IsRealisation.mul_self₁ (h : IsRealisation σ₀ σ₁ s₀) : σ₁ * σ₁ = 1 :=
  AffineEquiv.ext h.invol₁

/-- `u⁻¹ = σ₁ σ₀` for `u = σ₀ σ₁`. -/
theorem IsRealisation.inv_u (h : IsRealisation σ₀ σ₁ s₀) : (σ₀ * σ₁)⁻¹ = σ₁ * σ₀ :=
  inv_eq_of_mul_eq_one_right (by rw [mul_assoc, ← mul_assoc σ₁, h.mul_self₁, one_mul,
    h.mul_self₀])

/-- An affinity of `E` fixing `s₀`, `s₁` and `s₋₁` is the identity. -/
theorem IsRealisation.eq_one (h : IsRealisation σ₀ σ₁ s₀) {f : P ≃ᵃ[k] P} (h0 : f s₀ = s₀)
    (h1 : f (σ₀ s₀) = σ₀ s₀) (h2 : f (σ₁ (σ₀ s₀)) = σ₁ (σ₀ s₀)) : f = 1 :=
  eq_refl_of_frame h.plane h.frame h0 h1 h2

/-- **Page 22, Prop 4 (a)**, for regular realisations of `Π_∞` (p. 31, Remarque: the
propositions extend to `∞`-polygons): a rotation `uⁿ` is the identity of `E` iff it fixes `s₀`
(his argument: it then fixes every `s_m`, which span `E`). -/
@[montpellier "78, 22"]
theorem IsRealisation.zpow_eq_one_iff (h : IsRealisation σ₀ σ₁ s₀) (n : ℤ) :
    (σ₀ * σ₁) ^ n = 1 ↔ ((σ₀ * σ₁) ^ n) s₀ = s₀ := by
  refine ⟨fun hn => by rw [hn]; rfl, fun hn => h.eq_one hn ?_ ?_⟩
  · have hu : (σ₀ * σ₁) s₀ = σ₀ s₀ := by rw [AffineEquiv.coe_mul, Function.comp_apply, h.fix]
    have := congrArg (fun g : P ≃ᵃ[k] P => g s₀) ((Commute.refl (σ₀ * σ₁)).zpow_left n).eq
    simp only [AffineEquiv.coe_mul, Function.comp_apply] at this
    rw [← hu, AffineEquiv.coe_mul, Function.comp_apply, this, hn]
  · have hu : (σ₀ * σ₁)⁻¹ s₀ = σ₁ (σ₀ s₀) := by rw [h.inv_u]; rfl
    have := congrArg (fun g : P ≃ᵃ[k] P => g s₀)
      ((Commute.refl (σ₀ * σ₁)).inv_right.zpow_left n).eq
    simp only [AffineEquiv.coe_mul, Function.comp_apply] at this
    rw [← hu, this, hn]

/-- **Page 24, Cor 1**, for regular realisations of `Π_∞`: no reflection `uⁿ σ₁` of `D_∞`
(`σ₀ = u σ₁` among them) acts trivially on `E`. -/
@[montpellier "78, 24"]
theorem IsRealisation.zpow_mul_ne_one (h : IsRealisation σ₀ σ₁ s₀) (n : ℤ) :
    (σ₀ * σ₁) ^ n * σ₁ ≠ 1 := by
  intro hn
  have hu : (σ₀ * σ₁) ^ n = σ₁ := by
    rw [← mul_one ((σ₀ * σ₁) ^ n), ← h.mul_self₁, ← mul_assoc, hn, one_mul]
  have h1 : σ₁ = 1 := by
    rw [← hu, h.zpow_eq_one_iff, hu, h.fix]
  have := h.frame
  rw [h1, LinearIndependent.pair_iff] at this
  have h11 := this 1 (-1) (by rw [AffineEquiv.one_def, AffineEquiv.refl_apply]; simp)
  exact one_ne_zero h11.1

/-- **Page 32–33, NB.** The category of regular realisations is rigid: an automorphism of a
realisation (an affinity commuting with `σ₀`, `σ₁` and fixing `s₀`) is the identity. -/
@[montpellier "78, 32–33"]
theorem IsRealisation.rigid (h : IsRealisation σ₀ σ₁ s₀) {f : P ≃ᵃ[k] P}
    (hf : IsIso f σ₀ σ₁ s₀ σ₀ σ₁ s₀) : f = 1 := by
  obtain ⟨f0, f1, f2⟩ := hf
  refine h.eq_one f0 ?_ ?_
  · rw [f1, f0]
  · rw [f2, f1, f0]

end Realisation

/-! ## Regular polygons (p. 2) in the coordinates `(α, β)` -/

section Regular

open Equiv Folder78Polygons

variable {k : Type*} {V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  {S : Type*}

/-- The combinatorial reflection fixing the vertex `s` (Prop 1, p. 10): `g s = s`,
`g u = u⁻¹ g`, `g² = 1`. -/
theorem exists_reflection [Finite S] {u : Perm S} (hu : IsCircular u) (s : S) :
    ∃ g : Perm S, g s = s ∧ g * u = u⁻¹ * g ∧ g * g = 1 := by
  obtain ⟨g, ⟨-, hgs, hgu⟩, -⟩ := prop1 hu (s := s) (s' := s) (v := u) (v' := u⁻¹)
    (mem_omega.2 (Or.inl rfl)) (mem_omega.2 (Or.inr rfl))
  have h1 : g * u = u⁻¹ * g := by rw [← hgu]; group
  have h2 : g * u⁻¹ = u * g := by
    calc g * u⁻¹ = u * (u⁻¹ * g) * u⁻¹ := by group
      _ = u * g := by rw [← h1]; group
  refine ⟨g, hgs, h1, eq_one_of_commute hu (s := s) (by rw [Perm.mul_apply, hgs, hgs]) ?_⟩
  rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]

/-- A conjugation `F ∘ g = h ∘ F` passes to all powers `gⁿ`, `n ∈ ℤ`. -/
theorem zpow_conj {X Y : Type*} {F : X → Y} {g : Perm X} {h : Perm Y}
    (hF : ∀ x, F (g x) = h (F x)) (n : ℤ) (x : X) : F ((g ^ n) x) = (h ^ n) (F x) := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [Folder78.zpow_succ_apply, Folder78.zpow_succ_apply, hF, ih]
  | pred n ih =>
    rw [Folder78.zpow_pred_apply, Folder78.zpow_pred_apply, ← ih, Perm.eq_inv_iff_eq, ← hF]
    exact congrArg F (g.apply_symm_apply _)

/-- A circular permutation of a finite set has order its number of points, and `uⁿ s = s` iff
that number divides `n`. -/
theorem IsCircular.zpow_apply_eq_self_iff [Finite S] {u : Perm S} (hu : IsCircular u) (s : S)
    (n : ℤ) : (u ^ n) s = s ↔ (Nat.card S : ℤ) ∣ n := by
  classical
  have := Fintype.ofFinite S
  have ho : orderOf u = Nat.card S := by
    rw [hu.1.orderOf, Finset.eq_univ_of_forall fun x => Perm.mem_supportFinset_iff.2 (hu.2 x),
      Finset.card_univ, Fintype.card_eq_nat_card]
  rw [← ho, orderOf_dvd_iff_zpow_eq_one]
  refine ⟨fun h => eq_one_of_commute hu h ((Commute.refl u).zpow_left n).eq, fun h => ?_⟩
  rw [h, Perm.one_apply]

variable {φ : S → P} {u : Perm S}

/-- A finite regular polygon gives a regular realisation of `Π_∞` (p. 80): with `s₀ = φ s`, the
affinities `σ₁` and `σ₀` extending the reflections fixing the vertex `s` and the edge
`{s, u s}`; their product `σ₀ σ₁` extends `u`. -/
theorem IsRegular.isRealisation [Finite S] (hP : IsRegular k φ u) (s : S) :
    ∃ σ₀ σ₁ : P ≃ᵃ[k] P, IsRealisation σ₀ σ₁ (φ s) ∧ (∀ t, σ₀ (σ₁ (φ t)) = φ (u t)) ∧
      σ₀ (φ s) = φ (u s) ∧ σ₁ (σ₀ (φ s)) = φ (u⁻¹ s) := by
  obtain ⟨g, hgs, hgu, hgg⟩ := exists_reflection hP.circular s
  have hg1 : g * u * g⁻¹ ∈ omega u := by
    rw [hgu, mul_inv_cancel_right]; exact mem_omega.2 (Or.inr rfl)
  have hg0 : u * g * u * (u * g)⁻¹ ∈ omega u := by
    rw [show u * g * u * (u * g)⁻¹ = u * (g * u * g⁻¹) * u⁻¹ by group, hgu,
      mul_inv_cancel_right]
    simpa using mem_omega.2 (Or.inr rfl)
  obtain ⟨a₁, ha₁, -⟩ := hP.extends_unique g hg1
  obtain ⟨a₀, ha₀, -⟩ := hP.extends_unique (u * g) hg0
  have ap : ∀ x, u (u⁻¹ x) = x := fun x => u.apply_symm_apply x
  have hgg' : ∀ t, g (g t) = t := fun t => by rw [← Perm.mul_apply, hgg, Perm.one_apply]
  have hug : ∀ t, u (g (u (g t))) = t := fun t => by
    rw [← Perm.mul_apply g u, hgu, Perm.mul_apply, ap, hgg']
  have inv : ∀ (a : P ≃ᵃ[k] P) (f : S → S), (∀ t, a (φ t) = φ (f t)) → (∀ t, f (f t) = t) →
      ∀ x, a (a x) = x := fun a f ha hf x => by
    have := hP.eq_refl (a := a.trans a) fun t => by
      rw [AffineEquiv.trans_apply, ha, ha, hf]
    exact congrArg (fun b : P ≃ᵃ[k] P => b x) this
  have hs1 : a₀ (φ s) = φ (u s) := by rw [ha₀, Perm.mul_apply, hgs]
  have hsm : a₁ (a₀ (φ s)) = φ (u⁻¹ s) := by
    rw [hs1, ha₁, ← Perm.mul_apply, hgu, Perm.mul_apply, hgs]
  refine ⟨a₀, a₁, ⟨hP.plane, inv a₀ _ ha₀ (fun t => by simpa using hug t),
    inv a₁ g ha₁ hgg', by rw [ha₁, hgs], ?_⟩, fun t => ?_, hs1, hsm⟩
  · rw [hsm, hs1]
    have hc := hP.not_collinear (u⁻¹ s)
    rw [ap, ← affineIndependent_iff_not_collinear_set] at hc
    have := linearIndependent_of_affineIndependent hc
    rw [LinearIndependent.pair_iff] at this ⊢
    intro c d hcd
    rw [← vsub_sub_vsub_cancel_right (φ (u s)) (φ s) (φ (u⁻¹ s)),
      ← neg_vsub_eq_vsub_rev (φ s) (φ (u⁻¹ s))] at hcd
    have h' := this (-c - d) c (by rw [← hcd]; module)
    obtain ⟨h1, h2⟩ := h'
    exact ⟨h2, by linear_combination -h1 - h2⟩
  · rw [ha₁, ha₀, Perm.mul_apply, hgg']

/-- **Page 84, (24).** An affinity conjugate in coordinates to
`σ₀ σ₁ : (x, y) ↦ (1 − y + α x, (1 + β) x)` has determinant `1 + β`. -/
theorem det_of_conj (e : P ≃ᵃ[k] k × k) (a : P ≃ᵃ[k] P) (α β : k)
    (ha : ∀ x, e (a x) = σ0 α β (σ1 (e x))) :
    LinearMap.det (a.linear : V →ₗ[k] V) = 1 + β := by
  let M : (k × k) →ₗ[k] (k × k) :=
    { toFun := fun v => (α * v.1 - v.2, (1 + β) * v.1)
      map_add' := fun v w => by
        simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
        constructor <;> ring
      map_smul' := fun c v => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Prod.smul_mk,
          Prod.mk.injEq]
        constructor <;> ring }
  have hM : (a.linear : V →ₗ[k] V) = (e.linear.symm : (k × k) →ₗ[k] V) ∘ₗ M ∘ₗ
      (e.linear.symm.symm : V →ₗ[k] k × k) := by
    refine LinearMap.ext fun v => e.linear.injective ?_
    obtain ⟨p⟩ : Nonempty P := inferInstance
    have h1 := e.map_vadd (a p) (a.linear v)
    rw [← a.map_vadd, ha, ha, e.map_vadd, vadd_eq_add, vadd_eq_add] at h1
    simp only [LinearEquiv.symm_symm, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      Function.comp_apply, LinearEquiv.apply_symm_apply]
    rw [eq_sub_of_add_eq h1.symm]
    simp only [σ0, σ1, M, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
      Prod.mk_sub_mk, Prod.mk.injEq]
    constructor <;> ring
  rw [hM, LinearMap.det_conj, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd k),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, M]

/-- **Page 83, Proposition**, for a finite regular polygon (p. 2): in the frame
`(s, u s, u⁻¹ s)` of any vertex, `u` acts as `σ₀ σ₁ : (x, y) ↦ (1 − y + α x, (1 + β) x)` for a
pair `(α, β)` satisfying (22), and the polygon is unimodular iff `β = 0` (pp. 2–3 and (iv′) of
p. 82). -/
@[montpellier "78, 83"]
theorem IsRegular.exists_coords [Finite S] (hP : IsRegular k φ u) (s : S) :
    ∃ (e : P ≃ᵃ[k] k × k) (α β : k), (α * β = 0 ∧ β * (β + 2) = 0) ∧
      e (φ s) = (0, 0) ∧ e (φ (u s)) = (1, 0) ∧ e (φ (u⁻¹ s)) = (0, 1) ∧
      (∀ t, e (φ (u t)) = σ0 α β (σ1 (e (φ t)))) ∧ (IsUnimodular k φ u ↔ β = 0) ∧
      ∀ a : P ≃ᵃ[k] P, (∀ t, a (φ t) = φ (u t)) → ∀ x, e (a x) = σ0 α β (σ1 (e x)) := by
  obtain ⟨σ₀, σ₁, hR, hu, hs1, hsm⟩ := IsRegular.isRealisation hP s
  obtain ⟨⟨α, β⟩, ⟨h22, e, h0, h1, h2⟩, -⟩ := prop83 hR
  obtain ⟨a, b, -⟩ := HasCoords.frame h0 h1 h2
  have hconj : ∀ t, e (φ (u t)) = σ0 α β (σ1 (e (φ t))) := fun t => by rw [← hu, h1, h2]
  have hext : ∀ A : P ≃ᵃ[k] P, (∀ t, A (φ t) = φ (u t)) → A = σ₀ * σ₁ := fun A hA =>
    (hP.extends_unique u (by rw [mul_inv_cancel_right]; exact mem_omega.2 (Or.inl rfl))).unique
      hA fun t => hu t
  have hconjA : ∀ A : P ≃ᵃ[k] P, (∀ t, A (φ t) = φ (u t)) → ∀ x, e (A x) = σ0 α β (σ1 (e x)) :=
    fun A hA x => by rw [hext A hA, AffineEquiv.coe_mul, Function.comp_apply, h1, h2]
  have hdet : ∀ A : P ≃ᵃ[k] P, (∀ t, A (φ t) = φ (u t)) →
      LinearMap.det (A.linear : V →ₗ[k] V) = 1 + β := fun A hA =>
    det_of_conj e A α β (hconjA A hA)
  refine ⟨e, α, β, h22, h0, by rw [← hs1, a], by rw [← hsm, b], hconj,
    ⟨fun hU => ?_, fun hβ A hA => by rw [hdet A hA, hβ, add_zero]⟩, hconjA⟩
  have := hdet (σ₀ * σ₁) fun t => hu t
  rw [hU (σ₀ * σ₁) fun t => hu t] at this
  linear_combination -this

/-- **Pages 85 and 111–112**, for a finite regular unimodular polygon: in the frame
`(s, u s, u⁻¹ s)` its vertices are those of `u_α (x, y) = (1 − y + α x, x)`,
`e (φ (uⁿ s)) = s_n = u_αⁿ (0, 0)`, and its number `N` of vertices is the exact order of
`u_α`: `F_m(α) = 0 ⟺ N ∣ m`; so `F_N(α) = 0` (the Scholie of p. 31: `N` is the order of
`u_E`). -/
@[montpellier "78, 112"]
theorem IsRegular.unimodular_vertex [Finite S] (hP : IsRegular k φ u) (hU : IsUnimodular k φ u)
    (s : S) : ∃ (e : P ≃ᵃ[k] k × k) (α : k),
      (∀ n : ℤ, e (φ ((u ^ n) s)) = Folder78.s α n) ∧
      (∀ m : ℤ, (Folder78.F k m).eval α = 0 ↔ (Nat.card S : ℤ) ∣ m) ∧
      ∀ a : P ≃ᵃ[k] P, (∀ t, a (φ t) = φ (u t)) → ((∃! x, a x = x) ↔ α ≠ 2) := by
  obtain ⟨e, α, β, -, h0, -, -, hconj, hβ, hA⟩ := IsRegular.exists_coords hP s
  obtain rfl := hβ.1 hU
  have hc : ∀ t, e (φ (u t)) = Folder78.u α (e (φ t)) := fun t => by
    rw [hconj]
    simp only [σ0, σ1, Folder78.u_apply, add_zero, one_mul]
  have hv : ∀ n : ℤ, e (φ ((u ^ n) s)) = Folder78.s α n := fun n => by
    rw [Folder78.s, ← h0]
    exact zpow_conj (F := fun t => e (φ t)) hc n s
  refine ⟨e, α, hv, fun m => ?_, fun a ha => ?_⟩
  · rw [← Folder78.vertex_eq_iff, ← hv, ← h0, e.injective.eq_iff, hP.injective.eq_iff,
      IsCircular.zpow_apply_eq_self_iff hP.circular s]
  · rw [← Folder78Polygons.existsUnique_centre_iff]
    refine e.toEquiv.existsUnique_congr fun {x} => ?_
    change a x = x ↔ Folder78.u α (e x) = e x
    rw [← e.injective.eq_iff, hA a ha]
    simp only [σ0, σ1, Folder78.u_apply, add_zero, one_mul]

/-- **Page 3, the exception** (with (v) of p. 84 and p. 85): a finite regular polygon that is
not unimodular is the improper one, `u (x, y) = (1 − y, −x)`; the characteristic `p` of `k` is
then an odd prime and the polygon has `2p` vertices. -/
@[montpellier "78, 3"]
theorem IsRegular.card_of_not_unimodular [Finite S] (hP : IsRegular k φ u)
    (hU : ¬ IsUnimodular k φ u) :
    (ringChar k).Prime ∧ ringChar k ≠ 2 ∧ Nat.card S = 2 * ringChar k := by
  obtain ⟨s⟩ : Nonempty S := by
    by_contra hS
    exact hP.two (Equiv.ext fun x => (hS ⟨x⟩).elim)
  obtain ⟨e, α, β, ⟨hα, hβ⟩, h0, -, -, hconj, hUβ, -⟩ := IsRegular.exists_coords hP s
  have hβ0 : β ≠ 0 := fun h => hU (hUβ.2 h)
  have hb : β + 2 = 0 := (mul_eq_zero.1 hβ).resolve_left hβ0
  have ha : α = 0 := (mul_eq_zero.1 hα).resolve_right hβ0
  have h2 : (2 : k) ≠ 0 := fun h => hβ0 (by linear_combination hb - h)
  have hc : ∀ t, e (φ (u t)) = Folder78.ui (e (φ t)) := fun t => by
    rw [hconj, Folder78.ui_apply]
    simp only [σ0, σ1, ha, zero_mul, add_zero, Prod.mk.injEq, true_and]
    linear_combination (e (φ t)).1 * hb
  set p := ringChar k
  have key : ∀ m : ℤ, (Nat.card S : ℤ) ∣ m ↔ (2 * p : ℤ) ∣ m := fun m => by
    rw [← IsCircular.zpow_apply_eq_self_iff hP.circular s,
      ← Folder78.imp_vertex_eq_zero_iff (k := k) p, ← h0,
      ← zpow_conj (F := fun t => e (φ t)) hc m s, e.injective.eq_iff,
      hP.injective.eq_iff]
  have hN : Nat.card S = 2 * p := by
    refine Nat.dvd_antisymm ?_ ?_
    · exact_mod_cast (key (2 * p)).2 dvd_rfl
    · exact_mod_cast (key (Nat.card S)).1 dvd_rfl
  have hp0 : p ≠ 0 := fun h => by
    have : Nonempty S := ⟨s⟩
    have := Nat.card_pos (α := S)
    omega
  have hp2 : p ≠ 2 := fun h => h2 (by
    have := ringChar.Nat.cast_ringChar (R := k)
    rw [show ringChar k = p from rfl, h, Nat.cast_ofNat] at this
    exact this)
  exact ⟨(CharP.char_is_prime_or_zero k p).resolve_right hp0, hp2, hN⟩

end Regular

end Grothendieck.Folder78Realisations
