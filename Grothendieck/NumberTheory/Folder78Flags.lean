/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 78, pages 2–11: regular polygons, flags, and the automorphisms acting simply on flags

Page 2 of folder 78 (transcription `transcripts/78/batch-01.fr.tex`) gives a polygon on a finite
set `S` of vertices by « une partie à deux éléments `ω = {u, u⁻¹}` de `𝔖_S` formée de
permutations circulaires inverses l'une de l'autre »; its combinatorial automorphisms are the
normaliser of `ω` in `𝔖_S`. Page 10 calls *repère* (flag) a pair `(s₀, u)` of a vertex and an
element of `ω` (« d'un sommet et d'une orientation »), and states:

> **Prop 1.** `Γ = Aut(S, ω)` est simplement transitif sur l'ensemble des repères.
>
> **Cor 1.** Soient `Π`, `Π'` deux polygones combinatoires isomorphes et `r₀` un repère de `Π`.
> Alors `Isom(Π, Π') → Rep(Π')`, `θ ↦ θ(r₀)`, est bijective.

Here a circular permutation is a cycle moving every point (`IsCircular`), `ω = omega u`, an
automorphism is a permutation `g` with `g u g⁻¹ ∈ ω`, an isomorphism `θ : S ≃ S'` one with
`θ u θ⁻¹ ∈ ω'` (`Equiv.permCongr`), and `θ` sends the flag `(s, v)` to `(θ s, θ v θ⁻¹)`.

## Main results

* `prop1` (p. 10, Prop 1): for flags `(s, v)`, `(s', v')` there is a unique automorphism `g`
  with `g s = s'` and `g v g⁻¹ = v'`. Existence: `v` and `v'` have the same cycle type, so they
  are conjugate (`Equiv.Perm.isConj_iff_cycleType_eq`), and a power of `v'` corrects the vertex;
  uniqueness: an automorphism fixing a flag commutes with `v` and fixes `s`, hence every
  `v^i s`, which is every vertex.
* `cor1` (p. 10, Cor 1), formal from `prop1`.

## Regular polygons

Page 2 defines a polygon in an affine plane `E` over a field `k` as a finite set `S ⊂ E` with a
structure `ω`, and calls it *regular* if every combinatorial automorphism « se prolonge de façon
unique en un automorphisme affine de `E` »; page 4 pins it by an injective `φ : S → E`. This is
`IsRegular k φ u` (`E` an `AddTorsor` of finrank 2); the unimodularity required « pour des
raisons techniques » is the separate `IsUnimodular`. `Iso` is an isomorphism `P ≅ P'`: an affine
isomorphism with the bijection of vertices it induces.

* `unique_iff_affineSpan` (p. 4, Δ): the uniqueness condition holds iff `S` spans `E`;
  `IsRegular.affineSpan_eq_top`; `IsRegular.not_collinear` (p. 4): three consecutive vertices are
  not aligned, by his argument (otherwise the line `s₀s₁` is `u`-stable).
* `cor2` (p. 11, Cor 2): for a flag `r` of `P`, `θ ↦ θ(r)` is a bijection `Isom(P, P') → Rep(P')`;
  `scholie` (p. 11): pinned regular polygons are determined up to unique isomorphism.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 2–11.
-/

@[expose] public section

namespace Grothendieck.Folder78Flags

open Equiv

variable {S S' : Type*}

/-- A circular permutation of `S`: a cycle moving every point. -/
def IsCircular (u : Perm S) : Prop := u.IsCycle ∧ ∀ x, u x ≠ x

/-- The combinatorial polygon structure `ω = {u, u⁻¹}`. -/
def omega (u : Perm S) : Set (Perm S) := {u, u⁻¹}

theorem mem_omega {u v : Perm S} : v ∈ omega u ↔ v = u ∨ v = u⁻¹ := Iff.rfl

theorem inv_mem_omega {u v : Perm S} (hv : v ∈ omega u) : v⁻¹ ∈ omega u := by
  rcases mem_omega.1 hv with h | h
  · exact mem_omega.2 (Or.inr (by rw [h]))
  · exact mem_omega.2 (Or.inl (by rw [h, inv_inv]))

theorem IsCircular.of_mem_omega {u v : Perm S} (hu : IsCircular u) (hv : v ∈ omega u) :
    IsCircular v := by
  rcases mem_omega.1 hv with rfl | rfl
  · exact hu
  · exact ⟨hu.1.inv, fun x h => hu.2 x (by simpa using (congrArg u h).symm)⟩

theorem cycleType_of_mem_omega [Fintype S] [DecidableEq S] {u v : Perm S} (hv : v ∈ omega u) :
    v.cycleType = u.cycleType := by
  rcases mem_omega.1 hv with rfl | rfl
  · rfl
  · exact Perm.cycleType_inv u

/-- `θ v⁻¹ θ⁻¹ = (θ v θ⁻¹)⁻¹`. -/
theorem permCongr_inv (θ : S ≃ S') (v : Perm S) : θ.permCongr v⁻¹ = (θ.permCongr v)⁻¹ := by
  rw [eq_comm, inv_eq_iff_mul_eq_one]
  ext x
  simp [Perm.mul_apply]

/-- An isomorphism carrying `u` into `ω'` carries all of `ω` into `ω'`. -/
theorem permCongr_mem_omega {θ : S ≃ S'} {u : Perm S} {u' : Perm S'}
    (h : θ.permCongr u ∈ omega u') {v : Perm S} (hv : v ∈ omega u) :
    θ.permCongr v ∈ omega u' := by
  rcases mem_omega.1 hv with rfl | rfl
  · exact h
  · rw [permCongr_inv]
    exact inv_mem_omega h

/-- The inverse of an isomorphism is an isomorphism. -/
theorem symm_permCongr_mem_omega {θ : S ≃ S'} {u : Perm S} {u' : Perm S'}
    (h : θ.permCongr u ∈ omega u') : θ.symm.permCongr u' ∈ omega u := by
  have e : θ.symm.permCongr (θ.permCongr u) = u := by ext x; simp
  rcases mem_omega.1 h with h | h
  · exact mem_omega.2 (Or.inl (by rw [← h, e]))
  · refine mem_omega.2 (Or.inr ?_)
    rw [← inv_inv u', ← h, permCongr_inv, e]

/-- A permutation commuting with a circular permutation `v` and fixing one point is the
identity. -/
theorem eq_one_of_commute {v k : Perm S} (hv : IsCircular v) {s : S} (hs : k s = s)
    (hc : k * v = v * k) : k = 1 := by
  ext t
  obtain ⟨i, hi⟩ := hv.1.exists_zpow_eq (hv.2 s) (hv.2 t)
  have hc' : Commute k v := hc
  rw [← hi, Perm.one_apply, ← Perm.mul_apply, (hc'.zpow_right i).eq, Perm.mul_apply, hs]

/-- **Page 10, Prop 1.** `Aut(S, ω)` acts simply transitively on the flags: for `v, v' ∈ ω` and
vertices `s, s'` there is a unique automorphism `g` (`g u g⁻¹ ∈ ω`) with `g s = s'` and
`g v g⁻¹ = v'`. -/
@[montpellier "78, 10"]
theorem prop1 [Finite S] {u : Perm S} (hu : IsCircular u) {s s' : S}
    {v v' : Perm S} (hv : v ∈ omega u) (hv' : v' ∈ omega u) :
    ∃! g : Perm S, g * u * g⁻¹ ∈ omega u ∧ g s = s' ∧ g * v * g⁻¹ = v' := by
  classical
  have := Fintype.ofFinite S
  have cv := hu.of_mem_omega hv
  have cv' := hu.of_mem_omega hv'
  obtain ⟨h, hh⟩ := isConj_iff.1 (Perm.isConj_iff_cycleType_eq.2
    ((cycleType_of_mem_omega hv).trans (cycleType_of_mem_omega hv').symm))
  obtain ⟨i, hi⟩ := cv'.1.exists_zpow_eq (cv'.2 (h s)) (cv'.2 s')
  set a := v' ^ i * h with ha
  have hgv : a * v * a⁻¹ = v' := by
    rw [ha, mul_inv_rev, show v' ^ i * h * v * (h⁻¹ * (v' ^ i)⁻¹) =
      v' ^ i * (h * v * h⁻¹) * (v' ^ i)⁻¹ by group, hh]
    group
  refine ⟨a, ⟨?_, by rw [ha, Perm.mul_apply, hi], hgv⟩, ?_⟩
  · rcases mem_omega.1 hv with rfl | rfl
    · rw [hgv]; exact hv'
    · rw [show a * u * a⁻¹ = (a * u⁻¹ * a⁻¹)⁻¹ by group, hgv]
      exact inv_mem_omega hv'
  · rintro g ⟨-, hgs, hg⟩
    have e1 : g * v = v' * g := by rw [← hg]; group
    have e2 : a⁻¹ * v' = v * a⁻¹ := by rw [← hgv]; group
    have hk : a⁻¹ * g = 1 := by
      apply eq_one_of_commute cv (s := s)
      · rw [Perm.mul_apply, hgs, ← hi, ← Perm.mul_apply (v' ^ i) h s, ← ha,
          ← Perm.mul_apply a⁻¹ a s, inv_mul_cancel, Perm.one_apply]
      · rw [mul_assoc, e1, ← mul_assoc, e2, mul_assoc]
    rw [← inv_mul_eq_one.1 hk]

/-- **Page 10, Cor 1.** If `θ₀ : Π ≅ Π'` is an isomorphism of combinatorial polygons and
`(s₀, v₀)` a flag of `Π`, then `θ ↦ θ(s₀, v₀) = (θ s₀, θ v₀ θ⁻¹)` is a bijection from the
isomorphisms `Π ≅ Π'` onto the flags of `Π'`. -/
@[montpellier "78, 10"]
theorem cor1 [Finite S] {u : Perm S} {u' : Perm S'} (hu : IsCircular u)
    (θ₀ : S ≃ S') (hθ₀ : θ₀.permCongr u ∈ omega u') {s₀ : S} {v₀ : Perm S}
    (hv₀ : v₀ ∈ omega u) :
    Function.Bijective (fun θ : {θ : S ≃ S' // θ.permCongr u ∈ omega u'} =>
      (⟨(θ.val s₀, θ.val.permCongr v₀), permCongr_mem_omega θ.property hv₀⟩ :
        {r : S' × Perm S' // r.2 ∈ omega u'})) := by
  constructor
  · rintro ⟨θ₁, h₁⟩ ⟨θ₂, h₂⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨hs, hv⟩ := h
    let k : Perm S := θ₁.trans θ₂.symm
    have hk : k = 1 := by
      apply eq_one_of_commute (hu.of_mem_omega hv₀) (s := s₀)
      · simp [k, hs]
      · ext x
        have := congrArg (fun p : Perm S' => p (θ₁ x)) hv
        simp only [permCongr_apply, symm_apply_apply] at this
        simp [k, Perm.mul_apply, this]
    refine Subtype.ext (Equiv.ext fun x => ?_)
    have := congrArg (fun p : Perm S => p x) hk
    simp only [k, trans_apply, Perm.one_apply] at this
    exact (symm_apply_eq θ₂).1 this
  · rintro ⟨⟨s', v'⟩, hv'⟩
    change v' ∈ omega u' at hv'
    have hw : θ₀.symm.permCongr v' ∈ omega u :=
      permCongr_mem_omega (symm_permCongr_mem_omega hθ₀) hv'
    obtain ⟨g, ⟨hgu, hgs, hgv⟩, -⟩ := prop1 hu (s := s₀) (s' := θ₀.symm s') hv₀ hw
    have e : ∀ w : Perm S, (g.trans θ₀).permCongr w = θ₀.permCongr (g * w * g⁻¹) := by
      intro w; ext x; simp [Perm.mul_apply]
    refine ⟨⟨g.trans θ₀, by rw [e]; exact permCongr_mem_omega hθ₀ hgu⟩, ?_⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp [hgs]
    · change (g.trans θ₀).permCongr v₀ = v'
      rw [e, hgv]
      ext x
      simp

/-! ### Regular polygons (p. 2) and their isomorphisms (p. 11) -/

section Regular

variable (k : Type*) {V P V' P' : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddTorsor V P] [AddCommGroup V'] [Module k V'] [AddTorsor V' P']

/-- **Page 2, Déf and re-Déf.** A regular polygon in the affine plane `P` over `k`: a finite
set of vertices, here an injective map `φ : S → P` (the pinned form of p. 4), with
`ω = {u, u⁻¹}` made of two circular permutations (so `n ≥ 3`), such that every combinatorial
automorphism `g` (`g u g⁻¹ ∈ ω`) extends uniquely to an affine automorphism of `P`. The page's
further technical condition (rotations unimodular) is `IsUnimodular`. -/
structure IsRegular (φ : S → P) (u : Perm S) : Prop where
  plane : Module.finrank k V = 2
  injective : Function.Injective φ
  circular : IsCircular u
  two : u⁻¹ ≠ u
  extends_unique : ∀ g : Perm S, g * u * g⁻¹ ∈ omega u →
    ∃! a : P ≃ᵃ[k] P, ∀ s, a (φ s) = φ (g s)

/-- **Page 2.** The condition imposed « pour des raisons techniques »: the affinities extending
`u` are unimodular. -/
def IsUnimodular (φ : S → P) (u : Perm S) : Prop :=
  ∀ a : P ≃ᵃ[k] P, (∀ s, a (φ s) = φ (u s)) → LinearMap.det (a.linear : V →ₗ[k] V) = 1

/-- An isomorphism of polygons `(P, S, ω) ≅ (P', S', ω')` (p. 11, `Isom(P, P')`): an affine
isomorphism together with the isomorphism `θ` of combinatorial polygons it induces on the
vertices. -/
@[ext]
structure Iso (φ : S → P) (u : Perm S) (φ' : S' → P') (u' : Perm S') where
  /-- The affine isomorphism `E ≅ E'`. -/
  aff : P ≃ᵃ[k] P'
  /-- The induced bijection of vertices. -/
  vert : S ≃ S'
  map_vert : ∀ s, aff (φ s) = φ' (vert s)
  map_omega : vert.permCongr u ∈ omega u'

variable {k}

/-- An affinity of a regular polygon fixing every vertex is the identity. -/
theorem IsRegular.eq_refl {φ : S → P} {u : Perm S} (hP : IsRegular k φ u)
    {a : P ≃ᵃ[k] P} (ha : ∀ s, a (φ s) = φ s) : a = AffineEquiv.refl k P := by
  have h1 : (1 : Perm S) * u * 1⁻¹ ∈ omega u := by
    rw [inv_one, one_mul, mul_one]; exact mem_omega.2 (Or.inl rfl)
  exact (hP.extends_unique 1 h1).unique (fun s => ha s) (fun s => rfl)

/-- If the vertices do not span `P`, a transvection fixes every vertex and is not the
identity. -/
theorem exists_ne_refl_of_affineSpan_ne_top {φ : S → P} {s t : S} (hst : φ s ≠ φ t)
    (h : affineSpan k (Set.range φ) ≠ ⊤) :
    ∃ a : P ≃ᵃ[k] P, (∀ x, a (φ x) = φ x) ∧ a ≠ AffineEquiv.refl k P := by
  set A := affineSpan k (Set.range φ)
  have hp₀ : φ s ∈ A := mem_affineSpan k (Set.mem_range_self s)
  obtain ⟨x, hx⟩ : ∃ x : P, x ∉ A := by
    by_contra! hall
    exact h (eq_top_iff.2 fun y _ => hall y)
  have hv₀ : x -ᵥ φ s ∉ A.direction := fun hv =>
    hx ((AffineSubspace.vsub_right_mem_direction_iff_mem hp₀ x).1 hv)
  obtain ⟨f, hf, hfD⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv₀ inferInstance
  have hfA : ∀ v ∈ A.direction, f v = 0 := fun v hv => by
    have : f v ∈ A.direction.map f := Submodule.mem_map_of_mem hv
    rwa [hfD, Submodule.mem_bot] at this
  set w := φ t -ᵥ φ s with hw
  have hwD : w ∈ A.direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan k (Set.mem_range_self t) (Set.mem_range_self s)
  have hfw : f w = 0 := hfA w hwD
  have hw0 : w ≠ 0 := fun h0 => hst (vsub_eq_zero_iff_eq.1 h0).symm
  let T : V →ₗ[k] V := LinearMap.smulRight f w
  have hT : ∀ v, T v = f v • w := fun v => rfl
  let L : V ≃ₗ[k] V := LinearEquiv.ofLinearMap (LinearMap.id + T) (LinearMap.id - T)
    (by ext v; simp [hT, hfw]) (by ext v; simp [hT, hfw])
  have hL : ∀ v, L v = v + f v • w := fun v => rfl
  let a : P ≃ᵃ[k] P := ((AffineEquiv.vaddConst k (φ s)).symm.trans L.toAffineEquiv).trans
    (AffineEquiv.vaddConst k (φ s))
  have ha : ∀ y, a y = L (y -ᵥ φ s) +ᵥ φ s := fun y => rfl
  refine ⟨a, fun y => ?_, fun he => ?_⟩
  · have hy : φ y -ᵥ φ s ∈ A.direction :=
      AffineSubspace.vsub_mem_direction (mem_affineSpan k (Set.mem_range_self y)) hp₀
    rw [ha, hL, hfA _ hy, zero_smul, add_zero, vsub_vadd]
  · have h1 := congrArg (fun b : P ≃ᵃ[k] P => b x) he
    simp only [AffineEquiv.refl_apply] at h1
    rw [ha, hL, ← vsub_vadd x (φ s), vadd_right_cancel_iff, vadd_vsub, add_eq_left] at h1
    exact (smul_ne_zero hf hw0) h1

/-- **Page 4, Δ.** The uniqueness condition in the definition of a regular polygon (every
combinatorial automorphism extends in at most one way) holds iff `S` spans `E` affinely. -/
@[montpellier "78, 4"]
theorem unique_iff_affineSpan {φ : S → P} {s t : S} (hst : φ s ≠ φ t) :
    (∀ g : Perm S, ∀ a b : P ≃ᵃ[k] P, (∀ x, a (φ x) = φ (g x)) → (∀ x, b (φ x) = φ (g x)) →
      a = b) ↔ affineSpan k (Set.range φ) = ⊤ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨a, ha, hne'⟩ := exists_ne_refl_of_affineSpan_ne_top hst hne
    exact hne' (h 1 a _ ha fun _ => rfl)
  · intro h g a b ha hb
    refine AffineEquiv.ext_on h a b ?_
    rintro _ ⟨x, rfl⟩
    rw [ha, hb]

/-- **Page 4.** The vertices of a regular polygon span `E`. -/
@[montpellier "78, 4"]
theorem IsRegular.affineSpan_eq_top {φ : S → P} {u : Perm S} (hP : IsRegular k φ u) :
    affineSpan k (Set.range φ) = ⊤ := by
  obtain ⟨s⟩ : Nonempty S := by
    by_contra hS
    exact hP.two (Equiv.ext fun x => (hS ⟨x⟩).elim)
  refine (unique_iff_affineSpan (hP.injective.ne (hP.circular.2 s).symm)).1 fun g a b ha hb => ?_
  have hab : a.trans b.symm = AffineEquiv.refl k P := hP.eq_refl fun x => by
    rw [AffineEquiv.trans_apply, ha, ← hb, AffineEquiv.symm_apply_apply]
  ext y
  have := congrArg (fun c : P ≃ᵃ[k] P => b (c y)) hab
  simpa only [AffineEquiv.trans_apply, AffineEquiv.apply_symm_apply,
    AffineEquiv.refl_apply] using this

/-- **Page 4.** Three consecutive vertices `s₀, s₁ = u s₀, s₂ = u² s₀` of a regular polygon are
not aligned (his argument: otherwise the line `s₀s₁` is stable under `u`, so it contains every
vertex). -/
@[montpellier "78, 4"]
theorem IsRegular.not_collinear [Finite S] {φ : S → P} {u : Perm S} (hP : IsRegular k φ u) (s : S) :
    ¬ Collinear k {φ s, φ (u s), φ (u (u s))} := by
  intro hc
  have h01 : φ s ≠ φ (u s) := hP.injective.ne (hP.circular.2 s).symm
  set ℓ := line[k, φ s, φ (u s)]
  have h2 : φ (u (u s)) ∈ ℓ := hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h01
  have hu : u * u * u⁻¹ ∈ omega u := by
    rw [mul_inv_cancel_right]; exact mem_omega.2 (Or.inl rfl)
  obtain ⟨a, ha, -⟩ := hP.extends_unique u hu
  have hmap : ∀ y ∈ ℓ, a y ∈ ℓ := by
    intro y hy
    have hle : ℓ.map (a : P →ᵃ[k] P) ≤ ℓ := by
      rw [AffineSubspace.map_span, Set.image_pair]
      refine affineSpan_le.2 ?_
      rintro _ (rfl | rfl)
      · rw [AffineEquiv.coe_toAffineMap, ha]; exact right_mem_affineSpan_pair k _ _
      · rw [AffineEquiv.coe_toAffineMap, ha]; exact h2
    exact hle (AffineSubspace.mem_map.2 ⟨y, hy, rfl⟩)
  have hall : ∀ i : ℕ, φ ((u ^ i) s) ∈ ℓ := by
    intro i
    induction i with
    | zero => exact left_mem_affineSpan_pair k _ _
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply, ← ha]
      exact hmap _ ih
  have htop : ℓ = ⊤ := by
    rw [eq_top_iff, ← hP.affineSpan_eq_top]
    refine affineSpan_le.2 ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨i, hi⟩ := hP.circular.1.exists_pow_eq (hP.circular.2 s) (hP.circular.2 t)
    rw [← hi]
    exact hall i
  have hd := congrArg AffineSubspace.direction htop
  rw [AffineSubspace.direction_top, direction_affineSpan, vectorSpan_pair] at hd
  have h1 := finrank_span_singleton (K := k) (vsub_ne_zero.2 h01)
  rw [hd, finrank_top, hP.plane] at h1
  exact absurd h1 (by norm_num)

/-- **Page 11, Cor 2.** Let `P`, `P'` be isomorphic regular polygons (`e₀ : P ≅ P'`) and
`(s₀, v₀)` a flag of `P`. Then `θ ↦ θ(s₀, v₀)` is a bijection from `Isom(P, P')` onto the flags
of `(S', ω')`. Only `P` need be regular. -/
@[montpellier "78, 11"]
theorem cor2 [Finite S] {φ : S → P} {u : Perm S} {φ' : S' → P'} {u' : Perm S'}
    (hP : IsRegular k φ u) (e₀ : Iso k φ u φ' u') {s₀ : S} {v₀ : Perm S} (hv₀ : v₀ ∈ omega u) :
    Function.Bijective (fun e : Iso k φ u φ' u' =>
      (⟨(e.vert s₀, e.vert.permCongr v₀), permCongr_mem_omega e.map_omega hv₀⟩ :
        {r : S' × Perm S' // r.2 ∈ omega u'})) := by
  have hc := cor1 hP.circular e₀.vert e₀.map_omega (s₀ := s₀) hv₀
  constructor
  · intro e₁ e₂ h
    have hv : e₁.vert = e₂.vert :=
      congrArg Subtype.val (hc.1 (a₁ := ⟨e₁.vert, e₁.map_omega⟩) (a₂ := ⟨e₂.vert, e₂.map_omega⟩)
        (Subtype.ext (congrArg Subtype.val h)))
    have ha : e₁.aff.trans e₂.aff.symm = AffineEquiv.refl k P := by
      refine hP.eq_refl fun s => ?_
      rw [AffineEquiv.trans_apply, e₁.map_vert, hv, ← e₂.map_vert, AffineEquiv.symm_apply_apply]
    refine Iso.ext ?_ hv
    ext x
    have := congrArg (fun a : P ≃ᵃ[k] P => e₂.aff (a x)) ha
    simpa only [AffineEquiv.trans_apply, AffineEquiv.apply_symm_apply,
      AffineEquiv.refl_apply] using this
  · intro r
    obtain ⟨⟨θ, hθ⟩, hr⟩ := hc.2 r
    set g : Perm S := θ.trans e₀.vert.symm with hg
    have hgu : g * u * g⁻¹ ∈ omega u := by
      have e : g * u * g⁻¹ = e₀.vert.symm.permCongr (θ.permCongr u) := by
        ext x; simp [hg, Perm.mul_apply]
      rw [e]
      exact permCongr_mem_omega (symm_permCongr_mem_omega e₀.map_omega) hθ
    obtain ⟨a, ha, -⟩ := hP.extends_unique g hgu
    refine ⟨⟨a.trans e₀.aff, θ, fun s => ?_, hθ⟩, hr⟩
    rw [AffineEquiv.trans_apply, ha, e₀.map_vert, hg, trans_apply, apply_symm_apply]

/-- **Page 11, Scholie.** Pinned regular polygons are determined up to unique isomorphism: if
`P ≅ P'`, then for flags `(s₀, v₀)` of `P` and `(s₀', v₀')` of `P'` there is exactly one
isomorphism `P ≅ P'` carrying the first to the second. -/
@[montpellier "78, 11"]
theorem scholie [Finite S] {φ : S → P} {u : Perm S} {φ' : S' → P'} {u' : Perm S'}
    (hP : IsRegular k φ u) (e₀ : Iso k φ u φ' u') {s₀ : S} {v₀ : Perm S} (hv₀ : v₀ ∈ omega u)
    {s₀' : S'} {v₀' : Perm S'} (hv₀' : v₀' ∈ omega u') :
    ∃! e : Iso k φ u φ' u', e.vert s₀ = s₀' ∧ e.vert.permCongr v₀ = v₀' := by
  obtain ⟨e, he, hu⟩ := (cor2 hP e₀ hv₀).existsUnique ⟨(s₀', v₀'), hv₀'⟩
  refine ⟨e, ?_, fun e' he' => hu e' ?_⟩
  · have := congrArg Subtype.val he
    simp only [Prod.mk.injEq] at this
    exact this
  · exact Subtype.ext (Prod.ext he'.1 he'.2)

end Regular

end Grothendieck.Folder78Flags
