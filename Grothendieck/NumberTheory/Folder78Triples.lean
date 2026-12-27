/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78ContourCat
import Grothendieck.Attr

/-!
# Folder 78, page 61: `n`-polygons and triples `(G⁺, {u, u⁻¹}, S)`

Page 61 of folder 78 (transcription `transcripts/78/batch-04.fr.tex`), Proposition (7.) d):
for `3 ≤ n ≤ +∞`, the functor
`Π ↦ (G⁺, {u_ω, u_{-ω}}, S)`
from `n`-polygons to triples is an equivalence of categories. A triple consists of a cyclic group
`G⁺` of order `n`, the pair of its two mutually inverse generators, and a `G⁺`-torsor `S`. Items
a)–c) are in `Folder78Contours` (`prop7_a`, `prop7_b`, `prop7_c`). The page numbers are those of
the archive (our transcription).

An `n`-polygon is taken as a `𝔊₁`-set (p. 55, `Folder78ContourCat`): admissible, transitive, with
stabilisers `⟨uⁿ⟩` (p. 56; `n = 0` stands for `n = ∞`). Its morphisms are its isomorphisms
(`Folder78Contours.Iso`). The morphisms of triples are the isomorphisms of groups that send the
pair to the pair, together with an equivariant bijection of the torsors.

* `G⁺` is `autPlus R`, the automorphisms that preserve the orientations.
* The pair is `{u_x | x ∈ R}` (`pairOf`). It equals `{u_{x₀}, u_{x₀}⁻¹}` (`pairOf_eq`).
* `S` is `R/σ₁` (`Verts`), a `G⁺`-torsor (`torsor_verts`, from `prop7_b`).

## Main results

* `functor`: the functor of the page.
* `functor_faithful`: `functor` is faithful (`3 ≤ n ≤ ∞`).
* `functor_full`: `functor` is full. The preimage of `φ` sends a flag `x₀` to the flag over
  `φ(x₀ mod σ₁)` whose `u` is `φ(u_{x₀})` (`isoOf`).
* `functor_essSurj`: `functor` is essentially surjective (`3 ≤ n ≤ ∞`). The polygon of a triple
  has flags `S × {u, u⁻¹}`, `σ₁(s, p) = (s, p⁻¹)` and `σ₀(s, p) = (p s, p⁻¹)` (`polyOf`).
* `prop7_d`: the equivalence of categories.

The Exercise of p. 61 (express `A` and `R` in terms of the triple) is answered by `polyOf`, but
not stated separately.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 60–61.
-/

@[expose] public section

universe u

namespace Grothendieck.Folder78Triples

open CategoryTheory (Category Functor)
open scoped CategoryTheory
open MulAction Folder78Contours Folder78Programme Folder78ContourCat

variable {R R' R'' : Type*} [MulAction G1 R] [MulAction G1 R'] [MulAction G1 R'']

/-! ## Lemmas on `u_ω` -/

theorem autCongr_apply (e : Iso R R') (φ : Iso R R) (x : R) :
    (Iso.autCongr e φ).toEquiv (e.toEquiv x) = e.toEquiv (φ.toEquiv x) := by
  change e.toEquiv (φ.toEquiv (e.toEquiv.symm (e.toEquiv x))) = _
  rw [Equiv.symm_apply_apply]

theorem mem_rotOrbit_map (e : Iso R R') (x₀ y : R) :
    e.toEquiv y ∈ rotOrbit (e.toEquiv x₀) ↔ y ∈ rotOrbit x₀ := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, e.toEquiv.injective (by rw [e.map_smul, hk])⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, (e.map_smul _ _).symm⟩

section Polygon

variable [IsPretransitive G1 R] [IsPretransitive G1 R']

theorem mem_autPlus_congr (hR : Admissible R) (hR' : Admissible R') (e : Iso R R')
    (φ : Iso R R) (x₀ : R) : φ ∈ autPlus R ↔ Iso.autCongr e φ ∈ autPlus R' := by
  rw [mem_autPlus_iff hR x₀, mem_autPlus_iff hR' (e.toEquiv x₀), autCongr_apply,
    mem_rotOrbit_map]

theorem autCongr_uOf (hR : Admissible R) (hR' : Admissible R') (e : Iso R R') (x : R) :
    Iso.autCongr e (uOf hR x) = uOf hR' (e.toEquiv x) :=
  iso_injective hR' (e.toEquiv x) (by
    change (Iso.autCongr e (uOf hR x)).toEquiv (e.toEquiv x) = (uOf hR' _).toEquiv _
    rw [autCongr_apply, uOf_apply, uOf_apply, e.map_smul])

/-- `u_ω` only depends on the orientation: `u_x` is `u_{x₀}` or its inverse. -/
theorem uOf_cases (hR : Admissible R) (x₀ x : R) :
    (x ∈ rotOrbit x₀ → uOf hR x = uOf hR x₀) ∧ (x ∈ refOrbit x₀ → uOf hR x = (uOf hR x₀)⁻¹) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    have h := isUOf_rot hR (ρ k • x₀)
    rw [rotOrbit_ρ_smul] at h
    exact h.unique hR (Rp := rotOrbit x₀) (y := x₀) ⟨0, by rw [ρ_zero, one_smul]⟩ (isUOf_rot hR x₀)
  · rintro ⟨k, rfl⟩
    have h := isUOf_rot hR (τ k • x₀)
    rw [rotOrbit_τ_smul] at h
    exact h.unique hR (Rp := refOrbit x₀) (y := τ k • x₀) ⟨k, rfl⟩ (isUOf_ref hR x₀)

theorem uOf_σ (hR : Admissible R) (x₀ : R) : uOf hR (σ • x₀) = (uOf hR x₀)⁻¹ :=
  (uOf_cases hR x₀ _).2 ⟨0, rfl⟩

theorem uOf_eq_or (hR : Admissible R) (x₀ x : R) :
    uOf hR x = uOf hR x₀ ∨ uOf hR x = (uOf hR x₀)⁻¹ := by
  rcases mem_rot_or_ref x₀ x with h | h
  · exact Or.inl ((uOf_cases hR x₀ x).1 h)
  · exact Or.inr ((uOf_cases hR x₀ x).2 h)

end Polygon

/-! ## The two categories -/

variable (n : ℕ)

/-- **Page 61.** An `n`-polygon (`n = 0` for `n = ∞`), as a `𝔊₁`-set (p. 55): an admissible
transitive `𝔊₁`-set whose flags have stabiliser `⟨uⁿ⟩` (p. 56). -/
structure Poly where
  /-- The flags. -/
  R : Type u
  [act : MulAction G1 R]
  adm : Admissible R
  [pre : IsPretransitive G1 R]
  [ne : Nonempty R]
  stab : ∀ x : R, stabilizer G1 x = Subgroup.zpowers (ρ n)

attribute [instance] Poly.act Poly.pre Poly.ne

/-- The `n`-polygons and their isomorphisms. -/
instance : Category (Poly.{u} n) where
  Hom X Y := Iso X.R Y.R
  id X := Iso.refl X.R
  comp e f := e.trans f
  id_comp _ := Iso.ext (Equiv.ext fun _ => rfl)
  comp_id _ := Iso.ext (Equiv.ext fun _ => rfl)
  assoc _ _ _ := Iso.ext (Equiv.ext fun _ => rfl)

/-- **Page 61, d).** A triple: a cyclic group `G⁺` of order `n`, the pair `{u, u⁻¹}` of mutually
inverse generators, and a `G⁺`-torsor `S`. -/
structure Triple where
  /-- The group `G⁺`. -/
  G : Type u
  [grp : Group G]
  card : Nat.card G = n
  /-- The pair `{u, u⁻¹}`. -/
  P : Set G
  gen : ∃ g : G, (∀ x : G, x ∈ Subgroup.zpowers g) ∧ P = {g, g⁻¹}
  /-- The torsor `S`. -/
  S : Type u
  [act : MulAction G S]
  [ne : Nonempty S]
  torsor : ∀ s t : S, ∃! g : G, g • s = t

attribute [instance] Triple.grp Triple.act Triple.ne

/-- Isomorphisms of triples: a group isomorphism sending the pair to the pair, and an equivariant
bijection of the torsors. -/
@[ext]
structure Triple.Hom (X Y : Triple.{u} n) where
  /-- The isomorphism of groups. -/
  f : X.G ≃* Y.G
  map_P : ∀ g, g ∈ X.P ↔ f g ∈ Y.P
  /-- The bijection of torsors. -/
  h : X.S ≃ Y.S
  map_smul : ∀ (g : X.G) (s : X.S), h (g • s) = f g • h s

instance : Category (Triple.{u} n) where
  Hom := Triple.Hom n
  id X := ⟨MulEquiv.refl X.G, fun _ => Iff.rfl, Equiv.refl X.S, fun _ _ => rfl⟩
  comp a b := ⟨a.f.trans b.f, fun g => (a.map_P g).trans (b.map_P _), a.h.trans b.h,
    fun g s => by
      change b.h (a.h (g • s)) = b.f (a.f g) • b.h (a.h s)
      rw [a.map_smul, b.map_smul]⟩

variable {n}

@[ext]
theorem Triple.hom_ext {X Y : Triple.{u} n} {a b : X ⟶ Y} (hf : Triple.Hom.f a = Triple.Hom.f b)
    (hh : Triple.Hom.h a = Triple.Hom.h b) : a = b :=
  Triple.Hom.ext hf hh

/-! ## The functor `Π ↦ (G⁺, {u_ω, u_{-ω}}, S)` -/

/-- The vertices `S = R/σ₁`. -/
def Verts (R : Type*) [MulAction G1 R] : Type _ := Quotient (rel (R := R) σ σ_mul_σ)

/-- The class of a flag in `S = R/σ₁`. -/
def vert (x : R) : Verts R := Quotient.mk _ x

theorem vert_eq_iff (x y : R) : vert x = vert y ↔ y = x ∨ y = σ • x := Quotient.eq

theorem vert_σ (x : R) : vert (σ • x) = vert x :=
  (vert_eq_iff _ _).2 (Or.inr (smul_smul_self σ_mul_σ x).symm)

/-- The map of vertices induced by an isomorphism. -/
def vertsMap (e : Iso R R') : Verts R → Verts R' :=
  Quotient.map e.toEquiv fun a b (h : b = a ∨ b = σ • a) => by
    change e.toEquiv b = e.toEquiv a ∨ e.toEquiv b = σ • e.toEquiv a
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (e.map_smul _ _)

theorem vertsMap_vert (e : Iso R R') (x : R) : vertsMap e (vert x) = vert (e.toEquiv x) := rfl

instance : MulAction (autPlus R) (Verts R) where
  smul ψ := vertsMap (ψ : Iso R R)
  one_smul s := by
    induction s using Quotient.ind with
    | _ x => rfl
  mul_smul _ _ s := by
    induction s using Quotient.ind with
    | _ x => rfl

theorem smul_vert (ψ : autPlus R) (x : R) : ψ • vert x = vert ((ψ : Iso R R).toEquiv x) := rfl

instance [Nonempty R] : Nonempty (Verts R) := ⟨vert (Classical.arbitrary R)⟩

theorem eq_σ_comm (y z : R) : y = σ • z ↔ z = σ • y := by
  constructor <;> rintro rfl <;> rw [smul_smul_self σ_mul_σ]

section Obj

variable [IsPretransitive G1 R] (hR : Admissible R)

include hR in
/-- **Page 60, b).** `S = R/σ₁` is a `G⁺`-torsor. -/
theorem torsor_verts (s t : Verts R) : ∃! ψ : autPlus R, ψ • s = t := by
  induction s using Quotient.ind with
  | _ x =>
  induction t using Quotient.ind with
  | _ y =>
  obtain ⟨ψ, hψ, huniq⟩ := prop7_b hR (Or.inl rfl : σ = σ ∨ σ = σ₀) x y
  have key : ∀ φ : autPlus R, φ • vert x = vert y ↔
      ((φ : Iso R R).toEquiv x = y ∨ (φ : Iso R R).toEquiv x = σ • y) := fun φ => by
    rw [smul_vert, vert_eq_iff, eq_σ_comm, eq_comm (a := y)]
  exact ⟨ψ, (key ψ).2 hψ, fun φ hφ => huniq φ ((key φ).1 hφ)⟩

/-- `u_{x₀}` as an element of `G⁺`. -/
noncomputable def gen0 (x₀ : R) : autPlus R := ⟨uOf hR x₀, uOf_mem hR x₀⟩

theorem mem_zpowers_gen0 (x₀ : R) (ψ : autPlus R) : ψ ∈ Subgroup.zpowers (gen0 hR x₀) := by
  have h : (ψ : Iso R R) ∈ Subgroup.zpowers (uOf hR x₀) := autPlus_eq_zpowers hR x₀ ▸ ψ.property
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
  exact Subgroup.mem_zpowers_iff.2 ⟨k, Subtype.ext (by rw [SubgroupClass.coe_zpow]; exact hk)⟩

/-- The pair `{u_ω, u_{-ω}}`: the `u_ω` for the orientations `ω` of `Π`. -/
def pairOf : Set (autPlus R) := {ψ | ∃ x : R, (ψ : Iso R R) = uOf hR x}

theorem pairOf_eq (x₀ : R) : pairOf hR = {gen0 hR x₀, (gen0 hR x₀)⁻¹} := by
  ext ψ
  constructor
  · rintro ⟨x, hx⟩
    rcases uOf_eq_or hR x₀ x with h | h
    · exact Or.inl (Subtype.ext (hx.trans h))
    · exact Or.inr (Subtype.ext (hx.trans h))
  · rintro (rfl | rfl)
    · exact ⟨x₀, rfl⟩
    · exact ⟨σ • x₀, (uOf_σ hR x₀).symm⟩

end Obj

/-- The group isomorphism `G⁺ ≃ G'⁺` induced by an isomorphism of polygons. -/
noncomputable def plusEquiv [IsPretransitive G1 R] [IsPretransitive G1 R'] [Nonempty R]
    (hR : Admissible R) (hR' : Admissible R') (e : Iso R R') : autPlus R ≃* autPlus R' where
  toFun φ := ⟨Iso.autCongr e φ,
    (mem_autPlus_congr hR hR' e φ (Classical.arbitrary R)).1 φ.property⟩
  invFun ψ := ⟨(Iso.autCongr e).symm ψ, (mem_autPlus_congr hR hR' e _ (Classical.arbitrary R)).2
    (by rw [MulEquiv.apply_symm_apply]; exact ψ.property)⟩
  left_inv φ := Subtype.ext ((Iso.autCongr e).symm_apply_apply (φ : Iso R R))
  right_inv ψ := Subtype.ext ((Iso.autCongr e).apply_symm_apply ψ)
  map_mul' φ ψ := Subtype.ext (map_mul (Iso.autCongr e) (φ : Iso R R) ψ)

theorem coe_plusEquiv [IsPretransitive G1 R] [IsPretransitive G1 R'] [Nonempty R]
    (hR : Admissible R) (hR' : Admissible R') (e : Iso R R') (φ : autPlus R) :
    (plusEquiv hR hR' e φ : Iso R' R') = Iso.autCongr e φ := rfl

/-- The bijection `S ≃ S'` induced by an isomorphism of polygons. -/
def vertsEquiv (e : Iso R R') : Verts R ≃ Verts R' where
  toFun := vertsMap e
  invFun := vertsMap e.symm
  left_inv s := by
    induction s using Quotient.ind with
    | _ x => exact congrArg vert (e.toEquiv.symm_apply_apply x)
  right_inv s := by
    induction s using Quotient.ind with
    | _ x => exact congrArg vert (e.toEquiv.apply_symm_apply x)

theorem vertsEquiv_vert (e : Iso R R') (x : R) : vertsEquiv e (vert x) = vert (e.toEquiv x) :=
  rfl

theorem vertsEquiv_smul [IsPretransitive G1 R] [IsPretransitive G1 R'] [Nonempty R]
    (hR : Admissible R) (hR' : Admissible R') (e : Iso R R') (ψ : autPlus R) (s : Verts R) :
    vertsEquiv e (ψ • s) = plusEquiv hR hR' e ψ • vertsEquiv e s := by
  induction s using Quotient.ind with
  | _ x => exact congrArg vert (autCongr_apply e ψ x).symm

/-- **Page 61, d).** The functor `Π ↦ (G⁺, {u_ω, u_{-ω}}, S)` from `n`-polygons to triples. -/
noncomputable def functor : Poly.{u} n ⥤ Triple.{u} n where
  obj X :=
    { G := autPlus X.R
      card := (prop7_a X.adm (Classical.arbitrary X.R) (X.stab _)).2.1
      P := pairOf X.adm
      gen := ⟨gen0 X.adm (Classical.arbitrary X.R), mem_zpowers_gen0 X.adm _, pairOf_eq X.adm _⟩
      S := Verts X.R
      torsor := torsor_verts X.adm }
  map {X Y} e :=
    { f := plusEquiv X.adm Y.adm e
      map_P := fun ψ => by
        constructor
        · rintro ⟨x, hx⟩
          exact ⟨e.toEquiv x, by rw [coe_plusEquiv, hx, autCongr_uOf X.adm Y.adm]⟩
        · rintro ⟨x', hx'⟩
          refine ⟨e.toEquiv.symm x', (Iso.autCongr e).injective ?_⟩
          rw [← coe_plusEquiv X.adm Y.adm, hx', autCongr_uOf X.adm Y.adm,
            Equiv.apply_symm_apply]
      h := vertsEquiv e
      map_smul := vertsEquiv_smul X.adm Y.adm e }
  map_id X := Triple.hom_ext (MulEquiv.ext fun _ => Subtype.ext (Iso.ext (Equiv.ext fun _ => rfl)))
    (Equiv.ext (Quotient.ind fun _ => rfl))
  map_comp _ _ := Triple.hom_ext
    (MulEquiv.ext fun _ => Subtype.ext (Iso.ext (Equiv.ext fun _ => rfl)))
    (Equiv.ext (Quotient.ind fun _ => rfl))

theorem functor_map_f {X Y : Poly.{u} n} (e : X ⟶ Y) :
    Triple.Hom.f (functor.map e) = plusEquiv X.adm Y.adm e := rfl

theorem functor_map_h {X Y : Poly.{u} n} (e : X ⟶ Y) :
    Triple.Hom.h (functor.map e) = vertsEquiv e := rfl

/-! ### Faithful and full (`3 ≤ n ≤ ∞`) -/

variable (hn : n = 0 ∨ 3 ≤ n)

include hn in
/-- For `3 ≤ n ≤ ∞`, `u_ω ≠ u_{-ω}`. -/
theorem uOf_ne_inv (X : Poly.{u} n) (y : X.R) : uOf X.adm y ≠ (uOf X.adm y)⁻¹ := by
  intro h
  have h2 : uOf X.adm y ^ 2 = 1 := by
    rw [sq]
    nth_rewrite 2 [h]
    exact mul_inv_cancel _
  have hd := orderOf_dvd_of_pow_eq_one h2
  rw [orderOf_uOf X.adm y (X.stab y)] at hd
  rcases hn with rfl | hn
  · exact two_ne_zero (Nat.eq_zero_of_zero_dvd hd)
  · have := Nat.le_of_dvd two_pos hd
    omega

include hn in
theorem functor_faithful : (functor.{u} (n := n)).Faithful where
  map_injective {X Y} e e' h := by
    have hf : plusEquiv X.adm Y.adm e = plusEquiv X.adm Y.adm e' := congrArg Triple.Hom.f h
    have hh : vertsEquiv e = vertsEquiv e' := congrArg Triple.Hom.h h
    let x₀ := Classical.arbitrary X.R
    have hv : vertsEquiv e (vert x₀) = vertsEquiv e' (vert x₀) := DFunLike.congr_fun hh _
    rw [vertsEquiv_vert, vertsEquiv_vert] at hv
    rcases (vert_eq_iff _ _).1 hv with h1 | h1
    · exact (cor2 X.adm e x₀).1 h1.symm
    · exfalso
      have hg : Iso.autCongr e (uOf X.adm x₀) = Iso.autCongr e' (uOf X.adm x₀) :=
        congrArg (fun k => ((k (gen0 X.adm x₀) : autPlus Y.R) : Iso Y.R Y.R)) hf
      rw [autCongr_uOf X.adm Y.adm, autCongr_uOf X.adm Y.adm, h1, uOf_σ] at hg
      exact uOf_ne_inv hn Y _ hg

section Full

variable {X Y : Poly.{u} n} (φ : functor.obj X ⟶ functor.obj Y)

/-- The group part of `φ`. -/
def fφ : autPlus X.R ≃* autPlus Y.R := Triple.Hom.f φ

/-- The torsor part of `φ`. -/
def hφ : Verts X.R ≃ Verts Y.R := Triple.Hom.h φ

theorem hφ_smul (ψ : autPlus X.R) (s : Verts X.R) : hφ φ (ψ • s) = fφ φ ψ • hφ φ s :=
  Triple.Hom.map_smul φ ψ s

theorem fφ_mem (ψ : autPlus X.R) (h : ψ ∈ pairOf X.adm) : fφ φ ψ ∈ pairOf Y.adm :=
  (Triple.Hom.map_P φ ψ).1 h

/-- The flag `x₀` of `X`. -/
noncomputable def x0 : X.R := Classical.arbitrary X.R

/-- A flag over `φ(x₀ mod σ₁)`. -/
noncomputable def y0 : Y.R := (hφ φ (vert (x0 (X := X)))).out

theorem vert_y0 : vert (y0 φ) = hφ φ (vert (x0 (X := X))) :=
  Quotient.out_eq _

open Classical in
/-- The flag of `Y` over `φ(x₀ mod σ₁)` in the orientation given by `φ(u_{x₀})`. -/
noncomputable def x0' : Y.R :=
  if fφ φ (gen0 X.adm x0) = gen0 Y.adm (y0 φ) then y0 φ else σ • y0 φ

theorem vert_x0' : vert (x0' φ) = hφ φ (vert (x0 (X := X))) := by
  unfold x0'
  split_ifs
  · exact vert_y0 φ
  · rw [vert_σ, vert_y0]

theorem uOf_x0' : uOf Y.adm (x0' φ) = (fφ φ (gen0 X.adm x0) : Iso Y.R Y.R) := by
  have hm := fφ_mem φ (gen0 X.adm x0) ⟨x0, rfl⟩
  rw [pairOf_eq Y.adm (y0 φ)] at hm
  unfold x0'
  split_ifs with h
  · rw [h]; rfl
  · rcases hm with h' | h'
    · exact absurd h' h
    · rw [h', uOf_σ]; rfl

/-- The isomorphism of polygons sending `x₀` to `x₀'`. -/
noncomputable def isoOf : X ⟶ Y :=
  (existsUnique_iso (x0 (X := X)) (x0' φ) ((X.stab _).trans (Y.stab _).symm)).exists.choose

theorem isoOf_x0 : (isoOf φ : Iso X.R Y.R).toEquiv x0 = x0' φ :=
  (existsUnique_iso (x0 (X := X)) (x0' φ) ((X.stab _).trans (Y.stab _).symm)).exists.choose_spec

theorem map_isoOf : functor.map (isoOf φ) = φ := by
  have hgen : plusEquiv X.adm Y.adm (isoOf φ) (gen0 X.adm x0) = fφ φ (gen0 X.adm x0) :=
    Subtype.ext (by
      rw [coe_plusEquiv, ← uOf_x0', ← isoOf_x0 φ, ← autCongr_uOf X.adm Y.adm]; rfl)
  have hf : plusEquiv X.adm Y.adm (isoOf φ) = fφ φ := by
    refine MulEquiv.ext fun ψ => ?_
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_gen0 X.adm x0 ψ)
    rw [map_zpow, map_zpow, hgen]
  have hh : vertsEquiv (isoOf φ) = hφ φ := by
    refine Equiv.ext fun s => ?_
    obtain ⟨ψ, rfl, -⟩ := torsor_verts X.adm (vert x0) s
    rw [vertsEquiv_smul X.adm Y.adm, hf, hφ_smul, vertsEquiv_vert, isoOf_x0, vert_x0']
  exact Triple.hom_ext hf hh

end Full

theorem functor_full : (functor.{u} (n := n)).Full where
  map_surjective φ := ⟨isoOf φ, map_isoOf φ⟩

/-! ### Essentially surjective (`3 ≤ n ≤ ∞`) -/

/-- A morphism of triples is invertible. -/
def Triple.isoOfHom {X Y : Triple.{u} n} (a : X ⟶ Y) : X ≅ Y where
  hom := a
  inv := (⟨(Triple.Hom.f a).symm, fun g => by
      rw [Triple.Hom.map_P a, MulEquiv.apply_symm_apply],
    (Triple.Hom.h a).symm, fun g s => by
      rw [Equiv.symm_apply_eq, Triple.Hom.map_smul, MulEquiv.apply_symm_apply,
        Equiv.apply_symm_apply]⟩ : Triple.Hom n Y X)
  hom_inv_id := Triple.Hom.ext (MulEquiv.ext fun g => (Triple.Hom.f a).symm_apply_apply g)
    (Equiv.ext fun s => (Triple.Hom.h a).symm_apply_apply s)
  inv_hom_id := Triple.Hom.ext (MulEquiv.ext fun g => (Triple.Hom.f a).apply_symm_apply g)
    (Equiv.ext fun s => (Triple.Hom.h a).apply_symm_apply s)

include hn in
theorem ne_inv_of_orderOf {G : Type*} [Group G] {x : G} (hx : orderOf x = n) : x ≠ x⁻¹ := by
  intro h
  have h2 : x ^ 2 = 1 := by
    rw [sq]
    nth_rewrite 2 [h]
    exact mul_inv_cancel _
  have hd := orderOf_dvd_of_pow_eq_one h2
  rw [hx] at hd
  rcases hn with rfl | hn
  · exact two_ne_zero (Nat.eq_zero_of_zero_dvd hd)
  · have := Nat.le_of_dvd two_pos hd
    omega

section Model

variable (T : Triple.{u} n)

/-- A generator in the pair. -/
noncomputable def g0 : T.G := T.gen.choose

theorem g0_spec : (∀ x : T.G, x ∈ Subgroup.zpowers (g0 T)) ∧ T.P = {g0 T, (g0 T)⁻¹} :=
  T.gen.choose_spec

theorem mem_P {p : T.G} : p ∈ T.P ↔ p = g0 T ∨ p = (g0 T)⁻¹ := by
  rw [(g0_spec T).2]
  rfl

theorem g0_mem : g0 T ∈ T.P := (mem_P T).2 (Or.inl rfl)

theorem zpowers_of_mem {p : T.G} (hp : p ∈ T.P) (x : T.G) : x ∈ Subgroup.zpowers p := by
  rcases (mem_P T).1 hp with rfl | rfl
  · exact (g0_spec T).1 x
  · rw [Subgroup.zpowers_inv]
    exact (g0_spec T).1 x

theorem orderOf_of_mem {p : T.G} (hp : p ∈ T.P) : orderOf p = n :=
  (orderOf_eq_card_of_forall_mem_zpowers (zpowers_of_mem T hp)).trans T.card

theorem inv_mem_P {p : T.G} (hp : p ∈ T.P) : p⁻¹ ∈ T.P := by
  rcases (mem_P T).1 hp with rfl | rfl
  · exact (mem_P T).2 (Or.inr rfl)
  · exact (mem_P T).2 (Or.inl (inv_inv _))

theorem eq_or_eq_inv {p q : T.G} (hp : p ∈ T.P) (hq : q ∈ T.P) : q = p ∨ q = p⁻¹ := by
  rcases (mem_P T).1 hp with rfl | rfl <;> rcases (mem_P T).1 hq with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr (inv_inv _).symm
  · exact Or.inl rfl

theorem comm (a b : T.G) : a * b = b * a := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 ((g0_spec T).1 a)
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 ((g0_spec T).1 b)
  exact (Commute.zpow_zpow_self _ i j).eq

theorem eq_one_of_smul {g : T.G} {s : T.S} (h : g • s = s) : g = 1 :=
  (T.torsor s s).unique h (one_smul _ s)

/-- The flags of the polygon of a triple: a vertex and an element of the pair. -/
@[ext]
structure Flg where
  /-- The vertex. -/
  s : T.S
  /-- The orientation, as an element of the pair. -/
  p : T.P

variable {T}

/-- `σ₁(s, p) = (s, p⁻¹)`. -/
def fv (x : Flg T) : Flg T := ⟨x.s, ⟨x.p.val⁻¹, inv_mem_P T x.p.property⟩⟩

/-- `σ₀(s, p) = (p s, p⁻¹)`. -/
def fe (x : Flg T) : Flg T := ⟨x.p.val • x.s, ⟨x.p.val⁻¹, inv_mem_P T x.p.property⟩⟩

theorem fv_fv (x : Flg T) : fv (fv x) = x := Flg.ext rfl (Subtype.ext (inv_inv _))

theorem fe_fe (x : Flg T) : fe (fe x) = x :=
  Flg.ext (inv_smul_smul x.p.val x.s) (Subtype.ext (inv_inv _))

variable (T) in
/-- The action of `𝔊₁` on the flags of the model. -/
def actT : G1 →* Equiv.Perm (Flg T) :=
  liftD (Function.Involutive.toPerm fv fv_fv) (Function.Involutive.toPerm fe fe_fe)
    (Equiv.ext fv_fv) (Equiv.ext fe_fe)

instance : MulAction G1 (Flg T) := MulAction.compHom _ (actT T)

theorem σ_smul' (x : Flg T) : σ • x = fv x := by
  change actT T σ x = _
  rw [actT, liftD_σ]
  rfl

theorem σ₀_smul' (x : Flg T) : σ₀ • x = fe x := by
  change actT T σ₀ x = _
  rw [actT, liftD_σ₀]
  rfl

theorem ρ_one_smul (x : Flg T) : ρ 1 • x = ⟨x.p.val • x.s, x.p⟩ := by
  rw [← u, u_eq, mul_smul, σ₀_smul', σ_smul']
  exact Flg.ext rfl (Subtype.ext (inv_inv _))

theorem ρ_smul (k : ℤ) (x : Flg T) : ρ k • x = ⟨x.p.val ^ k • x.s, x.p⟩ := by
  induction k using Int.induction_on generalizing x with
  | zero => rw [ρ_zero, one_smul, zpow_zero, one_smul]
  | succ k ih => rw [← ρ_mul_ρ, mul_smul, ρ_one_smul, ih, zpow_add_one, mul_smul]
  | pred k ih =>
    have h : x = ρ 1 • (⟨x.p.val⁻¹ • x.s, x.p⟩ : Flg T) := by
      rw [ρ_one_smul]
      exact Flg.ext (smul_inv_smul _ _).symm rfl
    conv_lhs => rw [h, smul_smul, ρ_mul_ρ, sub_add_cancel]
    rw [ih, zpow_sub_one, mul_smul]

theorem τ_smul (k : ℤ) (x : Flg T) :
    τ k • x = ⟨x.p.val ^ k • x.s, ⟨x.p.val⁻¹, inv_mem_P T x.p.property⟩⟩ := by
  rw [show τ k = σ * ρ k by rw [σ, τ_mul_ρ, zero_add], mul_smul, ρ_smul, σ_smul']
  rfl

include hn in
theorem p_ne_inv (x : Flg T) : x.p.val ≠ x.p.val⁻¹ :=
  ne_inv_of_orderOf hn (orderOf_of_mem T x.p.property)

include hn in
theorem flg_admissible : Admissible (Flg T) := fun x => by
  rw [σ_smul', σ₀_smul']
  refine ⟨fun h => p_ne_inv hn x (congrArg (fun y => y.p.val) h).symm,
    fun h => p_ne_inv hn x (congrArg (fun y => y.p.val) h).symm, fun h => ?_⟩
  have h1 : x.p.val = 1 := eq_one_of_smul T (congrArg Flg.s h)
  exact p_ne_inv hn x (by rw [h1, inv_one])

instance : IsPretransitive G1 (Flg T) where
  exists_smul_eq x y := by
    obtain ⟨g, hg, -⟩ := T.torsor x.s y.s
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (zpowers_of_mem T x.p.property g)
    rcases eq_or_eq_inv T x.p.property y.p.property with h | h
    · exact ⟨ρ k, by rw [ρ_smul]; exact Flg.ext hg (Subtype.ext h.symm)⟩
    · exact ⟨τ k, by rw [τ_smul]; exact Flg.ext hg (Subtype.ext h.symm)⟩

instance : Nonempty (Flg T) := ⟨⟨Classical.arbitrary T.S, ⟨g0 T, g0_mem T⟩⟩⟩

include hn in
theorem flg_stab (x : Flg T) : stabilizer G1 x = Subgroup.zpowers (ρ n) := by
  ext g
  rw [mem_stabilizer_iff]
  rcases G1_cases g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have key : (orderOf x.p.val : ℤ) ∣ k ↔ x.p.val ^ k = 1 := orderOf_dvd_iff_zpow_eq_one
    rw [orderOf_of_mem T x.p.property] at key
    rw [ρ_smul, mem_zpowers_ρ, key]
    constructor
    · intro h
      exact eq_one_of_smul T (congrArg Flg.s h)
    · intro h
      rw [h, one_smul]
  · refine iff_of_false (fun h => ?_) (τ_notMem_zpowers_ρ _ _)
    rw [τ_smul] at h
    exact p_ne_inv hn x (congrArg (fun y => y.p.val) h).symm

variable (T) in
/-- **Page 61, d).** The `n`-polygon of a triple `(G⁺, {u, u⁻¹}, S)`: flags `S × {u, u⁻¹}`,
`σ₁(s, p) = (s, p⁻¹)`, `σ₀(s, p) = (p s, p⁻¹)`. -/
noncomputable def polyOf : Poly.{u} n where
  R := Flg T
  adm := flg_admissible hn
  stab := flg_stab hn

/-- The translation by `g ∈ G⁺` as an automorphism of the polygon. -/
def transl (g : T.G) : Iso (Flg T) (Flg T) where
  toEquiv :=
    { toFun := fun x => ⟨g • x.s, x.p⟩
      invFun := fun x => ⟨g⁻¹ • x.s, x.p⟩
      left_inv := fun x => Flg.ext (inv_smul_smul g x.s) rfl
      right_inv := fun x => Flg.ext (smul_inv_smul g x.s) rfl }
  map_smul := equivariant_of _ (fun _ => by rw [σ_smul', σ_smul']; rfl)
    (fun x => by
      rw [σ₀_smul', σ₀_smul']
      exact Flg.ext (by change g • x.p.val • x.s = x.p.val • g • x.s; rw [smul_smul,
        smul_smul, comm T]) rfl)

theorem transl_apply (g : T.G) (x : Flg T) : (transl g).toEquiv x = ⟨g • x.s, x.p⟩ := rfl

variable (T) in
/-- `g ↦ (s, p) ↦ (g s, p)`, a homomorphism `G⁺ → Aut(Π)`. -/
def translHom : T.G →* Iso (Flg T) (Flg T) where
  toFun := transl
  map_one' := Iso.ext (Equiv.ext fun _ => Flg.ext (one_smul _ _) rfl)
  map_mul' g h := Iso.ext (Equiv.ext fun x => Flg.ext (mul_smul g h x.s) rfl)

theorem transl_injective : Function.Injective (transl (T := T)) := fun g h e => by
  let x : Flg T := Classical.arbitrary _
  have := congrArg (fun φ : Iso (Flg T) (Flg T) => (φ.toEquiv x).s) e
  change g • x.s = h • x.s at this
  have h1 : (g⁻¹ * h) • x.s = x.s := by rw [mul_smul, ← this, inv_smul_smul]
  exact inv_mul_eq_one.1 (eq_one_of_smul T h1)

include hn in
theorem uOf_flg (x : Flg T) : uOf (flg_admissible hn) x = transl x.p.val :=
  iso_injective (flg_admissible hn) x (by
    change (uOf _ x).toEquiv x = (transl x.p.val).toEquiv x
    rw [uOf_apply, ρ_one_smul, transl_apply])

include hn in
theorem transl_mem (g : T.G) : transl g ∈ autPlus (Flg T) := by
  let x : Flg T := Classical.arbitrary _
  rw [mem_autPlus_iff (flg_admissible hn) x]
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (zpowers_of_mem T x.p.property g)
  exact ⟨k, by rw [ρ_smul, transl_apply]⟩

variable (T) in
/-- `G⁺ ≃ Aut⁺(Π)` for the polygon of a triple. -/
noncomputable def translEquiv : T.G ≃* autPlus (Flg T) :=
  MulEquiv.ofBijective ((translHom T).codRestrict _ (transl_mem hn))
    ⟨fun g h e => transl_injective (congrArg Subtype.val e), fun ψ => by
      let x : Flg T := Classical.arbitrary _
      obtain ⟨k, hk⟩ := (mem_autPlus_iff (flg_admissible hn) x _).1 ψ.property
      refine ⟨x.p.val ^ k, Subtype.ext (iso_injective (flg_admissible hn) x ?_)⟩
      change (transl _).toEquiv x = (ψ : Iso (Flg T) (Flg T)).toEquiv x
      rw [transl_apply, ← hk, ρ_smul]⟩

theorem coe_translEquiv (g : T.G) : (translEquiv hn T g : Iso (Flg T) (Flg T)) = transl g := rfl

end Model

section Model

variable {T : Triple.{u} n}

include hn in
theorem pairOf_iff (ψ : autPlus (Flg T)) :
    ψ ∈ pairOf (flg_admissible hn) ↔ (translEquiv hn T).symm ψ ∈ T.P := by
  obtain ⟨g, rfl⟩ := (translEquiv hn T).surjective ψ
  rw [MulEquiv.symm_apply_apply]
  constructor
  · rintro ⟨x, hx⟩
    rw [coe_translEquiv, uOf_flg hn] at hx
    rw [transl_injective hx]
    exact x.p.property
  · intro hg
    exact ⟨⟨Classical.arbitrary T.S, ⟨g, hg⟩⟩, by rw [coe_translEquiv, uOf_flg hn]⟩

variable (T) in
/-- The vertices of the polygon of a triple are the elements of `S`. -/
noncomputable def vertsEquivT : Verts (Flg T) ≃ T.S where
  toFun := Quotient.lift (fun x : Flg T => x.s) fun a b h => by
    rcases (h : b = a ∨ b = σ • a) with rfl | rfl
    · rfl
    · rw [σ_smul']
      rfl
  invFun s := vert ⟨s, ⟨g0 T, g0_mem T⟩⟩
  left_inv s := by
    induction s using Quotient.ind with
    | _ x =>
      change vert ⟨x.s, ⟨g0 T, g0_mem T⟩⟩ = vert x
      rw [vert_eq_iff]
      rcases (mem_P T).1 x.p.property with h | h
      · exact Or.inl (Flg.ext rfl (Subtype.ext h))
      · rw [σ_smul']
        exact Or.inr (Flg.ext rfl (Subtype.ext h))
  right_inv _ := rfl

theorem vertsEquivT_smul (ψ : autPlus (Flg T)) (s : Verts (Flg T)) :
    vertsEquivT T (ψ • s) = (translEquiv hn T).symm ψ • vertsEquivT T s := by
  obtain ⟨g, rfl⟩ := (translEquiv hn T).surjective ψ
  rw [MulEquiv.symm_apply_apply]
  induction s using Quotient.ind with
  | _ x => rfl

variable (T) in
/-- The isomorphism of triples `F(Π_T) ≅ T`. -/
noncomputable def homOf : functor.obj (polyOf hn T) ⟶ T :=
  (⟨(translEquiv hn T).symm, pairOf_iff hn, vertsEquivT T, vertsEquivT_smul hn⟩ :
    Triple.Hom n (functor.obj (polyOf hn T)) T)

end Model

include hn in
theorem functor_essSurj : (functor.{u} (n := n)).EssSurj where
  mem_essImage T := ⟨polyOf hn T, ⟨Triple.isoOfHom (homOf hn T)⟩⟩

include hn in
/-- **Page 61, Proposition (7.) d).** For `3 ≤ n ≤ ∞` (`n = 0` for `n = ∞`), the functor
`Π ↦ (G⁺, {u_ω, u_{-ω}}, S)` from `n`-polygons to triples formed by a cyclic group `G⁺` of
order `n`, the pair of its two mutually inverse generators `u_ω`, `u_{-ω}`, and a `G⁺`-torsor
`S`, is an equivalence of categories. -/
@[montpellier "78, 61"]
theorem prop7_d : (functor.{u} (n := n)).IsEquivalence where
  faithful := functor_faithful hn
  full := functor_full
  essSurj := functor_essSurj hn

end Grothendieck.Folder78Triples
