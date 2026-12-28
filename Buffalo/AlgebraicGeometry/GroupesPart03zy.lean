/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart03c
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 3: the restricted Lie algebra of a group scheme

Entry `3ULFIl_2Wis-19382` of `docs/buffalo-groupes/index.tex` (session of 11 July 1973): for every
group scheme `G` over a ring `R` of characteristic `p`, `Lie(G)` is a restricted Lie algebra, the
`p`-th power of a derivation being a derivation. No hypothesis is made on `G`, which need not be
affine nor flat.

`Lie(G)` is the Lie algebra of the left invariant derivations of the structure sheaf: the
`R`-derivations `D` of `𝒪_G` such that the derivation of `𝒪_{G × G}` equal to `D` along the second
factor and to `0` along the first one is compatible with `D` along the multiplication
`(x, y) ↦ xy`.

## Main definitions

* `sheafEnd X`: the algebra of the `R`-linear endomorphisms of the sheaf `𝒪_X`.
* `derLie X`: the Lie algebra of the derivations of `𝒪_X`.
* `LieG G`: the Lie algebra of the left invariant derivations of a group scheme `G`.
* `lieGRestricted`: over a field of characteristic `p`, the restricted Lie algebra `LieG G`.

## Main results

* `pow_mem_derLie`, `pow_mem_LieG`: over a ring of characteristic `p`, the `p`-th power of a
  derivation is a derivation, and the `p`-th power of an invariant derivation is invariant.
* `ad_pow_LieG`: `ad (D ^ p) = (ad D) ^ p`.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Opposite

universe u

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- In an associative algebra of characteristic `p`, `ad (x ^ p) = (ad x) ^ p`. -/
theorem lie_pow_char {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] (x y : B) : ⁅x ^ p, y⁆ = ((LieAlgebra.ad R B x) ^ p) y := by
  cases subsingleton_or_nontrivial B
  · exact Subsingleton.elim _ _
  have h1 : CharP (Module.End R B) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast (algebraMap R (Module.End R B)), CharP.cast_eq_zero, map_zero]
  have hc : Commute (LinearMap.mulLeft R x) (LinearMap.mulRight R x) :=
    LinearMap.commute_mulLeft_right (R := R) x x
  have h (z : B) : (LieAlgebra.ad R B z : Module.End R B) =
      LinearMap.mulLeft R z - LinearMap.mulRight R z := LinearMap.ext fun w ↦ rfl
  change LieAlgebra.ad R B (x ^ p) y = _
  rw [h, h, sub_pow_char_of_commute p hc, LinearMap.pow_mulLeft, LinearMap.pow_mulRight]

section Sheaf

variable {R : Type u} [CommRing R] {X Y Z : Over (Spec (.of R))}

/-- The sections of `𝒪_X` form an `R`-algebra. -/
noncomputable instance algSections (X : Over (Spec (.of R))) (U : X.left.Opens) :
    Algebra R Γ(X.left, U) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ X.hom.appTop ≫
    X.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.toAlgebra

theorem res_algebraMap {U V : X.left.Opens} (h : V ≤ U) (r : R) :
    X.left.presheaf.map (homOfLE h).op (algebraMap R Γ(X.left, U) r) =
      algebraMap R Γ(X.left, V) r := by
  change (X.left.presheaf.map _ ≫ X.left.presheaf.map _) (X.hom.appTop _) = _
  rw [← Functor.map_comp]
  rfl

theorem app_algebraMap (f : Y ⟶ X) (U : X.left.Opens) (r : R) :
    f.left.app U (algebraMap R Γ(X.left, U) r) = algebraMap R Γ(Y.left, f.left ⁻¹ᵁ U) r := by
  have h1 : Y.hom.appTop = X.hom.appTop ≫ f.left.appTop := by
    rw [← Scheme.Hom.comp_appTop, Over.w]
  have h2 := congr($(f.left.naturality (homOfLE (le_top : U ≤ ⊤)).op)
    (X.hom.appTop ((Scheme.ΓSpecIso (.of R)).inv r)))
  refine h2.trans ?_
  change Y.left.presheaf.map _ (f.left.appTop _) = Y.left.presheaf.map _ (Y.hom.appTop _)
  rw [h1]
  rfl

variable (X) in
/-- The algebra of the `R`-linear endomorphisms of the sheaf `𝒪_X`. -/
noncomputable def sheafEnd : Subalgebra R (∀ U : X.left.Opens, Module.End R Γ(X.left, U)) where
  carrier := {T | ∀ (U V : X.left.Opens) (h : V ≤ U) (a : Γ(X.left, U)),
    T V (X.left.presheaf.map (homOfLE h).op a) = X.left.presheaf.map (homOfLE h).op (T U a)}
  mul_mem' {S T} hS hT U V h a := (congrArg (S V) (hT U V h a)).trans (hS U V h _)
  add_mem' {S T} hS hT U V h a := by
    change S V _ + T V _ = _
    rw [hS, hT]
    exact (map_add _ _ _).symm
  algebraMap_mem' r U V h a := by
    change r • (X.left.presheaf.map (homOfLE h).op a : Γ(X.left, V)) =
      X.left.presheaf.map (homOfLE h).op (r • a)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, res_algebraMap]

/-- The endomorphism `T` of `𝒪_X` is a derivation. -/
def IsDer (T : sheafEnd X) : Prop :=
  ∀ (U : X.left.Opens) (a b : Γ(X.left, U)),
    T.val U (a * b) = a * T.val U b + b * T.val U a

/-- The endomorphisms `E` of `𝒪_Y` and `T` of `𝒪_X` correspond by `f : Y ⟶ X`. -/
def IsRelated (f : Y ⟶ X) (E : sheafEnd Y) (T : sheafEnd X) : Prop :=
  ∀ (U : X.left.Opens) (a : Γ(X.left, U)),
    E.val (f.left ⁻¹ᵁ U) (f.left.app U a) = f.left.app U (T.val U a)

namespace IsRelated

variable {f : Y ⟶ X} {E E' : sheafEnd Y} {T T' : sheafEnd X}

theorem mul (h : IsRelated f E T) (h' : IsRelated f E' T') : IsRelated f (E * E') (T * T') :=
  fun U a ↦ (congrArg (E.val _) (h' U a)).trans (h U _)

theorem add (h : IsRelated f E T) (h' : IsRelated f E' T') : IsRelated f (E + E') (T + T') :=
  fun U a ↦ by
    change E.val _ _ + E'.val _ _ = _
    rw [h, h']
    exact (map_add _ _ _).symm

theorem sub (h : IsRelated f E T) (h' : IsRelated f E' T') : IsRelated f (E - E') (T - T') :=
  fun U a ↦ by
    change E.val _ _ - E'.val _ _ = _
    rw [h, h']
    exact (map_sub _ _ _).symm

theorem smul (r : R) (h : IsRelated f E T) : IsRelated f (r • E) (r • T) := fun U a ↦ by
  change r • E.val _ _ = f.left.app U (r • T.val U a)
  rw [h, Algebra.smul_def, Algebra.smul_def, map_mul, app_algebraMap]

theorem zero : IsRelated f 0 0 := fun U _ ↦ (map_zero (f.left.app U).hom).symm

theorem one : IsRelated f 1 1 := fun _ _ ↦ rfl

theorem pow (h : IsRelated f E T) (n : ℕ) : IsRelated f (E ^ n) (T ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

end IsRelated

variable (X) in
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The Lie algebra of the `R`-derivations of `𝒪_X`, with the commutator as bracket. -/
noncomputable def derLie : LieSubalgebra R (sheafEnd X) where
  carrier := {T | IsDer T}
  zero_mem' U a b := by
    change (0 : Γ(X.left, U)) = a * 0 + b * 0
    simp
  add_mem' {S T} hS hT U a b := by
    change S.val U _ + T.val U _ = a * (S.val U b + T.val U b) + b * (S.val U a + T.val U a)
    rw [hS, hT]
    ring
  smul_mem' r T hT U a b := by
    change r • T.val U _ = a * (r • T.val U b) + b * (r • T.val U a)
    rw [hT, smul_add, mul_smul_comm, mul_smul_comm]
  lie_mem' {S T} hS hT U a b := by
    change S.val U (T.val U _) - T.val U (S.val U _) =
      a * (S.val U (T.val U b) - T.val U (S.val U b)) +
        b * (S.val U (T.val U a) - T.val U (S.val U a))
    rw [hT, hS, map_add, map_add, hS, hS, hT, hT]
    ring

theorem mem_derLie {T : sheafEnd X} : T ∈ derLie X ↔ IsDer T := Iff.rfl

/-- 3ULFIl_2Wis-19382 (5:23:02) [prop] In characteristic `p`, the `p`-th power of a derivation of
the structure sheaf is a derivation. -/
@[buffalo "3ULFIl_2Wis-19382"]
theorem pow_mem_derLie (p : ℕ) [Fact p.Prime] [CharP R p] {T : sheafEnd X} (hT : T ∈ derLie X) :
    T ^ p ∈ derLie X := fun U a b ↦ by
  let D : Derivation R Γ(X.left, U) Γ(X.left, U) := Derivation.mk' (T.val U) (hT U)
  obtain ⟨Dp, hDp⟩ := derivation_pow_char p D
  have h1 : ∀ c, (T ^ p).val U c = Dp c := fun c ↦ by
    rw [hDp]
    exact pow_apply_eq_iterate (T.val U) p c
  rw [h1, h1, h1, Dp.leibniz]
  rfl

end Sheaf

section Group

variable {R : Type u} [CommRing R] (G : Over (Spec (.of R))) [GrpObj G]

variable {G} in
/-- The derivation `T` of `𝒪_G` is left invariant: the derivation of `𝒪_{G × G}` equal to `0` along
the first factor and to `T` along the second one corresponds to `T` by the multiplication. -/
def IsInvariant (T : sheafEnd G) : Prop :=
  ∃ E ∈ derLie (G ⊗ G), IsRelated (fst G G) E 0 ∧ IsRelated (snd G G) E T ∧ IsRelated μ[G] E T

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The Lie algebra of a group scheme: the left invariant derivations of its structure sheaf. -/
noncomputable def LieG : LieSubalgebra R (sheafEnd G) where
  carrier := {T | T ∈ derLie G ∧ IsInvariant T}
  zero_mem' := ⟨zero_mem _, 0, zero_mem _, .zero, .zero, .zero⟩
  add_mem' := by
    rintro S T ⟨hS, E, hE, h1, h2, h3⟩ ⟨hT, F, hF, h1', h2', h3'⟩
    exact ⟨add_mem hS hT, E + F, add_mem hE hF, by simpa using h1.add h1', h2.add h2', h3.add h3'⟩
  smul_mem' := by
    rintro r T ⟨hT, E, hE, h1, h2, h3⟩
    exact ⟨(derLie G).smul_mem r hT, r • E, (derLie _).smul_mem r hE, by simpa using h1.smul r,
      h2.smul r, h3.smul r⟩
  lie_mem' := by
    rintro S T ⟨hS, E, hE, h1, h2, h3⟩ ⟨hT, F, hF, h1', h2', h3'⟩
    exact ⟨(derLie G).lie_mem hS hT, ⁅E, F⁆, (derLie _).lie_mem hE hF,
      sub_self (0 * 0 : sheafEnd G) ▸ zero_mul (0 : sheafEnd G) ▸
        (h1.mul h1').sub (h1'.mul h1), (h2.mul h2').sub (h2'.mul h2),
      (h3.mul h3').sub (h3'.mul h3)⟩

variable (p : ℕ) [hp : Fact p.Prime]

variable {G} in
/-- 3ULFIl_2Wis-19382 (5:23:02) [prop] **Let `G` be a group scheme over a ring of characteristic
`p`. The `p`-th power of a left invariant derivation is a left invariant derivation: `Lie(G)` is
stable under the `p`-th power.** -/
@[buffalo "3ULFIl_2Wis-19382"]
theorem pow_mem_LieG [CharP R p] {T : sheafEnd G} (hT : T ∈ LieG G) : T ^ p ∈ LieG G := by
  obtain ⟨hT, E, hE, h1, h2, h3⟩ := hT
  refine ⟨pow_mem_derLie p hT, E ^ p, pow_mem_derLie p hE, ?_, h2.pow p, h3.pow p⟩
  have := h1.pow p
  rwa [zero_pow hp.out.ne_zero] at this

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- 3ULFIl_2Wis-19382 (5:23:02) [prop] Over a ring of characteristic `p`, `ad (D ^ p) = (ad D) ^ p`.
Together with `(c D) ^ p = c ^ p D ^ p`, this is what makes `Lie(G)` a restricted Lie algebra. -/
@[buffalo "3ULFIl_2Wis-19382"]
theorem ad_pow_LieG [CharP R p] (X : Over (Spec (.of R))) (S T : sheafEnd X) :
    ⁅T ^ p, S⁆ = ((LieAlgebra.ad R (sheafEnd X) T) ^ p) S :=
  lie_pow_char p T S

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- 3ULFIl_2Wis-19382 (5:23:02) [prop] **The Lie algebra of any group scheme over a field of
characteristic `p` is a restricted Lie algebra**, for the `p`-th power of the derivations. -/
@[buffalo "3ULFIl_2Wis-19382"]
noncomputable def lieGRestricted (k : Type u) [Field k] [CharP k p] (G : Over (Spec (.of k)))
    [GrpObj G] : RestrictedLie k p (LieG G) where
  pmap T := ⟨(T : sheafEnd G) ^ p, pow_mem_LieG p T.property⟩
  faithful := ⟨AlgCat.of k (sheafEnd G), (LieG G).incl, Subtype.val_injective, fun _ ↦ rfl⟩

end Group

end Buffalo.Groupes.Part03
