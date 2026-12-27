/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_3FourPoints
import Grothendieck.Attr

/-!
# The group `Autext_lac(Π_{0,4})` as an extension

Folder 148, page 19, has a diagram with the arrow `𝒯_{0,4} → 𝒯′_{0,4}`, of kernel `V(4)`, and the
arrow `𝒯_{0,4} → 𝔖₄`, of kernel `π_{0,3}`. `Folder148FourPoints` proves these two sequences for the
group `T04 = Aut(Π_{1,1})/Π_{0,4}`, and `Folder140_3FourPoints` proves that this group is
`Autext_lac(Π_{0,4})`, the group of the exterior automorphisms of `Π_{0,4}` that permute the classes
of the four loops, up to a common inversion. This file states the consequences for
`Autext_lac(Π_{0,4})`:

* `toPGL4`, `toPGL4_surjective`, `kerToPGL4Equiv`: `1 → V(4) → Autext_lac(Π_{0,4}) → PGL(2, ℤ) → 1`;
* `section4`, `range_section4`: this sequence splits; for each loop, the subgroup `stab i` that
  fixes its class is the image of a section. We have found this statement on no page;
* `pure4`, `pure4Equiv`: the exterior automorphisms that fix the classes of the four loops form a
  free group on two generators;
* `stabPlus`, `stabPlusEquiv`: those that fix the class of one loop and respect the orientation form
  a group isomorphic to `PSL(2, ℤ)`.

Page 179 of folder 144 writes `SL(2, ℤ)/±1` and its subgroup `Π_{0,3}` under `𝒯^{!+}_{0,4}`. The two
groups of the last two points are of this form. If `!` means that the four classes are fixed, the
group `𝒯^{!+}_{0,4}` should correspond to `pure4`, and `SL(2, ℤ)/±1` to `stabPlus`. We do not settle
the meaning of the sign on that page, and we do not tag these statements with it. Page 19 of folder
148 writes `𝒯^!_{0,4}`, isomorphic to `π_{0,3}`, for the kernel of `𝒯_{0,4} → 𝔖₄`: there `!` means
that the four classes are fixed.

The Teichmüller groups themselves are not formalised.

## References

* A. Grothendieck, cote 148, p. 19; cote 140-3, p. 94; cote 144, p. 179;
  `docs/review/folders-142-148-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_3FourPoints

open Equiv Folder140_2 Folder140_2AffinePlane Folder140_4PuncturedTorus Folder148FourPoints
open Folder140_1GammaTwo Matrix
open scoped MatrixGroups

/-- The homomorphism `Autext_lac(Π_{0,4}) → PGL(2, ℤ)`. -/
def toPGL4 : autextLac4 →* PGL(2, ℤ) := toPGL.comp t04Equiv.symm.toMonoidHom

lemma toPGL4_t04Equiv (q : T04) : toPGL4 (t04Equiv q) = toPGL q :=
  congrArg toPGL (t04Equiv.symm_apply_apply q)

theorem toPGL4_surjective : Function.Surjective toPGL4 :=
  toPGL_surjective.comp t04Equiv.symm.surjective

/-- The kernel of `Autext_lac(Π_{0,4}) → PGL(2, ℤ)` is the kernel `V(4)` of `𝔖₄ → 𝔖₃`. -/
@[montpellier "148, 19"]
def kerToPGL4Equiv : toPGL4.ker ≃* toThree.ker :=
  (t04Equiv.symm.subgroupMap toPGL4.ker).trans <| (MulEquiv.subgroupCongr <| by
    ext q
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hq
      exact ⟨t04Equiv q, (toPGL4_t04Equiv q).trans hq, t04Equiv.symm_apply_apply q⟩).trans
    kerToPGLEquiv

/-- For each loop, a section of `Autext_lac(Π_{0,4}) → PGL(2, ℤ)`. -/
def section4 (i : Fin 4) : PGL(2, ℤ) →* autextLac4 :=
  t04Equiv.toMonoidHom.comp
    ((stabT i).subtype.comp (MulEquiv.ofBijective _ (toPGL_stab_bijective i)).symm.toMonoidHom)

/-- The sequence `1 → V(4) → Autext_lac(Π_{0,4}) → PGL(2, ℤ) → 1` splits. -/
theorem toPGL4_section4 (i : Fin 4) (u : PGL(2, ℤ)) : toPGL4 (section4 i u) = u :=
  (toPGL4_t04Equiv _).trans
    ((MulEquiv.ofBijective _ (toPGL_stab_bijective i)).apply_symm_apply u)

/-- The image of the section `i` is the subgroup that fixes the class of the loop `lᵢ`. -/
theorem range_section4 (i : Fin 4) : (section4 i).range.map autextLac4.subtype = stab i := by
  rw [← map_stabT]
  apply le_antisymm
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨_, ((MulEquiv.ofBijective _ (toPGL_stab_bijective i)).symm u).property, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨_, ⟨toPGL q, rfl⟩, ?_⟩
    have h := (MulEquiv.ofBijective _ (toPGL_stab_bijective i)).symm_apply_apply ⟨q, hq⟩
    exact congrArg (fun a : stabT i => out a) h

/-! ## The pure subgroup -/

/-- The exterior automorphisms of `Π_{0,4}` that send the class of each loop to itself. -/
def pure4 : Subgroup (MulAut F3 ⧸ (MulAut.conj (G := F3)).range) where
  carrier := {a | ∃ ψ, IsLac ψ 1 ∧ QuotientGroup.mk ψ = a}
  one_mem' := ⟨1, .one, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨ψ, h, rfl⟩ ⟨ψ', h', rfl⟩
    exact ⟨ψ * ψ', by simpa using h.mul h', rfl⟩
  inv_mem' := by
    rintro _ ⟨ψ, h, rfl⟩
    exact ⟨ψ⁻¹, by simpa using h.inv, rfl⟩

lemma map_ker_toPerm : toPerm.ker.map out = pure4 := by
  apply le_antisymm
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
    have h : lacHom φ = 1 := hq
    exact ⟨act φ, h ▸ isLac_act φ, rfl⟩
  · rintro _ ⟨ψ, h, rfl⟩
    obtain ⟨φ, rfl⟩ := mem_range_act h
    exact ⟨QuotientGroup.mk φ, lacHom_eq h, rfl⟩

/-- Page 19 of folder 148, for exterior automorphisms: those of `Π_{0,4}` that fix the classes of
the four loops form a free group on two generators. On the page this group is `π_{0,3}`, the kernel
of `𝒯_{0,4} → 𝔖₄`. -/
@[montpellier "148, 19"]
def pure4Equiv : FreeGroup Bool ≃* pure4 :=
  (kerToPermEquiv.trans (toPerm.ker.equivMapOfInjective out out_injective)).trans
    (MulEquiv.subgroupCongr map_ker_toPerm)

/-! ## The orientation -/

/-- The exterior automorphisms of `Π_{0,4}` that permute the classes of the four loops and fix that
of `lᵢ`: they respect the orientation. Page 94 of folder 140-3 has this subgroup of `𝒯′_{0,4}`, for
the fourth loop; here `i` is any index. -/
@[montpellier "140-3, 94"]
def stabPlus (i : Fin 4) : Subgroup (MulAut F3 ⧸ (MulAut.conj (G := F3)).range) where
  carrier := {a | ∃ ψ σ, IsLac ψ (σ, 1) ∧ σ i = i ∧ QuotientGroup.mk ψ = a}
  one_mem' := ⟨1, 1, .one, rfl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨ψ, σ, h1, h2, rfl⟩ ⟨ψ', σ', h1', h2', rfl⟩
    exact ⟨ψ * ψ', σ * σ', by simpa using h1.mul h1', (congrArg σ h2').trans h2, rfl⟩
  inv_mem' := by
    rintro _ ⟨ψ, σ, h1, h2, rfl⟩
    exact ⟨ψ⁻¹, σ⁻¹, by simpa using h1.inv, σ.symm_apply_eq.2 h2.symm, rfl⟩

lemma stabPlus_le (i : Fin 4) : stabPlus i ≤ stab i := by
  rintro _ ⟨ψ, σ, h1, h2, rfl⟩
  exact ⟨ψ, (σ, 1), h1, h2, rfl⟩

/-- An element of `PGL(2, ℤ)` comes from `PSL(2, ℤ)` if and only if its determinant is `1`. -/
lemma mem_range_toPGL (u : PGL(2, ℤ)) :
    u ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℤ)).range ↔ (pglTo u).2 = 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
    rw [← hs]
    change GeneralLinearGroup.det (s : GL (Fin 2) ℤ) = 1
    exact Units.ext s.det_coe
  · intro h
    have h1 : GeneralLinearGroup.det g = 1 := h
    refine ⟨QuotientGroup.mk ⟨g.val, congrArg Units.val h1⟩, ?_⟩
    exact congrArg QuotientGroup.mk (Units.ext rfl)

lemma map_stabPlus (i : Fin 4) :
    ((stabPlus i).subgroupOf (stab i)).map (stabEquiv i).toMonoidHom =
      (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℤ)).range := by
  have key : ∀ q : T04, (hq : q ∈ stabT i) → (out q ∈ stabPlus i ↔ (toPerm q).2 = 1) := by
    intro q hq
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
    constructor
    · rintro ⟨ψ, σ, h1, h2, h3⟩
      obtain ⟨φ', rfl⟩ := mem_range_act h1
      have h4 : (QuotientGroup.mk φ' : T04) = QuotientGroup.mk φ := out_injective h3
      rw [← h4]
      exact congrArg Prod.snd (lacHom_eq h1)
    · intro h
      exact ⟨act φ, (lacHom φ).1, (Prod.ext rfl h : lacHom φ = ((lacHom φ).1, 1)) ▸ isLac_act φ,
        hq, rfl⟩
  ext u
  rw [mem_range_toPGL]
  constructor
  · rintro ⟨⟨a, ha⟩, h, rfl⟩
    obtain ⟨q, hq, rfl⟩ : a ∈ (stabT i).map out := (map_stabT i).symm ▸ ha
    change (pglTo (stabEquiv i ⟨out q, ha⟩)).2 = 1
    rw [stabEquiv_out i ⟨q, hq⟩ ha, square]
    exact (key q hq).1 h
  · intro h
    obtain ⟨⟨a, ha⟩, rfl⟩ := (stabEquiv i).surjective u
    refine ⟨⟨a, ha⟩, ?_, rfl⟩
    obtain ⟨q, hq, rfl⟩ : a ∈ (stabT i).map out := (map_stabT i).symm ▸ ha
    rw [stabEquiv_out i ⟨q, hq⟩ ha, square] at h
    exact (key q hq).2 h

/-- The exterior automorphisms of `Π_{0,4}` that respect the orientation, permute the classes of the
four loops and fix one of them form a group isomorphic to `SL(2, ℤ)/{±1}`. -/
def stabPlusEquiv (i : Fin 4) : stabPlus i ≃* PSL(2, ℤ) :=
  ((Subgroup.subgroupOfEquivOfLe (stabPlus_le i)).symm.trans
    (((stabEquiv i).subgroupMap _).trans (MulEquiv.subgroupCongr (map_stabPlus i)))).trans
    (MonoidHom.ofInjective ProjectiveSpecialLinearGroup.toPGL_injective).symm

end Grothendieck.Folder140_3FourPoints
