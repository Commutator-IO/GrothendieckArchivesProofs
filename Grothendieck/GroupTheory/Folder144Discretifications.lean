/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Conj
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Grothendieck.Attr

/-!
# Folder 144, pages 15–27: torsors of isomorphisms, restriction of the base field

The pages attach to a curve `X` over an algebraically closed field `k`, and to a point `x` of `X`,
the torsor `P_{X,x}` of the paths from a fixed point `x₀` to `x` in the fundamental groupoid of the
universal curve. Only the formal part is proved here.

* `exists_unique_transport` (pp. 15, 19): in any category, the isomorphisms `x₀ ≅ x` form a right
  torsor under `Aut x₀`.
* `contracted_iff`, `map_conjAut_eq` (p. 19, (4)): `Aut x` is the contracted product
  `P ∧^{Aut x₀} Aut x₀`, and a normal subgroup of `Aut x₀` defines a subgroup of `Aut x`.
* `torsor_automorphisms` (p. 20): the automorphisms of the torsor are the elements of `Aut x`.
* `sectionsEquiv`, `kerEquiv` (pp. 22–24, (12)–(14)): the inverse image of an extension has the
  same kernel, and its sections are the liftings.
* `page27` (p. 27): when two embeddings of an algebraic closure of `K` in `ℂ` are conjugate.

The fundamental groups of the moduli stacks, the exact sequences (1), (9), (12), the
discretifications and the conjectures of pp. 17, 24 and 27 are not formalised.

## References

* A. Grothendieck, folder 144, pp. 15-27, transcription `transcripts/144/batch-01.fr.tex`,
  `transcripts/144/batch-02.fr.tex`. The facsimile was read for pp. 15, 19, 23, 24, 26, 27.
-/

@[expose] public section

open CategoryTheory

namespace Grothendieck.Folder144

/-! ### The torsor of the isomorphisms -/

section Torsor

variable {C : Type*} [Category* C] {x₀ x : C}

/-- Pp. 15, 19, (15), (3): the isomorphisms from `x₀` to `x` form a right torsor under `Aut x₀`:
two of them differ by one and only one automorphism of `x₀`. For the page the category is a
fundamental groupoid. -/
@[montpellier "144, 15", montpellier "144, 19"]
theorem exists_unique_transport (p q : x₀ ≅ x) : ∃! m : Aut x₀, m.asIso ≪≫ p = q := by
  refine ⟨⟨q ≪≫ p.symm⟩, ?_, ?_⟩
  · ext
    simp
  · rintro m rfl
    ext
    simp

/-- P. 19, (4): `Aut x ≃ P ∧^{Aut x₀} Aut x₀`. Every automorphism of `x` is of the form
`p.conjAut γ`, and two pairs give the same one if and only if they are `(p, mδm⁻¹)` and
`(pm, δ)`. -/
@[montpellier "144, 19"]
theorem contracted_iff (p q : x₀ ≅ x) (γ δ : Aut x₀) :
    p.conjAut γ = q.conjAut δ ↔ ∃ m : Aut x₀, m.asIso ≪≫ p = q ∧ γ = m * δ * m⁻¹ := by
  have key : ∀ m : Aut x₀, Iso.conjAut (m.asIso ≪≫ p) δ = p.conjAut (m * δ * m⁻¹) := fun m => by
    have hc : ∀ (p : x₀ ≅ x) (a : Aut x₀), (p.conjAut a).asIso = p.symm ≪≫ a.asIso ≪≫ p :=
      fun p a => Iso.ext (by simp [Iso.conjAut_hom])
    refine Aut.ext ?_
    rw [hc, hc]
    ext
    simp
  constructor
  · intro h
    obtain ⟨m, rfl, -⟩ := exists_unique_transport p q
    rw [key] at h
    exact ⟨m, rfl, p.conjAut.injective h⟩
  · rintro ⟨m, rfl, rfl⟩
    exact (key m).symm

/-- P. 19, (4): a normal subgroup of `Aut x₀`, for instance one of those of the filtration of the
page, gives a subgroup of `Aut x` which does not depend on the element of the torsor. -/
@[montpellier "144, 19"]
theorem map_conjAut_eq (N : Subgroup (Aut x₀)) [hN : N.Normal] (p q : x₀ ≅ x) :
    N.map p.conjAut.toMonoidHom = N.map q.conjAut.toMonoidHom := by
  have key : ∀ p q : x₀ ≅ x, N.map p.conjAut.toMonoidHom ≤ N.map q.conjAut.toMonoidHom := by
    rintro p q _ ⟨γ, hγ, rfl⟩
    obtain ⟨m, hm, -⟩ := exists_unique_transport p q
    refine ⟨m⁻¹ * γ * m, ?_, ((contracted_iff p q _ _).2 ⟨m, hm, by group⟩).symm⟩
    simpa using hN.conj_mem γ hγ m⁻¹
  exact le_antisymm (key p q) (key q p)

/-- P. 20: the automorphisms of the torsor `P` are the elements of `Aut x`. -/
@[montpellier "144, 20"]
theorem torsor_automorphisms (p₀ : x₀ ≅ x) (e : (x₀ ≅ x) → (x₀ ≅ x))
    (he : ∀ (m : Aut x₀) p, e (m.asIso ≪≫ p) = m.asIso ≪≫ e p) :
    ∃! a : Aut x, ∀ p, e p = p ≪≫ a.asIso := by
  refine ⟨⟨p₀.symm ≪≫ e p₀⟩, fun p => ?_, fun a ha => ?_⟩
  · obtain ⟨m, rfl, -⟩ := exists_unique_transport p₀ p
    rw [he]
    ext
    simp
  · rw [ha p₀]
    ext
    simp

end Torsor

/-! ### The inverse image of an extension -/

section Pullback

variable {E G H : Type*} [Group E] [Group G] [Group H] (f : E →* G) (g : H →* G)

/-- P. 23, (12): the inverse image `E ×_G H` of the extension `f : E → G` by `g : H → G`. -/
@[montpellier "144, 23"]
def fibreProduct : Subgroup (E × H) :=
  (f.comp (MonoidHom.fst E H)).eqLocus (g.comp (MonoidHom.snd E H))

/-- The projection of the inverse image. -/
def fibreProj : fibreProduct f g →* H := (MonoidHom.snd E H).comp (fibreProduct f g).subtype

/-- P. 23, (13): the inverse image is an extension with the same kernel. -/
@[montpellier "144, 23"]
def kerEquiv : f.ker ≃* (fibreProj f g).ker where
  toFun e := ⟨⟨(e, 1), e.property.trans (map_one g).symm⟩, rfl⟩
  invFun x := ⟨x.val.val.1, by
    have h1 : f x.val.val.1 = g x.val.val.2 := x.val.property
    have h2 : x.val.val.2 = 1 := x.property
    rw [MonoidHom.mem_ker, h1, h2, map_one]⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl (Eq.symm x.property)))
  map_mul' _ _ := Subtype.ext (Subtype.ext (Prod.ext rfl (one_mul 1).symm))

/-- P. 23, (13): the projection of the inverse image is surjective when `f` is. -/
@[montpellier "144, 23"]
theorem fibreProj_surjective (hf : Function.Surjective f) :
    Function.Surjective (fibreProj f g) := fun h => by
  obtain ⟨e, he⟩ := hf (g h)
  exact ⟨⟨(e, h), he⟩, rfl⟩

/-- Pp. 23, 24, (14): a section of the inverse image is the same thing as a lifting of `g` to a
homomorphism `H → E`. -/
@[montpellier "144, 23–24"]
def sectionsEquiv : {s : H →* fibreProduct f g // (fibreProj f g).comp s = .id H} ≃
    {l : H →* E // f.comp l = g} where
  toFun s := ⟨(MonoidHom.fst E H).comp ((fibreProduct f g).subtype.comp s.val), by
    ext h
    have h1 : f (s.val h).val.1 = g (s.val h).val.2 := (s.val h).property
    have h2 : (s.val h).val.2 = h := DFunLike.congr_fun s.property h
    exact h1.trans (congrArg g h2)⟩
  invFun l := ⟨(l.val.prod (.id H)).codRestrict _ fun h => DFunLike.congr_fun l.property h, rfl⟩
  left_inv s := Subtype.ext (MonoidHom.ext fun h =>
    Subtype.ext (Prod.ext rfl (DFunLike.congr_fun s.property h).symm))
  right_inv _ := rfl

end Pullback

/-! ### Embeddings of an algebraic closure in `ℂ` -/

/-- P. 27: two embeddings `φ`, `φ'` of an algebraic closure `K̄` of `K` in `ℂ` are conjugate under
`Γ = Aut_K K̄` if and only if a) `φ|K = φ'|K`. The page adds b) `φ(K̄) = φ'(K̄)`; it follows from
a), because both are the algebraic closure of `φ(K)` in `ℂ`. Here `ℂ` is any field `L`. -/
@[montpellier "144, 27"]
theorem page27 {K K' L : Type*} [Field K] [Field K'] [Algebra K K'] [IsAlgClosure K K'] [Field L]
    (φ φ' : K' →+* L) :
    ((∃ γ : K' ≃ₐ[K] K', φ' = φ.comp (γ : K' →+* K')) ↔
      ∀ a : K, φ (algebraMap K K' a) = φ' (algebraMap K K' a)) ∧
    ((∀ a : K, φ (algebraMap K K' a) = φ' (algebraMap K K' a)) → φ.range = φ'.range) := by
  have : Normal K K' := IsAlgClosure.normal K K'
  have h1 : (∀ a : K, φ (algebraMap K K' a) = φ' (algebraMap K K' a)) →
      ∃ γ : K' ≃ₐ[K] K', φ' = φ.comp (γ : K' →+* K') := by
    intro h
    let _ : Algebra K' L := φ.toAlgebra
    let _ : Algebra K L := (φ.comp (algebraMap K K')).toAlgebra
    have : IsScalarTower K K' L := .of_algebraMap_eq fun _ => rfl
    let ψ : K' →ₐ[K] L := { φ' with commutes' := fun a => (h a).symm }
    exact ⟨ψ.restrictNormal' K', RingHom.ext fun x => (ψ.restrictNormal_commutes K' x).symm⟩
  have h2 : (∃ γ : K' ≃ₐ[K] K', φ' = φ.comp (γ : K' →+* K')) → φ.range = φ'.range := by
    rintro ⟨γ, rfl⟩
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨γ.symm x, congrArg φ (γ.apply_symm_apply x)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨γ x, rfl⟩
  refine ⟨⟨?_, h1⟩, h2 ∘ h1⟩
  rintro ⟨γ, rfl⟩ a
  exact congrArg φ (γ.commutes a).symm

end Grothendieck.Folder144
