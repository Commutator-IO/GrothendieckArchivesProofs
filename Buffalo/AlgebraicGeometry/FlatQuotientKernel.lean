/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.FlatQuotientSubgroup

/-!
# The quotient of an algebraic group by a kernel

Let `f : G ⟶ G'` be a homomorphism of group schemes over a field `k`, `G` being of finite type,
and let `K` be its kernel. The quotient `G/K` is a group scheme of finite type over `k`, and `f`
factors through a monomorphism of groups `G/K ⟶ G'`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry

universe u

namespace Buffalo

/-- A monomorphism `i : Y ⟶ M` to a group object, through which the unit, the products and the
inverses of the points of `Y` factor, makes `Y` a group object. -/
theorem exists_grpObj_of_mono {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {Y M : C} [GrpObj M] (i : Y ⟶ M) [Mono i] (e : 𝟙_ C ⟶ Y) (m : Y ⊗ Y ⟶ Y) (v : Y ⟶ Y)
    (he : e ≫ i = 1) (hm : m ≫ i = (fst Y Y ≫ i) * (snd Y Y ≫ i)) (hv : v ≫ i = i⁻¹) :
    ∃ _ : GrpObj Y, IsMonHom i := by
  have key {T : C} (a b : T ⟶ Y) : lift a b ≫ m ≫ i = (a ≫ i) * (b ≫ i) := by
    rw [hm, comp_mul, lift_fst_assoc, lift_snd_assoc]
  let g : GrpObj Y :=
    { one := e
      mul := m
      inv := v
      one_mul := by
        rw [← cancel_mono i]
        have : e ▷ Y = lift (fst _ _ ≫ e) (snd _ _) := by ext1 <;> simp
        rw [this, Category.assoc, key, Category.assoc, he, comp_one, _root_.one_mul,
          leftUnitor_hom]
      mul_one := by
        rw [← cancel_mono i]
        have : Y ◁ e = lift (fst _ _) (snd _ _ ≫ e) := by ext1 <;> simp
        rw [this, Category.assoc, key, Category.assoc, he, comp_one, _root_.mul_one,
          rightUnitor_hom]
      mul_assoc := by
        rw [← cancel_mono i]
        have h₁ : m ▷ Y = lift (fst _ _ ≫ m) (snd _ _) := by ext1 <;> simp
        have h₂ : (α_ Y Y Y).hom ≫ Y ◁ m =
            lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ m) := by
          ext1
          · simp
          · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
            rw [← Category.assoc]
            congr 1
            ext1 <;> simp
        rw [h₁, Category.assoc, key, Category.assoc, hm, comp_mul,
          ← Category.assoc (α_ Y Y Y).hom, h₂,
          Category.assoc, key, Category.assoc _ m i, key, _root_.mul_assoc]
        simp only [Category.assoc]
      left_inv := by
        rw [← cancel_mono i, Category.assoc, key, hv, Category.assoc, he, comp_one,
          Category.id_comp, inv_mul_cancel]
      right_inv := by
        rw [← cancel_mono i, Category.assoc, key, hv, Category.assoc, he, comp_one,
          Category.id_comp, mul_inv_cancel] }
  refine ⟨g, ⟨?_, ?_⟩⟩
  · change e ≫ i = _
    rw [he, Hom.one_def]
    simp
  · change m ≫ i = _
    rw [hm, Hom.mul_def]
    congr 1
    ext1 <;> simp

variable {k : Type u} [Field k] {G G' K : Over (Spec (.of k))} [GrpObj G] [GrpObj G'] [GrpObj K]

/-- **The quotient by a kernel.** Let `f : G ⟶ G'` be a homomorphism of group schemes over a
field `k`, `G` being of finite type, and let `j : K ⟶ G` be its kernel, of finite type over `k`.
The quotient `Y = G/K`, in the sense of sheaves for the fppf topology, is a group scheme of finite
type over `k`; the projection `q : G ⟶ Y` is a homomorphism, and `f = q ≫ i` for a homomorphism
`i : Y ⟶ G'` which is a monomorphism. -/
theorem exists_quotient_kernel [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    [LocallyOfFiniteType K.hom] [QuasiCompact K.hom] (f : G ⟶ G') [IsMonHom f] (j : K ⟶ G)
    [IsMonHom j] (hK : IsPullback j (toUnit K) f η[G']) :
    ∃ (Y : Over (Spec (.of k))) (_ : GrpObj Y) (q : G ⟶ Y) (i : Y ⟶ G'),
      LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom ∧ IsFlatQuotient (fst G K) (cosetMap j) q ∧
      IsMonHom q ∧ IsMonHom i ∧ Mono i ∧ q ≫ i = f := by
  have hjm : Mono j := by
    refine ⟨fun a b hab ↦ hK.hom_ext hab (toUnit_unique _ _)⟩
  have hker {T : Over (Spec (.of k))} (x : T ⟶ G) (hx : x ≫ f = 1) : ∃ h : T ⟶ K, h ≫ j = x :=
    ⟨hK.lift x (toUnit T) (by rw [hx, Hom.one_def]), hK.lift_fst _ _ _⟩
  obtain ⟨Y, q, -, h₁, h₂, -, hq, hxy, -⟩ := exists_quotient_subgroup j
  have hjf : j ≫ f = 1 := by rw [hK.w, Hom.one_def]
  have hqf {T : Over (Spec (.of k))} (x y : T ⟶ G) : x ≫ q = y ≫ q ↔ x ≫ f = y ≫ f := by
    rw [hxy]
    constructor
    · rintro ⟨h, rfl⟩
      rw [mul_comp, Category.assoc, hjf, comp_one, _root_.mul_one]
    · intro h
      obtain ⟨z, hz⟩ := hker (x⁻¹ * y) (by rw [mul_comp, GrpObj.inv_comp, h, inv_mul_cancel])
      exact ⟨z, by rw [hz, mul_inv_cancel_left]⟩
  have := hq.flat
  have := hq.surj
  have : IsLocallyNoetherian (Spec (.of k)) := isLocallyNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have : IsNoetherian G.left := {}
  have := epi_of_flat q
  obtain ⟨i, hi⟩ := exists_desc_of_flat q f fun T a b hab ↦ (hqf a b).1 hab
  have him : Mono i := by
    refine ⟨fun {T} a b hab ↦ ?_⟩
    obtain ⟨T₁, c₁, x, hx, h₁, h₂, -, h₃⟩ := hq.exists_lift a
    obtain ⟨T₂, c₂, y, hy, h₁', h₂', -, h₃'⟩ := hq.exists_lift (c₁ ≫ b)
    have := h₃ inferInstance
    have := h₃' inferInstance
    have := epi_of_flat c₁
    have := epi_of_flat c₂
    rw [← cancel_epi c₁, ← cancel_epi c₂, ← hx, ← hy, ← Category.assoc, hqf, ← hi,
      Category.assoc, reassoc_of% hx, reassoc_of% hy, hab]
  have hqq : Flat (q ⊗ₘ q).left ∧ Surjective (q ⊗ₘ q).left ∧ QuasiCompact (q ⊗ₘ q).left := by
    rw [MonoidalCategory.tensorHom_def, Over.comp_left]
    have h₁ := prop_whiskerRight @Flat G q inferInstance
    have h₂ := prop_whiskerRight @Surjective G q inferInstance
    have h₃ := prop_whiskerRight @QuasiCompact G q inferInstance
    have h₁' := prop_whiskerLeft @Flat Y q inferInstance
    have h₂' := prop_whiskerLeft @Surjective Y q inferInstance
    have h₃' := prop_whiskerLeft @QuasiCompact Y q inferInstance
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨hqq₁, hqq₂, hqq₃⟩ := hqq
  have := epi_of_flat (q ⊗ₘ q)
  obtain ⟨m, hm⟩ := exists_desc_of_flat (q ⊗ₘ q) ((fst G G * snd G G) ≫ q) fun T a b hab ↦ by
    have h₁ : (a ≫ fst G G) ≫ q = (b ≫ fst G G) ≫ q := by
      simpa using congrArg (· ≫ fst Y Y) hab
    have h₂ : (a ≫ snd G G) ≫ q = (b ≫ snd G G) ≫ q := by
      simpa using congrArg (· ≫ snd Y Y) hab
    rw [hqf] at h₁ h₂
    rw [← Category.assoc, ← Category.assoc, hqf, comp_mul, comp_mul, mul_comp, mul_comp, h₁, h₂]
  obtain ⟨v, hv⟩ := exists_desc_of_flat q ((𝟙 G)⁻¹ ≫ q) fun T a b hab ↦ by
    rw [hqf] at hab
    rw [← Category.assoc, ← Category.assoc, hqf, GrpObj.comp_inv, GrpObj.comp_inv,
      GrpObj.inv_comp, GrpObj.inv_comp, Category.comp_id, Category.comp_id, hab]
  obtain ⟨g, hg⟩ := exists_grpObj_of_mono i (η[G] ≫ q) m v
    (by rw [Category.assoc, hi, IsMonHom.one_hom, Hom.one_def]; simp)
    (by
      rw [← cancel_epi (q ⊗ₘ q), reassoc_of% hm, hi, mul_comp, comp_mul]
      simp [hi])
    (by rw [← cancel_epi q, reassoc_of% hv, hi, GrpObj.inv_comp, GrpObj.comp_inv, hi,
      Category.id_comp])
  refine ⟨Y, g, q, i, h₁, h₂, hq, ⟨?_, ?_⟩, hg, him, hi⟩
  · rw [← cancel_mono i, Category.assoc, hi, IsMonHom.one_hom, IsMonHom.one_hom]
  · rw [← cancel_mono i, Category.assoc, hi, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
      ← hi, ← tensorHom_comp_tensorHom_assoc]

end Buffalo
