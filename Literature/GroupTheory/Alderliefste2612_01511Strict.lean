/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.GroupTheory.Alderliefste2612_01511ClassTwo

/-!
# Alderliefste, hexagon:2612.01511, Theorem 2: the strict automorphisms of the class-two quotient

The source, the notations and what is not checked are in `Alderliefste2612_01511Main`.
This file gives the normal form in `F/γ₃`.

## Main results

* `el`, `el_mul`, `el_inv`: the elements `x^i y^j c^z` and their product.
* `fibre`: they form a closed normal subgroup, the image of `F`.
* `rho_el`, `sigma_el`: the action of `ρ` and `σ` on it.
-/

@[expose] public section

namespace Literature.Alderliefste2612_01511

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A]
  [T2Space A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (P : Powers A G) {ρ σ : G}

local infixr:80 " ^ᴬ " => P.pow

/-- A closed submonoid that contains `ρ` and `σ` is the whole group, when these two elements
generate it topologically. -/
lemma IsSL.mem_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {ρ σ : G} (h : IsSL ρ σ)
    (hd : (Subgroup.closure {ρ, σ}).topologicalClosure = ⊤) (M : Submonoid G)
    (hM : IsClosed (M : Set G)) (hρ : ρ ∈ M) (hσ : σ ∈ M) (g : G) : g ∈ M := by
  have hρ' : ρ⁻¹ ∈ M := by
    have h1 : ρ⁻¹ = ρ ^ 5 := inv_eq_of_mul_eq_one_left (by
      rw [← pow_succ, show 5 + 1 = 3 + 3 from rfl, pow_add, h.omega_sq])
    rw [h1]; exact pow_mem hρ 5
  have hσ' : σ⁻¹ ∈ M := by
    have h1 : σ⁻¹ = σ ^ 3 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, h.pow_four])
    rw [h1]; exact pow_mem hσ 3
  let N : Subgroup G :=
    { carrier := {g | g ∈ M ∧ g⁻¹ ∈ M}
      one_mem' := ⟨M.one_mem, by simp⟩
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [mul_inv_rev]; exact mul_mem hb.2 ha.2⟩
      inv_mem' := fun ha => ⟨ha.2, by simpa using ha.1⟩ }
  have hN : IsClosed (N : Set G) := hM.inter (hM.preimage continuous_inv)
  have h1 : (Subgroup.closure {ρ, σ}).topologicalClosure ≤ N := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) hN
    rintro _ (rfl | rfl)
    exacts [⟨hρ, hρ'⟩, ⟨hσ, hσ'⟩]
  exact (h1 (hd ▸ Subgroup.mem_top g)).1

/-! ### The subgroup `F/γ₃` -/

/-- The element `x^i y^j c^z`. -/
def el (ρ σ : G) (i j z : A) : G := cuspX ρ σ ^ᴬ i * cuspY ρ σ ^ᴬ j * cuspC ρ σ ^ᴬ z

namespace IsMarked

omit [CompactSpace A] [T2Space A] in
lemma commute_c_el (h : IsMarked ρ σ) (a i j z : A) :
    Commute (cuspC ρ σ ^ᴬ a) (el P ρ σ i j z) :=
  ((P.commute_pow h.c_x _ _).mul_right (P.commute_pow h.c_y _ _)).mul_right
    (P.commute_pow_pow _ _ _)

omit [CompactSpace A] [T2Space A] in
lemma el_mul (h : IsMarked ρ σ) (i j z i' j' z' : A) :
    el P ρ σ i j z * el P ρ σ i' j' z' = el P ρ σ (i + i') (j + j') (z + z' - i' * j) := by
  have h1 := h.x_pow_mul_y_pow P i' j
  have h2 := h.commute_c_el P z i' j' z'
  have h3 : Commute (cuspC ρ σ ^ᴬ (i' * j)) (cuspX ρ σ ^ᴬ i' * cuspY ρ σ ^ᴬ j) :=
    (P.commute_pow h.c_x _ _).mul_right (P.commute_pow h.c_y _ _)
  have h4 := P.commute_pow h.c_y (i' * j) j'
  simp only [el] at h2
  rw [← inv_mul_eq_iff_eq_mul] at h1
  simp only [el, P.pow_add, P.pow_sub]
  calc _ = cuspX ρ σ ^ᴬ i * cuspY ρ σ ^ᴬ j * (cuspC ρ σ ^ᴬ z * (cuspX ρ σ ^ᴬ i' *
        cuspY ρ σ ^ᴬ j' * cuspC ρ σ ^ᴬ z')) := by group
    _ = cuspX ρ σ ^ᴬ i * (cuspY ρ σ ^ᴬ j * cuspX ρ σ ^ᴬ i') *
        cuspY ρ σ ^ᴬ j' * cuspC ρ σ ^ᴬ z' * cuspC ρ σ ^ᴬ z := by rw [h2.eq]; group
    _ = cuspX ρ σ ^ᴬ i * cuspX ρ σ ^ᴬ i' * cuspY ρ σ ^ᴬ j * ((cuspC ρ σ ^ᴬ (i' * j))⁻¹ *
        cuspY ρ σ ^ᴬ j') * cuspC ρ σ ^ᴬ z' * cuspC ρ σ ^ᴬ z := by
      rw [← h1, h3.inv_left.eq]; group
    _ = cuspX ρ σ ^ᴬ i * cuspX ρ σ ^ᴬ i' * (cuspY ρ σ ^ᴬ j * cuspY ρ σ ^ᴬ j') *
        ((cuspC ρ σ ^ᴬ (i' * j))⁻¹ * (cuspC ρ σ ^ᴬ z' * cuspC ρ σ ^ᴬ z)) := by
      rw [h4.inv_left.eq]; group
    _ = _ := by
      simp only [← P.pow_neg, ← P.pow_add]
      congr 2
      ring

omit [CompactSpace A] [T2Space A] [IsTopologicalRing A] [T2Space G] [IsTopologicalGroup G] in
lemma el_zero (_ : IsMarked ρ σ) : el P ρ σ (0 : A) 0 0 = 1 := by
  simp only [el, P.pow_zero, mul_one]

omit [CompactSpace A] [T2Space A] in
lemma el_inv (h : IsMarked ρ σ) (i j z : A) :
    (el P ρ σ i j z)⁻¹ = el P ρ σ (-i) (-j) (-z - i * j) := by
  rw [inv_eq_iff_mul_eq_one, h.el_mul, ← h.el_zero P]
  congr 1 <;> ring

/-- `F/γ₃`: the elements `x^i y^j c^z`. -/
def fibre (h : IsMarked ρ σ) : Subgroup G where
  carrier := Set.range fun p : A × A × A => el P ρ σ p.1 p.2.1 p.2.2
  one_mem' := ⟨(0, 0, 0), h.el_zero P⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨(_, _, _), (h.el_mul P ..).symm⟩
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    exact ⟨(_, _, _), (h.el_inv P ..).symm⟩

omit [CompactSpace A] [T2Space A] in
lemma mem_fibre (h : IsMarked ρ σ) {g : G} :
    g ∈ h.fibre P ↔ ∃ i j z, g = el P ρ σ i j z :=
  ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2.1, p.2.2, hp.symm⟩, fun ⟨i, j, z, hg⟩ => ⟨(i, j, z), hg.symm⟩⟩

omit [T2Space A] in
lemma isClosed_fibre (h : IsMarked ρ σ) : IsClosed (h.fibre P : Set G) := by
  refine (isCompact_range ?_).isClosed
  exact (((P.continuous_pow _).comp continuous_fst).mul
    ((P.continuous_pow _).comp (continuous_fst.comp continuous_snd))).mul
    ((P.continuous_pow _).comp (continuous_snd.comp continuous_snd))

omit [CompactSpace A] [T2Space A] in
lemma x_pow_mem (h : IsMarked ρ σ) (a : A) : cuspX ρ σ ^ᴬ a ∈ h.fibre P :=
  (h.mem_fibre P).2 ⟨a, 0, 0, by simp only [el, P.pow_zero, mul_one]⟩

omit [CompactSpace A] [T2Space A] in
lemma y_pow_mem (h : IsMarked ρ σ) (a : A) : cuspY ρ σ ^ᴬ a ∈ h.fibre P :=
  (h.mem_fibre P).2 ⟨0, a, 0, by simp only [el, P.pow_zero, mul_one, one_mul]⟩

omit [CompactSpace A] [T2Space A] in
lemma c_pow_mem (h : IsMarked ρ σ) (a : A) : cuspC ρ σ ^ᴬ a ∈ h.fibre P :=
  (h.mem_fibre P).2 ⟨0, 0, a, by simp only [el, P.pow_zero, one_mul]⟩

/-- The conjugation by `ρ`; its effect on the exponent of `c` is not computed. -/
lemma rho_el (h : IsMarked ρ σ) (i j z : A) :
    ∃ z', ρ * el P ρ σ i j z * ρ⁻¹ = el P ρ σ (-j) (i - j) z' := by
  obtain ⟨q, -, hq⟩ := h.cube P j
  have h1 : ρ * el P ρ σ i j z * ρ⁻¹ = el P ρ σ 0 (i - j) q * el P ρ σ (-j) 0 z := by
    have h2 := P.mul_pow_eq h.rho_x i
    have h3 := P.mul_pow_eq h.rho_y j
    have h4 := (P.commute_pow_right h.rho_c z).eq
    simp only [el, P.pow_zero, mul_one, one_mul, P.pow_sub, P.pow_neg]
    rw [← hq, mul_inv_eq_iff_eq_mul]
    calc _ = (ρ * cuspX ρ σ ^ᴬ i) * cuspY ρ σ ^ᴬ j * cuspC ρ σ ^ᴬ z := by group
      _ = cuspY ρ σ ^ᴬ i * (ρ * cuspY ρ σ ^ᴬ j) * cuspC ρ σ ^ᴬ z := by rw [h2]; group
      _ = cuspY ρ σ ^ᴬ i * ((cuspX ρ σ)⁻¹ * (cuspY ρ σ)⁻¹) ^ᴬ j *
          (ρ * cuspC ρ σ ^ᴬ z) := by rw [h3]; group
      _ = _ := by rw [h4]; group
  exact ⟨_, by rw [h1, h.el_mul, zero_add, add_zero]⟩

/-- `ρ` normalises `F/γ₃`. -/
lemma conj_rho_mem (h : IsMarked ρ σ) {f : G} (hf : f ∈ h.fibre P) :
    ρ * f * ρ⁻¹ ∈ h.fibre P := by
  obtain ⟨i, j, z, rfl⟩ := (h.mem_fibre P).1 hf
  obtain ⟨z', hz⟩ := h.rho_el P i j z
  exact (h.mem_fibre P).2 ⟨_, _, _, hz⟩

omit [CompactSpace A] [T2Space A] in
/-- `σ` exchanges `x` and `y` and inverts `c`. -/
lemma sigma_el (h : IsMarked ρ σ) (i j z : A) :
    σ * el P ρ σ i j z = el P ρ σ j i (-z - i * j) * σ := by
  have h2 := P.mul_pow_eq h.sigma_x i
  have h3 := P.mul_pow_eq h.sigma_y j
  have h4 := h.sigma_pow_c P z
  have h5 : cuspY ρ σ ^ᴬ i * cuspX ρ σ ^ᴬ j * cuspC ρ σ ^ᴬ (-z) =
      el P ρ σ j i (-z - i * j) := by
    have h6 := h.el_mul P 0 i 0 j 0 (-z)
    simp only [el, P.pow_zero, mul_one, one_mul, zero_add, add_zero] at h6
    rw [← mul_assoc] at h6
    rw [h6, el, mul_comm i j]
  rw [← h5, P.pow_neg, el]
  calc _ = (σ * cuspX ρ σ ^ᴬ i) * cuspY ρ σ ^ᴬ j * cuspC ρ σ ^ᴬ z := by group
    _ = cuspY ρ σ ^ᴬ i * (σ * cuspY ρ σ ^ᴬ j) * cuspC ρ σ ^ᴬ z := by rw [h2]; group
    _ = cuspY ρ σ ^ᴬ i * cuspX ρ σ ^ᴬ j * (σ * cuspC ρ σ ^ᴬ z) := by rw [h3]; group
    _ = _ := by rw [h4]; group

omit [CompactSpace A] [T2Space A] in
lemma conj_sigma_mem (h : IsMarked ρ σ) {f : G} (hf : f ∈ h.fibre P) :
    σ * f * σ⁻¹ ∈ h.fibre P := by
  obtain ⟨i, j, z, rfl⟩ := (h.mem_fibre P).1 hf
  rw [h.sigma_el, mul_inv_cancel_right]
  exact (h.mem_fibre P).2 ⟨_, _, _, rfl⟩

/-- The elements that send a set into itself by conjugation. -/
def conjStab (T : Set G) : Submonoid G where
  carrier := {g | ∀ t ∈ T, g * t * g⁻¹ ∈ T}
  one_mem' t ht := by simpa using ht
  mul_mem' {a b} ha hb t ht := by
    have h1 := ha _ (hb t ht)
    rwa [show a * (b * t * b⁻¹) * a⁻¹ = a * b * t * (a * b)⁻¹ by group] at h1

omit [T2Space G] in
lemma isClosed_conjStab {T : Set G} (hT : IsClosed T) : IsClosed (conjStab T : Set G) := by
  change IsClosed {g | ∀ t ∈ T, g * t * g⁻¹ ∈ T}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    hT.preimage ((continuous_id.mul continuous_const).mul continuous_inv)

/-- A conjugate of `ρ` or of `ρ⁻¹` is in `(F/γ₃) ρ` or in `(F/γ₃) ρ⁻¹`. -/
lemma conj_rho (h : IsMarked ρ σ)
    (hd : (Subgroup.closure {ρ, σ}).topologicalClosure = ⊤) (g : G) :
    (g * ρ * g⁻¹ * ρ⁻¹ ∈ h.fibre P ∨ g * ρ * g⁻¹ * ρ ∈ h.fibre P) := by
  let T : Set G := {t | t * ρ⁻¹ ∈ h.fibre P ∨ t * ρ ∈ h.fibre P}
  have hT : IsClosed T :=
    ((h.isClosed_fibre P).preimage (continuous_id.mul continuous_const)).union
      ((h.isClosed_fibre P).preimage (continuous_id.mul continuous_const))
  have hρ : ρ ∈ conjStab T := by
    rintro t (ht | ht)
    · exact Or.inl (by simpa [mul_assoc] using h.conj_rho_mem P ht)
    · exact Or.inr (by simpa [mul_assoc] using h.conj_rho_mem P ht)
  have hσ : σ ∈ conjStab T := by
    have h1 := h.sigma_rho
    have hx : cuspX ρ σ ∈ h.fibre P := by simpa only [P.pow_one] using h.x_pow_mem P 1
    rintro t (ht | ht)
    · refine Or.inr ?_
      have h2 := mul_mem (h.conj_sigma_mem P ht) hx
      rwa [show σ * (t * ρ⁻¹) * σ⁻¹ * cuspX ρ σ = σ * t * σ⁻¹ * (σ * ρ * σ⁻¹)⁻¹ * cuspX ρ σ by
        group, h1, show σ * t * σ⁻¹ * (cuspX ρ σ * ρ⁻¹)⁻¹ * cuspX ρ σ = σ * t * σ⁻¹ * ρ by
        group] at h2
    · refine Or.inl ?_
      have h2 := mul_mem (h.conj_sigma_mem P ht) (inv_mem (h.conj_rho_mem P hx))
      rwa [show σ * (t * ρ) * σ⁻¹ * (ρ * cuspX ρ σ * ρ⁻¹)⁻¹ =
        σ * t * σ⁻¹ * (σ * ρ * σ⁻¹) * ρ * (cuspX ρ σ)⁻¹ * ρ⁻¹ by group, h1,
        show σ * t * σ⁻¹ * (cuspX ρ σ * ρ⁻¹) * ρ * (cuspX ρ σ)⁻¹ * ρ⁻¹ = σ * t * σ⁻¹ * ρ⁻¹ by
        group] at h2
  exact h.mem_of_isClosed hd _ (isClosed_conjStab hT) hρ hσ g ρ (Or.inl (by
    rw [mul_inv_cancel]; exact one_mem _))

/-- `F/γ₃` is a normal subgroup. -/
lemma conj_mem (h : IsMarked ρ σ) (hd : (Subgroup.closure {ρ, σ}).topologicalClosure = ⊤)
    (g : G) {f : G} (hf : f ∈ h.fibre P) : g * f * g⁻¹ ∈ h.fibre P :=
  h.mem_of_isClosed hd _ (isClosed_conjStab (h.isClosed_fibre P))
    (fun _ => h.conj_rho_mem P) (fun _ => h.conj_sigma_mem P) g f hf

omit [T2Space A] in
/-- The powers of `c` form a normal subgroup. -/
lemma conj_pow_c (h : IsMarked ρ σ) (hd : (Subgroup.closure {ρ, σ}).topologicalClosure = ⊤)
    (g : G) (a : A) : ∃ b : A, g * cuspC ρ σ ^ᴬ a * g⁻¹ = cuspC ρ σ ^ᴬ b := by
  have h1 : IsClosed (Set.range fun a : A => cuspC ρ σ ^ᴬ a) :=
    (isCompact_range (P.continuous_pow _)).isClosed
  obtain ⟨b, hb⟩ := h.mem_of_isClosed hd _ (isClosed_conjStab h1)
    (by rintro _ ⟨a, rfl⟩
        exact ⟨a, by simp only [(P.commute_pow_right h.rho_c a).eq, mul_inv_cancel_right]⟩)
    (by rintro _ ⟨a, rfl⟩
        exact ⟨-a, by simp only [h.sigma_pow_c, mul_inv_cancel_right, P.pow_neg]⟩) g _ ⟨a, rfl⟩
  exact ⟨b, hb.symm⟩

omit [CompactSpace A] [T2Space A] [IsTopologicalRing A] in
/-- `ω` is central. -/
lemma omega_central (h : IsMarked ρ σ)
    (hd : (Subgroup.closure {ρ, σ}).topologicalClosure = ⊤) (g : G) : Commute (ρ ^ 3) g :=
  h.mem_of_isClosed hd (Submonoid.centralizer {ρ ^ 3}) (Set.isClosed_centralizer _)
    (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact h.omega_rho.eq)
    (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact h.omega_sigma.eq) g _ rfl

end IsMarked

end Literature.Alderliefste2612_01511
