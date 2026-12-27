/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder140_2Teichmuller
public import Grothendieck.GroupTheory.Folder88HalfPlane
import Grothendieck.Attr

/-!
# The quotient by the whole group, type `(1, 1)` (folder 140-2, pages 254–256)

Page 254 takes the conformal structures on a surface `X_g`, and page 256 writes (82): the coarse
moduli space `M^ϟ_{g,ν}` is the quotient of the Teichmüller space by the whole group `Γ_{g,ν}`, the
classes which reverse the orientation being included. By (77) and what follows it on page 254, this
quotient is, for `ν = 0`, the set of the classes of complex curves modulo the passage to the
complex conjugate.

We take the type `(1, 1)` and the model of `Folder140_2Teichmuller`: the space is the half-plane,
the curves are the tori `ℂ/𝔓`, and the group is `GL(2, ℤ)`, where a matrix of determinant `-1`
operates by an antiholomorphic map (`fullGroup`; `diag(-1, 1)` is `τ ↦ -τ̄`). That this group is
that of the page is not proved.

* `Jτ_reflect`: `j(-τ̄)` is the conjugate of `j(τ)`.
* `conformal_iff`: two points are in the same orbit if and only if the lattices are homothetic, up
  to complex conjugation.
* `fullHomeo`: the quotient is homeomorphic to the closed half-plane. For the direct classes only,
  the quotient is the plane (`coarseHomeo`).
* `psl_proper`: `PSL(2, ℤ)` operates properly on the half-plane. This is ours; for `SL(2, ℤ)` it is
  `Folder88HalfPlane.modular_proper`.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 254–256, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Teichmuller

open Complex PeriodPair Folder62Classical Folder62Jacobi Folder62Inversion Folder62Modular
open scoped Topology MatrixGroups UpperHalfPlane ComplexConjugate

/-! ### The complex conjugate of a lattice -/

/-- The lattice of `L'` is `t` times the complex conjugate of that of `L`: the map `z ↦ t z̄`
gives an antiholomorphic isomorphism of the tori. -/
def IsConjScaled (t : ℂ) (L L' : PeriodPair) : Prop :=
  ∀ x, t * conj x ∈ L'.lattice ↔ x ∈ L.lattice

theorem G_conj {L L' : PeriodPair} (h : IsConjScaled 1 L L') (n : ℕ) :
    L'.G n = conj (L.G n) := by
  let e : L.lattice ≃ L'.lattice :=
    { toFun := fun x => ⟨conj (x : ℂ), by simpa using (h x).2 x.property⟩
      invFun := fun y => ⟨conj (y : ℂ), by
        rw [← h, one_mul, conj_conj]; exact y.property⟩
      left_inv := fun x => Subtype.ext (conj_conj _)
      right_inv := fun y => Subtype.ext (conj_conj _) }
  rw [PeriodPair.G, PeriodPair.G, conj_tsum, ← e.tsum_eq]
  refine tsum_congr fun x => ?_
  change ((conj (x : ℂ)) ^ n)⁻¹ = conj (((x : ℂ) ^ n)⁻¹)
  rw [map_inv₀, map_pow]

/-- `J` of the conjugate lattice is the conjugate of `J`. -/
theorem J_conj {L L' : PeriodPair} (h : IsConjScaled 1 L L') : J L' = conj (J L) := by
  simp only [J, PeriodPair.g₂, PeriodPair.g₃, G_conj h, map_div₀, map_sub, map_mul, map_pow,
    map_ofNat]

/-- The matrix `diag(-1, 1)` operates on the half-plane by `τ ↦ -τ̄`, and gives the conjugate
lattice. -/
theorem lat_reflect (τ : ℍ) : IsConjScaled 1 (lat τ) (lat (UpperHalfPlane.J • τ)) := by
  intro x
  rw [mem_lat, mem_lat, one_mul, UpperHalfPlane.coe_J_smul]
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨m, -n, ?_⟩
    have h1 := congrArg conj h
    rw [conj_conj, map_add, map_mul, map_neg, conj_conj, map_intCast, map_intCast] at h1
    rw [← h1]
    push_cast
    ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨m, -n, ?_⟩
    rw [map_add, map_mul, map_intCast, map_intCast]
    push_cast
    ring

/-- `j(-τ̄)` is the complex conjugate of `j(τ)`. -/
theorem Jτ_reflect (τ : ℍ) : Jτ (UpperHalfPlane.J • τ : ℍ) = conj (Jτ τ) := by
  have h := J_conj (lat_reflect τ)
  have h1 : ∀ τ : ℍ, J (lat τ) = Jτ τ := fun τ => by
    rw [J_eq_Jτ]; exact congrArg Jτ (div_one (τ : ℂ))
  rwa [h1, h1] at h

/-! ### The whole group -/

/-- The group `GL(2, ℤ)` of the integral matrices of determinant `±1`, in `GL(2, ℝ)`. The matrices
of determinant `-1` operate on the half-plane by `τ ↦ (aτ̄ + b)/(cτ̄ + d)`. -/
def fullGroup : Subgroup (GL (Fin 2) ℝ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range

theorem mapGL_apply (h : SL(2, ℤ)) (i k : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℝ h : Matrix (Fin 2) (Fin 2) ℝ) i k = (h i k : ℤ) := rfl

theorem mapGL_smul (h : SL(2, ℤ)) (τ : ℍ) :
    Matrix.SpecialLinearGroup.mapGL ℝ h • τ = h • τ := by
  rw [MulAction.compHom_smul_def]

theorem sl_mem (g : SL(2, ℤ)) :
    Matrix.SpecialLinearGroup.mapGL ℝ g ∈ fullGroup :=
  ⟨g.toGL, by ext i k; simp [Matrix.SpecialLinearGroup.mapGL]⟩

theorem J_mem : UpperHalfPlane.J ∈ fullGroup :=
  ⟨⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by decide, by decide⟩, by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [UpperHalfPlane.J,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]⟩

/-- An element of `GL(2, ℤ)` is in `SL(2, ℤ)` or is the product by `diag(-1, 1)` of an element of
`SL(2, ℤ)`. -/
theorem mem_full {g : GL (Fin 2) ℝ} (hg : g ∈ fullGroup) :
    ∃ h : SL(2, ℤ), g = Matrix.SpecialLinearGroup.mapGL ℝ h ∨
      g = Matrix.SpecialLinearGroup.mapGL ℝ h * UpperHalfPlane.J := by
  obtain ⟨k, rfl⟩ := hg
  have hk : IsUnit (k : Matrix (Fin 2) (Fin 2) ℤ).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 k.isUnit
  rcases Int.isUnit_iff.1 hk with h | h
  · refine ⟨⟨k, h⟩, Or.inl ?_⟩
    ext i j
    exact (mapGL_apply ⟨k, h⟩ i j).symm
  · refine ⟨⟨(k : Matrix (Fin 2) (Fin 2) ℤ) * !![-1, 0; 0, 1], ?_⟩, Or.inr ?_⟩
    · rw [Matrix.det_mul, h, Matrix.det_fin_two_of]; norm_num
    · have h0 : ∀ a b : ℤ, (a : ℝ) = ((a * -1 + b * 0 : ℤ) : ℝ) * -1 +
          ((a * 0 + b * 1 : ℤ) : ℝ) * 0 := fun a b => by push_cast; ring
      have h1 : ∀ a b : ℤ, (b : ℝ) = ((a * -1 + b * 0 : ℤ) : ℝ) * 0 +
          ((a * 0 + b * 1 : ℤ) : ℝ) * 1 := fun a b => by push_cast; ring
      ext i j
      have hJ : (UpperHalfPlane.J : Matrix (Fin 2) (Fin 2) ℝ) = !![-1, 0; 0, 1] := by
        simp [UpperHalfPlane.J, Matrix.GeneralLinearGroup.mkOfDetNeZero]
      rw [Units.val_mul, hJ, Matrix.mul_apply, Fin.sum_univ_two]
      change ((k.val i j : ℤ) : ℝ) =
        (((k.val * !![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i 0 : ℤ) : ℝ) * _ +
          (((k.val * !![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i 1 : ℤ) : ℝ) * _
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases j
      exacts [h0 _ _, h1 _ _]

/-- Two points of the half-plane are in the same orbit of `GL(2, ℤ)` if and only if `J` takes at
them the same value or two conjugate values. -/
theorem orbit_iff (τ τ' : ℍ) : (∃ g : fullGroup, g • τ = τ') ↔
    Jτ τ = Jτ τ' ∨ conj (Jτ τ) = Jτ τ' := by
  constructor
  · rintro ⟨⟨g, hg⟩, h⟩
    change g • τ = τ' at h
    obtain ⟨h', rfl | rfl⟩ := mem_full hg
    · exact Or.inl ((Jτ_eq_iff _ _).2 ⟨h', (mapGL_smul _ _).symm.trans h⟩)
    · rw [mul_smul, mapGL_smul] at h
      exact Or.inr ((Jτ_reflect τ).symm.trans ((Jτ_eq_iff _ _).2 ⟨h', h⟩))
  · rintro (h | h)
    · obtain ⟨g, hg⟩ := (Jτ_eq_iff _ _).1 h
      exact ⟨⟨_, sl_mem g⟩, (mapGL_smul g τ).trans hg⟩
    · rw [← Jτ_reflect] at h
      obtain ⟨g, hg⟩ := (Jτ_eq_iff _ _).1 h
      exact ⟨⟨_, mul_mem (sl_mem g) J_mem⟩,
        (mul_smul _ _ τ).trans ((mapGL_smul g _).trans hg)⟩

/-- **Page 254**, on (77), for the tori `ℂ/𝔓`: two points of the half-plane are in the same orbit
of the whole group `GL(2, ℤ)` if and only if the lattices are homothetic, or one of them is
homothetic to the conjugate of the other. The page says that the quotient by the whole group is the
set of the classes of curves modulo the passage to the complex conjugate. -/
@[montpellier "140-2, 254"]
theorem conformal_iff (τ τ' : ℍ) : (∃ g : fullGroup, g • τ = τ') ↔
    (∃ t : ℂ, t ≠ 0 ∧ IsScaled t (lat τ) (lat τ')) ∨
      ∃ t : ℂ, t ≠ 0 ∧ IsConjScaled t (lat τ) (lat τ') := by
  have hr := lat_reflect τ
  have h1 : (∃ t : ℂ, t ≠ 0 ∧ IsConjScaled t (lat τ) (lat τ')) ↔
      ∃ t : ℂ, t ≠ 0 ∧ IsScaled t (lat (UpperHalfPlane.J • τ)) (lat τ') := by
    refine exists_congr fun t => and_congr_right fun _ => ⟨fun h x => ?_, fun h x => ?_⟩
    · have h2 := h (conj x)
      rw [conj_conj, ← hr, one_mul, conj_conj] at h2
      exact h2
    · rw [h, ← hr, one_mul]
  rw [h1, homothetic_iff, homothetic_iff, orbit_iff, ← Jτ_reflect, Jτ_eq_iff, Jτ_eq_iff]

/-- The map `x + iy ↦ x + i|y|` of `ℂ` on the closed half-plane. -/
def fold (z : ℂ) : {z : ℂ // 0 ≤ z.im} := ⟨⟨z.re, |z.im|⟩, abs_nonneg _⟩

theorem fold_eq_iff (z w : ℂ) : fold z = fold w ↔ z = w ∨ conj z = w := by
  rw [Subtype.ext_iff, Complex.ext_iff]
  change z.re = w.re ∧ |z.im| = |w.im| ↔ _
  rw [abs_eq_abs, and_or_left, Complex.ext_iff, Complex.ext_iff, conj_re, conj_im,
    neg_eq_iff_eq_neg]

theorem isQuotientMap_fold : Topology.IsQuotientMap fold := by
  have hc : Continuous fold := Continuous.subtype_mk
    (equivRealProdCLM.symm.continuous.comp (continuous_re.prodMk continuous_im.abs)) _
  refine Topology.IsQuotientMap.of_comp
    (f := fun z : {z : ℂ // 0 ≤ z.im} => z.val) continuous_subtypeVal hc ?_
  have h : (fold ∘ fun z : {z : ℂ // 0 ≤ z.im} => z.val) = id := funext fun z =>
    Subtype.ext (Complex.ext rfl (abs_of_nonneg z.property))
  rw [h]
  exact .id

/-- The map which `j` defines from the half-plane to the closed half-plane. -/
def foldJ (τ : ℍ) : {z : ℂ // 0 ≤ z.im} := fold (1728 * Jτ τ)

theorem isQuotientMap_foldJ : Topology.IsQuotientMap foldJ := by
  have h1 : Topology.IsQuotientMap fun τ : ℍ => Jτ τ :=
    isOpenMap_Jτ.isQuotientMap continuous_Jτ Jτ_surjective
  exact (isQuotientMap_fold.comp
    (Homeomorph.mulLeft₀ (1728 : ℂ) (by norm_num)).isQuotientMap).comp h1

theorem foldJ_eq_iff (τ τ' : ℍ) : foldJ τ = foldJ τ' ↔ ∃ g : fullGroup, g • τ = τ' := by
  rw [foldJ, foldJ, fold_eq_iff, orbit_iff, map_mul, map_ofNat]
  exact or_congr (mul_right_inj' (by norm_num)) (mul_right_inj' (by norm_num))

/-- **Page 256**, (82), for the type `(1, 1)` and the model of `Teich`: the quotient of the
half-plane by the whole group `GL(2, ℤ)`, where the matrices of determinant `-1` operate by
antiholomorphic maps, is homeomorphic to the closed half-plane, by `j` up to conjugation. The page
only defines the quotient; the closed half-plane is ours. -/
@[montpellier "140-2, 256"]
def fullHomeo : MulAction.orbitRel.Quotient fullGroup ℍ ≃ₜ {z : ℂ // 0 ≤ z.im} :=
  (Homeomorph.Quotient.congrRight fun τ τ' => by
    refine Iff.trans ?_ (foldJ_eq_iff τ τ').symm
    exact (MulAction.orbitRel fullGroup ℍ).comm.trans Iff.rfl).trans
      (Topology.IsQuotientMap.homeomorph (f := ⟨foldJ, isQuotientMap_foldJ.continuous⟩)
        isQuotientMap_foldJ)

/-- `PSL(2, ℤ)` operates properly on the half-plane: for `K` and `L` compact, there are finitely
many elements `g` such that `gK` meets `L`. -/
theorem psl_proper {K L : Set ℍ} (hK : IsCompact K) (hL : IsCompact L) :
    {g : PSL(2, ℤ) | (Folder88HalfPlane.pslHom g '' K ∩ L).Nonempty}.Finite := by
  refine ((Folder88HalfPlane.modular_proper hK hL).image (QuotientGroup.mk :
    SL(2, ℤ) → PSL(2, ℤ))).subset ?_
  intro g hg
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective g
  exact ⟨h, hg, rfl⟩

end Grothendieck.Folder140_2Teichmuller
