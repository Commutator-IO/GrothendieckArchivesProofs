/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder145OuterCommutation
import Grothendieck.GroupTheory.Folder140_4Nielsen
import TauCeti.GroupTheory.FreeGroup.Hopfian
import Grothendieck.Attr

/-!
# Folder 145, pages 9 and 10: the discrete solutions are the identity and `τ`

Pages 7 to 9 describe an exterior automorphism `u` of `π = π_{0,3}` that commutes with `𝔖₃` by `p`
and `g`, with `u(l₀) = l₀ᵖ`, `u(l₁) = int(g)(l₁ᵖ)`. Pages 9 and 10 say that with the discrete group,
if `l₀ᵖ` and `int(g)(l₁ᵖ)` generate `π`, the only solution besides the identity is `τ`, given by
`p = -1`, `g = l₀^α l₁^β`, `α + β = 1`, `q = -1`, `r = 1`. The page says « on sait que » and gives
no proof.

## Main results

* `solutions_iff`: pages 9 and 10, the list of the pairs `(p, g)`;
* `outer_eq`: the endomorphisms are the `int(l₀^α)` and the `int(l₀^α) τ`;
* `solutions_exponents`: the exponents `(q, r)`, which are `(0, 0)` and `(-1, 1)`;
* `exists_inn_or_inn_t`: an endomorphism of `π` onto `π` that maps `l₀`, `l₁` to conjugates of
  `l₀ᵖ`, `l₁ᵖ`, is inner or the composite of `τ` and an inner automorphism. The commutation with
  `𝔖₃` is not needed;
* `closure_eq_top`, `solutions_iff_of_unit`: for `p = ±1` the condition that `l₀ᵖ` and
  `int(g)(l₁ᵖ)` generate `π` follows from the boxed relation of page 7. The page puts both.

## Method

The proofs are ours. The action on the abelianised group gives `p = ±1`. After composition with `τ`
the action is trivial, and the automorphism is inner by the theorem of Nielsen
(`Folder140_4Nielsen.ker_toGL`). For `closure_eq_top`, let `H` be the subgroup that is generated;
one builds an action of `π` on `π/H × ℤ/2` (see `closure_eq_top`).
-/

@[expose] public section

namespace Grothendieck.Folder145

/-! ### Automorphisms that act trivially on the abelianised group -/

/-- An automorphism of `π_{0,3}` that acts trivially on the abelianised group is inner (Nielsen). -/
theorem exists_inn_of_ab (u : MulAut Pi03) (h0 : ab0 (u l0) = 1 ∧ ab1 (u l0) = 0)
    (h1 : ab0 (u l1) = 0 ∧ ab1 (u l1) = 1) : ∃ a, u = inn a := by
  let e : Pi03 ≃* Folder140_2DiscreteLac.F := FreeGroup.freeGroupCongr finTwoEquiv
  have e0 : e l0 = Folder140_4PuncturedTorus.gx := rfl
  have e1 : e l1 = Folder140_4PuncturedTorus.gy := rfl
  have hd (w : Pi03) : (Folder140_4PuncturedTorus.deg (e w)).toAdd = ![ab0 w, ab1 w] := by
    have k0 : (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0)).comp
        (Folder140_4PuncturedTorus.deg.comp e.toMonoidHom) = deg := hom_ext
      (Multiplicative.toAdd.injective ((congrFun (congrArg _ (congrArg _ e0)) 0).trans
        ((congrFun Folder140_4PuncturedTorus.deg_gx 0).trans ab0_l0.symm)))
      (Multiplicative.toAdd.injective ((congrFun (congrArg _ (congrArg _ e1)) 0).trans
        ((congrFun Folder140_4PuncturedTorus.deg_gy 0).trans ab0_l1.symm)))
    have k1 : (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 1)).comp
        (Folder140_4PuncturedTorus.deg.comp e.toMonoidHom) = degOne := hom_ext
      (Multiplicative.toAdd.injective ((congrFun (congrArg _ (congrArg _ e0)) 1).trans
        ((congrFun Folder140_4PuncturedTorus.deg_gx 1).trans ab1_l0.symm)))
      (Multiplicative.toAdd.injective ((congrFun (congrArg _ (congrArg _ e1)) 1).trans
        ((congrFun Folder140_4PuncturedTorus.deg_gy 1).trans ab1_l1.symm)))
    funext i
    fin_cases i
    · exact congrArg Multiplicative.toAdd (DFunLike.congr_fun k0 w)
    · exact congrArg Multiplicative.toAdd (DFunLike.congr_fun k1 w)
  let φ : MulAut Folder140_2DiscreteLac.F := (e.symm.trans u).trans e
  have hφ (w : Pi03) : φ (e w) = e (u w) := by
    change e (u (e.symm (e w))) = _
    rw [e.symm_apply_apply]
  have h2 : Folder140_4Nielsen.toGL φ = 1 := by
    refine (Folder140_4Nielsen.induces_toGL φ).unique
      (Folder140_4PuncturedTorus.induces_of ?_ ?_)
    · rw [← e0, hφ, hd, h0.1, h0.2, Units.val_one, Matrix.one_mulVec]
    · rw [← e1, hφ, hd, h1.1, h1.2, Units.val_one, Matrix.one_mulVec]
  obtain ⟨a, ha⟩ : φ ∈ (MulAut.conj (G := Folder140_2DiscreteLac.F)).range :=
    Folder140_4Nielsen.ker_toGL ▸ h2
  refine ⟨e.symm a, MulEquiv.ext fun w => e.injective ?_⟩
  rw [← hφ, ← ha, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv,
    e.apply_symm_apply]

/-- An endomorphism of `π_{0,3}` onto itself is an automorphism. -/
theorem injective_of_surjective {u : Pi03 →* Pi03} (hu : Function.Surjective u) :
    Function.Injective u :=
  FreeGroupBasis.injective_of_surjective_of_card_le (FreeGroupBasis.ofFreeGroup (Fin 2)) hu le_rfl

/-- `u` is onto if and only if `u(l₀)` and `u(l₁)` generate `π_{0,3}`. -/
theorem closure_eq_top_iff (u : Pi03 →* Pi03) :
    Subgroup.closure {u l0, u l1} = ⊤ ↔ Function.Surjective u := by
  have h : Subgroup.closure {l0, l1} = (⊤ : Subgroup Pi03) := by
    refine top_unique ((FreeGroup.closure_range_of (Fin 2)).ge.trans (Subgroup.closure_mono ?_))
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [Or.inl rfl, Or.inr rfl]
  rw [← MonoidHom.range_eq_top, MonoidHom.range_eq_map, ← h, MonoidHom.map_closure,
    Set.image_pair]

/-- An endomorphism `u` of `π_{0,3}` onto itself, for which `u(l₀)` and `u(l₁)` are conjugate to
`l₀ᵖ` and `l₁ᵖ`, is inner with `p = 1`, or the composite of `τ` and of an inner automorphism with
`p = -1`. This statement is ours: nothing is assumed about `𝔖₃`, nor about `l_∞`. -/
theorem exists_inn_or_inn_t {u : Pi03 →* Pi03} (hu : Function.Surjective u) {p : ℤ} {a b : Pi03}
    (h0 : u l0 = a * l0 ^ p * a⁻¹) (h1 : u l1 = b * l1 ^ p * b⁻¹) :
    (p = 1 ∧ ∃ c, ∀ x, u x = c * x * c⁻¹) ∨ (p = -1 ∧ ∃ c, ∀ x, u x = c * t x * c⁻¹) := by
  have k0 : ab0 (u l0) = p ∧ ab1 (u l0) = 0 := by simp [h0]
  have k1 : ab0 (u l1) = 0 ∧ ab1 (u l1) = p := by simp [h1]
  -- `p` is a unit
  have hp : p ∣ 1 := by
    have h2 : deg.comp u = (zpowGroupHom p).comp deg := hom_ext
      (Multiplicative.toAdd.injective (k0.1.trans (by simp [deg, l0])))
      (Multiplicative.toAdd.injective (k1.1.trans (by simp [deg, l1])))
    obtain ⟨x, hx⟩ := hu l0
    have h3 := congrArg Multiplicative.toAdd (DFunLike.congr_fun h2 x)
    refine ⟨ab0 x, ?_⟩
    rw [← ab0_l0, ← hx]
    exact h3.trans (by simp [ab0])
  let v : MulAut Pi03 := MulEquiv.ofBijective u ⟨injective_of_surjective hu, hu⟩
  rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hp) with rfl | rfl
  · obtain ⟨c, hc⟩ := exists_inn_of_ab v k0 k1
    exact .inl ⟨rfl, c, fun x => DFunLike.congr_fun hc x⟩
  · have t0 : t l0 = l0⁻¹ := by decide
    have t1 : t l1 = l1⁻¹ := by decide
    have m0 : (v * t) l0 = (u l0)⁻¹ := by
      rw [MulAut.mul_apply, t0, map_inv]
      rfl
    have m1 : (v * t) l1 = (u l1)⁻¹ := by
      rw [MulAut.mul_apply, t1, map_inv]
      rfl
    obtain ⟨c, hc⟩ := exists_inn_of_ab (v * t) (by simp [m0, k0]) (by simp [m1, k1])
    refine .inr ⟨rfl, c, fun x => ?_⟩
    have h3 : t (t x) = x := DFunLike.congr_fun t_sq.1 x
    have h4 : v (t (t x)) = c * t x * c⁻¹ := DFunLike.congr_fun hc (t x)
    rwa [h3] at h4

/-! ### Pages 9 and 10 -/

/-- If `u` is onto, the `g` of `u v = int(g) v u` is unique. -/
theorem CommUpTo.unique {u : Pi03 →* Pi03} {v : MulAut Pi03} {g g' : Pi03}
    (hu : Function.Surjective u) (h : CommUpTo u v g) (h' : CommUpTo u v g') : g = g' := by
  have h1 : g'⁻¹ * g ∈ Subgroup.center Pi03 := by
    refine Subgroup.mem_center_iff.2 fun y => ?_
    obtain ⟨x, rfl⟩ := (v.surjective.comp hu) y
    have h2 : g * v (u x) * g⁻¹ = g' * v (u x) * g'⁻¹ := (h x).symm.trans (h' x)
    change v (u x) * (g'⁻¹ * g) = g'⁻¹ * g * v (u x)
    calc _ = g'⁻¹ * (g' * v (u x) * g'⁻¹) * g := by group
      _ = _ := by rw [← h2]; group
  rw [FreeGroup.center_eq_bot_of_nontrivial, Subgroup.mem_bot] at h1
  exact (inv_mul_eq_one.1 h1).symm

/-- P. 6: `τ` commutes with `ρ` up to `int(l₁)`, in the notation of page 7. -/
theorem commUpTo_t : CommUpTo t.toMonoidHom rho l1 := by
  intro x
  have h := DFunLike.congr_fun (mul_inv_eq_iff_eq_mul.1 t_conj_rho) x
  exact h

/-- `u v = int(g) v u` for `u = int(l₀^α)`, `v = ρ` and `g = l₀^α l₁^{-α}`. -/
theorem commUpTo_inn (α : ℤ) :
    CommUpTo (inn (l0 ^ α)).toMonoidHom rho (l0 ^ α * l1 ^ (-α)) := by
  have h := comm_rho_conj (u := MonoidHom.id Pi03) (g := 1) (fun x => by simp) α
  rwa [mul_one] at h

/-- `u v = int(g) v u` for `u = int(l₀^α) τ`, `v = ρ` and `g = l₀^α l₁^{1 - α}`. -/
theorem commUpTo_inn_t (α : ℤ) :
    CommUpTo ((inn (l0 ^ α)).toMonoidHom.comp t.toMonoidHom) rho (l0 ^ α * l1 ^ (1 - α)) := by
  have h := comm_rho_conj commUpTo_t α
  rwa [mul_assoc, ← zpow_one_add, ← sub_eq_add_neg] at h

/-- Pp. 9 and 10: let `u` be an endomorphism of the discrete group `π` onto itself with
`u(l₀) = l₀ᵖ`, that commutes with `ρ` up to `int(g)`. Then `u` is `int(l₀^α)` or `int(l₀^α) τ`: the
exterior automorphism is the identity or `τ`. The commutation with the `σᵢ` is not used, and
follows from `t_conj_s0`. -/
@[montpellier "145, 9, 10"]
theorem outer_eq {u : Pi03 →* Pi03} (hu : Function.Surjective u) {p : ℤ} {g : Pi03}
    (h0 : u l0 = l0 ^ p) (h : CommUpTo u rho g) :
    (p = 1 ∧ ∃ α : ℤ, u = (inn (l0 ^ α)).toMonoidHom) ∨
      (p = -1 ∧ ∃ α : ℤ, u = (inn (l0 ^ α)).toMonoidHom.comp t.toMonoidHom) := by
  have t0 : t l0 = l0⁻¹ := by decide
  rcases exists_inn_or_inn_t hu (a := 1) (by rw [h0]; group) ((comm_rho_iff h0).1 h).1 with
    ⟨rfl, c, hc⟩ | ⟨rfl, c, hc⟩
  · obtain ⟨α, rfl⟩ := (conj_l0_zpow_iff (a := c) one_ne_zero).1 (by
      rw [zpow_one, ← hc, h0, zpow_one])
    exact .inl ⟨rfl, α, MonoidHom.ext hc⟩
  · obtain ⟨α, rfl⟩ := (conj_l0_zpow_iff (a := c) (p := -1) (by decide)).1 (by
      rw [zpow_neg_one, ← t0, ← hc, h0, t0, zpow_neg_one])
    exact .inr ⟨rfl, α, MonoidHom.ext hc⟩

/-- Pp. 9 and 10: the pairs `(p, g)` for which `l₀ᵖ` and `int(g)(l₁ᵖ)` generate the discrete group
`π` and for which the boxed relation of page 7 holds. They are those of the identity, `p = 1` and
`g = l₀^α l₁^{-α}`, and those of `τ`, `p = -1` and `g = l₀^α l₁^β` with `α + β = 1`. The page asks
moreover that `p = ±1`, which follows. -/
@[montpellier "145, 9, 10"]
theorem solutions_iff (p : ℤ) (g : Pi03) :
    (Subgroup.closure {l0 ^ p, g * l1 ^ p * g⁻¹} = ⊤ ∧
      l0 ^ p * (g * l1 ^ p * g⁻¹) * (g * rho g * lInf ^ p * (g * rho g)⁻¹) = 1) ↔
      (p = 1 ∧ ∃ α : ℤ, g = l0 ^ α * l1 ^ (-α)) ∨
        (p = -1 ∧ ∃ α β : ℤ, α + β = 1 ∧ g = l0 ^ α * l1 ^ β) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨u, ⟨h0, h⟩, -⟩ := (existsUnique_comm_rho p g).2 h2
    have hu : Function.Surjective u := by
      rwa [← closure_eq_top_iff, h0, ((comm_rho_iff h0).1 h).1]
    rcases outer_eq hu h0 h with ⟨rfl, α, rfl⟩ | ⟨rfl, α, rfl⟩
    · exact .inl ⟨rfl, α, h.unique hu (commUpTo_inn α)⟩
    · exact .inr ⟨rfl, α, 1 - α, by ring, h.unique hu (commUpTo_inn_t α)⟩
  · have key {u : Pi03 →* Pi03} (hu : Function.Surjective u) (h0 : u l0 = l0 ^ p)
        (h : CommUpTo u rho g) : Subgroup.closure {l0 ^ p, g * l1 ^ p * g⁻¹} = ⊤ ∧
          l0 ^ p * (g * l1 ^ p * g⁻¹) * (g * rho g * lInf ^ p * (g * rho g)⁻¹) = 1 := by
      obtain ⟨h1, h2⟩ := (comm_rho_iff h0).1 h
      refine ⟨by rwa [← h0, ← h1, closure_eq_top_iff], ?_⟩
      rw [← h0, ← h1, ← h2, ← map_mul, ← map_mul, l0_mul_l1_mul_lInf, map_one]
    rintro (⟨rfl, α, rfl⟩ | ⟨rfl, α, β, hαβ, rfl⟩)
    · refine key (inn (l0 ^ α)).surjective ?_ (commUpTo_inn α)
      change l0 ^ α * l0 * (l0 ^ α)⁻¹ = _
      group
    · obtain rfl : β = 1 - α := by lia
      refine key ((inn (l0 ^ α)).surjective.comp t.surjective) ?_ (commUpTo_inn_t α)
      change l0 ^ α * t l0 * (l0 ^ α)⁻¹ = _
      rw [show t l0 = l0⁻¹ by decide]
      group

/-- P. 10: for the solutions of page 9 the exponents of the relation `g l₁^q σ_∞(g) = l₀^r` are
`q = r = 0` for the identity, and `q = -1`, `r = 1` for `τ`. In particular the solutions commute
with `σ_∞` too, up to inner automorphisms (`comm_sInf_iff`). -/
@[montpellier "145, 10"]
theorem solutions_exponents (α β q r : ℤ) :
    (l0 ^ α * l1 ^ (-α) * l1 ^ q * sInf (l0 ^ α * l1 ^ (-α)) = l0 ^ r ↔ q = 0 ∧ r = 0) ∧
      (α + β = 1 →
        (l0 ^ α * l1 ^ β * l1 ^ q * sInf (l0 ^ α * l1 ^ β) = l0 ^ r ↔ q = -1 ∧ r = 1)) := by
  constructor
  · have h := rel_conj_iff 1 α q r
    rw [mul_one] at h
    rw [h, map_one, mul_one, one_mul]
    constructor
    · intro h1
      have h2 := congrArg ab0 h1
      have h3 := congrArg ab1 h1
      simp only [ab0_zpow, ab0_l0, ab0_l1, ab1_zpow, ab1_l0, ab1_l1] at h2 h3
      exact ⟨by lia, by lia⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  · intro hαβ
    obtain rfl : β = 1 + -α := by lia
    have h := rel_conj_iff l1 α q r
    rw [mul_assoc (l0 ^ α), ← zpow_one_add] at h
    rw [h, rel_t_iff]

/-! ### The generation follows from the relation -/

/-- For `p = ±1`, if the product of `l₀ᵖ`, of a conjugate of `l₁ᵖ` and of a conjugate of `l_∞ᵖ` is
`1`, then the first two generate `π`. This statement is ours; its profinite analogue, with a unit
of `ℤ̂` in place of `±1`, is `GTInvertibility.closedClosure_eq_top_free`.

Let `H` be the subgroup generated and `v` its class in `π/H`; `v`, `g⁻¹ v`, `h⁻¹ v` are fixed by
`l₀`, `l₁`, `l_∞`. If `l₁ h⁻¹ v ≠ v`, let `π` act on `π/H × ℤ/2`, `l₀` by its action on `π/H` with
`1` added above `v`, `l₁` by its action on `π/H`. The second and the third factors fix the points
above `v` but `l₀ᵖ` does not. If `l₁ h⁻¹ v = v`, then `h⁻¹ v = l₀ l₁ h⁻¹ v = v`. -/
theorem closure_eq_top {p : ℤ} (hp : p = 1 ∨ p = -1) {g h : Pi03}
    (hr : l0 ^ p * (g * l1 ^ p * g⁻¹) * (h * lInf ^ p * h⁻¹) = 1) :
    Subgroup.closure {l0 ^ p, g * l1 ^ p * g⁻¹} = ⊤ := by
  classical
  -- a subgroup contains `k xᵖ k⁻¹` if and only if it contains `k x k⁻¹`
  have hpow (K : Subgroup Pi03) (k x : Pi03) : k * x ^ p * k⁻¹ ∈ K ↔ k * x * k⁻¹ ∈ K := by
    rcases hp with rfl | rfl
    · rw [zpow_one]
    · rw [← conj_zpow, zpow_neg_one, inv_mem_iff]
  set H : Subgroup Pi03 := Subgroup.closure {l0 ^ p, g * l1 ^ p * g⁻¹} with hH
  have hx : l0 ∈ H := by
    have h1 : 1 * l0 ^ p * 1⁻¹ ∈ H := by
      rw [one_mul, inv_one, mul_one]
      exact Subgroup.subset_closure (.inl rfl)
    simpa using (hpow H 1 l0).1 h1
  have hy : g * l1 * g⁻¹ ∈ H := (hpow H g l1).1 (Subgroup.subset_closure (.inr rfl))
  have hz : h * lInf * h⁻¹ ∈ H := by
    refine (hpow H h lInf).1 ?_
    rw [← inv_eq_of_mul_eq_one_right hr]
    exact inv_mem (mul_mem (Subgroup.subset_closure (.inl rfl))
      (Subgroup.subset_closure (.inr rfl)))
  let v : Pi03 ⧸ H := ((1 : Pi03) : Pi03 ⧸ H)
  have hv (k : Pi03) : k • v = v ↔ k ∈ H := by
    change ((k * 1 : Pi03) : Pi03 ⧸ H) = ((1 : Pi03) : Pi03 ⧸ H) ↔ _
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  have hc (k x : Pi03) (h1 : k * x * k⁻¹ ∈ H) : x • k⁻¹ • v = k⁻¹ • v := by
    rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul]
    exact (hv _).2 h1
  have hxv := (hv l0).2 hx
  have hyv := hc g l1 hy
  have hzv : (l0 * l1) • h⁻¹ • v = h⁻¹ • v := by
    have h1 := hc h lInf hz
    rw [lInf, inv_smul_eq_iff] at h1
    exact h1.symm
  by_cases h2 : l1 • h⁻¹ • v = v
  · -- `l₀` and `l₁` fix `v`
    have h3 : h⁻¹ • v = v := by rw [← hzv, mul_smul, h2, hxv]
    rw [h3] at h2
    refine top_unique ((FreeGroup.closure_range_of (Fin 2)).ge.trans ((Subgroup.closure_le _).2 ?_))
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [hx, (hv l1).1 h2]
  · exfalso
    let a0 : Equiv.Perm ((Pi03 ⧸ H) × ZMod 2) :=
      { toFun := fun q => (l0 • q.1, q.2 + if q.1 = v then 1 else 0)
        invFun := fun q => (l0⁻¹ • q.1, q.2 - if l0⁻¹ • q.1 = v then 1 else 0)
        left_inv := fun q => by simp
        right_inv := fun q => by simp }
    let a1 : Equiv.Perm ((Pi03 ⧸ H) × ZMod 2) :=
      (MulAction.toPerm l1).prodCongr (Equiv.refl _)
    let φ : Pi03 →* Equiv.Perm ((Pi03 ⧸ H) × ZMod 2) := FreeGroup.lift ![a0, a1]
    have p0 : φ l0 = a0 := by simp [φ, l0]
    have p1 : φ l1 = a1 := by simp [φ, l1]
    -- `φ` is above the action on `π/H`
    have hφ (k : Pi03) : ∀ q, (φ k q).1 = k • q.1 := by
      induction k using FreeGroup.induction_on with
      | one => exact fun q => by rw [map_one, one_smul]; rfl
      | of i =>
        fin_cases i
        · exact fun q => by change (φ l0 q).1 = l0 • q.1; rw [p0]; rfl
        · exact fun q => by change (φ l1 q).1 = l1 • q.1; rw [p1]; rfl
      | inv_of i ih =>
        intro q
        rw [eq_inv_smul_iff, ← ih, map_inv]
        exact congrArg Prod.fst (Equiv.apply_symm_apply (φ (.of i)) q)
      | mul a b ha hb => exact fun q => by rw [map_mul, Equiv.Perm.mul_apply, ha, hb, mul_smul]
    let T : Subgroup Pi03 :=
      (MulAction.stabilizer (Equiv.Perm ((Pi03 ⧸ H) × ZMod 2)) (v, (0 : ZMod 2))).comap φ
    have hT (k x : Pi03) (h1 : ∀ s, φ x (k⁻¹ • v, s) = (k⁻¹ • v, s)) : k * x * k⁻¹ ∈ T := by
      change φ (k * x * k⁻¹) (v, 0) = (v, 0)
      have h3 : φ k⁻¹ (v, 0) = (k⁻¹ • v, (φ k⁻¹ (v, 0)).2) := Prod.ext (hφ k⁻¹ _) rfl
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h3, h1, ← h3,
        ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have hyT : g * l1 * g⁻¹ ∈ T := hT g l1 fun s => by
      rw [p1]
      exact Prod.ext hyv rfl
    have hzT : h * lInf * h⁻¹ ∈ T := hT h lInf fun s => by
      rw [lInf, map_inv, Equiv.Perm.inv_eq_iff_eq, map_mul, p0, p1]
      refine Prod.ext ?_ ?_
      · change h⁻¹ • v = l0 • l1 • h⁻¹ • v
        rw [← mul_smul, hzv]
      · change s = s + if l1 • h⁻¹ • v = v then 1 else 0
        rw [ite_eq_right h2, add_zero]
    have hxT : l0 ∈ T := by
      have h4 : 1 * l0 ^ p * 1⁻¹ ∈ T := by
        rw [one_mul, inv_one, mul_one]
        rw [mul_assoc, mul_eq_one_iff_eq_inv] at hr
        rw [hr]
        exact inv_mem (mul_mem ((hpow T g l1).2 hyT) ((hpow T h lInf).2 hzT))
      simpa using (hpow T 1 l0).1 h4
    have h5 : φ l0 (v, 0) = (v, 0) := hxT
    rw [p0] at h5
    have h6 : (0 : ZMod 2) + (if v = v then 1 else 0) = 0 := congrArg Prod.snd h5
    rw [ite_eq_left rfl] at h6
    exact absurd h6 (by decide)

/-- Pp. 9 and 10, with the condition `p = ±1` of the page and without the condition that `l₀ᵖ` and
`int(g)(l₁ᵖ)` generate `π`, which follows: the boxed relation of page 7 alone has the solutions of
`solutions_iff`. -/
@[montpellier "145, 9, 10"]
theorem solutions_iff_of_unit {p : ℤ} (hp : p = 1 ∨ p = -1) (g : Pi03) :
    l0 ^ p * (g * l1 ^ p * g⁻¹) * (g * rho g * lInf ^ p * (g * rho g)⁻¹) = 1 ↔
      (p = 1 ∧ ∃ α : ℤ, g = l0 ^ α * l1 ^ (-α)) ∨
        (p = -1 ∧ ∃ α β : ℤ, α + β = 1 ∧ g = l0 ^ α * l1 ^ β) := by
  rw [← solutions_iff]
  exact ⟨fun h => ⟨closure_eq_top hp h, h⟩, And.right⟩

end Grothendieck.Folder145
