/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder16HyperplaneSection
import Grothendieck.Attr

/-!
# Folder 16, page 49: `C(Y) ⇒ A″` and the candidate `y = Λ_Yφ^*x`

Register 16.47 (letter of January 1967). The page defines, for `Y` a smooth hyperplane section of
`X` (`dim X = n`), `A″(X)`: if `2i ≥ n − 1`, every algebraic class of `H^{2i+2}(X)` is `φ_*` of an
algebraic class of `H^{2i}(Y)` (the page writes `H^i`, `H^{i+2}`; here cohomological degrees).
It says that this condition is « trivially implied » by `C(Y)`: « we take `y = Λ_Yφ^+(x)` ».

## What the page's proof gives

The degrees of `A″` on `X` are `a = 2i + 2 ≥ n + 1 > n`. In degree `a > n` the page's formula
`(5)` (page 32, `φ_*Λ_Yφ^* = id − ∑ p^X_i`, `formule_cinq_section`) leaves exactly one term: the
projection on the top `L^{a−n}P^{2n−a}(X)` of a chain. So `φ_*Λ_Yφ^*x = x − t(x)`, with `t(x)`
the component of `x` on `L^{a−n}P^{2n−a}(X)` (`φl_lambda'_φs_sommet`), and his candidate works
for `x` iff `t(x) = 0` (`candidat_eq_self_iff`). Since `φ^*` kills the tops
(`φs_sommet_apply`), no operator on `H*(Y)` applied to `φ^*x` can give back `t(x)`
(`φl_comp_φs_eq`, `φl_comp_φs_sommet`). In the critical degree `n + 1` (`n` odd) the missing
component is the one on `L_XP^{n−1}(X)`, in degree `n + 2` (`n` even, the edition's corrected
index) the one on `L_X²P^{n−2}(X)`.

What remains true (`aDoublePrime_iff_sommet`): under `C(Y)`, `x` algebraic is `φ_*` of an algebraic
class iff its top component `t(x)` is. So `C(Y)` reduces `A″` to the tops, and gives it when every
top component of an algebraic class is `L_X` of an algebraic class (`aDoublePrime_of_sommet_L`),
for instance under `C(X)` (`aDoublePrime_of_cX`, with `y = φ^*Λ_Xx`, which does not use `C(Y)`).

## The implication itself, in a model

`CarreA2` is the slice of the setting that `A″` sees in one degree `2i ≥ n − 1`: the groups
`H^{2i}`, `H^{2i+2}` of `X` and `Y`, the maps `φ^*`, `φ_*`, `L_X`, `L_Y`, `Λ_Y`, the algebraic
classes, with `φ_*φ^* = L_X`, `φ^*φ_* = L_Y`, `L_YΛ_Y = 1` and weak Lefschetz as fields. In it,
under `C(Y)`, `A″` is equivalent to `A″` on the algebraic classes of `Ker φ^*`
(`CarreA2.aDoublePrime_iff_noyau`). `contreExemple` is the critical slice of a threefold
(`n = 3`, `2i = 2`) with a primitive class `p ∈ H²(X)` such that `L_Xp` is algebraic and `p` is
not; `C(Y)` holds, `A″` fails, and the candidate `Λ_Yφ^*(L_Xp) = 0` gives nothing
(`contreExemple_cY_not_aDoublePrime`, `contreExemple_candidat`). So `C(Y) ⇒ A″` is not a
consequence of the setting. The model has `A(X)` and `D(X)` false in that degree (`L_Xp` is
numerically trivial against the algebraic classes `ℚℓ` of `H²(X)`), as any such model must:
`A(X)` in that degree gives `A″` at once (`CarreA2.aDoublePrime_of_aZero`, `y = φ^*u`). It is a
model of linear algebra, not a variety: it refutes no geometric statement.

## References

* A. Grothendieck, Folder 16, pp. 32, 49 (transcription `transcripts/16/batch-03.fr.tex`;
  register 16.47, Divergence 19)
-/

@[expose] public section

namespace Grothendieck.Folder16.Lefschetz

open Finset

section Section

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

namespace SectionHyperplane

variable {m : ℕ} {π : ℤ → Module.End R M} {L Λ : Module.End R M} {p : ℕ → ℕ → Module.End R M}
  {π' : ℤ → Module.End R N} {L' Λ' : Module.End R N} {p' : ℕ → ℕ → Module.End R N}
  {φs : M →ₗ[R] N} {φl : N →ₗ[R] M} (h : SectionHyperplane π m L Λ p π' L' Λ' p' φs φl)
include h

/-- In the degree `j + 2(n − j)` of the top of the chain of `Pʲ` (`j < n = m + 1`), the page's
`∑_{0 ≤ i ≤ 2n} p^X_i` is the projection on that top. -/
theorem sommeExtremites_apply_sommet {j : ℕ} (hj : j ≤ m) {x : M}
    (hx : π ((j : ℤ) + 2 * ((m + 1 - j : ℕ) : ℤ)) x = x) :
    sommeExtremites (m + 1) p x = p j (m + 1 - j) x := by
  have h1 : ∀ k ∈ range (m + 1 + 1), p k 0 x = 0 := fun k hk => by
    have hk' := mem_range.1 hk
    rw [← hx, h.X.p_proj_apply (by omega) (Nat.zero_le _), ite_eq_right (by omega)]
  have h2 : ∀ k ∈ range (m + 1), k ≠ j → p k (m + 1 - k) x = 0 := fun k hk hkj => by
    have hk' := mem_range.1 hk
    rw [← hx, h.X.p_proj_apply (by omega) le_rfl, ite_eq_right (by omega)]
  rw [sommeExtremites, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    sum_eq_zero h1, zero_add,
    sum_eq_single j h2 (fun hj' => absurd (mem_range.2 (by omega)) hj')]

/-- **Page 49, the candidate `y = Λ_Yφ^*x`, by formula `(5)`.** For `x` of degree
`j + 2(n − j) > n`: `φ_*Λ_Yφ^*x = x − t(x)`, `t(x)` the component of `x` on the top
`L^{n−j}Pʲ(X)`. -/
theorem φl_lambda'_φs_sommet {j : ℕ} (hj : j ≤ m) {x : M}
    (hx : π ((j : ℤ) + 2 * ((m + 1 - j : ℕ) : ℤ)) x = x) :
    φl (Λ' (φs x)) = x - p j (m + 1 - j) x := by
  have h5 := LinearMap.congr_fun h.formule_cinq_section x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    one_apply_eq_self] at h5
  rw [h5, h.sommeExtremites_apply_sommet hj hx]

/-- **Page 49: the page's candidate works for `x` iff the top component of `x` is zero.** -/
theorem candidat_eq_self_iff {j : ℕ} (hj : j ≤ m) {x : M}
    (hx : π ((j : ℤ) + 2 * ((m + 1 - j : ℕ) : ℤ)) x = x) :
    φl (Λ' (φs x)) = x ↔ p j (m + 1 - j) x = 0 := by
  rw [h.φl_lambda'_φs_sommet hj hx, sub_eq_self]

/-- No operator `g` on `H*(Y)` sees the tops: `φ_*gφ^*` kills them, since `φ^*` does. -/
theorem φl_comp_φs_sommet {j : ℕ} (hj : j ≤ m + 1) (g : Module.End R N) (x : M) :
    φl (g (φs (p j (m + 1 - j) x))) = 0 := by
  rw [h.φs_sommet_apply hj, map_zero, map_zero]

/-- `φ_*gφ^*x` only depends on `x − t(x)`: an operator on `H*(Y)` applied to `φ^*x` cannot give
back the top component `t(x)`. -/
theorem φl_comp_φs_eq {j : ℕ} (hj : j ≤ m + 1) (g : Module.End R N) (x : M) :
    φl (g (φs x)) = φl (g (φs (x - p j (m + 1 - j) x))) := by
  rw [map_sub φs, h.φs_sommet_apply hj, sub_zero]

/-- **`C(Y)` reduces `A″` to the tops.** If `φ^*` keeps algebraic classes and `Λ_Y` does (`C(Y)`),
an algebraic `x` of degree `j + 2(n − j)` is `φ_*` of an algebraic class iff its top component
is. -/
theorem aDoublePrime_iff_sommet (ZX : Submodule R M) (ZY : Submodule R N)
    (hφs : ∀ x ∈ ZX, φs x ∈ ZY) (hCY : ∀ y ∈ ZY, Λ' y ∈ ZY) {j : ℕ} (hj : j ≤ m) {x : M}
    (hx : π ((j : ℤ) + 2 * ((m + 1 - j : ℕ) : ℤ)) x = x) (hxZ : x ∈ ZX) :
    (∃ y ∈ ZY, φl y = x) ↔ ∃ y ∈ ZY, φl y = p j (m + 1 - j) x := by
  have h0 := h.φl_lambda'_φs_sommet hj hx
  have hy0 : Λ' (φs x) ∈ ZY := hCY _ (hφs x hxZ)
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨y - Λ' (φs x), ZY.sub_mem hy hy0, by rw [map_sub, hyx, h0, sub_sub_cancel]⟩
  · rintro ⟨y, hy, hyt⟩
    exact ⟨Λ' (φs x) + y, ZY.add_mem hy0 hy, by rw [map_add, h0, hyt, sub_add_cancel]⟩

/-- **A corrected proof of `C(Y) ⇒ A″`, under an extra hypothesis**: the top component of `x` is
`L_X` of an algebraic class `u`. Then `y = Λ_Yφ^*x + φ^*u`. -/
theorem aDoublePrime_of_sommet_L (ZX : Submodule R M) (ZY : Submodule R N)
    (hφs : ∀ x ∈ ZX, φs x ∈ ZY) (hCY : ∀ y ∈ ZY, Λ' y ∈ ZY) {j : ℕ} (hj : j ≤ m) {x : M}
    (hx : π ((j : ℤ) + 2 * ((m + 1 - j : ℕ) : ℤ)) x = x) (hxZ : x ∈ ZX)
    (hu : ∃ u ∈ ZX, L u = p j (m + 1 - j) x) : ∃ y ∈ ZY, φl y = x := by
  obtain ⟨u, hu, hLu⟩ := hu
  exact (h.aDoublePrime_iff_sommet ZX ZY hφs hCY hj hx hxZ).2
    ⟨φs u, hφs u hu, by rw [h.φl_φs_apply, hLu]⟩

/-- **`C(X) ⇒ A″`** (the register's repair, `y = φ^*Λ_Xx`): in every degree `a > n`, if `Λ_X` and
`φ^*` keep algebraic classes, every algebraic class of degree `a` is `φ_*` of an algebraic one. -/
theorem aDoublePrime_of_cX (ZX : Submodule R M) (ZY : Submodule R N)
    (hφs : ∀ x ∈ ZX, φs x ∈ ZY) (hCX : ∀ x ∈ ZX, Λ x ∈ ZX) {a : ℤ} (ha : (m : ℤ) + 2 ≤ a)
    {x : M} (hx : π a x = x) (hxZ : x ∈ ZX) : ∃ y ∈ ZY, φl y = x := by
  refine ⟨φs (Λ x), hφs _ (hCX x hxZ), ?_⟩
  have hb : ∀ k ∈ range (m + 1 + 1), p k 0 x = 0 := fun k hk => by
    have hk' := mem_range.1 hk
    rw [← hx, h.X.p_proj_apply (by omega) (Nat.zero_le _), ite_eq_right (by omega)]
  rw [h.φl_φs_apply, h.X.L_Λ_apply, sum_eq_zero hb, sub_zero]

end SectionHyperplane

end Section

end Grothendieck.Folder16.Lefschetz

namespace Grothendieck.Folder16DoublePrime

/-- The slice of the setting that `A″` sees in one degree `2i ≥ n − 1`: `V = H^{2i}(X)`,
`U = H^{2i+2}(X)`, `W = H^{2i}(Y)`, `W₁ = H^{2i+2}(Y)`, the maps `φ^*` (`pullV`, `pullU`), `φ_*`
(`push`), `L_X`, `L_Y`, `Λ_Y`, and the algebraic classes. The fields after the data are
hypotheses of the setting: `φ_*φ^* = L_X`, `φ^*φ_* = L_Y` (page 35), `L_YΛ_Y = 1` (hard Lefschetz
on `Y`, `2i ≥ dim Y`), `φ_*` onto (weak Lefschetz), and the maps keep algebraic classes. -/
structure CarreA2 (K V U W W₁ : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U]
    [Module K U] [AddCommGroup W] [Module K W] [AddCommGroup W₁] [Module K W₁] where
  /-- `φ^* : H^{2i}(X) → H^{2i}(Y)`. -/
  pullV : V →ₗ[K] W
  /-- `φ^* : H^{2i+2}(X) → H^{2i+2}(Y)`. -/
  pullU : U →ₗ[K] W₁
  /-- `φ_* : H^{2i}(Y) → H^{2i+2}(X)`. -/
  push : W →ₗ[K] U
  /-- `L_X : H^{2i}(X) → H^{2i+2}(X)`. -/
  L : V →ₗ[K] U
  /-- `L_Y : H^{2i}(Y) → H^{2i+2}(Y)`. -/
  LY : W →ₗ[K] W₁
  /-- `Λ_Y : H^{2i+2}(Y) → H^{2i}(Y)`. -/
  ΛY : W₁ →ₗ[K] W
  /-- The algebraic classes of `H^{2i}(X)`. -/
  ZV : Submodule K V
  /-- The algebraic classes of `H^{2i+2}(X)`. -/
  ZU : Submodule K U
  /-- The algebraic classes of `H^{2i}(Y)`. -/
  ZW : Submodule K W
  /-- The algebraic classes of `H^{2i+2}(Y)`. -/
  ZW₁ : Submodule K W₁
  /-- `φ_*φ^* = L_X`. -/
  fac : ∀ v, push (pullV v) = L v
  /-- `φ^*φ_* = L_Y`. -/
  fac' : ∀ w, pullU (push w) = LY w
  /-- `L_YΛ_Y = 1` on `H^{2i+2}(Y)`. -/
  LY_ΛY : ∀ w, LY (ΛY w) = w
  /-- Weak Lefschetz: `φ_* : H^{2i}(Y) → H^{2i+2}(X)` is onto. -/
  push_surj : Function.Surjective push
  /-- `φ^*` keeps algebraic classes. -/
  pullV_mem : ∀ v ∈ ZV, pullV v ∈ ZW
  /-- `φ^*` keeps algebraic classes. -/
  pullU_mem : ∀ u ∈ ZU, pullU u ∈ ZW₁
  /-- `φ_*` keeps algebraic classes. -/
  push_mem : ∀ w ∈ ZW, push w ∈ ZU
  /-- `L_X` keeps algebraic classes. -/
  L_mem : ∀ v ∈ ZV, L v ∈ ZU
  /-- `L_Y` keeps algebraic classes. -/
  LY_mem : ∀ w ∈ ZW, LY w ∈ ZW₁

namespace CarreA2

variable {K V U W W₁ : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U]
  [Module K U] [AddCommGroup W] [Module K W] [AddCommGroup W₁] [Module K W₁]
  (C : CarreA2 K V U W W₁)

/-- `C(Y)` in this degree: `Λ_Y` keeps algebraic classes. -/
def CY : Prop := ∀ w ∈ C.ZW₁, C.ΛY w ∈ C.ZW

/-- `A″` in this degree: every algebraic class of `H^{2i+2}(X)` is `φ_*` of an algebraic class. -/
def ADoublePrime : Prop := ∀ z ∈ C.ZU, ∃ y ∈ C.ZW, C.push y = z

/-- `A` in this degree: every algebraic class of `H^{2i+2}(X)` is `L_X` of an algebraic class. -/
def AZero : Prop := ∀ z ∈ C.ZU, ∃ v ∈ C.ZV, C.L v = z

/-- The defect of the candidate lies in `Ker φ^*`: `φ^*(z − φ_*Λ_Yφ^*z) = 0`. -/
theorem pullU_candidat (z : U) : C.pullU (z - C.push (C.ΛY (C.pullU z))) = 0 := by
  rw [map_sub, C.fac', C.LY_ΛY, sub_self]

/-- Under `C(Y)`, `A″` holds iff it holds for the algebraic classes of `Ker φ^*` (in degree
`> n`, the tops). -/
theorem aDoublePrime_iff_noyau (hC : C.CY) :
    C.ADoublePrime ↔ ∀ t ∈ C.ZU, C.pullU t = 0 → ∃ y ∈ C.ZW, C.push y = t := by
  refine ⟨fun hA t ht _ => hA t ht, fun hK z hz => ?_⟩
  have hy0 : C.ΛY (C.pullU z) ∈ C.ZW := hC _ (C.pullU_mem z hz)
  obtain ⟨y, hy, hyt⟩ := hK _ (C.ZU.sub_mem hz (C.push_mem _ hy0)) (C.pullU_candidat z)
  exact ⟨C.ΛY (C.pullU z) + y, C.ZW.add_mem hy0 hy, by rw [map_add, hyt, add_sub_cancel]⟩

/-- **`C(Y) ⇒ A″` under an extra hypothesis**: every algebraic class of `Ker φ^*` is `L_X` of an
algebraic class. -/
theorem aDoublePrime_of_noyau (hC : C.CY)
    (hK : ∀ t ∈ C.ZU, C.pullU t = 0 → ∃ v ∈ C.ZV, C.L v = t) : C.ADoublePrime :=
  (C.aDoublePrime_iff_noyau hC).2 fun t ht h0 => by
    obtain ⟨v, hv, hvt⟩ := hK t ht h0
    exact ⟨C.pullV v, C.pullV_mem v hv, by rw [C.fac, hvt]⟩

/-- `A` in this degree gives `A″` at once, without `C(Y)`: `y = φ^*v`. -/
theorem aDoublePrime_of_aZero (hA : C.AZero) : C.ADoublePrime := fun z hz => by
  obtain ⟨v, hv, hvz⟩ := hA z hz
  exact ⟨C.pullV v, C.pullV_mem v hv, by rw [C.fac, hvz]⟩

end CarreA2

/-- The critical slice of a threefold `X` (`n = 3`, `2i = 2`): `H²(X) = ℚℓ ⊕ ℚp`,
`H⁴(X) = ℚℓ² ⊕ ℚL_Xp` (`L_X` the identity in these bases, `p` primitive), `Y` a surface with
`H²(Y) = ℚφ^*ℓ ⊕ ℚφ^*p ⊕ E`, `E = Ker φ_*` of rank one, `H⁴(Y) = ℚ`, `φ^*ℓ² = [pt]`,
`φ^*(L_Xp) = 0`, `Λ_Y[pt] = φ^*ℓ`. Algebraic: `ℓ` in `H²(X)`, all of `H⁴(X)` (so `L_Xp`, not
`p`), `φ^*ℓ` in `H²(Y)`, all of `H⁴(Y)`. -/
noncomputable def contreExemple : CarreA2 ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × (ℚ × ℚ)) ℚ where
  pullV := (LinearMap.fst ℚ ℚ ℚ).prod ((LinearMap.snd ℚ ℚ ℚ).prod 0)
  pullU := LinearMap.fst ℚ ℚ ℚ
  push := (LinearMap.fst ℚ ℚ (ℚ × ℚ)).prod (LinearMap.fst ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ))
  L := LinearMap.id
  LY := LinearMap.fst ℚ ℚ (ℚ × ℚ)
  ΛY := LinearMap.inl ℚ ℚ (ℚ × ℚ)
  ZV := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  ZU := ⊤
  ZW := LinearMap.range (LinearMap.inl ℚ ℚ (ℚ × ℚ))
  ZW₁ := ⊤
  fac _ := rfl
  fac' _ := rfl
  LY_ΛY _ := rfl
  push_surj z := ⟨(z.1, (z.2, 0)), rfl⟩
  pullV_mem v hv := by
    obtain ⟨a, rfl⟩ := hv
    exact ⟨a, rfl⟩
  pullU_mem _ _ := Submodule.mem_top
  push_mem _ _ := Submodule.mem_top
  L_mem _ _ := Submodule.mem_top
  LY_mem _ _ := Submodule.mem_top

/-- In `contreExemple`, `C(Y)` holds: `Λ_Y[pt] = φ^*ℓ` is algebraic. -/
theorem contreExemple_cY : contreExemple.CY := fun w _ => ⟨w, rfl⟩

/-- In `contreExemple`, `A″` fails: `L_Xp = (0, 1)` is algebraic, and `φ_*` of the algebraic
classes `ℚφ^*ℓ` of `H²(Y)` is the line `ℚℓ²`. -/
theorem contreExemple_not_aDoublePrime : ¬ contreExemple.ADoublePrime := by
  intro h
  obtain ⟨y, ⟨a, rfl⟩, hy⟩ := h (0, 1) Submodule.mem_top
  have h2 : (0 : ℚ) = 1 := congrArg Prod.snd hy
  exact zero_ne_one h2

/-- **Page 49, « `C(Y)` trivially implies `A″` », in a model**: a model of the setting where
`C(Y)` holds and `A″` fails. -/
@[montpellier "16, 49"]
theorem contreExemple_cY_not_aDoublePrime :
    contreExemple.CY ∧ ¬ contreExemple.ADoublePrime :=
  ⟨contreExemple_cY, contreExemple_not_aDoublePrime⟩

/-- **Page 49, the candidate `y = Λ_Yφ^*x`, in the model**: for the algebraic class
`x = L_Xp = (0, 1)`, `φ_*Λ_Yφ^*x = 0 ≠ x`. -/
@[montpellier "16, 49"]
theorem contreExemple_candidat :
    ((0, 1) : ℚ × ℚ) ∈ contreExemple.ZU ∧
      contreExemple.push (contreExemple.ΛY (contreExemple.pullU (0, 1))) ≠ (0, 1) := by
  refine ⟨Submodule.mem_top, fun h => ?_⟩
  have h2 : (0 : ℚ) = 1 := congrArg Prod.snd h
  exact zero_ne_one h2

/-- The model also has hard Lefschetz on `X` (`L_X : H²(X) → H⁴(X)` bijective), weak Lefschetz
for `φ^*` (injective on `H²(X)`), `φ^*` killing the top `L_Xp`, and `φ^*p` primitive on `Y`;
`A` fails in this degree (`L_Xp` is not `L_X` of an algebraic class). -/
theorem contreExemple_lefschetz :
    Function.Bijective contreExemple.L ∧ Function.Injective contreExemple.pullV ∧
      contreExemple.pullU (0, 1) = 0 ∧ contreExemple.LY (contreExemple.pullV (0, 1)) = 0 ∧
      ¬ contreExemple.AZero :=
  ⟨Function.bijective_id, fun v v' h => by
      have h1 : v.1 = v'.1 := congrArg (fun w : ℚ × (ℚ × ℚ) => w.1) h
      have h2 : v.2 = v'.2 := congrArg (fun w : ℚ × (ℚ × ℚ) => w.2.1) h
      exact Prod.ext h1 h2, rfl, rfl,
    fun hA => contreExemple_not_aDoublePrime (contreExemple.aDoublePrime_of_aZero hA)⟩

end Grothendieck.Folder16DoublePrime
