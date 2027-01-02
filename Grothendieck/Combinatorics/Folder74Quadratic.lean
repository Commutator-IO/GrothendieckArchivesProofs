/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 74: when is a symmetric bilinear form a second difference (page 35)

Page 35 considers the maps `λ : V → Z` with `λ(0) = 0` and
`λ(u + v) − λ(u) − λ(v) = μ(u, v)`, `μ` symmetric and bi-additive, which it calls quadratic forms
defined up to an additive map. Its last sentence says that when `V` is free over `ℤ/n`, with basis
`(eᵢ)`, a given `μ` comes from such a `λ` if and only if `μ(eᵢ, eᵢ) ∈ 2Z` for all `i`.

* `exists_iff`: for every `n`, `λ` exists if and only if for every `i` there is `a ∈ Z` with
  `n a = (n(n−1)/2) μ(eᵢ, eᵢ)`.
* `exists_of_two_dvd`: the condition of the page is sufficient, for every `n`.
* `page35_two`: it is also necessary when `n = 2`, that is when `V` is killed by `2` (the case of
  the folder, where `V` is an `𝔽₂`-vector space).
* `page35_fails`: it is not necessary for `n = 4`: `V = ℤ/4`, `Z = ℤ/2`, `μ(x, y) = xy mod 2`,
  `λ(x) = x(x − 1)/2 mod 2`; here `2Z = 0` and `μ(1, 1) = 1`.

The proof of `exists_iff` is ours: `μ` defines a commutative extension of `V` by `Z`, `λ` is a
splitting of it, and a splitting is given by a lift of order dividing `n` of each `eᵢ`.

## Sources

The counterexample `ℤ/4` is suggested by Book IV of the text aiXiv 261217.000002, produced by an AI
and checked by no person.

## References

* A. Grothendieck, folder 74, p. 35 (the page is written in pencil and stops on this sentence)
-/

@[expose] public section

namespace Grothendieck.Folder74Quadratic

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]

/-- `λ` has `μ` as second difference (`λ(0) = 0` follows). -/
def IsPrim (μ : V →+ V →+ Z) (l : V → Z) : Prop := ∀ u v, l (u + v) = l u + l v + μ u v

theorem IsPrim.zero {μ : V →+ V →+ Z} {l : V → Z} (h : IsPrim μ l) : l 0 = 0 := by
  have h1 := h 0 0
  rw [add_zero, map_zero, add_zero] at h1
  exact left_eq_add.1 h1

theorem IsPrim.nsmul {μ : V →+ V →+ Z} {l : V → Z} (h : IsPrim μ l) (x : V) (k : ℕ) :
    l (k • x) = k • l x + k.choose 2 • μ x x := by
  induction k with
  | zero => rw [zero_nsmul, h.zero, zero_nsmul, Nat.choose_zero_succ, zero_nsmul, add_zero]
  | succ k ih =>
    rw [succ_nsmul, h, ih, map_nsmul, AddMonoidHom.nsmul_apply, Nat.choose_succ_succ' k 1,
      Nat.choose_one_right, succ_nsmul, add_nsmul]
    abel1

/-- The extension of `V` by `Z` defined by the cocycle `μ`. -/
@[ext]
structure Ext (μ : V →+ V →+ Z) where
  /-- The component in `Z`. -/
  z : Z
  /-- The component in `V`. -/
  v : V

namespace Ext

variable {μ : V →+ V →+ Z}

instance : Add (Ext μ) := ⟨fun a b => ⟨a.z + b.z + μ a.v b.v, a.v + b.v⟩⟩

instance : Zero (Ext μ) := ⟨⟨0, 0⟩⟩

instance : Neg (Ext μ) := ⟨fun a => ⟨-a.z + μ a.v a.v, -a.v⟩⟩

theorem add_z (a b : Ext μ) : (a + b).z = a.z + b.z + μ a.v b.v := rfl

theorem add_v (a b : Ext μ) : (a + b).v = a.v + b.v := rfl

/-- The extension is commutative when `μ` is symmetric. -/
@[reducible]
def grp (hμ : ∀ u v, μ u v = μ v u) : AddCommGroup (Ext μ) where
  add_assoc a b c := Ext.ext (by
    rw [add_z, add_z, add_z, add_z, add_v, add_v, map_add, map_add, AddMonoidHom.add_apply]
    abel1) (add_assoc _ _ _)
  zero_add a := Ext.ext (by
    change 0 + a.z + μ 0 a.v = a.z
    rw [map_zero, AddMonoidHom.zero_apply, zero_add, add_zero]) (zero_add _)
  add_zero a := Ext.ext (by
    change a.z + 0 + μ a.v 0 = a.z
    rw [map_zero, add_zero, add_zero]) (add_zero _)
  neg_add_cancel a := Ext.ext (by
    change -a.z + μ a.v a.v + a.z + μ (-a.v) a.v = 0
    rw [map_neg, AddMonoidHom.neg_apply]
    abel1) (neg_add_cancel _)
  add_comm a b := Ext.ext (by
    rw [add_z, add_z, hμ a.v b.v, add_comm a.z]) (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

end Ext

/-- For `V` free over `ℤ/n` with basis `(eᵢ)`, a symmetric bi-additive `μ` is a second difference
if and only if for every `i` the element `(n(n−1)/2) μ(eᵢ, eᵢ)` is in `nZ`. -/
theorem exists_iff {n : ℕ} {ι : Type*} [Module (ZMod n) V] (b : Module.Basis ι (ZMod n) V)
    (μ : V →+ V →+ Z) (hμ : ∀ u v, μ u v = μ v u) :
    (∃ l, IsPrim μ l) ↔ ∀ i, ∃ a : Z, n • a = n.choose 2 • μ (b i) (b i) := by
  have kill (x : V) : n • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
  constructor
  · rintro ⟨l, h⟩ i
    refine ⟨-l (b i), ?_⟩
    have e := h.nsmul (b i) n
    rw [kill, h.zero] at e
    rw [smul_neg]
    exact neg_eq_of_add_eq_zero_right e.symm
  · intro H
    choose a ha using H
    let _ : AddCommGroup (Ext μ) := Ext.grp hμ
    let pr : Ext μ →+ V :=
      { toFun := Ext.v
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have pow (x : Ext μ) (k : ℕ) : k • x = ⟨k • x.z + k.choose 2 • μ x.v x.v, k • x.v⟩ := by
      induction k with
      | zero =>
        rw [zero_nsmul, zero_nsmul, zero_nsmul, Nat.choose_zero_succ, zero_nsmul, add_zero]
        rfl
      | succ k ih =>
        rw [succ_nsmul, ih]
        refine Ext.ext ?_ (succ_nsmul _ _).symm
        change k • x.z + k.choose 2 • μ x.v x.v + x.z + μ (k • x.v) x.v = _
        have hc : (k + 1).choose 2 = k + k.choose 2 := by
          rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
        rw [map_nsmul, AddMonoidHom.nsmul_apply, hc, succ_nsmul, add_nsmul]
        ac_rfl
    let e (i : ι) : Ext μ := ⟨-a i, b i⟩
    have he (i : ι) : zmultiplesHom (Ext μ) (e i) n = 0 := by
      rw [zmultiplesHom_apply, natCast_zsmul, pow]
      refine Ext.ext ?_ (kill _)
      change n • -a i + n.choose 2 • μ (b i) (b i) = 0
      rw [← ha i, smul_neg, neg_add_cancel]
    let s : V →+ Ext μ := (Finsupp.liftAddHom fun i => ZMod.lift n ⟨_, he i⟩).comp
      b.repr.toLinearMap.toAddMonoidHom
    have hs (x : V) : (s x).v = x := by
      have key : pr.comp (Finsupp.liftAddHom fun i => ZMod.lift n ⟨_, he i⟩) =
          b.repr.symm.toLinearMap.toAddMonoidHom := by
        refine Finsupp.addHom_ext fun i c => ?_
        obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
        rw [AddMonoidHom.comp_apply, Finsupp.liftAddHom_apply_single, ZMod.lift_coe]
        change pr (zmultiplesHom (Ext μ) (e i) m) = b.repr.symm (Finsupp.single i (m : ZMod n))
        rw [zmultiplesHom_apply, map_zsmul, Module.Basis.repr_symm_single, Int.cast_smul_eq_zsmul]
        rfl
      have h1 := DFunLike.congr_fun key (b.repr x)
      change (s x).v = b.repr.symm (b.repr x) at h1
      rwa [LinearEquiv.symm_apply_apply] at h1
    refine ⟨fun x => (s x).z, fun u v => ?_⟩
    change (s (u + v)).z = _
    rw [map_add, Ext.add_z, hs, hs]

/-- The condition of page 35 is sufficient for every `n`: if `μ(eᵢ, eᵢ) ∈ 2Z` for every `i`, then
`μ` is a second difference. -/
theorem exists_of_two_dvd {n : ℕ} {ι : Type*} [Module (ZMod n) V]
    (b : Module.Basis ι (ZMod n) V) (μ : V →+ V →+ Z) (hμ : ∀ u v, μ u v = μ v u)
    (h : ∀ i, ∃ z, μ (b i) (b i) = 2 • z) : ∃ l, IsPrim μ l := by
  refine (exists_iff b μ hμ).2 fun i => ?_
  obtain ⟨z, hz⟩ := h i
  refine ⟨(n - 1) • z, ?_⟩
  rw [hz, ← mul_nsmul', ← mul_nsmul', Nat.choose_two_right,
    Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]

/-- **Page 35**, when `V` is killed by `2`: for `V` a vector space over `𝔽₂` with basis `(eᵢ)`,
`μ` comes from a quadratic form (defined up to an additive map) if and only if
`μ(eᵢ, eᵢ) ∈ 2Z` for every `i`. The page states this for a free module over any `ℤ/n`; see
`page35_fails`. -/
@[montpellier "74, 35"]
theorem page35_two {ι : Type*} [Module (ZMod 2) V] (b : Module.Basis ι (ZMod 2) V)
    (μ : V →+ V →+ Z) (hμ : ∀ u v, μ u v = μ v u) :
    (∃ l, IsPrim μ l) ↔ ∀ i, ∃ z, μ (b i) (b i) = 2 • z := by
  refine (exists_iff b μ hμ).trans (forall_congr' fun i => exists_congr fun a => ?_)
  rw [Nat.choose_self, one_nsmul]
  exact eq_comm

/-- The form `μ(x, y) = xy mod 2` on `ℤ/4`. -/
def mu4 : ZMod 4 →+ ZMod 4 →+ ZMod 2 :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (x.val * y.val : ℕ)) (by
    revert x
    decide)) (by
    intro x y
    refine AddMonoidHom.ext fun z => ?_
    revert x y z
    decide)

/-- The map `λ(x) = x(x − 1)/2 mod 2` on `ℤ/4`. -/
def la4 (x : ZMod 4) : ZMod 2 := (x.val.choose 2 : ℕ)

/-- **Page 35.** The page says that, `V` being free over `ℤ/n` with basis `(eᵢ)`, a symmetric
bilinear form comes from a quadratic form (defined up to an additive map) if and only if
`μ(eᵢ, eᵢ) ∈ 2Z`. The condition is not necessary: for `V = ℤ/4` with basis `1` and `Z = ℤ/2`, the
form `xy mod 2` is the second difference of `x(x − 1)/2 mod 2`, and `μ(1, 1) = 1 ∉ 2Z = 0`. -/
@[montpellier "74, 35"]
theorem page35_fails : (∀ u v, mu4 u v = mu4 v u) ∧ IsPrim mu4 la4 ∧
    ¬ ∃ z, mu4 (Module.Basis.singleton Unit (ZMod 4) ()) (Module.Basis.singleton Unit (ZMod 4) ()) =
      2 • z := by
  refine ⟨by decide, by unfold IsPrim; decide, ?_⟩
  rw [Module.Basis.singleton_apply]
  decide

end Grothendieck.Folder74Quadratic
