/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 10, pages 59–83, 110–112, 129–132: fibre functors, examples, gerbes

The statements of these pages, and answers to their questions, that can be settled by algebra.

## Main results

* `pointEquiv`, `ofPoint_comp_antipode` (p. 112): the points of an affine monoid scheme with
  values in `B` are the ⊗-endomorphisms of the forgetful functor extended to `B`; for a group they
  are all invertible. The page has injectivity, and « sans doute » surjectivity. Any commutative
  base ring; the representations are of any rank, where the page takes finite rank.
* `faithful_of_exact` (p. 129, question): an exact ⊗-functor of rigid abelian ⊗-categories is
  faithful.
* `exists_stable_tensor_equiv`, `stable_swap_subsingleton` (same question): in characteristic 2,
  `V ↦ Ker(g - 1) / Im(g - 1)` on the representations of `ℤ/2` commutes with ⊗ and kills the
  regular representation, so exactness and faithfulness are not automatic. The ⊗-functor is given
  here by its formula on vectors; it is packaged as a braided functor, `stableBraided`, in
  `Folder10StableFunctor.lean`.
* `exists_coboundary_of_symm`, `not_coboundary_of_not_symm` (p. 130): cocycles and symmetry.
* `exists_cocycle_iff`, `exists_parity_cocycle` (p. 131): a symmetry `σ` of the category of graded
  spaces has a fibre functor iff `σ(x, x) = 1`, and always has one graded mod 2.
* `exists_comp_comp_eq` (p. 132, a)): `End(X)` is absolutely flat when subobjects of `X` split.
* `not_finite_pi`, `not_isNoetherianRing_of_rank` (p. 132, b) and c)): counterexamples in an
  infinite product of categories of vector spaces.
* `divSubring` (p. 59), `numerical_characters_not_enough` (pp. 63–64), `sum_ne_zero_of_quarter`
  (p. 65): the ring `K` for a diagonalisable band, and the algebra behind two counterexamples.
* `diagOp_frob`, `frob_id_frob`, `diagOp_comp_frob_id` (pp. 77–78): the sign left open on the page.

## Not formalised

Gerbes, Brauer groups and their local invariants, `F`-crystals over a general perfect field, the
theorem of Dieudonné and Manin; that the operators of `diagOp` and `frob` fill the whole
endomorphism ring.

## References

* A. Grothendieck, cote 10, pp. 59–83, 110–112, 129–132
* P. Deligne, J. S. Milne, *Tannakian categories*, LNM 900 (1982)
-/

@[expose] public section

namespace Grothendieck.Folder10.FibreFunctors

open CategoryTheory MonoidalCategory Limits

section Braidings

variable {Γ A : Type*} [AddCommGroup Γ] [AddCommGroup A]

/-- An alternating biadditive map is antisymmetric. -/
lemma add_swap_eq_zero (σ : Γ →+ Γ →+ A) (h : ∀ x, σ x x = 0) (x y : Γ) :
    σ x y + σ y x = 0 := by
  have := h (x + y)
  simpa [h x, h y, add_comm] using this

/-- For an antisymmetric biadditive `σ`, the map `x ↦ σ(x, x)` is additive. -/
def diag (σ : Γ →+ Γ →+ A) (h : ∀ x y, σ x y + σ y x = 0) : Γ →+ A where
  toFun x := σ x x
  map_zero' := by simp
  map_add' x y := by
    have := h x y
    simp only [map_add, AddMonoidHom.add_apply]
    rw [show σ x x + σ y x + (σ x y + σ y y) = σ x x + σ y y + (σ x y + σ y x) by abel, this,
      add_zero]

lemma two_nsmul_diag (σ : Γ →+ Γ →+ A) (h : ∀ x y, σ x y + σ y x = 0) (x : Γ) :
    2 • diag σ h x = 0 := by rw [two_nsmul]; exact h x x

/-- Product of cyclic groups: an alternating biadditive map is `α(x, y) - α(y, x)`. -/
theorem exists_sub_swap_pi {ι : Type*} [Finite ι] [LinearOrder ι] (m : ι → ℕ)
    (σ : (∀ i, ZMod (m i)) →+ (∀ i, ZMod (m i)) →+ A) (h : ∀ x, σ x x = 0) :
    ∃ α : (∀ i, ZMod (m i)) →+ (∀ i, ZMod (m i)) →+ A, ∀ x y, σ x y = α x y - α y x := by
  classical
  cases nonempty_fintype ι
  let p (i : ι) : (∀ i, ZMod (m i)) →+ (∀ i, ZMod (m i)) :=
    (AddMonoidHom.single (fun i => ZMod (m i)) i).comp (Pi.evalAddMonoidHom _ i)
  have hp (x) : ∑ i, p i x = x := Finset.univ_sum_single x
  have hdiag (i : ι) (x y) : σ (p i x) (p i y) = 0 := by
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (x i)
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective (y i)
    have e (z : ∀ i, ZMod (m i)) (c : ℤ) (hc : (c : ZMod (m i)) = z i) :
        p i z = c • (Pi.single i 1 : ∀ i, ZMod (m i)) := by
      change (Pi.single i (z i) : ∀ i, ZMod (m i)) = _
      rw [← hc, ← Pi.single_smul, zsmul_one]
    rw [e x a ha, e y b hb, map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, h, smul_zero,
      smul_zero]
  let α : (∀ i, ZMod (m i)) →+ (∀ i, ZMod (m i)) →+ A :=
    ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), ((σ.comp (p i)).flip.comp (p j)).flip
  have hα (x y) : α x y = ∑ i, ∑ j, if i < j then σ (p i x) (p j y) else 0 := by
    simp only [α, AddMonoidHom.finsetSum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  refine ⟨α, fun x y => ?_⟩
  have hs : σ x y = ∑ i, ∑ j, σ (p i x) (p j y) := by
    conv_lhs => rw [← hp x, ← hp y]
    simp only [map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_comm
  rw [hs, hα, hα, Finset.sum_comm (f := fun i j => if i < j then σ (p i y) (p j x) else 0),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, hij.not_gt]
  · simp [hdiag]
  · simp only [hij.not_gt, hij, ite_true, ite_false, zero_sub]
    exact eq_neg_of_add_eq_zero_left (add_swap_eq_zero σ h _ _)

/-- Page 131: on a finite commutative group, an alternating biadditive map is
`α(x, y) - α(y, x)` with `α` biadditive (so a 2-cocycle). -/
theorem exists_sub_swap [Finite Γ] (σ : Γ →+ Γ →+ A) (h : ∀ x, σ x x = 0) :
    ∃ α : Γ →+ Γ →+ A, ∀ x y, σ x y = α x y - α y x := by
  classical
  obtain ⟨ι, _, p, _, n, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite Γ
  let e' : Γ ≃+ (∀ i, ZMod (p i ^ n i)) := e.trans (DirectSum.addEquivProd _)
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let s := e'.symm.toAddMonoidHom
  obtain ⟨α, hα⟩ := exists_sub_swap_pi (fun i => p i ^ n i) (((σ.comp s).flip.comp s).flip)
    (fun x => h _)
  refine ⟨((α.comp e'.toAddMonoidHom).flip.comp e'.toAddMonoidHom).flip, fun x y => ?_⟩
  simpa [s] using hα (e' x) (e' y)

/-- Page 131: a symmetry `σ` of the category of `Γ`-graded spaces (`Γ` finite commutative) comes
from a monoidal structure `α` on the forgetful functor iff `σ(x, x) = 1` for all `x`. -/
@[montpellier "10, 131"]
theorem exists_cocycle_iff [Finite Γ] (σ : Γ →+ Γ →+ A) :
    (∃ α : Γ → Γ → A, (∀ x y z, α x y + α (x + y) z = α x (y + z) + α y z) ∧
      ∀ x y, σ x y = α x y - α y x) ↔ ∀ x, σ x x = 0 := by
  refine ⟨fun ⟨α, _, h⟩ x => by rw [h, sub_self], fun h => ?_⟩
  obtain ⟨α, hα⟩ := exists_sub_swap σ h
  exact ⟨fun x y => α x y, fun x y z => by simp only [map_add, AddMonoidHom.add_apply]; abel, hα⟩

/-- Page 131, with gradings mod 2: for every symmetry `σ` there are a parity `d : Γ → ℤ/2` and a
cocycle `α` such that `σ` is the Koszul sign of `d` times `α(x, y) / α(y, x)`. So a fibre functor
to `ℤ/2`-graded spaces with the Koszul rule always exists. -/
@[montpellier "10, 131"]
theorem exists_parity_cocycle [Finite Γ] {K : Type*} [Field K]
    (σ : Γ →+ Γ →+ Additive Kˣ) (h : ∀ x y, σ x y + σ y x = 0) :
    ∃ (d : Γ →+ ZMod 2) (α : Γ →+ Γ →+ Additive Kˣ), ∀ x y,
      (σ x y).toMul = (-1) ^ (d x * d y).val * ((α x y).toMul / (α y x).toMul) := by
  classical
  by_cases h2 : (2 : K) = 0
  · obtain ⟨α, hα⟩ := exists_sub_swap σ fun x => by
      have h1 : ((σ x x).toMul : Kˣ) * (σ x x).toMul = 1 := h x x
      have h1' : ((σ x x).toMul : K) * (σ x x).toMul = 1 := by simpa using congrArg Units.val h1
      have : (((σ x x).toMul : K) - 1) ^ 2 = 0 := by
        linear_combination h1' - (((σ x x).toMul : K) - 1) * h2
      exact Units.ext (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
    exact ⟨0, α, fun x y => by simpa using congrArg Additive.toMul (hα x y)⟩
  · have hne : (-1 : Kˣ) ≠ 1 := fun e => h2 (by
      have := congrArg Units.val e
      simp only [Units.val_neg, Units.val_one] at this
      linear_combination -this)
    have hsq (x) : (σ x x).toMul = 1 ∨ (σ x x).toMul = -1 := by
      have h1 : ((σ x x).toMul : Kˣ) * (σ x x).toMul = 1 := h x x
      have h1' : ((σ x x).toMul : K) * (σ x x).toMul = 1 := by simpa using congrArg Units.val h1
      rcases mul_self_eq_one_iff.mp h1' with e | e
      · exact .inl (Units.ext e)
      · exact .inr (Units.ext (by simpa using e))
    let s : ZMod 2 →+ Additive Kˣ := ZMod.lift 2 ⟨zmultiplesHom _ (Additive.ofMul (-1)), by
      change (2 : ℤ) • Additive.ofMul (-1 : Kˣ) = 0
      rw [← ofMul_zpow]; simp⟩
    have hs1 : (s 1).toMul = -1 := by
      have : s ((1 : ℤ) : ZMod 2) = _ := ZMod.lift_coe 2 _ 1
      simpa using congrArg Additive.toMul this
    have hs (z : ZMod 2) : (s z).toMul = (-1) ^ z.val := by
      obtain rfl | rfl : z = 0 ∨ z = 1 := by revert z; decide
      · simp
      · simpa [ZMod.val_one] using hs1
    have hinj : Function.Injective s := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      fin_cases z
      · rfl
      · exact absurd (hs1.symm.trans (congrArg Additive.toMul hz)) hne
    have hr (x) : ∃ z, s z = σ x x := by
      rcases hsq x with e | e
      · exact ⟨0, by rw [map_zero]; exact (congrArg Additive.ofMul e).symm⟩
      · exact ⟨1, congrArg Additive.ofMul (hs1.trans e.symm)⟩
    choose d hd using hr
    let D : Γ →+ ZMod 2 :=
      { toFun := d
        map_zero' := hinj (by rw [hd]; simp)
        map_add' := fun x y => hinj (by
          rw [map_add, hd, hd, hd]; exact (diag σ h).map_add x y) }
    let κ : Γ →+ Γ →+ Additive Kˣ :=
      (AddMonoidHom.compr₂ (AddMonoidHom.mul (R := ZMod 2)) s).comp D |>.flip.comp D |>.flip
    have hκ (x y) : κ x y = s (d x * d y) := rfl
    obtain ⟨α, hα⟩ := exists_sub_swap (σ - κ) fun x => by
      have : d x * d x = d x := by generalize d x = z; revert z; decide
      simp [hκ, this, hd]
    refine ⟨D, α, fun x y => ?_⟩
    have := hα x y
    simp only [AddMonoidHom.sub_apply, hκ] at this
    have e := congrArg Additive.toMul (sub_eq_iff_eq_add'.mp this)
    rw [e, toMul_add, hs]; rfl

end Braidings

section Cocycles

variable {Γ A : Type*} [AddCommGroup Γ] [AddCommGroup A]

/-- A 2-cocycle that is a coboundary on a commutative group is symmetric: this is how the classes
of page 130 are seen to be nonzero, over any extension of the base field. -/
theorem not_coboundary_of_not_symm (α : Γ → Γ → A) {x y : Γ} (h : α x y ≠ α y x) :
    ¬ ∃ f : Γ → A, ∀ a b, α a b = f a + f b - f (a + b) := by
  rintro ⟨f, hf⟩
  exact h (by rw [hf, hf, add_comm x y, add_comm (f x)])

/-- The set `A × Γ`, to be given the group law of the extension defined by a cocycle. -/
@[ext] structure Extension (α : Γ → Γ → A) where
  /-- the component in `A` -/
  fst : A
  /-- the component in `Γ` -/
  snd : Γ

/-- The commutative extension of `Γ` by `A` defined by a symmetric 2-cocycle. -/
@[reducible] def extensionGroup (α : Γ → Γ → A)
    (hc : ∀ x y z, α x y + α (x + y) z = α x (y + z) + α y z) (hs : ∀ x y, α x y = α y x) :
    AddCommGroup (Extension α) :=
  have h0 (x : Γ) : α 0 x = α 0 0 := by
    have := hc 0 0 x
    simp only [zero_add] at this
    exact (add_right_cancel (this.trans (add_comm _ _))).symm
  let i : Add (Extension α) := ⟨fun p q => ⟨p.fst + q.fst + α p.snd q.snd, p.snd + q.snd⟩⟩
  let z : Zero (Extension α) := ⟨⟨-α 0 0, 0⟩⟩
  let n : Neg (Extension α) := ⟨fun p => ⟨-p.fst - α p.snd (-p.snd) - α 0 0, -p.snd⟩⟩
  let G : AddGroup (Extension α) := AddGroup.ofLeftAxioms
    (fun p q s => Extension.ext
      (by
        change p.fst + q.fst + α p.snd q.snd + s.fst + α (p.snd + q.snd) s.snd =
          p.fst + (q.fst + s.fst + α q.snd s.snd) + α p.snd (q.snd + s.snd)
        rw [show p.fst + q.fst + α p.snd q.snd + s.fst + α (p.snd + q.snd) s.snd =
          p.fst + q.fst + s.fst + (α p.snd q.snd + α (p.snd + q.snd) s.snd) by abel, hc]
        abel)
      (add_assoc _ _ _))
    (fun p => Extension.ext
      (by change -α 0 0 + p.fst + α 0 p.snd = p.fst; rw [h0 p.snd]; abel) (zero_add _))
    (fun p => Extension.ext
      (by
        change -p.fst - α p.snd (-p.snd) - α 0 0 + p.fst + α (-p.snd) p.snd = -α 0 0
        rw [hs (-p.snd)]; abel)
      (neg_add_cancel _))
  { G with
    add_comm := fun p q => Extension.ext
      (by
        change p.fst + q.fst + α p.snd q.snd = q.fst + p.fst + α q.snd p.snd
        rw [add_comm p.fst, hs])
      (add_comm _ _) }

/-- Page 130: over an algebraically closed field the fibre functors compatible with the evident
symmetry are all isomorphic: a symmetric 2-cocycle of a commutative group with values in a
divisible group is a coboundary. -/
@[montpellier "10, 130"]
theorem exists_coboundary_of_symm [DivisibleBy A ℤ] (α : Γ → Γ → A)
    (hc : ∀ x y z, α x y + α (x + y) z = α x (y + z) + α y z) (hs : ∀ x y, α x y = α y x) :
    ∃ f : Γ → A, ∀ x y, α x y = f x + f y - f (x + y) := by
  have h0 (x : Γ) : α 0 x = α 0 0 := by
    have := hc 0 0 x
    simp only [zero_add] at this
    exact (add_right_cancel (this.trans (add_comm _ _))).symm
  let _ : AddCommGroup (Extension α) := extensionGroup α hc hs
  have hadd (a b : A) (x y : Γ) : (⟨a, x⟩ : Extension α) + ⟨b, y⟩ = ⟨a + b + α x y, x + y⟩ := rfl
  let ι : A →+ Extension α := AddMonoidHom.mk' (fun a => ⟨a - α 0 0, 0⟩) fun a b => by
    rw [hadd]
    exact Extension.ext (by change a + b - α 0 0 = a - α 0 0 + (b - α 0 0) + α 0 0; abel)
      (zero_add 0).symm
  have hι : Function.Injective ι := fun a b h => sub_left_injective (congrArg Extension.fst h)
  obtain ⟨r, hr⟩ := (Module.Baer.of_isDivisibleBy A).extension_property_addMonoidHom ι hι
    (AddMonoidHom.id A)
  have hr' (a : A) : r ⟨a - α 0 0, 0⟩ = a := DFunLike.congr_fun hr a
  have key (a : A) (x : Γ) : r ⟨a, x⟩ = a + r ⟨0, x⟩ := by
    have := r.map_add ⟨a - α 0 0, 0⟩ ⟨0, x⟩
    rw [hr', hadd, h0 x, zero_add, add_zero, sub_add_cancel] at this
    exact this
  refine ⟨fun x => r ⟨0, x⟩, fun x y => ?_⟩
  have h1 := r.map_add ⟨0, x⟩ ⟨0, y⟩
  rw [hadd, zero_add, zero_add, key] at h1
  exact eq_sub_of_add_eq h1

end Cocycles

section Stable

open TensorProduct

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- `Ker(g - 1) / Im(g - 1)`, for an involution `g` in characteristic 2: what is left of a
representation of `ℤ/2` when its free factors are forgotten. -/
abbrev Stable (g : Module.End k V) : Type _ :=
  LinearMap.ker (g - 1) ⧸ (LinearMap.range (g - 1)).submoduleOf (LinearMap.ker (g - 1))

/-- The class of an invariant vector. -/
def cls (g : Module.End k V) (v : V) (hv : g v = v) : Stable g :=
  Submodule.Quotient.mk ⟨v, by simp [hv]⟩

lemma cls_eq_iff (g : Module.End k V) {v w : V} (hv : g v = v) (hw : g w = w) :
    cls g v hv = cls g w hw ↔ ∃ y, g y - y = v - w := by
  rw [cls, cls, Submodule.Quotient.eq]
  rfl

lemma exists_cls (g : Module.End k V) (x : Stable g) : ∃ v hv, cls g v hv = x := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨v, sub_eq_zero.mp hv, rfl⟩

/-- An involution in characteristic 2 splits: `i` lifts classes, `p` reads the class of an
invariant, and `1 - i p` is a trace `s + g s g`. -/
lemma exists_splitting (h2 : (2 : k) = 0) (g : Module.End k V) (hg : g * g = 1) :
    ∃ (i : Stable g →ₗ[k] V) (p : V →ₗ[k] Stable g) (s : Module.End k V),
      (∀ x, g (i x) = i x) ∧ (∀ x, p (i x) = x) ∧ (∀ v, p (g v) = p v) ∧
      (∀ v (hv : g v = v), p v = cls g v hv) ∧ ∀ v, v - i (p v) = s v + g (s (g v)) := by
  have two (v : V) : v + v = 0 := by rw [← two_smul k, h2, zero_smul]
  have hgg (v) : g (g v) = v := DFunLike.congr_fun hg v
  let d := g - 1
  have hd (v) : d v = g v - v := rfl
  have hdd (v) : d (d v) = 0 := by
    rw [hd, hd, map_sub, hgg, show v - g v - (g v - v) = (v + v) - (g v + g v) by abel, two, two,
      sub_zero]
  obtain ⟨t, ht⟩ := d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr d.surjective_rangeRestrict)
  have ht' (b : LinearMap.range d) : d (t b) = b := congrArg Subtype.val (DFunLike.congr_fun ht b)
  let N := (LinearMap.range d).submoduleOf (LinearMap.ker d)
  obtain ⟨j, hj⟩ := N.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr N.mkQ_surjective)
  have hj' (x) : N.mkQ (j x) = x := DFunLike.congr_fun hj x
  let q : V →ₗ[k] LinearMap.ker d :=
    (LinearMap.id - t ∘ₗ d.rangeRestrict - d).codRestrict _ fun v => by
      change d (v - t (d.rangeRestrict v) - d v) = 0
      rw [map_sub, map_sub, ht', hdd, sub_zero]
      exact sub_self _
  have hq (v) : (q v : V) = v - t (d.rangeRestrict v) - d v := rfl
  have hqk (v) (hv : g v = v) : (q v : V) = v := by
    have h0 : d.rangeRestrict v = 0 := Subtype.ext (by change g v - v = 0; rw [hv, sub_self])
    rw [hq, h0, hd, hv]; simp
  let i : Stable g →ₗ[k] V := (LinearMap.ker d).subtype ∘ₗ j
  let p : V →ₗ[k] Stable g := N.mkQ ∘ₗ q
  have hgi (x) : g (i x) = i x := sub_eq_zero.mp (j x).property
  have hpc (v) (hv : g v = v) : p v = cls g v hv :=
    congrArg N.mkQ (Subtype.ext (hqk v hv))
  have hpi (x) : p (i x) = x := by
    have : q (i x) = j x := Subtype.ext (hqk _ (hgi x))
    change N.mkQ (q (i x)) = x
    rw [this, hj']
  have hgd (v) : d (g v) = d v := by
    have := hdd v
    rw [hd (d v), sub_eq_zero] at this
    rw [← this, hd, hd, map_sub]
  have hqg (v) : (q (g v) : V) = q v + d v := by
    have : d.rangeRestrict (g v) = d.rangeRestrict v := Subtype.ext (hgd v)
    rw [hq, hq, this, hgd, hd]; abel
  have hpg (v) : p (g v) = p v := by
    refine (Submodule.Quotient.eq _).mpr ?_
    exact ⟨v, by change d v = (q (g v) : V) - q v; rw [hqg]; abel⟩
  have hβ (v) : (q v : V) - i (p v) ∈ LinearMap.range d := by
    have : N.mkQ (q v - j (p v)) = 0 := by rw [map_sub, hj']; exact sub_self _
    exact (Submodule.Quotient.mk_eq_zero N).mp this
  let β : V →ₗ[k] LinearMap.range d :=
    ((LinearMap.ker d).subtype ∘ₗ q - i ∘ₗ p).codRestrict _ hβ
  have hβ' (v) : (β v : V) = q v - i (p v) := rfl
  refine ⟨i, p, t ∘ₗ β, hgi, hpi, hpg, hpc, fun v => ?_⟩
  have hβg : β (g v) = β v + d.rangeRestrict v := Subtype.ext (by
    change (β (g v) : V) = β v + d v
    rw [hβ', hβ', hqg, hpg]; abel)
  have hgt (b : LinearMap.range d) : g (t b) = t b + b := by
    rw [← sub_eq_iff_eq_add', ← hd, ht']
  change v - i (p v) = t (β v) + g (t (β (g v)))
  rw [hβg, hgt, map_add, Submodule.coe_add, hβ', hq]
  change _ = t (β v) + (t (β v) + t (d.rangeRestrict v) +
    (v - t (d.rangeRestrict v) - d v - i (p v) + d v))
  rw [show t (β v) + (t (β v) + t (d.rangeRestrict v) +
    (v - t (d.rangeRestrict v) - d v - i (p v) + d v)) = (t (β v) + t (β v)) + (v - i (p v)) by
      abel, two, zero_add]

/-- Page 129, question at the foot, answered in the negative: in characteristic 2, `V ↦
Ker(g - 1) / Im(g - 1)` on representations of `ℤ/2` commutes with ⊗, by `[v] ⊗ [w] ↦ [v ⊗ w]`
(so it respects associativity, unit and symmetry, which are read on vectors). -/
@[montpellier "10, 129"]
theorem exists_stable_tensor_equiv (h2 : (2 : k) = 0) (g : Module.End k V) (hg : g * g = 1)
    (g' : Module.End k W) (hg' : g' * g' = 1) :
    ∃ e : (Stable g ⊗[k] Stable g') ≃ₗ[k] Stable (TensorProduct.map g g'),
      ∀ v (hv : g v = v) w (hw : g' w = w),
        e (cls g v hv ⊗ₜ cls g' w hw) = cls _ (v ⊗ₜ w) (by rw [map_tmul, hv, hw]) := by
  obtain ⟨i, p, s, hgi, hpi, hpg, hpc, hs⟩ := exists_splitting h2 g hg
  obtain ⟨i', p', s', hgi', hpi', hpg', hpc', hs'⟩ := exists_splitting h2 g' hg'
  have two (x : V ⊗[k] W) : x + x = 0 := by rw [← two_smul k, h2, zero_smul]
  let G := TensorProduct.map g g'
  have hgg (v) : g (g v) = v := DFunLike.congr_fun hg v
  let I := TensorProduct.map i i'
  let P := TensorProduct.map p p'
  let T : Module.End k (V ⊗[k] W) := TensorProduct.map s LinearMap.id +
    TensorProduct.map (i ∘ₗ p) s'
  have hGI (x) : G (I x) = I x := by
    change (TensorProduct.map g g' ∘ₗ TensorProduct.map i i') x = _
    rw [← TensorProduct.map_comp]
    congr 2 <;> ext x <;> simp [hgi, hgi']
  have hPI (x) : P (I x) = x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [P, I, hpi, hpi']
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hPG (x) : P (G x) = P x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [P, G, hpg, hpg']
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  have hT (x) : x - I (P x) = T x + G (T (G x)) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have e1 : a ⊗ₜ[k] b - i (p a) ⊗ₜ i' (p' b) =
          (a - i (p a)) ⊗ₜ b + i (p a) ⊗ₜ (b - i' (p' b)) := by
        rw [sub_tmul, tmul_sub]; abel
      have hgg' : g' (g' b) = b := DFunLike.congr_fun hg' b
      simp only [P, I, G, T, map_tmul, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.comp_apply, map_add, hpg, hgi, hgg']
      rw [e1, hs, hs', add_tmul, tmul_add]; abel
    | add a b ha hb =>
      simp only [map_add]
      rw [show a + b - (I (P a) + I (P b)) = (a - I (P a)) + (b - I (P b)) by abel, ha, hb]; abel
  have hinv (x) (hx : G x = x) : ∃ y, G y - y = x - I (P x) := by
    refine ⟨T x, ?_⟩
    rw [hT, hx, sub_eq_iff_eq_add, show T x + G (T x) + T x = (T x + T x) + G (T x) by abel, two,
      zero_add]
  let E : (Stable g ⊗[k] Stable g') →ₗ[k] Stable G :=
    Submodule.mkQ _ ∘ₗ I.codRestrict (LinearMap.ker (G - 1)) fun x => sub_eq_zero.mpr (hGI x)
  have hE (x) : E x = cls G (I x) (hGI x) := rfl
  have hbij : Function.Bijective E := by
    refine ⟨(injective_iff_map_eq_zero E).mpr fun x hx => ?_, fun z => ?_⟩
    · have h0 : cls G (I x) (hGI x) = cls G 0 (map_zero _) := hx
      obtain ⟨y, hy⟩ := (cls_eq_iff G _ _).mp h0
      rw [← hPI x, ← sub_zero (I x), ← hy, map_sub, hPG, sub_self]
    · obtain ⟨v, hv, rfl⟩ := exists_cls G z
      refine ⟨P v, ?_⟩
      obtain ⟨y, hy⟩ := hinv v hv
      exact ((cls_eq_iff G hv (hGI _)).mpr ⟨y, hy⟩).symm
  refine ⟨LinearEquiv.ofBijective E hbij, fun v hv w hw => ?_⟩
  have hvw : G (v ⊗ₜ w) = v ⊗ₜ w := by rw [map_tmul, hv, hw]
  obtain ⟨y, hy⟩ := hinv _ hvw
  have hP : P (v ⊗ₜ w) = cls g v hv ⊗ₜ cls g' w hw := by rw [map_tmul, hpc v hv, hpc' w hw]
  rw [hP] at hy
  exact ((cls_eq_iff G hvw (hGI _)).mpr ⟨y, hy⟩).symm

/-- The swap of `k²`, the regular representation of `ℤ/2`. -/
def swap (k : Type*) [Field k] : Module.End k (k × k) :=
  (LinearMap.snd k k k).prod (LinearMap.fst k k k)

/-- The same functor kills the regular representation (`g` the swap of `k²`), whose invariants are
not zero: it is neither faithful nor exact. -/
theorem stable_swap_subsingleton (h2 : (2 : k) = 0) :
    Subsingleton (Stable (swap k)) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨⟨a, b⟩, hv, rfl⟩ := exists_cls _ x
  obtain ⟨⟨c, d⟩, hw, rfl⟩ := exists_cls _ y
  have hb : b = a := congrArg Prod.fst hv
  have hd : d = c := congrArg Prod.fst hw
  subst hb hd
  refine (cls_eq_iff _ hv hw).mpr ⟨(0, b - d), Prod.ext ?_ ?_⟩
  · change b - d - 0 = b - d
    rw [sub_zero]
  · change 0 - (b - d) = b - d
    linear_combination -(b - d) * h2

end Stable

section Tannaka

open TensorProduct

universe u

variable (k A B : Type u) [CommRing k] [CommRing A] [Bialgebra k A] [CommRing B] [Algebra k B]

variable {k A B} in
/-- `(v ⊗ a) ⊗ (w ⊗ b) ↦ (v ⊗ w) ⊗ ab`. -/
noncomputable def mulT (R : Type u) [CommRing R] [Algebra k R] (V W : Type u) [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] :
    (V ⊗[k] R) ⊗[k] (W ⊗[k] R) →ₗ[k] (V ⊗[k] W) ⊗[k] R :=
  (LinearMap.mul' k R).lTensor (V ⊗[k] W) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k V R W R).toLinearMap

variable {k} in
@[simp] lemma mulT_tmul (R : Type u) [CommRing R] [Algebra k R] {V W : Type u} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (v : V) (a : R) (w : W) (b : R) :
    mulT (k := k) R V W ((v ⊗ₜ a) ⊗ₜ (w ⊗ₜ b)) = (v ⊗ₜ w) ⊗ₜ (a * b) := by
  simp [mulT]

/-- A representation of the affine monoid scheme of the bialgebra `A`: a coaction on `V`. -/
structure Coaction (V : Type u) [AddCommGroup V] [Module k V] where
  /-- the coaction -/
  ρ : V →ₗ[k] V ⊗[k] A
  coassoc : ∀ v, TensorProduct.assoc k V A A (ρ.rTensor A (ρ v)) =
    (Coalgebra.comul (R := k) (A := A)).lTensor V (ρ v)
  counit : ∀ v, (Coalgebra.counit (R := k) (A := A)).lTensor V (ρ v) = v ⊗ₜ 1

/-- The regular representation. -/
noncomputable def Coaction.regular : Coaction k A A where
  ρ := Coalgebra.comul
  coassoc := fun a => Coalgebra.coassoc_apply a
  counit := fun a => Coalgebra.lTensor_counit_comul a

/-- The trivial representation on `k`. -/
noncomputable def Coaction.unit : Coaction k A k where
  ρ := (TensorProduct.mk k k A).flip 1
  coassoc := fun v => by simp [Algebra.TensorProduct.one_def]
  counit := fun v => by simp

/-- `V ⊗ A` with the coaction of `A` alone. -/
noncomputable def Coaction.cofree (V : Type u) [AddCommGroup V] [Module k V] : Coaction k A (V
    ⊗[k] A) where
  ρ := (TensorProduct.assoc k V A A).symm.toLinearMap ∘ₗ
    (Coalgebra.comul (R := k) (A := A)).lTensor V
  coassoc := fun x => by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v a =>
      let Φ : A ⊗[k] (A ⊗[k] A) →ₗ[k] (V ⊗[k] A) ⊗[k] (A ⊗[k] A) :=
        (TensorProduct.assoc k V A (A ⊗[k] A)).symm.toLinearMap ∘ₗ TensorProduct.mk k V _ v
      have h1 (s : A ⊗[k] A) : TensorProduct.assoc k (V ⊗[k] A) A A
          (((TensorProduct.assoc k V A A).symm.toLinearMap ∘ₗ
            (Coalgebra.comul (R := k) (A := A)).lTensor V).rTensor A
              ((TensorProduct.assoc k V A A).symm (v ⊗ₜ s))) =
          Φ (TensorProduct.assoc k A A A ((Coalgebra.comul (R := k) (A := A)).rTensor A s)) := by
        induction s using TensorProduct.inductionOn with
        | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
        | tmul b c =>
          simp only [assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
            LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap]
          generalize Coalgebra.comul (R := k) b = t
          induction t using TensorProduct.inductionOn with
          | add s t hs ht => simp only [tmul_add, add_tmul, map_add, hs, ht]
          | tmul d e => simp [Φ]
      have h2 (s : A ⊗[k] A) : (Coalgebra.comul (R := k) (A := A)).lTensor (V ⊗[k] A)
          ((TensorProduct.assoc k V A A).symm (v ⊗ₜ s)) =
          Φ ((Coalgebra.comul (R := k) (A := A)).lTensor A s) := by
        induction s using TensorProduct.inductionOn with
        | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
        | tmul b c => simp [Φ]
      rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, h1, h2,
        Coalgebra.coassoc_apply]
  counit := fun x => by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
    | tmul v a =>
      have h (s : A ⊗[k] A) : (Coalgebra.counit (R := k) (A := A)).lTensor (V ⊗[k] A)
          ((TensorProduct.assoc k V A A).symm (v ⊗ₜ s)) = (TensorProduct.assoc k V A k).symm
            (v ⊗ₜ ((Coalgebra.counit (R := k) (A := A)).lTensor A s)) := by
        induction s using TensorProduct.inductionOn with
        | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
        | tmul b c => simp
      rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, h,
        Coalgebra.lTensor_counit_comul, assoc_symm_tmul]

variable {k A} in
/-- The tensor product of two representations. -/
noncomputable def Coaction.tensor {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W]
    (c : Coaction k A V) (d : Coaction k A W) : Coaction k A (V ⊗[k] W) where
  ρ := mulT A V W ∘ₗ TensorProduct.map c.ρ d.ρ
  coassoc := fun x => by
    let R := mulT (k := k) A V W ∘ₗ TensorProduct.map c.ρ d.ρ
    let M : (V ⊗[k] (A ⊗[k] A)) ⊗[k] (W ⊗[k] (A ⊗[k] A)) →ₗ[k] (V ⊗[k] W) ⊗[k] (A ⊗[k] A) :=
      (LinearMap.mul' k (A ⊗[k] A)).lTensor (V ⊗[k] W) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k V (A ⊗[k] A) W (A ⊗[k] A)).toLinearMap
    have hM (v : V) (s : A ⊗[k] A) (w : W) (t : A ⊗[k] A) :
        M ((v ⊗ₜ s) ⊗ₜ (w ⊗ₜ t)) = (v ⊗ₜ w) ⊗ₜ (s * t) := by simp [M]
    have h1 (x : V ⊗[k] A) (y : W ⊗[k] A) : (Coalgebra.comul (R := k) (A := A)).lTensor (V ⊗[k] W)
        (mulT A V W (x ⊗ₜ y)) = M ((Coalgebra.comul (R := k) (A := A)).lTensor V x ⊗ₜ
          (Coalgebra.comul (R := k) (A := A)).lTensor W y) := by
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
      | tmul v a =>
        induction y using TensorProduct.inductionOn with
        | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
        | tmul w b => simp [hM, Bialgebra.comul_mul]
    have h0 (p : V ⊗[k] A) (q : W ⊗[k] A) (a b : A) :
        TensorProduct.assoc k (V ⊗[k] W) A A (mulT A V W (p ⊗ₜ q) ⊗ₜ (a * b)) =
        M (TensorProduct.assoc k V A A (p ⊗ₜ a) ⊗ₜ TensorProduct.assoc k W A A (q ⊗ₜ b)) := by
      induction p using TensorProduct.inductionOn with
      | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
      | tmul v a =>
        induction q using TensorProduct.inductionOn with
        | add y y' hy hy' => simp only [tmul_add, add_tmul, map_add, hy, hy']
        | tmul w b => simp [hM]
    have h2 (x : V ⊗[k] A) (y : W ⊗[k] A) : TensorProduct.assoc k (V ⊗[k] W) A A
        (R.rTensor A (mulT A V W (x ⊗ₜ y))) =
        M (TensorProduct.assoc k V A A (c.ρ.rTensor A x) ⊗ₜ
          TensorProduct.assoc k W A A (d.ρ.rTensor A y)) := by
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
      | tmul v a =>
        induction y using TensorProduct.inductionOn with
        | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
        | tmul w b =>
          rw [mulT_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
            ← h0]
          rfl
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v w =>
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, h1]
      exact (h2 _ _).trans (by rw [c.coassoc, d.coassoc])
  counit := fun x => by
    let M : (V ⊗[k] k) ⊗[k] (W ⊗[k] k) →ₗ[k] (V ⊗[k] W) ⊗[k] k := mulT k V W
    have h (x : V ⊗[k] A) (y : W ⊗[k] A) : (Coalgebra.counit (R := k) (A := A)).lTensor (V ⊗[k] W)
        (mulT A V W (x ⊗ₜ y)) = M ((Coalgebra.counit (R := k) (A := A)).lTensor V x ⊗ₜ
          (Coalgebra.counit (R := k) (A := A)).lTensor W y) := by
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
      | tmul v a =>
        induction y using TensorProduct.inductionOn with
        | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
        | tmul w b => simp [M]
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
    | tmul v w =>
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, h, c.counit, d.counit, mulT_tmul, one_mul]

variable {k A} in
/-- A homomorphism of representations. -/
def Coaction.IsHom {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (c : Coaction k A V) (d : Coaction k A W) (f : V →ₗ[k] W) : Prop :=
  ∀ v, d.ρ (f v) = f.rTensor A (c.ρ v)

/-- A ⊗-endomorphism of `φ ⊗ B`, `φ` the forgetful functor of the representations: a `B`-linear
endomorphism of `V ⊗ B` is given by its restriction `V → V ⊗ B`. -/
@[ext] structure TensorEnd where
  /-- the components -/
  app : ∀ (V : Type u) [AddCommGroup V] [Module k V], Coaction k A V → V →ₗ[k] V ⊗[k] B
  naturality : ∀ {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (c : Coaction k A V) (d : Coaction k A W) (f : V →ₗ[k] W), c.IsHom d f →
      ∀ v, app W d (f v) = f.rTensor B (app V c v)
  tensor : ∀ {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (c : Coaction k A V) (d : Coaction k A W) (v : V) (w : W),
      app (V ⊗[k] W) (c.tensor d) (v ⊗ₜ w) = mulT B V W (app V c v ⊗ₜ app W d w)
  unit : app k (Coaction.unit k A) 1 = 1 ⊗ₜ 1

variable {k A B}

/-- The endomorphism given by a point `u : A → B`. -/
noncomputable def ofPoint (u : A →ₐ[k] B) : TensorEnd k A B where
  app V _ _ c := u.toLinearMap.lTensor V ∘ₗ c.ρ
  naturality c d f hf v := by
    rw [LinearMap.comp_apply, hf, LinearMap.comp_apply, ← LinearMap.comp_apply,
      LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  tensor {V W} _ _ _ _ c d v w := by
    have h (x : V ⊗[k] A) (y : W ⊗[k] A) : u.toLinearMap.lTensor (V ⊗[k] W)
        (mulT A V W (x ⊗ₜ y)) = mulT B V W (u.toLinearMap.lTensor V x ⊗ₜ
          u.toLinearMap.lTensor W y) := by
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
      | tmul v a =>
        induction y using TensorProduct.inductionOn with
        | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
        | tmul w b => simp
    exact h _ _
  unit := by simp [Coaction.unit]

/-- `x ⊗ b ↦ ε(x) b`. -/
noncomputable def evalCounit : A ⊗[k] B →ₗ[k] B :=
  (TensorProduct.lid k B).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := A)).rTensor B

lemma evalCounit_tmul (a : A) (b : B) :
    evalCounit (k := k) (a ⊗ₜ[k] b) = Coalgebra.counit (R := k) a • b := by simp [evalCounit]

lemma isHom_mul : ((Coaction.regular k A).tensor (Coaction.regular k A)).IsHom
    (Coaction.regular k A) (LinearMap.mul' k A) := by
  have h (x y : A ⊗[k] A) : (LinearMap.mul' k A).rTensor A (mulT A A A (x ⊗ₜ y)) = x * y := by
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx', add_mul]
    | tmul v a =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy', mul_add]
      | tmul w b => simp
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    refine Eq.trans ?_ (h (Coalgebra.comul a) (Coalgebra.comul b)).symm
    exact Bialgebra.comul_mul a b

lemma isHom_one : (Coaction.unit k A).IsHom (Coaction.regular k A) (Algebra.linearMap k A) := by
  intro x
  change Coalgebra.comul (algebraMap k A x) = (Algebra.linearMap k A).rTensor A (x ⊗ₜ 1)
  rw [Bialgebra.comul_algebraMap, LinearMap.rTensor_tmul, Algebra.TensorProduct.algebraMap_apply]
  rfl

lemma isHom_coaction {V : Type u} [AddCommGroup V] [Module k V] (c : Coaction k A V) :
    c.IsHom (Coaction.cofree k A V) c.ρ := fun v =>
  (LinearEquiv.symm_apply_eq _).mpr (c.coassoc v).symm

lemma isHom_mk {V : Type u} [AddCommGroup V] [Module k V] (v : V) :
    (Coaction.regular k A).IsHom (Coaction.cofree k A V) (TensorProduct.mk k V A v) := by
  intro a
  change (TensorProduct.assoc k V A A).symm (v ⊗ₜ Coalgebra.comul a) =
    (TensorProduct.mk k V A v).rTensor A (Coalgebra.comul a)
  generalize Coalgebra.comul (R := k) a = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
  | tmul b c => simp

/-- The point of a ⊗-endomorphism: its value on the regular representation, at the unit. -/
noncomputable def TensorEnd.point (η : TensorEnd k A B) : A →ₐ[k] B :=
  AlgHom.ofLinearMap (evalCounit ∘ₗ η.app A (Coaction.regular k A))
    (by
      have h := η.naturality _ _ _ isHom_one 1
      rw [η.unit, Algebra.linearMap_apply, map_one, LinearMap.rTensor_tmul] at h
      rw [LinearMap.comp_apply, h, evalCounit_tmul]
      simp)
    (fun a b => by
      have h := η.naturality _ _ _ isHom_mul (a ⊗ₜ b)
      rw [η.tensor, LinearMap.mul'_apply] at h
      rw [LinearMap.comp_apply, h, LinearMap.comp_apply, LinearMap.comp_apply]
      generalize η.app A (Coaction.regular k A) a = x
      generalize η.app A (Coaction.regular k A) b = y
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx', add_mul]
      | tmul v a =>
        induction y using TensorProduct.inductionOn with
        | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy', mul_add]
        | tmul w b =>
          rw [mulT_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply, evalCounit_tmul,
            evalCounit_tmul, evalCounit_tmul, Bialgebra.counit_mul, smul_mul_smul_comm])

/-- A ⊗-endomorphism is given by its point. -/
theorem TensorEnd.app_eq (η : TensorEnd k A B) {V : Type u} [AddCommGroup V] [Module k V]
    (c : Coaction k A V) (v : V) : η.app V c v = η.point.toLinearMap.lTensor V (c.ρ v) := by
  let e : V ⊗[k] A →ₗ[k] V :=
    (TensorProduct.rid k V).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := A)).lTensor V
  have he : e ∘ₗ c.ρ = LinearMap.id := by
    ext v
    change TensorProduct.rid k V ((Coalgebra.counit (R := k) (A := A)).lTensor V (c.ρ v)) = v
    rw [c.counit]; simp
  have h1 (x : V ⊗[k] A) : e.rTensor B (η.app _ (Coaction.cofree k A V) x) =
      η.point.toLinearMap.lTensor V x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w a =>
      have h := η.naturality _ _ _ (isHom_mk (k := k) (A := A) w) a
      rw [TensorProduct.mk_apply] at h
      rw [h, LinearMap.lTensor_tmul]
      change _ = w ⊗ₜ evalCounit (η.app A (Coaction.regular k A) a)
      generalize η.app A (Coaction.regular k A) a = y
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
      | tmul b c => simp [e, evalCounit_tmul, smul_tmul]
  rw [← h1, η.naturality _ _ _ (isHom_coaction c), ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp, he, LinearMap.rTensor_id, LinearMap.id_apply]

/-- Page 112: the points of an affine monoid scheme with values in `B` are the ⊗-endomorphisms of
the forgetful functor of its representations, extended to `B`; over any commutative ring `k`. -/
@[montpellier "10, 112"]
noncomputable def pointEquiv : (A →ₐ[k] B) ≃ TensorEnd k A B where
  toFun := ofPoint
  invFun := TensorEnd.point
  left_inv u := by
    ext a
    change evalCounit (u.toLinearMap.lTensor A (Coalgebra.comul a)) = u a
    have h (t : A ⊗[k] A) : evalCounit (k := k) (u.toLinearMap.lTensor A t) =
        u (TensorProduct.lid k A ((Coalgebra.counit (R := k) (A := A)).rTensor A t)) := by
      induction t using TensorProduct.inductionOn with
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul b c => simp [evalCounit_tmul]
    rw [h, Coalgebra.rTensor_counit_comul]; simp
  right_inv η := by
    ext V _ _ c v
    exact (η.app_eq c v).symm

/-- Page 112: when `A` is a Hopf algebra (`G` a group), every ⊗-endomorphism is invertible: the
point `u ∘ S` gives the inverse of the point `u`, for the composition of `B`-linear maps. -/
@[montpellier "10, 112"]
theorem ofPoint_comp_antipode {H : Type u} [CommRing H] [HopfAlgebra k H] (u : H →ₐ[k] B)
    {V : Type u} [AddCommGroup V] [Module k V] (c : Coaction k H V) (v : V) :
    (LinearMap.mul' k B).lTensor V (TensorProduct.assoc k V B B
      (((u.toLinearMap ∘ₗ HopfAlgebra.antipode k).lTensor V ∘ₗ c.ρ).rTensor B
        ((ofPoint u).app V c v))) = v ⊗ₜ 1 ∧
    (LinearMap.mul' k B).lTensor V (TensorProduct.assoc k V B B
      (((ofPoint u).app V c).rTensor B
        (((u.toLinearMap ∘ₗ HopfAlgebra.antipode k).lTensor V ∘ₗ c.ρ) v))) = v ⊗ₜ 1 := by
  have key (f g : H →ₗ[k] B) : (LinearMap.mul' k B).lTensor V (TensorProduct.assoc k V B B
      ((f.lTensor V ∘ₗ c.ρ).rTensor B (g.lTensor V (c.ρ v)))) =
      (LinearMap.mul' k B ∘ₗ TensorProduct.map f g ∘ₗ Coalgebra.comul).lTensor V (c.ρ v) := by
    have h1 (x : V ⊗[k] H) : (LinearMap.mul' k B).lTensor V (TensorProduct.assoc k V B B
        ((f.lTensor V ∘ₗ c.ρ).rTensor B (g.lTensor V x))) =
        (LinearMap.mul' k B ∘ₗ TensorProduct.map f g).lTensor V
          (TensorProduct.assoc k V H H (c.ρ.rTensor H x)) := by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul w a =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
        generalize c.ρ w = y
        induction y using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
        | tmul w b => simp
    rw [h1, c.coassoc, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rfl
  have fin (f : H →ₗ[k] B) (hf : f = Algebra.linearMap k B ∘ₗ Coalgebra.counit) :
      f.lTensor V (c.ρ v) = v ⊗ₜ 1 := by
    rw [hf, LinearMap.lTensor_comp, LinearMap.comp_apply, c.counit]; simp
  constructor
  · refine (key _ _).trans (fin _ ?_)
    ext a
    have h (t : H ⊗[k] H) : LinearMap.mul' k B (TensorProduct.map
        (u.toLinearMap ∘ₗ HopfAlgebra.antipode k) u.toLinearMap t) =
        u (LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H t)) := by
      induction t using TensorProduct.inductionOn with
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul b c => simp
    simp only [LinearMap.comp_apply, h, HopfAlgebra.mul_antipode_rTensor_comul_apply]
    simp
  · refine (key _ _).trans (fin _ ?_)
    ext a
    have h (t : H ⊗[k] H) : LinearMap.mul' k B (TensorProduct.map u.toLinearMap
        (u.toLinearMap ∘ₗ HopfAlgebra.antipode k) t) =
        u (LinearMap.mul' k H ((HopfAlgebra.antipode k).lTensor H t)) := by
      induction t using TensorProduct.inductionOn with
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul b c => simp
    simp only [LinearMap.comp_apply, h, HopfAlgebra.mul_antipode_lTensor_comul_apply]
    simp

end Tannaka

section Rigid

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A nonzero object with a right dual has a nonzero evaluation. -/
lemma evaluation_ne_zero [Preadditive C] [MonoidalPreadditive C] (X : C) [HasRightDual X]
    (hX : ¬ IsZero X) : ε_ X (Xᘁ) ≠ 0 := by
  intro h
  apply hX
  rw [IsZero.iff_id_eq_zero]
  have e := ExactPairing.evaluation_coevaluation X (Xᘁ)
  rw [h] at e
  simp only [MonoidalPreadditive.whiskerLeft_zero, comp_zero] at e
  rw [← cancel_epi (λ_ X).hom, ← cancel_mono (ρ_ X).inv]
  simpa using e.symm

/-- Page 129, question at the foot: between rigid abelian ⊗-categories, an exact ⊗-functor is
faithful as soon as the unit of the source is simple and that of the target is not zero. -/
@[montpellier "10, 129"]
theorem faithful_of_exact [Abelian C] [MonoidalPreadditive C] [RightRigidCategory C]
    [Simple (𝟙_ C)] {D : Type*} [Category* D] [MonoidalCategory D] [Abelian D]
    [MonoidalPreadditive D] (hD : ¬ IsZero (𝟙_ D)) (F : C ⥤ D) [F.Monoidal] [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : F.Faithful := by
  have key (X : C) (h : IsZero (F.obj X)) : IsZero X := by
    by_contra hX
    have : Epi (ε_ X (Xᘁ)) := epi_of_ne_zero_to_simple (evaluation_ne_zero X hX)
    have : Epi (F.map (ε_ X (Xᘁ))) := inferInstance
    have hz : IsZero (F.obj ((Xᘁ) ⊗ X)) := by
      refine IsZero.of_iso ?_ (Functor.Monoidal.μIso F (Xᘁ) X).symm
      rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, h.eq_of_src (𝟙 (F.obj X)) 0,
        MonoidalPreadditive.whiskerLeft_zero]
    have h1 : IsZero (F.obj (𝟙_ C)) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (F.map (ε_ X (Xᘁ)))]
      exact hz.eq_of_src _ _
    exact hD (h1.of_iso (Functor.Monoidal.εIso F))
  refine ⟨fun {X Y f g} hfg => ?_⟩
  rw [← sub_eq_zero]
  have h0 : F.map (f - g) = 0 := by rw [F.map_sub, hfg, sub_self]
  have h1 : F.map (factorThruImage (f - g)) = 0 := by
    rw [← cancel_mono (F.map (image.ι (f - g))), ← F.map_comp, image.fac, h0, zero_comp]
  have h2 : IsZero (F.obj (image (f - g))) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (F.map (factorThruImage (f - g))), h1]; simp
  rw [← image.fac (f - g), (key _ h2).eq_of_src (image.ι (f - g)) 0, comp_zero]

end Rigid

section AbsolutelyFlat

/-- Page 132, « A prouver », a): if every subobject of `X` is a direct factor, `End(X)` is
absolutely flat: every `f` has an `h` with `f h f = f`. -/
@[montpellier "10, 132"]
theorem exists_comp_comp_eq {C : Type*} [Category* C] [Abelian C] {X : C}
    (h : ∀ ⦃Y : C⦄ (i : Y ⟶ X) [Mono i], IsSplitMono i) (f : X ⟶ X) :
    ∃ g : X ⟶ X, f ≫ g ≫ f = f := by
  have := h (kernel.ι f)
  have := h (image.ι f)
  let e := factorThruImage f
  -- the epimorphism onto the image splits since its kernel does
  let r := retraction (kernel.ι f)
  have hr : kernel.ι f ≫ r = 𝟙 _ := IsSplitMono.id _
  have hk : kernel.ι f ≫ (𝟙 X - r ≫ kernel.ι f) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, hr]; simp
  have hke : kernel.ι e ≫ (𝟙 X - r ≫ kernel.ι f) = 0 := by
    have : kernel.ι e ≫ f = 0 := by
      have := congrArg (· ≫ image.ι f) (kernel.condition e)
      rwa [Category.assoc, image.fac, zero_comp] at this
    rw [← kernel.lift_ι f _ this, Category.assoc, hk, comp_zero]
  let s : image f ⟶ X := (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel e)).desc
    (CokernelCofork.ofπ _ hke)
  have hs : e ≫ s = 𝟙 X - r ≫ kernel.ι f :=
    (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel e)).fac
      (CokernelCofork.ofπ _ hke) WalkingParallelPair.one
  refine ⟨retraction (image.ι f) ≫ s, ?_⟩
  have h1 : f ≫ retraction (image.ι f) = e := by
    rw [← cancel_mono (image.ι f), Category.assoc]
    calc f ≫ retraction (image.ι f) ≫ image.ι f
        = (e ≫ image.ι f) ≫ retraction (image.ι f) ≫ image.ι f := by rw [image.fac]
      _ = e ≫ image.ι f := by rw [Category.assoc, IsSplitMono.id_assoc]
  rw [Category.assoc, ← Category.assoc, h1, ← Category.assoc, hs]
  simp

variable {k : Type*} [Field k]

/-- Page 132, « A prouver », b), refuted: in the product over `n` of the categories of
`k`-vector spaces, `Hom(1, (kⁿ)ₙ) = ∏ kⁿ` is not finitely generated over `End(1) = k^ℕ`. -/
@[montpellier "10, 132"]
theorem not_finite_pi : ¬ Module.Finite (ℕ → k) (∀ n : ℕ, Fin n → k) := by
  rintro ⟨s, hs⟩
  let N := s.card + 1
  let φ : (∀ n : ℕ, Fin n → k) →ₛₗ[Pi.evalRingHom (fun _ : ℕ => k) N] (Fin N → k) :=
    { toFun := fun f => f N, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun v => ⟨Pi.single N v, Pi.single_eq_same _ _⟩
  have : RingHomSurjective (Pi.evalRingHom (fun _ : ℕ => k) N) := ⟨Function.surjective_eval N⟩
  have ht : Submodule.span k (φ '' s) = ⊤ := by
    rw [← Submodule.map_span, hs, Submodule.map_top, LinearMap.range_eq_top.mpr hφ]
  classical
  have h1 := finrank_span_finset_le_card (R := k) (s.image φ)
  rw [Finset.coe_image, Set.finrank, ht, finrank_top, Module.finrank_fin_fun] at h1
  exact absurd (h1.trans Finset.card_image_le) (by simp [N])

/-- Page 132, « A prouver », c), refuted for finite composites of fields: a subring of `k^ℕ`
(characteristic 0) containing the rank `(n)ₙ` and, with each `f`, the idempotent of its kernel, is
not noetherian. -/
@[montpellier "10, 132"]
theorem not_isNoetherianRing_of_rank [CharZero k] [DecidableEq k] (S : Subring (ℕ → k))
    (h1 : (fun n : ℕ => (n : k)) ∈ S)
    (h2 : ∀ f ∈ S, (fun n => if f n = 0 then 1 else 0) ∈ S) : ¬ IsNoetherianRing S := by
  intro hN
  have he (m : ℕ) : (Pi.single m 1 : ℕ → k) ∈ S := by
    have := h2 _ (S.sub_mem h1 (natCast_mem S m))
    convert this using 1
    ext n
    by_cases h : n = m <;> simp [h, sub_eq_zero]
  let I : ℕ →o Ideal S :=
    { toFun := fun m => Ideal.span ((fun i => (⟨_, he i⟩ : S)) '' Set.Iio m)
      monotone' := fun a b hab => Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio hab)) }
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr hN I
  have hmem : (⟨_, he m⟩ : S) ∈ I m := by
    rw [hm (m + 1) m.le_succ]
    exact Ideal.subset_span ⟨m, Nat.lt_succ_self m, rfl⟩
  have hle : I m ≤ RingHom.ker ((Pi.evalRingHom (fun _ : ℕ => k) m).comp S.subtype) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    simp [RingHom.mem_ker, (Set.mem_Iio.mp hi).ne']
  simpa [RingHom.mem_ker] using hle hmem

end AbsolutelyFlat

section Gerbes

/-- Page 59: the sums `∑ nᵢ eⁱ` with `d(i) ∣ nᵢ` form a subring of `ℤ[Γ]` when `d(0) = 1`,
`d(i + j) ∣ d(i) d(j)`: the ring `K` of the category with diagonalisable band. -/
@[montpellier "10, 59"]
def divSubring {Γ : Type*} [AddCommGroup Γ] (d : Γ → ℤ) (h0 : d 0 = 1)
    (hd : ∀ i j, d (i + j) ∣ d i * d j) : Subring (AddMonoidAlgebra ℤ Γ) where
  carrier := {f | ∀ i, d i ∣ f.coeff i}
  zero_mem' := fun i => by simp
  one_mem' := fun i => by
    classical
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [← h, h0]
    · exact dvd_zero _
  add_mem' := fun ha hb i => by simpa using dvd_add (ha i) (hb i)
  neg_mem' := fun ha i => by simpa using (ha i)
  mul_mem' := fun {f g} ha hb i => by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => ?_
    dsimp only
    split_ifs with h
    · exact h ▸ (hd a b).trans (mul_dvd_mul (ha a) (hb b))
    · exact dvd_zero _

/-- Pages 63-64, against « on en déduit »: the group `ℤ/5` with the group `(ℤ/5)ˣ` acting by `χ`
and by `χ⁻¹` has in both cases the orbits `{0}` and `S = {1, 2, 3, 4}`, with `S² = 4·0 + 3·S` in
`ℤ[ℤ/5]`, but no automorphism of `ℤ/5` carries one action to the other. -/
@[montpellier "10, 63-64"]
theorem numerical_characters_not_enough :
    (∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → ∃ u : (ZMod 5)ˣ, ((u : ZMod 5) * x = y)) ∧
    (∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → ∃ u : (ZMod 5)ˣ, ((u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * x = y) ∧
    (∀ z : ZMod 5, (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 = z).card = if z = 0 then 4 else 3) ∧
    ¬ ∃ e : ZMod 5 ≃+ ZMod 5, ∀ (u : (ZMod 5)ˣ) x,
      e ((u : ZMod 5) * x) = ((u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * e x := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨e, he⟩
  have h2 : (2 : ZMod 5) * 3 = 1 := by decide
  let u : (ZMod 5)ˣ := ⟨2, 3, h2, by decide⟩
  have h1 := he u 1
  have h3 : e ((2 : ZMod 5) * 1) = 2 * e 1 := by
    rw [mul_one, show (2 : ZMod 5) = 1 + 1 by decide, map_add]; ring
  have h4 : (2 : ZMod 5) * e 1 = 3 * e 1 := h3.symm.trans h1
  have h5 : e 1 = 0 := by linear_combination -h4
  exact absurd (e.map_eq_zero_iff.mp h5) (by decide)

/-- Page 65, question, the local-global step of the counterexample: a family of local invariants
`b v ∈ ℚ/ℤ`, finitely many nonzero, equal to `1/4` at `v₀` and killed by `2` elsewhere, does not
have sum zero, so it is not the family of invariants of a class over `ℚ`. -/
@[montpellier "10, 65"]
theorem sum_ne_zero_of_quarter {V : Type*} (s : Finset V) (v₀ : V) (hv : v₀ ∈ s)
    (b : V → AddCircle (1 : ℚ)) (h0 : b v₀ = ((1 / 4 : ℚ) : AddCircle (1 : ℚ)))
    (hb : ∀ v ∈ s, v ≠ v₀ → 2 • b v = 0) : ∑ v ∈ s, b v ≠ 0 := by
  classical
  intro h
  have h2 : 2 • b v₀ = 0 := by
    have := congrArg (2 • ·) h
    simp only [smul_zero, Finset.smul_sum] at this
    rw [← Finset.add_sum_erase _ _ hv] at this
    rwa [Finset.sum_eq_zero fun v hv => hb v (Finset.mem_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv), add_zero] at this
  rw [h0, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨n, hn⟩ := h2
  have : (2 * n : ℚ) = 1 := by simp at hn; linarith
  have : (2 * n : ℤ) = 1 := by exact_mod_cast this
  omega

/-- The two congruences by which `ℚ(√13, √17)` has cyclic decomposition groups at 13 and 17. -/
theorem squares_13_17 : (17 : ZMod 13) = 2 ^ 2 ∧ (13 : ZMod 17) = 8 ^ 2 ∧ 13 % 4 = 1 ∧
    17 % 4 = 1 := by decide

end Gerbes

section Crystals

variable {K : Type*} [Field K]

/-- The semilinear operator of `E_{s/r}`: `e_i ↦ e_{i+1}`, `e_{r-1} ↦ q e_0`, on `K^{r}`,
`r = m + 1`, semilinear for `σ`. With `σ = id` it is the linear operator `ϖ` of page 77. -/
def frob (m : ℕ) (q : K) (σ : K →+* K) (v : Fin (m + 1) → K) : Fin (m + 1) → K :=
  Fin.cons (q * σ (v (Fin.last m))) fun i => σ (v i.castSucc)

/-- The diagonal operator `[a] : e_i ↦ σ^i(a) e_i`. -/
def diagOp (m : ℕ) (σ : K →+* K) (a : K) (v : Fin (m + 1) → K) : Fin (m + 1) → K :=
  fun i => (σ^[i]) a * v i

/-- Page 78 (the sign): `[a]` commutes with `F` when `σ^r(a) = a`. -/
theorem diagOp_frob (m : ℕ) (q : K) (σ : K →+* K) (a : K) (ha : (σ^[m + 1]) a = a)
    (v : Fin (m + 1) → K) : diagOp m σ a (frob m q σ v) = frob m q σ (diagOp m σ a v) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [diagOp, frob, Fin.cons_zero, Fin.val_zero, Function.iterate_zero, id, map_mul,
      Fin.val_last, ← Function.iterate_succ_apply', ha]
    ring
  · simp only [diagOp, frob, Fin.cons_succ, Fin.val_succ, map_mul, Fin.val_castSucc,
      ← Function.iterate_succ_apply']

/-- Page 78: `ϖ` commutes with `F` when `σ(q) = q`. -/
theorem frob_id_frob (m : ℕ) (q : K) (σ : K →+* K) (hq : σ q = q) (v : Fin (m + 1) → K) :
    frob m q (RingHom.id K) (frob m q σ v) = frob m q σ (frob m q (RingHom.id K) v) := by
  cases m with
  | zero =>
    ext i; fin_cases i
    simp [frob, hq]
  | succ m =>
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [frob, ← Fin.succ_last]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [frob, hq]
      · simp [frob]

/-- Page 78 (the sign): `[a] ϖ = ϖ [σ a]`, that is `ϖ [a] ϖ⁻¹ = [σ⁻¹ a]`: conjugation by `ϖ` is
the inverse of the arithmetic Frobenius. -/
@[montpellier "10, 78"]
theorem diagOp_comp_frob_id (m : ℕ) (q : K) (σ : K →+* K) (a : K) (ha : (σ^[m + 1]) a = a)
    (v : Fin (m + 1) → K) :
    diagOp m σ a (frob m q (RingHom.id K) v) = frob m q (RingHom.id K) (diagOp m σ (σ a) v) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [diagOp, frob, Fin.cons_zero, Fin.val_zero, Function.iterate_zero, id,
    RingHom.id_apply,
      Fin.val_last, ← Function.iterate_succ_apply, ha]
    ring
  · simp only [diagOp, frob, Fin.cons_succ, Fin.val_succ, RingHom.id_apply, Fin.val_castSucc,
      ← Function.iterate_succ_apply]

/-- Pages 74-81: an operator with bounded iterates in both directions has eigenvalues of absolute
value one; here, a nonzero `λ` whose positive and negative powers are bounded in a
nonarchimedean (or any) absolute value has absolute value one. -/
theorem abv_eq_one_of_bounded (v : AbsoluteValue K ℝ) (x : K) (hx : x ≠ 0) (B : ℝ)
    (h1 : ∀ n : ℕ, v x ^ n ≤ B) (h2 : ∀ n : ℕ, (v x)⁻¹ ^ n ≤ B) : v x = 1 := by
  have hp : 0 < v x := v.pos hx
  refine le_antisymm ?_ ?_
  · by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h
    exact absurd (h1 n) (not_le.mpr hn)
  · by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B ((one_lt_inv₀ hp).mpr h)
    exact absurd (h2 n) (not_le.mpr hn)

end Crystals

end Grothendieck.Folder10.FibreFunctors
