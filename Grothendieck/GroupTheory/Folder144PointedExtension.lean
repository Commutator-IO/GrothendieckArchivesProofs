/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Group.MinimalAxioms
import Grothendieck.Attr

/-!
# Folder 144, page 172: the group of the pairs `(γ, l)`

A group `G` acts on a groupoid and `a` is an object. The page considers the pairs of an element `γ`
of `G` and of a path `l`, first with `l : a → γ⁻¹a`, then with `l : γa → a`, writes their products,
and the exact sequence `1 → π → E → G → 1`. The page says nothing of the setting, which is supplied
here: the fundamental groupoid of a space on which `G` acts is the case in view.

A groupoid is given here by its set of arrows (`ArrowGroupoid`), so that `γ'(γ(a))` and `(γ'γ)(a)`
need not be identified in the types; `ArrowGroupoid.Act` is an action of `G` by automorphisms.

* `Ext`: the pairs `(γ, l)`, `l : γa → a`, form a group for `(γ, l)(γ', l') = (γγ', l ∘ γ(l'))`.
* `Ext'`, `extEquiv`: the pairs with `l : a → γ⁻¹a` form a group for
  `(γ, l)(γ', l') = (γγ', γ'⁻¹(l) ∘ l')`, isomorphic to the first by `l ↦ γ(l)`.
* `Loop.exact`: the sequence `1 → π → E → G`, where `π` is the group of the loops at `a`;
  `Ext.proj_surjective_iff`: `E → G` is surjective exactly when every `γa` is joined to `a`.
* `Loop.splitEquiv`: when `G` fixes `a`, `E` is the semidirect product `π ⋊ G`, with the law
  `(l, γ)(l', γ') = (l · γ(l'), γγ')` framed on the page.

## References

* A. Grothendieck, folder 144, p. 172, transcription `transcripts/144/batch-09.fr.tex`. The page
  number is that of the edition; the pencilled number is one more. The facsimile was read.
-/

@[expose] public section

namespace Grothendieck.Folder144

/-- A groupoid with set of objects `O`, given by its set of arrows. The composite `comp g f h` is
`g ∘ f`. -/
structure ArrowGroupoid (O : Type*) where
  /-- The arrows. -/
  Arr : Type*
  /-- The source. -/
  src : Arr → O
  /-- The target. -/
  tgt : Arr → O
  /-- The identity of an object. -/
  one : O → Arr
  /-- The composite `g ∘ f`. -/
  comp (g f : Arr) (h : tgt f = src g) : Arr
  /-- The inverse. -/
  inv : Arr → Arr
  src_one (a : O) : src (one a) = a
  tgt_one (a : O) : tgt (one a) = a
  src_comp (g f : Arr) (h : tgt f = src g) : src (comp g f h) = src f
  tgt_comp (g f : Arr) (h : tgt f = src g) : tgt (comp g f h) = tgt g
  src_inv (f : Arr) : src (inv f) = tgt f
  tgt_inv (f : Arr) : tgt (inv f) = src f
  one_comp (f : Arr) (a : O) (h : tgt f = a) : comp (one a) f (h.trans (src_one a).symm) = f
  comp_one (f : Arr) (a : O) (h : src f = a) : comp f (one a) ((tgt_one a).trans h.symm) = f
  assoc (k g f : Arr) (h : tgt f = src g) (h' : tgt g = src k) :
    comp k (comp g f h) ((tgt_comp g f h).trans h') =
      comp (comp k g h') f (h.trans (src_comp k g h').symm)
  inv_comp (f : Arr) : comp (inv f) f (src_inv f).symm = one (src f)

namespace ArrowGroupoid

variable {O : Type*} (X : ArrowGroupoid O) (G : Type*) [Group G]

/-- An action of `G` on a groupoid by automorphisms. -/
class Act [MulAction G O] [MulAction G X.Arr] : Prop where
  src_smul (γ : G) (f : X.Arr) : X.src (γ • f) = γ • X.src f
  tgt_smul (γ : G) (f : X.Arr) : X.tgt (γ • f) = γ • X.tgt f
  smul_one' (γ : G) (a : O) : γ • X.one a = X.one (γ • a)
  smul_comp (γ : G) (g f : X.Arr) (h : X.tgt f = X.src g) :
    γ • X.comp g f h = X.comp (γ • g) (γ • f) (by rw [tgt_smul, src_smul, h])

end ArrowGroupoid

open ArrowGroupoid

variable {O : Type*} (X : ArrowGroupoid O) (G : Type*) [Group G] [MulAction G O]
  [MulAction G X.Arr] (a : O)

/-- The pairs `(γ, l)` with `l : γa → a`. -/
@[ext] structure Ext where
  /-- The element of the group. -/
  γ : G
  /-- The path. -/
  l : X.Arr
  src_l : X.src l = γ • a
  tgt_l : X.tgt l = a

/-- The pairs `(γ, l)` with `l : a → γ⁻¹a`. -/
@[ext] structure Ext' where
  /-- The element of the group. -/
  γ : G
  /-- The path. -/
  l : X.Arr
  src_l : X.src l = a
  tgt_l : X.tgt l = γ⁻¹ • a

variable {X G a} [X.Act G]

namespace Ext

lemma comp_aux (p q : Ext X G a) : X.tgt (p.γ • q.l) = X.src p.l := by
  rw [Act.tgt_smul, q.tgt_l, p.src_l]

/-- P. 172: `(γ, l)(γ', l') = (γγ', l ∘ γ(l'))`. -/
@[montpellier "144, 172"]
instance : Mul (Ext X G a) where
  mul p q := ⟨p.γ * q.γ, X.comp p.l (p.γ • q.l) (comp_aux p q),
    by rw [X.src_comp, Act.src_smul, q.src_l, mul_smul], by rw [X.tgt_comp, p.tgt_l]⟩

lemma mul_γ (p q : Ext X G a) : (p * q).γ = p.γ * q.γ := rfl

lemma mul_l (p q : Ext X G a) : (p * q).l = X.comp p.l (p.γ • q.l) (comp_aux p q) := rfl

instance : One (Ext X G a) := ⟨⟨1, X.one a, by rw [X.src_one, one_smul], X.tgt_one a⟩⟩

instance : Inv (Ext X G a) where
  inv p := ⟨p.γ⁻¹, p.γ⁻¹ • X.inv p.l, by rw [Act.src_smul, X.src_inv, p.tgt_l],
    by rw [Act.tgt_smul, X.tgt_inv, p.src_l, inv_smul_smul]⟩

/-- P. 172: the pairs `(γ, l)`, `l : γa → a`, form a group. -/
@[montpellier "144, 172"]
instance : Group (Ext X G a) :=
  Group.ofLeftAxioms
    (fun p q r => Ext.ext (mul_assoc ..) (by
      have h := Act.smul_comp (G := G) p.γ q.l (q.γ • r.l) (comp_aux q r)
      simp only [mul_l, mul_γ, h, ← mul_smul]
      exact (X.assoc ..).symm))
    (fun p => Ext.ext (one_mul _) (by
      rw [mul_l]
      simp only [show (1 : Ext X G a).γ = 1 from rfl, one_smul]
      exact X.one_comp p.l a p.tgt_l))
    (fun p => Ext.ext (inv_mul_cancel _) (by
      rw [mul_l]
      change X.comp (p.γ⁻¹ • X.inv p.l) (p.γ⁻¹ • p.l) _ = X.one a
      rw [← Act.smul_comp (G := G) p.γ⁻¹ (X.inv p.l) p.l (X.src_inv _).symm, X.inv_comp,
        Act.smul_one', p.src_l, inv_smul_smul]))

/-- The homomorphism `E → G`, `(γ, l) ↦ γ`. -/
def proj : Ext X G a →* G where
  toFun p := p.γ
  map_one' := rfl
  map_mul' p q := mul_γ p q

lemma proj_apply (p : Ext X G a) : proj p = p.γ := rfl

/-- `E → G` is surjective exactly when `a` is joined by a path to each of its transforms. -/
theorem proj_surjective_iff : Function.Surjective (proj : Ext X G a →* G) ↔
    ∀ γ : G, ∃ l, X.src l = γ • a ∧ X.tgt l = a := by
  refine ⟨fun h γ => ?_, fun h γ => ?_⟩
  · obtain ⟨p, hp⟩ := h γ
    exact ⟨p.l, p.src_l.trans (congrArg (· • a) hp), p.tgt_l⟩
  · obtain ⟨l, h1, h2⟩ := h γ
    exact ⟨⟨γ, l, h1, h2⟩, proj_apply _⟩

end Ext

/-! ### The group of the loops and the exact sequence -/

variable (X a) in
/-- The group `π` of the loops at `a`. -/
@[ext] structure Loop where
  /-- The path. -/
  l : X.Arr
  src_l : X.src l = a
  tgt_l : X.tgt l = a

namespace Loop

instance : Mul (Loop X a) where
  mul p q := ⟨X.comp p.l q.l (q.tgt_l.trans p.src_l.symm), (X.src_comp ..).trans q.src_l,
    (X.tgt_comp ..).trans p.tgt_l⟩

instance : One (Loop X a) := ⟨⟨X.one a, X.src_one a, X.tgt_one a⟩⟩

instance : Inv (Loop X a) where
  inv p := ⟨X.inv p.l, (X.src_inv _).trans p.tgt_l, (X.tgt_inv _).trans p.src_l⟩

lemma mul_l (p q : Loop X a) : (p * q).l = X.comp p.l q.l (q.tgt_l.trans p.src_l.symm) := rfl

instance : Group (Loop X a) :=
  Group.ofLeftAxioms (fun p q r => Loop.ext (X.assoc p.l q.l r.l _ _).symm)
    (fun p => Loop.ext (X.one_comp p.l a p.tgt_l))
    (fun p => Loop.ext ((X.inv_comp p.l).trans (congrArg X.one p.src_l)))

/-- The inclusion `π → E`, `l ↦ (1, l)`. -/
def incl : Loop X a →* Ext X G a where
  toFun p := ⟨1, p.l, by rw [one_smul, p.src_l], p.tgt_l⟩
  map_one' := rfl
  map_mul' p q := Ext.ext (mul_one 1).symm (by
    rw [Ext.mul_l]
    simp only [one_smul, mul_l])

/-- P. 172: the sequence `1 → π → E → G` is exact. For the surjectivity of `E → G`, which needs an
hypothesis, see `Ext.proj_surjective_iff`. -/
@[montpellier "144, 172"]
theorem exact : Function.Injective (incl : Loop X a →* Ext X G a) ∧
    (incl : Loop X a →* Ext X G a).range = Ext.proj.ker := by
  refine ⟨fun p q h => Loop.ext (congrArg Ext.l h), ?_⟩
  ext p
  refine ⟨?_, fun hp => ?_⟩
  · rintro ⟨q, rfl⟩
    exact Ext.proj_apply _
  · have hp' : p.γ = 1 := hp
    exact ⟨⟨p.l, by rw [p.src_l, hp', one_smul], p.tgt_l⟩, Ext.ext hp'.symm rfl⟩

/-- When `G` fixes `a`, its action on `π`. -/
def act (h : ∀ γ : G, γ • a = a) : G →* MulAut (Loop X a) where
  toFun γ :=
    { toFun := fun p => ⟨γ • p.l, by rw [Act.src_smul, p.src_l, h], by
        rw [Act.tgt_smul, p.tgt_l, h]⟩
      invFun := fun p => ⟨γ⁻¹ • p.l, by rw [Act.src_smul, p.src_l, h], by
        rw [Act.tgt_smul, p.tgt_l, h]⟩
      left_inv := fun p => Loop.ext (inv_smul_smul γ p.l)
      right_inv := fun p => Loop.ext (smul_inv_smul γ p.l)
      map_mul' := fun p q => Loop.ext (Act.smul_comp ..) }
  map_one' := MulEquiv.ext fun p => Loop.ext (one_smul G p.l)
  map_mul' γ γ' := MulEquiv.ext fun p => Loop.ext (mul_smul γ γ' p.l)

/-- P. 172, the framed formula: when `G` fixes `a`, `E` is the semidirect product `π ⋊ G`, whose law
is `(l, γ)(l', γ') = (l · γ(l'), γγ')` (`SemidirectProduct.mul_def`). -/
@[montpellier "144, 172"]
def splitEquiv (h : ∀ γ : G, γ • a = a) : Ext X G a ≃* Loop X a ⋊[act (X := X) h] G where
  toFun p := ⟨⟨p.l, p.src_l.trans (h _), p.tgt_l⟩, p.γ⟩
  invFun p := ⟨p.right, p.left.l, p.left.src_l.trans (h _).symm, p.left.tgt_l⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end Loop

/-! ### The first convention -/

/-- P. 172: `(γ, l)(γ', l') = (γγ', γ'⁻¹(l) ∘ l')` for `l : a → γ⁻¹a`, `l' : a → γ'⁻¹a`. -/
@[montpellier "144, 172"]
instance : Mul (Ext' X G a) where
  mul p q := ⟨p.γ * q.γ, X.comp (q.γ⁻¹ • p.l) q.l (by rw [Act.src_smul, p.src_l, q.tgt_l]),
    by rw [X.src_comp, q.src_l], by
      rw [X.tgt_comp, Act.tgt_smul, p.tgt_l, mul_inv_rev, mul_smul]⟩

/-- The two conventions of p. 172 are exchanged by `(γ, l) ↦ (γ, γ(l))`; in particular the first
product is also that of a group. -/
@[montpellier "144, 172"]
def extEquiv : Ext' X G a ≃* Ext X G a where
  toFun p := ⟨p.γ, p.γ • p.l, by rw [Act.src_smul, p.src_l], by
    rw [Act.tgt_smul, p.tgt_l, smul_inv_smul]⟩
  invFun p := ⟨p.γ, p.γ⁻¹ • p.l, by rw [Act.src_smul, p.src_l, inv_smul_smul], by
    rw [Act.tgt_smul, p.tgt_l]⟩
  left_inv p := Ext'.ext rfl (inv_smul_smul p.γ p.l)
  right_inv p := Ext.ext rfl (smul_inv_smul p.γ p.l)
  map_mul' p q := Ext.ext rfl (by
    rw [Ext.mul_l]
    change (p.γ * q.γ) • X.comp (q.γ⁻¹ • p.l) q.l _ = X.comp (p.γ • p.l) (p.γ • q.γ • q.l) _
    rw [Act.smul_comp]
    simp only [mul_smul, smul_inv_smul])

end Grothendieck.Folder144
