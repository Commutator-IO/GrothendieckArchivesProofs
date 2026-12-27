/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.Group
import Grothendieck.Attr

/-!
# Folder 138, pages 4 to 13: descent data and partial splittings

The pages attach to a scheme `𝔛` over a separable closure of `k`, and to a Galois covering `𝔛'` of
`𝔛`, extensions of a Galois group `Γ`, and translate the descent of `𝔛` or of `𝔛' → 𝔛` into partial
splittings of these extensions. This file contains the statements on groups. They are proved for
abstract groups, without topology (the pages have profinite groups, closed subgroups and,
implicitly, continuous homomorphisms); the schemes, the translation, and the statements on open
subgroups are not treated.

* `PartialSplitting p Γ₁`: a homomorphism `Γ₁ → E` lifting the inclusion `Γ₁ ⊂ Γ` through
  `p : E → Γ`, (9); `PartialSplitting.equiv`: the same as a splitting of the inverse image `E₁` of
  `Γ₁`;
  `PartialSplitting.semidirect`: `E₁ ≃ Ker p ⋊ Γ₁`, (7), (10), (21).
* `normalizer_surjective_iff`: `𝒢' = Norm(N)/N → 𝒢` is surjective if and only if `N` is invariant in
  `ℰ` (p. 6); `ker_ofNormalizer`: (16); `surjective_iff`: the conditions a), b) of p. 7.
* `centralizes_of_normal`: a partial splitting whose image is a normal subgroup centralises
  `𝔊' = Ker p` (p. 10). The page says that the two conditions are equivalent. `normal_iff` gives the
  exact condition, `normal_of_center_eq_bot` the case where `𝔊'` has trivial centre, where the
  equivalence holds, and `centralizes_not_normal` an extension where it does not.
* `centralizer_inf_ker`, `ker_le_center`, `equivZ`: (29), (30) and the passage to the splittings of
  `Z → Γ`, `Z = Centr(𝔊')`; `centralizing_unique`, `centralizing_exists_iff`: the case of a trivial
  centre (p. 12); `centralizingEquivHom`: the indetermination is `Hom(Γ_i, 𝔷)` (p. 13). The
  obstruction in `H²(Γ_i, 𝔷)` is not treated.

## References

* A. Grothendieck, folder 138, pp. 4 to 13, transcription `transcripts/138/batch-01.fr.tex`. The
  facsimile was read for pp. 4 to 7 and 10 to 13.
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder138

variable {E Γ : Type*} [Group E] [Group Γ]

/-- P. 5, (9): a partial splitting of `p : E → Γ` over a subgroup `Γ₁` of `Γ`. -/
@[montpellier "138, 5"]
structure PartialSplitting (p : E →* Γ) (Γ₁ : Subgroup Γ) where
  /-- The homomorphism `Γ₁ → E`. -/
  hom : Γ₁ →* E
  lift (γ : Γ₁) : p (hom γ) = γ

namespace PartialSplitting

variable {p : E →* Γ} {Γ₁ : Subgroup Γ}

lemma ext' {s t : PartialSplitting p Γ₁} (h : ∀ γ, s.hom γ = t.hom γ) : s = t := by
  cases s
  cases t
  congr 1
  exact MonoidHom.ext h

/-- P. 5: a partial splitting over `Γ₁` is the same as a splitting of the inverse image `E₁` of `Γ₁`
over `Γ₁`. -/
@[montpellier "138, 5"]
def equiv (p : E →* Γ) (Γ₁ : Subgroup Γ) : PartialSplitting p Γ₁ ≃
    {s : Γ₁ →* Γ₁.comap p // ∀ γ, p.subgroupComap Γ₁ (s γ) = γ} where
  toFun s := ⟨s.hom.codRestrict (Γ₁.comap p) fun γ => by
    rw [Subgroup.mem_comap, s.lift]
    exact γ.property, fun γ => Subtype.ext (s.lift γ)⟩
  invFun s := ⟨(Γ₁.comap p).subtype.comp s, fun γ => congrArg Subtype.val (s.property γ)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The action of `Γ₁` on `Ker p` by inner automorphisms, through a partial splitting. -/
def act (s : PartialSplitting p Γ₁) : Γ₁ →* MulAut p.ker := MulAut.conjNormal.comp s.hom

/-- P. 5, (10), and for `Γ₁ = Γ` p. 4, (7), and p. 8, (21): a partial splitting over `Γ₁` identifies
the inverse image of `Γ₁` with the semidirect product of `Γ₁` and `Ker p`. -/
@[montpellier "138, 5"]
def semidirect (s : PartialSplitting p Γ₁) :
    p.ker ⋊[s.act] Γ₁ ≃* Γ₁.comap p :=
  MulEquiv.ofBijective
    ((SemidirectProduct.lift p.ker.subtype s.hom (fun γ => by
      refine MonoidHom.ext fun n => ?_
      change ((MulAut.conjNormal (s.hom γ) n : p.ker) : E) = s.hom γ * n * (s.hom γ)⁻¹
      exact MulAut.conjNormal_apply ..)).codRestrict (Γ₁.comap p) (fun x => by
        change p ((x.left : E) * s.hom x.right) ∈ Γ₁
        rw [map_mul, s.lift, show p x.left = 1 from x.left.property, one_mul]
        exact x.right.property)) (by
    constructor
    · intro x y h
      have h1 : (x.left : E) * s.hom x.right = y.left * s.hom y.right := congrArg Subtype.val h
      have h2 := congrArg p h1
      rw [map_mul, map_mul, s.lift, s.lift, show p x.left = 1 from x.left.property,
        show p y.left = 1 from y.left.property, one_mul, one_mul] at h2
      have h3 := Subtype.ext h2
      rw [h3] at h1
      exact SemidirectProduct.ext (Subtype.ext (mul_right_cancel h1)) h3
    · rintro ⟨x, hx⟩
      refine ⟨⟨⟨x * (s.hom ⟨p x, hx⟩)⁻¹, ?_⟩, ⟨p x, hx⟩⟩, Subtype.ext ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, map_inv, s.lift, mul_inv_cancel]
      · exact inv_mul_cancel_right _ _)

/-- The value of `semidirect`: `(n, γ) ↦ n · s(γ)`. -/
theorem semidirect_apply (s : PartialSplitting p Γ₁) (x : p.ker ⋊[s.act] Γ₁) :
    (s.semidirect x : E) = x.left * s.hom x.right := rfl

end PartialSplitting

/-- P. 4, (4), (5): the kernel of `𝒢₁ → Γ₁`, where `𝒢₁` is the inverse image of `Γ₁`, is the kernel
of `𝒢 → Γ`. -/
@[montpellier "138, 4"]
theorem ker_subgroupComap (p : E →* Γ) (Γ₁ : Subgroup Γ) :
    (p.subgroupComap Γ₁).ker.map (Γ₁.comap p).subtype = p.ker := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact congrArg Subtype.val hy
  · intro hx
    exact ⟨⟨x, by rw [Subgroup.mem_comap, show p x = 1 from hx]; exact Γ₁.one_mem⟩,
      Subtype.ext hx, rfl⟩

/-! ### Page 6 -/

section Normalizer

variable {G : Type*} [Group G] (q : E →* G) {N : Subgroup E}

/-- P. 6, (14): the homomorphism `𝒢' = ℰ'/N → 𝒢`, where `ℰ'` is the normaliser of `N`. -/
@[montpellier "138, 6"]
def ofNormalizer (hN : N ≤ q.ker) :
    Subgroup.normalizer (N : Set E) ⧸ N.subgroupOf (Subgroup.normalizer (N : Set E)) →* G :=
  QuotientGroup.lift _ (q.comp (Subgroup.subtype _)) fun _ hx => hN hx

variable {q}

/-- P. 6: `𝒢' → 𝒢` is surjective if and only if `ℰ' = ℰ`, that is, if and only if `N` is
invariant in `ℰ`. Here `N` is an invariant subgroup of `π₁ = Ker(ℰ → 𝒢)`. -/
@[montpellier "138, 6"]
theorem normalizer_surjective_iff (hq : Function.Surjective q) (hN : N ≤ q.ker)
    (hN' : (N.subgroupOf q.ker).Normal) :
    (Function.Surjective (ofNormalizer q hN) ↔ Subgroup.normalizer (N : Set E) = ⊤) ∧
      (Subgroup.normalizer (N : Set E) = ⊤ ↔ N.Normal) := by
  have hle : q.ker ≤ Subgroup.normalizer (N : Set E) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hN).1 hN'
  refine ⟨⟨fun h => ?_, fun h g => ?_⟩, Subgroup.normalizer_eq_top_iff⟩
  · refine Subgroup.eq_top_iff' _ |>.2 fun x => ?_
    obtain ⟨y, hy⟩ := h (q x)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    have h1 : q (y : E) = q x := hy
    have h2 : (y : E)⁻¹ * x ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h1, inv_mul_cancel]
    simpa using mul_mem y.property (hle h2)
  · obtain ⟨x, rfl⟩ := hq g
    exact ⟨QuotientGroup.mk ⟨x, h ▸ Subgroup.mem_top x⟩, rfl⟩

/-- P. 6, (16): the kernel of `𝒢' → 𝒢` is the image of `π₁`, that is, `G = π₁/N`. -/
@[montpellier "138, 6"]
theorem ker_ofNormalizer (hN : N ≤ q.ker) : (ofNormalizer q hN).ker =
    (q.ker.subgroupOf (Subgroup.normalizer (N : Set E))).map (QuotientGroup.mk' _) := by
  ext x
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    rw [← hxy]
    exact hy

end Normalizer

/-- P. 7, (19): `𝔊' = Ker(𝒢' → Γ)` is the inverse image of `𝔊 = Ker(𝒢 → Γ)`. -/
@[montpellier "138, 7"]
theorem ker_comp_eq {E' : Type*} [Group E'] (f : E' →* E) (p : E →* Γ) :
    (p.comp f).ker = p.ker.comap f := rfl

/-- P. 7: `𝒢' → 𝒢` is surjective if and only if a) `𝔊' → 𝔊` is surjective and b) `𝒢'` and `𝒢` have
the same image in `Γ`. -/
@[montpellier "138, 7"]
theorem surjective_iff {E' : Type*} [Group E'] (f : E' →* E) (p : E →* Γ) :
    Function.Surjective f ↔
      (∀ g ∈ p.ker, ∃ g' ∈ (p.comp f).ker, f g' = g) ∧ (p.comp f).range = p.range := by
  refine ⟨fun h => ⟨fun g hg => ?_, ?_⟩, fun ⟨h1, h2⟩ g => ?_⟩
  · obtain ⟨g', rfl⟩ := h g
    exact ⟨g', hg, rfl⟩
  · rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 h, MonoidHom.range_eq_map]
  · obtain ⟨x, hx⟩ : p g ∈ (p.comp f).range := h2 ▸ ⟨g, rfl⟩
    obtain ⟨y, -, hy⟩ := h1 ((f x)⁻¹ * g) (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ← hx]
      exact inv_mul_cancel _)
    exact ⟨x * y, by rw [map_mul, hy, mul_inv_cancel_left]⟩

/-! ### Pages 10 to 13 -/

namespace PartialSplitting

variable {p : E →* Γ} {Γ₁ : Subgroup Γ}

/-- The partial splitting `s` centralises `𝔊' = Ker p`, that is, `Γ₁` acts trivially on `𝔊'` through
`s` and the inner automorphisms. -/
def Centralizes (s : PartialSplitting p Γ₁) : Prop := ∀ γ, ∀ n ∈ p.ker, Commute (s.hom γ) n

/-- P. 10: if the image of a partial splitting is a normal subgroup, it centralises `𝔊'`. -/
@[montpellier "138, 10"]
theorem centralizes_of_normal (s : PartialSplitting p Γ₁) (h : s.hom.range.Normal) :
    s.Centralizes := by
  intro γ n hn
  have hd : Disjoint s.hom.range p.ker := by
    rw [Subgroup.disjoint_def]
    rintro _ ⟨γ', rfl⟩ h'
    have h1 : (γ' : Γ) = 1 := (s.lift γ').symm.trans h'
    rw [show γ' = 1 from Subtype.ext h1, map_one]
  exact Subgroup.commute_of_normal_of_disjoint _ _ h inferInstance hd _ _ ⟨γ, rfl⟩ hn

/-- The exact condition: the image of `s` is normal if and only if `Γ₁` is normalised by the image
of `p` and `s` commutes with the conjugation by the elements of `𝒢'`. -/
theorem normal_iff (s : PartialSplitting p Γ₁) : s.hom.range.Normal ↔
    ∀ (g : E) (γ : Γ₁), ∃ h : p g * γ * (p g)⁻¹ ∈ Γ₁, g * s.hom γ * g⁻¹ = s.hom ⟨_, h⟩ := by
  constructor
  · intro hn g γ
    obtain ⟨γ', h'⟩ := hn.conj_mem _ ⟨γ, rfl⟩ g
    have h1 := congrArg p h'
    rw [s.lift, map_mul, map_mul, map_inv, s.lift] at h1
    refine ⟨h1 ▸ γ'.property, ?_⟩
    rw [← h']
    exact congrArg s.hom (Subtype.ext h1)
  · intro h
    refine ⟨?_⟩
    rintro _ ⟨γ, rfl⟩ g
    obtain ⟨h1, h2⟩ := h g γ
    exact ⟨_, h2.symm⟩

/-- P. 10, the converse when the centre of `𝔊'` is trivial and `Γ₁` is a normal subgroup: a partial
splitting that centralises `𝔊'` has a normal image. -/
@[montpellier "138, 10"]
theorem normal_of_center_eq_bot [Γ₁.Normal] (hc : Subgroup.center p.ker = ⊥)
    (s : PartialSplitting p Γ₁) (h : s.Centralizes) : s.hom.range.Normal := by
  rw [normal_iff]
  intro g γ
  have h1 : p g * γ * (p g)⁻¹ ∈ Γ₁ := ‹Γ₁.Normal›.conj_mem _ γ.property _
  refine ⟨h1, ?_⟩
  have h2 : g * s.hom γ * g⁻¹ * (s.hom ⟨_, h1⟩)⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, s.lift, s.lift,
      mul_inv_cancel]
  have h3 : (⟨_, h2⟩ : p.ker) ∈ Subgroup.center p.ker := by
    rw [Subgroup.mem_center_iff]
    rintro ⟨n, hn⟩
    refine Subtype.ext ?_
    have h4 : Commute (g * s.hom γ * g⁻¹) n := by
      have h5 : g⁻¹ * n * g ∈ p.ker := by
        simpa using (inferInstance : p.ker.Normal).conj_mem n hn g⁻¹
      have h6 := (Commute.conj_iff g).2 (h γ _ h5)
      rwa [show g * (g⁻¹ * n * g) * g⁻¹ = n from by group] at h6
    exact (h4.mul_left (h _ n hn).inv_left).eq.symm
  rw [hc, Subgroup.mem_bot] at h3
  exact mul_inv_eq_one.1 (congrArg Subtype.val h3)

end PartialSplitting

section Example

/-- The dihedral group of order `8` as an extension of `(ℤ/2)²` by its centre. -/
def dihToSq : DihedralGroup 4 →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun
    | .r i => (.ofAdd i.cast, 1)
    | .sr i => (.ofAdd i.cast, .ofAdd 1)
  map_one' := by decide
  map_mul' := by decide

/-- The subgroup `1 × ℤ/2` of `(ℤ/2)²`. -/
def lineSubgroup : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  (MonoidHom.fst _ _).ker

/-- The homomorphism from `ℤ/2` onto the subgroup generated by a reflection. -/
def reflHom : Multiplicative (ZMod 2) →* DihedralGroup 4 where
  toFun b := if b = 1 then 1 else .sr 0
  map_one' := rfl
  map_mul' := by decide

/-- The partial splitting of `dihToSq` whose image is generated by a reflection. -/
def reflSplitting : PartialSplitting dihToSq lineSubgroup where
  hom := (reflHom.comp (MonoidHom.snd _ _)).comp lineSubgroup.subtype
  lift := by
    rintro ⟨⟨a, b⟩, h⟩
    obtain rfl : a = 1 := h
    have h' : ∀ b, dihToSq (reflHom b) = (1, b) := by decide
    exact h' b

/-- P. 10: the page says that the two conditions come to the same (« revient au = »): the image of
the splitting is normal in `𝒢'`, and it commutes with `𝔊'`. The first implies the second. The
converse holds when the centre of `𝔊'` is trivial, `normal_of_center_eq_bot`, but not in general.
In the extension of `(ℤ/2)²` by its centre that is the dihedral group of order `8`, the subgroup
generated by a reflection is the image of a partial splitting over a normal subgroup, it centralises
the kernel, and it is not normal. -/
@[montpellier "138, 10"]
theorem centralizes_not_normal : Function.Surjective dihToSq ∧ lineSubgroup.Normal ∧
    reflSplitting.Centralizes ∧ ¬ reflSplitting.hom.range.Normal := by
  refine ⟨?_, inferInstanceAs (MonoidHom.ker _).Normal, ?_, fun h => ?_⟩
  · have h : ∀ x, ∃ n, dihToSq n = x := by decide
    exact h
  · have h : ∀ b, ∀ n : DihedralGroup 4, dihToSq n = 1 → reflHom b * n = n * reflHom b := by
      decide
    exact fun γ n hn => h _ n hn
  · obtain ⟨γ, hγ⟩ := h.conj_mem (.sr 0) ⟨⟨(1, .ofAdd 1), rfl⟩, rfl⟩ (.r 1)
    have h' : ∀ b, reflHom b ≠ .r 1 * .sr 0 * (.r 1)⁻¹ := by decide
    exact h' _ hγ

end Example

namespace PartialSplitting

variable (p : E →* Γ) (Γ₁ : Subgroup Γ)

/-- P. 11, (28): `Z = Centr_{𝒢'}(𝔊')`. -/
@[montpellier "138, 11"]
abbrev Z : Subgroup E := Subgroup.centralizer (p.ker : Set E)

/-- P. 12, (29): `Z ∩ 𝔊'` is the centre of `𝔊'`. -/
@[montpellier "138, 12"]
theorem centralizer_inf_ker : Z p ⊓ p.ker = (Subgroup.center p.ker).map p.ker.subtype := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨x, h2⟩, Subgroup.mem_center_iff.2 fun n => Subtype.ext ?_, rfl⟩
    exact Subgroup.mem_centralizer_iff.1 h1 n n.property
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Subgroup.mem_centralizer_iff.2 fun n hn =>
      congrArg Subtype.val (Subgroup.mem_center_iff.1 hy ⟨n, hn⟩), y.property⟩

/-- P. 12, (30): the sequence `1 → 𝔷 → Z → Γ` is central: the kernel of `Z → Γ` is contained in the
centre of `Z`. -/
@[montpellier "138, 12"]
theorem ker_le_center : (p.comp (Z p).subtype).ker ≤ Subgroup.center (Z p) := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  exact Subtype.ext (Subgroup.mem_centralizer_iff.1 y.property x hx).symm

variable {p Γ₁}

lemma centralizes_iff (s : PartialSplitting p Γ₁) : s.Centralizes ↔ ∀ γ, s.hom γ ∈ Z p :=
  forall_congr' fun γ => by
    rw [Subgroup.mem_centralizer_iff]
    exact forall₂_congr fun n _ => ⟨fun h => h.eq.symm, fun h => h.symm⟩

variable (p Γ₁) in
/-- P. 12: the partial splittings that centralise `𝔊'` are the partial splittings of `Z → Γ`. -/
@[montpellier "138, 12"]
def equivZ : {s : PartialSplitting p Γ₁ // s.Centralizes} ≃
    PartialSplitting (p.comp (Z p).subtype) Γ₁ where
  toFun s := ⟨s.val.hom.codRestrict (Z p) ((centralizes_iff _).1 s.property), s.val.lift⟩
  invFun s := ⟨⟨(Z p).subtype.comp s.hom, s.lift⟩,
    (centralizes_iff _).2 fun γ => (s.hom γ).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two partial splittings that centralise `𝔊'` differ by a homomorphism with values in the centre
`𝔷` of `𝔊'`. -/
def diff (s t : {s : PartialSplitting p Γ₁ // s.Centralizes}) : Γ₁ →* Subgroup.center p.ker where
  toFun γ := ⟨⟨(s.val.hom γ)⁻¹ * t.val.hom γ, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, s.val.lift, t.val.lift, inv_mul_cancel]⟩,
    Subgroup.mem_center_iff.2 fun n => Subtype.ext
      ((s.property γ n n.property).inv_left.mul_left (t.property γ n n.property)).eq.symm⟩
  map_one' := by
    refine Subtype.ext (Subtype.ext ?_)
    change (s.val.hom 1)⁻¹ * t.val.hom 1 = 1
    rw [map_one, map_one, inv_one, mul_one]
  map_mul' γ γ' := by
    refine Subtype.ext (Subtype.ext ?_)
    change (s.val.hom (γ * γ'))⁻¹ * t.val.hom (γ * γ') =
      (s.val.hom γ)⁻¹ * t.val.hom γ * ((s.val.hom γ')⁻¹ * t.val.hom γ')
    have h : Commute (s.val.hom γ')⁻¹ ((s.val.hom γ)⁻¹ * t.val.hom γ) :=
      (s.property γ' _ (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, s.val.lift, t.val.lift, inv_mul_cancel])).inv_left
    rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc _ (t.val.hom γ), ← mul_assoc, h.eq]
    simp only [mul_assoc]

/-- P. 13: given one solution `s`, the others are the `s · h`, `h ∈ Hom(Γ₁, 𝔷)`, where `𝔷` is the
centre of `𝔊'`: the indetermination is in `H¹(Γ₁, 𝔷) = Hom(Γ₁, 𝔷)`. -/
@[montpellier "138, 13"]
def centralizingEquivHom (s : {s : PartialSplitting p Γ₁ // s.Centralizes}) :
    {s : PartialSplitting p Γ₁ // s.Centralizes} ≃ (Γ₁ →* Subgroup.center p.ker) where
  toFun := diff s
  invFun h := ⟨⟨{
      toFun := fun γ => s.val.hom γ * (h γ : p.ker)
      map_one' := by simp
      map_mul' := fun γ γ' => by
        have h1 : Commute (s.val.hom γ') ((h γ : p.ker) : E) :=
          s.property γ' _ (h γ : p.ker).property
        rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc,
          ← mul_assoc (s.val.hom γ'), h1.eq]
        simp only [mul_assoc] }, fun γ => by
      change p (s.val.hom γ * (h γ : p.ker)) = γ
      rw [map_mul, s.val.lift, show p (h γ : p.ker) = 1 from (h γ : p.ker).property, mul_one]⟩,
    fun γ n hn => (s.property γ n hn).mul_left
      (congrArg Subtype.val (Subgroup.mem_center_iff.1 (h γ).property ⟨n, hn⟩)).symm⟩
  left_inv t := Subtype.ext (ext' fun γ => mul_inv_cancel_left _ _)
  right_inv h := MonoidHom.ext fun γ => Subtype.ext (Subtype.ext (inv_mul_cancel_left _ _))

/-- P. 12: if the centre of `𝔊'` is trivial, there is at most one partial splitting over `Γ₁` that
centralises `𝔊'`. -/
@[montpellier "138, 12"]
theorem centralizing_unique (hc : Subgroup.center p.ker = ⊥) {s t : PartialSplitting p Γ₁}
    (hs : s.Centralizes) (ht : t.Centralizes) : s = t := by
  have : Subsingleton (Subgroup.center p.ker) := by
    rw [hc]
    infer_instance
  exact congrArg Subtype.val ((centralizingEquivHom ⟨s, hs⟩).injective
    (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩) (MonoidHom.ext fun _ => Subsingleton.elim _ _))

/-- P. 12: if the centre of `𝔊'` is trivial, there is a partial splitting over `Γ₁` that centralises
`𝔊'` if and only if `Γ₁` is contained in the image `Γ₀` of `Z` in `Γ`. -/
@[montpellier "138, 12"]
theorem centralizing_exists_iff (hc : Subgroup.center p.ker = ⊥) :
    (∃ s : PartialSplitting p Γ₁, s.Centralizes) ↔ Γ₁ ≤ (Z p).map p := by
  constructor
  · rintro ⟨s, hs⟩ γ hγ
    exact ⟨s.hom ⟨γ, hγ⟩, (centralizes_iff s).1 hs _, s.lift ⟨γ, hγ⟩⟩
  · intro h
    have hi : ∀ x ∈ Z p, ∀ y ∈ Z p, p x = p y → x = y := by
      intro x hx y hy hxy
      have h1 : x * y⁻¹ ∈ Z p ⊓ p.ker :=
        Subgroup.mem_inf.2 ⟨(Z p).mul_mem hx ((Z p).inv_mem hy), by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]⟩
      rw [centralizer_inf_ker, hc, Subgroup.map_bot, Subgroup.mem_bot] at h1
      exact mul_inv_eq_one.1 h1
    choose f hf hf' using fun γ : Γ₁ => h γ.property
    refine ⟨⟨MonoidHom.mk' f fun γ γ' => ?_, hf'⟩, (centralizes_iff _).2 hf⟩
    refine hi _ (hf _) _ (mul_mem (hf _) (hf _)) ?_
    rw [map_mul, hf', hf', hf']
    rfl

end PartialSplitting

end Grothendieck.Folder138
