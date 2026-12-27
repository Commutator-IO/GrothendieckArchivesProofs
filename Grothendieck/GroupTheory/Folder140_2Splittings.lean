/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Order.Minimal
public import Mathlib.Tactic.Group
import Grothendieck.Attr

/-!
# Fixed points and splittings of an extension (folder 140-2, pages 139–140, 149, 193–198)

A finite group `Γ` operates on a connected space `U` with universal covering `Ũ`. The liftings to
`Ũ` of the operations of `Γ` form an extension `1 → π → ℰ → Γ → 1`, `π = Aut_U(Ũ)`. Pages 139 and
140 attach to each fixed point of `Γ` in `U` a class of `π`-conjugation of splittings of `ℰ`, and
say when this map `(*)` is a bijection. As the page says, the verification is formal: it only uses
that `ℰ` operates on `Ũ` compatibly with `ℰ → Γ`, that `π` operates freely, and that `U` is the
space of its orbits. This is `IsExtAction` below, for operations on sets; the coverings are in
`Folder140_2SplittingsCovering`.

* `classOf` is the map `(*)`; `classOf_eq_iff`, `mem_range_iff` give its fibres and its image,
  `smul_fixed_iff` the operation of `π^{Γ'}` on the fixed points over one point, page 140;
* `bijective_iff` is the equivalence of the conditions a) and b) of page 140;
* `stab_maximal`, `pointClass_bijective`, `pointClass_smul`, `eq_one_of_commute` are the corollary
  of page 149 on the points with a nontrivial stabiliser and the maximal partial sections. The
  hypothesis `UniqueFix` (each nontrivial partial section has exactly one fixed point in `Ũ`) is
  what the « Lemme fondamental » of page 140 gives there;
* `exists_common` answers the question d) of page 197 under the same hypothesis;
* `normalizer_eq` is a statement which begins on page 197 and which is struck out there.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 139–149, 193–198, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Splittings

open Function MulAction

variable {E Γ D U : Type*} [Group E] [Group Γ] [MulAction E D] [MulAction Γ U]

/-- The extension `ℰ` of `Γ` by `π = ker p` operates on `Ũ = D` above the operation of `Γ` on `U`,
and `π` operates simply transitively on the fibres of `q : Ũ → U`. -/
structure IsExtAction (p : E →* Γ) (q : D → U) : Prop where
  surj_p : Surjective p
  surj_q : Surjective q
  map_smul : ∀ e x, q (e • x) = p e • q x
  fibre : ∀ x y, q x = q y → ∃ n ∈ p.ker, n • x = y
  free : ∀ n ∈ p.ker, ∀ x : D, n • x = x → n = 1

variable {p : E →* Γ} {q : D → U}

/-- An operation of `Γ` which fixes `q x` lifts in exactly one way to an operation fixing `x`. -/
theorem IsExtAction.existsUnique_lift (h : IsExtAction p q) (x : D) {γ : Γ}
    (hγ : γ • q x = q x) : ∃! e, p e = γ ∧ e • x = x := by
  obtain ⟨e, rfl⟩ := h.surj_p γ
  obtain ⟨n, hn, hx⟩ := h.fibre (e • x) x (by rw [h.map_smul, hγ])
  refine ⟨n * e, ⟨by rw [map_mul, MonoidHom.mem_ker.1 hn, one_mul], by rw [mul_smul, hx]⟩, ?_⟩
  rintro f ⟨hf, hfx⟩
  have h1 : f * (n * e)⁻¹ = 1 := h.free _ (by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, MonoidHom.mem_ker.1 hn, hf, one_mul,
      mul_inv_cancel]) x (by
    rw [mul_smul, inv_smul_eq_iff.2 (by rw [mul_smul, hx] : x = (n * e) • x), hfx])
  exact mul_inv_eq_one.1 h1

/-! ### Splittings, pages 139 and 140 -/

/-- The splittings of the extension `p : ℰ → Γ`. -/
abbrev Splitting (p : E →* Γ) : Type _ := {s : Γ →* E // ∀ γ, p (s γ) = γ}

/-- Conjugation of the splittings by the elements of `π`. -/
def conjSetoid (p : E →* Γ) : Setoid (Splitting p) where
  r s t := ∃ n ∈ p.ker, ∀ γ, t.val γ = n * s.val γ * n⁻¹
  iseqv := {
    refl s := ⟨1, one_mem _, fun γ => by simp⟩
    symm := by
      rintro s t ⟨n, hn, h⟩
      exact ⟨n⁻¹, inv_mem hn, fun γ => by rw [h]; group⟩
    trans := by
      rintro s t u ⟨n, hn, h⟩ ⟨m, hm, h'⟩
      exact ⟨m * n, mul_mem hm hn, fun γ => by rw [h', h]; group⟩ }

/-- The classes of `π`-conjugation of splittings. -/
def SplitClass (p : E →* Γ) : Type _ := Quotient (conjSetoid p)

/-- The class of a splitting. -/
def Splitting.cls (s : Splitting p) : SplitClass p := Quotient.mk (conjSetoid p) s

theorem cls_eq_iff {s t : Splitting p} :
    s.cls = t.cls ↔ ∃ n ∈ p.ker, ∀ γ, t.val γ = n * s.val γ * n⁻¹ := Quotient.eq

/-- A splitting is determined by its image, so that the splittings are the subgroups `Γ'` of `ℰ`
which `p` sends isomorphically onto `Γ`, end of page 139. -/
theorem splitting_ext {s t : Splitting p} (h : s.val.range = t.val.range) : s = t := by
  refine Subtype.ext (MonoidHom.ext fun γ => ?_)
  obtain ⟨δ, hδ⟩ : s.val γ ∈ t.val.range := h ▸ ⟨γ, rfl⟩
  have h1 := congrArg p hδ
  rw [t.property, s.property] at h1
  rw [← hδ, h1]

/-- `x ∈ Ũ` is a fixed point of the subgroup `Γ'` image of `s`. -/
def Fixes (s : Splitting p) (x : D) : Prop := ∀ γ, s.val γ • x = x

/-- The splitting attached to a point `x` of `Ũ` above a fixed point of `Γ`, page 139. -/
theorem IsExtAction.exists_splitting (h : IsExtAction p q) (x : D) (hx : ∀ γ : Γ, γ • q x = q x) :
    ∃ s : Splitting p, Fixes s x := by
  choose s hs _ using fun γ => (h.existsUnique_lift x (hx γ))
  refine ⟨⟨MonoidHom.mk' s fun a b => ?_, fun γ => (hs γ).1⟩, fun γ => (hs γ).2⟩
  refine (h.existsUnique_lift x (hx (a * b))).unique (hs _) ⟨?_, ?_⟩
  · rw [map_mul, (hs a).1, (hs b).1]
  · rw [mul_smul, (hs b).2, (hs a).2]

theorem IsExtAction.fixed_of_fixes (h : IsExtAction p q) {s : Splitting p} {x : D}
    (hx : Fixes s x) (γ : Γ) : γ • q x = q x := by
  conv_lhs => rw [← s.property γ]
  rw [← h.map_smul, hx]

theorem IsExtAction.eq_of_fixes (h : IsExtAction p q) {s t : Splitting p} {x : D}
    (hs : Fixes s x) (ht : Fixes t x) : s = t :=
  Subtype.ext (MonoidHom.ext fun γ => (h.existsUnique_lift x (h.fixed_of_fixes hs γ)).unique
    ⟨s.property γ, hs γ⟩ ⟨t.property γ, ht γ⟩)

/-- **Page 139**, the map `(*)` from `U^Γ` to the classes of `π`-conjugation of splittings of
`ℰ → Γ`: choose `x̃` above `x`, and lift the operations of `Γ` so that they fix `x̃`. -/
@[montpellier "140-2, 139"]
def classOf (h : IsExtAction p q) (u : fixedPoints Γ U) : SplitClass p :=
  (h.exists_splitting (h.surj_q u.val).choose
    (by rw [(h.surj_q u.val).choose_spec]; exact u.property)).choose.cls

/-- **Pages 139–140**: the class does not depend on the choice of the point `x̃` above `x`; the
points of `U^Γ` with the class of `Γ'` are the images of the points of `Ũ^{Γ'}`. -/
@[montpellier "140-2, 140"]
theorem classOf_eq_iff (h : IsExtAction p q) (u : fixedPoints Γ U) (s : Splitting p) :
    classOf h u = s.cls ↔ ∃ x, q x = u.val ∧ Fixes s x := by
  have h1 : q (h.surj_q u.val).choose = u.val := (h.surj_q u.val).choose_spec
  have h2 := (h.exists_splitting (h.surj_q u.val).choose
    (by rw [(h.surj_q u.val).choose_spec]; exact u.property)).choose_spec
  set x := (h.surj_q u.val).choose
  set t := (h.exists_splitting x (by rw [h1]; exact u.property)).choose
  change t.cls = s.cls ↔ _
  rw [cls_eq_iff]
  constructor
  · rintro ⟨n, hn, hs⟩
    refine ⟨n • x, by rw [h.map_smul, MonoidHom.mem_ker.1 hn, one_smul, h1], fun γ => ?_⟩
    rw [hs, ← mul_smul, inv_mul_cancel_right, mul_smul, h2]
  · rintro ⟨y, hy, hs⟩
    obtain ⟨n, hn, hxy⟩ := h.fibre x y (h1.trans hy.symm)
    refine ⟨n, hn, fun γ => ?_⟩
    refine (h.existsUnique_lift y (γ := γ) (h.fixed_of_fixes hs γ)).unique
      ⟨s.property γ, hs γ⟩ ⟨?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 hn, t.property, one_mul, inv_one,
        mul_one]
    · rw [← hxy, ← mul_smul, inv_mul_cancel_right, mul_smul, h2]

/-- **Page 140**: the image of `(*)` is formed of the classes of the `Γ'` with `Ũ^{Γ'} ≠ ∅`. -/
@[montpellier "140-2, 140"]
theorem mem_range_iff (h : IsExtAction p q) (s : Splitting p) :
    s.cls ∈ Set.range (classOf h) ↔ ∃ x : D, Fixes s x := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨x, -, hx⟩ := (classOf_eq_iff h u s).1 hu
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨q x, h.fixed_of_fixes hx⟩, (classOf_eq_iff h _ s).2 ⟨x, rfl, hx⟩⟩

/-- **Page 140**: if `x̃ ∈ Ũ^{Γ'}` and `α ∈ π`, then `α x̃ ∈ Ũ^{Γ'}` if and only if `α ∈ π^{Γ'}`. -/
@[montpellier "140-2, 140"]
theorem smul_fixed_iff (h : IsExtAction p q) {s : Splitting p} {x : D} (hx : Fixes s x) {n : E}
    (hn : n ∈ p.ker) : Fixes s (n • x) ↔ ∀ γ, Commute n (s.val γ) := by
  refine forall_congr' fun γ => ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h2 : n⁻¹ * (s.val γ * n * (s.val γ)⁻¹) = 1 := by
      refine h.free _ (mul_mem (inv_mem hn) ((MonoidHom.normal_ker p).conj_mem n hn _)) x ?_
      rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 (hx γ).symm, h1, inv_smul_smul]
    have h3 := inv_mul_eq_one.1 h2
    exact (eq_mul_inv_iff_mul_eq.1 h3)
  · rw [← mul_smul, ← h1.eq, mul_smul, hx]

/-- **Page 140**: the points of `Ũ^{Γ'}` above one point `x` form a torsor under `π^{Γ'}`. -/
@[montpellier "140-2, 140"]
theorem existsUnique_torsor (h : IsExtAction p q) {s : Splitting p} {x y : D} (hx : Fixes s x)
    (hy : Fixes s y) (hxy : q x = q y) :
    ∃! n, (n ∈ p.ker ∧ ∀ γ, Commute n (s.val γ)) ∧ n • x = y := by
  obtain ⟨n, hn, rfl⟩ := h.fibre x y hxy
  refine ⟨n, ⟨⟨hn, (smul_fixed_iff h hx hn).1 hy⟩, rfl⟩, ?_⟩
  rintro m ⟨⟨hm, -⟩, hmn⟩
  have h1 := h.free (n⁻¹ * m) (mul_mem (inv_mem hn) hm) x (by rw [mul_smul, hmn, inv_smul_smul])
  exact (inv_mul_eq_one.1 h1).symm

/-- **Page 140**, equivalence of a) `(*)` is a bijection, and `π^{Γ'} = 1` for each subgroup `Γ'`
section of the extension; b) each such `Γ'` has exactly one fixed point in `Ũ`. -/
@[montpellier "140-2, 140"]
theorem bijective_iff (h : IsExtAction p q) :
    (Bijective (classOf h) ∧
      ∀ s : Splitting p, ∀ n ∈ p.ker, (∀ γ, Commute n (s.val γ)) → n = 1) ↔
    ∀ s : Splitting p, ∃! x : D, Fixes s x := by
  constructor
  · rintro ⟨hb, h1⟩ s
    obtain ⟨x, hx⟩ := (mem_range_iff h s).1 (hb.surjective _)
    refine ⟨x, hx, fun y hy => ?_⟩
    have h2 := hb.injective (((classOf_eq_iff h ⟨q x, h.fixed_of_fixes hx⟩ s).2
      ⟨x, rfl, hx⟩).trans ((classOf_eq_iff h ⟨q y, h.fixed_of_fixes hy⟩ s).2 ⟨y, rfl, hy⟩).symm)
    obtain ⟨n, ⟨hn, rfl⟩, -⟩ := existsUnique_torsor h hx hy (congrArg Subtype.val h2)
    rw [h1 s n hn.1 hn.2, one_smul]
  · intro h1
    refine ⟨⟨fun u v huv => ?_, fun c => ?_⟩, fun s n hn hc => ?_⟩
    · obtain ⟨s, hs⟩ := Quotient.exists_rep (classOf h u)
      obtain ⟨x, hxu, hx⟩ := (classOf_eq_iff h u s).1 hs.symm
      obtain ⟨y, hyv, hy⟩ := (classOf_eq_iff h v s).1 (huv.symm.trans hs.symm)
      exact Subtype.ext (hxu.symm.trans ((congrArg q ((h1 s).unique hx hy)).trans hyv))
    · obtain ⟨s, rfl⟩ := Quotient.exists_rep c
      exact (mem_range_iff h s).2 (h1 s).exists
    · obtain ⟨x, hx, hx'⟩ := h1 s
      exact h.free n hn x (hx' _ ((smul_fixed_iff h hx hn).2 hc))

/-! ### Partial sections, page 149 -/

/-- A nontrivial partial section: a subgroup of `ℰ` other than `1` on which `p` is injective. -/
def IsPartial (p : E →* Γ) (S : Subgroup E) : Prop := Disjoint S p.ker ∧ S ≠ ⊥

/-- Each nontrivial partial section has exactly one fixed point in `Ũ`. Under the hypotheses of
the corollary of page 149 this is what the « Lemme fondamental » of page 140 says. -/
def UniqueFix (p : E →* Γ) (D : Type*) [MulAction E D] : Prop :=
  ∀ S, IsPartial p S → ∃! x : D, ∀ e ∈ S, e • x = x

/-- The stabiliser of `x̃` in `ℰ` is sent isomorphically onto the stabiliser `Γ_x`. -/
theorem IsExtAction.stab (h : IsExtAction p q) (x : D) :
    Disjoint (stabilizer E x) p.ker ∧ (stabilizer E x).map p = stabilizer Γ (q x) := by
  refine ⟨Subgroup.disjoint_def.2 fun h1 h2 => h.free _ h2 x h1, Subgroup.ext fun γ => ?_⟩
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [mem_stabilizer_iff, ← h.map_smul, mem_stabilizer_iff.1 he]
  · intro hγ
    obtain ⟨e, ⟨he, hx⟩, -⟩ := h.existsUnique_lift x hγ
    exact ⟨e, hx, he⟩

theorem IsExtAction.isPartial_stab (h : IsExtAction p q) {x : D} (hx : stabilizer Γ (q x) ≠ ⊥) :
    IsPartial p (stabilizer E x) :=
  ⟨(h.stab x).1, fun h1 => hx (by rw [← (h.stab x).2, h1, Subgroup.map_bot])⟩

/-- **Page 149**, corollaire, a): the partial section attached to a point `x` with `Γ_x ≠ 1` is
maximal among the nontrivial ones. -/
@[montpellier "140-2, 149"]
theorem stab_maximal (h : IsExtAction p q) (H : UniqueFix p D) {x : D}
    (hx : stabilizer Γ (q x) ≠ ⊥) : Maximal (IsPartial p) (stabilizer E x) := by
  refine ⟨h.isPartial_stab hx, fun S hS hxS e he => ?_⟩
  obtain ⟨y, hy, -⟩ := H S hS
  rw [(H _ (h.isPartial_stab hx)).unique (fun _ h1 => h1) fun e he => hy e (hxS he)]
  exact hy e he

/-- Conjugation by the elements of `π`, on the maximal nontrivial partial sections. -/
def maxSetoid (p : E →* Γ) : Setoid {S // Maximal (IsPartial p) S} where
  r S T := ∃ n ∈ p.ker, T.val = S.val.map (MulAut.conj n).toMonoidHom
  iseqv := {
    refl S := ⟨1, one_mem _, by ext; simp⟩
    symm := by
      rintro S T ⟨n, hn, h⟩
      refine ⟨n⁻¹, inv_mem hn, ?_⟩
      rw [h, Subgroup.map_map]
      ext
      simp [mul_assoc]
    trans := by
      rintro S T V ⟨n, hn, h⟩ ⟨m, hm, h'⟩
      refine ⟨m * n, mul_mem hm hn, ?_⟩
      rw [h', h, Subgroup.map_map]
      congr 1
      ext
      simp [mul_assoc] }

/-- The classes of `π`-conjugation of maximal nontrivial partial sections. -/
def MaxClass (p : E →* Γ) : Type _ := Quotient (maxSetoid p)

/-- **Page 149**, the map from `U^! = {x ∈ U | Γ_x ≠ 1}` to the classes of `π`-conjugation of
maximal partial sections other than `1`. -/
@[montpellier "140-2, 149"]
def pointClass (h : IsExtAction p q) (H : UniqueFix p D) (u : {u : U // stabilizer Γ u ≠ ⊥}) :
    MaxClass p :=
  Quotient.mk (maxSetoid p) ⟨stabilizer E (h.surj_q u.val).choose, stab_maximal h H
    (by rw [(h.surj_q u.val).choose_spec]; exact u.property)⟩

theorem pointClass_eq_iff (h : IsExtAction p q) (H : UniqueFix p D)
    (u : {u : U // stabilizer Γ u ≠ ⊥}) (S : {S // Maximal (IsPartial p) S}) :
    pointClass h H u = Quotient.mk (maxSetoid p) S ↔
      ∃ x, q x = u.val ∧ S.val = stabilizer E x := by
  have h1 : q (h.surj_q u.val).choose = u.val := (h.surj_q u.val).choose_spec
  refine Quotient.eq.trans ?_
  change (∃ n ∈ p.ker, S.val = (stabilizer E (h.surj_q u.val).choose).map _) ↔ _
  set x := (h.surj_q u.val).choose
  constructor
  · rintro ⟨n, hn, hS⟩
    refine ⟨n • x, by rw [h.map_smul, MonoidHom.mem_ker.1 hn, one_smul, h1], ?_⟩
    rw [hS, stabilizer_smul_eq_stabilizer_map_conj]
  · rintro ⟨y, hy, hS⟩
    obtain ⟨n, hn, rfl⟩ := h.fibre x y (h1.trans hy.symm)
    exact ⟨n, hn, by rw [hS, stabilizer_smul_eq_stabilizer_map_conj]⟩

/-- **Page 149**, corollaire, b): this map is a bijection of `U^!` on the classes of maximal
partial sections other than `1`. -/
@[montpellier "140-2, 149"]
theorem pointClass_bijective (h : IsExtAction p q) (H : UniqueFix p D) :
    Bijective (pointClass h H) := by
  constructor
  · intro u v huv
    obtain ⟨S, hS⟩ := Quotient.exists_rep (pointClass h H u)
    obtain ⟨x, hxu, hx⟩ := (pointClass_eq_iff h H u S).1 hS.symm
    obtain ⟨y, hyv, hy⟩ := (pointClass_eq_iff h H v S).1 (huv.symm.trans hS.symm)
    refine Subtype.ext (hxu.symm.trans ((congrArg q ?_).trans hyv))
    exact (H _ S.property.prop).unique (fun e he => by rwa [hx] at he)
      fun e he => by rwa [hy] at he
  · intro c
    obtain ⟨S, rfl⟩ := Quotient.exists_rep c
    obtain ⟨x, hx, -⟩ := H _ S.property.prop
    have h1 : S.val ≤ stabilizer E x := hx
    have h2 : stabilizer Γ (q x) ≠ ⊥ := fun h3 => S.property.prop.2 (by
      have h4 := (h.stab x).2.trans h3
      rw [Subgroup.map_eq_bot_iff] at h4
      exact le_bot_iff.1 ((le_inf h1 (h1.trans h4)).trans (h.stab x).1.eq_bot.le))
    exact ⟨⟨q x, h2⟩, (pointClass_eq_iff h H _ S).2
      ⟨x, rfl, le_antisymm h1 (S.property.le_of_ge (h.isPartial_stab h2) h1)⟩⟩

/-- **Page 149**, N.B. in the margin: the map commutes with the operations of `Γ`. The operation of
`Γ` on the classes is induced by the conjugations by elements `e` of `ℰ`. -/
@[montpellier "140-2, 149"]
theorem pointClass_smul (h : IsExtAction p q) (H : UniqueFix p D) (e : E)
    {u v : {u : U // stabilizer Γ u ≠ ⊥}} (hv : v.val = p e • u.val)
    {S T : {S // Maximal (IsPartial p) S}} (hT : T.val = S.val.map (MulAut.conj e).toMonoidHom)
    (hS : pointClass h H u = Quotient.mk (maxSetoid p) S) :
    pointClass h H v = Quotient.mk (maxSetoid p) T := by
  obtain ⟨x, hx, h1⟩ := (pointClass_eq_iff h H u S).1 hS
  exact (pointClass_eq_iff h H v T).2 ⟨e • x, by rw [h.map_smul, hx, hv],
    by rw [hT, h1, stabilizer_smul_eq_stabilizer_map_conj]⟩

/-- **Page 149**, corollaire, c): `π^{Γ'} = 1` for a partial section `Γ'` other than `1`. -/
@[montpellier "140-2, 149"]
theorem eq_one_of_commute (h : IsExtAction p q) (H : UniqueFix p D) {S : Subgroup E}
    (hS : IsPartial p S) {n : E} (hn : n ∈ p.ker) (hc : ∀ e ∈ S, Commute n e) : n = 1 := by
  obtain ⟨x, hx, hx'⟩ := H S hS
  refine h.free n hn x (hx' _ fun e he => ?_)
  rw [← mul_smul, ← (hc e he).eq, mul_smul, hx e he]

/-- **Page 197**, question d), under the hypothesis `UniqueFix`: two partial sections `Γ'`, `Γ''`
with `Γ' ∩ Γ'' ≠ 1` are contained in one partial section `Γ'''`. No conjugation is needed. -/
@[montpellier "140-2, 197"]
theorem exists_common (h : IsExtAction p q) (H : UniqueFix p D) {S T : Subgroup E}
    (hS : IsPartial p S) (hT : IsPartial p T) (hST : S ⊓ T ≠ ⊥) :
    ∃ R, IsPartial p R ∧ S ≤ R ∧ T ≤ R := by
  obtain ⟨x, hx, -⟩ := H S hS
  obtain ⟨y, hy, -⟩ := H T hT
  have h1 : x = y := (H _ ⟨hS.1.mono_left inf_le_left, hST⟩).unique (fun e he => hx e he.1)
    fun e he => hy e he.2
  subst h1
  exact ⟨stabilizer E x, ⟨(h.stab x).1, fun h2 => hS.2 (le_bot_iff.1 (h2 ▸ hx))⟩, hx, hy⟩

/-- The normaliser of a nontrivial partial section `Γ₀` is its centraliser, if the stabilisers of
the points of `Ũ` are commutative. This is the beginning of a theorem of pages 197 and 198 on
`Aut_lac(π)⁰`, which is struck out there; the hypotheses are ours. -/
theorem normalizer_eq (H : UniqueFix p D)
    (hc : ∀ x : D, ∀ e ∈ stabilizer E x, ∀ f ∈ stabilizer E x, Commute e f) {S : Subgroup E}
    (hS : IsPartial p S) : Subgroup.normalizer (S : Set E) = Subgroup.centralizer (S : Set E) := by
  refine le_antisymm (fun g hg => ?_) (Subgroup.centralizer_le_normalizer _)
  obtain ⟨x, hx, hx'⟩ := H S hS
  have h1 : g • x = x := hx' _ fun e he => by
    have h2 := hx _ ((Subgroup.mem_normalizer_iff''.1 hg e).1 he)
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at h2
    exact h2
  exact Subgroup.mem_centralizer_iff.2 fun e he => (hc x e (hx e he) g h1).eq

end Grothendieck.Folder140_2Splittings
