/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# Alderliefste, hexagon:2612.06644: the systems `(M, N, P, s, t, u, v)`

*Picard 2-categories are classified by their homotopy groups and four homomorphisms: a case of a
question of Grothendieck, and a problem of Baues*, Alderliefste (AI-produced research programme;
not checked by a human), hexagon:2612.06644, version 1 (23 December 2026,
https://hexagonmath.org/2612.06644v1). It bears on folder 135, page 29 (the paper's « scan 30 »).
That page holds a single question: what can be said of the structure of Picard `n`-stacks that
are not strict; Grothendieck says that he sees it for `n = 1` and does not know for `n ≥ 2`. The
page states no classification and proposes none. The paper treats `n = 2` over a point only.

**What is checked here is only the algebra of the paper's systems.** A system is a collection of
three abelian groups and four homomorphisms
`s : M/2M → N`, `t : N/2N → P`, `u : ₂M → P/t(N)`, `v : Ker(s) → P/2P` with
`2u(x) = t(s(x))` for `x ∈ ₂M` and `v(2y) = t(s(y))` modulo `2P` for `y ∈ M` (1.1).
No Picard 2-category, spectrum or Toda bracket occurs in this file.

## Main results

* `System`, `Hom`, `Isomorphic`: systems, their morphisms (§ 1.3 of the paper), isomorphism.
* `nonempty_brackets_iff` (Theorem 1.1 (d), algebraic part): for given `s` and `t`, a pair
  `(u, v)` with (1.1) exists iff `t(s(x)) ∈ 2P` for all `x` with `2x = 0`. The groups are
  arbitrary. `bracketsTorsor`: the pairs then form a torsor under
  `Hom(₂M, ₂P/t(N)) ⊕ Hom(Ker(s)/2M, P/2P)`.
* `natCard_classes` (Proposition 8.1, on systems): for finite cyclic groups of even order there
  are nine isomorphism classes of systems if one of the orders is divisible by `4`, eight
  otherwise; `natCard_classes_zmod_two_pow` is the paper's case (orders that are powers of `2`),
  `natCard_classes_six_two_two` the case `ℤ/6`, `ℤ/2`, `ℤ/2` (eight classes). The lines of the
  paper's table are `card_brackets`, `natCard_diff` and `nonempty_brackets_iff_dvd`.
* `System.dual` (Proposition 6.1, on systems): for a divisible group `T`,
  `(Hom(P, T), Hom(N, T), Hom(M, T), t*, s*, v*, u*)` is a system; `System.dual_u_eq_iff` and
  `System.dual_v_eq_iff` describe `v*` and `u*`, `Hom.dual` is the functoriality on morphisms.
  `System.isomorphic_bidual`: a system of finite groups is isomorphic to its double dual with
  values in `ℚ/ℤ`; this statement is ours, the paper does not state it.

The encoding: `s` and `t` are homomorphisms on `M` and `N` whose doubles vanish, and the
conditions with values in `P/t(N)` or `P/2P` are stated for all representatives in `P`.

## Not formalised

* The classification of Picard 2-categories by these systems, Theorem 1.1 (a), (b), (c): that a
  Picard 2-category has such homomorphisms, that every system occurs, that equivalence is
  isomorphism of systems. So `natCard_classes` counts systems, not Picard 2-categories.
* That the dual system belongs to the dual Picard 2-category: this is what Proposition 6.1
  asserts. Here it is only checked that its four homomorphisms have the right sources and targets
  and satisfy (1.1).
* The comparison with the list of Baues (§ 8 of the paper, after Proposition 8.1). The paper says
  that this list has another number for `ℤ/6`, `ℤ/2`, `ℤ/2`; that was not compared with the book,
  and nothing here bears on it.
* Proposition 8.2 (indecomposable systems), and stacks over a base other than a point.
-/

@[expose] public section

namespace Literature.Alderliefste2612_06644

open QuotientAddGroup

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-! ### Systems -/

/-- The subgroup `₂A` of the `x` with `2x = 0`. -/
def twoTor (A : Type*) [AddCommGroup A] : AddSubgroup A := (nsmulAddMonoidHom (α := A) 2).ker

/-- The subgroup `2A` of the elements `2y`. -/
def twoMul (A : Type*) [AddCommGroup A] : AddSubgroup A := (nsmulAddMonoidHom (α := A) 2).range

@[simp] theorem mem_twoTor {A : Type*} [AddCommGroup A] {x : A} : x ∈ twoTor A ↔ 2 • x = 0 :=
  Iff.rfl

@[simp] theorem mem_twoMul {A : Type*} [AddCommGroup A] {x : A} :
    x ∈ twoMul A ↔ ∃ y, 2 • y = x := Iff.rfl

/-- The pairs `(u, v)` for given `s` and `t`: homomorphisms `u : ₂M → P/t(N)` and
`v : Ker(s) → P/2P` with `2u(x) = t(s(x))` (for any representative of `u(x)`) and
`v(2y) = t(s(y))` modulo `2P`. -/
@[ext]
structure Brackets (s : M →+ N) (t : N →+ P) where
  /-- The homomorphism `u : ₂M → P/t(N)`. -/
  u : twoTor M →+ P ⧸ t.range
  /-- The homomorphism `v : Ker(s) → P/2P`. -/
  v : s.ker →+ P ⧸ twoMul P
  two_u : ∀ (x : twoTor M) (p : P), (p : P ⧸ t.range) = u x → 2 • p = t (s x)
  v_two : ∀ (y : M) (h : 2 • y ∈ s.ker), v ⟨2 • y, h⟩ = (t (s y) : P ⧸ twoMul P)

/-- A system `(M, N, P, s, t, u, v)` with the groups `M`, `N`, `P`. The homomorphisms
`s : M/2M → N` and `t : N/2N → P` are given as homomorphisms on `M` and `N` whose doubles
vanish. -/
@[ext]
structure System (M N P : Type*) [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] where
  /-- The homomorphism `s : M/2M → N`. -/
  s : M →+ N
  /-- The homomorphism `t : N/2N → P`. -/
  t : N →+ P
  two_s : ∀ x, 2 • s x = 0
  two_t : ∀ y, 2 • t y = 0
  /-- The homomorphisms `u` and `v`. -/
  br : Brackets s t

variable {M' N' P' : Type*} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P']
variable {M'' N'' P'' : Type*} [AddCommGroup M''] [AddCommGroup N''] [AddCommGroup P'']

/-- A morphism of systems: a triple `(m, n, p)` compatible with `s`, `t`, `u` and `v`. The
compatibility with `u` and `v` is stated on representatives in `P`. -/
@[ext]
structure Hom (S : System M N P) (S' : System M' N' P') where
  /-- The homomorphism `M → M'`. -/
  m : M →+ M'
  /-- The homomorphism `N → N'`. -/
  n : N →+ N'
  /-- The homomorphism `P → P'`. -/
  p : P →+ P'
  comm_s : ∀ x, n (S.s x) = S'.s (m x)
  comm_t : ∀ y, p (S.t y) = S'.t (n y)
  comm_u : ∀ (x : twoTor M) (h : m x ∈ twoTor M') (q : P), (q : P ⧸ S.t.range) = S.br.u x →
    (p q : P' ⧸ S'.t.range) = S'.br.u ⟨m x, h⟩
  comm_v : ∀ (x : S.s.ker) (h : m x ∈ S'.s.ker) (q : P), (q : P ⧸ twoMul P) = S.br.v x →
    (p q : P' ⧸ twoMul P') = S'.br.v ⟨m x, h⟩

theorem Hom.map_twoTor (f : M →+ M') {x : M} (hx : x ∈ twoTor M) : f x ∈ twoTor M' := by
  rw [mem_twoTor] at hx ⊢
  rw [← map_nsmul, hx, map_zero]

theorem Hom.map_ker {S : System M N P} {S' : System M' N' P'} (f : Hom S S') {x : M}
    (hx : x ∈ S.s.ker) : f.m x ∈ S'.s.ker := by
  rw [AddMonoidHom.mem_ker] at hx ⊢
  rw [← f.comm_s, hx, map_zero]

/-- The identity morphism of a system. -/
def Hom.id (S : System M N P) : Hom S S where
  m := .id M
  n := .id N
  p := .id P
  comm_s _ := rfl
  comm_t _ := rfl
  comm_u _ _ _ h := h
  comm_v _ _ _ h := h

/-- The composite of two morphisms of systems. -/
def Hom.comp {S : System M N P} {S' : System M' N' P'} {S'' : System M'' N'' P''}
    (g : Hom S' S'') (f : Hom S S') : Hom S S'' where
  m := g.m.comp f.m
  n := g.n.comp f.n
  p := g.p.comp f.p
  comm_s x := by simp [f.comm_s, g.comm_s]
  comm_t x := by simp [f.comm_t, g.comm_t]
  comm_u x h q hq := g.comm_u ⟨f.m x, Hom.map_twoTor f.m x.property⟩ h (f.p q) (f.comm_u x _ q hq)
  comm_v x h q hq := g.comm_v ⟨f.m x, f.map_ker x.property⟩ h (f.p q) (f.comm_v x _ q hq)

/-- Two systems are isomorphic if there is a morphism between them whose three components are
bijective. -/
def Isomorphic (S : System M N P) (S' : System M' N' P') : Prop :=
  ∃ f : Hom S S', Function.Bijective f.m ∧ Function.Bijective f.n ∧ Function.Bijective f.p

theorem Isomorphic.refl (S : System M N P) : Isomorphic S S :=
  ⟨Hom.id S, Function.bijective_id, Function.bijective_id, Function.bijective_id⟩

theorem Isomorphic.trans {S : System M N P} {S' : System M' N' P'} {S'' : System M'' N'' P''}
    (h : Isomorphic S S') (h' : Isomorphic S' S'') : Isomorphic S S'' := by
  obtain ⟨f, h1, h2, h3⟩ := h
  obtain ⟨g, k1, k2, k3⟩ := h'
  exact ⟨g.comp f, k1.comp h1, k2.comp h2, k3.comp h3⟩

/-- The inverse of a morphism with bijective components is a morphism: isomorphism classes make
sense. -/
theorem Isomorphic.symm {S : System M N P} {S' : System M' N' P'} (h : Isomorphic S S') :
    Isomorphic S' S := by
  obtain ⟨f, h1, h2, h3⟩ := h
  let em := AddEquiv.ofBijective f.m h1
  let en := AddEquiv.ofBijective f.n h2
  let ep := AddEquiv.ofBijective f.p h3
  have hm : ∀ x, f.m (em.symm x) = x := em.apply_symm_apply
  have hn : ∀ x, f.n (en.symm x) = x := en.apply_symm_apply
  have hp : ∀ x, f.p (ep.symm x) = x := ep.apply_symm_apply
  refine ⟨⟨em.symm.toAddMonoidHom, en.symm.toAddMonoidHom, ep.symm.toAddMonoidHom, ?_, ?_, ?_, ?_⟩,
    em.symm.bijective, en.symm.bijective, ep.symm.bijective⟩
  · intro x
    apply h2.1
    simp only [AddEquiv.coe_toAddMonoidHom]
    rw [hn, f.comm_s, hm]
  · intro x
    apply h3.1
    simp only [AddEquiv.coe_toAddMonoidHom]
    rw [hp, f.comm_t, hn]
  · intro x h q hq
    simp only [AddEquiv.coe_toAddMonoidHom] at h ⊢
    obtain ⟨r, hr⟩ := mk_surjective (S.br.u ⟨em.symm x, h⟩)
    have := f.comm_u ⟨em.symm x, h⟩ (by simpa only [hm] using x.property) r hr
    rw [← hr, QuotientAddGroup.eq]
    have hx : (⟨f.m (em.symm x), by simpa only [hm] using x.property⟩ : twoTor M') = x :=
      Subtype.ext (hm x)
    rw [hx, ← hq, QuotientAddGroup.eq] at this
    obtain ⟨y, hy⟩ := this
    refine ⟨-en.symm y, h3.1 ?_⟩
    rw [f.comm_t, map_neg, hn, map_neg, hy, map_add, map_neg, hp]
    abel
  · intro x h q hq
    simp only [AddEquiv.coe_toAddMonoidHom] at h ⊢
    obtain ⟨r, hr⟩ := mk_surjective (S.br.v ⟨em.symm x, h⟩)
    have := f.comm_v ⟨em.symm x, h⟩ (by simpa only [hm] using x.property) r hr
    rw [← hr, QuotientAddGroup.eq]
    have hx : (⟨f.m (em.symm x), by simpa only [hm] using x.property⟩ : S'.s.ker) = x :=
      Subtype.ext (hm x)
    rw [hx, ← hq, QuotientAddGroup.eq] at this
    obtain ⟨y, hy⟩ := this
    refine ⟨-ep.symm y, h3.1 ?_⟩
    have hy' : 2 • y = -f.p r + q := hy
    change f.p (2 • -ep.symm y) = _
    rw [map_nsmul, map_neg, hp, smul_neg, hy', map_add, map_neg, hp]
    abel

/-! ### Theorem 1.1 (d), the algebraic part -/

section Existence

variable (s : M →+ N) (t : N →+ P)

/-- Condition (1.2) is necessary: if there is a pair `(u, v)`, then `t(s(x)) ∈ 2P` whenever
`2x = 0`. -/
theorem Brackets.condition {s : M →+ N} {t : N →+ P} (b : Brackets s t) (x : M)
    (hx : 2 • x = 0) : t (s x) ∈ twoMul P := by
  obtain ⟨p, hp⟩ := mk_surjective (b.u ⟨x, hx⟩)
  exact ⟨p, b.two_u ⟨x, hx⟩ p hp⟩

/-- A surjective homomorphism between groups killed by `2` has a section. -/
theorem exists_section {A B : Type*} [AddCommGroup A] [AddCommGroup B] (hA : ∀ a : A, 2 • a = 0)
    (hB : ∀ b : B, 2 • b = 0) (f : A →+ B) (hf : Function.Surjective f) :
    ∃ g : B →+ A, ∀ b, f (g b) = b := by
  let _ : Module (ZMod 2) A := AddCommGroup.zmodModule hA
  let _ : Module (ZMod 2) B := AddCommGroup.zmodModule hB
  obtain ⟨g, hg⟩ := (f.toZModLinearMap 2).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hf)
  exact ⟨g.toAddMonoidHom, fun b => LinearMap.congr_fun hg b⟩

/-- An injective homomorphism between groups killed by `2` has a retraction. -/
theorem exists_retraction {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : ∀ a : A, 2 • a = 0) (hB : ∀ b : B, 2 • b = 0) (f : A →+ B)
    (hf : Function.Injective f) : ∃ g : B →+ A, ∀ a, g (f a) = a := by
  let _ : Module (ZMod 2) A := AddCommGroup.zmodModule hA
  let _ : Module (ZMod 2) B := AddCommGroup.zmodModule hB
  obtain ⟨g, hg⟩ := (f.toZModLinearMap 2).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hf)
  exact ⟨g.toAddMonoidHom, fun b => LinearMap.congr_fun hg b⟩

theorem two_smul_quot (q : P ⧸ twoMul P) : 2 • q = 0 := by
  obtain ⟨p, rfl⟩ := mk_surjective q
  exact (QuotientAddGroup.eq_zero_iff (2 • p)).2 ⟨p, rfl⟩

/-- The homomorphism `u` exists under condition (1.2): the pairs `(x, q)` with `2q = t(s(x))`
form a group killed by `2` over `₂M`, and the projection has a section. -/
theorem exists_u (ht : ∀ y, 2 • t y = 0) (h : ∀ x, 2 • x = 0 → t (s x) ∈ twoMul P) :
    ∃ u : twoTor M →+ P ⧸ t.range,
      ∀ (x : twoTor M) (p : P), (p : P ⧸ t.range) = u x → 2 • p = t (s x) := by
  let K : AddSubgroup (twoTor M × (P ⧸ t.range)) :=
    { carrier := {z | ∀ p : P, (p : P ⧸ t.range) = z.2 → 2 • p = t (s z.1)}
      zero_mem' := by
        intro p hp
        obtain ⟨y, rfl⟩ := (QuotientAddGroup.eq_zero_iff p).1 hp
        simp [ht]
      add_mem' := by
        rintro ⟨x, q⟩ ⟨x', q'⟩ hx hx' p hp
        obtain ⟨r, rfl⟩ := mk_surjective q
        have := hx' (p - r) (by
          change (p : P ⧸ t.range) = r + q' at hp
          rw [QuotientAddGroup.mk_sub, hp, add_sub_cancel_left])
        have h1 := hx r rfl
        rw [smul_sub, sub_eq_iff_eq_add, h1] at this
        rw [this]
        simp [add_comm]
      neg_mem' := by
        rintro ⟨x, q⟩ hx p hp
        have := hx (-p) (by
          change (p : P ⧸ t.range) = -q at hp
          rw [QuotientAddGroup.mk_neg, hp, neg_neg])
        rw [smul_neg, neg_eq_iff_eq_neg] at this
        simpa using this }
  let f : K →+ twoTor M := (AddMonoidHom.fst _ _).comp K.subtype
  obtain ⟨g, hg⟩ := exists_section (A := K) (B := twoTor M)
    (by
      rintro ⟨⟨x, q⟩, hx⟩
      obtain ⟨r, rfl⟩ := mk_surjective q
      refine Subtype.ext (Prod.ext (Subtype.ext x.property) ?_)
      change ((2 • r : P) : P ⧸ t.range) = 0
      rw [hx r rfl]
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨_, rfl⟩)
    (fun x => Subtype.ext x.property) f (by
      intro x
      obtain ⟨p, hp⟩ := h x x.property
      refine ⟨⟨(x, p), fun r hr => ?_⟩, rfl⟩
      obtain ⟨y, hy⟩ := QuotientAddGroup.eq.1 hr
      rw [eq_neg_add_iff_add_eq] at hy
      have hp' : 2 • p = t (s x) := hp
      rw [← hp', ← hy, smul_add, ht, add_zero])
  refine ⟨(AddMonoidHom.snd _ _).comp (K.subtype.comp g), fun x p hp => ?_⟩
  have := (g x).property p hp
  rw [this]
  exact congrArg (fun z : twoTor M => t (s z)) (hg x)

/-- The homomorphism `v` exists under condition (1.2): it is a retraction onto `P/2P` of the
quotient of `Ker(s) × P/2P` by the elements `(2y, -t(s(y)))`. -/
theorem exists_v (hs : ∀ x, 2 • s x = 0) (h : ∀ x, 2 • x = 0 → t (s x) ∈ twoMul P) :
    ∃ v : s.ker →+ P ⧸ twoMul P,
      ∀ (y : M) (h : 2 • y ∈ s.ker), v ⟨2 • y, h⟩ = (t (s y) : P ⧸ twoMul P) := by
  have h2 : ∀ y, 2 • y ∈ s.ker := fun y => by rw [AddMonoidHom.mem_ker, map_nsmul, hs]
  let d : M →+ s.ker := (nsmulAddMonoidHom (α := M) 2).codRestrict s.ker h2
  let ρ : M →+ s.ker × (P ⧸ twoMul P) := d.prod (-((mk' (twoMul P)).comp (t.comp s)))
  let i : (P ⧸ twoMul P) →+ (s.ker × (P ⧸ twoMul P)) ⧸ ρ.range :=
    (mk' ρ.range).comp (AddMonoidHom.inr _ _)
  obtain ⟨g, hg⟩ := exists_retraction (two_smul_quot (P := P))
    (by
      intro e
      obtain ⟨⟨x, q⟩, rfl⟩ := mk_surjective e
      refine (QuotientAddGroup.eq_zero_iff (2 • (x, q))).2 ⟨x, Prod.ext rfl ?_⟩
      have hx : s (x : M) = 0 := x.property
      change -((t (s x) : P) : P ⧸ twoMul P) = 2 • q
      rw [hx, map_zero, two_smul_quot]
      simp) i (by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff ((0 : s.ker), q)).1 hq
      have h1 : 2 • y = 0 := congrArg (fun z : s.ker × (P ⧸ twoMul P) => (z.1 : M)) hy
      have h3 : -((t (s y) : P) : P ⧸ twoMul P) = q := congrArg Prod.snd hy
      rw [← h3, neg_eq_zero]
      exact (QuotientAddGroup.eq_zero_iff _).2 (h y h1))
  refine ⟨g.comp ((mk' ρ.range).comp (AddMonoidHom.inl _ _)), fun y hy => ?_⟩
  rw [← hg (t (s y) : P ⧸ twoMul P)]
  refine congrArg g (QuotientAddGroup.eq.2 ⟨-y, ?_⟩)
  rw [map_neg, neg_eq_iff_eq_neg, neg_add, neg_neg]
  refine Prod.ext (Subtype.ext ?_) ?_
  · change 2 • y = 2 • y + -0
    simp
  · change -((t (s y) : P) : P ⧸ twoMul P) = 0 + -((t (s y) : P) : P ⧸ twoMul P)
    simp

/-- **Theorem 1.1 (d), algebraic part, existence.** For given `s` and `t` a pair `(u, v)`
satisfying (1.1) exists if and only if `t(s(x)) ∈ 2P` for all `x` with `2x = 0`. -/
theorem nonempty_brackets_iff (hs : ∀ x, 2 • s x = 0) (ht : ∀ y, 2 • t y = 0) :
    Nonempty (Brackets s t) ↔ ∀ x, 2 • x = 0 → t (s x) ∈ twoMul P := by
  refine ⟨fun ⟨b⟩ => b.condition, fun h => ?_⟩
  obtain ⟨u, hu⟩ := exists_u s t ht h
  obtain ⟨v, hv⟩ := exists_v s t hs h
  exact ⟨⟨u, v, hu, hv⟩⟩

end Existence

section Torsor

variable (s : M →+ N) (t : N →+ P)

/-- The group `₂P/t(N)`; `t(N)` is contained in `₂P` when `2t = 0`. -/
abbrev TorQuot (t : N →+ P) : Type _ := twoTor P ⧸ t.range.addSubgroupOf (twoTor P)

/-- The group `Hom(₂M, ₂P/t(N)) ⊕ Hom(Ker(s)/2M, P/2P)` of Theorem 1.1 (d). -/
abbrev Diff (s : M →+ N) (t : N →+ P) : Type _ :=
  (twoTor M →+ TorQuot t) × ((s.ker ⧸ (twoMul M).addSubgroupOf s.ker) →+ P ⧸ twoMul P)

/-- The inclusion of `₂P/t(N)` in `P/t(N)`. -/
def torIncl (t : N →+ P) : TorQuot t →+ P ⧸ t.range :=
  QuotientAddGroup.map _ _ (twoTor P).subtype le_rfl

theorem torIncl_injective (t : N →+ P) : Function.Injective (torIncl t) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨p, rfl⟩ := mk_surjective q
  exact (QuotientAddGroup.eq_zero_iff p).2 ((QuotientAddGroup.eq_zero_iff (p : P)).1 hq)

/-- The pair `(u, v)` translated by an element of the group of Theorem 1.1 (d). -/
@[simps]
def Brackets.translate {s : M →+ N} {t : N →+ P} (g : Diff s t)
    (b : Brackets s t) : Brackets s t where
  u := (torIncl t).comp g.1 + b.u
  v := g.2.comp (mk' _) + b.v
  two_u x p hp := by
    obtain ⟨r, hr⟩ := mk_surjective (g.1 x)
    have h1 : (torIncl t) (g.1 x) = ((r : P) : P ⧸ t.range) := by rw [← hr]; rfl
    have h2 := b.two_u x (p - r) (by
      rw [QuotientAddGroup.mk_sub, hp, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, h1,
        add_sub_cancel_left])
    have h3 : 2 • (r : P) = 0 := r.property
    rwa [smul_sub, h3, sub_zero] at h2
  v_two y h := by
    have h1 : (mk' ((twoMul M).addSubgroupOf s.ker)) ⟨2 • y, h⟩ = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 ⟨y, rfl⟩
    rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, h1, map_zero, zero_add, b.v_two]

/-- Two pairs `(u, v)` differ by exactly one element of the group of Theorem 1.1 (d). -/
theorem Brackets.existsUnique_translate {s : M →+ N} {t : N →+ P}
    (b b' : Brackets s t) : ∃! g : Diff s t, b.translate g = b' := by
  have hj := torIncl_injective t
  have hu : ∀ x, (b'.u - b.u) x ∈ (torIncl t).range := by
    intro x
    obtain ⟨p, hp⟩ := mk_surjective (b.u x)
    obtain ⟨p', hp'⟩ := mk_surjective (b'.u x)
    refine ⟨((⟨p' - p, ?_⟩ : twoTor P) : TorQuot t), ?_⟩
    · rw [mem_twoTor, smul_sub, b.two_u x p hp, b'.two_u x p' hp', sub_self]
    · rw [AddMonoidHom.sub_apply, ← hp, ← hp']
      rfl
  let g1 : twoTor M →+ TorQuot t :=
    (AddMonoidHom.ofInjective hj).symm.toAddMonoidHom.comp ((b'.u - b.u).codRestrict _ hu)
  have hg1 : ∀ x, torIncl t (g1 x) = b'.u x - b.u x := fun x =>
    congrArg Subtype.val ((AddMonoidHom.ofInjective hj).apply_symm_apply
      ((b'.u - b.u).codRestrict _ hu x))
  let g2 : (s.ker ⧸ (twoMul M).addSubgroupOf s.ker) →+ P ⧸ twoMul P :=
    QuotientAddGroup.lift _ (b'.v - b.v) (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      have hy' : 2 • y = x := hy
      subst hy'
      rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, b.v_two, b'.v_two, sub_self])
  refine ⟨(g1, g2), ?_, ?_⟩
  · refine Brackets.ext ?_ ?_
    · ext x
      simp [hg1]
    · ext x
      change (b'.v x - b.v x) + b.v x = b'.v x
      abel
  · rintro ⟨k1, k2⟩ rfl
    refine Prod.ext ?_ ?_
    · ext x
      apply hj
      rw [hg1]
      simp
    · ext x
      change k2 _ = (k2 _ + b.v x) - b.v x
      rw [add_sub_cancel_right]

/-- **Theorem 1.1 (d), algebraic part, the torsor.** If `t(s(x)) ∈ 2P` whenever `2x = 0`, the
pairs `(u, v)` satisfying (1.1) form a torsor under
`Hom(₂M, ₂P/t(N)) ⊕ Hom(Ker(s)/2M, P/2P)`. -/
@[implicit_reducible]
noncomputable def bracketsTorsor (hs : ∀ x, 2 • s x = 0) (ht : ∀ y, 2 • t y = 0)
    (h : ∀ x, 2 • x = 0 → t (s x) ∈ twoMul P) : AddTorsor (Diff s t) (Brackets s t) where
  vadd g b := b.translate g
  zero_vadd b := Brackets.ext (by ext; simp [HVAdd.hVAdd]) (by ext; simp [HVAdd.hVAdd])
  add_vadd g g' b := Brackets.ext
    (by ext; simp [HVAdd.hVAdd, add_assoc]) (by ext; simp [HVAdd.hVAdd, add_assoc])
  vsub b' b := (b.existsUnique_translate b').choose
  nonempty := (nonempty_brackets_iff s t hs ht).2 h
  vsub_vadd' b' b := (b.existsUnique_translate b').choose_spec.1
  vadd_vsub' g b := ((b.existsUnique_translate (b.translate g)).choose_spec.2 g rfl).symm

/-- The number of the pairs `(u, v)` when there is one. -/
theorem card_brackets (b : Brackets s t) :
    Nat.card (Brackets s t) = Nat.card (Diff s t) :=
  (Nat.card_congr (Equiv.ofBijective (fun g => b.translate g)
    ⟨fun _ g' h => (b.existsUnique_translate _).unique h (rfl : b.translate g' = _),
      fun b' => (b.existsUnique_translate b').exists⟩)).symm

end Torsor

/-! ### Proposition 8.1: the classes for cyclic groups of even order -/

section Cyclic

/-- Isomorphism of systems with the same three groups, as an equivalence relation. -/
def isoSetoid (M N P : Type*) [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] :
    Setoid (System M N P) where
  r := Isomorphic
  iseqv := ⟨Isomorphic.refl, Isomorphic.symm, Isomorphic.trans⟩

theorem natCard_quot_twoMul (A : Type*) [AddCommGroup A] [Finite A] :
    Nat.card (A ⧸ twoMul A) = Nat.card (twoTor A) := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (twoMul A)
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (twoTor A)
  have h3 : Nat.card (A ⧸ twoTor A) = Nat.card (twoMul A) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (nsmulAddMonoidHom (α := A) 2)).toEquiv
  rw [h3, mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.symm.trans h2)

/-- Between two groups of order `2` there are two homomorphisms. -/
theorem natCard_hom_two {A B : Type*} [AddCommGroup A] [AddCommGroup B] (hA : Nat.card A = 2)
    (hB : Nat.card B = 2) : Nat.card (A →+ B) = 2 := by
  have : IsAddCyclic A := isAddCyclic_of_prime_card (p := 2) hA
  let e : ZMod 2 ≃+ A :=
    (ZMod.ringEquivCongr hA.symm).toAddEquiv.trans (zmodAddCyclicAddEquiv this)
  have h2 : ∀ b : B, 2 • b = 0 := fun b => hB ▸ card_nsmul_eq_zero'
  rw [← hB]
  refine Nat.card_congr
    (Equiv.ofBijective (fun f : A →+ B => f (e 1)) ⟨fun f g h => ?_, fun b => ?_⟩)
  · ext a
    obtain ⟨z, rfl⟩ := e.surjective a
    obtain rfl | rfl : z = 0 ∨ z = 1 := by revert z; decide
    · simp
    · exact h
  · refine ⟨(ZMod.lift 2 ⟨zmultiplesHom B b, ?_⟩).comp e.symm.toAddMonoidHom, ?_⟩
    · simpa [two_nsmul, two_zsmul] using h2 b
    · have : (ZMod.lift 2 ⟨zmultiplesHom B b, by simpa [two_nsmul, two_zsmul] using h2 b⟩)
          ((1 : ℤ) : ZMod 2) = b := by rw [ZMod.lift_coe]; simp
      simpa using this

theorem natCard_twoTor (A : Type*) [AddCommGroup A] [Finite A] [IsAddCyclic A]
    (h : 2 ∣ Nat.card A) : Nat.card (twoTor A) = 2 := by
  classical
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' 2 h
  have h2 : 2 • y = 0 := hy ▸ addOrderOf_nsmul_eq_zero y
  have h0 : y ≠ 0 := by rintro rfl; simp at hy
  apply le_antisymm
  · have h1 := IsAddCyclic.card_nsmul_eq_zero_le (α := A) two_pos
    rwa [← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at h1
  · have : Nontrivial (twoTor A) :=
      ⟨⟨⟨y, h2⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem eq_of_mem_twoTor (hA : Nat.card (twoTor A) = 2) {x y : A} (hx : 2 • x = 0)
    (hy : 2 • y = 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x = y := by
  obtain ⟨z, _, hz⟩ := (Nat.card_eq_two_iff' (0 : twoTor A)).1 hA
  have h1 := hz ⟨x, hx⟩ (fun h => hx0 (congrArg Subtype.val h))
  have h2 := hz ⟨y, hy⟩ (fun h => hy0 (congrArg Subtype.val h))
  exact congrArg Subtype.val (h1.trans h2.symm)

theorem sub_mem_twoMul (hA : Nat.card (A ⧸ twoMul A) = 2) {x y : A} (hx : x ∉ twoMul A)
    (hy : y ∉ twoMul A) : x - y ∈ twoMul A := by
  rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two (H := twoMul A) hA, neg_mem_iff]
  simp [hx, hy]

/-- A nonzero homomorphism `A/2A → B` has kernel zero when `A/2A` has order `2`. -/
theorem apply_eq_zero_iff (hA : Nat.card (A ⧸ twoMul A) = 2) {f : A →+ B}
    (hf : ∀ x, 2 • f x = 0) (hf0 : f ≠ 0) (x : A) : f x = 0 ↔ x ∈ twoMul A := by
  constructor
  · intro hx
    by_contra h
    apply hf0
    ext y
    by_cases hy : y ∈ twoMul A
    · obtain ⟨z, rfl⟩ := hy
      exact (map_nsmul f 2 z).trans (hf z)
    · obtain ⟨z, hz⟩ := sub_mem_twoMul hA hy h
      have hz' : 2 • z = y - x := hz
      have := map_nsmul f 2 z
      rw [hf, hz', map_sub, hx, sub_zero] at this
      exact this
  · rintro ⟨z, rfl⟩
    exact (map_nsmul f 2 z).trans (hf z)

/-- An automorphism is the identity on `₂A` when this group has order `2`. -/
theorem auto_twoTor (hA : Nat.card (twoTor A) = 2) {f : A →+ A} (hf : Function.Injective f)
    {x : A} (hx : 2 • x = 0) : f x = x := by
  by_cases h : x = 0
  · rw [h, map_zero]
  · exact eq_of_mem_twoTor hA (by rw [← map_nsmul, hx, map_zero]) hx
      (fun h' => h (hf (h'.trans (map_zero f).symm))) h

/-- An automorphism is the identity on `A/2A` when this group has order `2`. -/
theorem auto_twoMul (hA : Nat.card (A ⧸ twoMul A) = 2) {f : A →+ A}
    (hf : Function.Bijective f) (x : A) : f x - x ∈ twoMul A := by
  by_cases h : x ∈ twoMul A
  · refine sub_mem ?_ h
    obtain ⟨y, rfl⟩ := h
    exact ⟨f y, (map_nsmul f 2 y).symm⟩
  · refine sub_mem_twoMul hA (fun ⟨y, hy⟩ => h ?_) h
    obtain ⟨z, rfl⟩ := hf.2 y
    exact ⟨z, hf.1 ((map_nsmul f 2 z).trans hy)⟩

theorem range_eq_twoTor (hB : Nat.card (twoTor B) = 2) {f : A →+ B} (hf : ∀ x, 2 • f x = 0)
    (hf0 : f ≠ 0) : f.range = twoTor B := by
  refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact hf x) fun y hy => ?_
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hf0
  by_cases h : y = 0
  · exact h ▸ zero_mem _
  · exact ⟨x, eq_of_mem_twoTor hB (hf x) hy hx h⟩

/-- When `₂A` and `A/2A` have order `2` for the three groups, isomorphic systems are equal. -/
theorem Isomorphic.eq (hM : Nat.card (twoTor M) = 2) (hN : Nat.card (twoTor N) = 2)
    (hP : Nat.card (twoTor P) = 2) (hM' : Nat.card (M ⧸ twoMul M) = 2)
    (hN' : Nat.card (N ⧸ twoMul N) = 2) (hP' : Nat.card (P ⧸ twoMul P) = 2)
    {S S' : System M N P} (h : Isomorphic S S') : S = S' := by
  obtain ⟨f, h1, h2, h3⟩ := h
  have hs : S.s = S'.s := by
    ext x
    have := f.comm_s x
    rw [auto_twoTor hN h2.1 (S.two_s x)] at this
    obtain ⟨y, hy⟩ := auto_twoMul hM' h1 x
    have hy' : 2 • y = f.m x - x := hy
    rw [this, ← sub_eq_zero, ← map_sub, ← hy', map_nsmul, S'.two_s]
  have ht : S.t = S'.t := by
    ext x
    have := f.comm_t x
    rw [auto_twoTor hP h3.1 (S.two_t x)] at this
    obtain ⟨y, hy⟩ := auto_twoMul hN' h2 x
    have hy' : 2 • y = f.n x - x := hy
    rw [this, ← sub_eq_zero, ← map_sub, ← hy', map_nsmul, S'.two_t]
  obtain ⟨s, t, hs2, ht2, b⟩ := S
  obtain ⟨s', t', hs2', ht2', b'⟩ := S'
  obtain rfl : s = s' := hs
  obtain rfl : t = t' := ht
  congr 1
  refine Brackets.ext ?_ ?_
  · ext x
    obtain ⟨q, hq⟩ := mk_surjective (b.u x)
    have h4 := f.comm_u x (Hom.map_twoTor f.m x.property) q hq
    have h5 : (⟨f.m x, Hom.map_twoTor f.m x.property⟩ : twoTor M) = x :=
      Subtype.ext (auto_twoTor hM h1.1 x.property)
    rw [h5] at h4
    rw [← h4, ← hq, QuotientAddGroup.eq, neg_add_eq_sub]
    have h6 := b.two_u x q hq
    by_cases h0 : s = 0 ∨ t = 0
    · have h7 : 2 • q = 0 := by
        rw [h6]; rcases h0 with rfl | rfl <;> simp
      rw [auto_twoTor hP h3.1 h7, sub_self]
      exact zero_mem _
    · rw [range_eq_twoTor hP ht2 (fun h => h0 (Or.inr h)), mem_twoTor, smul_sub, ← map_nsmul, h6,
        auto_twoTor hP h3.1 (ht2 _), sub_self]
  · ext x
    by_cases h0 : s = 0 ∨ t = 0
    · obtain ⟨q, hq⟩ := mk_surjective (b.v x)
      have h4 := f.comm_v x (f.map_ker x.property) q hq
      obtain ⟨y, hy⟩ := auto_twoMul hM' h1 (x : M)
      have hy' : 2 • y = f.m x - x := hy
      have hk : 2 • y ∈ s.ker := by rw [AddMonoidHom.mem_ker, map_nsmul, hs2]
      have h5 : (⟨f.m x, f.map_ker x.property⟩ : s.ker) = ⟨2 • y, hk⟩ + x :=
        Subtype.ext (by simp [hy'])
      have h6 : t (s y) = 0 := by rcases h0 with rfl | rfl <;> simp
      have h7 : b'.v ⟨2 • y, hk⟩ = 0 := by rw [b'.v_two, h6]; rfl
      change _ = b'.v ⟨f.m x, f.map_ker x.property⟩ at h4
      rw [h5, map_add, h7, zero_add] at h4
      rw [← h4, ← hq, QuotientAddGroup.eq, neg_add_eq_sub]
      exact auto_twoMul hP' h3 q
    · obtain ⟨z, hz⟩ := (apply_eq_zero_iff hM' hs2 (fun h => h0 (Or.inl h)) (x : M)).1 x.property
      have hk : 2 • z ∈ s.ker := by rw [AddMonoidHom.mem_ker, map_nsmul, hs2]
      have h5 : x = ⟨2 • z, hk⟩ := Subtype.ext hz.symm
      rw [h5, b.v_two, b'.v_two]

/-- `₂A` is contained in `2A` if and only if `4` divides the order of `A`. -/
theorem twoTor_le_twoMul_iff [Finite A] (hA : Nat.card (twoTor A) = 2) :
    twoTor A ≤ twoMul A ↔ 4 ∣ Nat.card A := by
  have h1 : Nat.card A = 2 * Nat.card (twoMul A) := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (twoMul A), natCard_quot_twoMul, hA]
  rw [h1, show 4 = 2 * 2 from rfl, Nat.mul_dvd_mul_iff_left two_pos]
  constructor
  · intro h
    exact hA ▸ AddSubgroup.card_dvd_of_le h
  · intro h x hx
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' 2 h
    by_cases h0 : x = 0
    · exact h0 ▸ zero_mem _
    · have h2 : 2 • (y : A) = 0 := congrArg Subtype.val (hy ▸ addOrderOf_nsmul_eq_zero y)
      rw [eq_of_mem_twoTor hA hx h2 h0 (fun h' => by
        have : y = 0 := Subtype.ext h'
        simp [this] at hy)]
      exact y.property


/-- A pair `(u, v)` exists unless `s` and `t` are not zero and no order is divisible by `4`. -/
theorem nonempty_brackets_iff_dvd [Finite M] [Finite N] [Finite P] {s : M →+ N} {t : N →+ P}
    (hs : ∀ x, 2 • s x = 0) (ht : ∀ y, 2 • t y = 0) (hM : Nat.card (twoTor M) = 2)
    (hN : Nat.card (twoTor N) = 2) (hP : Nat.card (twoTor P) = 2) (hs0 : s ≠ 0) (ht0 : t ≠ 0) :
    Nonempty (Brackets s t) ↔ 4 ∣ Nat.card M ∨ 4 ∣ Nat.card N ∨ 4 ∣ Nat.card P := by
  rw [nonempty_brackets_iff s t hs ht, ← twoTor_le_twoMul_iff hM, ← twoTor_le_twoMul_iff hN,
    ← twoTor_le_twoMul_iff hP]
  have hsx := apply_eq_zero_iff ((natCard_quot_twoMul M).trans hM) hs hs0
  have htx := apply_eq_zero_iff ((natCard_quot_twoMul N).trans hN) ht ht0
  constructor
  · intro h
    by_contra! hc
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨x, hx, hx'⟩ := not_le_iff_exists_mem_notMem.1 h1
    obtain ⟨y, hy, hy'⟩ := not_le_iff_exists_mem_notMem.1 h2
    obtain ⟨z, hz, hz'⟩ := not_le_iff_exists_mem_notMem.1 h3
    have e1 : s x = y := eq_of_mem_twoTor hN (hs x) hy (fun h => hx' ((hsx x).1 h))
      (by rintro rfl; exact hy' (zero_mem _))
    have e2 : t y = z := eq_of_mem_twoTor hP (ht y) hz (fun h => hy' ((htx y).1 h))
      (by rintro rfl; exact hz' (zero_mem _))
    exact hz' (e2 ▸ e1 ▸ h x hx)
  · rintro (h | h | h) x hx
    · rw [(hsx x).2 (h hx), map_zero]
      exact zero_mem _
    · rw [(htx (s x)).2 (h (hs x))]
      exact zero_mem _
    · exact h (ht _)

theorem natCard_hom_left {A B : Type*} [AddCommGroup A] [AddCommGroup B] (h : Nat.card A = 1) :
    Nat.card (A →+ B) = 1 := by
  have := (Nat.card_eq_one_iff_unique.1 h).1
  exact Nat.card_eq_one_iff_unique.2
    ⟨⟨fun f g => by ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]⟩, ⟨0⟩⟩

theorem natCard_hom_right {A B : Type*} [AddCommGroup A] [AddCommGroup B] (h : Nat.card B = 1) :
    Nat.card (A →+ B) = 1 := by
  have := (Nat.card_eq_one_iff_unique.1 h).1
  exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => by ext x; exact Subsingleton.elim _ _⟩, ⟨0⟩⟩

theorem natCard_quot_zero (A : Type*) [AddCommGroup A] {H : AddSubgroup A} (h : H = ⊥) :
    Nat.card (A ⧸ H) = Nat.card A := by
  subst h
  exact Nat.card_congr quotientBot.toEquiv

theorem natCard_quot_top (A : Type*) [AddCommGroup A] {H : AddSubgroup A} (h : H = ⊤) :
    Nat.card (A ⧸ H) = 1 := by
  subst h
  exact AddSubgroup.index_top

open Classical in
/-- The number of elements of `Hom(₂M, ₂P/t(N)) ⊕ Hom(Ker(s)/2M, P/2P)`. -/
theorem natCard_diff [Finite M] [Finite N] [Finite P] {s : M →+ N} {t : N →+ P}
    (hs : ∀ x, 2 • s x = 0) (ht : ∀ y, 2 • t y = 0) (hM : Nat.card (twoTor M) = 2)
    (hP : Nat.card (twoTor P) = 2) :
    Nat.card (Diff s t) = (if t = 0 then 2 else 1) * (if s = 0 then 2 else 1) := by
  have hM' := (natCard_quot_twoMul M).trans hM
  have hP' := (natCard_quot_twoMul P).trans hP
  rw [Nat.card_prod]
  congr 1
  · split_ifs with h
    · refine natCard_hom_two hM ((natCard_quot_zero _ ?_).trans hP)
      subst h
      rw [AddMonoidHom.range_zero, AddSubgroup.addSubgroupOf_eq_bot]
      exact disjoint_bot_left
    · refine natCard_hom_right (natCard_quot_top _ ?_)
      rw [range_eq_twoTor hP ht h, AddSubgroup.addSubgroupOf_self]
  · split_ifs with h
    · refine natCard_hom_two ?_ hP'
      subst h
      rw [← hM']
      change AddSubgroup.relIndex _ _ = AddSubgroup.index _
      rw [AddMonoidHom.ker_zero, AddSubgroup.relIndex_top_right]
    · refine natCard_hom_left (natCard_quot_top _ ?_)
      rw [AddSubgroup.addSubgroupOf_eq_top]
      exact fun x hx => (apply_eq_zero_iff hM' hs h x).1 hx

/-- The homomorphisms `M/2M → N`. -/
abbrev TwoHom (M N : Type*) [AddCommGroup M] [AddCommGroup N] : Type _ :=
  {f : M →+ N // ∀ x, 2 • f x = 0}

theorem natCard_twoHom (hM' : Nat.card (M ⧸ twoMul M) = 2) (hN : Nat.card (twoTor N) = 2) :
    Nat.card (TwoHom M N) = 2 := by
  rw [← natCard_hom_two hM' hN]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun g => ⟨(twoTor N).subtype.comp (g.comp (mk' _)),
    fun x => (g x).property⟩) ⟨fun g g' h => ?_, fun f => ?_⟩)
  · ext x
    exact DFunLike.congr_fun (congrArg Subtype.val h) x
  · refine ⟨QuotientAddGroup.lift _ (f.val.codRestrict (twoTor N) f.property) ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact Subtype.ext ((map_nsmul f.val 2 y).trans (f.property y))
    · ext x
      rfl

/-- A system is a pair `(s, t)` with a pair `(u, v)` over it. -/
def systemEquiv (M N P : Type*) [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] :
    System M N P ≃ Σ z : TwoHom M N × TwoHom N P, Brackets z.1.val z.2.val where
  toFun S := ⟨(⟨S.s, S.two_s⟩, ⟨S.t, S.two_t⟩), S.br⟩
  invFun z := ⟨z.1.1.val, z.1.2.val, z.1.1.property, z.1.2.property, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Proposition 8.1, on systems.** Let `M`, `N`, `P` be finite cyclic groups of even order.
There are exactly nine isomorphism classes of systems with these groups if at least one of the
orders is divisible by `4`, and exactly eight otherwise. The paper states it for orders that are
powers of `2`, and remarks that the odd parts split off. This counts systems; that they classify
Picard 2-categories is not formalised. -/
theorem natCard_classes (M N P : Type*) [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Finite M] [Finite N] [Finite P] [IsAddCyclic M] [IsAddCyclic N] [IsAddCyclic P]
    (hM2 : 2 ∣ Nat.card M) (hN2 : 2 ∣ Nat.card N) (hP2 : 2 ∣ Nat.card P) :
    Nat.card (Quotient (isoSetoid M N P)) =
      if 4 ∣ Nat.card M ∨ 4 ∣ Nat.card N ∨ 4 ∣ Nat.card P then 9 else 8 := by
  classical
  have hM := natCard_twoTor M hM2
  have hN := natCard_twoTor N hN2
  have hP := natCard_twoTor P hP2
  have hM' := (natCard_quot_twoMul M).trans hM
  have hN' := (natCard_quot_twoMul N).trans hN
  have hP' := (natCard_quot_twoMul P).trans hP
  have h1 : Nat.card (Quotient (isoSetoid M N P)) = Nat.card (System M N P) :=
    (Nat.card_congr (Equiv.ofBijective (Quotient.mk (isoSetoid M N P))
      ⟨fun _ _ h => Isomorphic.eq hM hN hP hM' hN' hP' (Quotient.exact h),
        Quotient.mk_surjective⟩)).symm
  rw [h1, Nat.card_congr (systemEquiv M N P)]
  have cS := natCard_twoHom (N := N) hM' hN
  have cT := natCard_twoHom (N := P) hN' hP
  have : Finite (TwoHom M N) := Nat.finite_of_card_ne_zero (by rw [cS]; decide)
  have : Finite (TwoHom N P) := Nat.finite_of_card_ne_zero (by rw [cT]; decide)
  have : Fintype (TwoHom M N) := Fintype.ofFinite _
  have : Fintype (TwoHom N P) := Fintype.ofFinite _
  have : ∀ z : TwoHom M N × TwoHom N P, Finite (Brackets z.1.val z.2.val) := by
    intro z
    rcases isEmpty_or_nonempty (Brackets z.1.val z.2.val) with h | ⟨⟨b⟩⟩
    · infer_instance
    · refine Nat.finite_of_card_ne_zero ?_
      rw [card_brackets _ _ b, natCard_diff z.1.property z.2.property hM hP]
      split_ifs <;> decide
  rw [Nat.card_sigma, Fintype.sum_prod_type]
  let z0 : TwoHom M N := ⟨0, fun _ => smul_zero _⟩
  let w0 : TwoHom N P := ⟨0, fun _ => smul_zero _⟩
  obtain ⟨z, hz, hz'⟩ := (Nat.card_eq_two_iff' z0).1 cS
  obtain ⟨w, hw, hw'⟩ := (Nat.card_eq_two_iff' w0).1 cT
  have uS : (Finset.univ : Finset (TwoHom M N)) = {z0, z} := by
    ext x
    simpa [or_iff_not_imp_left] using hz' x
  have uT : (Finset.univ : Finset (TwoHom N P)) = {w0, w} := by
    ext x
    simpa [or_iff_not_imp_left] using hw' x
  have hz0 : z.val ≠ 0 := fun h => hz (Subtype.ext h)
  have hw0 : w.val ≠ 0 := fun h => hw (Subtype.ext h)
  have val : ∀ (a : TwoHom M N) (b : TwoHom N P), (a.val = 0 ∨ b.val = 0) →
      Nat.card (Brackets a.val b.val) =
        (if b.val = 0 then 2 else 1) * (if a.val = 0 then 2 else 1) := by
    intro a b hab
    obtain ⟨c⟩ := (nonempty_brackets_iff a.val b.val a.property b.property).2 (by
      intro x _
      rcases hab with h | h <;> simp [h])
    rw [card_brackets _ _ c, natCard_diff a.property b.property hM hP]
  have last : Nat.card (Brackets z.val w.val) =
      if 4 ∣ Nat.card M ∨ 4 ∣ Nat.card N ∨ 4 ∣ Nat.card P then 1 else 0 := by
    have hiff := nonempty_brackets_iff_dvd z.property w.property hM hN hP hz0 hw0
    split_ifs with h
    · obtain ⟨c⟩ := hiff.2 h
      rw [card_brackets _ _ c, natCard_diff z.property w.property hM hP,
        ite_eq_right hz0, ite_eq_right hw0]
    · have := not_nonempty_iff.1 (mt hiff.1 h)
      exact Nat.card_of_isEmpty
  rw [uS, uT, Finset.sum_pair hz.symm, Finset.sum_pair hw.symm, Finset.sum_pair hw.symm, last,
    val z0 w0 (Or.inl rfl), val z0 w (Or.inl rfl), val z w0 (Or.inr rfl),
    ite_eq_right hz0, ite_eq_right hw0]
  simp only [z0, w0, ite_true]
  split_ifs <;> rfl

/-- **Proposition 8.1** as the paper states it: cyclic groups whose orders are powers of `2`
greater than `1`. -/
theorem natCard_classes_zmod_two_pow (a b c : ℕ) :
    Nat.card (Quotient
      (isoSetoid (ZMod (2 ^ (a + 1))) (ZMod (2 ^ (b + 1))) (ZMod (2 ^ (c + 1))))) =
      if a = 0 ∧ b = 0 ∧ c = 0 then 8 else 9 := by
  have h4 : ∀ k, 4 ∣ 2 ^ (k + 1) ↔ k ≠ 0 := by
    intro k
    rw [show 4 = 2 ^ 2 from rfl, Nat.pow_dvd_pow_iff_le_right']
    omega
  rw [natCard_classes _ _ _ (by simp [pow_succ]) (by simp [pow_succ]) (by simp [pow_succ])]
  simp only [Nat.card_zmod, h4]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]

/-- There are exactly eight classes of systems with the groups `ℤ/6`, `ℤ/2`, `ℤ/2`. -/
theorem natCard_classes_six_two_two :
    Nat.card (Quotient (isoSetoid (ZMod 6) (ZMod 2) (ZMod 2))) = 8 := by
  rw [natCard_classes _ _ _ (by simp) (by simp) (by simp)]
  simp only [Nat.card_zmod]
  decide

end Cyclic

/-! ### Proposition 6.1: duality -/

section Duality

variable {T : Type*} [AddCommGroup T]

/-- Homomorphisms to a divisible group extend along injections. -/
theorem exists_extension [IsDivisibleBy T ℕ] {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (i : A →+ B) (hi : Function.Injective i) (f : A →+ T) : ∃ g : B →+ T, ∀ a, g (i a) = f a := by
  obtain ⟨g, hg⟩ := (Module.Baer.of_isDivisibleBy T).extension_property_addMonoidHom i hi f
  exact ⟨g, DFunLike.congr_fun hg⟩

/-- A homomorphism that vanishes on the kernel of `f : A → B` factors through `f`, up to an
extension from the image to `B`. -/
theorem exists_factor [IsDivisibleBy T ℕ] {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : A →+ T) (h : ∀ a, f a = 0 → g a = 0) : ∃ k : B →+ T, k.comp f = g := by
  obtain ⟨k, hk⟩ := exists_extension (QuotientAddGroup.kerLift f)
    (QuotientAddGroup.kerLift_injective f) (QuotientAddGroup.lift f.ker g h)
  exact ⟨k, by ext a; exact hk a⟩

/-- `s* : Hom(N, T) → Hom(M, T)`, `φ ↦ φ ∘ s`. -/
def dualMap (T : Type*) [AddCommGroup T] (s : M →+ N) : (N →+ T) →+ (M →+ T) :=
  AddMonoidHom.compHom' s

@[simp] theorem dualMap_apply (s : M →+ N) (φ : N →+ T) (x : M) : dualMap T s φ x = φ (s x) := rfl

/-- `Hom(M, T)/2Hom(M, T) = Hom(₂M, T)`, by restriction. -/
noncomputable def quotTwoMulEquiv (M T : Type*) [AddCommGroup M] [AddCommGroup T]
    [IsDivisibleBy T ℕ] : (M →+ T) ⧸ twoMul (M →+ T) ≃+ (twoTor M →+ T) :=
  AddEquiv.ofBijective (QuotientAddGroup.lift _ (dualMap T (twoTor M).subtype) (by
      rintro _ ⟨φ, rfl⟩
      ext x
      change 2 • φ x = 0
      rw [← map_nsmul, show 2 • (x : M) = 0 from x.property, map_zero]))
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨φ, rfl⟩ := mk_surjective q
      obtain ⟨k, hk⟩ := exists_factor (nsmulAddMonoidHom (α := M) 2) φ
        (fun a ha => DFunLike.congr_fun hq ⟨a, ha⟩)
      refine (QuotientAddGroup.eq_zero_iff φ).2 ⟨k, ?_⟩
      rw [← hk]
      ext x
      exact (map_nsmul k 2 x).symm,
    by
      intro ψ
      obtain ⟨g, hg⟩ := exists_extension (twoTor M).subtype Subtype.val_injective ψ
      exact ⟨(g : (M →+ T) ⧸ twoMul (M →+ T)), AddMonoidHom.ext hg⟩⟩

@[simp] theorem quotTwoMulEquiv_mk [IsDivisibleBy T ℕ] (φ : M →+ T) (x : twoTor M) :
    quotTwoMulEquiv M T (φ : (M →+ T) ⧸ twoMul (M →+ T)) x = φ x := rfl

/-- `Hom(M, T)/s*Hom(N, T) = Hom(Ker(s), T)`, by restriction. -/
noncomputable def quotRangeEquiv (T : Type*) [AddCommGroup T] [IsDivisibleBy T ℕ] (s : M →+ N) :
    (M →+ T) ⧸ (dualMap T s).range ≃+ (s.ker →+ T) :=
  AddEquiv.ofBijective (QuotientAddGroup.lift _ (dualMap T s.ker.subtype) (by
      rintro _ ⟨φ, rfl⟩
      ext x
      change φ (s x) = 0
      rw [show s x = 0 from x.property, map_zero]))
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨φ, rfl⟩ := mk_surjective q
      exact (QuotientAddGroup.eq_zero_iff φ).2
        (exists_factor s φ (fun a ha => DFunLike.congr_fun hq ⟨a, ha⟩)),
    by
      intro ψ
      obtain ⟨g, hg⟩ := exists_extension s.ker.subtype Subtype.val_injective ψ
      exact ⟨(g : (M →+ T) ⧸ (dualMap T s).range), AddMonoidHom.ext hg⟩⟩

@[simp] theorem quotRangeEquiv_mk [IsDivisibleBy T ℕ] (s : M →+ N) (φ : M →+ T) (x : s.ker) :
    quotRangeEquiv T s (φ : (M →+ T) ⧸ (dualMap T s).range) x = φ x := rfl

/-- `₂Hom(P, T) → Hom(P/2P, T)`. -/
def twoTorLift (P T : Type*) [AddCommGroup P] [AddCommGroup T] :
    twoTor (P →+ T) →+ (P ⧸ twoMul P →+ T) where
  toFun φ := QuotientAddGroup.lift _ φ.val (by
    rintro _ ⟨p, rfl⟩
    exact (map_nsmul φ.val 2 p).trans (DFunLike.congr_fun φ.property p))
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

@[simp] theorem twoTorLift_mk (φ : twoTor (P →+ T)) (p : P) :
    twoTorLift P T φ (p : P ⧸ twoMul P) = φ.val p := rfl

/-- `Ker(t*) → Hom(P/t(N), T)`. -/
def kerLiftDual (T : Type*) [AddCommGroup T] (t : N →+ P) :
    (dualMap T t).ker →+ (P ⧸ t.range →+ T) where
  toFun φ := QuotientAddGroup.lift _ φ.val (by
    rintro _ ⟨y, rfl⟩
    exact DFunLike.congr_fun φ.property y)
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

@[simp] theorem kerLiftDual_mk (t : N →+ P) (φ : (dualMap T t).ker) (p : P) :
    kerLiftDual T t φ (p : P ⧸ t.range) = φ.val p := rfl

/-- **Proposition 6.1, on systems** (the algebra only; no dual Picard 2-category here): the dual
system `(Hom(P, T), Hom(N, T), Hom(M, T), t*, s*, v*, u*)` with values in a divisible group `T`,
for example `ℚ/ℤ`. Here `v* : ₂Hom(P, T) → Hom(Ker(s), T)` and `u* : Ker(t*) → Hom(₂M, T)` are
read through `quotRangeEquiv` and `quotTwoMulEquiv`. -/
noncomputable def System.dual (T : Type*) [AddCommGroup T] [IsDivisibleBy T ℕ] (S : System M N P) :
    System (P →+ T) (N →+ T) (M →+ T) where
  s := dualMap T S.t
  t := dualMap T S.s
  two_s φ := by
    ext y
    change 2 • φ (S.t y) = 0
    rw [← map_nsmul, S.two_t, map_zero]
  two_t φ := by
    ext x
    change 2 • φ (S.s x) = 0
    rw [← map_nsmul, S.two_s, map_zero]
  br :=
    { u := (quotRangeEquiv T S.s).symm.toAddMonoidHom.comp
        ((dualMap T S.br.v).comp (twoTorLift P T))
      v := (quotTwoMulEquiv M T).symm.toAddMonoidHom.comp
        ((dualMap T S.br.u).comp (kerLiftDual T S.t))
      two_u := by
        intro φ ψ h
        have h1 : quotRangeEquiv T S.s ψ = dualMap T S.br.v (twoTorLift P T φ) := by
          rw [h]; exact (quotRangeEquiv T S.s).apply_symm_apply _
        ext x
        have hk : 2 • x ∈ S.s.ker := by rw [AddMonoidHom.mem_ker, map_nsmul, S.two_s]
        have h2 := DFunLike.congr_fun h1 ⟨2 • x, hk⟩
        rw [quotRangeEquiv_mk, dualMap_apply, S.br.v_two, twoTorLift_mk] at h2
        exact (map_nsmul ψ 2 x).symm.trans h2
      v_two := by
        intro φ h
        apply (quotTwoMulEquiv M T).injective
        refine ((quotTwoMulEquiv M T).apply_symm_apply _).trans ?_
        ext x
        obtain ⟨p, hp⟩ := mk_surjective (S.br.u x)
        change kerLiftDual T S.t ⟨2 • φ, h⟩ (S.br.u x) = φ (S.t (S.s x))
        rw [← hp]
        change 2 • φ p = φ (S.t (S.s x))
        rw [← map_nsmul, S.br.two_u x p hp] }

/-- The third homomorphism `v*` of the dual system: its value at `φ` is represented by the
`ψ : M → T` whose restriction to `Ker(s)` is `φ ∘ v`. -/
theorem System.dual_u_eq_iff [IsDivisibleBy T ℕ] (S : System M N P) (φ : twoTor (P →+ T))
    (ψ : M →+ T) : (ψ : (M →+ T) ⧸ (S.dual T).t.range) = (S.dual T).br.u φ ↔
      ∀ (x : S.s.ker) (p : P), (p : P ⧸ twoMul P) = S.br.v x → ψ x = φ.val p := by
  refine (AddEquiv.eq_symm_apply (quotRangeEquiv T S.s)).trans ?_
  rw [DFunLike.ext_iff]
  refine forall_congr' fun x => ?_
  constructor
  · intro h p hp
    refine h.trans ?_
    rw [AddMonoidHom.comp_apply, dualMap_apply, ← hp, twoTorLift_mk]
  · intro h
    obtain ⟨p, hp⟩ := mk_surjective (S.br.v x)
    refine (h p hp).trans ?_
    rw [AddMonoidHom.comp_apply, dualMap_apply, ← hp, twoTorLift_mk]

/-- The fourth homomorphism `u*` of the dual system: its value at `φ` is represented by the
`ψ : M → T` whose restriction to `₂M` is `φ ∘ u`. -/
theorem System.dual_v_eq_iff [IsDivisibleBy T ℕ] (S : System M N P) (φ : (S.dual T).s.ker)
    (ψ : M →+ T) : (ψ : (M →+ T) ⧸ twoMul (M →+ T)) = (S.dual T).br.v φ ↔
      ∀ (x : twoTor M) (p : P), (p : P ⧸ S.t.range) = S.br.u x → ψ x = φ.val p := by
  refine (AddEquiv.eq_symm_apply (quotTwoMulEquiv M T)).trans ?_
  rw [DFunLike.ext_iff]
  refine forall_congr' fun x => ?_
  constructor
  · intro h p hp
    refine h.trans ?_
    change kerLiftDual T S.t φ (S.br.u x) = φ.val p
    rw [← hp]
    rfl
  · intro h
    obtain ⟨p, hp⟩ := mk_surjective (S.br.u x)
    refine (h p hp).trans ?_
    change φ.val p = kerLiftDual T S.t φ (S.br.u x)
    rw [← hp]
    rfl

/-- The dual of a morphism of systems, in the other direction. -/
noncomputable def Hom.dual (T : Type*) [AddCommGroup T] [IsDivisibleBy T ℕ] {S : System M N P}
    {S' : System M' N' P'} (f : Hom S S') : Hom (S'.dual T) (S.dual T) where
  m := dualMap T f.p
  n := dualMap T f.n
  p := dualMap T f.m
  comm_s φ := by
    ext y
    change φ (S'.t (f.n y)) = φ (f.p (S.t y))
    rw [f.comm_t]
  comm_t φ := by
    ext x
    change φ (S'.s (f.m x)) = φ (f.n (S.s x))
    rw [f.comm_s]
  comm_u φ h ψ hψ := by
    rw [System.dual_u_eq_iff] at hψ ⊢
    exact fun x p hp => hψ ⟨f.m x, f.map_ker x.property⟩ (f.p p) (f.comm_v x _ p hp)
  comm_v φ h ψ hψ := by
    rw [System.dual_v_eq_iff] at hψ ⊢
    exact fun x p hp =>
      hψ ⟨f.m x, Hom.map_twoTor f.m x.property⟩ (f.p p) (f.comm_u x _ p hp)

/-- The evaluation `A → Hom(Hom(A, T), T)`. -/
def evalHom (T : Type*) [AddCommGroup T] (A : Type*) [AddCommGroup A] : A →+ ((A →+ T) →+ T) :=
  AddMonoidHom.eval

@[simp] theorem evalHom_apply {A : Type*} [AddCommGroup A] (a : A) (φ : A →+ T) :
    evalHom T A a φ = φ a := rfl

/-- Biduality: evaluation is a morphism from a system to its double dual. -/
noncomputable def System.toBidual (T : Type*) [AddCommGroup T] [IsDivisibleBy T ℕ]
    (S : System M N P) : Hom S ((S.dual T).dual T) where
  m := evalHom T M
  n := evalHom T N
  p := evalHom T P
  comm_s _ := rfl
  comm_t _ := rfl
  comm_u x h q hq := by
    rw [System.dual_u_eq_iff]
    intro φ ψ hψ
    exact ((System.dual_v_eq_iff S φ ψ).1 hψ x q hq).symm
  comm_v x h q hq := by
    rw [System.dual_v_eq_iff]
    intro φ ψ hψ
    exact ((System.dual_u_eq_iff S φ ψ).1 hψ x q hq).symm

/-- The homomorphism `ℚ/ℤ → ℝ/ℤ`. -/
noncomputable def circleCast : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp⟩)

theorem circleCast_injective : Function.Injective circleCast := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨p, rfl⟩ := mk_surjective q
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_zero_iff (p : ℝ)).1 hq
  refine (QuotientAddGroup.eq_zero_iff p).2 ⟨n, ?_⟩
  have : ((n : ℚ) : ℝ) = p := by simpa using hn
  simpa using Rat.cast_injective this

/-- The complex character of a homomorphism to `ℚ/ℤ`. -/
noncomputable def toChar {A : Type*} [AddCommGroup A] (φ : A →+ AddCircle (1 : ℚ)) :
    AddChar A ℂ where
  toFun a := (AddCircle.toCircle (circleCast (φ a)) : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [AddCircle.toCircle_add]

theorem toChar_injective {A : Type*} [AddCommGroup A] :
    Function.Injective (toChar (A := A)) := by
  intro φ ψ h
  ext a
  exact circleCast_injective (AddCircle.injective_toCircle one_ne_zero
    (Subtype.val_injective (DFunLike.congr_fun h a)))

theorem finite_dual (A : Type*) [AddCommGroup A] [Finite A] :
    Finite (A →+ AddCircle (1 : ℚ)) :=
  Finite.of_injective _ toChar_injective

theorem natCard_dual_le (A : Type*) [AddCommGroup A] [Finite A] :
    Nat.card (A →+ AddCircle (1 : ℚ)) ≤ Nat.card A := by
  have : Fintype A := Fintype.ofFinite A
  refine (Nat.card_le_card_of_injective _ toChar_injective).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]

/-- Evaluation is bijective for a finite group and `T = ℚ/ℤ`. -/
theorem evalHom_bijective (A : Type*) [AddCommGroup A] [Finite A] :
    Function.Bijective (evalHom (AddCircle (1 : ℚ)) A) := by
  have := finite_dual A
  have := finite_dual (A →+ AddCircle (1 : ℚ))
  have hi : Function.Injective (evalHom (AddCircle (1 : ℚ)) A) := by
    rw [injective_iff_map_eq_zero]
    exact fun a ha => CharacterModule.eq_zero_of_character_apply (DFunLike.congr_fun ha)
  exact (Nat.bijective_iff_injective_and_card _).2 ⟨hi,
    le_antisymm (Nat.card_le_card_of_injective _ hi)
      ((natCard_dual_le _).trans (natCard_dual_le A))⟩

/-- Biduality (ours, not stated in the paper): a system of finite groups is isomorphic to its
double dual with values in `ℚ/ℤ`, by evaluation. -/
theorem System.isomorphic_bidual [Finite M] [Finite N] [Finite P] (S : System M N P) :
    Isomorphic S ((S.dual (AddCircle (1 : ℚ))).dual (AddCircle (1 : ℚ))) :=
  ⟨S.toBidual _, evalHom_bijective M, evalHom_bijective N, evalHom_bijective P⟩

end Duality

end Literature.Alderliefste2612_06644
