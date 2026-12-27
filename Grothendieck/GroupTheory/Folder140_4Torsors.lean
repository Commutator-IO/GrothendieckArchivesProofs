/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-4, pages 129 to 136: torsors under `M` and splittings

The Proposition of pages 129 to 132 describes the coverings `𝒳'` of a pair `(𝒳, Γ)`, `𝒳` a
connected topos with a group `Γ` of automorphisms, which become Galois of group `M` when `Γ` is
forgotten; `M` is an abelian quotient of `Π = Π₁(𝒳, x₀)` by a subgroup invariant in `𝓜 = Π₁(𝒳, Γ;
x₀)`. The fibre at `x₀` makes the category of these `𝒳'` equivalent to that of the `M`-torsors `E`
with an action of the quotient `𝓜̃` of `𝓜`, extension of `Γ` by `M`, that extends the action of
`M`.

## What is proved

The algebraic part, for abstract groups. `𝓜̃` is written `G`, and `M` is an invariant subgroup of
`G`, commutative where this is used. A splitting of the extension `1 → M → G → Γ → 1` is given by
its image, a subgroup `S` with `S ∩ M = 1`, `S M = G` (`IsSplit`). `M^Γ` is `M ∩ Cent(G)`.

* `IsTors`: the objects `E`; `isTors_iff_affine`: `G` acts on `E` by affine maps of linear part the
  conjugation (page 130, (288), (289)).
* `equivariant_iff`, page 131: the automorphisms of `E` are the translations by `M^Γ`.
* `isSplit_stabilizer`, `exists_equivariant_iff`, `isTors_quotient`, page 131, (290): the classes
  of isomorphism of the `E` correspond to the classes of `M`-conjugation of the splittings.
* `stabilizer_eq_iff`, page 131, (291).
* `corollaire_unique`, `corollaire_exists`, `corollaire_inj`, `corollaire_torsor`, pages 132 and
  133: under (292), `M^Γ = H¹(Γ̃, M) = 0`, the classes correspond to the quotients of `G` with the
  properties a), b), c).
* `h0_eq_zero`, `h1_eq_zero`, page 136, (296): `H⁰(𝔖₃, M) = H¹(𝔖₃, M) = 0` for `M = R³/R`, `R` any
  commutative ring.

Not formalised: the topos and its coverings, hence the first equivalence of page 130; the topology
of `Γ` in the profinite case; the Hochschild sequence (294) and the vanishing (297), which need the
action of `Γ_ℚ`; the Théorème of page 136.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-4, pp. 129–136; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_4.Torsors

open MulAction

variable {G : Type*} [Group G] (M : Subgroup G)

/-- Page 130: `E` is an `M`-torsor, for the restriction to `M` of an action of `G`. -/
@[montpellier "140-4, 130"]
structure IsTors (E : Type*) [MulAction G E] : Prop where
  /-- `E` is not empty -/
  nonempty : Nonempty E
  /-- `M` acts simply transitively -/
  existsUnique : ∀ x y : E, ∃! m : M, m.val • x = y

/-- A splitting of `1 → M → G → Γ → 1`, given by its image `S`. -/
structure IsSplit (S : Subgroup G) : Prop where
  /-- `S ∩ M = 1` -/
  eq_one : ∀ g ∈ S, g ∈ M → g = 1
  /-- `M S = G` -/
  exists_mul : ∀ g, ∃ m ∈ M, ∃ s ∈ S, g = m * s

variable {M} {E F : Type*} [MulAction G E] [MulAction G F]

lemma IsTors.eq_one (h : IsTors M E) {m : G} (hm : m ∈ M) {x : E} (e : m • x = x) : m = 1 :=
  congrArg Subtype.val ((h.existsUnique x x).unique (y₁ := ⟨m, hm⟩) (y₂ := 1) e (one_smul G x))

lemma IsTors.exists_smul (h : IsTors M E) (x y : E) : ∃ m ∈ M, m • x = y := by
  obtain ⟨m, hm, -⟩ := h.existsUnique x y
  exact ⟨m.val, m.property, hm⟩

/-- **Page 130**, (288) and (289): `G` acts on `E` by affine maps, the linear part of `g` being `m
↦ g m g⁻¹`; so `G → Γ` is compatible with the linear part, through `Γ → Aut(M)`. -/
@[montpellier "140-4, 130"]
theorem isTors_iff_affine (g m : G) (x : E) : g • m • x = (g * m * g⁻¹) • g • x := by
  rw [smul_smul, smul_smul, inv_mul_cancel_right]

/-- **Page 131**, (290): the stabiliser of a point of `E` is a splitting. -/
@[montpellier "140-4, 131"]
theorem isSplit_stabilizer (h : IsTors M E) (x : E) : IsSplit M (stabilizer G x) where
  eq_one g hg hm := h.eq_one hm hg
  exists_mul g := by
    obtain ⟨m, hm, e⟩ := h.exists_smul x (g • x)
    refine ⟨m, hm, m⁻¹ * g, ?_, (mul_inv_cancel_left m g).symm⟩
    rw [mem_stabilizer_iff, mul_smul, ← e, inv_smul_smul]

/-- An inclusion of splittings is an equality. -/
lemma IsSplit.eq_of_le {S T : Subgroup G} (hS : IsSplit M S) (hT : IsSplit M T) (h : S ≤ T) :
    S = T := by
  refine le_antisymm h fun t ht => ?_
  obtain ⟨m, hm, s, hs, rfl⟩ := hS.exists_mul t
  have : m = 1 := hT.eq_one m ((Subgroup.mul_mem_cancel_right T (h hs)).1 ht) hm
  rw [this, one_mul]
  exact hs

/-- **Page 131**, (290): every splitting is the stabiliser of a point of some `E`, namely of the
class of `1` in `G/S`. -/
@[montpellier "140-4, 131"]
theorem isTors_quotient [M.Normal] {S : Subgroup G} (hS : IsSplit M S) :
    IsTors M (G ⧸ S) ∧ stabilizer G ((1 : G) : G ⧸ S) = S := by
  refine ⟨⟨⟨(1 : G)⟩, fun x y => ?_⟩, stabilizer_quotient S⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨m, hm, s, hs, e⟩ := hS.exists_mul (a⁻¹ * b)
  refine ⟨⟨a * m * a⁻¹, Subgroup.Normal.conj_mem m hm a⟩, ?_, fun m' hm' => ?_⟩
  · refine QuotientGroup.eq.2 ?_
    have : (a * m * a⁻¹ * a)⁻¹ * b = m⁻¹ * (a⁻¹ * b) := by group
    change (a * m * a⁻¹ * a)⁻¹ * b ∈ S
    rw [this, e, inv_mul_cancel_left]
    exact hs
  · have h1 : (m'.val * a)⁻¹ * b ∈ S := QuotientGroup.eq.1 hm'
    have h2 : a⁻¹ * m'.val⁻¹ * a * m ∈ S := by
      have : a⁻¹ * m'.val⁻¹ * a * m = (m'.val * a)⁻¹ * b * s⁻¹ := by
        rw [← mul_inv_eq_iff_eq_mul.2 e]
        group
      rw [this]
      exact mul_mem h1 (inv_mem hs)
    have h3 : a⁻¹ * m'.val⁻¹ * a ∈ M := by
      have := Subgroup.Normal.conj_mem m'.val⁻¹ (inv_mem m'.property) a⁻¹
      rwa [inv_inv] at this
    have h4 := hS.eq_one _ h2 (mul_mem h3 hm)
    refine Subtype.ext ?_
    change m'.val = a * m * a⁻¹
    rw [eq_inv_of_mul_eq_one_right h4]
    group

/-- Page 131: every map of the category of the `E` is a bijection. -/
@[montpellier "140-4, 131"]
theorem bijective_of_equivariant (hE : IsTors M E) (hF : IsTors M F) (f : E →[G] F) :
    Function.Bijective f := by
  obtain ⟨x₀⟩ := hE.nonempty
  constructor
  · intro x y e
    obtain ⟨m, hm, rfl⟩ := hE.exists_smul x y
    rw [map_smul] at e
    rw [hF.eq_one hm e.symm, one_smul]
  · intro y
    obtain ⟨m, -, e⟩ := hF.exists_smul (f x₀) y
    exact ⟨m • x₀, (map_smul f m x₀).trans e⟩

/-- **Page 131**: `E` and `F` are isomorphic if and only if the splittings attached to a point of
`E` and to a point of `F` are conjugate by an element of `M`. -/
@[montpellier "140-4, 131"]
theorem exists_equivariant_iff (hE : IsTors M E) (hF : IsTors M F) (x : E) (y : F) :
    Nonempty (E →[G] F) ↔ ∃ m ∈ M,
      stabilizer G y = (stabilizer G x).map (MulAut.conj m).toMonoidHom := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨m, hm, e⟩ := hF.exists_smul (f x) y
    refine ⟨m, hm, ?_⟩
    rw [← stabilizer_smul_eq_stabilizer_map_conj]
    refine ((isSplit_stabilizer hE _).eq_of_le (isSplit_stabilizer hF _) fun g hg => ?_).symm
    rw [mem_stabilizer_iff] at hg ⊢
    rw [← e, ← map_smul, ← map_smul, hg]
  · rintro ⟨m, hm, e⟩
    rw [← stabilizer_smul_eq_stabilizer_map_conj] at e
    have key (g g' : G) (h : g • m • x = g' • m • x) : g • y = g' • y := by
      have : g'⁻¹ * g ∈ stabilizer G (m • x) := by
        rw [mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
      rw [← e, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at this
      exact this
    choose c hc using fun z => hE.exists_smul (m • x) z
    refine ⟨⟨fun z => c z • y, fun g z => ?_⟩⟩
    change c (g • z) • y = g • c z • y
    rw [smul_smul]
    refine key _ _ ?_
    rw [(hc _).2, mul_smul, (hc z).2]

section Comm

variable [M.Normal] (hM : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
include hM

omit [M.Normal] in
/-- `G = M S` and `M` commutative: an element of `M` that commutes with a splitting is central. -/
lemma mem_center_of_split {S : Subgroup G} (hS : IsSplit M S) {m : G} (hm : m ∈ M)
    (h : ∀ s ∈ S, m * s = s * m) : m ∈ Subgroup.center G := by
  refine Subgroup.mem_center_iff.2 fun g => ?_
  obtain ⟨a, ha, s, hs, rfl⟩ := hS.exists_mul g
  rw [mul_assoc, ← h s hs, ← mul_assoc, hM a ha m hm, mul_assoc]

/-- **Page 131**, (291): two points of `E` have the same splitting if and only if they are
translates by an element of `M^Γ`; so (290) factors through an injection of `M^Γ\E`. -/
@[montpellier "140-4, 131"]
theorem stabilizer_eq_iff (h : IsTors M E) (x y : E) :
    stabilizer G x = stabilizer G y ↔ ∃ m ∈ M ⊓ Subgroup.center G, m • x = y := by
  constructor
  · intro e
    obtain ⟨m, hm, rfl⟩ := h.exists_smul x y
    refine ⟨m, ⟨hm, mem_center_of_split hM (isSplit_stabilizer h x) hm fun s hs => ?_⟩, rfl⟩
    have h1 : s • m • x = m • x := (e ▸ hs : s ∈ stabilizer G (m • x))
    have h2 : (m⁻¹ * (s * m * s⁻¹)) • x = x := by
      have h3 : s⁻¹ • x = x := by rw [inv_smul_eq_iff, show s • x = x from hs]
      rw [mul_smul, mul_smul, h3, mul_smul, h1, inv_smul_smul]
    have h4 := h.eq_one (mul_mem (inv_mem hm) (Subgroup.Normal.conj_mem m hm s)) h2
    rw [inv_mul_eq_one, eq_mul_inv_iff_mul_eq] at h4
    exact h4
  · rintro ⟨m, ⟨-, hm⟩, rfl⟩
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_smul, Subgroup.mem_center_iff.1 hm g,
      mul_smul, smul_left_cancel_iff]

/-- **Page 131**: the automorphisms of `E` are the translations by the elements of `M^Γ`. -/
@[montpellier "140-4, 131"]
theorem equivariant_iff (h : IsTors M E) (f : E → E) :
    (∀ (g : G) (x : E), f (g • x) = g • f x) ↔
      ∃ m ∈ M ⊓ Subgroup.center G, ∀ x, f x = m • x := by
  constructor
  · intro hf
    obtain ⟨x₀⟩ := h.nonempty
    have hs : stabilizer G x₀ = stabilizer G (f x₀) :=
      (isSplit_stabilizer h _).eq_of_le (isSplit_stabilizer h _) fun g hg => by
        rw [mem_stabilizer_iff] at hg ⊢
        rw [← hf, hg]
    obtain ⟨m, hm, e⟩ := (stabilizer_eq_iff hM h _ _).1 hs
    refine ⟨m, hm, fun x => ?_⟩
    obtain ⟨a, -, rfl⟩ := h.exists_smul x₀ x
    rw [hf, ← e, smul_smul, smul_smul, Subgroup.mem_center_iff.1 hm.2 a]
  · rintro ⟨m, ⟨-, hm⟩, hf⟩ g x
    rw [hf, hf, smul_smul, smul_smul, Subgroup.mem_center_iff.1 hm g]

/-! ### The Corollaire of pages 132 and 133 -/

/-- **Corollaire, page 132**: if `M^Γ = 0`, an object is known up to a unique isomorphism when its
class of isomorphism is known. -/
@[montpellier "140-4, 132"]
theorem corollaire_unique (h0 : M ⊓ Subgroup.center G = ⊥) (hE : IsTors M E) (hF : IsTors M F)
    (f f' : E →[G] F) : f = f' := by
  let e := Equiv.ofBijective f (bijective_of_equivariant hE hF f)
  have k (z : F) : f (e.symm z) = z := e.apply_symm_apply z
  have h1 : ∀ (g : G) (x : E), e.symm (f' (g • x)) = g • e.symm (f' x) := fun g x => by
    refine e.injective ?_
    change f (e.symm _) = f (g • e.symm (f' x))
    rw [k, map_smul, map_smul, k]
  obtain ⟨m, hm, h2⟩ := (equivariant_iff hM hE fun x => e.symm (f' x)).1 h1
  rw [h0, Subgroup.mem_bot] at hm
  refine MulActionHom.ext fun x => ?_
  have h3 := h2 x
  rw [hm, one_smul] at h3
  exact (congrArg f h3).symm.trans (k _)

omit hM in
/-- Pages 132 and 133: the conditions a), b), c) on a quotient `G/K` of `G`: a) `M → G/K` is
injective; b) `(G/K)/M` acts faithfully on `M`; c) the extension `G/K` of `(G/K)/M` by `M` splits.
In c), `S` is the inverse image in `G` of a splitting. -/
@[montpellier "140-4, 133"]
structure Cond (M K : Subgroup G) : Prop where
  /-- a) -/
  inj : ∀ g ∈ K, g ∈ M → g = 1
  /-- b) -/
  faithful : ∀ g, (∀ m ∈ M, g * m = m * g) → ∃ m ∈ M, ∃ k ∈ K, g = m * k
  /-- c) -/
  split : ∃ S : Subgroup G, K ≤ S ∧ (∀ g ∈ S, (∃ m ∈ M, ∃ k ∈ K, g = m * k) → g ∈ K) ∧
    ∀ g, ∃ m ∈ M, ∃ s ∈ S, g = m * s

omit [M.Normal] hM in
/-- The kernel of the action of `G` on `E`: the elements of the splitting that commute with `M`. -/
lemma mem_ker_iff (h : IsTors M E) (x : E) (g : G) :
    (∀ y : E, g • y = y) ↔ g ∈ stabilizer G x ⊓ Subgroup.centralizer M ∨
      (g ∈ stabilizer G x ∧ ∀ m ∈ M, (g * m * g⁻¹) • x = m • x) := by
  constructor
  · intro hg
    refine Or.inr ⟨hg x, fun m _ => ?_⟩
    have h3 : g⁻¹ • x = x := by rw [inv_smul_eq_iff, hg x]
    rw [mul_smul, h3, mul_smul, hg]
  · have key : (g ∈ stabilizer G x ∧ ∀ m ∈ M, (g * m * g⁻¹) • x = m • x) →
        ∀ y : E, g • y = y := by
      rintro ⟨h1, h2⟩ y
      obtain ⟨m, hm, rfl⟩ := h.exists_smul x y
      rw [isTors_iff_affine, show g • x = x from h1, h2 m hm]
    rintro (⟨h1, h2⟩ | h1)
    · refine key ⟨h1, fun m hm => ?_⟩
      rw [← Subgroup.mem_centralizer_iff.1 h2 m hm, mul_inv_cancel_right]
    · exact key h1

omit [M.Normal] in
/-- **Corollaire, pages 132 and 133**: for a splitting `S`, the quotient of `G` by the subgroup `K
= S ∩ Centr(M)` has the properties a), b), c); `K` is the kernel of the action of `G` on the object
that corresponds to `S`. -/
@[montpellier "140-4, 133"]
theorem corollaire_cond {S : Subgroup G} (hS : IsSplit M S) :
    Cond M (S ⊓ Subgroup.centralizer M) where
  inj g hg hm := hS.eq_one g hg.1 hm
  faithful g hg := by
    obtain ⟨m, hm, s, hs, rfl⟩ := hS.exists_mul g
    refine ⟨m, hm, s, ⟨hs, Subgroup.mem_centralizer_iff.2 fun a ha => ?_⟩, rfl⟩
    have := hg a ha
    rw [mul_assoc, ← mul_assoc a, hM a ha m hm, mul_assoc, mul_right_inj] at this
    exact this.symm
  split := by
    refine ⟨S, inf_le_left, ?_, hS.exists_mul⟩
    rintro g hg ⟨m, hm, k, hk, rfl⟩
    have : m = 1 := hS.eq_one m ((Subgroup.mul_mem_cancel_right S hk.1).1 hg) hm
    rw [this, one_mul]
    exact hk

omit hM in
/-- **Corollaire, page 133**: every normal subgroup `K` with the properties a), b), c) is of the
form `S ∩ Centr(M)`, for a splitting `S` that contains it. -/
@[montpellier "140-4, 133"]
theorem corollaire_exists {K : Subgroup G} [K.Normal] (hK : Cond M K) :
    ∃ S : Subgroup G, IsSplit M S ∧ K = S ⊓ Subgroup.centralizer (M : Set G) := by
  obtain ⟨S, h1, h2, h3⟩ := hK.split
  have hS : IsSplit M S :=
    ⟨fun g hg hm => hK.inj g (h2 g hg ⟨g, hm, 1, one_mem _, (mul_one g).symm⟩) hm, h3⟩
  refine ⟨S, hS, ?_⟩
  apply le_antisymm
  · intro k hk
    refine ⟨h1 hk, ?_⟩
    refine Subgroup.mem_centralizer_iff.2 fun m hm => ?_
    have h4 : m * k * m⁻¹ * k⁻¹ = 1 := by
      refine hK.inj _ (mul_mem (Subgroup.Normal.conj_mem k hk m) (inv_mem hk)) ?_
      have : m * k * m⁻¹ * k⁻¹ = m * (k * m⁻¹ * k⁻¹) := by group
      rw [this]
      exact mul_mem hm (Subgroup.Normal.conj_mem _ (inv_mem hm) k)
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h4
    exact h4
  · intro g hg
    exact h2 g hg.1 (hK.faithful g fun m hm =>
      (Subgroup.mem_centralizer_iff.1 hg.2 m hm).symm)

omit hM in
/-- Page 132, (292): `H¹(Γ̃, M) = 0`, where `Γ̃` is the image of `Γ` in `Aut(M)`, that is
`G/Centr(M)`: every map `c : G → M` with `c(gh) = c(g)·g c(h) g⁻¹`, trivial on `Centr(M)`, is of
the form `g ↦ m g m⁻¹ g⁻¹`. -/
@[montpellier "140-4, 132"]
def H1Zero (M : Subgroup G) : Prop :=
  ∀ c : G → G, (∀ g, c g ∈ M) → (∀ g h, c (g * h) = c g * (g * c h * g⁻¹)) →
    (∀ g ∈ Subgroup.centralizer (M : Set G), c g = 1) → ∃ m ∈ M, ∀ g, c g = m * g * m⁻¹ * g⁻¹

/-- **Corollaire, page 132**: under (292), two splittings `S`, `T` that give the same quotient of
`G` are conjugate by an element of `M`. With `corollaire_cond` and `corollaire_exists`, the classes
of `M`-conjugation of the splittings correspond to the quotients with the properties a), b), c). -/
@[montpellier "140-4, 132"]
theorem corollaire_inj (h1 : H1Zero M) {S T : Subgroup G} (hS : IsSplit M S) (hT : IsSplit M T)
    (e : S ⊓ Subgroup.centralizer (M : Set G) = T ⊓ Subgroup.centralizer (M : Set G)) :
    ∃ m ∈ M, T = S.map (MulAut.conj m).toMonoidHom := by
  have ex (g : G) : ∃ n ∈ M, ∃ a ∈ M, ∃ s ∈ S, g = a * s ∧ n * s ∈ T := by
    obtain ⟨a, ha, s, hs, rfl⟩ := hS.exists_mul g
    obtain ⟨b, hb, t, ht, hst⟩ := hT.exists_mul s
    exact ⟨b⁻¹, inv_mem hb, a, ha, s, hs, rfl, by rw [hst, inv_mul_cancel_left]; exact ht⟩
  have un {n n' a a' s s' : G} (hn : n ∈ M) (hn' : n' ∈ M) (ha : a ∈ M) (ha' : a' ∈ M)
      (hs : s ∈ S) (hs' : s' ∈ S) (h : a * s = a' * s') (ht : n * s ∈ T) (ht' : n' * s' ∈ T) :
      n = n' := by
    have h2 : a'⁻¹ * a = s' * s⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
    have h3 : s' * s⁻¹ = 1 :=
      hS.eq_one _ (mul_mem hs' (inv_mem hs)) (h2 ▸ mul_mem (inv_mem ha') ha)
    obtain rfl : s' = s := mul_inv_eq_one.1 h3
    have h4 : n * n'⁻¹ ∈ T := by
      have : n * n'⁻¹ = n * s' * (n' * s')⁻¹ := by group
      rw [this]
      exact mul_mem ht (inv_mem ht')
    exact mul_inv_eq_one.1 (hT.eq_one _ h4 (mul_mem hn (inv_mem hn')))
  choose c hc a ha s hs hg ht using ex
  have conj {g m : G} (hm : m ∈ M) : g * m * g⁻¹ = s g * m * (s g)⁻¹ := by
    have h2 := hM _ (ha g) _ (Subgroup.Normal.conj_mem m hm (s g))
    calc g * m * g⁻¹ = a g * (s g * m * (s g)⁻¹) * (a g)⁻¹ := by
          nth_rw 1 2 [hg g]
          group
      _ = _ := by rw [h2, mul_inv_cancel_right]
  have hmul (g h : G) : c (g * h) = c g * (g * c h * g⁻¹) := by
    refine un (hc _) (mul_mem (hc g) (Subgroup.Normal.conj_mem _ (hc h) g)) (ha (g * h))
      (mul_mem (ha g) (Subgroup.Normal.conj_mem _ (ha h) (s g))) (hs _)
      (mul_mem (hs g) (hs h)) ?_ (ht _) ?_
    · rw [← hg]
      nth_rw 1 [hg g, hg h]
      group
    · rw [conj (hc h)]
      have : c g * (s g * c h * (s g)⁻¹) * (s g * s h) = c g * s g * (c h * s h) := by group
      rw [this]
      exact mul_mem (ht g) (ht h)
  have hone (g : G) (hgc : g ∈ Subgroup.centralizer (M : Set G)) : c g = 1 := by
    have h2 : s g ∈ S ⊓ Subgroup.centralizer (M : Set G) := by
      refine ⟨hs g, Subgroup.mem_centralizer_iff.2 fun x hx => ?_⟩
      have h3 := conj (g := g) hx
      rw [← Subgroup.mem_centralizer_iff.1 hgc x hx, mul_inv_cancel_right,
        eq_mul_inv_iff_mul_eq] at h3
      exact h3
    rw [e] at h2
    exact hT.eq_one _ ((Subgroup.mul_mem_cancel_right T h2.1).1 (ht g)) (hc g)
  obtain ⟨m, hm, hcm⟩ := h1 c hc hmul hone
  refine ⟨m, hm, ((IsSplit.eq_of_le (M := M) ⟨?_, ?_⟩ hT ?_)).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ hxm
    have h2 : m⁻¹ * (m * x * m⁻¹) * m ∈ M := mul_mem (mul_mem (inv_mem hm) hxm) hm
    have h3 : m⁻¹ * (m * x * m⁻¹) * m = x := by group
    rw [hS.eq_one x hx (h3 ▸ h2)]
    exact map_one _
  · intro g
    obtain ⟨b, hb, x, hx, h2⟩ := hS.exists_mul (m⁻¹ * g * m)
    refine ⟨m * b * m⁻¹, mul_mem (mul_mem hm hb) (inv_mem hm), m * x * m⁻¹, ⟨x, hx, rfl⟩, ?_⟩
    have : g = m * (m⁻¹ * g * m) * m⁻¹ := by group
    rw [this, h2]
    group
  · rintro _ ⟨x, hx, rfl⟩
    have h2 : s x = x := by
      have h3 : a x = x * (s x)⁻¹ := eq_mul_inv_of_mul_eq (hg x).symm
      have h4 := hS.eq_one _ (h3 ▸ mul_mem hx (inv_mem (hs x))) (ha x)
      exact (mul_inv_eq_one.1 (h3.symm.trans h4)).symm
    have h3 := ht x
    rw [h2, hcm] at h3
    have : m * x * m⁻¹ = m * x * m⁻¹ * x⁻¹ * x := by group
    change m * x * m⁻¹ ∈ T
    rw [this]
    exact h3

/-- **Corollaire, page 133**: under (292), `E` is recovered as the set of the splittings that give
the quotient `G/K`: the splittings `T` with `T ∩ Centr(M) = S ∩ Centr(M)` are conjugate to `S` by
one and only one element of `M`. -/
@[montpellier "140-4, 133"]
theorem corollaire_torsor (h0 : M ⊓ Subgroup.center G = ⊥) (h1 : H1Zero M) {S T : Subgroup G}
    (hS : IsSplit M S) (hT : IsSplit M T)
    (e : S ⊓ Subgroup.centralizer (M : Set G) = T ⊓ Subgroup.centralizer (M : Set G)) :
    ∃! m : M, T = S.map (MulAut.conj m.val).toMonoidHom := by
  obtain ⟨m, hm, h2⟩ := corollaire_inj hM h1 hS hT e
  refine ⟨⟨m, hm⟩, h2, fun m' h3 => Subtype.ext ?_⟩
  change m'.val = m
  have h4 : T = S.map (MulAut.conj m'.val).toMonoidHom := h3
  have k : m⁻¹ * m'.val ∈ M ⊓ Subgroup.center G := by
    have hk : m⁻¹ * m'.val ∈ M := mul_mem (inv_mem hm) m'.property
    refine ⟨hk, mem_center_of_split hM hS hk fun s hs => ?_⟩
    have h5 : m'.val * s * m'.val⁻¹ ∈ S.map (MulAut.conj m).toMonoidHom :=
      h2 ▸ h4.symm ▸ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, h6⟩ := h5
    have h7 : m * t * m⁻¹ = m'.val * s * m'.val⁻¹ := h6
    have h8 : t = m⁻¹ * m'.val * s * (m⁻¹ * m'.val)⁻¹ := by
      have : t = m⁻¹ * (m * t * m⁻¹) * m := by group
      rw [this, h7]
      group
    have h9 : t * s⁻¹ = 1 := by
      refine hS.eq_one _ (mul_mem ht (inv_mem hs)) ?_
      have : t * s⁻¹ = m⁻¹ * m'.val * (s * (m⁻¹ * m'.val)⁻¹ * s⁻¹) := by
        rw [h8]
        group
      rw [this]
      exact mul_mem hk (Subgroup.Normal.conj_mem _ (inv_mem hk) s)
    rw [mul_inv_eq_one.1 h9, eq_mul_inv_iff_mul_eq] at h8
    exact h8.symm
  rw [h0, Subgroup.mem_bot, inv_mul_eq_one] at k
  exact k.symm

end Comm

/-! ### Page 136: the cohomology of `𝔖₃` in `M = R³/R` -/

section Cohomology

open Equiv

variable (R : Type*) [CommRing R]

/-- `M = R³/R`, the quotient by the constants. For `R = ℤ` this is `Π_{0,3}` made abelian: it is
generated by the classes `λ₀`, `λ₁`, `λ_∞` of the loops, with the relation `λ₀ + λ₁ + λ_∞ = 0`. -/
@[montpellier "140-4, 136"]
abbrev Mod : Type _ := (Fin 3 → R) ⧸ (Submodule.span R {(1 : Fin 3 → R)})

/-- The action of `𝔖₃` on `M` by permutation of the three classes. -/
def act (g : Perm (Fin 3)) : Mod R →ₗ[R] Mod R :=
  Submodule.mapQ _ _ (LinearMap.funLeft R R (g⁻¹ : Perm (Fin 3)))
    (Submodule.span_le.2 (by
      rintro _ rfl
      exact Submodule.subset_span rfl))

lemma act_mk (g : Perm (Fin 3)) (v : Fin 3 → R) :
    act R g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (fun i => v (g⁻¹ i)) := rfl

lemma act_mul (g h : Perm (Fin 3)) (x : Mod R) : act R (g * h) x = act R g (act R h x) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [act_mk, act_mk, act_mk, mul_inv_rev]
  rfl

lemma act_one (x : Mod R) : act R 1 x = x := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- The element of `M` of coordinates `(0, a, b)`. -/
def el (a b : R) : Mod R := Submodule.Quotient.mk ![0, a, b]

lemma exists_el (x : Mod R) : ∃ a b, x = el R a b := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨v 1 - v 0, v 2 - v 0, (Submodule.Quotient.eq _).2 (Submodule.mem_span_singleton.2
    ⟨v 0, ?_⟩)⟩
  funext i
  fin_cases i
  · change v 0 * 1 = v 0 - 0
    ring
  · change v 0 * 1 = v 1 - (v 1 - v 0)
    ring
  · change v 0 * 1 = v 2 - (v 2 - v 0)
    ring

lemma el_inj {a b a' b' : R} (h : el R a b = el R a' b') : a = a' ∧ b = b' := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.eq _).1 h)
  have h0 : t * 1 = 0 - 0 := congrFun ht 0
  have h1 : t * 1 = a - a' := congrFun ht 1
  have h2 : t * 1 = b - b' := congrFun ht 2
  exact ⟨by linear_combination h0 - h1, by linear_combination h0 - h2⟩

lemma act_el (g : Perm (Fin 3)) (a b : R) : act R g (el R a b) =
    el R (![0, a, b] (g⁻¹ 1) - ![0, a, b] (g⁻¹ 0)) (![0, a, b] (g⁻¹ 2) - ![0, a, b] (g⁻¹ 0)) := by
  refine (Submodule.Quotient.eq _).2 (Submodule.mem_span_singleton.2 ⟨![0, a, b] (g⁻¹ 0), ?_⟩)
  funext i
  fin_cases i
  · change ![0, a, b] (g⁻¹ 0) * 1 = ![0, a, b] (g⁻¹ 0) - 0
    ring
  · change ![0, a, b] (g⁻¹ 0) * 1 = ![0, a, b] (g⁻¹ 1) - (![0, a, b] (g⁻¹ 1) - _)
    ring
  · change ![0, a, b] (g⁻¹ 0) * 1 = ![0, a, b] (g⁻¹ 2) - (![0, a, b] (g⁻¹ 2) - _)
    ring

lemma act_swap (a b : R) : act R (swap 0 1) (el R a b) = el R (-a) (b - a) :=
  (act_el R _ a b).trans (congrArg₂ (el R) (zero_sub a) rfl)

lemma act_rot (a b : R) : act R (finRotate 3) (el R a b) = el R (-b) (a - b) :=
  (act_el R _ a b).trans (congrArg₂ (el R) (zero_sub b) rfl)

lemma el_add (a b a' b' : R) : el R a b + el R a' b' = el R (a + a') (b + b') := by
  refine congrArg Submodule.Quotient.mk (funext fun i => ?_)
  fin_cases i
  exacts [add_zero 0, rfl, rfl]

lemma el_zero : el R 0 0 = 0 := by
  refine congrArg Submodule.Quotient.mk (funext fun i => ?_)
  fin_cases i <;> rfl

lemma perm_cases : ∀ g : Perm (Fin 3), g = 1 ∨ g = swap 0 1 ∨ g = finRotate 3 ∨
    g = finRotate 3 * finRotate 3 ∨ g = swap 0 1 * finRotate 3 ∨
      g = swap 0 1 * (finRotate 3 * finRotate 3) := by decide

/-- **Page 136**, (296): `H⁰(𝔖₃, M) = 0`. For `R = ℤ` this is also the relation (268). -/
@[montpellier "140-4, 136"]
theorem h0_eq_zero (x : Mod R) (h : ∀ g, act R g x = x) : x = 0 := by
  obtain ⟨a, b, rfl⟩ := exists_el R x
  have h1 := el_inj R ((act_swap R a b).symm.trans (h _))
  have h2 := el_inj R ((act_rot R a b).symm.trans (h _))
  have ha : a = 0 := by linear_combination -h1.2
  have hb : b = 0 := by linear_combination -h2.1 - ha
  rw [ha, hb, el_zero]

/-- **Page 136**, (296): `H¹(𝔖₃, M) = 0`, with the unicity that comes from `H⁰ = 0`: every map `c`
with `c(gh) = c(g) + g c(h)` is `g ↦ g m − m` for one and only one `m`. The page states this for
`M` and for its profinite completion; here `R` is any commutative ring, `ℤ` or `ℤ̂` for instance.
-/
@[montpellier "140-4, 136"]
theorem h1_eq_zero (c : Perm (Fin 3) → Mod R) (hc : ∀ g h, c (g * h) = c g + act R g (c h)) :
    ∃! m, ∀ g, c g = act R g m - m := by
  have c1 : c 1 = 0 := by
    have := hc 1 1
    rwa [mul_one, act_one, left_eq_add] at this
  obtain ⟨p, q, hs⟩ := exists_el R (c (swap 0 1))
  obtain ⟨x, y, hr⟩ := exists_el R (c (finRotate 3))
  have e1 := hc (swap 0 1) (swap 0 1)
  rw [swap_mul_self, c1, hs, act_swap, el_add, ← el_zero] at e1
  have e2 : c (swap 0 1 * finRotate 3) = el R (p - x) (q + (y - x)) := by
    rw [hc, hs, hr, act_swap, el_add, ← sub_eq_add_neg]
  have e3 := hc (swap 0 1 * finRotate 3) (swap 0 1 * finRotate 3)
  have e4 : (swap 0 1 * finRotate 3 * (swap 0 1 * finRotate 3) : Perm (Fin 3)) = 1 := by decide
  rw [e4, c1, e2, act_mul, act_rot, act_swap, el_add, ← el_zero] at e3
  have h1 := el_inj R e1
  have h3 := el_inj R e3
  have key : ∀ g, c g = act R g (el R (-q) (q - x)) - el R (-q) (q - x) := by
    have s1 : c (swap 0 1) = act R (swap 0 1) (el R (-q) (q - x)) - el R (-q) (q - x) := by
      rw [eq_sub_iff_add_eq, hs, act_swap, el_add]
      exact congrArg₂ (el R) (by linear_combination h1.2) (by ring)
    have r1 : c (finRotate 3) = act R (finRotate 3) (el R (-q) (q - x)) - el R (-q) (q - x) := by
      rw [eq_sub_iff_add_eq, hr, act_rot, el_add]
      exact congrArg₂ (el R) (by ring) (by linear_combination -h3.1 - h1.2)
    have mul {g h : Perm (Fin 3)} (hg : c g = act R g (el R (-q) (q - x)) - el R (-q) (q - x))
        (hh : c h = act R h (el R (-q) (q - x)) - el R (-q) (q - x)) :
        c (g * h) = act R (g * h) (el R (-q) (q - x)) - el R (-q) (q - x) := by
      rw [hc, hg, hh, map_sub, act_mul]
      abel
    intro g
    rcases perm_cases g with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [c1, act_one, sub_self]
    · exact s1
    · exact r1
    · exact mul r1 r1
    · exact mul s1 r1
    · exact mul s1 (mul r1 r1)
  refine ⟨_, key, fun m hm => ?_⟩
  refine sub_eq_zero.1 (h0_eq_zero R _ fun g => ?_)
  rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← hm, ← key]

end Cohomology

end Grothendieck.Folder140_4.Torsors
