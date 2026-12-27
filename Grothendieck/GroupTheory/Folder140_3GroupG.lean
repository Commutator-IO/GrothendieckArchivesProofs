/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-3, pages 501 to 540: the groups `G_{ρ,σ}` and `M⁰_{ρ,σ}`

A group `𝒢` is given with two elements `ρ`, `σ`. The pages set `ε₀ = σ⁻¹ρ`, `ε₁ = ρσ⁻¹`, `L₀` and
`L₁` the subgroups they generate, `B_{ρ,σ}` the group of the automorphisms of `𝒢` that preserve the
conjugacy classes of `ρ` and of `σ` and normalise `L₀`, and construct `G_{ρ,σ}`, the quotient of
the semi-direct product `B_{ρ,σ}·𝒢` by `L₀`.

## What is proved

* `mem_L1_iff_map`, page 501, (6); `phi_mem_Sig`, `phi_injective`, page 502, (9).
* `G`, `iC`, `iB`, `ker_iC`, `iB_injective`, `iC_eq_iB`, page 504, (14) to (18); `exact_B`,
  `exact_G`, page 505, (19) and (20).
* `theoreme_p508`: under the hypothesis (10), `(u, a, b) ↦ (u a⁻¹, u b⁻¹)` is a bijection of
  `B_{ρ,σ} × Z_ρ × Z_σ` on the set (29); `corollaire_p509`: it induces the bijection (38);
  `theoreme_eff`, `corollaire_eff`: pages 514 and 515, the same without (10) b), for the effective
  pairs.
* `exact_Zrho`, `exact_Zsigma`, `exact_Gam`, `exact_SGam`, `exact_M_Gam`, `exact_M_G`, `exact_M`,
  `exact_SM_M`, pages 508 to 513: the epimorphisms `δ_ρ`, `δ_σ` and the exact sequences.
* `SM0`, `cu`, `ca`, `cb`, `cU`, page 511, (49), and `bijOn_SM`, `act_U`, pages 513 and 514, (54),
  (55), (59).
* `Hom.Effective`, `Hom.effective_iff`, page 516; `Hom.theoreme_p517`, `Hom.corollaire_p517`.
* `normalizer_sigma`, `normalizer_rho`, `notMem_centralizer_iff`, pages 539 and 540; `lemme_p533`,
  `loops_iff`, pages 532 and 533.

## Conventions, and what is not done

The pages take `𝒢` discrete or profinite, at choice. Here `𝒢` is a group without topology, and two
data stand for the topology: a subgroup `A` of `Aut 𝒢` that contains the inner automorphisms (all
of `Aut 𝒢` in the discrete case, the bicontinuous automorphisms in the profinite case), and `L₀`,
any subgroup that contains `ε₀` (the subgroup, or the closed subgroup, that it generates). The
topology of `G_{ρ,σ}` is not treated. Part a) of the hypothesis (10) enters only through its
consequence, that an automorphism in `A` is determined by its values at `ρ` and `σ`.

As on pages 505 and 507, the injectivity (18) of `𝒢 → G_{ρ,σ}` is a hypothesis where it is used.

For the Théorème of page 517 the source of the homomorphism is, on the page, the group
`M'^~_{0,3}`, extension of `Γ'^~_ℚ` by `Ĝ⁺_{0,3}`. Here it is the group `S₀M⁰` of any source datum,
whose elements are given with the invariants `α`, `β`, `f`, as in the margin of the page. The
groups `M'^~_{0,3}` and `Γ'^~_ℚ` are not constructed, and the passage to the quotient of `S₀M⁰`
that the page uses, where `α` and `β` have to be chosen, is not treated.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 500–540; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3.GroupG

/-! ### Exact sequences of fibre products (ours) -/

section Pull

variable {H K P Q Γ : Type*} [Group H] [Group K] [Group P] [Group Q] [Group Γ]

/-- `1 → P → H → Γ → 1` is exact. -/
structure ShortExact (k : P →* H) (f : H →* Γ) : Prop where
  /-- exactness at `P` -/
  inj : Function.Injective k
  /-- exactness at `H` -/
  range_eq : k.range = f.ker
  /-- exactness at `Γ` -/
  surj : Function.Surjective f

lemma ShortExact.map_eq_one {k : P →* H} {f : H →* Γ} (h : ShortExact k f) (p : P) :
    f (k p) = 1 := by
  have : k p ∈ f.ker := h.range_eq ▸ ⟨p, rfl⟩
  exact this

lemma ShortExact.exists_eq {k : P →* H} {f : H →* Γ} (h : ShortExact k f) {x : H} (hx : f x = 1) :
    ∃ p, k p = x := by
  have : x ∈ k.range := h.range_eq ▸ hx
  exact this

/-- The fibre product `H ×_Γ K`. -/
def Pull (f : H →* Γ) (g : K →* Γ) : Subgroup (H × K) where
  carrier := {p | f p.1 = g p.2}
  one_mem' := by
    change f 1 = g 1
    rw [map_one, map_one]
  mul_mem' {p q} (hp : f p.1 = g p.2) (hq : f q.1 = g q.2) := by
    change f (p.1 * q.1) = g (p.2 * q.2)
    rw [map_mul, map_mul, hp, hq]
  inv_mem' {p} (hp : f p.1 = g p.2) := by
    change f p.1⁻¹ = g p.2⁻¹
    rw [map_inv, map_inv, hp]

variable (f : H →* Γ) (g : K →* Γ)

/-- The first projection of `H ×_Γ K`. -/
def pullFst : Pull f g →* H := (MonoidHom.fst H K).comp (Pull f g).subtype

/-- The second projection of `H ×_Γ K`. -/
def pullSnd : Pull f g →* K := (MonoidHom.snd H K).comp (Pull f g).subtype

/-- The projection `H ×_Γ K → Γ`. -/
def pullHom : Pull f g →* Γ := f.comp (pullFst f g)

variable {f g} {k : P →* H} {l : Q →* K}

/-- `q ↦ (1, q)`, from the kernel of `K → Γ` to `H ×_Γ K`. -/
def pullInr (h : ShortExact l g) : Q →* Pull f g where
  toFun q := ⟨(1, l q), by
    change f 1 = g (l q)
    rw [map_one, h.map_eq_one]⟩
  map_one' := Subtype.ext (Prod.ext rfl (map_one l))
  map_mul' q q' := Subtype.ext (Prod.ext (one_mul 1).symm (map_mul l q q'))

/-- `p ↦ (p, 1)`, from the kernel of `H → Γ` to `H ×_Γ K`. -/
def pullInl (h : ShortExact k f) : P →* Pull f g where
  toFun p := ⟨(k p, 1), by
    change f (k p) = g 1
    rw [map_one, h.map_eq_one]⟩
  map_one' := Subtype.ext (Prod.ext (map_one k) rfl)
  map_mul' q q' := Subtype.ext (Prod.ext (map_mul k q q') (one_mul 1).symm)

/-- `(p, q) ↦ (p, q)`, from the product of the two kernels to `H ×_Γ K`. -/
def pullIn (h : ShortExact k f) (h' : ShortExact l g) : P × Q →* Pull f g where
  toFun p := ⟨(k p.1, l p.2), by
    change f (k p.1) = g (l p.2)
    rw [h.map_eq_one, h'.map_eq_one]⟩
  map_one' := Subtype.ext (Prod.ext (map_one k) (map_one l))
  map_mul' p q := Subtype.ext (Prod.ext (map_mul k _ _) (map_mul l _ _))

/-- `1 → Q → H ×_Γ K → H → 1`. -/
theorem exact_pullFst (h : ShortExact l g) : ShortExact (pullInr (f := f) h) (pullFst f g) where
  inj q q' e := h.inj (congrArg (fun p : Pull f g => p.val.2) e)
  range_eq := by
    ext ⟨⟨x, y⟩, hxy⟩
    constructor
    · rintro ⟨q, e⟩
      exact (congrArg (fun p : Pull f g => p.val.1) e).symm
    · intro (hx : x = 1)
      subst hx
      obtain ⟨q, hq⟩ := h.exists_eq (x := y) (by
        rw [← (show f 1 = g y from hxy), map_one])
      exact ⟨q, Subtype.ext (Prod.ext rfl hq)⟩
  surj x := by
    obtain ⟨y, hy⟩ := h.surj (f x)
    exact ⟨⟨(x, y), hy.symm⟩, rfl⟩

/-- `1 → P → H ×_Γ K → K → 1`. -/
theorem exact_pullSnd (h : ShortExact k f) : ShortExact (pullInl (g := g) h) (pullSnd f g) where
  inj q q' e := h.inj (congrArg (fun p : Pull f g => p.val.1) e)
  range_eq := by
    ext ⟨⟨x, y⟩, hxy⟩
    constructor
    · rintro ⟨q, e⟩
      exact (congrArg (fun p : Pull f g => p.val.2) e).symm
    · intro (hy : y = 1)
      subst hy
      obtain ⟨q, hq⟩ := h.exists_eq (x := x) (by
        rw [show f x = g 1 from hxy, map_one])
      exact ⟨q, Subtype.ext (Prod.ext hq rfl)⟩
  surj y := by
    obtain ⟨x, hx⟩ := h.surj (g y)
    exact ⟨⟨(x, y), hx⟩, rfl⟩

/-- `1 → P × Q → H ×_Γ K → Γ → 1`. -/
theorem exact_pull (h : ShortExact k f) (h' : ShortExact l g) :
    ShortExact (pullIn h h') (pullHom f g) where
  inj p q e := Prod.ext (h.inj (congrArg (fun p : Pull f g => p.val.1) e))
    (h'.inj (congrArg (fun p : Pull f g => p.val.2) e))
  range_eq := by
    ext ⟨⟨x, y⟩, hxy⟩
    constructor
    · rintro ⟨q, e⟩
      change f x = 1
      rw [← show k q.1 = x from congrArg (fun p : Pull f g => p.val.1) e, h.map_eq_one]
    · intro (hx : f x = 1)
      obtain ⟨p, hp⟩ := h.exists_eq hx
      obtain ⟨q, hq⟩ := h'.exists_eq (x := y) (by rw [← show f x = g y from hxy, hx])
      exact ⟨(p, q), Subtype.ext (Prod.ext hp hq)⟩
  surj c := by
    obtain ⟨x, hx⟩ := h.surj c
    obtain ⟨y, hy⟩ := h'.surj c
    exact ⟨⟨(x, y), hx.trans hy.symm⟩, hx⟩

end Pull

/-! ### The data, and the group `B_{ρ,σ}` -/

/-- The data of page 501: a group `𝒢` and two elements `ρ`, `σ`. For the topology see the header:
`A` is the group of the automorphisms considered, and `L₀` stands for the subgroup, or closed
subgroup, generated by `ε₀ = σ⁻¹ρ`. -/
@[montpellier "140-3, 501"]
structure Datum (C : Type*) [Group C] where
  /-- the automorphisms considered -/
  A : Subgroup (MulAut C)
  conj_mem : ∀ c, MulAut.conj c ∈ A
  /-- the element `ρ` -/
  ρ : C
  /-- the element `σ` -/
  σ : C
  /-- the subgroup `L₀` -/
  L0 : Subgroup C
  eps_mem : σ⁻¹ * ρ ∈ L0

namespace Datum

variable {C : Type*} [Group C] (D : Datum C)

/-- `L₁ = ρ(L₀)`. -/
@[montpellier "140-3, 501"]
def L1 : Subgroup C := D.L0.map (MulAut.conj D.ρ).toMonoidHom

lemma mem_L1 {x : C} : x ∈ D.L1 ↔ D.ρ⁻¹ * x * D.ρ ∈ D.L0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : D.ρ⁻¹ * (D.ρ * y * D.ρ⁻¹) * D.ρ = y := by group
    exact this.symm ▸ hy
  · intro h
    refine ⟨_, h, ?_⟩
    change D.ρ * (D.ρ⁻¹ * x * D.ρ) * D.ρ⁻¹ = x
    group

/-- Page 501: `L₁` is also `σ(L₀)`. -/
@[montpellier "140-3, 501"]
theorem L1_eq : D.L1 = D.L0.map (MulAut.conj D.σ).toMonoidHom := by
  ext x
  rw [mem_L1]
  have e : D.ρ⁻¹ * x * D.ρ =
      (D.σ⁻¹ * D.ρ)⁻¹ * (D.σ⁻¹ * x * D.σ) * (D.σ⁻¹ * D.ρ) := by group
  rw [e, Subgroup.mul_mem_cancel_right _ D.eps_mem,
    Subgroup.mul_mem_cancel_left _ (inv_mem D.eps_mem)]
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    change D.σ * (D.σ⁻¹ * x * D.σ) * D.σ⁻¹ = x
    group
  · rintro ⟨y, hy, rfl⟩
    have : D.σ⁻¹ * (D.σ * y * D.σ⁻¹) * D.σ = y := by group
    exact this.symm ▸ hy

/-- **Page 502**, (7): the group `B_{ρ,σ}` of the automorphisms that preserve the conjugacy classes
of `ρ` and of `σ` and normalise `L₀`. -/
@[montpellier "140-3, 502"]
def B : Subgroup (MulAut C) where
  carrier := {u | u ∈ D.A ∧ IsConj D.ρ (u D.ρ) ∧ IsConj D.σ (u D.σ) ∧
    ∀ x, u x ∈ D.L0 ↔ x ∈ D.L0}
  one_mem' := ⟨one_mem _, IsConj.refl _, IsConj.refl _, fun _ => Iff.rfl⟩
  mul_mem' {u v} hu hv := ⟨mul_mem hu.1 hv.1,
    hu.2.1.trans (u.toMonoidHom.map_isConj hv.2.1),
    hu.2.2.1.trans (u.toMonoidHom.map_isConj hv.2.2.1),
    fun x => (hu.2.2.2 (v x)).trans (hv.2.2.2 x)⟩
  inv_mem' {u} hu := by
    have h (x : C) : u⁻¹ (u x) = x := by rw [← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply]
    have h' (x : C) : u (u⁻¹ x) = x := by rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
    refine ⟨inv_mem hu.1, ?_, ?_, fun x => ?_⟩
    · have := (u⁻¹).toMonoidHom.map_isConj hu.2.1.symm
      change IsConj (u⁻¹ (u D.ρ)) (u⁻¹ D.ρ) at this
      rwa [h] at this
    · have := (u⁻¹).toMonoidHom.map_isConj hu.2.2.1.symm
      change IsConj (u⁻¹ (u D.σ)) (u⁻¹ D.σ) at this
      rwa [h] at this
    · rw [← hu.2.2.2 (u⁻¹ x), h']

/-- Page 501, (4): the map `Φ = (ζ, η)`, `ζ(u) = u(ρ)ρ⁻¹`, `η(u) = u(σ)σ⁻¹`. -/
@[montpellier "140-3, 501"]
def phi (u : MulAut C) : C × C := (u D.ρ * D.ρ⁻¹, u D.σ * D.σ⁻¹)

/-- Page 502, (8): the set `Σ_{ρ,σ}` of the pairs `(ζ, η)`, `ζ = αρ(α)⁻¹`, `η = βσ(β)⁻¹` with `α`,
`β` in `𝒢`, such that `η⁻¹ζ` is in `L₁`. -/
@[montpellier "140-3, 502"]
def Sig : Set (C × C) := {p | IsConj D.ρ (p.1 * D.ρ) ∧ IsConj D.σ (p.2 * D.σ) ∧
  p.2⁻¹ * p.1 ∈ D.L1}

/-- Page 501, (6): `ζρ` is conjugate to `ρ` if and only if `ζ = αρ(α)⁻¹` for some `α`. -/
@[montpellier "140-3, 501"]
theorem isConj_mul_iff (r z : C) : IsConj r (z * r) ↔ ∃ a, z = a * (r * a * r⁻¹)⁻¹ := by
  rw [isConj_iff]
  refine exists_congr fun a => ⟨fun h => ?_, fun h => ?_⟩
  · rw [eq_mul_inv_of_mul_eq h.symm]
    group
  · rw [h]
    group

/-- **Page 501**, (6), last line: `η⁻¹ζ` is in `L₁` if and only if `u(ε₀)` is in `L₀`. -/
@[montpellier "140-3, 501"]
theorem mem_L1_iff_map (u : MulAut C) :
    (D.phi u).2⁻¹ * (D.phi u).1 ∈ D.L1 ↔ u (D.σ⁻¹ * D.ρ) ∈ D.L0 := by
  rw [mem_L1]
  have e : D.ρ⁻¹ * ((D.phi u).2⁻¹ * (D.phi u).1) * D.ρ =
      (D.σ⁻¹ * D.ρ)⁻¹ * u (D.σ⁻¹ * D.ρ) := by
    rw [map_mul, map_inv]
    change D.ρ⁻¹ * ((u D.σ * D.σ⁻¹)⁻¹ * (u D.ρ * D.ρ⁻¹)) * D.ρ = _
    group
  rw [e, Subgroup.mul_mem_cancel_left _ (inv_mem D.eps_mem)]

/-- **Page 502**, (9): `Φ` sends `B_{ρ,σ}` into `Σ_{ρ,σ}`. -/
@[montpellier "140-3, 502"]
theorem phi_mem_Sig {u : MulAut C} (hu : u ∈ D.B) : D.phi u ∈ D.Sig := by
  refine ⟨?_, ?_, (D.mem_L1_iff_map u).2 ((hu.2.2.2 _).2 D.eps_mem)⟩
  · change IsConj D.ρ (u D.ρ * D.ρ⁻¹ * D.ρ)
    rw [inv_mul_cancel_right]
    exact hu.2.1
  · change IsConj D.σ (u D.σ * D.σ⁻¹ * D.σ)
    rw [inv_mul_cancel_right]
    exact hu.2.2.1

/-- The consequence of (10) a), page 502, that is used: an automorphism is determined by its values
at `ρ` and `σ`. -/
@[montpellier "140-3, 502"]
def HypA : Prop := ∀ u ∈ D.A, ∀ v ∈ D.A, u D.ρ = v D.ρ → u D.σ = v D.σ → u = v

/-- Page 502, (10) b): the map (9) is surjective. -/
@[montpellier "140-3, 502"]
def HypB : Prop := D.Sig ⊆ D.phi '' D.B

/-- In the discrete case, `HypA` holds if `ρ` and `σ` generate `𝒢`. -/
theorem hypA_of_closure (h : Subgroup.closure {D.ρ, D.σ} = ⊤) : D.HypA := by
  intro u _ v _ h1 h2
  have : u.toMonoidHom = v.toMonoidHom := by
    refine MonoidHom.eq_of_eqOn_dense h ?_
    rintro x (rfl | rfl)
    exacts [h1, h2]
  exact MulEquiv.ext fun x => DFunLike.congr_fun this x

/-- **Page 502**: under (10) a), the map (9) is injective. -/
@[montpellier "140-3, 502"]
theorem phi_injective (h : D.HypA) : Set.InjOn D.phi D.B := fun u hu v hv e =>
  h u hu.1 v hv.1 (mul_right_cancel (congrArg Prod.fst e)) (mul_right_cancel (congrArg Prod.snd e))

/-! ### The group `G_{ρ,σ}` -/

lemma conj_mem_B {g : C} (hg : g ∈ D.L0) : MulAut.conj g ∈ D.B :=
  ⟨D.conj_mem g, isConj_iff.2 ⟨g, rfl⟩, isConj_iff.2 ⟨g, rfl⟩, fun x => by
    rw [MulAut.conj_apply, Subgroup.mul_mem_cancel_right _ (inv_mem hg),
      Subgroup.mul_mem_cancel_left _ hg]⟩

/-- Page 505: the homomorphism `L₀ → B_{ρ,σ}`, `ℓ ↦ int(ℓ)`. -/
@[montpellier "140-3, 505"]
def conjB : D.L0 →* D.B where
  toFun g := ⟨MulAut.conj g.val, D.conj_mem_B g.property⟩
  map_one' := Subtype.ext (map_one MulAut.conj)
  map_mul' g h := Subtype.ext (map_mul MulAut.conj g.val h.val)

lemma conjB_conj (u : D.B) (g : D.L0) :
    u * D.conjB g = D.conjB ⟨u.val g.val, (u.property.2.2.2 _).2 g.property⟩ * u := by
  refine Subtype.ext (MulEquiv.ext fun x => ?_)
  change u.val (g.val * x * g.val⁻¹) = u.val g.val * u.val x * (u.val g.val)⁻¹
  rw [map_mul, map_mul, map_inv]

instance normal_conjB : D.conjB.range.Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ u
    rw [D.conjB_conj u g, mul_inv_cancel_right]
    exact ⟨_, rfl⟩

/-- Page 505, (19): `γ_{ρ,σ} = B_{ρ,σ}/L₀`. -/
@[montpellier "140-3, 505"]
abbrev Gamma : Type _ := D.B ⧸ D.conjB.range

/-- Page 504, (14): the semi-direct product `S₀G_{ρ,σ} = B_{ρ,σ}·𝒢`. -/
@[montpellier "140-3, 504"]
abbrev S0G : Type _ := C ⋊[D.B.subtype] D.B

/-- Page 504, (14): `i : L₀ → S₀G_{ρ,σ}`, `g ↦ int(g)·g⁻¹`; in the notation of Mathlib, where the
invariant factor is on the left, this is the pair `(g⁻¹, int(g))`. -/
@[montpellier "140-3, 504"]
def i : D.L0 →* D.S0G := MonoidHom.mk' (fun g => ⟨g.val⁻¹, D.conjB g⟩) fun g h => by
  refine SemidirectProduct.ext ?_ (map_mul D.conjB g h)
  change (g.val * h.val)⁻¹ = g.val⁻¹ * (g.val * h.val⁻¹ * g.val⁻¹)
  group

/-- The formula `i(g) = int(g)·g⁻¹` of page 504. -/
@[montpellier "140-3, 504"]
theorem i_eq (g : D.L0) :
    D.i g = SemidirectProduct.inr (D.conjB g) * SemidirectProduct.inl g.val⁻¹ := by
  refine SemidirectProduct.ext ?_ (mul_one _).symm
  change g.val⁻¹ = 1 * (g.val * g.val⁻¹ * g.val⁻¹)
  group

/-- Page 504: `i` commutes with the actions of `B_{ρ,σ}`, and its image commutes with `𝒢`; both are
in the formula `s i(g) = i(u(g)) s`, for `s = (c, u)`. -/
@[montpellier "140-3, 504"]
theorem i_conj (s : D.S0G) (g : D.L0) :
    s * D.i g = D.i ⟨s.right.val g.val, (s.right.property.2.2.2 _).2 g.property⟩ * s := by
  refine SemidirectProduct.ext ?_ (D.conjB_conj s.right g)
  change s.left * s.right.val g.val⁻¹ = (s.right.val g.val)⁻¹ *
    (s.right.val g.val * s.left * (s.right.val g.val)⁻¹)
  rw [map_inv]
  group

/-- **Page 504**: the image of `i` is an invariant subgroup. -/
@[montpellier "140-3, 504"]
instance normal_i : D.i.range.Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ s
    rw [D.i_conj s g, mul_inv_cancel_right]
    exact ⟨_, rfl⟩

/-- **Page 504**, (15): the group `G_{ρ,σ} = S₀G_{ρ,σ}/i(L₀)`. -/
@[montpellier "140-3, 504"]
abbrev G : Type _ := D.S0G ⧸ D.i.range

/-- Page 504, (16): `𝒢 → G_{ρ,σ}`. -/
@[montpellier "140-3, 504"]
def iC : C →* D.G := (QuotientGroup.mk' _).comp SemidirectProduct.inl

/-- Page 504, (16): `B_{ρ,σ} → G_{ρ,σ}`. -/
@[montpellier "140-3, 504"]
def iB : D.B →* D.G := (QuotientGroup.mk' _).comp SemidirectProduct.inr

/-- **Page 504**, (18): the kernel of `𝒢 → G_{ρ,σ}` is `L₀ ∩ Centr(𝒢)`. -/
@[montpellier "140-3, 504"]
theorem ker_iC : D.iC.ker = D.L0 ⊓ Subgroup.center C := by
  ext c
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (QuotientGroup.eq_one_iff _).1 (show D.iC c = 1 from h)
    have h1 : g.val⁻¹ = c := congrArg SemidirectProduct.left hg
    have h2 : D.conjB g = 1 := congrArg SemidirectProduct.right hg
    refine ⟨h1 ▸ D.L0.inv_mem g.property, Subgroup.mem_center_iff.2 fun x => ?_⟩
    have h3 : g.val * x * g.val⁻¹ = x := DFunLike.congr_fun (congrArg Subtype.val h2) x
    rw [← h1, eq_inv_mul_iff_mul_eq, ← mul_assoc, h3]
  · rintro ⟨h1, h2⟩
    refine (QuotientGroup.eq_one_iff _).2 ⟨⟨c⁻¹, inv_mem h1⟩, ?_⟩
    refine SemidirectProduct.ext (inv_inv c) (Subtype.ext (MulEquiv.ext fun x => ?_))
    change c⁻¹ * x * c⁻¹⁻¹ = x
    rw [inv_inv, mul_assoc, Subgroup.mem_center_iff.1 h2 x, inv_mul_cancel_left]

/-- Page 504, (18): `L₀ ∩ Centr(𝒢)` is also the kernel of `L₀ → B_{ρ,σ}`. -/
@[montpellier "140-3, 504"]
theorem mem_ker_conjB (g : D.L0) : D.conjB g = 1 ↔ g.val ∈ Subgroup.center C := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h x
    have h3 : g.val * x * g.val⁻¹ = x := DFunLike.congr_fun (congrArg Subtype.val h) x
    exact (mul_inv_eq_iff_eq_mul.1 h3).symm
  · intro h
    refine Subtype.ext (MulEquiv.ext fun x => ?_)
    exact mul_inv_eq_iff_eq_mul.2 (h x).symm

/-- **Page 504**, (16): `B_{ρ,σ} → G_{ρ,σ}` is injective. -/
@[montpellier "140-3, 504"]
theorem iB_injective : Function.Injective D.iB := by
  refine (injective_iff_map_eq_one _).2 fun u hu => ?_
  obtain ⟨g, hg⟩ := (QuotientGroup.eq_one_iff _).1 hu
  have h1 : g.val⁻¹ = 1 := congrArg SemidirectProduct.left hg
  have h2 : D.conjB g = u := congrArg SemidirectProduct.right hg
  rw [← h2, show g = 1 from Subtype.ext (inv_eq_one.1 h1), map_one]

/-- **Page 504**, (17): the two homomorphisms agree on `L₀`. -/
@[montpellier "140-3, 504"]
theorem iC_eq_iB (g : D.L0) : D.iC g.val = D.iB (D.conjB g) := by
  refine QuotientGroup.eq.2 ⟨g, ?_⟩
  rw [i_eq, map_inv]
  have e : (SemidirectProduct.inr (D.conjB g) : D.S0G) * SemidirectProduct.inl g.val =
      SemidirectProduct.inl g.val * SemidirectProduct.inr (D.conjB g) := by
    refine SemidirectProduct.ext ?_ ((mul_one _).trans (one_mul _).symm)
    change 1 * (g.val * g.val * g.val⁻¹) = g.val * 1
    group
  have e' : (SemidirectProduct.inl g.val : D.S0G)⁻¹ * SemidirectProduct.inr (D.conjB g) =
      SemidirectProduct.inr (D.conjB g) * (SemidirectProduct.inl g.val)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
  exact e'.symm

lemma exists_eq (g : D.G) : ∃ c u, g = D.iC c * D.iB u := by
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective g
  exact ⟨s.left, s.right,
    congrArg (QuotientGroup.mk' D.i.range) (SemidirectProduct.inl_left_mul_inr_right s).symm⟩

/-- The action of `S₀G_{ρ,σ}` on `𝒢`. -/
def act0 : D.S0G →* MulAut C :=
  SemidirectProduct.lift MulAut.conj D.B.subtype fun u => by
    refine MonoidHom.ext fun c => MulEquiv.ext fun x => ?_
    change u.val c * x * (u.val c)⁻¹ = u.val (c * u.val⁻¹ x * c⁻¹)
    rw [map_mul, map_mul, map_inv, ← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]

/-- Page 503: the action of `G_{ρ,σ}` on `𝒢`, which extends that of `B_{ρ,σ}` and that of `𝒢` on
itself by inner automorphisms. -/
@[montpellier "140-3, 503"]
def act : D.G →* MulAut C := QuotientGroup.lift _ D.act0 (by
  rintro _ ⟨g, rfl⟩
  refine MulEquiv.ext fun x => ?_
  change g.val⁻¹ * (g.val * x * g.val⁻¹) * g.val⁻¹⁻¹ = x
  group)

lemma act_iC (c : C) : D.act (D.iC c) = MulAut.conj c := mul_one _

lemma act_iB (u : D.B) : D.act (D.iB u) = u.val := by
  change MulAut.conj 1 * u.val = u.val
  rw [map_one, one_mul]

/-- **Page 503**: the action of `G_{ρ,σ}` on `𝒢` is induced by the inner automorphisms of
`G_{ρ,σ}`. -/
@[montpellier "140-3, 503"]
theorem iC_act (g : D.G) (c : C) : D.iC (D.act g c) = g * D.iC c * g⁻¹ := by
  obtain ⟨x, u, rfl⟩ := D.exists_eq g
  have h : D.iC (u.val c) = D.iB u * D.iC c * (D.iB u)⁻¹ := by
    have := congrArg (QuotientGroup.mk' D.i.range) (SemidirectProduct.inl_aut u c)
    rw [map_mul, map_mul, map_inv, map_inv] at this
    exact this
  rw [map_mul, act_iC, act_iB]
  change D.iC (x * u.val c * x⁻¹) = _
  rw [map_mul, map_mul, map_inv, h]
  group

lemma act_mem_A (g : D.G) : D.act g ∈ D.A := by
  obtain ⟨x, u, rfl⟩ := D.exists_eq g
  rw [map_mul, act_iC, act_iB]
  exact mul_mem (D.conj_mem x) u.property.1

lemma isConj_act_rho (g : D.G) : IsConj D.ρ (D.act g D.ρ) := by
  obtain ⟨x, u, rfl⟩ := D.exists_eq g
  rw [map_mul, act_iC, act_iB]
  exact u.property.2.1.trans (isConj_iff.2 ⟨x, rfl⟩)

lemma isConj_act_sigma (g : D.G) : IsConj D.σ (D.act g D.σ) := by
  obtain ⟨x, u, rfl⟩ := D.exists_eq g
  rw [map_mul, act_iC, act_iB]
  exact u.property.2.2.1.trans (isConj_iff.2 ⟨x, rfl⟩)

/-- `δ_B : B_{ρ,σ} → γ_{ρ,σ}`. -/
def deltaB : D.B →* D.Gamma := QuotientGroup.mk' _

/-- `δ_G : G_{ρ,σ} → γ_{ρ,σ}`. -/
def deltaG : D.G →* D.Gamma :=
  QuotientGroup.lift _ (D.deltaB.comp SemidirectProduct.rightHom) (by
    rintro _ ⟨g, rfl⟩
    exact (QuotientGroup.eq_one_iff _).2 ⟨g, rfl⟩)

lemma deltaG_iC (c : C) : D.deltaG (D.iC c) = 1 := map_one D.deltaB

lemma deltaG_iB (u : D.B) : D.deltaG (D.iB u) = D.deltaB u := rfl

lemma exists_of_deltaG {g : D.G} (h : D.deltaG g = 1) : ∃ c, D.iC c = g := by
  obtain ⟨x, u, rfl⟩ := D.exists_eq g
  rw [map_mul, deltaG_iC, one_mul, deltaG_iB] at h
  obtain ⟨l, rfl⟩ := (QuotientGroup.eq_one_iff u).1 h
  exact ⟨x * l.val, by rw [map_mul, iC_eq_iB]⟩

/-- **Page 505**, (20 bis), first line: `1 → L₀ → B_{ρ,σ} → γ_{ρ,σ} → 1`, under (18). -/
@[montpellier "140-3, 505"]
theorem exact_B (h : Function.Injective D.iC) : ShortExact D.conjB D.deltaB where
  inj g g' e := Subtype.ext (h (by rw [iC_eq_iB, iC_eq_iB, e]))
  range_eq := (QuotientGroup.ker_mk' _).symm
  surj := QuotientGroup.mk'_surjective _

/-- **Page 505**, (20): `1 → 𝒢 → G_{ρ,σ} → γ_{ρ,σ} → 1`, under (18). -/
@[montpellier "140-3, 505"]
theorem exact_G (h : Function.Injective D.iC) : ShortExact D.iC D.deltaG where
  inj := h
  range_eq := by
    ext g
    constructor
    · rintro ⟨c, rfl⟩
      exact D.deltaG_iC c
    · exact fun hg => D.exists_of_deltaG hg
  surj c := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
    exact ⟨D.iB u, rfl⟩

/-! ### The Théorème of page 508 -/

/-- Page 508, (33): `Z_ρ`, the centraliser of `ρ` in `G_{ρ,σ}`. -/
@[montpellier "140-3, 508"]
def Zrho : Subgroup D.G := Subgroup.centralizer {D.iC D.ρ}

/-- Page 508, (33): `Z_σ`, the centraliser of `σ` in `G_{ρ,σ}`. -/
@[montpellier "140-3, 508"]
def Zsigma : Subgroup D.G := Subgroup.centralizer {D.iC D.σ}

omit D in
lemma mem_cent {G : Type*} [Group G] {g c : G} :
    g ∈ Subgroup.centralizer {c} ↔ g * c = c * g := Subgroup.mem_centralizer_singleton_iff

lemma mem_centralizer_iff_act (h : Function.Injective D.iC) (c : C) (g : D.G) :
    g ∈ Subgroup.centralizer {D.iC c} ↔ D.act g c = c := by
  rw [mem_cent, ← h.eq_iff, iC_act, mul_inv_eq_iff_eq_mul]

/-- Page 507: `(ζ, η) = (αρ(α)⁻¹, βσ(β)⁻¹) = (α(ρ)ρ⁻¹, β(σ)σ⁻¹)`, for `α`, `β` in `G_{ρ,σ}`; these
are elements of `𝒢`. -/
@[montpellier "140-3, 507"]
def inv2 (p : D.G × D.G) : C × C := (D.act p.1 D.ρ * D.ρ⁻¹, D.act p.2 D.σ * D.σ⁻¹)

/-- Margin of page 507: `ζ` is the commutator `[α, ρ]` of `G_{ρ,σ}`, and `η` is `[β, σ]`. -/
@[montpellier "140-3, 507"]
theorem iC_inv2 (p : D.G × D.G) : D.iC (D.inv2 p).1 = p.1 * D.iC D.ρ * p.1⁻¹ * (D.iC D.ρ)⁻¹ ∧
    D.iC (D.inv2 p).2 = p.2 * D.iC D.σ * p.2⁻¹ * (D.iC D.σ)⁻¹ := by
  constructor
  · change D.iC (D.act p.1 D.ρ * D.ρ⁻¹) = _
    rw [map_mul, map_inv, iC_act]
  · change D.iC (D.act p.2 D.σ * D.σ⁻¹) = _
    rw [map_mul, map_inv, iC_act]

/-- **Page 507**, (29): the set of the pairs `(α, β)` of elements of `G_{ρ,σ}` such that `αρ(α)⁻¹ =
βσ(β)⁻¹ ε` with `ε` in `L₁`. -/
@[montpellier "140-3, 507"]
def gs : Set (D.G × D.G) := {p | (D.inv2 p).2⁻¹ * (D.inv2 p).1 ∈ D.L1}

/-- Page 507, (27) and (30): the pairs of (29) whose two terms are in `𝒢`. -/
@[montpellier "140-3, 507"]
def S0gs : Set (D.G × D.G) := D.gs ∩ {p | D.deltaG p.1 = 1 ∧ D.deltaG p.2 = 1}

/-- Page 514, (61), for pairs in `G_{ρ,σ}`: the pairs `(α, β)` such that `(ζ, η)` is effective,
that is of the form `(u(ρ)ρ⁻¹, u(σ)σ⁻¹)` for some `u` in `B_{ρ,σ}`. -/
@[montpellier "140-3, 514"]
def gsEff : Set (D.G × D.G) := {p | D.inv2 p ∈ D.phi '' D.B}

/-- **Page 508**, (31): `(α, β) ↦ (ζ, η)` sends the set (29) into `Σ_{ρ,σ}`. -/
@[montpellier "140-3, 508"]
theorem inv2_mem_Sig {p : D.G × D.G} (hp : p ∈ D.gs) : D.inv2 p ∈ D.Sig := by
  refine ⟨?_, ?_, hp⟩
  · change IsConj D.ρ (D.act p.1 D.ρ * D.ρ⁻¹ * D.ρ)
    rw [inv_mul_cancel_right]
    exact D.isConj_act_rho _
  · change IsConj D.σ (D.act p.2 D.σ * D.σ⁻¹ * D.σ)
    rw [inv_mul_cancel_right]
    exact D.isConj_act_sigma _

lemma gsEff_subset : D.gsEff ⊆ D.gs := by
  rintro p ⟨u, hu, e⟩
  have := (D.phi_mem_Sig hu).2.2
  rw [e] at this
  exact this

/-- Under (10) b), all the pairs are effective. -/
lemma gsEff_eq (h : D.HypB) : D.gsEff = D.gs :=
  D.gsEff_subset.antisymm fun _ hp => h (D.inv2_mem_Sig hp)

/-- The map (34) of page 508, `(u, a, b) ↦ (u a⁻¹, u b⁻¹)`. -/
@[montpellier "140-3, 508"]
def quo (x : D.B × D.Zrho × D.Zsigma) : D.G × D.G :=
  (D.iB x.1 * x.2.1.val⁻¹, D.iB x.1 * x.2.2.val⁻¹)

lemma inv2_quo (h : Function.Injective D.iC) (x : D.B × D.Zrho × D.Zsigma) :
    D.inv2 (D.quo x) = D.phi x.1.val := by
  have h1 := (D.mem_centralizer_iff_act h D.ρ _).1 (inv_mem x.2.1.property)
  have h2 := (D.mem_centralizer_iff_act h D.σ _).1 (inv_mem x.2.2.property)
  change (D.act (D.iB x.1 * x.2.1.val⁻¹) D.ρ * D.ρ⁻¹,
    D.act (D.iB x.1 * x.2.2.val⁻¹) D.σ * D.σ⁻¹) = _
  rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, h1, h2, act_iB]
  rfl

/-- **Pages 514 and 515**: without the hypothesis (10) b), the map (34) is a bijection of `B_{ρ,σ}
× Z_ρ × Z_σ` on the set of the effective pairs. -/
@[montpellier "140-3, 514"]
theorem theoreme_eff (h : Function.Injective D.iC) (hA : D.HypA) :
    Set.BijOn D.quo Set.univ D.gsEff := by
  refine ⟨fun x _ => ⟨x.1.val, x.1.property, (D.inv2_quo h x).symm⟩, fun x _ y _ e => ?_, ?_⟩
  · have h0 : x.1 = y.1 := Subtype.ext (D.phi_injective hA x.1.property y.1.property
      ((D.inv2_quo h x).symm.trans ((congrArg D.inv2 e).trans (D.inv2_quo h y))))
    have h1 : D.iB x.1 * x.2.1.val⁻¹ = D.iB y.1 * y.2.1.val⁻¹ := congrArg Prod.fst e
    have h2 : D.iB x.1 * x.2.2.val⁻¹ = D.iB y.1 * y.2.2.val⁻¹ := congrArg Prod.snd e
    rw [h0] at h1 h2
    exact Prod.ext h0 (Prod.ext (Subtype.ext (inv_injective (mul_left_cancel h1)))
      (Subtype.ext (inv_injective (mul_left_cancel h2))))
  · rintro p ⟨u, hu, e⟩
    have e1 : u D.ρ = D.act p.1 D.ρ := mul_right_cancel (congrArg Prod.fst e)
    have e2 : u D.σ = D.act p.2 D.σ := mul_right_cancel (congrArg Prod.snd e)
    have k (g : D.G) (c : C) (hc : u c = D.act g c) :
        g⁻¹ * D.iB ⟨u, hu⟩ ∈ Subgroup.centralizer {D.iC c} := by
      rw [D.mem_centralizer_iff_act h, map_mul, MulAut.mul_apply, act_iB]
      change D.act g⁻¹ (u c) = c
      rw [hc, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
    refine ⟨(⟨u, hu⟩, ⟨_, k p.1 D.ρ e1⟩, ⟨_, k p.2 D.σ e2⟩), trivial, Prod.ext ?_ ?_⟩
    · change D.iB ⟨u, hu⟩ * (p.1⁻¹ * D.iB ⟨u, hu⟩)⁻¹ = p.1
      group
    · change D.iB ⟨u, hu⟩ * (p.2⁻¹ * D.iB ⟨u, hu⟩)⁻¹ = p.2
      group

/-- **Théorème, page 508**, (34): under the hypothesis (10), `(u, a, b) ↦ (u a⁻¹, u b⁻¹)` is a
bijection of `B_{ρ,σ} × Z_ρ × Z_σ` on the set (29). -/
@[montpellier "140-3, 508"]
theorem theoreme_p508 (h : Function.Injective D.iC) (hA : D.HypA) (hB : D.HypB) :
    Set.BijOn D.quo Set.univ D.gs :=
  D.gsEff_eq hB ▸ D.theoreme_eff h hA

/-- Page 509, (36): the triples `(u, a, b)` with `δ(u) = δ(a) = δ(b)`, as a set. -/
@[montpellier "140-3, 509"]
def S0T : Set (D.B × D.Zrho × D.Zsigma) :=
  {x | D.deltaB x.1 = D.deltaG x.2.1 ∧ D.deltaB x.1 = D.deltaG x.2.2}

/-- **Page 515**, (62): the bijection (38) for the effective pairs, without (10) b). -/
@[montpellier "140-3, 515"]
theorem corollaire_eff (h : Function.Injective D.iC) (hA : D.HypA) :
    Set.BijOn D.quo D.S0T (D.gsEff ∩ {p | D.deltaG p.1 = 1 ∧ D.deltaG p.2 = 1}) := by
  have h0 := D.theoreme_eff h hA
  have key (x : D.B × D.Zrho × D.Zsigma) :
      x ∈ D.S0T ↔ D.deltaG (D.quo x).1 = 1 ∧ D.deltaG (D.quo x).2 = 1 := by
    change _ ↔ D.deltaG (D.iB x.1 * x.2.1.val⁻¹) = 1 ∧ D.deltaG (D.iB x.1 * x.2.2.val⁻¹) = 1
    rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_one, deltaG_iB]
    rfl
  refine ⟨fun x hx => ⟨h0.mapsTo trivial, (key x).1 hx⟩, h0.injOn.mono (Set.subset_univ _), ?_⟩
  rintro p ⟨hp, hp'⟩
  obtain ⟨x, -, rfl⟩ := h0.surjOn hp
  exact ⟨x, (key x).2 hp', rfl⟩

/-- **Corollaire, pages 508 and 509**, (38): under (10), the map (34) induces a bijection of the
set (36) on the set (27) of the pairs of elements of `𝒢`. -/
@[montpellier "140-3, 509"]
theorem corollaire_p509 (h : Function.Injective D.iC) (hA : D.HypA) (hB : D.HypB) :
    Set.BijOn D.quo D.S0T D.S0gs := by
  rw [S0gs, ← D.gsEff_eq hB]
  exact D.corollaire_eff h hA

/-! ### The exact sequences of pages 508 to 513 -/

/-- Page 510, (44): `SZ_ρ`, the centraliser of `ρ` in `𝒢`, sent to `Z_ρ`; also for `σ`. -/
@[montpellier "140-3, 510"]
def centHom (c : C) : Subgroup.centralizer {c} →* Subgroup.centralizer {D.iC c} where
  toFun x := ⟨D.iC x.val, mem_cent.2 (by
    rw [← map_mul, ← map_mul, mem_cent.1 x.property])⟩
  map_one' := Subtype.ext (map_one D.iC)
  map_mul' x y := Subtype.ext (map_mul D.iC x.val y.val)

lemma exact_cent (h : Function.Injective D.iC) (c : C)
    (hc : ∀ u ∈ D.B, IsConj c (u c)) : ShortExact (D.centHom c)
      (D.deltaG.comp (Subgroup.centralizer {D.iC c}).subtype) where
  inj x y e := Subtype.ext (h (show D.iC x.val = D.iC y.val from congrArg Subtype.val e))
  range_eq := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      change D.deltaG (D.iC x.val) = 1
      exact D.deltaG_iC x.val
    · intro hg
      obtain ⟨x, hx⟩ := D.exists_of_deltaG (show D.deltaG g.val = 1 from hg)
      have h1 := mem_cent.1 g.property
      rw [← hx, ← map_mul, ← map_mul] at h1
      exact ⟨⟨x, mem_cent.2 (h h1)⟩, Subtype.ext hx⟩
  surj y := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a, ha⟩ := isConj_iff.1 (hc u.val u.property)
    refine ⟨⟨(D.iC a)⁻¹ * D.iB u, (D.mem_centralizer_iff_act h c _).2 ?_⟩, ?_⟩
    · rw [map_mul, MulAut.mul_apply, act_iB, ← ha, ← map_inv, act_iC, MulAut.conj_apply]
      group
    · change D.deltaG ((D.iC a)⁻¹ * D.iB u) = _
      rw [map_mul, map_inv, deltaG_iC, inv_one, one_mul]
      rfl

/-- `δ_ρ : Z_ρ → γ_{ρ,σ}`. -/
def deltaRho : D.Zrho →* D.Gamma := D.deltaG.comp D.Zrho.subtype

/-- `δ_σ : Z_σ → γ_{ρ,σ}`. -/
def deltaSigma : D.Zsigma →* D.Gamma := D.deltaG.comp D.Zsigma.subtype

/-- **Pages 508 and 510**, (45): `1 → SZ_ρ → Z_ρ → γ_{ρ,σ} → 1`, where `SZ_ρ` is the centraliser of
`ρ` in `𝒢`. That `δ_ρ` is an epimorphism is in the margin of page 508. -/
@[montpellier "140-3, 510"]
theorem exact_Zrho (h : Function.Injective D.iC) :
    ShortExact (D.centHom D.ρ) D.deltaRho := D.exact_cent h D.ρ fun _ hu => hu.2.1

/-- **Pages 508 and 510**, (45): `1 → SZ_σ → Z_σ → γ_{ρ,σ} → 1`. -/
@[montpellier "140-3, 510"]
theorem exact_Zsigma (h : Function.Injective D.iC) :
    ShortExact (D.centHom D.σ) D.deltaSigma := D.exact_cent h D.σ fun _ hu => hu.2.2.1

/-- Page 510, (42): `Γ⁰_{ρ,σ} = Z_ρ ×_γ Z_σ`. -/
@[montpellier "140-3, 510"]
abbrev Gam0 : Subgroup (D.Zrho × D.Zsigma) := Pull D.deltaRho D.deltaSigma

/-- `Γ⁰_{ρ,σ} → γ_{ρ,σ}`. -/
abbrev deltaGam : D.Gam0 →* D.Gamma := pullHom _ _

/-- Page 509, (37): `S₀Γ⁰_{ρ,σ} = B_{ρ,σ} ×_γ Z_ρ ×_γ Z_σ`. -/
@[montpellier "140-3, 509"]
abbrev SGam0 : Subgroup (D.B × D.Gam0) := Pull D.deltaB D.deltaGam

/-- Page 511, (50): `M⁰_{ρ,σ}`, the triples `(a, b, U)` in `Z_ρ × Z_σ × G_{ρ,σ}` with `δ_ρ(a) =
δ_σ(b) = δ_G(U)`; written `Γ⁰_{ρ,σ} ×_γ G_{ρ,σ}` as in (56), page 512. -/
@[montpellier "140-3, 511"]
abbrev M0 : Subgroup (D.Gam0 × D.G) := Pull D.deltaGam D.deltaG

/-- `δ_M : M⁰_{ρ,σ} → γ_{ρ,σ}`. -/
abbrev deltaM : D.M0 →* D.Gamma := pullHom _ _

/-- Page 511, (49): `S₀M⁰_{ρ,σ}`, the `(u, a, b, U)` in `B_{ρ,σ} × Z_ρ × Z_σ × G_{ρ,σ}` with
`δ_B(u) = δ_ρ(a) = δ_σ(b) = δ_G(U)`; written `B_{ρ,σ} ×_γ M⁰_{ρ,σ}` as in (55), page 512. -/
@[montpellier "140-3, 511"]
abbrev SM0 : Subgroup (D.B × D.M0) := Pull D.deltaB D.deltaM

variable (h : Function.Injective D.iC)
include h

/-- **Page 510**, (47): `1 → SZ_ρ × SZ_σ → Γ⁰_{ρ,σ} → γ_{ρ,σ} → 1`. -/
@[montpellier "140-3, 510"]
theorem exact_Gam : ShortExact (pullIn (D.exact_Zrho h) (D.exact_Zsigma h)) D.deltaGam :=
  exact_pull _ _

/-- **Page 510**, (46): `1 → L₀ × SZ_ρ × SZ_σ → S₀Γ⁰_{ρ,σ} → γ_{ρ,σ} → 1`. -/
@[montpellier "140-3, 510"]
theorem exact_SGam :
    ShortExact (pullIn (D.exact_B h) (D.exact_Gam h)) (pullHom D.deltaB D.deltaGam) :=
  exact_pull _ _

/-- **Page 510**, (40) and (42): `1 → L₀ → S₀Γ⁰_{ρ,σ} → Γ⁰_{ρ,σ} → 1`, where `L₀` is sent to
`S₀Γ⁰_{ρ,σ}` by `ℓ ↦ (ℓ, 1, 1)`. -/
@[montpellier "140-3, 510"]
theorem exact_SGam_Gam :
    ShortExact (pullInl (g := D.deltaGam) (D.exact_B h)) (pullSnd D.deltaB D.deltaGam) :=
  exact_pullSnd _

/-- **Page 511**, (52): `1 → L₀ → S₀M⁰_{ρ,σ} → M⁰_{ρ,σ} → 1`. -/
@[montpellier "140-3, 511"]
theorem exact_SM_M :
    ShortExact (pullInl (g := D.deltaM) (D.exact_B h)) (pullSnd D.deltaB D.deltaM) :=
  exact_pullSnd _

/-- **Page 512**, (57): `1 → SZ_ρ × SZ_σ × 𝒢 → M⁰_{ρ,σ} → γ_{ρ,σ} → 1`. -/
@[montpellier "140-3, 512"]
theorem exact_M : ShortExact (pullIn (D.exact_Gam h) (D.exact_G h)) D.deltaM :=
  exact_pull _ _

/-- **Page 512**, (50): `1 → L₀ × SZ_ρ × SZ_σ × 𝒢 → S₀M⁰_{ρ,σ} → γ_{ρ,σ} → 1`. -/
@[montpellier "140-3, 512"]
theorem exact_SM :
    ShortExact (pullIn (D.exact_B h) (D.exact_M h)) (pullHom D.deltaB D.deltaM) :=
  exact_pull _ _

/-- **Page 513**, (52): `1 → 𝒢 → M⁰_{ρ,σ} → Γ⁰_{ρ,σ} → 1`. -/
@[montpellier "140-3, 513"]
theorem exact_M_Gam :
    ShortExact (pullInr (f := D.deltaGam) (D.exact_G h)) (pullFst D.deltaGam D.deltaG) :=
  exact_pullFst _

/-- **Page 513**, (53′), in the margin: `1 → SZ_ρ × SZ_σ → M⁰_{ρ,σ} → G_{ρ,σ} → 1`. -/
@[montpellier "140-3, 513"]
theorem exact_M_G :
    ShortExact (pullInl (g := D.deltaG) (D.exact_Gam h)) (pullSnd D.deltaGam D.deltaG) :=
  exact_pullSnd _

omit h

/-- The component `u` of an element of `S₀M⁰_{ρ,σ}`. -/
def cu (x : D.SM0) : D.B := x.val.1

/-- The component `a` of an element of `S₀M⁰_{ρ,σ}`. -/
def ca (x : D.SM0) : D.Zrho := x.val.2.val.1.val.1

/-- The component `b` of an element of `S₀M⁰_{ρ,σ}`. -/
def cb (x : D.SM0) : D.Zsigma := x.val.2.val.1.val.2

/-- The component `U` of an element of `S₀M⁰_{ρ,σ}`. -/
def cU (x : D.SM0) : D.G := x.val.2.val.2

lemma SM0_rel (x : D.SM0) : D.deltaB (D.cu x) = D.deltaG (D.ca x).val ∧
    D.deltaB (D.cu x) = D.deltaG (D.cb x).val ∧ D.deltaB (D.cu x) = D.deltaG (D.cU x) := by
  have h1 : D.deltaG (D.ca x).val = D.deltaG (D.cb x).val := x.val.2.val.1.property
  have h2 : D.deltaG (D.ca x).val = D.deltaG (D.cU x) := x.val.2.property
  have h3 : D.deltaB (D.cu x) = D.deltaG (D.ca x).val := x.property
  exact ⟨h3, h3.trans h1, h3.trans h2⟩

/-- An element of `S₀M⁰_{ρ,σ}` from its components. -/
def mkSM0 (u : D.B) (a : D.Zrho) (b : D.Zsigma) (U : D.G) (h1 : D.deltaB u = D.deltaG a.val)
    (h2 : D.deltaB u = D.deltaG b.val) (h3 : D.deltaB u = D.deltaG U) : D.SM0 :=
  ⟨(u, ⟨(⟨(a, b), h1.symm.trans h2⟩, U), h1.symm.trans h3⟩), h1⟩

lemma SM0_ext {x y : D.SM0} (h1 : D.cu x = D.cu y) (h2 : D.ca x = D.ca y) (h3 : D.cb x = D.cb y)
    (h4 : D.cU x = D.cU y) : x = y :=
  Subtype.ext (Prod.ext h1 (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h2 h3)) h4)))

/-- Page 513, (54): `(u, a, b, U) ↦ (u a⁻¹, u b⁻¹, u U⁻¹) = (α, β, f)`. -/
@[montpellier "140-3, 513"]
def triple (x : D.SM0) : (D.G × D.G) × D.G :=
  (D.quo (D.cu x, D.ca x, D.cb x), D.iB (D.cu x) * (D.cU x)⁻¹)

/-- **Page 513**, (55): the map (54) is a bijection of `S₀M⁰_{ρ,σ}` on the product of the set of
the pairs `(α, β)` of (27) by `𝒢`. We state it for the effective pairs; under (10) b) they are all
the pairs of (27), by `gsEff_eq`. -/
@[montpellier "140-3, 513"]
theorem bijOn_SM (h : Function.Injective D.iC) (hA : D.HypA) :
    Set.BijOn D.triple Set.univ {p | (p.1 ∈ D.gsEff ∧ D.deltaG p.1.1 = 1 ∧ D.deltaG p.1.2 = 1) ∧
      D.deltaG p.2 = 1} := by
  have h0 := D.corollaire_eff h hA
  refine ⟨fun x _ => ?_, fun x _ y _ e => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := D.SM0_rel x
    refine ⟨h0.mapsTo ⟨h1, h2⟩, ?_⟩
    change D.deltaG (D.iB (D.cu x) * (D.cU x)⁻¹) = 1
    rw [map_mul, map_inv, mul_inv_eq_one, deltaG_iB, h3]
  · have e1 := (D.theoreme_eff h hA).injOn trivial trivial (congrArg Prod.fst e)
    have e2 : D.cu x = D.cu y :=
      congrArg (fun p : D.B × D.Zrho × D.Zsigma => p.1) e1
    have e5 : D.iB (D.cu x) * (D.cU x)⁻¹ = D.iB (D.cu y) * (D.cU y)⁻¹ := congrArg Prod.snd e
    rw [e2] at e5
    exact D.SM0_ext e2 (congrArg (fun p : D.B × D.Zrho × D.Zsigma => p.2.1) e1)
      (congrArg (fun p : D.B × D.Zrho × D.Zsigma => p.2.2) e1)
      (inv_injective (mul_left_cancel e5))
  · obtain ⟨⟨u, a, b⟩, ⟨hx1, hx2⟩, hx⟩ := h0.surjOn hp.1
    have h2 : D.deltaB u = D.deltaG (p.2⁻¹ * D.iB u) := by
      rw [map_mul, map_inv, hp.2, inv_one, one_mul, deltaG_iB]
    refine ⟨D.mkSM0 u a b (p.2⁻¹ * D.iB u) hx1 hx2 h2, trivial, Prod.ext hx ?_⟩
    change D.iB u * (p.2⁻¹ * D.iB u)⁻¹ = p.2
    group

/-- **Page 514**, (59): with the invariants `α`, `β`, `f` of (54), the action of `U` on `𝒢` is
given by `U(ρ) = int(f⁻¹α)(ρ)` and `U(σ) = int(f⁻¹β)(σ)`. -/
@[montpellier "140-3, 514"]
theorem act_U (h : Function.Injective D.iC) (x : D.SM0) {α β f : C}
    (hx : D.triple x = ((D.iC α, D.iC β), D.iC f)) :
    D.act (D.cU x) D.ρ = MulAut.conj (f⁻¹ * α) D.ρ ∧
      D.act (D.cU x) D.σ = MulAut.conj (f⁻¹ * β) D.σ := by
  have e1 : D.iB (D.cu x) * (D.ca x).val⁻¹ = D.iC α := congrArg (fun p => p.1.1) hx
  have e2 : D.iB (D.cu x) * (D.cb x).val⁻¹ = D.iC β := congrArg (fun p => p.1.2) hx
  have e3 : D.iB (D.cu x) * (D.cU x)⁻¹ = D.iC f := congrArg Prod.snd hx
  have k1 := (D.mem_centralizer_iff_act h D.ρ _).1 (D.ca x).property
  have k2 := (D.mem_centralizer_iff_act h D.σ _).1 (D.cb x).property
  constructor
  · have : D.cU x = D.iC (f⁻¹ * α) * (D.ca x).val := by
      rw [map_mul, map_inv, ← e1, ← e3]
      group
    rw [this, map_mul, MulAut.mul_apply, k1, act_iC]
  · have : D.cU x = D.iC (f⁻¹ * β) * (D.cb x).val := by
      rw [map_mul, map_inv, ← e2, ← e3]
      group
    rw [this, map_mul, MulAut.mul_apply, k2, act_iC]

end Datum

/-! ### Effective homomorphisms, pages 516 and 517 -/

/-- A surjective homomorphism `ψ : 𝒢₁ → 𝒢` that sends `ρ`, `σ` and `L₀` to `ρ`, `σ` and `L₀`. On
page 515 `𝒢₁` is `Ĝ⁺_{0,3}`, and `ψ` is given by the two elements `ρ`, `σ` of `𝒢`. -/
@[montpellier "140-3, 515"]
structure Hom {C₁ C : Type*} [Group C₁] [Group C] (D₁ : Datum C₁) (D : Datum C) where
  /-- the homomorphism -/
  ψ : C₁ →* C
  surj : Function.Surjective ψ
  map_rho : ψ D₁.ρ = D.ρ
  map_sigma : ψ D₁.σ = D.σ
  map_L0 : D₁.L0.map ψ = D.L0

namespace Hom

variable {C₁ C : Type*} [Group C₁] [Group C] {D₁ : Datum C₁} {D : Datum C} (F : Hom D₁ D)

/-- **Définition, page 516**, in the form b′) of the margin and of (70): `ψ` is effective if every
`u` in `B_{ρ,σ}` of the source induces an automorphism of `𝒢`. -/
@[montpellier "140-3, 516"]
def Effective : Prop := ∀ u ∈ D₁.B, ∃ v ∈ D.A, ∀ x, v (F.ψ x) = F.ψ (u x)

lemma mem_B {u : MulAut C₁} (hu : u ∈ D₁.B) {v : MulAut C} (hv : v ∈ D.A)
    (e : ∀ x, v (F.ψ x) = F.ψ (u x)) : v ∈ D.B := by
  refine ⟨hv, ?_, ?_, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · rw [← F.map_rho, e]
    exact F.ψ.map_isConj hu.2.1
  · rw [← F.map_sigma, e]
    exact F.ψ.map_isConj hu.2.2.1
  · rw [← F.map_L0] at hy ⊢
    obtain ⟨l, hl, hl'⟩ := hy
    have h1 : u (u⁻¹ l) = l := by rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
    refine ⟨u⁻¹ l, (hu.2.2.2 _).1 (h1.symm ▸ hl), v.injective ?_⟩
    rw [e, h1, hl']
  · rw [← F.map_L0] at hy ⊢
    obtain ⟨l, hl, rfl⟩ := hy
    exact ⟨u l, (hu.2.2.2 _).2 hl, (e l).symm⟩

/-- Page 516, (69): `u` induces an automorphism `v` of `𝒢` if and only if `(ψ(ζ), ψ(η))` is of the
form `(v(ρ)ρ⁻¹, v(σ)σ⁻¹)`, if `ρ` and `σ` determine the homomorphisms from `𝒢₁` considered; this
last condition is a hypothesis here, on the page it comes from the generation of `𝒢₁` by `ρ` and
`σ`. -/
@[montpellier "140-3, 516"]
theorem comm_iff (u : MulAut C₁) (v : MulAut C)
    (hgen : ∀ f g : C₁ →* C, f = v.toMonoidHom.comp F.ψ → g = F.ψ.comp u.toMonoidHom →
      f D₁.ρ = g D₁.ρ → f D₁.σ = g D₁.σ → f = g) :
    (∀ x, v (F.ψ x) = F.ψ (u x)) ↔
      D.phi v = (F.ψ (D₁.phi u).1, F.ψ (D₁.phi u).2) := by
  constructor
  · intro h
    refine Prod.ext ?_ ?_
    · change v D.ρ * D.ρ⁻¹ = F.ψ (u D₁.ρ * D₁.ρ⁻¹)
      rw [map_mul, map_inv, ← h, F.map_rho]
    · change v D.σ * D.σ⁻¹ = F.ψ (u D₁.σ * D₁.σ⁻¹)
      rw [map_mul, map_inv, ← h, F.map_sigma]
  · intro h x
    have h1 : v D.ρ * D.ρ⁻¹ = F.ψ (u D₁.ρ * D₁.ρ⁻¹) := congrArg Prod.fst h
    have h2 : v D.σ * D.σ⁻¹ = F.ψ (u D₁.σ * D₁.σ⁻¹) := congrArg Prod.snd h
    rw [map_mul, map_inv, F.map_rho] at h1
    rw [map_mul, map_inv, F.map_sigma] at h2
    refine DFunLike.congr_fun (hgen _ _ rfl rfl ?_ ?_) x
    · change v (F.ψ D₁.ρ) = _
      rw [F.map_rho]
      exact mul_right_cancel h1
    · change v (F.ψ D₁.σ) = _
      rw [F.map_sigma]
      exact mul_right_cancel h2

/-- **Page 516**: an automorphism `u` of `𝒢₁` induces an automorphism of `𝒢` if and only if it
transforms `Ker ψ` into itself. -/
@[montpellier "140-3, 516"]
theorem exists_iff_ker (u : MulAut C₁) :
    (∃ v : MulAut C, ∀ x, v (F.ψ x) = F.ψ (u x)) ↔ ∀ x, u x ∈ F.ψ.ker ↔ x ∈ F.ψ.ker := by
  constructor
  · rintro ⟨v, hv⟩ x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← hv, map_eq_one_iff v v.injective]
  · intro h
    have k : (F.ψ.comp u.toMonoidHom).ker = F.ψ.ker := Subgroup.ext h
    have hs : Function.Surjective (F.ψ.comp u.toMonoidHom) := F.surj.comp u.surjective
    refine ⟨((QuotientGroup.quotientKerEquivOfSurjective _ F.surj).symm.trans
      (QuotientGroup.quotientMulEquivOfEq k.symm)).trans
        (QuotientGroup.quotientKerEquivOfSurjective _ hs), fun x => ?_⟩
    have e : (QuotientGroup.quotientKerEquivOfSurjective _ F.surj).symm (F.ψ x) =
        (x : C₁ ⧸ F.ψ.ker) := (MulEquiv.symm_apply_eq _).2 rfl
    change QuotientGroup.quotientKerEquivOfSurjective _ hs (QuotientGroup.quotientMulEquivOfEq
      k.symm ((QuotientGroup.quotientKerEquivOfSurjective _ F.surj).symm (F.ψ x))) = _
    rw [e]
    rfl

variable (he : F.Effective)

/-- The automorphism of `𝒢` induced by `u`. -/
noncomputable def ind (u : D₁.B) : D.B :=
  ⟨(he u.val u.property).choose, F.mem_B u.property (he u.val u.property).choose_spec.1
    (he u.val u.property).choose_spec.2⟩

lemma ind_apply (u : D₁.B) (x : C₁) : (F.ind he u).val (F.ψ x) = F.ψ (u.val x) :=
  (he u.val u.property).choose_spec.2 x

/-- `ψ_B : B_{ρ,σ} → B_{ρ,σ}`, for an effective `ψ`. -/
noncomputable def psiB : D₁.B →* D.B := MonoidHom.mk' (F.ind he) fun u v => by
  refine Subtype.ext (MulEquiv.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := F.surj y
  change _ = (F.ind he u).val ((F.ind he v).val (F.ψ x))
  rw [ind_apply, ind_apply, ind_apply]
  rfl

lemma psi_mem_L0 (g : D₁.L0) : F.ψ g.val ∈ D.L0 := F.map_L0 ▸ ⟨g.val, g.property, rfl⟩

lemma psiB_conjB (g : D₁.L0) :
    F.psiB he (D₁.conjB g) = D.conjB ⟨F.ψ g.val, F.psi_mem_L0 g⟩ := by
  refine Subtype.ext (MulEquiv.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := F.surj y
  change (F.ind he _).val (F.ψ x) = F.ψ g.val * F.ψ x * (F.ψ g.val)⁻¹
  rw [ind_apply]
  change F.ψ (g.val * x * g.val⁻¹) = _
  rw [map_mul, map_mul, map_inv]

/-- **Page 516**, margin, c′), and (74), page 518: an effective `ψ` extends to `ψ_G : G_{ρ,σ} →
G_{ρ,σ}`. -/
@[montpellier "140-3, 516"]
noncomputable def psiG : D₁.G →* D.G :=
  QuotientGroup.map _ _ (SemidirectProduct.map F.ψ (F.psiB he) fun u =>
    MonoidHom.ext fun x => (F.ind_apply he u x).symm) (by
      rintro _ ⟨g, rfl⟩
      exact ⟨⟨F.ψ g.val, F.psi_mem_L0 g⟩,
        SemidirectProduct.ext (map_inv F.ψ g.val).symm (F.psiB_conjB he g).symm⟩)

/-- Page 518, (78): `ψ_G` extends `ψ`. -/
@[montpellier "140-3, 518"]
theorem psiG_iC (c : C₁) : F.psiG he (D₁.iC c) = D.iC (F.ψ c) := by
  change (QuotientGroup.mk (SemidirectProduct.map F.ψ (F.psiB he) _
    (SemidirectProduct.inl c)) : D.G) = _
  rw [SemidirectProduct.map_inl]
  rfl

lemma psiG_iB (u : D₁.B) : F.psiG he (D₁.iB u) = D.iB (F.psiB he u) := by
  change (QuotientGroup.mk (SemidirectProduct.map F.ψ (F.psiB he) _
    (SemidirectProduct.inr u)) : D.G) = _
  rw [SemidirectProduct.map_inr]
  rfl

/-- **Page 516**, margin: `ψ` is effective if and only if it extends to a homomorphism of
`G_{ρ,σ}`. -/
@[montpellier "140-3, 516"]
theorem effective_iff (h : Function.Injective D.iC) :
    F.Effective ↔ ∃ χ : D₁.G →* D.G, ∀ c, χ (D₁.iC c) = D.iC (F.ψ c) := by
  constructor
  · exact fun he => ⟨F.psiG he, F.psiG_iC he⟩
  · rintro ⟨χ, hχ⟩ u hu
    refine ⟨D.act (χ (D₁.iB ⟨u, hu⟩)), D.act_mem_A _, fun x => h ?_⟩
    rw [D.iC_act, ← hχ, ← map_mul, ← map_inv, ← map_mul, ← D₁.iC_act, D₁.act_iB, hχ]

/-- Page 518, (80): `ψ` commutes with the actions of `x` and of `U = ψ_G(x)`. -/
@[montpellier "140-3, 518"]
theorem act_psiG (x : D₁.G) (c : C₁) : D.act (F.psiG he x) (F.ψ c) = F.ψ (D₁.act x c) := by
  obtain ⟨y, u, rfl⟩ := D₁.exists_eq x
  rw [map_mul, psiG_iC, psiG_iB, map_mul, map_mul, D.act_iC, D.act_iB, D₁.act_iC, D₁.act_iB]
  change F.ψ y * (F.ind he u).val (F.ψ c) * (F.ψ y)⁻¹ = F.ψ (y * u.val c * y⁻¹)
  rw [ind_apply, map_mul, map_mul, map_inv]

/-- `γ_{ρ,σ} → γ_{ρ,σ}`. -/
noncomputable def psiGamma : D₁.Gamma →* D.Gamma := QuotientGroup.map _ _ (F.psiB he) (by
  rintro _ ⟨g, rfl⟩
  exact ⟨_, (F.psiB_conjB he g).symm⟩)

lemma deltaG_psiG (x : D₁.G) : D.deltaG (F.psiG he x) = F.psiGamma he (D₁.deltaG x) := by
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

lemma deltaB_psiB (u : D₁.B) : D.deltaB (F.psiB he u) = F.psiGamma he (D₁.deltaB u) := rfl

/-- `ψ_G` on the centralisers. -/
noncomputable def psiZ (c : C₁) (d : C) (hc : F.ψ c = d) :
    Subgroup.centralizer {D₁.iC c} →* Subgroup.centralizer {D.iC d} :=
  ((F.psiG he).comp (Subgroup.subtype _)).codRestrict _ fun g => by
    rw [Datum.mem_cent, ← hc, ← F.psiG_iC he]
    change F.psiG he g.val * _ = _ * F.psiG he g.val
    rw [← map_mul, ← map_mul, Datum.mem_cent.1 g.property]

/-- A pair of homomorphisms over a homomorphism of the bases, on the fibre products. -/
def pullMap {H K Γ H' K' Γ' : Type*} [Group H] [Group K] [Group Γ] [Group H'] [Group K'] [Group Γ']
    {f : H →* Γ} {g : K →* Γ} {f' : H' →* Γ'} {g' : K' →* Γ'} (p : H →* H') (q : K →* K')
    (r : Γ →* Γ') (hp : ∀ x, f' (p x) = r (f x)) (hq : ∀ x, g' (q x) = r (g x)) :
    Pull f g →* Pull f' g' :=
  ((p.prodMap q).comp (Pull f g).subtype).codRestrict _ fun x => by
    change f' (p x.val.1) = g' (q x.val.2)
    rw [hp, hq, show f x.val.1 = g x.val.2 from x.property]

/-- Page 517, (72): `ψ_Γ : Γ⁰_{ρ,σ} → Γ⁰_{ρ,σ}`. -/
@[montpellier "140-3, 517"]
noncomputable def psiGam : D₁.Gam0 →* D.Gam0 :=
  pullMap (F.psiZ he D₁.ρ D.ρ F.map_rho) (F.psiZ he D₁.σ D.σ F.map_sigma) (F.psiGamma he)
    (fun x => F.deltaG_psiG he x.val) (fun x => F.deltaG_psiG he x.val)

/-- Page 517, (71): `ψ_M`, from the group `M⁰` of the source to `M⁰_{ρ,σ}`. -/
@[montpellier "140-3, 517"]
noncomputable def psiM : D₁.M0 →* D.M0 :=
  pullMap (F.psiGam he) (F.psiG he) (F.psiGamma he)
    (fun x => F.deltaG_psiG he x.val.1.val) (F.deltaG_psiG he)

/-- Page 517, margin: `S₀M⁰ → S₀M⁰_ψ`. -/
@[montpellier "140-3, 517"]
noncomputable def psiSM : D₁.SM0 →* D.SM0 :=
  pullMap (F.psiB he) (F.psiM he) (F.psiGamma he) (F.deltaB_psiB he)
    (fun x => F.deltaG_psiG he x.val.1.val.1.val)

/-- `ψ_G` and the invariants `(α, β, f)`. -/
lemma triple_psiSM (x : D₁.SM0) : D.triple (F.psiSM he x) =
    ((F.psiG he (D₁.triple x).1.1, F.psiG he (D₁.triple x).1.2), F.psiG he (D₁.triple x).2) := by
  have k (u : D₁.B) (g : D₁.G) :
      D.iB (F.psiB he u) * (F.psiG he g)⁻¹ = F.psiG he (D₁.iB u * g⁻¹) := by
    rw [map_mul, map_inv, psiG_iB]
  exact Prod.ext (Prod.ext (k (D₁.cu x) (D₁.ca x).val) (k (D₁.cu x) (D₁.cb x).val))
    (k (D₁.cu x) (D₁.cU x))

/-- Page 517: a map `S₀M⁰ → S₀M⁰_ψ` sends the element of invariants `α`, `β`, `f` to the element of
invariants `ψ(α)`, `ψ(β)`, `ψ(f)`. -/
@[montpellier "140-3, 517"]
def Compat (χ : D₁.SM0 → D.SM0) : Prop :=
  ∀ x α β f, D₁.triple x = ((D₁.iC α, D₁.iC β), D₁.iC f) →
    D.triple (χ x) = ((D.iC (F.ψ α), D.iC (F.ψ β)), D.iC (F.ψ f))

/-- **Théorème, page 517**, existence: `ψ_{SM}` has the property of the Théorème. -/
@[montpellier "140-3, 517"]
theorem compat_psiSM : F.Compat (F.psiSM he) := by
  intro x α β f e
  rw [triple_psiSM, e]
  exact Prod.ext (Prod.ext (F.psiG_iC he α) (F.psiG_iC he β)) (F.psiG_iC he f)

lemma exists_inv (x : D₁.SM0) :
    ∃ α β f, D₁.triple x = ((D₁.iC α, D₁.iC β), D₁.iC f) := by
  obtain ⟨h1, h2, h3⟩ := D₁.SM0_rel x
  have k2 (g : D₁.G) (hg : D₁.deltaB (D₁.cu x) = D₁.deltaG g) :
      ∃ c, D₁.iC c = D₁.iB (D₁.cu x) * g⁻¹ :=
    D₁.exists_of_deltaG (by rw [map_mul, map_inv, mul_inv_eq_one, D₁.deltaG_iB, hg])
  obtain ⟨α, hα⟩ := k2 _ h1
  obtain ⟨β, hβ⟩ := k2 _ h2
  obtain ⟨f, hf⟩ := k2 _ h3
  exact ⟨α, β, f, Prod.ext (Prod.ext hα.symm hβ.symm) hf.symm⟩

/-- **Théorème, page 517**, uniqueness. -/
@[montpellier "140-3, 517"]
theorem compat_unique (h : Function.Injective D.iC) (hA : D.HypA) {χ χ' : D₁.SM0 → D.SM0}
    (hχ : F.Compat χ) (hχ' : F.Compat χ') : χ = χ' := by
  funext x
  obtain ⟨α, β, f, e⟩ := exists_inv x
  exact (D.bijOn_SM h hA).injOn trivial trivial ((hχ x α β f e).trans (hχ' x α β f e).symm)

include he in
/-- **Théorème, page 517**, in the form of its margin, for the group `S₀M⁰` of the source (see the
header): for an effective `ψ`, there is one and only one homomorphism `S₀M⁰ → S₀M⁰_ψ` that sends
the element of invariants `α`, `β`, `f` to the element of invariants `ψ(α)`, `ψ(β)`, `ψ(f)`. -/
@[montpellier "140-3, 517"]
theorem theoreme_p517 (h : Function.Injective D.iC) (hA : D.HypA) :
    ∃! χ : D₁.SM0 →* D.SM0, F.Compat χ :=
  ⟨F.psiSM he, F.compat_psiSM he, fun _ hχ =>
    DFunLike.coe_injective (F.compat_unique h hA hχ (F.compat_psiSM he))⟩

/-- **Corollaire, page 517**, (72), first square, for the group `M⁰` of the source: `ψ_M` extends
`ψ`. -/
@[montpellier "140-3, 517"]
theorem corollaire_p517 (h₁ : Function.Injective D₁.iC) (h : Function.Injective D.iC) (c : C₁) :
    F.psiM he (pullInr (D₁.exact_G h₁) c) = pullInr (D.exact_G h) (F.ψ c) :=
  Subtype.ext (Prod.ext (map_one (F.psiGam he)) (F.psiG_iC he c))

/-- **Corollaire, page 517**, (72), second square: `ψ_M` induces `ψ_Γ`. -/
@[montpellier "140-3, 517"]
theorem pullFst_psiM (x : D₁.M0) :
    pullFst D.deltaGam D.deltaG (F.psiM he x) = F.psiGam he (pullFst _ _ x) := rfl

/-- `ψ_M` is induced by the homomorphism of the Théorème of page 517. -/
theorem pullSnd_psiSM (x : D₁.SM0) :
    pullSnd D.deltaB D.deltaM (F.psiSM he x) = F.psiM he (pullSnd _ _ x) := rfl

end Hom

/-! ### The normalisers of pages 539 and 540, and the relation of loops of page 533 -/

section Normaliser

variable {G : Type*} [Group G]

lemma generator_four {s x : G} (hs : s ^ 4 = 1) (hx : x ∈ Subgroup.zpowers s)
    (h : s ∈ Subgroup.zpowers x) : x = s ∨ x = s⁻¹ := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨m, hm⟩ := h
  have e (a b : ℤ) (hab : a % 4 = b % 4) : s ^ a = s ^ b := by
    rw [zpow_eq_zpow_iff_modEq]
    exact Int.ModEq.of_dvd (by exact_mod_cast orderOf_dvd_of_pow_eq_one hs) hab
  have hm' : s ^ (k * m) = s := (zpow_mul s k m).trans hm
  have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · left
    have h1 : s = 1 := by
      rw [← hm', zpow_mul, e k 0 h, zpow_zero, one_zpow]
    change s ^ k = s
    rw [h1, one_zpow]
  · left
    exact (e k 1 h).trans (zpow_one s)
  · left
    have h1 : s ^ 2 = 1 := by
      have h2 : s ^ (2 : ℤ) = s ^ (k * m * 2) := by rw [zpow_mul, hm']
      have h3 : k * m * 2 % 4 = 0 % 4 := by
        obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
        rw [hj, show 2 * j * m * 2 = 4 * (j * m) by ring, Int.mul_emod_right]
        rfl
      rw [e _ 0 h3, zpow_zero] at h2
      exact_mod_cast h2
    have h5 : s ^ k = 1 := by
      rw [e k 2 h]
      exact_mod_cast h1
    have h6 : s = 1 := by rw [← hm', zpow_mul, h5, one_zpow]
    change s ^ k = s
    rw [h5, h6]
  · right
    exact (e k (-1) (by omega)).trans (zpow_neg_one s)

lemma generator_six {s x : G} (hs : s ^ 6 = 1) (hx : x ∈ Subgroup.zpowers s)
    (h : s ∈ Subgroup.zpowers x) : x = s ∨ x = s⁻¹ := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨m, hm⟩ := h
  have e (a b : ℤ) (hab : a % 6 = b % 6) : s ^ a = s ^ b := by
    rw [zpow_eq_zpow_iff_modEq]
    exact Int.ModEq.of_dvd (by exact_mod_cast orderOf_dvd_of_pow_eq_one hs) hab
  have hm' : s ^ (k * m) = s := (zpow_mul s k m).trans hm
  have mul6 (d d' : ℤ) (hd : d * d' = 6) (hk : k % d = 0) : s ^ d' = 1 := by
    obtain ⟨j, rfl⟩ := Int.dvd_of_emod_eq_zero hk
    have h2 : s ^ d' = s ^ (d * j * m * d') := by rw [zpow_mul, hm']
    rw [h2, show d * j * m * d' = d * d' * (j * m) by ring, hd]
    exact (e _ 0 (by omega)).trans (zpow_zero s)
  have h6 : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h | h
  · left
    have h1 := mul6 6 1 rfl h
    rw [zpow_one] at h1
    change s ^ k = s
    rw [h1, one_zpow]
  · exact Or.inl ((e k 1 h).trans (zpow_one s))
  · right
    change s ^ k = s⁻¹
    rw [e k (-1 + 3) (by omega), zpow_add, mul6 2 3 rfl (by omega), mul_one, zpow_neg_one]
  · left
    change s ^ k = s
    rw [e k (1 + 2) (by omega), zpow_add, mul6 3 2 rfl (by omega), mul_one, zpow_one]
  · left
    change s ^ k = s
    rw [e k (1 + 3) (by omega), zpow_add, mul6 2 3 rfl (by omega), mul_one, zpow_one]
  · exact Or.inr ((e k (-1) (by omega)).trans (zpow_neg_one s))

/-- The normaliser of `⟨s⟩`, when `s` and `s⁻¹` are its only generators and `t s t⁻¹ = s⁻¹`. -/
lemma mem_normalizer_iff {s t : G} (ht : t * s * t⁻¹ = s⁻¹)
    (hs : ∀ x ∈ Subgroup.zpowers s, s ∈ Subgroup.zpowers x → x = s ∨ x = s⁻¹) (g : G) :
    (∀ x, x ∈ Subgroup.zpowers s ↔ g * x * g⁻¹ ∈ Subgroup.zpowers s) ↔
      g ∈ Subgroup.centralizer {s} ∨ ∃ z ∈ Subgroup.centralizer {s}, g = t * z := by
  have k (g : G) : g ∈ Subgroup.centralizer {s} ↔ g * s * g⁻¹ = s := by
    rw [Datum.mem_cent, mul_inv_eq_iff_eq_mul]
  have pw (n : ℤ) : g * s ^ n * g⁻¹ = (g * s * g⁻¹) ^ n := conj_zpow.symm
  constructor
  · intro h
    obtain ⟨y, hy⟩ : ∃ y, g * y * g⁻¹ = s := ⟨g⁻¹ * s * g, by group⟩
    have hy' : y ∈ Subgroup.zpowers s := (h y).2 (hy.symm ▸ Subgroup.mem_zpowers s)
    obtain ⟨n, rfl⟩ := hy'
    rcases hs _ ((h s).1 (Subgroup.mem_zpowers s)) ⟨n, (pw n).symm.trans hy⟩ with e | e
    · exact Or.inl ((k g).2 e)
    · refine Or.inr ⟨t⁻¹ * g, (k _).2 ?_, by group⟩
      have : t⁻¹ * g * s * (t⁻¹ * g)⁻¹ = t⁻¹ * (g * s * g⁻¹) * t := by group
      rw [this, e, ← ht]
      group
  · have key (h : g * s * g⁻¹ = s ∨ g * s * g⁻¹ = s⁻¹) (x : G) :
        x ∈ Subgroup.zpowers s ↔ g * x * g⁻¹ ∈ Subgroup.zpowers s := by
      constructor
      · rintro ⟨n, rfl⟩
        change g * s ^ n * g⁻¹ ∈ _
        rw [pw]
        rcases h with h | h
        · exact h.symm ▸ ⟨n, rfl⟩
        · exact h.symm ▸ zpow_mem (inv_mem (Subgroup.mem_zpowers s)) n
      · rintro ⟨n, hn⟩
        change s ^ n = g * x * g⁻¹ at hn
        have hx : x = g⁻¹ * s ^ n * g := by
          rw [hn]
          group
        rcases h with h | h
        · refine ⟨n, ?_⟩
          change s ^ n = x
          have e := pw n
          rw [h] at e
          rw [hx]
          nth_rw 2 [← e]
          group
        · refine ⟨-n, ?_⟩
          change s ^ (-n) = x
          have e := pw (-n)
          rw [h, inv_zpow, zpow_neg, inv_inv] at e
          rw [hx, ← e, zpow_neg]
          group
    rintro (h | ⟨z, hz, rfl⟩)
    · exact key (Or.inl ((k g).1 h))
    · refine key (Or.inr ?_)
      have : t * z * s * (t * z)⁻¹ = t * (z * s * z⁻¹) * t⁻¹ := by group
      rw [this, (k z).1 hz, ht]

/-- **Page 539**, (37) and (38): if `σ⁴ = 1` and `τσ = σ⁻¹τ`, the normaliser of the group generated
by `σ` is the union of `Z_σ` and `τ Z_σ`, where `Z_σ` is the centraliser of `σ`. -/
@[montpellier "140-3, 539"]
theorem normalizer_sigma {s t : G} (hs : s ^ 4 = 1) (ht : t * s * t⁻¹ = s⁻¹) (g : G) :
    (∀ x, x ∈ Subgroup.zpowers s ↔ g * x * g⁻¹ ∈ Subgroup.zpowers s) ↔
      g ∈ Subgroup.centralizer {s} ∨ ∃ z ∈ Subgroup.centralizer {s}, g = t * z :=
  mem_normalizer_iff ht (fun _ hx h => generator_four hs hx h) g

/-- **Page 540**, (41) and (42): the same for `ρ`, `ρ⁶ = 1`, and `τ′`, `τ′ρ = ρ⁻¹τ′`. -/
@[montpellier "140-3, 540"]
theorem normalizer_rho {s t : G} (hs : s ^ 6 = 1) (ht : t * s * t⁻¹ = s⁻¹) (g : G) :
    (∀ x, x ∈ Subgroup.zpowers s ↔ g * x * g⁻¹ ∈ Subgroup.zpowers s) ↔
      g ∈ Subgroup.centralizer {s} ∨ ∃ z ∈ Subgroup.centralizer {s}, g = t * z :=
  mem_normalizer_iff ht (fun _ hx h => generator_six hs hx h) g

/-- **Pages 539 and 540**: `τ` is not in `Z_σ` if and only if `σ² ≠ 1`, and the same for `τ′` and
`ρ`. This is the condition for the injectivity of (38) and (42). -/
@[montpellier "140-3, 540"]
theorem notMem_centralizer_iff {s t : G} (ht : t * s * t⁻¹ = s⁻¹) :
    t ∉ Subgroup.centralizer {s} ↔ s ^ 2 ≠ 1 := by
  rw [Datum.mem_cent, ← mul_inv_eq_iff_eq_mul, ht, sq, inv_eq_iff_mul_eq_one, ne_eq]

/-- Page 540: under the relations (1) of page 529, `ρ³ = σ²`, `ρ² = 1` is equivalent to `ρ = "−1"`,
where `"−1"` is `σ²`. -/
@[montpellier "140-3, 540"]
theorem rho_eq_neg_one_iff {r s : G} (h : r ^ 3 = s ^ 2) : r ^ 2 = 1 ↔ r = s ^ 2 := by
  rw [← h, pow_succ r 2, eq_comm (a := r), mul_eq_right]

/-- **Lemme, page 533**: an automorphism `u` that sends `σ` to a conjugate of `σ` or of `σ⁻¹` fixes
`"−1" = σ²`, which is central and of square 1. -/
@[montpellier "140-3, 533"]
theorem lemme_p533 {s : G} (hs : s ^ 4 = 1) (hc : s ^ 2 ∈ Subgroup.center G) (u : MulAut G)
    (hu : IsConj s (u s) ∨ IsConj s⁻¹ (u s)) : u (s ^ 2) = s ^ 2 := by
  have k (a : G) : a * s ^ 2 * a⁻¹ = s ^ 2 := by
    rw [Subgroup.mem_center_iff.1 hc a, mul_inv_cancel_right]
  rcases hu with h | h <;> obtain ⟨a, ha⟩ := isConj_iff.1 h
  · rw [map_pow, ← ha, conj_pow, k]
  · have e : s⁻¹ ^ 2 = s ^ 2 := by
      rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_add, hs]
    rw [map_pow, ← ha, conj_pow, e, k]

/-- **Pages 532 and 533**, (11) and (16), the relation of loops: let `σ² = "−1"` be fixed by `u`,
`u(ρ) = ζρ`, `u(σ) = ησ`, `ε₀ = σρ`. Then `u(ε₀) = ε₀^μ` is equivalent to `ζ = η l₁^ν`, `μ = 2ν +
1`, `l₁ = ε₁²`, `ε₁ = ρσ = σ(ε₀)`. In place of the power `l₁^ν`, `ν` in `ℤ̂`, we take any element
`y`; then `ε₀^{μ−1} = l₀^ν` is `σ(y)`, and the relation is `u(ε₀) = σ(y)ε₀`. -/
@[montpellier "140-3, 533"]
theorem loops_iff {r s z e y : G} (hs : s ^ 4 = 1)
    (u : MulAut G) (h2 : u (s ^ 2) = s ^ 2) (hr : u r = z * r) (hσ : u s = e * s) :
    u (s * r) = s * y * s⁻¹ * (s * r) ↔ z = e * y := by
  have h4 : (s ^ 2) * (s ^ 2) = 1 := by rw [← pow_add, hs]
  have h1 : u (s * r) = s ^ 2 * (s⁻¹ * e⁻¹ * z * r) := by
    have : s * r = s ^ 2 * (s⁻¹ * r) := by group
    rw [this, map_mul, h2, map_mul, map_inv, hσ, hr]
    group
  have h3 : s * y * s⁻¹ * (s * r) = s ^ 2 * (s⁻¹ * y * r) := by group
  rw [h1, h3, mul_right_inj, mul_left_inj, mul_assoc, mul_right_inj, inv_mul_eq_iff_eq_mul]

/-- The power `l₁^ν`, for an integer `ν`: `σ(l₁^ν) = l₀^ν = ε₀^{2ν}`, with `ε₁ = ρσ`, `ε₀ = σρ`. -/
theorem conj_loop_zpow (r s : G) (n : ℤ) :
    s * ((r * s) ^ 2) ^ n * s⁻¹ = (s * r) ^ (2 * n) := by
  have : s * (r * s) * s⁻¹ = s * r := by group
  rw [← this, conj_zpow, zpow_mul]
  norm_cast

end Normaliser

end Grothendieck.Folder140_3.GroupG
