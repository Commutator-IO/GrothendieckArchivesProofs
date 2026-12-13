/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00979: uniform presentation bounds on surjective towers

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.00979,
version 1 (posted 10 December 2026; the date line of the source reads 9 December 2026),
*Uniform presentation bounds on surjective towers* (https://hexagonmath.org/2612.00979v1; the
title in the source is *Uniform presentation bounds characterize ordinary finite-presentation
effectivity on countable surjective ring towers*): Lemma 2.1 and Theorem 1.1 (i), (ii) and the
criterion, read in the source posted on Hexagon.

Montpellier folder 37, pp. 92–97 (EGA I 10.10.5 without Noetherian hypothesis; letter to
Dieudonné of 27 August 1967). `Grothendieck/AlgebraicGeometry/Folder37.lean` proves that the
system `Mₙ = Aₙ/(X₀, X₁T, …, XₙTⁿ)` comes from no finitely presented module, because its
presentations need unboundedly many relations (`Folder37.no_finitePresentation_inducing`). The
paper proves the converse: bounded presentations always come from a finitely presented module.
The content is commutative algebra, hence the directory `RingTheory`.

## Setting

The paper's tower `A_{n+1} ↠ Aₙ` with `A = lim Aₙ` is written over `A`: `Aₙ = A/Jₙ` with
`J_{n+1} ⊆ Jₙ` (for a countable surjective tower `A → Aₙ` is onto). Of `A = lim Aₙ` only the
surjectivity of `A → lim A/Jₙ` is used: `IsLimComplete J A` (every sequence with
`a_{n+1} − aₙ ∈ Jₙ` has some `x` with `x − aₙ ∈ Jₙ` for all `n`). The `Aₙ`-module `Mₙ` is an
`A`-module; `M_{n+1} ⊗ Aₙ ≅ Mₙ` compatibly is a surjection `τₙ : M_{n+1} → Mₙ` with kernel
`Jₙ M_{n+1}`; a presentation `Aₙᵖ → Aₙ^q → Mₙ → 0` is a surjection `gₙ : A^q → Mₙ` and a map
`Lₙ : Aᵖ → A^q` with `ker gₙ = Lₙ(Aᵖ) + Jₙ A^q` (every matrix over `Aₙ` lifts to `A`). A
realization is a finitely presented `N` with surjections `φₙ : N → Mₙ` of kernel `Jₙ N`,
`τₙ ∘ φₙ₊₁ = φₙ`, i.e. compatible isomorphisms `N ⊗ Aₙ ≅ Mₙ`. Free modules of rank `2q` and
`2(p + q)` are written `A^q × A^q` and `(Aᵖ × A^q) × (Aᵖ × A^q)`.

## Main results

* `comp_fourStep`, `exists_equiv_of_range_eq`: the four block operations of Lemma 2.1 carry
  `(g, 0)` to `(h, 0)` when `gB = h`, `hC = g`; hence two maps from a projective `P` with the
  same image differ, after padding, by an automorphism of `P × P`.
* `exists_compatible_doubling` (Lemma 2.1, over `A`): unrelated covers `gₙ : P → Xₙ` of a tower
  of modules become compatible after doubling, `uₙ = (gₙ, 0) ∘ Eₙ`, `Eₙ ∈ Aut(P × P)`.
* `exists_relations`: compatible relation columns, the limit of the second application of the
  lemma (`exists_limit_linearMap`, `isLimComplete_of_free`).
* `exists_uniform_covers`, `exists_finitePresentation_realization` (Theorem 1.1 (i)): with
  uniform `(p, q)`-presentations there is a finitely presented realization, the quotient of
  `A^{2q}` by `2(p + q)` relations.
* `uniform_presentations_of_realization` (Theorem 1.1, necessity): a finitely presented
  realization gives uniform `(p, q)`-presentations.
* `exists_adic_covers`, `exists_adic_finitePresentation_realization` (Theorem 1.1 (ii)): for
  `Jₙ = I^{n+1}`, `A` `I`-adically precomplete (`IsPrecomplete I A`, `I` arbitrary), a
  realization with `q` generators and `2(p + q)` relations. `sup_mul_smul_eq_top` is the
  nilpotent Nakayama step that makes lifted generators generate.

## Implementation notes

Over `A` every matrix over `Aₙ` lifts, so the elementary matrices of Lemma 2.1 (needed in the
paper to lift invertible matrices across `R_{n+1} ↠ Rₙ`) become automorphisms of `P × P` over
`A`; the lemma is proved for maps `gₙ` with `τₙ(gₙ₊₁(P)) = gₙ(P)`, which covers both of its
uses (covers of `Mₙ`, and relations modulo `Jₙ`, in `V/JₙV`). In case (ii) the paper's
Schanuel step `Kₙ ⊕ A^q ≅ Lₙ ⊕ A^q` is replaced by the same automorphism
(`exists_equiv_of_range_eq` for the two covers `Fₙ`, `gₙ` of `Mₙ`).

## Discrepancies

No mathematical error found. The statements of Theorem 1.1 (i)–(ii), Lemma 2.1 and their proofs
check as written; the hypothesis `A = lim Aₙ` is used only through the surjectivity of
`A → lim Aₙ`, and in (ii) only precompleteness. Bibliographic: the source's date line
(9 December 2026) precedes the posting date by a day, its title differs from the listed one,
and its author line names two AI systems (« GPT-6 Astra » and « Gemini 4 Neon »).

## Not formalised

Theorem 1.1 (iii) (semilocal `A`: `q` generators and `p` relations; residue-field dimensions
and Nakayama) and (iv) with Proposition 3.1: the counterexample `B = R ⋉ M`,
`R = k[t]_{(t)}[[s]]`, `M` the null sequences of `∏ (t, s^j)`, with `lim B/(t, s^{n+1})` not
finitely presented and `Tor₁(B/tB, B/sᵃ) ≠ 0`. It would need the idealization by a module of
null sequences, its `s`-adic completeness, `R/tR ≅ k[[s]]` and Krull's theorem for the finite
`R`-modules `(t, s^j)`, none of which is at hand in Mathlib for this ring; not attempted. The
proof was checked by hand and no gap found (`tR`, `tEⱼ` closed by Krull, `λⱼ` well defined
because `R/tR ≅ k[[s]]`, `Φ` onto `∏ k / ⊕ k` and zero on `𝔫J`, `B/tB` not separated).

## References

* Alderliefste, hexagon:2612.00979v1, https://hexagonmath.org/2612.00979v1
* A. Grothendieck, folder 37, pp. 92–97 (letter to Dieudonné of 27 August 1967)
* `Grothendieck/AlgebraicGeometry/Folder37.lean`
* [EGA I] 10.10.5; [EGA IV₄] 18.3.2.1; [Stacks] Tags 0D4B, 0315
-/

@[expose] public section


namespace Grothendieck.Alderliefste2612_00979

open Submodule LinearMap Function

variable {A : Type*} [CommRing A]

section Stabilization

variable {P X : Type*} [AddCommGroup P] [Module A P] [AddCommGroup X] [Module A X]

/-- The block upper unipotent automorphism `(x, y) ↦ (x + f y, y)` of `P × P`. -/
def blockUpper (f : P →ₗ[A] P) : (P × P) ≃ₗ[A] (P × P) :=
  LinearEquiv.ofLinearMap ((LinearMap.fst A P P + f ∘ₗ LinearMap.snd A P P).prod
      (LinearMap.snd A P P))
    ((LinearMap.fst A P P - f ∘ₗ LinearMap.snd A P P).prod (LinearMap.snd A P P))
    (LinearMap.ext fun v => by simp) (LinearMap.ext fun v => by simp)

/-- The block lower unipotent automorphism `(x, y) ↦ (x, y + f x)` of `P × P`. -/
def blockLower (f : P →ₗ[A] P) : (P × P) ≃ₗ[A] (P × P) :=
  LinearEquiv.ofLinearMap ((LinearMap.fst A P P).prod
      (LinearMap.snd A P P + f ∘ₗ LinearMap.fst A P P))
    ((LinearMap.fst A P P).prod (LinearMap.snd A P P - f ∘ₗ LinearMap.fst A P P))
    (LinearMap.ext fun v => by simp) (LinearMap.ext fun v => by simp)

@[simp] lemma blockUpper_apply (f : P →ₗ[A] P) (v : P × P) :
    blockUpper f v = (v.1 + f v.2, v.2) := rfl

@[simp] lemma blockLower_apply (f : P →ₗ[A] P) (v : P × P) :
    blockLower f v = (v.1, v.2 + f v.1) := rfl

/-- The four block operations of Lemma 2.1, `(g,0) ↦ (g,h) ↦ (0,h) ↦ (h,h) ↦ (h,0)`, as one
automorphism of `P × P` (rows act on the right, so the composite is `E₁ E₂ E₃ E₄`). -/
def fourStep (B C : P →ₗ[A] P) : (P × P) ≃ₗ[A] (P × P) :=
  (blockUpper (-LinearMap.id)).trans
    ((blockLower LinearMap.id).trans ((blockLower (-C)).trans (blockUpper B)))

/-- The identity behind Lemma 2.1: if `g B = h` and `h C = g`, the four block operations
carry the padded row `(g, 0)` to `(h, 0)`. -/
theorem comp_fourStep {g h : P →ₗ[A] X} {B C : P →ₗ[A] P} (hB : g ∘ₗ B = h)
    (hC : h ∘ₗ C = g) :
    (g ∘ₗ LinearMap.fst A P P) ∘ₗ (fourStep B C).toLinearMap = h ∘ₗ LinearMap.fst A P P := by
  have hB' : ∀ z, g (B z) = h z := fun z => LinearMap.congr_fun hB z
  have hC' : ∀ z, h (C z) = g z := fun z => LinearMap.congr_fun hC z
  refine LinearMap.ext fun v => ?_
  simp only [fourStep, LinearMap.coe_comp, LinearEquiv.coe_coe, comp_apply,
    LinearEquiv.trans_apply, blockUpper_apply, blockLower_apply, LinearMap.fst_apply,
    LinearMap.neg_apply, LinearMap.id_apply, map_add, map_neg, hB', hC']
  abel

/-- One step of Lemma 2.1: two maps `g, h : P → X` from a projective module with the same
image differ, after padding by `P`, by an automorphism of `P × P`. -/
theorem exists_equiv_of_range_eq [Module.Projective A P] {g h : P →ₗ[A] X}
    (hgh : range g = range h) :
    ∃ e : (P × P) ≃ₗ[A] (P × P),
      (g ∘ₗ LinearMap.fst A P P) ∘ₗ e.toLinearMap = h ∘ₗ LinearMap.fst A P P := by
  obtain ⟨B, hB⟩ := Module.projective_lifting_property g.rangeRestrict
    (h.codRestrict (range g) fun x => hgh ▸ mem_range_self h x) g.surjective_rangeRestrict
  obtain ⟨C, hC⟩ := Module.projective_lifting_property h.rangeRestrict
    (g.codRestrict (range h) fun x => hgh ▸ mem_range_self g x) h.surjective_rangeRestrict
  refine ⟨fourStep B C, comp_fourStep (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)⟩
  · simpa using congrArg Subtype.val (LinearMap.congr_fun hB x)
  · simpa using congrArg Subtype.val (LinearMap.congr_fun hC x)

/-- **Lemma 2.1** (compatible generators after stabilization), over a fixed ring. Let
`τₙ : X_{n+1} → Xₙ` be maps of modules and `gₙ : P → Xₙ` maps from a projective module with
`τₙ(gₙ₊₁(P)) = gₙ(P)` (in the paper `P = Aʳ` and all `gₙ`, `τₙ` are surjective). Then there are
automorphisms `Eₙ` of `P × P` such that the doubled rows `uₙ = (gₙ, 0) ∘ Eₙ` are compatible:
`τₙ ∘ uₙ₊₁ = uₙ`. Each `uₙ` has the image of `gₙ`. -/
theorem exists_compatible_doubling [Module.Projective A P] {X : ℕ → Type*}
    [∀ n, AddCommGroup (X n)] [∀ n, Module A (X n)] (τ : ∀ n, X (n + 1) →ₗ[A] X n)
    (g : ∀ n, P →ₗ[A] X n) (hg : ∀ n, range (τ n ∘ₗ g (n + 1)) = range (g n)) :
    ∃ E : ℕ → (P × P) ≃ₗ[A] (P × P), ∀ n,
      τ n ∘ₗ ((g (n + 1) ∘ₗ LinearMap.fst A P P) ∘ₗ (E (n + 1)).toLinearMap) =
        (g n ∘ₗ LinearMap.fst A P P) ∘ₗ (E n).toLinearMap := by
  choose e he using fun n => exists_equiv_of_range_eq (hg n)
  let E : ℕ → (P × P) ≃ₗ[A] (P × P) := fun n =>
    Nat.rec (LinearEquiv.refl A (P × P)) (fun n E => E.trans (e n)) n
  refine ⟨E, fun n => LinearMap.ext fun v => ?_⟩
  have := LinearMap.congr_fun (he n) (E n v)
  simpa [E] using this

end Stabilization

section Submodules

variable {V W M M' : Type*} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']

lemma map_smul_top_le (J : Ideal A) (f : V →ₗ[A] W) :
    map f (J • (⊤ : Submodule A V)) ≤ J • ⊤ := by
  rw [map_smul'']; exact smul_mono_right _ le_top

/-- If `J` kills `M`, the kernel of any map to `M` contains `J V`. -/
lemma smul_top_le_ker {J : Ideal A} (hJ : J • (⊤ : Submodule A M) = ⊥) (F : V →ₗ[A] M) :
    J • (⊤ : Submodule A V) ≤ ker F := by
  rw [← comap_bot, ← map_le_iff_le_comap]
  exact (map_smul_top_le J F).trans hJ.le

/-- `J` kills `M` if `M` is a quotient of a module by a submodule containing `J V`. -/
lemma smul_top_eq_bot {J : Ideal A} (g : V →ₗ[A] M) (hg : Surjective g)
    (hJ : J • (⊤ : Submodule A V) ≤ ker g) : J • (⊤ : Submodule A M) = ⊥ := by
  rw [← range_eq_top.2 hg, range_eq_map, ← map_smul'', eq_bot_iff, map_le_iff_le_comap,
    comap_bot]
  exact hJ

/-- The kernels of a compatible pair of covers: the kernel at level `n` is that at level
`n + 1` plus `Jₙ V` (the surjectivity of `K_{n+1} → Kₙ` in the proof of Theorem 1.1). -/
lemma ker_le_ker_sup {F' : V →ₗ[A] M'} {F : V →ₗ[A] M} {τ : M' →ₗ[A] M} (hF' : Surjective F')
    (h : τ ∘ₗ F' = F) {J : Ideal A} (hτ : ker τ = J • ⊤) :
    ker F ≤ ker F' ⊔ J • ⊤ := by
  intro v hv
  have h1 : F' v ∈ map F' (J • ⊤) := by
    rw [map_smul'', ← range_eq_map, range_eq_top.2 hF', ← hτ, mem_ker,
      ← LinearMap.comp_apply, h]
    exact hv
  obtain ⟨w, hw, hwv⟩ := h1
  refine (add_sub_cancel w v) ▸ add_mem (mem_sup_right hw) (mem_sup_left ?_)
  rw [mem_ker, map_sub, hwv, sub_self]

/-- From the kernel of a padded cover to `p + q` relations modulo `J`: if
`K = ψ (ker g × V₀)` with `ker g = L(Aᵖ) + J V₀`, and `J V ⊆ K`, then
`K = ψ(L × id)(Aᵖ × V₀) + J V`. -/
lemma range_sup_eq {V₀ Q : Type*} [AddCommGroup V₀] [Module A V₀] [AddCommGroup Q]
    [Module A Q] (J : Ideal A) (L : Q →ₗ[A] V₀) (g : V₀ →ₗ[A] M)
    (hL : ker g = range L ⊔ J • ⊤) (ψ : V₀ × V₀ →ₗ[A] V) {K : Submodule A V}
    (hK : K = map ψ ((ker g).prod ⊤)) (hJK : J • ⊤ ≤ K) :
    range (ψ ∘ₗ L.prodMap LinearMap.id) ⊔ J • ⊤ = K := by
  have hsplit : (ker g).prod (⊤ : Submodule A V₀) =
      (range L).prod ⊤ ⊔ (J • (⊤ : Submodule A V₀)).prod ⊥ := by
    rw [hL, prod_sup_prod, sup_bot_eq]
  have hr : range (ψ ∘ₗ L.prodMap LinearMap.id) = map ψ ((range L).prod ⊤) := by
    rw [range_comp, range_prodMap, range_id]
  have hJ' : map ψ ((J • (⊤ : Submodule A V₀)).prod ⊥) ≤ J • ⊤ := by
    rw [← map_inl, ← map_comp]
    exact map_smul_top_le J _
  refine le_antisymm (sup_le ?_ hJK) ?_
  · rw [hK, hsplit, Submodule.map_sup, hr]; exact le_sup_left
  · rw [hK, hsplit, Submodule.map_sup, hr]; exact sup_le_sup_left hJ' _

/-- If `a - b` takes values in `W`, then `a` and `b` have the same image modulo `W`. -/
lemma range_sup_le_of_sub_mem {a b : V →ₗ[A] W} {U : Submodule A W}
    (h : ∀ x, a x - b x ∈ U) : range a ⊔ U ≤ range b ⊔ U := by
  refine sup_le ?_ le_sup_right
  rintro _ ⟨x, rfl⟩
  exact (sub_add_cancel (a x) (b x)) ▸
    add_mem (mem_sup_right (h x)) (mem_sup_left (mem_range_self b x))

end Submodules

section Limits

variable {V P : Type*} [AddCommGroup V] [Module A V] [AddCommGroup P] [Module A P]

/-- `V` is complete for the filtration `Jₙ V`: every sequence whose successive differences lie
in `Jₙ V` has a limit modulo every `Jₙ V` (the surjectivity of `V → lim V/JₙV`). -/
def IsLimComplete (J : ℕ → Ideal A) (V : Type*) [AddCommGroup V] [Module A V] : Prop :=
  ∀ v : ℕ → V, (∀ n, v (n + 1) - v n ∈ J n • (⊤ : Submodule A V)) →
    ∃ x, ∀ n, x - v n ∈ J n • (⊤ : Submodule A V)

lemma mem_smul_top_of_coord {J : Ideal A} {ι : Type*} [Finite ι] (b : Module.Basis ι A V)
    (x : V) (hx : ∀ i, b.repr x i ∈ J) : x ∈ J • (⊤ : Submodule A V) := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x]
  exact sum_mem fun i _ => smul_mem_smul (hx i) mem_top

lemma coord_mem_of_mem_smul_top {J : Ideal A} {ι : Type*} (b : Module.Basis ι A V)
    {x : V} (hx : x ∈ J • (⊤ : Submodule A V)) (i : ι) : b.repr x i ∈ J := by
  have := map_smul_top_le J (b.coord i) (mem_map_of_mem hx)
  rwa [smul_eq_mul, Ideal.mul_top] at this

/-- A finite free module over a complete ring is complete. -/
lemma isLimComplete_of_free {J : ℕ → Ideal A} (hA : IsLimComplete J A) [Module.Free A V]
    [Module.Finite A V] : IsLimComplete J V := by
  intro v hv
  let b := Module.Free.chooseBasis A V
  have hc : ∀ i n, b.repr (v (n + 1)) i - b.repr (v n) i ∈ J n • (⊤ : Submodule A A) := by
    intro i n
    rw [smul_eq_mul, Ideal.mul_top, ← Finsupp.sub_apply, ← map_sub]
    exact coord_mem_of_mem_smul_top b (hv n) i
  choose y hy using fun i => hA (fun n => b.repr (v n) i) (hc i)
  refine ⟨b.equivFun.symm y, fun n => mem_smul_top_of_coord b _ fun i => ?_⟩
  have := hy i n
  rw [smul_eq_mul, Ideal.mul_top] at this
  have hx : b.repr (b.equivFun.symm y) i = y i := by
    rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
  rwa [map_sub, Finsupp.sub_apply, hx]

/-- Limits of linear maps from a finite free module. -/
lemma exists_limit_linearMap {J : ℕ → Ideal A} (hV : IsLimComplete J V) [Module.Free A P]
    [Module.Finite A P] (c : ℕ → P →ₗ[A] V)
    (hc : ∀ n x, c (n + 1) x - c n x ∈ J n • (⊤ : Submodule A V)) :
    ∃ c' : P →ₗ[A] V, ∀ n x, c' x - c n x ∈ J n • (⊤ : Submodule A V) := by
  let b := Module.Free.chooseBasis A P
  choose y hy using fun i => hV (fun n => c n (b i)) (fun n => hc n (b i))
  refine ⟨b.constr A y, fun n x => ?_⟩
  have hle : (⊤ : Submodule A P) ≤ comap (b.constr A y - c n) (J n • ⊤) := by
    rw [← b.span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    simpa [b.constr_basis] using hy i n
  simpa using hle (mem_top (x := x))

/-- **Compatible relations** (the second application of Lemma 2.1 in the proof of
Theorem 1.1). Let `V` be complete for `Jₙ V`, `Kₙ ⊆ V` submodules with `K_{n+1} ⊆ Kₙ ⊆
K_{n+1} + Jₙ V`, each generated modulo `Jₙ V` by the image of `sₙ : P → V`, `P` finite free.
Then one map `c : P × P → V` generates every `Kₙ` modulo `Jₙ V`. -/
theorem exists_relations {J : ℕ → Ideal A} (hJ : ∀ n, J (n + 1) ≤ J n)
    (hV : IsLimComplete J V) [Module.Free A P] [Module.Finite A P] (K : ℕ → Submodule A V)
    (hK : ∀ n, K (n + 1) ≤ K n) (hK' : ∀ n, K n ≤ K (n + 1) ⊔ J n • ⊤) (s : ℕ → P →ₗ[A] V)
    (hs : ∀ n, range (s n) ⊔ J n • ⊤ = K n) :
    ∃ c : P × P →ₗ[A] V, ∀ n, range c ⊔ J n • ⊤ = K n := by
  let W : ℕ → Submodule A V := fun n => J n • ⊤
  have hW : ∀ n, W (n + 1) ≤ W n := fun n => smul_mono_left (hJ n)
  let τ : ∀ n, (V ⧸ W (n + 1)) →ₗ[A] (V ⧸ W n) := fun n =>
    (W (n + 1)).mapQ (W n) LinearMap.id (hW n)
  let g : ∀ n, P →ₗ[A] V ⧸ W n := fun n => (W n).mkQ ∘ₗ s n
  have hmap : ∀ n, range (g n) = map (W n).mkQ (K n) := by
    intro n
    rw [range_comp, ← hs n, Submodule.map_sup, mkQ_map_self, sup_bot_eq]
  have hsucc : ∀ n, range (s (n + 1)) ⊔ W n = K n := by
    intro n
    have hWK : W n ≤ K n := (le_sup_right).trans (hs n).le
    refine le_antisymm (sup_le ((le_sup_left.trans (hs (n + 1)).le).trans (hK n)) hWK) ?_
    calc K n ≤ K (n + 1) ⊔ W n := hK' n
      _ = range (s (n + 1)) ⊔ W (n + 1) ⊔ W n := by rw [hs (n + 1)]
      _ = range (s (n + 1)) ⊔ W n := by rw [sup_assoc, sup_eq_right.2 (hW n)]
  have hg : ∀ n, range (τ n ∘ₗ g (n + 1)) = range (g n) := by
    intro n
    have : τ n ∘ₗ g (n + 1) = (W n).mkQ ∘ₗ s (n + 1) := by
      simp only [g, τ, ← LinearMap.comp_assoc, mapQ_mkQ, LinearMap.comp_id]
    rw [this, hmap, range_comp, ← hsucc n, Submodule.map_sup, mkQ_map_self, sup_bot_eq]
  obtain ⟨E, hE⟩ := exists_compatible_doubling τ g hg
  let c : ℕ → P × P →ₗ[A] V := fun n => (s n ∘ₗ LinearMap.fst A P P) ∘ₗ (E n).toLinearMap
  have hc : ∀ n x, c (n + 1) x - c n x ∈ W n := by
    intro n x
    have := LinearMap.congr_fun (hE n) x
    simp only [LinearMap.coe_comp, comp_apply, g, τ, mkQ_apply, mapQ_apply,
      LinearMap.id_apply] at this
    exact (Submodule.Quotient.eq _).1 this
  have hrange : ∀ n, range (c n) = range (s n) := by
    intro n
    rw [range_comp_of_range_eq_top _ (LinearEquiv.range (E n)),
      range_comp_of_range_eq_top _ Submodule.range_fst]
  obtain ⟨c', hc'⟩ := exists_limit_linearMap hV c hc
  refine ⟨c', fun n => ?_⟩
  rw [← hs n, ← hrange n]
  exact le_antisymm (range_sup_le_of_sub_mem (hc' n))
    (range_sup_le_of_sub_mem fun x => by simpa using neg_mem (hc' n x))

end Limits

section Main

variable {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module A (M n)]

lemma ker_comp_fst {V₀ X : Type*} [AddCommGroup V₀] [Module A V₀] [AddCommGroup X]
    [Module A X] (g : V₀ →ₗ[A] X) : ker (g ∘ₗ LinearMap.fst A V₀ V₀) = (ker g).prod ⊤ := by
  rw [ker_comp, comap_fst]

/-- From compatible covers `Fₙ : V → Mₙ` with `ker Fₙ = c(R) + Jₙ V` to the module
`N = V / c(R)`: it is finitely presented and `N / Jₙ N ≅ Mₙ` compatibly (the maps `φₙ` are
surjective with kernel `Jₙ N`). -/
theorem realization_of_covers {J : ℕ → Ideal A} (τ : ∀ n, M (n + 1) →ₗ[A] M n)
    {V R : Type*} [AddCommGroup V] [Module A V] [Module.FinitePresentation A V]
    [AddCommGroup R] [Module A R] [Module.Finite A R] (c : R →ₗ[A] V)
    (F : ∀ n, V →ₗ[A] M n) (hF : ∀ n, Surjective (F n)) (hFτ : ∀ n, τ n ∘ₗ F (n + 1) = F n)
    (hker : ∀ n, ker (F n) = range c ⊔ J n • ⊤) :
    Module.FinitePresentation A (V ⧸ range c) ∧
      ∃ φ : ∀ n, (V ⧸ range c) →ₗ[A] M n, (∀ n, Surjective (φ n)) ∧
        (∀ n, ker (φ n) = J n • ⊤) ∧ ∀ n, τ n ∘ₗ φ (n + 1) = φ n := by
  refine ⟨Module.finitePresentation_of_surjective (range c).mkQ (range c).mkQ_surjective ?_,
    fun n => (range c).liftQ (F n) ((hker n).ge.trans' le_sup_left), fun n => ?_,
    fun n => ?_, fun n => ?_⟩
  · rw [ker_mkQ, range_eq_map]
    exact Module.Finite.fg_top.map c
  · intro m
    obtain ⟨v, rfl⟩ := hF n m
    exact ⟨(range c).mkQ v, by simp⟩
  · rw [ker_liftQ, hker n, Submodule.map_sup, mkQ_map_self, bot_sup_eq, map_smul'',
      ← range_eq_map, range_mkQ]
  · refine linearMap_qext _ ?_
    rw [LinearMap.comp_assoc, liftQ_mkQ, liftQ_mkQ, hFτ]

/-- **Theorem 1.1 (i)**, in covers. `A` is complete for a decreasing sequence of ideals `Jₙ`
(`Aₙ = A/Jₙ`), `Mₙ` are `A`-modules with surjections `τₙ : M_{n+1} → Mₙ` of kernel
`Jₙ M_{n+1}` (`M_{n+1} ⊗ Aₙ ≅ Mₙ`), and each `Mₙ` has a presentation `Aₙᵖ → Aₙ^q → Mₙ → 0`
(`gₙ : A^q → Mₙ` onto, `ker gₙ = Lₙ(Aᵖ) + Jₙ A^q`), unrelated from one `n` to the next. Then
there are compatible surjections `Fₙ : A^{2q} → Mₙ` and one map `c : A^{2(p+q)} → A^{2q}`
with `ker Fₙ = c(A^{2(p+q)}) + Jₙ A^{2q}` for every `n`. -/
@[montpellier "37, 92–97"]
theorem exists_uniform_covers (J : ℕ → Ideal A) (hJ : ∀ n, J (n + 1) ≤ J n)
    (hA : IsLimComplete J A) (τ : ∀ n, M (n + 1) →ₗ[A] M n) (hτ : ∀ n, Surjective (τ n))
    (hτker : ∀ n, ker (τ n) = J n • ⊤) {p q : ℕ} (g : ∀ n, (Fin q → A) →ₗ[A] M n)
    (hg : ∀ n, Surjective (g n)) (L : ℕ → (Fin p → A) →ₗ[A] (Fin q → A))
    (hL : ∀ n, ker (g n) = range (L n) ⊔ J n • ⊤) :
    ∃ (c : ((Fin p → A) × (Fin q → A)) × ((Fin p → A) × (Fin q → A)) →ₗ[A]
        (Fin q → A) × (Fin q → A)) (F : ∀ n, (Fin q → A) × (Fin q → A) →ₗ[A] M n),
      (∀ n, Surjective (F n)) ∧ (∀ n, τ n ∘ₗ F (n + 1) = F n) ∧
        ∀ n, ker (F n) = range c ⊔ J n • ⊤ := by
  obtain ⟨E, hE⟩ := exists_compatible_doubling τ g fun n => by
    rw [range_comp_of_range_eq_top _ (range_eq_top.2 (hg (n + 1))), range_eq_top.2 (hτ n),
      range_eq_top.2 (hg n)]
  let F : ∀ n, (Fin q → A) × (Fin q → A) →ₗ[A] M n := fun n =>
    (g n ∘ₗ LinearMap.fst A (Fin q → A) (Fin q → A)) ∘ₗ (E n).toLinearMap
  have hFτ : ∀ n, τ n ∘ₗ F (n + 1) = F n := hE
  have hF : ∀ n, Surjective (F n) := fun n =>
    (hg n).comp (Prod.fst_surjective.comp (E n).surjective)
  have hJM : ∀ n, J n • (⊤ : Submodule A (M n)) = ⊥ := fun n =>
    smul_top_eq_bot (g n) (hg n) (le_sup_right.trans (hL n).ge)
  have hK : ∀ n, ker (F n) = map (E n).symm.toLinearMap ((ker (g n)).prod ⊤) := fun n => by
    rw [ker_comp, ker_comp_fst, comap_equiv_eq_map_symm]
  obtain ⟨c, hc⟩ := exists_relations hJ (isLimComplete_of_free hA) (fun n => ker (F n))
    (fun n => (hFτ n) ▸ ker_le_ker_comp (F (n + 1)) (τ n))
    (fun n => ker_le_ker_sup (hF (n + 1)) (hFτ n) (hτker n))
    (fun n => (E n).symm.toLinearMap ∘ₗ (L n).prodMap LinearMap.id)
    (fun n => range_sup_eq (J n) (L n) (g n) (hL n) _ (hK n) (smul_top_le_ker (hJM n) (F n)))
  exact ⟨c, F, hF, hFτ, fun n => (hc n).symm⟩

/-- **Theorem 1.1 (i)**: under uniform presentations, there is a finitely presented
`A`-module `N`, the quotient of `A^{2q}` by `2(p + q)` relations, with compatible
isomorphisms `N/JₙN ≅ Mₙ` (`φₙ` onto with kernel `Jₙ N`). -/
@[montpellier "37, 92–97"]
theorem exists_finitePresentation_realization (J : ℕ → Ideal A) (hJ : ∀ n, J (n + 1) ≤ J n)
    (hA : IsLimComplete J A) (τ : ∀ n, M (n + 1) →ₗ[A] M n) (hτ : ∀ n, Surjective (τ n))
    (hτker : ∀ n, ker (τ n) = J n • ⊤) {p q : ℕ} (g : ∀ n, (Fin q → A) →ₗ[A] M n)
    (hg : ∀ n, Surjective (g n)) (L : ℕ → (Fin p → A) →ₗ[A] (Fin q → A))
    (hL : ∀ n, ker (g n) = range (L n) ⊔ J n • ⊤) :
    ∃ c : ((Fin p → A) × (Fin q → A)) × ((Fin p → A) × (Fin q → A)) →ₗ[A]
        (Fin q → A) × (Fin q → A),
      Module.FinitePresentation A (((Fin q → A) × (Fin q → A)) ⧸ range c) ∧
      ∃ φ : ∀ n, (((Fin q → A) × (Fin q → A)) ⧸ range c) →ₗ[A] M n,
        (∀ n, Surjective (φ n)) ∧ (∀ n, ker (φ n) = J n • ⊤) ∧
          ∀ n, τ n ∘ₗ φ (n + 1) = φ n := by
  obtain ⟨c, F, hF, hFτ, hker⟩ := exists_uniform_covers J hJ hA τ hτ hτker g hg L hL
  exact ⟨c, realization_of_covers τ c F hF hFτ hker⟩

/-- **Theorem 1.1, necessity**: a finitely presented `N` with `N/JₙN ≅ Mₙ` gives
presentations `A^p → A^q → Mₙ → 0` modulo `Jₙ` with `p`, `q` independent of `n`. -/
@[montpellier "37, 92–97"]
theorem uniform_presentations_of_realization (J : ℕ → Ideal A) {N : Type*} [AddCommGroup N]
    [Module A N] [Module.FinitePresentation A N] (φ : ∀ n, N →ₗ[A] M n)
    (hφ : ∀ n, Surjective (φ n)) (hker : ∀ n, ker (φ n) = J n • ⊤) :
    ∃ (p q : ℕ) (g : ∀ n, (Fin q → A) →ₗ[A] M n) (L : (Fin p → A) →ₗ[A] (Fin q → A)),
      (∀ n, Surjective (g n)) ∧ ∀ n, ker (g n) = range L ⊔ J n • ⊤ := by
  obtain ⟨q, p, G, γ, hG, hex⟩ := Module.FinitePresentation.exists_fin' A N
  refine ⟨p, q, fun n => φ n ∘ₗ G, γ, fun n => (hφ n).comp hG, fun n => ?_⟩
  have hJ : J n • (⊤ : Submodule A N) = map G (J n • ⊤) := by
    rw [map_smul'', ← range_eq_map, range_eq_top.2 hG]
  rw [ker_comp, hker n, hJ, comap_map_eq, (LinearMap.exact_iff.1 hex), sup_comm]

end Main

section Adic

variable {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module A (M n)]

/-- An `I`-adically precomplete module is complete for the filtration `I^{n+1}`. -/
lemma isLimComplete_pow (I : Ideal A) {V : Type*} [AddCommGroup V] [Module A V]
    [IsPrecomplete I V] : IsLimComplete (fun n => I ^ (n + 1)) V := by
  intro v hv
  have htel : ∀ m n, m ≤ n → v n - v m ∈ I ^ (m + 1) • (⊤ : Submodule A V) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      rw [← sub_add_sub_cancel]
      exact add_mem (smul_mono_left (Ideal.pow_le_pow_right (by omega)) (hv k)) ih
  obtain ⟨x, hx⟩ := IsPrecomplete.prec ‹_› (f := v) fun {m n} hmn => by
    rw [SModEq.sub_mem, ← neg_sub]
    exact neg_mem (smul_mono_left (Ideal.pow_le_pow_right (by omega)) (htel m n hmn))
  refine ⟨x, fun n => ?_⟩
  have h1 := SModEq.sub_mem.1 (hx (n + 1))
  rw [← sub_add_sub_cancel x (v (n + 1)) (v n)]
  exact add_mem (by simpa using neg_mem h1) (hv n)

/-- Nakayama for a nilpotent ideal, in the form used below: if `N + 𝔞 X = X` and
`N + 𝔟 X = X`, then `N + 𝔞𝔟 X = X`. -/
lemma sup_mul_smul_eq_top {X : Type*} [AddCommGroup X] [Module A X] {N : Submodule A X}
    {a b : Ideal A} (ha : N ⊔ a • ⊤ = ⊤) (hb : N ⊔ b • ⊤ = ⊤) : N ⊔ (a * b) • ⊤ = ⊤ := by
  refine eq_top_iff.2 ?_
  calc (⊤ : Submodule A X) = N ⊔ a • ⊤ := ha.symm
    _ = N ⊔ a • (N ⊔ b • ⊤) := by rw [hb]
    _ ≤ N ⊔ (a * b) • ⊤ := by
      rw [Submodule.smul_sup, Submodule.mul_smul, ← sup_assoc]
      exact sup_le_sup_right (sup_le le_rfl smul_le_right) _

/-- **Theorem 1.1 (ii)**, in covers: for an adic tower `Aₙ = A/I^{n+1}` (`A` `I`-adically
precomplete, `I` arbitrary) there are compatible surjections `Fₙ : A^q → Mₙ` and one map
`c : A^{2(p+q)} → A^q` with `ker Fₙ = c(A^{2(p+q)}) + I^{n+1} A^q` for every `n`. -/
@[montpellier "37, 92–97"]
theorem exists_adic_covers (I : Ideal A) [IsPrecomplete I A] (τ : ∀ n, M (n + 1) →ₗ[A] M n)
    (hτ : ∀ n, Surjective (τ n)) (hτker : ∀ n, ker (τ n) = I ^ (n + 1) • ⊤) {p q : ℕ}
    (g : ∀ n, (Fin q → A) →ₗ[A] M n) (hg : ∀ n, Surjective (g n))
    (L : ℕ → (Fin p → A) →ₗ[A] (Fin q → A))
    (hL : ∀ n, ker (g n) = range (L n) ⊔ I ^ (n + 1) • ⊤) :
    ∃ (c : ((Fin p → A) × (Fin q → A)) × ((Fin p → A) × (Fin q → A)) →ₗ[A] (Fin q → A))
      (F : ∀ n, (Fin q → A) →ₗ[A] M n),
      (∀ n, Surjective (F n)) ∧ (∀ n, τ n ∘ₗ F (n + 1) = F n) ∧
        ∀ n, ker (F n) = range c ⊔ I ^ (n + 1) • ⊤ := by
  let F : ∀ n, (Fin q → A) →ₗ[A] M n := fun n =>
    Nat.rec (motive := fun n => (Fin q → A) →ₗ[A] M n) (g 0)
      (fun n F => Classical.choose (Module.projective_lifting_property (τ n) F (hτ n))) n
  have hFτ : ∀ n, τ n ∘ₗ F (n + 1) = F n := fun n =>
    Classical.choose_spec (Module.projective_lifting_property (τ n) (F n) (hτ n))
  have hJM : ∀ n, I ^ (n + 1) • (⊤ : Submodule A (M n)) = ⊥ := fun n =>
    smul_top_eq_bot (g n) (hg n) (le_sup_right.trans (hL n).ge)
  have hF : ∀ n, Surjective (F n) := by
    intro n
    induction n with
    | zero => exact hg 0
    | succ n ih =>
      rw [← range_eq_top]
      have h1 : range (F (n + 1)) ⊔ I ^ (n + 1) • ⊤ = ⊤ := by
        rw [← hτker n, eq_top_iff]
        rintro m -
        obtain ⟨v, hv⟩ := ih (τ n m)
        have hm : m - F (n + 1) v ∈ ker (τ n) := by
          rw [mem_ker, map_sub, ← LinearMap.comp_apply, hFτ, hv, sub_self]
        exact (sub_add_cancel m (F (n + 1) v)) ▸
          add_mem (mem_sup_right hm) (mem_sup_left (mem_range_self _ v))
      have hle : I ^ (n + 1) * I ^ (n + 1) ≤ I ^ (n + 1 + 1) := by
        rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega)
      have h2 := sup_mul_smul_eq_top h1 h1
      rwa [eq_bot_iff.2 ((smul_mono_left hle).trans (hJM (n + 1)).le), sup_bot_eq] at h2
  choose e he using fun n => exists_equiv_of_range_eq (g := F n) (h := g n)
    (by rw [range_eq_top.2 (hF n), range_eq_top.2 (hg n)])
  have hK : ∀ n, ker (F n) =
      map (LinearMap.fst A (Fin q → A) (Fin q → A) ∘ₗ (e n).toLinearMap)
        ((ker (g n)).prod ⊤) := fun n => by
    rw [map_comp, ← ker_comp_fst (g n), ← he n, ker_comp,
      map_comap_eq_of_surjective (e n).surjective, ker_comp_fst, prod_map_fst]
  obtain ⟨c, hc⟩ := exists_relations (J := fun n => I ^ (n + 1))
    (fun n => Ideal.pow_le_pow_right (by omega))
    (isLimComplete_of_free (isLimComplete_pow I)) (fun n => ker (F n))
    (fun n => (hFτ n) ▸ ker_le_ker_comp (F (n + 1)) (τ n))
    (fun n => ker_le_ker_sup (hF (n + 1)) (hFτ n) (hτker n))
    (fun n => (LinearMap.fst A (Fin q → A) (Fin q → A) ∘ₗ (e n).toLinearMap) ∘ₗ
      (L n).prodMap LinearMap.id)
    (fun n => range_sup_eq _ (L n) (g n) (hL n) _ (hK n) (smul_top_le_ker (hJM n) (F n)))
  exact ⟨c, F, hF, hFτ, fun n => (hc n).symm⟩

/-- **Theorem 1.1 (ii)**: for an adic tower, a finitely presented realization `N` with `q`
generators and `2(p + q)` relations, `N/I^{n+1}N ≅ Mₙ` compatibly. -/
@[montpellier "37, 92–97"]
theorem exists_adic_finitePresentation_realization (I : Ideal A) [IsPrecomplete I A]
    (τ : ∀ n, M (n + 1) →ₗ[A] M n) (hτ : ∀ n, Surjective (τ n))
    (hτker : ∀ n, ker (τ n) = I ^ (n + 1) • ⊤) {p q : ℕ} (g : ∀ n, (Fin q → A) →ₗ[A] M n)
    (hg : ∀ n, Surjective (g n)) (L : ℕ → (Fin p → A) →ₗ[A] (Fin q → A))
    (hL : ∀ n, ker (g n) = range (L n) ⊔ I ^ (n + 1) • ⊤) :
    ∃ c : ((Fin p → A) × (Fin q → A)) × ((Fin p → A) × (Fin q → A)) →ₗ[A] (Fin q → A),
      Module.FinitePresentation A ((Fin q → A) ⧸ range c) ∧
      ∃ φ : ∀ n, ((Fin q → A) ⧸ range c) →ₗ[A] M n,
        (∀ n, Surjective (φ n)) ∧ (∀ n, ker (φ n) = I ^ (n + 1) • ⊤) ∧
          ∀ n, τ n ∘ₗ φ (n + 1) = φ n := by
  obtain ⟨c, F, hF, hFτ, hker⟩ := exists_adic_covers I τ hτ hτker g hg L hL
  exact ⟨c, realization_of_covers (J := fun n => I ^ (n + 1)) τ c F hF hFτ hker⟩

end Adic

end Grothendieck.Alderliefste2612_00979
