/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 133: finite `G`-sets, injections and the symmetric groups (pages 18–28)

Folder 133 of the Montpellier archive (transcription `transcripts/133/batch-01.fr.tex` and
`batch-02.fr.tex`, second transcription Book II, scan = page + 1, modernised reading
`transcripts/133/133.modern.tex`, section III). Pages 17–28 work with finite `G`-sets, the sets
`Mon(I, E)` of injections and `E^I` of maps, the functors on the category `ℰ` of finite sets and
injections, and the representations of the symmetric groups. The Burnside ring `k₀(G)` and the
rings `k_n(G) = k(G × 𝔖_n)` are not in Mathlib; what is proved here are the bijections and the
counts that the page's identities between classes rest on.

## Main results

* Page 18, against the page. `no_equivariant_sq_eq_sym2_add_pow2`,
  `no_equivariant_two_pow2_add_eq_sq`: for `G = ℤ/2` acting on `E = G`, the
  `G`-set `E × E` is isomorphic neither to `Sym² E ⊔ 𝔓₂(E)` nor to `𝔓₂(E) ⊔ 𝔓₂(E) ⊔ E`: the
  generator fixes no point of `E × E` and a point of either right-hand side (two, by hand). The
  number of fixed points is additive and multiplicative on finite `G`-sets, so it is a ring
  homomorphism on `k₀(G)` (by hand), and the page's boxed `σ_{-t}(E) λ_t(E) = 1` (in degree 2), its
  `E × E ≃ σ²(E) + λ²(E)` and its boxed `2λ²(E) + E = E²` fail in `k₀(ℤ/2)`. They hold for
  cardinalities, which is what the page checks (`2 d(d-1)/2 + d = d²`).
* Page 18, with the page. `sym2EquivSumPow2`, `sym2EquivSumPow2_map`: `Sym² E ≃ E ⊔ 𝔓₂(E)`,
  natural for injections, hence `σ²(E) = λ²(E) + E` for `G`-sets.
  `sigma_series_mul_one_sub`: `σ_t(L) = Σ Lⁱ tⁱ = (1 - tL)⁻¹`.
* Page 19, NB. `uniqueEmbFinZero`, `embFinOneEquiv`: `τ⁰(E) = 1`, `τ¹(E) = cl₀(E)`.
* Pages 19–20, the Proposition's decomposition. `embSumEquiv`, `card_emb_sum`: an injection
  `I_n ↪ E ⊔ F` is the part `H ⊂ I_n` sent into `E` with injections `H ↪ E`, `∁H ↪ F`;
  `embSumEquiv_comp` checks that the decomposition is natural in `E` and `F`. The identification
  of each summand with the induction product `τⁱ(E) * τʲ(F)` in `k_n(G)` is not formalised.
* Pages 21 and 23–24. `funEquivSigmaEmb`, `kerSetoid_comp`: a map `J → E` is a partition of `J`
  (by its fibres) with an injection of the quotient; the partition is unchanged by an injection
  `E ↪ E'`. So `H_J = ∐_Q h_Q`, the decomposition the Proposition of pp. 23–24 rests on.
  `embedding_connected`: `h_I = Mon(I, -)` is connected (a sub-functor whose complement is a
  sub-functor is empty or everything).
* Page 24, against the page. `not_injective_two_pt_to_pow`: the special functor `2h_{\{1\}}`
  (`E ↦ E ⊔ E`) is a direct summand of no `H_I`, since `H_I(\{*\})` has one element. The page's
  « ou encore … sommandes directs … de foncteurs de la forme H_I » fails;
  `not_injective_comp` shows `h_I` is a direct summand of `H_I` (the non-injective maps are a
  sub-functor), so special functors are direct summands of finite *sums* of `H_I`.
* Page 25. `IsEventuallyBijective` and `IsEventuallyBijective.comp`, `.of_comp_left`,
  `.of_comp_right`, `.pullback`: « deux parmi les trois » and stability by base change of the
  « équivalences ».
* Page 26. `not_injective_fold`: the fold `E ⊔ E → E`, a morphism of functors between two objects
  of `Ω`, is not injective: `Ω` is not a full subcategory.
* Page 28, against the NB. `regular_rep_F2`: over `𝔽₂` the regular representation of `𝔖₂` is a
  non-split extension of the trivial line by the trivial line, so `ρ₁² = 2ρ₂` in `R_{𝔽₂}(𝔖₂)`
  (by hand from it): the `ρ^α` are not linearly independent over `K(X)` for `X` over `𝔽₂`, and
  `R_k(1, *)` is not the polynomial ring on the `ρᵢ` for `k = 𝔽₂`, a local ring.

## Not formalised

The rings `k₀(G)`, `k_*(G)` with the induction product, and the Corollary of p. 20; the formula
of pp. 27–28 for the tensor power in `K(X, *)` (no `K`-theory of a ringed topos); the count of
p. 22 of the partitions of type `α`.
-/

@[expose] public section

namespace Grothendieck.Folder133

/-! ### Page 18 -/

section Page18

/-- `𝔓₂(E)`, the subsets with two elements. -/
abbrev Pow2 (E : Type*) [DecidableEq E] := {s : Finset E // s.card = 2}

/-- The action of `not` (the generator of `ℤ/2`, acting on `E = ℤ/2 = Bool`) on `𝔓₂(Bool)`. -/
def notPow2 (s : Pow2 Bool) : Pow2 Bool :=
  ⟨s.val.map ⟨not, Bool.not_injective⟩, by rw [Finset.card_map, s.property]⟩

/-- The action of `not` on `Sym² Bool ⊔ 𝔓₂(Bool)`. -/
def notSymPow (x : Sym2 Bool ⊕ Pow2 Bool) : Sym2 Bool ⊕ Pow2 Bool :=
  Sum.map (Sym2.map not) notPow2 x

/-- The action of `not` on `(𝔓₂(Bool) ⊔ 𝔓₂(Bool)) ⊔ Bool`. -/
def notPowPowE (x : (Pow2 Bool ⊕ Pow2 Bool) ⊕ Bool) : (Pow2 Bool ⊕ Pow2 Bool) ⊕ Bool :=
  Sum.map (Sum.map notPow2 notPow2) not x

/-- The unique element of `𝔓₂(Bool)`. -/
def pairBool : Pow2 Bool := ⟨Finset.univ, rfl⟩

theorem notPow2_pairBool : notPow2 pairBool = pairBool := Subtype.ext (by decide)

theorem not_fixed_sq (p : Bool × Bool) : (!p.1, !p.2) ≠ p := by
  intro h
  exact Bool.not_ne_self p.1 (congrArg Prod.fst h)

/-- **Page 18, against the page.** For `G = ℤ/2` acting on `E = G`, there is no `G`-equivariant
bijection `E × E ≃ Sym² E ⊔ 𝔓₂(E)`: the page's `E × E ≃ σ²(E) + λ²(E)` (and the coefficient of
`t²` in its boxed `σ_{-t}(E) λ_t(E) = 1`) fails for `G`-sets. -/
@[montpellier "133, 18"]
theorem no_equivariant_sq_eq_sym2_add_pow2 :
    ¬ ∃ Φ : Bool × Bool ≃ (Sym2 Bool ⊕ Pow2 Bool),
      ∀ p, Φ (!p.1, !p.2) = notSymPow (Φ p) := by
  rintro ⟨Φ, hΦ⟩
  set c : Sym2 Bool ⊕ Pow2 Bool := Sum.inl s(false, true)
  have hc : notSymPow c = c := by
    simp only [c, notSymPow, Sum.map_inl, Sym2.map_mk]
    exact congrArg Sum.inl Sym2.eq_swap
  apply not_fixed_sq (Φ.symm c)
  apply Φ.injective
  rw [hΦ, Equiv.apply_symm_apply, hc]

/-- **Page 18, against the boxed formula.** For `G = ℤ/2` acting on `E = G`, there is no
`G`-equivariant bijection `E × E ≃ 𝔓₂(E) ⊔ 𝔓₂(E) ⊔ E`: the boxed `2λ²(E) + E = E²` fails for
`G`-sets. -/
@[montpellier "133, 18"]
theorem no_equivariant_two_pow2_add_eq_sq :
    ¬ ∃ Φ : Bool × Bool ≃ ((Pow2 Bool ⊕ Pow2 Bool) ⊕ Bool),
      ∀ p, Φ (!p.1, !p.2) = notPowPowE (Φ p) := by
  rintro ⟨Φ, hΦ⟩
  set c : (Pow2 Bool ⊕ Pow2 Bool) ⊕ Bool := Sum.inl (Sum.inl pairBool)
  have hc : notPowPowE c = c := by
    simp only [c, notPowPowE, Sum.map_inl, notPow2_pairBool]
  apply not_fixed_sq (Φ.symm c)
  apply Φ.injective
  rw [hΦ, Equiv.apply_symm_apply, hc]

/-- The map `Sym² E → E ⊔ 𝔓₂(E)`: the diagonal to `E`, a pair `{a, b}`, `a ≠ b`, to itself. -/
def sym2ToSum {E : Type*} [DecidableEq E] : Sym2 E → E ⊕ Pow2 E :=
  Sym2.lift ⟨fun a b => if h : a = b then Sum.inl a else Sum.inr ⟨{a, b}, Finset.card_pair h⟩,
    fun a b => by
      dsimp only
      by_cases h : a = b
      · subst h; rfl
      · simp only [h, Ne.symm h, ↓reduceDIte]
        exact congrArg Sum.inr (Subtype.ext (Finset.pair_comm a b))⟩

theorem sym2ToSum_mk {E : Type*} [DecidableEq E] (a b : E) :
    sym2ToSum s(a, b) = if h : a = b then Sum.inl a else Sum.inr ⟨{a, b}, Finset.card_pair h⟩ :=
  rfl

theorem sym2ToSum_bijective {E : Type*} [DecidableEq E] :
    Function.Bijective (sym2ToSum (E := E)) := by
  constructor
  · intro z w hzw
    induction z using Sym2.ind with | mk a b => ?_
    induction w using Sym2.ind with | mk c d => ?_
    rw [sym2ToSum_mk, sym2ToSum_mk] at hzw
    by_cases h1 : a = b <;> by_cases h2 : c = d
    · subst h1; subst h2
      simp only [↓reduceDIte, Sum.inl.injEq] at hzw
      rw [hzw]
    · simp only [h1, h2, ↓reduceDIte, reduceCtorEq] at hzw
    · simp only [h1, h2, ↓reduceDIte, reduceCtorEq] at hzw
    · simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq] at hzw
      have hs := congrArg Subtype.val hzw
      simp only at hs
      rw [Sym2.eq_iff]
      have hc : c ∈ ({a, b} : Finset E) := by rw [hs]; simp
      have hd : d ∈ ({a, b} : Finset E) := by rw [hs]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      · exact absurd rfl h2
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl h2
  · rintro (a | ⟨s, hs⟩)
    · exact ⟨s(a, a), by simp only [sym2ToSum_mk, ↓reduceDIte]⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
      exact ⟨s(a, b), by simp only [sym2ToSum_mk, hab, ↓reduceDIte]⟩

/-- **Page 18.** `Sym² E ≃ E ⊔ 𝔓₂(E)`: `σ²(E) = λ²(E) + E`. -/
@[montpellier "133, 18"]
noncomputable def sym2EquivSumPow2 (E : Type*) [DecidableEq E] : Sym2 E ≃ E ⊕ Pow2 E :=
  Equiv.ofBijective _ sym2ToSum_bijective

/-- `𝔓₂` on an injection. -/
def pow2Map {E E' : Type*} [DecidableEq E] [DecidableEq E'] (f : E ↪ E') (s : Pow2 E) :
    Pow2 E' :=
  ⟨s.val.map f, by rw [Finset.card_map, s.property]⟩

/-- The bijection `Sym² E ≃ E ⊔ 𝔓₂(E)` is natural for injections, in particular equivariant for
any group acting on `E`: it is an isomorphism of `G`-sets. -/
@[montpellier "133, 18"]
theorem sym2EquivSumPow2_map {E E' : Type*} [DecidableEq E] [DecidableEq E'] (f : E ↪ E')
    (z : Sym2 E) :
    sym2EquivSumPow2 E' (Sym2.map f z) = Sum.map f (pow2Map f) (sym2EquivSumPow2 E z) := by
  induction z using Sym2.ind with | mk a b => ?_
  simp only [sym2EquivSumPow2, Equiv.ofBijective_apply, Sym2.map_mk, sym2ToSum_mk]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, f.injective.ne h, ↓reduceDIte, Sum.map_inr]
    exact congrArg Sum.inr (Subtype.ext (by simp [pow2Map, Finset.map_insert]))

/-- **Page 18.** `σ_t(L) = Σ Lⁱ tⁱ = (1 - tL)⁻¹`, i.e. `σ_t(L) λ_{-t}(L) = 1` for
`λ_t(L) = 1 + tL`. -/
@[montpellier "133, 18"]
theorem sigma_series_mul_one_sub {A : Type*} [CommRing A] (L : A) :
    PowerSeries.mk (fun n => L ^ n) * (1 - PowerSeries.C L * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale L) (PowerSeries.mk_one_mul_one_sub_eq_one A)
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_mk, PowerSeries.rescale_X] at h
  simpa using h

end Page18

/-! ### Pages 19–20: `τⁿ` -/

section Tau

/-- **Page 19, NB.** `τ⁰(E) = 1`: `Mon(I₀, E)` is a point. -/
@[montpellier "133, 19"]
instance uniqueEmbFinZero (E : Type*) : Unique (Fin 0 ↪ E) where
  default := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
  uniq _ := Function.Embedding.ext fun a => Fin.elim0 a

/-- **Page 19, NB.** `τ¹(E) = cl₀(E)`: `Mon(I₁, E) ≃ E`, by evaluation (natural in `E`). -/
@[montpellier "133, 19"]
def embFinOneEquiv (E : Type*) : (Fin 1 ↪ E) ≃ E where
  toFun f := f 0
  invFun a := ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩
  left_inv f := Function.Embedding.ext fun i => by rw [Subsingleton.elim i 0]; rfl
  right_inv _ := rfl

/-- The part of the source that an injection into `E ⊔ F` sends into `E`. -/
def leftPart {n : ℕ} {E F : Type*} (f : Fin n ↪ E ⊕ F) : Finset (Fin n) :=
  Finset.univ.filter fun i => (f i).isLeft

theorem mem_leftPart {n : ℕ} {E F : Type*} (f : Fin n ↪ E ⊕ F) (i : Fin n) :
    i ∈ leftPart f ↔ (f i).isLeft := by
  simp [leftPart]

theorem isLeft_of_mem {n : ℕ} {E F : Type*} {H : Finset (Fin n)}
    (f : {f : Fin n ↪ E ⊕ F // leftPart f = H}) {i : Fin n} (hi : i ∈ H) : (f.val i).isLeft := by
  rw [← mem_leftPart, f.property]; exact hi

theorem isRight_of_mem_compl {n : ℕ} {E F : Type*} {H : Finset (Fin n)}
    (f : {f : Fin n ↪ E ⊕ F // leftPart f = H}) {i : Fin n} (hi : i ∈ Hᶜ) :
    (f.val i).isRight := by
  have : i ∉ leftPart f.val := by rw [f.property]; exact Finset.mem_compl.mp hi
  rw [mem_leftPart] at this
  exact Sum.not_isLeft.mp this

/-- The fibre of `leftPart` over `H`: injections `I_n ↪ E ⊔ F` sending exactly `H` into `E` are
pairs of injections `H ↪ E`, `∁H ↪ F`. -/
def fibreEquiv {n : ℕ} {E F : Type*} (H : Finset (Fin n)) :
    {f : Fin n ↪ E ⊕ F // leftPart f = H} ≃ (↥H ↪ E) × (↥Hᶜ ↪ F) where
  toFun f :=
    (⟨fun i => (f.val i).getLeft (isLeft_of_mem f i.property), by
        intro i j hij
        apply Subtype.ext
        apply f.val.injective
        rw [← Sum.inl_getLeft (f.val i) (isLeft_of_mem f i.property),
          ← Sum.inl_getLeft (f.val j) (isLeft_of_mem f j.property)]
        exact congrArg Sum.inl hij⟩,
     ⟨fun i => (f.val i).getRight (isRight_of_mem_compl f i.property), by
        intro i j hij
        apply Subtype.ext
        apply f.val.injective
        rw [← Sum.inr_getRight (f.val i) (isRight_of_mem_compl f i.property),
          ← Sum.inr_getRight (f.val j) (isRight_of_mem_compl f j.property)]
        exact congrArg Sum.inr hij⟩)
  invFun uv :=
    ⟨⟨fun i => if h : i ∈ H then Sum.inl (uv.1 ⟨i, h⟩)
        else Sum.inr (uv.2 ⟨i, Finset.mem_compl.mpr h⟩), by
      intro i j hij
      by_cases hi : i ∈ H <;> by_cases hj : j ∈ H <;> simp only [hi, hj, ↓reduceDIte,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hij
      · exact congrArg Subtype.val (uv.1.injective hij)
      · exact congrArg Subtype.val (uv.2.injective hij)⟩,
     by ext i; by_cases hi : i ∈ H <;> simp [mem_leftPart, hi]⟩
  left_inv f := by
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ H <;> simp
  right_inv uv := by
    refine Prod.ext (Function.Embedding.ext fun i => ?_) (Function.Embedding.ext fun i => ?_)
    · simp
    · simp [Finset.mem_compl.mp i.property]

/-- **Pages 19–20, the decomposition of the Proposition.**
`Mon(I_n, E ⊔ F) = ∐_{H ⊂ I_n} Mon(H, E) × Mon(∁H, F)`. -/
@[montpellier "133, 20"]
def embSumEquiv (n : ℕ) (E F : Type*) :
    (Fin n ↪ E ⊕ F) ≃ Σ H : Finset (Fin n), (↥H ↪ E) × (↥Hᶜ ↪ F) :=
  (Equiv.sigmaFiberEquiv leftPart).symm.trans (Equiv.sigmaCongrRight fun H => fibreEquiv H)

/-- The decomposition is natural in `E` and `F`: composing with injections `E ↪ E'`, `F ↪ F'`
does not change the part `H`. -/
theorem embSumEquiv_comp {n : ℕ} {E F E' F' : Type*} (a : E ↪ E') (b : F ↪ F')
    (f : Fin n ↪ E ⊕ F) :
    (embSumEquiv n E' F' (f.trans (Function.Embedding.sumMap a b))).1 =
      (embSumEquiv n E F f).1 := by
  change leftPart _ = leftPart _
  ext i
  simp only [mem_leftPart, Function.Embedding.trans_apply, Function.Embedding.coe_sumMap]
  cases f i <;> rfl

/-- The cardinal shadow of the Proposition (`G` trivial): the number of injections
`I_n ↪ E ⊔ F` is the sum over `H ⊂ I_n` of the numbers of pairs of injections `H ↪ E`,
`∁H ↪ F`. -/
theorem card_emb_sum (n : ℕ) (E F : Type*) [Fintype E] [Fintype F] :
    Fintype.card (Fin n ↪ E ⊕ F) =
      ∑ H : Finset (Fin n), Fintype.card (↥H ↪ E) * Fintype.card (↥Hᶜ ↪ F) := by
  classical
  rw [Fintype.card_congr (embSumEquiv n E F), Fintype.card_sigma]
  simp only [Fintype.card_prod]

end Tau

/-! ### Pages 21 and 23–24: maps, partitions and injections -/

section Partitions

/-- The partition of `J` by the fibres of `f`. -/
def kerSetoid {J E : Type*} (f : J → E) : Setoid J where
  r a b := f a = f b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- The partition is unchanged by an injection `E ↪ E'`: the decomposition below is natural on
`ℰ`. -/
theorem kerSetoid_comp {J E E' : Type*} (ι : E ↪ E') (f : J → E) :
    kerSetoid (ι ∘ f) = kerSetoid f := by
  ext a b
  exact ι.injective.eq_iff

/-- The fibre over a partition `s` of `J`: maps `J → E` whose fibres are the classes of `s` are
the injections `J/s ↪ E`. -/
def kerFibreEquiv {J E : Type*} (s : Setoid J) :
    {f : J → E // kerSetoid f = s} ≃ (Quotient s ↪ E) where
  toFun f := ⟨Quotient.lift f.val fun a b hab => by
      have : (kerSetoid f.val).r a b := by rw [f.property]; exact hab
      exact this, by
      intro x y hxy
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      apply Quotient.sound
      have : (kerSetoid f.val).r _ _ := hxy
      rwa [f.property] at this⟩
  invFun g := ⟨g ∘ Quotient.mk s, by
      ext a b
      change g ⟦a⟧ = g ⟦b⟧ ↔ s a b
      rw [g.injective.eq_iff, Quotient.eq]⟩
  left_inv _ := rfl
  right_inv g := Function.Embedding.ext fun x => Quotient.inductionOn x fun _ => rfl

/-- **Pages 21 and 23–24.** `Hom(J, E) ≃ ∐_{Q quotient of J} Mon(Q, E)`: a map is the partition
of `J` by its fibres and an injection of the quotient. With `kerSetoid_comp` this is
`H_J = ∐_Q h_Q` as functors on `ℰ`. -/
@[montpellier "133, 21"]
def funEquivSigmaEmb (J E : Type*) : (J → E) ≃ Σ s : Setoid J, (Quotient s ↪ E) :=
  (Equiv.sigmaFiberEquiv kerSetoid).symm.trans (Equiv.sigmaCongrRight fun s => kerFibreEquiv s)

/-- **Pages 23–24, the Proposition.** `h_I = Mon(I, -)` is connected: if a sub-functor `P` of
`h_I` has a complement that is a sub-functor too (both stable under composition with injections
of finite sets), then `P` holds everywhere or nowhere, according to its value on `id_I`. -/
@[montpellier "133, 23"]
theorem embedding_connected {I : Type*} [Finite I] (P : ∀ (E : Type _), (I ↪ E) → Prop)
    (hP : ∀ (E E' : Type _) [Finite E] [Finite E'] (ι : E ↪ E') (f : I ↪ E),
      P E' (f.trans ι) ↔ P E f)
    (E : Type _) [Finite E] (f : I ↪ E) : P E f ↔ P I (Function.Embedding.refl I) := by
  have := hP I E f (Function.Embedding.refl I)
  rwa [Function.Embedding.refl_trans] at this

/-- **Page 24, against the page.** The special functor `2h_{\{1\}} : E ↦ Mon(I₁, E) ⊔ Mon(I₁, E)`
is a direct summand of no `H_N : E ↦ E^N`: at `E = {*}` it has two elements, `H_N({*})` one, and a
direct summand injects pointwise. -/
@[montpellier "133, 24"]
theorem not_injective_two_pt_to_pow (N : Type*)
    (u : (Fin 1 ↪ PUnit.{1}) ⊕ (Fin 1 ↪ PUnit.{1}) → (N → PUnit.{1})) :
    ¬ Function.Injective u := by
  intro hu
  let e : Fin 1 ↪ PUnit.{1} := (embFinOneEquiv _).symm PUnit.unit
  exact Sum.inl_ne_inr (hu (Subsingleton.elim (u (Sum.inl e)) (u (Sum.inr e))))

/-- The correction: `h_I` is a direct summand of `H_I`, since the non-injective maps form a
sub-functor (composing with an injection keeps a map non-injective). So a finite sum of `h_I` is
a direct summand of the finite sum of the `H_I`. -/
theorem not_injective_comp {I E E' : Type*} (ι : E ↪ E') {f : I → E}
    (hf : ¬ Function.Injective f) : ¬ Function.Injective (ι ∘ f) :=
  fun h => hf (Function.Injective.of_comp h)

end Partitions

/-! ### Page 25: « équivalences » -/

section Equivalences

universe u v w x

/-- A morphism `u : F → G` of functors on finite sets is an « équivalence » (p. 25, (α)) if
`u(E)` is bijective for every finite `E` of cardinality at least some `n`. -/
def IsEventuallyBijective {F : Type u → Type v} {G : Type u → Type w}
    (t : ∀ E, F E → G E) : Prop :=
  ∃ n : ℕ, ∀ (E : Type u) [Fintype E], n ≤ Fintype.card E → Function.Bijective (t E)

variable {F : Type u → Type v} {G : Type u → Type w} {H : Type u → Type x}
  {s : ∀ E, F E → G E} {t : ∀ E, G E → H E}

/-- **Page 25, a).** Two out of three: `u`, `v` ⟹ `vu`. -/
@[montpellier "133, 25"]
theorem IsEventuallyBijective.comp (hs : IsEventuallyBijective s)
    (ht : IsEventuallyBijective t) : IsEventuallyBijective fun E => t E ∘ s E := by
  obtain ⟨n, hn⟩ := hs
  obtain ⟨m, hm⟩ := ht
  exact ⟨max n m, fun E _ hE =>
    (hm E (le_of_max_le_right hE)).comp (hn E (le_of_max_le_left hE))⟩

/-- **Page 25, a).** Two out of three: `u`, `vu` ⟹ `v`. -/
@[montpellier "133, 25"]
theorem IsEventuallyBijective.of_comp_left (hs : IsEventuallyBijective s)
    (hts : IsEventuallyBijective fun E => t E ∘ s E) : IsEventuallyBijective t := by
  obtain ⟨n, hn⟩ := hs
  obtain ⟨m, hm⟩ := hts
  exact ⟨max n m, fun E _ hE =>
    (Function.Bijective.of_comp_iff (t E) (hn E (le_of_max_le_left hE))).mp
      (hm E (le_of_max_le_right hE))⟩

/-- **Page 25, a).** Two out of three: `v`, `vu` ⟹ `u`. -/
@[montpellier "133, 25"]
theorem IsEventuallyBijective.of_comp_right (ht : IsEventuallyBijective t)
    (hts : IsEventuallyBijective fun E => t E ∘ s E) : IsEventuallyBijective s := by
  obtain ⟨n, hn⟩ := ht
  obtain ⟨m, hm⟩ := hts
  exact ⟨max n m, fun E _ hE =>
    (Function.Bijective.of_comp_iff' (hn E (le_of_max_le_left hE)) (s E)).mp
      (hm E (le_of_max_le_right hE))⟩

/-- **Page 25, b).** « équivalences » are stable by base change: the pull-back of `u : F → G`
along `w : G' → G` is an « équivalence » if `u` is. -/
@[montpellier "133, 25"]
theorem IsEventuallyBijective.pullback {G' : Type u → Type x} (hs : IsEventuallyBijective s)
    (r : ∀ E, G' E → G E) :
    IsEventuallyBijective fun E (p : {q : F E × G' E // s E q.1 = r E q.2}) => p.val.2 := by
  obtain ⟨n, hn⟩ := hs
  refine ⟨n, fun E _ hE => ⟨fun p q hpq => ?_, fun y => ?_⟩⟩
  · have hpq' : p.val.2 = q.val.2 := hpq
    have h1 : s E p.val.1 = s E q.val.1 := by rw [p.property, q.property, hpq']
    exact Subtype.ext (Prod.ext ((hn E hE).injective h1) hpq')
  · obtain ⟨x, hx⟩ := (hn E hE).surjective (r E y)
    exact ⟨⟨(x, y), hx⟩, rfl⟩

end Equivalences

/-! ### Page 26: `Ω` is not full -/

/-- **Page 26.** The fold `E ⊔ E → E` is a morphism of functors between two objects of `Ω`
(`E ↦ E ⊔ E` and `E ↦ E` send injections to injections), and it is not injective as soon as `E`
is non-empty: `Ω` is not a full subcategory (« pas pleine ! »). -/
@[montpellier "133, 26"]
theorem not_injective_fold (E : Type*) [Nonempty E] :
    ¬ Function.Injective (Sum.elim id id : E ⊕ E → E) := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty E›
  exact Sum.inl_ne_inr (h (rfl : Sum.elim id id (Sum.inl a) = Sum.elim id id (Sum.inr a)))

/-! ### Page 28: `𝔽₂` and the regular representation of `𝔖₂` -/

/-- The transposition of `𝔖₂` acting on `𝔽₂[𝔖₂] = 𝔽₂²`. -/
def swap2 (v : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 := ![v 1, v 0]

/-- **Page 28, against the NB.** Over `𝔽₂` the regular representation of `𝔖₂` (the class
`ρ₁²`) has the trivial line `{(a, a)}` as a stable submodule on which `𝔖₂` acts trivially, acts
trivially on the quotient (`σ v - v` lies in the line), and is not itself trivial. So it is a
non-split extension of the trivial representation by itself, and `ρ₁² = 2ρ₂` in `R_{𝔽₂}(𝔖₂)`
(by hand): the `ρ^α` are linearly dependent over `K(𝔽₂) = ℤ`. -/
@[montpellier "133, 28"]
theorem regular_rep_F2 :
    (∀ a : ZMod 2, swap2 ![a, a] = ![a, a]) ∧
    (∀ v : Fin 2 → ZMod 2, ∃ a : ZMod 2, swap2 v - v = ![a, a]) ∧
    swap2 ≠ id := by
  refine ⟨by decide, by decide, by decide⟩

end Grothendieck.Folder133
