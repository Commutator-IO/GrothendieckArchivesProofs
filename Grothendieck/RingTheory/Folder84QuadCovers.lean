/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RingTheory.Folder84
public import Grothendieck.RingTheory.Folder84Coinvariants
import Grothendieck.Attr

/-!
# Folder 84, pages 43 to 48: quadratic algebras and triples `(L, P₁, Q)`, `(L, δ, T₀)`

Folder 84 of the Montpellier archive (« [Formes quadratiques] »; transcription
`transcripts/84/batch-03.fr.tex`). `Folder84.lean` proves the theorem of page 48 for quadratic
covers *given* as `(L, b, c)`: `L` invertible, `P₁ = L`, `Q(u) = u² + bu + c`. This file proves
the N.B. of page 45, that the quadratic covers are these, and restates the theorem for algebras.

The base is affine: `R` a commutative ring. A « revêtement quadratique » is a commutative
`R`-algebra `A`, projective of finite type and of rank `2` at each point. The torsor `P₁` is
trivial over an affine base, so it is taken to be `L`, and a map of torsors is `u ↦ t + φ(u)`.

## Main results

* `QuadAlg b c` (page 45): the algebra of the « schéma des zéros de `Q` », `𝒪 ⊕ L^∨` with
  `xy = −x(b)y − c(x, y)`, `r + x` being the function `u ↦ r + x(u)` on `P₁`. It is a quadratic
  algebra (`quadAlg_rank`).
* `exists_quadAlg` (pages 43, 45): every quadratic algebra is one of these. `𝒪·1` is a direct
  factor (`exists_form_one`), and `L^∨ ≃ A/𝒪` is invertible (`ker_invertible`).
* `isCoverHom_iff_mul`, `existsUnique_coverHom` (page 45, « Équiv. de cat. »): `(φ, t)` carries
  `Q` to `Q′` iff the pull-back of functions `A′ → A` is multiplicative, and each isomorphism of
  algebras is the pull-back along exactly one `(φ, t)`.
* `theorem48`: the **Théorème of page 48** for quadratic algebras, `2` a non-zero-divisor.

Compatibility with base change is in `Folder84.lean` (`discL_baseChange` and the following).
Not formalised: a base that is not affine, that is the gluing of both sides.

Proving these statements says only that they hold as stated; whether they stand in the
literature is another question.
-/

@[expose] public section

open TensorProduct

namespace Grothendieck.Folder84QuadCovers

open Grothendieck.Folder84

universe u

variable {R : Type u} [CommRing R]

/-! ### Rank-one identities -/

section RankOne

variable {L : Type u} [AddCommGroup L] [Module R L]

lemma pairL_comm [Module.Invertible R L] (x y : Module.Dual R L) (c : L ⊗[R] L) :
    pairL x y c = pairL y x c := by
  induction c using TensorProduct.inductionOn with
  | tmul u v => exact (LinearMap.congr_fun (dual_symm x y u) v).symm
  | add c d hc hd => rw [map_add, map_add, hc, hd]

/-- `c(x, y) z = c(y, z) x` for `x, y, z ∈ L^∨`, `L` invertible. -/
lemma pairL_smul [Module.Invertible R L] (x y z : Module.Dual R L) (c : L ⊗[R] L) :
    pairL x y c • z = pairL y z c • x := by
  rw [pairL_comm x y]
  induction c using TensorProduct.inductionOn with
  | tmul u v => rw [pairL_tmul, pairL_tmul, mul_smul, mul_smul, dual_symm z x]
  | add c d hc hd => rw [map_add, map_add, add_smul, add_smul, hc, hd]

lemma pairL_eq_dualDistrib (x y : Module.Dual R L) (c : L ⊗[R] L) :
    pairL x y c = dualDistrib R L L (x ⊗ₜ y) c := by
  induction c using TensorProduct.inductionOn with
  | tmul u v => rw [pairL_tmul, dualDistrib_apply]
  | add c d hc hd => rw [map_add, map_add, hc, hd]

/-- Linear forms separate the points of a projective module. -/
lemma eq_zero_of_dual {M : Type u} [AddCommGroup M] [Module R M] [Module.Projective R M] {x : M}
    (h : ∀ f : Module.Dual R M, f x = 0) : x = 0 :=
  (Module.forall_dual_apply_eq_zero_iff R x).1 h

lemma eq_of_pairL [Module.Invertible R L] {c d : L ⊗[R] L}
    (h : ∀ x y : Module.Dual R L, pairL x y c = pairL x y d) : c = d := by
  rw [← sub_eq_zero]
  refine eq_zero_of_dual (R := R) (M := L ⊗[R] L) fun f => ?_
  obtain ⟨a, rfl⟩ := (dualDistribEquiv R L L).surjective f
  have h0 : dualDistribEquiv R L L a = dualDistrib R L L a :=
    LinearMap.congr_fun toLinearMap_dualDistribEquiv a
  rw [h0]
  induction a using TensorProduct.inductionOn with
  | tmul x y => rw [← pairL_eq_dualDistrib, map_sub, h, sub_self]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply,
      ha (LinearMap.congr_fun toLinearMap_dualDistribEquiv a),
      hb (LinearMap.congr_fun toLinearMap_dualDistribEquiv b), add_zero]

end RankOne

/-! ### Page 45: the quadratic cover of `(L, P₁, Q)` -/

section Alg

variable {L : Type u} [AddCommGroup L] [Module R L]

/-- The algebra of the « schéma des zéros de `Q` » (page 45), `Q(u) = u² + bu + c` on the
torsor `P₁ = L`: `𝒪 ⊕ L^∨`, `r + x` being the function `u ↦ r + x(u)`, with
`xy = −x(b)y − c(x, y)`. -/
def QuadAlg (_b : L) (_c : L ⊗[R] L) : Type u := R × Module.Dual R L

variable (b : L) (c : L ⊗[R] L)

instance : AddCommGroup (QuadAlg b c) := inferInstanceAs (AddCommGroup (R × Module.Dual R L))
instance : Module R (QuadAlg b c) := inferInstanceAs (Module R (R × Module.Dual R L))

/-- The element `r + x`. -/
def QuadAlg.mk (r : R) (x : Module.Dual R L) : QuadAlg b c := (r, x)

noncomputable instance : Mul (QuadAlg b c) :=
  ⟨fun p q => (p.1 * q.1 - pairL p.2 q.2 c, p.1 • q.2 + q.1 • p.2 - p.2 b • q.2)⟩

instance : One (QuadAlg b c) := ⟨((1 : R), (0 : Module.Dual R L))⟩

lemma mul_def (p q : QuadAlg b c) :
    p * q = (p.1 * q.1 - pairL p.2 q.2 c, p.1 • q.2 + q.1 • p.2 - p.2 b • q.2) := rfl

lemma one_def : (1 : QuadAlg b c) = ((1 : R), (0 : Module.Dual R L)) := rfl

lemma pairL_add_left (x x' y : Module.Dual R L) :
    pairL (x + x') y c = pairL x y c + pairL x' y c := by
  simp only [pairL_eq_dualDistrib, add_tmul, map_add, LinearMap.add_apply]

lemma pairL_add_right (x y y' : Module.Dual R L) :
    pairL x (y + y') c = pairL x y c + pairL x y' c := by
  simp only [pairL_eq_dualDistrib, tmul_add, map_add, LinearMap.add_apply]

lemma pairL_smul_left (r : R) (x y : Module.Dual R L) : pairL (r • x) y c = r * pairL x y c := by
  simp only [pairL_eq_dualDistrib, ← smul_tmul', map_smul, LinearMap.smul_apply, smul_eq_mul]

lemma pairL_smul_right (r : R) (x y : Module.Dual R L) : pairL x (r • y) c = r * pairL x y c := by
  simp only [pairL_eq_dualDistrib, tmul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]

variable [Module.Invertible R L]

lemma mul_comm' (p q : QuadAlg b c) : p * q = q * p := by
  refine Prod.ext ?_ ?_
  · change p.1 * q.1 - pairL p.2 q.2 c = q.1 * p.1 - pairL q.2 p.2 c
    rw [mul_comm, pairL_comm]
  · change p.1 • q.2 + q.1 • p.2 - p.2 b • q.2 = q.1 • p.2 + p.1 • q.2 - q.2 b • p.2
    rw [dual_symm, add_comm]

lemma mul_assoc' (p q r : QuadAlg b c) : p * q * r = p * (q * r) := by
  obtain ⟨a₁, x⟩ := p
  obtain ⟨a₂, y⟩ := q
  obtain ⟨a₃, z⟩ := r
  have h1 : pairL x y c • z = pairL y z c • x := pairL_smul x y z c
  have h2 : x b * pairL y z c = y b * pairL x z c := by
    have := congrArg (fun w => pairL w z c) (dual_symm y x b)
    simpa only [pairL_smul_left] using this
  refine Prod.ext ?_ ?_
  · change (a₁ * a₂ - pairL x y c) * a₃ - pairL (a₁ • y + a₂ • x - x b • y) z c =
      a₁ * (a₂ * a₃ - pairL y z c) - pairL x (a₂ • z + a₃ • y - y b • z) c
    simp only [sub_eq_add_neg, ← neg_smul, pairL_add_left, pairL_add_right, pairL_smul_left,
      pairL_smul_right]
    linear_combination h2
  · change (a₁ * a₂ - pairL x y c) • z + a₃ • (a₁ • y + a₂ • x - x b • y) -
        (a₁ • y + a₂ • x - x b • y) b • z =
      a₁ • (a₂ • z + a₃ • y - y b • z) + (a₂ * a₃ - pairL y z c) • x -
        x b • (a₂ • z + a₃ • y - y b • z)
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination (norm := module) -h1

noncomputable instance : CommRing (QuadAlg b c) :=
  { (inferInstance : AddCommGroup (QuadAlg b c)), (inferInstance : Mul (QuadAlg b c)),
    (inferInstance : One (QuadAlg b c)) with
    mul_comm := mul_comm' b c
    mul_assoc := mul_assoc' b c
    one_mul := fun p => Prod.ext
      (by change 1 * p.1 - pairL 0 p.2 c = p.1; simp [pairL_eq_dualDistrib])
      (by change (1 : R) • p.2 + p.1 • (0 : Module.Dual R L) - (0 : Module.Dual R L) b • p.2 = p.2
          simp)
    mul_one := fun p => (mul_comm' b c p 1).trans (Prod.ext
      (by change 1 * p.1 - pairL 0 p.2 c = p.1; simp [pairL_eq_dualDistrib])
      (by change (1 : R) • p.2 + p.1 • (0 : Module.Dual R L) - (0 : Module.Dual R L) b • p.2 = p.2
          simp))
    left_distrib := fun p q r => Prod.ext
      (by change p.1 * (q.1 + r.1) - pairL p.2 (q.2 + r.2) c =
            (p.1 * q.1 - pairL p.2 q.2 c) + (p.1 * r.1 - pairL p.2 r.2 c)
          rw [pairL_add_right]; ring)
      (by change p.1 • (q.2 + r.2) + (q.1 + r.1) • p.2 - p.2 b • (q.2 + r.2) =
            (p.1 • q.2 + q.1 • p.2 - p.2 b • q.2) + (p.1 • r.2 + r.1 • p.2 - p.2 b • r.2)
          module)
    right_distrib := fun p q r => Prod.ext
      (by change (p.1 + q.1) * r.1 - pairL (p.2 + q.2) r.2 c =
            (p.1 * r.1 - pairL p.2 r.2 c) + (q.1 * r.1 - pairL q.2 r.2 c)
          rw [pairL_add_left]; ring)
      (by change (p.1 + q.1) • r.2 + r.1 • (p.2 + q.2) - (p.2 + q.2) b • r.2 =
            (p.1 • r.2 + r.1 • p.2 - p.2 b • r.2) + (q.1 • r.2 + r.1 • q.2 - q.2 b • r.2)
          rw [LinearMap.add_apply]; module)
    zero_mul := fun p => Prod.ext
      (by change 0 * p.1 - pairL 0 p.2 c = 0; simp [pairL_eq_dualDistrib])
      (by change (0 : R) • p.2 + p.1 • (0 : Module.Dual R L) - (0 : Module.Dual R L) b • p.2 = 0
          simp)
    mul_zero := fun p => Prod.ext
      (by change p.1 * 0 - pairL p.2 0 c = 0; simp [pairL_eq_dualDistrib])
      (by change p.1 • (0 : Module.Dual R L) + (0 : R) • p.2 - p.2 b • (0 : Module.Dual R L) = 0
          simp) }

noncomputable instance : Algebra R (QuadAlg b c) := Algebra.ofModule
  (fun r p q => Prod.ext
    (by change r * p.1 * q.1 - pairL (r • p.2) q.2 c = r * (p.1 * q.1 - pairL p.2 q.2 c)
        rw [pairL_smul_left]; ring)
    (by change (r * p.1) • q.2 + q.1 • r • p.2 - (r • p.2) b • q.2 =
          r • (p.1 • q.2 + q.1 • p.2 - p.2 b • q.2)
        rw [LinearMap.smul_apply, smul_eq_mul]; module))
  (fun r p q => Prod.ext
    (by change p.1 * (r * q.1) - pairL p.2 (r • q.2) c = r * (p.1 * q.1 - pairL p.2 q.2 c)
        rw [pairL_smul_right]; ring)
    (by change p.1 • r • q.2 + (r * q.1) • p.2 - p.2 b • r • q.2 =
          r • (p.1 • q.2 + q.1 • p.2 - p.2 b • q.2)
        module))

end Alg

/-! ### Pages 43 and 45: every quadratic algebra is one of these -/

section Dictionary

variable {A : Type u} [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]

/-- `𝒪·1` is a direct factor of a quadratic algebra: there is a linear form with `p(1) = 1`
(« `0 → 𝒪 → A → L^∨ → 0` », page 43). -/
lemma exists_form_one (h2 : Module.rankAtStalk (R := R) A = 2) :
    ∃ p : A →ₗ[R] R, p 1 = 1 := by
  suffices h : LinearMap.range (Module.Dual.eval R A 1) = ⊤ by
    obtain ⟨p, hp⟩ := (h.ge trivial : (1 : R) ∈ _)
    exact ⟨p, hp⟩
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have h1 : (1 : A) ∉ m • (⊤ : Submodule R A) := by
    intro h1
    have ht : (⊤ : Submodule R A) ≤ m • ⊤ := by
      intro a _
      have ha : LinearMap.mulLeft R a 1 ∈ (m • (⊤ : Submodule R A)).map (LinearMap.mulLeft R a) :=
        Submodule.mem_map_of_mem h1
      rw [LinearMap.mulLeft_apply, mul_one, Submodule.map_smul''] at ha
      exact Submodule.smul_mono le_rfl le_top ha
    obtain ⟨r, hr, h'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
      (⊤ : Submodule R A) Module.Finite.fg_top ht
    have hr' : r ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one m).2 (by
      simpa using m.sub_mem h hr))
    have h0 : Module.rankAtStalk (R := R) A ⟨m, hm.isPrime⟩ = 0 := by
      rw [Module.rankAtStalk_eq_zero_iff_notMem_support, Module.notMem_support_iff']
      exact fun a => ⟨r, hr', h' a trivial⟩
    rw [h2] at h0
    exact absurd h0 (by simp)
  obtain ⟨f, hf⟩ := Folder84Coinvariants.exists_form h1
  exact hf (hle ⟨f, rfl⟩)

omit [Module.Finite R A] [Module.Projective R A] in
lemma sub_mem_ker {p : A →ₗ[R] R} (hp : p 1 = 1) (a : A) :
    a - p a • (1 : A) ∈ LinearMap.ker p := by simp [hp]

/-- The projection `A → ker p`, `a ↦ a − p(a)`. -/
def proj {p : A →ₗ[R] R} (hp : p 1 = 1) : A →ₗ[R] LinearMap.ker p :=
  LinearMap.codRestrict _ (LinearMap.id - LinearMap.toSpanSingleton R A 1 ∘ₗ p)
    fun a => sub_mem_ker hp a

omit [Module.Finite R A] [Module.Projective R A] in
lemma coe_proj {p : A →ₗ[R] R} (hp : p 1 = 1) (a : A) :
    (proj hp a : A) = a - p a • (1 : A) := rfl

omit [Module.Finite R A] [Module.Projective R A] in
lemma proj_coe {p : A →ₗ[R] R} (hp : p 1 = 1) (x : LinearMap.ker p) : proj hp (x : A) = x := by
  refine Subtype.ext ?_
  rw [coe_proj, LinearMap.mem_ker.1 x.property, zero_smul, sub_zero]

lemma ker_finite {p : A →ₗ[R] R} (hp : p 1 = 1) :
    Module.Finite R (LinearMap.ker p) ∧ Module.Projective R (LinearMap.ker p) :=
  ⟨Module.Finite.of_surjective (proj hp) fun x => ⟨x, proj_coe hp x⟩,
    Module.Projective.of_split (LinearMap.ker p).subtype (proj hp)
      (LinearMap.ext fun x => proj_coe hp x)⟩

/-- `A ≃ 𝒪 ⊕ ker p`. -/
def splitA {p : A →ₗ[R] R} (hp : p 1 = 1) : (R × LinearMap.ker p) ≃ₗ[R] A where
  toFun x := x.1 • (1 : A) + (x.2 : A)
  map_add' x y := by
    rw [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
    abel
  map_smul' r x := by
    rw [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_add, smul_smul]
    rfl
  invFun a := (p a, proj hp a)
  left_inv x := by
    have h : p (x.1 • (1 : A) + (x.2 : A)) = x.1 := by
      rw [map_add, map_smul, hp, LinearMap.mem_ker.1 x.2.property, smul_eq_mul, mul_one, add_zero]
    refine Prod.ext h (Subtype.ext ?_)
    change (proj hp _ : A) = _
    rw [coe_proj, h, add_sub_cancel_left]
  right_inv a := by
    change p a • (1 : A) + (proj hp a : A) = a
    rw [coe_proj, add_sub_cancel]

/-- A projective module of finite type and of rank `1` at each closed point is invertible. -/
lemma invertible_of_rank {D : Type u} [AddCommGroup D] [Module R D] [Module.Finite R D]
    [Module.Projective R D]
    (h : ∀ m : PrimeSpectrum R, Module.rankAtStalk (R := R) D m = 1) : Module.Invertible R D := by
  refine Module.Invertible.of_localized_maximal fun m hm => ?_
  have hf : Module.Free (Localization.AtPrime m) (LocalizedModule.AtPrime m D) :=
    Module.free_of_flat_of_isLocalRing
  have hr : Module.finrank (Localization.AtPrime m) (LocalizedModule.AtPrime m D) =
      Module.finrank (Localization.AtPrime m) (Localization.AtPrime m) :=
    (h ⟨m, hm.isPrime⟩).trans (Module.finrank_self _).symm
  exact Module.Invertible.congr (LinearEquiv.ofFinrankEq _ _ hr).symm

lemma ker_invertible (h2 : Module.rankAtStalk (R := R) A = 2) {p : A →ₗ[R] R} (hp : p 1 = 1) :
    Module.Invertible R (LinearMap.ker p) := by
  obtain ⟨_, _⟩ := ker_finite hp
  refine invertible_of_rank fun m => ?_
  have : Nontrivial R := ⟨0, 1, fun h =>
    m.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ m.asIdeal.zero_mem))⟩
  have h := congrFun (Module.rankAtStalk_eq_of_equiv (splitA hp)) m
  rw [Module.rankAtStalk_prod, h2, Module.rankAtStalk_self] at h
  simp only [Pi.add_apply, Pi.ofNat_apply] at h
  omega

lemma pairL_eval {D : Type u} [AddCommGroup D] [Module R D] (x y : D)
    (c : Module.Dual R D ⊗[R] Module.Dual R D) :
    pairL (Module.Dual.eval R D x) (Module.Dual.eval R D y) c = dualDistrib R D D c (x ⊗ₜ y) := by
  induction c using TensorProduct.inductionOn with
  | tmul f g => rw [pairL_tmul, dualDistrib_apply]; rfl
  | add c d hc hd => rw [map_add, map_add, LinearMap.add_apply, hc, hd]

/-- **N.B. of page 45, on objects**: every quadratic algebra `A` (projective of rank `2`) over `𝒪`
is the algebra of a triple `(L, P₁, Q)`, `L` invertible, `P₁ = L` (the torsor is trivial on an
affine base), `Q(u) = u² + bu + c`. Here `L^∨ ≃ ker p ≃ A/𝒪` for a form `p` with `p(1) = 1`. -/
@[montpellier "84, 43, 45"]
theorem exists_quadAlg (h2 : Module.rankAtStalk (R := R) A = 2) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L) (_ : Module.Invertible R L)
      (b : L) (c : L ⊗[R] L), Nonempty (QuadAlg b c ≃ₐ[R] A) := by
  obtain ⟨p, hp⟩ := exists_form_one h2
  obtain ⟨_, _⟩ := ker_finite hp
  have := ker_invertible h2 hp
  let D := LinearMap.ker p
  let T : D →ₗ[R] D →ₗ[R] D := ((LinearMap.mul R A).compr₂ (proj hp)).compl₁₂ D.subtype D.subtype
  let γ : D →ₗ[R] D →ₗ[R] R := -((LinearMap.mul R A).compr₂ p).compl₁₂ D.subtype D.subtype
  let e : R ≃ₗ[R] Module.End R D := LinearEquiv.ofBijective (LinearMap.lsmul R D)
    (Module.Invertible.toModuleEnd_bijective R D)
  let β : Module.Dual R D := -(e.symm.toLinearMap ∘ₗ T)
  have hβ : ∀ x y : D, proj hp ((x : A) * (y : A)) = -(β x • y) := fun x y => by
    have h1 : e (e.symm (T x)) = T x := e.apply_symm_apply _
    have h3 : e.symm (T x) • y = T x y := LinearMap.congr_fun h1 y
    have h4 : β x = -(e.symm (T x)) := rfl
    rw [h4, neg_smul, neg_neg, h3]
    rfl
  let c : Module.Dual R D ⊗[R] Module.Dual R D :=
    (dualDistribEquiv R D D).symm (TensorProduct.lift γ)
  have hc : ∀ x y : D, pairL (Module.Dual.eval R D x) (Module.Dual.eval R D y) c =
      -p ((x : A) * (y : A)) := fun x y => by
    have h1 : dualDistrib R D D c = TensorProduct.lift γ :=
      (LinearMap.congr_fun toLinearMap_dualDistribEquiv c).symm.trans
        ((dualDistribEquiv R D D).apply_symm_apply _)
    rw [pairL_eval, h1]
    rfl
  let Φ : QuadAlg β c ≃ₗ[R] A :=
    ((LinearEquiv.refl R R).prodCongr (Module.evalEquiv R D).symm).trans (splitA hp)
  have hΦ : ∀ (r : R) (x : D), Φ (QuadAlg.mk β c r (Module.Dual.eval R D x)) =
      r • (1 : A) + (x : A) :=
    fun r x => by
      change r • (1 : A) + ((Module.evalEquiv R D).symm (Module.evalEquiv R D x) : A) = _
      rw [LinearEquiv.symm_apply_apply]
  refine ⟨Module.Dual R D, inferInstance, inferInstance, inferInstance, β, c,
    ⟨AlgEquiv.ofLinearEquiv Φ ?_ ?_⟩⟩
  · have h := hΦ 1 0
    rw [map_zero, one_smul, Submodule.coe_zero, add_zero] at h
    exact h
  · rintro ⟨r, φ⟩ ⟨s, ψ⟩
    obtain ⟨x, rfl⟩ := (Module.evalEquiv R D).surjective φ
    obtain ⟨y, rfl⟩ := (Module.evalEquiv R D).surjective ψ
    have h1 : QuadAlg.mk β c r (Module.Dual.eval R D x) *
          QuadAlg.mk β c s (Module.Dual.eval R D y) =
        QuadAlg.mk β c (r * s + p ((x : A) * (y : A)))
          (Module.Dual.eval R D (r • y + s • x - β x • y)) := by
      refine Prod.ext ?_ ?_
      · change r * s - pairL (Module.Dual.eval R D x) (Module.Dual.eval R D y) c = _
        rw [hc, sub_neg_eq_add]
        rfl
      · change r • Module.Dual.eval R D y + s • Module.Dual.eval R D x -
          β x • Module.Dual.eval R D y = _
        rw [map_sub, map_add, map_smul, map_smul, map_smul]
        rfl
    have h3 : (x : A) * (y : A) = p ((x : A) * (y : A)) • (1 : A) - β x • (y : A) := by
      have h := congrArg (Subtype.val) (hβ x y)
      rw [coe_proj, Submodule.coe_neg, Submodule.coe_smul, sub_eq_iff_eq_add] at h
      rw [sub_eq_add_neg, add_comm]
      exact h
    have h4 : (r • (1 : A) + (x : A)) * (s • (1 : A) + (y : A)) =
        (r * s) • (1 : A) + r • (y : A) + s • (x : A) + (x : A) * (y : A) := by
      simp only [Algebra.smul_def, map_mul]
      ring
    change Φ (QuadAlg.mk β c r (Module.Dual.eval R D x) *
      QuadAlg.mk β c s (Module.Dual.eval R D y)) =
      Φ (QuadAlg.mk β c r (Module.Dual.eval R D x)) *
        Φ (QuadAlg.mk β c s (Module.Dual.eval R D y))
    rw [h1, hΦ, hΦ, hΦ, h4]
    conv_rhs => rw [h3]
    rw [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
      Submodule.coe_smul]
    module

end Dictionary

/-- The algebra of a triple is a quadratic algebra: projective of finite type and of rank `2`. -/
lemma quadAlg_rank {L : Type u} [AddCommGroup L] [Module R L] [Module.Invertible R L] (b : L)
    (c : L ⊗[R] L) : Module.Finite R (QuadAlg b c) ∧ Module.Projective R (QuadAlg b c) ∧
      Module.rankAtStalk (R := R) (QuadAlg b c) = 2 := by
  refine ⟨inferInstanceAs (Module.Finite R (R × Module.Dual R L)),
    inferInstanceAs (Module.Projective R (R × Module.Dual R L)), funext fun m => ?_⟩
  have : Nontrivial R := ⟨0, 1, fun h =>
    m.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ m.asIdeal.zero_mem))⟩
  change Module.rankAtStalk (R := R) (R × Module.Dual R L) m = 2
  have h1 : Module.rankAtStalk (R := R) (Module.Dual R L) m = 1 :=
    Module.Invertible.finrank_eq_one _ _
  rw [Module.rankAtStalk_prod, Pi.add_apply, h1, Module.rankAtStalk_self]
  rfl

/-! ### Page 45: morphisms -/

section Morphisms

variable {L L' : Type u} [AddCommGroup L] [Module R L] [Module.Invertible R L]
  [AddCommGroup L'] [Module R L'] [Module.Invertible R L']

/-- The pull-back of functions `r + x′` along `u ↦ t + φ(u)`, `P₁ → P′₁`:
`r + x′ ↦ (r + x′(t)) + x′φ`. -/
def pull (b : L) (c : L ⊗[R] L) (b' : L') (c' : L' ⊗[R] L') (φ : L ≃ₗ[R] L') (t : L') :
    QuadAlg b' c' ≃ₗ[R] QuadAlg b c where
  toFun p := (p.1 + p.2 t, p.2 ∘ₗ φ.toLinearMap)
  map_add' p q := Prod.ext
    (by change p.1 + q.1 + (p.2 + q.2) t = p.1 + p.2 t + (q.1 + q.2 t)
        rw [LinearMap.add_apply]; ring) rfl
  map_smul' r p := Prod.ext
    (by change r * p.1 + (r • p.2) t = r * (p.1 + p.2 t)
        rw [LinearMap.smul_apply, smul_eq_mul]; ring) rfl
  invFun p := (p.1 - p.2 (φ.symm t), p.2 ∘ₗ φ.symm.toLinearMap)
  left_inv p := Prod.ext
    (by change p.1 + p.2 t - p.2 (φ (φ.symm t)) = p.1
        rw [φ.apply_symm_apply, add_sub_cancel_right])
    (LinearMap.ext fun u => congrArg p.2 (φ.apply_symm_apply u))
  right_inv p := Prod.ext
    (by change p.1 - p.2 (φ.symm t) + p.2 (φ.symm t) = p.1
        rw [sub_add_cancel])
    (LinearMap.ext fun u => congrArg p.2 (φ.symm_apply_apply u))

omit [Module.Invertible R L] [Module.Invertible R L'] in
lemma pairL_map (φ : L ≃ₗ[R] L') (x y : Module.Dual R L') (c : L ⊗[R] L) :
    pairL x y (map φ.toLinearMap φ.toLinearMap c) =
      pairL (x ∘ₗ φ.toLinearMap) (y ∘ₗ φ.toLinearMap) c := by
  induction c using TensorProduct.inductionOn with
  | tmul u v => rfl
  | add c d hc hd => rw [map_add, map_add, map_add, hc, hd]

/-- **N.B. of page 45, on morphisms**: `u ↦ t + φ(u)` carries `Q` to `Q′` iff the pull-back of
functions `A′ → A` is multiplicative. -/
@[montpellier "84, 45"]
theorem isCoverHom_iff_mul (b : L) (c : L ⊗[R] L) (b' : L') (c' : L' ⊗[R] L') (φ : L ≃ₗ[R] L')
    (t : L') : IsCoverHom b c b' c' φ t ↔
      ∀ p q, pull b c b' c' φ t (p * q) = pull b c b' c' φ t p * pull b c b' c' φ t q := by
  rw [isCoverHom_iff]
  constructor
  · rintro ⟨hb, hc⟩ ⟨r, x⟩ ⟨s, y⟩
    refine Prod.ext ?_ ?_
    · change r * s - pairL x y c' + (r • y + s • x - x b' • y) t = (r + x t) * (s + y t) -
        pairL (x ∘ₗ φ.toLinearMap) (y ∘ₗ φ.toLinearMap) c
      rw [← pairL_map]
      rw [hc, map_add, map_add, pairL_tmul, pairL_tmul]
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    · change (r • y + s • x - x b' • y) ∘ₗ φ.toLinearMap =
        (r + x t) • (y ∘ₗ φ.toLinearMap) + (s + y t) • (x ∘ₗ φ.toLinearMap) -
          x (φ b) • (y ∘ₗ φ.toLinearMap)
      have h := congrArg (fun z : Module.Dual R L' => z ∘ₗ φ.toLinearMap) (dual_symm x y t)
      simp only [LinearMap.smul_comp] at h
      rw [hb, map_add, map_smul, smul_eq_mul, LinearMap.sub_comp, LinearMap.add_comp,
        LinearMap.smul_comp, LinearMap.smul_comp, LinearMap.smul_comp]
      linear_combination (norm := module) -h
  · intro h
    have h1 : ∀ x y : Module.Dual R L', -pairL x y c' - x b' * y t =
        x t * y t - pairL x y (map φ.toLinearMap φ.toLinearMap c) := fun x y => by
      have h0 := congrArg Prod.fst (h (0, x) (0, y))
      change 0 * 0 - pairL x y c' + ((0 : R) • y + (0 : R) • x - x b' • y) t =
        (0 + x t) * (0 + y t) - pairL (x ∘ₗ φ.toLinearMap) (y ∘ₗ φ.toLinearMap) c at h0
      rw [pairL_map]
      simp only [zero_smul, zero_add, zero_mul, zero_sub, LinearMap.neg_apply,
        LinearMap.smul_apply, smul_eq_mul] at h0
      linear_combination h0
    have h2 : ∀ x y : Module.Dual R L', (x (φ b) - (x b' + 2 * x t)) • y = 0 := fun x y => by
      have h0 := congrArg Prod.snd (h (0, x) (0, y))
      change ((0 : R) • y + (0 : R) • x - x b' • y) ∘ₗ φ.toLinearMap =
        (0 + x t) • (y ∘ₗ φ.toLinearMap) + (0 + y t) • (x ∘ₗ φ.toLinearMap) -
          x (φ b) • (y ∘ₗ φ.toLinearMap) at h0
      refine LinearMap.ext fun w => ?_
      have h3 := LinearMap.congr_fun h0 (φ.symm w)
      have h4 := LinearMap.congr_fun (dual_symm x y t) w
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, φ.apply_symm_apply,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zero_mul,
        zero_add, LinearMap.zero_apply] at h3 h4 ⊢
      linear_combination h3 + h4
    constructor
    · rw [← sub_eq_zero]
      refine eq_zero_of_dual (R := R) (M := L') fun x => ?_
      have h3 : x (φ b) - (x b' + 2 * x t) = 0 :=
        eq_of_smul_eq_smul (α := Module.Dual R L') fun y => by rw [h2 x y, zero_smul]
      rw [map_sub, map_add, map_smul, smul_eq_mul, h3]
    · refine eq_of_pairL fun x y => ?_
      rw [map_add, map_add, pairL_tmul, pairL_tmul]
      linear_combination h1 x y

/-- **N.B. of page 45**: isomorphisms of algebras `A′ ≃ A` are exactly the pull-backs along the
morphisms of triples `(φ, t)`, each along exactly one. -/
@[montpellier "84, 45"]
theorem existsUnique_coverHom (b : L) (c : L ⊗[R] L) (b' : L') (c' : L' ⊗[R] L')
    (e : QuadAlg b' c' ≃ₐ[R] QuadAlg b c) :
    ∃! g : (L ≃ₗ[R] L') × L', IsCoverHom b c b' c' g.1 g.2 ∧
      e.toLinearEquiv = pull b c b' c' g.1 g.2 := by
  let i : Module.Dual R L →ₗ[R] QuadAlg b c := LinearMap.inr R R _
  let i' : Module.Dual R L' →ₗ[R] QuadAlg b' c' := LinearMap.inr R R _
  let q : QuadAlg b c →ₗ[R] Module.Dual R L := LinearMap.snd R R _
  let q' : QuadAlg b' c' →ₗ[R] Module.Dual R L' := LinearMap.snd R R _
  let f : QuadAlg b c →ₗ[R] R := LinearMap.fst R R _
  have hd : ∀ z : QuadAlg b c, z = f z • (1 : QuadAlg b c) + i (q z) := fun z => Prod.ext
    (by change z.1 = z.1 * 1 + 0; ring) (by change z.2 = z.1 • (0 : Module.Dual R L) + z.2; simp)
  have hd' : ∀ z : QuadAlg b' c', z = (LinearMap.fst R R _ : QuadAlg b' c' →ₗ[R] R) z •
      (1 : QuadAlg b' c') + i' (q' z) := fun z => Prod.ext
    (by change z.1 = z.1 * 1 + 0; ring) (by change z.2 = z.1 • (0 : Module.Dual R L') + z.2; simp)
  have hq1 : q 1 = 0 := rfl
  have hq1' : q' 1 = 0 := rfl
  let θ : Module.Dual R L' ≃ₗ[R] Module.Dual R L := LinearEquiv.ofLinearMap
    (q ∘ₗ e.toLinearMap ∘ₗ i') (q' ∘ₗ e.symm.toLinearMap ∘ₗ i)
    (LinearMap.ext fun x => by
      change q (e (i' (q' (e.symm (i x))))) = x
      have h := congrArg (fun z => q (e z)) (hd' (e.symm (i x)))
      simp only [map_add, map_smul, map_one, hq1, smul_zero, zero_add, e.apply_symm_apply] at h
      exact h.symm)
    (LinearMap.ext fun x => by
      change q' (e.symm (i (q (e (i' x))))) = x
      have h := congrArg (fun z => q' (e.symm z)) (hd (e (i' x)))
      simp only [map_add, map_smul, map_one, hq1', smul_zero, zero_add, e.symm_apply_apply] at h
      exact h.symm)
  let φ : L ≃ₗ[R] L' := (Module.evalEquiv R L).trans
    (θ.dualMap.trans (Module.evalEquiv R L').symm)
  let t : L' := (Module.evalEquiv R L').symm (f ∘ₗ e.toLinearMap ∘ₗ i')
  have hev : ∀ (g : Module.Dual R (Module.Dual R L')) (x : Module.Dual R L'),
      x ((Module.evalEquiv R L').symm g) = g x := fun g x =>
    LinearMap.congr_fun ((Module.evalEquiv R L').apply_symm_apply g) x
  have hφ : ∀ (x : Module.Dual R L') (u : L), x (φ u) = θ x u := fun x u => hev _ x
  have ht : ∀ x : Module.Dual R L', x t = f (e (i' x)) := fun x => hev _ x
  have he : e.toLinearEquiv = pull b c b' c' φ t := by
    refine LinearEquiv.ext fun z => ?_
    change e z = _
    have h := congrArg e (hd' z)
    rw [map_add, map_smul, map_one] at h
    rw [h]
    refine Prod.ext ?_ (LinearMap.ext fun u => ?_)
    · change z.1 * 1 + f (e (i' z.2)) = z.1 + z.2 t
      rw [ht, mul_one]
    · change (z.1 • (0 : Module.Dual R L) + q (e (i' z.2))) u = z.2 (φ u)
      rw [hφ, smul_zero, zero_add]
      rfl
  refine ⟨(φ, t), ⟨?_, he⟩, ?_⟩
  · refine (isCoverHom_iff_mul b c b' c' φ t).2 fun p q => ?_
    rw [← he]
    exact map_mul e p q
  · rintro ⟨φ', t'⟩ ⟨-, he'⟩
    have h := he.symm.trans he'
    refine Prod.ext (LinearEquiv.ext fun u => ?_) ?_
    · rw [← sub_eq_zero]
      refine eq_zero_of_dual (R := R) (M := L') fun x => ?_
      have h' : x (φ u) = x (φ' u) :=
        LinearMap.congr_fun (congrArg Prod.snd (LinearEquiv.congr_fun h (i' x))) u
      change x (φ' u - φ u) = 0
      rw [map_sub, h', sub_self]
    · change t' = t
      rw [← sub_eq_zero]
      refine eq_zero_of_dual (R := R) (M := L') fun x => ?_
      have h' : (0 : R) + x t = 0 + x t' := congrArg Prod.fst (LinearEquiv.congr_fun h (i' x))
      rw [zero_add, zero_add] at h'
      rw [map_sub, h', sub_self]

/-- A morphism of triples gives an isomorphism of algebras. -/
noncomputable def algEquivOf {b : L} {c : L ⊗[R] L} {b' : L'} {c' : L' ⊗[R] L'} {φ : L ≃ₗ[R] L'}
    {t : L'} (h : IsCoverHom b c b' c' φ t) : QuadAlg b' c' ≃ₐ[R] QuadAlg b c :=
  AlgEquiv.ofLinearEquiv (pull b c b' c' φ t)
    (Prod.ext (by change (1 : R) + 0 = 1; ring) rfl)
    ((isCoverHom_iff_mul b c b' c' φ t).1 h)

/-- **Théorème of page 48, for quadratic algebras** (affine base). `2` a non-zero-divisor.
(1) Every quadratic algebra is that of a `(L, b, c)`, `L` invertible, whose triple is
`(L, δ, T₀) = (L, b² − 4c, b mod 2)`, with `T₀² ≡ δ (4)`. (2) Every triple occurs. (3) Each
isomorphism `φ` of triples comes from exactly one isomorphism of algebras whose linear part is
the transpose of `φ`, and (4) every isomorphism of algebras gives one of triples. -/
@[montpellier "84, 48"]
theorem theorem48 (h2 : ∀ x : R, 2 * x = 0 → x = 0) :
    (∀ (A : Type u) [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A],
      Module.rankAtStalk (R := R) A = 2 →
        ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L) (_ : Module.Invertible R L)
          (b : L) (c : L ⊗[R] L), Nonempty (QuadAlg b c ≃ₐ[R] A) ∧
            TripletCond (discL b c) (Submodule.Quotient.mk b)) ∧
    (∀ (δ : L ⊗[R] L) (T₀ : L ⧸ twoL R L), TripletCond δ T₀ →
      ∃ (b : L) (c : L ⊗[R] L), discL b c = δ ∧ Submodule.Quotient.mk b = T₀) ∧
    ∀ (b : L) (c : L ⊗[R] L) (b' : L') (c' : L' ⊗[R] L'),
      (∀ φ : L ≃ₗ[R] L', map (φ : L →ₗ[R] L') (φ : L →ₗ[R] L') (discL b c) = discL b' c' →
        mod2 (φ : L →ₗ[R] L') (Submodule.Quotient.mk b) = Submodule.Quotient.mk b' →
        ∃! e : QuadAlg b' c' ≃ₐ[R] QuadAlg b c, ∃ t, e.toLinearEquiv = pull b c b' c' φ t) ∧
      ∀ e : QuadAlg b' c' ≃ₐ[R] QuadAlg b c, ∃ (φ : L ≃ₗ[R] L') (t : L'),
        e.toLinearEquiv = pull b c b' c' φ t ∧
        map (φ : L →ₗ[R] L') (φ : L →ₗ[R] L') (discL b c) = discL b' c' ∧
        mod2 (φ : L →ₗ[R] L') (Submodule.Quotient.mk b) = Submodule.Quotient.mk b' := by
  refine ⟨fun A _ _ _ _ hA => ?_, fun δ T₀ h => triplet_ess_surj δ T₀ h,
    fun b c b' c' => ⟨fun φ hδ hT => ?_, fun e => ?_⟩⟩
  · obtain ⟨M, i₁, i₂, i₃, b, c, he⟩ := exists_quadAlg hA
    exact ⟨M, i₁, i₂, i₃, b, c, he, tripletCond_discL b c⟩
  · obtain ⟨t, ht, hu⟩ := triplet_full_faithful h2 b c b' c' φ hδ hT
    refine ⟨algEquivOf ht, ⟨t, rfl⟩, ?_⟩
    rintro e ⟨t', ht'⟩
    have h : IsCoverHom b c b' c' φ t' := (isCoverHom_iff_mul b c b' c' φ t').2 fun p q => by
      rw [← ht']
      exact map_mul e p q
    obtain rfl := hu t' h
    exact AlgEquiv.ext fun z => LinearEquiv.congr_fun ht' z
  · obtain ⟨⟨φ, t⟩, ⟨h, he⟩, -⟩ := existsUnique_coverHom b c b' c' e
    exact ⟨φ, t, he, isCoverHom_triplet h⟩

end Morphisms

end Grothendieck.Folder84QuadCovers
