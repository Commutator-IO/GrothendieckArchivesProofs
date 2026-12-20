/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 10, pages 117–139: axioms of ⊗-categories, ⊗-functors, and instructive examples

The typescript « ⊗-catégories » (pp. 117–136) opens with the axioms (n° 1, p. 117), ⊗-functors
and their morphisms (n°s 2–3, p. 118), the dissociation of the data (n° 4, pp. 118–119) and the
remark that `End(𝟙)` is commutative (n° 5, p. 119). His ⊗-category is Mathlib's additive
symmetric monoidal category (`MonoidalCategory`, `SymmetricCategory`, `MonoidalPreadditive`);
his `φ, ψ, u, v` are `α_, β_, λ_, ρ_`.

## Main results

* `braiding_unit_unit`, `rightUnitor_eq_leftUnitor_iff` (p. 117, d)): with `v(X) = u(X) ψ(X, 𝟙)`
  as on the page, `u(𝟙) = v(𝟙)` iff `ψ(𝟙, 𝟙) = id`, and this holds in every braided category.
* `UnitData.hom_eq_of_compatible`, `UnitData.compatible_unique` (p. 117): for a bifunctor `⊗`
  with no associativity or commutativity data, an isomorphism `w : 𝟙 ≃ 𝟙'` compatible with the
  left unit isomorphisms is the composite `u(𝟙') ∘ v'(𝟙)⁻¹` of the page, hence unique. That such a
  `w` is compatible with all of `u, v, u', v'` (« A vérifier ») is not proved here.
* `not_unit_of_tensor` (p. 118, 3) b)): compatibility of a morphism of ⊗-functors with the unit
  is not a formal consequence of compatibility with `c`, as his hand correction of the typescript
  guesses (« peut-être » struck, « sans doute pas une » written in): the zero endomorphism of the
  identity ⊗-functor of `ℚ`-vector spaces is compatible with `c` and not with the unit.
  `unit_of_tensor_of_isIso`: it is a consequence when the component at `𝟙` is invertible (and the
  unit maps `ε` of the two functors are), the case his « cf plus bas » points to. The argument is
  the one of p. 168 for group-like elements: `a ∘ a = a` in `End(𝟙)`.
* `endUnit_tensor_eq_comp`, `endUnit_comm` (p. 119, 5)): for `u, v ∈ End(𝟙)`, `u ⊗ v = uv = vu`
  (Eckmann–Hilton); the symmetry is not used.
* `two_eq_zero_of_koszul_line` (p. 121, « A prouver », « ??? »): the core of the claim that
  graded spaces with the Koszul rule have no fibre functor: on a line the flip of `L ⊗ L` is the
  identity (`comm_eq_id_of_finrank_one`), so the Koszul sign `-1` can only go to it if
  `2 = 0`. The claim is therefore false in characteristic `2`; the passage from this lemma to
  « no fibre functor » (that a fibre functor sends an odd line to a line) is not formalised.
* `int_degree_eq_zero`, `two_eq_zero_of_int_graded` (p. 131, « fibre functors gradués »): read
  with the `ℤ`-graded targets of n° 8, a ⊗-functor from `G`-graded spaces, `G` finite, puts every
  invertible object in degree `0` (an additive `G → ℤ` vanishes), so it is an ordinary fibre
  functor and the Koszul sign does not help: for `σ(g, g) = -1` the line `F(L_g)` gives `2 = 0`.
  This is his « sans doute … même résultat négatif » for that reading. With `ℤ/2`-graded targets
  (his margin of p. 130) the identity functor of super vector spaces is a counterexample (not in
  Lean).
* `twisted_group_algebra_not_comm` (p. 128, question « B est-il commutatif ? »): no, by his own
  example of p. 130: the twisted group algebra of `(ℤ/2)²` is `M₂(K)`, not commutative.
* `pauli_not_coboundary` (p. 130): `H²((ℤ/2)², Kˣ) ≠ 0` for every field `K` of characteristic
  `≠ 2` (so after any extension), by an explicit cocycle that is not symmetric.
* `line_iso_iff`, `line_dual_iso_iff` (p. 139): rank-one objects given by characters
  `χ : π → K'ˣ` are isomorphic iff the characters agree, and `L_χ^∨ ≃ L_χ` iff `χ` takes its
  values in `±1`.

## Not formalised

The claim of p. 119 that the compatibility between associativity and unit is not a consequence
of the other axioms (a counterexample would be a non-trivial construction); the statements on
the additive structure (biadditivity, `End(𝟙)` acting `k`-linearly), which are Mathlib's
`MonoidalPreadditive` and `MonoidalLinear`; the dictionary between fibre functors of `k(G)` and
extensions of `G` by `kˣ` (p. 130); the identification of rank-one motives with characters
(p. 139), which is the page's own.

## References

* A. Grothendieck, cote 10, pp. 117–121, 128–130, 139; modernised reading
  `transcripts/10/10.modern.tex`
* G. M. Kelly, *On MacLane's conditions for coherence of natural associativities,
  commutativities, etc.*, J. Algebra 1 (1964).
-/

@[expose] public section

namespace Grothendieck.Folder10.TensorCategories

open CategoryTheory MonoidalCategory

section Braided

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- Page 117, d): his right unit isomorphism `v(X) = u(X) ψ(X, 𝟙)`. -/
def vUnit (X : C) : X ⊗ 𝟙_ C ⟶ X := (β_ X (𝟙_ C)).hom ≫ (λ_ X).hom

/-- Page 117, d): `u(𝟙) = v(𝟙)` iff `ψ(𝟙, 𝟙) = id`. -/
@[montpellier "10, 117"]
theorem rightUnitor_eq_leftUnitor_iff :
    vUnit (𝟙_ C) = (λ_ (𝟙_ C)).hom ↔ (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
  unfold vUnit
  constructor
  · intro h
    rw [← cancel_mono (λ_ (𝟙_ C)).hom, h, Category.id_comp]
  · intro h
    rw [h, Category.id_comp]

/-- In a braided category `ψ(𝟙, 𝟙) = id`, so the condition of page 117, d) always holds. -/
theorem braiding_unit_unit : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

end Braided

section Unit

variable {C : Type*} [Category C]

/-- Page 117: a unit for a bifunctor `T`, with no associativity or commutativity: an object `e`
with `u(X) : e ⊗ X ≃ X`, `v(X) : X ⊗ e ≃ X` natural, and `u(e) = v(e)`. -/
structure UnitData (T : C ⥤ C ⥤ C) where
  /-- The unit object. -/
  e : C
  /-- `u(X) : e ⊗ X ≃ X`. -/
  u : T.obj e ≅ 𝟭 C
  /-- `v(X) : X ⊗ e ≃ X`. -/
  v : T.flip.obj e ≅ 𝟭 C
  /-- `u(e) = v(e)`. -/
  u_eq_v : u.app e = v.app e

/-- An isomorphism `w : e ≃ e'` is compatible with the left unit isomorphisms `u`, `u'`. -/
def UnitData.LeftCompatible {T : C ⥤ C ⥤ C} (D D' : UnitData T) (w : D.e ≅ D'.e) : Prop :=
  ∀ X, (T.map w.hom).app X ≫ D'.u.hom.app X = D.u.hom.app X

/-- Page 117: a compatible `w` is the composite `e → e ⊗ e' → e'` of `v'(e)⁻¹` and `u(e')`. -/
@[montpellier "10, 117"]
theorem UnitData.hom_eq_of_compatible {T : C ⥤ C ⥤ C} (D D' : UnitData T) (w : D.e ≅ D'.e)
    (hw : D.LeftCompatible D' w) : w.hom = D'.v.inv.app D.e ≫ D.u.hom.app D'.e := by
  have h1 := hw D'.e
  have hnat := D'.v.hom.naturality w.hom
  have huv : D'.u.hom.app D'.e = D'.v.hom.app D'.e := congrArg Iso.hom D'.u_eq_v
  simp only [Functor.flip_obj_map, Functor.id_map] at hnat
  rw [huv, hnat] at h1
  rw [← h1, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- Page 117: the compatible isomorphism is unique (« il existe un unique »). -/
@[montpellier "10, 117"]
theorem UnitData.compatible_unique {T : C ⥤ C ⥤ C} (D D' : UnitData T) (w w' : D.e ≅ D'.e)
    (hw : D.LeftCompatible D' w) (hw' : D.LeftCompatible D' w') : w = w' := by
  ext
  rw [UnitData.hom_eq_of_compatible D D' w hw, UnitData.hom_eq_of_compatible D D' w' hw']

end Unit

section Functors

open Functor.LaxMonoidal

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]

/-- Page 118, 3) a): a morphism of functors `η : F → G` is compatible with the `c`'s. -/
def TensorCompatible {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (η : F ⟶ G) : Prop :=
  ∀ X Y, μ F X Y ≫ η.app (X ⊗ Y) = (η.app X ⊗ₘ η.app Y) ≫ μ G X Y

/-- Page 118, 3) b): `η` is compatible with the unit isomorphisms. -/
def UnitCompatible {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (η : F ⟶ G) : Prop :=
  ε F ≫ η.app (𝟙_ C) = ε G

/-- Page 118, 3) b): b) is not a formal consequence of a). The typescript had « peut-être
conséquence formelle »; his hand correction reads « sans doute pas une » conséquence formelle, and
this confirms his corrected guess: the zero endomorphism of the identity ⊗-functor of
`ℚ`-vector spaces satisfies a) and not b). -/
@[montpellier "10, 118"]
theorem not_unit_of_tensor :
    ∃ η : 𝟭 (ModuleCat.{0} ℚ) ⟶ 𝟭 (ModuleCat.{0} ℚ), TensorCompatible η ∧ ¬ UnitCompatible η := by
  refine ⟨0, fun X Y => ?_, fun h => ?_⟩
  · simp [MonoidalPreadditive.zero_tensor]
  · have h1 := congrArg (fun f => f.hom (1 : ℚ)) h
    simp only [ModuleCat.hom_comp] at h1
    exact zero_ne_one (α := ℚ) h1

/-- Page 118, 3) b), the case his « cf plus bas » points to (p. 168): if the unit maps `ε` of
`F` and `G` and the component of `η` at `𝟙` are invertible, compatibility with `c` implies
compatibility with the unit. With `b = ε_F ≫ η_𝟙` and `a = b ≫ ε_G⁻¹ ∈ End(𝟙)`, compatibility
with `c` at `(𝟙, 𝟙)` gives `a ≫ b = b`, the argument of p. 168 (`ε(s)² = ε(s)`). -/
theorem unit_of_tensor_of_isIso {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (η : F ⟶ G)
    [IsIso (ε F)] [IsIso (ε G)] [IsIso (η.app (𝟙_ C))] (h : TensorCompatible η) :
    UnitCompatible η := by
  set b := ε F ≫ η.app (𝟙_ C) with hb
  set a := b ≫ inv (ε G) with ha
  have hba : b = a ≫ ε G := by rw [ha, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hF := left_unitality (F := F) (𝟙_ C)
  have hG := left_unitality (F := G) (𝟙_ C)
  -- first computation: through `F`
  have c1 : (b ⊗ₘ b) ≫ μ G _ _ ≫ G.map (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ D)).hom ≫ b := by
    rw [hb, ← tensorHom_comp_tensorHom, Category.assoc, ← reassoc_of% (h (𝟙_ C) (𝟙_ C)),
      ← η.naturality, MonoidalCategory.tensorHom_def', Category.assoc, ← reassoc_of% hF,
      leftUnitor_naturality_assoc]
  -- second computation: through `G`
  have hbb : b ⊗ₘ b = (a ⊗ₘ b) ≫ (ε G ▷ G.obj (𝟙_ C)) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, ← hba]
  have c2 : (b ⊗ₘ b) ≫ μ G _ _ ≫ G.map (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ D)).hom ≫ a ≫ b := by
    rw [hbb, Category.assoc, ← hG, MonoidalCategory.tensorHom_def, Category.assoc,
      leftUnitor_naturality, ← Category.assoc (a ▷ _), unitors_equal, rightUnitor_naturality,
      ← unitors_equal, Category.assoc]
  have hab : a ≫ b = b := by
    have := c1.symm.trans c2
    rw [cancel_epi] at this
    exact this.symm
  have ha1 : a = 𝟙 _ := by
    have : IsIso b := by rw [hb]; infer_instance
    rw [← cancel_mono b, hab, Category.id_comp]
  change b = ε G
  rw [hba, ha1, Category.id_comp]

end Functors

section EndUnit

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Page 119, 5): for `u, v ∈ End(𝟙)`, `u ⊗ v = uv` (through `𝟙 ⊗ 𝟙 ≃ 𝟙`). -/
@[montpellier "10, 119"]
theorem endUnit_tensor_eq_comp (u v : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ (λ_ (𝟙_ C)).hom = u ≫ v := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    unitors_inv_equal, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- Page 119, 5): the same composite is also `vu`. -/
theorem endUnit_tensor_eq_comp' (u v : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ (λ_ (𝟙_ C)).hom = v ≫ u := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality,
    ← unitors_equal, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- Page 119, 5): `End(𝟙)` is commutative, `u ⊗ v = uv = vu`, without the symmetry. -/
@[montpellier "10, 119"]
theorem endUnit_comm (u v : 𝟙_ C ⟶ 𝟙_ C) : u ≫ v = v ≫ u := by
  rw [← endUnit_tensor_eq_comp, endUnit_tensor_eq_comp']

end EndUnit

section Examples

open TensorProduct

/-- Page 121 (the Koszul rule): on a line `L` the flip of `L ⊗ L` is the identity. -/
theorem comm_eq_id_of_finrank_one {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (hL : Module.finrank K L = 1) (t : L ⊗[K] L) : TensorProduct.comm K L L t = t := by
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp hL
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨c, rfl⟩ := hv a
    obtain ⟨d, rfl⟩ := hv b
    rw [TensorProduct.smul_tmul_smul, map_smul, TensorProduct.comm_tmul]
  | add s t hs ht => rw [map_add, hs, ht]

/-- Page 121, the « A prouver » with « ??? »: a ⊗-functor compatible with the symmetries sends the
Koszul symmetry `-1` of an odd line `L` to the flip of `F(L) ⊗ F(L)`. If `F(L)` is a line, the
flip is the identity, so `-1 = 1` in `K`: the claim holds only in characteristic `≠ 2` (in
characteristic `2` the Koszul rule changes nothing, as page 123 notes). -/
theorem two_eq_zero_of_koszul_line {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (hL : Module.finrank K L = 1)
    (h : ∀ t : L ⊗[K] L, TensorProduct.comm K L L t = -t) : (2 : K) = 0 := by
  have hLL : Module.finrank K (L ⊗[K] L) = 1 := by rw [Module.finrank_tensorProduct, hL]
  have : Nontrivial (L ⊗[K] L) := Module.nontrivial_of_finrank_pos (by rw [hLL]; exact one_pos)
  obtain ⟨t, ht⟩ := exists_ne (0 : L ⊗[K] L)
  have h1 : t = -t := (comm_eq_id_of_finrank_one hL t).symm.trans (h t)
  have h2 : (2 : K) • t = 0 := by rw [two_smul]; nth_rewrite 2 [h1]; exact add_neg_cancel t
  exact (smul_eq_zero.mp h2).resolve_right ht

/-- An additive map from a finite group to `ℤ` is zero: degrees of invertible objects of the
category of `G`-graded spaces under a `ℤ`-graded ⊗-functor (they add, `G` is finite). -/
theorem int_degree_eq_zero {G : Type*} [AddGroup G] [Finite G] (d : G →+ ℤ) (g : G) :
    d g = 0 := by
  have h := congrArg d (card_nsmul_eq_zero' (x := g))
  rw [map_nsmul, map_zero, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.card_pos.ne')

/-- Page 131, with `ℤ`-graded twisted fibre functors as in n° 8: if `L = F(L_g)` is a line of
degree `d g`, `d : G → ℤ` additive, `G` finite, and the symmetry `σ(g, g) = -1` goes to the
Koszul-signed flip `(-1)^{(d g)²} · flip`, then `2 = 0`. So for this reading graded fibre
functors do not help in any characteristic, as he guesses (« sans doute »). -/
theorem two_eq_zero_of_int_graded {G : Type*} [AddGroup G] [Finite G] (d : G →+ ℤ) (g : G)
    {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (hL : Module.finrank K L = 1)
    (h : ∀ t : L ⊗[K] L, ((-1 : K) ^ (d g * d g).natAbs) • TensorProduct.comm K L L t = -t) :
    (2 : K) = 0 := by
  refine two_eq_zero_of_koszul_line hL fun t => ?_
  simpa [int_degree_eq_zero d g] using h t

/-- Page 130 (answering the question of page 128): the 2-cocycle `(a, b) ↦ a₁ b₂` of
`(ℤ/2)²` with values in `ℤ/2 = μ₂`. -/
def pauli (a b : ZMod 2 × ZMod 2) : ZMod 2 := a.1 * b.2

theorem pauli_cocycle (a b c : ZMod 2 × ZMod 2) :
    pauli a b + pauli (a + b) c = pauli a (b + c) + pauli b c := by
  simp only [pauli, Prod.fst_add, Prod.snd_add]
  ring

/-- `ℤ/2 → Kˣ`, `0 ↦ 1`, `1 ↦ -1`. -/
def sgn {K : Type*} [Field K] (z : ZMod 2) : Kˣ := (-1) ^ z.val

lemma sgn_add {K : Type*} [Field K] (a b : ZMod 2) : (sgn (a + b) : Kˣ) = sgn a * sgn b := by
  rw [sgn, sgn, sgn, ZMod.val_add, ← pow_add]
  ext
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  exact (neg_one_pow_eq_pow_mod_two _).symm

/-- Page 130: for `G = (ℤ/2)²` and any field `K` of characteristic `≠ 2` (algebraically closed or
not, so also after any extension), the class of `sgn ∘ pauli` in `H²(G, Kˣ)` is not zero: it is
a 2-cocycle and not a coboundary, since every coboundary `f(a) f(b) / f(a + b)` of the commutative
group `G` is symmetric in `a, b`. -/
@[montpellier "10, 130"]
theorem pauli_not_coboundary {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ a b c, (sgn (pauli a b) : Kˣ) * sgn (pauli (a + b) c) =
      sgn (pauli a (b + c)) * sgn (pauli b c)) ∧
    ¬ ∃ f : ZMod 2 × ZMod 2 → Kˣ, ∀ a b, (sgn (pauli a b) : Kˣ) = f a * f b / f (a + b) := by
  refine ⟨fun a b c => by rw [← sgn_add, ← sgn_add, pauli_cocycle], ?_⟩
  rintro ⟨f, hf⟩
  have h1 := hf (1, 0) (0, 1)
  have h2' := hf (0, 1) (1, 0)
  rw [add_comm (0, 1), mul_comm (f (0, 1))] at h2'
  rw [← h2'] at h1
  have : (-1 : K) = 1 := by
    have := congrArg (fun x : Kˣ => (x : K)) h1
    simpa [sgn, pauli, ZMod.val_one] using this
  apply h2
  linear_combination -this

/-- Page 128, question: is `B` commutative when `A` is? No (page 130): the twisted group algebra
of `(ℤ/2)²` by `pauli` is `M₂(K)`, with `e_x = diag(1, -1)`, `e_y` the swap,
`e_x² = e_y² = 1` and `e_x e_y = - e_y e_x ≠ e_y e_x`. -/
@[montpellier "10, 128"]
theorem twisted_group_algebra_not_comm {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    let X : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, -1]
    let Y : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
    X * X = 1 ∧ Y * Y = 1 ∧ X * Y = -(Y * X) ∧ X * Y ≠ Y * X := by
  intro X Y
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at this
    apply h2
    linear_combination this

/-- Page 139: two lines with characters `χ, χ' : π → Kˣ` are isomorphic iff `χ = χ'`. -/
theorem line_iso_iff {π K : Type*} [Group π] [Field K] (χ χ' : π →* Kˣ) :
    (∃ c : Kˣ, ∀ g, c * χ g = χ' g * c) ↔ χ = χ' := by
  constructor
  · rintro ⟨c, hc⟩
    ext g
    have := hc g
    rw [mul_comm] at this
    exact congrArg Units.val (mul_right_cancel this)
  · rintro rfl
    exact ⟨1, fun g => by rw [one_mul, mul_one]⟩

/-- Page 139: the dual `L_χ^∨ = L_{χ̌}`, `χ̌(g) = χ(g⁻¹)`, is isomorphic to `L_χ` iff `χ` takes
its values in `±1`. -/
@[montpellier "10, 139"]
theorem line_dual_iso_iff {π K : Type*} [Group π] [Field K] (χ : π →* Kˣ) :
    (∃ c : Kˣ, ∀ g, c * χ g⁻¹ = χ g * c) ↔ ∀ g, (χ g : K) = 1 ∨ (χ g : K) = -1 := by
  have hdual : ∀ g, χ g⁻¹ = (χ⁻¹ : π →* Kˣ) g := fun g => by simp
  simp_rw [hdual]
  rw [line_iso_iff]
  constructor
  · intro h g
    have := congrArg (fun φ : π →* Kˣ => (φ g : K)) h
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val] at this
    have hne : (χ g : K) ≠ 0 := (χ g).ne_zero
    have hsq : (χ g : K) * χ g = 1 := by
      nth_rewrite 1 [← this]
      exact inv_mul_cancel₀ hne
    rcases mul_self_eq_one_iff.mp hsq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  · intro h
    ext g
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    rcases h g with h1 | h1 <;> rw [h1] <;> norm_num

end Examples

end Grothendieck.Folder10.TensorCategories
