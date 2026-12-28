/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.FlatIdeals
public import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the flat modules of a topos and the monomorphisms

Let `O` be a commutative ring of a category `E` and `M` an `O`-module. If `M` is flat in the sense
of the equational criterion (`IsFlat`), then for every linear monomorphism `j : N ⟶ P` of
`O`-modules, `N ⊗ M → P ⊗ M` is a monomorphism (`IsFlat.tensorMono`). The tensor products are the
sheaves attached to the presheaves of the tensor products of the modules of points, and the
statement is expressed on these presheaves: a point of the first one whose image is locally zero is
locally zero. Here « locally » means after composition with the morphisms of a jointly epimorphic
family. Hence the criterion by the ideals of finite type gives this exactness property
(`tensorMono_of_universal`).

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 4:48:27 and 4:49:31
-/

@[expose] public section

universe v u

open CategoryTheory Limits TensorProduct

namespace Buffalo.Topos.FlatObj

/-! ## Commutative algebra -/

section Algebra

variable {R M P N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
  [AddCommGroup N] [Module R N]

/-- The zero elements `∑ pᵢ ⊗ mᵢ` of a tensor product, without hypothesis on the `pᵢ`. -/
lemma exists_of_sum_eq_zero {n : ℕ} (p : Fin n → P) (m : Fin n → M)
    (h : ∑ i, p i ⊗ₜ[R] m i = 0) :
    ∃ (q k : ℕ) (p' : Fin q → P) (a : Fin n → Fin k → R) (b : Fin q → Fin k → R) (y : Fin k → M),
      (∀ i, m i = ∑ j, a i j • y j) ∧ (∀ r, ∑ j, b r j • y j = 0) ∧
        ∀ j, ∑ i, a i j • p i + ∑ r, b r j • p' r = 0 := by
  let P₀ : Submodule R P := Submodule.span R (Set.range p)
  have hP₀ : P₀.FG := Submodule.fg_span (Set.finite_range p)
  let t : P₀ ⊗[R] M := ∑ i, (⟨p i, Submodule.subset_span ⟨i, rfl⟩⟩ : P₀) ⊗ₜ m i
  have ht : P₀.subtype.rTensor M t = 0 := by
    rw [map_sum]
    exact h
  obtain ⟨Q, hPQ, hQ, h1⟩ := TensorProduct.eq_zero_of_fg_of_subtype_eq_zero hP₀ ht
  obtain ⟨q, p', rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hQ
  let f : Fin n ⊕ Fin q → Submodule.span R (Set.range p') :=
    Sum.elim (fun i => ⟨p i, hPQ (Submodule.subset_span ⟨i, rfl⟩)⟩)
      fun r => ⟨p' r, Submodule.subset_span ⟨r, rfl⟩⟩
  have hf : Submodule.span R (Set.range f) = ⊤ := by
    refine top_unique ?_
    have h2 : Submodule.span R (Set.range fun r => (⟨p' r, Submodule.subset_span ⟨r, rfl⟩⟩ :
        Submodule.span R (Set.range p'))) = ⊤ := by
      refine Submodule.map_injective_of_injective (Submodule.injective_subtype _) ?_
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
      rfl
    rw [← h2]
    exact Submodule.span_mono (by rintro _ ⟨r, rfl⟩; exact ⟨Sum.inr r, rfl⟩)
  have h3 : ∑ s, f s ⊗ₜ[R] Sum.elim m 0 s = 0 := by
    rw [Fintype.sum_sum_type]
    have h4 : ∑ r : Fin q, f (Sum.inr r) ⊗ₜ[R] (Sum.elim m 0 (Sum.inr r) : M) = 0 :=
      Finset.sum_eq_zero fun r _ => TensorProduct.tmul_zero _ _
    rw [h4, add_zero]
    rw [map_sum] at h1
    exact h1
  obtain ⟨k, a, y, h5, h6⟩ := TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero R hf h3
  refine ⟨q, k, p', fun i => a (Sum.inl i), fun r => a (Sum.inr r), y, fun i => h5 (Sum.inl i),
    fun r => (h5 (Sum.inr r)).symm, fun j => ?_⟩
  have h7 := congrArg (Submodule.subtype _) (h6 j)
  rw [map_sum, map_zero, Fintype.sum_sum_type] at h7
  exact h7

/-- The conclusion of the argument: an element of `N ⊗ M` is zero if the relations which make its
image in `P ⊗ M` zero have been solved. -/
lemma sum_eq_zero_of {J : N →ₗ[R] P} (hJ : Function.Injective J) {n q k l : ℕ} (x : Fin n → N)
    (p' : Fin q → P) (a : Fin n → Fin k → R) (b : Fin q → Fin k → R) (c : Fin k → Fin l → R)
    (y : Fin k → M) (w : Fin l → M) (m : Fin n → M) (h1 : ∀ i, m i = ∑ j, a i j • y j)
    (h2 : ∀ j, y j = ∑ t, c j t • w t) (h3 : ∀ r t, ∑ j, b r j * c j t = 0)
    (h4 : ∀ j, ∑ i, a i j • J (x i) + ∑ r, b r j • p' r = 0) :
    ∑ i, x i ⊗ₜ[R] m i = 0 := by
  have h5 : ∀ t, ∑ j, c j t • ∑ i, a i j • x i = 0 := fun t => hJ (by
    have h6 : ∀ j, ∑ i, a i j • J (x i) = - ∑ r, b r j • p' r := fun j =>
      eq_neg_of_add_eq_zero_left (h4 j)
    have h7 : ∀ j, J (∑ i, a i j • x i) = - ∑ r, b r j • p' r := fun j => by
      rw [← h6 j, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul J _ _
    rw [map_sum, map_zero]
    refine (Finset.sum_congr rfl fun j _ => (map_smul J _ _).trans (congrArg _ (h7 j))).trans ?_
    simp only [smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_smul]
    have h8 := h3 r t
    simp only [mul_comm (b r _)] at h8
    rw [h8, zero_smul])
  have h8 : ∑ i, x i ⊗ₜ[R] m i = ∑ t, (∑ j, c j t • ∑ i, a i j • x i) ⊗ₜ[R] w t := by
    simp only [h1, h2, TensorProduct.tmul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (Finset.sum_comm).symm |>.symm |>.symm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
    exact smul_comm _ _ _
  rw [h8]
  exact Finset.sum_eq_zero fun t _ => by rw [h5, TensorProduct.zero_tmul]

/-- A system of relations solved up to its last one, then the last one. -/
lemma relations_step {q k l e : ℕ} (b : Fin (q + 1) → Fin k → R) (c : Fin k → Fin l → R)
    (d : Fin l → Fin e → R) (y : Fin k → M) (w : Fin l → M) (z : Fin e → M)
    (h1 : ∀ j, y j = ∑ t, c j t • w t) (h2 : ∀ (r : Fin q) t, ∑ j, b r.castSucc j * c j t = 0)
    (h3 : ∀ t, w t = ∑ s, d t s • z s)
    (h4 : ∀ s, ∑ t, (∑ j, b (Fin.last q) j * c j t) * d t s = 0) :
    (∀ j, y j = ∑ s, (∑ t, c j t * d t s) • z s) ∧
      ∀ r s, ∑ j, b r j * ∑ t, c j t * d t s = 0 := by
  have h5 : ∀ r s, ∑ j, b r j * ∑ t, c j t * d t s = ∑ t, (∑ j, b r j * c j t) * d t s :=
    fun r s => by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
  refine ⟨fun j => ?_, fun r s => ?_⟩
  · simp only [h1 j, h3, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  · rw [h5]
    induction r using Fin.lastCases with
    | last => exact h4 s
    | cast r => exact Finset.sum_eq_zero fun t _ => by rw [h2, zero_mul]

end Algebra

/-! ## Local properties -/

variable {E : Type u} [Category.{v} E]

/-- A property of the morphisms to `T` is true locally if the morphisms which have it form a
jointly epimorphic family. -/
def Loc {T : E} (p : ∀ S : E, (S ⟶ T) → Prop) : Prop :=
  ∀ {W : E} (u w : T ⟶ W), (∀ {S : E} (s : S ⟶ T), p S s → s ≫ u = s ≫ w) → u = w

lemma Loc.of_all {T : E} {p : ∀ S : E, (S ⟶ T) → Prop} (h : p T (𝟙 T)) : Loc p :=
  fun u w huw => by simpa using huw (𝟙 T) h

lemma Loc.trans {T : E} {p q : ∀ S : E, (S ⟶ T) → Prop} (h : Loc p)
    (h' : ∀ {S : E} (s : S ⟶ T), p S s → Loc fun S' (s' : S' ⟶ S) => q S' (s' ≫ s)) : Loc q :=
  fun u w huw => h u w fun s hs => h' s hs _ _ fun s' hs' => by
    rw [← Category.assoc, ← Category.assoc]
    exact huw _ hs'

variable {O : E} [RingStr O] {M N P : E} [AbStr M] [ModStr O M] [AbStr N] [ModStr O N] [AbStr P]
  [ModStr O P]

attribute [local instance] RingStr.ring AbStr.grp ModStr.mod

/-- In a flat module, a finite system of relations between points is locally trivial. -/
lemma IsFlat.system (hM : IsFlat O M) (q : ℕ) {T : E} {k : ℕ} (b : Fin q → Fin k → (T ⟶ O))
    (y : Fin k → (T ⟶ M)) (h : ∀ r, ∑ j, b r j • y j = 0) :
    Loc fun S (s : S ⟶ T) => ∃ (l : ℕ) (c : Fin k → Fin l → (S ⟶ O)) (w : Fin l → (S ⟶ M)),
      (∀ j, s ≫ y j = ∑ t, c j t • w t) ∧ ∀ r t, ∑ j, (s ≫ b r j) * c j t = 0 := by
  induction q with
  | zero =>
    refine Loc.of_all ⟨k, fun j t => if j = t then 1 else 0, y, fun j => ?_, fun r => r.elim0⟩
    simp
  | succ q ih =>
    refine Loc.trans (ih (fun r => b r.castSucc) fun r => h _) fun {S} s ⟨l, c, w, h1, h2⟩ => ?_
    have h3 : ∑ t, (∑ j, (s ≫ b (Fin.last q) j) * c j t) • w t = 0 := by
      have h4 := congrArg (AbStr.pre s) (h (Fin.last q))
      rw [map_zero] at h4
      refine Eq.trans ?_ ((comp_relation s _ _).symm.trans h4)
      simp only [h1, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
    refine Loc.trans (hM S l _ w h3) fun {S'} s' ⟨e, d, z, h5, h6⟩ => Loc.of_all ?_
    have h7 := relations_step (fun r j => s' ≫ s ≫ b r j) (fun j t => s' ≫ c j t) d
      (fun j => s' ≫ s ≫ y j) (fun t => s' ≫ w t) z
      (fun j => by rw [h1 j, comp_relation])
      (fun r t => by
        have h8 := congrArg (RingStr.pre s') (h2 r t)
        rw [map_sum, map_zero] at h8
        exact (Finset.sum_congr rfl fun _ _ => (RingStr.comp_mul s' _ _).symm).trans h8)
      h5 (fun r => by
        refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (h6 r)
        congr 1
        refine Eq.trans ?_ (map_sum (RingStr.pre s') _ _).symm
        exact Finset.sum_congr rfl fun _ _ => (RingStr.comp_mul s' _ _).symm)
    refine ⟨e, fun j r => ∑ t, (s' ≫ c j t) * d t r, z, fun j => ?_, fun r t => ?_⟩
    · simpa only [Category.id_comp, Category.assoc] using h7.1 j
    · simpa only [Category.id_comp, Category.assoc] using h7.2 r t

/-! ## The tensor products -/

variable (O M) in
/-- The restriction of the points of the presheaf tensor product `N ⊗ M`. -/
noncomputable def tRes (N : E) [AbStr N] [ModStr O N] {S T : E} (s : S ⟶ T) :
    (T ⟶ N) ⊗[T ⟶ O] (T ⟶ M) →+ (S ⟶ N) ⊗[S ⟶ O] (S ⟶ M) :=
  TensorProduct.liftAddHom
    ((AddMonoidHom.mk' (fun x : S ⟶ N => (TensorProduct.mk (S ⟶ O) _ (S ⟶ M)
      x).toAddMonoidHom.comp (AbStr.pre s)) fun x y => by
        ext m; exact TensorProduct.add_tmul x y _).comp (AbStr.pre s))
    fun c x m => by
      change (s ≫ (c • x)) ⊗ₜ (s ≫ m) = (s ≫ x) ⊗ₜ (s ≫ (c • m))
      rw [ModStr.comp_smul, ModStr.comp_smul, TensorProduct.smul_tmul]

lemma tRes_tmul {S T : E} (s : S ⟶ T) (x : T ⟶ N) (m : T ⟶ M) :
    tRes O M N s (x ⊗ₜ m) = (s ≫ x) ⊗ₜ (s ≫ m) := rfl

lemma tRes_tRes {S S' T : E} (s' : S' ⟶ S) (s : S ⟶ T) (z : (T ⟶ N) ⊗[T ⟶ O] (T ⟶ M)) :
    tRes O M N s' (tRes O M N s z) = tRes O M N (s' ≫ s) z := by
  induction z with
  | tmul x m => simp only [tRes_tmul, Category.assoc]
  | add z z' h h' => rw [map_add, map_add, map_add, h, h']

variable (O) in
/-- The linear morphisms of `O`-modules. -/
structure IsLinear (j : N ⟶ P) : Prop where
  /-- compatibility with the sums -/
  add : ∀ {T : E} (x y : T ⟶ N), (x + y) ≫ j = x ≫ j + y ≫ j
  /-- compatibility with the operation of `O` -/
  smul : ∀ {T : E} (a : T ⟶ O) (x : T ⟶ N), (a • x) ≫ j = a • (x ≫ j)

/-- The linear map defined on the points by a linear morphism. -/
def IsLinear.app {j : N ⟶ P} (hj : IsLinear O j) (T : E) : (T ⟶ N) →ₗ[(T ⟶ O)] (T ⟶ P) where
  toFun x := x ≫ j
  map_add' := hj.add
  map_smul' := hj.smul

variable (M) in
/-- The morphism `N ⊗ M → P ⊗ M` is a monomorphism: a point of the presheaf tensor product `N ⊗ M`
with a locally zero image is locally zero. -/
def TensorMono {j : N ⟶ P} (hj : IsLinear O j) : Prop :=
  ∀ {T : E} (z : (T ⟶ N) ⊗[T ⟶ O] (T ⟶ M)),
    (Loc fun S (s : S ⟶ T) => (hj.app S).rTensor (S ⟶ M) (tRes O M N s z) = 0) →
      Loc fun _ (s : _ ⟶ T) => tRes O M N s z = 0

lemma exists_sum' {T : E} (z : (T ⟶ N) ⊗[T ⟶ O] (T ⟶ M)) :
    ∃ (n : ℕ) (x : Fin n → (T ⟶ N)) (m : Fin n → (T ⟶ M)), z = ∑ i, x i ⊗ₜ m i := by
  induction z with
  | tmul x m => exact ⟨1, fun _ => x, fun _ => m, by simp⟩
  | add z z' h h' =>
    obtain ⟨n, x, m, rfl⟩ := h
    obtain ⟨n', x', m', rfl⟩ := h'
    refine ⟨n + n', Fin.append x x', Fin.append m m', ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

lemma IsFlat.loc_zero (hM : IsFlat O M) {j : N ⟶ P} [Mono j] (hj : IsLinear O j) {T : E}
    (z : (T ⟶ N) ⊗[T ⟶ O] (T ⟶ M)) (hz : (hj.app T).rTensor (T ⟶ M) z = 0) :
    Loc fun _ (s : _ ⟶ T) => tRes O M N s z = 0 := by
  obtain ⟨n, x, m, rfl⟩ := exists_sum' z
  rw [map_sum] at hz
  obtain ⟨q, k, p', a, b, y, h1, h2, h3⟩ := exists_of_sum_eq_zero (fun i => x i ≫ j) m hz
  refine Loc.trans (hM.system q b y h2) fun {S} s ⟨l, c, w, h4, h5⟩ => Loc.of_all ?_
  rw [Category.id_comp, map_sum]
  refine sum_eq_zero_of (J := hj.app S) (fun f g h => (cancel_mono j).1 h) (fun i => s ≫ x i)
    (fun r => s ≫ p' r) (fun i t => s ≫ a i t) (fun r t => s ≫ b r t) c (fun t => s ≫ y t) w
    (fun i => s ≫ m i) (fun i => ?_) h4 h5 fun t => ?_
  · rw [h1 i, comp_relation]
  · have h6 := congrArg (AbStr.pre s) (h3 t)
    rw [map_zero, map_add] at h6
    refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) h6
    · refine Eq.trans ?_ (comp_relation s _ _).symm
      exact Finset.sum_congr rfl fun i _ => congrArg _ (Category.assoc _ _ _)
    · exact (comp_relation s _ _).symm

/-- A flat module, in the sense of the equational criterion, transforms the linear monomorphisms
into monomorphisms by tensor product. -/
@[buffalo "ORG14LNb5gE-17307"]
theorem IsFlat.tensorMono (hM : IsFlat O M) {j : N ⟶ P} [Mono j] (hj : IsLinear O j) :
    TensorMono M hj := fun z hz => Loc.trans hz fun s hs => by
  have h1 : Loc fun S' (s' : S' ⟶ _) => tRes O M N s' (tRes O M N s z) = 0 :=
    hM.loc_zero hj _ hs
  simp only [tRes_tRes] at h1
  exact fun {_} => h1

/-- ORG14LNb5gE-17307 (4:48:27) and ORG14LNb5gE-17371 (4:49:31) [prop] If, for every integer `n`,
the morphism `J ⊗ M_U → M_U` is a monomorphism for `U = Oⁿ` and for the ideal `J` generated by the
`n` projections, then the tensor product by `M` transforms every linear monomorphism of `O`-modules
into a monomorphism. -/
@[buffalo "ORG14LNb5gE-17307", buffalo "ORG14LNb5gE-17371"]
theorem tensorMono_of_universal [HasFiniteProducts E]
    (hM : ∀ n : ℕ, IdealMono M fun i : Fin n => Pi.π (fun _ : Fin n => O) i) {j : N ⟶ P} [Mono j]
    (hj : IsLinear O j) : TensorMono M hj :=
  ((isFlat_iff_universal O M).2 hM).tensorMono hj

end Buffalo.Topos.FlatObj
