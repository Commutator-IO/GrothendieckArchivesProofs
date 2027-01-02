/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Grothendieck.Attr

/-!
# The unfolding of a divisor with normal crossings: flags of branches

Folder 147 of the archives in Montpellier, pp. 105–117. On these pages the germs of
submultiplicities attached at a point `x` to a divisor with normal crossings are the intersections
of branches, so that they form an ordered set opposite to that of the parts of the set `I(x)` of
the branches. To an ordered set `J` with a codimension function the pages attach a multiplicity
`D_J`, whose points above `x` are the embeddings of `J` in this ordered set.

We prove the finite part of the pages. The multiplicities, their smoothness and the coverings are
not formalised: the statements hold point by point, that is for a finite set `K` in place of
`I(x)`.

* `Emb J c K` is the set `H(J)` of (154), p. 109; `Emb.card_lt` is the condition on the
  codimension; with the sign written in (151), p. 106, it cannot hold, `page106_fails`;
* `flagEquiv` (p. 108): for the maximal flag, `H(J)` is a torsor under the symmetric group;
* `pairEquiv` (p. 110, (160)): for a flag of two elements, `H(J)` is the set of the parts with
  `δ` elements; `card_pair`, and `card_branches` for the covering with `d` sheets of p. 107;
* `twistEquiv` (p. 109, (155)): the description of `D_J` by the maximal flags, point by point;
* `Unfolding` (pp. 114, 115): the categories which satisfy the condition c) of p. 115, in the
  category of sets; `Unfolding.codim_le` and `Unfolding.eq_id` are the conditions a) and b),
  consequences of c) as the page says; `Unfolding.codim_unique`: the codimension is determined;
  `Unfolding.existsUnique_comp` is the cartesian square (176) of p. 116;
* `arrows_not_determined` (p. 115): the condition c) does not imply that an arrow is determined by
  its source and its target, contrary to the last lines of p. 115.

## References

* A. Grothendieck, archives of Montpellier, folder 147, pp. 105–117.
-/

@[expose] public section

open Finset CategoryTheory

namespace Grothendieck.Folder147

universe u v w w'

/-! ### Embeddings of an ordered set in the parts of a finite set -/

section Emb

variable {J : Type u} [Preorder J] {c : J → ℕ} {K : Type v} {K' : Type w}

/-- P. 109, (154): the embeddings of the ordered set `J` in the ordered set opposite to that of
the parts of `K`, compatible with the codimensions: the codimension of a part is the number of its
elements. -/
@[montpellier "147, 106–107", montpellier "147, 109"]
def Emb (J : Type u) [Preorder J] (c : J → ℕ) (K : Type v) : Type (max u v) :=
  {φ : J → Finset K // (∀ x y, x ≤ y ↔ φ y ⊆ φ x) ∧ ∀ x, (φ x).card = c x}

namespace Emb

/-- The codimension decreases strictly: the smallest element of `J` has the greatest codimension,
as in the drawing of p. 108 and in the margin of p. 107. -/
@[montpellier "147, 107–108"]
theorem card_lt (φ : Emb J c K) {x y : J} (h : x < y) : c y < c x := by
  rw [← φ.property.2 x, ← φ.property.2 y]
  exact card_lt_card ⟨(φ.property.1 x y).1 h.le, fun h' => h.not_ge ((φ.property.1 y x).2 h')⟩

end Emb

/-- P. 106: the condition (151) is written there `c(x) < c(y)` for `x < y`. With the embeddings of
(150) in the opposite of the set of the parts, it holds for no `J` which has two comparable
different elements: the inequality has to be reversed, see `Emb.card_lt`. -/
@[montpellier "147, 106"]
theorem page106_fails {x y : J} (hxy : x < y) (φ : Emb J c K) :
    ¬∀ x y : J, x < y → c x < c y :=
  fun h => absurd (h x y hxy) (φ.card_lt hxy).not_gt

namespace Emb

/-- The transport of an embedding by a bijection. -/
def map (e : K ≃ K') (φ : Emb J c K) : Emb J c K' :=
  ⟨fun x => (φ.val x).map e.toEmbedding,
    fun x y => (φ.property.1 x y).trans map_subset_map.symm,
    fun x => (card_map _).trans (φ.property.2 x)⟩

theorem map_apply (e : K ≃ K') (φ : Emb J c K) (x : J) :
    (φ.map e).val x = (φ.val x).map e.toEmbedding := rfl

theorem map_refl (φ : Emb J c K) : φ.map (Equiv.refl K) = φ :=
  Subtype.ext (funext fun _ => by ext; simp [map_apply])

theorem map_map {K'' : Type w'} (e : K ≃ K') (e' : K' ≃ K'') (φ : Emb J c K) :
    (φ.map e).map e' = φ.map (e.trans e') :=
  Subtype.ext (funext fun _ => Finset.map_map _ _ _)

/-- P. 109: the symmetric group of `K` acts on the left on `H(J)`. -/
@[montpellier "147, 109"]
instance : MulAction (Equiv.Perm K) (Emb J c K) where
  smul e φ := φ.map e
  one_smul φ := φ.map_refl
  mul_smul e e' φ := (map_map e' e φ).symm

theorem smul_def (e : Equiv.Perm K) (φ : Emb J c K) : e • φ = φ.map e := rfl

/-- P. 109, (157): an embedding of ordered sets `J' → J`, compatible with the codimensions, gives a
map in the other direction. -/
@[montpellier "147, 109"]
def restrict {J' : Type*} [Preorder J'] (f : J' ↪o J) (φ : Emb J c K) : Emb J' (c ∘ f) K :=
  ⟨fun x => φ.val (f x), fun _ _ => f.le_iff_le.symm.trans (φ.property.1 _ _),
    fun x => φ.property.2 (f x)⟩

/-- Pp. 110, 111, (161): these maps commute with the symmetric group; in particular so does the
evaluation at an element of `J`. -/
@[montpellier "147, 110–111"]
theorem restrict_smul {J' : Type*} [Preorder J'] (f : J' ↪o J) (e : Equiv.Perm K)
    (φ : Emb J c K) : (e • φ).restrict f = e • φ.restrict f := rfl

end Emb

/-! ### The maximal flag (p. 108) -/

section Flag

variable {d : ℕ}

/-- The flag attached to a numbering of `K`: the element `i` is sent to the set of the elements of
number at least `i`, which has `d - i` elements. -/
def flag (e : Fin d ≃ K) : Emb (Fin (d + 1)) (fun i => d - i.val) K :=
  ⟨fun i => (univ.filter fun j : Fin d => i.val ≤ j.val).map e.toEmbedding, fun x y => by
    rw [map_subset_map]
    constructor
    · intro h j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact (Fin.le_def.1 h).trans hj
    · intro h
      by_contra hxy
      have h1 : y.val < x.val := not_le.1 hxy
      have h2 : y.val < d := by lia
      have h3 := h (mem_filter.2 ⟨mem_univ (⟨y.val, h2⟩ : Fin d), le_rfl⟩)
      exact absurd (mem_filter.1 h3).2 (by simpa using h1), fun x => by
    rw [card_map]
    have h1 : (univ.filter fun j : Fin d => x.val ≤ j.val).map Fin.valEmbedding =
        Ico x.val d := by
      ext j
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ ⟨hi, i.isLt⟩, fun h => ⟨⟨j, h.2⟩, h.1, rfl⟩⟩
    rw [← card_map Fin.valEmbedding, h1, Nat.card_Ico]⟩

theorem mem_flag {e : Fin d ≃ K} {i : Fin (d + 1)} {k : K} :
    k ∈ (flag e).val i ↔ i.val ≤ (e.symm k).val := by
  simp only [flag, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨j, hj, h⟩ => by rwa [← h, e.symm_apply_apply], fun h => ⟨_, h, by simp⟩⟩

theorem flag_map (e : Fin d ≃ K) (g : K ≃ K') : (flag e).map g = flag (e.trans g) :=
  Subtype.ext (funext fun i => by
    ext k
    rw [mem_flag, Emb.map_apply, mem_map_equiv, mem_flag]
    rfl)

theorem flag_injective : Function.Injective (flag : (Fin d ≃ K) → _) := by
  intro e e' h
  have h1 : ∀ k, (e.symm k).val = (e'.symm k).val := fun k => by
    have h2 : ∀ i : Fin (d + 1), i.val ≤ (e.symm k).val ↔ i.val ≤ (e'.symm k).val := fun i => by
      rw [← mem_flag, ← mem_flag, h]
    have h3 := (h2 ⟨_, (e.symm k).isLt.trans (Nat.lt_succ_self d)⟩).1 le_rfl
    have h4 := (h2 ⟨_, (e'.symm k).isLt.trans (Nat.lt_succ_self d)⟩).2 le_rfl
    exact le_antisymm h3 h4
  have h2 : e.symm = e'.symm := Equiv.ext fun k => Fin.ext (h1 k)
  exact (Equiv.symm_bijective.1 h2)

theorem flag_surjective [Fintype K] (hK : Fintype.card K = d) :
    Function.Surjective (flag : (Fin d ≃ K) → _) := by
  classical
  intro φ
  have h1 : ∀ j : Fin d, ∃ k, k ∈ φ.val j.castSucc ∧ k ∉ φ.val j.succ := fun j => by
    refine exists_mem_notMem_of_card_lt_card ?_
    rw [φ.property.2, φ.property.2]
    simp only [Fin.val_castSucc, Fin.val_succ]
    lia
  choose f hf hf' using h1
  have h2 : ∀ (i : Fin (d + 1)) (j : Fin d), f j ∈ φ.val i ↔ i.val ≤ j.val := fun i j => by
    constructor
    · intro h
      by_contra hij
      exact hf' j ((φ.property.1 j.succ i).1 (by
        rw [Fin.le_def, Fin.val_succ]; lia) h)
    · exact fun h => (φ.property.1 i j.castSucc).1 (by rwa [Fin.le_def, Fin.val_castSucc]) (hf j)
  have h3 : Function.Injective f := fun j j' h => by
    have h4 := (h2 j.castSucc j').1 (h ▸ hf j)
    have h5 := (h2 j'.castSucc j).1 (h ▸ hf j')
    exact Fin.ext (le_antisymm h4 h5)
  have h4 : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨h3, by rw [Fintype.card_fin, hK]⟩
  refine ⟨Equiv.ofBijective f h4, Subtype.ext (funext fun i => ?_)⟩
  ext k
  obtain ⟨j, rfl⟩ := h4.2 k
  rw [mem_flag, h2]
  have h5 : (Equiv.ofBijective f h4).symm (f j) = j := (Equiv.ofBijective f h4).symm_apply_apply j
  rw [h5]

/-- P. 108: for the maximal flag of codimension `d`, the embeddings are the numberings of the `d`
branches, so that `D_{I(d)}` is the principal covering of group `𝔖_d`. -/
@[montpellier "147, 108"]
noncomputable def flagEquiv [Fintype K] (hK : Fintype.card K = d) :
    (Fin d ≃ K) ≃ Emb (Fin (d + 1)) (fun i => d - i.val) K :=
  Equiv.ofBijective flag ⟨flag_injective, flag_surjective hK⟩

/-- P. 108: the symmetric group acts on the maximal flags in a simply transitive way. -/
@[montpellier "147, 108"]
theorem existsUnique_smul_flag [Fintype K] (hK : Fintype.card K = d)
    (φ ψ : Emb (Fin (d + 1)) (fun i => d - i.val) K) : ∃! g : Equiv.Perm K, g • φ = ψ := by
  obtain ⟨e, rfl⟩ := flag_surjective hK φ
  obtain ⟨e', rfl⟩ := flag_surjective hK ψ
  refine ⟨e.symm.trans e', ?_, fun g hg => ?_⟩
  · change (flag e).map _ = _
    rw [flag_map]
    congr 1
    ext; simp
  · have h : flag (e.trans g) = flag e' := (flag_map e g).symm.trans hg
    have h1 := flag_injective h
    rw [← h1]
    ext; simp

end Flag

/-! ### Flags of two elements (pp. 107, 110) -/

/-- P. 110, (160): for `δ < d`, the embeddings of the flag of type `(d, δ)` in the parts of a set
with `d` elements are the parts with `δ` elements. -/
@[montpellier "147, 110"]
def pairEquiv [Fintype K] {d δ : ℕ} (hK : Fintype.card K = d) (h : δ < d) :
    Emb (Fin 2) ![d, δ] K ≃ {s : Finset K // s.card = δ} where
  toFun φ := ⟨φ.val 1, φ.property.2 1⟩
  invFun s := ⟨![univ, s.val], fun x y => by
    have hs : ¬univ ⊆ s.val := fun h' => by
      have := card_le_card h'
      rw [card_univ, hK, s.property] at this
      lia
    fin_cases x <;> fin_cases y <;> simp [hs], Fin.forall_fin_two.2 ⟨hK, s.property⟩⟩
  left_inv φ := Subtype.ext (funext (Fin.forall_fin_two.2
    ⟨(eq_univ_of_card _ ((φ.property.2 0).trans hK.symm)).symm, rfl⟩))
  right_inv s := rfl

theorem card_pair [Fintype K] {d δ : ℕ} (hK : Fintype.card K = d) (h : δ < d) :
    Nat.card (Emb (Fin 2) ![d, δ] K) = d.choose δ := by
  rw [Nat.card_congr (pairEquiv hK h), Nat.card_eq_fintype_card, Fintype.card_finset_len, hK]

/-- P. 107: for `δ = 1` the covering has `d` sheets, the branches which contain the given germ. For
`d = 1` the flag has only one element and the statement is empty. -/
@[montpellier "147, 107"]
theorem card_branches [Fintype K] {d : ℕ} (hK : Fintype.card K = d) (h : 1 < d) :
    Nat.card (Emb (Fin 2) ![d, 1] K) = d := by
  rw [card_pair hK h, Nat.choose_one_right]

/-! ### The description of `D_J` by the maximal flags (p. 109) -/

/-- The action of `𝔖_d` on the pairs of a numbering of `K` and of an embedding of `J` in the parts
of `{1, …, d}`: two pairs are equivalent if they differ by a permutation of `{1, …, d}`. -/
def twistSetoid (J : Type u) [Preorder J] (c : J → ℕ) (K : Type v) (d : ℕ) :
    Setoid ((Fin d ≃ K) × Emb J c (Fin d)) where
  r p q := ∃ g : Equiv.Perm (Fin d), g.trans q.1 = p.1 ∧ q.2 = g • p.2
  iseqv :=
    { refl := fun _ => ⟨1, rfl, (one_smul _ _).symm⟩
      symm := fun ⟨g, h1, h2⟩ => ⟨g⁻¹, by rw [← h1]; ext; simp, by rw [h2, inv_smul_smul]⟩
      trans := fun ⟨g, h1, h2⟩ ⟨g', h3, h4⟩ =>
        ⟨g' * g, by rw [← h1, ← h3]; rfl, by rw [h4, h2, mul_smul]⟩ }

/-- P. 109, (155), above one point: if the set `K` of the branches has `d` elements, the
embeddings of `J` in the parts of `K` are the classes of pairs of a numbering of `K`, that is of a
maximal flag (`flagEquiv`), and of an element of `H(J)`, modulo `𝔖_d`. -/
@[montpellier "147, 109"]
noncomputable def twistEquiv (J : Type u) [Preorder J] (c : J → ℕ) [Fintype K] {d : ℕ}
    (hK : Fintype.card K = d) : Quotient (twistSetoid J c K d) ≃ Emb J c K := by
  refine Equiv.ofBijective (Quotient.lift (fun p => p.2.map p.1) ?_) ⟨?_, ?_⟩
  · rintro ⟨e, φ⟩ ⟨e', φ'⟩ ⟨g, h1, h2⟩
    obtain rfl : g.trans e' = e := h1
    obtain rfl : φ' = φ.map g := h2
    exact (φ.map_map g e').symm
  · rintro ⟨e, φ⟩ ⟨e', φ'⟩ h
    refine Quotient.sound ⟨e.trans e'.symm, by ext; simp, ?_⟩
    have h1 : φ.map e = φ'.map e' := h
    have h2 := congrArg (Emb.map e'.symm) h1
    rw [Emb.map_map, Emb.map_map, Equiv.self_trans_symm, Emb.map_refl] at h2
    exact h2.symm
  · intro φ
    have e : Fin d ≃ K := (Fintype.equivFinOfCardEq hK).symm
    exact ⟨Quotient.mk _ (e, φ.map e.symm), by
      change (φ.map e.symm).map e = φ
      rw [Emb.map_map, Equiv.symm_trans_self, Emb.map_refl]⟩

end Emb

/-! ### The categories of pp. 113–117 -/

/-- P. 115, condition c), for categories in the category of sets: for every object `x` of
codimension `d`, the arrows of source `x`, ordered by the relation « `v` factors through `u` » and
with the codimension of their targets, are isomorphic to the parts of a set with `d` elements, with
the relation opposite to the inclusion. The pages have categories in the category of analytic
spaces, and the condition is there local on the space of the objects. -/
@[montpellier "147, 114–115"]
structure Unfolding (C : Type u) [Category.{v} C] (codim : C → ℕ) : Prop where
  /-- The arrows of source `x` are the parts of a set with `codim x` elements. -/
  exists_equiv : ∀ x : C, ∃ e : (Σ y : C, x ⟶ y) ≃ Finset (Fin (codim x)),
    (∀ u w, (∃ f : u.1 ⟶ w.1, u.2 ≫ f = w.2) ↔ e w ⊆ e u) ∧ ∀ u, (e u).card = codim u.1

namespace Unfolding

variable {C : Type u} [Category.{v} C] {codim : C → ℕ}

/-- P. 114, a), which follows from c) (p. 117): the codimension of the target is at most that of the
source. -/
@[montpellier "147, 114", montpellier "147, 117"]
theorem codim_le (h : Unfolding C codim) {x y : C} (u : x ⟶ y) : codim y ≤ codim x := by
  obtain ⟨e, -, h2⟩ := h.exists_equiv x
  rw [← h2 ⟨y, u⟩]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

/-- P. 114, b), which follows from c), as the margin of p. 114 and p. 117 say: an arrow whose
source and target have the same codimension is an identity. -/
@[montpellier "147, 114", montpellier "147, 117"]
theorem eq_id (h : Unfolding C codim) {x y : C} (u : x ⟶ y) (hxy : codim y = codim x) :
    (⟨y, u⟩ : Σ y : C, x ⟶ y) = ⟨x, 𝟙 x⟩ := by
  obtain ⟨e, -, h2⟩ := h.exists_equiv x
  have h3 : ∀ w : Σ y : C, x ⟶ y, codim w.1 = codim x → e w = univ := fun w hw =>
    eq_univ_of_card _ ((h2 w).trans (hw.trans (Fintype.card_fin _).symm))
  exact e.injective ((h3 _ hxy).trans (h3 ⟨x, 𝟙 x⟩ rfl).symm)

/-- P. 114, margin, and p. 117: it is not necessary to give the codimension, it is determined by
the category. -/
@[montpellier "147, 114", montpellier "147, 117"]
theorem codim_unique {codim' : C → ℕ} (h : Unfolding C codim) (h' : Unfolding C codim') :
    codim = codim' := by
  funext x
  obtain ⟨e, -⟩ := h.exists_equiv x
  obtain ⟨e', -⟩ := h'.exists_equiv x
  have h1 := Fintype.card_congr (e.symm.trans e')
  rw [Fintype.card_finset, Fintype.card_finset, Fintype.card_fin, Fintype.card_fin] at h1
  exact Nat.pow_right_injective le_rfl h1

/-- P. 116, (176), the cartesian square: for an arrow `u : x ⟶ y`, the arrows of source `x` which
factor through `u` correspond bijectively to the arrows of source `y`. That a factorisation exists
is the definition; that it is unique follows from c), by counting. -/
@[montpellier "147, 116"]
theorem existsUnique_comp (h : Unfolding C codim) {x y z : C} (u : x ⟶ y) (w : x ⟶ z)
    (hw : ∃ f : y ⟶ z, u ≫ f = w) : ∃! f : y ⟶ z, u ≫ f = w := by
  classical
  obtain ⟨f, hf⟩ := hw
  obtain ⟨e, h1, h2⟩ := h.exists_equiv x
  obtain ⟨e', -⟩ := h.exists_equiv y
  -- the composition with `u`, seen as a map between two finite sets with `2 ^ codim y` elements
  let F : (Σ z : C, y ⟶ z) → {s : Finset (Fin (codim x)) // s ⊆ e ⟨y, u⟩} :=
    fun g => ⟨e ⟨g.1, u ≫ g.2⟩, (h1 ⟨y, u⟩ ⟨g.1, u ≫ g.2⟩).1 ⟨g.2, rfl⟩⟩
  have hF : Function.Surjective F := by
    rintro ⟨s, hs⟩
    obtain ⟨⟨t, w'⟩, rfl⟩ := e.surjective s
    obtain ⟨g, hg⟩ := (h1 ⟨y, u⟩ ⟨t, w'⟩).2 hs
    have hg' : u ≫ g = w' := hg
    exact ⟨⟨t, g⟩, Subtype.ext (congrArg (fun w => e ⟨t, w⟩) hg')⟩
  have _ : Fintype (Σ z : C, y ⟶ z) := Fintype.ofEquiv _ e'.symm
  have hc : Fintype.card (Σ z : C, y ⟶ z) =
      Fintype.card {s : Finset (Fin (codim x)) // s ⊆ e ⟨y, u⟩} := by
    rw [Fintype.card_congr e', Fintype.card_finset, Fintype.card_fin, Fintype.card_subtype]
    have h3 : (univ.filter fun s => s ⊆ e ⟨y, u⟩) = (e ⟨y, u⟩).powerset := by ext; simp
    rw [h3, card_powerset, h2]
  have hi := ((Fintype.bijective_iff_surjective_and_card F).2 ⟨hF, hc⟩).1
  refine ⟨f, hf, fun f' hf' => ?_⟩
  have h3 : F ⟨z, f'⟩ = F ⟨z, f⟩ :=
    Subtype.ext (congrArg (fun w => e ⟨z, w⟩) (hf'.trans hf.symm))
  exact eq_of_heq (Sigma.mk.inj (hi h3)).2

/-- So every arrow of such a category is an epimorphism. Ours. -/
theorem epi (h : Unfolding C codim) {x y : C} (u : x ⟶ y) : Epi u :=
  ⟨fun _ g hfg => (h.existsUnique_comp u (u ≫ g) ⟨g, rfl⟩).unique hfg rfl⟩

end Unfolding

/-- The category whose objects are the natural numbers and whose arrows `d ⟶ d'` are the increasing
injections of `{1, …, d'}` in `{1, …, d}`. Ours, for `arrows_not_determined`. -/
structure Strands where
  /-- The codimension of the object. -/
  codim : ℕ

instance : Category Strands where
  Hom x y := Fin y.codim ↪o Fin x.codim
  id x := RelEmbedding.refl _
  comp {_ y z} f g := (g : Fin z.codim ↪o Fin y.codim).trans f

/-- The increasing injection which underlies an arrow of `Strands`. -/
def Strands.fn {x y : Strands} (f : x ⟶ y) : Fin y.codim ↪o Fin x.codim := f

theorem Strands.unfolding : Unfolding Strands Strands.codim where
  exists_equiv x := by
    let F : (Σ y : Strands, x ⟶ y) → Finset (Fin x.codim) :=
      fun u => univ.map (Strands.fn u.2).toEmbedding
    have hc : ∀ u, (F u).card = u.1.codim := fun u => (card_map _).trans (Fintype.card_fin _)
    have hm : ∀ u k, k ∈ F u ↔ ∃ j, (Strands.fn u.2) j = k :=
      fun u k => by simp only [F, mem_map, mem_univ, true_and]; rfl
    have hF : Function.Bijective F := by
      constructor
      · rintro ⟨⟨a⟩, u⟩ ⟨⟨b⟩, w⟩ h
        obtain rfl : a = b := (hc ⟨⟨a⟩, u⟩).symm.trans ((congrArg card h).trans (hc ⟨⟨b⟩, w⟩))
        have h1 : ∀ j, (Strands.fn w) j ∈ F ⟨⟨a⟩, u⟩ :=
          fun j => h ▸ (hm ⟨⟨a⟩, w⟩ _).2 ⟨j, rfl⟩
        have h2 : (Strands.fn w) = Strands.fn u :=
          (orderEmbOfFin_unique' (hc ⟨⟨a⟩, u⟩) h1).trans
            (orderEmbOfFin_unique' (hc ⟨⟨a⟩, u⟩) fun j => (hm ⟨⟨a⟩, u⟩ _).2 ⟨j, rfl⟩).symm
        have h3 : w = u := h2
        rw [h3]
      · exact fun s => ⟨⟨⟨s.card⟩, (s.orderEmbOfFin rfl : Fin s.card ↪o Fin x.codim)⟩,
          map_orderEmbOfFin_univ s rfl⟩
    refine ⟨Equiv.ofBijective F hF, fun u w => ⟨?_, fun h => ?_⟩, hc⟩
    · rintro ⟨f, hf⟩ k hk
      obtain ⟨j, rfl⟩ := (hm w k).1 hk
      exact (hm u _).2 ⟨(Strands.fn f) j,
        DFunLike.congr_fun (F := Fin w.1.codim ↪o Fin x.codim) hf j⟩
    · have h1 : ∀ j, ∃ i, (Strands.fn u.2) i =
          (Strands.fn w.2) j := fun j =>
        (hm u _).1 (h ((hm w _).2 ⟨j, rfl⟩))
      choose f hf using h1
      refine ⟨(OrderEmbedding.ofStrictMono f fun i j hij => ?_ : Fin w.1.codim ↪o Fin u.1.codim),
        DFunLike.ext (F := Fin w.1.codim ↪o Fin x.codim) _ _ hf⟩
      refine (Strands.fn u.2).lt_iff_lt.1 ?_
      rw [hf, hf]
      exact (Strands.fn w.2).lt_iff_lt.2 hij

/-- P. 115, last lines: the page says that the arrows are determined by their source and their
target, as a consequence of c). For categories in the category of sets, that is for discrete
spaces, this is not so: in the category `Strands` there are two arrows from the object of
codimension 2 to that of codimension 1. It holds for a divisor in a space `X`, where the target
remembers a germ of subspace of `X`: this is the transversality asked later, on p. 120. -/
@[montpellier "147, 115"]
theorem arrows_not_determined : ∃ (C : Type) (_ : Category.{0} C) (codim : C → ℕ),
    Unfolding C codim ∧ ∃ (x y : C) (u w : x ⟶ y), u ≠ w := by
  refine ⟨Strands, inferInstance, Strands.codim, Strands.unfolding, ⟨2⟩, ⟨1⟩,
    (Fin.castSuccOrderEmb : Fin 1 ↪o Fin 2), (Fin.succOrderEmb 1 : Fin 1 ↪o Fin 2), fun h => ?_⟩
  have := DFunLike.congr_fun (F := Fin 1 ↪o Fin 2) h 0
  exact absurd this (by decide)

end Grothendieck.Folder147
