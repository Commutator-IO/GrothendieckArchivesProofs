/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder81
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
import Grothendieck.Attr

/-!
# Folder 81: ordered quartets are the half-tree systems of finite trees

The modernised reading `transcripts/81/81.modern.tex` (§ V) remarks that the *quartettes
ordonnés* of page 38 (`IsQuartette`, in `Folder81.lean`: a fixed-point-free involution `σ` and a
strict order such that `x, y` are comparable iff `σ x, y` are not, and `σ` reverses the order)
are, in today's vocabulary, the finite pocsets in which any two walls are nested, and that these
are exactly the systems of half-trees of a finite tree (Dunwoody, Roller). The identification is
the edition's: the pages do not state it, and everything below is the edition's complement,
except `edgeDecomp_nonParallel`, a special case of pages 27–28.

**Conventions.** A tree is a `SimpleGraph` with `IsTree`. The half-tree of a dart `d = (u, v)`
(`halfTree d`) is the set of vertices that `v` still reaches once the edge `uv` is removed. The
quartet of a tree has the darts as elements, reversal `Dart.symm` as `σ`, and `d < f` iff
`halfTree d ⊂ halfTree f`. Conversely, the tree of a quartet (`ultraGraph`) has as vertices the
subsets choosing one element in each pair `{x, σ x}` and closed upwards (`IsUltra`), two of them
being adjacent when one is obtained from the other by turning a single pair (`turn`); this is
Roller's construction, which for nested walls is Dunwoody's tree.

## What Grothendieck states (pages 27–28)

From a tree `Γ` and families `(U_s)`, `(E_a)`, page 27 cuts `Γ` at each edge `a₀` into a binary
decomposition of `X = ∐ U_s ∐ ∐ E_a`, and page 28 says that two distinct edges give non-parallel
decompositions, under the conditions (∗) and (∗∗). With `U_s = {s}` and `E_a = ∅` the conditions
hold, `X` is the vertex set and the hemispheres are the two half-trees: `edgeDecomp_nonParallel`.

## Main results

* `IsNested.isQuartette`: a nested system of parts of a set, closed under complement, is an
  ordered quartet for strict inclusion.
* `isQuartette_halfTree` (tree ⇒ quartet): the darts of any tree, finite or not, with reversal
  and strict inclusion of half-trees, form an ordered quartet (`isNested_halfTree`: any two
  half-trees are nested, and a half-tree determines its dart).
* `edgeDecomp_nonParallel` (pages 27–28, the case `U_s = {s}`, `E_a = ∅`).
* `exists_tree` (quartet ⇒ tree): every finite ordered quartet `(C, σ, <)` is the half-tree
  system of a finite tree: there are a finite tree `G` and a bijection `φ : C ≃ G.Dart` with
  `φ (σ x) = (φ x).symm` and `x < y ↔ halfTree (φ x) ⊂ halfTree (φ y)`. The tree is
  `ultraGraph h` (`ultraGraph_isTree`), and `φ x` goes from the vertex turned across `x` to the
  vertex `prin x = {y | x ≤ y ∨ σ y < x}` at the head of `x` (`dartEquiv`, `dartEquiv_spec`).
* Uniqueness up to isomorphism: `nonempty_iso_ultraGraph` (a finite tree realising a quartet is
  isomorphic to `ultraGraph`), `nonempty_iso_self` (a finite tree is recovered from the quartet
  of its half-trees), `nonempty_iso_of_realizations` (two finite trees realising the same quartet
  are isomorphic).
* Chords « en file » (reading, remark after page 39): when the tree of pieces is a chain,
  `pathGraph (n + 1)`, the half-trees are the initial and final segments
  (`halfTree_path_up`, `halfTree_path_down`), and `C_{≥ x}` and `C_{≤ x}` are chains for every
  `x` (`path_upper_comp`, `path_lower_comp`): the proposition of page 39, false in general
  (`tripod_not_chain` in `Folder81.lean`), holds in this case.

## Not formalised

* Infinite quartets: the converse `exists_tree` is proved for finite `C` only (Roller's
  infinite case needs a finiteness condition on intervals and a choice of vertices).
* The converse announced by « Inversement » in the reading: that every ordered quartet comes from
  a strictly non-parallel family of decompositions (the topological realisation of page 28)
  through the relation (26) of `Folder81.lean`; here the bridge is only the vertex-set special
  case `edgeDecomp_nonParallel`.
* The converse of the « en file » case (if every `C_{≥ x}` is a chain, the tree is a path), and
  any functoriality of the correspondence beyond isomorphism classes.

## References

* A. Grothendieck, Folder 81, pages 27–29 and 38–39 (modernised reading
  `transcripts/81/81.modern.tex`, § IV and § V)
* M. J. Dunwoody, « Accessibility and groups of cohomological dimension one », Proc. London
  Math. Soc. (3) 38 (1979), 193–215
* M. A. Roller, « Poc sets, median algebras and group actions », preprint, University of
  Southampton (1998)
-/

@[expose] public section

universe u

namespace Grothendieck.Folder81

/-! ## Nested systems of half-spaces -/

section Nested

variable {X D : Type*}

/-- A *nested system* of parts of `X`, indexed by `D`: an involution `σ` exchanging a part and
its complement, non-empty parts, an injective indexing, and any two parts nested (one of the
four inclusions between `H d`, `H e` and their complements holds). -/
structure IsNested (σ : D → D) (H : D → Set X) : Prop where
  invol : ∀ d, σ (σ d) = d
  compl : ∀ d, H (σ d) = (H d)ᶜ
  nonempty : ∀ d, (H d).Nonempty
  inj : Function.Injective H
  nested : ∀ d e, H d ⊆ H e ∨ H e ⊆ H d ∨ H d ⊆ H (σ e) ∨ H (σ e) ⊆ H d

variable {σ : D → D} {H : D → Set X}

theorem IsNested.compl_nonempty (h : IsNested σ H) (d : D) : (H d)ᶜ.Nonempty :=
  h.compl d ▸ h.nonempty (σ d)

theorem IsNested.comp_iff_subset (h : IsNested σ H) (d e : D) :
    Comp (fun a b => H a ⊂ H b) d e ↔ H d ⊆ H e ∨ H e ⊆ H d := by
  constructor
  · rintro (rfl | h1 | h1)
    · exact Or.inl subset_rfl
    · exact Or.inl h1.subset
    · exact Or.inr h1.subset
  · intro h1
    by_cases hde : d = e
    · exact Or.inl hde
    · have hne : H d ≠ H e := fun h2 => hde (h.inj h2)
      rcases h1 with h1 | h1
      · exact Or.inr (Or.inl (Set.ssubset_iff_subset_ne.2 ⟨h1, hne⟩))
      · exact Or.inr (Or.inr (Set.ssubset_iff_subset_ne.2 ⟨h1, Ne.symm hne⟩))

/-- A nested system, ordered by strict inclusion, is an ordered quartet (page 38). -/
theorem IsNested.isQuartette (h : IsNested σ H) : IsQuartette σ (fun a b => H a ⊂ H b) where
  invol := h.invol
  ne_self d hd := by
    obtain ⟨x, hx⟩ := h.nonempty d
    have h1 := h.compl d
    rw [hd] at h1
    have hx' : x ∈ (H d)ᶜ := h1 ▸ hx
    exact hx' hx
  irrefl d := ssubset_irrefl (H d)
  trans _ _ _ h1 h2 := h1.trans h2
  comp_iff d e := by
    rw [h.comp_iff_subset, h.comp_iff_subset, h.compl d]
    obtain ⟨a, ha⟩ := h.nonempty d
    obtain ⟨b, hb⟩ := h.compl_nonempty d
    obtain ⟨c, hc⟩ := h.nonempty e
    obtain ⟨f, hf⟩ := h.compl_nonempty e
    constructor
    · rintro (h1 | h1) (h2 | h2)
      · by_cases hfd : f ∈ H d
        exacts [hf (h1 hfd), hf (h2 hfd)]
      · exact h2 (h1 ha) ha
      · exact hb (h1 (h2 hb))
      · exact h2 hc (h1 hc)
    · intro h1
      rcases h.nested d e with h2 | h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2
      · rw [h.compl e] at h2
        exact absurd (Or.inr fun x hx hxd => h2 hxd hx) h1
      · rw [h.compl e] at h2
        exact absurd (Or.inl fun x hx => by by_contra hxe; exact hx (h2 hxe)) h1
  rev a b hab := by
    rw [h.compl, h.compl]
    exact compl_lt_compl_iff_lt.2 hab

end Nested

/-! ## The half-trees of a tree -/

section Tree

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The half-tree of the dart `d = (u, v)`: the vertices that `v` still reaches once the edge
`uv` is removed. -/
def halfTree (d : G.Dart) : Set V := {w | (G.deleteEdges {d.edge}).Reachable d.snd w}

theorem snd_mem_halfTree (d : G.Dart) : d.snd ∈ halfTree d := Reachable.refl _

theorem mem_halfTree_symm {d : G.Dart} {w : V} :
    w ∈ halfTree d.symm ↔ (G.deleteEdges {d.edge}).Reachable d.fst w := by
  change (G.deleteEdges {d.symm.edge}).Reachable d.fst w ↔ _
  rw [Dart.edge_symm]

/-- The two ends of an edge other than that of `d` are on the same side of `d`. -/
theorem mem_halfTree_iff_of_adj (d : G.Dart) {a b : V} (hab : G.Adj a b)
    (he : s(a, b) ≠ d.edge) : a ∈ halfTree d ↔ b ∈ halfTree d := by
  have hr : (G.deleteEdges {d.edge}).Reachable a b :=
    (deleteEdges_adj.2 ⟨hab, by simpa using he⟩).reachable
  exact ⟨fun h => Reachable.trans h hr, fun h => Reachable.trans h hr.symm⟩

theorem reach_or {u v w z : V} (p : G.Walk w z)
    (h : (G.deleteEdges {s(u, v)}).Reachable z u ∨ (G.deleteEdges {s(u, v)}).Reachable z v) :
    (G.deleteEdges {s(u, v)}).Reachable w u ∨ (G.deleteEdges {s(u, v)}).Reachable w v := by
  induction p with
  | nil => exact h
  | @cons a b c hadj p ih =>
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl (Reachable.refl _)
      · exact Or.inr (Reachable.refl _)
    · have hr : (G.deleteEdges {s(u, v)}).Reachable a b :=
        (deleteEdges_adj.2 ⟨hadj, by simpa using he⟩).reachable
      exact (ih h).imp hr.trans hr.trans

theorem halfTree_cover (hG : G.Connected) (d : G.Dart) (w : V) :
    w ∈ halfTree d ∨ w ∈ halfTree d.symm := by
  obtain ⟨p⟩ := hG.preconnected w d.fst
  rcases reach_or (u := d.fst) (v := d.snd) p (Or.inl (Reachable.refl _)) with h | h
  · exact Or.inr (mem_halfTree_symm.2 h.symm)
  · exact Or.inl h.symm

theorem fst_notMem_halfTree (hG : G.IsAcyclic) (d : G.Dart) : d.fst ∉ halfTree d := fun h =>
  isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hG d.adj) (Reachable.symm h)

theorem halfTree_symm (hG : G.IsTree) (d : G.Dart) : halfTree d.symm = (halfTree d)ᶜ := by
  ext w
  constructor
  · intro h1 h2
    exact fst_notMem_halfTree hG.isAcyclic d (Reachable.trans h2 (mem_halfTree_symm.1 h1).symm)
  · intro h
    exact (halfTree_cover hG.connected d w).resolve_left h

theorem lift_reach {d f : G.Dart} (h1 : f.fst ∉ halfTree d) (h2 : f.snd ∉ halfTree d)
    {a w : V} (p : (G.deleteEdges {d.edge}).Walk a w) (ha : a ∈ halfTree d) :
    (G.deleteEdges {f.edge}).Reachable a w := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hadj p ih =>
    have hadj' := deleteEdges_adj.1 hadj
    have hb : b ∈ halfTree d := Reachable.trans ha hadj.reachable
    have hne : s(a, b) ≠ f.edge := by
      intro he
      rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact h1 ha
      · exact h2 ha
    exact (deleteEdges_adj.2 ⟨hadj'.1, by simpa using hne⟩).reachable.trans (ih hb)

theorem halfTree_subset {d f : G.Dart} (h1 : f.fst ∉ halfTree d) (h2 : f.snd ∉ halfTree d)
    (h3 : d.snd ∈ halfTree f) : halfTree d ⊆ halfTree f := by
  intro w hw
  obtain ⟨p⟩ : (G.deleteEdges {d.edge}).Reachable d.snd w := hw
  exact Reachable.trans h3 (lift_reach h1 h2 p (snd_mem_halfTree d))

theorem halfTree_nested (hG : G.IsTree) (d f : G.Dart) :
    halfTree d ⊆ halfTree f ∨ halfTree f ⊆ halfTree d ∨ halfTree d ⊆ halfTree f.symm ∨
      halfTree f.symm ⊆ halfTree d := by
  by_cases hef : f.edge = d.edge
  · rcases (dart_edge_eq_iff f d).1 hef with rfl | rfl
    · exact Or.inl subset_rfl
    · right; right; right
      rw [Dart.symm_symm]
  · have hsame := mem_halfTree_iff_of_adj d f.adj hef
    by_cases hin : f.fst ∈ halfTree d
    · have h1 : f.fst ∉ halfTree d.symm := by rw [halfTree_symm hG]; exact not_not.2 hin
      have h2 : f.snd ∉ halfTree d.symm := by
        rw [halfTree_symm hG]; exact not_not.2 (hsame.1 hin)
      rcases halfTree_cover hG.connected f d.symm.snd with h3 | h3
      · have h4 := halfTree_subset h1 h2 h3
        rw [halfTree_symm hG] at h4
        right; right; right
        rw [halfTree_symm hG]
        exact Set.compl_subset_comm.1 h4
      · have h4 := halfTree_subset (f := f.symm) h2 h1 h3
        rw [halfTree_symm hG, halfTree_symm hG] at h4
        exact Or.inr (Or.inl (Set.compl_subset_compl.1 h4))
    · have hin' : f.snd ∉ halfTree d := fun h => hin (hsame.2 h)
      rcases halfTree_cover hG.connected f d.snd with h3 | h3
      · exact Or.inl (halfTree_subset hin hin' h3)
      · exact Or.inr (Or.inr (Or.inl (halfTree_subset (f := f.symm) hin' hin h3)))

theorem halfTree_injective (hG : G.IsTree) : Function.Injective (halfTree (G := G)) := by
  intro d f hdf
  by_cases hef : d.edge = f.edge
  · rcases (dart_edge_eq_iff d f).1 hef with h | rfl
    · exact h
    · exfalso
      rw [halfTree_symm hG] at hdf
      exact (Set.ext_iff.1 hdf f.snd).2 (snd_mem_halfTree f) (snd_mem_halfTree f)
  · exfalso
    have hs := mem_halfTree_iff_of_adj f d.adj hef
    have h1 : d.snd ∈ halfTree f := hdf ▸ snd_mem_halfTree d
    have h2 : d.fst ∈ halfTree f := hs.2 h1
    rw [← hdf] at h2
    exact fst_notMem_halfTree hG.isAcyclic d h2

/-- The half-trees of a tree form a nested system, for the reversal of darts. -/
theorem isNested_halfTree (hG : G.IsTree) : IsNested Dart.symm (halfTree (G := G)) where
  invol := Dart.symm_symm
  compl := halfTree_symm hG
  nonempty d := ⟨d.snd, snd_mem_halfTree d⟩
  inj := halfTree_injective hG
  nested := halfTree_nested hG

/-- The darts of a tree, with their reversal and the strict inclusion of half-trees, form an
ordered quartet. -/
theorem isQuartette_halfTree (hG : G.IsTree) :
    IsQuartette Dart.symm (fun d f : G.Dart => halfTree d ⊂ halfTree f) :=
  (isNested_halfTree hG).isQuartette

/-- The binary decomposition of the vertex set cut by the edge of `d` (page 27, with
`U_s = {s}` and `E_a = ∅`). -/
def edgeDecomp (hG : G.IsTree) (d : G.Dart) : Decomp V where
  hem
    | true => halfTree d
    | false => halfTree d.symm
  cover := by
    change halfTree d ∪ halfTree d.symm = Set.univ
    rw [halfTree_symm hG, Set.union_compl_self]
  nonempty
    | true => ⟨d.snd, snd_mem_halfTree d⟩
    | false => ⟨d.fst, snd_mem_halfTree d.symm⟩
  ne h := by
    change halfTree d = halfTree d.symm at h
    have h1 := snd_mem_halfTree d
    rw [h, halfTree_symm hG] at h1
    exact h1 (snd_mem_halfTree d)

theorem inter_eq_empty_of_subset_compl {A B : Set V} (h : A ⊆ Bᶜ) : A ∩ B = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx => h hx.1 hx.2

/-- Page 28: the decompositions cut by two distinct edges of a tree are non parallel. -/
@[montpellier "81, 27–28"]
theorem edgeDecomp_nonParallel (hG : G.IsTree) {d f : G.Dart} (hdf : d.edge ≠ f.edge) :
    NonParallel (edgeDecomp hG d) (edgeDecomp hG f) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · change halfTree d = halfTree f at h1
      exact hdf (congrArg Dart.edge (halfTree_injective hG h1))
    · change halfTree d = halfTree f.symm at h1
      exact hdf (by rw [halfTree_injective hG h1, Dart.edge_symm])
  · have hd := halfTree_symm hG d
    have hf := halfTree_symm hG f
    rcases halfTree_nested hG d f with h | h | h | h
    · refine ⟨true, false, inter_eq_empty_of_subset_compl ?_⟩
      change halfTree d ⊆ (halfTree f.symm)ᶜ
      rw [hf, compl_compl]; exact h
    · refine ⟨false, true, inter_eq_empty_of_subset_compl ?_⟩
      change halfTree d.symm ⊆ (halfTree f)ᶜ
      rw [hd]; exact Set.compl_subset_compl.2 h
    · refine ⟨true, true, inter_eq_empty_of_subset_compl ?_⟩
      change halfTree d ⊆ (halfTree f)ᶜ
      rw [← hf]; exact h
    · refine ⟨false, false, inter_eq_empty_of_subset_compl ?_⟩
      change halfTree d.symm ⊆ (halfTree f.symm)ᶜ
      rw [hd, hf, compl_compl]; exact Set.compl_subset_comm.1 (hf ▸ h)

end Tree

/-! ## From an ordered quartet to a tree -/

section Ultra

open SimpleGraph

variable {C : Type*} {σ : C → C} {lt : C → C → Prop}

theorem IsQuartette.not_lt_sigma (h : IsQuartette σ lt) (x : C) : ¬ lt (σ x) x := fun hx =>
  (h.comp_iff x x).1 (Or.inl rfl) (Or.inr (Or.inl hx))

theorem IsQuartette.not_lt_sigma' (h : IsQuartette σ lt) (x : C) : ¬ lt x (σ x) := fun hx =>
  (h.comp_iff x x).1 (Or.inl rfl) (Or.inr (Or.inr hx))

theorem IsQuartette.asymm (h : IsQuartette σ lt) {x y : C} (hxy : lt x y) : ¬ lt y x :=
  fun hyx => h.irrefl x (h.trans _ _ _ hxy hyx)

theorem IsQuartette.not_comp_sigma (h : IsQuartette σ lt) {x y : C} (h1 : Comp lt x y) :
    ¬ Comp lt (σ x) y :=
  (h.comp_iff x y).1 h1

theorem IsQuartette.sigma_inj (h : IsQuartette σ lt) {x y : C} (e : σ x = σ y) : x = y := by
  rw [← h.invol x, e, h.invol]

/-- A *vertex* of a quartet: one element chosen in each pair `{x, σ x}`, the choice being
closed upwards. -/
structure IsUltra (σ : C → C) (lt : C → C → Prop) (U : Set C) : Prop where
  mem_iff : ∀ x, x ∈ U ↔ σ x ∉ U
  up : ∀ x y, x ∈ U → lt x y → y ∈ U

theorem IsUltra.sigma_notMem {U : Set C} (hU : IsUltra σ lt U) {x : C} (hx : x ∈ U) :
    σ x ∉ U :=
  (hU.mem_iff x).1 hx

theorem IsUltra.sigma_mem {U : Set C} (hU : IsUltra σ lt U) {x : C} (hx : x ∉ U) : σ x ∈ U := by
  by_contra h1
  exact hx ((hU.mem_iff x).2 h1)

theorem IsUltra.eq_of_subset {U W : Set C} (hU : IsUltra σ lt U) (hW : IsUltra σ lt W)
    (hUW : U ⊆ W) : U = W := by
  refine hUW.antisymm fun y hy => ?_
  by_contra hyU
  exact (hW.mem_iff y).1 hy (hUW (hU.sigma_mem hyU))

/-- Turning `U` across the wall of `x`: `x` is replaced by `σ x`. -/
def turn (σ : C → C) (U : Set C) (x : C) : Set C := insert (σ x) (U \ {x})

theorem mem_turn {U : Set C} {x y : C} : y ∈ turn σ U x ↔ y = σ x ∨ (y ∈ U ∧ y ≠ x) := Iff.rfl

/-- The vertex at the head of `x`: in the tree, the end of the dart `x`. -/
def prin (σ : C → C) (lt : C → C → Prop) (x : C) : Set C := {y | Le lt x y ∨ lt (σ y) x}

theorem mem_prin {x y : C} : y ∈ prin σ lt x ↔ Le lt x y ∨ lt (σ y) x := Iff.rfl

theorem self_mem_prin (x : C) : x ∈ prin σ lt x := Or.inl (Or.inl rfl)

/-- Turning across a wall `x ∈ U` gives a vertex when `x` is minimal in `U`. -/
theorem isUltra_turn (h : IsQuartette σ lt) {U : Set C} (hU : IsUltra σ lt U) {x : C}
    (hx : x ∈ U) (hmin : ∀ y ∈ U, ¬ lt y x) : IsUltra σ lt (turn σ U x) where
  mem_iff y := by
    rw [mem_turn, mem_turn]
    by_cases h1 : y = σ x
    · subst h1
      rw [h.invol]
      refine iff_of_true (Or.inl rfl) ?_
      rintro (h2 | ⟨-, h2⟩)
      exacts [h.ne_self x h2.symm, h2 rfl]
    · by_cases h2 : y = x
      · refine iff_of_false ?_ (not_not.2 (Or.inl (by rw [h2])))
        rintro (h3 | ⟨-, h3⟩)
        exacts [h1 h3, h3 h2]
      · have h3 : σ y ≠ σ x := fun e => h2 (h.sigma_inj e)
        have h4 : σ y ≠ x := fun e => h1 (by rw [← e, h.invol])
        simp only [h1, h2, h3, h4, false_or, ne_eq, not_false_eq_true, and_true]
        exact hU.mem_iff y
  up y z hy hyz := by
    rw [mem_turn] at hy ⊢
    rcases hy with rfl | ⟨hyU, -⟩
    · refine Or.inr ⟨?_, ?_⟩
      · by_contra hz
        have h1 := h.rev _ _ hyz
        rw [h.invol] at h1
        exact hmin _ (hU.sigma_mem hz) h1
      · rintro rfl
        exact h.not_lt_sigma _ hyz
    · refine Or.inr ⟨hU.up _ _ hyU hyz, ?_⟩
      rintro rfl
      exact hmin y hyU hyz

theorem not_lt_of_isUltra_turn (h : IsQuartette σ lt) {U : Set C} {x : C}
    (hT : IsUltra σ lt (turn σ U x)) : ∀ y ∈ U, ¬ lt y x := by
  intro y hy hyx
  have h1 : y ∈ turn σ U x := mem_turn.2 (Or.inr ⟨hy, fun e => h.irrefl x (e ▸ hyx)⟩)
  rcases mem_turn.1 (hT.up y x h1 hyx) with e | ⟨-, e⟩
  · exact h.ne_self x e.symm
  · exact e rfl

theorem turn_turn (h : IsQuartette σ lt) {U : Set C} (hU : IsUltra σ lt U) {x : C}
    (hx : x ∈ U) : turn σ (turn σ U x) (σ x) = U := by
  ext y
  rw [mem_turn, mem_turn, h.invol]
  constructor
  · rintro (rfl | ⟨rfl | ⟨hy, -⟩, hne⟩)
    · exact hx
    · exact absurd rfl hne
    · exact hy
  · intro hy
    by_cases hyx : y = x
    · exact Or.inl hyx
    · refine Or.inr ⟨Or.inr ⟨hy, hyx⟩, ?_⟩
      rintro rfl
      exact hU.sigma_notMem hx hy

theorem isUltra_prin (h : IsQuartette σ lt) (x : C) : IsUltra σ lt (prin σ lt x) where
  mem_iff y := by
    rw [mem_prin, mem_prin, h.invol]
    constructor
    · rintro ((e | hxy) | hyx) ((h1 | h1) | h1)
      · subst e; exact h.ne_self _ h1.symm
      · subst e; exact h.not_lt_sigma' _ h1
      · subst e; exact h.irrefl _ h1
      · subst h1; exact h.not_lt_sigma _ hxy
      · exact h.not_comp_sigma (x := y) (Or.inr (Or.inr hxy)) (Or.inr (Or.inr h1))
      · exact h.asymm hxy h1
      · subst h1; exact h.irrefl _ hyx
      · exact h.asymm hyx h1
      · exact h.not_comp_sigma (x := y) (Or.inr (Or.inl h1)) (Or.inr (Or.inl hyx))
    · intro hn
      by_cases hxy : x = y
      · exact Or.inl (Or.inl hxy)
      by_cases hc : Comp lt y x
      · rcases hc with e | e | e
        · exact absurd e.symm hxy
        · exact absurd (Or.inr e) hn
        · exact Or.inl (Or.inr e)
      · have hc' : Comp lt (σ y) x := by
          by_contra h2
          exact hc ((h.comp_iff y x).2 h2)
        rcases hc' with e | e | e
        · exact absurd (Or.inl (Or.inl e.symm)) hn
        · exact Or.inr e
        · exact absurd (Or.inl (Or.inr e)) hn
  up y z hy hyz := by
    rcases hy with hxy | hyx
    · exact Or.inl (Le.trans' h.trans hxy (Or.inr hyz))
    · exact Or.inr (h.trans _ _ _ (h.rev _ _ hyz) hyx)

theorem prin_min (h : IsQuartette σ lt) (x : C) : ∀ y ∈ prin σ lt x, ¬ lt y x := by
  rintro y ((e | hxy) | hyx) hyx'
  · subst e; exact h.irrefl _ hyx'
  · exact h.asymm hxy hyx'
  · exact h.not_comp_sigma (x := y) (Or.inr (Or.inl hyx')) (Or.inr (Or.inl hyx))

/-- A vertex in which `x` is minimal is the vertex at the head of `x`. -/
theorem eq_prin (h : IsQuartette σ lt) {U : Set C} (hU : IsUltra σ lt U) {x : C} (hx : x ∈ U)
    (hmin : ∀ y ∈ U, ¬ lt y x) : U = prin σ lt x := by
  refine ((isUltra_prin h x).eq_of_subset hU ?_).symm
  rintro y ((e | hxy) | hyx)
  · subst e; exact hx
  · exact hU.up _ _ hx hxy
  · by_contra hy
    exact hmin _ (hU.sigma_mem hy) hyx

theorem isUltra_turn_prin (h : IsQuartette σ lt) (x : C) :
    IsUltra σ lt (turn σ (prin σ lt x) x) :=
  isUltra_turn h (isUltra_prin h x) (self_mem_prin x) (prin_min h x)

theorem prin_sigma (h : IsQuartette σ lt) (x : C) :
    prin σ lt (σ x) = turn σ (prin σ lt x) x := by
  have hT := isUltra_turn_prin h x
  have hTT := turn_turn h (isUltra_prin h x) (self_mem_prin x)
  have hT' : IsUltra σ lt (turn σ (turn σ (prin σ lt x) x) (σ x)) := by
    rw [hTT]; exact isUltra_prin h x
  exact (eq_prin h hT (mem_turn.2 (Or.inl rfl)) (not_lt_of_isUltra_turn h hT')).symm

theorem eq_of_forall_mem_iff (h : IsQuartette σ lt) {x y : C}
    (hxy : ∀ U, IsUltra σ lt U → (x ∈ U ↔ y ∈ U)) : x = y := by
  rcases (hxy _ (isUltra_prin h x)).1 (self_mem_prin x) with (e | hxy') | hyx
  · exact e
  · exfalso
    rcases (hxy _ (isUltra_prin h y)).2 (self_mem_prin y) with (e | e) | e
    · subst e; exact h.irrefl _ hxy'
    · exact h.asymm hxy' e
    · exact h.not_comp_sigma (x := x) (Or.inr (Or.inl hxy')) (Or.inr (Or.inl e))
  · exfalso
    have hP := isUltra_prin h (σ y)
    have hy : y ∈ prin σ lt (σ y) := (hxy _ hP).1 (Or.inl (Or.inr hyx))
    exact (hP.mem_iff y).1 hy (self_mem_prin (σ y))

/-- The vertices of the tree of a quartet. -/
abbrev Vert (σ : C → C) (lt : C → C → Prop) := {U : Set C // IsUltra σ lt U}

/-- The tree of an ordered quartet: two vertices are adjacent when one is turned into the
other across a single wall. -/
def ultraGraph (h : IsQuartette σ lt) : SimpleGraph (Vert σ lt) where
  Adj A B := ∃ x ∈ A.val, B.val = turn σ A.val x
  symm := ⟨fun A B ⟨x, hx, hB⟩ => ⟨σ x, by rw [hB]; exact mem_turn.2 (Or.inl rfl),
    by rw [hB, turn_turn h A.prop hx]⟩⟩
  loopless := ⟨fun A ⟨x, hx, hA⟩ => A.prop.sigma_notMem hx (by
    rw [hA]; exact mem_turn.2 (Or.inl rfl))⟩

/-- The dart of `x`: from the vertex turned across `x` to the vertex at the head of `x`. -/
def theDart (h : IsQuartette σ lt) (x : C) : (ultraGraph h).Dart where
  fst := ⟨turn σ (prin σ lt x) x, isUltra_turn_prin h x⟩
  snd := ⟨prin σ lt x, isUltra_prin h x⟩
  adj := ⟨σ x, mem_turn.2 (Or.inl rfl), (turn_turn h (isUltra_prin h x) (self_mem_prin x)).symm⟩

/-- An edge across which `x` changes side is the edge of `x`. -/
theorem adj_cases (h : IsQuartette σ lt) {A B : Vert σ lt} (hAB : (ultraGraph h).Adj A B)
    {x : C} (hxB : x ∈ B.val) (hxA : x ∉ A.val) :
    A = (theDart h x).fst ∧ B = (theDart h x).snd := by
  obtain ⟨z, hz, hB⟩ := hAB
  have hxz : x = σ z := by
    rw [hB, mem_turn] at hxB
    rcases hxB with e | ⟨e, -⟩
    · exact e
    · exact absurd e hxA
  subst hxz
  have hA : A.val = turn σ B.val (σ z) := by rw [hB, turn_turn h A.prop hz]
  have hT : IsUltra σ lt (turn σ B.val (σ z)) := hA ▸ A.prop
  have hBP : B.val = prin σ lt (σ z) := eq_prin h B.prop hxB (not_lt_of_isUltra_turn h hT)
  refine ⟨Subtype.ext ?_, Subtype.ext hBP⟩
  change A.val = turn σ (prin σ lt (σ z)) (σ z)
  rw [hA, hBP]

theorem mem_iff_of_walk (h : IsQuartette σ lt) (x : C) {A B : Vert σ lt}
    (p : ((ultraGraph h).deleteEdges {(theDart h x).edge}).Walk A B) :
    x ∈ A.val ↔ x ∈ B.val := by
  induction p with
  | nil => rfl
  | @cons a b c hadj p ih =>
    rw [← ih]
    obtain ⟨hab, hne⟩ := deleteEdges_adj.1 hadj
    by_contra hc
    apply hne
    rw [Set.mem_singleton_iff]
    by_cases ha : x ∈ a.val
    · have hb : x ∉ b.val := fun hb => hc (iff_of_true ha hb)
      obtain ⟨rfl, rfl⟩ := adj_cases h hab.symm ha hb
      exact Sym2.eq_swap
    · have hb : x ∈ b.val := by
        by_contra hb
        exact hc (iff_of_false ha hb)
      obtain ⟨rfl, rfl⟩ := adj_cases h hab hb ha
      rfl

/-- The edges between vertices containing `K`. -/
def onK (h : IsQuartette σ lt) (K : Set C) : SimpleGraph (Vert σ lt) where
  Adj A B := (ultraGraph h).Adj A B ∧ K ⊆ A.val ∧ K ⊆ B.val
  symm := ⟨fun _ _ ⟨hAB, hA, hB⟩ => ⟨hAB.symm, hB, hA⟩⟩
  loopless := ⟨fun _ ⟨hAA, _⟩ => hAA.ne rfl⟩

/-- Two vertices containing `K` are joined through vertices containing `K`: turn a minimal
element of `A ∖ B`, and induct on `#(A ∖ B)`. -/
theorem reach_onK [Finite C] (h : IsQuartette σ lt) (K : Set C) (n : ℕ) :
    ∀ A B : Vert σ lt, (A.val \ B.val).ncard = n → K ⊆ A.val → K ⊆ B.val →
      (onK h K).Reachable A B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hA hB
  by_cases hsub : A.val ⊆ B.val
  · obtain rfl : A = B := Subtype.ext (A.prop.eq_of_subset B.prop hsub)
    exact Reachable.refl _
  · have : IsTrans C lt := ⟨h.trans⟩
    have : Std.Irrefl lt := ⟨h.irrefl⟩
    obtain ⟨x, hx, hmin⟩ :=
      (Finite.wellFounded_of_trans_of_irrefl lt).has_min _ (Set.nonempty_of_not_subset hsub)
    have hminA : ∀ y ∈ A.val, ¬ lt y x := fun y hy hyx => by
      by_cases hyB : y ∈ B.val
      · exact hx.2 (B.prop.up y x hyB hyx)
      · exact hmin y ⟨hy, hyB⟩ hyx
    let A₁ : Vert σ lt := ⟨turn σ A.val x, isUltra_turn h A.prop hx.1 hminA⟩
    have hK₁ : K ⊆ A₁.val := fun k hk =>
      mem_turn.2 (Or.inr ⟨hA hk, fun e => hx.2 (e ▸ hB hk)⟩)
    have hadj : (onK h K).Adj A A₁ := ⟨⟨x, hx.1, rfl⟩, hA, hK₁⟩
    have hσx : σ x ∈ B.val := B.prop.sigma_mem hx.2
    have hsub₁ : A₁.val \ B.val ⊆ A.val \ B.val := by
      rintro y ⟨hy1, hy2⟩
      rcases mem_turn.1 hy1 with rfl | ⟨hyA, -⟩
      · exact absurd hσx hy2
      · exact ⟨hyA, hy2⟩
    have hss : A₁.val \ B.val ⊂ A.val \ B.val := by
      rw [Set.ssubset_iff_of_subset hsub₁]
      refine ⟨x, hx, fun h1 => ?_⟩
      rcases mem_turn.1 h1.1 with e | ⟨-, e⟩
      · exact h.ne_self x e.symm
      · exact e rfl
    have hlt : (A₁.val \ B.val).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard hss
    exact hadj.reachable.trans (ih _ hlt A₁ B rfl hK₁ hB)

theorem halfTree_theDart [Finite C] (h : IsQuartette σ lt) (x : C) :
    halfTree (theDart h x) = {B | x ∈ B.val} := by
  ext B
  constructor
  · intro hB
    obtain ⟨p⟩ : ((ultraGraph h).deleteEdges {(theDart h x).edge}).Reachable
      (theDart h x).snd B := hB
    exact (mem_iff_of_walk h x p).1 (self_mem_prin x)
  · intro hB
    have hr := reach_onK h {x} _ (theDart h x).snd B rfl
      (Set.singleton_subset_iff.2 (self_mem_prin x)) (Set.singleton_subset_iff.2 hB)
    refine hr.mono ?_
    rintro A A' ⟨hAA', hA, hA'⟩
    refine deleteEdges_adj.2 ⟨hAA', ?_⟩
    rw [Set.mem_singleton_iff]
    intro he
    have hxT : x ∉ (theDart h x).fst.val := fun hx => by
      rcases mem_turn.1 hx with e | ⟨-, e⟩
      · exact h.ne_self x e.symm
      · exact e rfl
    rcases Sym2.eq_iff.1 he with ⟨e1, -⟩ | ⟨-, e2⟩
    · rw [← e1] at hxT
      exact hxT (hA (Set.mem_singleton x))
    · rw [← e2] at hxT
      exact hxT (hA' (Set.mem_singleton x))

/-- The tree of a finite ordered quartet is a tree. -/
theorem ultraGraph_isTree [Finite C] (h : IsQuartette σ lt) : (ultraGraph h).IsTree := by
  have : Nonempty (Vert σ lt) := by
    rcases isEmpty_or_nonempty C with hC | ⟨⟨x⟩⟩
    · exact ⟨⟨∅, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩⟩
    · exact ⟨⟨prin σ lt x, isUltra_prin h x⟩⟩
  refine ⟨Connected.mk fun A B => ?_, isAcyclic_iff_forall_adj_isBridge.2 fun A B hAB => ?_⟩
  · exact (reach_onK h ∅ _ A B rfl (Set.empty_subset _) (Set.empty_subset _)).mono
      fun _ _ (hAB : (onK h ∅).Adj _ _) => hAB.1
  · obtain ⟨z, hz, hB⟩ := id hAB
    have hxB : σ z ∈ B.val := by rw [hB]; exact mem_turn.2 (Or.inl rfl)
    have hxA : σ z ∉ A.val := A.prop.sigma_notMem hz
    obtain ⟨rfl, rfl⟩ := adj_cases h hAB hxB hxA
    rw [isBridge_iff]
    rintro ⟨p⟩
    exact hxA ((mem_iff_of_walk h (σ z) p).2 hxB)

theorem theDart_injective [Finite C] (h : IsQuartette σ lt) :
    Function.Injective (theDart h) := by
  intro x y e
  apply eq_of_forall_mem_iff h
  intro U hU
  have h1 := congrArg halfTree e
  rw [halfTree_theDart, halfTree_theDart] at h1
  exact Set.ext_iff.1 h1 ⟨U, hU⟩

theorem theDart_surjective (h : IsQuartette σ lt) : Function.Surjective (theDart h) := by
  intro d
  obtain ⟨z, hz, hB⟩ := id d.adj
  have hxB : σ z ∈ d.snd.val := by rw [hB]; exact mem_turn.2 (Or.inl rfl)
  obtain ⟨e1, e2⟩ := adj_cases h d.adj hxB (d.fst.prop.sigma_notMem hz)
  exact ⟨σ z, Dart.ext _ _ (Prod.ext e1.symm e2.symm)⟩

theorem theDart_sigma (h : IsQuartette σ lt) (x : C) :
    theDart h (σ x) = (theDart h x).symm := by
  refine Dart.ext _ _ (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · change turn σ (prin σ lt (σ x)) (σ x) = prin σ lt x
    rw [prin_sigma h x, turn_turn h (isUltra_prin h x) (self_mem_prin x)]
  · exact prin_sigma h x

theorem lt_iff_ssubset (h : IsQuartette σ lt) {x y : C} :
    lt x y ↔ {B : Vert σ lt | x ∈ B.val} ⊂ {B | y ∈ B.val} := by
  rw [Set.ssubset_def]
  constructor
  · intro hxy
    refine ⟨fun B hB => B.prop.up x y hB hxy, fun hyx => ?_⟩
    have e : x = y := eq_of_forall_mem_iff h fun U hU =>
      ⟨fun hx => hU.up x y hx hxy,
        fun hy => hyx (a := ⟨U, hU⟩) (hy : (⟨U, hU⟩ : Vert σ lt) ∈ {B | y ∈ B.val})⟩
    rw [← e] at hxy
    exact h.irrefl x hxy
  · rintro ⟨hsub, hnot⟩
    have hsub' : ∀ B : Vert σ lt, x ∈ B.val → y ∈ B.val := fun B hB =>
      hsub (hB : B ∈ {B : Vert σ lt | x ∈ B.val})
    rcases hsub' ⟨_, isUltra_prin h x⟩ (self_mem_prin x) with (e | e) | e
    · subst e
      exact (hnot subset_rfl).elim
    · exact e
    · exfalso
      have hP := isUltra_prin h (σ y)
      have hy : y ∈ prin σ lt (σ y) := hsub' ⟨_, hP⟩ (Or.inl (Or.inr e))
      exact (hP.mem_iff y).1 hy (self_mem_prin (σ y))

/-- The darts of the tree of a finite ordered quartet are its elements. -/
noncomputable def dartEquiv [Finite C] (h : IsQuartette σ lt) : C ≃ (ultraGraph h).Dart :=
  Equiv.ofBijective (theDart h) ⟨theDart_injective h, theDart_surjective h⟩

/-- Every finite ordered quartet is the quartet of half-trees of its tree: the darts are the
elements, reversal is `σ`, and `x < y` iff the half-tree of `x` is strictly contained in that
of `y`. -/
theorem dartEquiv_spec [Finite C] (h : IsQuartette σ lt) :
    (∀ x, dartEquiv h (σ x) = (dartEquiv h x).symm) ∧
      ∀ x y, lt x y ↔ halfTree (dartEquiv h x) ⊂ halfTree (dartEquiv h y) := by
  refine ⟨theDart_sigma h, fun x y => ?_⟩
  change lt x y ↔ halfTree (theDart h x) ⊂ halfTree (theDart h y)
  rw [halfTree_theDart, halfTree_theDart]
  exact lt_iff_ssubset h

/-- **Ordered quartets are half-tree systems.** A finite ordered quartet is the system of
half-trees of a finite tree, ordered by strict inclusion. -/
theorem exists_tree {C : Type u} [Finite C] {σ : C → C} {lt : C → C → Prop}
    (h : IsQuartette σ lt) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V) (φ : C ≃ G.Dart), G.IsTree ∧
      (∀ x, φ (σ x) = (φ x).symm) ∧ ∀ x y, lt x y ↔ halfTree (φ x) ⊂ halfTree (φ y) :=
  ⟨Vert σ lt, inferInstance, ultraGraph h, dartEquiv h, ultraGraph_isTree h, dartEquiv_spec h⟩

end Ultra

/-! ## Uniqueness of the tree -/

section Unique

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {C : Type*} {σ : C → C} {lt : C → C → Prop}

/-- The vertex of the quartet attached to a vertex `v` of a tree: the darts pointing to `v`. -/
def vertSet (φ : C ≃ G.Dart) (v : V) : Set C := {x | v ∈ halfTree (φ x)}

theorem isUltra_vertSet (hG : G.IsTree) {φ : C ≃ G.Dart} (hσ : ∀ x, φ (σ x) = (φ x).symm)
    (hlt : ∀ x y, lt x y ↔ halfTree (φ x) ⊂ halfTree (φ y)) (v : V) :
    IsUltra σ lt (vertSet φ v) where
  mem_iff x := by
    change v ∈ halfTree (φ x) ↔ v ∉ halfTree (φ (σ x))
    rw [hσ, halfTree_symm hG, Set.mem_compl_iff, not_not]
  up x y hx hxy := ((hlt x y).1 hxy).subset hx

theorem vertSet_snd (hG : G.IsTree) (h : IsQuartette σ lt) {φ : C ≃ G.Dart}
    (hσ : ∀ x, φ (σ x) = (φ x).symm) (hlt : ∀ x y, lt x y ↔ halfTree (φ x) ⊂ halfTree (φ y))
    (x : C) : vertSet φ (φ x).snd = prin σ lt x := by
  refine eq_prin h (isUltra_vertSet hG hσ hlt _) (snd_mem_halfTree (φ x)) fun y hy hyx => ?_
  have hss := (hlt y x).1 hyx
  have hne : (φ x).edge ≠ (φ y).edge := by
    intro e
    rcases (dart_edge_eq_iff _ _).1 e with e' | e'
    · rw [φ.injective e'] at hyx
      exact h.irrefl y hyx
    · rw [← hσ, φ.injective.eq_iff] at e'
      rw [e'] at hyx
      exact h.not_lt_sigma' y hyx
  have h1 := (mem_halfTree_iff_of_adj (φ y) (φ x).adj hne).2 hy
  exact fst_notMem_halfTree hG.isAcyclic (φ x) (hss.subset h1)

theorem exists_dart_sep (hG : G.IsTree) {v w : V} (hvw : v ≠ w) :
    ∃ d : G.Dart, v ∈ halfTree d ∧ w ∉ halfTree d := by
  obtain ⟨p, hp⟩ := (hG.connected.preconnected v w).exists_isPath
  cases p with
  | nil => exact absurd rfl hvw
  | @cons _ v' _ hadj p' =>
    refine ⟨⟨(v', v), hadj.symm⟩, Reachable.refl _, fun hw => ?_⟩
    have hnot : s(v, v') ∉ p'.edges := fun he =>
      ((Walk.cons_isPath_iff hadj p').1 hp).2 (p'.fst_mem_support_of_mem_edges he)
    have h1 : w ∈ halfTree (⟨(v', v), hadj.symm⟩ : G.Dart).symm :=
      (p'.toDeleteEdge _ hnot).reachable
    rw [halfTree_symm hG] at h1
    exact h1 hw

/-- **Uniqueness.** A finite tree whose half-trees realise an ordered quartet is isomorphic to
the tree of the quartet. -/
theorem nonempty_iso_ultraGraph [Finite V] (hG : G.IsTree) (h : IsQuartette σ lt)
    (φ : C ≃ G.Dart) (hσ : ∀ x, φ (σ x) = (φ x).symm)
    (hlt : ∀ x y, lt x y ↔ halfTree (φ x) ⊂ halfTree (φ y)) :
    Nonempty (G ≃g ultraGraph h) := by
  have : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  have : Finite C := Finite.of_equiv _ φ.symm
  let ψ : V → Vert σ lt := fun v => ⟨vertSet φ v, isUltra_vertSet hG hσ hlt v⟩
  have hψ : ∀ x, ψ (φ x).snd = ⟨prin σ lt x, isUltra_prin h x⟩ := fun x =>
    Subtype.ext (vertSet_snd hG h hσ hlt x)
  have hinj : Function.Injective ψ := by
    intro v w e
    by_contra hvw
    obtain ⟨d, hv, hw⟩ := exists_dart_sep hG hvw
    have h1 : φ.symm d ∈ (ψ v).val := by
      change v ∈ halfTree (φ (φ.symm d))
      rwa [Equiv.apply_symm_apply]
    rw [e] at h1
    change w ∈ halfTree (φ (φ.symm d)) at h1
    rw [Equiv.apply_symm_apply] at h1
    exact hw h1
  have hsurj : Function.Surjective ψ := by
    intro U
    rcases isEmpty_or_nonempty C with hC | ⟨⟨x0⟩⟩
    · obtain ⟨v⟩ := hG.connected.nonempty
      exact ⟨v, Subtype.ext (Set.ext fun x => isEmptyElim x)⟩
    · have hne : U.val.Nonempty := by
        by_cases hx : x0 ∈ U.val
        · exact ⟨x0, hx⟩
        · exact ⟨σ x0, U.prop.sigma_mem hx⟩
      have : IsTrans C lt := ⟨h.trans⟩
      have : Std.Irrefl lt := ⟨h.irrefl⟩
      obtain ⟨y, hy, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl lt).has_min _ hne
      refine ⟨(φ y).snd, ?_⟩
      rw [hψ]
      exact Subtype.ext (eq_prin h U.prop hy hmin).symm
  have hadj : ∀ v w, (ultraGraph h).Adj (ψ v) (ψ w) ↔ G.Adj v w := by
    intro v w
    constructor
    · rintro ⟨z, hz, hw⟩
      have hT : IsUltra σ lt (turn σ (ψ v).val z) := hw ▸ (ψ w).prop
      have hvP : (ψ v).val = prin σ lt z :=
        eq_prin h (ψ v).prop hz (not_lt_of_isUltra_turn h hT)
      have hv : ψ v = ψ (φ z).snd := by
        rw [hψ]
        exact Subtype.ext hvP
      have hw' : ψ w = ψ (φ z).fst := by
        refine Subtype.ext ?_
        have e : (φ z).fst = (φ (σ z)).snd := by rw [hσ]; rfl
        change (ψ w).val = vertSet φ (φ z).fst
        rw [e, vertSet_snd hG h hσ hlt, hw, hvP, prin_sigma h z]
      rw [hinj hv, hinj hw']
      exact (φ z).adj.symm
    · intro hvw
      set x := φ.symm ⟨(w, v), hvw.symm⟩ with hx
      have hφx : φ x = ⟨(w, v), hvw.symm⟩ := by rw [hx, Equiv.apply_symm_apply]
      have hv : ψ v = ⟨prin σ lt x, isUltra_prin h x⟩ := by
        rw [← hψ, hφx]
      have hw : ψ w = ⟨prin σ lt (σ x), isUltra_prin h (σ x)⟩ := by
        rw [← hψ, hσ, hφx]
        rfl
      rw [hv, hw]
      exact ⟨x, self_mem_prin x, prin_sigma h x⟩
  exact ⟨{ Equiv.ofBijective ψ ⟨hinj, hsurj⟩ with map_rel_iff' := fun {v w} => hadj v w }⟩

/-- A finite tree is recovered, up to isomorphism, from the quartet of its half-trees. -/
theorem nonempty_iso_self [Finite V] (hG : G.IsTree) :
    Nonempty (G ≃g ultraGraph (isQuartette_halfTree hG)) :=
  nonempty_iso_ultraGraph hG _ (Equiv.refl _) (fun _ => rfl) (fun _ _ => Iff.rfl)

/-- **Uniqueness up to isomorphism.** Two finite trees whose half-trees realise the same
ordered quartet are isomorphic. -/
theorem nonempty_iso_of_realizations {W : Type*} [Finite V] [Finite W] {G' : SimpleGraph W}
    (hG : G.IsTree) (hG' : G'.IsTree) (h : IsQuartette σ lt) (φ : C ≃ G.Dart)
    (φ' : C ≃ G'.Dart) (hσ : ∀ x, φ (σ x) = (φ x).symm)
    (hlt : ∀ x y, lt x y ↔ halfTree (φ x) ⊂ halfTree (φ y))
    (hσ' : ∀ x, φ' (σ x) = (φ' x).symm)
    (hlt' : ∀ x y, lt x y ↔ halfTree (φ' x) ⊂ halfTree (φ' y)) : Nonempty (G ≃g G') := by
  obtain ⟨e⟩ := nonempty_iso_ultraGraph hG h φ hσ hlt
  obtain ⟨e'⟩ := nonempty_iso_ultraGraph hG' h φ' hσ' hlt'
  exact ⟨e.trans e'.symm⟩

end Unique

/-! ## Chords « en file »: the tree is a path -/

section File

open SimpleGraph

variable {n : ℕ}

theorem path_reach_up (d : (pathGraph (n + 1)).Dart) (hd : d.fst < d.snd) (m : ℕ) :
    ∀ k : Fin (n + 1), k.val = d.snd.val + m → k ∈ halfTree d := by
  have hd' : d.fst.val < d.snd.val := hd
  induction m with
  | zero =>
    intro k hk
    rw [(Fin.ext hk : k = d.snd)]
    exact snd_mem_halfTree d
  | succ m ih =>
    intro k hk
    have hk' : k.val - 1 < n + 1 := by omega
    have h1 := ih ⟨k.val - 1, hk'⟩ (by change k.val - 1 = d.snd.val + m; omega)
    have hadj : (pathGraph (n + 1)).Adj ⟨k.val - 1, hk'⟩ k :=
      pathGraph_adj.2 (Or.inl (by change k.val - 1 + 1 = k.val; omega))
    refine (mem_halfTree_iff_of_adj d hadj ?_).1 h1
    intro he
    rcases Sym2.eq_iff.1 he with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e] at hk; omega
    · rw [e] at hk; omega

theorem path_reach_down (d : (pathGraph (n + 1)).Dart) (hd : d.snd < d.fst) (m : ℕ) :
    ∀ k : Fin (n + 1), k.val + m = d.snd.val → k ∈ halfTree d := by
  have hd' : d.snd.val < d.fst.val := hd
  induction m with
  | zero =>
    intro k hk
    rw [(Fin.ext hk : k = d.snd)]
    exact snd_mem_halfTree d
  | succ m ih =>
    intro k hk
    have hk' : k.val + 1 < n + 1 := by omega
    have h1 := ih ⟨k.val + 1, hk'⟩ (by change k.val + 1 + m = d.snd.val; omega)
    have hadj : (pathGraph (n + 1)).Adj ⟨k.val + 1, hk'⟩ k := pathGraph_adj.2 (Or.inr rfl)
    refine (mem_halfTree_iff_of_adj d hadj ?_).1 h1
    intro he
    rcases Sym2.eq_iff.1 he with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e] at hk; omega
    · rw [e] at hk; omega

/-- In a path, the half-tree of a dart pointing up is the set of vertices from its end up. -/
theorem halfTree_path_up (d : (pathGraph (n + 1)).Dart) (hd : d.fst < d.snd) :
    halfTree d = {k | d.snd.val ≤ k.val} := by
  have hd' : d.fst.val < d.snd.val := hd
  have hs : d.fst.val + 1 = d.snd.val := by
    rcases pathGraph_adj.1 d.adj with e | e <;> omega
  ext k
  constructor
  · intro hk
    by_contra hlt
    have hlt' : k.val + (d.fst.val - k.val) = d.symm.snd.val := by
      change k.val + (d.fst.val - k.val) = d.fst.val
      change ¬ d.snd.val ≤ k.val at hlt
      omega
    have h1 := path_reach_down d.symm hd (d.fst.val - k.val) k hlt'
    rw [halfTree_symm (isTree_pathGraph_add_one n)] at h1
    exact h1 hk
  · intro hk
    change d.snd.val ≤ k.val at hk
    exact path_reach_up d hd (k.val - d.snd.val) k (by omega)

/-- In a path, the half-tree of a dart pointing down is the set of vertices up to its end. -/
theorem halfTree_path_down (d : (pathGraph (n + 1)).Dart) (hd : d.snd < d.fst) :
    halfTree d = {k | k.val ≤ d.snd.val} := by
  have hd' : d.snd.val < d.fst.val := hd
  have hs : d.snd.val + 1 = d.fst.val := by
    rcases pathGraph_adj.1 d.adj with e | e <;> omega
  ext k
  constructor
  · intro hk
    by_contra hlt
    have hlt' : k.val = d.symm.snd.val + (k.val - d.fst.val) := by
      change k.val = d.fst.val + (k.val - d.fst.val)
      change ¬ k.val ≤ d.snd.val at hlt
      omega
    have h1 := path_reach_up d.symm hd (k.val - d.fst.val) k hlt'
    rw [halfTree_symm (isTree_pathGraph_add_one n)] at h1
    exact h1 hk
  · intro hk
    change k.val ≤ d.snd.val at hk
    exact path_reach_down d hd (d.snd.val - k.val) k (by omega)

theorem path_halfTree_cases (d : (pathGraph (n + 1)).Dart) :
    ((∀ k k' : Fin (n + 1), k.val ≤ k'.val → k ∈ halfTree d → k' ∈ halfTree d) ∧
        Fin.last n ∈ halfTree d ∧ (0 : Fin (n + 1)) ∉ halfTree d) ∨
      ((∀ k k' : Fin (n + 1), k'.val ≤ k.val → k ∈ halfTree d → k' ∈ halfTree d) ∧
        (0 : Fin (n + 1)) ∈ halfTree d ∧ Fin.last n ∉ halfTree d) := by
  rcases lt_or_gt_of_ne d.fst_ne_snd with hd | hd
  · have hd' : d.fst.val < d.snd.val := hd
    have hn : d.snd.val ≤ n := Nat.lt_succ_iff.1 d.snd.isLt
    left
    rw [halfTree_path_up d hd]
    refine ⟨fun k k' hkk' hk => le_trans hk hkk', ?_, fun h0 => ?_⟩
    · change d.snd.val ≤ (Fin.last n).val
      rw [Fin.val_last]
      exact hn
    · change d.snd.val ≤ (0 : Fin (n + 1)).val at h0
      rw [Fin.val_zero] at h0
      omega
  · have hd' : d.snd.val < d.fst.val := hd
    have hn : d.fst.val ≤ n := Nat.lt_succ_iff.1 d.fst.isLt
    right
    rw [halfTree_path_down d hd]
    refine ⟨fun k k' hkk' hk => le_trans hkk' hk, ?_, fun h0 => ?_⟩
    · change (0 : Fin (n + 1)).val ≤ d.snd.val
      rw [Fin.val_zero]
      exact Nat.zero_le _
    · change (Fin.last n).val ≤ d.snd.val at h0
      rw [Fin.val_last] at h0
      omega

theorem subset_total_of_closed {S T : Set (Fin (n + 1))} (r : Fin (n + 1) → Fin (n + 1) → Prop)
    (hr : ∀ a b, r a b ∨ r b a) (hS : ∀ k k', r k k' → k ∈ S → k' ∈ S)
    (hT : ∀ k k', r k k' → k ∈ T → k' ∈ T) : S ⊆ T ∨ T ⊆ S := by
  by_cases hST : S ⊆ T
  · exact Or.inl hST
  · right
    intro k' hk'
    obtain ⟨k, hkS, hkT⟩ := Set.not_subset.1 hST
    rcases hr k k' with h | h
    · exact hS k k' h hkS
    · exact absurd (hT k' k h hk') hkT

/-- In a path, the half-trees containing a given half-tree form a chain. -/
theorem path_upper_chain (x y z : (pathGraph (n + 1)).Dart) (hy : halfTree x ⊆ halfTree y)
    (hz : halfTree x ⊆ halfTree z) : halfTree y ⊆ halfTree z ∨ halfTree z ⊆ halfTree y := by
  rcases path_halfTree_cases y with ⟨uy, ly, zy⟩ | ⟨uy, zy, ly⟩ <;>
    rcases path_halfTree_cases z with ⟨uz, lz, zz⟩ | ⟨uz, zz, lz⟩
  · exact subset_total_of_closed (fun a b => a.val ≤ b.val) (fun a b => le_total _ _) uy uz
  · exfalso
    rcases path_halfTree_cases x with ⟨-, lx, -⟩ | ⟨-, zx, -⟩
    · exact lz (hz lx)
    · exact zy (hy zx)
  · exfalso
    rcases path_halfTree_cases x with ⟨-, lx, -⟩ | ⟨-, zx, -⟩
    · exact ly (hy lx)
    · exact zz (hz zx)
  · exact subset_total_of_closed (fun a b => b.val ≤ a.val) (fun a b => le_total _ _) uy uz

/-- Chords « en file »: when the tree of pieces is a path, the statement of page 39 holds in
its quartet — `C_{≥ x}` is a chain for every `x`. -/
theorem path_upper_comp (x y z : (pathGraph (n + 1)).Dart)
    (hy : Le (fun d f => halfTree d ⊂ halfTree f) x y)
    (hz : Le (fun d f => halfTree d ⊂ halfTree f) x z) :
    Comp (fun d f => halfTree d ⊂ halfTree f) y z := by
  rw [(isNested_halfTree (isTree_pathGraph_add_one n)).comp_iff_subset]
  have hsub : ∀ {a b : (pathGraph (n + 1)).Dart},
      Le (fun d f => halfTree d ⊂ halfTree f) a b → halfTree a ⊆ halfTree b := by
    rintro a b (rfl | h)
    exacts [subset_rfl, h.subset]
  exact path_upper_chain x y z (hsub hy) (hsub hz)

/-- And `C_{≤ x}` is a chain for every `x`. -/
theorem path_lower_comp (x y z : (pathGraph (n + 1)).Dart)
    (hy : Le (fun d f => halfTree d ⊂ halfTree f) y x)
    (hz : Le (fun d f => halfTree d ⊂ halfTree f) z x) :
    Comp (fun d f => halfTree d ⊂ halfTree f) y z := by
  have hT := isTree_pathGraph_add_one n
  rw [(isNested_halfTree hT).comp_iff_subset]
  have hsub : ∀ {a b : (pathGraph (n + 1)).Dart},
      Le (fun d f => halfTree d ⊂ halfTree f) a b → halfTree b.symm ⊆ halfTree a.symm := by
    rintro a b (rfl | h)
    · exact subset_rfl
    · rw [halfTree_symm hT, halfTree_symm hT]
      exact Set.compl_subset_compl.2 h.subset
  rcases path_upper_chain x.symm y.symm z.symm (hsub hy) (hsub hz) with h | h
  · rw [halfTree_symm hT, halfTree_symm hT] at h
    exact Or.inr (Set.compl_subset_compl.1 h)
  · rw [halfTree_symm hT, halfTree_symm hT] at h
    exact Or.inl (Set.compl_subset_compl.1 h)

end File

end Grothendieck.Folder81
