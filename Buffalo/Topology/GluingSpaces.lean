/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.EtaleSheafTopos
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Pi.Basic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: sheaves on a sum and on a space glued along a closed subspace

The sheaves on a space are seen as the étale spaces over it (`Etale.etaleEquivSheaf`).

## Main results

* `sumEquiv`: the étale spaces over `∐ X_i` are the families of étale spaces over the `X_i`;
* `gluingEquiv`: if `W` is obtained by gluing `X` and `Y` along a subspace `Z` closed in both, the
  category of the étale spaces over `W` is the 2-fibre product of those of the étale spaces over
  `X` and over `Y`, over the category of the étale spaces over `Z`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Topology

noncomputable section

universe u

namespace Buffalo.Topos.Etale

open Buffalo.Topos.Part01

/-! ## Gluing spaces along a closed subspace -/

section Gluing

variable {A B C W : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace W]

/-- `W` is obtained by gluing `A` and `B` along `C`, closed in `A` and in `B`: `W` is the union of
`A` and `B`, the intersection of which is `C`, and a subset of `W` is open if its traces on `A` and
`B` are open. -/
structure IsGluing (i : A → W) (j : B → W) (k : C → A) (l : C → B) : Prop where
  comm : ∀ c, i (k c) = j (l c)
  cover : ∀ w, (∃ a, i a = w) ∨ ∃ b, j b = w
  inj_left : Function.Injective i
  inj_right : Function.Injective j
  meet : ∀ a b, i a = j b → ∃ c, k c = a ∧ l c = b
  closed_left : IsClosedEmbedding k
  closed_right : IsClosedEmbedding l
  isOpen_iff : ∀ S : Set W, IsOpen S ↔ IsOpen (i ⁻¹' S) ∧ IsOpen (j ⁻¹' S)

namespace IsGluing

variable {i : A → W} {j : B → W} {k : C → A} {l : C → B}

lemma symm (h : IsGluing i j k l) : IsGluing j i l k where
  comm c := (h.comm c).symm
  cover w := (h.cover w).symm
  inj_left := h.inj_right
  inj_right := h.inj_left
  meet b a e := (h.meet a b e.symm).imp fun _ => And.symm
  closed_left := h.closed_right
  closed_right := h.closed_left
  isOpen_iff S := (h.isOpen_iff S).trans and_comm

lemma continuous_left (h : IsGluing i j k l) : Continuous i :=
  ⟨fun S hS => ((h.isOpen_iff S).1 hS).1⟩

lemma isClosed_iff (h : IsGluing i j k l) (S : Set W) :
    IsClosed S ↔ IsClosed (i ⁻¹' S) ∧ IsClosed (j ⁻¹' S) := by
  rw [← isOpen_compl_iff, h.isOpen_iff, Set.preimage_compl, Set.preimage_compl,
    isOpen_compl_iff, isOpen_compl_iff]

lemma preimage_right (h : IsGluing i j k l) (S : Set A) : j ⁻¹' (i '' S) = l '' (k ⁻¹' S) := by
  ext b
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨c, rfl, rfl⟩ := h.meet a b e
    exact ⟨c, ha, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨k c, hc, h.comm c⟩

lemma isClosedEmbedding_left (h : IsGluing i j k l) : IsClosedEmbedding i :=
  .of_continuous_injective_isClosedMap h.continuous_left h.inj_left fun S hS => by
    rw [h.isClosed_iff, h.preimage_right, Set.preimage_image_eq _ h.inj_left]
    exact ⟨hS, h.closed_right.isClosedMap _ (hS.preimage h.closed_left.continuous)⟩

/-- A space which is the union of two closed subspaces is obtained by gluing them along their
intersection. -/
lemma of_isClosedEmbedding (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (hk : IsClosedEmbedding k) (comm : ∀ c, i (k c) = j (l c))
    (cover : ∀ w, (∃ a, i a = w) ∨ ∃ b, j b = w)
    (meet : ∀ a b, i a = j b → ∃ c, k c = a ∧ l c = b) : IsGluing i j k l where
  comm := comm
  cover := cover
  inj_left := hi.injective
  inj_right := hj.injective
  meet := meet
  closed_left := hk
  closed_right := (hj.of_comp_iff).1 ((funext comm : i ∘ k = j ∘ l) ▸ hi.comp hk)
  isOpen_iff S := by
    refine ⟨fun h => ⟨h.preimage hi.continuous, h.preimage hj.continuous⟩, fun ⟨h1, h2⟩ => ?_⟩
    have : Sᶜ = i '' (i ⁻¹' S)ᶜ ∪ j '' (j ⁻¹' S)ᶜ := by
      ext w
      constructor
      · intro hw
        rcases cover w with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact Or.inl ⟨a, hw, rfl⟩
        · exact Or.inr ⟨b, hw, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact ha
        · exact hb
    rw [← isClosed_compl_iff, this]
    exact (hi.isClosedMap _ h1.isClosed_compl).union (hj.isClosedMap _ h2.isClosed_compl)

open Classical in
/-- The map out of `W` defined by maps out of `A` and `B` which agree on `C`. -/
def desc {P : Type*} (h : IsGluing i j k l) (a : A → P) (b : B → P) (w : W) : P :=
  if e : ∃ x, i x = w then a e.choose else b ((h.cover w).resolve_left e).choose

lemma desc_left {P : Type*} (h : IsGluing i j k l) (a : A → P) (b : B → P) (x : A) :
    h.desc a b (i x) = a x := by
  have e : ∃ y, i y = i x := ⟨x, rfl⟩
  rw [desc, dite_eq_left e, h.inj_left e.choose_spec]

lemma desc_right {P : Type*} (h : IsGluing i j k l) (a : A → P) (b : B → P)
    (hab : ∀ c, a (k c) = b (l c)) (y : B) : h.desc a b (j y) = b y := by
  by_cases e : ∃ x, i x = j y
  · obtain ⟨x, hx⟩ := e
    obtain ⟨c, rfl, rfl⟩ := h.meet x y hx
    rw [← h.comm, desc_left, hab]
  · rw [desc, dite_eq_right e, h.inj_right ((h.cover (j y)).resolve_left e).choose_spec]

lemma continuous_of_comp {P : Type*} [TopologicalSpace P] (h : IsGluing i j k l) {f : W → P}
    (h1 : Continuous (f ∘ i)) (h2 : Continuous (f ∘ j)) : Continuous f :=
  ⟨fun _ hS => (h.isOpen_iff _).2 ⟨hS.preimage h1, hS.preimage h2⟩⟩

lemma continuous_desc {P : Type*} [TopologicalSpace P] (h : IsGluing i j k l) {a : A → P}
    {b : B → P} (ha : Continuous a) (hb : Continuous b) (hab : ∀ c, a (k c) = b (l c)) :
    Continuous (h.desc a b) := by
  refine h.continuous_of_comp ?_ ?_
  · rwa [funext (h.desc_left a b) (f := h.desc a b ∘ i)]
  · rwa [funext (h.desc_right a b hab) (f := h.desc a b ∘ j)]

/-- If `S ⊆ A` and `T ⊆ B` are open and have the same trace on `C`, their union is open. -/
lemma isOpen_union (h : IsGluing i j k l) {S : Set A} {T : Set B} (hS : IsOpen S) (hT : IsOpen T)
    (hST : k ⁻¹' S = l ⁻¹' T) : IsOpen (i '' S ∪ j '' T) := by
  rw [h.isOpen_iff, Set.preimage_union, Set.preimage_union, h.preimage_right,
    h.symm.preimage_right, Set.preimage_image_eq _ h.inj_left,
    Set.preimage_image_eq _ h.inj_right, ← hST, hST, Set.union_eq_left.2, Set.union_eq_right.2]
  · exact ⟨hS, hT⟩
  · exact Set.image_preimage_subset _ _
  · rw [← hST]
    exact Set.image_preimage_subset _ _

end IsGluing

/-- The set obtained by gluing `A` and `B` along the image of `l : C → B`. -/
def GlueTot (A : Type u) {B C : Type u} (l : C → B) : Type u := A ⊕ {b : B // b ∉ Set.range l}

/-- Two spaces with a common closed subspace can be glued along it. -/
lemma exists_isGluing {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {k : C → A} {l : C → B} (hk : IsClosedEmbedding k)
    (hl : IsClosedEmbedding l) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (i : A → W) (j : B → W), IsGluing i j k l := by
  classical
  let i : A → GlueTot A l := Sum.inl
  let j : B → GlueTot A l := fun b =>
    if h : b ∈ Set.range l then Sum.inl (k h.choose) else Sum.inr ⟨b, h⟩
  have hj (c : C) : j (l c) = Sum.inl (k c) := by
    have h : l c ∈ Set.range l := ⟨c, rfl⟩
    exact (dite_eq_left h).trans (congrArg (fun x => Sum.inl (k x)) (hl.injective h.choose_spec))
  have hj' (b : B) (h : b ∉ Set.range l) : j b = Sum.inr ⟨b, h⟩ := dite_eq_right h
  let t : TopologicalSpace (GlueTot A l) :=
    .coinduced i inferInstance ⊔ .coinduced j inferInstance
  refine ⟨GlueTot A l, t,
    i, j, fun c => (hj c).symm, ?_, Sum.inl_injective, ?_, ?_, hk, hl, fun S => Iff.rfl⟩
  · rintro (a | ⟨b, hb⟩)
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, hj' b hb⟩
  · intro b b' h
    by_cases hb : b ∈ Set.range l <;> by_cases hb' : b' ∈ Set.range l
    · obtain ⟨c, rfl⟩ := hb
      obtain ⟨c', rfl⟩ := hb'
      rw [hj, hj] at h
      rw [hk.injective (Sum.inl_injective h)]
    · obtain ⟨c, rfl⟩ := hb
      rw [hj, hj' _ hb'] at h
      exact (Sum.inl_ne_inr h).elim
    · obtain ⟨c', rfl⟩ := hb'
      rw [hj, hj' _ hb] at h
      exact (Sum.inr_ne_inl h).elim
    · rw [hj' _ hb, hj' _ hb'] at h
      exact congrArg Subtype.val (Sum.inr_injective h)
  · intro a b h
    by_cases hb : b ∈ Set.range l
    · obtain ⟨c, rfl⟩ := hb
      rw [hj] at h
      exact ⟨c, (Sum.inl_injective h).symm, rfl⟩
    · rw [hj' _ hb] at h
      exact (Sum.inl_ne_inr h).elim

/-- With the notation of `isLocalHomeomorph_of_isGluing`, `p` is locally injective at the points of
the first piece. -/
lemma exists_injOn_of_isGluing {A' B' C' T : Type*} [TopologicalSpace A']
    [TopologicalSpace B'] [TopologicalSpace C'] [TopologicalSpace T]
    {i : A → W} {j : B → W} {k : C → A} {l : C → B} (h : IsGluing i j k l)
    {i' : A' → T} {j' : B' → T} {k' : C' → A'} {l' : C' → B'} (h' : IsGluing i' j' k' l')
    {p : T → W} {a : A' → A} {b : B' → B} {c : C' → C} (ha : IsLocalHomeomorph a)
    (hb : IsLocalHomeomorph b) (hpa : ∀ x, p (i' x) = i (a x)) (hpb : ∀ y, p (j' y) = j (b y))
    (hlb : ∀ z, b (l' z) = l (c z))
    (ca : ∀ x z, a x = k z → ∃ z', k' z' = x ∧ c z' = z) (x : A') :
    ∃ O : Set T, IsOpen O ∧ i' x ∈ O ∧ O.InjOn p := by
  obtain ⟨U, hU, hxU, hiU⟩ := ha.isLocallyInjective x
  have inj1 : ∀ x₁ ∈ U, ∀ x₂ ∈ U, p (i' x₁) = p (i' x₂) → i' x₁ = i' x₂ :=
    fun x₁ h₁ x₂ h₂ e => by
      rw [hpa, hpa] at e
      rw [hiU h₁ h₂ (h.inj_left e)]
  by_cases hx : x ∈ Set.range k'
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨V, hV, hzV, hiV⟩ := hb.isLocallyInjective (l' z)
    have hO : IsOpen (k' ⁻¹' U ∩ l' ⁻¹' V) :=
      (hU.preimage h'.closed_left.continuous).inter (hV.preimage h'.closed_right.continuous)
    obtain ⟨U', hU', eU⟩ := h'.closed_left.isInducing.isOpen_iff.1 hO
    obtain ⟨V', hV', eV⟩ := h'.closed_right.isInducing.isOpen_iff.1 hO
    have e1 : k' ⁻¹' (U ∩ U') = k' ⁻¹' U ∩ l' ⁻¹' V := by
      rw [Set.preimage_inter, eU, ← Set.inter_assoc, Set.inter_self]
    have e2 : l' ⁻¹' (V ∩ V') = k' ⁻¹' U ∩ l' ⁻¹' V := by
      rw [Set.preimage_inter, eV, Set.inter_left_comm, Set.inter_self]
    have inj2 : ∀ x₁ ∈ U ∩ U', ∀ y ∈ V ∩ V', p (i' x₁) = p (j' y) → i' x₁ = j' y := by
      intro x₁ h₁ y hy e
      rw [hpa, hpb] at e
      obtain ⟨z₁, hz₁, hz₂⟩ := h.meet _ _ e
      obtain ⟨z', rfl, rfl⟩ := ca x₁ z₁ hz₁.symm
      have h3 : z' ∈ l' ⁻¹' (V ∩ V') := e2 ▸ e1 ▸ h₁
      rw [h'.comm, hiV h3.1 hy.1 ((hlb z').trans hz₂)]
    refine ⟨i' '' (U ∩ U') ∪ j' '' (V ∩ V'),
      h'.isOpen_union (hU.inter hU') (hV.inter hV') (e1.trans e2.symm), Or.inl ⟨_, ?_, rfl⟩, ?_⟩
    · exact (e1 ▸ ⟨hxU, hzV⟩ : z ∈ k' ⁻¹' (U ∩ U'))
    · rintro _ (⟨x₁, h₁, rfl⟩ | ⟨y₁, h₁, rfl⟩) _ (⟨x₂, h₂, rfl⟩ | ⟨y₂, h₂, rfl⟩) e
      · exact inj1 x₁ h₁.1 x₂ h₂.1 e
      · exact inj2 x₁ h₁ y₂ h₂ e
      · exact (inj2 x₂ h₂ y₁ h₁ e.symm).symm
      · rw [hpb, hpb] at e
        rw [hiV h₁.1 h₂.1 (h.inj_right e)]
  · have h0 : k' ⁻¹' (U \ Set.range k') = l' ⁻¹' ∅ := by
      ext z
      exact ⟨fun hz => hz.2 ⟨z, rfl⟩, False.elim⟩
    refine ⟨_, h'.isOpen_union (hU.sdiff h'.closed_left.isClosed_range) isOpen_empty h0,
      Or.inl ⟨x, ⟨hxU, hx⟩, rfl⟩, ?_⟩
    rintro _ (⟨x₁, h₁, rfl⟩ | ⟨y₁, h₁, rfl⟩) _ (⟨x₂, h₂, rfl⟩ | ⟨y₂, h₂, rfl⟩) e
    · exact inj1 x₁ h₁.1 x₂ h₂.1 e
    · exact h₂.elim
    · exact h₁.elim
    · exact h₁.elim

/-- A map `p : T → W` between spaces obtained by gluing is a local homeomorphism if the maps
induced on the pieces are, provided that the squares over `C` are cartesian. -/
lemma isLocalHomeomorph_of_isGluing {A' B' C' T : Type*} [TopologicalSpace A']
    [TopologicalSpace B'] [TopologicalSpace C'] [TopologicalSpace T]
    {i : A → W} {j : B → W} {k : C → A} {l : C → B} (h : IsGluing i j k l)
    {i' : A' → T} {j' : B' → T} {k' : C' → A'} {l' : C' → B'} (h' : IsGluing i' j' k' l')
    {p : T → W} {a : A' → A} {b : B' → B} {c : C' → C} (ha : IsLocalHomeomorph a)
    (hb : IsLocalHomeomorph b) (hpa : ∀ x, p (i' x) = i (a x)) (hpb : ∀ y, p (j' y) = j (b y))
    (hka : ∀ z, a (k' z) = k (c z)) (hlb : ∀ z, b (l' z) = l (c z))
    (ca : ∀ x z, a x = k z → ∃ z', k' z' = x ∧ c z' = z)
    (cb : ∀ y z, b y = l z → ∃ z', l' z' = y ∧ c z' = z) : IsLocalHomeomorph p := by
  have hp : Continuous p := h'.continuous_of_comp
    ((funext hpa : p ∘ i' = i ∘ a) ▸ h.continuous_left.comp ha.continuous)
    ((funext hpb : p ∘ j' = j ∘ b) ▸ h.symm.continuous_left.comp hb.continuous)
  have hopen : IsOpenMap p := fun O hO => by
    have h1 : i ⁻¹' (p '' O) = a '' (i' ⁻¹' O) := by
      ext x
      constructor
      · rintro ⟨t, ht, e⟩
        rcases h'.cover t with ⟨x', rfl⟩ | ⟨y, rfl⟩
        · exact ⟨x', ht, h.inj_left ((hpa x').symm.trans e)⟩
        · obtain ⟨z, rfl, hz⟩ := h.meet x (b y) (e.symm.trans (hpb y))
          obtain ⟨z', rfl, rfl⟩ := cb y z hz.symm
          refine ⟨k' z', ?_, hka z'⟩
          rw [Set.mem_preimage, h'.comm]
          exact ht
      · rintro ⟨x', hx', rfl⟩
        exact ⟨i' x', hx', hpa x'⟩
    have h2 : j ⁻¹' (p '' O) = b '' (j' ⁻¹' O) := by
      ext y
      constructor
      · rintro ⟨t, ht, e⟩
        rcases h'.cover t with ⟨x', rfl⟩ | ⟨y', rfl⟩
        · obtain ⟨z, hz, rfl⟩ := h.meet (a x') y ((hpa x').symm.trans e)
          obtain ⟨z', rfl, rfl⟩ := ca x' z hz.symm
          refine ⟨l' z', ?_, hlb z'⟩
          rw [Set.mem_preimage, ← h'.comm]
          exact ht
        · exact ⟨y', ht, h.inj_right ((hpb y').symm.trans e)⟩
      · rintro ⟨y', hy', rfl⟩
        exact ⟨j' y', hy', hpb y'⟩
    rw [h.isOpen_iff, h1, h2]
    exact ⟨ha.isOpenMap _ ((h'.isOpen_iff O).1 hO).1, hb.isOpenMap _ ((h'.isOpen_iff O).1 hO).2⟩
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun t => ?_
  obtain ⟨O, hO, htO, hi⟩ : ∃ O : Set T, IsOpen O ∧ t ∈ O ∧ O.InjOn p := by
    rcases h'.cover t with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact exists_injOn_of_isGluing h h' ha hb hpa hpb hlb ca x
    · exact exists_injOn_of_isGluing h.symm h'.symm hb ha hpb hpa hka cb y
  exact ⟨O, hO.mem_nhds htO, .of_continuous_injective_isOpenMap
    (hp.comp continuous_subtypeVal) hi.injective (hopen.domRestrict hO)⟩

end Gluing

/-! ## Étale spaces over a glued space -/

section Etale

variable {X Y Z W : TopCat.{u}} {k : Z ⟶ X} {l : Z ⟶ Y} {i : X ⟶ W} {j : Y ⟶ W}

/-- The base change of an embedding is an embedding. -/
lemma isEmbedding_pullSnd {f : X ⟶ Y} (hf : IsEmbedding f.hom) (E : Et Y) :
    IsEmbedding (pullSnd f E) := by
  refine ⟨?_, fun q q' e => pull_ext (hf.injective ?_) e⟩
  · refine .of_comp (continuous_pullSnd f E) (E.continuous_proj.prodMk continuous_id) ?_
    have h1 : IsInducing (fun q : X × E.Tot => (f.hom q.1, q.2)) :=
      hf.isInducing.prodMap .id
    have h2 := h1.comp (IsInducing.subtypeVal (t := {q : X × E.Tot | f.hom q.1 = E.proj q.2}))
    refine (congrArg IsInducing (funext fun q => ?_)).mp h2
    exact Prod.ext (pull_condition f E q) rfl
  · rw [pull_condition, pull_condition, e]

lemma range_pullSnd (f : X ⟶ Y) (E : Et Y) :
    Set.range (pullSnd f E) = E.proj ⁻¹' Set.range f.hom := by
  ext e
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨(pull f E).proj q, pull_condition f E q⟩
  · rintro ⟨x, hx⟩
    exact ⟨pullMk f E x e hx, rfl⟩

/-- The base change of a closed embedding is a closed embedding. -/
lemma isClosedEmbedding_pullSnd {f : X ⟶ Y} (hf : IsClosedEmbedding f.hom) (E : Et Y) :
    IsClosedEmbedding (pullSnd f E) :=
  ⟨isEmbedding_pullSnd hf.isEmbedding E,
    range_pullSnd f E ▸ hf.isClosed_range.preimage E.continuous_proj⟩

/-- The base change of an open embedding is an open embedding. -/
lemma isOpenEmbedding_pullSnd {f : X ⟶ Y} (hf : IsOpenEmbedding f.hom) (E : Et Y) :
    IsOpenEmbedding (pullSnd f E) :=
  ⟨isEmbedding_pullSnd hf.isEmbedding E,
    range_pullSnd f E ▸ hf.isOpen_range.preimage E.continuous_proj⟩

lemma restrict_condition (h : ∀ z, i.hom (k.hom z) = j.hom (l.hom z)) (E : Et W)
    (q : (pull k (pull i E)).Tot) :
    j.hom (l.hom ((pull k (pull i E)).proj q)) = E.proj (pullSnd i E (pullSnd k (pull i E) q)) := by
  rw [← h, pull_condition k, pull_condition i]

/-- The comparison of the restrictions to `Z` of the restrictions of `E` to `X` and `Y`. -/
def restrictHom (h : ∀ z, i.hom (k.hom z) = j.hom (l.hom z)) (E : Et W) :
    pull k (pull i E) ⟶ pull l (pull j E) :=
  Et.homMk (E := pull k (pull i E)) (E' := pull l (pull j E))
    (fun q => pullMk l (pull j E) ((pull k (pull i E)).proj q)
      (pullMk j E (l.hom ((pull k (pull i E)).proj q)) (pullSnd i E (pullSnd k (pull i E) q))
        (restrict_condition h E q)) rfl)
    (continuous_pullMk l (pull j E) (Et.continuous_proj _) (continuous_pullMk j E
      (l.hom.continuous.comp (Et.continuous_proj _))
      ((continuous_pullSnd i E).comp (continuous_pullSnd k _)) _) _) fun _ => rfl

lemma pullSnd_restrictHom (h : ∀ z, i.hom (k.hom z) = j.hom (l.hom z)) (E : Et W)
    (q : (pull k (pull i E)).Tot) :
    pullSnd j E (pullSnd l _ (Et.fn (restrictHom h E) q)) = pullSnd i E (pullSnd k _ q) := rfl

lemma isIso_restrictHom (h : ∀ z, i.hom (k.hom z) = j.hom (l.hom z)) (E : Et W) :
    IsIso (restrictHom h E) := by
  refine Et.isIso_of_bijective _ ⟨fun q q' e => ?_, fun q => ?_⟩
  · have e1 : (pull k (pull i E)).proj q = (pull k (pull i E)).proj q' :=
      congrArg (pull l (pull j E)).proj e
    refine pull_ext e1 (pull_ext ?_ ?_)
    · rw [← pull_condition k, ← pull_condition k, e1]
    · exact congrArg (fun q => pullSnd j E (pullSnd l _ q)) e
  · have h1 := pull_condition l _ q
    have h2 := pull_condition j E (pullSnd l _ q)
    refine ⟨pullMk k _ ((pull l (pull j E)).proj q) (pullMk i E (k.hom ((pull l _).proj q))
      (pullSnd j E (pullSnd l _ q)) (by rw [h, h1, h2])) rfl, ?_⟩
    exact pull_ext rfl (pull_ext h1 rfl)

/-- The functor sending an étale space over `W` to its restrictions to `X` and `Y`, with the
isomorphism between the restrictions of these to `Z`. -/
def restrictFunctor (h : ∀ z, i.hom (k.hom z) = j.hom (l.hom z)) :
    Et W ⥤ CategoricalPullback (pullFunctor k) (pullFunctor l) where
  obj E := ⟨pull i E, pull j E,
    @asIso (Et Z) _ (pull k (pull i E)) (pull l (pull j E)) (restrictHom h E)
      (isIso_restrictHom h E)⟩
  map f := ⟨pullMap i f, pullMap j f, rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An étale space over `W` is obtained by gluing its restrictions to `X` and `Y`. -/
lemma isGluing_restrict (h : IsGluing i.hom j.hom k.hom l.hom) (E : Et W) :
    IsGluing (pullSnd i E) (pullSnd j E) (pullSnd k (pull i E))
      (pullSnd l (pull j E) ∘ Et.fn (restrictHom h.comm E)) := by
  refine .of_isClosedEmbedding (isClosedEmbedding_pullSnd h.isClosedEmbedding_left E)
    (isClosedEmbedding_pullSnd h.symm.isClosedEmbedding_left E)
    (isClosedEmbedding_pullSnd h.closed_left _) (fun _ => rfl) (fun e => ?_) fun a b e => ?_
  · refine (h.cover (E.proj e)).imp ?_ ?_
    · rintro ⟨x, hx⟩
      exact ⟨pullMk i E x e hx, rfl⟩
    · rintro ⟨y, hy⟩
      exact ⟨pullMk j E y e hy, rfl⟩
  · have e1 : i.hom ((pull i E).proj a) = j.hom ((pull j E).proj b) := by
      rw [pull_condition, pull_condition, e]
    obtain ⟨z, hz, hz'⟩ := h.meet _ _ e1
    exact ⟨pullMk k _ z a hz, rfl, pull_ext hz' e⟩

lemma restrictFunctor_faithful (h : IsGluing i.hom j.hom k.hom l.hom) :
    (restrictFunctor h.comm).Faithful where
  map_injective {E E'} f g e := Et.hom_ext fun x => by
    rcases (isGluing_restrict h E).cover x with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact congrArg (fun m : pull i E ⟶ pull i E' => pullSnd i E' (Et.fn m q))
        (congrArg CategoricalPullback.Hom.fst e)
    · exact congrArg (fun m : pull j E ⟶ pull j E' => pullSnd j E' (Et.fn m q))
        (congrArg CategoricalPullback.Hom.snd e)

lemma restrictFunctor_full (h : IsGluing i.hom j.hom k.hom l.hom) :
    (restrictFunctor h.comm).Full where
  map_surjective {E E'} f := by
    let a : pull i E ⟶ pull i E' := f.fst
    let b : pull j E ⟶ pull j E' := f.snd
    have hE := isGluing_restrict h E
    have hab : ∀ c, pullSnd i E' (Et.fn a (pullSnd k _ c)) =
        pullSnd j E' (Et.fn b ((pullSnd l _ ∘ Et.fn (restrictHom h.comm E)) c)) := fun c =>
      congrArg (fun m : pull k (pull i E) ⟶ pull l (pull j E') =>
        pullSnd j E' (pullSnd l _ (Et.fn m c))) f.w
    let g := hE.desc (fun q => pullSnd i E' (Et.fn a q)) fun q => pullSnd j E' (Et.fn b q)
    have g1 : ∀ q, g (pullSnd i E q) = pullSnd i E' (Et.fn a q) := hE.desc_left _ _
    have g2 : ∀ q, g (pullSnd j E q) = pullSnd j E' (Et.fn b q) := hE.desc_right _ _ hab
    refine ⟨Et.homMk g (hE.continuous_of_comp ?_ ?_) fun e => ?_, ?_⟩
    · exact (funext g1 : g ∘ pullSnd i E = _) ▸
        (continuous_pullSnd _ _).comp (Et.continuous_fn a)
    · exact (funext g2 : g ∘ pullSnd j E = _) ▸
        (continuous_pullSnd _ _).comp (Et.continuous_fn b)
    · rcases hE.cover e with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [g1, ← pull_condition, ← pull_condition, Et.proj_fn]
      · rw [g2, ← pull_condition, ← pull_condition, Et.proj_fn]
    · refine CategoricalPullback.hom_ext ?_ ?_
      · exact Et.hom_ext (E := pull i E) (E' := pull i E') (g := a) fun q =>
          pull_ext (Et.proj_fn a q).symm (g1 q)
      · exact Et.hom_ext (E := pull j E) (E' := pull j E') (g := b) fun q =>
          pull_ext (Et.proj_fn b q).symm (g2 q)

lemma restrictFunctor_essSurj (h : IsGluing i.hom j.hom k.hom l.hom) :
    (restrictFunctor h.comm).EssSurj where
  mem_essImage P := by
    obtain ⟨E₁, E₂, φ⟩ := P
    change pull k E₁ ≅ pull l E₂ at φ
    have hφ : Function.Bijective (Et.fn φ.hom) := (Et.isIso_iff_bijective φ.hom).1 inferInstance
    have hφ' : IsClosedEmbedding (Et.fn φ.hom) :=
      ((Et.isLocalHomeomorph_fn φ.hom).toHomeomorphOfBijective hφ).isClosedEmbedding
    obtain ⟨T, _, a, b, hT⟩ := exists_isGluing (isClosedEmbedding_pullSnd h.closed_left E₁)
      ((isClosedEmbedding_pullSnd h.closed_right E₂).comp hφ')
    let p : T → W := hT.desc (fun e => i.hom (E₁.proj e)) fun e => j.hom (E₂.proj e)
    have p1 : ∀ e, p (a e) = i.hom (E₁.proj e) := hT.desc_left _ _
    have hz (q) : E₂.proj (pullSnd l E₂ (Et.fn φ.hom q)) = l.hom ((pull k E₁).proj q) := by
      rw [← pull_condition, Et.proj_fn]
    have p2 : ∀ e, p (b e) = j.hom (E₂.proj e) := hT.desc_right _ _ fun q => by
      rw [← pull_condition k, h.comm]
      exact congrArg _ (hz q).symm
    have hp : IsLocalHomeomorph p := isLocalHomeomorph_of_isGluing (c := (pull k E₁).proj) h hT
      E₁.isLocalHomeomorph E₂.isLocalHomeomorph p1 p2 (fun q => (pull_condition k E₁ q).symm) hz
      (fun e z he => ⟨pullMk k E₁ z e he.symm, rfl, rfl⟩) fun e z he => by
        obtain ⟨q, hq⟩ := hφ.2 (pullMk l E₂ z e he.symm)
        refine ⟨q, congrArg (pullSnd l E₂) hq, ?_⟩
        rw [← Et.proj_fn φ.hom, hq]
        rfl
    let E : Et W := Et.mk p hp
    let u : E₁ ⟶ pull i E := Et.homMk (fun e => pullMk i E (E₁.proj e) (a e) (p1 e).symm)
      (continuous_pullMk _ _ E₁.continuous_proj hT.continuous_left _) fun _ => rfl
    let v : E₂ ⟶ pull j E := Et.homMk (fun e => pullMk j E (E₂.proj e) (b e) (p2 e).symm)
      (continuous_pullMk _ _ E₂.continuous_proj hT.symm.continuous_left _) fun _ => rfl
    have hu : IsIso u := by
      refine Et.isIso_of_bijective _ ⟨fun x y e => hT.inj_left (congrArg (pullSnd i E) e),
        fun q => ?_⟩
      have hq := pull_condition i E q
      rcases hT.cover (pullSnd i E q) with ⟨x, hx⟩ | ⟨y, hy⟩
      · refine ⟨x, pull_ext (h.inj_left ?_) hx⟩
        rw [hq, ← hx]
        exact (p1 x).symm
      · have h1 : i.hom ((pull i E).proj q) = j.hom (E₂.proj y) := by
          rw [hq, ← hy]
          exact p2 y
        obtain ⟨z, hz1, hz2⟩ := h.meet _ _ h1
        obtain ⟨q', hq'⟩ := hφ.2 (pullMk l E₂ z y hz2)
        have h2 : a (pullSnd k E₁ q') = pullSnd i E q := by
          rw [hT.comm, ← hy]
          exact congrArg (fun x => b (pullSnd l E₂ x)) hq'
        refine ⟨pullSnd k E₁ q', pull_ext (h.inj_left ?_) h2⟩
        rw [hq, ← h2]
        exact (p1 _).symm
    have hv : IsIso v := by
      refine Et.isIso_of_bijective _ ⟨fun x y e => hT.inj_right (congrArg (pullSnd j E) e),
        fun q => ?_⟩
      have hq := pull_condition j E q
      rcases hT.cover (pullSnd j E q) with ⟨x, hx⟩ | ⟨y, hy⟩
      · have h1 : i.hom (E₁.proj x) = j.hom ((pull j E).proj q) := by
          rw [hq, ← hx]
          exact (p1 x).symm
        obtain ⟨z, hz1, hz2⟩ := h.meet _ _ h1
        have h2 : b (pullSnd l E₂ (Et.fn φ.hom (pullMk k E₁ z x hz1))) = pullSnd j E q :=
          (hT.comm _).symm.trans hx
        refine ⟨_, pull_ext (h.inj_right ?_) h2⟩
        rw [hq, ← h2]
        exact (p2 _).symm
      · refine ⟨y, pull_ext (h.inj_right ?_) hy⟩
        rw [hq, ← hy]
        exact (p2 y).symm
    refine ⟨E, ⟨(CategoricalPullback.mkIso (F := pullFunctor k) (G := pullFunctor l)
      (x := ⟨E₁, E₂, φ⟩) (y := (restrictFunctor h.comm).obj E) (@asIso _ _ _ _ u hu)
      (@asIso _ _ _ _ v hv) ?_).symm⟩⟩
    refine Et.hom_ext (E := pull k E₁) (E' := pull l (pull j E)) fun q => ?_
    exact pull_ext (Et.proj_fn φ.hom q).symm (pull_ext (hz q).symm (hT.comm q))

/-- A space obtained by gluing `X` and `Y` along `Z` is the amalgamated sum `X ∪_Z Y` in the
category of topological spaces. -/
lemma isPushout_of_isGluing (h : IsGluing i.hom j.hom k.hom l.hom) : IsPushout k l i j :=
  ⟨⟨TopCat.hom_ext (ContinuousMap.ext h.comm)⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => TopCat.ofHom ⟨h.desc s.inl.hom s.inr.hom, h.continuous_desc s.inl.hom.continuous
      s.inr.hom.continuous (ConcreteCategory.congr_hom s.condition)⟩)
    (fun s => TopCat.hom_ext (ContinuousMap.ext (h.desc_left _ _)))
    (fun s => TopCat.hom_ext (ContinuousMap.ext
      (h.desc_right _ _ (ConcreteCategory.congr_hom s.condition))))
    fun s m h1 h2 => TopCat.hom_ext (ContinuousMap.ext fun w => by
      rcases h.cover w with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact (ConcreteCategory.congr_hom h1 x).trans (h.desc_left _ _ x).symm
      · exact (ConcreteCategory.congr_hom h2 y).trans
          (h.desc_right _ _ (ConcreteCategory.congr_hom s.condition) y).symm)⟩⟩

/-- URU5jgTvjhU-28203 (7:50:03) [prop] If `W = X ∪_Z Y` is obtained by gluing `X` and `Y` along a
subspace `Z` closed in `X` and in `Y`, then `Sh(X ∪_Z Y)` is the 2-fibre product of `Sh(X)` and
`Sh(Y)` over `Sh(Z)`: an étale space over `W` amounts to étale spaces over `X` and over `Y` with an
isomorphism between their restrictions to `Z`. -/
@[buffalo "URU5jgTvjhU-28203"]
theorem restrictFunctor_isEquivalence (h : IsGluing i.hom j.hom k.hom l.hom) :
    (restrictFunctor h.comm).IsEquivalence where
  faithful := restrictFunctor_faithful h
  full := restrictFunctor_full h
  essSurj := restrictFunctor_essSurj h

/-- The equivalence of `restrictFunctor_isEquivalence`. -/
def gluingEquiv (h : IsGluing i.hom j.hom k.hom l.hom) :
    Et W ≌ CategoricalPullback (pullFunctor k) (pullFunctor l) :=
  have := restrictFunctor_isEquivalence h
  (restrictFunctor h.comm).asEquivalence

end Etale

/-! ## Étale spaces over a sum -/

section Sum

variable {ι : Type u} (X : ι → TopCat.{u})

/-- The sum of the spaces `X_i`. -/
abbrev sumTop : TopCat.{u} := TopCat.of (Σ i, X i)

/-- The inclusion of `X_i` in the sum. -/
def sumIncl (i : ι) : X i ⟶ sumTop X := 
  TopCat.ofHom (X := X i) (Y := Σ i, X i)
    (ContinuousMap.sigmaMk (X := fun i => X i) i)

/-- The functor sending an étale space over `∐ X_i` to the family of its restrictions. -/
def sumFunctor : Et (sumTop X) ⥤ ∀ i, Et (X i) := Functor.pi' fun i => pullFunctor (sumIncl X i)

/-- URU5jgTvjhU-28139 (7:48:59) [prop] `Sh(∐ X_i) ≃ ∏ Sh(X_i)`: restriction to the `X_i` is an
equivalence from the category of the étale spaces over the sum to the product of the categories of
the étale spaces over the `X_i`. -/
@[buffalo "URU5jgTvjhU-28139"]
theorem sumFunctor_isEquivalence : (sumFunctor X).IsEquivalence where
  faithful := ⟨fun {E E'} f g h => Et.hom_ext fun e =>
    congrArg (fun m : pull (sumIncl X (E.proj e).1) E ⟶ pull (sumIncl X (E.proj e).1) E' =>
      pullSnd _ E' (Et.fn m (pullMk _ E (E.proj e).2 e rfl))) (congrFun h (E.proj e).1)⟩
  full := ⟨fun {E E'} f => by
    let a (i : ι) : pull (sumIncl X i) E ⟶ pull (sumIncl X i) E' := f i
    let g (e : E.Tot) : E'.Tot :=
      pullSnd _ E' (Et.fn (a (E.proj e).1) (pullMk _ E (E.proj e).2 e rfl))
    have hg (i : ι) (q : (pull (sumIncl X i) E).Tot) :
        g (pullSnd _ E q) = pullSnd _ E' (Et.fn (a i) q) := by
      have key : ∀ (y : Σ i, X i) (h : y = E.proj (pullSnd _ E q)),
          (⟨i, (pull (sumIncl X i) E).proj q⟩ : Σ i, X i) = y →
          pullSnd _ E' (Et.fn (a y.1) (pullMk _ E y.2 (pullSnd _ E q) h)) =
            pullSnd _ E' (Et.fn (a i) q) := by
        rintro _ h rfl
        rfl
      exact key _ rfl (pull_condition _ E q)
    refine ⟨Et.homMk g (continuous_iff_continuousAt.2 fun e => ?_) fun e => ?_, ?_⟩
    · refine ((isOpenEmbedding_pullSnd (f := sumIncl X (E.proj e).1) .sigmaMk E).continuousAt_iff
        (x := pullMk _ E (E.proj e).2 e rfl)).1 (Continuous.continuousAt ?_)
      exact (funext (hg _) : g ∘ pullSnd (sumIncl X (E.proj e).1) E = _) ▸
        (continuous_pullSnd _ _).comp (Et.continuous_fn (a _))
    · exact (pull_condition _ E' _).symm.trans (congrArg _ (Et.proj_fn (a _) _))
    · exact funext fun i => Et.hom_ext (E := pull (sumIncl X i) E) (E' := pull (sumIncl X i) E')
        (g := a i) fun q => pull_ext (Et.proj_fn (a i) q).symm (hg i q)⟩
  essSurj := ⟨fun E => by
    let T : Et (sumTop X) := Et.mk (X := sumTop X) (E := Σ i, (E i).Tot)
      (fun x => ⟨x.1, (E x.1).proj x.2⟩)
      (sigma_isLocalHomeomorph (B := sumTop X) (fun i e => (⟨i, (E i).proj e⟩ : Σ i, X i)) fun i =>
        IsOpenEmbedding.sigmaMk.isLocalHomeomorph.comp (E i).isLocalHomeomorph)
    let u (i : ι) : E i ⟶ pull (sumIncl X i) T :=
      Et.homMk (fun e => pullMk (sumIncl X i) T ((E i).proj e) (⟨i, e⟩ : Σ i, (E i).Tot) rfl)
        (continuous_pullMk _ T (E i).continuous_proj
          (continuous_sigmaMk (σ := fun i => (E i).Tot)) _) fun _ => rfl
    have hu (i : ι) : IsIso (u i) := by
      refine Et.isIso_of_bijective _ ⟨fun e e' h => ?_, fun q => ?_⟩
      · exact sigma_mk_injective (β := fun i => (E i).Tot)
          (congrArg (pullSnd (sumIncl X i) T) h)
      · obtain ⟨⟨x, ⟨i', e⟩⟩, h⟩ := q
        obtain rfl : i = i' := congrArg Sigma.fst h
        obtain rfl : x = (E i).proj e := sigma_mk_injective (β := fun i => X i) h
        exact ⟨e, rfl⟩
    exact ⟨T, ⟨⟨fun i => @inv _ _ _ _ (u i) (hu i), fun i => u i,
      funext fun i => @IsIso.inv_hom_id _ _ _ _ (u i) (hu i),
      funext fun i => @IsIso.hom_inv_id _ _ _ _ (u i) (hu i)⟩⟩⟩⟩

end Sum

end Buffalo.Topos.Etale
