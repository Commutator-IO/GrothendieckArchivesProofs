/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposGiraudConverse
public import Buffalo.CategoryTheory.ToposPart03b
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Topos.Sheaf
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs
import Grothendieck.Attr

/-!
# Buffalo, topos theory: Grothendieck topoi and elementary topoi

An elementary topos is a category with finite limits, internal `Hom` and a subobject classifier. We
prove that the topoi, in the sense of Giraud's axioms, are exactly the elementary topoi with small
coproducts and a small separating family (`isGiraudTopos_iff_elementary`).

For the converse, a morphism `φ : X ⟶ Ω` is treated as a predicate on the points `t : T ⟶ X`
(`Holds φ t`). The predicates are stable under implication, universal quantification and small
conjunctions. It follows that a family of morphisms to `T` which is contained in no proper subobject
has this property after any base change (`Extremal.stable`), and that it is an effective epimorphic
family (`Extremal.glue`). Giraud's axioms for the coproducts and the equivalence relations are
deduced from this.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 10:00:55
-/

@[expose] public section

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace Buffalo.Topos.Elementary

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

/-! ## Predicates -/

section Predicates

variable {E : Type u} [Category.{v} E] (𝒞 : Subobject.Classifier E)

/-- The predicate which is always true. -/
def tr (X : E) : X ⟶ 𝒞.Ω := 𝒞.χ₀ X ≫ 𝒞.truth

variable {𝒞}

lemma comp_tr {X Y : E} (f : X ⟶ Y) : f ≫ tr 𝒞 Y = tr 𝒞 X := by
  rw [tr, tr, ← Category.assoc]
  exact congrArg (· ≫ 𝒞.truth) (Subsingleton.elim _ _)

/-- The predicate `φ` on `X` holds at the point `t`. -/
def Holds {X T : E} (φ : X ⟶ 𝒞.Ω) (t : T ⟶ X) : Prop := t ≫ φ = tr 𝒞 T

lemma Holds.comp {X T T' : E} {φ : X ⟶ 𝒞.Ω} {t : T ⟶ X} (h : Holds φ t) (s : T' ⟶ T) :
    Holds φ (s ≫ t) := by
  rw [Holds, Category.assoc, h, comp_tr]

lemma holds_comp {X Y T : E} (f : X ⟶ Y) (φ : Y ⟶ 𝒞.Ω) (t : T ⟶ X) :
    Holds (f ≫ φ) t ↔ Holds φ (t ≫ f) := by rw [Holds, Holds, Category.assoc]

variable (𝒞) in
/-- A monomorphism defines a predicate. -/
lemma exists_pred {U X : E} (m : U ⟶ X) [Mono m] :
    ∃ φ : X ⟶ 𝒞.Ω, ∀ {T : E} (t : T ⟶ X), Holds φ t ↔ ∃ u, u ≫ m = t :=
  ⟨𝒞.χ m, fun {T} t => ⟨fun h => ⟨(𝒞.isPullback m).lift t (𝒞.χ₀ T) h,
    (𝒞.isPullback m).lift_fst _ _ _⟩,
    fun ⟨u, hu⟩ => by
      rw [Holds, ← hu, Category.assoc, (𝒞.isPullback m).w, ← Category.assoc, tr]
      exact congrArg (· ≫ 𝒞.truth) (Subsingleton.elim _ _)⟩⟩

variable [HasFiniteLimits E]

/-- A predicate defines a subobject. -/
lemma exists_mono {X : E} (φ : X ⟶ 𝒞.Ω) :
    ∃ (U : E) (m : U ⟶ X), Mono m ∧ ∀ {T : E} (t : T ⟶ X), Holds φ t ↔ ∃ u, u ≫ m = t :=
  ⟨_, equalizer.ι φ (tr 𝒞 X), inferInstance, fun t =>
    ⟨fun h => ⟨equalizer.lift t (h.trans (comp_tr t).symm), equalizer.lift_ι _ _⟩, fun ⟨u, hu⟩ => by
      rw [Holds, ← hu, Category.assoc, equalizer.condition, ← Category.assoc, comp_tr]⟩⟩

variable (𝒞) in
/-- The predicate `a(t) = b(t)`. -/
lemma exists_eq {X Z : E} (a b : X ⟶ Z) :
    ∃ φ : X ⟶ 𝒞.Ω, ∀ {T : E} (t : T ⟶ X), Holds φ t ↔ t ≫ a = t ≫ b := by
  obtain ⟨φ, hφ⟩ := exists_pred 𝒞 (equalizer.ι a b)
  exact ⟨φ, fun t => (hφ t).trans ⟨fun ⟨u, hu⟩ => by
    rw [← hu, Category.assoc, Category.assoc, equalizer.condition], fun h =>
      ⟨equalizer.lift t h, equalizer.lift_ι _ _⟩⟩⟩

/-- Two predicates which hold at the same points are equal. -/
lemma pred_ext {X : E} {φ ψ : X ⟶ 𝒞.Ω} (h : ∀ {T : E} (t : T ⟶ X), Holds φ t ↔ Holds ψ t) :
    φ = ψ := by
  have key : ∀ (φ : X ⟶ 𝒞.Ω) {U : E} (m : U ⟶ X) [Mono m],
      (∀ {T : E} (t : T ⟶ X), Holds φ t ↔ ∃ u, u ≫ m = t) → φ = 𝒞.χ m := fun φ U m _ hm => by
    have h0 : ∀ s : PullbackCone φ 𝒞.truth, Holds φ s.fst := fun s => by
      rw [Holds, s.condition, tr]
      exact congrArg (· ≫ 𝒞.truth) (Subsingleton.elim _ _)
    refine 𝒞.uniq m (χ₀' := 𝒞.χ₀ U) ⟨⟨(hm m).2 ⟨𝟙 _, Category.id_comp _⟩⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s => ((hm s.fst).1 (h0 s)).choose) (fun s =>
        ((hm s.fst).1 (h0 s)).choose_spec) (fun s => Subsingleton.elim _ _) fun s k h₁ _ => ?_⟩⟩
    rw [← cancel_mono m, h₁]
    exact (((hm s.fst).1 (h0 s)).choose_spec).symm
  obtain ⟨U, m, _, hm⟩ := exists_mono φ
  rw [key φ m hm, key ψ m fun t => (h t).symm.trans (hm t)]

omit [HasFiniteLimits E] in
lemma eq_tr {X : E} {φ : X ⟶ 𝒞.Ω} (h : Holds φ (𝟙 X)) : φ = tr 𝒞 X :=
  (Category.id_comp φ).symm.trans h

/-- The implication of two predicates. -/
lemma exists_imp {X : E} (φ ψ : X ⟶ 𝒞.Ω) : ∃ θ : X ⟶ 𝒞.Ω, ∀ {T : E} (t : T ⟶ X),
    Holds θ t ↔ ∀ {T' : E} (s : T' ⟶ T), Holds φ (s ≫ t) → Holds ψ (s ≫ t) := by
  obtain ⟨U, m, _, hm⟩ := exists_mono φ
  obtain ⟨α, hα⟩ := exists_pred 𝒞 (equalizer.ι (m ≫ ψ) (tr 𝒞 U) ≫ m)
  have hα' : ∀ {T : E} (t : T ⟶ X), Holds α t ↔ Holds φ t ∧ Holds ψ t := fun t => by
    rw [hα]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨(hm t).2 ⟨u ≫ equalizer.ι _ _, by rw [Category.assoc, hu]⟩, ?_⟩
      rw [← hu, Holds, Category.assoc, Category.assoc, equalizer.condition, comp_tr, comp_tr]
    · rintro ⟨h1, h2⟩
      obtain ⟨u, hu⟩ := (hm t).1 h1
      refine ⟨equalizer.lift u ?_, by rw [equalizer.lift_ι_assoc, hu]⟩
      rw [← Category.assoc, hu, h2, comp_tr]
  obtain ⟨θ, hθ⟩ := exists_eq 𝒞 α φ
  refine ⟨θ, fun t => (hθ t).trans ⟨fun h T' s hs => ?_, fun h => pred_ext fun s => ?_⟩⟩
  · refine ((hα' (s ≫ t)).1 ?_).2
    rw [Holds, Category.assoc, h, ← Category.assoc]
    exact hs
  · rw [holds_comp, holds_comp, hα']
    exact ⟨fun k => k.1, fun k => ⟨k, h s k⟩⟩

variable [CartesianMonoidalCategory E] [MonoidalClosed E]

omit [HasFiniteLimits E] in
lemma curry_comp_eq {A X Y T : E} (f g : A ⊗ X ⟶ Y) (t : T ⟶ X) :
    t ≫ MonoidalClosed.curry f = t ≫ MonoidalClosed.curry g ↔ A ◁ t ≫ f = A ◁ t ≫ g := by
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
  exact MonoidalClosed.curry_injective.eq_iff

/-- The universal quantification of a predicate on `A × X`. -/
lemma exists_forall {A X : E} (φ : A ⊗ X ⟶ 𝒞.Ω) : ∃ θ : X ⟶ 𝒞.Ω, ∀ {T : E} (t : T ⟶ X),
    Holds θ t ↔ ∀ {T' : E} (a : T' ⟶ A) (s : T' ⟶ T), Holds φ (lift a (s ≫ t)) := by
  obtain ⟨θ, hθ⟩ := exists_eq 𝒞 (MonoidalClosed.curry φ) (MonoidalClosed.curry (tr 𝒞 _))
  refine ⟨θ, fun {T} t => (hθ t).trans ((curry_comp_eq _ _ t).trans
    ⟨fun h T' a s => ?_, fun h => ?_⟩)⟩
  · have h1 := congrArg (lift a s ≫ ·) h
    simp only [lift_whiskerLeft_assoc, comp_tr] at h1
    exact h1
  · rw [comp_tr]
    have h1 := h (fst A T) (snd A T)
    rwa [show lift (fst A T) (snd A T ≫ t) = A ◁ t by ext <;> simp] at h1

/-- The conjunction of a small family of predicates. -/
lemma exists_all [HasCoproducts.{v} E] {ι : Type v} {X : E} (φ : ι → (X ⟶ 𝒞.Ω)) :
    ∃ θ : X ⟶ 𝒞.Ω, ∀ {T : E} (t : T ⟶ X), Holds θ t ↔ ∀ i, Holds (φ i) t := by
  obtain ⟨K, k, hK'⟩ : ∃ (K : E) (k : ι → (𝟙_ E ⟶ K)), ∀ T : E, Nonempty (IsColimit
      (Cofan.mk ((tensorLeft T).obj K) fun i : ι => (tensorLeft T).map (k i))) :=
    ⟨∐ fun _ : ι => 𝟙_ E, fun i => Sigma.ι (fun _ : ι => 𝟙_ E) i, fun T =>
      ⟨isColimitCofanMkObjOfIsColimit (tensorLeft T) _ _ (coproductIsCoproduct _)⟩⟩
  have hK := fun T => (hK' T).some
  let Ψ : (tensorLeft X).obj K ⟶ 𝒞.Ω := Cofan.IsColimit.desc (hK X) fun i => fst X (𝟙_ E) ≫ φ i
  have hΨ : ∀ i, X ◁ k i ≫ Ψ = fst X (𝟙_ E) ≫ φ i := fun i =>
    Cofan.IsColimit.fac (hK X) _ i
  obtain ⟨θ, hθ⟩ := exists_forall (lift (snd K X) (fst K X) ≫ Ψ)
  refine ⟨θ, fun {T} t => (hθ t).trans ⟨fun h i => ?_, fun h T' a s => ?_⟩⟩
  · have h1 := h (toUnit T ≫ k i) (𝟙 T)
    rw [holds_comp, Category.id_comp] at h1
    have h2 : lift (toUnit T ≫ k i) t ≫ lift (snd K X) (fst K X) =
        lift t (toUnit T) ≫ X ◁ k i := by ext <;> simp
    rw [h2, Holds, Category.assoc, hΨ, lift_fst_assoc] at h1
    exact h1
  · have h1 : (t ▷ K) ≫ Ψ = tr 𝒞 _ := Cofan.IsColimit.hom_ext (hK T) _ _ fun i => by
      change T ◁ k i ≫ t ▷ K ≫ Ψ = T ◁ k i ≫ tr 𝒞 _
      rw [whisker_exchange_assoc, hΨ, whiskerRight_fst_assoc, h i, comp_tr, comp_tr]
    rw [holds_comp]
    have h2 : lift a (s ≫ t) ≫ lift (snd K X) (fst K X) = lift s a ≫ t ▷ K := by ext <;> simp
    rw [h2, Holds, Category.assoc, h1, comp_tr]

/-! ## Extremal families -/

variable (𝒞) in
/-- A family of morphisms to `T` which is contained in no proper subobject. -/
def Extremal {κ : Type*} {Y : κ → E} {T : E} (c : ∀ j, Y j ⟶ T) : Prop :=
  ∀ φ : T ⟶ 𝒞.Ω, (∀ j, Holds φ (c j)) → φ = tr 𝒞 T

variable {κ : Type*} {Y : κ → E} {T : E} {c : ∀ j, Y j ⟶ T}

/-- An extremal family is so after any base change. -/
lemma Extremal.stable (hc : Extremal 𝒞 c) {T' : E} (s : T' ⟶ T) (φ : T' ⟶ 𝒞.Ω)
    (h : ∀ j {Z : E} (z : Z ⟶ T') (y : Z ⟶ Y j), z ≫ s = y ≫ c j → Holds φ z) :
    φ = tr 𝒞 T' := by
  have hm : Mono (lift (𝟙 T') s) := ⟨fun a b hab => by
    simpa using congrArg (· ≫ fst _ _) hab⟩
  obtain ⟨γ, hγ⟩ := exists_pred 𝒞 (lift (𝟙 T') s)
  have hγ' : ∀ {Z : E} (z : Z ⟶ T') (t : Z ⟶ T), Holds γ (lift z t) ↔ z ≫ s = t := fun z t => by
    rw [hγ]
    constructor
    · rintro ⟨u, hu⟩
      rw [comp_lift, Category.comp_id] at hu
      have h1 := congrArg (· ≫ fst _ _) hu
      have h2 := congrArg (· ≫ snd _ _) hu
      simp only [lift_fst, lift_snd] at h1 h2
      rw [← h1, h2]
    · rintro rfl
      exact ⟨z, by rw [comp_lift, Category.comp_id]⟩
  obtain ⟨α, hα⟩ := exists_imp γ (fst T' T ≫ φ)
  obtain ⟨ψ, hψ⟩ := exists_forall α
  have h1 : ψ = tr 𝒞 T := hc ψ fun j => (hψ _).2 fun {Z} a z => (hα _).2 fun {Z'} w hw => by
    rw [comp_lift, hγ'] at hw
    rw [holds_comp, comp_lift, lift_fst]
    exact h j (w ≫ a) (w ≫ z) (by rw [hw, Category.assoc])
  have h2 : Holds ψ s := by rw [h1]; exact comp_tr s
  have h3 := (hα _).1 ((hψ s).1 h2 (𝟙 T') (𝟙 T')) (𝟙 T') (by
    rw [comp_lift, hγ']; simp)
  rw [holds_comp] at h3
  refine eq_tr ?_
  simpa using h3

omit [CartesianMonoidalCategory E] [MonoidalClosed E] in
/-- Two morphisms which agree on an extremal family are equal. -/
lemma Extremal.hom_ext (hc : Extremal 𝒞 c) {Z : E} {a b : T ⟶ Z}
    (h : ∀ j, c j ≫ a = c j ≫ b) : a = b := by
  obtain ⟨φ, hφ⟩ := exists_eq 𝒞 a b
  have h1 := (hφ (𝟙 T)).1 (by rw [hc φ fun j => (hφ _).2 (h j)]; exact comp_tr _)
  simpa using h1

variable (𝒞) in
/-- The image of a family of morphisms. -/
lemma exists_image [HasCoproducts.{v} E] {B : E} (f : ∀ j, Y j ⟶ B) :
    ∃ (G : E) (m : G ⟶ B) (e : ∀ j, Y j ⟶ G), Mono m ∧ (∀ j, e j ≫ m = f j) ∧ Extremal 𝒞 e := by
  obtain ⟨ψ, hψ⟩ := exists_all (fun φ : {φ : B ⟶ 𝒞.Ω // ∀ j, Holds φ (f j)} => φ.val)
  obtain ⟨G, m, hm, h⟩ := exists_mono ψ
  choose e he using fun j => (h (f j)).1 ((hψ _).2 fun φ => φ.property j)
  refine ⟨G, m, e, hm, he, fun φ hφ => ?_⟩
  obtain ⟨U, i, _, hi⟩ := exists_mono φ
  obtain ⟨χ, hχ⟩ := exists_pred 𝒞 (i ≫ m)
  have h1 : Holds χ m := (hψ m).1 ((h m).2 ⟨𝟙 _, Category.id_comp _⟩) ⟨χ, fun j => by
    obtain ⟨u, hu⟩ := (hi (e j)).1 (hφ j)
    exact (hχ _).2 ⟨u, by rw [← Category.assoc, hu, he]⟩⟩
  obtain ⟨u, hu⟩ := (hχ m).1 h1
  refine eq_tr ((hi _).2 ⟨u, ?_⟩)
  rw [← cancel_mono m, Category.assoc, hu, Category.id_comp]

/-- An extremal family is effective epimorphic: the compatible families of morphisms glue. -/
lemma Extremal.glue [HasCoproducts.{v} E] (hc : Extremal 𝒞 c) {Z : E} (g : ∀ j, Y j ⟶ Z)
    (hg : ∀ j k {W : E} (y : W ⟶ Y j) (y' : W ⟶ Y k), y ≫ c j = y' ≫ c k →
      y ≫ g j = y' ≫ g k) : ∃ a : T ⟶ Z, ∀ j, c j ≫ a = g j := by
  obtain ⟨G, m, e, hm, he, hex⟩ := exists_image 𝒞 fun j => lift (c j) (g j)
  have he1 : ∀ j, e j ≫ m ≫ fst T Z = c j := fun j => by rw [← Category.assoc, he, lift_fst]
  have hp : Mono (m ≫ fst T Z) := ⟨fun {W} u w huw => by
    obtain ⟨φ, hφ⟩ := exists_eq 𝒞 u w
    have h1 : φ = tr 𝒞 W := hex.stable u φ fun j V z y hy => by
      refine (holds_comp z φ (𝟙 V)).1 ?_ |> fun h => by rwa [Category.id_comp] at h
      have h2 : z ≫ φ = tr 𝒞 V := hex.stable (z ≫ w) (z ≫ φ) fun k V' z' y' hy' => by
        rw [holds_comp, hφ, ← cancel_mono m]
        have h3 : (z' ≫ y) ≫ c j = y' ≫ c k := by
          rw [← he1 j, ← he1 k, Category.assoc, ← Category.assoc y, ← hy, ← Category.assoc y',
            ← hy']
          simp only [Category.assoc, huw]
        have h4 : (z' ≫ z) ≫ u ≫ m = lift (y' ≫ c k) (y' ≫ g k) := by
          rw [← h3, ← hg j k _ _ h3, ← comp_lift, ← he, Category.assoc z', Category.assoc z',
            ← Category.assoc y, ← hy, Category.assoc]
        rw [Category.assoc, h4, ← comp_lift, ← he, ← Category.assoc y', ← hy']
        simp only [Category.assoc]
      rw [h2]
      exact comp_tr _
    have h3 := (hφ (𝟙 W)).1 (by rw [h1]; exact comp_tr _)
    simpa using h3⟩
  obtain ⟨φ, hφ⟩ := exists_pred 𝒞 (m ≫ fst T Z)
  obtain ⟨r, hr⟩ := (hφ (𝟙 T)).1 (by
    rw [hc φ fun j => (hφ _).2 ⟨e j, he1 j⟩]; exact comp_tr _)
  refine ⟨r ≫ m ≫ snd T Z, fun j => ?_⟩
  have h5 : c j ≫ r = e j := by
    rw [← cancel_mono (m ≫ fst T Z), Category.assoc, hr, he1, Category.comp_id]
  rw [← Category.assoc, h5, ← Category.assoc, he, lift_snd]

/-! ## Giraud's axioms -/

variable [HasCoproducts.{v} E]

omit [HasFiniteLimits E] [CartesianMonoidalCategory E] [MonoidalClosed E] [HasCoproducts.{v} E] in
lemma extremal_cofan {ι : Type v} {Xs : ι → E} (c : Cofan Xs) (hc : IsColimit c) :
    Extremal 𝒞 c.inj := fun _ h => Cofan.IsColimit.hom_ext hc _ _ fun i =>
  (h i).trans (comp_tr _).symm

omit [HasFiniteLimits E] in
/-- The predicate which holds only on the initial objects. -/
lemma exists_false (X : E) :
    ∃ θ : X ⟶ 𝒞.Ω, ∀ {T : E} (t : T ⟶ X), Holds θ t → Nonempty (IsInitial T) := by
  have hI : HasInitial E := hasColimitsOfShape_of_equivalence
    (Discrete.equivalence (Equiv.equivPEmpty (PEmpty.{v + 1})) : _ ≌ Discrete PEmpty.{1})
  have hm := initial_mono X (initialIsInitial (C := E))
  obtain ⟨θ, hφ⟩ := exists_pred 𝒞 (initialIsInitial.to X)
  refine ⟨θ, fun t h => ?_⟩
  obtain ⟨u, -⟩ := (hφ t).1 h
  have := strict_initial initialIsInitial u
  exact ⟨initialIsInitial.ofIso (asIso u).symm⟩

variable (𝒞) in
include 𝒞 in
/-- Two points of the summands of a coproduct with the same image belong to the same summand and
are equal, unless they are defined on an initial object. -/
lemma cofan_points {ι : Type v} {Xs : ι → E} (c : Cofan Xs) (hc : IsColimit c) :
    (∀ i, Mono (c.inj i)) ∧ ∀ i j, i ≠ j → ∀ {P : E} (a : P ⟶ Xs i) (b : P ⟶ Xs j),
      a ≫ c.inj i = b ≫ c.inj j → Nonempty (IsInitial P) := by
  classical
  have key : ∀ i, ∃ (B : E) (d : Xs i ⟶ B) (h : c.pt ⟶ B), c.inj i ≫ h = d ∧ Mono d ∧
      ∀ j, i ≠ j → ∀ {P : E} (a : P ⟶ Xs i) (b : P ⟶ Xs j), a ≫ d = b ≫ c.inj j ≫ h →
        Nonempty (IsInitial P) := fun i => by
    obtain ⟨δ, hδ⟩ := exists_eq 𝒞 (fst (Xs i) (Xs i)) (snd (Xs i) (Xs i))
    choose f hf using fun j => exists_false (𝒞 := 𝒞) (Xs i ⊗ Xs j)
    let d := MonoidalClosed.curry δ
    let h : c.pt ⟶ (ihom (Xs i)).obj 𝒞.Ω := Cofan.IsColimit.desc hc fun j =>
      if h : i = j then eqToHom (by rw [h]) ≫ d else MonoidalClosed.curry (f j)
    have h1 : c.inj i ≫ h = d := (Cofan.IsColimit.fac hc _ i).trans (by simp)
    have h2 : ∀ j, i ≠ j → c.inj j ≫ h = MonoidalClosed.curry (f j) := fun j hij =>
      (Cofan.IsColimit.fac hc _ j).trans (by simp [hij])
    have h3 : ∀ {P : E} (a b : P ⟶ Xs i), Holds δ (lift a b) ↔ a = b := fun a b => by
      rw [hδ, lift_fst, lift_snd]
    refine ⟨_, d, h, h1, ⟨fun {P} a b hab => ?_⟩, fun j hij P a b hab => ?_⟩
    · have h4 := congrArg (lift a (𝟙 P) ≫ ·) ((curry_comp_eq δ δ a).1 rfl)
      have h5 : Xs i ◁ a ≫ δ = Xs i ◁ b ≫ δ := by
        refine MonoidalClosed.curry_injective ?_
        rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_natural_left]
        exact hab
      have h6 := congrArg (lift a (𝟙 P) ≫ ·) h5
      simp only [lift_whiskerLeft_assoc, Category.id_comp] at h6
      exact (h3 a b).1 (h6.symm.trans ((h3 a a).2 rfl))
    · rw [h2 j hij] at hab
      have h5 : Xs i ◁ a ≫ δ = Xs i ◁ b ≫ f j := by
        refine MonoidalClosed.curry_injective ?_
        rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_natural_left]
        exact hab
      have h6 := congrArg (lift a (𝟙 P) ≫ ·) h5
      simp only [lift_whiskerLeft_assoc, Category.id_comp] at h6
      exact hf j (lift a b) (h6.symm.trans ((h3 a a).2 rfl))
  refine ⟨fun i => ?_, fun i j hij P a b hab => ?_⟩
  · obtain ⟨B, d, h, h1, h2, -⟩ := key i
    rw [← h1] at h2
    exact mono_of_mono _ h
  · obtain ⟨B, d, h, h1, -, h2⟩ := key i
    exact h2 j hij a b (by rw [← h1, reassoc_of% hab])

variable (𝒞) in
include 𝒞 in
/-- The coproducts are universal. -/
lemma cofan_universal {ι : Type v} {Xs : ι → E} (c : Cofan Xs) (hc : IsColimit c) :
    IsUniversalColimit c := by
  intro F' c' α f _ _ hp
  obtain ⟨hm, hd⟩ := cofan_points 𝒞 c hc
  let Y : ι → E := fun i => F'.obj ⟨i⟩
  let e : ∀ i, Y i ⟶ c'.pt := fun i => c'.ι.app ⟨i⟩
  have hp' : ∀ i, IsPullback (e i) (α.app ⟨i⟩) f (c.inj i) := fun i => hp ⟨i⟩
  have hem : ∀ i, Mono (e i) := fun i => ⟨fun a b hab => (hp' i).hom_ext hab (by
    have := hm i
    rw [← cancel_mono (c.inj i), Category.assoc, Category.assoc, ← (hp' i).w, reassoc_of% hab])⟩
  have hex : Extremal 𝒞 e := fun φ hφ => (extremal_cofan (𝒞 := 𝒞) c hc).stable f φ
    fun j Z z y hzy => by
      rw [← (hp' j).lift_fst z y hzy]
      exact (hφ j).comp _
  have hg : ∀ {Z : E} (g : ∀ i, Y i ⟶ Z), ∃ a : c'.pt ⟶ Z, ∀ i, e i ≫ a = g i := fun g =>
    hex.glue g fun j k W y y' hy => by
      by_cases hjk : j = k
      · subst hjk
        rw [(cancel_mono (e j)).1 hy]
      · obtain ⟨hW⟩ := hd j k hjk (y ≫ α.app ⟨j⟩) (y' ≫ α.app ⟨k⟩) (by
          rw [Category.assoc, Category.assoc, ← (hp' j).w, ← (hp' k).w, reassoc_of% hy])
        exact hW.hom_ext _ _
  exact ⟨{
    desc := fun s => (hg fun i => s.ι.app ⟨i⟩).choose
    fac := fun s ⟨i⟩ => (hg fun i => s.ι.app ⟨i⟩).choose_spec i
    uniq := fun s m h => hex.hom_ext fun i =>
      (h ⟨i⟩).trans ((hg fun i => s.ι.app ⟨i⟩).choose_spec i).symm }⟩

variable (𝒞) in
include 𝒞 in
/-- The equivalence relations are effective, with universal quotients. -/
lemma quotient {R Y : E} (r₁ r₂ : R ⟶ Y) (hr : IsEquivRel r₁ r₂) :
    ∃ c : Cofork r₁ r₂, Nonempty (IsColimit c) ∧ IsPullback r₁ r₂ c.π c.π ∧
      IsUniversalColimit c := by
  have hm : Mono (lift r₁ r₂) := ⟨fun a b hab => hr.mono a b
    (by simpa using congrArg (· ≫ fst _ _) hab) (by simpa using congrArg (· ≫ snd _ _) hab)⟩
  obtain ⟨ρ, hρ'⟩ := exists_pred 𝒞 (lift r₁ r₂)
  have hρ : ∀ {W : E} (a b : W ⟶ Y), Holds ρ (lift a b) ↔ ∃ u, u ≫ r₁ = a ∧ u ≫ r₂ = b :=
    fun a b => (hρ' _).trans ⟨fun ⟨u, hu⟩ => by
      rw [comp_lift] at hu
      exact ⟨u, by simpa using congrArg (· ≫ fst _ _) hu, by simpa using congrArg (· ≫ snd _ _) hu⟩,
      fun ⟨u, h1, h2⟩ => ⟨u, by rw [comp_lift, h1, h2]⟩⟩
  have hq₀ : ∀ {W : E} (y y' : W ⟶ Y), y ≫ MonoidalClosed.curry ρ = y' ≫ MonoidalClosed.curry ρ ↔
      ∃ u, u ≫ r₁ = y ∧ u ≫ r₂ = y' := fun {W} y y' => by
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      MonoidalClosed.curry_injective.eq_iff]
    constructor
    · intro h
      have h1 := congrArg (lift y (𝟙 W) ≫ ·) h
      simp only [lift_whiskerLeft_assoc, Category.id_comp] at h1
      exact (hρ y y').1 (h1.symm.trans ((hρ y y).2 (hr.refl y)))
    · rintro ⟨u, rfl, rfl⟩
      refine pred_ext fun {T} t => ?_
      obtain ⟨a, w, rfl⟩ : ∃ a w, t = lift a w := ⟨_, _, (lift_comp_fst_snd t).symm⟩
      rw [holds_comp, holds_comp, lift_whiskerLeft, lift_whiskerLeft, hρ, hρ]
      constructor
      · rintro ⟨x, h1, h2⟩
        obtain ⟨z, h3, h4⟩ := hr.trans x (w ≫ u) (by rw [h2, Category.assoc])
        exact ⟨z, by rw [h3, h1], by rw [h4, Category.assoc]⟩
      · rintro ⟨x, h1, h2⟩
        obtain ⟨u', h5, h6⟩ := hr.symm (w ≫ u)
        obtain ⟨z, h3, h4⟩ := hr.trans x u' (by rw [h2, h5, Category.assoc])
        exact ⟨z, by rw [h3, h1], by rw [h4, h6, Category.assoc]⟩
  obtain ⟨Q, m, q', _, hq', hex⟩ := exists_image 𝒞 fun _ : Unit => MonoidalClosed.curry ρ
  let q : Y ⟶ Q := q' ()
  have hq : ∀ {W : E} (y y' : W ⟶ Y), y ≫ q = y' ≫ q ↔ ∃ u, u ≫ r₁ = y ∧ u ≫ r₂ = y' :=
    fun y y' => by
      rw [← hq₀, ← cancel_mono m, Category.assoc, Category.assoc, hq' ()]
  have hw : r₁ ≫ q = r₂ ≫ q := (hq _ _).2 ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
  have hu : IsUniversalColimit (Cofork.ofπ q hw) := by
    intro F' c' α f _ hα hp
    let π : F'.obj WalkingParallelPair.one ⟶ c'.pt := c'.ι.app WalkingParallelPair.one
    let β : F'.obj WalkingParallelPair.one ⟶ Y := α.app WalkingParallelPair.one
    have hp1 : IsPullback π β f q := hp WalkingParallelPair.one
    have hp0 : IsPullback (c'.ι.app WalkingParallelPair.zero) (α.app WalkingParallelPair.zero) f
      (r₁ ≫ q) := hp WalkingParallelPair.zero
    have hex' : Extremal 𝒞 fun _ : Unit => π := fun φ hφ => hex.stable f φ
      fun j Z z y hzy => by
        rw [← hp1.lift_fst z y hzy]
        exact (hφ ()).comp _
    have hl : F'.map WalkingParallelPairHom.left ≫ π = c'.ι.app WalkingParallelPair.zero :=
      c'.w WalkingParallelPairHom.left
    have hr' : F'.map WalkingParallelPairHom.right ≫ π = c'.ι.app WalkingParallelPair.zero :=
      c'.w WalkingParallelPairHom.right
    have hl' : F'.map WalkingParallelPairHom.left ≫ β = α.app WalkingParallelPair.zero ≫ r₁ :=
      α.naturality WalkingParallelPairHom.left
    have hr'' : F'.map WalkingParallelPairHom.right ≫ β = α.app WalkingParallelPair.zero ≫ r₂ :=
      α.naturality WalkingParallelPairHom.right
    have hg : ∀ s : Cocone F', ∃ a : c'.pt ⟶ s.pt, π ≫ a = s.ι.app WalkingParallelPair.one :=
      fun s => by
        obtain ⟨a, ha⟩ := hex'.glue (fun _ => s.ι.app WalkingParallelPair.one)
          fun _ _ W y y' hy => by
            obtain ⟨u, h1, h2⟩ := (hq (y ≫ β) (y' ≫ β)).1 (by
              rw [Category.assoc, Category.assoc, ← hp1.w, reassoc_of% hy])
            let w := hp0.lift (y ≫ π) u (by rw [← Category.assoc, h1, Category.assoc, hp1.w,
              Category.assoc])
            have h3 : w ≫ F'.map WalkingParallelPairHom.left = y := hp1.hom_ext
              (by rw [Category.assoc, hl, hp0.lift_fst])
              (by rw [Category.assoc, hl', ← Category.assoc, hp0.lift_snd, h1])
            have h4 : w ≫ F'.map WalkingParallelPairHom.right = y' := hp1.hom_ext
              (by rw [Category.assoc, hr', hp0.lift_fst, hy])
              (by rw [Category.assoc, hr'', ← Category.assoc, hp0.lift_snd, h2])
            rw [← h3, ← h4, Category.assoc, Category.assoc, s.w, s.w]
        exact ⟨a, ha ()⟩
    exact ⟨{
      desc := fun s => (hg s).choose
      fac := fun s j => by
        cases j with
        | zero => rw [← hl, Category.assoc, (hg s).choose_spec, s.w]
        | one => exact (hg s).choose_spec
      uniq := fun s a h => hex'.hom_ext fun _ =>
        (h WalkingParallelPair.one).trans (hg s).choose_spec.symm }⟩
  refine ⟨Cofork.ofπ q hw, ⟨hu.isColimit⟩, ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => ((hq _ _).1 s.condition).choose) (fun s => ((hq _ _).1 s.condition).choose_spec.1)
    (fun s => ((hq _ _).1 s.condition).choose_spec.2) fun s k h1 h2 => ?_⟩⟩, hu⟩
  have h3 := ((hq _ _).1 s.condition).choose_spec
  exact hr.mono _ _ (h1.trans h3.1.symm) (h2.trans h3.2.symm)

end Predicates

/-- An elementary topos (Lawvere, Tierney): a category with finite limits, internal `Hom` and a
subobject classifier. -/
structure IsElementary (E : Type u) [Category.{v} E] : Prop where
  finiteLimits : HasFiniteLimits E
  closed : ∃ _ : CartesianMonoidalCategory E, Nonempty (MonoidalClosed E)
  classifier : HasSubobjectClassifier E

/-- An elementary topos with small coproducts and a small separating family is a topos. -/
theorem IsElementary.isGiraudTopos {E : Type u} [Category.{v} E] (hE : IsElementary E)
    [HasCoproducts.{v} E] (hG : ∃ (ι : Type v) (G : ι → E), IsSeparatingFamily G) :
    IsGiraudTopos E := by
  have := hE.finiteLimits
  obtain ⟨_, ⟨_⟩⟩ := hE.closed
  obtain ⟨⟨𝒞⟩⟩ := hE.classifier
  exact isGiraudTopos_iff.2
    { finiteLimits := inferInstance
      coproducts := inferInstance
      universal_coproduct := fun c hc => cofan_universal 𝒞 c hc
      mono_inj := fun c hc => (cofan_points 𝒞 c hc).1
      disjoint := fun c hc i j hij _ a b h => (cofan_points 𝒞 c hc).2 i j hij a b h
      quotient := fun r₁ r₂ hr => quotient 𝒞 r₁ r₂ hr
      generator := hG }

/-- The subobject classifiers pass through an equivalence of categories. -/
theorem hasSubobjectClassifier_of_equivalence {D : Type*} [Category* D] {E : Type*} [Category* E]
    (e : E ≌ D) [HasSubobjectClassifier D] : HasSubobjectClassifier E := by
  obtain ⟨⟨𝒞⟩⟩ := ‹HasSubobjectClassifier D›
  exact ⟨⟨{
    Ω₀ := e.inverse.obj 𝒞.Ω₀
    Ω := e.inverse.obj 𝒞.Ω
    truth := e.inverse.map 𝒞.truth
    χ₀ := fun U => e.toAdjunction.homEquiv _ _ (𝒞.χ₀ (e.functor.obj U))
    χ := fun m _ => e.toAdjunction.homEquiv _ _ (𝒞.χ (e.functor.map m))
    isPullback := fun {U X} m _ => by
      refine ((𝒞.isPullback (e.functor.map m)).map e.inverse).of_iso (e.unitIso.app U).symm
        (e.unitIso.app X).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ (by simp)
      · exact (e.unitIso.inv.naturality m)
      · simp [Adjunction.homEquiv_unit]
      · simp [Adjunction.homEquiv_unit]
    uniq := fun {U X} m _ χ₀' χ' h => by
      rw [← Equiv.symm_apply_eq]
      refine 𝒞.uniq (e.functor.map m) (χ₀' := (e.toAdjunction.homEquiv _ _).symm χ₀') ?_
      refine (h.map e.functor).of_iso (Iso.refl _) (Iso.refl _) (e.counitIso.app _)
        (e.counitIso.app _) (by simp) ?_ ?_ ?_
      · simp [Adjunction.homEquiv_counit]
      · simp [Adjunction.homEquiv_counit]
      · exact e.counitIso.hom.naturality 𝒞.truth }⟩⟩

/-- URU5jgTvjhU-36055 (10:00:55) [prop] The topoi are the elementary topoi with small coproducts
and a small generating family. -/
@[buffalo "URU5jgTvjhU-36055"]
theorem isGiraudTopos_iff_elementary {E : Type u} [Category.{v} E] : IsGiraudTopos E ↔
    IsElementary E ∧ HasCoproducts.{v} E ∧
      ∃ (ι : Type v) (G : ι → E), IsSeparatingFamily G := by
  refine ⟨fun h => ⟨⟨h.finiteLimits, ?_, ?_⟩, h.coproducts, h.generator⟩, fun ⟨h, _, hG⟩ =>
    h.isGiraudTopos hG⟩
  · obtain ⟨C, _, J, ⟨e⟩⟩ := isGiraudTopos_iff_exists_sheaf.1 h
    have := h.finiteLimits
    let _ : CartesianMonoidalCategory E := .ofHasFiniteProducts
    obtain ⟨-, ⟨hS⟩, -⟩ := Buffalo.Topos.Part03.sheaf_elementary J
    exact ⟨inferInstance, ⟨@cartesianClosedOfEquiv _ _ _ _ _ _ e.symm hS⟩⟩
  · obtain ⟨C, _, J, ⟨e⟩⟩ := isGiraudTopos_iff_exists_sheaf.1 h
    exact hasSubobjectClassifier_of_equivalence e


end Buffalo.Topos.Elementary
