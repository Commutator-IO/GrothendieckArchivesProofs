/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposGroupLocalization

/-!
# Buffalo, topos theory: the contracted product with a torsor

Let `G` be a group object of a topos `S`, `P` a `G`-torsor and `A` an object with an action of `G`.
The contracted product of `P` and `A` is the quotient `(P × A)/G` for the diagonal action (both
actions are on the left). We prove that it exists, and that for a fixed torsor `P` it is a functor
of `A` which commutes with finite limits and with colimits, and which sends an object with trivial
action to this object.

## Main results

* `IsTorsor`: torsors, on the points; `isTorsor_iff`: it is the definition by the isomorphism
  `G × P ≃ P × P`;
* `IsTwist`: `Z`, with `c : P × A ⟶ Z`, is a contracted product; `exists_isTwist`: there is one;
* `twist`: the functor; `twist_preservesFiniteLimits`, `twist_preservesColimits`; `twistTrivial`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

noncomputable section

variable {S : Type w} [Category.{v} S] [CartesianMonoidalCategory S] {G : S} [GrpObj G]

/-- An object with an action of `G` is a torsor if it covers the terminal object and if two points
differ by a unique point of `G`. -/
structure IsTorsor (P : ActObj G) : Prop where
  epi : Epi (toUnit P.A)
  trans : ∀ {T : S} (p p' : T ⟶ P.A), ∃ g : T ⟶ G, p' = sm P g p
  free : ∀ {T : S} (g g' : T ⟶ G) (p : T ⟶ P.A), sm P g p = sm P g' p → g = g'

/-- This is the notion of torsor defined by the isomorphism `(g, p) ↦ (g p, p)`. -/
theorem isTorsor_iff (P : ActObj G) : IsTorsor P ↔ IsTorsorObj G P.A (actMap P) := by
  constructor
  · intro h
    refine ⟨actMap_unit P, ?_, ?_, h.epi⟩
    · rw [← actMap_assoc, Iso.hom_inv_id_assoc]
    · refine isIso_of_tPoints _ (fun {T} y => ?_) fun {T} x x' hx => ?_
      · obtain ⟨g, hg⟩ := h.trans (y ≫ snd _ _) (y ≫ fst _ _)
        refine ⟨lift g (y ≫ snd _ _), ?_⟩
        ext
        · rw [Category.assoc, lift_fst]
          exact hg.symm
        · simp
      · obtain ⟨g, p, rfl⟩ : ∃ g p, x = lift g p := ⟨_, _, lift_eta x⟩
        obtain ⟨g', p', rfl⟩ : ∃ g p, x' = lift g p := ⟨_, _, lift_eta x'⟩
        rw [comp_lift, comp_lift] at hx
        obtain ⟨h1, h2⟩ := lift_inj hx
        rw [lift_snd, lift_snd] at h2
        subst h2
        rw [h.free g g' p h1]
  · intro h
    have h1 := h.isIso
    have key : ∀ {T : S} (g : T ⟶ G) (p : T ⟶ P.A),
        lift g p ≫ lift (actMap P) (snd G P.A) = lift (sm P g p) p := fun g p => by
      rw [comp_lift, lift_snd]
      rfl
    refine ⟨h.epi, fun {T} p p' => ?_, fun {T} g g' p hg => ?_⟩
    · have h2 : (lift p' p ≫ inv (lift (actMap P) (snd G P.A))) ≫
          lift (actMap P) (snd G P.A) = lift p' p := by
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      rw [lift_eta (lift p' p ≫ inv (lift (actMap P) (snd G P.A))), key] at h2
      obtain ⟨h3, h4⟩ := lift_inj h2
      rw [h4] at h3
      exact ⟨_, h3.symm⟩
    · have h2 : lift g p ≫ lift (actMap P) (snd G P.A) =
          lift g' p ≫ lift (actMap P) (snd G P.A) := by rw [key, key, hg]
      exact (lift_inj ((cancel_mono _).1 h2)).1

/-- `Z`, with `(p, a) ↦ c (p, a)`, is the contracted product of `P` and `A`: the quotient of `P × A`
by the diagonal action of `G`. -/
structure IsTwist (P A : ActObj G) (Z : S) (c : P.A ⊗ A.A ⟶ Z) : Prop where
  epi : Epi c
  rel : ∀ {T : S} (p p' : T ⟶ P.A) (a a' : T ⟶ A.A),
    lift p a ≫ c = lift p' a' ≫ c ↔ ∃ g : T ⟶ G, p' = sm P g p ∧ a' = sm A g a

section Exists

variable (P A : ActObj G)

/-- The map `(g, p, a) ↦ (g p, g a)`. -/
def diagAct : G ⊗ (P.A ⊗ A.A) ⟶ P.A ⊗ A.A :=
  lift (sm P (fst _ _) (snd _ _ ≫ fst _ _)) (sm A (fst _ _) (snd _ _ ≫ snd _ _))

lemma pt_diagAct {T : S} (g : T ⟶ G) (p : T ⟶ P.A) (a : T ⟶ A.A) :
    lift g (lift p a) ≫ diagAct P A = lift (sm P g p) (sm A g a) := by
  rw [diagAct, comp_lift, comp_sm, comp_sm]
  simp

omit [GrpObj G] in
lemma exists_pt' {X Y Z T : S} (b : T ⟶ X ⊗ (Y ⊗ Z)) : ∃ x y z, b = lift x (lift y z) :=
  ⟨b ≫ fst _ _, b ≫ snd _ _ ≫ fst _ _, b ≫ snd _ _ ≫ snd _ _, by ext <;> simp⟩

variable {P}

lemma isEquivRel_diag (hP : IsTorsor P) : IsEquivRel (snd G (P.A ⊗ A.A)) (diagAct P A) where
  mono b b' h₁ h₂ := by
    obtain ⟨g, p, a, rfl⟩ := exists_pt' b
    obtain ⟨g', p', a', rfl⟩ := exists_pt' b'
    rw [lift_snd, lift_snd] at h₁
    obtain ⟨rfl, rfl⟩ := lift_inj h₁
    rw [pt_diagAct, pt_diagAct] at h₂
    rw [hP.free g g' p (lift_inj h₂).1]
  refl y := ⟨lift 1 y, lift_snd _ _, by
    rw [lift_eta y, pt_diagAct, one_sm, one_sm]⟩
  symm b := by
    obtain ⟨g, p, a, rfl⟩ := exists_pt' b
    refine ⟨lift g⁻¹ (lift (sm P g p) (sm A g a)), ?_, ?_⟩
    · rw [lift_snd, pt_diagAct]
    · rw [lift_snd, pt_diagAct, ← mul_sm, ← mul_sm, inv_mul_cancel, one_sm, one_sm]
  trans b b' h := by
    obtain ⟨g, p, a, rfl⟩ := exists_pt' b
    obtain ⟨g', p', a', rfl⟩ := exists_pt' b'
    rw [pt_diagAct, lift_snd] at h
    obtain ⟨rfl, rfl⟩ := lift_inj h
    refine ⟨lift (g' * g) (lift p a), ?_, ?_⟩
    · rw [lift_snd, lift_snd]
    · rw [pt_diagAct, pt_diagAct, mul_sm, mul_sm]

/-- The contracted product with a torsor exists. -/
theorem exists_isTwist (hS : IsGiraudTopos S) (hP : IsTorsor P) :
    ∃ (Z : S) (c : P.A ⊗ A.A ⟶ Z), IsTwist P A Z c := by
  have := hS.finiteLimits
  obtain ⟨c, ⟨hc⟩, hp, -⟩ := (isGiraudTopos_iff.1 hS).quotient _ _ (isEquivRel_diag A hP)
  refine ⟨c.pt, c.π, epi_of_isColimit_cofork hc, fun {T} p p' a a' => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨g, p₀, a₀, h1⟩ := exists_pt' (hp.lift _ _ h)
    have h2 := hp.lift_fst _ _ h
    have h3 := hp.lift_snd _ _ h
    rw [h1, lift_snd] at h2
    rw [h1, pt_diagAct] at h3
    obtain ⟨rfl, rfl⟩ := lift_inj h2
    obtain ⟨rfl, rfl⟩ := lift_inj h3
    exact ⟨g, rfl, rfl⟩
  · rintro ⟨g, rfl, rfl⟩
    have h1 := congrArg (lift g (lift p a) ≫ ·) c.condition
    simp only [← Category.assoc] at h1
    rw [lift_snd, pt_diagAct] at h1
    exact h1

end Exists

section Local

variable (hS : IsGiraudTopos S)
include hS

omit [CartesianMonoidalCategory S] in
/-- An epimorphism remains one after a base change. -/
lemma exists_epi_lift {Y X T : S} (p : Y ⟶ X) [Epi p] (x : T ⟶ X) :
    ∃ (T' : S) (k : T' ⟶ T) (y : T' ⟶ Y), Epi k ∧ k ≫ x = y ≫ p := by
  have := hS.finiteLimits
  refine ⟨pullback x p, pullback.fst x p, pullback.snd x p, ⟨fun u v h => ?_⟩, pullback.condition⟩
  refine eq_of_local hS p x fun k k' hk => ?_
  rw [← pullback.lift_fst k k' hk, Category.assoc, Category.assoc, h]

omit [CartesianMonoidalCategory S] in
/-- A point which exists locally, and is unique, exists. -/
lemma exists_of_local {Y Z T : S} (f : Z ⟶ Y) [Mono f] (y : T ⟶ Y) {T' : S} (k : T' ⟶ T) [Epi k]
    (z : T' ⟶ Z) (h : z ≫ f = k ≫ y) : ∃ z₀ : T ⟶ Z, z₀ ≫ f = y := by
  obtain ⟨t, ht⟩ := exists_descend hS k z fun a b hab => by
    rw [← cancel_mono f, Category.assoc, Category.assoc, h, reassoc_of% hab]
  exact ⟨t, (cancel_epi k).1 (by rw [← Category.assoc, ht, h])⟩

variable {P A B : ActObj G} (hP : IsTorsor P)

omit hS in
include hP in
/-- If `p` is fixed, `a ↦ c (p, a)` is injective. -/
lemma IsTwist.inj {Z : S} {c : P.A ⊗ A.A ⟶ Z} (hc : IsTwist P A Z c) {T : S} (p : T ⟶ P.A)
    {a a' : T ⟶ A.A} (h : lift p a ≫ c = lift p a' ≫ c) : a = a' := by
  obtain ⟨g, h1, h2⟩ := (hc.rel _ _ _ _).1 h
  have h3 : g = 1 := hP.free g 1 p (by rw [← h1, one_sm])
  rw [h2, h3, one_sm]

include hP in
/-- If `p` is fixed, `a ↦ c (p, a)` is surjective. -/
lemma IsTwist.exists_eq {Z : S} {c : P.A ⊗ A.A ⟶ Z} (hc : IsTwist P A Z c) {T : S}
    (p : T ⟶ P.A) (z : T ⟶ Z) : ∃ a : T ⟶ A.A, lift p a ≫ c = z := by
  have := hc.epi
  have hm : Mono (lift (fst P.A A.A) c) := ⟨fun {T} x x' hx => by
    obtain ⟨p, a, rfl⟩ : ∃ p a, x = lift p a := ⟨_, _, lift_eta x⟩
    obtain ⟨p', a', rfl⟩ : ∃ p a, x' = lift p a := ⟨_, _, lift_eta x'⟩
    rw [comp_lift, comp_lift] at hx
    obtain ⟨h1, h2⟩ := lift_inj hx
    rw [lift_fst, lift_fst] at h1
    subst h1
    rw [hc.inj hP p h2]⟩
  obtain ⟨T', k, y, _, hk⟩ := exists_epi_lift hS c z
  obtain ⟨g, hg⟩ := hP.trans (y ≫ fst _ _) (k ≫ p)
  obtain ⟨x, hx⟩ := exists_of_local hS (lift (fst P.A A.A) c) (lift p z) k
    (lift (k ≫ p) (sm A g (y ≫ snd _ _))) (by
      have h1 := (hc.rel (y ≫ fst _ _) (k ≫ p) (y ≫ snd _ _) _).2 ⟨g, hg, rfl⟩
      have h2 : lift (k ≫ p) (sm A g (y ≫ snd _ _)) ≫ c = k ≫ z := by
        rw [hk]
        exact h1.symm.trans (congrArg (· ≫ c) (lift_eta y).symm)
      rw [comp_lift, comp_lift, lift_fst, h2])
  rw [comp_lift] at hx
  obtain ⟨h1, h2⟩ := lift_inj hx
  exact ⟨x ≫ snd _ _, by rw [← h1, ← lift_eta x, h2]⟩

/-- A morphism on `P × A` which is invariant under `G` descends. -/
lemma IsTwist.exists_desc {Z : S} {c : P.A ⊗ A.A ⟶ Z} (hc : IsTwist P A Z c) {Y : S}
    (f : P.A ⊗ A.A ⟶ Y) (hf : ∀ {T : S} (g : T ⟶ G) (p : T ⟶ P.A) (a : T ⟶ A.A),
      lift (sm P g p) (sm A g a) ≫ f = lift p a ≫ f) : ∃ t : Z ⟶ Y, c ≫ t = f := by
  have := hc.epi
  refine exists_descend hS c f fun {T} x x' hx => ?_
  obtain ⟨p, a, rfl⟩ : ∃ p a, x = lift p a := ⟨_, _, lift_eta x⟩
  obtain ⟨p', a', rfl⟩ : ∃ p a, x' = lift p a := ⟨_, _, lift_eta x'⟩
  obtain ⟨g, rfl, rfl⟩ := (hc.rel _ _ _ _).1 hx
  exact (hf g p a).symm

/-- The morphism of contracted products given by equivariant morphisms `P ⟶ P'` and `A ⟶ B`. -/
lemma IsTwist.exists_map {P' : ActObj G} {Z Z' : S} {c : P.A ⊗ A.A ⟶ Z} (hc : IsTwist P A Z c)
    {c' : P'.A ⊗ B.A ⟶ Z'} (hc' : IsTwist P' B Z' c') (φ : P ⟶ P') (f : A ⟶ B) :
    ∃ t : Z ⟶ Z', ∀ {T : S} (p : T ⟶ P.A) (a : T ⟶ A.A),
      (lift p a ≫ c) ≫ t = lift (p ≫ φ.f) (a ≫ f.f) ≫ c' := by
  have h0 : ∀ {T : S} (p : T ⟶ P.A) (a : T ⟶ A.A),
      lift p a ≫ (φ.f ⊗ₘ f.f) ≫ c' = lift (p ≫ φ.f) (a ≫ f.f) ≫ c' := fun p a => by
    rw [← Category.assoc, lift_map]
  obtain ⟨t, ht⟩ := hc.exists_desc hS ((φ.f ⊗ₘ f.f) ≫ c') fun g p a => by
    rw [h0, h0, sm_comp, sm_comp]
    exact ((hc'.rel _ _ _ _).2 ⟨g, rfl, rfl⟩).symm
  exact ⟨t, fun p a => by rw [Category.assoc, ht, h0]⟩

end Local

lemma IsTwist.hom_ext {P A : ActObj G} {Z : S} {c : P.A ⊗ A.A ⟶ Z} (hc : IsTwist P A Z c) {Y : S}
    {u v : Z ⟶ Y} (h : ∀ {T : S} (p : T ⟶ P.A) (a : T ⟶ A.A),
      (lift p a ≫ c) ≫ u = (lift p a ≫ c) ≫ v) : u = v := by
  have := hc.epi
  have h1 := h (fst P.A A.A) (snd P.A A.A)
  rw [lift_fst_snd, Category.id_comp] at h1
  exact (cancel_epi c).1 h1

/-! ## The functor -/

section Functor

variable (hS : IsGiraudTopos S) {P : ActObj G} (hP : IsTorsor P)

/-- The contracted product of the torsor `P` and `A`. -/
def twistObj (A : ActObj G) : S := (exists_isTwist A hS hP).choose

/-- The projection from `P × A`. -/
def twistMk (A : ActObj G) : P.A ⊗ A.A ⟶ twistObj hS hP A :=
  (exists_isTwist A hS hP).choose_spec.choose

lemma isTwist_twistMk (A : ActObj G) : IsTwist P A _ (twistMk hS hP A) :=
  (exists_isTwist A hS hP).choose_spec.choose_spec

/-- The functoriality of the contracted product. -/
def twistMap {A B : ActObj G} (f : A ⟶ B) : twistObj hS hP A ⟶ twistObj hS hP B :=
  ((isTwist_twistMk hS hP A).exists_map hS (isTwist_twistMk hS hP B) (𝟙 P) f).choose

lemma mk_twistMap {A B : ActObj G} (f : A ⟶ B) {T : S} (p : T ⟶ P.A) (a : T ⟶ A.A) :
    (lift p a ≫ twistMk hS hP A) ≫ twistMap hS hP f = lift p (a ≫ f.f) ≫ twistMk hS hP B := by
  have h := ((isTwist_twistMk hS hP A).exists_map hS
    (isTwist_twistMk hS hP B) (𝟙 P) f).choose_spec p a
  have h1 : p ≫ Monad.Algebra.Hom.f (𝟙 P) = p := Category.comp_id p
  rw [h1] at h
  exact h

/-- The contracted product with a torsor `P`, as a functor from the topos of the objects with an
action of `G` to the topos `S`. -/
def twist : ActObj G ⥤ S where
  obj := twistObj hS hP
  map := twistMap hS hP
  map_id A := (isTwist_twistMk hS hP A).hom_ext fun p a => by
    rw [mk_twistMap, Category.comp_id]
    exact congrArg (fun b => lift p b ≫ _) (Category.comp_id a)
  map_comp f g := (isTwist_twistMk hS hP _).hom_ext fun p a => by
    rw [mk_twistMap, ← Category.assoc, mk_twistMap, mk_twistMap]
    exact congrArg (fun b => lift p b ≫ _) (Category.assoc a f.f g.f).symm

/-- For a trivial action, the contracted product `(P × Z)/G` is `Z`, by the second projection. -/
lemma isTwist_trivial (hS : IsGiraudTopos S) (hP : IsTorsor P) (Z : S) :
    IsTwist P ((trivialAct G).obj Z) Z (snd P.A Z) where
  epi := ⟨fun u v h => by
    have := hP.epi
    refine eq_of_local hS (toUnit P.A) (toUnit Z) fun k k' _ => ?_
    have h1 : (lift k' k ≫ snd P.A Z) ≫ u = (lift k' k ≫ snd P.A Z) ≫ v := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (lift k' k ≫ ·) h
    rwa [lift_snd] at h1⟩
  rel p p' a a' := by
    have h0 : ∀ g, sm ((trivialAct G).obj Z) g a = a := fun g => lift_snd g a
    constructor
    · intro h
      obtain ⟨g, hg⟩ := hP.trans p p'
      exact ⟨g, hg, by
        rw [h0]
        exact ((lift_snd p a).symm.trans (h.trans (lift_snd p' a'))).symm⟩
    · rintro ⟨g, -, h2⟩
      rw [h0] at h2
      rw [h2]
      exact (lift_snd _ _).trans (lift_snd _ _).symm

omit [GrpObj G] in
lemma comp_id_f [MonObj G] {A : ActObj G} {T : S} (a : T ⟶ A.A) :
    a ≫ Monad.Algebra.Hom.f (𝟙 A) = a := Category.comp_id a

/-- The uniqueness of the contracted product, compatibly with the projections. -/
def IsTwist.iso (hS : IsGiraudTopos S) {A : ActObj G} {Z Z' : S} {c : P.A ⊗ A.A ⟶ Z}
    {c' : P.A ⊗ A.A ⟶ Z'} (hc : IsTwist P A Z c) (hc' : IsTwist P A Z' c') : Z ≅ Z' where
  hom := (hc.exists_map hS hc' (𝟙 P) (𝟙 A)).choose
  inv := (hc'.exists_map hS hc (𝟙 P) (𝟙 A)).choose
  hom_inv_id := hc.hom_ext fun p a => by
    rw [← Category.assoc, (hc.exists_map hS hc' (𝟙 P) (𝟙 A)).choose_spec p a,
      (hc'.exists_map hS hc (𝟙 P) (𝟙 A)).choose_spec, Category.comp_id, comp_id_f, comp_id_f,
      comp_id_f, comp_id_f]
  inv_hom_id := hc'.hom_ext fun p a => by
    rw [← Category.assoc, (hc'.exists_map hS hc (𝟙 P) (𝟙 A)).choose_spec p a,
      (hc.exists_map hS hc' (𝟙 P) (𝟙 A)).choose_spec, Category.comp_id, comp_id_f, comp_id_f,
      comp_id_f, comp_id_f]

lemma IsTwist.mk_iso_hom (hS : IsGiraudTopos S) {A : ActObj G} {Z Z' : S} {c : P.A ⊗ A.A ⟶ Z}
    {c' : P.A ⊗ A.A ⟶ Z'} (hc : IsTwist P A Z c) (hc' : IsTwist P A Z' c') {T : S}
    (p : T ⟶ P.A) (a : T ⟶ A.A) : (lift p a ≫ c) ≫ (hc.iso hS hc').hom = lift p a ≫ c' :=
  ((hc.exists_map hS hc' (𝟙 P) (𝟙 A)).choose_spec p a).trans
    (congrArg₂ (fun p a => lift p a ≫ c') (Category.comp_id p) (Category.comp_id a))

/-- The contracted product with the objects with trivial action is the identity functor. -/
def twistTrivial : trivialAct G ⋙ twist hS hP ≅ 𝟭 S :=
  NatIso.ofComponents (fun Z => (isTwist_twistMk hS hP _).iso hS (isTwist_trivial hS hP Z))
    fun {Z Z'} f => (isTwist_twistMk hS hP _).hom_ext fun p a => by
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      refine (congrArg (· ≫ _) (mk_twistMap hS hP _ p a)).trans ?_
      refine (IsTwist.mk_iso_hom hS _ _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ f) (IsTwist.mk_iso_hom hS _ _ p a).symm)
      exact (lift_snd _ _).trans (congrArg (· ≫ f) (lift_snd _ _)).symm

lemma isIso_twistMk (A : ActObj G) : IsIso (lift (fst P.A A.A) (twistMk hS hP A)) := by
  have hc := isTwist_twistMk hS hP A
  refine isIso_of_tPoints _ (fun {T} y => ?_) fun {T} x x' hx => ?_
  · obtain ⟨a, ha⟩ := hc.exists_eq hS hP (y ≫ fst _ _) (y ≫ snd _ _)
    exact ⟨lift (y ≫ fst _ _) a, by rw [comp_lift, lift_fst, ha, ← lift_eta y]⟩
  · obtain ⟨p, a, rfl⟩ : ∃ p a, x = lift p a := ⟨_, _, lift_eta x⟩
    obtain ⟨p', a', rfl⟩ : ∃ p a, x' = lift p a := ⟨_, _, lift_eta x'⟩
    rw [comp_lift, comp_lift] at hx
    obtain ⟨h1, h2⟩ := lift_inj hx
    rw [lift_fst, lift_fst] at h1
    subst h1
    rw [hc.inj hP p h2]

/-- After the base change to the torsor `P`, the contracted product becomes isomorphic to the
object underlying `A`. -/
def twistLocal : (actMonad G).forget ⋙ tensorLeft P.A ≅ twist hS hP ⋙ tensorLeft P.A :=
  NatIso.ofComponents (fun A => have := isIso_twistMk hS hP A
      (asIso (lift (fst P.A A.A) (twistMk hS hP A)) : P.A ⊗ A.A ≅ P.A ⊗ twistObj hS hP A))
    fun {A B} f => by
    change P.A ◁ f.f ≫ lift (fst P.A B.A) (twistMk hS hP B) =
      lift (fst P.A A.A) (twistMk hS hP A) ≫ P.A ◁ twistMap hS hP f
    ext
    · simp
    · have h := mk_twistMap hS hP f (fst P.A A.A) (snd P.A A.A)
      rw [lift_fst_snd, Category.id_comp] at h
      rw [Category.assoc, Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc, h]
      congr 1
      ext <;> simp

include hS in
omit [GrpObj G] in
/-- The product with an object which covers the terminal object is conservative. -/
lemma tensorLeft_reflectsIso (Q : S) [Epi (toUnit Q)] : (tensorLeft Q).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have h0 : ∀ {T : S} (q : T ⟶ Q) (x : T ⟶ X), lift q x ≫ Q ◁ f = lift q (x ≫ f) :=
      fun q x => by ext <;> simp
    have h1 : IsIso (Q ◁ f) := hf
    have hm : Mono f := ⟨fun {T} x x' hx => by
      refine eq_of_local hS (toUnit Q) (toUnit T) fun k k' _ => ?_
      have h2 : lift k' (k ≫ x) ≫ Q ◁ f = lift k' (k ≫ x') ≫ Q ◁ f := by
        rw [h0, h0, Category.assoc, Category.assoc, hx]
      exact (lift_inj ((cancel_mono _).1 h2)).2⟩
    obtain ⟨T, k, q, _, -⟩ := exists_epi_lift hS (toUnit Q) (toUnit Y)
    have h3 : (lift q k ≫ inv (Q ◁ f) ≫ snd _ _) ≫ f = k := by
      have h4 : (lift q k ≫ inv (Q ◁ f)) ≫ Q ◁ f = lift q k := by simp
      have h5 := congrArg (· ≫ snd _ _) h4
      rw [Category.assoc, Category.assoc, whiskerLeft_snd, lift_snd] at h5
      rwa [Category.assoc, Category.assoc]
    obtain ⟨g, hg⟩ := exists_of_local hS f (𝟙 Y) k _ (h3.trans (Category.comp_id k).symm)
    exact ⟨g, (cancel_mono f).1 (by rw [Category.assoc, hg]; simp), hg⟩

/-- The contracted product with a torsor commutes with small colimits. -/
theorem twist_preservesColimits : PreservesColimitsOfSize.{v, v} (twist hS hP) := by
  have := hasColimits_of_isGiraudTopos hS
  have := hP.epi
  have := tensorLeft_reflectsIso hS P.A
  have := tensorLeft_preservesColimits hS P.A
  have := forget_preservesColimits G hS
  have h1 : PreservesColimitsOfSize.{v, v} (twist hS hP ⋙ tensorLeft P.A) :=
    preservesColimits_of_natIso (twistLocal hS hP)
  have : ReflectsColimitsOfSize.{v, v} (tensorLeft P.A) :=
    reflectsColimits_of_reflectsIsomorphisms
  exact preservesColimits_of_reflects_of_preserves _ (tensorLeft P.A)

omit [GrpObj G] in
lemma tensorLeft_preservesPullbacks [HasBinaryProducts S] (Q : S) :
    PreservesLimitsOfShape WalkingCospan (tensorLeft Q) :=
  have : IsConnected (ULiftHom.{v} (ULift.{v} WalkingCospan)) :=
    isConnected_of_equivalent (ULiftHomULiftCategory.equiv.{v, v} WalkingCospan)
  have := prod_preservesConnectedLimits (J := ULiftHom.{v} (ULift.{v} WalkingCospan)) Q
  have := preservesLimitsOfShape_of_equiv
    (ULiftHomULiftCategory.equiv.{v, v} WalkingCospan).symm (prod.functor.obj Q)
  preservesLimitsOfShape_of_natIso (F := prod.functor.obj Q) <|
    NatIso.ofComponents (fun X => ((limit.isLimit (pair Q X)).conePointUniqueUpToIso
      (tensorProductIsBinaryProduct Q X) : Q ⨯ X ≅ Q ⊗ X)) fun {X Y} f => by
      have h1 : ∀ X, ((limit.isLimit (pair Q X)).conePointUniqueUpToIso
          (tensorProductIsBinaryProduct Q X)).hom ≫ fst Q X = prod.fst := fun X =>
        IsLimit.conePointUniqueUpToIso_hom_comp _ (tensorProductIsBinaryProduct Q X) ⟨.left⟩
      have h2 : ∀ X, ((limit.isLimit (pair Q X)).conePointUniqueUpToIso
          (tensorProductIsBinaryProduct Q X)).hom ≫ snd Q X = prod.snd := fun X =>
        IsLimit.conePointUniqueUpToIso_hom_comp _ (tensorProductIsBinaryProduct Q X) ⟨.right⟩
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine (congrArg (_ ≫ ·) (h1 Y)).trans (Eq.trans ?_
          (congrArg (_ ≫ ·) (whiskerLeft_fst Q f)).symm)
        exact ((prod.map_fst _ _).trans (Category.comp_id _)).trans (h1 X).symm
      · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine (congrArg (_ ≫ ·) (h2 Y)).trans (Eq.trans ?_
          (congrArg (_ ≫ ·) (whiskerLeft_snd Q f)).symm)
        exact (prod.map_snd _ _).trans ((congrArg (· ≫ f) (h2 X)).symm.trans
          (Category.assoc _ _ _))

/-- The contracted product with a torsor is left exact. -/
theorem twist_preservesFiniteLimits : PreservesFiniteLimits (twist hS hP) := by
  have := hS.finiteLimits
  have := hP.epi
  have := tensorLeft_reflectsIso hS P.A
  have := tensorLeft_preservesPullbacks P.A
  have h1 : PreservesLimitsOfShape WalkingCospan (twist hS hP ⋙ tensorLeft P.A) :=
    preservesLimitsOfShape_of_natIso (twistLocal hS hP)
  have : ReflectsLimitsOfShape WalkingCospan (tensorLeft P.A) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  have h2 : PreservesLimitsOfShape WalkingCospan (twist hS hP) :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (tensorLeft P.A)
  have := (trivialAct_preserves G hS).2.1
  have : PreservesLimitsOfSize.{0, 0} (trivialAct G) := preservesLimitsOfSize_shrink.{0, v, 0, v} _
  have h3 : IsTerminal ((trivialAct G).obj (⊤_ S)) := terminalIsTerminal.isTerminalObj _ _
  have h4 : IsTerminal ((twist hS hP).obj ((trivialAct G).obj (⊤_ S))) :=
    terminalIsTerminal.ofIso ((twistTrivial hS hP).app (⊤_ S)).symm
  have : HasTerminal (ActObj G) := h3.hasTerminal
  have : PreservesLimit (Functor.empty.{0} (ActObj G)) (twist hS hP) :=
    preservesTerminal_of_iso _ ((IsTerminal.uniqueUpToIso
      (IsTerminal.ofIso h4 ((twist hS hP).mapIso (h3.uniqueUpToIso terminalIsTerminal)))
      terminalIsTerminal))
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (twist hS hP)
  have : HasPullbacks (ActObj G) := (actObj_isGiraudTopos G hS).finiteLimits.out _
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

end Functor

end

end Buffalo.Topos.Classify
