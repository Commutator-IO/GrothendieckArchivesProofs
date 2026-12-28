/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposGroupObjects
public import Buffalo.CategoryTheory.ToposGiraudLocal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Comma.Over.Pullback
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the classifying topos of a subgroup is a localization

Let `H` be a subgroup of a group object `G` of a topos `S`. We construct the quotient `G/H` with its
unit section and the equivalence `B_G/(G/H) ≌ B_H`, which sends an object `A → G/H` to its fibre
over the unit section. Its quasi-inverse is the contracted product `F ↦ G ×^H F`. We compute with
the points `T ⟶ X` of the objects of `S` with values in a variable object `T`.

## Main results

* `IsCosetSpace`, `exists_isCosetSpace`: the quotient `G/H` and its unit section;
* `fibre`: the functor `B_G/(G/H) ⥤ B_H`; `contractedProd`: the contracted product;
* `actObj_over_quotient`: the equivalence; `starFibreIso`: the localization `B_G ⥤ B_G/(G/H)`
  becomes the restriction of the action to `H`.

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

variable {S : Type w} [Category.{v} S] [CartesianMonoidalCategory S]

/-! ## Points of an object with an action -/

section Points

variable {M : S} [MonObj M]

/-- The morphism `M × X ⟶ X` of an action. -/
def actMap (X : ActObj M) : M ⊗ X.A ⟶ X.A := X.a

lemma actMap_unit (X : ActObj M) :
    (λ_ X.A).inv ≫ MonObj.one (X := M) ▷ X.A ≫ actMap X = 𝟙 X.A :=
  (Category.assoc _ _ _).symm.trans X.unit

lemma actMap_assoc (X : ActObj M) :
    (α_ M M X.A).inv ≫ MonObj.mul (X := M) ▷ X.A ≫ actMap X = M ◁ actMap X ≫ actMap X :=
  (Category.assoc _ _ _).symm.trans X.assoc

lemma actMap_comp {X Y : ActObj M} (f : X ⟶ Y) : M ◁ f.f ≫ actMap Y = actMap X ≫ f.f := f.h

/-- The action of a point `t : T ⟶ M` on a point `x : T ⟶ X`. -/
def sm (X : ActObj M) {T : S} (t : T ⟶ M) (x : T ⟶ X.A) : T ⟶ X.A := lift t x ≫ actMap X

lemma comp_sm (X : ActObj M) {T T' : S} (a : T' ⟶ T) (t : T ⟶ M) (x : T ⟶ X.A) :
    a ≫ sm X t x = sm X (a ≫ t) (a ≫ x) := by
  rw [sm, sm, ← Category.assoc, comp_lift]

lemma one_sm (X : ActObj M) {T : S} (x : T ⟶ X.A) : sm X 1 x = x := by
  have h2 : lift (1 : T ⟶ M) x = x ≫ (λ_ X.A).inv ≫ MonObj.one (X := M) ▷ X.A := by
    ext
    · simp [Hom.one_def]
    · simp
  rw [sm, h2, Category.assoc, Category.assoc, actMap_unit, Category.comp_id]

lemma mul_sm (X : ActObj M) {T : S} (s t : T ⟶ M) (x : T ⟶ X.A) :
    sm X (s * t) x = sm X s (sm X t x) := by
  have h2 : lift (s * t) x = lift s (lift t x) ≫ (α_ M M X.A).inv ≫ MonObj.mul (X := M) ▷ X.A := by
    ext <;> simp [Hom.mul_def]
  have h3 : lift s (lift t x ≫ actMap X) = lift s (lift t x) ≫ M ◁ actMap X := by ext <;> simp
  rw [sm, h2, Category.assoc, Category.assoc, actMap_assoc, sm, sm, h3, Category.assoc]

lemma sm_comp {X Y : ActObj M} (f : X ⟶ Y) {T : S} (t : T ⟶ M) (x : T ⟶ X.A) :
    sm X t x ≫ f.f = sm Y t (x ≫ f.f) := by
  rw [sm, Category.assoc, ← actMap_comp, sm, ← Category.assoc]
  congr 1
  ext <;> simp

/-- An object with an action, from the action on the points. -/
def ActObj.ofPoints (X : S) (a : M ⊗ X ⟶ X) (h1 : ∀ {T : S} (x : T ⟶ X), lift 1 x ≫ a = x)
    (h2 : ∀ {T : S} (s t : T ⟶ M) (x : T ⟶ X),
      lift (s * t) x ≫ a = lift s (lift t x ≫ a) ≫ a) : ActObj M :=
  ActObj.mk' M X a (by
      rw [← h1 (λ_ X).hom]
      congr 1
      ext
      · simp only [whiskerRight_fst, lift_fst, Hom.one_def]
        congr 1
        exact toUnit_unique _ _
      · simp [leftUnitor_hom])
    (by
      have h := h2 (fst (M ⊗ M) X ≫ fst M M) (fst (M ⊗ M) X ≫ snd M M) (snd (M ⊗ M) X)
      refine Eq.trans ?_ (h.trans ?_)
      · congr 1
        ext
        · simp only [whiskerRight_fst, lift_fst, Hom.mul_def, ← comp_lift, lift_fst_snd,
            Category.comp_id]
        · simp
      · rw [← Category.assoc]
        congr 1
        ext
        · simp
        · simp only [lift_snd, Category.assoc, whiskerLeft_snd]
          rw [← Category.assoc]
          congr 1
          ext <;> simp)

lemma sm_ofPoints {X : S} {a : M ⊗ X ⟶ X} {h1 h2} {T : S} (t : T ⟶ M) (x : T ⟶ X) :
    sm (ActObj.ofPoints X a h1 h2) t x = lift t x ≫ a := rfl

/-- A morphism of objects with an action, from its compatibility on the points. -/
def ActObj.homMk {X Y : ActObj M} (f : X.A ⟶ Y.A)
    (h : ∀ {T : S} (t : T ⟶ M) (x : T ⟶ X.A), sm X t x ≫ f = sm Y t (x ≫ f)) : X ⟶ Y where
  f := f
  h := by
    have h' := h (fst M X.A) (snd M X.A)
    rw [sm, lift_fst_snd, Category.id_comp, sm] at h'
    refine Eq.trans ?_ h'.symm
    change M ◁ f ≫ actMap Y = _
    congr 1
    ext <;> simp

end Points

/-! ## Epimorphisms of a topos -/

section Epi

variable (hS : IsGiraudTopos S)

include hS

omit [CartesianMonoidalCategory S] in
/-- Two morphisms are equal as soon as they are so locally, along an epimorphism. -/
lemma eq_of_local {Y X : S} (p : Y ⟶ X) [Epi p] {Z T : S} (a : Z ⟶ X) {u v : Z ⟶ T}
    (h : ∀ {P : S} (k : P ⟶ Z) (k' : P ⟶ Y), k ≫ a = k' ≫ p → k ≫ u = k ≫ v) : u = v :=
  have := hS.finiteLimits
  (isGiraudTopos_iff.1 hS).cover_of_epi p a u v fun _ _ => h

omit [CartesianMonoidalCategory S] in
/-- A morphism which is compatible with the kernel pair of an epimorphism descends. -/
lemma exists_descend {Y X T : S} (p : Y ⟶ X) [Epi p] (f : Y ⟶ T)
    (h : ∀ {P : S} (a b : P ⟶ Y), a ≫ p = b ≫ p → a ≫ f = b ≫ f) : ∃ t : X ⟶ T, p ≫ t = f := by
  have := hS.finiteLimits
  obtain ⟨t, ht⟩ := (isGiraudTopos_iff.1 hS).glue (κ := PUnit) (fun _ => p)
    (fun u v h => (cancel_epi p).1 (h ⟨⟩)) (fun _ => f) fun _ _ _ a b => h a b
  exact ⟨t, ht ⟨⟩⟩

end Epi

/-! ## The contracted product -/

variable {G H : S} [GrpObj G] [GrpObj H] (i : H ⟶ G) [IsMonHom i]

/-- `P`, with `(g, x) ↦ [g, x]`, is the contracted product `G ×^H F`: the quotient of `G × F` by the
relation `[g h, x] = [g, h x]`, with `G` acting by left translations. -/
structure IsContracted (F : ActObj H) (P : ActObj G) (p : G ⊗ F.A ⟶ P.A) : Prop where
  epi : Epi p
  rel : ∀ {T : S} (g g' : T ⟶ G) (x x' : T ⟶ F.A),
    lift g x ≫ p = lift g' x' ≫ p ↔ ∃ h : T ⟶ H, g = g' * (h ≫ i) ∧ x' = sm F h x
  smul : ∀ {T : S} (s g : T ⟶ G) (x : T ⟶ F.A), sm P s (lift g x ≫ p) = lift (s * g) x ≫ p

omit [GrpObj H] in
lemma lift_eta {X Y T : S} (a : T ⟶ X ⊗ Y) : a = lift (a ≫ fst X Y) (a ≫ snd X Y) := by
  ext <;> simp

/-- The first projection `(g, h, x) ↦ (g h, x)` of the relation defining `G ×^H F`. -/
def relFst (F : ActObj H) : (G ⊗ H) ⊗ F.A ⟶ G ⊗ F.A :=
  lift ((fst (G ⊗ H) F.A ≫ fst G H) * (fst (G ⊗ H) F.A ≫ snd G H ≫ i)) (snd (G ⊗ H) F.A)

variable (G) in
/-- The second projection `(g, h, x) ↦ (g, h x)` of the relation defining `G ×^H F`. -/
def relSnd (F : ActObj H) : (G ⊗ H) ⊗ F.A ⟶ G ⊗ F.A :=
  lift (fst (G ⊗ H) F.A ≫ fst G H) (sm F (fst (G ⊗ H) F.A ≫ snd G H) (snd (G ⊗ H) F.A))

omit [IsMonHom i] in
lemma pt_relFst (F : ActObj H) {T : S} (g : T ⟶ G) (h : T ⟶ H) (x : T ⟶ F.A) :
    lift (lift g h) x ≫ relFst i F = lift (g * (h ≫ i)) x := by
  rw [relFst, comp_lift, MonObj.comp_mul]
  simp

omit [GrpObj G] in
lemma pt_relSnd (F : ActObj H) {T : S} (g : T ⟶ G) (h : T ⟶ H) (x : T ⟶ F.A) :
    lift (lift g h) x ≫ relSnd G F = lift g (sm F h x) := by
  rw [relSnd, comp_lift, comp_sm]
  simp

omit [CartesianMonoidalCategory S] in
lemma exists_pt [CartesianMonoidalCategory S] {X Y Z T : S} (a : T ⟶ (X ⊗ Y) ⊗ Z) :
    ∃ x y z, a = lift (lift x y) z :=
  ⟨a ≫ fst _ _ ≫ fst _ _, a ≫ fst _ _ ≫ snd _ _, a ≫ snd _ _, by ext <;> simp⟩

omit [CartesianMonoidalCategory S] in
lemma lift_inj [CartesianMonoidalCategory S] {X Y T : S} {x x' : T ⟶ X} {y y' : T ⟶ Y}
    (h : lift x y = lift x' y') : x = x' ∧ y = y' :=
  ⟨by simpa using congrArg (· ≫ fst X Y) h, by simpa using congrArg (· ≫ snd X Y) h⟩

lemma isEquivRel_contracted [Mono i] (F : ActObj H) : IsEquivRel (relFst i F) (relSnd G F) where
  mono a b h₁ h₂ := by
    obtain ⟨g, h, x, rfl⟩ := exists_pt a
    obtain ⟨g', h', x', rfl⟩ := exists_pt b
    rw [pt_relFst, pt_relFst] at h₁
    rw [pt_relSnd, pt_relSnd] at h₂
    obtain ⟨h3, rfl⟩ := lift_inj h₁
    obtain ⟨rfl, -⟩ := lift_inj h₂
    rw [(cancel_mono i).1 (mul_left_cancel h3)]
  refl y := by
    refine ⟨lift (lift (y ≫ fst _ _) 1) (y ≫ snd _ _), ?_, ?_⟩
    · rw [pt_relFst, show (1 : _ ⟶ H) ≫ i = 1 from (IsMonHom.monoidHom i _).map_one, mul_one]
      exact (lift_eta y).symm
    · rw [pt_relSnd, one_sm]
      exact (lift_eta y).symm
  symm a := by
    obtain ⟨g, h, x, rfl⟩ := exists_pt a
    refine ⟨lift (lift (g * (h ≫ i)) h⁻¹) (sm F h x), ?_, ?_⟩
    · rw [pt_relFst, pt_relSnd, show h⁻¹ ≫ i = (h ≫ i)⁻¹ from (IsMonHom.monoidHom i _).map_inv h,
        mul_inv_cancel_right]
    · rw [pt_relFst, pt_relSnd, ← mul_sm, inv_mul_cancel, one_sm]
  trans a b hab := by
    obtain ⟨g, h, x, rfl⟩ := exists_pt a
    obtain ⟨g', h', x', rfl⟩ := exists_pt b
    rw [pt_relFst, pt_relSnd] at hab
    obtain ⟨rfl, rfl⟩ := lift_inj hab
    refine ⟨lift (lift g' (h' * h)) x, ?_, ?_⟩
    · rw [pt_relFst, pt_relFst, show (h' * h) ≫ i = (h' ≫ i) * (h ≫ i) from
        (IsMonHom.monoidHom i _).map_mul h' h, mul_assoc]
    · rw [pt_relSnd, pt_relSnd, mul_sm]

/-- The contracted product `G ×^H F` exists. -/
theorem exists_isContracted (hS : IsGiraudTopos S) [Mono i] (F : ActObj H) :
    ∃ (P : ActObj G) (p : G ⊗ F.A ⟶ P.A), IsContracted i F P p := by
  have := hS.finiteLimits
  obtain ⟨c, ⟨hc⟩, hp, -⟩ := (isGiraudTopos_iff.1 hS).quotient _ _ (isEquivRel_contracted i F)
  have hepi : Epi c.π := epi_of_isColimit_cofork hc
  have rel : ∀ {T : S} (g g' : T ⟶ G) (x x' : T ⟶ F.A),
      lift g x ≫ c.π = lift g' x' ≫ c.π ↔ ∃ h : T ⟶ H, g = g' * (h ≫ i) ∧ x' = sm F h x := by
    intro T g g' x x'
    constructor
    · intro h
      obtain ⟨g₀, h₀, x₀, h1⟩ := exists_pt (hp.lift _ _ h)
      have h2 := hp.lift_fst _ _ h
      have h3 := hp.lift_snd _ _ h
      rw [h1, pt_relFst] at h2
      rw [h1, pt_relSnd] at h3
      obtain ⟨rfl, rfl⟩ := lift_inj h2
      obtain ⟨rfl, rfl⟩ := lift_inj h3
      exact ⟨h₀, rfl, rfl⟩
    · rintro ⟨h, rfl, rfl⟩
      rw [← pt_relFst, ← pt_relSnd, Category.assoc, Category.assoc, c.condition]
  have := tensorLeft_preservesColimits hS G
  have := preservesColimitsOfSize_shrink.{0, v, 0, v} (tensorLeft G)
  have : Epi (G ◁ c.π) := inferInstanceAs (Epi ((tensorLeft G).map c.π))
  obtain ⟨a, ha⟩ := exists_descend hS (G ◁ c.π)
    (lift (fst G (G ⊗ F.A) * (snd G (G ⊗ F.A) ≫ fst G F.A)) (snd G (G ⊗ F.A) ≫ snd G F.A) ≫ c.π) (by
      intro P a b hab
      have key : ∀ (s g : P ⟶ G) (x : P ⟶ F.A), lift s (lift g x) ≫
          lift (fst G (G ⊗ F.A) * (snd G (G ⊗ F.A) ≫ fst G F.A)) (snd G (G ⊗ F.A) ≫ snd G F.A) ≫
            c.π = lift (s * g) x ≫ c.π := fun s g x => by
        rw [← Category.assoc, comp_lift, MonObj.comp_mul]
        simp
      have key' : ∀ (s g : P ⟶ G) (x : P ⟶ F.A), lift s (lift g x) ≫ G ◁ c.π =
          lift s (lift g x ≫ c.π) := fun s g x => by ext <;> simp
      obtain ⟨s, y, rfl⟩ : ∃ s y, a = lift s y := ⟨_, _, lift_eta a⟩
      obtain ⟨g, x, rfl⟩ : ∃ g x, y = lift g x := ⟨_, _, lift_eta y⟩
      obtain ⟨s', y', rfl⟩ : ∃ s y, b = lift s y := ⟨_, _, lift_eta b⟩
      obtain ⟨g', x', rfl⟩ : ∃ g x, y' = lift g x := ⟨_, _, lift_eta y'⟩
      rw [key', key'] at hab
      obtain ⟨rfl, h2⟩ := lift_inj hab
      obtain ⟨h, rfl, rfl⟩ := (rel _ _ _ _).1 h2
      rw [key, key]
      exact (rel _ _ _ _).2 ⟨h, (mul_assoc _ _ _).symm, rfl⟩)
  have ha' : ∀ {T : S} (s g : T ⟶ G) (x : T ⟶ F.A),
      lift s (lift g x ≫ c.π) ≫ a = lift (s * g) x ≫ c.π := by
    intro T s g x
    have h1 : lift s (lift g x ≫ c.π) = lift s (lift g x) ≫ G ◁ c.π := by ext <;> simp
    rw [h1, Category.assoc, ha, ← Category.assoc, comp_lift, MonObj.comp_mul]
    simp
  refine ⟨ActObj.ofPoints c.pt a (fun {T} x => ?_) (fun {T} s t x => ?_), c.π, hepi, rel, ha'⟩
  · refine eq_of_local hS c.π x fun k k' h => ?_
    rw [← Category.assoc, comp_lift, h, lift_eta k', MonObj.comp_one, ha', one_mul]
  · refine eq_of_local hS c.π x fun k k' h => ?_
    have h1 : ∀ r : T ⟶ G, k ≫ lift r x ≫ a =
        lift ((k ≫ r) * (k' ≫ fst _ _)) (k' ≫ snd _ _) ≫ c.π := fun r => by
        rw [← Category.assoc, comp_lift, h]
        conv_lhs => rw [lift_eta k']
        rw [ha']
    rw [h1, ← Category.assoc, comp_lift, h1, ha', MonObj.comp_mul, mul_assoc]

/-! ## The quotient `G/H` -/

/-- `Q`, with the point `q`, is the quotient `G/H` with its unit section: `G ⟶ Q`, `g ↦ g q`, is an
epimorphism, and `H` is the stabilizer of `q`. -/
structure IsCosetSpace (Q : ActObj G) (q : 𝟙_ S ⟶ Q.A) : Prop where
  epi : Epi (sm Q (𝟙 G) (toUnit G ≫ q))
  stab : ∀ {T : S} (g : T ⟶ G), sm Q g (toUnit T ≫ q) = toUnit T ≫ q ↔ ∃ h : T ⟶ H, h ≫ i = g

/-- The quotient `G/H` exists. -/
theorem exists_isCosetSpace (hS : IsGiraudTopos S) [Mono i] :
    ∃ (Q : ActObj G) (q : 𝟙_ S ⟶ Q.A), IsCosetSpace i Q q := by
  obtain ⟨F, ⟨hF⟩⟩ : ∃ F : ActObj H, Nonempty (IsTerminal F.A) :=
    ⟨(trivialAct H).obj (𝟙_ S), ⟨isTerminalTensorUnit⟩⟩
  obtain ⟨P, p, hp⟩ := exists_isContracted i hS F
  have h1 : ∀ T : S, toUnit T ≫ lift (1 : 𝟙_ S ⟶ G) (hF.from (𝟙_ S)) ≫ p =
      lift (1 : T ⟶ G) (hF.from T) ≫ p := fun T => by
    rw [← Category.assoc, comp_lift, MonObj.comp_one, hF.hom_ext (toUnit T ≫ _) (hF.from T)]
  have hiso : IsIso (lift (𝟙 G) (hF.from G)) :=
    ⟨fst _ _, by simp, by ext; · simp
                          · exact hF.hom_ext _ _⟩
  refine ⟨P, lift 1 (hF.from _) ≫ p, ⟨?_, fun {T} g => ?_⟩⟩
  · rw [h1, hp.smul, mul_one]
    exact epi_comp' inferInstance hp.epi
  · rw [h1, hp.smul, mul_one, hp.rel]
    exact ⟨fun ⟨h, h2, _⟩ => ⟨h, by simpa using h2.symm⟩,
      fun ⟨h, h2⟩ => ⟨h, by simp [h2], hF.hom_ext _ _⟩⟩

/-- A morphism out of an object `X` with an action of `G`, from its values on the `g x`, where `x`
is in an object `F` with an epimorphism `G × F ⟶ X`. -/
lemma exists_hom_of_epi (hS : IsGiraudTopos S) {X Y : ActObj G} {F : S} (c : G ⊗ F ⟶ X.A) [Epi c]
    (hc : ∀ {T : S} (s g : T ⟶ G) (x : T ⟶ F), sm X s (lift g x ≫ c) = lift (s * g) x ≫ c)
    (f : F ⟶ Y.A) (hf : ∀ {T : S} (g g' : T ⟶ G) (x x' : T ⟶ F),
      lift g x ≫ c = lift g' x' ≫ c → sm Y g (x ≫ f) = sm Y g' (x' ≫ f)) :
    ∃ t : X ⟶ Y, ∀ {T : S} (g : T ⟶ G) (x : T ⟶ F), (lift g x ≫ c) ≫ t.f = sm Y g (x ≫ f) := by
  have h0 : ∀ {T : S} (g : T ⟶ G) (x : T ⟶ F),
      lift g x ≫ sm Y (fst G F) (snd G F ≫ f) = sm Y g (x ≫ f) := fun g x => by
    rw [comp_sm]
    simp
  obtain ⟨t, ht⟩ := exists_descend hS c (sm Y (fst G F) (snd G F ≫ f)) fun a b hab => by
    rw [lift_eta a, lift_eta b] at hab ⊢
    rw [h0, h0]
    exact hf _ _ _ _ hab
  have h1 : ∀ {T : S} (g : T ⟶ G) (x : T ⟶ F), (lift g x ≫ c) ≫ t = sm Y g (x ≫ f) :=
    fun g x => by rw [Category.assoc, ht, h0]
  refine ⟨ActObj.homMk t fun {T} s x => ?_, h1⟩
  refine eq_of_local hS c x fun k k' h => ?_
  obtain ⟨g, y, rfl⟩ : ∃ g y, k' = lift g y := ⟨_, _, lift_eta k'⟩
  rw [← Category.assoc, comp_sm, h, hc, h1, comp_sm, ← Category.assoc k x t, h, h1, mul_sm]

/-! ## The fibre over the unit section -/

section Fibre

variable [HasFiniteLimits S] {i} {Q : ActObj G} {q : 𝟙_ S ⟶ Q.A} (hQ : IsCosetSpace i Q q)

/-- The projection of an object over `G/H`. -/
abbrev projA (A : Over Q) : A.left.A ⟶ Q.A := A.hom.f

variable (q) in
/-- The fibre of an object over `G/H` over the unit section. -/
def fibObj (A : Over Q) : S := pullback (projA A) q

/-- The inclusion of the fibre. -/
def fibι (A : Over Q) : fibObj q A ⟶ A.left.A := pullback.fst _ _

instance (A : Over Q) : Mono (fibι (q := q) A) := by
  have : Mono q := ⟨fun _ _ _ => toUnit_unique _ _⟩
  exact inferInstanceAs (Mono (pullback.fst (projA A) q))

lemma fibι_proj (A : Over Q) {T : S} (x : T ⟶ fibObj q A) :
    (x ≫ fibι A) ≫ projA A = toUnit T ≫ q := by
  obtain ⟨t, h⟩ : ∃ t : fibObj q A ⟶ 𝟙_ S, fibι A ≫ projA A = t ≫ q :=
    ⟨pullback.snd (projA A) q, pullback.condition⟩
  rw [Category.assoc, h, ← Category.assoc]
  congr 1
  exact toUnit_unique _ _

/-- A point of the fibre. -/
def fibLift (A : Over Q) {T : S} (x : T ⟶ A.left.A) (hx : x ≫ projA A = toUnit T ≫ q) :
    T ⟶ fibObj q A := pullback.lift x (toUnit T) hx

@[reassoc (attr := simp)]
lemma fibLift_ι (A : Over Q) {T : S} (x : T ⟶ A.left.A) (hx : x ≫ projA A = toUnit T ≫ q) :
    fibLift A x hx ≫ fibι A = x := pullback.lift_fst _ _ _

include hQ

omit [GrpObj H] [IsMonHom i] [HasFiniteLimits S] in
lemma sm_proj_unit (A : Over Q) {T : S} (h : T ⟶ H) (x : T ⟶ A.left.A)
    (hx : x ≫ projA A = toUnit T ≫ q) :
    sm A.left (h ≫ i) x ≫ projA A = toUnit T ≫ q := by
  rw [sm_comp, hx]
  exact (hQ.stab _).2 ⟨h, rfl⟩

/-- The action of `H` on the fibre. -/
def fibActMap (A : Over Q) : H ⊗ fibObj q A ⟶ fibObj q A :=
  fibLift A (sm A.left (fst H _ ≫ i) (snd H _ ≫ fibι A))
    (sm_proj_unit hQ A _ _ (fibι_proj A _))

omit [GrpObj H] [IsMonHom i] in
lemma lift_fibActMap (A : Over Q) {T : S} (h : T ⟶ H) (x : T ⟶ fibObj q A) :
    (lift h x ≫ fibActMap hQ A) ≫ fibι A = sm A.left (h ≫ i) (x ≫ fibι A) := by
  rw [Category.assoc, fibActMap, fibLift_ι, comp_sm]
  simp

/-- The fibre over the unit section, with the induced action of `H`. -/
def fibAct (A : Over Q) : ActObj H :=
  ActObj.ofPoints (fibObj q A) (fibActMap hQ A)
    (fun x => by
      rw [← cancel_mono (fibι A), lift_fibActMap,
        show (1 : _ ⟶ H) ≫ i = 1 from (IsMonHom.monoidHom i _).map_one, one_sm])
    fun s t x => by
      rw [← cancel_mono (fibι A), lift_fibActMap, lift_fibActMap, lift_fibActMap,
        show (s * t) ≫ i = (s ≫ i) * (t ≫ i) from (IsMonHom.monoidHom i _).map_mul s t, mul_sm]

/-- The inclusion of the fibre. -/
def fibInc (A : Over Q) : (fibAct hQ A).A ⟶ A.left.A := fibι A

instance (A : Over Q) : Mono (fibInc hQ A) := inferInstanceAs (Mono (fibι A))

lemma sm_fibInc (A : Over Q) {T : S} (h : T ⟶ H) (x : T ⟶ (fibAct hQ A).A) :
    sm (fibAct hQ A) h x ≫ fibInc hQ A = sm A.left (h ≫ i) (x ≫ fibInc hQ A) :=
  lift_fibActMap hQ A h x

lemma fibInc_proj (A : Over Q) {T : S} (x : T ⟶ (fibAct hQ A).A) :
    (x ≫ fibInc hQ A) ≫ projA A = toUnit T ≫ q := fibι_proj A x

lemma exists_fib (A : Over Q) {T : S} (x : T ⟶ A.left.A) (hx : x ≫ projA A = toUnit T ≫ q) :
    ∃ y : T ⟶ (fibAct hQ A).A, y ≫ fibInc hQ A = x := ⟨fibLift A x hx, fibLift_ι A x hx⟩

omit hQ in
omit [HasFiniteLimits S] in
lemma over_w {A B : Over Q} (f : A ⟶ B) : f.left.f ≫ projA B = projA A :=
  congrArg Monad.Algebra.Hom.f (Over.w f)

lemma exists_fibMap {A B : Over Q} (f : A ⟶ B) :
    ∃ y : (fibAct hQ A).A ⟶ (fibAct hQ B).A, y ≫ fibInc hQ B = fibInc hQ A ≫ f.left.f :=
  exists_fib hQ B (fibInc hQ A ≫ f.left.f) (by
    rw [Category.assoc, over_w, ← fibInc_proj hQ A (𝟙 _), Category.id_comp])

/-- The map induced on the fibres. -/
def fibMap {A B : Over Q} (f : A ⟶ B) : fibAct hQ A ⟶ fibAct hQ B :=
  ActObj.homMk (exists_fibMap hQ f).choose fun t x => by
    have h := (exists_fibMap hQ f).choose_spec
    rw [← cancel_mono (fibInc hQ B), sm_fibInc, Category.assoc, Category.assoc, h,
      ← Category.assoc, sm_fibInc, sm_comp, Category.assoc]

lemma fibMap_inc {A B : Over Q} (f : A ⟶ B) :
    (fibMap hQ f).f ≫ fibInc hQ B = fibInc hQ A ≫ f.left.f := (exists_fibMap hQ f).choose_spec

/-- PqCQM3Pcl6Q-11078 (3:04:38) [prop] The functor `B_G/(G/H) ⥤ B_H` which sends an object
`A → G/H` to its fibre over the unit section, with the induced action of `H`. -/
@[buffalo "PqCQM3Pcl6Q-11078"]
def fibre : Over Q ⥤ ActObj H where
  obj := fibAct hQ
  map := fibMap hQ
  map_id A := Monad.Algebra.Hom.ext (by
    rw [← cancel_mono (fibInc hQ A), fibMap_inc]
    simp)
  map_comp f g := Monad.Algebra.Hom.ext (by
    rw [← cancel_mono (fibInc hQ _), fibMap_inc]
    simp [fibMap_inc, reassoc_of% fibMap_inc hQ f])

/-! ## The equivalence -/

/-- The morphism `G × A_e ⟶ A`, `(g, x) ↦ g x`. -/
def orbitMap (A : Over Q) : G ⊗ (fibAct hQ A).A ⟶ A.left.A :=
  sm A.left (fst _ _) (snd _ _ ≫ fibInc hQ A)

lemma pt_orbitMap (A : Over Q) {T : S} (g : T ⟶ G) (x : T ⟶ (fibAct hQ A).A) :
    lift g x ≫ orbitMap hQ A = sm A.left g (x ≫ fibInc hQ A) := by
  rw [orbitMap, comp_sm]
  simp

lemma orbitMap_proj (A : Over Q) {T : S} (g : T ⟶ G) (x : T ⟶ (fibAct hQ A).A) :
    sm A.left g (x ≫ fibInc hQ A) ≫ projA A = sm Q g (toUnit T ≫ q) := by
  rw [sm_comp, fibInc_proj]

/-- Two points `g x` and `g' x'` are equal if and only if `(g, x)` and `(g', x')` have the same
class in `G ×^H A_e`. -/
lemma sm_eq_iff (A : Over Q) {T : S} (g g' : T ⟶ G) (x x' : T ⟶ (fibAct hQ A).A) :
    sm A.left g (x ≫ fibInc hQ A) = sm A.left g' (x' ≫ fibInc hQ A) ↔
      ∃ h : T ⟶ H, g = g' * (h ≫ i) ∧ x' = sm (fibAct hQ A) h x := by
  constructor
  · intro h
    have h1 := congrArg (· ≫ projA A) h
    simp only [orbitMap_proj] at h1
    obtain ⟨k, hk⟩ := (hQ.stab (g'⁻¹ * g)).1 (by
      rw [mul_sm, h1, ← mul_sm, inv_mul_cancel, one_sm])
    refine ⟨k, by rw [hk, mul_inv_cancel_left], ?_⟩
    rw [← cancel_mono (fibInc hQ A), sm_fibInc, hk, mul_sm, h, ← mul_sm, inv_mul_cancel, one_sm]
  · rintro ⟨h, rfl, rfl⟩
    rw [mul_sm, sm_fibInc]

variable (hS : IsGiraudTopos S)
include hS

lemma epi_orbitMap (A : Over Q) : Epi (orbitMap hQ A) := by
  have := hQ.epi
  refine ⟨fun u v huv => eq_of_local hS (sm Q (𝟙 G) (toUnit G ≫ q)) (projA A)
    fun {P} k g hk => ?_⟩
  rw [comp_sm, Category.comp_id, ← Category.assoc, toUnit_unique (g ≫ toUnit G) (toUnit P)] at hk
  obtain ⟨x, hx⟩ := exists_fib hQ A (sm A.left g⁻¹ k) (by
    rw [sm_comp, hk, ← mul_sm, inv_mul_cancel, one_sm])
  have h1 : lift g x ≫ orbitMap hQ A = k := by
    rw [pt_orbitMap, hx, ← mul_sm, mul_inv_cancel, one_sm]
  rw [← h1, Category.assoc, huv, Category.assoc]

lemma fibre_faithful : (fibre hQ).Faithful where
  map_injective {A B} f f' h := by
    have := epi_orbitMap hQ hS A
    refine Over.OverMorphism.ext (Monad.Algebra.Hom.ext ((cancel_epi (orbitMap hQ A)).1 ?_))
    have h1 : fibInc hQ A ≫ f.left.f = fibInc hQ A ≫ f'.left.f := by
      rw [← fibMap_inc, ← fibMap_inc]
      exact congrArg (fun k => Monad.Algebra.Hom.f k ≫ fibInc hQ B) h
    rw [orbitMap, sm_comp, sm_comp, Category.assoc, Category.assoc, h1]

lemma exists_fib_preimage {A B : Over Q} (φ : fibAct hQ A ⟶ fibAct hQ B) :
    ∃ f : A ⟶ B, fibMap hQ f = φ := by
  have := epi_orbitMap hQ hS A
  let ψ : (fibAct hQ A).A ⟶ (fibAct hQ B).A := φ.f
  have hψ : ∀ {T : S} (h : T ⟶ H) (x : T ⟶ (fibAct hQ A).A),
      sm (fibAct hQ A) h x ≫ ψ = sm (fibAct hQ B) h (x ≫ ψ) := fun h x => sm_comp φ h x
  obtain ⟨t, ht⟩ := exists_hom_of_epi hS (X := A.left) (Y := B.left) (orbitMap hQ A)
    (fun s g x => by rw [pt_orbitMap, pt_orbitMap, mul_sm]) (ψ ≫ fibInc hQ B)
    fun g g' x x' h => by
      rw [pt_orbitMap, pt_orbitMap] at h
      obtain ⟨h, rfl, rfl⟩ := (sm_eq_iff hQ A _ _ _ _).1 h
      rw [mul_sm, ← Category.assoc, ← sm_fibInc, ← hψ, Category.assoc]
  have h1 : ∀ {T : S} (x : T ⟶ (fibAct hQ A).A),
      (x ≫ fibInc hQ A) ≫ t.f = x ≫ ψ ≫ fibInc hQ B := fun x => by
    have h2 := ht 1 x
    rwa [pt_orbitMap, one_sm, one_sm] at h2
  have h2 : ∀ {T : S} (a : T ⟶ G ⊗ (fibAct hQ A).A),
      (a ≫ orbitMap hQ A) ≫ t.f ≫ projA B = (a ≫ orbitMap hQ A) ≫ projA A := fun a => by
    obtain ⟨g, y, rfl⟩ : ∃ g y, a = lift g y := ⟨_, _, lift_eta a⟩
    rw [← Category.assoc, ht, sm_comp, pt_orbitMap, orbitMap_proj, ← Category.assoc, fibInc_proj]
  refine ⟨Over.homMk t (Monad.Algebra.Hom.ext ((cancel_epi (orbitMap hQ A)).1 ?_)), ?_⟩
  · have h3 := h2 (𝟙 _)
    rwa [Category.id_comp] at h3
  · refine Monad.Algebra.Hom.ext ((cancel_mono (fibInc hQ B)).1 ?_)
    refine (fibMap_inc hQ _).trans ?_
    have h3 := h1 (𝟙 _)
    rwa [Category.id_comp, Category.id_comp] at h3

lemma fibre_full : (fibre hQ).Full where
  map_surjective φ := exists_fib_preimage hQ hS φ

/-- The contracted product `G ×^H F` lies over `G/H`, by `[g, x] ↦ g q`, and its fibre over the unit
section is `F`, by `x ↦ [1, x]`. -/
theorem exists_fibre_contracted [Mono i] {F : ActObj H} {P : ActObj G} {p : G ⊗ F.A ⟶ P.A}
    (hp : IsContracted i F P p) :
    ∃ r : P ⟶ Q, (∀ {T : S} (g : T ⟶ G) (x : T ⟶ F.A),
      (lift g x ≫ p) ≫ r.f = sm Q g (toUnit T ≫ q)) ∧
      ∃ e : F ≅ (fibre hQ).obj (Over.mk r), ∀ {T : S} (x : T ⟶ F.A),
        (x ≫ e.hom.f) ≫ fibInc hQ (Over.mk r) = lift 1 x ≫ p := by
  have := hp.epi
  have hu : ∀ {T : S} (x : T ⟶ F.A), x ≫ toUnit F.A ≫ q = toUnit T ≫ q := fun x => by
    rw [← Category.assoc, toUnit_unique (x ≫ toUnit F.A) (toUnit _)]
  obtain ⟨r, hr⟩ := exists_hom_of_epi hS (Y := Q) p hp.smul (toUnit F.A ≫ q) fun g g' x x' h => by
    obtain ⟨k, rfl, rfl⟩ := (hp.rel _ _ _ _).1 h
    rw [mul_sm, hu, hu, (hQ.stab _).2 ⟨k, rfl⟩]
  have hr' : ∀ {T : S} (g : T ⟶ G) (x : T ⟶ F.A),
      (lift g x ≫ p) ≫ r.f = sm Q g (toUnit T ≫ q) := fun g x => (hr g x).trans (by rw [hu])
  obtain ⟨y, hy⟩ := exists_fib hQ (Over.mk r) (lift 1 (𝟙 F.A) ≫ p) ((hr' _ _).trans (one_sm _ _))
  have hy' : ∀ {T : S} (x : T ⟶ F.A), (x ≫ y) ≫ fibInc hQ (Over.mk r) = lift 1 x ≫ p := fun x => by
    rw [Category.assoc, hy, ← Category.assoc, comp_lift, MonObj.comp_one, Category.comp_id]
  let f : F ⟶ fibAct hQ (Over.mk r) := ActObj.homMk y fun h x => by
    rw [← cancel_mono (fibInc hQ (Over.mk r)), hy', sm_fibInc, hy']
    refine ((hp.rel _ _ _ _).2 ⟨h, ?_, rfl⟩).symm.trans (hp.smul (h ≫ i) 1 x).symm
    simp
  have hm : Mono y := ⟨fun a b hab => by
    have h1 := congrArg (· ≫ fibInc hQ (Over.mk r)) hab
    simp only [hy'] at h1
    obtain ⟨h, h2, rfl⟩ := (hp.rel _ _ _ _).1 h1
    have h3 : h = 1 := by
      rw [← cancel_mono i, show (1 : _ ⟶ H) ≫ i = 1 from (IsMonHom.monoidHom i _).map_one]
      simpa using h2.symm
    rw [h3, one_sm]⟩
  have he : Epi y := ⟨fun u v huv => by
    refine eq_of_local hS p (fibInc hQ (Over.mk r)) fun {P'} k k' hk => ?_
    obtain ⟨g, x, rfl⟩ : ∃ g x, k' = lift g x := ⟨_, _, lift_eta k'⟩
    have h1 := (fibInc_proj hQ (Over.mk r) k).symm.trans
      ((congrArg (· ≫ r.f) hk).trans (hr' g x))
    obtain ⟨h, rfl⟩ := (hQ.stab g).1 h1.symm
    have h2 : k = sm F h x ≫ y := by
      rw [← cancel_mono (fibInc hQ (Over.mk r)), hk, hy']
      exact (hp.rel _ _ _ _).2 ⟨h, by simp, rfl⟩
    rw [h2, Category.assoc, huv, Category.assoc]⟩
  have hiso : IsIso y := (isGiraudTopos_iff.1 hS).balanced y
  have : IsIso ((actMonad H).forget.map f) := hiso
  have : IsIso f := isIso_of_reflects_iso f (actMonad H).forget
  let e : F ≅ fibAct hQ (Over.mk r) := asIso f
  exact ⟨r, hr', e, hy'⟩

lemma fibre_essSurj [Mono i] : (fibre hQ).EssSurj where
  mem_essImage F := by
    obtain ⟨P, p, hp⟩ := exists_isContracted i hS F
    obtain ⟨r, -, e, -⟩ := exists_fibre_contracted hQ hS hp
    exact ⟨_, ⟨e.symm⟩⟩

/-- PqCQM3Pcl6Q-10889 (3:01:29) [thm] For a subgroup `H` of a group object `G` of a topos `S`,
`B_G/(G/H) ≌ B_H`, where `G` acts on `G/H` by left translations. The equivalence sends an object
over `G/H` to its fibre over the unit section, see `fibre`. -/
@[buffalo "PqCQM3Pcl6Q-10889"]
def actObj_over_quotient [Mono i] : Over Q ≌ ActObj H :=
  have := fibre_faithful hQ hS
  have := fibre_full hQ hS
  have := fibre_essSurj hQ hS
  have : (fibre hQ).IsEquivalence := { }
  (fibre hQ).asEquivalence

lemma actObj_over_quotient_functor [Mono i] :
    (actObj_over_quotient hQ hS).functor = fibre hQ := rfl

/-- PqCQM3Pcl6Q-11078 (3:04:38) [prop] The quasi-inverse of the equivalence `B_G/(G/H) ≌ B_H` sends
an object `F` with an action of `H` to the contracted product `G ×^H F`, with the morphism
`[g, x] ↦ g q` to `G/H`. The contracted product exists by `exists_isContracted`. -/
@[buffalo "PqCQM3Pcl6Q-11078"]
theorem actObj_over_quotient_inverse [Mono i] {F : ActObj H} {P : ActObj G} {p : G ⊗ F.A ⟶ P.A}
    (hp : IsContracted i F P p) :
    ∃ r : P ⟶ Q, (∀ {T : S} (g : T ⟶ G) (x : T ⟶ F.A),
      (lift g x ≫ p) ≫ r.f = sm Q g (toUnit T ≫ q)) ∧
      Nonempty ((actObj_over_quotient hQ hS).inverse.obj F ≅ Over.mk r) := by
  obtain ⟨r, hr, e, -⟩ := exists_fibre_contracted hQ hS hp
  exact ⟨r, hr, ⟨(actObj_over_quotient hQ hS).inverse.mapIso e ≪≫
    (actObj_over_quotient hQ hS).unitIso.symm.app (Over.mk r)⟩⟩

/-! ## The localization morphism -/

omit [HasFiniteLimits S] hQ hS in
lemma sm_actRestrict (A : ActObj G) {T : S} (h : T ⟶ H) (x : T ⟶ A.A) :
    sm ((actRestrict i).obj A) h x = sm A (h ≫ i) x := by
  have h1 : actMap ((actRestrict i).obj A) = i ▷ A.A ≫ actMap A := rfl
  have h2 : lift (h ≫ i) x = lift h x ≫ i ▷ A.A := by ext <;> simp
  refine (congrArg (lift h x ≫ ·) h1).trans ?_
  rw [sm, h2, Category.assoc]
  rfl

omit [CartesianMonoidalCategory S] [HasFiniteLimits S] hQ hS in
lemma isIso_of_tPoints {X Y : S} (f : X ⟶ Y) (h : ∀ {T : S} (y : T ⟶ Y), ∃ x, x ≫ f = y)
    (h' : ∀ {T : S} (x x' : T ⟶ X), x ≫ f = x' ≫ f → x = x') : IsIso f := by
  obtain ⟨g, hg⟩ := h (𝟙 Y)
  exact ⟨g, h' _ _ (by rw [Category.assoc, hg]; simp), hg⟩

variable [HasBinaryProducts (ActObj G)]

variable (Q) in
/-- The projection `G/H × A ⟶ A`. -/
def starSnd (A : ActObj G) : ((Over.star Q).obj A).left ⟶ A := (prod.snd : Q ⨯ A ⟶ A)

omit [HasFiniteLimits S] hQ hS in
lemma starSnd_naturality {A B : ActObj G} (f : A ⟶ B) :
    ((Over.star Q).map f).left ≫ starSnd Q B = starSnd Q A ≫ f :=
  (congrArg (· ≫ (prod.snd : Q ⨯ B ⟶ B)) (Over.star_map_left Q f)).trans (prod.map_snd _ _)

omit [HasFiniteLimits S] hQ hS in
lemma star_points (A : ActObj G) {T : S} (a : T ⟶ Q.A) (b : T ⟶ A.A) :
    ∃! c : T ⟶ ((Over.star Q).obj A).left.A,
      c ≫ projA ((Over.star Q).obj A) = a ∧ c ≫ (starSnd Q A).f = b := by
  have : PreservesLimitsOfSize.{0, 0} (actMonad G).forget :=
    (actMonad G).adj.rightAdjoint_preservesLimits
  have hl := isLimitOfHasBinaryProductOfPreservesLimit (actMonad G).forget Q A
  have h0 : projA ((Over.star Q).obj A) = (actMonad G).forget.map (prod.fst : Q ⨯ A ⟶ Q) :=
    congrArg Monad.Algebra.Hom.f (Over.star_obj_hom Q A)
  rw [h0]
  refine ⟨(BinaryFan.IsLimit.lift' hl a b).val, (BinaryFan.IsLimit.lift' hl a b).property,
    fun c hc => ?_⟩
  exact BinaryFan.IsLimit.hom_ext hl
    (hc.1.trans (BinaryFan.IsLimit.lift' hl a b).property.1.symm)
    (hc.2.trans (BinaryFan.IsLimit.lift' hl a b).property.2.symm)

omit hS in
/-- The fibre of `G/H × A` over the unit section is `A`. -/
def starFibreMap (A : ActObj G) :
    fibAct hQ ((Over.star Q).obj A) ⟶ (actRestrict i).obj A :=
  ActObj.homMk (fibInc hQ _ ≫ (starSnd Q A).f) fun h x => by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (starSnd Q A).f)
      (sm_fibInc hQ _ h x))).trans ((sm_comp (starSnd Q A) _ _).trans ?_)
    exact (congrArg (sm A (h ≫ i)) (Category.assoc _ _ _)).trans (sm_actRestrict A h _).symm

omit hS in
lemma isIso_starFibreMap (A : ActObj G) : IsIso (starFibreMap hQ A) := by
  have : IsIso ((actMonad H).forget.map (starFibreMap hQ A)) := by
    refine isIso_of_tPoints (fibInc hQ _ ≫ (starSnd Q A).f) (fun {T} y => ?_) fun {T} x x' h => ?_
    · obtain ⟨c, ⟨hc1, hc2⟩, -⟩ := star_points A (toUnit T ≫ q) y
      obtain ⟨x, hx⟩ := exists_fib hQ ((Over.star Q).obj A) c hc1
      exact ⟨x, by rw [← Category.assoc, hx, hc2]⟩
    · refine (cancel_mono (fibInc hQ _)).1 ((star_points A (toUnit T ≫ q)
        (x' ≫ fibInc hQ _ ≫ (starSnd Q A).f)).unique ⟨fibInc_proj hQ _ x, ?_⟩
          ⟨fibInc_proj hQ _ x', Category.assoc _ _ _⟩)
      rw [Category.assoc, h]
  exact isIso_of_reflects_iso _ (actMonad H).forget

omit hS in
/-- PqCQM3Pcl6Q-10889 (3:01:29) [thm], the localization morphism: through the equivalence
`B_G/(G/H) ≌ B_H`, the inverse image `A ↦ G/H × A` of the localization of `B_G` at `G/H` is the
inverse image of `B_H → B_G`, that is the restriction of the action to `H`. -/
@[buffalo "PqCQM3Pcl6Q-10889"]
def starFibreIso : Over.star Q ⋙ fibre hQ ≅ actRestrict i :=
  NatIso.ofComponents (fun A => @asIso _ _ _ _ (starFibreMap hQ A)
    (isIso_starFibreMap hQ A)) fun {A B} f => by
    refine Monad.Algebra.Hom.ext ?_
    have h1 : ((Over.star Q).map f).left.f ≫ (starSnd Q B).f = (starSnd Q A).f ≫ f.f :=
      congrArg Monad.Algebra.Hom.f (starSnd_naturality f)
    change (fibMap hQ _).f ≫ fibInc hQ _ ≫ (starSnd Q B).f =
      (fibInc hQ _ ≫ (starSnd Q A).f) ≫ f.f
    rw [← Category.assoc, fibMap_inc, Category.assoc, Category.assoc, h1]

end Fibre

end

end Buffalo.Topos.Classify
