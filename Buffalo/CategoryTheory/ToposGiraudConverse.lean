/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposGiraudLocal
public import Buffalo.CategoryTheory.ToposGiraud
import Grothendieck.Attr

/-!
# Buffalo, topos theory: Giraud's theorem

Let `E` be a category satisfying Giraud's axioms and `i : C ⥤ E` a fully faithful functor, with `C`
small, whose image is a generating family. The sieves of `C` whose image in `E` is an epimorphic
family form a topology on `C`, and `E` is equivalent to the category of sheaves on `C`.

## Main results

* `giraudTopology`: the topology;
* `giraudEquivalence`: `E ≌ Sh(C)`;
* `isGiraudTopos_iff_exists_sheaf`: Giraud's axioms characterize the categories of sheaves on the
  small sites;
* `isGiraudTopos_iff_exists_presheaf`: ... and the reflective subcategories of the categories of
  presheaves, with left exact reflection;
* `restrictedYoneda_reflective`: for every generating full subcategory `C`, the functor from `E`
  to the presheaves on `C` is fully faithful and has a left exact left adjoint.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 8:40:58–9:53:11
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Exactness

open Buffalo.Topos.Part02

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] (hE : GiraudAxioms E)
  {C : Type v} [SmallCategory C] (i : C ⥤ E) [i.Full] [i.Faithful]

/-- The image of `i` is a generating family. -/
def Generates (i : C ⥤ E) : Prop :=
  ∀ (X Y : E) (f g : X ⟶ Y), (∀ (c : C) (h : i.obj c ⟶ X), h ≫ f = h ≫ g) → f = g

variable {i} (hi : Generates i)

include hi in
omit [HasFiniteLimits E] [i.Full] [i.Faithful] in
/-- A cover is tested on the morphisms from the objects of `C`. -/
lemma IsCover.ext_gen {κ : Type*} {Ys : κ → E} {X : E} {g : ∀ j, Ys j ⟶ X} (hg : IsCover g)
    {Z T : E} (a : Z ⟶ X) {u v : Z ⟶ T}
    (h : ∀ (c : C) (k : i.obj c ⟶ Z) (j : κ) (k' : i.obj c ⟶ Ys j), k ≫ a = k' ≫ g j →
      k ≫ u = k ≫ v) : u = v :=
  hg a u v fun j P k k' hk => hi _ _ _ _ fun c l => by
    rw [← Category.assoc, ← Category.assoc]
    exact h c _ j (l ≫ k') (by rw [Category.assoc, hk, Category.assoc])

variable (i) in
/-- The sieve `S` of `c` is covering if its image in `E` is an epimorphic family. -/
def IsEpiSieve {c : C} (S : Sieve c) : Prop :=
  ∀ (T : E) (u v : i.obj c ⟶ T), (∀ {d : C} (f : d ⟶ c), S f → i.map f ≫ u = i.map f ≫ v) → u = v

omit [i.Full] [i.Faithful] in
include hE in
lemma IsEpiSieve.isCover {c : C} {S : Sieve c} (hS : IsEpiSieve i S) :
    IsCover fun f : (Σ d : C, {f : d ⟶ c // S f}) => i.map f.2.val :=
  hE.cover_of_jointlyEpi _ fun u v h => hS _ u v fun {d} f hf => h ⟨d, f, hf⟩

/-- The topology on `C` whose covering sieves are those whose image in `E` is an epimorphic
family. -/
def giraudTopology : GrothendieckTopology C where
  sieves _ := {S | IsEpiSieve i S}
  top_mem' c := fun T u v h => by simpa using h (𝟙 c) trivial
  pullback_stable' := fun {c d S} f hS => fun T u v h => by
    refine IsCover.ext_gen hi (IsEpiSieve.isCover hE hS) (i.map f) fun c' k j k' hk => ?_
    obtain ⟨g, rfl⟩ := i.map_surjective k
    obtain ⟨g', rfl⟩ := i.map_surjective k'
    refine h g ?_
    have h1 : g ≫ f = g' ≫ j.2.val := i.map_injective (by rw [i.map_comp, i.map_comp, hk])
    change S (g ≫ f)
    rw [h1]
    exact S.downward_closed j.2.property g'
  transitive' := fun {c S} hS R hR => fun T u v h => hS _ u v fun {d} f hf =>
    hR hf _ _ _ fun {e} g hg => by
      rw [← Category.assoc, ← Category.assoc, ← i.map_comp]
      exact h _ hg

lemma mem_giraudTopology {c : C} (S : Sieve c) :
    S ∈ giraudTopology hE hi c ↔ IsEpiSieve i S := Iff.rfl

/-- The presheaf `c ↦ Hom(i(c), X)` is a sheaf. -/
theorem isSheaf_hom (X : E) :
    Presheaf.IsSheaf (giraudTopology hE hi) (i.op ⋙ yoneda.obj X) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro c S hS x hx
  obtain ⟨t, ht⟩ := hE.glue (fun f : (Σ d : C, {f : d ⟶ c // S f}) => i.map f.2.val)
    (fun u v h => hS _ u v fun {d} f hf => h ⟨d, f, hf⟩) (fun f => x f.2.val f.2.property)
    fun j k {P} a b hab => hi _ _ _ _ fun e h => by
      obtain ⟨g, hg⟩ := i.map_surjective (h ≫ a)
      obtain ⟨g', hg'⟩ := i.map_surjective (h ≫ b)
      rw [← Category.assoc, ← Category.assoc, ← hg, ← hg']
      exact hx g g' j.2.property k.2.property (i.map_injective (by
        rw [i.map_comp, i.map_comp, hg, hg', Category.assoc, Category.assoc, hab]))
  refine ⟨t, fun d f hf => ht ⟨d, f, hf⟩, fun t' ht' => hS _ _ _ fun {d} f hf => ?_⟩
  exact (ht' f hf).trans (ht ⟨d, f, hf⟩).symm

/-- The functor from `E` to the category of sheaves on `C`. -/
def toSheaf : E ⥤ Sheaf (giraudTopology hE hi) (Type v) where
  obj X := ⟨i.op ⋙ yoneda.obj X, isSheaf_hom hE hi X⟩
  map f := ⟨Functor.whiskerLeft i.op (yoneda.map f)⟩

instance : (toSheaf hE hi).Faithful :=
  ⟨fun {_ _} _ _ h => hi _ _ _ _ fun c k =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) h) (op c)) k⟩

instance : (toSheaf hE hi).Full := ⟨fun {X Y} φ => by
  have hφ : ∀ {c d : C} (f : d ⟶ c) (h : i.obj c ⟶ X),
      φ.hom.app (op d) (i.map f ≫ h) = i.map f ≫ φ.hom.app (op c) h := fun f h =>
    NatTrans.naturality_apply φ.hom f.op h
  obtain ⟨t, ht⟩ := hE.glue (fun h : (Σ c : C, (i.obj c ⟶ X)) => h.2)
    (fun u v h => hi _ _ u v fun c k => h ⟨c, k⟩) (fun h => φ.hom.app (op h.1) h.2)
    fun j k {P} a b hab => hi _ _ _ _ fun e h => by
      obtain ⟨g, hg⟩ := i.map_surjective (h ≫ a)
      obtain ⟨g', hg'⟩ := i.map_surjective (h ≫ b)
      have h1 : i.map g ≫ j.2 = i.map g' ≫ k.2 := by
        rw [hg, hg', Category.assoc, Category.assoc, hab]
      have h2 := ((hφ g j.2).symm.trans (congrArg (φ.hom.app (op e)) h1)).trans (hφ g' k.2)
      rw [hg, hg'] at h2
      exact (Category.assoc _ _ _).symm.trans (h2.trans (Category.assoc _ _ _))
  refine ⟨t, ?_⟩
  ext c h
  exact ht ⟨c.unop, h⟩⟩

section EssSurj

omit [HasFiniteLimits E] [i.Full] in
include hE in
/-- Two elements of the coproduct of the `i(c)` indexed by the sections of a presheaf with the same
value give the same section, or have a source with at most one morphism to every object. -/
lemma section_eq (F : Cᵒᵖ ⥤ Type v) {c : Cofan fun j : (Σ c : C, F.obj (op c)) => i.obj j.1}
    (hc : IsColimit c) {e : C} {j k : Σ c : C, F.obj (op c)} (a : e ⟶ j.1) (b : e ⟶ k.1)
    (h : i.map a ≫ c.inj j = i.map b ≫ c.inj k) :
    F.map a.op j.2 = F.map b.op k.2 ∨ ∀ {T : E} (u v : i.obj e ⟶ T), u = v := by
  by_cases hjk : j = k
  · subst hjk
    have := hE.mono_inj c hc j
    rw [i.map_injective ((cancel_mono _).1 h)]
    exact .inl rfl
  · exact .inr fun u v => hE.eq_of_ne hc hjk h u v

/-- The pairs of morphisms which factor through a relation. -/
def Related {R A Z : E} (r₁ r₂ : R ⟶ A) (u₁ u₂ : Z ⟶ A) : Prop :=
  ∃ t, t ≫ r₁ = u₁ ∧ t ≫ r₂ = u₂

omit [HasFiniteLimits E] in
lemma Related.comp {R A Z Z' : E} {r₁ r₂ : R ⟶ A} (h : Z' ⟶ Z) {u₁ u₂ : Z ⟶ A}
    (hu : Related r₁ r₂ u₁ u₂) : Related r₁ r₂ (h ≫ u₁) (h ≫ u₂) := by
  obtain ⟨t, rfl, rfl⟩ := hu
  exact ⟨h ≫ t, Category.assoc _ _ _, Category.assoc _ _ _⟩

omit [i.Full] [i.Faithful] in
include hE in
/-- For a jointly monomorphic pair, the relation is local. -/
lemma related_local {R A Z : E} {r₁ r₂ : R ⟶ A}
    (hinj : ∀ {Z : E} (a b : Z ⟶ R), a ≫ r₁ = b ≫ r₁ → a ≫ r₂ = b ≫ r₂ → a = b)
    {u₁ u₂ : Z ⟶ A} (Q : ∀ c : C, (i.obj c ⟶ Z) → Prop)
    (hQ : ∀ {T : E} (u v : Z ⟶ T), (∀ c h, Q c h → h ≫ u = h ≫ v) → u = v)
    (h : ∀ c h, Q c h → Related r₁ r₂ (h ≫ u₁) (h ≫ u₂)) : Related r₁ r₂ u₁ u₂ := by
  choose t h₁ h₂ using h
  obtain ⟨s, hs⟩ := hE.glue (fun h : (Σ c : C, {h : i.obj c ⟶ Z // Q c h}) => h.2.val)
    (fun u v h => hQ u v fun c k hk => h ⟨c, k, hk⟩) (fun h => t h.1 h.2.val h.2.property)
    fun j k {P} a b hab => hinj _ _
      (by rw [Category.assoc, Category.assoc, h₁, h₁, reassoc_of% hab])
      (by rw [Category.assoc, Category.assoc, h₂, h₂, reassoc_of% hab])
  refine ⟨s, hQ _ _ fun c h hh => ?_, hQ _ _ fun c h hh => ?_⟩
  · rw [← Category.assoc, hs ⟨c, h, hh⟩, h₁]
  · rw [← Category.assoc, hs ⟨c, h, hh⟩, h₂]

variable (P : Cᵒᵖ ⥤ Type v) {cA : Cofan fun j : (Σ c : C, P.obj (op c)) => i.obj j.1}
  (hA : IsColimit cA)

/-- The pairs of sections of a presheaf with the same restrictions to an object. -/
structure SectionRel (P : Cᵒᵖ ⥤ Type v) : Type v where
  /-- The first section. -/
  left : Σ c : C, P.obj (op c)
  /-- The second section. -/
  right : Σ c : C, P.obj (op c)
  /-- The object. -/
  src : C
  /-- The first morphism. -/
  fst : src ⟶ left.1
  /-- The second morphism. -/
  snd : src ⟶ right.1
  /-- The equality of the restrictions. -/
  eq : P.map fst.op left.2 = P.map snd.op right.2

/-- The morphisms to the coproduct which land in one of the summands. -/
def Lands (cA : Cofan fun j : (Σ c : C, P.obj (op c)) => i.obj j.1) {Z : E} (u : Z ⟶ cA.pt) :
    Prop :=
  ∃ (j : Σ c : C, P.obj (op c)) (a : Z ⟶ i.obj j.1), u = a ≫ cA.inj j

omit [HasFiniteLimits E] [i.Full] [i.Faithful] in
lemma Lands.comp {Z Z' : E} {u : Z ⟶ cA.pt} (hu : Lands P cA u) (h : Z' ⟶ Z) :
    Lands P cA (h ≫ u) := by
  obtain ⟨j, a, rfl⟩ := hu
  exact ⟨j, h ≫ a, (Category.assoc _ _ _).symm⟩

include hE hi hA

omit [i.Full] [i.Faithful] in
/-- Locally, a morphism to the coproduct lands in one of the summands. -/
lemma lands_ext {Z : E} (w : Z ⟶ cA.pt) {T : E} (u v : Z ⟶ T)
    (h : ∀ c (h : i.obj c ⟶ Z), Lands P cA (h ≫ w) → h ≫ u = h ≫ v) : u = v := by
  refine hE.decomp_ext hA w fun j P k k' hk => hi _ _ _ _ fun c l => ?_
  rw [← Category.assoc, ← Category.assoc]
  exact h c _ ⟨j, l ≫ k', by rw [Category.assoc, hk, Category.assoc]⟩

omit [i.Full] [i.Faithful] in
lemma lands_ext₂ {Z : E} (w w' : Z ⟶ cA.pt) {T : E} (u v : Z ⟶ T)
    (h : ∀ c (h : i.obj c ⟶ Z), Lands P cA (h ≫ w) ∧ Lands P cA (h ≫ w') → h ≫ u = h ≫ v) :
    u = v := by
  refine lands_ext hE hi P hA w u v fun c k hk =>
    lands_ext hE hi P hA (k ≫ w') _ _ fun d l hl => ?_
  rw [← Category.assoc, ← Category.assoc]
  refine h d _ ⟨?_, ?_⟩
  · rw [Category.assoc]
    exact hk.comp P l
  · rwa [Category.assoc]

omit [i.Full] [i.Faithful] in
lemma lands_ext₃ {Z : E} (w w' w'' : Z ⟶ cA.pt) {T : E} (u v : Z ⟶ T)
    (h : ∀ c (h : i.obj c ⟶ Z), (Lands P cA (h ≫ w) ∧ Lands P cA (h ≫ w')) ∧
      Lands P cA (h ≫ w'') → h ≫ u = h ≫ v) : u = v := by
  refine lands_ext₂ hE hi P hA w w' u v fun c k hk =>
    lands_ext hE hi P hA (k ≫ w'') _ _ fun d l hl => ?_
  rw [← Category.assoc, ← Category.assoc]
  refine h d _ ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc]
    exact hk.1.comp P l
  · rw [Category.assoc]
    exact hk.2.comp P l
  · rwa [Category.assoc]

omit hE hi hA [HasFiniteLimits E] in
lemma factor_aux {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ R A : E} {t : Z₁ ⟶ R} {q : Z₂ ⟶ R} {g : Z₃ ⟶ Z₁} {g' : Z₃ ⟶ Z₂}
    {l : Z₄ ⟶ Z₃} {l' : Z₄ ⟶ Z₅} {d : Z₅ ⟶ Z₂} {h : Z₆ ⟶ Z₄} {f : Z₆ ⟶ Z₁} {f' : Z₆ ⟶ Z₅}
    (hf : f = h ≫ l ≫ g) (hf' : f' = h ≫ l') (hg : g ≫ t = g' ≫ q) (hl : l ≫ g' = l' ≫ d)
    (r : R ⟶ A) : f ≫ t ≫ r = f' ≫ d ≫ q ≫ r := by
  rw [hf, hf', Category.assoc, Category.assoc, Category.assoc, reassoc_of% hg, reassoc_of% hl]

/-- The relation on the coproduct of the `i(c)` indexed by the sections of a sheaf, which
identifies the sections with the same restrictions. -/
theorem exists_relation (hP : Presieve.IsSheaf (giraudTopology hE hi) P) :
    ∃ (R : E) (r₁ r₂ : R ⟶ cA.pt),
      (∀ {Z : E} (a b : Z ⟶ R), a ≫ r₁ = b ≫ r₁ → a ≫ r₂ = b ≫ r₂ → a = b) ∧
      ∀ {e : C} {j k : Σ c : C, P.obj (op c)} (a : e ⟶ j.1) (b : e ⟶ k.1),
        Related r₁ r₂ (i.map a ≫ cA.inj j) (i.map b ≫ cA.inj k) ↔
          P.map a.op j.2 = P.map b.op k.2 := by
  have := hE.coproducts
  let cD : Cofan fun δ : SectionRel P => i.obj δ.src := Cofan.mk (∐ _) (Sigma.ι _)
  have hD : IsColimit cD := coproductIsCoproduct _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : cD.pt ⟶ cA.pt ⨯ cA.pt, ∀ δ : SectionRel P, cD.inj δ ≫ ρ =
      prod.lift (i.map δ.fst ≫ cA.inj δ.left) (i.map δ.snd ≫ cA.inj δ.right) :=
    ⟨Cofan.IsColimit.desc hD _, fun δ => Cofan.IsColimit.fac hD _ δ⟩
  clear_value cD
  obtain ⟨R, q', m, hqm, hm, hq', -⟩ := hE.exists_factor ρ
  have hr₁ : ∀ δ : SectionRel P, cD.inj δ ≫ q' ≫ m ≫ prod.fst = i.map δ.fst ≫ cA.inj δ.left :=
    fun δ => by rw [reassoc_of% hqm, reassoc_of% hρ, prod.lift_fst]
  have hr₂ : ∀ δ : SectionRel P, cD.inj δ ≫ q' ≫ m ≫ prod.snd = i.map δ.snd ≫ cA.inj δ.right :=
    fun δ => by rw [reassoc_of% hqm, reassoc_of% hρ, prod.lift_snd]
  refine ⟨R, m ≫ prod.fst, m ≫ prod.snd, fun {Z} a b h₁ h₂ => ?_, fun {e j k} a b => ⟨?_, ?_⟩⟩
  · rw [← cancel_mono m]
    exact Limits.prod.hom_ext (by simpa using h₁) (by simpa using h₂)
  · rintro ⟨t, h₁, h₂⟩
    let S : Sieve e :=
      { arrows := fun d f => P.map (f ≫ a).op j.2 = P.map (f ≫ b).op k.2
        downward_closed := fun {d d'} f hf g => by
          have := congrArg (P.map g.op) hf
          simpa using this }
    have hS : S ∈ giraudTopology hE hi e := fun T u v h => by
      refine IsCover.ext_gen hi hq' t fun d g _ g' hg => ?_
      refine hE.decomp_ext hD g' fun δ Q l l' hl => hi _ _ _ _ fun d' h' => ?_
      obtain ⟨f, hf⟩ := i.map_surjective (h' ≫ l ≫ g)
      obtain ⟨f', hf'⟩ := i.map_surjective (h' ≫ l')
      have hgr : ∀ r : R ⟶ cA.pt, i.map f ≫ t ≫ r = i.map f' ≫ cD.inj δ ≫ q' ≫ r :=
        fun r => factor_aux hf hf' hg hl r
      have e₁ : i.map (f ≫ a) ≫ cA.inj j = i.map (f' ≫ δ.fst) ≫ cA.inj δ.left := by
        rw [i.map_comp, i.map_comp, Category.assoc, Category.assoc, ← h₁, hgr, hr₁]
      have e₂ : i.map (f ≫ b) ≫ cA.inj k = i.map (f' ≫ δ.snd) ≫ cA.inj δ.right := by
        rw [i.map_comp, i.map_comp, Category.assoc, Category.assoc, ← h₂, hgr, hr₂]
      have : i.map f ≫ u = i.map f ≫ v := by
        rcases section_eq hE P hA _ _ e₁ with h₃ | h₃
        · rcases section_eq hE P hA _ _ e₂ with h₄ | h₄
          · refine h f ?_
            change P.map _ _ = P.map _ _
            rw [h₃, h₄]
            simpa using congrArg (P.map f'.op) δ.eq
          · exact h₄ _ _
        · exact h₃ _ _
      simpa [hf] using this
    refine (hP S hS).isSeparatedFor.ext fun d f hf => ?_
    have h1 : P.map (f ≫ a).op j.2 = P.map (f ≫ b).op k.2 := hf
    simpa using h1
  · intro h
    exact ⟨cD.inj ⟨j, k, e, a, b, h⟩ ≫ q', by rw [Category.assoc, hr₁],
      by rw [Category.assoc, hr₂]⟩

omit [i.Faithful] in
/-- The relation is an equivalence relation. -/
theorem relation_isEquivRel {R : E} {r₁ r₂ : R ⟶ cA.pt}
    (hinj : ∀ {Z : E} (a b : Z ⟶ R), a ≫ r₁ = b ≫ r₁ → a ≫ r₂ = b ≫ r₂ → a = b)
    (key : ∀ {e : C} {j k : Σ c : C, P.obj (op c)} (a : e ⟶ j.1) (b : e ⟶ k.1),
      Related r₁ r₂ (i.map a ≫ cA.inj j) (i.map b ≫ cA.inj k) ↔
        P.map a.op j.2 = P.map b.op k.2) : IsEquivRel r₁ r₂ := by
  refine ⟨hinj, fun y => ?_, fun a => ?_, fun a b hab => ?_⟩
  · refine related_local hE hinj (fun c h => Lands P cA (h ≫ y))
      (fun u v h => lands_ext hE hi P hA y u v h) fun c h ⟨j, a, hj⟩ => ?_
    obtain ⟨a, rfl⟩ := i.map_surjective a
    rw [hj]
    exact (key a a).2 rfl
  · refine related_local hE hinj
      (fun c h => Lands P cA (h ≫ a ≫ r₁) ∧ Lands P cA (h ≫ a ≫ r₂))
      (fun u v h => lands_ext₂ hE hi P hA _ _ u v h) fun c h ⟨⟨j, x, hj⟩, ⟨k, y, hk⟩⟩ => ?_
    obtain ⟨x, rfl⟩ := i.map_surjective x
    obtain ⟨y, rfl⟩ := i.map_surjective y
    rw [hj, hk]
    refine (key y x).2 ((key x y).1 ?_).symm
    rw [← hj, ← hk]
    exact Related.comp h ⟨a, rfl, rfl⟩
  · refine related_local hE hinj
      (fun c h => (Lands P cA (h ≫ a ≫ r₁) ∧ Lands P cA (h ≫ a ≫ r₂)) ∧ Lands P cA (h ≫ b ≫ r₂))
      (fun u v h => lands_ext₃ hE hi P hA _ _ _ u v h)
      fun c h ⟨⟨⟨j, x, hj⟩, ⟨k, y, hk⟩⟩, ⟨l, z, hl⟩⟩ => ?_
    obtain ⟨x, rfl⟩ := i.map_surjective x
    obtain ⟨y, rfl⟩ := i.map_surjective y
    obtain ⟨z, rfl⟩ := i.map_surjective z
    rw [hj, hl]
    refine (key x z).2 (((key x y).1 ?_).trans ((key y z).1 ?_))
    · rw [← hj, ← hk]
      exact Related.comp h ⟨a, rfl, rfl⟩
    · rw [← hl, ← hk, hab]
      exact Related.comp h ⟨b, rfl, rfl⟩

omit hA

/-- Every sheaf on `C` is isomorphic to the image of an object of `E`: the quotient of the
coproduct of the `i(c)` indexed by its sections. -/
theorem exists_iso_toSheaf (F : Sheaf (giraudTopology hE hi) (Type v)) :
    ∃ X : E, Nonempty (F ≅ (toSheaf hE hi).obj X) := by
  have := hE.coproducts
  have hF := (isSheaf_iff_isSheaf_of_type _ _).1 F.property
  let P : Cᵒᵖ ⥤ Type v := F.obj
  let cA : Cofan fun j : (Σ c : C, P.obj (op c)) => i.obj j.1 := Cofan.mk (∐ _) (Sigma.ι _)
  have hA : IsColimit cA := coproductIsCoproduct _
  clear_value cA
  obtain ⟨R, r₁, r₂, hinj, key⟩ := exists_relation hE hi P hA hF
  have hrel := relation_isEquivRel hE hi P hA hinj key
  obtain ⟨q, ⟨hq⟩, hk, -⟩ := hE.quotient r₁ r₂ hrel
  have hcov : IsCover fun _ : Unit => q.π := hE.cover_quotient hrel hq
  have hq_iff : ∀ {Z : E} (u v : Z ⟶ cA.pt), u ≫ q.π = v ≫ q.π ↔ Related r₁ r₂ u v := by
    intro Z u v
    refine ⟨fun h => ⟨hk.lift u v h, hk.lift_fst _ _ _, hk.lift_snd _ _ _⟩, ?_⟩
    rintro ⟨t, rfl, rfl⟩
    rw [Category.assoc, Category.assoc, q.condition]
  let θ (c : C) (s : P.obj (op c)) : i.obj c ⟶ q.pt := cA.inj ⟨c, s⟩ ≫ q.π
  have hθ : ∀ {c d : C} (f : d ⟶ c) (s : P.obj (op c)),
      θ d (P.map f.op s) = i.map f ≫ θ c s := by
    intro c d f s
    have h := (key (𝟙 d) f (j := ⟨d, P.map f.op s⟩) (k := ⟨c, s⟩)).2 (by simp)
    rw [i.map_id, Category.id_comp, ← hq_iff, Category.assoc] at h
    exact h
  have hθi : ∀ {c : C} (s s' : P.obj (op c)), θ c s = θ c s' → s = s' := by
    intro c s s' h
    have h1 := (key (𝟙 c) (𝟙 c) (j := ⟨c, s⟩) (k := ⟨c, s'⟩)).1 (by
      rw [i.map_id, Category.id_comp, Category.id_comp, ← hq_iff]
      exact h)
    simpa using h1
  have hθs : ∀ {c : C} (x : i.obj c ⟶ q.pt), ∃ s, θ c s = x := by
    intro c x
    let S : Sieve c :=
      { arrows := fun d f => ∃ s, θ d s = i.map f ≫ x
        downward_closed := by
          rintro d d' f ⟨s, hs⟩ g
          exact ⟨P.map g.op s, by rw [hθ, hs, i.map_comp, Category.assoc]⟩ }
    have hS : S ∈ giraudTopology hE hi c := fun T u v h => by
      refine IsCover.ext_gen hi hcov x fun d g _ g' hg => ?_
      refine hE.decomp_ext hA g' fun j Q l l' hl => hi _ _ _ _ fun d' h' => ?_
      obtain ⟨f, hf⟩ := i.map_surjective (h' ≫ l ≫ g)
      obtain ⟨f', hf'⟩ := i.map_surjective (h' ≫ l')
      have : i.map f ≫ u = i.map f ≫ v := by
        refine h f ⟨P.map f'.op j.2, ?_⟩
        rw [hθ]
        have h1 := factor_aux hf hf' hg hl (𝟙 _)
        simpa using h1.symm
      simpa [hf] using this
    choose s hs using fun (d : C) (f : d ⟶ c) (hf : S f) => hf
    obtain ⟨t, ht, -⟩ := hF S hS (fun d f hf => s d f hf)
      (fun d₁ d₂ e g₁ g₂ f₁ f₂ h₁ h₂ h => hθi _ _ (by
        rw [hθ, hθ, hs, hs, ← Category.assoc, ← Category.assoc, ← i.map_comp, ← i.map_comp, h]))
    refine ⟨t, hS _ _ _ fun {d} f hf => ?_⟩
    rw [← hθ, ← hs d f hf]
    exact congrArg (θ d) (ht f hf)
  let φ : F ⟶ (toSheaf hE hi).obj q.pt :=
    ⟨{ app := fun c => ↾fun s => θ c.unop s
       naturality := fun c d f => by
        ext s
        exact hθ f.unop s }⟩
  have h1 : ∀ c, IsIso (φ.hom.app c) := fun c =>
    (isIso_iff_bijective _).2 ⟨fun s s' h => hθi s s' h, fun x => hθs x⟩
  have h2 : IsIso φ.hom := NatIso.isIso_of_isIso_app _
  have h3 : IsIso φ := (isIso_iff_of_reflects_iso φ (sheafToPresheaf _ _)).1 h2
  exact ⟨q.pt, ⟨asIso φ⟩⟩

end EssSurj

instance : (toSheaf hE hi).IsEquivalence where
  essSurj := ⟨fun F => by
    obtain ⟨X, ⟨e⟩⟩ := exists_iso_toSheaf hE hi F
    exact ⟨X, ⟨e.symm⟩⟩⟩

/-- Every category satisfying Giraud's axioms is equivalent to the category of the sheaves on any
small generating full subcategory `C`, for the topology of the epimorphic families. -/
noncomputable def giraudEquivalence : E ≌ Sheaf (giraudTopology hE hi) (Type v) :=
  (toSheaf hE hi).asEquivalence

/-! ## Reflective subcategories -/

section Reflective

variable {D : Type*} [Category.{v} D] {T : Type u} [Category.{v} T]

/-- In a reflective full subcategory with left exact reflection, the colimits are universal if the
colimits of the same diagram in the ambient category are so. -/
lemma universal_of_reflective [HasFiniteLimits D] {L : D ⥤ T} {N : T ⥤ D} (adj : L ⊣ N)
    [N.Full] [N.Faithful] [PreservesFiniteLimits L] {K : Type*} [Category* K]
    [HasColimitsOfShape K D] {F : K ⥤ T} {c : Cocone F}
    (hu : ∀ d : Cocone (F ⋙ N), IsColimit d → IsUniversalColimit d) (hc : IsColimit c) :
    IsUniversalColimit c := by
  have h1 : IsUniversalColimit (L.mapCocone (colimit.cocone (F ⋙ N))) :=
    (hu _ (colimit.isColimit _)).map_reflective adj
  let e : F ≅ (F ⋙ N) ⋙ L :=
    (Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F (asIso adj.counit).symm ≪≫
      (Functor.associator _ _ _).symm
  have h2 := h1.precompose_isIso e.hom
  exact h2.of_iso (h2.isColimit.uniqueUpToIso hc)

/-- A reflective full subcategory with left exact reflection of a category satisfying Giraud's
axioms satisfies them. -/
theorem GiraudAxioms.of_reflective (hD : GiraudAxioms D) {L : D ⥤ T} {N : T ⥤ D} (adj : L ⊣ N)
    [N.Full] [N.Faithful] [PreservesFiniteLimits L] (hco : HasColimitsOfSize.{0, 0} D) :
    GiraudAxioms T := by
  have := hD.finiteLimits
  have := hD.coproducts
  let r : Reflective N := { L := L, adj := adj }
  have h0 : HasFiniteLimits T := ⟨fun J _ _ => hasLimitsOfShape_of_reflective N⟩
  have h1 : HasCoproducts.{v} T := ⟨fun ι => hasColimitsOfShape_of_reflective N⟩
  have hcolim : ∀ {K : Type} [Category.{0} K], HasColimitsOfShape K T := fun {K _} =>
    have : HasColimitsOfShape K D := inferInstance
    hasColimitsOfShape_of_reflective N
  have hLpres : PreservesColimitsOfSize.{v, v} L := adj.leftAdjoint_preservesColimits
  have hcop : ∀ {ι : Type v} {Xs : ι → T} (c : Cofan Xs), IsColimit c → IsUniversalColimit c := by
    intro ι Xs c hc
    refine universal_of_reflective adj (fun d hd => ?_) hc
    exact universal_transport (F := Discrete.functor Xs ⋙ N)
      (G := Discrete.functor fun i => N.obj (Xs i)) (Discrete.natIso fun _ => Iso.refl _)
      (hD.universal_coproduct _ (coproductIsCoproduct _)) hd
  -- the coproducts of `T` are the images of those of `D`
  have hι : ∀ {ι : Type v} {Xs : ι → T} (c : Cofan Xs) (_ : IsColimit c),
      ∃ e : c.pt ≅ L.obj (∐ fun i => N.obj (Xs i)), ∀ i,
        c.inj i ≫ e.hom =
          inv (adj.counit.app (Xs i)) ≫ L.map (Sigma.ι (fun i => N.obj (Xs i)) i) := by
    intro ι Xs c hc
    let d : Cofan Xs := Cofan.mk (L.obj (∐ fun i => N.obj (Xs i)))
      fun i => inv (adj.counit.app (Xs i)) ≫ L.map (Sigma.ι (fun i => N.obj (Xs i)) i)
    have hd₀ : IsColimit (Cofan.mk (L.obj (∐ fun i => N.obj (Xs i)))
        fun i => L.map (Sigma.ι (fun i => N.obj (Xs i)) i)) :=
      isColimitCofanMkObjOfIsColimit L _ _ (coproductIsCoproduct _)
    have hd : IsColimit d := Cofan.IsColimit.mk _
      (fun s => Cofan.IsColimit.desc hd₀ fun i => adj.counit.app (Xs i) ≫ s.inj i)
      (fun s i => by
        refine (Category.assoc _ _ _).trans ?_
        exact (congrArg (_ ≫ ·) (Cofan.IsColimit.fac hd₀ _ i)).trans (by simp))
      fun s m hm => Cofan.IsColimit.hom_ext hd₀ _ _ fun i => by
        rw [Cofan.IsColimit.fac, ← hm i]
        simp [d]
    exact ⟨hc.coconePointUniqueUpToIso hd, fun i => hc.comp_coconePointUniqueUpToIso_hom hd ⟨i⟩⟩
  refine ⟨h0, h1, hcop, fun {ι Xs} c hc i => ?_, fun {ι Xs} c hc i j hij P a b hab => ?_,
    fun {R Y} r₁ r₂ hr => ?_, ?_⟩
  · obtain ⟨e, he⟩ := hι c hc
    have : Mono (Sigma.ι (fun i => N.obj (Xs i)) i) :=
      hD.mono_inj _ (coproductIsCoproduct _) i
    have h2 : Mono (c.inj i ≫ e.hom) := by rw [he]; infer_instance
    exact mono_of_mono _ e.hom
  · obtain ⟨e, he⟩ := hι c hc
    let A := pullback (Sigma.ι (fun i => N.obj (Xs i)) i) (Sigma.ι (fun i => N.obj (Xs i)) j)
    obtain ⟨hA⟩ := hD.disjoint _ (coproductIsCoproduct fun i => N.obj (Xs i)) i j hij
      (pullback.fst _ _ : A ⟶ _) (pullback.snd _ _) pullback.condition
    have hLA : IsInitial (L.obj A) := hA.isInitialObj L A
    have hp := (IsPullback.of_hasPullback (Sigma.ι (fun i => N.obj (Xs i)) i)
      (Sigma.ι (fun i => N.obj (Xs i)) j)).map L
    refine isInitial_of_universal hcop hLA (hp.lift (a ≫ inv (adj.counit.app (Xs i)))
      (b ≫ inv (adj.counit.app (Xs j))) ?_)
    rw [Category.assoc, Category.assoc, ← he, ← he, reassoc_of% hab]
  · have hN := isEquivRel_map adj hr
    obtain ⟨d, ⟨hd⟩, hp, hu⟩ := hD.quotient _ _ hN
    have : HasCoequalizers T := hcolim
    let εR : R ≅ L.obj (N.obj R) := (asIso (adj.counit.app R)).symm
    let εY : Y ≅ L.obj (N.obj Y) := (asIso (adj.counit.app Y)).symm
    have hr : ∀ r : R ⟶ Y, r ≫ εY.hom = εR.hom ≫ L.map (N.map r) := fun r => by
      change r ≫ inv (adj.counit.app Y) = inv (adj.counit.app R) ≫ _
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (adj.counit.naturality r).symm
    have h₁ := hr r₁
    have h₂ := hr r₂
    have hpL := hp.map L
    have hdL := isColimitCoforkMapOfIsColimit L d.condition
      (hd.ofIsoColimit (Cofork.isoCoforkOfπ d))
    let c : Cofork r₁ r₂ := Cofork.ofπ (εY.hom ≫ L.map d.π) (by
      rw [reassoc_of% h₁, reassoc_of% h₂, ← L.map_comp, d.condition, L.map_comp])
    have hc : IsColimit c := Cofork.IsColimit.mk _
      (fun s => Cofork.IsColimit.desc hdL (εY.inv ≫ s.π) (by
        rw [← cancel_epi εR.hom, ← reassoc_of% h₁, ← reassoc_of% h₂]
        simp [s.condition]))
      (fun s => by
        refine (Category.assoc _ _ _).trans ?_
        exact (congrArg (_ ≫ ·) (Cofork.IsColimit.π_desc' hdL _ _)).trans (by simp))
      fun s m hm => Cofork.IsColimit.hom_ext hdL (by
        rw [Cofork.IsColimit.π_desc', ← hm]
        simp [c])
    refine ⟨c, ⟨hc⟩, ?_, universal_of_reflective adj (fun d' hd' => ?_) hc⟩
    · exact IsPullback.of_iso hpL εR.symm εY.symm εY.symm (Iso.refl _) (by simp [εR, εY])
        (by simp [εR, εY]) (by simp [c]) (by simp [c])
    · exact universal_transport (diagramIsoParallelPair (parallelPair r₁ r₂ ⋙ N)) hu hd'
  · obtain ⟨ι, G, hG⟩ := hD.generator
    refine ⟨ι, fun i => L.obj (G i), fun {E F} f g h => N.map_injective (hG _ _ fun i k => ?_)⟩
    apply (adj.homEquiv _ _).symm.injective
    rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_right_symm]
    exact h i _

end Reflective

/-! ## Giraud's theorem -/

section Giraud

omit [HasFiniteLimits E]

/-- The full subcategory on a generating family. -/
lemma generates_inducedFunctor {ι : Type v} {G : ι → E} (hG : IsSeparatingFamily G) :
    Generates (inducedFunctor G) := fun _ _ f g h => hG f g h

/-- URU5jgTvjhU-35591 (9:53:11) [prop] The topoi in the sense of Giraud's axioms are exactly the
categories equivalent to a category of sheaves of sets on a small site. -/
@[buffalo "URU5jgTvjhU-35591"]
theorem isGiraudTopos_iff_exists_sheaf : IsGiraudTopos E ↔
    ∃ (C : Type v) (_ : SmallCategory C) (J : GrothendieckTopology C),
      Nonempty (E ≌ Sheaf J (Type v)) := by
  constructor
  · intro h
    have hE := isGiraudTopos_iff.1 h
    have := hE.finiteLimits
    obtain ⟨ι, G, hG⟩ := hE.generator
    exact ⟨InducedCategory E G, inferInstance, _,
      ⟨giraudEquivalence hE (generates_inducedFunctor hG)⟩⟩
  · rintro ⟨C, _, J, ⟨e⟩⟩
    exact isGiraudTopos_of_equivalence e.symm (sheaf_isGiraudTopos J)

variable (i) in
/-- The functor `X ↦ Hom(i(-), X)`. -/
abbrev restrictedYoneda : E ⥤ Cᵒᵖ ⥤ Type v := yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj i.op

include hE hi in
/-- URU5jgTvjhU-35463 (9:51:03) [prop] For every small generating full subcategory `C` of a topos
`E` (in the sense of Giraud's axioms), the functor `E → Ĉ` is fully faithful and has a left exact
left adjoint. -/
@[buffalo "URU5jgTvjhU-35463"]
theorem restrictedYoneda_reflective : Nonempty (restrictedYoneda i).FullyFaithful ∧
    ∃ L : (Cᵒᵖ ⥤ Type v) ⥤ E, Nonempty (L ⊣ restrictedYoneda i) ∧ PreservesFiniteLimits L := by
  have := hE.finiteLimits
  let e := giraudEquivalence hE hi
  have hff : (e.functor ⋙ sheafToPresheaf (giraudTopology hE hi) (Type v)).FullyFaithful :=
    e.fullyFaithfulFunctor.comp (fullyFaithfulSheafToPresheaf _ _)
  have hadj := (sheafificationAdjunction (giraudTopology hE hi) (Type v)).comp e.symm.toAdjunction
  exact ⟨⟨hff⟩, _, ⟨hadj⟩, comp_preservesFiniteLimits _ _⟩

/-- URU5jgTvjhU-35193 (9:46:33) [thm] (Giraud) `E` is a topos if and only if there are a small
category `C` and a fully faithful functor `E → Ĉ` with a left exact left adjoint. -/
@[buffalo "URU5jgTvjhU-35193"]
theorem isGiraudTopos_iff_exists_presheaf : IsGiraudTopos E ↔
    ∃ (C : Type v) (_ : SmallCategory C) (N : E ⥤ Cᵒᵖ ⥤ Type v) (L : (Cᵒᵖ ⥤ Type v) ⥤ E),
      N.Full ∧ N.Faithful ∧ Nonempty (L ⊣ N) ∧ PreservesFiniteLimits L := by
  constructor
  · intro h
    have hE := isGiraudTopos_iff.1 h
    have := hE.finiteLimits
    obtain ⟨ι, G, hG⟩ := hE.generator
    obtain ⟨⟨h1⟩, L, hL, h2⟩ := restrictedYoneda_reflective hE (generates_inducedFunctor hG)
    exact ⟨InducedCategory E G, inferInstance, _, L, h1.full, h1.faithful, hL, h2⟩
  · rintro ⟨C, _, N, L, h1, h2, ⟨adj⟩, h3⟩
    have hD : GiraudAxioms (Cᵒᵖ ⥤ Type v) :=
      isGiraudTopos_iff.1 (isGiraudTopos_of_equivalence (sheafBotEquivalence (Type v))
        (sheaf_isGiraudTopos _))
    exact isGiraudTopos_iff.2 (hD.of_reflective adj inferInstance)

/-- URU5jgTvjhU-31258 (8:40:58) [prop] In a topos, for a small full subcategory `C`, it amounts to
the same whether the functor `X ↦ Hom(-, X)` from `E` to the presheaves on `C` is faithful, fully
faithful, conservative, or conservative on the monomorphisms (the definition of a generating
family). -/
@[buffalo "URU5jgTvjhU-31258"]
theorem generating_tfae (h : IsGiraudTopos E) : List.TFAE
    [(restrictedYoneda i).Faithful,
      (restrictedYoneda i).Full ∧ (restrictedYoneda i).Faithful,
      (restrictedYoneda i).ReflectsIsomorphisms,
      Part01.IsGeneratingFamily i.obj] := by
  have hE := isGiraudTopos_iff.1 h
  have := hE.finiteLimits
  tfae_have 1 → 2 := fun h1 => by
    have hi : Generates i := fun X Y f g hfg => (restrictedYoneda i).map_injective (by
      ext c k
      exact hfg c.unop k)
    obtain ⟨⟨h2⟩, -⟩ := restrictedYoneda_reflective hE hi
    exact ⟨h2.full, h2.faithful⟩
  tfae_have 2 → 3 := fun ⟨_, _⟩ => inferInstance
  tfae_have 3 → 4 := fun h1 X Y m _ hm => by
    have h2 : IsIso ((restrictedYoneda i).map m) :=
      (NatTrans.isIso_iff_isIso_app _).2 fun c => (isIso_iff_bijective _).2 (hm c.unop)
    exact isIso_of_reflects_iso m (restrictedYoneda i)
  tfae_have 4 → 1 := fun h1 => ⟨fun {X Y} f g hfg =>
    IsGeneratingFamily.isSeparatingFamily h1 f g fun c k =>
      ConcreteCategory.congr_hom (NatTrans.congr_app hfg (op c)) k⟩
  tfae_finish

end Giraud

end Buffalo.Topos.Exactness
