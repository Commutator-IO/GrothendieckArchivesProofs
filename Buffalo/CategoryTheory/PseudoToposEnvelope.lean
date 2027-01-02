/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.FilteredLexColimit
public import Buffalo.CategoryTheory.PseudoToposLocal
public import Buffalo.CategoryTheory.ToposDiaconescu
public import Buffalo.CategoryTheory.ToposPart06b
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the envelope of a small category among pseudo-topoi

Let `C` be a small category with finite limits and let `E` be a pseudo-topos. The functors
`Ĉ ⥤ E` which commute with small colimits and finite limits correspond to the left exact functors
`C ⥤ E`. The proof uses local arguments in `E`; there is no hypothesis on generators.

## Main definitions

* `Locally T Φ`: the arrows to `T` satisfying `Φ` are jointly epimorphic.

## Main results

* `locally_common`: two elements of a presheaf with the same image come locally from a relation;
* `preservesFiniteLimits_of_yoneda`: a cocontinuous functor `Ĉ ⥤ E` whose restriction to `C` is
  left exact is left exact;
* `pseudoTopos_envelope`: the equivalence;
* `isPseudoTopos_presheaf`: the category `Ĉ` is a pseudo-topos.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Pseudo

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

variable {E : Type u} [Category.{v} E]

/-! ## Local arguments -/

/-- The arrows with target `T` which satisfy `Φ` form an epimorphic family. -/
def Locally (T : E) (Φ : ∀ ⦃P : E⦄, (P ⟶ T) → Prop) : Prop :=
  ∀ ⦃Z : E⦄ (u w : T ⟶ Z), (∀ ⦃P : E⦄ (k : P ⟶ T), Φ k → k ≫ u = k ≫ w) → u = w

lemma Locally.bind {T : E} {Φ Ψ : ∀ ⦃P : E⦄, (P ⟶ T) → Prop} (h : Locally T Φ)
    (h' : ∀ ⦃P : E⦄ (k : P ⟶ T), Φ k → Locally P fun _ l => Ψ (l ≫ k)) : Locally T Ψ :=
  fun _ u w H => h u w fun _ k hk => h' k hk _ _ fun _ l hl => by
    rw [← Category.assoc, ← Category.assoc, H _ hl]

lemma Locally.of_forall {T : E} {Φ : ∀ ⦃P : E⦄, (P ⟶ T) → Prop} (h : ∀ ⦃P : E⦄ (k : P ⟶ T), Φ k) :
    Locally T Φ := fun _ u w H => by simpa using H (𝟙 T) (h _)

lemma Locally.mono {T : E} {Φ Ψ : ∀ ⦃P : E⦄, (P ⟶ T) → Prop} (h : Locally T Φ)
    (h' : ∀ ⦃P : E⦄ (k : P ⟶ T), Φ k → Ψ k) : Locally T Ψ :=
  fun _ u w H => h u w fun _ k hk => H k (h' k hk)

lemma locally_of_cover {κ : Type*} {Ys : κ → E} {X : E} {g : ∀ j, Ys j ⟶ X} (hg : IsCover g)
    {T : E} (a : T ⟶ X) : Locally T fun P k => ∃ (j : κ) (k' : P ⟶ Ys j), k ≫ a = k' ≫ g j :=
  fun _ u w H => hg a u w fun j _ k k' h => H k ⟨j, k', h⟩

variable [HasFiniteLimits E] (hE : PseudoGiraudAxioms E)

include hE

/-- An arrow which factors locally through a monomorphism factors through it. -/
lemma exists_factor_of_locally {Q X T : E} (m : Q ⟶ X) [Mono m] (a : T ⟶ X)
    (h : Locally T fun P k => ∃ k' : P ⟶ Q, k' ≫ m = k ≫ a) : ∃ a' : T ⟶ Q, a' ≫ m = a := by
  have : Epi (pullback.fst a m) := ⟨fun u w huw => h u w fun P k ⟨k', hk⟩ => by
    rw [← pullback.lift_fst k k' hk.symm, Category.assoc, Category.assoc, huw]⟩
  have := hE.balanced (pullback.fst a m)
  exact ⟨inv (pullback.fst a m) ≫ pullback.snd a m, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

/-! ## The elements of a presheaf -/

variable {C : Type v} [SmallCategory C] (L : (Cᵒᵖ ⥤ Type v) ⥤ E)

omit [HasFiniteLimits E] hE in
/-- The arrow `L(c) → L(P)` given by an element of `P(c)`. -/
def el {P : Cᵒᵖ ⥤ Type v} {c : C} (x : P.obj (op c)) : L.obj (yoneda.obj c) ⟶ L.obj P :=
  L.map (yonedaEquiv.symm x)

omit [HasFiniteLimits E] hE in
lemma map_el {P : Cᵒᵖ ⥤ Type v} {c d : C} (f : d ⟶ c) (x : P.obj (op c)) :
    L.map (yoneda.map f) ≫ el L x = el L (P.map f.op x) := by
  rw [el, el, ← L.map_comp]
  exact congrArg L.map (yonedaEquiv.injective (by
    rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))

omit [HasFiniteLimits E] hE in
lemma el_map {P Q : Cᵒᵖ ⥤ Type v} (φ : P ⟶ Q) {c : C} (x : P.obj (op c)) :
    el L x ≫ L.map φ = el L (φ.app _ x) := by
  rw [el, el, ← L.map_comp]
  exact congrArg L.map (yonedaEquiv.injective (by simp [yonedaEquiv_comp]))

variable [L.IsLeftAdjoint]

omit [HasFiniteLimits E] hE in
lemma el_ext {P : Cᵒᵖ ⥤ Type v} {Z : E} {u w : L.obj P ⟶ Z}
    (h : ∀ (c : C) (x : P.obj (op c)), el L x ≫ u = el L x ≫ w) : u = w := by
  let adj := Adjunction.ofIsLeftAdjoint L
  refine (adj.homEquiv _ _).injective (NatTrans.ext (funext fun c => ?_))
  ext x
  have h1 := congrArg (adj.homEquiv _ _) (h c.unop x)
  rw [el, adj.homEquiv_naturality_left, adj.homEquiv_naturality_left] at h1
  have h2 := congrArg (fun z => z.app c (𝟙 c.unop)) h1
  have h3 : (yonedaEquiv.symm x).app c (𝟙 c.unop) = x := yonedaEquiv.apply_symm_apply x
  exact (congrArg ((adj.homEquiv _ _ u).app c) h3).symm.trans
    (Eq.trans h2 (congrArg ((adj.homEquiv _ _ w).app c) h3))

/-- Every arrow to `L(P)` comes locally from an element of `P`. -/
lemma locally_el {P : Cᵒᵖ ⥤ Type v} {T : E} (a : T ⟶ L.obj P) :
    Locally T fun Q k => ∃ (c : C) (x : P.obj (op c)) (k' : Q ⟶ L.obj (yoneda.obj c)),
      k ≫ a = k' ≫ el L x := by
  have h : IsCover fun s : (Σ c : C, P.obj (op c)) => el L s.2 :=
    hE.cover_of_jointlyEpi (fun s : (Σ c : C, P.obj (op c)) => el L s.2)
    fun u w h => el_ext L fun c x => h ⟨c, x⟩
  exact (locally_of_cover h a).mono fun _ _ ⟨⟨c, x⟩, k', hk⟩ => ⟨c, x, k', hk⟩

omit [HasFiniteLimits E] hE in
/-- A compatible family of arrows glues. -/
lemma exists_glue {P : Cᵒᵖ ⥤ Type v} {Z : E}
    (t : ∀ (c : C), P.obj (op c) → (L.obj (yoneda.obj c) ⟶ Z))
    (ht : ∀ (c d : C) (f : d ⟶ c) (x : P.obj (op c)),
      L.map (yoneda.map f) ≫ t c x = t d (P.map f.op x)) :
    ∃ w : L.obj P ⟶ Z, ∀ c x, el L x ≫ w = t c x := by
  let adj := Adjunction.ofIsLeftAdjoint L
  let φ : P ⟶ L.rightAdjoint.obj Z :=
    { app := fun c => ↾fun x => yonedaEquiv (adj.homEquiv _ _ (t c.unop x))
      naturality := fun c d f => by
        ext x
        have h1 := congrArg (fun z => yonedaEquiv (adj.homEquiv _ _ z)) (ht _ _ f.unop x)
        refine h1.symm.trans ?_
        rw [adj.homEquiv_naturality_left]
        exact (yonedaEquiv_naturality _ _).symm }
  refine ⟨(adj.homEquiv _ _).symm φ, fun c x => (adj.homEquiv _ _).injective ?_⟩
  rw [el, adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
  exact yonedaEquiv.injective (by simp [yonedaEquiv_comp, φ])

/-! ## The elements of a presheaf with the same image -/

section Common

variable [HasFiniteLimits C] [PreservesFiniteLimits (yoneda ⋙ L)]

omit [HasFiniteLimits E] in
/-- The summands of a coproduct cover it. -/
lemma locally_inj {ι : Type v} {Xs : ι → E} {c : Cofan Xs} (hc : IsColimit c) {T : E}
    [HasFiniteLimits E] (a : T ⟶ c.pt) :
    Locally T fun P k => ∃ (i : ι) (k' : P ⟶ Xs i), k ≫ a = k' ≫ c.inj i := by
  have h : IsCover fun i => c.inj i := hE.cover_of_jointlyEpi (fun i => c.inj i)
    fun u w h => Cofan.IsColimit.hom_ext hc _ _ h
  exact locally_of_cover h a

omit [HasFiniteLimits C] [PreservesFiniteLimits (yoneda ⋙ L)] [L.IsLeftAdjoint]
  [HasFiniteLimits E] hE in
/-- Two arrows `T → L(c)`, `T → L(d)` come from an arrow `T → L(e)` and arrows `e → c`, `e → d`
which identify the restrictions of `x` and `y`. -/
def Common (P : Cᵒᵖ ⥤ Type v) {T : E} {c d : C} (x : P.obj (op c)) (y : P.obj (op d))
    (a : T ⟶ L.obj (yoneda.obj c)) (b : T ⟶ L.obj (yoneda.obj d)) : Prop :=
  ∃ (e : C) (p : e ⟶ c) (q : e ⟶ d) (k : T ⟶ L.obj (yoneda.obj e)),
    P.map p.op x = P.map q.op y ∧ a = k ≫ L.map (yoneda.map p) ∧ b = k ≫ L.map (yoneda.map q)

omit [HasFiniteLimits C] [PreservesFiniteLimits (yoneda ⋙ L)] [L.IsLeftAdjoint]
  [HasFiniteLimits E] hE in
lemma map_op_comp (P : Cᵒᵖ ⥤ Type v) {c d e : C} (f : e ⟶ d) (g : d ⟶ c) (x : P.obj (op c)) :
    P.map (f ≫ g).op x = P.map f.op (P.map g.op x) := by
  rw [op_comp, Functor.map_comp]
  rfl

/-- The relations between the elements of a presheaf. -/
structure Rel (P : Cᵒᵖ ⥤ Type v) : Type v where
  /-- The first element. -/
  fst : Σ c : C, P.obj (op c)
  /-- The second element. -/
  snd : Σ c : C, P.obj (op c)
  /-- The source of the two arrows. -/
  src : C
  /-- The first arrow. -/
  p : src ⟶ fst.1
  /-- The second arrow. -/
  q : src ⟶ snd.1
  eq : P.map p.op fst.2 = P.map q.op snd.2

/-- Two elements of `P` with the same image in `L(P)` are locally related by the restrictions of the
elements of `P`. -/
theorem locally_common {P : Cᵒᵖ ⥤ Type v} {T : E} {c d : C} (x : P.obj (op c)) (y : P.obj (op d))
    (a : T ⟶ L.obj (yoneda.obj c)) (b : T ⟶ L.obj (yoneda.obj d)) (h : a ≫ el L x = b ≫ el L y) :
    Locally T fun _ k => Common L P x y (k ≫ a) (k ≫ b) := by
  have := hE.coproducts
  let ι := Σ c : C, P.obj (op c)
  let Us (i : ι) : E := L.obj (yoneda.obj i.1)
  let cU : Cofan Us := Cofan.mk (∐ Us) (Sigma.ι Us)
  have hU : IsColimit cU := coproductIsCoproduct Us
  have hmono := hE.mono_inj cU hU
  let Vs (s : Rel P) : E := L.obj (yoneda.obj s.src)
  let cV : Cofan Vs := Cofan.mk (∐ Vs) (Sigma.ι Vs)
  have hV : IsColimit cV := coproductIsCoproduct Vs
  let r (s : Rel P) : Vs s ⟶ cU.pt ⨯ cU.pt := prod.lift
    (L.map (yoneda.map s.p) ≫ cU.inj s.fst) (L.map (yoneda.map s.q) ≫ cU.inj s.snd)
  obtain ⟨Q, q, m, hm, hmono', hcov, -⟩ := hE.exists_factor (Cofan.IsColimit.desc hV r)
  have hinj (s : Rel P) : cV.inj s ≫ q ≫ m = r s := by rw [hm, Cofan.IsColimit.fac]
  let R (T : E) (u w : T ⟶ cU.pt) : Prop := ∃ (i j : ι) (a : T ⟶ Us i) (b : T ⟶ Us j),
    u = a ≫ cU.inj i ∧ w = b ≫ cU.inj j ∧ Common L P i.2 j.2 a b
  have rep {T : E} (t : T ⟶ Q) :
      Locally T fun S k => R S (k ≫ t ≫ m ≫ prod.fst) (k ≫ t ≫ m ≫ prod.snd) := by
    refine (locally_of_cover hcov t).bind fun S k ⟨_, k', hk⟩ => ?_
    refine (locally_inj hE hV k').mono fun S' l ⟨s, l', hl⟩ => ?_
    have h1 : (l ≫ k) ≫ t ≫ m = l' ≫ r s := by
      rw [Category.assoc, reassoc_of% hk, reassoc_of% hl, ← hinj]
    refine ⟨s.fst, s.snd, l' ≫ L.map (yoneda.map s.p),
      l' ≫ L.map (yoneda.map s.q), ?_, ?_, _, _, _, l', s.eq, rfl, rfl⟩
    · have h2 := congrArg (· ≫ prod.fst) h1
      simpa [r] using h2
    · have h2 := congrArg (· ≫ prod.snd) h1
      simpa [r] using h2
  have fac {T : E} (u w : T ⟶ cU.pt) (h : Locally T fun S k => R S (k ≫ u) (k ≫ w)) :
      ∃ t : T ⟶ Q, t ≫ m ≫ prod.fst = u ∧ t ≫ m ≫ prod.snd = w := by
    obtain ⟨t, ht⟩ := exists_factor_of_locally hE m (prod.lift u w) (h.mono (by
      rintro S k ⟨i, j, a, b, h1, h2, e, p, p', k', h3, rfl, rfl⟩
      refine ⟨k' ≫ cV.inj ⟨i, j, e, p, p', h3⟩ ≫ q, ?_⟩
      rw [Category.assoc, Category.assoc, hinj]
      ext
      · simpa [r] using h1.symm
      · simpa [r] using h2.symm))
    exact ⟨t, by rw [reassoc_of% ht, prod.lift_fst], by rw [reassoc_of% ht, prod.lift_snd]⟩
  have hR : IsEquivRel (m ≫ prod.fst) (m ≫ prod.snd) := by
    refine ⟨fun a b h1 h2 => ?_, fun u => fac u u ?_, fun t => fac _ _ ?_, fun a b hab =>
      fac _ _ ?_⟩
    · refine (cancel_mono m).1 (Limits.prod.hom_ext ?_ ?_) <;> simpa only [Category.assoc]
    · refine (locally_inj hE hU u).mono fun S k ⟨i, k', hk⟩ => ?_
      exact ⟨i, i, k', k', hk, hk, i.1, 𝟙 _, 𝟙 _, k', rfl, by simp, by simp⟩
    · refine (rep t).mono ?_
      rintro S k ⟨i, j, a, b, h1, h2, e, p, p', k', h3, h4, h5⟩
      exact ⟨j, i, b, a, h2, h1, e, p', p, k', h3.symm, h5, h4⟩
    · refine (rep a).bind ?_
      rintro S k ⟨i, j, a₁, b₁, h1, h2, h3⟩
      refine (rep (k ≫ b)).bind ?_
      rintro S' l ⟨i', j', a₂, b₂, h1', h2', h3'⟩
      have h4 : (l ≫ b₁) ≫ cU.inj j = a₂ ≫ cU.inj i' := by
        rw [Category.assoc, ← h2, ← h1', hab, Category.assoc]
      by_cases hj : j = i'
      · subst hj
        have h5 := (cancel_mono (cU.inj j)).1 h4
        obtain ⟨e, p, p', k₁, h6, rfl, rfl⟩ := h3
        obtain ⟨e', f, f', k₂, h7, rfl, rfl⟩ := h3'
        have hp := (IsPullback.of_hasPullback p' f).map (yoneda ⋙ L)
        let z := hp.lift (l ≫ k₁) k₂ ((Category.assoc _ _ _).trans h5)
        have hz1 : z ≫ L.map (yoneda.map (pullback.fst p' f)) = l ≫ k₁ := hp.lift_fst _ _ _
        have hz2 : z ≫ L.map (yoneda.map (pullback.snd p' f)) = k₂ := hp.lift_snd _ _ _
        refine Locally.of_forall fun S'' k'' => ⟨i, j', k'' ≫ l ≫ k₁ ≫ L.map (yoneda.map p),
          k'' ≫ k₂ ≫ L.map (yoneda.map f'), ?_, ?_, _, pullback.fst p' f ≫ p,
          pullback.snd p' f ≫ f', k'' ≫ z, ?_, ?_, ?_⟩
        · simpa only [Category.assoc] using congrArg (fun z => k'' ≫ l ≫ z) h1
        · simpa only [Category.assoc] using congrArg (fun z => k'' ≫ z) h2'
        · rw [map_op_comp, map_op_comp, h6, ← h7, ← map_op_comp, ← map_op_comp,
            pullback.condition]
        · rw [Functor.map_comp, Functor.map_comp, Category.assoc, reassoc_of% hz1]
        · rw [Functor.map_comp, Functor.map_comp, Category.assoc, reassoc_of% hz2]
      · exact fun _ u w _ => hE.eq_of_ne hU hj h4 u w
  obtain ⟨c', -, hc', -⟩ := hE.quotient _ _ hR
  obtain ⟨w, hw⟩ := exists_glue L (P := P) (fun e z => cU.inj ⟨e, z⟩ ≫ c'.π) (by
    intro e e' f z
    obtain ⟨t, ht1, ht2⟩ := fac (L.map (yoneda.map f) ≫ cU.inj ⟨e, z⟩)
      (cU.inj ⟨e', P.map f.op z⟩) (Locally.of_forall fun S k => ⟨⟨e, z⟩, ⟨e', P.map f.op z⟩,
        k ≫ L.map (yoneda.map f), k, (Category.assoc _ _ _).symm, rfl, e', f, 𝟙 _, k, by simp,
        rfl, by simp⟩)
    rw [← Category.assoc, ← ht1, ← ht2]
    simpa only [Category.assoc] using congrArg (t ≫ ·) c'.condition)
  have h1 : (a ≫ cU.inj ⟨c, x⟩) ≫ c'.π = (b ≫ cU.inj ⟨d, y⟩) ≫ c'.π := by
    rw [Category.assoc, Category.assoc, ← hw, ← hw, reassoc_of% h]
  have h2 := hc'.lift_fst _ _ h1
  have h3 := hc'.lift_snd _ _ h1
  refine (rep (hc'.lift _ _ h1)).bind ?_
  rintro S k ⟨i, j, a₁, b₁, h4, h5, h6⟩
  rw [h2, ← Category.assoc] at h4
  rw [h3, ← Category.assoc] at h5
  by_cases hi : ⟨c, x⟩ = i
  · by_cases hj : ⟨d, y⟩ = j
    · subst hi hj
      obtain rfl : k ≫ a = a₁ := (cancel_mono (cU.inj (⟨c, x⟩ : ι))).1 h4
      obtain rfl : k ≫ b = b₁ := (cancel_mono (cU.inj (⟨d, y⟩ : ι))).1 h5
      obtain ⟨e, p, p', k', h7, h8, h9⟩ := h6
      exact Locally.of_forall fun S' l => ⟨e, p, p', l ≫ k', h7, by simp [h8], by simp [h9]⟩
    · exact fun _ u w _ => hE.eq_of_ne hU hj h5 u w
  · exact fun _ u w _ => hE.eq_of_ne hU hi h4 u w

/-! ## Finite limits -/

variable {P A B Z : Cᵒᵖ ⥤ Type v} {p₁ : P ⟶ A} {p₂ : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}

/-- Two arrows to the image of a fibre product with the same projections are equal. -/
lemma hom_ext_of_isPullback (h : IsPullback p₁ p₂ f g) {T : E} (u w : T ⟶ L.obj P)
    (h1 : u ≫ L.map p₁ = w ≫ L.map p₁) (h2 : u ≫ L.map p₂ = w ≫ L.map p₂) : u = w := by
  have hinj {c : C} (x y : P.obj (op c)) (hx : p₁.app _ x = p₁.app _ y)
      (hy : p₂.app _ x = p₂.app _ y) : x = y := by
    refine yonedaEquiv.symm.injective (h.hom_ext ?_ ?_)
    · exact yonedaEquiv.injective (by simpa [yonedaEquiv_comp] using hx)
    · exact yonedaEquiv.injective (by simpa [yonedaEquiv_comp] using hy)
  suffices H : Locally T fun _ k => k ≫ u = k ≫ w from H u w fun _ _ hk => hk
  refine (locally_el hE L u).bind ?_
  rintro S k ⟨c, x, a, ha⟩
  refine (locally_el hE L (k ≫ w)).bind ?_
  rintro S₁ k₁ ⟨d, y, b, hb⟩
  have e1 : (k₁ ≫ a) ≫ el L (p₁.app _ x) = b ≫ el L (p₁.app _ y) := by
    rw [← el_map, ← el_map, Category.assoc, ← reassoc_of% ha, h1, ← reassoc_of% hb]
  have e2 : (k₁ ≫ a) ≫ el L (p₂.app _ x) = b ≫ el L (p₂.app _ y) := by
    rw [← el_map, ← el_map, Category.assoc, ← reassoc_of% ha, h2, ← reassoc_of% hb]
  refine (locally_common hE L _ _ _ _ e1).bind ?_
  rintro S₂ k₂ ⟨e, p, q, a', h3, h4, h5⟩
  have e3 : a' ≫ el L (P.map p.op x) = k₂ ≫ k₁ ≫ k ≫ u := by
    rw [ha, ← map_el, ← reassoc_of% h4]
  have e4 : a' ≫ el L (P.map q.op y) = k₂ ≫ k₁ ≫ k ≫ w := by
    rw [hb, ← map_el, ← reassoc_of% h5]
  have e5 : a' ≫ el L (p₂.app _ (P.map p.op x)) = a' ≫ el L (p₂.app _ (P.map q.op y)) := by
    rw [← el_map, ← el_map, reassoc_of% e3, reassoc_of% e4, h2]
  refine (locally_common hE L _ _ _ _ e5).mono ?_
  rintro S₃ k₃ ⟨e', p', q', a'', h6, h7, h8⟩
  have hp := isLimitForkMapOfIsLimit (yoneda ⋙ L) (equalizer.condition p' q')
    (equalizerIsEqualizer p' q')
  obtain ⟨z, hz⟩ := Fork.IsLimit.lift' hp a'' (h7.symm.trans h8)
  have hz' : z ≫ L.map (yoneda.map (equalizer.ι p' q')) = a'' := hz
  have h9 : P.map (equalizer.ι p' q' ≫ p').op (P.map p.op x) =
      P.map (equalizer.ι p' q' ≫ p').op (P.map q.op y) := by
    refine hinj _ _ ?_ ?_
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, NatTrans.naturality_apply,
        NatTrans.naturality_apply, h3]
    · conv_rhs => rw [equalizer.condition]
      simp only [NatTrans.naturality_apply, map_op_comp] at h6 ⊢
      rw [h6]
  have h10 : k₃ ≫ a' = z ≫ L.map (yoneda.map (equalizer.ι p' q' ≫ p')) := by
    rw [h7, ← hz', Functor.map_comp, Functor.map_comp, Category.assoc]
  have h11 := congrArg (fun t => z ≫ el L t) h9
  simp only [← map_el, ← reassoc_of% h10] at h11
  rw [map_el, map_el, e3, e4] at h11
  simpa only [Category.assoc] using h11

/-- The functor `L` commutes with fibre products. -/
theorem isPullback_map (h : IsPullback p₁ p₂ f g) :
    IsPullback (L.map p₁) (L.map p₂) (L.map f) (L.map g) := by
  have hw : L.map p₁ ≫ L.map f = L.map p₂ ≫ L.map g := by rw [← L.map_comp, h.w, L.map_comp]
  let φ : L.obj P ⟶ pullback (L.map f) (L.map g) := pullback.lift _ _ hw
  have hφ₁ : φ ≫ pullback.fst _ _ = L.map p₁ := pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ pullback.snd _ _ = L.map p₂ := pullback.lift_snd _ _ _
  have hm : Mono φ := ⟨fun u w huw => hom_ext_of_isPullback hE L h u w
    (by rw [← hφ₁, reassoc_of% huw]) (by rw [← hφ₂, reassoc_of% huw])⟩
  obtain ⟨s, hs⟩ := exists_factor_of_locally hE φ (𝟙 _) (by
    refine (locally_el hE L (pullback.fst (L.map f) (L.map g))).bind ?_
    rintro S k ⟨c, x, a, ha⟩
    refine (locally_el hE L (k ≫ pullback.snd (L.map f) (L.map g))).bind ?_
    rintro S₁ k₁ ⟨d, y, b, hb⟩
    have e1 : (k₁ ≫ a) ≫ el L (f.app _ x) = b ≫ el L (g.app _ y) := by
      rw [← el_map, ← el_map, Category.assoc, ← reassoc_of% ha, pullback.condition,
        ← reassoc_of% hb]
    refine (locally_common hE L _ _ _ _ e1).mono ?_
    rintro S₂ k₂ ⟨e, p, q, a', h3, h4, h5⟩
    have h6 : yonedaEquiv.symm (A.map p.op x) ≫ f = yonedaEquiv.symm (B.map q.op y) ≫ g :=
      yonedaEquiv.injective (by
        simpa [yonedaEquiv_comp, NatTrans.naturality_apply] using h3)
    refine ⟨a' ≫ L.map (h.lift _ _ h6), ?_⟩
    ext
    · rw [Category.assoc, Category.assoc, hφ₁, ← L.map_comp, h.lift_fst]
      change a' ≫ el L _ = _
      rw [← map_el, ← reassoc_of% h4]
      simp [ha]
    · rw [Category.assoc, Category.assoc, hφ₂, ← L.map_comp, h.lift_snd]
      change a' ≫ el L _ = _
      rw [← map_el, ← reassoc_of% h5]
      simp [hb])
  have : IsSplitEpi φ := ⟨⟨⟨s, hs⟩⟩⟩
  have : IsIso φ := isIso_of_mono_of_isSplitEpi φ
  exact IsPullback.of_iso_pullback ⟨hw⟩ (asIso φ) hφ₁ hφ₂

/-- A functor `Ĉ ⥤ E` with a right adjoint, with values in a pseudo-topos, whose restriction to `C`
is left exact, is left exact. -/
theorem preservesFiniteLimits_of_yoneda : PreservesFiniteLimits L := by
  have hT : IsTerminal (yoneda.obj (⊤_ C)) := terminalIsTerminal.isTerminalObj yoneda
  exact TwoColim.preservesFiniteLimits_of_isPullback L hT
    ⟨terminalIsTerminal.isTerminalObj (yoneda ⋙ L)⟩ fun f g =>
      ⟨(IsPullback.of_hasPullback f g).preservesLimit_cospan_iff.2
        (isPullback_map hE L (IsPullback.of_hasPullback f g))⟩

end Common

end Buffalo.Topos.Pseudo

/-! ## The envelope -/

namespace Buffalo.Topos.Pseudo

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

variable (C : Type v) [SmallCategory C] (E : Type u) [Category.{v} E]

variable {E} in
/-- The pseudo-topoi of the course satisfy the axioms used here. -/
lemma pseudoGiraudAxioms (hE : Part06.IsPseudoTopos E) : PseudoGiraudAxioms E := by
  have := hE.hasFiniteLimits
  have := hE.hasColimits
  refine ⟨hE.hasFiniteLimits, inferInstance, fun {ι Xs} c hc => hE.universal Xs c hc,
    fun {ι Xs} c hc i => hE.mono_inj Xs c hc i, fun {ι Xs} c hc i j hij P a b hab => ?_,
    fun {R Y} r₁ r₂ hr => hE.effective r₁ r₂ ⟨hr.mono, hr.refl, hr.symm, hr.trans⟩⟩
  obtain ⟨hI⟩ := hE.disjoint Xs c hc i j hij _ _ _ (IsPullback.of_hasPullback (c.inj i) (c.inj j))
  exact isInitial_of_universal (fun {ι Xs} c hc => hE.universal Xs c hc) hI (pullback.lift a b hab)

/-- The functors `Ĉ ⥤ E` which commute with small colimits and finite limits. -/
def IsLexCocontinuous : ObjectProperty ((Cᵒᵖ ⥤ Type v) ⥤ E) := fun G =>
  PreservesColimitsOfSize.{v, v} G ∧ PreservesFiniteLimits G

/-- The restriction to `C`, along the Yoneda embedding. -/
def restrictYoneda : (IsLexCocontinuous C E).FullSubcategory ⥤
    ObjectProperty.FullSubcategory fun G : C ⥤ E => PreservesFiniteLimits G :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj yoneda)
    fun G => by
      have := G.property.2
      exact comp_preservesFiniteLimits yoneda G.obj

/-- 4gynb9uTEE4-26376 (7:19:36) [prop] For a small category `C` with finite limits, the envelope of
`C` among the pseudo-topoi is the category `Ĉ` of presheaves, with the Yoneda embedding: for every
pseudo-topos `E` (Giraud's axioms, without generators), the restriction to `C` is an equivalence
from the category of the functors `Ĉ ⥤ E` which commute with small colimits and finite limits to
that of the left exact functors `C ⥤ E`. -/
@[buffalo "4gynb9uTEE4-26376"]
theorem pseudoTopos_envelope [HasFiniteLimits C] (hE : Part06.IsPseudoTopos E) :
    (restrictYoneda C E).IsEquivalence := by
  have := hE.hasColimits
  have := hE.hasFiniteLimits
  have hb : ∀ F G : (IsLexCocontinuous C E).FullSubcategory, Function.Bijective
      fun α : F ⟶ G => Functor.whiskerLeft yoneda α.hom := fun F G =>
    have := F.property.1
    (LeanPool.ClassifyingTopoi.Syntactic.bijective_whiskerLeft_yoneda F.obj G.obj).comp
      (ObjectProperty.fullyFaithfulι _).homEquiv.bijective
  exact
    { faithful := ⟨fun {F G} α β h => (hb F G).1 (congrArg (fun k => k.hom) h)⟩
      full := ⟨fun {F G} α => by
        obtain ⟨β, hβ⟩ := (hb F G).2 α.hom
        exact ⟨β, ObjectProperty.hom_ext _ hβ⟩⟩
      essSurj := ⟨fun A => by
        let L : (Cᵒᵖ ⥤ Type v) ⥤ E := uliftYoneda.{v}.leftKanExtension A.obj
        let e : A.obj ≅ yoneda ⋙ L := asIso (uliftYoneda.{v}.leftKanExtensionUnit A.obj) ≪≫
          Functor.isoWhiskerRight uliftYonedaIsoYoneda L
        have := A.property
        have h1 : PreservesFiniteLimits (yoneda ⋙ L) := preservesFiniteLimits_of_natIso e
        have h2 : L.IsLeftAdjoint :=
          (Presheaf.restrictedULiftYonedaAdjunction.{0}
            (uliftYoneda.{v}.leftKanExtensionUnit A.obj)).isLeftAdjoint
        have h3 := preservesFiniteLimits_of_yoneda (pseudoGiraudAxioms hE) L
        have h4 : PreservesColimitsOfSize.{v, v} L :=
          (Adjunction.ofIsLeftAdjoint L).leftAdjoint_preservesColimits
        exact ⟨⟨L, h4, h3⟩, ⟨ObjectProperty.isoMk _ e.symm⟩⟩⟩ }

/-- A category satisfying Giraud's axioms is a pseudo-topos. -/
theorem isPseudoTopos_of_isGiraudTopos (hE : IsGiraudTopos E) : Part06.IsPseudoTopos E := by
  have h := isGiraudTopos_iff.1 hE
  exact ⟨Classify.hasColimits_of_isGiraudTopos hE, h.finiteLimits, fun X c hc => h.mono_inj c hc,
    fun X c hc i j hij P a b hab => h.disjoint c hc i j hij a b hab.w,
    fun X c hc => h.universal_coproduct c hc,
    fun r₁ r₂ hr => h.quotient r₁ r₂ ⟨hr.jointlyMono, hr.refl, hr.symm, hr.trans⟩⟩

/-- 4gynb9uTEE4-26376 (7:19:36) [prop], the category `Ĉ` of presheaves is a pseudo-topos. -/
@[buffalo "4gynb9uTEE4-26376"]
theorem isPseudoTopos_presheaf : Part06.IsPseudoTopos (Cᵒᵖ ⥤ Type v) :=
  isPseudoTopos_of_isGiraudTopos _
    (isGiraudTopos_of_equivalence (sheafBotEquivalence (Type v)) (sheaf_isGiraudTopos _))

end Buffalo.Topos.Pseudo
