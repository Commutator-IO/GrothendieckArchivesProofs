/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Sites.Sheaf
import Grothendieck.Attr

/-!
# Buffalo, topos theory: rings over a sheaf of sets and their direct images

Let `(C, J)` be a small site and `E` the topos of the sheaves on it. Let `K` be a sheaf of sets. The
topos `E/K` is the topos of the sheaves on the category `C/K` of the pairs `(T, x)`, with `x` a
section of `K` on `T`, for the topology whose covering sieves are those of `J`. So a ring over `K`
is a functor `A₀` from the category of elements of `K` to the rings, which satisfies the descent
condition for the covering sieves of `J`. Its direct image in `E` is the sheaf of rings
`push A₀` whose sections on `T` are the compatible families of elements `a (T', x)`, for `T'` over
`T` and `x` a section of `K` on `T'`.

## Main definitions

* `Loc J e Q`: the property `Q` of the arrows out of the element `e` holds locally for `J`;
* `DescentOver J F r`: the descent condition, on the category of elements of a presheaf;
* `Sec A₀ T`, `push A₀`: the direct image;
* `IsBasis J i`: the sections `i k` of `K` on `T` identify `K`, on `T`, with a finite constant
  sheaf;
* `LocallyConstRank J n K`: `K` is locally constant of rank `n`;
* `ZeroConnected J A₀`: the idempotents of `A₀` are locally `0` or `1`, and `0 ≠ 1`.

## Main results

* `DescentOver.glue`: gluing of the elements characterized by a local property;
* `Sec.ext_basis`, `Sec.exists_basis`: over an object where `K` is constant, with basis `i`, the
  direct image is the product of the rings `A₀ (i k)`.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 3:57:59 and 4:00:09
-/

@[expose] public section

universe v

open CategoryTheory Opposite

namespace Buffalo.Topos.RingOver

variable {C : Type v} [SmallCategory C] (J : GrothendieckTopology C) {K : Cᵒᵖ ⥤ Type v}

/-! ## Local properties -/

section Loc

/-- The sieve of the arrows `g` such that `Q` holds for all the arrows of elements over `g`. -/
def locSieve (e : K.Elements) (Q : ∀ e' : K.Elements, (e ⟶ e') → Prop) : Sieve e.obj.unop where
  arrows T g := ∀ (e' : K.Elements) (ψ : e ⟶ e') (m : e'.obj.unop ⟶ T), ψ.hom.unop = m ≫ g → Q e' ψ
  downward_closed := fun {T T'} g hg p e' ψ m hm => hg e' ψ (m ≫ p) (by rw [hm, Category.assoc])

/-- The property `Q` holds locally on the element `e`, for the topology `J`. -/
def Loc (e : K.Elements) (Q : ∀ e' : K.Elements, (e ⟶ e') → Prop) : Prop :=
  locSieve e Q ∈ J e.obj.unop

variable {J} {e : K.Elements} {Q Q' : ∀ e' : K.Elements, (e ⟶ e') → Prop}

lemma locSieve_apply {e' : K.Elements} {ψ : e ⟶ e'} (h : locSieve e Q ψ.hom.unop) : Q e' ψ :=
  h e' ψ (𝟙 _) (Category.id_comp _).symm

lemma Loc.of_sieve {S : Sieve e.obj.unop} (hS : S ∈ J e.obj.unop)
    (h : ∀ e' (ψ : e ⟶ e'), S ψ.hom.unop → Q e' ψ) : Loc J e Q :=
  J.superset_covering (fun T g hg e' ψ m hm => h e' ψ (by rw [hm]; exact S.downward_closed hg m)) hS

lemma Loc.mono (h : Loc J e Q) (h' : ∀ e' ψ, Q e' ψ → Q' e' ψ) : Loc J e Q' :=
  Loc.of_sieve h fun e' ψ hψ => h' e' ψ (locSieve_apply hψ)

lemma Loc.of_forall (h : ∀ e' ψ, Q e' ψ) : Loc J e Q :=
  Loc.of_sieve (J.top_mem _) fun e' ψ _ => h e' ψ

lemma Loc.of_void (h : (⊥ : Sieve e.obj.unop) ∈ J e.obj.unop) : Loc J e Q :=
  Loc.of_sieve h fun _ _ h => h.elim

lemma Loc.and (h : Loc J e Q) (h' : Loc J e Q') : Loc J e fun e' ψ => Q e' ψ ∧ Q' e' ψ :=
  Loc.of_sieve (J.intersection_covering h h') fun _ _ hψ =>
    ⟨locSieve_apply hψ.1, locSieve_apply hψ.2⟩

lemma Loc.pull (h : Loc J e Q) {e' : K.Elements} (ψ : e ⟶ e') :
    Loc J e' fun e'' χ => Q e'' (ψ ≫ χ) :=
  Loc.of_sieve (J.pullback_stable ψ.hom.unop h) fun _ _ hχ => locSieve_apply (ψ := ψ ≫ _) hχ

lemma Loc.bind (h : Loc J e fun e' ψ => Loc J e' fun e'' χ => Q e'' (ψ ≫ χ)) : Loc J e Q := by
  refine J.transitive h _ fun T g hg => ?_
  let e' : K.Elements := K.elementsMk (op T) (K.map g.op e.val)
  let ψ : e ⟶ e' := ⟨g.op, rfl⟩
  have h1 : Loc J e' fun e'' χ => Q e'' (ψ ≫ χ) := locSieve_apply (ψ := ψ) hg
  refine J.superset_covering (fun T' p hp e'' χ m hm => ?_) h1
  have h3 : χ.hom = g.op ≫ (m ≫ p).op := Quiver.Hom.unop_inj (by
    rw [hm]; exact (Category.assoc _ _ _).symm)
  have h2 : K.map (m ≫ p).op e'.val = e''.val := by
    rw [← χ.map_val, h3, K.map_comp]
    rfl
  let χ' : e' ⟶ e'' := ⟨(m ≫ p).op, h2⟩
  have h4 : ψ ≫ χ' = χ := Functor.Elements.hom_ext h3.symm
  rw [← h4]
  exact hp e'' χ' m rfl

lemma Loc.all {n : ℕ} {Q : Fin n → ∀ e' : K.Elements, (e ⟶ e') → Prop} (h : ∀ k, Loc J e (Q k)) :
    Loc J e fun e' ψ => ∀ k, Q k e' ψ := by
  induction n with
  | zero => exact .of_forall fun _ _ k => k.elim0
  | succ n ih =>
    exact ((h 0).and (ih fun k => h k.succ)).mono fun e' ψ h => Fin.cases h.1 h.2

lemma void_pull {e e' : K.Elements} (ψ : e ⟶ e')
    (h : (⊥ : Sieve e.obj.unop) ∈ J e.obj.unop) : (⊥ : Sieve e'.obj.unop) ∈ J e'.obj.unop :=
  J.superset_covering (fun _ _ hg => hg) (J.pullback_stable ψ.hom.unop h)

end Loc

/-! ## Descent -/

section Descent

variable {J} {F : K.Elements → Type v} {r : ∀ {e e' : K.Elements}, (e ⟶ e') → F e → F e'}

variable (J F r) in
/-- The descent condition for the covering sieves of `J`, on the category of elements of `K`, for
sets `F e` with restriction maps `r`. -/
def DescentOver : Prop :=
  ∀ (e : K.Elements) (S : Sieve e.obj.unop), S ∈ J e.obj.unop →
    ∀ x : ∀ (e' : K.Elements) (ψ : e ⟶ e'), S ψ.hom.unop → F e',
      (∀ (e' e'' : K.Elements) (ψ : e ⟶ e') (χ : e' ⟶ e'') (h : S ψ.hom.unop)
        (h' : S (ψ ≫ χ).hom.unop), r χ (x e' ψ h) = x e'' (ψ ≫ χ) h') →
      ∃! c : F e, ∀ e' ψ h, r ψ c = x e' ψ h

variable (hF : DescentOver J F r)
  (hr : ∀ {e e' e'' : K.Elements} (ψ : e ⟶ e') (χ : e' ⟶ e'') c, r χ (r ψ c) = r (ψ ≫ χ) c)

include hF hr

lemma DescentOver.ext {e : K.Elements} {c c' : F e} (h : Loc J e fun _ ψ => r ψ c = r ψ c') :
    c = c' :=
  (hF e _ h (fun _ ψ _ => r ψ c) fun _ _ ψ χ _ _ => hr ψ χ c).unique (fun _ _ _ => rfl)
    fun _ _ hψ => (locSieve_apply hψ).symm

/-- Gluing: if a property `P`, stable by restriction, characterizes an element wherever it holds,
and if it is realized locally, then there is one element which has it locally. -/
lemma DescentOver.glue {e : K.Elements} (P : ∀ e' : K.Elements, (e ⟶ e') → F e' → Prop)
    (hP : ∀ e' e'' (ψ : e ⟶ e') (χ : e' ⟶ e'') c, P e' ψ c → P e'' (ψ ≫ χ) (r χ c))
    (hu : ∀ e' ψ c c', P e' ψ c → P e' ψ c' → c = c')
    (h : Loc J e fun e' ψ => ∃ c, P e' ψ c) :
    ∃! c : F e, Loc J e fun e' ψ => P e' ψ (r ψ c) := by
  choose x hx using fun (e' : K.Elements) (ψ : e ⟶ e')
    (hψ : locSieve e (fun e' ψ => ∃ c, P e' ψ c) ψ.hom.unop) => locSieve_apply hψ
  obtain ⟨c, hc, -⟩ := hF e _ h x fun e' e'' ψ χ h h' => hu _ _ _ _ (hP _ _ _ _ _ (hx _ _ h))
    (hx _ _ h')
  have h1 : Loc J e fun e' ψ => P e' ψ (r ψ c) :=
    Loc.of_sieve h fun e' ψ hψ => by
      rw [show r ψ c = _ from hc e' ψ hψ]
      exact hx e' ψ hψ
  exact ⟨c, h1, fun c' hc' => hF.ext hr ((hc'.and h1).mono fun _ _ hψ => hu _ _ _ _ hψ.1 hψ.2)⟩

/-- Over an object covered by the empty sieve, there is only one section. -/
lemma DescentOver.subsingleton {e : K.Elements} (h : (⊥ : Sieve e.obj.unop) ∈ J e.obj.unop) :
    Subsingleton (F e) := ⟨fun _ _ => hF.ext hr (.of_void h)⟩

end Descent

/-! ## Rings over a sheaf of sets -/

section Rings

lemma map_map {T T' T'' : Cᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'') (x : K.obj T) :
    K.map (f ≫ g) x = K.map g (K.map f x) := by
  rw [K.map_comp]
  rfl

variable (A₀ : K.Elements ⥤ CommRingCat.{v})

/-- The restriction maps of a ring over `K`. -/
abbrev res {e e' : K.Elements} (ψ : e ⟶ e') : A₀.obj e →+* A₀.obj e' := (A₀.map ψ).hom

variable {A₀} in
lemma res_res {e e' e'' : K.Elements} (ψ : e ⟶ e') (χ : e' ⟶ e'') (c : A₀.obj e) :
    res A₀ χ (res A₀ ψ c) = res A₀ (ψ ≫ χ) c := by
  simp [res]

variable {A₀} in
lemma res_id (e : K.Elements) (c : A₀.obj e) : res A₀ (𝟙 e) c = c := by
  simp [res]

/-- `A₀` is a ring of the topos `E/K`: the descent condition for the covering sieves of `J`. -/
def IsRingOver : Prop := DescentOver J (fun e => A₀.obj e) fun ψ => res A₀ ψ

/-- The ring `A₀` over `K` is `0`-connected: every idempotent is locally `0` or `1`, and `0 ≠ 1`,
which means that `0 = 1` holds only over the objects covered by the empty sieve. -/
structure ZeroConnected : Prop where
  idem : ∀ (e : K.Elements) (c : A₀.obj e), c * c = c →
    Loc J e fun _ ψ => res A₀ ψ c = 0 ∨ res A₀ ψ c = 1
  void : ∀ e : K.Elements, (0 : A₀.obj e) = 1 → (⊥ : Sieve e.obj.unop) ∈ J e.obj.unop

/-- The sections on `T` of the direct image of `A₀`: the compatible families of elements. -/
def Sec (T : Cᵒᵖ) : Subring (∀ p : (Σ e : K.Elements, (T ⟶ e.obj)), A₀.obj p.1) where
  carrier := {a | ∀ (e e' : K.Elements) (f : T ⟶ e.obj) (ψ : e ⟶ e'),
    res A₀ ψ (a ⟨e, f⟩) = a ⟨e', f ≫ ψ.hom⟩}
  mul_mem' ha hb e e' f ψ := by
    rw [Pi.mul_apply, map_mul, ha, hb, Pi.mul_apply]
  one_mem' e e' f ψ := map_one _
  add_mem' ha hb e e' f ψ := by
    rw [Pi.add_apply, map_add, ha, hb, Pi.add_apply]
  zero_mem' e e' f ψ := map_zero _
  neg_mem' ha e e' f ψ := by
    rw [Pi.neg_apply, map_neg, ha, Pi.neg_apply]

variable {A₀}

/-- The value of a section at an element of `K` over `T`. -/
def Sec.ev {T : Cᵒᵖ} (e : K.Elements) (f : T ⟶ e.obj) : Sec A₀ T →+* A₀.obj e :=
  (Pi.evalRingHom _ (⟨e, f⟩ : Σ e : K.Elements, (T ⟶ e.obj))).comp (Sec A₀ T).subtype

lemma Sec.res_ev {T : Cᵒᵖ} (a : Sec A₀ T) {e e' : K.Elements} (f : T ⟶ e.obj) (ψ : e ⟶ e') :
    res A₀ ψ (Sec.ev e f a) = Sec.ev e' (f ≫ ψ.hom) a := a.property e e' f ψ

lemma Sec.ext {T : Cᵒᵖ} {a b : Sec A₀ T} (h : ∀ e f, Sec.ev e f a = Sec.ev e f b) : a = b :=
  Subtype.ext (funext fun p => h p.1 p.2)

/-- The restriction of the sections of the direct image. -/
def Sec.restrict {T T' : Cᵒᵖ} (g : T ⟶ T') : Sec A₀ T →+* Sec A₀ T' where
  toFun a := ⟨fun p => Sec.ev p.1 (g ≫ p.2) a, fun e e' f ψ => by
    rw [Sec.res_ev, Category.assoc]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma Sec.ev_restrict {T T' : Cᵒᵖ} (g : T ⟶ T') (a : Sec A₀ T) (e : K.Elements)
    (f : T' ⟶ e.obj) : Sec.ev e f (Sec.restrict g a) = Sec.ev e (g ≫ f) a := rfl

variable (A₀) in
/-- The direct image in the topos `E` of a ring over `K`. -/
def push : Cᵒᵖ ⥤ CommRingCat.{v} where
  obj T := CommRingCat.of (Sec A₀ T)
  map g := CommRingCat.ofHom (Sec.restrict g)
  map_id T := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => Sec.ext fun e f => ?_)
    change Sec.ev (A₀ := A₀) e (𝟙 T ≫ f) a = Sec.ev e f a
    rw [Category.id_comp]
  map_comp g g' := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => Sec.ext fun e f => ?_)
    change Sec.ev (A₀ := A₀) e ((g ≫ g') ≫ f) a = Sec.ev e (g ≫ g' ≫ f) a
    rw [Category.assoc]

/-! ## Locally constant sheaves -/

/-- The sections `i k` of `K` on `T` identify `K`, on `T`, with the constant sheaf with values
`Fin n`: every section of `K` is locally one of the `i k`, and two different sections `i k`, `i l`
are equal, on some `T'` over `T`, only if `T'` is covered by the empty sieve. -/
structure IsBasis {T : Cᵒᵖ} {n : ℕ} (i : Fin n → K.obj T) : Prop where
  exists_eq : ∀ (e : K.Elements) (f : T ⟶ e.obj),
    Loc J e fun e' ψ => ∃ k, K.map (f ≫ ψ.hom) (i k) = e'.val
  void : ∀ (T' : Cᵒᵖ) (f : T ⟶ T') (k l : Fin n), k ≠ l → K.map f (i k) = K.map f (i l) →
    (⊥ : Sieve T'.unop) ∈ J T'.unop

variable (K) in
/-- The sheaf of sets `K` is locally constant of rank `n`. -/
def LocallyConstRank (n : ℕ) : Prop :=
  ∀ T : C, ∃ S ∈ J T, ∀ (T' : C) (f : T' ⟶ T), S f →
    ∃ i : Fin n → K.obj (op T'), IsBasis J i

variable {J}

lemma IsBasis.restrict {T T' : Cᵒᵖ} {n : ℕ} {i : Fin n → K.obj T} (hi : IsBasis J i)
    (g : T ⟶ T') : IsBasis J fun k => K.map g (i k) where
  exists_eq e f := (hi.exists_eq e (g ≫ f)).mono fun e' ψ ⟨k, hk⟩ => ⟨k, by
    rw [← hk, Category.assoc, map_map g]⟩
  void T'' f k l hkl h := hi.void T'' (g ≫ f) k l hkl (by
    rw [K.map_comp]
    exact h)

/-- The arrow of elements attached to a section of `K` and to one of its restrictions. -/
def arr {T : Cᵒᵖ} (x : K.obj T) {e : K.Elements} (f : T ⟶ e.obj) (h : K.map f x = e.val) :
    K.elementsMk T x ⟶ e := ⟨f, h⟩

lemma Sec.ev_eq {T : Cᵒᵖ} (a : Sec A₀ T) {x : K.obj T} {e : K.Elements} (f : T ⟶ e.obj)
    (h : K.map f x = e.val) :
    Sec.ev e f a = res A₀ (arr x f h) (Sec.ev (K.elementsMk T x) (𝟙 T) a) := by
  rw [Sec.res_ev]
  exact congrArg (fun f => Sec.ev e f a) (Category.id_comp f).symm

variable (hA : IsRingOver J A₀) {T : Cᵒᵖ} {n : ℕ} {i : Fin n → K.obj T} (hi : IsBasis J i)

include hA hi

/-- Over an object where `K` is constant, a section of the direct image is determined by its values
on the basis. -/
lemma Sec.ext_basis {a b : Sec A₀ T}
    (h : ∀ k, Sec.ev (K.elementsMk T (i k)) (𝟙 T) a = Sec.ev (K.elementsMk T (i k)) (𝟙 T) b) :
    a = b := by
  refine Sec.ext fun e f => hA.ext res_res ((hi.exists_eq e f).mono fun e' ψ ⟨k, hk⟩ => ?_)
  rw [Sec.res_ev, Sec.res_ev, Sec.ev_eq a _ hk, Sec.ev_eq b _ hk, h]

/-- Over an object where `K` is constant, the values of a section of the direct image on the basis
are arbitrary. With `Sec.ext_basis`, the direct image is the product of the rings `A₀ (i k)`. -/
lemma Sec.exists_basis (b : ∀ k, A₀.obj (K.elementsMk T (i k))) :
    ∃ a : Sec A₀ T, ∀ k, Sec.ev (K.elementsMk T (i k)) (𝟙 T) a = b k := by
  let P (e : K.Elements) (f : T ⟶ e.obj) (c : A₀.obj e) : Prop :=
    (∃ k, K.map f (i k) = e.val) ∧ ∀ k (h : K.map f (i k) = e.val), c = res A₀ (arr (i k) f h) (b k)
  have hP {e e' : K.Elements} (f : T ⟶ e.obj) (ψ : e ⟶ e') {c : A₀.obj e} (h : P e f c) :
      P e' (f ≫ ψ.hom) (res A₀ ψ c) := by
    obtain ⟨⟨k, hk⟩, h⟩ := h
    have h1 : K.map (f ≫ ψ.hom) (i k) = e'.val := by
      rw [← ψ.map_val, ← hk, map_map]
    refine ⟨⟨k, h1⟩, fun l hl => ?_⟩
    by_cases hkl : k = l
    · subst hkl
      rw [h k hk, res_res]
      rfl
    · have := hA.subsingleton res_res (hi.void _ _ k l hkl (h1.trans hl.symm))
      exact Subsingleton.elim _ _
  have hu {e : K.Elements} (f : T ⟶ e.obj) (c c' : A₀.obj e) (h : P e f c) (h' : P e f c') :
      c = c' := by
    obtain ⟨⟨k, hk⟩, h⟩ := h
    exact (h k hk).trans (h'.2 k hk).symm
  have hex {e : K.Elements} (f : T ⟶ e.obj) (k : Fin n) (hk : K.map f (i k) = e.val) :
      P e f (res A₀ (arr (i k) f hk) (b k)) := by
    refine ⟨⟨k, hk⟩, fun l hl => ?_⟩
    by_cases hkl : k = l
    · subst hkl
      rfl
    · have := hA.subsingleton res_res (hi.void _ _ k l hkl (hk.trans hl.symm))
      exact Subsingleton.elim _ _
  have key (p : Σ e : K.Elements, (T ⟶ e.obj)) := hA.glue res_res
    (fun e' (ψ : p.1 ⟶ e') c => P e' (p.2 ≫ ψ.hom) c)
    (fun e' e'' ψ χ c h => by
      have := hP _ χ h
      rwa [Category.assoc] at this)
    (fun e' ψ c c' h h' => hu _ c c' h h')
    ((hi.exists_eq p.1 p.2).mono fun e' ψ ⟨k, hk⟩ => ⟨_, hex _ k hk⟩)
  choose a ha ha' using key
  refine ⟨⟨a, fun e e' f ψ => ?_⟩, fun k => ?_⟩
  · refine ha' ⟨e', f ≫ ψ.hom⟩ _ (((ha ⟨e, f⟩).pull ψ).mono fun e'' χ h => ?_)
    change P e'' ((f ≫ ψ.hom) ≫ χ.hom) (res A₀ χ (res A₀ ψ (a ⟨e, f⟩)))
    rw [res_res, Category.assoc]
    exact h
  · refine (ha' ⟨K.elementsMk T (i k), 𝟙 T⟩ (b k) (.of_forall fun e' ψ => ?_)).symm
    have h1 : K.map (𝟙 T ≫ ψ.hom) (i k) = e'.val := by
      rw [Category.id_comp]
      exact ψ.map_val
    have h2 := hex (𝟙 T ≫ ψ.hom) k h1
    have h3 : arr (i k) (𝟙 T ≫ ψ.hom) h1 = ψ := Functor.Elements.hom_ext (Category.id_comp _)
    rwa [h3] at h2

/-- The idempotents attached to a basis. -/
lemma Sec.exists_delta (k : Fin n) : ∃ a : Sec A₀ T, ∀ l,
    Sec.ev (K.elementsMk T (i l)) (𝟙 T) a = if l = k then 1 else 0 :=
  Sec.exists_basis hA hi _

end Rings

end Buffalo.Topos.RingOver
