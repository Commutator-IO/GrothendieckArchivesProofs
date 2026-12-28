/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.RingsConnectedIdempotents
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Grothendieck.Attr

/-!
# Buffalo, topos theory: rings with locally `n` connected components

Let `(C, J)` be a small site. A sheaf of rings `A` has locally `n` connected components if locally
`1` is the sum of `n` orthogonal connected idempotents. We prove that these sheaves of rings are the
direct images of the pairs `(I, A₀)`, with `I` a locally constant sheaf of rank `n` and `A₀` a
`0`-connected ring over `I`, and that the two categories are equivalent.

## Main definitions

* `IsDecomp J A b`, `HasLocallyComponents J A n`;
* `toPushCorner`: the homomorphism from `A` to the direct image of the ring over its connected
  idempotents;
* `CompSheaf J n`: the category of the sheaves of rings with locally `n` connected components;
* `ConnPair.toComp`: the direct image functor.

## Main results

* `isIso_toPushCorner`, `hasLocallyComponents_push`;
* `ConnPair.toComp_isEquivalence`.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 3:57:59 and 4:00:09
-/

@[expose] public section

universe v

open CategoryTheory Opposite

namespace Buffalo.Topos.RingOver

variable {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)

/-! ## Rings with locally `n` connected components -/

section Decomp

variable (A : Cᵒᵖ ⥤ CommRingCat.{v}) {n : ℕ}

/-- The sections `b k` of `A` on `T` are orthogonal connected idempotents with sum `1`. -/
structure IsDecomp {T : Cᵒᵖ} (b : Fin n → A.obj T) : Prop where
  conn : ∀ k, IsConn J A (b k)
  ortho : ∀ k l, k ≠ l → b k * b l = 0
  sum : ∑ k, b k = 1

/-- The ring `A` has locally `n` connected components: locally, `1` is the sum of `n` orthogonal
connected idempotents. -/
def HasLocallyComponents (n : ℕ) : Prop :=
  ∀ T : C, ∃ S ∈ J T, ∀ (T' : C) (f : T' ⟶ T), S f →
    ∃ b : Fin n → A.obj (op T'), IsDecomp J A b

variable {J A}

lemma IsDecomp.restrict {T T' : Cᵒᵖ} {b : Fin n → A.obj T} (hb : IsDecomp J A b) (f : T ⟶ T') :
    IsDecomp J A fun k => rest A f (b k) where
  conn k := (hb.conn k).restrict f
  ortho k l hkl := by rw [← map_mul, hb.ortho k l hkl, map_zero]
  sum := by rw [← map_sum, hb.sum, map_one]

/-- The connected idempotents of a decomposition of `1` are a basis of the sheaf of the connected
idempotents. -/
lemma IsDecomp.isBasis {T : Cᵒᵖ} {b : Fin n → A.obj T} (hb : IsDecomp J A b) :
    IsBasis (K := connSheaf J A) J fun k => ⟨b k, hb.conn k⟩ where
  exists_eq e f := by
    have hε := e.val.property
    let p (k : Fin n) : A.obj e.obj := e.val.val * rest A f (b k)
    have hb' := hb.restrict f
    have hp (k : Fin n) : p k * p k = p k := by
      change e.val.val * rest A f (b k) * (e.val.val * rest A f (b k)) = e.val.val * rest A f (b k)
      rw [mul_mul_mul_comm, IsConn.idem hε, (hb'.conn k).idem]
    have h1 (k : Fin n) : LocOn J e.obj fun _ g => rest A g (p k) = 0 ∨
        (rest A g (p k) = rest A g e.val.val ∧ rest A g (p k) = rest A g (rest A f (b k))) := by
      refine (((IsConn.split hε e.obj (𝟙 _) (p k) (hp k) ?_).and
        ((hb'.conn k).split e.obj (𝟙 _) (p k) (hp k) ?_))).mono fun e' ψ h => ?_
      · rw [rest_id, ← mul_assoc, IsConn.idem hε]
      · rw [rest_id, mul_left_comm, (hb'.conn k).idem]
      · beta_reduce at h ⊢
        rw [Category.id_comp] at h
        rcases h with ⟨h | h, h' | h'⟩
        · exact .inl h
        · exact .inl h
        · exact .inl h'
        · exact .inr ⟨h, h'⟩
    refine Loc.bind ((Loc.all fun k => (h1 k).loc e.val).mono fun e' ψ h => ?_)
    by_cases hex : ∃ k, rest A ψ.hom (p k) = rest A ψ.hom e.val.val ∧
        rest A ψ.hom (p k) = rest A ψ.hom (rest A f (b k))
    · obtain ⟨k, h2, h3⟩ := hex
      refine .of_forall fun e'' χ => ⟨k, Subtype.ext ?_⟩
      change rest A (f ≫ ψ.hom ≫ χ.hom) (b k) = e''.val.val
      rw [← rest_rest, ← rest_rest, ← h3, h2, val_map, val_map]
    · refine .of_void (IsConn.void hε e'.obj ψ.hom ?_)
      have h2 : ∑ k, p k = e.val.val := by
        change ∑ k, e.val.val * rest A f (b k) = e.val.val
        rw [← Finset.mul_sum, hb'.sum, mul_one]
      rw [← h2, map_sum]
      exact Finset.sum_eq_zero fun k _ => (h k).resolve_right fun h => hex ⟨k, h⟩
  void T' f k l hkl h := by
    refine (hb.conn k).void T' f ?_
    have h1 : rest A f (b k) = rest A f (b l) := congrArg Subtype.val h
    rw [← (hb.conn k).idem, map_mul]
    nth_rw 2 [h1]
    rw [← map_mul, hb.ortho k l hkl, map_zero]

lemma locallyConstRank_connSheaf (h : HasLocallyComponents J A n) :
    LocallyConstRank J (connSheaf J A) n := fun T => by
  obtain ⟨S, hS, hb⟩ := h T
  refine ⟨S, hS, fun T' f hf => ?_⟩
  obtain ⟨b, hb⟩ := hb T' f hf
  exact ⟨_, hb.isBasis⟩

lemma HasLocallyComponents.locOn (h : HasLocallyComponents J A n) (T : Cᵒᵖ) :
    LocOn J T fun T' _ => ∃ b : Fin n → A.obj T', IsDecomp J A b := by
  obtain ⟨S, hS, hb⟩ := h T.unop
  exact Loc.of_sieve hS fun e ψ hψ => hb _ ψ.hom.unop hψ

end Decomp

/-! ## The ring is the direct image of the ring over its connected idempotents -/

section Unit

variable (A : Cᵒᵖ ⥤ CommRingCat.{v}) {n : ℕ}

/-- The homomorphism from `A` to the direct image of the ring `(T, ε) ↦ ε A(T)`: the value of the
image of `a` at the connected idempotent `ε` is `ε a`. -/
def toPushCorner : A ⟶ push (cornerRing J A) where
  app T := CommRingCat.ofHom
    { toFun := fun a => ⟨fun q => (⟨q.1.val.val * rest A q.2 a, by
          rw [← mul_assoc, IsConn.idem q.1.val.property]⟩ : Cor q.1), fun e e' f ψ => Cor.ext (by
            change rest A ψ.hom (e.val.val * rest A f a) = e'.val.val * rest A (f ≫ ψ.hom) a
            rw [map_mul, val_map, rest_rest])⟩
      map_one' := Subtype.ext (funext fun q => Cor.ext (by
        change q.1.val.val * rest A q.2 1 = q.1.val.val
        rw [map_one, mul_one]))
      map_mul' := fun a b => Subtype.ext (funext fun q => Cor.ext (by
        change q.1.val.val * rest A q.2 (a * b) =
          (q.1.val.val * rest A q.2 a) * (q.1.val.val * rest A q.2 b)
        rw [map_mul, mul_mul_mul_comm, IsConn.idem q.1.val.property]))
      map_zero' := Subtype.ext (funext fun q => Cor.ext (by
        change q.1.val.val * rest A q.2 0 = 0
        rw [map_zero, mul_zero]))
      map_add' := fun a b => Subtype.ext (funext fun q => Cor.ext (by
        change q.1.val.val * rest A q.2 (a + b) =
          q.1.val.val * rest A q.2 a + q.1.val.val * rest A q.2 b
        rw [map_add, mul_add])) }
  naturality T T' g := CommRingCat.hom_ext (RingHom.ext fun a => Subtype.ext (funext fun q =>
    Cor.ext (congrArg (q.1.val.val * ·) (rest_rest g q.2 a))))

variable {J A}

lemma ev_toPushCorner {T : Cᵒᵖ} (e : (connSheaf J A).Elements) (f : T ⟶ e.obj) (a : A.obj T) :
    Cor.val (Sec.ev (A₀ := cornerRing J A) e f ((toPushCorner J A).app T a)) =
      e.val.val * rest A f a := rfl

variable (hA : Presheaf.IsSheaf J A) (hn : HasLocallyComponents J A n)

include hA hn

lemma toPushCorner_injective (T : Cᵒᵖ) :
    Function.Injective ((toPushCorner J A).app T).hom := by
  intro a a' h
  refine eq_of_locOn hA ((hn.locOn T).mono fun e ψ ⟨b, hb⟩ => ?_)
  have h1 (k : Fin n) : b k * rest A ψ.hom a = b k * rest A ψ.hom a' :=
    congrArg (fun s => Cor.val (Sec.ev (A₀ := cornerRing J A)
      ((connSheaf J A).elementsMk e.obj ⟨b k, hb.conn k⟩) ψ.hom s)) h
  beta_reduce
  rw [← one_mul (rest A ψ.hom a), ← one_mul (rest A ψ.hom a'), ← hb.sum, Finset.sum_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => h1 k

lemma toPushCorner_surjective (T : Cᵒᵖ) :
    Function.Surjective ((toPushCorner J A).app T).hom := by
  intro s
  have hR := isRingOver_cornerRing hA
  obtain ⟨a, ha, -⟩ := (descentOver_rest hA (K := onePt C)).glue rest_elt (e := elt T)
    (fun e ψ c => ((toPushCorner J A).app e.obj).hom c = rest (push (cornerRing J A)) ψ.hom s)
    (fun e e' ψ χ c h => by
      refine (ConcreteCategory.congr_hom ((toPushCorner J A).naturality χ.hom) c).trans ?_
      exact (congrArg (rest (push (cornerRing J A)) χ.hom) h).trans (rest_rest _ _ _))
    (fun e ψ c c' h h' => toPushCorner_injective hA hn _ (h.trans h'.symm))
    ((hn.locOn T).mono fun e ψ ⟨b, hb⟩ => by
      let t : Sec (cornerRing J A) e.obj := rest (push (cornerRing J A)) ψ.hom s
      let c (k : Fin n) : Cor ((connSheaf J A).elementsMk e.obj ⟨b k, hb.conn k⟩) :=
        Sec.ev (A₀ := cornerRing J A) _ (𝟙 _) t
      refine ⟨∑ k, (c k).val, Sec.ext_basis hR hb.isBasis fun l => Cor.ext ?_⟩
      change b l * rest A (𝟙 _) (∑ k, (c k).val) = (c l).val
      rw [rest_id, Finset.mul_sum, Finset.sum_eq_single l (fun k _ hk => ?_)
        fun h => (h (Finset.mem_univ l)).elim]
      · exact (c l).mul_val
      · have h1 : b k * (c k).val = (c k).val := (c k).mul_val
        rw [← h1, ← mul_assoc, hb.ortho l k hk.symm, zero_mul])
  refine ⟨a, eq_of_locOn (isSheaf_push hR) (ha.mono fun e ψ h => ?_)⟩
  exact (ConcreteCategory.congr_hom ((toPushCorner J A).naturality ψ.hom) a).symm.trans h

/-- A sheaf of rings with locally `n` connected components is the direct image of the ring over the
sheaf of its connected idempotents. -/
theorem isIso_toPushCorner : IsIso (toPushCorner J A) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun T => ?_
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ⟨toPushCorner_injective hA hn T, toPushCorner_surjective hA hn T⟩

end Unit

/-! ## The components of a direct image -/

section Push

variable {J} {I : Cᵒᵖ ⥤ Type v} {A₀ : I.Elements ⥤ CommRingCat.{v}} {n : ℕ}
  (hA : IsRingOver J A₀) (hA' : ZeroConnected J A₀)

include hA hA'

/-- The idempotent attached to a section of a basis is connected. -/
lemma isConn_delta {T : Cᵒᵖ} {i : Fin n → I.obj T} (hi : IsBasis J i) (k : Fin n) {a : Sec A₀ T}
    (ha : ∀ l, Sec.ev (I.elementsMk T (i l)) (𝟙 T) a = if l = k then 1 else 0) :
    IsConn J (push A₀) (T := T) a where
  idem := by
    have h1 : a * a = a := Sec.ext_basis hA hi fun l => by
      rw [map_mul, ha]
      split_ifs <;> simp
    exact h1
  split T' f c hc hc' := by
    let c₀ : Sec A₀ T' := c
    have hcl (l : Fin n) (hl : l ≠ k) :
        Sec.ev (I.elementsMk T' (I.map f (i l))) (𝟙 _) c₀ = 0 := by
      have h1 : Sec.restrict f a * c₀ = c₀ := hc'
      rw [← h1, map_mul, ev_restrict_id f a rfl, ha, ite_eq_right hl, map_zero, zero_mul]
    refine LocOn.of_loc (K := I) (e := I.elementsMk T' (I.map f (i k)))
      ((Sec.loc_idem hA' hc (I.elementsMk T' (I.map f (i k))) (𝟙 _)).mono fun e ψ h => ?_)
    have key (T'' : Cᵒᵖ) (x : I.obj T'') (g : T' ⟶ T'') (hg : I.map g (I.map f (i k)) = x)
        (h : Sec.ev (I.elementsMk T'' x) (𝟙 _ ≫ g) c₀ = 0 ∨
          Sec.ev (I.elementsMk T'' x) (𝟙 _ ≫ g) c₀ = 1) :
        rest (push A₀) g c = 0 ∨ rest (push A₀) g c = rest (push A₀) (f ≫ g) a := by
      subst hg
      have hv (l : Fin n) (hl : l ≠ k) : Sec.ev (I.elementsMk T'' (I.map g (I.map f (i l)))) (𝟙 _)
          (Sec.restrict g c₀) = 0 := by
        rw [ev_restrict_id g c₀ rfl, hcl l hl, map_zero]
      have hk : Sec.ev (I.elementsMk T'' (I.map g (I.map f (i k)))) (𝟙 _) (Sec.restrict g c₀) =
          Sec.ev (I.elementsMk T'' (I.map g (I.map f (i k)))) (𝟙 _ ≫ g) c₀ := by
        rw [Sec.ev_restrict]
        exact congrArg (fun g => Sec.ev _ g c₀)
          ((Category.comp_id g).trans (Category.id_comp g).symm)
      have hb := (hi.restrict f).restrict g
      refine h.imp (fun h => ?_) fun h => ?_
      · have h3 : Sec.restrict g c₀ = 0 := Sec.ext_basis hA hb fun l => by
          by_cases hl : l = k
          · subst hl
            exact hk.trans (h.trans (map_zero _).symm)
          · rw [hv l hl, map_zero]
        exact h3
      · have h3 : Sec.restrict g c₀ = Sec.restrict (f ≫ g) a := Sec.ext_basis hA hb fun l => by
          rw [ev_restrict_id (f ≫ g) a (map_map f g (i l)), ha]
          by_cases hl : l = k
          · subst hl
            rw [ite_eq_left rfl, map_one]
            exact hk.trans h
          · rw [hv l hl, ite_eq_right hl, map_zero]
        exact h3
    exact key e.obj e.val ψ.hom ψ.map_val h
  void T' f h := by
    refine hA'.void (I.elementsMk T' (I.map f (i k))) ?_
    have h1 := ev_restrict_id f a (x := i k) rfl
    rw [ha, ite_eq_left rfl, map_one] at h1
    refine Eq.trans ?_ h1
    exact ((congrArg (Sec.ev (I.elementsMk T' (I.map f (i k))) (𝟙 _)) h).trans (map_zero _)).symm

theorem hasLocallyComponents_push (hI : LocallyConstRank J I n) :
    HasLocallyComponents J (push A₀) n := fun T => by
  obtain ⟨S, hS, h⟩ := hI T
  refine ⟨S, hS, fun T' f hf => ?_⟩
  obtain ⟨i, hi⟩ := h T' f hf
  choose a ha using Sec.exists_delta hA hi
  have h1 (k l : Fin n) (hkl : k ≠ l) : a k * a l = 0 := Sec.ext_basis hA hi fun m => by
    rw [map_mul, ha, ha, map_zero]
    by_cases h1 : m = k
    · rw [ite_eq_right (c := m = l) fun h2 => hkl (h1.symm.trans h2), mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  have h2 : ∑ k, a k = 1 := Sec.ext_basis hA hi fun m => by
    rw [map_one, map_sum, Finset.sum_eq_single m (fun k _ hk => by rw [ha, ite_eq_right hk.symm])
      (fun h => (h (Finset.mem_univ m)).elim), ha, ite_eq_left rfl]
  exact ⟨a, fun k => isConn_delta hA hA' hi k (ha k), h1, h2⟩

end Push

/-! ## The equivalence -/

/-- An isomorphism is bijective on the idempotents. -/
lemma isPiZeroIso_of_isIso {R R' : Cᵒᵖ ⥤ CommRingCat.{v}} (f : R ⟶ R') [IsIso f] :
    IsPiZeroIso f := fun T => by
  have hf : Function.Bijective (f.app T).hom :=
    (ConcreteCategory.isIso_iff_bijective (f.app T)).1 inferInstance
  refine ⟨fun a ha => ?_, hf.1.injOn, fun b hb => ?_⟩
  · exact (map_mul _ a a).symm.trans (congrArg _ ha)
  · obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨a, hf.1 ((map_mul _ a a).trans hb), rfl⟩

/-- The sheaves of rings with locally `n` connected components, among the sheaves of rings. -/
def compProp (n : ℕ) : ObjectProperty (RingSheaf J) := fun X => HasLocallyComponents J X.A n

/-- The category of the sheaves of rings with locally `n` connected components, with the
homomorphisms bijective on the idempotents. -/
abbrev CompSheaf (n : ℕ) : Type (v + 1) := (compProp J n).FullSubcategory

namespace ConnPair

variable (n : ℕ)

/-- The direct image functor, with values in the rings with locally `n` connected components. -/
def toComp : ConnPair J n ⥤ CompSheaf J n :=
  (compProp J n).lift (toRing J n) fun X => hasLocallyComponents_push X.ring X.conn X.rank

variable {J n}

/-- The pair of the connected idempotents of a ring with locally `n` connected components. -/
def ofComp (Y : CompSheaf J n) : ConnPair J n where
  I := connSheaf J Y.obj.A
  isSheaf := isSheaf_connSheaf Y.obj.isSheaf
  rank := locallyConstRank_connSheaf Y.property
  A₀ := cornerRing J Y.obj.A
  ring := isRingOver_cornerRing Y.obj.isSheaf
  conn := zeroConnected_cornerRing

/-- A ring with locally `n` connected components is the direct image of its pair. -/
noncomputable def compIso (Y : CompSheaf J n) : (toComp J n).obj (ofComp Y) ≅ Y :=
  let i : Y.obj.A ≅ push (cornerRing J Y.obj.A) :=
    @asIso _ _ _ _ (toPushCorner J Y.obj.A) (isIso_toPushCorner Y.obj.isSheaf Y.property)
  (compProp J n).isoMk
    { hom := ⟨i.inv, isPiZeroIso_of_isIso i.inv⟩
      inv := ⟨i.hom, isPiZeroIso_of_isIso i.hom⟩
      hom_inv_id := RingSheaf.Hom.ext i.inv_hom_id
      inv_hom_id := RingSheaf.Hom.ext i.hom_inv_id }

variable (J n)

/-- ORG14LNb5gE-14279 (3:57:59) [prop]: the functor `(I, A₀) ↦ A` is an equivalence from the
category of the pairs formed of a locally constant sheaf `I` of rank `n` and of a `0`-connected ring
`A₀` over `I`, written on the elements of `I`, to that of the sheaves of rings which have locally
`n` connected components, that is for which `1` is locally the sum of `n` orthogonal connected
idempotents. The topos is the category of the sheaves of sets on a small site `(C, J)`. The
morphisms are the isomorphisms between the sheaves of sets with a homomorphism over them, and the
homomorphisms of rings which are bijective on the idempotents. -/
@[buffalo "ORG14LNb5gE-14279"]
theorem toComp_isEquivalence : (toComp J n).IsEquivalence where
  full := ⟨fun {X Y} g => by
    obtain ⟨a, ha⟩ := (toRing_full J n).map_surjective g.hom
    exact ⟨a, ObjectProperty.hom_ext _ ha⟩⟩
  faithful := ⟨fun {X Y} a b h =>
    (toRing_faithful J n).map_injective (congrArg (compProp J n).ι.map h)⟩
  essSurj := ⟨fun Y => ⟨ofComp Y, ⟨compIso Y⟩⟩⟩

end ConnPair

end Buffalo.Topos.RingOver
