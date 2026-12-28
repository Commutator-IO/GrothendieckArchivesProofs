/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.RingsOverSheafFactor
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the idempotents of a direct image

Let `(C, J)` be a small site, `I` and `L` two sheaves of sets which are locally constant of finite
rank, `A₀` and `B₀` two `0`-connected rings over `I` and `L`. The idempotents of the direct image of
`A₀` describe the connected components, that is `I`. We prove that the homomorphism between the
direct images attached to a pair `(φ, β)` is bijective on the idempotents if and only if `φ` is an
isomorphism.

## Main definitions

* `IsPiZeroIso f`: the homomorphism `f` of sheaves of rings is bijective on the idempotents.

## Main results

* `PairHom.isPiZeroIso_of_isIso`, `PairHom.isIso_base`: the two implications;
* `PairHom.isPiZeroIso_iff`: the equivalence.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 4:00:09
-/

@[expose] public section

universe v

open CategoryTheory Opposite

namespace Buffalo.Topos.RingOver

variable {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}

/-- The homomorphism `f` between two presheaves of rings is bijective on the idempotents. For the
rings which have locally a finite number of connected components, this means that `f` induces an
isomorphism between the sheaves of the connected components. -/
def IsPiZeroIso {R R' : Cᵒᵖ ⥤ CommRingCat.{v}} (f : R ⟶ R') : Prop :=
  ∀ T, Set.BijOn (f.app T).hom {a | a * a = a} {a | a * a = a}

variable {I L : Cᵒᵖ ⥤ Type v} {A₀ : I.Elements ⥤ CommRingCat.{v}}
  {B₀ : L.Elements ⥤ CommRingCat.{v}}

/-- A local property over an element of `L`, seen over an element of `I` with the same object. -/
lemma Loc.transfer {T : Cᵒᵖ} {y : L.obj T} {z : I.obj T}
    {Q : ∀ e' : L.Elements, (L.elementsMk T y ⟶ e') → Prop} (h : Loc J (L.elementsMk T y) Q) :
    Loc J (I.elementsMk T z) fun e' ψ => Q (L.elementsMk e'.obj (L.map ψ.hom y)) ⟨ψ.hom, rfl⟩ :=
  Loc.of_sieve h fun e' ψ hψ => locSieve_apply (e := L.elementsMk T y)
    (ψ := (⟨ψ.hom, rfl⟩ : _ ⟶ L.elementsMk e'.obj (L.map ψ.hom y))) hψ

namespace PairHom

variable (p : PairHom A₀ B₀)

/-- The value of the image of `a` at the section `y`. -/
lemma ev_push {T T' : Cᵒᵖ} (y : L.obj T') (f : T ⟶ T') (a : Sec A₀ T) :
    Sec.ev (L.elementsMk T' y) f ((p.push.app T).hom a) =
      p.app (L.elementsMk T' y) (Sec.ev (I.elementsMk T' (p.base.app _ y)) f a) := rfl

lemma ev_push_eq_zero {T T' : Cᵒᵖ} {y : L.obj T'} {f : T ⟶ T'} {a : Sec A₀ T} {z : I.obj T'}
    (hz : p.base.app _ y = z) (h : Sec.ev (I.elementsMk T' z) f a = 0) :
    Sec.ev (L.elementsMk T' y) f ((p.push.app T).hom a) = 0 := by
  subst hz
  rw [ev_push, h, map_zero]

lemma ev_push_eq_one {T T' : Cᵒᵖ} {y : L.obj T'} {f : T ⟶ T'} {a : Sec A₀ T} {z : I.obj T'}
    (hz : p.base.app _ y = z) (h : Sec.ev (I.elementsMk T' z) f a = 1) :
    Sec.ev (L.elementsMk T' y) f ((p.push.app T).hom a) = 1 := by
  subst hz
  rw [ev_push, h, map_one]

lemma base_map {T T' : Cᵒᵖ} (f : T ⟶ T') (y : L.obj T) :
    p.base.app _ (L.map f y) = I.map f (p.base.app _ y) :=
  ConcreteCategory.congr_hom (p.base.naturality f) y

section Idem

variable (hA : IsRingOver J A₀) (hA' : ZeroConnected J A₀) (hB : IsRingOver J B₀)
  (hB' : ZeroConnected J B₀)

include hA' in
/-- The values of an idempotent of the direct image are locally `0` or `1`. -/
lemma _root_.Buffalo.Topos.RingOver.Sec.loc_idem {T : Cᵒᵖ} {a : Sec A₀ T} (ha : a * a = a)
    (e : I.Elements) (f : T ⟶ e.obj) :
    Loc J e fun e' ψ => Sec.ev e' (f ≫ ψ.hom) a = 0 ∨ Sec.ev e' (f ≫ ψ.hom) a = 1 := by
  refine (hA'.idem e (Sec.ev e f a) (by rw [← map_mul, ha])).mono fun e' ψ h => ?_
  rwa [Sec.res_ev] at h

include hA hA' hB' in
/-- If `φ` is bijective, the homomorphism between the direct images is injective on the
idempotents. Here `φ` surjective is enough. -/
lemma push_injOn (hφ : ∀ T, Function.Surjective (p.base.app T)) (T : Cᵒᵖ) :
    Set.InjOn (p.push.app T).hom {a : Sec A₀ T | a * a = a} := by
  intro a ha a' ha' haa
  refine Sec.ext fun e f => hA.ext res_res
    (((Sec.loc_idem hA' ha e f).and (Sec.loc_idem hA' ha' e f)).mono fun e' ψ h => ?_)
  refine (Sec.res_ev a f ψ).trans (Eq.trans ?_ (Sec.res_ev a' f ψ).symm)
  obtain ⟨y, hy⟩ := hφ _ e'.val
  have h1 := congrArg (Sec.ev (L.elementsMk e'.obj y) (f ≫ ψ.hom)) haa
  have hv (h01 : (0 : B₀.obj (L.elementsMk e'.obj y)) = 1) :
      Sec.ev e' (f ≫ ψ.hom) a = Sec.ev e' (f ≫ ψ.hom) a' := by
    have := hA.subsingleton res_res (e := e') (hB'.void _ h01)
    exact Subsingleton.elim _ _
  rcases h with ⟨h | h, h' | h'⟩
  · rw [h, h']
  · exact hv ((p.ev_push_eq_zero hy h).symm.trans (h1.trans (p.ev_push_eq_one hy h')))
  · exact hv ((p.ev_push_eq_zero hy h').symm.trans (h1.symm.trans (p.ev_push_eq_one hy h)))
  · rw [h, h']

include hA hB hB' in
/-- If `φ` is bijective, the homomorphism between the direct images is surjective on the
idempotents. -/
lemma push_surjOn (hφ : ∀ T, Function.Bijective (p.base.app T)) (T : Cᵒᵖ) :
    Set.SurjOn (p.push.app T).hom {a : Sec A₀ T | a * a = a} {b : Sec B₀ T | b * b = b} := by
  intro b hb
  let P (e : I.Elements) (f : T ⟶ e.obj) (c : A₀.obj e) : Prop :=
    (c = 0 ∧ ∀ y, p.base.app _ y = e.val → Sec.ev (L.elementsMk e.obj y) f b = 0) ∨
    (c = 1 ∧ ∀ y, p.base.app _ y = e.val → Sec.ev (L.elementsMk e.obj y) f b = 1)
  have hP {e e' : I.Elements} (f : T ⟶ e.obj) (ψ : e ⟶ e') {c : A₀.obj e} (h : P e f c) :
      P e' (f ≫ ψ.hom) (res A₀ ψ c) := by
    obtain ⟨y, hy⟩ := (hφ _).2 e.val
    have h1 (y' : L.obj e'.obj) (hy' : p.base.app _ y' = e'.val) : L.map ψ.hom y = y' :=
      (hφ _).1 (by rw [p.base_map, hy, hy', ψ.map_val])
    have h2 (y' : L.obj e'.obj) (hy' : p.base.app _ y' = e'.val) :
        Sec.ev (L.elementsMk e'.obj y') (f ≫ ψ.hom) b =
          res B₀ (arr (e := L.elementsMk e'.obj y') y ψ.hom (h1 y' hy'))
            (Sec.ev (L.elementsMk e.obj y) f b) :=
      (Sec.res_ev (e := L.elementsMk e.obj y) (e' := L.elementsMk e'.obj y') b f
        (arr y ψ.hom (h1 y' hy'))).symm
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact .inl ⟨by rw [h, map_zero], fun y' hy' => by rw [h2 y' hy', h' y hy, map_zero]⟩
    · exact .inr ⟨by rw [h, map_one], fun y' hy' => by rw [h2 y' hy', h' y hy, map_one]⟩
  have hu {e : I.Elements} (f : T ⟶ e.obj) (c c' : A₀.obj e) (h : P e f c) (h' : P e f c') :
      c = c' := by
    obtain ⟨y, hy⟩ := (hφ _).2 e.val
    have hv (h01 : (0 : B₀.obj (L.elementsMk e.obj y)) = 1) : c = c' := by
      have := hA.subsingleton res_res (e := e) (hB'.void _ h01)
      exact Subsingleton.elim _ _
    rcases h with ⟨h, h1⟩ | ⟨h, h1⟩ <;> rcases h' with ⟨h', h1'⟩ | ⟨h', h1'⟩
    · rw [h, h']
    · exact hv ((h1 y hy).symm.trans (h1' y hy))
    · exact hv ((h1' y hy).symm.trans (h1 y hy))
    · rw [h, h']
  have key (q : Σ e : I.Elements, (T ⟶ e.obj)) := hA.glue res_res
    (fun e' (ψ : q.1 ⟶ e') c => P e' (q.2 ≫ ψ.hom) c)
    (fun e' e'' ψ χ c h => by
      have := hP _ χ h
      rwa [Category.assoc] at this)
    (fun e' ψ c c' h h' => hu _ c c' h h')
    (by
      obtain ⟨y, hy⟩ := (hφ _).2 q.1.val
      refine (Sec.loc_idem hB' hb (L.elementsMk q.1.obj y) q.2).transfer.mono fun e' ψ h => ?_
      have h1 (y' : L.obj e'.obj) (hy' : p.base.app _ y' = e'.val) : L.map ψ.hom y = y' :=
        (hφ _).1 (by rw [p.base_map, hy, hy', ψ.map_val])
      rcases h with h | h
      · exact ⟨0, .inl ⟨rfl, fun y' hy' => by rw [← h1 y' hy']; exact h⟩⟩
      · exact ⟨1, .inr ⟨rfl, fun y' hy' => by rw [← h1 y' hy']; exact h⟩⟩)
  choose a ha ha' using key
  let a₀ : Sec A₀ T := ⟨a, fun e e' f ψ => by
    refine ha' ⟨e', f ≫ ψ.hom⟩ _ (((ha ⟨e, f⟩).pull ψ).mono fun e'' χ h => ?_)
    change P e'' ((f ≫ ψ.hom) ≫ χ.hom) (res A₀ χ (res A₀ ψ (a ⟨e, f⟩)))
    rw [res_res, Category.assoc]
    exact h⟩
  refine ⟨a₀, Sec.ext fun e f => hA.ext res_res ((ha ⟨e, f⟩).mono fun e' ψ h => ?_),
    Sec.ext fun e f => hB.ext res_res ?_⟩
  · change res A₀ ψ (a ⟨e, f⟩ * a ⟨e, f⟩) = res A₀ ψ (a ⟨e, f⟩)
    rw [map_mul]
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp
  · refine ((ha ⟨I.elementsMk e.obj (p.base.app _ e.val), f⟩).transfer (z := e.val)).mono
      fun e' ψ h => ?_
    refine (Sec.res_ev ((p.push.app T).hom a₀) f ψ).trans (Eq.trans ?_ (Sec.res_ev b f ψ).symm)
    have h1 : p.base.app _ e'.val = I.map ψ.hom (p.base.app _ e.val) := by
      rw [← ψ.map_val, p.base_map]
    have h2 : Sec.ev (I.elementsMk e'.obj (I.map ψ.hom (p.base.app _ e.val))) (f ≫ ψ.hom) a₀ =
        res A₀ (arr (e := I.elementsMk e'.obj _) (p.base.app _ e.val) ψ.hom rfl)
          (a ⟨I.elementsMk e.obj (p.base.app _ e.val), f⟩) :=
      (Sec.res_ev (e := I.elementsMk e.obj (p.base.app _ e.val))
        (e' := I.elementsMk e'.obj (I.map ψ.hom (p.base.app _ e.val))) a₀ f
        (arr (p.base.app _ e.val) ψ.hom rfl)).symm
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact (p.ev_push_eq_zero h1 (h2.trans h)).trans (h' _ h1).symm
    · exact (p.ev_push_eq_one h1 (h2.trans h)).trans (h' _ h1).symm

/-- If `φ` is an isomorphism, the homomorphism between the direct images is bijective on the
idempotents. -/
theorem isPiZeroIso_of_isIso (hA : IsRingOver J A₀) (hA' : ZeroConnected J A₀)
    (hB : IsRingOver J B₀) (hB' : ZeroConnected J B₀) [IsIso p.base] : IsPiZeroIso p.push := by
  have hφ (T : Cᵒᵖ) : Function.Bijective (p.base.app T) :=
    (isIso_iff_bijective (p.base.app T)).1 inferInstance
  refine fun T => ⟨fun a ha => ?_, p.push_injOn hA hA' hB' (fun T => (hφ T).2) T,
    p.push_surjOn hA hB hB' hφ T⟩
  exact ((map_mul _ a a).symm.trans (congrArg _ ha))

end Idem

section Converse

variable (hp : IsPiZeroIso p.push) (hA : IsRingOver J A₀) (hA' : ZeroConnected J A₀)
  (hB : IsRingOver J B₀) (hB' : ZeroConnected J B₀) {n m : ℕ} (hI : LocallyConstRank J I n)
  (hL : LocallyConstRank J L m) (hI' : Presieve.IsSheaf J I) (hL' : Presieve.IsSheaf J L)

include hp hA' hB hB' hL hL' in
/-- If the homomorphism between the direct images is bijective on the idempotents, then `φ` is
injective. -/
lemma base_injective (T : Cᵒᵖ) : Function.Injective (p.base.app T) := by
  intro y y' hyy
  have hD := descentOver_of_isSheaf (L := L) hL'
  refine hD.ext (e := L.elementsMk T y) map_comp_elt
    (Loc.bind ((hL.loc _).mono fun e' ψ ⟨b, hb⟩ => ?_))
  refine Loc.bind (((hb.loc (L.map ψ.hom y)).and (hb.loc (L.map ψ.hom y'))).mono
    fun e'' χ ⟨⟨k, hk⟩, l, hl⟩ => ?_)
  have hk' : L.map (ψ ≫ χ).hom y = L.map χ.hom (b k) := (map_map _ _ _).trans hk.symm
  have hl' : L.map (ψ ≫ χ).hom y' = L.map χ.hom (b l) := (map_map _ _ _).trans hl.symm
  have h1 (e : L.Elements) (ω : e'' ⟶ e) (y : L.obj T) :
      L.map (ψ ≫ χ ≫ ω).hom y = L.map ω.hom (L.map (ψ ≫ χ).hom y) :=
    (congrArg (fun f => L.map f y) (Category.assoc ψ.hom χ.hom ω.hom).symm).trans (map_map _ _ _)
  by_cases hkl : k = l
  · subst hkl
    exact .of_forall fun e ω => (h1 e ω y).trans ((congrArg (L.map ω.hom)
      (hk'.trans hl'.symm)).trans (h1 e ω y').symm)
  · obtain ⟨d, hd⟩ := Sec.exists_delta hB (hb.restrict χ.hom) k
    have hdd : d * d = d := Sec.ext_basis hB (hb.restrict χ.hom) fun l => by
      rw [map_mul, hd]
      split_ifs <;> simp
    obtain ⟨a, ha, had⟩ := (hp e''.obj).2.2 hdd
    let z := p.base.app _ (L.map χ.hom (b k))
    have hz : p.base.app _ (L.map χ.hom (b l)) = z := by
      rw [← hl', p.base_map, ← hyy, ← p.base_map, hk']
    refine ((Sec.loc_idem hA' ha (I.elementsMk e''.obj z) (𝟙 _)).transfer (z := e''.val)).mono
      fun e ω h => ?_
    have hv {x : L.obj e.obj} (h01 : (0 : B₀.obj (L.elementsMk e.obj x)) = 1) :
        L.map (ψ ≫ χ ≫ ω).hom y = L.map (ψ ≫ χ ≫ ω).hom y' := by
      have := hD.subsingleton map_comp_elt (hB'.void _ h01)
      exact Subsingleton.elim _ _
    have hd' (j : Fin m) : Sec.ev (L.elementsMk e.obj (L.map ω.hom (L.map χ.hom (b j))))
        (𝟙 _ ≫ ω.hom) ((p.push.app e''.obj).hom a) = if j = k then 1 else 0 := by
      have h2 := Sec.res_ev (e := L.elementsMk e''.obj (L.map χ.hom (b j)))
        (e' := L.elementsMk e.obj (L.map ω.hom (L.map χ.hom (b j)))) d (𝟙 _) ⟨ω.hom, rfl⟩
      rw [hd] at h2
      refine ((congrArg _ had).trans h2.symm).trans ?_
      split_ifs <;> simp
    rcases h with h | h
    · refine hv ((p.ev_push_eq_zero (y := L.map ω.hom (L.map χ.hom (b k))) ?_ h).symm.trans
        ((hd' k).trans (ite_eq_left rfl)))
      exact p.base_map _ _
    · refine hv (((p.ev_push_eq_one (y := L.map ω.hom (L.map χ.hom (b l))) ?_ h).symm.trans
        ((hd' l).trans (ite_eq_right (Ne.symm hkl)))).symm)
      rw [p.base_map, hz]

include hp hA hA' hB hB' hI hL hI' hL' in
/-- If the homomorphism between the direct images is bijective on the idempotents, then `φ` is
surjective. -/
lemma base_surjective (T : Cᵒᵖ) : Function.Surjective (p.base.app T) := by
  intro z
  have hinj := p.base_injective hp hA' hB hB' hL hL'
  have hD := descentOver_of_isSheaf (L := I) hL'
  suffices h0 : Loc J (I.elementsMk T z) fun e ψ => ∃ y : L.obj e.obj, p.base.app _ y = e.val by
    obtain ⟨y, hy, -⟩ := hD.glue map_comp_elt (e := I.elementsMk T z)
      (fun e _ y => p.base.app _ y = e.val)
      (fun e e' _ χ y h => by rw [p.base_map, h, χ.map_val])
      (fun e _ y y' h h' => hinj _ (h.trans h'.symm)) h0
    refine ⟨y, (descentOver_of_isSheaf (L := I) hI').ext (e := I.elementsMk T z) map_comp_elt
      (hy.mono fun e ψ h => ?_)⟩
    exact (p.base_map _ _).symm.trans (h.trans ψ.map_val.symm)
  refine Loc.bind (((hI.loc (I.elementsMk T z)).and (hL.loc _)).mono
    fun e ψ ⟨⟨b, hb⟩, c, hc⟩ => ?_)
  refine Loc.bind (((hb.loc e.val).and
    (Loc.all fun l => hb.loc (p.base.app _ (c l)))).mono fun e' χ ⟨⟨k, hk⟩, hm⟩ => ?_)
  choose m hm using hm
  by_cases hex : ∃ l, m l = k
  · obtain ⟨l, hl⟩ := hex
    refine .of_forall fun e'' ω => ⟨L.map (χ ≫ ω).hom (c l), ?_⟩
    rw [p.base_map, ← map_comp_elt χ ω, ← hm l, hl, hk, χ.map_val, ω.map_val]
  · obtain ⟨d, hd⟩ := Sec.exists_delta hA (hb.restrict χ.hom) k
    have hdd : d * d = d := Sec.ext_basis hA (hb.restrict χ.hom) fun l => by
      rw [map_mul, hd]
      split_ifs <;> simp
    have h1 : (p.push.app e'.obj).hom d = 0 := Sec.ext_basis hB (hc.restrict χ.hom) fun l => by
      refine (p.ev_push_eq_zero (z := I.map χ.hom (b (m l))) ?_
        ((hd (m l)).trans (ite_eq_right ?_))).trans (map_zero _).symm
      · rw [p.base_map, hm l]
      · exact fun h => hex ⟨l, h⟩
    have h2 : d = 0 := (hp e'.obj).2.1 hdd (mul_zero 0) (h1.trans (map_zero _).symm)
    refine .of_void (hA'.void (I.elementsMk e'.obj (I.map χ.hom (b k))) ?_)
    have h3 := hd k
    rwa [h2, map_zero, ite_eq_left rfl] at h3

include hp hA hA' hB hB' hI hL hI' hL' in
/-- If the homomorphism between the direct images is bijective on the idempotents, then `φ` is an
isomorphism. -/
theorem isIso_base : IsIso p.base := by
  have (T : Cᵒᵖ) : IsIso (p.base.app T) := (isIso_iff_bijective _).2
    ⟨p.base_injective hp hA' hB hB' hL hL' T, p.base_surjective hp hA hA' hB hB' hI hL hI' hL' T⟩
  exact NatIso.isIso_of_isIso_app _

include hA hA' hB hB' hI hL hI' hL' in
/-- For `0`-connected rings over locally constant sheaves of finite rank, the homomorphism between
the direct images is bijective on the idempotents if and only if the morphism between the sheaves
of the connected components is an isomorphism. -/
theorem isPiZeroIso_iff : IsPiZeroIso p.push ↔ IsIso p.base :=
  ⟨fun hp => p.isIso_base hp hA hA' hB hB' hI hL hI' hL',
    fun _ => p.isPiZeroIso_of_isIso hA hA' hB hB'⟩

end Converse

end PairHom

end Buffalo.Topos.RingOver
