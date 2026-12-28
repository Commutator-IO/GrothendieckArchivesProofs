/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.RingsOverSheaf
import Grothendieck.Attr

/-!
# Buffalo, topos theory: homomorphisms between direct images of rings

Let `(C, J)` be a small site, `I` and `L` two sheaves of sets on it, `A₀` a ring over `I` and `B₀` a
ring over `L`. We suppose that `I` is locally constant of finite rank and that `B₀` is
`0`-connected. Then every homomorphism from the direct image of `A₀` to that of `B₀` comes from a
unique pair formed of a morphism `φ : L ⟶ I` and of a homomorphism `φ^* A₀ ⟶ B₀` over `L`.

## Main definitions

* `PairHom A₀ B₀`: the pairs `(φ, β)`;
* `PairHom.push`: the homomorphism between the direct images.

## Main results

* `loc_surjective`: over a locally constant sheaf of finite rank, the evaluation of the sections of
  the direct image is locally surjective;
* `PairHom.push_bijective`: the unique factorization.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 3:57:59 and 4:00:09
-/

@[expose] public section

universe v

open CategoryTheory Opposite

namespace Buffalo.Topos.RingOver

variable {C : Type v} [SmallCategory C] {J : GrothendieckTopology C} {I L : Cᵒᵖ ⥤ Type v}
  {A₀ : I.Elements ⥤ CommRingCat.{v}} {B₀ : L.Elements ⥤ CommRingCat.{v}}

/-! ## Sections of a sheaf over the elements of another one -/

section Pullback

/-- A sheaf of sets satisfies the descent condition over the elements of any presheaf. -/
lemma descentOver_of_isSheaf (hI : Presieve.IsSheaf J I) :
    DescentOver J (fun e : L.Elements => I.obj e.obj) fun ψ => I.map ψ.hom := by
  intro e S hS x hx
  let el {T : C} (g : T ⟶ e.obj.unop) : e ⟶ L.elementsMk (op T) (L.map g.op e.val) := ⟨g.op, rfl⟩
  let y : Presieve.FamilyOfElements I S.arrows := fun T g hg => x _ (el g) hg
  have hy' {T : Cᵒᵖ} (z : L.obj T) (f : e.obj ⟶ T) (hf : L.map f e.val = z) (h : S f.unop) :
      y f.unop h = x (L.elementsMk T z) ⟨f, hf⟩ h := by
    subst hf
    rfl
  have hy (e' : L.Elements) (ψ : e ⟶ e') (h : S ψ.hom.unop) : y ψ.hom.unop h = x e' ψ h :=
    hy' e'.val ψ.hom ψ.map_val h
  have hc : y.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro T T' g p hg
    have h1 := hx _ (L.elementsMk (op T') (L.map (p ≫ g).op e.val)) (el g)
      ⟨p.op, by rw [op_comp, map_map]⟩ hg (S.downward_closed hg p)
    exact h1.symm
  obtain ⟨c, hc1, hc2⟩ := hI S hS y hc
  refine ⟨c, fun e' ψ h => (hc1 ψ.hom.unop h).trans (hy e' ψ h), fun c' hc' => hc2 _ ?_⟩
  exact fun T g hg => hc' _ (el g) hg

/-- On an object where `I` is constant, every section is locally one of the sections of the
basis. -/
lemma IsBasis.loc {n : ℕ} {e : L.Elements} {b : Fin n → I.obj e.obj} (hb : IsBasis J b)
    (x : I.obj e.obj) : Loc J e fun _ ψ => ∃ k, I.map ψ.hom (b k) = I.map ψ.hom x := by
  refine Loc.of_sieve (hb.exists_eq (I.elementsMk e.obj x) (𝟙 _)) fun e' ψ hψ => ?_
  obtain ⟨k, hk⟩ := locSieve_apply (e := I.elementsMk e.obj x)
    (ψ := (⟨ψ.hom, rfl⟩ : I.elementsMk e.obj x ⟶ I.elementsMk e'.obj (I.map ψ.hom x))) hψ
  refine ⟨k, ?_⟩
  rwa [Category.id_comp] at hk

lemma LocallyConstRank.loc {n : ℕ} (hI : LocallyConstRank J I n) (e : L.Elements) :
    Loc J e fun e' _ => ∃ b : Fin n → I.obj e'.obj, IsBasis J b := by
  obtain ⟨S, hS, h⟩ := hI e.obj.unop
  exact Loc.of_sieve hS fun e' ψ hψ => h _ ψ.hom.unop hψ

/-- The section `a` of the direct image has on the restriction of `x` the value `c`. -/
def Val {T T' : Cᵒᵖ} (x : I.obj T) (c : A₀.obj (I.elementsMk T x)) (f : T ⟶ T')
    (a : Sec A₀ T') : Prop :=
  ∀ (z : I.obj T') (hz : I.map f x = z),
    Sec.ev (I.elementsMk T' z) (𝟙 T') a = res A₀ (arr x f hz) c

lemma ev_restrict_id {T T' : Cᵒᵖ} (g : T ⟶ T') (a : Sec A₀ T) {x : I.obj T} {z : I.obj T'}
    (hz : I.map g x = z) : Sec.ev (I.elementsMk T' z) (𝟙 T') (Sec.restrict g a) =
      res A₀ (arr x g hz) (Sec.ev (I.elementsMk T x) (𝟙 T) a) := by
  rw [Sec.ev_restrict, Sec.res_ev]
  exact congrArg (fun f => Sec.ev _ f a) ((Category.comp_id g).trans (Category.id_comp g).symm)

lemma Val.restrict {T T' T'' : Cᵒᵖ} {x : I.obj T} {c : A₀.obj (I.elementsMk T x)} {f : T ⟶ T'}
    {a : Sec A₀ T'} (h : Val x c f a) (g : T' ⟶ T'') : Val x c (f ≫ g) (Sec.restrict g a) := by
  intro z hz
  rw [ev_restrict_id g a (x := I.map f x) ((map_map f g x).symm.trans hz), h _ rfl, res_res]
  rfl

variable (hA : IsRingOver J A₀) {n : ℕ} (hI : LocallyConstRank J I n)

include hA hI in
/-- Over a locally constant sheaf of finite rank, the evaluation of the sections of the direct image
at a section of `I` is locally surjective. -/
lemma loc_surjective (e : L.Elements) (x : I.obj e.obj) (c : A₀.obj (I.elementsMk e.obj x)) :
    Loc J e fun _ ψ => ∃ a, Val x c ψ.hom a := by
  refine Loc.bind ((hI.loc e).mono fun e' ψ ⟨b, hb⟩ => ?_)
  refine (hb.loc (I.map ψ.hom x)).mono fun e'' χ ⟨k, hk⟩ => ?_
  have h1 : I.map (ψ ≫ χ).hom x = I.map χ.hom (b k) := (map_map _ _ _).trans hk.symm
  obtain ⟨a, ha⟩ := Sec.exists_basis hA (hb.restrict χ.hom) (Function.update (fun _ => 0) k
    (res A₀ (arr x (ψ ≫ χ).hom h1) c))
  refine ⟨a, fun z hz => ?_⟩
  obtain rfl : I.map χ.hom (b k) = z := h1.symm.trans hz
  rw [ha k, Function.update_self]

end Pullback

/-! ## The pairs -/

section Pairs

variable (A₀ B₀) in
/-- The pairs formed of a morphism `φ : L ⟶ I` and of a homomorphism `β` over `L` from the inverse
image `φ^* A₀` to `B₀`. -/
structure PairHom where
  /-- The morphism between the sheaves of sets. -/
  base : L ⟶ I
  /-- The homomorphism over `L`. -/
  hom : NatTrans.mapElements base ⋙ A₀ ⟶ B₀

variable (p : PairHom A₀ B₀)

/-- The component at an element. -/
def PairHom.app (e : L.Elements) : A₀.obj (I.elementsMk e.obj (p.base.app _ e.val)) →+* B₀.obj e :=
  (p.hom.app e).hom

lemma PairHom.res_app {e e' : L.Elements} (ψ : e ⟶ e')
    (c : A₀.obj (I.elementsMk e.obj (p.base.app _ e.val))) :
    res B₀ ψ (p.app e c) = p.app e' (res A₀ ((NatTrans.mapElements p.base).map ψ) c) :=
  (ConcreteCategory.congr_hom (p.hom.naturality ψ) c).symm

/-- The homomorphism between the direct images: the value of the image of `a` at the section `y` of
`L` is the image by `β` of the value of `a` at the section `φ(y)` of `I`. -/
def PairHom.push : RingOver.push A₀ ⟶ RingOver.push B₀ where
  app T := CommRingCat.ofHom
    { toFun := fun a => ⟨fun q => p.app q.1 (Sec.ev (I.elementsMk q.1.obj (p.base.app _ q.1.val))
          q.2 a), fun e e' f ψ => by
            rw [p.res_app]
            exact congrArg (p.app e') (Sec.res_ev (e := (NatTrans.mapElements p.base).obj e)
              (e' := (NatTrans.mapElements p.base).obj e') a f
              ((NatTrans.mapElements p.base).map ψ))⟩
      map_one' := Subtype.ext (funext fun q => by simp)
      map_mul' := fun a b => Subtype.ext (funext fun q => by simp)
      map_zero' := Subtype.ext (funext fun q => by simp)
      map_add' := fun a b => Subtype.ext (funext fun q => by simp) }
  naturality T T' g := rfl

end Pairs

/-! ## The factorization -/

section Factor

variable (h : push A₀ ⟶ push B₀)

/-- The homomorphism `h`, followed by the evaluation at an element of `L`. -/
def hev (e : L.Elements) : Sec A₀ e.obj →+* B₀.obj e := (Sec.ev e (𝟙 _)).comp (h.app e.obj).hom

lemma ev_app {T : Cᵒᵖ} (e : L.Elements) (f : T ⟶ e.obj) (a : Sec A₀ T) :
    Sec.ev e f ((h.app T).hom a) = hev h e (Sec.restrict f a) := by
  have h1 : (h.app e.obj).hom (Sec.restrict f a) = Sec.restrict f ((h.app T).hom a) :=
    ConcreteCategory.congr_hom (h.naturality f) a
  exact (congrArg (fun f => Sec.ev e f ((h.app T).hom a)) (Category.comp_id f).symm).trans
    (congrArg (Sec.ev e (𝟙 _)) h1.symm)

lemma res_hev {e e' : L.Elements} (ψ : e ⟶ e') (a : Sec A₀ e.obj) :
    res B₀ ψ (hev h e a) = hev h e' (Sec.restrict ψ.hom a) := by
  rw [← ev_app]
  exact (Sec.res_ev _ _ _).trans (congrArg (fun f => Sec.ev e' f _) (Category.id_comp _))

/-- At the element `e` of `L`, the homomorphism `h` depends only on the values at the section `x` of
`I`. -/
def Supports (e : L.Elements) (x : I.obj e.obj) : Prop :=
  ∀ (e' : L.Elements) (ψ : e ⟶ e') (z : I.obj e'.obj), I.map ψ.hom x = z → ∀ a : Sec A₀ e'.obj,
    Sec.ev (I.elementsMk e'.obj z) (𝟙 _) a = 0 → hev h e' a = 0

variable {h}

lemma Supports.pull {e e' : L.Elements} {x : I.obj e.obj} (hx : Supports h e x) (ψ : e ⟶ e') :
    Supports h e' (I.map ψ.hom x) := fun e'' χ z hz a ha =>
  hx e'' (ψ ≫ χ) z ((map_map _ _ _).trans hz) a ha

variable (hB : IsRingOver J B₀)

include hB in
lemma Supports.of_loc {e : L.Elements} {x : I.obj e.obj}
    (hx : Loc J e fun e' ψ => Supports h e' (I.map ψ.hom x)) : Supports h e x := by
  intro e' ψ z hz a ha
  refine hB.ext res_res ((hx.pull ψ).mono fun e'' χ hχ => ?_)
  rw [res_hev, map_zero]
  refine hχ e'' (𝟙 _) (I.map χ.hom z) ?_ _ ?_
  · have h1 : I.map (𝟙 e''.obj) (I.map (ψ ≫ χ).hom x) = I.map (ψ ≫ χ).hom x :=
      ConcreteCategory.congr_hom (I.map_id _) _
    refine h1.trans ?_
    rw [← hz]
    exact map_map _ _ _
  · rw [ev_restrict_id χ.hom a rfl, ha, map_zero]

variable (hA : IsRingOver J A₀)

include hA in
/-- If `h` takes the value `1` on the idempotent attached to a section of the basis, then `h`
depends only on the values at this section. -/
lemma supports_of_delta {n : ℕ} {e : L.Elements} {b : Fin n → I.obj e.obj} (hb : IsBasis J b)
    (k : Fin n) {a : Sec A₀ e.obj}
    (ha : ∀ l, Sec.ev (I.elementsMk _ (b l)) (𝟙 _) a = if l = k then 1 else 0)
    (h1 : hev h e a = 1) : Supports h e (b k) := by
  rintro e' ψ _ rfl a' ha'
  have h2 : a' * Sec.restrict ψ.hom a = 0 := Sec.ext_basis hA (hb.restrict ψ.hom) fun l => by
    rw [map_mul, map_zero, ev_restrict_id ψ.hom a rfl, ha]
    by_cases hl : l = k
    · subst hl
      rw [ha', zero_mul]
    · rw [ite_eq_right hl, map_zero, mul_zero]
  have h3 := congrArg (hev h e') h2
  rwa [map_mul, ← res_hev, h1, map_one, mul_one, map_zero] at h3

variable (hB' : ZeroConnected J B₀) {n : ℕ} (hI : LocallyConstRank J I n)
  (hI' : Presieve.IsSheaf J I)

lemma map_comp_elt {e e' e'' : L.Elements} (ψ : e ⟶ e') (χ : e' ⟶ e'') (c : I.obj e.obj) :
    I.map χ.hom (I.map ψ.hom c) = I.map (ψ ≫ χ).hom c := (map_map _ _ _).symm

include hA hB' hI hI'

/-- The section of `I` on which `h` depends is unique. -/
lemma Supports.unique {e : L.Elements} {x y : I.obj e.obj} (hx : Supports h e x)
    (hy : Supports h e y) : x = y := by
  have hD := descentOver_of_isSheaf (L := L) hI'
  refine hD.ext map_comp_elt (Loc.bind ((hI.loc e).mono fun e' ψ ⟨b, hb⟩ => ?_))
  refine ((hb.loc (I.map ψ.hom x)).and (hb.loc (I.map ψ.hom y))).mono
    fun e'' χ ⟨⟨k, hk⟩, l, hl⟩ => ?_
  have hk' : I.map (ψ ≫ χ).hom x = I.map χ.hom (b k) := (map_map _ _ _).trans hk.symm
  have hl' : I.map (ψ ≫ χ).hom y = I.map χ.hom (b l) := (map_map _ _ _).trans hl.symm
  by_cases hkl : k = l
  · subst hkl
    exact hk'.trans hl'.symm
  · obtain ⟨a, ha⟩ := Sec.exists_delta hA (hb.restrict χ.hom) k
    have h1 : hev h e'' a = 0 := hy e'' (ψ ≫ χ) _ hl' a (by rw [ha, ite_eq_right (Ne.symm hkl)])
    have h2 : hev h e'' (a - 1) = 0 := hx e'' (ψ ≫ χ) _ hk' _ (by
      rw [map_sub, ha, ite_eq_left rfl, map_one, sub_self])
    rw [map_sub, h1, map_one, zero_sub, neg_eq_zero] at h2
    have := hD.subsingleton map_comp_elt (hB'.void e'' h2.symm)
    exact Subsingleton.elim _ _

include hB in
/-- There is a section of `I` on which `h` depends. -/
lemma exists_supports (e : L.Elements) : ∃ x : I.obj e.obj, Supports h e x := by
  suffices h0 : Loc J e fun e' _ => ∃ x : I.obj e'.obj, Supports h e' x by
    obtain ⟨x, hx, -⟩ := (descentOver_of_isSheaf (L := L) hI').glue map_comp_elt
      (e := e) (fun e' _ x => Supports h e' x) (fun _ _ _ χ _ hx => hx.pull χ)
      (fun _ _ _ _ hx hy => hx.unique hA hB' hI hI' hy) h0
    exact ⟨x, .of_loc hB hx⟩
  refine Loc.bind ((hI.loc e).mono fun e' ψ ⟨b, hb⟩ => ?_)
  choose a ha using Sec.exists_delta hA hb
  have h1 (k : Fin n) : a k * a k = a k := Sec.ext_basis hA hb fun l => by
    rw [map_mul, ha]
    split_ifs <;> simp
  have h2 : ∑ k, a k = 1 := Sec.ext_basis hA hb fun l => by
    rw [map_sum, map_one, Finset.sum_eq_single l (fun k _ hk => by rw [ha, ite_eq_right hk.symm])
      (fun h => (h (Finset.mem_univ l)).elim), ha, ite_eq_left rfl]
  refine Loc.bind ((Loc.all fun k => hB'.idem e' (hev h e' (a k)) (by rw [← map_mul, h1])).mono
    fun e'' χ hχ => ?_)
  by_cases h3 : ∃ k, res B₀ χ (hev h e' (a k)) = 1
  · obtain ⟨k, hk⟩ := h3
    have h4 : Supports h e'' (I.map χ.hom (b k)) := by
      rw [res_hev] at hk
      refine supports_of_delta hA (hb.restrict χ.hom) k (fun l => ?_) hk
      rw [ev_restrict_id χ.hom (a k) rfl, ha]
      split_ifs <;> simp
    exact .of_forall fun e''' ω => ⟨_, h4.pull ω⟩
  · refine .of_void (hB'.void e'' ?_)
    have h4 := congrArg (fun a => res B₀ χ (hev h e' a)) h2
    simp only [map_sum, map_one] at h4
    rw [← h4]
    exact (Finset.sum_eq_zero fun k _ => (hχ k).resolve_right fun h => h3 ⟨k, h⟩).symm

omit hB' hI' in
include hB in
/-- The value of `h` at an element of `L`, as a function of the values at the section `x` of `I` on
which `h` depends. -/
lemma Supports.exists_value {e : L.Elements} {x : I.obj e.obj} (hx : Supports h e x)
    (c : A₀.obj (I.elementsMk e.obj x)) : ∃ d : B₀.obj e, ∀ (e' : L.Elements) (ψ : e ⟶ e')
      (a : Sec A₀ e'.obj), Val x c ψ.hom a → hev h e' a = res B₀ ψ d := by
  have key {e' : L.Elements} (ψ : e ⟶ e') (a a' : Sec A₀ e'.obj) (ha : Val x c ψ.hom a)
      (ha' : Val x c ψ.hom a') : hev h e' a = hev h e' a' := by
    refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hx e' ψ _ rfl _ ?_))
    rw [map_sub, ha _ rfl, ha' _ rfl, sub_self]
  obtain ⟨d, hd, -⟩ := hB.glue res_res (e := e)
    (fun e' ψ d => ∃ a, Val x c ψ.hom a ∧ hev h e' a = d)
    (fun e' e'' ψ χ d ⟨a, ha, had⟩ => ⟨_, ha.restrict χ.hom, by rw [← res_hev, had]⟩)
    (fun e' ψ d d' ⟨a, ha, had⟩ ⟨a', ha', had'⟩ => had.symm.trans ((key ψ a a' ha ha').trans had'))
    ((loc_surjective hA hI e x c).mono fun e' ψ ⟨a, ha⟩ => ⟨_, a, ha, rfl⟩)
  refine ⟨d, fun e' ψ a ha => hB.ext res_res ((hd.pull ψ).mono fun e'' χ ⟨a', ha', had'⟩ => ?_)⟩
  rw [res_hev, res_res, ← had']
  exact key (ψ ≫ χ) _ _ (ha.restrict χ.hom) ha'

include hB

/-- Existence of the factorization. -/
lemma exists_push_eq : ∃ p : PairHom A₀ B₀, p.push = h := by
  choose x hx using exists_supports (h := h) hB hA hB' hI hI'
  have hx' {e e' : L.Elements} (ψ : e ⟶ e') : I.map ψ.hom (x e) = x e' :=
    ((hx e).pull ψ).unique hA hB' hI hI' (hx e')
  choose β hβ using fun e => (hx e).exists_value hB hA hI
  have hloc (e : L.Elements) (c : A₀.obj (I.elementsMk e.obj (x e))) :=
    loc_surjective hA hI e (x e) c
  let β' (e : L.Elements) : A₀.obj (I.elementsMk e.obj (x e)) →+* B₀.obj e :=
    { toFun := β e
      map_one' := by
        have h1 := hβ e 1 e (𝟙 e) 1 fun z hz => by rw [map_one, map_one]
        rw [map_one, res_id] at h1
        exact h1.symm
      map_zero' := by
        have h1 := hβ e 0 e (𝟙 e) 0 fun z hz => by rw [map_zero, map_zero]
        rw [map_zero, res_id] at h1
        exact h1.symm
      map_mul' := fun c c' => hB.ext res_res (((hloc e c).and (hloc e c')).mono
        fun e' ψ ⟨⟨a, ha⟩, a', ha'⟩ => by
          rw [map_mul, ← hβ e c e' ψ a ha, ← hβ e c' e' ψ a' ha', ← map_mul]
          exact (hβ e _ e' ψ _ fun z hz => by rw [map_mul, map_mul, ha z hz, ha' z hz]).symm)
      map_add' := fun c c' => hB.ext res_res (((hloc e c).and (hloc e c')).mono
        fun e' ψ ⟨⟨a, ha⟩, a', ha'⟩ => by
          rw [map_add, ← hβ e c e' ψ a ha, ← hβ e c' e' ψ a' ha', ← map_add]
          exact (hβ e _ e' ψ _ fun z hz => by rw [map_add, map_add, ha z hz, ha' z hz]).symm) }
  let φ : L ⟶ I :=
    { app := fun T => ↾fun y => x (L.elementsMk T y)
      naturality := fun T T' f => by
        ext y
        exact (hx' (arr (e := L.elementsMk T' (L.map f y)) y f rfl)).symm }
  let p : PairHom A₀ B₀ :=
    { base := φ
      hom :=
        { app := fun e => CommRingCat.ofHom (β' e)
          naturality := fun e e' ψ => by
            refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
            refine hB.ext res_res (((hloc e c).pull ψ).mono fun e'' χ ⟨a, ha⟩ => ?_)
            change res B₀ χ (β e' (res A₀ ((NatTrans.mapElements φ).map ψ) c)) =
              res B₀ χ (res B₀ ψ (β e c))
            rw [res_res, ← hβ e c e'' (ψ ≫ χ) a ha]
            refine (hβ e' _ e'' χ a fun z hz => ?_).symm
            have h1 : I.map (ψ ≫ χ).hom (x e) = z :=
              (map_map _ _ _).trans ((congrArg _ (hx' ψ)).trans hz)
            rw [ha z h1]
            exact (res_res (A₀ := A₀) ((NatTrans.mapElements φ).map ψ)
              (arr (e := I.elementsMk e''.obj z) (x e') χ.hom hz) c).symm } }
  refine ⟨p, NatTrans.ext (funext fun T => CommRingCat.hom_ext (RingHom.ext fun a =>
    Sec.ext fun e f => ?_))⟩
  refine Eq.trans ?_ (ev_app h e f a).symm
  change β e (Sec.ev (I.elementsMk e.obj (x e)) f a) = _
  refine ((hβ e _ e (𝟙 e) (Sec.restrict f a) fun z hz => ?_).trans (res_id _ _)).symm
  have h1 : I.map (𝟙 e.obj) (x e) = x e := ConcreteCategory.congr_hom (I.map_id _) _
  obtain rfl : x e = z := h1.symm.trans hz
  exact (Sec.res_ev (e := I.elementsMk e.obj (x e)) (e' := I.elementsMk e.obj (x e)) a f
    (arr (x e) (𝟙 e.obj) hz)).symm

end Factor

section Main

variable (hA : IsRingOver J A₀) (hB : IsRingOver J B₀) (hB' : ZeroConnected J B₀) {n : ℕ}
  (hI : LocallyConstRank J I n) (hI' : Presieve.IsSheaf J I)

include hA hB hB' hI hI'

/-- The unique factorization. Let `I` be a locally constant sheaf of rank `n`, `A₀` a ring over `I`
and `B₀` a `0`-connected ring over a sheaf `L`. Every homomorphism from the direct image of `A₀` to
that of `B₀` comes from a unique pair formed of a morphism `φ : L ⟶ I` and of a homomorphism
`φ^* A₀ ⟶ B₀` over `L`. The sheaf `L` is arbitrary, and `A₀` need not be `0`-connected. -/
theorem PairHom.push_bijective :
    Function.Bijective (PairHom.push : PairHom A₀ B₀ → (RingOver.push A₀ ⟶ RingOver.push B₀)) := by
  refine ⟨fun p q hpq => ?_, fun h => exists_push_eq hB hA hB' hI hI'⟩
  have hp (p : PairHom A₀ B₀) (e : L.Elements) (a : Sec A₀ e.obj) : hev p.push e a =
    p.app e (Sec.ev (I.elementsMk e.obj (p.base.app _ e.val)) (𝟙 _) a) := rfl
  have hs (p : PairHom A₀ B₀) (e : L.Elements) :
      Supports p.push e (p.base.app _ e.val) := fun e' ψ z hz a ha => by
    have h1 : p.base.app _ e'.val = z := by
      rw [← hz, ← ψ.map_val]
      exact ConcreteCategory.congr_hom (p.base.naturality ψ.hom) e.val
    subst h1
    rw [hp, ha, map_zero]
  obtain ⟨φ, β⟩ := p
  obtain ⟨φ', β'⟩ := q
  obtain rfl : φ = φ' := by
    refine NatTrans.ext (funext fun T => ConcreteCategory.hom_ext _ _ fun y => ?_)
    exact (hs ⟨φ, β⟩ (L.elementsMk T y)).unique hA hB' hI hI' (hpq ▸ hs ⟨φ', β'⟩ (L.elementsMk T y))
  congr 1
  refine NatTrans.ext (funext fun e => CommRingCat.hom_ext (RingHom.ext fun c => ?_))
  refine hB.ext res_res ((loc_surjective hA hI e _ c).mono fun e' ψ ⟨a, ha⟩ => ?_)
  have h1 (p : PairHom A₀ B₀) (c : A₀.obj (I.elementsMk e.obj (p.base.app _ e.val)))
      (ha : Val _ c ψ.hom a) : res B₀ ψ (p.app e c) = hev p.push e' a := by
    rw [p.res_app, hp]
    exact congrArg (p.app e') (ha _ ((NatTrans.mapElements p.base).map ψ).map_val).symm
  exact (h1 ⟨φ, β⟩ c ha).trans ((congrArg (fun h => hev h e' a) hpq).trans (h1 ⟨φ, β'⟩ c ha).symm)

end Main

end Buffalo.Topos.RingOver
