/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 132, pages 16 to 23: extensions with a trivialisation

Let `W` be a group (`H̃` on the pages) with two normal subgroups `L` (`π`) and `K` (`H̃₀`), and put
`H = W/L`, `𝔊 = W/K`. The pages describe the extensions `G` of `H` by `N`, with a strict
trivialisation of their inverse image on `K`, by the extensions `G̃₀` of `𝔊` by `N`, with a lift
`φ : L → G̃₀` of `L → 𝔊`. The two kinds of data are of the same form, with `L` and `K` exchanged,
and we prove that the two categories are equivalent, for all `L` and `K`.

**This is the case of groups without topology**, or of discrete groups. In the pages the groups are
topological. A trivialisation on `K` is for us a homomorphism `s : K → G` above `K → W/L` such that
`e s(k) e⁻¹ = s(w k w⁻¹)` if `e ∈ G` and `w ∈ W` have the same image in `W/L`. Page 16 asks for `s`
that it centralise `N`, which is the case `w = 1`, and, in an addition between the lines, that it be
invariant by the group `G̃` of page 16, the fibre product of `G` and `H̃` over `H`, which is our
condition. The top of page 17 has the same addition for `φ`. In the case of page 19, where `K` is
connected and `N` is discrete, the condition always holds: this is `conj_lift_of_connected`, for
topological groups. The pages 2, 3 and 16 to 23 are read on the facsimile.

## Main results

* `TrivExt L K N`: the category of the extensions of `W/L` by `N` with a lift of `K`;
* `swapEquivalence`: `TrivExt L K N ≌ TrivExt K L N` (pages 16, 17 and 19);
* `exists_central_lift`: pages 17 and 19, if `L ≤ K`, a lift of `L` to an extension of `W/K` is a
  homomorphism `φ : L → Z(N)` compatible with the operations of `𝔊`;
* `exists_quotient_hom`: page 20, `G / s(K) ≃ G̃₀ / φ(L)`; for the topological groups of the page
  the left side is `π₀(G)`;
* `baseChangeIso`: pages 22 and 23, the equivalence commutes with the inverse images along
  `W' → W`;
* `conj_lift_of_connected`, `lift_unique_of_connected`: pages 16 and 19, the topological part.
-/

@[expose] public section

namespace Grothendieck.Folder132

open CategoryTheory

universe u

section Algebra

variable {W : Type u} [Group W] (L K : Subgroup W) [L.Normal] (N : Type u) [Group N]

/-- P. 16: an extension `1 → N → G → W/L → 1` with a strict trivialisation on `K`: a homomorphism
`s : K → G` above `K → W/L`, compatible with the conjugations (see the header). -/
@[montpellier "132, 16"]
structure TrivExt where
  /-- The group `G`. -/
  G : Type u
  [group : Group G]
  /-- The homomorphism `N → G`. -/
  i : N →* G
  /-- The homomorphism `G → W/L`. -/
  p : G →* W ⧸ L
  /-- The lift of `K`. -/
  s : K →* G
  inj : Function.Injective i
  surj : Function.Surjective p
  exact : p.ker = i.range
  p_s : ∀ k : K, p (s k) = (k : W)
  conj : ∀ (e : G) (w : W) (k k' : K), p e = w → k'.val = w * k * w⁻¹ → e * s k * e⁻¹ = s k'

namespace TrivExt

attribute [instance] TrivExt.group

variable {L K N}

theorem p_i (E : TrivExt L K N) (n : N) : E.p (E.i n) = 1 := by
  have h : E.i n ∈ E.p.ker := E.exact ▸ ⟨n, rfl⟩
  exact h

/-- P. 16: the trivialisation centralises `N`. -/
@[montpellier "132, 16"]
theorem commute_i_s (E : TrivExt L K N) (n : N) (k : K) : Commute (E.i n) (E.s k) :=
  mul_inv_eq_iff_eq_mul.1 (E.conj _ 1 k k (E.p_i n) (by rw [one_mul, inv_one, mul_one]))

/-- The morphisms of extensions: the homomorphisms that are compatible with the structures. -/
@[ext]
structure Hom (E F : TrivExt L K N) where
  /-- The homomorphism of groups. -/
  f : E.G →* F.G
  i : ∀ n, f (E.i n) = F.i n
  p : ∀ e, F.p (f e) = E.p e
  s : ∀ k, f (E.s k) = F.s k

instance : Category (TrivExt L K N) where
  Hom := Hom
  id E := ⟨MonoidHom.id _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.f.comp f.f, fun n => (congrArg g.f (f.i n)).trans (g.i n),
    fun e => (g.p _).trans (f.p e), fun k => (congrArg g.f (f.s k)).trans (g.s k)⟩

theorem hom_ext {E F : TrivExt L K N} {a b : E ⟶ F} (h : ∀ e, a.f e = b.f e) : a = b :=
  Hom.ext (MonoidHom.ext h)

/-- A morphism of extensions is bijective. -/
theorem Hom.bijective {E F : TrivExt L K N} (a : Hom E F) : Function.Bijective a.f := by
  constructor
  · refine (injective_iff_map_eq_one _).2 fun e he => ?_
    have h : e ∈ E.p.ker := by rw [MonoidHom.mem_ker, ← a.p, he, map_one]
    rw [E.exact] at h
    obtain ⟨n, rfl⟩ := h
    rw [a.i] at he
    rw [F.inj (he.trans (map_one F.i).symm), map_one]
  · intro x
    obtain ⟨e, he⟩ := E.surj (F.p x)
    have h : (a.f e)⁻¹ * x ∈ F.p.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, a.p, he, inv_mul_cancel]
    rw [F.exact] at h
    obtain ⟨n, hn⟩ := h
    exact ⟨e * E.i n, by rw [map_mul, a.i, hn, mul_inv_cancel_left]⟩

/-- Every morphism of extensions is an isomorphism. -/
noncomputable def isoOfHom {E F : TrivExt L K N} (a : Hom E F) : E ≅ F where
  hom := a
  inv :=
    { f := (MulEquiv.ofBijective a.f a.bijective).symm.toMonoidHom
      i := fun n => (MulEquiv.symm_apply_eq (MulEquiv.ofBijective a.f a.bijective)).2 (a.i n).symm
      p := fun x => (a.p _).symm.trans
        (congrArg F.p ((MulEquiv.ofBijective a.f a.bijective).apply_symm_apply x))
      s := fun k =>
        (MulEquiv.symm_apply_eq (MulEquiv.ofBijective a.f a.bijective)).2 (a.s k).symm }
  hom_inv_id := hom_ext (MulEquiv.ofBijective a.f a.bijective).symm_apply_apply
  inv_hom_id := hom_ext (MulEquiv.ofBijective a.f a.bijective).apply_symm_apply

/-! ### The inverse image on `W` and its quotient -/

instance normal_range_s [K.Normal] (E : TrivExt L K N) : E.s.range.Normal where
  conj_mem := by
    rintro _ ⟨k, rfl⟩ e
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (E.p e)
    exact ⟨⟨_, (inferInstance : K.Normal).conj_mem _ k.property w⟩,
      (E.conj e w k _ hw.symm rfl).symm⟩

/-- P. 16: the inverse image `G̃` of the extension `G` by `W → W/L`. -/
@[montpellier "132, 16"]
def pull (E : TrivExt L K N) : Subgroup (E.G × W) :=
  (E.p.comp (MonoidHom.fst _ _)).eqLocus ((QuotientGroup.mk' L).comp (MonoidHom.snd _ _))

theorem mem_pull (E : TrivExt L K N) {a : E.G × W} : a ∈ E.pull ↔ E.p a.1 = (a.2 : W ⧸ L) := Iff.rfl

/-- The trivialisation of `G̃` on `K`. -/
def graph (E : TrivExt L K N) : K →* E.pull :=
  (E.s.prod K.subtype).codRestrict E.pull fun k => E.p_s k

variable [K.Normal]

instance (E : TrivExt L K N) : E.graph.range.Normal where
  conj_mem := by
    rintro _ ⟨k, rfl⟩ ⟨⟨e, w⟩, h⟩
    have hk : w * k * w⁻¹ ∈ K := (inferInstance : K.Normal).conj_mem _ k.property w
    exact ⟨⟨_, hk⟩, Subtype.ext (Prod.ext (E.conj e w k ⟨_, hk⟩ h rfl).symm rfl)⟩

/-- P. 16: the group `G̃₀`, the quotient of `G̃` by the trivialisation on `K`. -/
@[montpellier "132, 16"]
abbrev Quot (E : TrivExt L K N) : Type u := E.pull ⧸ E.graph.range

/-- The class in `G̃₀` of a pair `(e, w)`. -/
def cls (E : TrivExt L K N) (e : E.G) (w : W) (h : E.p e = (w : W ⧸ L)) : E.Quot :=
  ((⟨(e, w), h⟩ : E.pull) : E.Quot)

theorem cls_mul (E : TrivExt L K N) {e e' : E.G} {w w' : W} (h : E.p e = (w : W ⧸ L))
    (h' : E.p e' = (w' : W ⧸ L)) : E.cls e w h * E.cls e' w' h' =
      E.cls (e * e') (w * w') (by rw [map_mul, h, h']; rfl) := rfl

omit [K.Normal] in
theorem cls_eq_iff (E : TrivExt L K N) {e e' : E.G} {w w' : W} (h : E.p e = (w : W ⧸ L))
    (h' : E.p e' = (w' : W ⧸ L)) :
    E.cls e w h = E.cls e' w' h' ↔ ∃ k : K, e' = e * E.s k ∧ w' = w * k := by
  refine QuotientGroup.eq.trans ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    have h1 := congrArg Subtype.val hk
    exact ⟨k, eq_mul_of_inv_mul_eq (congrArg Prod.fst h1).symm,
      eq_mul_of_inv_mul_eq (congrArg Prod.snd h1).symm⟩
  · rintro ⟨k, rfl, rfl⟩
    exact ⟨k, Subtype.ext (Prod.ext (inv_mul_cancel_left _ _).symm (inv_mul_cancel_left _ _).symm)⟩

omit [K.Normal] in
theorem cls_congr (E : TrivExt L K N) {e e' : E.G} {w w' : W} (h : E.p e = (w : W ⧸ L))
    (he : e = e') (hw : w = w') : E.cls e w h = E.cls e' w' (he ▸ hw ▸ h) := by
  subst he hw
  rfl

omit [K.Normal] in
theorem cls_surjective (E : TrivExt L K N) (x : E.Quot) : ∃ e w h, x = E.cls e w h := by
  obtain ⟨⟨⟨e, w⟩, h⟩, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨e, w, h, rfl⟩

theorem mk_eq_one {M : Subgroup W} [M.Normal] {w : W} (h : w ∈ M) : (w : W ⧸ M) = 1 :=
  (QuotientGroup.eq_one_iff w).2 h

/-- Pp. 16 and 17: the extension `G̃₀` of `𝔊 = W/K` by `N`, with its lift `φ` of `L`. -/
@[montpellier "132, 16-17"]
def swap (E : TrivExt L K N) : TrivExt K L N where
  G := E.Quot
  i := (QuotientGroup.mk' _).comp ((E.i.prod 1).codRestrict E.pull fun n => E.p_i n)
  p := QuotientGroup.lift _ ((QuotientGroup.mk' K).comp ((MonoidHom.snd _ _).comp E.pull.subtype))
    (by
      rintro _ ⟨k, rfl⟩
      exact mk_eq_one k.property)
  s := (QuotientGroup.mk' _).comp (((1 : L →* E.G).prod L.subtype).codRestrict E.pull fun l =>
    (map_one E.p).trans (mk_eq_one l.property).symm)
  inj n n' h := by
    obtain ⟨k, h1, h2⟩ := (E.cls_eq_iff (E.p_i n) (E.p_i n')).1 h
    have hk : k = 1 := Subtype.ext (by simpa using h2.symm)
    rw [hk, map_one, mul_one] at h1
    exact (E.inj h1).symm
  surj x := by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨e, he⟩ := E.surj w
    exact ⟨E.cls e w he, rfl⟩
  exact := by
    ext x
    obtain ⟨e, w, h, rfl⟩ := E.cls_surjective x
    constructor
    · intro hx
      have hw : w ∈ K := (QuotientGroup.eq_one_iff w).1 hx
      have h1 : e * (E.s ⟨w, hw⟩)⁻¹ ∈ E.p.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, h, E.p_s, mul_inv_cancel]
      rw [E.exact] at h1
      obtain ⟨n, hn⟩ := h1
      exact ⟨n, (E.cls_eq_iff (E.p_i n) h).2
        ⟨⟨w, hw⟩, by rw [hn, inv_mul_cancel_right], (one_mul w).symm⟩⟩
    · rintro ⟨n, hn⟩
      rw [← hn]
      rfl
  p_s _ := rfl
  conj x v l l' := by
    obtain ⟨e, w, h, rfl⟩ := E.cls_surjective x
    intro hx hl
    obtain ⟨k, hk⟩ : ∃ k : K, v = w * k :=
      ⟨⟨w⁻¹ * v, QuotientGroup.eq.1 hx⟩, (mul_inv_cancel_left _ _).symm⟩
    have hl1 : (l : W) ∈ L := l.property
    have hm : ∀ m : L, E.p 1 = ((m : W) : W ⧸ L) := fun m =>
      (map_one E.p).trans (mk_eq_one m.property).symm
    refine mul_inv_eq_iff_eq_mul.2 ?_
    change E.cls e w h * E.cls 1 l (hm l) = E.cls 1 l' (hm l') * E.cls e w h
    rw [cls_mul, cls_mul, cls_eq_iff]
    have hc : (l : W)⁻¹ * k * l * (k : W)⁻¹ ∈ K := by
      refine K.mul_mem ?_ (K.inv_mem k.property)
      simpa using (inferInstance : K.Normal).conj_mem _ k.property (l : W)⁻¹
    refine ⟨⟨_, hc⟩, ?_, ?_⟩
    · have h1 : E.s ⟨_, hc⟩ = 1 := by
        have hc' : (l : W)⁻¹ * k * l ∈ K := by
          simpa using (inferInstance : K.Normal).conj_mem _ k.property (l : W)⁻¹
        have h2 := E.conj 1 (l : W)⁻¹ k ⟨_, hc'⟩
          ((map_one _).trans (mk_eq_one (L.inv_mem l.property)).symm) (by simp)
        have h3 : (⟨_, hc⟩ : K) = ⟨_, hc'⟩ * k⁻¹ := rfl
        rw [h3, map_mul, ← h2, map_inv]
        group
      rw [h1, one_mul, mul_one, mul_one]
    · rw [hl, hk]
      group

/-- The class of a pair `(e, w)`, as an element of the group of `swap`. -/
def cl (E : TrivExt L K N) (e : E.G) (w : W) (h : E.p e = (w : W ⧸ L)) : E.swap.G := E.cls e w h

theorem cl_mul (E : TrivExt L K N) {e e' : E.G} {w w' : W} (h : E.p e = (w : W ⧸ L))
    (h' : E.p e' = (w' : W ⧸ L)) : E.cl e w h * E.cl e' w' h' =
      E.cl (e * e') (w * w') (by rw [map_mul, h, h']; rfl) := rfl

theorem cl_eq_iff (E : TrivExt L K N) {e e' : E.G} {w w' : W} (h : E.p e = (w : W ⧸ L))
    (h' : E.p e' = (w' : W ⧸ L)) :
    E.cl e w h = E.cl e' w' h' ↔ ∃ k : K, e' = e * E.s k ∧ w' = w * k := E.cls_eq_iff h h'

theorem cl_congr (E : TrivExt L K N) {e e' : E.G} {w w' : W} (h : E.p e = (w : W ⧸ L))
    (he : e = e') (hw : w = w') : E.cl e w h = E.cl e' w' (he ▸ hw ▸ h) := E.cls_congr h he hw

theorem cl_surjective (E : TrivExt L K N) (x : E.swap.G) : ∃ e w h, x = E.cl e w h :=
  E.cls_surjective x

theorem swap_i (E : TrivExt L K N) (n : N) : E.swap.i n = E.cl (E.i n) 1 (E.p_i n) := rfl

theorem swap_p (E : TrivExt L K N) {e : E.G} {w : W} (h : E.p e = (w : W ⧸ L)) :
    E.swap.p (E.cl e w h) = (w : W ⧸ K) := rfl

theorem swap_s (E : TrivExt L K N) (l : L) :
    E.swap.s l = E.cl 1 l ((map_one E.p).trans (mk_eq_one l.property).symm) := rfl

/-- The construction `swap` for the morphisms. -/
def swapMap {E F : TrivExt L K N} (a : Hom E F) : Hom E.swap F.swap where
  f := QuotientGroup.map _ _ (((a.f.comp (MonoidHom.fst _ _)).prod (MonoidHom.snd _ _)).comp
      E.pull.subtype |>.codRestrict F.pull fun x => (a.p _).trans x.property) (by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, Subtype.ext (Prod.ext (a.s k).symm rfl)⟩)
  i n := F.cl_congr _ (a.i n) rfl
  p x := by
    obtain ⟨e, w, h, rfl⟩ := E.cl_surjective x
    rfl
  s l := F.cl_congr _ (map_one a.f) rfl

theorem swapMap_cl {E F : TrivExt L K N} (a : Hom E F) {e : E.G} {w : W}
    (h : E.p e = (w : W ⧸ L)) :
    (swapMap a).f (E.cl e w h) = F.cl (a.f e) w ((a.p e).trans h) := rfl

variable (L K N) in
/-- Pp. 16 and 17: the functor `(G, s) ↦ (G̃₀, φ)`. -/
@[montpellier "132, 16-17"]
def swapFunctor : TrivExt L K N ⥤ TrivExt K L N where
  obj := swap
  map := swapMap
  map_id E := hom_ext fun x => by
    obtain ⟨e, w, h, rfl⟩ := E.cl_surjective x
    rfl
  map_comp a b := hom_ext fun x => by
    obtain ⟨e, w, h, rfl⟩ := cl_surjective _ x
    rfl

/-- The class of `((e, w), w)` depends only on `e`. -/
theorem cl_cl (E : TrivExt L K N) {e : E.G} {w w' : W} (h : E.p e = (w : W ⧸ L))
    (h' : E.p e = (w' : W ⧸ L)) :
    E.swap.cl (E.cl e w h) w rfl = E.swap.cl (E.cl e w' h') w' rfl :=
  (E.swap.cl_eq_iff _ _).2 ⟨⟨w⁻¹ * w', QuotientGroup.eq.1 (h.symm.trans h')⟩, by
    rw [swap_s, cl_mul]
    exact E.cl_congr _ (mul_one e).symm (mul_inv_cancel_left _ _).symm,
    (mul_inv_cancel_left _ _).symm⟩

/-- The morphism `e ↦ ((e, w), w)` from `G` to the group that is built from `(G̃₀, φ)`. -/
noncomputable def unitHom (E : TrivExt L K N) : Hom E E.swap.swap where
  f := MonoidHom.mk' (fun e => E.swap.cl (E.cl e (E.p e).out (QuotientGroup.out_eq' _).symm)
      (E.p e).out rfl) fun e e' => by
    have h : E.p (e * e') = (((E.p e).out * (E.p e').out : W) : W ⧸ L) := by
      rw [map_mul, QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    exact E.cl_cl _ h
  i n := E.cl_cl _ (E.p_i n)
  p e := QuotientGroup.out_eq' _
  s k := (E.cl_cl _ (E.p_s k)).trans ((E.swap.cl_eq_iff _ _).2 ⟨1, by
    rw [map_one, mul_one, eq_comm]
    exact ((E.cl_eq_iff (map_one _) (E.p_s k)).2 ⟨k, (one_mul _).symm, (one_mul _).symm⟩).symm, by
    simp⟩)

theorem unitHom_apply (E : TrivExt L K N) {e : E.G} {w : W} (h : E.p e = (w : W ⧸ L)) :
    E.unitHom.f e = E.swap.cl (E.cl e w h) w rfl := E.cl_cl _ h

variable (L K N) in
/-- The composite of the two constructions is isomorphic to the identity. -/
noncomputable def unitIso' : 𝟭 (TrivExt L K N) ≅ swapFunctor L K N ⋙ swapFunctor K L N :=
  NatIso.ofComponents (fun E => isoOfHom E.unitHom) fun {E F} a => hom_ext fun e => by
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (E.p e)
    change F.unitHom.f (a.f e) = (swapMap (swapMap a)).f (E.unitHom.f e)
    rw [unitHom_apply F ((a.p e).trans hw.symm), unitHom_apply E hw.symm]
    rfl

variable (L K N) in
/-- Pp. 16, 17 and 19: the category of the extensions of `H = W/L` by `N` with a trivialisation on
`K` is equivalent to the category of the pairs `(G̃₀, φ)`, where `G̃₀` is an extension of `𝔊 = W/K`
by `N` and `φ` a lift of `L`. Groups without topology; see the header for the trivialisations. -/
@[montpellier "132, 16-17, 19"]
noncomputable def swapEquivalence : TrivExt L K N ≌ TrivExt K L N :=
  CategoryTheory.Equivalence.mk (swapFunctor L K N) (swapFunctor K L N) (unitIso' L K N)
    (unitIso' K L N).symm

/-- P. 20: the quotient of `G` by the image of `K` is the quotient of `G̃₀` by the image of `L`. On
the page the first is `π₀(G)`, and the statement is that `π₀(G)` is the cokernel of `π → G̃₀`. The
theorem gives a surjective homomorphism `G → G̃₀/φ(L)` with kernel `s(K)`. -/
@[montpellier "132, 20"]
theorem exists_quotient_hom (E : TrivExt L K N) :
    ∃ q : E.G →* E.swap.G ⧸ E.swap.s.range, Function.Surjective q ∧ q.ker = E.s.range ∧
      ∀ e w h, q e = QuotientGroup.mk' _ (E.cl e w h) := by
  have ind {e : E.G} {w w' : W} (h : E.p e = (w : W ⧸ L)) (h' : E.p e = (w' : W ⧸ L)) :
      QuotientGroup.mk' E.swap.s.range (E.cl e w h) = QuotientGroup.mk' _ (E.cl e w' h') := by
    refine QuotientGroup.eq.2 ⟨⟨w⁻¹ * w', QuotientGroup.eq.1 (h.symm.trans h')⟩, ?_⟩
    refine eq_inv_mul_of_mul_eq ((E.cl_mul h _).trans ?_)
    exact E.cl_congr _ (mul_one e) (mul_inv_cancel_left _ _)
  let q : E.G →* E.swap.G ⧸ E.swap.s.range :=
    MonoidHom.mk' (fun e => QuotientGroup.mk' _
      (E.cl e (E.p e).out (QuotientGroup.out_eq' _).symm)) fun e e' => by
        have h : E.p (e * e') = (((E.p e).out * (E.p e').out : W) : W ⧸ L) := by
          rw [map_mul, QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
        exact ind _ h
  have hq (e : E.G) (w : W) (h : E.p e = (w : W ⧸ L)) : q e = QuotientGroup.mk' _ (E.cl e w h) :=
    ind _ h
  refine ⟨q, fun x => ?_, ?_, hq⟩
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨e, w, h, rfl⟩ := E.cl_surjective y
    exact ⟨e, hq e w h⟩
  · ext e
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (E.p e)
    rw [MonoidHom.mem_ker, hq e w hw.symm, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    constructor
    · rintro ⟨l, hl⟩
      obtain ⟨k, h1, -⟩ := (E.cl_eq_iff _ hw.symm).1 hl
      exact ⟨k, (h1.trans (one_mul _)).symm⟩
    · rintro ⟨k, rfl⟩
      have h1 : (k : W)⁻¹ * w ∈ L := QuotientGroup.eq.1 ((E.p_s k).symm.trans hw.symm)
      have h2 : w * (k : W)⁻¹ ∈ L := by
        simpa [mul_assoc] using (inferInstance : L.Normal).conj_mem _ h1 (k : W)
      exact ⟨⟨_, h2⟩, (E.cl_eq_iff _ hw.symm).2
        ⟨k, (one_mul _).symm, (inv_mul_cancel_right _ _).symm⟩⟩

/-! ### Inverse images -/

variable {W' : Type u} [Group W'] (u : W' →* W) {L' K' : Subgroup W'} [L'.Normal]

omit [K.Normal] in
/-- The fibre product of `G` and `W'/L'` above `W/L`. -/
def baseGroup (hL : L' ≤ L.comap u) (E : TrivExt L K N) : Subgroup (E.G × (W' ⧸ L')) :=
  (E.p.comp (MonoidHom.fst E.G (W' ⧸ L'))).eqLocus
    ((QuotientGroup.map L' L u hL).comp (MonoidHom.snd E.G (W' ⧸ L')))

omit [K.Normal] in
/-- Pp. 22 and 23: the inverse image of an extension of `W/L`, with its lift of `K`, by the
homomorphism `W'/L' → W/L` that a homomorphism `u : W' → W` with `u(L') ⊆ L` and `u(K') ⊆ K`
induces. On the page `K'` is the inverse image of `K`, and `u` is an isomorphism `L' ≃ L`. -/
@[montpellier "132, 22"]
def baseChange (hL : L' ≤ L.comap u) (hK : K' ≤ K.comap u) (E : TrivExt L K N) :
    TrivExt L' K' N where
  G := E.baseGroup u hL
  i := (E.i.prod 1).codRestrict (E.baseGroup u hL) fun n =>
    (E.p_i n).trans (map_one (QuotientGroup.map L' L u hL)).symm
  p := (MonoidHom.snd _ _).comp (E.baseGroup u hL).subtype
  s := ((E.s.comp ((u.comp K'.subtype).codRestrict K fun k => hK k.property)).prod
    ((QuotientGroup.mk' L').comp K'.subtype)).codRestrict (E.baseGroup u hL) fun k =>
      E.p_s ⟨u k, hK k.property⟩
  inj n n' h := E.inj (congrArg (fun a => a.val.1) h)
  surj x := by
    obtain ⟨e, he⟩ := E.surj (QuotientGroup.map L' L u hL x)
    exact ⟨⟨(e, x), he⟩, rfl⟩
  exact := by
    refine Subgroup.ext fun a => ?_
    obtain ⟨⟨e, x⟩, h⟩ := a
    constructor
    · intro hx
      have hx : x = 1 := hx
      subst hx
      have h1 : e ∈ E.p.ker := h.trans (map_one (QuotientGroup.map L' L u hL))
      rw [E.exact] at h1
      obtain ⟨n, rfl⟩ := h1
      exact ⟨n, rfl⟩
    · rintro ⟨n, hn⟩
      rw [← hn]
      rfl
  p_s _ := rfl
  conj := by
    rintro ⟨⟨e, x⟩, h⟩ w k k' hx hk
    have hx : x = (w : W' ⧸ L') := hx
    subst hx
    refine Subtype.ext (Prod.ext (E.conj e (u w) _ _ h ?_) ?_)
    · change u k' = u w * u k * (u w)⁻¹
      rw [hk, map_mul, map_mul, map_inv]
    · change ((w * k * w⁻¹ : W') : W' ⧸ L') = (k' : W')
      rw [hk]

omit [K.Normal] in
/-- The projection of the inverse image to `G`. -/
def toFst (hL : L' ≤ L.comap u) (hK : K' ≤ K.comap u) (E : TrivExt L K N) :
    (E.baseChange u hL hK).G →* E.G :=
  (MonoidHom.fst _ _).comp (E.baseGroup u hL).subtype

omit [K.Normal] in
theorem p_toFst (hL : L' ≤ L.comap u) (hK : K' ≤ K.comap u) (E : TrivExt L K N)
    (a : (E.baseChange u hL hK).G) : E.p (E.toFst u hL hK a) =
      QuotientGroup.map L' L u hL ((E.baseChange u hL hK).p a) := a.property

omit [K.Normal] in
/-- The map `((e, x), w) ↦ (e, u(w))` between the inverse images on `W'` and `W`. -/
def pullMap (hL : L' ≤ L.comap u) (hK : K' ≤ K.comap u) (E : TrivExt L K N) :
    (E.baseChange u hL hK).pull →* E.pull where
  toFun a := ⟨(E.toFst u hL hK a.val.1, u a.val.2),
    (E.p_toFst u hL hK a.val.1).trans (congrArg (QuotientGroup.map L' L u hL) a.property)⟩
  map_one' := Subtype.ext (Prod.ext rfl (map_one u))
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (map_mul u _ _))

/-- The map of `swapBaseChange`, before the passage to the quotient. -/
def preSwapBaseChange (hL : L' ≤ L.comap u) (hK : K' ≤ K.comap u) (E : TrivExt L K N)
    [K'.Normal] : (E.baseChange u hL hK).pull →* (E.swap.baseChange u hK hL).G :=
  (((QuotientGroup.mk' E.graph.range).comp (E.pullMap u hL hK)).prod ((QuotientGroup.mk' K').comp
    ((MonoidHom.snd _ _).comp (Subgroup.subtype _)))).codRestrict (E.swap.baseGroup u hK)
      fun _ => rfl

/-- P. 23: the extension `G̃₀'` that corresponds to the inverse image of `G` is the inverse image of
`G̃₀`, and its lift `φ'` is induced by `φ`. -/
@[montpellier "132, 23"]
def swapBaseChange [K'.Normal] (hL : L' ≤ L.comap u) (hK : K' ≤ K.comap u) (E : TrivExt L K N) :
    Hom (E.baseChange u hL hK).swap (E.swap.baseChange u hK hL) where
  f := QuotientGroup.lift _ (E.preSwapBaseChange u hL hK) (by
    rintro _ ⟨k, rfl⟩
    refine Subtype.ext (Prod.ext ?_ (mk_eq_one k.property : ((k : W') : W' ⧸ K') = 1))
    exact ((E.cl_eq_iff (map_one _) (E.p_s ⟨u k, hK k.property⟩)).2
      ⟨⟨u k, hK k.property⟩, (one_mul _).symm, (one_mul _).symm⟩).symm)
  i n := Subtype.ext (Prod.ext (E.cl_congr _ rfl (map_one u)) rfl)
  p x := by
    obtain ⟨e, w, h, rfl⟩ := cl_surjective _ x
    rfl
  s _ := rfl

/-- Pp. 22 and 23: the equivalence is compatible with the inverse images. -/
@[montpellier "132, 23"]
noncomputable def baseChangeIso [K'.Normal] (hL : L' ≤ L.comap u) (hK : K' ≤ K.comap u)
    (E : TrivExt L K N) : (E.baseChange u hL hK).swap ≅ E.swap.baseChange u hK hL :=
  isoOfHom (E.swapBaseChange u hL hK)

end TrivExt

/-! ### The lifts with values in the centre -/

omit [L.Normal] in
/-- Pp. 17 and 19: let `G₀` be an extension of `𝔊 = W/K` by `N` and `L ≤ K`. The lifts of `L → 𝔊`,
which is trivial, to `G₀`, as in `TrivExt`, are the homomorphisms `φ : L → Z(N)` that are compatible
with the operations of `W` on `L` and of `G₀` on `N`. -/
@[montpellier "132, 17, 19"]
theorem exists_central_lift [K.Normal] {G₀ : Type*} [Group G₀] (hLK : L ≤ K) {i : N →* G₀}
    {p : G₀ →* W ⧸ K} (hi : Function.Injective i) (he : p.ker = i.range) (t : L →* G₀) :
    ((∀ l : L, p (t l) = ((l : W) : W ⧸ K)) ∧
      ∀ (e : G₀) (w : W) (l l' : L), p e = w → l'.val = w * l * w⁻¹ → e * t l * e⁻¹ = t l') ↔
      ∃ φ : L →* Subgroup.center N, (∀ l, t l = i (φ l)) ∧
        ∀ (e : G₀) (w : W) (l l' : L), p e = w → l'.val = w * l * w⁻¹ →
          e * i (φ l) * e⁻¹ = i (φ l') := by
  constructor
  · rintro ⟨h1, h2⟩
    have hr (l : L) : t l ∈ i.range := by
      rw [← he, MonoidHom.mem_ker, h1]
      exact (QuotientGroup.eq_one_iff _).2 (hLK l.property)
    let ψ : L →* N := (MonoidHom.ofInjective hi).symm.toMonoidHom.comp (t.codRestrict i.range hr)
    have hψ (l : L) : i (ψ l) = t l :=
      congrArg Subtype.val ((MonoidHom.ofInjective hi).apply_symm_apply ⟨t l, hr l⟩)
    have hz (l : L) : ψ l ∈ Subgroup.center N := by
      refine Subgroup.mem_center_iff.2 fun n => hi ?_
      have hn : i n ∈ p.ker := he ▸ ⟨n, rfl⟩
      rw [map_mul, map_mul, hψ]
      exact mul_inv_eq_iff_eq_mul.1 (h2 (i n) 1 l l hn (by simp))
    refine ⟨ψ.codRestrict _ hz, fun l => (hψ l).symm, fun e w l l' h h' => ?_⟩
    change e * i (ψ l) * e⁻¹ = i (ψ l')
    rw [hψ, hψ]
    exact h2 e w l l' h h'
  · rintro ⟨φ, h1, h2⟩
    refine ⟨fun l => ?_, fun e w l l' h h' => ?_⟩
    · have h3 : t l ∈ p.ker := he ▸ ⟨_, (h1 l).symm⟩
      exact h3.trans ((QuotientGroup.eq_one_iff _).2 (hLK l.property)).symm
    · rw [h1, h1]
      exact h2 e w l l' h h'

end Algebra

section Topology

variable {G Q W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Q] [Group W]
  [TopologicalSpace W] [IsTopologicalGroup W] {K : Subgroup W} [PreconnectedSpace K]

omit [IsTopologicalGroup G] in
theorem eq_of_mem_discrete {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {D : Subgroup G}
    [DiscreteTopology D] {a : X → G} (ha : Continuous a) (h : ∀ x, a x ∈ D) (x y : X) :
    a x = a y :=
  congrArg Subtype.val ((ha.subtype_mk h : Continuous fun x => (⟨a x, h x⟩ :
    D)).isConst_of_preconnectedSpace x y)

/-- Pp. 16 and 19: let `p : G → Q` have a discrete kernel and let `K`, a normal subgroup of `W`, be
connected. Then every continuous homomorphism `s : K → G` above `q : W → Q` is compatible with the
conjugations, as in `TrivExt`. -/
@[montpellier "132, 16, 19"]
theorem conj_lift_of_connected [K.Normal] (p : G →* Q) [DiscreteTopology p.ker] (q : W →* Q)
    {s : K →* G} (hs : Continuous s) (h : ∀ k : K, p (s k) = q k) {e : G} {w : W}
    (hw : p e = q w) (k k' : K) (hk : k'.val = w * k * w⁻¹) : e * s k * e⁻¹ = s k' := by
  let c (k : K) : K := ⟨w * k * w⁻¹, (inferInstance : K.Normal).conj_mem _ k.property w⟩
  have hc : Continuous c :=
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
  have h1 := eq_of_mem_discrete (D := p.ker) (a := fun k => e * s k * e⁻¹ * (s (c k))⁻¹)
    (((continuous_const.mul hs).mul continuous_const).mul (hs.comp hc).inv) (fun k => by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, h, h, hw]
      change q w * q k * (q w)⁻¹ * (q (w * k * w⁻¹))⁻¹ = 1
      rw [map_mul, map_mul, map_inv, mul_inv_cancel]) k 1
  have h2 : c 1 = 1 := Subtype.ext (by
    change w * 1 * w⁻¹ = 1
    rw [mul_one, mul_inv_cancel])
  have h3 : e * s k * e⁻¹ * (s (c k))⁻¹ = 1 := by
    rw [h1, h2, map_one, mul_one, mul_inv_cancel, one_mul, inv_one]
  rw [mul_inv_eq_one.1 h3]
  exact congrArg s (Subtype.ext hk.symm)

omit [IsTopologicalGroup W] in
/-- P. 16: if `K` is connected and `N` is discrete, the trivialisation on `K` is unique. The page
has its existence too, for `K` connected and simply connected, which is not treated. -/
@[montpellier "132, 16"]
theorem lift_unique_of_connected (p : G →* Q) [DiscreteTopology p.ker] {s s' : K →* G}
    (hs : Continuous s) (hs' : Continuous s') (h : ∀ k, p (s k) = p (s' k)) : s = s' := by
  ext k
  have h1 := eq_of_mem_discrete (D := p.ker) (a := fun k => s k * (s' k)⁻¹) (hs.mul hs'.inv)
    (fun k => by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]) k 1
  rw [map_one, map_one, inv_one, mul_one] at h1
  exact mul_inv_eq_one.1 h1

end Topology

end Grothendieck.Folder132
