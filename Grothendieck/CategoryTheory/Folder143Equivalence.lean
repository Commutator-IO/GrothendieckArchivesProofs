/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder143Extensions
import Grothendieck.Attr

/-!
# Folder 143, pages 16 to 18: the composite `α ∘ β`

Pages 16 to 18 announce that `α` and `β` are quasi-inverse equivalences between the data
`(𝓔, G, π, Z)`, an extension of `G` by `π` with an `𝓔`-set `Z ≠ ∅` on which `π` acts freely, and the
data `(Π, Π̃, p, G, u)`, a connected groupoid `Π` with a universal covering `p : Π̃ → Π` and an
action `u` of `G`. `Folder143Extensions` constructs `α` and proves that `β ∘ α` is the identity up
to isomorphism. This file constructs `β(Π, Π̃, p, G, u)` and proves the same for `α ∘ β`.

In a universal covering there is one and only one arrow between two objects. So we take `Π̃` in the
form `Cover Z`, the groupoid with set of objects `Z` and one arrow between two objects.

The page defines `β` and does not write the proof that `𝓔 → G` is surjective, which is the lifting
of the automorphisms of `Π` to `Π̃` (`exists_lift`). The proofs are ours. The equivalence is proved
here on the objects of the two categories; their morphisms are in `Folder143Categories`.

## Main results

* `exists_lift`: the lifting of `u(g)` to `Π̃`, with a given value at one object;
* `couples`, `fst_surjective`, `isFree_couples`: page 18, the extension `β(Π, Π̃, p, G, u)`;
* `alpha_beta`: `α(β(Π, Π̃, p, G, u))` is isomorphic to `(Π, Π̃, p, G, u)`, by one and only one
  isomorphism that is the identity on `Π̃`.
-/

@[expose] public section

open CategoryTheory

namespace Grothendieck.Folder143

section Cancel

variable {P : Type*} [Groupoid P]

theorem comp_heq {x x' y y' z z' : P} (hx : x = x') (hy : y = y') (hz : z = z') {f : x ⟶ y}
    {f' : x' ⟶ y'} {g : y ⟶ z} {g' : y' ⟶ z'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hx hy hz
  rw [eq_of_heq hf, eq_of_heq hg]

theorem heq_of_comp_heq {x x' y y' z z' : P} (hx : x = x') (hy : y = y') (hz : z = z') {f : x ⟶ y}
    {f' : x' ⟶ y'} {g : y ⟶ z} {g' : y' ⟶ z'} (hf : HEq f f') (h : HEq (f ≫ g) (f' ≫ g')) :
    HEq g g' := by
  subst hx hy hz
  obtain rfl := eq_of_heq hf
  exact heq_of_eq ((cancel_epi f).1 (eq_of_heq h))

theorem map_heq {Q : Type*} [Groupoid Q] (F : P ⥤ Q) {x x' y y' : P} (hx : x = x') (hy : y = y')
    {f : x ⟶ y} {f' : x' ⟶ y'} (h : HEq f f') : HEq (F.map f) (F.map f') := by
  subst hx hy
  rw [eq_of_heq h]

end Cancel

variable {P : Type*} [Groupoid P] {Z : Type*}

/-- The image in `Π` of the arrow of `Π̃` from `z` to `z'`. -/
def edge (p : Cover Z ⥤ P) (z z' : Z) : p.obj ⟨z⟩ ⟶ p.obj ⟨z'⟩ :=
  p.map (show (⟨z⟩ : Cover Z) ⟶ ⟨z'⟩ from ⟨⟩)

theorem edge_comp (p : Cover Z ⥤ P) (x y z : Z) : edge p x y ≫ edge p y z = edge p x z :=
  (p.map_comp _ _).symm

theorem edge_self (p : Cover Z ⥤ P) (z : Z) : edge p z z = 𝟙 _ := p.map_id _

/-- A map of `Z` as a functor from `Π̃` to `Π̃`. -/
def mapFunctor (s : Z → Z) : Cover Z ⥤ Cover Z where
  obj z := ⟨s z.pt⟩
  map _ := ⟨⟩

variable {p : Cover Z ⥤ P} (hp : p.toPrefunctor.IsCovering)

include hp

theorem lift_exists (z : Z) {y : P} (f : p.obj ⟨z⟩ ⟶ y) :
    ∃ z', p.obj ⟨z'⟩ = y ∧ HEq (edge p z z') f := by
  obtain ⟨⟨⟨z'⟩, e⟩, h⟩ := (hp.star_bijective ⟨z⟩).2 ⟨y, f⟩
  exact ⟨z', (Sigma.ext_iff.1 h).1, (Sigma.ext_iff.1 h).2⟩

theorem lift_unique {z z' z'' : Z} (h : p.obj ⟨z'⟩ = p.obj ⟨z''⟩)
    (h' : HEq (edge p z z') (edge p z z'')) : z' = z'' := by
  have h1 := (hp.star_bijective ⟨z⟩).1 (a₁ := ⟨⟨z'⟩, ⟨⟩⟩) (a₂ := ⟨⟨z''⟩, ⟨⟩⟩) (Sigma.ext h h')
  exact congrArg Cover.pt (Sigma.ext_iff.1 h1).1

/-- Two maps of `Z` with the same composite with `p` and the same value at one point are equal. -/
theorem map_unique {s s' : Z → Z} (h : mapFunctor s ⋙ p = mapFunctor s' ⋙ p) (a : Z)
    (ha : s a = s' a) : s = s' := by
  funext z
  have h1 : HEq (edge p (s a) (s z)) (edge p (s' a) (s' z)) :=
    Functor.hcongr_hom h (X := ⟨a⟩) (Y := ⟨z⟩) ⟨⟩
  have h2 : p.obj ⟨s z⟩ = p.obj ⟨s' z⟩ := Functor.congr_obj h ⟨z⟩
  rw [← ha] at h1
  exact lift_unique hp h2 h1

/-- An endofunctor `v` of `Π` lifts to a map of `Z`, with a given value `a'` over `v(p(a))` at
`a`. -/
theorem exists_map_lift (v : P ⥤ P) {a a' : Z} (h : p.obj ⟨a'⟩ = v.obj (p.obj ⟨a⟩)) :
    ∃ s : Z → Z, s a = a' ∧ mapFunctor s ⋙ p = p ⋙ v := by
  choose s hs hs' using fun z => lift_exists hp a' (eqToHom h ≫ v.map (edge p a z))
  have h1 (z : Z) : HEq (edge p a' (s z)) (v.map (edge p a z)) :=
    (hs' z).trans (eqToHom_comp_heq _ _)
  refine ⟨s, ?_, Functor.hext (fun z => hs z.pt) fun x y _ => ?_⟩
  · refine lift_unique hp (z := a') ((hs a).trans h.symm) ((h1 a).trans ?_)
    rw [edge_self, edge_self, v.map_id, h]
  · refine heq_of_comp_heq (f := edge p a' (s x.pt)) (f' := v.map (edge p a x.pt))
      (g := edge p (s x.pt) (s y.pt)) (g' := v.map (edge p x.pt y.pt)) h (hs _) (hs _) (h1 _) ?_
    rw [edge_comp, ← v.map_comp, edge_comp]
    exact h1 _

/-! ### The extension `β(Π, Π̃, p, G, u)` -/

variable {G : Type*} [Group G] {u : G → (P ⥤ P)} (h1 : u 1 = 𝟭 P)
  (hm : ∀ g h, u (g * h) = u h ⋙ u g)

include h1 hm in
/-- P. 18: the automorphism `u(g)` of `Π` lifts to an automorphism of `Π̃`, with a given value `a'`
over `u(g)(p(a))` at `a`. The page does not state it; it gives the surjectivity of `𝓔 → G`. -/
theorem exists_lift (g : G) {a a' : Z} (h : p.obj ⟨a'⟩ = (u g).obj (p.obj ⟨a⟩)) :
    ∃ s : Equiv.Perm Z, s a = a' ∧ permFunctor s ⋙ p = p ⋙ u g := by
  have hinv (g : G) : u g ⋙ u g⁻¹ = 𝟭 P := by rw [← hm, inv_mul_cancel, h1]
  obtain ⟨s, hs, hs'⟩ := exists_map_lift hp (u g) h
  obtain ⟨t, ht, ht'⟩ := exists_map_lift hp (u g⁻¹) (a := a') (a' := a) (by
    rw [h]
    exact (Functor.congr_obj (hinv g) _).symm)
  have hts : t ∘ s = id := by
    refine map_unique hp ?_ a (by rw [Function.comp_apply, hs, ht]; rfl)
    change mapFunctor s ⋙ mapFunctor t ⋙ p = p
    rw [ht', ← Functor.assoc, hs', Functor.assoc, hinv, Functor.comp_id]
  have hst : s ∘ t = id := by
    refine map_unique hp ?_ a' (by rw [Function.comp_apply, ht, hs]; rfl)
    change mapFunctor t ⋙ mapFunctor s ⋙ p = p
    have h2 := hinv g⁻¹
    rw [inv_inv] at h2
    rw [hs', ← Functor.assoc, ht', Functor.assoc, h2, Functor.comp_id]
  exact ⟨⟨s, t, congrFun hts, congrFun hst⟩, hs, hs'⟩

omit hp in
variable (p u) in
/-- P. 18: the group `𝓔` of the couples `(g, ḡ)`, `g ∈ G`, `ḡ ∈ Aut(Π̃)` compatible with `u(g)`. -/
@[montpellier "143, 18"]
def couples (h1 : u 1 = 𝟭 P) (hm : ∀ g h, u (g * h) = u h ⋙ u g) :
    Subgroup (G × Equiv.Perm Z) where
  carrier := {x | permFunctor x.2 ⋙ p = p ⋙ u x.1}
  one_mem' := by
    change permFunctor 1 ⋙ p = p ⋙ u 1
    rw [h1]
    rfl
  mul_mem' := by
    rintro ⟨g, s⟩ ⟨h, t⟩ hs ht
    have hs : permFunctor s ⋙ p = p ⋙ u g := hs
    have ht : permFunctor t ⋙ p = p ⋙ u h := ht
    change permFunctor t ⋙ permFunctor s ⋙ p = p ⋙ u (g * h)
    rw [hs, hm, ← Functor.assoc, ht, Functor.assoc]
  inv_mem' := by
    rintro ⟨g, s⟩ hs
    have hs : permFunctor s ⋙ p = p ⋙ u g := hs
    change permFunctor s⁻¹ ⋙ p = p ⋙ u g⁻¹
    have h2 : permFunctor s⁻¹ ⋙ permFunctor s = 𝟭 (Cover Z) :=
      Functor.hext (fun z => congrArg Cover.mk (s.apply_symm_apply z.pt)) fun _ _ _ =>
        Subsingleton.helim rfl _ _
    have h3 : p = permFunctor s⁻¹ ⋙ p ⋙ u g := by
      rw [← hs, ← Functor.assoc, h2, Functor.id_comp]
    have h4 : u g ⋙ u g⁻¹ = 𝟭 P := by rw [← hm, inv_mul_cancel, h1]
    nth_rw 2 [h3]
    rw [Functor.assoc, Functor.assoc, h4, Functor.comp_id]

omit hp

/-- P. 18: the operation of `𝓔` on `Z = Ob Π̃`. -/
@[montpellier "143, 18"]
instance : MulAction (couples p u h1 hm) Z :=
  MulAction.compHom Z ((MonoidHom.snd G (Equiv.Perm Z)).comp (couples p u h1 hm).subtype)

variable (p) in
/-- P. 18: the homomorphism `𝓔 → G`. -/
@[montpellier "143, 18"]
def toG : couples p u h1 hm →* G :=
  (MonoidHom.fst G (Equiv.Perm Z)).comp (couples p u h1 hm).subtype

variable (p) in
/-- P. 18: `π = Aut(Π̃/Π)`, as the kernel of `𝓔 → G`. -/
@[montpellier "143, 18"]
abbrev deck : Subgroup (couples p u h1 hm) := (toG p h1 hm).ker

include hp

/-- P. 18: `𝓔 → G` is surjective, if `Π̃` is not empty and `Π` is connected. -/
@[montpellier "143, 18"]
theorem toG_surjective [hZ : Nonempty Z] (hP : ∀ x y : P, Nonempty (x ⟶ y)) :
    Function.Surjective (toG p h1 hm) := by
  intro g
  obtain ⟨a⟩ := hZ
  obtain ⟨f⟩ := hP (p.obj ⟨a⟩) ((u g).obj (p.obj ⟨a⟩))
  obtain ⟨a', h, -⟩ := lift_exists hp a f
  obtain ⟨s, -, hs⟩ := exists_lift hp h1 hm g h
  exact ⟨⟨(g, s), hs⟩, rfl⟩

/-- P. 16: `π` acts freely on `Z`. -/
@[montpellier "143, 16"]
theorem isFree_couples : IsFree (deck p h1 hm) Z := by
  rintro ⟨⟨g, s⟩, hs⟩ hγ z hz
  obtain rfl : g = 1 := hγ
  have hs : mapFunctor s ⋙ p = p ⋙ u 1 := hs
  have h2 : (s : Z → Z) = id := map_unique hp (by rw [hs, h1]; rfl) z hz
  exact Subtype.ext (Prod.ext rfl (Equiv.ext (congrFun h2)))

/-- Two arrows of `Π̃` have the same image in `Π` if and only if an element of `π` sends one to the
other. -/
theorem edge_heq_iff (a b a' b' : Z) :
    (p.obj ⟨a⟩ = p.obj ⟨a'⟩ ∧ p.obj ⟨b⟩ = p.obj ⟨b'⟩ ∧ HEq (edge p a b) (edge p a' b')) ↔
      ∃ γ ∈ deck p h1 hm, γ • a = a' ∧ γ • b = b' := by
  constructor
  · rintro ⟨ha, hb, h⟩
    obtain ⟨s, hs, hs'⟩ := exists_lift hp h1 hm 1 (a := a) (a' := a') (by rw [h1]; exact ha.symm)
    refine ⟨⟨(1, s), hs'⟩, rfl, hs, ?_⟩
    rw [h1, Functor.comp_id] at hs'
    have h2 : HEq (edge p (s a) (s b)) (edge p a b) :=
      Functor.hcongr_hom hs' (X := ⟨a⟩) (Y := ⟨b⟩) ⟨⟩
    rw [hs] at h2
    exact lift_unique hp ((Functor.congr_obj hs' ⟨b⟩).trans hb) (h2.trans h)
  · rintro ⟨⟨⟨g, s⟩, hs⟩, hγ, rfl, rfl⟩
    obtain rfl : g = 1 := hγ
    have hs : permFunctor s ⋙ p = p ⋙ u 1 := hs
    rw [h1, Functor.comp_id] at hs
    exact ⟨(Functor.congr_obj hs ⟨a⟩).symm, (Functor.congr_obj hs ⟨b⟩).symm,
      (Functor.hcongr_hom hs (X := ⟨a⟩) (Y := ⟨b⟩) ⟨⟩).symm⟩

omit hp in
/-- The same for the covering that `α` associates with an extension. -/
theorem edge_proj_heq_iff {S : Type*} [Group S] {N : Subgroup S} [N.Normal] [MulAction S Z]
    (hN : IsFree N Z) (a b a' b' : Z) :
    ((proj hN).obj ⟨a⟩ = (proj hN).obj ⟨a'⟩ ∧ (proj hN).obj ⟨b⟩ = (proj hN).obj ⟨b'⟩ ∧
      HEq (edge (proj hN) a b) (edge (proj hN) a' b')) ↔ ∃ γ ∈ N, γ • a = a' ∧ γ • b = b' := by
  constructor
  · rintro ⟨ha, hb, h⟩
    obtain ⟨γ, hγ, rfl⟩ := cls_eq_iff.1 (ha.symm : cls (N := N) a' = cls a)
    refine ⟨γ, hγ, rfl, ?_⟩
    have h2 : ∀ {j j' : OrbitGroupoid N Z} (f : j ⟶ j') (_ : j = cls a) (_ : j' = cls b)
        (_ : HEq f (arr hN a b)) (w : Z) (hw : cls w = j), w = γ • a → ev f w hw = γ • b := by
      rintro j j' f rfl rfl hf w hw rfl
      rw [eq_of_heq hf, ev_smul _ hγ a rfl, ev_arr]
    exact (h2 (arr hN (γ • a) b') ha.symm hb.symm h.symm _ rfl rfl).symm.trans (ev_arr hN _ _)
  · rintro ⟨γ, hγ, rfl, rfl⟩
    have h := isCompat_mk hN γ
    have h2 : permFunctor (MulAction.toPerm γ) ⋙ proj hN = proj hN := by
      refine Eq.trans h ?_
      rw [act_mk, actS_of_mem hγ, Functor.comp_id]
    exact ⟨(Functor.congr_obj h2 ⟨a⟩).symm, (Functor.congr_obj h2 ⟨b⟩).symm,
      (Functor.hcongr_hom h2 (X := ⟨a⟩) (Y := ⟨b⟩) ⟨⟩).symm⟩

/-! ### Functors out of `Π` -/

variable {Q : Type*} [Groupoid Q]

/-- Two functors on `Π` with the same composite with `p` are equal. -/
theorem functor_unique (hs : Function.Surjective p.obj) {F F' : P ⥤ Q} (h : p ⋙ F = p ⋙ F') :
    F = F' := by
  refine Functor.hext (fun x => ?_) fun x y f => ?_
  · obtain ⟨z, rfl⟩ := hs x
    exact Functor.congr_obj h z
  · obtain ⟨⟨z⟩, rfl⟩ := hs x
    obtain ⟨z', rfl, hf⟩ := lift_exists hp z f
    obtain rfl := eq_of_heq hf
    exact Functor.hcongr_hom h _

/-- A functor `q` on `Π̃` factors through `p` if it has the same value at two arrows with the same
image in `Π`. -/
theorem exists_factor (hs : Function.Surjective p.obj) (q : Cover Z ⥤ Q)
    (H : ∀ a b a' b' : Z, p.obj ⟨a⟩ = p.obj ⟨a'⟩ → p.obj ⟨b⟩ = p.obj ⟨b'⟩ →
      HEq (edge p a b) (edge p a' b') → q.obj ⟨a⟩ = q.obj ⟨a'⟩ ∧ q.obj ⟨b⟩ = q.obj ⟨b'⟩ ∧
        HEq (edge q a b) (edge q a' b')) : ∃ F : P ⥤ Q, p ⋙ F = q := by
  choose c hc using hs
  have H0 : ∀ a a' : Z, p.obj ⟨a⟩ = p.obj ⟨a'⟩ → q.obj ⟨a⟩ = q.obj ⟨a'⟩ := fun a a' h =>
    (H a a a' a' h h (by rw [edge_self, edge_self, h])).1
  choose e he he' using fun (x : P) (y : P) (f : x ⟶ y) =>
    lift_exists hp (c x).pt (eqToHom (hc x) ≫ f)
  let m {x y : P} (f : x ⟶ y) : q.obj (c x) ⟶ q.obj (c y) :=
    edge q (c x).pt (e x y f) ≫ eqToHom (H0 _ (c y).pt ((he x y f).trans (hc y).symm))
  -- the value of `m` at the image of an arrow of `Π̃`
  have hmap (a b : Z) : HEq (m (edge p a b)) (edge q a b) := by
    refine (comp_eqToHom_heq _ _).trans (H _ _ a b (hc _) (he _ _ _) ?_).2.2
    exact (he' _ _ _).trans (eqToHom_comp_heq _ _)
  have hobj (a : Z) : q.obj (c (p.obj ⟨a⟩)) = q.obj ⟨a⟩ := H0 _ _ (hc _)
  refine ⟨{ obj := fun x => q.obj (c x), map := m, map_id := fun x => ?_,
            map_comp := fun {x y z} f g => ?_ }, Functor.hext (fun z => hobj z.pt) fun x y _ =>
              hmap x.pt y.pt⟩
  · obtain ⟨⟨a⟩, rfl⟩ : ∃ a, p.obj a = x := ⟨c x, hc x⟩
    refine eq_of_heq ?_
    rw [← edge_self]
    refine (hmap a a).trans ?_
    rw [edge_self, hobj]
  · obtain ⟨⟨a⟩, rfl⟩ : ∃ a, p.obj a = x := ⟨c x, hc x⟩
    obtain ⟨b, rfl, hf⟩ := lift_exists hp a f
    obtain rfl := eq_of_heq hf
    obtain ⟨d, rfl, hg⟩ := lift_exists hp b g
    obtain rfl := eq_of_heq hg
    refine eq_of_heq ?_
    rw [edge_comp]
    refine (hmap a d).trans ?_
    rw [← edge_comp q a b d]
    exact comp_heq (hobj a).symm (hobj b).symm (hobj d).symm (hmap a b).symm (hmap b d).symm

/-! ### The composite `α ∘ β` -/

/-- Pp. 16 to 18: `α ∘ β` is the identity up to isomorphism. Let `Π` be a connected groupoid,
`p : Π̃ → Π` a universal covering with `Π̃` not empty, `u` an action of `G` on `Π`, and
`(𝓔, G, π, Z) = β(Π, Π̃, p, G, u)`. There is one and only one functor `F` from `Π` to the groupoid
of `α(𝓔, G, π, Z)` compatible with the coverings, where `α` gives the same `Π̃`. It is an
isomorphism, and it is compatible with the actions of `G ≃ 𝓔/π` (`toG_surjective`). -/
@[montpellier "143, 16–18"]
theorem alpha_beta [hZ : Nonempty Z] (hP : ∀ x y : P, Nonempty (x ⟶ y)) :
    ∃! F : P ⥤ OrbitGroupoid (deck p h1 hm) Z, p ⋙ F = proj (isFree_couples hp h1 hm) ∧
      (∃ F' : OrbitGroupoid (deck p h1 hm) Z ⥤ P, F ⋙ F' = 𝟭 _ ∧ F' ⋙ F = 𝟭 _) ∧
      ∀ γ : couples p u h1 hm, u (toG p h1 hm γ) ⋙ F = F ⋙ act (γ : couples p u h1 hm ⧸ _) := by
  have hs : Function.Surjective p.obj := fun x => by
    obtain ⟨a⟩ := hZ
    obtain ⟨f⟩ := hP (p.obj ⟨a⟩) x
    obtain ⟨z, h, -⟩ := lift_exists hp a f
    exact ⟨⟨z⟩, h⟩
  set hN := isFree_couples hp h1 hm
  have hq := isCovering_proj hN
  have hs' : Function.Surjective (proj hN).obj := fun j => by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep j
    exact ⟨⟨z⟩, rfl⟩
  obtain ⟨F, hF⟩ := exists_factor hp hs (proj hN) fun a b a' b' ha hb h =>
    (edge_proj_heq_iff hN a b a' b').2 ((edge_heq_iff hp h1 hm a b a' b').1 ⟨ha, hb, h⟩)
  obtain ⟨F', hF'⟩ := exists_factor hq hs' p fun a b a' b' ha hb h =>
    (edge_heq_iff hp h1 hm a b a' b').2 ((edge_proj_heq_iff hN a b a' b').1 ⟨ha, hb, h⟩)
  refine ⟨F, ⟨hF, ⟨F', functor_unique hp hs ?_, functor_unique hq hs' ?_⟩, fun γ =>
    functor_unique hp hs ?_⟩, fun F₁ h => functor_unique hp hs (h.1.trans hF.symm)⟩
  · rw [← Functor.assoc, hF, hF', Functor.comp_id]
  · rw [← Functor.assoc, hF', hF, Functor.comp_id]
  · have h2 : permFunctor γ.val.2 ⋙ p = p ⋙ u (toG p h1 hm γ) := γ.property
    have h3 : permFunctor γ.val.2 ⋙ proj hN = proj hN ⋙ act (γ : couples p u h1 hm ⧸ _) :=
      isCompat_mk hN γ
    rw [← Functor.assoc, ← h2, Functor.assoc, hF, h3, ← Functor.assoc, hF]

end Grothendieck.Folder143
