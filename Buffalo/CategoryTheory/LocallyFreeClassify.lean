/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.LocallyFreeTopos
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the classification of the locally free modules of rank `n`

Let `A` be a commutative ring of a topos `X`. The category of the locally free `A`-modules of rank
`n`, with their isomorphisms, is equivalent to the category of the torsors under `GL_n(A)`
(`locFreeEquivTorsors`). Let now `R` be a commutative ring of a topos `S`, for example the universal
ring of the classifying topos of rings, and `G = GL_n(R)`. For every morphism of topoi `X → S`, of
inverse image `F`, the category of the morphisms `X → B_G` over `S` is equivalent to the category
of the locally free modules of rank `n` over the ring `F(R)` of `X` (`locFreeClassified`).

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 3:42:59
-/

@[expose] public section

universe v w w'

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Obj

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.FlatObj

noncomputable section

attribute [local instance] RingStr.ring AbStr.grp ModStr.mod

/-! ## The torsor of the bases of a locally free module -/

section Bases

variable {X : Type w} [Category.{v} X] {A M : X} [RingStr A] [AbStr M] [ModStr A M]
  {n : Type} [Fintype n] [DecidableEq n] [CartesianMonoidalCategory X]

variable (A n M) in
/-- The module `M` is locally free of rank `n`: it has a basis over an object which covers the
terminal object. -/
def IsLocFree : Prop := ∃ T : X, Epi (toUnit T) ∧ ∃ e : n → (T ⟶ M), IsFreeBasis A e

variable {G : X} [GrpObj G] {ρ : GLRep A n G} [HasFiniteLimits X]

omit [CartesianMonoidalCategory X] [HasFiniteLimits X] in
lemma IsFreeBasis.glAct' {T : X} {e : n → (T ⟶ M)} (h : IsFreeBasis A e) (g : GL n (T ⟶ A)) :
    IsFreeBasis A (glAct g e) := fun {T'} s => by
  let g' : GL n (T' ⟶ A) := Units.map (RingStr.pre (O := A) s).mapMatrix.toMonoidHom g
  have h1 : (fun i => s ≫ glAct g e i) = glAct g' fun i => s ≫ e i := funext fun j => comp_lc _ _ _
  rw [h1]
  exact act_bijective (h s) g'

/-- The bases of a locally free module form a torsor under `GL_n(A)`. -/
theorem IsLocFree.exists_frame (hX : IsGiraudTopos X) (ρ : GLRep A n G) (h : IsLocFree A M n) :
    ∃ (P : ActObj G) (fr : n → (P.A ⟶ M)), IsTorsor P ∧ IsFrame ρ P fr := by
  obtain ⟨T₀, hT₀, e₀, he₀⟩ := h
  obtain ⟨f, hf⟩ := exists_co fun i : n =>
    glAct (ρ.equiv _ (snd T₀ G)) (fun j => fst T₀ G ≫ e₀ j) i
  obtain ⟨P, q, m, hqm, hm, hq, -⟩ := (isGiraudTopos_iff.1 hX).exists_factor f
  have hqe : Epi q := ⟨fun a b hab => hq (𝟙 _) a b fun _ Z k k' hk => by
    rw [Category.comp_id] at hk
    rw [hk, Category.assoc, Category.assoc, hab]⟩
  let fr : n → (P ⟶ M) := fun i => m ≫ Pi.π (fun _ : n => M) i
  have hfr : ∀ {T : X} (t : T ⟶ T₀) (g : T ⟶ G), (fun i => (lift t g ≫ q) ≫ fr i) =
      glAct (ρ.equiv T g) fun j => t ≫ e₀ j := fun t g => funext fun i => by
    have h1 : (lift t g ≫ q) ≫ fr i = lift t g ≫ f ≫ Pi.π (fun _ : n => M) i := by
      rw [← hqm]; simp only [fr, Category.assoc]
    rw [h1, hf, comp_act, lift_snd]
    simp only [lift_fst_assoc]
  have hb : IsFreeBasis A fr := by
    refine IsFreeBasis.of_local hX q ?_
    have h1 := hfr (fst T₀ G) (snd T₀ G)
    rw [lift_fst_snd, Category.id_comp] at h1
    rw [h1]
    have h2 : IsFreeBasis A fun j => fst T₀ G ≫ e₀ j := fun s => he₀.comp _ s
    exact fun {_} s => IsFreeBasis.glAct' h2 _ s
  have hext : ∀ {T : X} {p p' : T ⟶ P}, (∀ i, p ≫ fr i = p' ≫ fr i) → p = p' := fun hp =>
    (cancel_mono m).1 (Pi.hom_ext _ _ fun i => by simpa only [Category.assoc] using hp i)
  have hex : ∀ {T : X} {e : n → (T ⟶ M)}, IsFreeBasis A e → ∃ p : T ⟶ P, ∀ i, p ≫ fr i = e i :=
    fun {T e} he => by
      obtain ⟨T', k, t, _, -⟩ := exists_epi_lift hX (toUnit T₀) (toUnit T)
      obtain ⟨g, hg⟩ := exists_act (he₀ t) (he k)
      obtain ⟨g, rfl⟩ := (ρ.equiv T').surjective g
      have h1 : ∀ i, (lift t g ≫ q) ≫ fr i = k ≫ e i := fun i =>
        congrFun ((hfr t g).trans hg) i
      obtain ⟨p, hp⟩ := exists_descend hX k (lift t g ≫ q) fun a b hab => hext fun i => by
        rw [Category.assoc a, Category.assoc b, h1, reassoc_of% hab]
      exact ⟨p, fun i => (cancel_epi k).1 (by rw [← Category.assoc, hp, h1])⟩
  obtain ⟨a, ha⟩ := hex (IsFreeBasis.glAct' (hb.comp (snd G P)) (ρ.equiv _ (fst G P)))
  have key : ∀ {T : X} (g : T ⟶ G) (p : T ⟶ P), (fun i => (lift g p ≫ a) ≫ fr i) =
      glAct (ρ.equiv T g) fun j => p ≫ fr j := fun g p => funext fun i => by
    rw [Category.assoc, ha, comp_act, lift_fst]
    exact congrArg (fun e => glAct (ρ.equiv _ g) e i) (funext fun j => lift_snd_assoc _ _ _)
  let P' : ActObj G := ActObj.ofPoints P a
    (fun x => hext fun i => by
      have h1 := congrFun (key 1 x) i
      rwa [map_one, act_one] at h1)
    (fun s t x => hext fun i => by
      have h1 := congrFun (key (s * t) x) i
      rw [map_mul, act_mul, ← key t x] at h1
      exact h1.trans (congrFun (key s (lift t x ≫ a)) i).symm)
  refine ⟨P', fr, ⟨?_, fun {T} p p' => ?_, fun {T} g g' p hgg => ?_⟩, hb,
    fun g p i => congrFun (key g p) i⟩
  · have h1 : (lift (𝟙 T₀) 1 ≫ q) ≫ toUnit P = toUnit T₀ := toUnit_unique _ _
    exact epi_of_epi_fac h1
  · obtain ⟨g, hg⟩ := exists_act (hb p) (hb p')
    obtain ⟨g, rfl⟩ := (ρ.equiv T).surjective g
    exact ⟨g, hext fun i => (congrFun ((key g p).trans hg) i).symm⟩
  · have h1 : glAct (ρ.equiv T g) (fun j => p ≫ fr j) = glAct (ρ.equiv T g') fun j => p ≫ fr j :=
      (key g p).symm.trans ((congrArg (fun k : T ⟶ P => fun i => k ≫ fr i) hgg).trans (key g' p))
    have h2 : glAct (ρ.equiv T (g'⁻¹ * g)) (fun j => p ≫ fr j) = fun j => p ≫ fr j := by
      rw [map_mul, act_mul, h1, ← act_mul, ← map_mul, inv_mul_cancel, map_one, act_one]
    have h3 := act_free (hb p) h2
    exact (inv_mul_eq_one.1 ((map_eq_one_iff (ρ.equiv T) (ρ.equiv T).injective).1 h3)).symm

end Bases

/-! ## The module attached to a torsor -/

section Module

variable {X : Type w} [Category.{v} X] {A : X} [RingStr A]
  {n : Type} [Fintype n] [DecidableEq n] [CartesianMonoidalCategory X]
  {G : X} [GrpObj G] (ρ : GLRep A n G) [HasFiniteLimits X] (hX : IsGiraudTopos X)
  {P : ActObj G} (hP : IsTorsor P)

/-- The contracted product of the torsor `P` and of `A^n`. -/
def assoc : X := twistObj hX hP (stdAct ρ)

lemma exists_coords : ∃ c : ∀ {T : X}, (T ⟶ P.A) → (T ⟶ assoc ρ hX hP) ≃ (n → (T ⟶ A)),
    (∀ {T T' : X} (s : T' ⟶ T) (p : T ⟶ P.A) (x : T ⟶ assoc ρ hX hP) (i : n),
      c (s ≫ p) (s ≫ x) i = s ≫ c p x i) ∧
    ∀ {T : X} (g : T ⟶ G) (p : T ⟶ P.A) (x : T ⟶ assoc ρ hX hP),
      c (sm P g p) x = (ρ.equiv T g).val.mulVec (c p x) := by
  have hc := isTwist_twistMk hX hP (stdAct ρ)
  choose f hf using fun {T : X} (p : T ⟶ P.A) (x : T ⟶ assoc ρ hX hP) => hc.exists_eq hX hP p x
  have huniq : ∀ {T : X} (p : T ⟶ P.A) (x : T ⟶ assoc ρ hX hP) (a : T ⟶ (stdAct ρ).A),
      lift p a ≫ twistMk hX hP (stdAct ρ) = x → f p x = a := fun p x a h =>
    hc.inj hP p ((hf p x).trans h.symm)
  choose b hb using fun {T : X} (a : n → (T ⟶ A)) => exists_cs (ρ := ρ) a
  refine ⟨fun {T} p => ⟨fun x => cs (f p x), fun a => lift p (b a) ≫ twistMk hX hP (stdAct ρ),
    fun x => ?_, fun a => ?_⟩, fun {T T'} s p x i => ?_, fun {T} g p x => ?_⟩
  · change lift p (b (cs (f p x))) ≫ _ = x
    rw [cs_inj (hb (cs (f p x)))]
    exact hf p x
  · exact (congrArg cs (huniq p _ (b a) rfl)).trans (hb a)
  · change cs (f (s ≫ p) (s ≫ x)) i = s ≫ cs (f p x) i
    rw [huniq (s ≫ p) (s ≫ x) (s ≫ f p x) (by
      rw [← comp_lift, Category.assoc, hf]; rfl)]
    exact Category.assoc _ _ _
  · change cs (f (sm P g p) x) = _
    rw [huniq (sm P g p) x (sm (stdAct ρ) g (f p x)) (by
      exact ((hc.rel _ _ _ _).2 ⟨g, rfl, rfl⟩).symm.trans (hf p x)), cs_sm]
    rfl

/-- The coordinates of a point of the contracted product, in the basis defined by a point of
the torsor. -/
def crd {T : X} (p : T ⟶ P.A) : (T ⟶ assoc ρ hX hP) ≃ (n → (T ⟶ A)) :=
  (exists_coords ρ hX hP).choose p

lemma comp_crd {T T' : X} (s : T' ⟶ T) (p : T ⟶ P.A) (x : T ⟶ assoc ρ hX hP) :
    crd ρ hX hP (s ≫ p) (s ≫ x) = fun i => s ≫ crd ρ hX hP p x i :=
  funext fun i => (exists_coords ρ hX hP).choose_spec.1 s p x i

lemma crd_sm {T : X} (g : T ⟶ G) (p : T ⟶ P.A) (x : T ⟶ assoc ρ hX hP) :
    crd ρ hX hP (sm P g p) x = (ρ.equiv T g).val.mulVec (crd ρ hX hP p x) :=
  (exists_coords ρ hX hP).choose_spec.2 g p x

/-- Two points are equal if they have locally the same coordinates. -/
lemma crd_ext {T : X} {x y : T ⟶ assoc ρ hX hP} (h : ∀ {T' : X} (k : T' ⟶ T) (p : T' ⟶ P.A),
    crd ρ hX hP p (k ≫ x) = crd ρ hX hP p (k ≫ y)) : x = y := by
  have := hP.epi
  exact eq_of_local hX (toUnit P.A) (toUnit T) fun k p _ => (crd ρ hX hP p).injective (h k p)

/-- A point can be defined by its local coordinates. -/
lemma exists_crd {T : X} (z : ∀ {T' : X}, (T' ⟶ T) → (T' ⟶ P.A) → n → (T' ⟶ A))
    (hz : ∀ {T' T'' : X} (s : T'' ⟶ T') (k : T' ⟶ T) (p : T' ⟶ P.A) (i : n),
      z (s ≫ k) (s ≫ p) i = s ≫ z k p i)
    (hg : ∀ {T' : X} (k : T' ⟶ T) (g : T' ⟶ G) (p : T' ⟶ P.A),
      z k (sm P g p) = (ρ.equiv T' g).val.mulVec (z k p)) :
    ∃ x : T ⟶ assoc ρ hX hP, ∀ {T' : X} (k : T' ⟶ T) (p : T' ⟶ P.A),
      crd ρ hX hP p (k ≫ x) = z k p := by
  have := hP.epi
  let y : ∀ {T' : X}, (T' ⟶ T) → (T' ⟶ P.A) → (T' ⟶ assoc ρ hX hP) :=
    fun k p => (crd ρ hX hP p).symm (z k p)
  have hy1 : ∀ {T' T'' : X} (s : T'' ⟶ T') (k : T' ⟶ T) (p : T' ⟶ P.A),
      s ≫ y k p = y (s ≫ k) (s ≫ p) := fun s k p => (crd ρ hX hP (s ≫ p)).injective (by
    rw [comp_crd, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact funext fun i => (hz s k p i).symm)
  have hy2 : ∀ {T' : X} (k : T' ⟶ T) (p p' : T' ⟶ P.A), y k p = y k p' := fun k p p' => by
    obtain ⟨g, rfl⟩ := hP.trans p p'
    refine (crd ρ hX hP (sm P g p)).injective ?_
    rw [Equiv.apply_symm_apply, crd_sm, Equiv.apply_symm_apply, hg]
  obtain ⟨T₁, k₁, p₁, _, -⟩ := exists_epi_lift hX (toUnit P.A) (toUnit T)
  obtain ⟨x, hx⟩ := exists_descend hX k₁ (y k₁ p₁) fun a b hab => by
    rw [hy1, hy1, hab]
    exact hy2 _ _ _
  refine ⟨x, fun {T'} k p => ?_⟩
  have h1 : k ≫ x = y k p := by
    refine eq_of_local hX k₁ k fun {T''} s t hst => ?_
    rw [reassoc_of% hst, hx, hy1, hy1, hst]
    exact hy2 _ _ _
  rw [h1, Equiv.apply_symm_apply]

lemma exists_lin' : ∃ l : ∀ {T : X}, (T ⟶ A) → (T ⟶ assoc ρ hX hP) → (T ⟶ assoc ρ hX hP) →
    (T ⟶ assoc ρ hX hP), ∀ {T : X} (c : T ⟶ A) (x y : T ⟶ assoc ρ hX hP) {T' : X}
      (k : T' ⟶ T) (p : T' ⟶ P.A), crd ρ hX hP p (k ≫ l c x y) =
        (k ≫ c) • crd ρ hX hP p (k ≫ x) + crd ρ hX hP p (k ≫ y) := by
  choose l hl using fun {T : X} (c : T ⟶ A) (x y : T ⟶ assoc ρ hX hP) =>
    exists_crd ρ hX hP (T := T) (fun {T'} k p =>
      (k ≫ c) • crd ρ hX hP p (k ≫ x) + crd ρ hX hP p (k ≫ y))
      (fun s k p i => by
        rw [Category.assoc, Category.assoc, Category.assoc, comp_crd, comp_crd]
        refine Eq.symm ((RingStr.comp_add s _ _).trans ?_)
        exact congrArg (· + _) (RingStr.comp_mul s _ _))
      (fun k g p => by rw [crd_sm, crd_sm, Matrix.mulVec_add, Matrix.mulVec_smul])
  exact ⟨@l, @hl⟩

lemma exists_zero' : ∃ z : ∀ T : X, (T ⟶ assoc ρ hX hP), ∀ {T T' : X}
      (k : T' ⟶ T) (p : T' ⟶ P.A), crd ρ hX hP p (k ≫ z T) = 0 := by
  choose z hz using fun T : X => exists_crd ρ hX hP (T := T) (fun {T'} _ _ => 0)
    (fun s _ _ i => (map_zero (RingStr.pre (O := A) s)).symm)
    (fun k g p => (Matrix.mulVec_zero _).symm)
  exact ⟨z, fun {T T'} k p => hz T k p⟩

/-- The operation `(c, x, y) ↦ c x + y` on the contracted product. -/
def linT {T : X} : (T ⟶ A) → (T ⟶ assoc ρ hX hP) → (T ⟶ assoc ρ hX hP) → (T ⟶ assoc ρ hX hP) :=
  (exists_lin' ρ hX hP).choose

/-- The zero of the contracted product. -/
def zeroT (T : X) : T ⟶ assoc ρ hX hP := (exists_zero' ρ hX hP).choose T

lemma crd_lin {T : X} (c : T ⟶ A) (x y : T ⟶ assoc ρ hX hP) {T' : X} (k : T' ⟶ T)
    (p : T' ⟶ P.A) : crd ρ hX hP p (k ≫ linT ρ hX hP c x y) =
      (k ≫ c) • crd ρ hX hP p (k ≫ x) + crd ρ hX hP p (k ≫ y) :=
  (exists_lin' ρ hX hP).choose_spec c x y k p

lemma crd_zero {T T' : X} (k : T' ⟶ T) (p : T' ⟶ P.A) :
    crd ρ hX hP p (k ≫ zeroT ρ hX hP T) = 0 := (exists_zero' ρ hX hP).choose_spec k p

omit [CartesianMonoidalCategory X] [HasFiniteLimits X] in
lemma pre_one {T T' : X} (k : T' ⟶ T) : k ≫ (1 : T ⟶ A) = 1 := RingStr.comp_one k

omit [CartesianMonoidalCategory X] [HasFiniteLimits X] in
lemma pre_neg_one {T T' : X} (k : T' ⟶ T) : k ≫ (-1 : T ⟶ A) = -1 :=
  (map_neg (RingStr.pre (O := A) k) 1).trans (congrArg _ (pre_one k))

/-- The structure of abelian group of the contracted product. -/
@[instance_reducible]
def abAssoc : AbStr (assoc ρ hX hP) where
  grp T :=
    letI : Add (T ⟶ assoc ρ hX hP) := ⟨linT ρ hX hP 1⟩
    letI : Zero (T ⟶ assoc ρ hX hP) := ⟨zeroT ρ hX hP T⟩
    letI : Neg (T ⟶ assoc ρ hX hP) := ⟨fun x => linT ρ hX hP (-1) x (zeroT ρ hX hP T)⟩
    letI : AddGroup (T ⟶ assoc ρ hX hP) := AddGroup.ofLeftAxioms
      (fun a b c => crd_ext ρ hX hP fun k p => by
        change crd ρ hX hP p (k ≫ linT ρ hX hP 1 (linT ρ hX hP 1 a b) c) =
          crd ρ hX hP p (k ≫ linT ρ hX hP 1 a (linT ρ hX hP 1 b c))
        simp only [crd_lin, pre_one, one_smul, add_assoc])
      (fun a => crd_ext ρ hX hP fun k p => by
        change crd ρ hX hP p (k ≫ linT ρ hX hP 1 (zeroT ρ hX hP T) a) = _
        rw [crd_lin, crd_zero, smul_zero, zero_add])
      (fun a => crd_ext ρ hX hP fun k p => by
        change crd ρ hX hP p (k ≫ linT ρ hX hP 1 (linT ρ hX hP (-1) a (zeroT ρ hX hP T)) a) =
          crd ρ hX hP p (k ≫ zeroT ρ hX hP T)
        rw [crd_lin, crd_lin, crd_zero, pre_one, pre_neg_one, one_smul, neg_one_smul, add_zero,
          neg_add_cancel])
    { add_comm := fun a b => crd_ext ρ hX hP fun k p => by
        change crd ρ hX hP p (k ≫ linT ρ hX hP 1 a b) = crd ρ hX hP p (k ≫ linT ρ hX hP 1 b a)
        rw [crd_lin, crd_lin, pre_one, one_smul, one_smul, add_comm] }
  comp_add {S T} s a b := crd_ext ρ hX hP fun k p => by
    change crd ρ hX hP p (k ≫ s ≫ linT ρ hX hP 1 a b) =
      crd ρ hX hP p (k ≫ linT ρ hX hP 1 (s ≫ a) (s ≫ b))
    rw [← Category.assoc, crd_lin, crd_lin, pre_one, pre_one, Category.assoc, Category.assoc]

lemma crd_add {T : X} (x y : T ⟶ assoc ρ hX hP) {T' : X} (k : T' ⟶ T) (p : T' ⟶ P.A) :
    letI := abAssoc ρ hX hP
    crd ρ hX hP p (k ≫ (x + y)) = crd ρ hX hP p (k ≫ x) + crd ρ hX hP p (k ≫ y) := by
  refine (crd_lin ρ hX hP 1 x y k p).trans ?_
  rw [pre_one, one_smul]

/-- The structure of module of the contracted product. -/
@[instance_reducible]
def modAssoc : letI := abAssoc ρ hX hP; ModStr A (assoc ρ hX hP) :=
  letI := abAssoc ρ hX hP
  have hs : ∀ {T T' : X} (c : T ⟶ A) (x : T ⟶ assoc ρ hX hP) (k : T' ⟶ T) (p : T' ⟶ P.A),
      crd ρ hX hP p (k ≫ linT ρ hX hP c x (zeroT ρ hX hP T)) =
        (k ≫ c) • crd ρ hX hP p (k ≫ x) := fun c x k p => by
    rw [crd_lin, crd_zero, add_zero]
  { mod := fun T =>
      { smul := fun c x => linT ρ hX hP c x (zeroT ρ hX hP T)
        one_smul := fun x => crd_ext ρ hX hP fun k p => by
          refine (hs 1 x k p).trans ?_
          rw [pre_one, one_smul]
        mul_smul := fun a b x => crd_ext ρ hX hP fun k p => by
          refine (hs (a * b) x k p).trans (Eq.trans ?_ (hs a _ k p).symm)
          refine Eq.trans ?_ (congrArg (_ • ·) (hs b x k p)).symm
          rw [RingStr.comp_mul, mul_smul]
        smul_zero := fun a => crd_ext ρ hX hP fun k p => by
          refine (hs a _ k p).trans (Eq.trans ?_ (crd_zero ρ hX hP k p).symm)
          exact (congrArg (_ • ·) (crd_zero ρ hX hP k p)).trans (smul_zero _)
        smul_add := fun a x y => crd_ext ρ hX hP fun k p => by
          refine (hs a _ k p).trans (Eq.trans ?_ (crd_add ρ hX hP _ _ k p).symm)
          refine Eq.trans ?_ (congrArg₂ (· + ·) (hs a x k p) (hs a y k p)).symm
          rw [crd_add, smul_add]
        add_smul := fun a b x => crd_ext ρ hX hP fun k p => by
          refine (hs (a + b) x k p).trans (Eq.trans ?_ (crd_add ρ hX hP _ _ k p).symm)
          refine Eq.trans ?_ (congrArg₂ (· + ·) (hs a x k p) (hs b x k p)).symm
          rw [RingStr.comp_add, add_smul]
        zero_smul := fun x => crd_ext ρ hX hP fun k p => by
          refine (hs 0 x k p).trans (Eq.trans ?_ (crd_zero ρ hX hP k p).symm)
          have h0 : k ≫ (0 : T ⟶ A) = 0 := map_zero (RingStr.pre (O := A) k)
          rw [h0, zero_smul] }
    comp_smul := fun {S T} s a x => crd_ext ρ hX hP fun k p => by
      refine (congrArg (crd ρ hX hP p) (Category.assoc k s _).symm).trans ?_
      refine (hs a x (k ≫ s) p).trans (Eq.trans ?_ (hs (s ≫ a) (s ≫ x) k p).symm)
      rw [Category.assoc, Category.assoc] }

/-- The coordinates, as a linear map. -/
def crdL {T : X} (p : T ⟶ P.A) :
    letI := abAssoc ρ hX hP
    letI := modAssoc ρ hX hP
    (T ⟶ assoc ρ hX hP) ≃ₗ[T ⟶ A] (n → (T ⟶ A)) :=
  letI := abAssoc ρ hX hP
  letI := modAssoc ρ hX hP
  { crd ρ hX hP p with
    map_add' := fun x y => by
      have h := crd_add ρ hX hP x y (𝟙 T) p
      simp only [Category.id_comp] at h
      exact h
    map_smul' := fun c x => by
      have h := crd_lin ρ hX hP c x (zeroT ρ hX hP T) (𝟙 T) p
      rw [crd_zero, add_zero] at h
      simp only [Category.id_comp] at h
      exact h }

/-- The bases of the contracted product defined by the points of the torsor. -/
theorem exists_isFrame :
    letI := abAssoc ρ hX hP
    letI := modAssoc ρ hX hP
    ∃ fr : n → (P.A ⟶ assoc ρ hX hP), IsFrame ρ P fr := by
  let := abAssoc ρ hX hP
  let := modAssoc ρ hX hP
  let fr : n → (P.A ⟶ assoc ρ hX hP) := fun i => (crd ρ hX hP (𝟙 _)).symm (Pi.single i 1)
  have h1 : ∀ {T : X} (p : T ⟶ P.A) (i : n), crdL ρ hX hP p (p ≫ fr i) = Pi.single i 1 :=
    fun {T} p i => by
      have h2 := comp_crd ρ hX hP p (𝟙 _) (fr i)
      rw [Category.comp_id, Equiv.apply_symm_apply] at h2
      refine h2.trans (funext fun j => ?_)
      by_cases hj : j = i
      · subst hj; rw [Pi.single_eq_same, Pi.single_eq_same, pre_one]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
        exact map_zero (RingStr.pre (O := A) p)
  have h2 : ∀ {T : X} (p : T ⟶ P.A) (a : n → (T ⟶ A)),
      crdL ρ hX hP p (lc a fun i => p ≫ fr i) = a := fun p a => by
    rw [lc, map_sum]
    simp only [map_smul, h1]
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ h => by
      rw [Pi.smul_apply, Pi.single_eq_of_ne h.symm, smul_zero])
      (fun h => (h (Finset.mem_univ j)).elim), Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
  refine ⟨fr, fun {T} p => ?_, fun {T} g p i => ?_⟩
  · exact ⟨Function.LeftInverse.injective (g := crdL ρ hX hP p) (h2 p), fun x =>
      ⟨crdL ρ hX hP p x, (crdL ρ hX hP p).injective (h2 p _)⟩⟩
  · refine (crdL ρ hX hP (sm P g p)).injective ?_
    refine (h1 _ _).trans (Eq.trans ?_ (crd_sm ρ hX hP g p _).symm)
    refine Eq.trans ?_ (congrArg _ (h2 p _)).symm
    have h3 : (fun k => (ρ.equiv T g)⁻¹.val k i) = (ρ.equiv T g)⁻¹.val.mulVec (Pi.single i 1) :=
      (Matrix.mulVec_single_one _ _).symm
    rw [h3, mulVec_inv']

end Module

/-! ## The equivalence with the torsors -/

section Equiv

variable {X : Type w} [Category.{v} X]

variable (A : X) [RingStr A] (n : Type) [Fintype n] [CartesianMonoidalCategory X]

/-- The locally free modules of rank `n` over the ring `A` of a topos. -/
structure LocFree where
  /-- The underlying object. -/
  carrier : X
  /-- The structure of abelian group. -/
  [ab : AbStr carrier]
  /-- The structure of module. -/
  [mod : ModStr A carrier]
  isLocFree : IsLocFree A carrier n

attribute [instance] LocFree.ab LocFree.mod

variable {A n}

/-- The morphisms are the isomorphisms of modules. -/
@[ext]
structure LocFree.Hom (M N : LocFree A n) where
  /-- The underlying morphism. -/
  hom : M.carrier ⟶ N.carrier
  isLin : IsLin A hom
  isIso : IsIso hom

instance : Category (LocFree A n) where
  Hom := LocFree.Hom
  id M := ⟨𝟙 _, ⟨fun x y => by simp only [Category.comp_id], fun a x => by
    simp only [Category.comp_id]⟩, inferInstance⟩
  comp f g := ⟨f.hom ≫ g.hom, ⟨fun x y => by
      rw [← Category.assoc, f.isLin.add, g.isLin.add, Category.assoc, Category.assoc],
    fun a x => by rw [← Category.assoc, f.isLin.smul, g.isLin.smul, Category.assoc]⟩,
    have := f.isIso
    have := g.isIso
    inferInstance⟩
  id_comp f := LocFree.Hom.ext (Category.id_comp f.hom)
  comp_id f := LocFree.Hom.ext (Category.comp_id f.hom)
  assoc f g h := LocFree.Hom.ext (Category.assoc f.hom g.hom h.hom)

variable [DecidableEq n] {G : X} [GrpObj G] [HasFiniteLimits X]

omit [HasFiniteLimits X] in
/-- An isomorphism of modules induces an equivariant morphism of the torsors of bases. -/
lemma IsFrame.exists_hom {ρ : GLRep A n G} (hX : IsGiraudTopos X) {M N : X} [AbStr M] [ModStr A M]
    [AbStr N] [ModStr A N] {P Q : ActObj G} (hQ : IsTorsor Q) {fr : n → (P.A ⟶ M)}
    (h : IsFrame ρ P fr) {fr' : n → (Q.A ⟶ N)} (h' : IsFrame ρ Q fr') {t : M ⟶ N}
    (ht : IsLin A t) [IsIso t] : ∃ φ : P ⟶ Q, ∀ i, φ.f ≫ fr' i = fr i ≫ t := by
  obtain ⟨φ, hφ⟩ := h'.exists_point hX hQ (IsFreeBasis.map ht h.basis)
  refine ⟨ActObj.homMk φ fun {T} g p => h'.ext hQ fun i => ?_, hφ⟩
  have h1 : (fun j => (p ≫ φ) ≫ fr' j) = fun j => (p ≫ fr j) ≫ t := funext fun j => by
    rw [Category.assoc, hφ, Category.assoc]
  rw [Category.assoc, hφ, ← Category.assoc, h.smul, h'.smul, h1, glAct, glAct, ht.lc]

variable (hX : IsGiraudTopos X) (ρ : GLRep A n G)

/-- The torsor of the bases of a locally free module. -/
def basesObj (M : LocFree A n) : ActObj G := (M.isLocFree.exists_frame hX ρ).choose

/-- The universal basis. -/
def basesFr (M : LocFree A n) : n → ((basesObj hX ρ M).A ⟶ M.carrier) :=
  (M.isLocFree.exists_frame hX ρ).choose_spec.choose

lemma basesObj_isTorsor (M : LocFree A n) : IsTorsor (basesObj hX ρ M) :=
  (M.isLocFree.exists_frame hX ρ).choose_spec.choose_spec.1

lemma basesFr_isFrame (M : LocFree A n) : IsFrame ρ (basesObj hX ρ M) (basesFr hX ρ M) :=
  (M.isLocFree.exists_frame hX ρ).choose_spec.choose_spec.2

lemma exists_basesMap {M N : LocFree A n} (f : M ⟶ N) : ∃ φ : basesObj hX ρ M ⟶ basesObj hX ρ N,
    ∀ i, φ.f ≫ basesFr hX ρ N i = basesFr hX ρ M i ≫ f.hom :=
  have := f.isIso
  (basesFr_isFrame hX ρ M).exists_hom hX (basesObj_isTorsor hX ρ N) (basesFr_isFrame hX ρ N) f.isLin

/-- The functor sending a locally free module to the torsor of its bases. -/
def bases : LocFree A n ⥤ (Torsors G).FullSubcategory where
  obj M := ⟨basesObj hX ρ M, basesObj_isTorsor hX ρ M⟩
  map f := ObjectProperty.homMk (exists_basesMap hX ρ f).choose
  map_id M := by
    refine ObjectProperty.hom_ext _ (Monad.Algebra.Hom.ext ?_)
    refine (basesFr_isFrame hX ρ M).ext (basesObj_isTorsor hX ρ M) fun i => ?_
    refine ((exists_basesMap hX ρ (𝟙 M)).choose_spec i).trans ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_comp {M N L} f g := by
    refine ObjectProperty.hom_ext _ (Monad.Algebra.Hom.ext ?_)
    refine (basesFr_isFrame hX ρ L).ext (basesObj_isTorsor hX ρ L) fun i => ?_
    refine ((exists_basesMap hX ρ (f ≫ g)).choose_spec i).trans ?_
    have h1 := (exists_basesMap hX ρ f).choose_spec i
    have h2 := (exists_basesMap hX ρ g).choose_spec i
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg ((exists_basesMap hX ρ f).choose.f ≫ ·) h2).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.hom) h1).symm

lemma bases_map {M N : LocFree A n} (f : M ⟶ N) (i : n) :
    ((bases hX ρ).map f).hom.f ≫ basesFr hX ρ N i = basesFr hX ρ M i ≫ f.hom :=
  (exists_basesMap hX ρ f).choose_spec i

instance bases_faithful : (bases hX ρ).Faithful where
  map_injective {M N f g} h := by
    refine LocFree.Hom.ext ?_
    refine ((basesFr_isFrame hX ρ M).isTwist hX (basesObj_isTorsor hX ρ M)).hom_ext
      fun {T} p a => ?_
    rw [pt_frMap, f.isLin.lc, g.isLin.lc]
    refine congrArg (lc (cs a)) (funext fun i => ?_)
    rw [Category.assoc, Category.assoc, ← bases_map, ← bases_map, h]

instance bases_full : (bases hX ρ).Full where
  map_surjective {M N} φ := by
    obtain ⟨t, h1, h2, h3⟩ := (basesFr_isFrame hX ρ M).exists_lin hX (basesObj_isTorsor hX ρ M)
      (basesObj_isTorsor hX ρ N) (basesFr_isFrame hX ρ N) φ.hom
    refine ⟨⟨t, h1, h2⟩, ObjectProperty.hom_ext _ (Monad.Algebra.Hom.ext ?_)⟩
    refine (basesFr_isFrame hX ρ N).ext (basesObj_isTorsor hX ρ N) fun i => ?_
    exact (bases_map hX ρ _ i).trans (h3 i)

instance bases_essSurj : (bases hX ρ).EssSurj where
  mem_essImage := fun ⟨P, hP⟩ => by
    let := abAssoc ρ hX hP
    let := modAssoc ρ hX hP
    obtain ⟨fr, hfr⟩ := exists_isFrame ρ hX hP
    let M : LocFree A n := ⟨assoc ρ hX hP, P.A, hP.epi, fr, hfr.basis⟩
    obtain ⟨φ, -⟩ := hfr.exists_hom hX (basesObj_isTorsor hX ρ M) (basesFr_isFrame hX ρ M)
      (t := 𝟙 _) ⟨fun x y => by simp only [Category.comp_id], fun a x => by
        simp only [Category.comp_id]⟩
    have := isIso_of_isTorsor hX hP (basesObj_isTorsor hX ρ M) φ
    exact ⟨M, ⟨(Torsors G).isoMk (asIso φ).symm⟩⟩

/-- In a topos, the category of the locally free modules of rank `n` over a commutative ring `A`,
with their isomorphisms, is equivalent to the category of the torsors under `GL_n(A)`. -/
def locFreeEquivTorsors : LocFree A n ≌ (Torsors G).FullSubcategory :=
  have : (bases hX ρ).IsEquivalence := { }
  (bases hX ρ).asEquivalence

end Equiv

/-! ## The group `GL_n(R)` and its inverse image -/

section Rep

variable {S : Type w} [Category.{v} S] [HasFiniteLimits S]

/-- Finitely many equations between points define a subobject, compatibly with a functor which
commutes with finite limits. -/
lemma exists_eqs {X : Type w'} [Category.{v} X] (F : S ⥤ X) [PreservesFiniteLimits F] {κ : Type}
    [Finite κ] {Z R : S} (a b : κ → (Z ⟶ R)) : ∃ (Z₀ : S) (e : Z₀ ⟶ Z), Mono e ∧
      (∀ k, e ≫ a k = e ≫ b k) ∧
      ∀ {T : X} (t : T ⟶ F.obj Z), (∀ k, t ≫ F.map (a k) = t ≫ F.map (b k)) →
        ∃ t₀ : T ⟶ F.obj Z₀, t₀ ≫ F.map e = t := by
  let u : Z ⟶ ∏ᶜ fun _ : κ => R := Pi.lift a
  let v : Z ⟶ ∏ᶜ fun _ : κ => R := Pi.lift b
  have hu : ∀ k, u ≫ Pi.π (fun _ : κ => R) k = a k := fun k => limit.lift_π _ _
  have hv : ∀ k, v ≫ Pi.π (fun _ : κ => R) k = b k := fun k => limit.lift_π _ _
  refine ⟨equalizer u v, equalizer.ι u v, inferInstance, fun k => ?_, fun {T} t ht => ?_⟩
  · rw [← hu, ← hv, equalizer.condition_assoc]
  · have h : IsLimit (Fan.mk (F.obj (∏ᶜ fun _ : κ => R)) fun k => F.map (Pi.π _ k)) :=
      isLimitFanMkObjOfIsLimit F _ _ (productIsProduct _)
    have h1 : t ≫ F.map u = t ≫ F.map v := Fan.IsLimit.hom_ext h _ _ fun k => by
      change (t ≫ F.map u) ≫ F.map _ = (t ≫ F.map v) ≫ F.map _
      rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, hu, hv, ht]
    have h2 := isLimitForkMapOfIsLimit F (equalizer.condition u v) (equalizerIsEqualizer u v)
    exact ⟨_, (Fork.IsLimit.lift' h2 t h1).property⟩

variable (R : S) [RingStr R] (n : Type) [Fintype n] [DecidableEq n]

/-- The presheaf of groups `T ↦ GL_n(R(T))`. -/
def glFunctor : Sᵒᵖ ⥤ GrpCat.{v} where
  obj T := GrpCat.of (GL n (T.unop ⟶ R))
  map s := GrpCat.ofHom (Matrix.GeneralLinearGroup.map (RingStr.pre s.unop))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ =>
    Category.id_comp _))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ =>
    Category.assoc _ _ _))

/-- The presheaf `T ↦ GL_n(R(T))` is representable. -/
lemma glFunctor_representable :
    ∃ G : S, Nonempty ((glFunctor R n ⋙ forget GrpCat).RepresentableBy G) := by
  let Z : S := ∏ᶜ fun _ : (n × n) ⊕ (n × n) => R
  let a : Matrix n n (Z ⟶ R) := Matrix.of fun i j =>
    Pi.π (fun _ : (n × n) ⊕ (n × n) => R) (.inl (i, j))
  let b : Matrix n n (Z ⟶ R) := Matrix.of fun i j =>
    Pi.π (fun _ : (n × n) ⊕ (n × n) => R) (.inr (i, j))
  let one : Matrix n n (Z ⟶ R) := 1
  obtain ⟨G, e, _, he, he'⟩ := exists_eqs (𝟭 S) (κ := (n × n) ⊕ (n × n))
    (Sum.elim (fun k => (a * b) k.1 k.2) fun k => (b * a) k.1 k.2)
    (Sum.elim (fun k => one k.1 k.2) fun k => one k.1 k.2)
  let r : ∀ {T : S} (t : T ⟶ Z), Matrix n n (Z ⟶ R) →+* Matrix n n (T ⟶ R) :=
    fun t => (RingStr.pre t).mapMatrix
  have h1 : r e a * r e b = 1 := by
    rw [← map_mul, ← map_one (r e)]
    exact Matrix.ext fun i j => he (.inl (i, j))
  have h2 : r e b * r e a = 1 := by
    rw [← map_mul, ← map_one (r e)]
    exact Matrix.ext fun i j => he (.inr (i, j))
  let U : GL n (G ⟶ R) := ⟨r e a, r e b, h1, h2⟩
  let f : ∀ {T : S}, (T ⟶ G) → GL n (T ⟶ R) := fun t =>
    Matrix.GeneralLinearGroup.map (RingStr.pre t) U
  have hf : ∀ {T : S}, Function.Bijective (f (T := T)) := fun {T} => by
    constructor
    · intro s t hst
      have h3 : ∀ i j, s ≫ e ≫ Pi.π (fun _ : (n × n) ⊕ (n × n) => R) (.inl (i, j)) =
          t ≫ e ≫ Pi.π _ (.inl (i, j)) := fun i j =>
        congrArg (fun g : GL n (T ⟶ R) => g.val i j) hst
      have h4 : ∀ i j, s ≫ e ≫ Pi.π (fun _ : (n × n) ⊕ (n × n) => R) (.inr (i, j)) =
          t ≫ e ≫ Pi.π _ (.inr (i, j)) := fun i j =>
        congrArg (fun g : GL n (T ⟶ R) => (g⁻¹).val i j) hst
      refine (cancel_mono e).1 (Pi.hom_ext _ _ fun k => ?_)
      rw [Category.assoc, Category.assoc]
      obtain ⟨i, j⟩ | ⟨i, j⟩ := k
      · exact h3 i j
      · exact h4 i j
    · intro g
      let x : T ⟶ Z := Pi.lift (Sum.elim (fun k => g.val k.1 k.2) fun k => (g⁻¹).val k.1 k.2)
      have hx : ∀ k, x ≫ Pi.π (fun _ : (n × n) ⊕ (n × n) => R) k =
        Sum.elim (fun k => g.val k.1 k.2) (fun k => (g⁻¹).val k.1 k.2) k := fun k =>
          limit.lift_π _ _
      have ha : r x a = g.val := Matrix.ext fun i j => hx (.inl (i, j))
      have hb : r x b = (g⁻¹).val := Matrix.ext fun i j => hx (.inr (i, j))
      have h3 : r x (a * b) = r x one := by
        rw [map_mul, ha, hb, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h4 : r x (b * a) = r x one := by
        rw [map_mul, ha, hb, map_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      obtain ⟨t, ht⟩ := he' (T := T) x (by
        rintro (⟨i, j⟩ | ⟨i, j⟩)
        · exact congrFun (congrFun h3 i) j
        · exact congrFun (congrFun h4 i) j)
      refine ⟨t, Units.ext (Matrix.ext fun i j => ?_)⟩
      change t ≫ e ≫ a i j = _
      rw [← Category.assoc]
      exact (congrArg (· ≫ a i j) ht).trans (hx (.inl (i, j)))
  exact ⟨G, ⟨{
    homEquiv := Equiv.ofBijective f hf
    homEquiv_comp := fun s t => Units.ext (Matrix.ext fun i j => Category.assoc _ _ _) }⟩⟩

/-- The group `GL_n(R)` exists. -/
theorem exists_glRep [CartesianMonoidalCategory S] :
    ∃ (G : S) (_ : GrpObj G), Nonempty (GLRep R n G) := by
  obtain ⟨G, ⟨α⟩⟩ := glFunctor_representable R n
  let : GrpObj G := GrpObj.ofRepresentableBy G (glFunctor R n) α
  obtain ⟨φ, hφ⟩ : ∃ φ : ∀ T : S, (T ⟶ G) ≃ GL n (T ⟶ R), ∀ T t, φ T t = α.homEquiv t :=
    ⟨fun T => α.homEquiv, fun _ _ => rfl⟩
  have hc : ∀ {T T' : S} (s : T' ⟶ T) (t : T ⟶ G), φ T' (s ≫ t) =
      Matrix.GeneralLinearGroup.map (RingStr.pre s) (φ T t) := fun s t => by
    rw [hφ, hφ]
    exact α.homEquiv_comp s t
  have h1 : φ _ μ[G] = φ _ (fst G G) * φ _ (snd G G) := by
    rw [hφ, hφ, hφ]
    exact α.homEquiv.apply_symm_apply _
  refine ⟨G, inferInstance, ⟨⟨fun T => { φ T with map_mul' := fun s t => ?_ },
    fun {T T'} s g i j => congrArg (fun k : GL n (T' ⟶ R) => k.val i j) (hc s g)⟩⟩⟩
  change φ T (s * t) = φ T s * φ T t
  rw [Hom.mul_def, hc, h1, map_mul, ← hc, ← hc, lift_fst, lift_snd]

variable {R n}

/-- The inverse image of the group `GL_n(R)` is the group `GL_n` of the inverse image of `R`. -/
theorem GLRep.exists_map {X : Type w'} [Category.{v} X] [HasFiniteLimits X]
    [CartesianMonoidalCategory S] [CartesianMonoidalCategory X] (F : S ⥤ X)
    [PreservesFiniteLimits F] [F.Monoidal] {G : S} [GrpObj G] (ρ : GLRep R n G) :
    Nonempty (GLRep (F.obj R) n (F.obj G)) := by
  let f : ∀ T : X, (T ⟶ F.obj G) → GL n (T ⟶ F.obj R) := fun T t =>
    Matrix.GeneralLinearGroup.map (ringMap (F := F) (O := R) t) (ρ.equiv G (𝟙 G))
  have hf : ∀ {T : X} {Z : S} (z : T ⟶ F.obj Z) (a : Z ⟶ G), f T (z ≫ F.map a) =
      Matrix.GeneralLinearGroup.map (ringMap (F := F) (O := R) z) (ρ.equiv Z a) := fun z a => by
    refine Units.ext (Matrix.ext fun i j => ?_)
    change (z ≫ F.map a) ≫ F.map ((ρ.equiv G (𝟙 G)).val i j) = z ≫ F.map ((ρ.equiv _ a).val i j)
    rw [Category.assoc, ← F.map_comp, ← ρ.comp, Category.comp_id]
  have hmul : ∀ {T : X} (s t : T ⟶ F.obj G), f T (s * t) = f T s * f T t := fun s t => by
    obtain ⟨z, rfl, rfl⟩ := exists_tensor F s t
    rw [← MonObj.comp_mul, ← Functor.map_mul, hf, hf, hf, map_mul, map_mul]
  have hinj : ∀ {T : X}, Function.Injective (f T) := fun {T} => by
    refine (injective_iff_map_eq_one (MonoidHom.mk' (f T) hmul)).2 fun t ht => ?_
    obtain ⟨Z, e, _, he, he'⟩ := exists_eqs F (κ := n × n)
      (fun k => (ρ.equiv G (𝟙 G)).val k.1 k.2) (fun k => (1 : Matrix n n (G ⟶ R)) k.1 k.2)
    obtain ⟨t₀, rfl⟩ := he' t fun k => by
      have h1 := congrArg (fun g : GL n (T ⟶ F.obj R) => g.val k.1 k.2) ht
      refine h1.trans ?_
      have h2 := map_one (RingHom.mapMatrix (m := n) (ringMap (F := F) (O := R) t))
      exact (congrFun (congrFun h2 k.1) k.2).symm
    have h3 : e = 1 := (ρ.equiv Z).injective (by
      rw [map_one]
      refine Units.ext (Matrix.ext fun i j => ?_)
      have h4 := ρ.comp e (𝟙 G) i j
      rw [Category.comp_id] at h4
      rw [h4]
      refine (he (i, j)).trans ?_
      exact congrFun (congrFun (map_one (RingHom.mapMatrix (m := n) (RingStr.pre (O := R) e))) i) j)
    rw [h3, Functor.map_one, MonObj.comp_one]
  have hsurj : ∀ {T : X}, Function.Surjective (f T) := fun {T} g => by
    obtain ⟨Z, z, x, hx⟩ := exists_generic (F := F) (T := T)
      (X := fun _ : (n × n) ⊕ (n × n) => R)
      (Sum.elim (fun k => g.val k.1 k.2) fun k => (g⁻¹).val k.1 k.2)
    let a : Matrix n n (Z ⟶ R) := Matrix.of fun i j => x (.inl (i, j))
    let b : Matrix n n (Z ⟶ R) := Matrix.of fun i j => x (.inr (i, j))
    let one : Matrix n n (Z ⟶ R) := 1
    let r : Matrix n n (Z ⟶ R) →+* Matrix n n (T ⟶ F.obj R) :=
      (ringMap (F := F) (O := R) z).mapMatrix
    have ha : r a = g.val := Matrix.ext fun i j => hx (.inl (i, j))
    have hb : r b = (g⁻¹).val := Matrix.ext fun i j => hx (.inr (i, j))
    have h3 : r (a * b) = r one := by
      rw [map_mul, ha, hb, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h4 : r (b * a) = r one := by
      rw [map_mul, ha, hb, map_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    obtain ⟨Z₀, e, _, he, he'⟩ := exists_eqs F (κ := (n × n) ⊕ (n × n))
      (Sum.elim (fun k => (a * b) k.1 k.2) fun k => (b * a) k.1 k.2)
      (Sum.elim (fun k => one k.1 k.2) fun k => one k.1 k.2)
    obtain ⟨z₀, hz₀⟩ := he' z (by
      rintro (⟨i, j⟩ | ⟨i, j⟩)
      · exact congrFun (congrFun h3 i) j
      · exact congrFun (congrFun h4 i) j)
    let q : Matrix n n (Z ⟶ R) →+* Matrix n n (Z₀ ⟶ R) := (RingStr.pre e).mapMatrix
    have h1 : q a * q b = 1 := by
      rw [← map_mul, ← map_one q]
      exact Matrix.ext fun i j => he (.inl (i, j))
    have h2 : q b * q a = 1 := by
      rw [← map_mul, ← map_one q]
      exact Matrix.ext fun i j => he (.inr (i, j))
    refine ⟨z₀ ≫ F.map ((ρ.equiv Z₀).symm ⟨q a, q b, h1, h2⟩), ?_⟩
    rw [hf, MulEquiv.apply_symm_apply]
    refine Units.ext (Matrix.ext fun i j => ?_)
    change z₀ ≫ F.map (e ≫ a i j) = _
    rw [F.map_comp, ← Category.assoc, hz₀]
    exact hx (.inl (i, j))
  exact ⟨⟨fun T => MulEquiv.ofBijective (MonoidHom.mk' (f T) hmul) ⟨hinj, hsurj⟩,
    fun s g i j => Category.assoc _ _ _⟩⟩

/-- ORG14LNb5gE-13379 (3:42:59) [prop] Let `R` be a commutative ring of a topos `S`. There is a
group `G = GL_n(R)` of `S`, whose points on `T` are the invertible matrices with coefficients in
`R(T)`, and for every morphism of topoi `X → S`, of inverse image `F`, the category of the
morphisms `X → B_G` over `S` is equivalent to the category of the locally free modules of rank `n`
over the ring `F(R)` of `X`, with their isomorphisms. If `S` is the classifying topos of rings and
`R` the universal ring, the data of `F` is that of a ring of `X`. -/
@[buffalo "ORG14LNb5gE-13379"]
theorem locFreeClassified [CartesianMonoidalCategory S] (hS : IsGiraudTopos S) (R : S) [RingStr R]
    (n : Type) [Fintype n] [DecidableEq n] :
    ∃ (G : S) (_ : GrpObj G), Nonempty (GLRep R n G) ∧
      ∀ {X : Type w'} [Category.{v} X] [CartesianMonoidalCategory X] [HasFiniteLimits X]
        (_ : IsGiraudTopos X) (F : S ⥤ X) [F.Monoidal] [PreservesFiniteLimits F]
        (_ : IsInverseImage S X F), Nonempty (OverInvIm F G ≌ LocFree (F.obj R) n) := by
  obtain ⟨G, hG, ⟨ρ⟩⟩ := exists_glRep R n
  refine ⟨G, hG, ⟨ρ⟩, fun {X} _ _ _ hX F _ _ hF => ?_⟩
  obtain ⟨ρ'⟩ := ρ.exists_map F
  exact ⟨(torsorsClassifiedOver F G hS hX hF).trans (locFreeEquivTorsors hX ρ').symm⟩

end Rep

end

end Buffalo.Topos.Classify
