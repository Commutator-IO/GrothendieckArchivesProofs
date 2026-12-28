/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.FlatInverseImage
public import Buffalo.CategoryTheory.ToposTorsorsBase
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Grothendieck.Attr

/-!
# Buffalo, topos theory: locally free modules in a topos and torsors under `GL_n`

Let `A` be a commutative ring of a topos `X` and `G` the group `GL_n(A)`, that is a group object
whose points on `T` are the invertible matrices with coefficients in the ring of the points of `A`
on `T` (`GLRep`). A module `M` over `A` is locally free of rank `n` if it has a basis over an object
which covers the terminal object (`IsLocFree`). The bases of `M` form a torsor under `G`, and the
category of the locally free modules of rank `n`, with their isomorphisms, is equivalent to the
category of the `G`-torsors (`locFreeEquivTorsors`).

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 3:42:59
-/

@[expose] public section

universe v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.FlatObj

noncomputable section

/-! ## Families of `n` vectors and invertible matrices -/

section Algebra

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] {n : Type} [Fintype n]

/-- The linear combination of the vectors `e i` with coefficients `a i`. -/
def lc (a : n → R) (e : n → N) : N := ∑ i, a i • e i

lemma lc_add (a b : n → R) (e : n → N) : lc (a + b) e = lc a e + lc b e := by
  simp only [lc, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma lc_smul (c : R) (a : n → R) (e : n → N) : lc (c • a) e = c • lc a e := by
  simp only [lc, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

variable [DecidableEq n]

lemma lc_single (e : n → N) (j : n) : lc (Pi.single j (1 : R)) e = e j := by
  rw [lc, Finset.sum_eq_single j (fun i _ h => by rw [Pi.single_eq_of_ne h, zero_smul])
    (fun h => (h (Finset.mem_univ j)).elim), Pi.single_eq_same, one_smul]

/-- The left action of `GL_n(R)` on the families of `n` vectors. -/
def glAct (g : GL n R) (e : n → N) : n → N := fun j => lc (fun i => (g⁻¹).val i j) e

lemma lc_act (g : GL n R) (a : n → R) (e : n → N) :
    lc a (glAct g e) = lc ((g⁻¹).val.mulVec a) e := by
  simp only [lc, glAct, Matrix.mulVec, dotProduct, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

lemma mulVec_inv (g : GL n R) (a : n → R) : (g⁻¹).val.mulVec (g.val.mulVec a) = a := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

lemma mulVec_inv' (g : GL n R) (a : n → R) : g.val.mulVec ((g⁻¹).val.mulVec a) = a := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

lemma lc_mulVec_act (g : GL n R) (a : n → R) (e : n → N) :
    lc (g.val.mulVec a) (glAct g e) = lc a e := by rw [lc_act, mulVec_inv]

lemma act_one (e : n → N) : glAct (1 : GL n R) e = e := funext fun j => by
  have h := lc_act (1 : GL n R) (Pi.single j 1) e
  rw [lc_single, inv_one, Units.val_one, Matrix.one_mulVec, lc_single] at h
  exact h

lemma act_mul (g h : GL n R) (e : n → N) :
    glAct (g * h) e = glAct g (glAct h e) := funext fun j => by
  rw [← lc_single (R := R) (glAct (g * h) e) j, ← lc_single (R := R) (glAct g (glAct h e)) j,
    lc_act,
    lc_act, lc_act, Matrix.mulVec_mulVec, mul_inv_rev, Units.val_mul]

/-- Two bases differ by a unique invertible matrix: existence. -/
lemma exists_act {e e' : n → N} (h : Function.Bijective fun a : n → R => lc a e)
    (h' : Function.Bijective fun a : n → R => lc a e') : ∃ g : GL n R, glAct g e = e' := by
  choose c hc using fun j => h.2 (e' j)
  choose d hd using fun j => h'.2 (e j)
  let B : Matrix n n R := Matrix.of fun i j => c j i
  let D : Matrix n n R := Matrix.of fun i j => d j i
  have hB : ∀ a, lc a e' = lc (B.mulVec a) e := fun a => by
    simp only [lc, Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hc j]
    simp only [lc, Finset.smul_sum, smul_smul, B, Matrix.of_apply, mul_comm]
  have hD : ∀ a, lc a e = lc (D.mulVec a) e' := fun a => by
    simp only [lc, Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hd j]
    simp only [lc, Finset.smul_sum, smul_smul, D, Matrix.of_apply, mul_comm]
  have h1 : B * D = 1 := Matrix.ext_of_mulVec_single fun j => h.1 (by
    change lc _ e = lc _ e
    rw [← Matrix.mulVec_mulVec, ← hB, ← hD, Matrix.one_mulVec])
  have h2 : D * B = 1 := Matrix.ext_of_mulVec_single fun j => h'.1 (by
    change lc _ e' = lc _ e'
    rw [← Matrix.mulVec_mulVec, ← hD, ← hB, Matrix.one_mulVec])
  refine ⟨⟨D, B, h2, h1⟩, funext fun j => ?_⟩
  rw [← lc_single (R := R) (glAct _ e) j, lc_act]
  exact (hB _).symm.trans (lc_single e' j)

/-- Two bases differ by a unique invertible matrix: uniqueness. -/
lemma act_free {e : n → N} (h : Function.Bijective fun a : n → R => lc a e) {g : GL n R}
    (hg : glAct g e = e) : g = 1 := by
  refine inv_eq_one.1 (Units.ext (Matrix.ext_of_mulVec_single fun j => h.1 ?_))
  change lc _ e = lc _ e
  rw [← lc_act, hg, Units.val_one, Matrix.one_mulVec]

lemma act_bijective {e : n → N} (h : Function.Bijective fun a : n → R => lc a e) (g : GL n R) :
    Function.Bijective fun a : n → R => lc a (glAct g e) := by
  have h1 : (fun a : n → R => lc a (glAct g e)) =
      (fun a : n → R => lc a e) ∘ fun a => (g⁻¹).val.mulVec a := funext fun a => lc_act g a e
  rw [h1]
  exact h.comp ⟨Function.LeftInverse.injective (mulVec_inv' g),
    Function.RightInverse.surjective (mulVec_inv g)⟩

end Algebra

/-! ## The powers of an object -/

section Power

variable {X : Type w} [Category.{v} X] [HasFiniteLimits X] {n : Type} [Finite n]

/-- The power `Y^n`. -/
abbrev pow (n : Type) [Finite n] (Y : X) : X := ∏ᶜ fun _ : n => Y

/-- The coordinates of a point of `Y^n`. -/
abbrev co {Y T : X} (x : T ⟶ pow n Y) (i : n) : T ⟶ Y := x ≫ Pi.π (fun _ : n => Y) i

lemma exists_co {Y T : X} (a : n → (T ⟶ Y)) :
    ∃ x : T ⟶ ∏ᶜ fun _ : n => Y, ∀ i, x ≫ Pi.π (fun _ : n => Y) i = a i :=
  ⟨Pi.lift a, fun _ => limit.lift_π _ _⟩

lemma co_inj {Y T : X} {x y : T ⟶ pow n Y} (h : co x = co y) : x = y :=
  Pi.hom_ext _ _ fun i => congrFun h i

end Power

/-! ## Bases of a module of a topos -/

variable {X : Type w} [Category.{v} X] {A M N : X}

attribute [local instance] RingStr.ring AbStr.grp ModStr.mod

variable [RingStr A] [AbStr M] [ModStr A M] [AbStr N] [ModStr A N]
  {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma comp_lc {T T' : X} (s : T' ⟶ T) (a : n → (T ⟶ A)) (e : n → (T ⟶ M)) :
    s ≫ lc a e = lc (fun i => s ≫ a i) fun i => s ≫ e i :=
  (map_sum (AbStr.pre (M := M) s) _ _).trans
    (Finset.sum_congr rfl fun _ _ => ModStr.comp_smul s _ _)

variable (A) in
/-- A family of `n` points of `M` on `T` is a basis of `M` over `T` if every point of `M`, on an
object over `T`, is in a unique way a linear combination of these points. -/
def IsFreeBasis {T : X} (e : n → (T ⟶ M)) : Prop :=
  ∀ {T' : X} (s : T' ⟶ T), Function.Bijective fun a : n → (T' ⟶ A) => lc a fun i => s ≫ e i

omit [DecidableEq n] in
lemma IsFreeBasis.comp {T T' : X} {e : n → (T ⟶ M)} (h : IsFreeBasis A e) (s : T' ⟶ T) :
    IsFreeBasis A fun i => s ≫ e i := fun s' => by
  have h1 := h (s' ≫ s)
  simp only [Category.assoc] at h1
  exact h1

omit [DecidableEq n] in
lemma IsFreeBasis.bij {T : X} {e : n → (T ⟶ M)} (h : IsFreeBasis A e) :
    Function.Bijective fun a : n → (T ⟶ A) => lc a e := by
  have h1 := h (𝟙 T)
  simp only [Category.id_comp] at h1
  exact h1

variable (M N) in
/-- A morphism of modules. -/
structure IsLin (A : X) {M N : X} [RingStr A] [AbStr M] [ModStr A M] [AbStr N] [ModStr A N]
    (h : M ⟶ N) : Prop where
  add : ∀ {T : X} (x y : T ⟶ M), (x + y) ≫ h = x ≫ h + y ≫ h
  smul : ∀ {T : X} (a : T ⟶ A) (x : T ⟶ M), (a • x) ≫ h = a • (x ≫ h)

omit [DecidableEq n] in
lemma IsLin.lc {h : M ⟶ N} (hh : IsLin A h) {T : X} (a : n → (T ⟶ A)) (e : n → (T ⟶ M)) :
    lc a e ≫ h = lc a fun i => e i ≫ h :=
  (map_sum (AddMonoidHom.mk' (fun x : T ⟶ M => x ≫ h) hh.add) _ _).trans
    (Finset.sum_congr rfl fun _ _ => hh.smul _ _)

omit [DecidableEq n] in
lemma IsFreeBasis.map {h : M ⟶ N} (hh : IsLin A h) [IsIso h] {T : X} {e : n → (T ⟶ M)}
    (he : IsFreeBasis A e) : IsFreeBasis A fun i => e i ≫ h := fun {T'} s => by
  have h1 : (fun a : n → (T' ⟶ A) => Classify.lc a fun i => s ≫ e i ≫ h) =
      (fun x => x ≫ h) ∘ fun a : n → (T' ⟶ A) => Classify.lc a fun i => s ≫ e i :=
    funext fun a => by
      simp only [Function.comp_apply, hh.lc, Category.assoc]
  rw [h1]
  exact Function.Bijective.comp ⟨fun x y hxy => (cancel_mono h).1 hxy,
    fun y => ⟨y ≫ inv h, by simp⟩⟩ (he s)

omit [DecidableEq n] in
lemma IsFreeBasis.of_local (hX : IsGiraudTopos X) {T T₀ : X} {e : n → (T ⟶ M)} (k : T₀ ⟶ T) [Epi k]
    (h : IsFreeBasis A fun i => k ≫ e i) : IsFreeBasis A e := fun {S} s => by
  obtain ⟨S', l, t, _, hl⟩ := exists_epi_lift hX k s
  have h1 := h t
  have e1 : (fun i => t ≫ k ≫ e i) = fun i => l ≫ s ≫ e i := funext fun i => by
    rw [← reassoc_of% hl]
  rw [e1] at h1
  constructor
  · intro a b hab
    have h2 : (fun i => l ≫ a i) = fun i => l ≫ b i := h1.1 (by
      change lc _ _ = lc _ _
      rw [← comp_lc, ← comp_lc]
      exact congrArg (l ≫ ·) hab)
    exact funext fun i => (cancel_epi l).1 (congrFun h2 i)
  · intro m
    obtain ⟨a, ha⟩ := h1.2 (l ≫ m)
    have h3 : ∀ i, ∃ b : S ⟶ A, l ≫ b = a i := fun i => exists_descend hX l (a i)
      fun {P} u w huw => by
        have h4 : (fun i => u ≫ a i) = fun i => w ≫ a i := (h (u ≫ t)).1 (by
          have e2 : ∀ u : P ⟶ S', (fun i => (u ≫ t) ≫ k ≫ e i) = fun i => u ≫ l ≫ s ≫ e i :=
            fun u => funext fun i => by rw [Category.assoc, ← reassoc_of% hl]
          have e3 : (fun i => u ≫ l ≫ s ≫ e i) = fun i => w ≫ l ≫ s ≫ e i := funext fun i => by
            rw [reassoc_of% huw]
          change lc _ _ = lc _ _
          rw [e2, ← comp_lc]
          refine (congrArg (u ≫ ·) ha).trans ?_
          rw [e3, ← comp_lc]
          refine Eq.trans ?_ (congrArg (w ≫ ·) ha).symm
          rw [reassoc_of% huw])
        exact congrFun h4 i
    choose b hb using h3
    refine ⟨b, (cancel_epi l).1 ?_⟩
    change l ≫ lc b _ = _
    rw [comp_lc]
    simp only [hb]
    exact ha

/-! ## The group `GL_n(A)` -/

variable [CartesianMonoidalCategory X]

variable (A n) in
/-- The group `G` represents `T ↦ GL_n(A(T))`. -/
structure GLRep (G : X) [GrpObj G] where
  /-- The matrix of a point of `G`. -/
  equiv : ∀ T : X, (T ⟶ G) ≃* GL n (T ⟶ A)
  comp : ∀ {T T' : X} (s : T' ⟶ T) (g : T ⟶ G) (i j : n),
    (equiv T' (s ≫ g)).val i j = s ≫ (equiv T g).val i j

variable {G : X} [GrpObj G] (ρ : GLRep A n G)

lemma comp_act {T T' : X} (s : T' ⟶ T) (g : T ⟶ G) (e : n → (T ⟶ M)) (j : n) :
    s ≫ glAct (ρ.equiv T g) e j = glAct (ρ.equiv T' (s ≫ g)) (fun i => s ≫ e i) j := by
  rw [glAct, glAct, comp_lc]
  congr 1
  funext i
  rw [← map_inv, ← map_inv, ← GrpObj.comp_inv, ρ.comp]

/-- The torsor `P`, with the points `fr i`, is the torsor of the bases of the module `M`. -/
structure IsFrame (P : ActObj G) (fr : n → (P.A ⟶ M)) : Prop where
  basis : IsFreeBasis A fr
  smul : ∀ {T : X} (g : T ⟶ G) (p : T ⟶ P.A) (i : n),
    sm P g p ≫ fr i = glAct (ρ.equiv T g) (fun j => p ≫ fr j) i

variable {ρ}

/-- A basis over `T` is given by a unique point of the torsor of bases: uniqueness. -/
lemma IsFrame.ext {P : ActObj G} (hP : IsTorsor P) {fr : n → (P.A ⟶ M)} (h : IsFrame ρ P fr)
    {T : X} {p q : T ⟶ P.A} (hpq : ∀ i, p ≫ fr i = q ≫ fr i) : p = q := by
  obtain ⟨g, rfl⟩ := hP.trans p q
  have h1 : glAct (ρ.equiv T g) (fun j => p ≫ fr j) = fun j => p ≫ fr j := funext fun i =>
    (h.smul g p i).symm.trans (hpq i).symm
  have h2 := act_free (h.basis p) h1
  rw [(map_eq_one_iff (ρ.equiv T) (ρ.equiv T).injective).1 h2, one_sm]

/-- A basis over `T` is given by a unique point of the torsor of bases: existence. -/
lemma IsFrame.exists_point (hX : IsGiraudTopos X) {P : ActObj G} (hP : IsTorsor P)
    {fr : n → (P.A ⟶ M)} (h : IsFrame ρ P fr) {T : X} {e : n → (T ⟶ M)} (he : IsFreeBasis A e) :
    ∃ p : T ⟶ P.A, ∀ i, p ≫ fr i = e i := by
  have := hP.epi
  obtain ⟨T', k, q, _, -⟩ := exists_epi_lift hX (toUnit P.A) (toUnit T)
  obtain ⟨g, hg⟩ := exists_act (h.basis q) (he k)
  obtain ⟨g, rfl⟩ := (ρ.equiv T').surjective g
  have h1 : ∀ i, sm P g q ≫ fr i = k ≫ e i := fun i => (h.smul g q i).trans (congrFun hg i)
  obtain ⟨p, hp⟩ := exists_descend hX k (sm P g q) fun a b hab => h.ext hP fun i => by
    rw [Category.assoc, Category.assoc, h1, reassoc_of% hab]
  exact ⟨p, fun i => (cancel_epi k).1 (by rw [reassoc_of% hp, h1])⟩

/-! ## The standard representation and the contracted product -/

variable [HasFiniteLimits X]

variable (ρ) in
/-- The morphism `(g, x) ↦ g x`, from `G × A^n` to `A^n`. -/
def stdMap : G ⊗ pow n A ⟶ pow n A := Pi.lift fun i =>
  ((ρ.equiv _ (fst G (pow n A))).val.mulVec (co (snd G (pow n A)))) i

lemma pt_stdMap {T : X} (g : T ⟶ G) (x : T ⟶ pow n A) :
    co (lift g x ≫ stdMap ρ) = (ρ.equiv T g).val.mulVec (co x) := funext fun i => by
  have h1 : stdMap ρ ≫ Pi.π (fun _ : n => A) i =
      ((ρ.equiv _ (fst G (pow n A))).val.mulVec (co (snd G (pow n A)))) i := limit.lift_π _ _
  rw [co, Category.assoc, h1]
  refine (map_sum (AddMonoidHom.mk' (fun a : G ⊗ pow n A ⟶ A => lift g x ≫ a)
    (RingStr.comp_add _)) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  refine (RingStr.comp_mul (lift g x) _ _).trans ?_
  rw [← ρ.comp, lift_fst, lift_snd_assoc]

variable (ρ) in
/-- The module `A^n`, with the action of `GL_n(A)`. -/
def stdAct : ActObj G :=
  ActObj.ofPoints (pow n A) (stdMap ρ)
    (fun x => co_inj (by
      rw [pt_stdMap, map_one, Units.val_one, Matrix.one_mulVec]))
    (fun s t x => co_inj (by
      rw [pt_stdMap, pt_stdMap, pt_stdMap, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]))

/-- The coordinates of a point of `A^n`. -/
def cs {T : X} (x : T ⟶ (stdAct ρ).A) : n → (T ⟶ A) := co (Y := A) x

lemma cs_inj {T : X} {x y : T ⟶ (stdAct ρ).A} (h : cs x = cs y) : x = y := co_inj h

lemma exists_cs {T : X} (a : n → (T ⟶ A)) : ∃ x : T ⟶ (stdAct ρ).A, cs x = a := by
  obtain ⟨x, hx⟩ := exists_co a
  exact ⟨x, funext hx⟩

lemma cs_sm {T : X} (g : T ⟶ G) (x : T ⟶ (stdAct ρ).A) :
    cs (sm (stdAct ρ) g x) = (ρ.equiv T g).val.mulVec (cs x) := pt_stdMap g x

/-- The point `∑ aᵢ eᵢ`, for a basis `e` and `a` in `A^n`. -/
def frMap {P : ActObj G} (fr : n → (P.A ⟶ M)) : P.A ⊗ (stdAct ρ).A ⟶ M :=
  lc (cs (snd P.A (stdAct ρ).A)) fun i => fst P.A (stdAct ρ).A ≫ fr i

lemma pt_frMap {P : ActObj G} (fr : n → (P.A ⟶ M)) {T : X} (p : T ⟶ P.A)
    (x : T ⟶ (stdAct ρ).A) : lift p x ≫ frMap fr = lc (cs x) fun i => p ≫ fr i := by
  rw [frMap, comp_lc]
  have h1 : (fun i => lift p x ≫ cs (snd P.A (stdAct ρ).A) i) = cs x := funext fun i =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Pi.π (fun _ : n => A) i) (lift_snd p x))
  rw [h1]
  simp only [lift_fst_assoc]

/-- A locally free module is the contracted product of the torsor of its bases and of `A^n`. -/
theorem IsFrame.isTwist (hX : IsGiraudTopos X) {P : ActObj G} (hP : IsTorsor P)
    {fr : n → (P.A ⟶ M)} (h : IsFrame ρ P fr) : IsTwist P (stdAct ρ) M (frMap fr) where
  epi := ⟨fun u v huv => by
    have := hP.epi
    refine eq_of_local hX (toUnit P.A) (toUnit M) fun k k' _ => ?_
    obtain ⟨a, ha⟩ := (h.basis k').2 k
    obtain ⟨x, rfl⟩ := exists_cs (ρ := ρ) a
    have h1 := (pt_frMap fr k' x).trans ha
    rw [← h1, Category.assoc, Category.assoc]
    exact congrArg (lift k' x ≫ ·) huv⟩
  rel {T} p p' a a' := by
    have h0 : ∀ g : T ⟶ G, (fun i => sm P g p ≫ fr i) =
      glAct (ρ.equiv T g) fun i => p ≫ fr i := fun g => funext (h.smul g p)
    constructor
    · intro haa
      obtain ⟨g, rfl⟩ := hP.trans p p'
      refine ⟨g, rfl, cs_inj ?_⟩
      have h1 := (pt_frMap fr p a).symm.trans (haa.trans (pt_frMap fr (sm P g p) a'))
      rw [h0, lc_act] at h1
      rw [cs_sm, (h.basis p).1 h1, mulVec_inv']
    · rintro ⟨g, rfl, rfl⟩
      refine (pt_frMap fr p a).trans (Eq.trans ?_ (pt_frMap fr _ _).symm)
      rw [h0, cs_sm, lc_mulVec_act]

/-- An equivariant morphism of the torsors of bases comes from a morphism of modules. -/
theorem IsFrame.exists_lin (hX : IsGiraudTopos X) {P Q : ActObj G} (hP : IsTorsor P)
    (hQ : IsTorsor Q) {fr : n → (P.A ⟶ M)} (h : IsFrame ρ P fr) {fr' : n → (Q.A ⟶ N)}
    (h' : IsFrame ρ Q fr') (φ : P ⟶ Q) :
    ∃ t : M ⟶ N, IsLin A t ∧ IsIso t ∧ ∀ i, fr i ≫ t = φ.f ≫ fr' i := by
  have key : ∀ {M N : X} [AbStr M] [ModStr A M] [AbStr N] [ModStr A N] {P Q : ActObj G}
      (_ : IsTorsor P) (_ : IsTorsor Q) {fr : n → (P.A ⟶ M)} (_ : IsFrame ρ P fr)
      {fr' : n → (Q.A ⟶ N)} (_ : IsFrame ρ Q fr') (φ : P ⟶ Q), ∃ t : M ⟶ N,
      ∀ {T : X} (p : T ⟶ P.A) (a : n → (T ⟶ A)),
        lc a (fun i => p ≫ fr i) ≫ t = lc a fun i => (p ≫ φ.f) ≫ fr' i :=
    by
      intro M N _ _ _ _ P Q hP hQ fr h fr' h' φ
      obtain ⟨t, ht⟩ := (h.isTwist hX hP).exists_map hX (h'.isTwist hX hQ) φ (𝟙 _)
      refine ⟨t, fun {T} p a => ?_⟩
      obtain ⟨x, rfl⟩ := exists_cs (ρ := ρ) a
      have h1 := ht p x
      rw [comp_id_f] at h1
      exact (congrArg (· ≫ t) (pt_frMap fr p x)).symm.trans (h1.trans (pt_frMap fr' _ x))
  obtain ⟨t, ht⟩ := key hP hQ h h' φ
  have := isIso_of_isTorsor hX hP hQ φ
  obtain ⟨t', ht'⟩ := key hQ hP h' h (inv φ)
  have hφ : φ.f ≫ (inv φ).f = 𝟙 _ := congrArg Monad.Algebra.Hom.f (IsIso.hom_inv_id φ)
  have hφ' : (inv φ).f ≫ φ.f = 𝟙 _ := congrArg Monad.Algebra.Hom.f (IsIso.inv_hom_id φ)
  have ee := hP.epi
  refine ⟨t, ⟨fun {T} x y => ?_, fun {T} a x => ?_⟩, ⟨t', ?_, ?_⟩, fun i => ?_⟩
  · refine eq_of_local hX (toUnit P.A) (toUnit T) fun k p _ => ?_
    obtain ⟨a, ha⟩ := (h.basis p).2 (k ≫ x)
    obtain ⟨b, hb⟩ := (h.basis p).2 (k ≫ y)
    replace ha : lc a _ = k ≫ x := ha
    replace hb : lc b _ = k ≫ y := hb
    rw [← Category.assoc, AbStr.comp_add, AbStr.comp_add, ← Category.assoc, ← Category.assoc,
      ← ha, ← hb, ← lc_add, ht, ht, ht, lc_add]
  · refine eq_of_local hX (toUnit P.A) (toUnit T) fun k p _ => ?_
    obtain ⟨b, hb⟩ := (h.basis p).2 (k ≫ x)
    replace hb : lc b _ = k ≫ x := hb
    rw [← Category.assoc, ModStr.comp_smul, ModStr.comp_smul, ← Category.assoc, ← hb, ← lc_smul,
      ht, ht, lc_smul]
  · refine eq_of_local hX (toUnit P.A) (toUnit M) fun k p _ => ?_
    obtain ⟨b, hb⟩ := (h.basis p).2 k
    replace hb : lc b _ = k := hb
    rw [Category.comp_id, ← hb, ← Category.assoc, ht, ht', Category.assoc, hφ, Category.comp_id]
  · have := hQ.epi
    refine eq_of_local hX (toUnit Q.A) (toUnit N) fun k p _ => ?_
    obtain ⟨b, hb⟩ := (h'.basis p).2 k
    replace hb : lc b _ = k := hb
    rw [Category.comp_id, ← hb, ← Category.assoc, ht', ht, Category.assoc, hφ', Category.comp_id]
  · have h1 := ht (𝟙 P.A) (Pi.single i 1)
    rw [lc_single, lc_single] at h1
    simpa only [Category.id_comp] using h1

end

end Buffalo.Topos.Classify
