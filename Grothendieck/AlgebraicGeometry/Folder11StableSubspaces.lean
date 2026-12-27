/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder11Poincare
import Grothendieck.Attr

/-!
# Folder 11 (page 39): stable systems of subspaces of the `H^*(X^n)`

Page 39: for every `n ≥ 1` let `A_n ⊂ H^*(X^n)` be stable under the symmetric group. Equivalent:

(i) a) for `u ∈ A_{n+m} ⊂ H^*(X^n × X^m)` and `x ∈ A_n`, `u(x) ∈ A_m` (the page writes
`H^*(X^m)`); b) `x ⊠ y ∈ A_{n+m}` for `x ∈ A_n`, `y ∈ A_m`, and `1 ∈ A_n`; c) the graph of each
surjection `[1, n+1] → [1, n]` (a map `X^n → X^{n+1}`) lies in `A_{2n+1}`, and the same for the
injections `[1, n] → [1, n+1]`;

(ii) the `A_n` are subalgebras, stable under inverse images [and direct images] by the projections
`X^{n+1} → X^n` and under direct images by the injections `X^n → X^{n+1}`;

and these conditions imply stability under inverse and direct images by every simplicial map, and
that the graphs lie in the `A`. (iii) The `A_{n+m}`, read as sets of maps `H^*(X^n) → H^*(X^m)`,
are stable under composition (`n, m ≥ 0`), contain the identities, are stable under `⊠`, and
contain the inverse and direct images by the simplicial maps.

In Lean `I ↦ A(I)` is a bivariant theory on the powers `X^I`, `I` finite non-empty (`NEFinᵒᵖ`,
page 37, no final object), and `S` a sub-functor (`Sub`: subgroups `S(I) ∋ 1`). Each statement is
compared with the stability of page 20, `Sub.Stable` (stable under `f^*`, `f_*` and products).

## Main results

* `NEFin.hom_induction`: every map of finite non-empty sets is a composite of bijections, of
  surjections `[1, n+2] → [1, n+1]` and of injections `[1, n+1] → [1, n+2]`.
* `stable_iff_condI`, `stable_iff_condII`, `stable_iff_condIII` (page 39): for `S` stable under
  the symmetric groups (`IsoStable`), (i), (ii) and (iii) are each equivalent to `S.Stable`
  (condition (iv) of the issue); (iii) does not need `IsoStable`.
* `stable_simplicial` (page 39): the consequences listed after (ii).
* `condIIIPos_not_stable`: (iii) needs its cases `n = 0`, `m = 0`; restricted to `n, m ≥ 1` it
  does not imply stability (constant theory `ℚ`, `S = ℤ` on `X¹`, everything on the products).

## Differences with the page

* « stable par gpe sym. » is read as: stable under `σ^*` and `σ_*` for the bijections `σ`
  (`IsoStable`); in cohomology `σ_* = (σ⁻¹)^*`, which an abstract bivariant theory need not
  satisfy. Every object `I` is allowed, not only `[1, n]`; under `IsoStable` this is the same.
* The page reads « ss-algèbre » (uncertain; Book II « ss-vectoriel »): `S(I)` is only asked to be
  a subgroup containing `1`, the weaker hypothesis; (ii) asks for subalgebras.
* (iii) is stated « `n, m ≥ 0` »; `X^0` is not an object of `NEFinᵒᵖ` (page 37). Its cases with
  `n = 0` or `m = 0` are written out (`CondIII`): an `x ∈ A_m` is the map `H^*(X^0) → H^*(X^m)`,
  `1 ↦ x`, its composite with `u` is `u(x)`, and its `⊠` with `y` is `x ⊠ y`. Without them the
  equivalence fails (`condIIIPos_not_stable`).

## References

* A. Grothendieck, cote 11, p. 39
-/

@[expose] public section

namespace Grothendieck.Folder11.Signed

open CategoryTheory Opposite
open _root_.Folder11.Correspondences (Bivariant)
open BinaryProducts

attribute [local instance] NEFin.fintype NEFin.nonempty

namespace NEFin

/-- `[1, n + 1]`, the exponent of `X^{n+1}`. -/
def fin (n : ℕ) : NEFin := ⟨Fin (n + 1)⟩

/-- A map of the underlying sets, as a morphism of `NEFin`. -/
def map {I J : NEFin} (f : I.carrier → J.carrier) : I ⟶ J := f

/-- **Generation of the maps of finite non-empty sets**: a property of maps closed under
composition, true for the bijections, the surjections `[1, n+2] → [1, n+1]` and the injections
`[1, n+1] → [1, n+2]`, is true for all maps. -/
theorem hom_induction (Q : ∀ {I J : NEFin}, (I ⟶ J) → Prop)
    (hcomp : ∀ {I J K : NEFin} (f : I ⟶ J) (g : J ⟶ K), Q f → Q g → Q (f ≫ g))
    (hiso : ∀ {I J : NEFin} (e : I.carrier ≃ J.carrier), Q (I := I) (J := J) e)
    (hsurj : ∀ (n : ℕ) (s : Fin (n + 1 + 1) → Fin (n + 1)), s.Surjective →
      Q (I := fin (n + 1)) (J := fin n) s)
    (hinj : ∀ (n : ℕ) (j : Fin (n + 1) → Fin (n + 1 + 1)), j.Injective →
      Q (I := fin n) (J := fin (n + 1)) j)
    {I J : NEFin} (φ : I ⟶ J) : Q φ := by
  classical
  have hbij : ∀ {I J : NEFin} (f : I ⟶ J), Function.Bijective f → Q f :=
    fun f hf => hiso (Equiv.ofBijective f hf)
  have esurj : ∀ {I J : NEFin} (s : I ⟶ J), Function.Surjective s →
      Fintype.card I.carrier = Fintype.card J.carrier + 1 → Q s := by
    intro I J s hs hc
    have hpos : 0 < Fintype.card J.carrier := Fintype.card_pos
    let eI := Fintype.equivFinOfCardEq
      (show Fintype.card I.carrier = Fintype.card J.carrier - 1 + 1 + 1 by omega)
    let eJ := Fintype.equivFinOfCardEq
      (show Fintype.card J.carrier = Fintype.card J.carrier - 1 + 1 by omega)
    have h : s = map (J := fin (Fintype.card J.carrier - 1 + 1)) eI ≫
        map (I := fin (Fintype.card J.carrier - 1 + 1)) (J := fin (Fintype.card J.carrier - 1))
          (eJ ∘ s ∘ eI.symm) ≫ map (I := fin (Fintype.card J.carrier - 1)) eJ.symm := by
      funext i
      change s i = eJ.symm (eJ (s (eI.symm (eI i))))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [h]
    exact hcomp _ _ (hiso (I := I) (J := fin (Fintype.card J.carrier - 1 + 1)) eI) (hcomp _ _
      (hsurj _ _ (eJ.surjective.comp (hs.comp eI.symm.surjective)))
      (hiso (I := fin (Fintype.card J.carrier - 1)) (J := J) eJ.symm))
  have einj : ∀ {I J : NEFin} (j : I ⟶ J), Function.Injective j →
      Fintype.card J.carrier = Fintype.card I.carrier + 1 → Q j := by
    intro I J j hj hc
    have hpos : 0 < Fintype.card I.carrier := Fintype.card_pos
    let eI := Fintype.equivFinOfCardEq
      (show Fintype.card I.carrier = Fintype.card I.carrier - 1 + 1 by omega)
    let eJ := Fintype.equivFinOfCardEq
      (show Fintype.card J.carrier = Fintype.card I.carrier - 1 + 1 + 1 by omega)
    have h : j = map (J := fin (Fintype.card I.carrier - 1)) eI ≫
        map (I := fin (Fintype.card I.carrier - 1)) (J := fin (Fintype.card I.carrier - 1 + 1))
          (eJ ∘ j ∘ eI.symm) ≫ map (I := fin (Fintype.card I.carrier - 1 + 1)) eJ.symm := by
      funext i
      change j i = eJ.symm (eJ (j (eI.symm (eI i))))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [h]
    exact hcomp _ _ (hiso (I := I) (J := fin (Fintype.card I.carrier - 1)) eI) (hcomp _ _
      (hinj _ _ (eJ.injective.comp (hj.comp eI.symm.injective)))
      (hiso (I := fin (Fintype.card I.carrier - 1 + 1)) (J := J) eJ.symm))
  have hinjAll : ∀ (n : ℕ) {K J : NEFin} (ι : K ⟶ J), Function.Injective ι →
      Fintype.card J.carrier = Fintype.card K.carrier + n → Q ι := by
    intro n
    induction n with
    | zero =>
      intro K J ι hι hc
      exact hbij ι ((Fintype.bijective_iff_injective_and_card ι).2 ⟨hι, by omega⟩)
    | succ n ih =>
      intro K J ι hι hc
      obtain ⟨j, hj⟩ : ∃ j, j ∉ Set.range ι := by
        by_contra! h
        have := Fintype.card_of_bijective (f := ι) ⟨hι, fun j => h j⟩
        omega
      let J' : NEFin := @NEFin.mk {x : J.carrier | x ≠ j} inferInstance
        ⟨⟨ι (Classical.arbitrary _), fun h => hj ⟨_, h⟩⟩⟩
      let ι' : K ⟶ J' := fun k => ⟨ι k, fun h => hj ⟨k, h⟩⟩
      let incl : J' ⟶ J := Subtype.val
      have hcard : Fintype.card J.carrier = Fintype.card J'.carrier + 1 := by
        have h1 := @Set.card_ne_eq J.carrier _ j J'.fintype
        have hpos : 0 < Fintype.card J.carrier := Fintype.card_pos
        change Fintype.card J.carrier = Fintype.card {x : J.carrier | x ≠ j} + 1
        omega
      have hι' : Function.Injective ι' := fun a b h => hι (congrArg Subtype.val h)
      have h1 : ι = ι' ≫ incl := rfl
      rw [h1]
      exact hcomp _ _ (ih ι' hι' (by omega)) (einj incl Subtype.val_injective hcard)
  have hsurjAll : ∀ (n : ℕ) {I K : NEFin} (s : I ⟶ K), Function.Surjective s →
      Fintype.card I.carrier = Fintype.card K.carrier + n → Q s := by
    intro n
    induction n with
    | zero =>
      intro I K s hs hc
      exact hbij s ((Fintype.bijective_iff_surjective_and_card s).2 ⟨hs, by omega⟩)
    | succ n ih =>
      intro I K s hs hc
      obtain ⟨x, y, hxy, hsxy⟩ : ∃ x y, x ≠ y ∧ s x = s y := by
        by_contra! h
        have := Fintype.card_of_bijective (f := s)
          ⟨fun a b hab => by_contra fun hne => h a b hne hab, hs⟩
        omega
      let I' : NEFin := @NEFin.mk {i : I.carrier | i ≠ y} inferInstance ⟨⟨x, hxy⟩⟩
      let r : I ⟶ I' := fun i => if h : i = y then ⟨x, hxy⟩ else ⟨i, h⟩
      let s' : I' ⟶ K := fun i => s i
      have hr : Function.Surjective r := fun i => ⟨i, dite_eq_right i.property⟩
      have hs' : Function.Surjective s' := fun k => by
        obtain ⟨i, rfl⟩ := hs k
        by_cases h : i = y
        · subst h
          exact ⟨⟨x, hxy⟩, hsxy⟩
        · exact ⟨⟨i, h⟩, rfl⟩
      have h1 : s = r ≫ s' := by
        funext i
        change s i = s' (r i)
        by_cases h : i = y
        · subst h
          change s i = s' (dite (i = i) _ _)
          rw [dite_eq_left rfl]
          exact hsxy.symm
        · change s i = s' (dite (i = y) _ _)
          rw [dite_eq_right h]
      have hcard : Fintype.card I.carrier = Fintype.card I'.carrier + 1 := by
        have h2 := @Set.card_ne_eq I.carrier _ y I'.fintype
        have hpos : 0 < Fintype.card I.carrier := Fintype.card_pos
        change Fintype.card I.carrier = Fintype.card {i : I.carrier | i ≠ y} + 1
        omega
      rw [h1]
      exact hcomp _ _ (esurj r hr hcard) (ih s' hs' (by omega))
  let K : NEFin := @NEFin.mk (Set.range φ) inferInstance
    ⟨⟨φ (Classical.arbitrary _), _, rfl⟩⟩
  let φ' : I ⟶ K := fun i => ⟨φ i, i, rfl⟩
  let ι : K ⟶ J := Subtype.val
  have hφ' : Function.Surjective φ' := fun ⟨_, i, h⟩ => ⟨i, Subtype.ext h⟩
  have h1 := Fintype.card_le_of_surjective φ' hφ'
  have h2 := Fintype.card_le_of_injective ι Subtype.val_injective
  have h : φ = φ' ≫ ι := rfl
  rw [h]
  exact hcomp _ _ (hsurjAll (Fintype.card I.carrier - Fintype.card K.carrier) φ' hφ' (by omega))
    (hinjAll (Fintype.card J.carrier - Fintype.card K.carrier) ι Subtype.val_injective (by omega))

end NEFin

open NEFin

variable {A : Bivariant NEFinᵒᵖ} (S : A.Sub)

/-- `S` is stable under the symmetric groups: under `σ^*` and `σ_*` for every bijection `σ`. -/
def IsoStable : Prop :=
  ∀ {I J : NEFin} (e : I.carrier ≃ J.carrier),
    (∀ x ∈ S.carrier (op J), A.push (map (I := I) (J := J) e).op x ∈ S.carrier (op I)) ∧
      ∀ y ∈ S.carrier (op I), A.pull (map (I := I) (J := J) e).op y ∈ S.carrier (op J)

variable {S}

/-- Direct images by all maps, from the bijections, the diagonals and the projections. -/
theorem push_closed (hS : IsoStable S)
    (hdiag : ∀ (n : ℕ) (s : Fin (n + 1 + 1) → Fin (n + 1)), s.Surjective →
      ∀ x ∈ S.carrier (op (fin n)),
        A.push (map (I := fin (n + 1)) (J := fin n) s).op x ∈ S.carrier (op (fin (n + 1))))
    (hproj : ∀ (n : ℕ) (j : Fin (n + 1) → Fin (n + 1 + 1)), j.Injective →
      ∀ x ∈ S.carrier (op (fin (n + 1))),
        A.push (map (I := fin n) (J := fin (n + 1)) j).op x ∈ S.carrier (op (fin n)))
    {X Y : NEFinᵒᵖ} (f : X ⟶ Y) (x : A.obj X) (hx : x ∈ S.carrier X) :
    A.push f x ∈ S.carrier Y :=
  hom_induction (fun {I J} (φ : I ⟶ J) => ∀ x ∈ S.carrier (op J), A.push φ.op x ∈ S.carrier (op I))
    (fun f g hf hg x hx => by
      rw [op_comp, A.push_comp]
      exact hf _ (hg x hx))
    (fun e => (hS e).1) hdiag hproj f.unop x hx

/-- Inverse images by all maps, from the bijections, the diagonals and the projections. -/
theorem pull_closed (hS : IsoStable S)
    (hdiag : ∀ (n : ℕ) (s : Fin (n + 1 + 1) → Fin (n + 1)), s.Surjective →
      ∀ y ∈ S.carrier (op (fin (n + 1))),
        A.pull (map (I := fin (n + 1)) (J := fin n) s).op y ∈ S.carrier (op (fin n)))
    (hproj : ∀ (n : ℕ) (j : Fin (n + 1) → Fin (n + 1 + 1)), j.Injective →
      ∀ y ∈ S.carrier (op (fin n)),
        A.pull (map (I := fin n) (J := fin (n + 1)) j).op y ∈ S.carrier (op (fin (n + 1))))
    {X Y : NEFinᵒᵖ} (f : X ⟶ Y) (y : A.obj Y) (hy : y ∈ S.carrier Y) :
    A.pull f y ∈ S.carrier X :=
  hom_induction (fun {I J} (φ : I ⟶ J) => ∀ y ∈ S.carrier (op I), A.pull φ.op y ∈ S.carrier (op J))
    (fun f g hf hg y hy => by
      rw [op_comp, A.pull_comp]
      exact hg _ (hf y hy))
    (fun e => (hS e).2) hdiag hproj f.unop y hy

variable (S)

/-- Condition (i) of page 39. -/
def CondI : Prop :=
  (∀ {X Y : NEFinᵒᵖ} u x, u ∈ S.carrier (X ⊗ Y) → x ∈ S.carrier X → act A u x ∈ S.carrier Y) ∧
    (∀ {X Y : NEFinᵒᵖ} x y, x ∈ S.carrier X → y ∈ S.carrier Y →
      box A x y ∈ S.carrier (X ⊗ Y)) ∧
    (∀ (n : ℕ) (s : Fin (n + 1 + 1) → Fin (n + 1)), s.Surjective →
      graphClass A (map (I := fin (n + 1)) (J := fin n) s).op ∈ S.carrier _) ∧
    ∀ (n : ℕ) (j : Fin (n + 1) → Fin (n + 1 + 1)), j.Injective →
      graphClass A (map (I := fin n) (J := fin (n + 1)) j).op ∈ S.carrier _

/-- Condition (ii) of page 39. -/
def CondII : Prop :=
  (∀ {X : NEFinᵒᵖ} a b, a ∈ S.carrier X → b ∈ S.carrier X → a * b ∈ S.carrier X) ∧
    (∀ (n : ℕ) (j : Fin (n + 1) → Fin (n + 1 + 1)), j.Injective →
      (∀ y ∈ S.carrier (op (fin n)),
        A.pull (map (I := fin n) (J := fin (n + 1)) j).op y ∈ S.carrier (op (fin (n + 1)))) ∧
      ∀ x ∈ S.carrier (op (fin (n + 1))),
        A.push (map (I := fin n) (J := fin (n + 1)) j).op x ∈ S.carrier (op (fin n))) ∧
    ∀ (n : ℕ) (s : Fin (n + 1 + 1) → Fin (n + 1)), s.Surjective →
      ∀ x ∈ S.carrier (op (fin n)),
        A.push (map (I := fin (n + 1)) (J := fin n) s).op x ∈ S.carrier (op (fin (n + 1)))

/-- Condition (iii) of page 39 for `n, m ≥ 1`: the `S(X × Y)`, as correspondences, are stable
under composition and `⊠`, contain the units and the graphs of all maps and their transposes. -/
def CondIIIPos : Prop :=
  (∀ {X Y Z : NEFinᵒᵖ} (u : A.obj (X ⊗ Y)) (v : A.obj (Y ⊗ Z)), u ∈ S.carrier _ →
      v ∈ S.carrier _ → comp A u v ∈ S.carrier _) ∧
    (∀ X : NEFinᵒᵖ, Δ A X ∈ S.carrier _) ∧
    (∀ {X X' Y Y' : NEFinᵒᵖ} (u : A.obj (X ⊗ Y)) (u' : A.obj (X' ⊗ Y')), u ∈ S.carrier _ →
      u' ∈ S.carrier _ → boxArr A u u' ∈ S.carrier _) ∧
    ∀ {X Y : NEFinᵒᵖ} (f : X ⟶ Y),
      graphClass A f ∈ S.carrier _ ∧ tr A (graphClass A f) ∈ S.carrier _

/-- Condition (iii) of page 39, `n, m ≥ 0`: `CondIIIPos`, and the cases where `X^0` enters, an
`x ∈ A_m` being the map `H^*(X^0) → H^*(X^m)`, `1 ↦ x`: composites `u ∘ x = u(x)` and exterior
products `x ⊠ y`. -/
def CondIII : Prop :=
  CondIIIPos S ∧
    (∀ {X Y : NEFinᵒᵖ} u x, u ∈ S.carrier (X ⊗ Y) → x ∈ S.carrier X → act A u x ∈ S.carrier Y) ∧
    ∀ {X Y : NEFinᵒᵖ} x y, x ∈ S.carrier X → y ∈ S.carrier Y → box A x y ∈ S.carrier (X ⊗ Y)

variable {S}

theorem IsoStable.of_stable (h : S.Stable) : IsoStable S :=
  fun _ => ⟨fun _ hx => h.push _ _ hx, fun _ hy => h.pull _ _ hy⟩

/-- **Page 39, (i)**: for `S` stable under the symmetric groups, (i) holds if and only if `S` is
stable. -/
@[montpellier "11, 39"]
theorem stable_iff_condI (hS : IsoStable S) : S.Stable ↔ CondI S := by
  refine ⟨fun h => ⟨fun _ _ => act_mem h, fun _ _ => box_mem h,
    fun _ _ _ => graphClass_mem h _, fun _ _ _ => graphClass_mem h _⟩, fun ⟨ha, hb, hs, hj⟩ => ?_⟩
  have hpush : ∀ {X Y : NEFinᵒᵖ} (f : X ⟶ Y) x, x ∈ S.carrier X → A.push f x ∈ S.carrier Y :=
    fun f x hx => push_closed hS
      (fun n s hs' x hx => by rw [← act_graphClass]; exact ha _ _ (hs n s hs') hx)
      (fun n j hj' x hx => by rw [← act_graphClass]; exact ha _ _ (hj n j hj') hx) f x hx
  exact (stable_iff S).2 ⟨ha, hb, fun f => hpush _ _ (S.one_mem _)⟩

/-- **Page 39, (ii)**: for `S` stable under the symmetric groups, (ii) holds if and only if `S`
is stable. The inverse image by a diagonal `δ` comes from `δ^* y = p_*(y δ_*(1))`, `p δ = id`. -/
@[montpellier "11, 39"]
theorem stable_iff_condII (hS : IsoStable S) : S.Stable ↔ CondII S := by
  refine ⟨fun h => ⟨fun _ _ => h.mul _ _, fun _ _ _ => ⟨fun _ hy => h.pull _ _ hy,
    fun _ hx => h.push _ _ hx⟩, fun _ _ _ _ hx => h.push _ _ hx⟩, fun ⟨hm, hj, hs⟩ => ?_⟩
  have hpush : ∀ {X Y : NEFinᵒᵖ} (f : X ⟶ Y) x, x ∈ S.carrier X → A.push f x ∈ S.carrier Y :=
    fun f x hx => push_closed hS hs (fun n j hj' x hx => (hj n j hj').2 x hx) f x hx
  have hdiag : ∀ (n : ℕ) (s : Fin (n + 1 + 1) → Fin (n + 1)), s.Surjective →
      ∀ y ∈ S.carrier (op (fin (n + 1))),
        A.pull (map (I := fin (n + 1)) (J := fin n) s).op y ∈ S.carrier (op (fin n)) := by
    intro n s hs' y hy
    let f := (map (I := fin (n + 1)) (J := fin n) s).op
    let g := (map (I := fin n) (J := fin (n + 1)) (Function.surjInv hs')).op
    have hfg : f ≫ g = 𝟙 _ := Quiver.Hom.unop_inj (funext fun b => Function.surjInv_eq hs' b)
    have h : A.pull f y = A.push g (y * A.push f 1) := by
      rw [← A.proj_left, mul_one, ← A.push_comp, hfg, A.push_id]
    rw [h]
    exact hpush _ _ (hm _ _ hy (hpush _ _ (S.one_mem _)))
  exact ⟨fun f y hy => pull_closed hS hdiag (fun n j hj' y hy => (hj n j hj').1 y hy) f y hy,
    hpush, hm⟩

/-- **Page 39, (iii)**: (iii), with its cases `n = 0`, `m = 0`, holds if and only if `S` is
stable; the graphs of all maps being asked for, no stability under the symmetric groups is
needed. -/
@[montpellier "11, 39"]
theorem stable_iff_condIII : S.Stable ↔ CondIII S := by
  refine ⟨fun h => ⟨⟨(stable_subcategory h).1, (stable_subcategory h).2.1,
    (stable_subcategory h).2.2.2, (stable_subcategory h).2.2.1⟩, fun _ _ => act_mem h,
    fun _ _ => box_mem h⟩, fun ⟨⟨_, _, _, hg⟩, ha, hb⟩ => ?_⟩
  exact (stable_iff S).2 ⟨ha, hb, fun f => (hg f).1⟩

/-- **Page 39**, « ces conditions impliquent »: under (i), the `S(I)` are stable under inverse
and direct images by every simplicial map, and contain the graphs. -/
@[montpellier "11, 39"]
theorem stable_simplicial (hS : IsoStable S) (h : CondI S) :
    (∀ {X Y : NEFinᵒᵖ} (f : X ⟶ Y) y, y ∈ S.carrier Y → A.pull f y ∈ S.carrier X) ∧
      (∀ {X Y : NEFinᵒᵖ} (f : X ⟶ Y) x, x ∈ S.carrier X → A.push f x ∈ S.carrier Y) ∧
      ∀ {X Y : NEFinᵒᵖ} (f : X ⟶ Y), graphClass A f ∈ S.carrier (X ⊗ Y) :=
  have hst := (stable_iff_condI hS).2 h
  ⟨hst.pull, hst.push, fun f => graphClass_mem hst f⟩

/-! ## (iii) needs its cases `n = 0`, `m = 0` -/

/-- `ℤ ⊂ ℚ` if `|I| = 1`, else `ℚ`. -/
noncomputable def cardGroup (I : NEFin) : AddSubgroup ℚ :=
  if Fintype.card I.carrier = 1 then (Int.castRingHom ℚ).range.toAddSubgroup else ⊤

theorem one_mem_cardGroup (I : NEFin) : (1 : ℚ) ∈ cardGroup I := by
  unfold cardGroup
  split_ifs
  · exact (Int.castRingHom ℚ).range.one_mem
  · exact AddSubgroup.mem_top _

/-- In the constant theory `ℚ`: `ℤ` on the `X^I` with `|I| = 1`, everything on the others. -/
noncomputable def cardSub : (Bivariant.const NEFinᵒᵖ ℚ).Sub where
  carrier X := cardGroup X.unop
  one_mem X := one_mem_cardGroup X.unop

theorem cardSub_prod {X Y : NEFinᵒᵖ} (z : ℚ) : z ∈ cardSub.carrier (X ⊗ Y) := by
  change z ∈ cardGroup (sum X.unop Y.unop)
  unfold cardGroup
  split_ifs with hc
  · exfalso
    change Fintype.card (X.unop.carrier ⊕ Y.unop.carrier) = 1 at hc
    have h1 : 0 < Fintype.card X.unop.carrier := Fintype.card_pos
    have h2 : 0 < Fintype.card Y.unop.carrier := Fintype.card_pos
    rw [Fintype.card_sum] at hc
    omega
  · exact AddSubgroup.mem_top _

/-- **(iii) for `n, m ≥ 1` only does not give stability**: `cardSub` is stable under the
symmetric groups and satisfies `CondIIIPos`, and is not stable (`p_*(1/2) = 1/2 ∉ ℤ` for the
projection `X² → X`). -/
theorem condIIIPos_not_stable :
    IsoStable cardSub ∧ CondIIIPos cardSub ∧ ¬ cardSub.Stable := by
  refine ⟨fun {I J} e => ?_, ⟨fun _ _ _ _ => cardSub_prod _, fun _ => cardSub_prod _,
    fun _ _ _ _ => cardSub_prod _, fun _ => ⟨cardSub_prod _, cardSub_prod _⟩⟩, fun h => ?_⟩
  · have hc := Fintype.card_congr e
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have hx' : x ∈ cardGroup J := hx
      change x ∈ cardGroup I
      unfold cardGroup at hx' ⊢
      rw [hc]
      exact hx'
    · have hy' : y ∈ cardGroup I := hy
      change y ∈ cardGroup J
      unfold cardGroup at hy' ⊢
      rw [← hc]
      exact hy'
  · let X : NEFinᵒᵖ := op ⟨Unit⟩
    have h1 : (1 / 2 : ℚ) ∈ cardGroup ⟨Unit⟩ := h.push (fst X X) (1 / 2 : ℚ) (cardSub_prod _)
    unfold cardGroup at h1
    rw [ite_eq_left Fintype.card_unit] at h1
    obtain ⟨n, hn⟩ := h1
    have h2 : (2 * n : ℚ) = 1 := by
      rw [show ((n : ℤ) : ℚ) = Int.castRingHom ℚ n from rfl, hn]
      norm_num
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega

end Grothendieck.Folder11.Signed
