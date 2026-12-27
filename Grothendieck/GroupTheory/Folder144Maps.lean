/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder144Cartographic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.GroupTheory.GroupAction.Hom
import Grothendieck.Attr

/-!
# Folder 144, pages 51–60 and 91: maps as sets with operators

The pages describe the maps on a surface by the set `R` of their « repères », on which the group
`𝔊₂` acts, or, for triangulated maps with vertices of the types `0`, `1`, `∞`, the group
`π̃_{0,3}`. We prove what concerns the sets with operators.

* `involutionsEquiv` (pp. 57, 59): the actions of `π̃_{0,3}` are the triples of involutions.
* `Oriented`, `positive`, `positive_isEquivalence` (pp. 53, 57, 59, 60): for a group `G` and a
  surjective character `s : G → ℤ/2` of kernel `H`, the sets with operators `G` cut in two parts
  `R⁺`, `R⁻` which the elements of sign `-1` exchange form a category equivalent to that of the
  sets with operators `H`, by `R ↦ R⁺`. The case of `π̃_{0,3}` is (18), p. 60, that of `𝔊₂` is (8),
  p. 53, with p. 57 for the edges folded in two. `Oriented.smul_ne`: in the oriented case the
  involutions have no fixed points, so that there is no condition on the sets with operators `H`.
* `page53_fails`: the equalities (7) of p. 53, as written, contradict (6).
* `ten_frames`, `nine_frames` (p. 54): the number of the « repères » of the figure.
* `folded_iff`, `end_iff`, `folded_end` (pp. 55–57): folded edges and vertices of order 1.
* `page91` (p. 91): three relations.
* `card_vertex` (p. 58): the order of a vertex is even, and its half is the order of the rotation.

The surfaces, the isotopy categories of the maps, and their equivalences with the categories of
sets with operators, (1), (8), (17) and (18), are not formalised.

## References

* A. Grothendieck, folder 144, pp. 51-60, transcription `transcripts/144/batch-03.fr.tex`. The
  facsimile was read for pp. 53, 54, 57-60.
-/

@[expose] public section

open CategoryTheory

namespace Grothendieck.Folder144

universe u

/-! ### Triples of involutions -/

/-- Pp. 57, 59: an action of `π̃_{0,3}` on a set is a triple of permutations of square `1`. The
sets called « spéciaux » on p. 59 are those where the three have no fixed points. -/
@[montpellier "144, 57", montpellier "144, 59"]
def involutionsEquiv (R : Type*) :
    (PiT →* Equiv.Perm R) ≃ {f : Fin 3 → Equiv.Perm R // ∀ i, f i ^ 2 = 1} where
  toFun φ := ⟨fun i => φ (tauT i), fun i => by rw [← map_pow, tauT_pow, map_one]⟩
  invFun f := liftT f.val f.property
  left_inv φ := PresentedGroup.ext fun i => liftT_tauT _ _ i
  right_inv f := Subtype.ext (funext fun i => liftT_tauT _ _ i)

/-- P. 91, (100) and the lines before it, already true in `π̃_{0,3}`: `τ₀(ρ_∞⁻¹) = ρ_∞`,
`τ₀(ρ₁) = ρ₁⁻¹` and `τ₀ρ₁ = τ_∞`. As on the page, `g(h)` is `ghg⁻¹`. The paths of the page are not
formalised. -/
@[montpellier "144, 91"]
theorem page91 : tauT 0 * (rhoT 2 : PiT)⁻¹ * (tauT 0)⁻¹ = rhoT 2 ∧
    tauT 0 * rhoT 1 * (tauT 0)⁻¹ = (rhoT 1 : PiT)⁻¹ ∧ tauT 0 * rhoT 1 = tauT 2 := by
  have h1 : (rhoT 1 : PiT) = tauT 0 * tauT 2 := rfl
  have h2 : (rhoT 2 : PiT) = tauT 1 * tauT 0 := rfl
  have h0 := tauT_sq 0
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, mul_inv_rev, tauT_inv, tauT_inv, ← mul_assoc, h0, one_mul]
  · rw [h1, mul_inv_rev, tauT_inv, tauT_inv, ← mul_assoc, h0, one_mul]
  · rw [h1, ← mul_assoc, h0, one_mul]

/-! ### Oriented sets with operators -/

section Oriented

variable {G : Type u} [Group G]

/-- A set with operators in `G`. -/
structure GSet (G : Type u) [Group G] where
  /-- The set. -/
  carrier : Type u
  [action : MulAction G carrier]

attribute [instance] GSet.action

instance : Category (GSet G) where
  Hom X Y := X.carrier →[G] Y.carrier
  id X := MulActionHom.id G
  comp f g := g.comp f

variable (s : G →* Multiplicative (ZMod 2))

/-- P. 53, (5), (6): a set with operators in `G` with a partition in two parts, here the fibres of
a map `sign`; an element of `G` exchanges the parts or not according to its image in `ℤ/2`. For the
groups of the pages the `τ_i` exchange them, and the `ρ_i` do not. -/
@[montpellier "144, 53", montpellier "144, 59"]
structure Oriented where
  /-- The set. -/
  carrier : Type u
  [action : MulAction G carrier]
  /-- The part to which an element belongs. -/
  sign : carrier → Multiplicative (ZMod 2)
  sign_smul : ∀ g r, sign (g • r) = s g * sign r

attribute [instance] Oriented.action

instance : Category (Oriented s) where
  Hom X Y := {f : X.carrier →[G] Y.carrier // ∀ r, Y.sign (f r) = X.sign r}
  id X := ⟨MulActionHom.id G, fun _ => rfl⟩
  comp f g := ⟨g.val.comp f.val, fun r => (g.property _).trans (f.property r)⟩

variable {s}

namespace Oriented

/-- P. 53, (6), (7 bis): an element of sign `-1` exchanges `R⁺` and `R⁻`, an element of the
subgroup of index 2 keeps both of them. -/
@[montpellier "144, 53"]
theorem sign_smul_eq_iff (X : Oriented s) (g : G) (r : X.carrier) :
    X.sign (g • r) = X.sign r ↔ g ∈ s.ker := by
  rw [X.sign_smul, mul_eq_right, MonoidHom.mem_ker]

/-- In an oriented set with operators, the elements of sign `-1`, hence the involutions `τ_i`, have
no fixed points: the condition of pp. 51 and 59 is satisfied. -/
@[montpellier "144, 59–60"]
theorem smul_ne (X : Oriented s) {g : G} (hg : g ∉ s.ker) (r : X.carrier) : g • r ≠ r :=
  fun h => hg ((X.sign_smul_eq_iff g r).1 (congrArg X.sign h))

/-- P. 53: the part `R⁺` of an oriented set, with the action of the subgroup of index 2. -/
@[montpellier "144, 53"]
def pos (X : Oriented s) : GSet s.ker where
  carrier := {r : X.carrier // X.sign r = 1}
  action :=
    { smul := fun h r => ⟨(h : G) • r.val, ((X.sign_smul_eq_iff _ _).2 h.property).trans r.property⟩
      one_smul := fun r => Subtype.ext (one_smul G r.val)
      mul_smul := fun h h' r => Subtype.ext (mul_smul (h : G) h' r.val) }

/-- An element of `R⁺`. -/
def toPos (X : Oriented s) (r : X.carrier) (h : X.sign r = 1) : X.pos.carrier := ⟨r, h⟩

theorem toPos_val (X : Oriented s) (r : X.carrier) (h : X.sign r = 1) : (X.toPos r h).val = r := rfl

theorem sign_val (X : Oriented s) (r : X.pos.carrier) : X.sign r.val = 1 := r.property

theorem pos_smul (X : Oriented s) (h : s.ker) (r : X.pos.carrier) :
    (h • r).val = (h : G) • r.val := rfl

end Oriented

variable (s) in
/-- P. 53, (8), and p. 60, (18): the functor `R ↦ R⁺`. -/
@[montpellier "144, 53", montpellier "144, 60"]
def positive : Oriented s ⥤ GSet s.ker where
  obj X := X.pos
  map {X Y} f :=
    { toFun := fun r => ⟨f.val r.val, (f.property _).trans r.property⟩
      map_smul' := fun h r => Subtype.ext (f.val.map_smul (h : G) r.val) }

/-- The oriented set with operators in `G` induced by a set `Y` with operators in the subgroup:
the pairs `(g, y)`, where `(gh, y)` is identified to `(g, hy)`. -/
def inducedSetoid (Y : GSet s.ker) : Setoid (G × Y.carrier) where
  r p q := ∃ h : s.ker, p.1 * h = q.1 ∧ p.2 = h • q.2
  iseqv :=
    { refl := fun p => ⟨1, mul_one _, (one_smul _ _).symm⟩
      symm := fun ⟨h, h1, h2⟩ => ⟨h⁻¹, by rw [← h1]; simp, by rw [h2, inv_smul_smul]⟩
      trans := fun ⟨h, h1, h2⟩ ⟨h', h3, h4⟩ =>
        ⟨h * h', by rw [← h3, ← h1, Subgroup.coe_mul, mul_assoc], by rw [h2, h4, mul_smul]⟩ }

/-- The oriented set with operators in `G` induced by a set with operators in the subgroup. -/
def induced (Y : GSet s.ker) : Oriented s where
  carrier := Quotient (inducedSetoid Y)
  action :=
    { smul := fun g => Quotient.map (fun p => (g * p.1, p.2)) fun _ _ ⟨h, h1, h2⟩ =>
        ⟨h, by simp only [mul_assoc, h1], h2⟩
      one_smul := by
        rintro ⟨p⟩
        exact congrArg (Quotient.mk _) (Prod.ext (one_mul _) rfl)
      mul_smul := by
        rintro g g' ⟨p⟩
        exact congrArg (Quotient.mk _) (Prod.ext (mul_assoc _ _ _) rfl) }
  sign := Quotient.lift (fun p => s p.1) fun _ _ ⟨h, h1, _⟩ => by
    rw [← h1, map_mul, MonoidHom.mem_ker.1 h.property, mul_one]
  sign_smul := by
    rintro g ⟨p⟩
    exact map_mul s g p.1

theorem positive_faithful (hs : Function.Surjective s) : (positive s).Faithful where
  map_injective {X Y f f'} h := by
    let F : X.pos.carrier →[s.ker] Y.pos.carrier := (positive s).map f
    let F' : X.pos.carrier →[s.ker] Y.pos.carrier := (positive s).map f'
    have h0 : F = F' := h
    obtain ⟨t, ht⟩ := hs (.ofAdd 1)
    have h1 : ∀ r : X.carrier, X.sign r = 1 → f.val r = f'.val r := fun r hr =>
      congrArg Subtype.val (DFunLike.congr_fun h0 (X.toPos r hr))
    refine Subtype.ext (MulActionHom.ext fun r => ?_)
    rcases (by decide : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ .ofAdd 1 * a = 1) (X.sign r)
      with hr | hr
    · exact h1 r hr
    · have h2 := h1 (t • r) (by rw [X.sign_smul, ht, hr])
      rw [map_smul, map_smul] at h2
      exact smul_left_cancel t h2

theorem positive_full (hs : Function.Surjective s) : (positive s).Full where
  map_surjective {X Y} φ := by
    let φ' : X.pos.carrier →[s.ker] Y.pos.carrier := φ
    -- the value at `r` is `g⁻¹φ(gr)`, for any `g` such that `gr` belongs to `R⁺`
    have h1 : ∀ r : X.carrier, ∃ g : G, X.sign (g • r) = 1 := fun r => by
      obtain ⟨g, hg⟩ := hs (X.sign r)⁻¹
      exact ⟨g, by rw [X.sign_smul, hg, inv_mul_cancel]⟩
    have h2 : ∀ (r : X.carrier) (g g' : G) (hg : X.sign (g • r) = 1) (hg' : X.sign (g' • r) = 1),
        g⁻¹ • (φ' (X.toPos (g • r) hg)).val = g'⁻¹ • (φ' (X.toPos (g' • r) hg')).val := by
      intro r g g' hg hg'
      have h3 : g' * g⁻¹ ∈ s.ker := by
        rw [← X.sign_smul_eq_iff _ (g • r), smul_smul, inv_mul_cancel_right, hg, hg']
      have h4 : X.toPos (g' • r) hg' = (⟨g' * g⁻¹, h3⟩ : s.ker) • X.toPos (g • r) hg :=
        Subtype.ext (by
          rw [Oriented.pos_smul, Oriented.toPos_val, Oriented.toPos_val, smul_smul,
            inv_mul_cancel_right])
      rw [h4, map_smul, Oriented.pos_smul, smul_smul]
      congr 1
      group
    choose k hk using h1
    refine ⟨⟨⟨fun r => (k r)⁻¹ • (φ' (X.toPos (k r • r) (hk r))).val,
      fun g r => ?_⟩, fun r => ?_⟩, ?_⟩
    · have h3 : X.sign ((k r * g⁻¹) • g • r) = 1 := by
        rw [smul_smul, inv_mul_cancel_right, hk]
      have h4 : X.toPos ((k r * g⁻¹) • g • r) h3 = X.toPos (k r • r) (hk r) :=
        Subtype.ext (by
          rw [Oriented.toPos_val, Oriented.toPos_val, smul_smul, inv_mul_cancel_right])
      rw [h2 (g • r) _ _ (hk (g • r)) h3, h4, mul_inv_rev, inv_inv, mul_smul]
      rfl
    · change Y.sign ((k r)⁻¹ • (φ' (X.toPos (k r • r) (hk r))).val) = _
      rw [Y.sign_smul, Y.sign_val, mul_one, map_inv, inv_eq_iff_mul_eq_one, ← X.sign_smul, hk]
    · refine MulActionHom.ext (φ := id) (f := ((positive s).map _ : X.pos.carrier →[s.ker] _))
        (g := φ') fun r => Subtype.ext ?_
      have h3 : X.sign ((1 : G) • r.val) = 1 := (congrArg _ (one_smul G r.val)).trans r.property
      refine (h2 r.val _ _ (hk r.val) h3).trans ?_
      rw [inv_one, one_smul]
      exact congrArg (fun x => (φ' x).val) (Subtype.ext (one_smul G r.val))

theorem positive_essSurj : (positive s).EssSurj where
  mem_essImage Y := by
    let f : Y.carrier → (induced Y).pos.carrier := fun y => ⟨Quotient.mk _ (1, y), map_one s⟩
    have hf : Function.Bijective f := by
      constructor
      · intro y y' h
        obtain ⟨h, h1, h2⟩ := Quotient.exact (congrArg Subtype.val h)
        have h3 : h = 1 := Subtype.ext ((one_mul (h : G)).symm.trans h1)
        rw [h3, one_smul] at h2
        exact h2
      · rintro ⟨⟨g, y⟩, hg⟩
        refine ⟨(⟨g, hg⟩ : s.ker) • y, Subtype.ext (Quotient.sound ⟨⟨g, hg⟩, one_mul g, rfl⟩)⟩
    have h1 : ∀ (h : s.ker) y, f (h • y) = h • f y := fun h y =>
      Subtype.ext (Quotient.sound ⟨h, (one_mul _).trans (mul_one _).symm, rfl⟩)
    let e := Equiv.ofBijective f hf
    refine ⟨induced Y, ⟨{
      hom := (⟨e.symm, fun h y => e.symm_apply_eq.2 ?_⟩ : (induced Y).pos.carrier →[s.ker] _)
      inv := (⟨f, h1⟩ : Y.carrier →[s.ker] (induced Y).pos.carrier)
      hom_inv_id := MulActionHom.ext (φ := id) fun y => e.apply_symm_apply y
      inv_hom_id := MulActionHom.ext (φ := id) fun y => e.symm_apply_apply y }⟩⟩
    change _ = f (h • e.symm y)
    rw [h1]
    exact congrArg (h • ·) (e.apply_symm_apply y).symm

/-- P. 53, (8), and p. 60, (18), for the sets with operators: the functor `R ↦ R⁺` is an
equivalence between the category of the oriented sets with operators in `G` and that of the sets
with operators in the subgroup of index 2. -/
@[montpellier "144, 53", montpellier "144, 60"]
theorem positive_isEquivalence (hs : Function.Surjective s) : (positive s).IsEquivalence :=
  have := positive_faithful hs
  have := positive_full hs
  have := positive_essSurj (s := s)
  {}

end Oriented

/-- P. 60, (18): the case of `π̃_{0,3}` and of its subgroup `π_{0,3}`. -/
@[montpellier "144, 60"]
theorem page60_18 : (positive parT).IsEquivalence :=
  positive_isEquivalence fun a => by
    rcases (by decide : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = .ofAdd 1) a with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨tauT 0, liftT_tauT _ _ 0⟩

open Folder141 in
/-- P. 53, (8), in the form of p. 57 where the edges can be folded: the case of `𝔊₂` and of its
subgroup `𝔊₂⁰` of the even words. -/
@[montpellier "144, 53", montpellier "144, 57"]
theorem page53_8 : (positive (Carto.parity 0)).IsEquivalence :=
  positive_isEquivalence fun a => by
    rcases (by decide : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = .ofAdd 1) a with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Carto.sig 0 0, Carto.parity_sig 0 0⟩

/-- P. 53: the first line of (7), « `σ_i(R⁺) = R⁺`, `σ_i(R⁻) = R⁻` », contradicts (6), « `σ_i(R⁺)`
is contained in `R⁻` », as soon as `R⁺` is not empty; (6) gives `σ_i(R⁺) = R⁻`, `σ_i(R⁻) = R⁺`. The
second line, (7 bis), for the `ρ_i`, is right: `Oriented.sign_smul_eq_iff`. -/
@[montpellier "144, 53"]
theorem page53_fails {R : Type*} (σ : Equiv.Perm R) (P : Set R) (hP : P.Nonempty)
    (h : σ '' P ⊆ Pᶜ) : σ '' P ≠ P := by
  obtain ⟨r, hr⟩ := hP
  exact fun h' => h ⟨r, hr, rfl⟩ (h' ▸ ⟨r, hr, rfl⟩)

/-! ### The figure of p. 54 -/

section Frames

/-- The words of length at most 2 in three elements, without the squares: `1`, the `τ_i`, and the
`τ_iτ_j` for `i ≠ j`. -/
def words {M : Type*} [Monoid M] (t : Fin 3 → M) : Fin 10 → M :=
  ![1, t 0, t 1, t 2, t 1 * t 0, t 0 * t 1, t 2 * t 1, t 1 * t 2, t 0 * t 2, t 2 * t 0]

theorem map_words {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N) (t : Fin 3 → M) (k : Fin 10) :
    φ (words t k) = words (φ ∘ t) k := by
  fin_cases k <;> simp [words]

/-- Pp. 54, 59: the 10 « repères » deduced from `r` by the operations `τ_i` applied at most two
times are different in general, that is for the action of `π̃_{0,3}` on itself. -/
@[montpellier "144, 54", montpellier "144, 59"]
theorem ten_frames : (Set.range (words tauT)).ncard = 10 := by
  let t : Fin 3 → Equiv.Perm (Fin 4) := ![Equiv.swap 2 3, Equiv.swap 1 2, Equiv.swap 0 2]
  have h : Function.Injective (words tauT) := fun i j hij => by
    have h1 := congrArg (liftT t (by decide)) hij
    rw [map_words, map_words] at h1
    have h2 : ⇑(liftT t (by decide)) ∘ tauT = t := funext fun i => liftT_tauT _ _ i
    rw [h2] at h1
    exact (by decide : Function.Injective (words t)) h1
  rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective h, Nat.card_eq_fintype_card,
    Fintype.card_fin]

open Folder141 in
/-- P. 54: for `𝔊₂` there are 9 of them, `9 = 1 + 3 + (2 + 1 + 2)`, because `τ₀` and `τ_∞`
commute; they are different for the action of `𝔊₂` on itself. -/
@[montpellier "144, 54"]
theorem nine_frames : (Set.range (words (Carto.sig 0))).ncard = 9 := by
  let t : Fin 3 → Equiv.Perm (Fin 4) := ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 2 3]
  have h : Function.Injective fun i : Fin 9 => words (Carto.sig 0) i.castSucc := fun i j hij => by
    have h1 := congrArg (Carto.cartoLift 0 t (by decide) (by decide) (pow_zero _)) hij
    rw [map_words, map_words] at h1
    have h2 : ⇑(Carto.cartoLift 0 t (by decide) (by decide) (pow_zero _)) ∘ Carto.sig 0 = t :=
      funext fun i => Carto.cartoLift_sig ..
    rw [h2] at h1
    exact (by decide : Function.Injective fun i : Fin 9 => words t i.castSucc) h1
  have h3 : Set.range (words (Carto.sig 0)) =
      Set.range fun i : Fin 9 => words (Carto.sig 0) i.castSucc := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ⟨8, ?_⟩ (fun i => ⟨i, rfl⟩) i
      change Carto.sig 0 0 * Carto.sig 0 2 = Carto.sig 0 2 * Carto.sig 0 0
      have h4 := eq_inv_of_mul_eq_one_left ((sq _).symm.trans (Carto.sig02 0))
      rw [h4, mul_inv_rev, Carto.sig_inv, Carto.sig_inv]
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  rw [h3, ← Nat.card_coe_set_eq, Nat.card_range_of_injective h, Nat.card_eq_fintype_card,
    Fintype.card_fin]

end Frames

/-! ### Folded edges and ends (pp. 55–57) -/

section Folded

variable {R : Type*} (τ : Fin 3 → Equiv.Perm R) (hτ : ∀ i, τ i ^ 2 = 1)

include hτ in
theorem apply_apply (i : Fin 3) (r : R) : τ i (τ i r) = r :=
  DFunLike.congr_fun ((sq (τ i)).symm.trans (hτ i)) r

include hτ in
/-- P. 56, (10): a « repère » belongs to a folded edge when `τ_∞r = τ₀r`, that is `ρ₁r = r`, with
`ρ₁ = τ₀τ_∞`. -/
@[montpellier "144, 56"]
theorem folded_iff (r : R) : τ 2 r = τ 0 r ↔ (τ 0 * τ 2) r = r :=
  ⟨fun h => (congrArg (τ 0) h).trans (apply_apply τ hτ 0 r),
    fun h => (apply_apply τ hτ 0 (τ 2 r)).symm.trans (congrArg (τ 0) h)⟩

include hτ in
/-- P. 56, (11): a vertex of order 1 of the map, at the end of an edge: `τ₁r = τ_∞r`, that is
`ρ₀r = r`, with `ρ₀ = τ_∞τ₁`. -/
@[montpellier "144, 56"]
theorem end_iff (r : R) : τ 1 r = τ 2 r ↔ (τ 2 * τ 1) r = r :=
  ⟨fun h => (congrArg (τ 2) h).trans (apply_apply τ hτ 2 r),
    fun h => (apply_apply τ hτ 2 (τ 1 r)).symm.trans (congrArg (τ 2) h)⟩

/-- Pp. 56, 57: the condition (11) does not exclude (10), even when the `τ_i` have no fixed points
and `τ₀`, `τ_∞` commute: on a set with two elements the three involutions can be the same. -/
@[montpellier "144, 56–57"]
theorem folded_end : ∃ τ : Fin 3 → Equiv.Perm (Fin 2), (∀ i, τ i ^ 2 = 1) ∧
    (∀ i r, τ i r ≠ r) ∧ (τ 0 * τ 2) ^ 2 = 1 ∧ ∀ r, τ 1 r = τ 2 r ∧ τ 2 r = τ 0 r :=
  ⟨fun _ => Equiv.swap 0 1, by decide, by decide, by decide, by decide⟩

end Folded

/-! ### The order of a vertex (p. 58) -/

section Vertex

variable {R : Type*} (a b : Equiv.Perm R)

include a b in
/-- P. 58: the triangles around a vertex are the orbit of one of them under two of the involutions
`τ_i`. If these have no fixed points, the order of the vertex is even, and its half, the « ordre
réduit », is the length of the orbit under the rotation `ab`. The surface may be not orientable. -/
@[montpellier "144, 58"]
theorem card_vertex (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (ha' : ∀ r, a r ≠ r) (hb' : ∀ r, b r ≠ r)
    (r : R) : Nat.card (MulAction.orbit (Subgroup.closure {a, b}) r) =
      2 * Nat.card (MulAction.orbit (Subgroup.zpowers (a * b)) r) := by
  have ha1 : a⁻¹ = a := inv_eq_of_mul_eq_one_left ((sq a).symm.trans ha)
  have hb1 : b⁻¹ = b := inv_eq_of_mul_eq_one_left ((sq b).symm.trans hb)
  have hab : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
    rw [mul_inv_rev, hb1, ha1, ← mul_assoc, ← sq, ha, one_mul]
  -- the product of `a` and of a power of the rotation is conjugate to `a` or to `b`
  have h1 : ∀ n : ℤ, a * (a * b) ^ n = (a * b) ^ (-n) * a := fun n => by
    have := congrArg (· ^ n) hab
    simp only [conj_zpow, inv_zpow, ← zpow_neg] at this
    rw [← this, inv_mul_cancel_right]
  have h2 : ∀ (n : ℤ) (x : R), (a * (a * b) ^ n) x ≠ x := by
    intro n x h
    obtain ⟨m, hm | hm⟩ := n.even_or_odd'
    · refine ha' (((a * b) ^ m) x) ?_
      have h3 : a * (a * b) ^ m = (a * b) ^ m * (a * (a * b) ^ n) := by
        rw [h1, h1, ← mul_assoc, ← zpow_add]
        congr 2
        lia
      exact (DFunLike.congr_fun h3 x).trans (congrArg _ h)
    · refine hb' (((a * b) ^ m) x) ?_
      have h3 : b * (a * b) ^ m = (a * b) ^ m * (a * (a * b) ^ n) := by
        have h4 : b = a * (a * b) := by rw [← mul_assoc, ← sq, ha, one_mul]
        have h5 : b * (a * b) ^ m = a * (a * b) ^ (1 + m) := by
          rw [zpow_add, zpow_one, ← mul_assoc, ← h4]
        rw [h5, h1, h1, ← mul_assoc, ← zpow_add]
        congr 2
        lia
      exact (DFunLike.congr_fun h3 x).trans (congrArg _ h)
  have haa : ∀ x, a (a x) = x := fun x => DFunLike.congr_fun ((sq a).symm.trans ha) x
  have hZ : ∀ x, x ∈ MulAction.orbit (Subgroup.zpowers (a * b)) r ↔
      ∃ n : ℤ, ((a * b) ^ n) r = x := fun x =>
    ⟨fun ⟨⟨_, n, rfl⟩, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨⟨_, n, rfl⟩, h⟩⟩
  have hO : ∀ x, x ∈ MulAction.orbit (Subgroup.closure {a, b}) r ↔
      ∃ n : ℤ, ((a * b) ^ n) r = x ∨ a (((a * b) ^ n) r) = x := by
    have hA : a ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
    have hB : b ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
    intro x
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      change ∃ n : ℤ, _ = g r ∨ _ = g r
      let P : Set R := {x | ∃ n : ℤ, ((a * b) ^ n) r = x ∨ a (((a * b) ^ n) r) = x}
      have h3 : ∀ x ∈ P, a x ∈ P := by
        rintro _ ⟨n, rfl | rfl⟩
        · exact ⟨n, .inr rfl⟩
        · exact ⟨n, .inl (haa _).symm⟩
      have h4 : ∀ x ∈ P, b x ∈ P := by
        rintro _ ⟨n, rfl | rfl⟩
        · refine ⟨1 + n, .inr ?_⟩
          rw [zpow_add, zpow_one]
          exact haa _
        · refine ⟨-1 + n, .inl ?_⟩
          rw [zpow_add, zpow_neg_one, mul_inv_rev, ha1, hb1]
          rfl
      have h5 : ∀ g ∈ Subgroup.closure {a, b}, ∀ x, g x ∈ P ↔ x ∈ P := by
        intro g hg
        induction hg using Subgroup.closure_induction with
        | mem g hg =>
          have hbb : ∀ x, b (b x) = x := fun x => DFunLike.congr_fun ((sq b).symm.trans hb) x
          rcases hg with rfl | rfl
          · exact fun x => ⟨fun h => haa x ▸ h3 _ h, h3 x⟩
          · exact fun x => ⟨fun h => hbb x ▸ h4 _ h, h4 x⟩
        | one => exact fun x => Iff.rfl
        | mul g g' _ _ h h' => exact fun x => (h _).trans (h' x)
        | inv g _ h =>
          exact fun x => (h _).symm.trans
            (iff_of_eq (congrArg (· ∈ P) (g.apply_symm_apply x)))
      exact (h5 g hg r).2 ⟨0, .inl rfl⟩
    · have hn : ∀ n : ℤ, (a * b) ^ n ∈ Subgroup.closure {a, b} := fun n =>
        zpow_mem (mul_mem hA hB) n
      rintro ⟨n, rfl | rfl⟩
      · exact ⟨⟨_, hn n⟩, rfl⟩
      · exact ⟨⟨_, mul_mem hA (hn n)⟩, rfl⟩
  let F : Bool × MulAction.orbit (Subgroup.zpowers (a * b)) r →
      MulAction.orbit (Subgroup.closure {a, b}) r := fun p =>
    ⟨cond p.1 (a p.2.val) p.2.val, by
      obtain ⟨ε, x, hx⟩ := p
      obtain ⟨n, rfl⟩ := (hZ x).1 hx
      cases ε
      · exact (hO _).2 ⟨n, .inl rfl⟩
      · exact (hO _).2 ⟨n, .inr rfl⟩⟩
  have h3 : ∀ x ∈ MulAction.orbit (Subgroup.zpowers (a * b)) r,
      ∀ y ∈ MulAction.orbit (Subgroup.zpowers (a * b)) r, a x ≠ y := by
    intro x hx y hy h
    obtain ⟨n, rfl⟩ := (hZ x).1 hx
    obtain ⟨m, rfl⟩ := (hZ y).1 hy
    refine h2 (n - m) (((a * b) ^ m) r) ?_
    refine Eq.trans ?_ h
    change (a * (a * b) ^ (n - m) * (a * b) ^ m) r = _
    rw [mul_assoc, ← zpow_add, sub_add_cancel]
    rfl
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨ε, x, hx⟩ ⟨ε', y, hy⟩ h
      have h4 : cond ε (a x) x = cond ε' (a y) y := congrArg Subtype.val h
      cases ε <;> cases ε'
      · obtain rfl : x = y := h4
        rfl
      · exact (h3 y hy x hx h4.symm).elim
      · exact (h3 x hx y hy h4).elim
      · obtain rfl : x = y := a.injective h4
        rfl
    · rintro ⟨x, hx⟩
      obtain ⟨n, rfl | rfl⟩ := (hO x).1 hx
      · exact ⟨(false, ⟨_, (hZ _).2 ⟨n, rfl⟩⟩), rfl⟩
      · exact ⟨(true, ⟨_, (hZ _).2 ⟨n, rfl⟩⟩), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_bool]

end Vertex

end Grothendieck.Folder144
