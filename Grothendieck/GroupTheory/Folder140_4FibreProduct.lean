/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_4Lifts
import Grothendieck.Attr

/-!
# Folder 140-4, page 273: the group `G~` as a fibre product

Let `G` act on a surface with a finite set `I` of marked points. Pages 272 and 273 define the group
`G~` of the elements of `G` with a lift to the universal covers of the punctured germs at the points
of `I`, and the exact sequence (128), `1 → T_I → G~ → G → 1`, `T_I = ∏ T_x`. When `G` acts trivially
on `I`, page 273 says that `G~` is the fibre product over `G` of the extensions (130),
`1 → T_x → G~_x → G → 1`, one for each point `x`.

The argument is one on extensions, which this file proves. Let `E` be an extension of `G` with the
kernel `∏ Tᵢ`, and let `Kᵢ` be the subgroup of the elements of `∏ Tᵢ` with `i`-th component `1`. If
each `Kᵢ` is normal in `E`, then `E` is the fibre product over `G` of the `E ⧸ Kᵢ`, and `E ⧸ Kᵢ` is
an extension of `G` by `Tᵢ`. The set `I` may be infinite here; on the page it is finite. This is
then applied to the group `Lifts ρ` of `Folder140_4Lifts`, that of the lifts to the universal covers
of circles; by (143), page 278, this is the group `G~` of page 272, an isomorphism which is not
formalised.

On the page `G~_x` is the group `G~` for the set `{x}`. For the lifts this is `Lifts (restr hI x)`,
where `restr hI x` is the action of `G` on the circle `x` alone, and the last part of the file
proves that it is the quotient `Lifts ρ ⧸ Kₓ`, over `G`.

## Main results

* `toFibre_bijective`: `E` is the fibre product of the `E ⧸ Kᵢ`;
* `quotientMap_surjective`, `kerQuotientEquiv`: the extensions (130);
* `toFibre_lifts_bijective`: the case of `Lifts ρ`, for a group `G` which fixes each circle;
* `restrictEquiv`, `proj_restrictEquiv`: `Lifts ρ ⧸ Kₓ` is the group of the lifts for `x` alone;
* `existsUnique_restrict`: `Lifts ρ` is the fibre product of these groups.

## References

* A. Grothendieck, cote 140-4, pp. 272, 273, 278; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4FibreProduct

section General

variable {E G I : Type*} [Group E] [Group G] {T : I → Type*} [∀ i, Group (T i)]

/-- The elements of `∏ Tᵢ` with `i`-th component `1`, in `E`. -/
def K (ε : (∀ i, T i) →* E) (i : I) : Subgroup E := (Pi.evalMonoidHom T i).ker.map ε

variable {p : E →* G} {ε : (∀ i, T i) →* E}

lemma K_le (h : ε.range = p.ker) (i : I) : K ε i ≤ p.ker := by
  rintro _ ⟨t, -, rfl⟩
  exact h ▸ ⟨t, rfl⟩

variable (h : ε.range = p.ker) [∀ i, (K ε i).Normal]

/-- The projection `E ⧸ Kᵢ → G`. -/
def quotientMap (i : I) : E ⧸ K ε i →* G := QuotientGroup.lift (K ε i) p (K_le h i)

/-- The fibre product over `G` of the groups `E ⧸ Kᵢ`. -/
def fibre : Subgroup (G × ∀ i, E ⧸ K ε i) where
  carrier := {f | ∀ i, quotientMap h i (f.2 i) = f.1}
  one_mem' := fun i => map_one (quotientMap h i)
  mul_mem' := fun {a b} ha hb i => by
    change quotientMap h i (a.2 i * b.2 i) = a.1 * b.1
    rw [map_mul, ha i, hb i]
  inv_mem' := fun {a} ha i => by
    change quotientMap h i (a.2 i)⁻¹ = a.1⁻¹
    rw [map_inv, ha i]

/-- The homomorphism from `E` to the fibre product. -/
def toFibre : E →* fibre h :=
  (p.prod (MonoidHom.pi fun i => QuotientGroup.mk' (K ε i))).codRestrict _ fun _ _ => rfl

/-- Page 273, for an extension by a product: `E` is the fibre product over `G` of the extensions
`E ⧸ Kᵢ`. -/
@[montpellier "140-4, 273"]
theorem toFibre_bijective (hp : Function.Surjective p) (hε : Function.Injective ε) :
    Function.Bijective (toFibre h) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro e he
    have h1 : p e = 1 := congrArg (fun f => f.val.1) he
    have h2 : ∀ i, (QuotientGroup.mk e : E ⧸ K ε i) = 1 := fun i =>
      congrArg (fun f => f.val.2 i) he
    obtain ⟨t, rfl⟩ : e ∈ ε.range := h ▸ h1
    have h3 : t = 1 := funext fun i => by
      obtain ⟨s, hs, hst⟩ := (QuotientGroup.eq_one_iff _).1 (h2 i)
      rw [← hε hst]
      exact hs
    rw [h3, map_one]
  · rintro ⟨⟨u, f⟩, hf⟩
    obtain ⟨e, rfl⟩ := hp u
    choose e' he' using fun i => QuotientGroup.mk_surjective (f i)
    have h1 : ∀ i, e⁻¹ * e' i ∈ ε.range := fun i => by
      rw [h, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      have h2 : quotientMap h i (f i) = p e := hf i
      rw [← he' i] at h2
      exact h2.symm
    choose t ht using h1
    refine ⟨e * ε fun i => t i i, Subtype.ext (Prod.ext ?_ (funext fun i => ?_))⟩
    · change p (e * ε _) = p e
      have h2 : ε (fun i => t i i) ∈ p.ker := h ▸ ⟨_, rfl⟩
      rw [map_mul, MonoidHom.mem_ker.1 h2, mul_one]
    · change (QuotientGroup.mk (e * ε _) : E ⧸ K ε i) = f i
      rw [← he' i]
      refine QuotientGroup.eq.2 ⟨(fun i => t i i)⁻¹ * t i, ?_, ?_⟩
      · change (t i i)⁻¹ * t i i = 1
        rw [inv_mul_cancel]
      · rw [map_mul, map_inv, ht, mul_inv_rev, mul_assoc]

/-- The arrow `G~_x → G` of (130) is surjective. -/
theorem quotientMap_surjective (hp : Function.Surjective p) (i : I) :
    Function.Surjective (quotientMap h i) := fun u => by
  obtain ⟨e, rfl⟩ := hp u
  exact ⟨QuotientGroup.mk e, rfl⟩

/-- The homomorphism `Tᵢ → E ⧸ Kᵢ`. -/
def single [DecidableEq I] (i : I) : T i →* E ⧸ K ε i :=
  (QuotientGroup.mk' _).comp (ε.comp (MonoidHom.mulSingle T i))

/-- The kernel of `E ⧸ Kᵢ → G` is `Tᵢ`, as in (130), page 273. -/
@[montpellier "140-4, 273"]
def kerQuotientEquiv [DecidableEq I] (hε : Function.Injective ε) (i : I) :
    T i ≃* (quotientMap h i).ker :=
  MulEquiv.ofBijective
    ((single (ε := ε) i).codRestrict _ fun t => by
      have h1 : ε (Pi.mulSingle i t) ∈ p.ker := h ▸ ⟨_, rfl⟩
      exact h1)
    ⟨(injective_iff_map_eq_one _).2 fun t ht => by
      obtain ⟨s, hs, hst⟩ := (QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val ht)
      have h1 := congrFun (hε hst) i
      rw [show s i = 1 from hs] at h1
      exact (h1.trans (Pi.mulSingle_eq_same i t)).symm, by
      rintro ⟨q, hq⟩
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨t, rfl⟩ : e ∈ ε.range := h ▸ hq
      refine ⟨t i, Subtype.ext (QuotientGroup.eq.2 ⟨(Pi.mulSingle i (t i))⁻¹ * t, ?_, ?_⟩)⟩
      · change (Pi.mulSingle i (t i) i)⁻¹ * t i = 1
        rw [Pi.mulSingle_eq_same, inv_mul_cancel]
      · rw [map_mul, map_inv]
        rfl⟩

end General

/-! ## The lifts to the universal covers of circles -/

section Lifts

open Folder140_4Lifts Folder140_4Lifts.Lifts

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I] {G : Type*} [Group G]
  {ρ : G →* (I × Circle ≃ₜ I × Circle)}

/-- `∏ ℤ → G~`, by the translations. -/
def eps : (I → Multiplicative ℤ) →* Lifts ρ :=
  deck.comp (MulEquiv.piMultiplicative fun _ : I => ℤ).symm.toMonoidHom

lemma eps_injective : Function.Injective (eps (ρ := ρ)) :=
  deck_injective.comp (MulEquiv.piMultiplicative fun _ : I => ℤ).symm.injective

lemma range_eps : (eps (ρ := ρ)).range = (proj (ρ := ρ)).ker := by
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    exact proj_deck _
  · intro hq
    obtain ⟨n, rfl⟩ := exists_deck hq
    exact ⟨MulEquiv.piMultiplicative (fun _ : I => ℤ) n,
      congrArg Lifts.deck ((MulEquiv.piMultiplicative fun _ : I => ℤ).symm_apply_apply n)⟩

/-- When `G` fixes each circle, the translations that are trivial on the line `i` form a normal
subgroup of `G~`. -/
lemma normal_K (hI : ∀ u i, (ρ u (i, 1)).1 = i) (i : I) : (K (eps (ρ := ρ)) i).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨t, ht, rfl⟩ q
  refine ⟨fun j => .ofAdd (degree q j * (t j).toAdd), ?_, ?_⟩
  · change Multiplicative.ofAdd (degree q i * (t i).toAdd) = 1
    rw [show t i = 1 from ht, toAdd_one, mul_zero, ofAdd_zero]
  · exact (conj_deck q (fun j => degree q j * (t j).toAdd) (fun j => (t j).toAdd)
      fun j => by rw [hI]).symm

/-- Page 273, for the lifts to the universal covers of circles: when `G` fixes each circle, `G~` is
the fibre product over `G` of extensions `G~ ⧸ Kᵢ` of `G` by `ℤ`, one for each circle. -/
@[montpellier "140-4, 273"]
theorem toFibre_lifts_bijective (hI : ∀ u i, (ρ u (i, 1)).1 = i) :
    have := normal_K hI
    Function.Bijective (toFibre (range_eps (ρ := ρ))) :=
  have := normal_K hI
  toFibre_bijective _ proj_surjective eps_injective

/-! ### The group `G~` for one circle -/

variable (hI : ∀ u i, (ρ u (i, 1)).1 = i)

include hI in
lemma rho_eq (u : G) (i : I) (z : Circle) : ρ u (i, z) = (i, (ρ u (i, z)).2) :=
  Prod.ext ((fst_const _ _ _ _).trans (hI u i)) rfl

include hI in
lemma lift_eq (p : Lifts ρ) (i : I) (t : ℝ) : lift p (i, t) = (i, (lift p (i, t)).2) :=
  Prod.ext ((fst_lift p i t 1).trans (hI _ i)) rfl

/-- The action of `G` on the circle `i` alone. -/
def restr (i : I) : G →* (Unit × Circle ≃ₜ Unit × Circle) where
  toFun u :=
    { toFun := fun z => ((), (ρ u (i, z.2)).2)
      invFun := fun z => ((), (ρ u⁻¹ (i, z.2)).2)
      left_inv := fun z => Prod.ext rfl <| by
        change (ρ u⁻¹ (i, (ρ u (i, z.2)).2)).2 = z.2
        rw [← rho_eq hI, map_inv]
        exact congrArg Prod.snd ((ρ u).symm_apply_apply (i, z.2))
      right_inv := fun z => Prod.ext rfl <| by
        change (ρ u (i, (ρ u⁻¹ (i, z.2)).2)).2 = z.2
        rw [← rho_eq hI, map_inv]
        exact congrArg Prod.snd ((ρ u).apply_symm_apply (i, z.2))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  map_one' := Homeomorph.ext fun z => Prod.ext rfl <| by
    change (ρ 1 (i, z.2)).2 = z.2
    rw [map_one]
    rfl
  map_mul' u v := Homeomorph.ext fun z => Prod.ext rfl <| by
    change (ρ (u * v) (i, z.2)).2 = (ρ u (i, (ρ v (i, z.2)).2)).2
    rw [← rho_eq hI, map_mul]
    rfl

/-- The restriction to the line `i` of an element of `G~`. -/
def restrict (i : I) : Lifts ρ →* Lifts (restr hI i) where
  toFun p := ⟨(proj p,
    { toFun := fun t => ((), (lift p (i, t.2)).2)
      invFun := fun t => ((), (lift p⁻¹ (i, t.2)).2)
      left_inv := fun t => Prod.ext rfl <| by
        change (lift p⁻¹ (i, (lift p (i, t.2)).2)).2 = t.2
        rw [← lift_eq hI]
        exact congrArg Prod.snd ((lift p).symm_apply_apply (i, t.2))
      right_inv := fun t => Prod.ext rfl <| by
        change (lift p (i, (lift p⁻¹ (i, t.2)).2)).2 = t.2
        rw [← lift_eq hI]
        exact congrArg Prod.snd ((lift p).apply_symm_apply (i, t.2))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }), fun t =>
        Prod.ext rfl <| by
          have h := congrArg Prod.snd (isLiftS_lift p (i, t.2))
          exact h⟩
  map_one' := ext' (map_one proj) (fun _ => 0) fun _ => rfl
  map_mul' p q := ext' (map_mul proj p q) (fun _ => 0) fun _ => Prod.ext rfl <| by
    change (lift p (lift q (i, 0))).2 = (lift p (i, (lift q (i, 0)).2)).2
    rw [← lift_eq hI]

lemma proj_restrict (i : I) (p : Lifts ρ) : proj (restrict hI i p) = proj p := rfl

lemma restrict_deck (i : I) (n : Multiplicative (I → ℤ)) :
    restrict hI i (Lifts.deck n) = Lifts.deck (.ofAdd fun _ => n.toAdd i) :=
  ext' rfl (fun _ => 0) fun _ => rfl

/-- Page 273, for the lifts to the universal covers of circles: when `G` fixes each circle, an
element of `G~` is a family of lifts of one element `u` of `G`, one on each line, which are
arbitrary. So `G~` is the fibre product over `G` of the groups `G~` for the circles taken one by
one. -/
@[montpellier "140-4, 273"]
theorem existsUnique_restrict (u : G) (q : ∀ i, Lifts (restr hI i)) (hq : ∀ i, proj (q i) = u) :
    ∃! p : Lifts ρ, proj p = u ∧ ∀ i, restrict hI i p = q i := by
  obtain ⟨p, rfl⟩ := proj_surjective (ρ := ρ) u
  choose n hn using fun i => (torsor (restrict hI i p) (q i) (hq i).symm).exists
  refine ⟨Lifts.deck (.ofAdd fun i => (n i).toAdd ()) * p, ⟨?_, fun i => ?_⟩,
    fun p' hp' => ?_⟩
  · rw [map_mul, proj_deck, one_mul]
  · rw [map_mul, restrict_deck, hn]
    rfl
  · refine ext' (hp'.1.trans (by rw [map_mul, proj_deck, one_mul])) (fun _ => 0) fun i => ?_
    have h : restrict hI i p' =
        restrict hI i (Lifts.deck (.ofAdd fun i => (n i).toAdd ()) * p) := by
      rw [hp'.2, map_mul, restrict_deck, hn]
      rfl
    rw [lift_eq hI p', lift_eq hI (_ * p)]
    exact Prod.ext rfl (congrArg (fun r => (lift r ((), 0)).2) h)

lemma restrict_surjective (i : I) : Function.Surjective (restrict hI i) := fun q => by
  obtain ⟨p, hp⟩ := proj_surjective (ρ := ρ) (proj q)
  obtain ⟨n, hn⟩ := (torsor (restrict hI i p) q hp).exists
  refine ⟨Lifts.deck (.ofAdd fun _ => n.toAdd ()) * p, ?_⟩
  rw [map_mul, restrict_deck, hn]
  rfl

lemma ker_restrict (i : I) : (restrict hI i).ker = K eps i := by
  ext p
  constructor
  · intro hp
    have h1 : restrict hI i p = 1 := hp
    have h2 : p ∈ (proj (ρ := ρ)).ker := (proj_restrict hI i p).symm.trans (h1 ▸ map_one proj)
    rw [← range_eps] at h2
    obtain ⟨t, rfl⟩ := h2
    refine ⟨t, ?_, rfl⟩
    have h3 : (Lifts.deck (.ofAdd fun _ : Unit => (t i).toAdd) : Lifts (restr hI i)) =
        Lifts.deck 1 :=
      (restrict_deck hI i _).symm.trans (h1.trans (map_one Lifts.deck).symm)
    exact congrArg (fun n : Multiplicative (Unit → ℤ) => Multiplicative.ofAdd (n.toAdd ()))
      (deck_injective h3)
  · rintro ⟨t, ht, rfl⟩
    refine (restrict_deck hI i _).trans ?_
    rw [← map_one (Lifts.deck (ρ := restr hI i))]
    refine congrArg Lifts.deck (congrArg Multiplicative.ofAdd (funext fun _ => ?_))
    exact congrArg Multiplicative.toAdd (show t i = 1 from ht)

/-- The quotient `G~ ⧸ Kᵢ` is the group `G~_x` of (130), page 273: the group `G~` for the circle `i`
alone. -/
@[montpellier "140-4, 273"]
def restrictEquiv (i : I) :
    have := normal_K hI
    Lifts ρ ⧸ K (eps (ρ := ρ)) i ≃* Lifts (restr hI i) :=
  have := normal_K hI
  (QuotientGroup.quotientMulEquivOfEq (ker_restrict hI i).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (restrict_surjective hI i))

theorem restrictEquiv_mk (i : I) (p : Lifts ρ) :
    restrictEquiv hI i (QuotientGroup.mk p) = restrict hI i p := rfl

/-- The isomorphism `restrictEquiv` is over `G`. -/
theorem proj_restrictEquiv (i : I) :
    have := normal_K hI
    ∀ q, proj (restrictEquiv hI i q) = quotientMap (range_eps (ρ := ρ)) i q := by
  intro _ q
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
  rfl

end Lifts

end Grothendieck.Folder140_4FibreProduct
