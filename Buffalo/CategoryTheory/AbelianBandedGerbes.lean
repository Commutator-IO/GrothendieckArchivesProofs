/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.BandedGerbes
public import StacksFrontier.CategoryTheory.Sites.InheritedTopology.MorGluing
import Grothendieck.Attr

/-!
# Gerbes banded by a commutative sheaf of groups

Let `G` be a sheaf of commutative groups on a site. We prove that a banding by `G` of a gerbe
`p : S ⥤ C`, in the sense of `Banding`, is the same as the usual datum of the commutative case: an
isomorphism of groups `G(p(x)) ≃ Aut(x)` for every object `x`, natural for all the arrows of `S`
(`NatBanding`). So the set `H2 J G` is, for `G` commutative, the set of the classes of the gerbes
with this datum.

## Main definitions

* `NatBanding`: the natural isomorphisms `G(p(x)) ≃ Aut(x)`;
* `NatBanding.toBanding`: the corresponding banding.

## Main results

* `ext_of_locally`, `exists_of_locally`: the automorphisms over the identity form a sheaf;
* `existsUnique_natBanding`: every banding by a commutative sheaf comes from a unique `NatBanding`;
* `compatible_iff_nat`: the equivalences of banded gerbes in terms of these isomorphisms.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:39:09
* J. Giraud, *Cohomologie non abélienne*, IV, 3.1
-/

@[expose] public section

universe w v₁ u₁ v₂ u₂

open CategoryTheory Opposite

namespace Buffalo.Topos.Gerbe

variable {C : Type u₁} [Category.{v₁} C] {S : Type u₂} [Category.{v₂} S] {p : S ⥤ C}

/-! ## The sheaf of the automorphisms -/

section Local

lemma isHomLift_vert {V : C} {x : S} (hV : p.obj x = V) {a : x ⟶ x} (ha : p.map a = 𝟙 _) :
    p.IsHomLift (𝟙 V) a := by
  subst hV
  rw [← ha]
  exact Functor.IsHomLift.map a

lemma map_eq_of_isHomLift {V : C} {x y : S} (a b : x ⟶ y) (ha : p.IsHomLift (𝟙 V) a)
    (hb : p.IsHomLift (𝟙 V) b) : p.map a = p.map b :=
  (IsHomLift.fac' p (𝟙 V) a).trans (IsHomLift.fac' p (𝟙 V) b).symm

lemma hom_ext_of_cartesian (hp : p.IsFiberedInGroupoids) {x y z : S} (φ : y ⟶ x) {a b : z ⟶ y}
    (h : p.map a = p.map b) (h' : a ≫ φ = b ≫ φ) : a = b := by
  obtain ⟨c, -, hc⟩ := hp.unique_lift φ (b ≫ φ) (p.map b) (p.map_comp b φ).symm
  exact (hc a ⟨h, h'⟩).trans (hc b ⟨rfl, rfl⟩).symm

/-- An endomorphism over an identity is an automorphism. -/
lemma exists_vertAut (hp : p.IsFiberedInGroupoids) {x : S} (a : x ⟶ x) (ha : p.map a = 𝟙 _) :
    ∃ b : vertAut p x, arr b = a := by
  obtain ⟨c, ⟨hc, hc'⟩, -⟩ := hp.unique_lift a (𝟙 x) (𝟙 _) (by rw [ha, p.map_id, Category.comp_id])
  have h : a ≫ c = 𝟙 x := hom_ext_of_cartesian hp a (by rw [p.map_comp, ha, hc, p.map_id,
    Category.comp_id]) (by rw [Category.assoc, hc', Category.comp_id, Category.id_comp])
  exact ⟨⟨.of ⟨a, c, h, hc'⟩, ha⟩, rfl⟩

/-- The restriction of an automorphism along an arrow. -/
lemma exists_restrict (hp : p.IsFiberedInGroupoids) {x y : S} (φ : y ⟶ x) (a : vertAut p x) :
    ∃ b : vertAut p y, arr b ≫ φ = φ ≫ arr a := by
  obtain ⟨c, ⟨hc, hc'⟩, -⟩ := hp.unique_lift φ (φ ≫ arr a) (𝟙 _) (by
    rw [p.map_comp, a.property, Category.id_comp, Category.comp_id])
  obtain ⟨b, hb⟩ := exists_vertAut hp c hc
  exact ⟨b, hb ▸ hc'⟩

lemma conj_square {x y z : S} {i : x ⟶ y} {h : y ⟶ x} (q : y ⟶ y) (π : y ⟶ z) (c : z ⟶ z)
    (hi : h ≫ i = 𝟙 _) (hq : q ≫ π = π ≫ c) : (i ≫ π) ≫ c = (i ≫ q ≫ h) ≫ i ≫ π := by
  simp only [Category.assoc]
  rw [← Category.assoc h, hi, Category.id_comp, hq]

variable {J : GrothendieckTopology C} (hp : p.IsFiberedInGroupoids) (hst : p.IsStack J)

include hp hst

omit hp in
/-- Two automorphisms which agree locally are equal. -/
theorem ext_of_locally {x : S} {R : Sieve (p.obj x)} (hR : R ∈ J (p.obj x)) (a b : vertAut p x)
    (h : ∀ (y : S) (φ : y ⟶ x), R (p.map φ) → φ ≫ arr a = φ ≫ arr b) : a = b := by
  have := hst.isFibered
  let x' : p.Fiber (p.obj x) := ⟨x, rfl⟩
  let m : x' ⟶ x' := ⟨arr a, isHomLift_vert rfl a.property⟩
  let n : x' ⟶ x' := ⟨arr b, isHomLift_vert rfl b.property⟩
  have hmn : m = n := by
    refine Functor.eq_of_pullbackFiberHom_locally_eq p (hst.isMorSheaf _ x' x') hR fun V f hf => ?_
    refine (Functor.pullbackFiberHom_uniq m f _ ?_).symm
    rw [Functor.pullbackFiberHom_fac]
    refine (h _ (Functor.IsPreFibered.pullbackMap x'.property f) ?_).symm
    rw [IsHomLift.fac' p f (Functor.IsPreFibered.pullbackMap x'.property f)]
    refine R.downward_closed ?_ _
    simpa using hf
  exact vertAut_ext (congrArg Subtype.val hmn)

/-- A compatible family of automorphisms, given locally, comes from an automorphism. -/
theorem exists_of_locally {x : S} {R : Sieve (p.obj x)} (hR : R ∈ J (p.obj x))
    (c : ∀ (y : S) (φ : y ⟶ x), R (p.map φ) → vertAut p y)
    (hc : ∀ (y z : S) (φ : y ⟶ x) (ψ : z ⟶ y) (h : R (p.map φ)) (h' : R (p.map (ψ ≫ φ))),
      arr (c z (ψ ≫ φ) h') ≫ ψ = ψ ≫ arr (c y φ h)) :
    ∃ a : vertAut p x, ∀ (y : S) (φ : y ⟶ x) (h : R (p.map φ)),
      φ ≫ arr a = arr (c y φ h) ≫ φ := by
  have := hst.isFibered
  let x' : p.Fiber (p.obj x) := ⟨x, rfl⟩
  let l {V : C} (f : V ⟶ p.obj x) : (Functor.pullbackFiber p x' f).val ⟶ x :=
    Functor.IsPreFibered.pullbackMap x'.property f
  have hl {V : C} (f : V ⟶ p.obj x) (hf : R f) : R (p.map (l f)) := by
    rw [IsHomLift.fac' p f (l f)]
    refine R.downward_closed ?_ _
    simpa using hf
  obtain ⟨m, hm⟩ := Functor.exists_fiberHom_of_locally p (hst.isMorSheaf _ x' x') hR
    (fun V f hf => ⟨arr (c _ (l f) (hl f hf)), isHomLift_vert
      (Functor.pullbackFiber p x' f).property (c _ (l f) (hl f hf)).property⟩)
    fun V W f hf γ b hb hb' => by
      let e := Functor.pullbackFiberCompIso' x' f γ b hb
      let κ : (Functor.pullbackFiber p x' b).val ⟶ (Functor.pullbackFiber p x' f).val :=
        e.inv.val ≫ Functor.IsPreFibered.pullbackMap (Functor.pullbackFiber p x' f).property γ
      have hκ : κ ≫ l f = l b :=
        (Category.assoc _ _ _).trans (Functor.pullbackFiberCompIso'_inv_fac x' f γ b hb)
      refine Subtype.ext (hom_ext_of_cartesian hp κ (map_eq_of_isHomLift (V := W) _ _
        (Subtype.property _) (Subtype.property _)) ?_)
      have h₁ : arr (c _ (l b) (hl b hb')) ≫ κ = κ ≫ arr (c _ (l f) (hl f hf)) := by
        have h₂ := hc _ _ (l f) κ (hl f hf) (hκ ▸ hl b hb')
        have h₃ : ∀ (φ : _ ⟶ x) (h : φ = l b) (h' : R (p.map φ)),
            arr (c _ φ h') = arr (c _ (l b) (hl b hb')) := by
          rintro _ rfl _
          rfl
        rwa [h₃ _ hκ] at h₂
      exact h₁.trans (conj_square _ _ _ (congrArg Subtype.val e.hom_inv_id)
        (Functor.pullbackFiberHom_fac _ γ))
  obtain ⟨a, ha⟩ := exists_vertAut hp m.val
    ((map_eq_of_isHomLift _ (𝟙 x) m.property (IsHomLift.id rfl)).trans (p.map_id x))
  refine ⟨a, fun y φ h => ?_⟩
  have h₁ : arr (c _ (l (p.map φ)) (hl _ h)) ≫ l (p.map φ) = l (p.map φ) ≫ arr a := by
    rw [ha]
    refine Eq.trans ?_ (Functor.pullbackFiberHom_fac m (p.map φ))
    rw [hm _ h]
    rfl
  obtain ⟨χ, ⟨-, hχ⟩, -⟩ := hp.unique_lift (l (p.map φ)) φ
    (eqToHom (Functor.pullbackFiber p x' (p.map φ)).property.symm) (by
      rw [IsHomLift.fac' p (p.map φ) (l (p.map φ))]
      simp)
  have h₂ : arr (c y φ h) ≫ χ = χ ≫ arr (c _ (l (p.map φ)) (hl _ h)) := by
    have h₃ := hc _ _ (l (p.map φ)) χ (hl _ h) (hχ.symm ▸ h)
    have h₄ : ∀ (φ' : y ⟶ x) (h : φ' = φ) (h' : R (p.map φ')) (h'' : R (p.map φ)),
        arr (c _ φ' h') = arr (c _ φ h'') := by
      rintro _ rfl _ _
      rfl
    rwa [h₄ _ hχ _ h] at h₃
  calc φ ≫ arr a = χ ≫ l (p.map φ) ≫ arr a := by rw [← Category.assoc, hχ]
    _ = arr (c y φ h) ≫ χ ≫ l (p.map φ) := by
      rw [← h₁, ← Category.assoc, ← h₂, Category.assoc]
    _ = arr (c y φ h) ≫ φ := by rw [hχ]

end Local

/-! ## The commutative case -/

section Comm

variable (p) (G : Cᵒᵖ ⥤ GrpCat.{w})

/-- The usual form of a banding by a commutative sheaf: isomorphisms `G(p(x)) ≃ Aut(x)`, natural
for all the arrows of `S`. -/
@[ext]
structure NatBanding where
  /-- The isomorphisms of groups. -/
  iso (x : S) : G.obj (op (p.obj x)) ≃* vertAut p x
  natural {x y : S} (φ : y ⟶ x) (g : G.obj (op (p.obj x))) :
    arr (iso y (G.map (p.map φ).op g)) ≫ φ = φ ≫ arr (iso x g)

variable {p G}

/-- The framing of `x` given by the natural isomorphisms. -/
def NatBanding.framing (θ : NatBanding p G) (x : S) : Framing p G x where
  iso y _ := θ.iso y
  natural ψ _ g := θ.natural ψ g

lemma NatBanding.framing_restrict (θ : NatBanding p G) {x y : S} (φ : y ⟶ x) :
    (θ.framing x).restrict φ = θ.framing y := rfl

variable {J : GrothendieckTopology C} (hp : p.IsFiberedInGroupoids) (hst : p.IsStack J)
  (hG : ∀ (U : C) (a b : G.obj (op U)), a * b = b * a)

include hG in
lemma conj_eq_self {x : S} (i : Framing p G x) (a : G.obj (op (p.obj x))) : i.conj a = i := by
  refine Framing.ext (funext fun y => funext fun φ => MulEquiv.ext fun g => ?_)
  rw [Framing.conj_iso, hG, inv_mul_cancel_left]

include hst in
/-- Two framings which agree locally are equal. -/
theorem framing_ext_of_locally {x : S} {R : Sieve (p.obj x)} (hR : R ∈ J (p.obj x))
    {i j : Framing p G x}
    (h : ∀ (y : S) (φ : y ⟶ x), R (p.map φ) → i.restrict φ = j.restrict φ) : i = j := by
  refine Framing.ext (funext fun y => funext fun φ => MulEquiv.ext fun g => ?_)
  refine ext_of_locally hst (J.pullback_stable (p.map φ) hR) _ _ fun z ψ hψ => ?_
  rw [← i.natural, ← j.natural]
  have h₁ := h z (ψ ≫ φ) (by rw [p.map_comp]; exact hψ)
  have h₂ := congrFun (congrFun (congrArg Framing.iso h₁) z) (𝟙 z)
  change i.iso z (𝟙 z ≫ ψ ≫ φ) = j.iso z (𝟙 z ≫ ψ ≫ φ) at h₂
  rw [Category.id_comp] at h₂
  rw [h₂]

/-- The banding given by the natural isomorphisms, for a commutative `G`. -/
def NatBanding.toBanding (θ : NatBanding p G) : Banding p G J where
  mem x := {θ.framing x}
  restrict_mem φ := by
    rintro _ rfl
    rfl
  exists_mem x := ⟨⊤, J.top_mem _, fun _ _ _ => ⟨_, rfl⟩⟩
  inner := by
    rintro x _ _ rfl rfl
    exact ⟨⊤, J.top_mem _, fun _ _ _ => ⟨1, (Framing.conj_one _).symm⟩⟩
  conj_mem a := by
    rintro rfl
    exact conj_eq_self hG _ a
  local_mem R hR h := framing_ext_of_locally hst hR h

include hst hG in
lemma mem_unique (B : Banding p G J) {x : S} {i j : Framing p G x} (hi : i ∈ B.mem x)
    (hj : j ∈ B.mem x) : i = j := by
  obtain ⟨R, hR, h⟩ := B.inner hi hj
  refine framing_ext_of_locally hst hR fun y φ hφ => ?_
  obtain ⟨a, ha⟩ := h y φ hφ
  rw [ha, conj_eq_self hG]

include hp hst in
/-- Isomorphisms given on a class of objects which is a covering of every object, and natural there,
extend to an object `y`. -/
theorem exists_iso_of_locally (hs : Presieve.IsSheaf J (G ⋙ forget GrpCat.{w})) {good : S → Prop}
    (cov : ∀ y, ∃ R ∈ J (p.obj y), ∀ (z : S) (ψ : z ⟶ y), R (p.map ψ) → good z)
    (m : ∀ z, good z → (G.obj (op (p.obj z)) ≃* vertAut p z))
    (nat : ∀ {y z : S} (ψ : z ⟶ y) (hy : good y) (hz : good z) (g : G.obj (op (p.obj y))),
      arr (m z hz (G.map (p.map ψ).op g)) ≫ ψ = ψ ≫ arr (m y hy g)) (y : S) :
    ∃ e : G.obj (op (p.obj y)) ≃* vertAut p y, ∀ (z : S) (ψ : z ⟶ y) (hz : good z)
      (g : G.obj (op (p.obj y))), arr (m z hz (G.map (p.map ψ).op g)) ≫ ψ = ψ ≫ arr (e g) := by
  obtain ⟨R, hR, hgood⟩ := cov y
  have res {a : S} {b c : S} (φ : a ⟶ b) (ψ : b ⟶ c) (g : G.obj (op (p.obj c))) :
      G.map (p.map (φ ≫ ψ)).op g = G.map (p.map φ).op (G.map (p.map ψ).op g) := by
    rw [p.map_comp, op_comp, G.map_comp]
    rfl
  -- the automorphism attached to a section
  have h₁ (g : G.obj (op (p.obj y))) : ∃ a : vertAut p y, ∀ (z : S) (ψ : z ⟶ y) (hz : good z),
      arr (m z hz (G.map (p.map ψ).op g)) ≫ ψ = ψ ≫ arr a := by
    obtain ⟨a, ha⟩ := exists_of_locally hp hst hR
      (fun z ψ h => m z (hgood z ψ h) (G.map (p.map ψ).op g)) fun z z' ψ χ h h' => by
        rw [res]
        exact nat χ _ _ _
    refine ⟨a, fun z ψ hz => ?_⟩
    obtain ⟨b, hb⟩ := exists_restrict hp ψ a
    have h₂ : m z hz (G.map (p.map ψ).op g) = b := by
      refine ext_of_locally hst (J.pullback_stable (p.map ψ) hR) _ _ fun z' χ hχ => ?_
      have h₃ : R (p.map (χ ≫ ψ)) := by rw [p.map_comp]; exact hχ
      refine hom_ext_of_cartesian hp ψ ?_ ?_
      · rw [p.map_comp, p.map_comp, b.property, Subtype.property (m z hz _)]
      · rw [Category.assoc, Category.assoc, hb, ← Category.assoc χ ψ, ha _ _ h₃, res,
          ← Category.assoc, ← nat χ hz (hgood _ _ h₃), Category.assoc]
    rw [h₂, hb]
  choose e he using h₁
  have huniq (g : G.obj (op (p.obj y))) (a : vertAut p y)
      (ha : ∀ (z : S) (ψ : z ⟶ y) (hz : good z), R (p.map ψ) →
        arr (m z hz (G.map (p.map ψ).op g)) ≫ ψ = ψ ≫ arr a) : e g = a :=
    ext_of_locally hst hR _ _ fun z ψ hψ =>
      (he g z ψ (hgood z ψ hψ)).symm.trans (ha z ψ (hgood z ψ hψ) hψ)
  have hsep {g g' : G.obj (op (p.obj y))} (h : ∀ (z : S) (ψ : z ⟶ y), R (p.map ψ) →
      G.map (p.map ψ).op g = G.map (p.map ψ).op g') : g = g' := by
    refine (hs R hR).isSeparatedFor.ext fun V f hf => ?_
    obtain ⟨z, ψ, hψ⟩ := hp.exists_lift f y rfl
    obtain rfl : p.obj z = V := IsHomLift.domain_eq p f ψ
    obtain rfl : p.map ψ = f := by simpa using IsHomLift.fac' p f ψ
    exact h z ψ hf
  have hmul (g g' : G.obj (op (p.obj y))) : e (g * g') = e g * e g' := by
    refine huniq _ _ fun z ψ hz _ => ?_
    rw [map_mul, map_mul]
    change (arr (m z hz _) ≫ arr (m z hz _)) ≫ ψ = ψ ≫ arr (e g') ≫ arr (e g)
    rw [Category.assoc, he g, ← Category.assoc, he g', Category.assoc]
  have hinj : Function.Injective e := fun g g' h => by
    refine hsep fun z ψ hψ => (m z (hgood z ψ hψ)).injective (vertAut_ext ?_)
    refine hom_ext_of_cartesian hp ψ ?_ ?_
    · rw [Subtype.property (m z _ _), Subtype.property (m z _ _)]
    · rw [he, he, h]
  have hsurj : Function.Surjective e := fun a => by
    -- the sections attached to `a` over the arrows of the covering
    let P {V : C} (f : V ⟶ p.obj y) (g : G.obj (op V)) : Prop :=
      ∀ (z : S) (ψ : z ⟶ y) (k : p.obj z ⟶ V) (hz : good z), k ≫ f = p.map ψ →
        arr (m z hz (G.map k.op g)) ≫ ψ = ψ ≫ arr a
    have hP {V : C} (f : V ⟶ p.obj y) (hf : R f) : ∃! g, P f g := by
      obtain ⟨z, ψ, hψ⟩ := hp.exists_lift f y rfl
      obtain rfl : p.obj z = V := IsHomLift.domain_eq p f ψ
      obtain rfl : p.map ψ = f := by simpa using IsHomLift.fac' p f ψ
      obtain ⟨b, hb⟩ := exists_restrict hp ψ a
      have hz := hgood z ψ hf
      refine ⟨(m z hz).symm b, fun z' ψ' k hz' hk => ?_, fun g hg => ?_⟩
      · obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := hp.unique_lift ψ ψ' k hk
        subst hχ
        subst hχ'
        rw [← Category.assoc, nat χ hz hz', (m z hz).apply_symm_apply, Category.assoc, hb,
          Category.assoc]
      · refine (m z hz).injective (vertAut_ext (hom_ext_of_cartesian hp ψ ?_ ?_))
        · rw [Subtype.property (m z _ _), Subtype.property (m z _ _)]
        · have h₂ := hg z ψ (𝟙 _) hz (Category.id_comp _)
          rw [op_id, G.map_id] at h₂
          rw [(m z hz).apply_symm_apply, hb]
          exact h₂
    choose g hg hg' using fun (V : C) (f : V ⟶ p.obj y) (hf : R f) => hP f hf
    obtain ⟨g₀, hg₀, -⟩ := hs R hR (fun V f hf => g V f hf)
      ((Presieve.compatible_iff_sieveCompatible _).2 fun V W f k hf => by
        refine (hg' W (k ≫ f) _ _ fun z ψ l hz hl => ?_).symm
        have h₂ := hg V f hf z ψ (l ≫ k) hz (by rw [Category.assoc, hl])
        rw [op_comp, G.map_comp] at h₂
        exact h₂)
    refine ⟨g₀, huniq _ _ fun z ψ hz hψ => ?_⟩
    have h₂ : G.map (p.map ψ).op g₀ = g _ (p.map ψ) hψ := hg₀ (p.map ψ) hψ
    have h₃ := hg _ (p.map ψ) hψ z ψ (𝟙 _) hz (Category.id_comp _)
    rw [op_id, G.map_id] at h₃
    rw [h₂]
    exact h₃
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' e hmul) ⟨hinj, hsurj⟩, fun z ψ hz g => he g z ψ hz⟩

include hp in
/-- URU5jgTvjhU-27549 (7:39:09) [def] The agreement with the commutative case: for a sheaf `G` of
commutative groups, every banding by `G` of a stack in groupoids is given by a unique family of
natural isomorphisms `G(p(x)) ≃ Aut(x)`. -/
@[buffalo "URU5jgTvjhU-27549"]
theorem existsUnique_natBanding (hs : Presieve.IsSheaf J (G ⋙ forget GrpCat.{w}))
    (B : Banding p G J) : ∃! θ : NatBanding p G, θ.toBanding hst hG = B := by
  let good (x : S) : Prop := (B.mem x).Nonempty
  let m (z : S) (hz : good z) : G.obj (op (p.obj z)) ≃* vertAut p z := hz.some.iso z (𝟙 z)
  have hm {x y : S} (φ : y ⟶ x) (hy : good y) {i : Framing p G x} (hi : i ∈ B.mem x) :
      m y hy = i.iso y φ := by
    have h : hy.some = i.restrict φ := mem_unique hst hG B hy.some_mem (B.restrict_mem φ hi)
    change hy.some.iso y (𝟙 y) = _
    rw [h]
    change i.iso y (𝟙 y ≫ φ) = _
    rw [Category.id_comp]
  have nat {y z : S} (ψ : z ⟶ y) (hy : good y) (hz : good z) (g : G.obj (op (p.obj y))) :
      arr (m z hz (G.map (p.map ψ).op g)) ≫ ψ = ψ ≫ arr (m y hy g) := by
    have h := hy.some.natural ψ (𝟙 y) g
    rwa [Category.comp_id, ← hm ψ hz hy.some_mem] at h
  choose e he using exists_iso_of_locally hp hst hs (good := good) B.exists_mem m nat
  let θ : NatBanding p G :=
    { iso := e
      natural := fun {x y} φ g => by
        obtain ⟨R, hR, hgood⟩ := B.exists_mem y
        obtain ⟨b, hb⟩ := exists_restrict hp φ (e x g)
        have h : e y (G.map (p.map φ).op g) = b := by
          refine ext_of_locally hst hR _ _ fun z ψ hψ => ?_
          have hz : good z := hgood z ψ hψ
          refine hom_ext_of_cartesian hp φ ?_ ?_
          · rw [p.map_comp, p.map_comp, b.property, Subtype.property (e y _)]
          · have h₁ := he x z (ψ ≫ φ) hz g
            rw [p.map_comp, op_comp, G.map_comp] at h₁
            rw [Category.assoc ψ (arr b), hb, ← he y z ψ hz, Category.assoc, ← Category.assoc ψ]
            exact h₁
        rw [h, hb] }
  have hθ (x : S) : θ.framing x ∈ B.mem x := by
    obtain ⟨R, hR, hgood⟩ := B.exists_mem x
    refine B.local_mem R hR fun y φ hφ => ?_
    have hy : good y := hgood y φ hφ
    have h : (θ.framing x).restrict φ = hy.some := by
      refine Framing.ext (funext fun z => funext fun ψ => MulEquiv.ext fun g => ?_)
      have hz : good z := ⟨_, B.restrict_mem ψ hy.some_mem⟩
      change e z g = hy.some.iso z ψ g
      rw [← hm ψ hz hy.some_mem]
      have h₁ := he z z (𝟙 z) hz g
      rw [p.map_id, op_id, G.map_id] at h₁
      exact (vertAut_ext ((Category.comp_id _).symm.trans
        (h₁.trans (Category.id_comp _)))).symm
    rw [h]
    exact hy.some_mem
  refine ⟨θ, Banding.ext (funext fun x => Set.ext fun i => ?_), fun θ' h' => ?_⟩
  · exact ⟨fun h => (Set.mem_singleton_iff.1 h) ▸ hθ x, fun h => mem_unique hst hG B h (hθ x)⟩
  · refine NatBanding.ext (funext fun x => ?_)
    have h : θ'.framing x ∈ B.mem x := h' ▸ (rfl : θ'.framing x = θ'.framing x)
    exact congrFun (congrFun (congrArg Framing.iso (mem_unique hst hG B h (hθ x))) x) (𝟙 x)

/-- The image of a framing by an equivalence over the site is unique. -/
lemma compat_unique {S' : Type u₂} [Category.{v₂} S'] {p' : S' ⥤ C} (F : S ⥤ S')
    [F.IsEquivalence] {α : F ⋙ p' ≅ p} {x : S} {i : Framing p G x}
    {i' j' : Framing p' G (F.obj x)} (h : Compat F α i i') (h' : Compat F α i j') : i' = j' := by
  refine Framing.ext (funext fun y' => funext fun φ' => MulEquiv.ext fun g' => vertAut_ext ?_)
  let ε : F.obj (F.objPreimage y') ≅ y' := F.objObjPreimageIso y'
  let φ : F.objPreimage y' ⟶ x := F.preimage (ε.hom ≫ φ')
  have hφ : F.map φ = ε.hom ≫ φ' := F.map_preimage _
  let σ := sectionEquiv G (α.app (F.objPreimage y'))
  have key (k : Framing p' G (F.obj x)) (hk : Compat F α i k) :
      ε.hom ≫ arr (k.iso y' φ' g') =
        F.map (arr (i.iso _ φ (σ.symm (G.map (p'.map ε.hom).op g')))) ≫ ε.hom := by
    rw [← k.natural, hk, hφ]
    refine congrArg (fun a => arr (k.iso _ (ε.hom ≫ φ') a) ≫ ε.hom) ?_
    exact (σ.apply_symm_apply _).symm
  rw [← cancel_epi ε.hom, key i' h, key j' h']

/-- For gerbes banded by a commutative sheaf, an equivalence over the site is compatible with the
bandings if and only if it transforms the natural isomorphisms into each other. -/
theorem compatible_iff_nat {S' : Type u₂} [Category.{v₂} S'] {p' : S' ⥤ C}
    (hst' : p'.IsStack J) (θ : NatBanding p G) (θ' : NatBanding p' G) (F : S ⥤ S')
    [F.IsEquivalence] (α : F ⋙ p' ≅ p) :
    (∀ (x : S) (i : Framing p G x) (i' : Framing p' G (F.obj x)), Compat F α i i' →
      (i ∈ (θ.toBanding hst hG).mem x ↔ i' ∈ (θ'.toBanding hst' hG).mem (F.obj x))) ↔
    ∀ (x : S) (g : G.obj (op (p.obj x))),
      F.map (arr (θ.iso x g)) = arr (θ'.iso (F.obj x) (G.map (α.hom.app x).op g)) := by
  constructor
  · intro h x g
    have h₁ := compat_comap F α (θ'.framing (F.obj x))
    have h₂ : Framing.comap F α (θ'.framing (F.obj x)) = θ.framing x := (h _ _ _ h₁).2 rfl
    rw [h₂] at h₁
    exact h₁ x (𝟙 x) g
  · intro h x i i' hi
    constructor
    · rintro rfl
      exact compat_unique F hi fun y _ g => h y g
    · rintro rfl
      refine Framing.ext (funext fun y => funext fun φ => MulEquiv.ext fun g => ?_)
      exact vertAut_ext (F.map_injective ((hi y φ g).trans (h y g).symm))

end Comm

end Buffalo.Topos.Gerbe
