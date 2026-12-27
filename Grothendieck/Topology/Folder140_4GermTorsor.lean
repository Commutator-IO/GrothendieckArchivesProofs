/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_4GermSections
public import TauCeti.Topology.Covering.BalancedProduct.Basic
import Grothendieck.Attr

/-!
# Folder 140-4, page 243: the quotients of a universal covering

Let `X` be a universal covering of a germ `𝒮`, in the sense of `Cov.IsUniversal`. This file proves
the three parts of the equivalence of the category of the coverings of `𝒮` with that of the sets
with an action of `Aut(X)`, given by `E ↦ Hom(X, E)`:

* `isIso_end`: every endomorphism of `X` is an automorphism;
* `hom_faithful`, `hom_full`: the functor is fully faithful;
* `exists_cov`: a set `A` with an action of `Aut(X)` comes from the quotient of `X × A`.

The automorphisms of `X` are defined over elements of `Φ` which depend on the automorphism. The
group acts on the part of `X` over one element of `Φ` because the composition is represented by
sections over one element of `Φ` (`exists_comp`).

These lemmas are ours: page 243 supposes that the category of the coverings is multigaloisian. The
equivalence (51) is in `Folder140_4GermGalois`.

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 243, 244,
  facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Germs

open CategoryTheory Topology Filter Set

universe u

namespace Cov

open SpaceGerm

variable {𝒮 : SpaceGerm.{u}} {X E E' : Cov 𝒮}

/-! ## The composition of the sections -/

section Law

variable {T : Set 𝒮}

/-- The family `s` represents all the morphisms, and is a bijection on each fibre. -/
structure IsTriv (hT : T ∈ 𝒮.filter) (s : (X ⟶ E) → Sect X E T) : Prop where
  cls : ∀ f, (s f).cls hT = f
  bij : ∀ x e, E.proj e = X.proj x.val → ∃! f, (s f).toFun x = e

lemma IsTriv.restr {hT : T ∈ 𝒮.filter} {s : (X ⟶ E) → Sect X E T} (h : IsTriv hT s) {T' : Set 𝒮}
    (hT' : T' ∈ 𝒮.filter) (hTT : T' ⊆ T) : IsTriv hT' fun f => (s f).restr hTT :=
  ⟨fun f => (Sect.cls_restr _ _ hT hT').trans (h.cls f), fun x => h.bij ⟨x, hTT x.property⟩⟩

lemma IsTriv.inj {hT : T ∈ 𝒮.filter} {s : (X ⟶ E) → Sect X E T} (h : IsTriv hT s) {f f' : X ⟶ E}
    (x) (hx : (s f).toFun x = (s f').toFun x) : f = f' :=
  (h.bij x _ ((s f').proj_toFun x)).unique hx rfl

lemma exists_isTriv (hX : OneConnected X.germ) (E : Cov 𝒮) :
    ∃ (T : Set 𝒮) (hT : T ∈ 𝒮.filter) (s : (X ⟶ E) → Sect X E T), IsTriv hT s := by
  obtain ⟨T, hT, s, h, h'⟩ := exists_sects hX E
  exact ⟨T, hT, s, h, h'⟩

/-- The composition of the sections represents that of the morphisms, over one element of `Φ`. -/
lemma exists_comp (hX : ZeroConnected X.germ) (hT : T ∈ 𝒮.filter) {s : (X ⟶ X) → Sect X X T}
    (hs : IsTriv hT s) {t : (X ⟶ E) → Sect X E T} (ht : IsTriv hT t) :
    ∃ T' ∈ 𝒮.filter, ∃ h : T' ⊆ T, ∀ g f x (hx : X.proj x ∈ T'),
      (t f).toFun ⟨(s g).toFun ⟨x, h hx⟩, (s g).mem_proj _⟩ = (t (g ≫ f)).toFun ⟨x, h hx⟩ := by
  obtain ⟨T', hT', h, h', H⟩ := exists_uniform hX hT t ht.cls ht.bij hT
    (fun a : (X ⟶ X) × (X ⟶ E) => (s a.1).comp (t a.2))
  refine ⟨T', hT', h, fun g f x hx => (H (g, f) x hx).trans ?_⟩
  have h1 : ((s g).comp (t f)).cls hT = g ≫ f := by rw [Sect.cls_comp, hs.cls, ht.cls]
  rw [h1]

lemma exists_id (hX : ZeroConnected X.germ) (hT : T ∈ 𝒮.filter) {s : (X ⟶ X) → Sect X X T}
    (hs : IsTriv hT s) : ∃ T' ∈ 𝒮.filter, ∃ h : T' ⊆ T, ∀ x (hx : X.proj x ∈ T'),
      (s (𝟙 X)).toFun ⟨x, h hx⟩ = x := by
  obtain ⟨T', hT', h, h', H⟩ := exists_uniform hX hT s hs.cls hs.bij hT
    (fun _ : PUnit.{u + 1} => Sect.one X T)
  refine ⟨T', hT', h, fun x hx => ?_⟩
  rw [← Sect.cls_one hT]
  exact (H PUnit.unit x hx).symm

end Law

/-- If the germ of `X` is `1`-connected, every endomorphism of `X` is an automorphism. -/
lemma isIso_end (hX : OneConnected X.germ) (f : X ⟶ X) : IsIso f := by
  have h0 := hX.zeroConnected
  have hne := neBot_of_zeroConnected h0
  have key : ∀ f : X ⟶ X, ∃ g, f ≫ g = 𝟙 X := fun f => by
    obtain ⟨T, hT, s, hs⟩ := exists_isTriv hX X
    obtain ⟨T₁, hT₁, h₁, H₁⟩ := exists_comp h0 hT hs hs
    obtain ⟨T₂, hT₂, h₂, H₂⟩ := exists_id h0 hT hs
    obtain ⟨x, hx⟩ := hne.nonempty_of_mem (preimage_mem_comap (m := X.proj) (inter_mem hT₁ hT₂))
    obtain ⟨g, hg, -⟩ := hs.bij ⟨(s f).toFun ⟨x, h₁ hx.1⟩, (s f).mem_proj _⟩ x
      ((s f).proj_toFun ⟨x, h₁ hx.1⟩).symm
    refine ⟨g, hs.inj ⟨x, h₁ hx.1⟩ ?_⟩
    rw [← H₁ f g x hx.1, hg]
    exact (H₂ x hx.2).symm
  obtain ⟨g, hg⟩ := key f
  obtain ⟨k, hk⟩ := key g
  have h1 : f = k := by rw [← Category.comp_id f, ← hk, ← Category.assoc, hg, Category.id_comp]
  exact ⟨g, hg, h1 ▸ hk⟩

/-! ## The restriction of a covering to an element of `Φ` -/

/-- The covering of `V` defined by `E`, for a subset `V` of its base. -/
lemma isCoveringMap_restr (E : Cov 𝒮) {V : Set 𝒮} (hV : V ⊆ E.base) :
    IsCoveringMap fun e : E.proj ⁻¹' V => (⟨E.proj e, e.property⟩ : V) := by
  let i : V → E.base := inclusion hV
  have hz : ∀ z : Function.Pullback i E.p, E.proj z.val.2 = z.val.1 := fun z =>
    congrArg Subtype.val z.property.symm
  have hz' : ∀ z : Function.Pullback i E.p, z.val.2 ∈ E.proj ⁻¹' V := fun z => by
    rw [mem_preimage, hz z]
    exact z.val.1.property
  let H : E.proj ⁻¹' V ≃ₜ Function.Pullback i E.p :=
    { toFun := fun e => ⟨(⟨E.proj e, e.property⟩, e), rfl⟩
      invFun := fun z => ⟨z.val.2, hz' z⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext (Subtype.ext (hz z)) rfl)
      continuous_toFun := Continuous.subtype_mk ((Continuous.subtype_mk
        (E.continuous_proj.comp continuous_subtypeVal) _).prodMk continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk (continuous_snd.comp continuous_subtypeVal) hz' }
  exact (E.covering.pullback_fst (continuous_inclusion hV)).comp_homeomorph H

/-- A section is a local homeomorphism. -/
lemma Sect.isLocalHomeomorph {T : Set 𝒮} (k : Sect X E T) (hX : T ⊆ X.base) (hE : T ⊆ E.base) :
    IsLocalHomeomorph fun x : X.proj ⁻¹' T => (⟨k.toFun x, k.mem_proj x⟩ : E.proj ⁻¹' T) := by
  refine IsLocalHomeomorph.of_comp (g := fun e : E.proj ⁻¹' T => (⟨E.proj e, e.property⟩ : T)) ?_
    (E.isCoveringMap_restr hE).isLocalHomeomorph (Continuous.subtype_mk k.continuous_toFun _)
  have h1 : ((fun e : E.proj ⁻¹' T => (⟨E.proj e, e.property⟩ : T)) ∘
      fun x : X.proj ⁻¹' T => (⟨k.toFun x, k.mem_proj x⟩ : E.proj ⁻¹' T)) =
      fun x => ⟨X.proj x, x.property⟩ := funext fun x => Subtype.ext (k.proj_toFun x)
  rw [h1]
  exact (X.isCoveringMap_restr hX).isLocalHomeomorph

/-! ## The functor `E ↦ Hom(X, E)` -/

/-- The functor `E ↦ Hom(X, E)` is faithful on the coverings, for a universal covering `X`. -/
lemma hom_faithful (hX : IsUniversal X) {α β : E ⟶ E'} (h : ∀ f : X ⟶ E, f ≫ α = f ≫ β) :
    α = β := by
  have h0 := hX.1.zeroConnected
  obtain ⟨Ta, hTa, a, rfl⟩ := Sect.exists_cls α
  obtain ⟨Tb, hTb, b, rfl⟩ := Sect.exists_cls β
  obtain ⟨T, hT, t, ht⟩ := exists_isTriv hX.1 E
  obtain ⟨T', hT', t', ht'⟩ := exists_isTriv hX.1 E'
  obtain ⟨V₁, hV₁, h₁, h₁', H₁⟩ := exists_uniform h0 hT' t' ht'.cls ht'.bij (inter_mem hT hTa)
    (fun f => ((t f).restr inter_subset_left).comp (a.restr inter_subset_right))
  obtain ⟨V₂, hV₂, h₂, h₂', H₂⟩ := exists_uniform h0 hT' t' ht'.cls ht'.bij (inter_mem hT hTb)
    (fun f => ((t f).restr inter_subset_left).comp (b.restr inter_subset_right))
  refine (Sect.cls_eq_iff _ _ _ _).2 ⟨_, inter_mem (inter_mem hV₁ hV₂) hX.2, fun e he => ?_⟩
  obtain ⟨⟨he₁, he₂⟩, x, hx⟩ := he
  have hx₁ : X.proj x ∈ V₁ := hx ▸ he₁
  have hx₂ : X.proj x ∈ V₂ := hx ▸ he₂
  obtain ⟨f, hf, -⟩ := ht.bij ⟨x, (h₁' hx₁).1⟩ e hx.symm
  refine ⟨(h₁' he₁).2, (h₂' he₂).2, ?_⟩
  have e₁ := H₁ f x hx₁
  have e₂ := H₂ f x hx₂
  rw [Sect.cls_comp, Sect.cls_restr _ _ hT, Sect.cls_restr _ _ hTa, ht.cls, h f] at e₁
  rw [Sect.cls_comp, Sect.cls_restr _ _ hT, Sect.cls_restr _ _ hTb, ht.cls] at e₂
  subst hf
  exact e₁.trans e₂.symm

/-- A map from `Hom(X, E)` to `Hom(X, E')` which commutes with the automorphisms of the universal
covering `X` comes from a morphism of coverings. -/
lemma hom_full (hX : IsUniversal X) (φ : (X ⟶ E) → (X ⟶ E'))
    (hφ : ∀ (g : Aut X) f, φ (g.asIso.hom ≫ f) = g.asIso.hom ≫ φ f) :
    ∃ α : E ⟶ E', ∀ f, f ≫ α = φ f := by
  have h0 := hX.1.zeroConnected
  obtain ⟨T, hT, hTb, s₁, t₁, t₁', hs, ht, ht'⟩ : ∃ (T : Set 𝒮) (hT : T ∈ 𝒮.filter)
      (_ : T ⊆ E.base ∩ X.base) (s₁ : (X ⟶ X) → Sect X X T) (t₁ : (X ⟶ E) → Sect X E T)
      (t₁' : (X ⟶ E') → Sect X E' T), IsTriv hT s₁ ∧ IsTriv hT t₁ ∧ IsTriv hT t₁' := by
    obtain ⟨T₁, hT₁, s, hs⟩ := exists_isTriv hX.1 X
    obtain ⟨T₂, hT₂, t, ht⟩ := exists_isTriv hX.1 E
    obtain ⟨T₃, hT₃, t', ht'⟩ := exists_isTriv hX.1 E'
    have hT : (T₁ ∩ T₂) ∩ (T₃ ∩ (E.base ∩ X.base)) ∈ 𝒮.filter :=
      inter_mem (inter_mem hT₁ hT₂) (inter_mem hT₃ (inter_mem E.base_mem X.base_mem))
    exact ⟨_, hT, fun x hx => hx.2.2, _, _, _, hs.restr hT fun x hx => hx.1.1,
      ht.restr hT fun x hx => hx.1.2, ht'.restr hT fun x hx => hx.2.1⟩
  obtain ⟨V₁, hV₁, h₁, H₁⟩ := exists_comp h0 hT hs ht
  obtain ⟨V₂, hV₂, h₂, H₂⟩ := exists_comp h0 hT hs ht'
  let V := (V₁ ∩ V₂) ∩ range X.proj
  have hV : V ∈ 𝒮.filter := inter_mem (inter_mem hV₁ hV₂) hX.2
  have hVT : V ⊆ T := fun x hx => h₁ hx.1.1
  have hVE : V ⊆ E.base := fun x hx => (hTb (hVT hx)).1
  have hVX : V ⊆ X.base := fun x hx => (hTb (hVT hx)).2
  have ex : ∀ e : E.proj ⁻¹' V, ∃ (x : X.proj ⁻¹' V) (f : X ⟶ E),
      (t₁ f).toFun ⟨x, hVT x.property⟩ = e := fun e => by
    obtain ⟨x, hx⟩ := e.property.2
    have hx' : X.proj x ∈ V := hx ▸ e.property
    obtain ⟨f, hf, -⟩ := ht.bij ⟨x, hVT hx'⟩ e hx.symm
    exact ⟨⟨x, hx'⟩, f, hf⟩
  choose ξ ψ hψ using ex
  let k : E.proj ⁻¹' V → E'.E := fun e => (t₁' (φ (ψ e))).toFun ⟨ξ e, hVT (ξ e).property⟩
  have hk : ∀ (x : X.proj ⁻¹' V) (f : X ⟶ E) (e : E.proj ⁻¹' V),
      (t₁ f).toFun ⟨x, hVT x.property⟩ = e → k e = (t₁' (φ f)).toFun ⟨x, hVT x.property⟩ := by
    intro x f e he
    have hp : X.proj (ξ e) = X.proj x := by
      have e1 := (t₁ f).proj_toFun ⟨x, hVT x.property⟩
      have e2 := (t₁ (ψ e)).proj_toFun ⟨ξ e, hVT (ξ e).property⟩
      rw [he] at e1
      rw [hψ e] at e2
      exact e2.symm.trans e1
    obtain ⟨g, hg, -⟩ := hs.bij ⟨x, hVT x.property⟩ (ξ e) hp
    have := isIso_end hX.1 g
    have h3 := H₁ g (ψ e) x x.property.1.1
    have h4 := H₂ g (φ (ψ e)) x x.property.1.2
    have h7 : (⟨(s₁ g).toFun ⟨x, hVT x.property⟩, (s₁ g).mem_proj _⟩ : X.proj ⁻¹' T) =
        ⟨ξ e, hVT (ξ e).property⟩ := Subtype.ext hg
    replace h3 := (congrArg (t₁ (ψ e)).toFun h7).symm.trans h3
    replace h4 := (congrArg (t₁' (φ (ψ e))).toFun h7).symm.trans h4
    have h5 : g ≫ ψ e = f := ht.inj ⟨x, hVT x.property⟩ (h3.symm.trans ((hψ e).trans he.symm))
    have h6 : φ (g ≫ ψ e) = g ≫ φ (ψ e) := hφ (.of (asIso g)) (ψ e)
    rw [h5] at h6
    rw [h6]
    exact h4
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun e => by
    let l := (t₁ (ψ e)).restr hVT
    have h3 := (l.isLocalHomeomorph hVX hVE).map_nhds_eq (ξ e)
    have h4 : (⟨l.toFun (ξ e), l.mem_proj _⟩ : E.proj ⁻¹' V) = e := Subtype.ext (hψ e)
    rw [h4] at h3
    rw [ContinuousAt, ← h3, tendsto_map'_iff]
    have h5 : (k ∘ fun x : X.proj ⁻¹' V => (⟨l.toFun x, l.mem_proj x⟩ : E.proj ⁻¹' V)) =
        ((t₁' (φ (ψ e))).restr hVT).toFun := funext fun x => hk x (ψ e) _ rfl
    rw [h5]
    exact ((t₁' (φ (ψ e))).restr hVT).continuous_toFun.continuousAt
  let a : Sect E E' V := ⟨k, hkc, fun e => by
    refine ((t₁' _).proj_toFun _).trans ?_
    have e2 := (t₁ (ψ e)).proj_toFun ⟨ξ e, hVT (ξ e).property⟩
    rw [hψ e] at e2
    exact e2.symm⟩
  refine ⟨a.cls hV, fun f => ?_⟩
  rw [← ht.cls f, ← Sect.cls_restr _ hVT hT hV, ← Sect.cls_comp, Sect.cls_restr _ hVT hT hV,
    ht.cls, ← ht'.cls (φ f)]
  refine (Sect.cls_eq_iff _ _ _ _).2 ⟨V, hV, fun x hx => ⟨hx, hVT hx, ?_⟩⟩
  exact hk ⟨x, hx⟩ f _ rfl

/-! ## The covering defined by a set with an action -/

open TauCeti in
/-- Every set `A` with an action of the group of the automorphisms of the universal covering `X` is
that of the morphisms from `X` to a covering, the quotient of `X × A` by the group. -/
lemma exists_cov (hX : IsUniversal X) (A : Type u) [MulAction (Aut X) A] :
    ∃ (E : Cov 𝒮) (e : A ≃ (X ⟶ E)), ∀ (g : Aut X) a, e (g • a) = g.asIso.inv ≫ e a := by
  have h0 := hX.1.zeroConnected
  obtain ⟨T₁, hT₁, s, hs⟩ := exists_isTriv hX.1 X
  obtain ⟨T₂, hT₂, h₂, H₂⟩ := exists_comp h0 hT₁ hs hs
  obtain ⟨T₃, hT₃, h₃, H₃⟩ := exists_id h0 hT₁ hs
  let T := (T₂ ∩ T₃) ∩ (X.base ∩ range X.proj)
  have hT : T ∈ 𝒮.filter := inter_mem (inter_mem hT₂ hT₃) (inter_mem X.base_mem hX.2)
  have hTT : T ⊆ T₁ := fun x hx => h₂ hx.1.1
  let Y := X.proj ⁻¹' T
  let σ : (X ⟶ X) → Y → Y := fun g x => ⟨(s g).toFun ⟨x, hTT x.property⟩, by
    rw [mem_preimage, (s g).proj_toFun]
    exact x.property⟩
  have hσ : ∀ g f x, σ f (σ g x) = σ (g ≫ f) x := fun g f x =>
    Subtype.ext (H₂ g f x x.property.1.1)
  have hσ1 : ∀ x, σ (𝟙 X) x = x := fun x => Subtype.ext (H₃ x x.property.1.2)
  have hσc : ∀ g, Continuous (σ g) := fun g => Continuous.subtype_mk
    ((s g).continuous_toFun.comp (Continuous.subtype_mk continuous_subtypeVal _)) _
  have hσi : ∀ g f x, σ g x = σ f x → g = f := fun g f x h =>
    hs.inj ⟨x, hTT x.property⟩ (congrArg Subtype.val h)
  let _ : MulAction (Aut X) Y :=
    { smul := fun g x => σ g.asIso.hom x
      one_smul := hσ1
      mul_smul := fun g h x => (hσ h.asIso.hom g.asIso.hom x).symm }
  let q : Y → T := fun x => ⟨X.proj x, x.property⟩
  have hqh : IsLocalHomeomorph q :=
    (X.isCoveringMap_restr (V := T) fun x hx => hx.2.1).isLocalHomeomorph
  have hq : ∀ (g : Aut X) x, q (g • x) = q x := fun g x => Subtype.ext ((s _).proj_toFun _)
  have hqs : ∀ x y : Y, q x = q y → ∃ g : Aut X, g • y = x := fun x y h => by
    have h' : X.proj x = X.proj y := congrArg (fun z : T => (z : 𝒮)) h
    obtain ⟨g, hg, -⟩ := hs.bij ⟨y, hTT y.property⟩ x h'
    have := isIso_end hX.1 g
    exact ⟨.of (asIso g), Subtype.ext hg⟩
  have hqc : IsQuotientCoveringMap q (Aut X) :=
    { toIsQuotientMap := hqh.isOpenMap.isQuotientMap hqh.continuous fun y => by
        obtain ⟨x, hx⟩ := y.property.2.2
        exact ⟨⟨x, by rw [mem_preimage, hx]; exact y.property⟩, Subtype.ext hx⟩
      continuous_const_smul := fun g => hσc _
      apply_eq_iff_mem_orbit := fun {x y} => ⟨fun h => hqs x y h, fun ⟨g, hg⟩ => hg ▸ hq g y⟩
      disjoint := fun x => by
        obtain ⟨U, hU, hxU, hi⟩ := hqh.isLocallyInjective x
        refine ⟨U, hU.mem_nhds hxU, fun g ⟨_, ⟨y, hy, rfl⟩, hy'⟩ => ?_⟩
        have h1 : g • y = y := hi hy' hy (hq g y)
        exact Aut.ext (Iso.ext (hσi g.asIso.hom (𝟙 X) y (h1.trans (hσ1 y).symm))) }
  let tA : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let E : Cov 𝒮 :=
    { base := T
      base_mem := hT
      E := BalancedProduct (Aut X) Y A
      p := BalancedProduct.proj A hq
      covering := BalancedProduct.isCoveringMap_proj A hq hqc }
  let t : A → Sect X E T := fun a =>
    ⟨fun x => BalancedProduct.mk (Aut X) x a,
      continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const),
      fun x => congrArg Subtype.val (BalancedProduct.proj_mk A hq x a)⟩
  have ht : ∀ x e, E.proj e = X.proj x.val → ∃! a, (t a).toFun x = e := by
    intro x e he
    obtain ⟨⟨y, a⟩, rfl⟩ := Quotient.exists_rep e
    have he' : X.proj y = X.proj x :=
      (congrArg (fun z : T => (z : 𝒮)) (BalancedProduct.proj_mk A hq y a)).symm.trans he
    obtain ⟨g, rfl⟩ := hqs y x (Subtype.ext he')
    refine ⟨g⁻¹ • a, (BalancedProduct.mk_smul_left g x a).symm, fun b hb => ?_⟩
    have h1 := hb.trans (BalancedProduct.mk_smul_left g x a)
    obtain ⟨k, hk, hk'⟩ := BalancedProduct.mk_eq_mk_iff.1 h1
    have h2 : k = 1 := Aut.ext (Iso.ext
      (hσi k.asIso.hom (𝟙 X) x (hk.trans (hσ1 x).symm)))
    rw [← hk', h2, one_smul]
  refine ⟨E, Equiv.ofBijective _ (cls_bijective h0 hT t ht), fun g a => ?_⟩
  change (t (g • a)).cls hT = g.asIso.inv ≫ (t a).cls hT
  rw [← hs.cls g.asIso.inv, ← Sect.cls_restr _ hTT hT₁ hT, ← Sect.cls_comp]
  refine (Sect.cls_eq_iff _ _ _ _).2 ⟨T, hT, fun x hx => ⟨hx, hx, ?_⟩⟩
  have h1 := BalancedProduct.mk_smul_left (A := A) g⁻¹ (⟨x, hx⟩ : Y) a
  rw [inv_inv] at h1
  exact h1.symm

end Cov

end Grothendieck.Folder140_4Germs
