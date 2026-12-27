/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.SchemeDescentAction
public import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.ConstantAction
public import StacksFrontier.FieldTheory.GaloisTensorProduct
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: descent data and actions of an abstract group

Let `Γ` be an abstract group and `Γ_S` the constant group scheme over `S`. The actions of `Γ_S` on
an `S`-scheme `Z` are the actions of `Γ` on `Z` by automorphisms over `S`. Together with
`Buffalo.AG.descentStructureEquiv` this describes the descent data relative to a torsor under
`Γ_S`; for a finite Galois extension `K/k` with group `Γ`, `Spec K` is such a torsor.

## Main results

* `Buffalo.AG.pointActionEquivAut`: the actions of `Γ_S` on `Z` are the homomorphisms
  `Γ →* Aut Z`.
* `Buffalo.AG.descentStructureEquivAut`: the descent data on `X'` are the actions of `Γ` on `X'`
  compatible with the action on `S'`.
* `Buffalo.AG.isPseudoTorsor_spec_galois`: `Spec K` is a torsor under the constant group
  `Gal(K/k)`.
* `Buffalo.AG.galoisDescentStructureEquiv`: the descent data relative to `K/k` are the actions of
  `Gal(K/k)`.

## Implementation notes

The actions of group schemes of `SchemeDescentAction` are right actions. A homomorphism
`ρ : Γ →* Aut Z`, a left action, corresponds to the right action of `γ` by `ρ γ⁻¹`.

## References

* the Buffalo lectures on algebraic geometry (1973), videos `vuys5SNs2eQ` (5:37:22) and
  `3ULFIl_2Wis` (5:31:44, 5:33:57)
* Stacks Project, tag 03YW
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry MonObj
open scoped TensorProduct CategoryTheory.Obj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

universe u

namespace Buffalo.AG

section Constant

variable {Γ : Type u} [Group Γ] {S : Scheme.{u}}

/-- The constant `T`-point of `Γ_S` with value `c`. -/
noncomputable def constPoint (S : Scheme.{u}) (c : Γ) (T : Over S) :
    T ⟶ constantGroupSchemeObj Γ S :=
  toUnit T ≫ constantGroupSchemePoint Γ S c

omit [Group Γ] in
theorem comp_constPoint {T U : Over S} (h : U ⟶ T) (c : Γ) :
    h ≫ constPoint S c T = constPoint S c U := by
  rw [constPoint, ← Category.assoc, toUnit_unique (h ≫ toUnit T) (toUnit U), constPoint]

theorem constPoint_mul (c d : Γ) (T : Over S) :
    constPoint S (c * d) T = constPoint S c T * constPoint S d T := by
  rw [constPoint, ← lift_constantGroupSchemePoint_mul, Hom.mul_def]
  exact comp_lift_assoc _ _ _ _

theorem constPoint_one (T : Over S) : constPoint S (1 : Γ) T = 1 := by
  rw [constPoint, ← constantGroupSchemePoint_one, Hom.one_def]

theorem constPoint_inv (c : Γ) (T : Over S) :
    constPoint S c⁻¹ T = (constPoint S c T)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← constPoint_mul, inv_mul_cancel, constPoint_one]

omit [Group Γ] in
/-- To check a property of a point `m` of `Γ_S` which is natural and which asks for the equality of
two morphisms, one may suppose that `m` is constant. -/
theorem hom_ext_constPoint {T Y : Over S} (m : T ⟶ constantGroupSchemeObj Γ S) {φ ψ : T ⟶ Y}
    (h : ∀ {U : Over S} (p : U ⟶ T) (c : Γ), p ≫ m = constPoint S c U → p ≫ φ = p ≫ ψ) :
    φ = ψ := by
  refine hom_ext_of_constantGroupSchemePoint m fun c => h _ c ?_
  rw [pullback.condition, constPoint]
  congr 1
  exact toUnit_unique _ _

variable {Z : Over S}

/-- The action map on a constant point. -/
theorem lift_constPoint (ρ : Γ →* Aut Z) {T : Over S} (v : T ⟶ Z) (c : Γ) :
    lift (constPoint S c T) v ≫ constantGroupSchemeSMul ρ = v ≫ (ρ c).asIso.hom := by
  have h : lift (constPoint S c T) v = v ≫ constantGroupSchemeLeg Z c := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, constantGroupSchemeLeg_fst, ← Category.assoc,
        toUnit_unique (v ≫ toUnit Z) (toUnit T), lift_fst, constPoint]
    · simp
  rw [h, Category.assoc, constantGroupSchemeLeg_smulMap]

/-- The right action of the constant group scheme `Γ_S` on `Z` deduced from an action of the
abstract group `Γ`: the constant point `c` acts by `ρ c⁻¹`. -/
noncomputable def pointActionOfAut (ρ : Γ →* Aut Z) :
    PointAction (constantGroupSchemeObj Γ S) Z where
  smul v m := lift m⁻¹ v ≫ constantGroupSchemeSMul ρ
  comp_smul k v m := by rw [comp_lift_assoc, GrpObj.comp_inv]
  smul_one v := by
    rw [inv_one, ← constPoint_one, lift_constPoint, map_one]
    exact Category.comp_id v
  smul_mul v m n := by
    refine hom_ext_constPoint m fun p c hc => hom_ext_constPoint (p ≫ n) fun q d hd => ?_
    have h1 : q ≫ p ≫ m = constPoint S c _ := by rw [hc, comp_constPoint]
    simp only [comp_lift_assoc, GrpObj.comp_inv, comp_mul, h1, hd, Category.assoc, mul_inv_rev,
      ← constPoint_inv, ← constPoint_mul, lift_constPoint, map_mul]
    rfl

theorem pointActionOfAut_constPoint (ρ : Γ →* Aut Z) {T : Over S} (v : T ⟶ Z) (c : Γ) :
    (pointActionOfAut ρ).smul v (constPoint S c T) = v ≫ (ρ c⁻¹).asIso.hom := by
  change lift (constPoint S c T)⁻¹ v ≫ _ = _
  rw [← constPoint_inv, lift_constPoint]

/-- Two actions of `Γ_S` which coincide on the constant points are equal. -/
theorem pointAction_ext_constPoint {a b : PointAction (constantGroupSchemeObj Γ S) Z}
    (h : ∀ c : Γ, a.smul (𝟙 Z) (constPoint S c Z) = b.smul (𝟙 Z) (constPoint S c Z)) : a = b := by
  apply PointAction.ext
  funext T v m
  refine hom_ext_constPoint m fun {U} p c hc => ?_
  have h1 : ∀ e : PointAction (constantGroupSchemeObj Γ S) Z,
      p ≫ e.smul v m = (p ≫ v) ≫ e.smul (𝟙 Z) (constPoint S c Z) := fun e => by
    rw [e.comp_smul, hc, e.comp_smul, Category.comp_id, comp_constPoint]
  rw [h1, h1, h]

/-- The automorphism of `Z` by which the constant point `c` acts. -/
noncomputable def PointAction.autHom (a : PointAction (constantGroupSchemeObj Γ S) Z) :
    Γ →* Aut Z :=
  have key : ∀ c d : Γ, a.smul (𝟙 Z) (constPoint S c Z) ≫ a.smul (𝟙 Z) (constPoint S d Z) =
      a.smul (𝟙 Z) (constPoint S (c * d) Z) := fun c d => by
    rw [a.comp_smul, Category.comp_id, comp_constPoint, ← a.smul_mul, constPoint_mul]
  have key1 : a.smul (𝟙 Z) (constPoint S (1 : Γ) Z) = 𝟙 Z := by rw [constPoint_one, a.smul_one]
  { toFun := fun c =>
      ⟨{ hom := a.smul (𝟙 Z) (constPoint S c⁻¹ Z)
         inv := a.smul (𝟙 Z) (constPoint S c Z)
         hom_inv_id := by rw [key, inv_mul_cancel, key1]
         inv_hom_id := by rw [key, mul_inv_cancel, key1] }⟩
    map_one' := Aut.ext <| Iso.ext (by
      change a.smul _ (constPoint S (1 : Γ)⁻¹ Z) = 𝟙 Z
      rw [inv_one, key1])
    map_mul' := fun c d => Aut.ext <| Iso.ext (by
      change a.smul _ (constPoint S (c * d)⁻¹ Z) =
        a.smul _ (constPoint S d⁻¹ Z) ≫ a.smul _ (constPoint S c⁻¹ Z)
      rw [key, mul_inv_rev]) }

/-- The actions of the constant group scheme `Γ_S` on `Z` are the actions of the abstract group `Γ`
on `Z` by automorphisms over `S`. -/
noncomputable def pointActionEquivAut :
    PointAction (constantGroupSchemeObj Γ S) Z ≃ (Γ →* Aut Z) where
  toFun a := a.autHom
  invFun ρ := pointActionOfAut ρ
  left_inv a := pointAction_ext_constPoint fun c => by
    rw [pointActionOfAut_constPoint, Category.id_comp]
    change a.smul (𝟙 Z) (constPoint S c⁻¹⁻¹ Z) = _
    rw [inv_inv]
  right_inv ρ := MonoidHom.ext fun c => Aut.ext <| Iso.ext (by
    change (pointActionOfAut ρ).smul (𝟙 Z) (constPoint S c⁻¹ Z) = _
    rw [pointActionOfAut_constPoint, Category.id_comp, inv_inv])

variable {S' : Scheme.{u}} {g : S' ⟶ S}

/-- The actions of `Γ` on the `S'`-scheme `V`, over `S`, compatible with an action of `Γ` on
`S'`. -/
def CompatAut (ρ : Γ →* Aut (Over.mk g)) (V : Over S') : Type u :=
  {τ : Γ →* Aut ((Over.map g).obj V) //
    ∀ c, (τ c).asIso.hom ≫ structureMap g V = structureMap g V ≫ (ρ c).asIso.hom}

variable {ρ : Γ →* Aut (Over.mk g)} {V : Over S'}

/-- The actions of `Γ_S` on `X'` compatible with that on `S'` are the compatible actions of the
abstract group `Γ`. -/
noncomputable def compatActionEquivAut : CompatAction (pointActionOfAut ρ) V ≃ CompatAut ρ V where
  toFun b := ⟨b.toPointAction.autHom, fun c => by
    change b.smul (𝟙 _) (constPoint S c⁻¹ _) ≫ _ = _
    rw [b.map_smul, pointActionOfAut_constPoint, Category.id_comp, inv_inv]⟩
  invFun τ :=
    { toPointAction := pointActionOfAut τ.val
      map_smul := fun v m => hom_ext_constPoint m fun p c hc => by
        rw [← Category.assoc, PointAction.comp_smul, PointAction.comp_smul, hc,
          pointActionOfAut_constPoint, pointActionOfAut_constPoint, Category.assoc, τ.property]
        simp only [Category.assoc] }
  left_inv b := by
    have h := pointActionEquivAut.left_inv b.toPointAction
    apply CompatAction.ext
    funext T v m
    exact congrArg (fun a : PointAction _ _ => a.smul v m) h
  right_inv τ := Subtype.ext (pointActionEquivAut.right_inv τ.val)

/-- vuys5SNs2eQ-20242 (5:37:22) [prop] Let the abstract group `Γ` act on `S'` over `S` in such a
way that `S'` is a torsor under the constant group `Γ_S`, that is `S' ×_S Γ_S ≃ S' ×_S S'`. A
descent datum on an `S'`-scheme `X'` is equivalent to an action of `Γ` on `X'` compatible with that
on `S'`. -/
@[buffalo "vuys5SNs2eQ-20242"]
noncomputable def descentStructureEquivAut (h : (pointActionOfAut ρ).IsPseudoTorsor) :
    DescentStructure (g := g) V ≃ CompatAut ρ V :=
  (descentStructureEquiv h).trans compatActionEquivAut

/-- The automorphism of `X' = X ×_S S'` defined by an automorphism of `S'` over `S`. -/
noncomputable def bcAut (g : S' ⟶ S) (X : Over S) (s : Over.mk g ⟶ Over.mk g) :
    pullback X.hom g ⟶ pullback X.hom g :=
  pullback.map _ _ _ _ (𝟙 _) s.left (𝟙 _) (by simp) (by simpa using (Over.w s).symm)

/-- vuys5SNs2eQ-20367 (5:39:27) [prop] Let the abstract group `Γ` act on `S'` over `S` in such a way
that `S'` is a torsor under the constant group `Γ_S`, and suppose that `S' ⟶ S` is of descent of
rank `1`: for every `S`-scheme `X`, `X' = X ×_S S' ⟶ X` is an effective epimorphism (this is the
case if `S' ⟶ S` is faithfully flat and quasi-compact). Then the functor which sends `X` to `X'`
equipped with the action of `Γ` is fully faithful: a morphism `φ : X' ⟶ Y'` over `S'` comes from a
morphism `X ⟶ Y` over `S` if and only if it commutes with `Γ`, and the morphism is then unique. -/
@[buffalo "vuys5SNs2eQ-20367"]
theorem commutes_iff_existsUnique (h : (pointActionOfAut ρ).IsPseudoTorsor)
    (hg : ∀ X : Over S, EffectiveEpi (pullback.fst X.hom g)) (X Y : Over S)
    (φ : pullback X.hom g ⟶ pullback Y.hom g)
    (hφ : φ ≫ pullback.snd Y.hom g = pullback.snd X.hom g) :
    (∀ c : Γ, bcAut g X (ρ c).asIso.hom ≫ φ = φ ≫ bcAut g Y (ρ c).asIso.hom) ↔
      ∃! ψ : X.left ⟶ Y.left, ψ ≫ Y.hom = X.hom ∧
        pullback.fst X.hom g ≫ ψ = φ ≫ pullback.fst Y.hom g := by
  have := hg X
  constructor
  · intro H
    have key : ∀ {Z : Scheme.{u}} (a b : Z ⟶ pullback X.hom g),
        a ≫ pullback.fst X.hom g = b ≫ pullback.fst X.hom g →
          a ≫ φ ≫ pullback.fst Y.hom g = b ≫ φ ≫ pullback.fst Y.hom g := by
      intro Z a b hab
      let T : Over S := Over.mk (a ≫ pullback.fst X.hom g ≫ X.hom)
      let x : T ⟶ Over.mk g := Over.homMk (a ≫ pullback.snd X.hom g) (by
        simp [T, pullback.condition])
      let y : T ⟶ Over.mk g := Over.homMk (b ≫ pullback.snd X.hom g) (by
        simp only [T, Over.mk_hom, Category.assoc, ← pullback.condition]
        rw [← reassoc_of% hab])
      obtain ⟨m, hm, -⟩ := h x y
      let α : T ⟶ Y := Over.homMk (a ≫ φ ≫ pullback.fst Y.hom g) (by
        simp only [T, Over.mk_hom, Category.assoc, pullback.condition, reassoc_of% hφ])
      let β : T ⟶ Y := Over.homMk (b ≫ φ ≫ pullback.fst Y.hom g) (by
        simp only [T, Over.mk_hom, Category.assoc, pullback.condition, reassoc_of% hφ]
        rw [← pullback.condition, ← reassoc_of% hab])
      suffices hαβ : α = β from congrArg (fun f : T ⟶ Y => f.left) hαβ
      refine hom_ext_constPoint m fun p c hc => ?_
      have h1 : p ≫ y = (p ≫ x) ≫ (ρ c⁻¹).asIso.hom := by
        rw [← hm, PointAction.comp_smul, hc, pointActionOfAut_constPoint]
      have h2 : p.left ≫ b = (p.left ≫ a) ≫ bcAut g X (ρ c⁻¹).asIso.hom := by
        apply pullback.hom_ext
        · simp [bcAut, hab]
        · have h3 := congrArg (fun f : _ ⟶ Over.mk g => f.left) h1
          simpa [bcAut, x, y] using h3
      ext1
      change p.left ≫ a ≫ φ ≫ _ = p.left ≫ b ≫ φ ≫ _
      rw [reassoc_of% h2, reassoc_of% H]
      simp [bcAut]
    have hu : pullback.fst X.hom g ≫ EffectiveEpi.desc (pullback.fst X.hom g) _ key =
        φ ≫ pullback.fst Y.hom g := EffectiveEpi.fac _ _ key
    refine ⟨EffectiveEpi.desc (pullback.fst X.hom g) _ key, ⟨?_, hu⟩, fun ψ hψ => ?_⟩
    · rw [← cancel_epi (pullback.fst X.hom g), reassoc_of% hu, pullback.condition,
        reassoc_of% hφ, pullback.condition]
    · rw [← cancel_epi (pullback.fst X.hom g), hψ.2, hu]
  · rintro ⟨ψ, ⟨-, hψ⟩, -⟩ c
    apply pullback.hom_ext
    · simp [bcAut, ← hψ]
    · simp [bcAut, hφ, reassoc_of% hφ]

/-- A faithfully flat quasi-compact morphism satisfies the hypothesis of descent of rank `1` of
`commutes_iff_existsUnique`. -/
theorem effectiveEpi_pullback_fst (g : S' ⟶ S) [Flat g] [Surjective g] [QuasiCompact g]
    (X : Over S) : EffectiveEpi (pullback.fst X.hom g) := inferInstance

end Constant

section Galois

/-- If the morphism `Γ_S ×_S Z ⟶ Z ×_S Z`, `(c, z) ↦ (z, zc)`, is an isomorphism, `Z` is a
pseudo-torsor. -/
theorem PointAction.isPseudoTorsor_of_isIso {S : Scheme.{u}} {G Z : Over S} [GrpObj G]
    (a : PointAction G Z) [IsIso (lift (snd G Z) (a.smul (snd G Z) (fst G Z)))] :
    a.IsPseudoTorsor := by
  intro T z z'
  let θ := lift (snd G Z) (a.smul (snd G Z) (fst G Z))
  have hθ : ∀ m : T ⟶ G, lift m z ≫ θ = lift z (a.smul z m) := fun m => by
    simp only [θ, comp_lift, a.comp_smul, lift_snd, lift_fst]
  refine ⟨lift z z' ≫ inv θ ≫ fst G Z, ?_, fun m hm => ?_⟩
  · have h1 : lift z z' ≫ inv θ = lift (lift z z' ≫ inv θ ≫ fst G Z) z := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · have h2 : θ ≫ fst Z Z = snd G Z := lift_fst _ _
        rw [Category.assoc, ← h2, IsIso.inv_hom_id_assoc, h2, lift_fst, lift_snd]
    have h3 := congrArg (· ≫ θ) h1
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h3
    rw [hθ] at h3
    exact (congrArg (· ≫ snd Z Z) h3.symm).trans (lift_snd _ _) |> fun h => by
      simpa using h
  · have h1 : lift z z' ≫ inv θ = lift m z := by
      rw [IsIso.comp_inv_eq, hθ, hm]
    rw [reassoc_of% h1, lift_fst]

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- The scheme `Spec K` over `Spec k`. -/
noncomputable abbrev specOver : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))

/-- The automorphism of `Spec K` over `Spec k` defined by `σ`. -/
noncomputable def specAut (σ : K ≃ₐ[k] K) : specOver k K ⟶ specOver k K :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact σ.commutes x)

theorem specAut_comp (σ τ : K ≃ₐ[k] K) : specAut k K σ ≫ specAut k K τ = specAut k K (σ * τ) := by
  ext1
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

theorem specAut_one : specAut k K 1 = 𝟙 _ := by
  ext1
  exact Spec.map_id _

/-- The action of the group of `k`-automorphisms of `K` on `Spec K`; it is a left action, `σ` acting
by `Spec σ⁻¹`. -/
noncomputable def galoisAut : (K ≃ₐ[k] K) →* Aut (specOver k K) where
  toFun σ := ⟨{ hom := specAut k K σ⁻¹
                inv := specAut k K σ
                hom_inv_id := by rw [specAut_comp, inv_mul_cancel, specAut_one]
                inv_hom_id := by rw [specAut_comp, mul_inv_cancel, specAut_one] }⟩
  map_one' := Aut.ext <| Iso.ext (by
    change specAut k K (1 : K ≃ₐ[k] K)⁻¹ = 𝟙 _
    rw [inv_one, specAut_one])
  map_mul' σ τ := Aut.ext <| Iso.ext (by
    change specAut k K (σ * τ)⁻¹ = specAut k K τ⁻¹ ≫ specAut k K σ⁻¹
    rw [specAut_comp, mul_inv_rev])

/-- 3ULFIl_2Wis-19904 (5:31:44) [ex] For `K/k` finite Galois with group `Γ`, `Spec K` is a torsor
under the constant group scheme `Γ` over `Spec k`: `Spec K ×_k Γ ≃ Spec K ×_k Spec K`. -/
@[buffalo "3ULFIl_2Wis-19904"]
theorem isPseudoTorsor_spec_galois [FiniteDimensional k K] [IsGalois k K] :
    (pointActionOfAut (galoisAut k K)).IsPseudoTorsor := by
  let Z := specOver k K
  let a := pointActionOfAut (galoisAut k K)
  let G := constantGroupSchemeObj (K ≃ₐ[k] K) (Spec (.of k))
  let θ : G ⊗ Z ⟶ Z ⊗ Z := lift (snd G Z) (a.smul (snd G Z) (fst G Z))
  suffices h : IsIso θ by
    intro T z z'
    exact a.isPseudoTorsor_of_isIso z z'
  suffices h : IsIso θ.left by
    have : IsIso ((Over.forget _).map θ) := h
    exact isIso_of_reflects_iso θ (Over.forget _)
  let R : (K ≃ₐ[k] K) → CommRingCat.{u} := fun _ => .of K
  let ε : (Z ⊗ Z).left ⟶ Spec (.of (K ⊗[k] K)) := (pullbackSpecIso k K K).hom
  let q := IsGalois.tensorProductEquivPi k K
  let e : (Z ⊗ Z).left ⟶ Spec (.of (Π σ, R σ)) :=
    ε ≫ Spec.map (CommRingCat.ofHom q.symm.toRingEquiv.toRingHom)
  have hq : IsIso (CommRingCat.ofHom q.symm.toRingEquiv.toRingHom) :=
    (q.symm.toRingEquiv.toCommRingCatIso).isIso_hom
  have hε : IsIso ε := inferInstanceAs (IsIso (pullbackSpecIso k K K).hom)
  have he : IsIso e := inferInstance
  suffices h : IsIso (θ.left ≫ e) from IsIso.of_isIso_comp_right θ.left e
  have hleg : ∀ σ : K ≃ₐ[k] K, (constantGroupSchemeLeg Z σ).left ≫ θ.left ≫ e =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : K ≃ₐ[k] K => K) σ)) := by
    intro σ
    have h1 : constantGroupSchemeLeg Z σ ≫ θ = lift (𝟙 Z) (specAut k K σ) := by
      have h2 : constantGroupSchemeLeg Z σ ≫ fst G Z = constPoint _ σ Z :=
        constantGroupSchemeLeg_fst Z σ
      have h2' : constantGroupSchemeLeg Z σ ≫ snd G Z = 𝟙 Z := constantGroupSchemeLeg_snd Z σ
      simp only [θ, comp_lift, a.comp_smul, h2, h2']
      rw [pointActionOfAut_constPoint, Category.id_comp]
      change lift _ (specAut k K σ⁻¹⁻¹) = _
      rw [inv_inv]
    have h3 : (lift (𝟙 Z) (specAut k K σ)).left ≫ ε =
        Spec.map (CommRingCat.ofHom (IsGalois.tensorEvalAlgHom σ).toRingHom) := by
      rw [← Iso.eq_comp_inv]
      have hf : (pullbackSpecIso k K K).inv ≫ pullback.fst Z.hom (specOver k K).hom = _ :=
        pullbackSpecIso_inv_fst k K K
      have hs : (pullbackSpecIso k K K).inv ≫ pullback.snd Z.hom (specOver k K).hom = _ :=
        pullbackSpecIso_inv_snd k K K
      apply pullback.hom_ext
      · rw [Category.assoc, hf, ← Spec.map_comp]
        have h4 : (lift (𝟙 Z) (specAut k K σ)).left ≫ (fst Z Z).left = 𝟙 _ := by
          rw [← Over.comp_left, lift_fst]
          rfl
        refine h4.trans ?_
        change 𝟙 (Spec (.of K)) = _
        rw [← Spec.map_id]
        congr 1
        ext x
        simp
      · rw [Category.assoc, hs, ← Spec.map_comp]
        have h4 : (lift (𝟙 Z) (specAut k K σ)).left ≫ (snd Z Z).left =
            Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) := by
          rw [← Over.comp_left, lift_snd]
          rfl
        refine h4.trans ?_
        congr 1
        ext x
        simp
    rw [← Category.assoc, ← Over.comp_left, h1, reassoc_of% h3, ← Spec.map_comp]
    congr 1
    ext x
    have h5 := congrFun (q.apply_symm_apply x) σ
    exact h5
  let c₁ : IsColimit (Cofan.mk (G ⊗ Z).left fun σ : K ≃ₐ[k] K =>
      (constantGroupSchemeLeg Z σ).left) :=
    isColimitCofanMkObjOfIsColimit (Over.forget (Spec (.of k))) _ _
      (isColimit_constantGroupSchemeTensorCofan (G := K ≃ₐ[k] K) Z)
  let d := (coproductIsCoproduct fun _ : K ≃ₐ[k] K => Z.left).coconePointUniqueUpToIso c₁
  have hd : d.hom ≫ θ.left ≫ e = sigmaSpec R := by
    refine Sigma.hom_ext _ _ fun σ => ?_
    have h7 : Sigma.ι (fun _ : K ≃ₐ[k] K => Z.left) σ ≫ d.hom = (constantGroupSchemeLeg Z σ).left :=
      IsColimit.comp_coconePointUniqueUpToIso_hom _ c₁ ⟨σ⟩
    rw [reassoc_of% h7, hleg]
    exact (ι_sigmaSpec R σ).symm
  have h8 : IsIso (d.hom ≫ θ.left ≫ e) := hd ▸ inferInstance
  exact IsIso.of_isIso_comp_left d.hom _

/-- 3ULFIl_2Wis-20037 (5:33:57) [prop], first assertion. Let `K/k` be finite Galois with group `Γ`.
A descent datum on a `K`-scheme `X'` relative to `K/k` is equivalent to an action of `Γ` on `X'`
compatible with that on `Spec K`. -/
@[buffalo "3ULFIl_2Wis-20037"]
noncomputable def galoisDescentStructureEquiv [FiniteDimensional k K] [IsGalois k K]
    (V : Over (Spec (.of K))) :
    DescentStructure (g := Spec.map (CommRingCat.ofHom (algebraMap k K))) V ≃
      CompatAut (galoisAut k K) V :=
  descentStructureEquivAut (isPseudoTorsor_spec_galois k K)

end Galois

end Buffalo.AG
