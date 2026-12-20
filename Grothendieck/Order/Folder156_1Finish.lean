/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_1
import Grothendieck.Attr

/-!
# Folder 156-1: Corollaires 1–4 of pages 5–6, in any model

1.1 of `docs/registers/geometrie-des-formes/chapter-1-segments.md`: the four corollaries of F1 and
F2, for any data satisfying the axioms (`Data.Axioms`), not only for a model which is a single
segment. Only `bd_pair`, `bd_sub`, F1 and F2 are used.

## Main results

* Cor. 1, p. 5: `I°` is infinite (`Data.Axioms.cor1_p5`). The page: « découle de la condition
  de divisibilité ». The proof is the reading's: `z ∈ I°` gives `z' ∈ (I_{x,z})°`, and
  `I_{x,z'} ⊊ I_{x,z}` (F1, F2); a finite `I°` would have a smallest `I_{x,z}`.
* Cor. 2, p. 5: in F2, the inclusions `J̃ ⊂ Ĩ_{x,z}` and `J̃ ⊂ Ĩ_{y,z}` exclude each other
  (`Data.Axioms.cor2_p5`), for any segment `J`: its two extremities would lie in
  `Ĩ_{x,z} ∩ Ĩ_{y,z} = {z}`.
* Cor. 3, pp. 5–6: `J ↦ ∂J` is injective on `S_I` (`Data.Axioms.cor3a_p5`); its image contains
  the pairs meeting `∂I` (`Data.Axioms.cor3b_p5`); for `u ≠ v` in `I°`, `{u, v}` is in the image
  iff `v ∈ Ĩ_{x,u} ∪ Ĩ_{y,u}` iff `u ∈ Ĩ_{x,v} ∪ Ĩ_{y,v}` (`Data.Axioms.cor3c_p6`).
* Cor. 4, p. 6: `Ĩ = J̃ ⇒ I = J` (`Data.Axioms.cor4_p6`).

The page proves only Cor. 1, in one word; the proofs are those of the footnote of the reading.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter I, Folder 156-1, pp. 5–6 (reading
  `transcripts/156-1/156-1.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_1

open Set

namespace Data

variable {L S : Type*} {M : Data L S}

namespace Axioms

variable (hM : M.Axioms)
include hM

omit hM in
theorem mem_intr_of {I : S} {x y z : L} (hI : M.bd I = {x, y}) (hz : z ∈ M.car I) (hx : z ≠ x)
    (hy : z ≠ y) : z ∈ M.intr I :=
  ⟨hz, by rw [hI]; simp [hx, hy]⟩

theorem eq_of_mem_inter {I Jx Jy : S} {x y z w : L} (hI : M.bd I = {x, y}) (hz : z ∈ M.intr I)
    (hJx : M.IsSub I x z Jx) (hJy : M.IsSub I y z Jy) (h1 : w ∈ M.car Jx) (h2 : w ∈ M.car Jy) :
    w = z := by
  have := (hM.F2 I x y z hI hz Jx Jy hJx hJy).1
  have hw : w ∈ M.car Jx ∩ M.car Jy := ⟨h1, h2⟩
  rw [this] at hw
  exact hw

/-- **Cor. 2** (page 5): in F2, the inclusions `J̃ ⊂ Ĩ_{x,z}` and `J̃ ⊂ Ĩ_{y,z}` exclude each
other. -/
@[montpellier "156-1, 5"]
theorem cor2_p5 {I J Jx Jy : S} {x y z : L} (hI : M.bd I = {x, y}) (hz : z ∈ M.intr I)
    (hJx : M.IsSub I x z Jx) (hJy : M.IsSub I y z Jy) :
    ¬ (M.car J ⊆ M.car Jx ∧ M.car J ⊆ M.car Jy) := by
  rintro ⟨h1, h2⟩
  obtain ⟨u, v, huv, hJ⟩ := hM.bd_pair J
  have hu := hM.eq_of_mem_inter hI hz hJx hJy (h1 (hM.left_mem hJ)) (h2 (hM.left_mem hJ))
  have hv := hM.eq_of_mem_inter hI hz hJx hJy (h1 (hM.right_mem hJ)) (h2 (hM.right_mem hJ))
  exact huv (hu.trans hv.symm)

/-- **Cor. 3 b)** (page 5): every pair `{x, w}` of lieux of `I` with `x ∈ ∂I` bounds a segment of
`S_I` (F1). -/
@[montpellier "156-1, 5"]
theorem cor3b_p5 {I : S} {x w : L} (hx : x ∈ M.bd I) (hw : w ∈ M.car I) (hwx : w ≠ x) :
    ∃ J, M.car J ⊆ M.car I ∧ M.bd J = {x, w} :=
  (hM.F1 I x hx w hw hwx).exists

/-- **Cor. 3 a)** (page 5): `J ↦ ∂J` is injective on `S_I`. -/
@[montpellier "156-1, 5"]
theorem cor3a_p5 {I J J' : S} (hJ : M.car J ⊆ M.car I) (hJ' : M.car J' ⊆ M.car I)
    (e : M.bd J = M.bd J') : J = J' := by
  obtain ⟨x, y, hxy, hI⟩ := hM.bd_pair I
  obtain ⟨u, v, huv, hJu⟩ := hM.bd_pair J
  have hJ'u : M.bd J' = {u, v} := e ▸ hJu
  have hx : x ∈ M.bd I := by rw [hI]; simp
  have hy : y ∈ M.bd I := by rw [hI]; simp
  -- an extremity of `J` in `∂I`
  have side : ∀ a b : L, a ∈ M.bd I → a ≠ b → M.bd J = {a, b} → M.bd J' = {a, b} → J = J' :=
    fun a b ha hab h1 h2 => hM.sub_unique ha (hJ (hM.right_mem h1)) hab.symm ⟨hJ, h1⟩ ⟨hJ', h2⟩
  by_cases hu : u ∈ M.bd I
  · exact side u v hu huv hJu hJ'u
  by_cases hv : v ∈ M.bd I
  · rw [pair_comm] at hJu hJ'u
    exact side v u hv huv.symm hJu hJ'u
  have hux : u ≠ x := fun h => hu (h ▸ hx)
  have huy : u ≠ y := fun h => hu (h ▸ hy)
  have huI := mem_intr_of hI (hJ (hM.left_mem hJu)) hux huy
  obtain ⟨Ix, hIx⟩ := hM.cor3b_p5 hx (hJ (hM.left_mem hJu)) hux
  obtain ⟨Iy, hIy⟩ := hM.cor3b_p5 hy (hJ (hM.left_mem hJu)) huy
  have hF2 := (hM.F2 I x y u hI huI Ix Iy hIx hIy).2
  have hm : u ∈ M.bd J := by rw [hJu]; simp
  have hm' : u ∈ M.bd J' := by rw [hJ'u]; simp
  -- inside one of the two halves, F1 there
  have inside : ∀ P, M.bd P = {x, u} ∨ M.bd P = {y, u} → M.car J ⊆ M.car P →
      M.car J' ⊆ M.car P → J = J' := fun P hP h1 h2 =>
    hM.sub_unique (P := P) (by rcases hP with hP | hP <;> rw [hP] <;> simp)
      (h1 (hM.right_mem hJu)) huv.symm ⟨h1, hJu⟩ ⟨h2, hJ'u⟩
  rcases hF2 J hJ hm with h1 | h1 <;> rcases hF2 J' hJ' hm' with h2 | h2
  · exact inside Ix (Or.inl hIx.2) h1 h2
  · exact absurd (hM.eq_of_mem_inter hI huI hIx hIy (h1 (hM.right_mem hJu))
      (h2 (hM.right_mem hJ'u))) huv.symm
  · exact absurd (hM.eq_of_mem_inter hI huI hIx hIy (h2 (hM.right_mem hJ'u))
      (h1 (hM.right_mem hJu))) huv.symm
  · exact inside Iy (Or.inr hIy.2) h1 h2

/-- The equivalence of Cor. 3 c) with `u` as pivot. -/
theorem cor3c_aux {I Ixu Iyu : S} {x y u v : L} (hI : M.bd I = {x, y}) (hu : u ∈ M.intr I)
    (huv : u ≠ v) (hIx : M.IsSub I x u Ixu) (hIy : M.IsSub I y u Iyu) :
    (∃ J, M.car J ⊆ M.car I ∧ M.bd J = {u, v}) ↔ v ∈ M.car Ixu ∪ M.car Iyu := by
  constructor
  · rintro ⟨J, hJ, hJb⟩
    rcases (hM.F2 I x y u hI hu Ixu Iyu hIx hIy).2 J hJ (by rw [hJb]; simp) with h | h
    · exact Or.inl (h (hM.right_mem hJb))
    · exact Or.inr (h (hM.right_mem hJb))
  · intro hv
    have half : ∀ P, M.IsSub I x u P ∨ M.IsSub I y u P → v ∈ M.car P →
        ∃ J, M.car J ⊆ M.car I ∧ M.bd J = {u, v} := fun P hP hvP => by
      have hP' : M.car P ⊆ M.car I := by rcases hP with hP | hP <;> exact hP.1
      have huP : u ∈ M.bd P := by rcases hP with hP | hP <;> rw [hP.2] <;> simp
      obtain ⟨J, hJ, -⟩ := hM.F1 P u huP v hvP huv.symm
      exact ⟨J, hJ.1.trans hP', hJ.2⟩
    rcases hv with hv | hv
    · exact half Ixu (Or.inl hIx) hv
    · exact half Iyu (Or.inr hIy) hv

/-- **Cor. 3 c)** (pages 5–6): for distinct `u, v ∈ I°`, `{u, v}` bounds a segment of `S_I` iff
`v ∈ Ĩ_{x,u} ∪ Ĩ_{y,u}` iff `u ∈ Ĩ_{x,v} ∪ Ĩ_{y,v}`. -/
@[montpellier "156-1, 5–6"]
theorem cor3c_p6 {I Ixu Iyu Ixv Iyv : S} {x y u v : L} (hI : M.bd I = {x, y})
    (hu : u ∈ M.intr I) (hv : v ∈ M.intr I) (huv : u ≠ v) (hIxu : M.IsSub I x u Ixu)
    (hIyu : M.IsSub I y u Iyu) (hIxv : M.IsSub I x v Ixv) (hIyv : M.IsSub I y v Iyv) :
    ((∃ J, M.car J ⊆ M.car I ∧ M.bd J = {u, v}) ↔ v ∈ M.car Ixu ∪ M.car Iyu) ∧
      ((∃ J, M.car J ⊆ M.car I ∧ M.bd J = {u, v}) ↔ u ∈ M.car Ixv ∪ M.car Iyv) := by
  refine ⟨hM.cor3c_aux hI hu huv hIxu hIyu, ?_⟩
  rw [pair_comm]
  exact hM.cor3c_aux hI hv huv.symm hIxv hIyv

/-- An extremity of `I` in `∂J`, with `J̃ = Ĩ`, gives `J = I` (F1, F2). -/
theorem eq_of_car_eq_of_mem {I J : S} {x y : L} (hI : M.bd I = {x, y}) (h : M.car I = M.car J)
    (hx : x ∈ M.bd J) : J = I := by
  have hxy := hM.ne_of_bd hI
  have hxI : x ∈ M.bd I := by rw [hI]; simp
  have hyI : y ∈ M.bd I := by rw [hI]; simp
  obtain ⟨u, v, huv, hJ⟩ := hM.bd_pair J
  obtain ⟨w, hJw, hwx⟩ : ∃ w, M.bd J = {x, w} ∧ w ≠ x := by
    rw [hJ] at hx
    rcases hx with rfl | rfl
    · exact ⟨v, hJ, huv.symm⟩
    · exact ⟨u, by rw [hJ, pair_comm], huv⟩
  have hwI : w ∈ M.car I := h ▸ hM.right_mem hJw
  by_cases hwy : w = y
  · subst hwy
    exact hM.sub_unique hxI hwI hwx ⟨h.ge, hJw⟩ ⟨subset_rfl, hI⟩
  · obtain ⟨Jy, hJy⟩ := hM.cor3b_p5 hyI hwI hwy
    have := hM.eq_of_mem_inter hI (mem_intr_of hI hwI hwx hwy) ⟨h.ge, hJw⟩ hJy
      (h ▸ hM.right_mem hI) (hM.left_mem hJy.2)
    exact absurd this.symm hwy

/-- **Cor. 4** (page 6): a segment is determined by its lieux. -/
@[montpellier "156-1, 6"]
theorem cor4_p6 {I J : S} (h : M.car I = M.car J) : I = J := by
  obtain ⟨x, y, hxy, hI⟩ := hM.bd_pair I
  by_cases hx : x ∈ M.bd J
  · exact (hM.eq_of_car_eq_of_mem hI h hx).symm
  by_cases hy : y ∈ M.bd J
  · rw [pair_comm] at hI
    exact (hM.eq_of_car_eq_of_mem hI h hy).symm
  obtain ⟨u, v, huv, hJ⟩ := hM.bd_pair J
  have hxI : x ∈ M.bd I := by rw [hI]; simp
  have hyI : y ∈ M.bd I := by rw [hI]; simp
  have huJ : u ∈ M.bd J := by rw [hJ]; simp
  have hux : u ≠ x := fun e => hx (e ▸ huJ)
  have huy : u ≠ y := fun e => hy (e ▸ huJ)
  have huI : u ∈ M.car I := h ▸ hM.left_mem hJ
  obtain ⟨Ix, hIx⟩ := hM.cor3b_p5 hxI huI hux
  obtain ⟨Iy, hIy⟩ := hM.cor3b_p5 hyI huI huy
  have hint := mem_intr_of hI huI hux huy
  rcases (hM.F2 I x y u hI hint Ix Iy hIx hIy).2 J h.ge huJ with hs | hs
  · exact absurd (hM.eq_of_mem_inter hI hint hIx hIy (hs (h ▸ hM.right_mem hI))
      (hM.left_mem hIy.2)) huy.symm
  · exact absurd (hM.eq_of_mem_inter hI hint hIx hIy (hM.left_mem hIx.2)
      (hs (h ▸ hM.left_mem hI))) hux.symm

/-- For `z ∈ I°`, some `z' ∈ I°` has `Ĩ_{x,z'} ⊊ Ĩ_{x,z}` (F1, F2). -/
theorem exists_smaller {I P : S} {x y z : L} (hI : M.bd I = {x, y}) (hz : z ∈ M.intr I)
    (hP : M.IsSub I x z P) : ∃ z' ∈ M.intr I, ∃ P', M.IsSub I x z' P' ∧ M.car P' ⊂ M.car P := by
  have hxI : x ∈ M.bd I := by rw [hI]; simp
  have hyI : y ∈ M.bd I := by rw [hI]; simp
  have hzx : z ≠ x := fun e => hz.2 (e ▸ hxI)
  have hzy : z ≠ y := fun e => hz.2 (e ▸ hyI)
  obtain ⟨z', hz'⟩ := hM.F2_intr P
  have hz'x : z' ≠ x := fun e => hz'.2 (by rw [hP.2, e]; simp)
  have hz'z : z' ≠ z := fun e => hz'.2 (by rw [hP.2, e]; simp)
  have hz'I : z' ∈ M.car I := hP.1 hz'.1
  obtain ⟨Iy, hIy⟩ := hM.cor3b_p5 hyI hz.1 hzy
  have hz'y : z' ≠ y := by
    rintro rfl
    exact hzy (hM.eq_of_mem_inter hI hz hP hIy hz'.1 (hM.left_mem hIy.2)).symm
  have hz'int := mem_intr_of hI hz'I hz'x hz'y
  have hxP : x ∈ M.bd P := by rw [hP.2]; simp
  obtain ⟨P', hP', -⟩ := hM.F1 P x hxP z' hz'.1 hz'x
  obtain ⟨Q, hQ, -⟩ := hM.F1 P z (by rw [hP.2]; simp) z' hz'.1 hz'z
  refine ⟨z', hz'int, P', ⟨hP'.1.trans hP.1, hP'.2⟩, hP'.1, fun hsub => hz'z ?_⟩
  have hPb : M.bd P = {x, z} := hP.2
  have := hM.eq_of_mem_inter hPb hz' hP' ⟨hQ.1, by rw [hQ.2, pair_comm]⟩
    (hsub (hM.right_mem hPb)) (hM.left_mem hQ.2)
  exact this.symm

/-- **Cor. 1** (page 5): the interior `I°` of a segment is infinite. -/
@[montpellier "156-1, 5"]
theorem cor1_p5 (I : S) : (M.intr I).Infinite := by
  classical
  obtain ⟨x, y, -, hI⟩ := hM.bd_pair I
  have hxI : x ∈ M.bd I := by rw [hI]; simp
  have hex : ∀ z, ∃ P, z ∈ M.intr I → M.IsSub I x z P := fun z => by
    by_cases hz : z ∈ M.intr I
    · obtain ⟨P, hP⟩ := hM.cor3b_p5 hxI hz.1 (fun e => hz.2 (e ▸ hxI))
      exact ⟨P, fun _ => hP⟩
    · exact ⟨I, fun h => absurd h hz⟩
  choose seg hseg using hex
  intro hfin
  obtain ⟨z, hz, hmin⟩ := hfin.exists_minimalFor (fun z => M.car (seg z)) _ (hM.F2_intr I)
  obtain ⟨z', hz', P', hP', hlt⟩ := hM.exists_smaller hI hz (hseg z hz)
  have e : seg z' = P' := hM.sub_unique hxI hz'.1 (fun h => hz'.2 (h ▸ hxI)) (hseg z' hz') hP'
  have hle : M.car (seg z') ≤ M.car (seg z) := e ▸ hlt.le
  exact hlt.2 (e ▸ hmin hz' hle)

end Axioms

end Data

end Grothendieck.Folder156_1
