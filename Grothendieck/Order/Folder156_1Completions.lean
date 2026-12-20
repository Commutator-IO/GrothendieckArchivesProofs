/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_1Orientation
import Grothendieck.Attr

/-!
# Folder 156-1, Corollaire 1 (page 7): what a counter-model must look like

`Folder156_1Orientation.lean` showed that a failure of Corollaire 1 at `(I, x)` forces a digon
(`Data.Axioms.exists_digon_of_not_cor1At`). This file locates the gap once more, without
settling it: in a failure, *every* initial piece of the segment `K_{x,v}` given by F3 contains
both a lieu of `I ∖ {x}` and a lieu off `I`. The segment must therefore enter and leave `I`
arbitrarily close to `x` along `K`, while staying away from `I_{x,u}`.

## Main results

* `Data.Axioms.not_sub_of_branch_disjoint` — a sub-segment `I_{x,w}` of `I` is never contained
  in a segment `K_{x,v}` that meets `I_{x,u}` only in `x` (F1, F′3): the core of the digon
  argument of `exists_digon_of_not_cor1At`, isolated;
* `Data.Axioms.interleave_of_not_cor1At` — if Corollaire 1 fails at `(I, x)`, `x` regular, then
  for `K_{x,v}` meeting `I_{x,u}` only in `x` and every `v' ≠ x` on it, the piece
  `(K_{x,v})_{x,v'}` contains a lieu `w ≠ x` of `I` (otherwise the sketch of page 7 goes through,
  `cor1At_iff`) and a lieu `z ∉ Ĩ` (otherwise it would be the sub-segment `I_{x,v'}` of `I`, by
  the uniqueness in F1, which the previous point excludes).

## What is still open

Corollaire 1 (1.2) and Corollaire 2 (1.3) under F1–F5, F′3 alone, and the orientation theorem
of pages 15–17 (1.6) in general. No model of F1–F5, F′3 where Corollaire 1 fails was built, and
no proof was found. By `interleave_of_not_cor1At`, a counter-model has no first point where `K`
leaves or meets `I`: the order of a segment would need gaps (as over `ℚ`) at which `K` crosses
in and out of `I`, the junctions sitting at the gaps so that no lieu has order three (F5). Such
a model (a line over `ℚ` with infinitely many handles attached at irrational cuts accumulating
on the far side of `I`, and `K` running through them towards `x`) was sketched by hand; checking
F2 and the uniqueness in F4 for all the segments it generates was not done, and it is not
claimed here. For 1.6, a non-orientable model would need a loop of overlapping segments
reversing the order (`orientable_iff`); the same kind of gaps would be needed, and nothing was
built.

## Where the two transcriptions differ

See `Folder156_1.lean` (page 7: the margin beside Corollaire 1) and
`Folder156_1Orientation.lean` (pages 15–17). Nothing new is read here.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter I, third draft, Folder 156-1,
  pp. 5–8 (reading `transcripts/156-1/156-1.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_1

open Set

namespace Data

variable {L S : Type*} {M : Data L S}

namespace Axioms

variable (hM : M.Axioms)
include hM

/-- A sub-segment `I_{x,w}`, `w ≠ x`, is not contained in a segment `Kv` that meets a
sub-segment `I_{x,u}`, `u ≠ x`, only in `x`: by F′3 the two sub-segments of `I` issued from `x`
share an initial piece (the core of `exists_digon_of_not_cor1At`). -/
theorem not_sub_of_branch_disjoint {I Iu J Kv : S} {x y u w : L} (hI : M.bd I = {x, y})
    (hIu : M.IsSub I x u Iu) (hux : u ≠ x) (hJ : M.IsSub I x w J) (hwx : w ≠ x)
    (hdis : M.car Iu ∩ M.car Kv = {x}) (hJKv : M.car J ⊆ M.car Kv) : False := by
  have hxI : x ∈ M.bd I := by rw [hI]; simp
  have huI : u ∈ M.car I := hIu.1 (hM.right_mem hIu.2)
  have hwI : w ∈ M.car I := hJ.1 (hM.right_mem hJ.2)
  have hdis' : M.car Iu ∩ M.car J ⊆ {x} := fun t ht => hdis.subset ⟨ht.1, hJKv ht.2⟩
  by_cases huy : u = y
  · have : Iu = I := hM.sub_unique hxI huI hux hIu ⟨subset_rfl, huy ▸ hI⟩
    rw [this] at hdis'
    exact hwx (hdis' ⟨hwI, hM.right_mem hJ.2⟩)
  by_cases hwy : w = y
  · have : J = I := hM.sub_unique hxI hwI hwx hJ ⟨subset_rfl, hwy ▸ hI⟩
    rw [this] at hdis'
    exact hux (hdis' ⟨hM.right_mem hIu.2, huI⟩)
  have hu : u ∈ M.intr I := ⟨huI, by rw [hI]; rintro (e | e); exacts [hux e, huy e]⟩
  have hw : w ∈ M.intr I := ⟨hwI, by rw [hI]; rintro (e | e); exacts [hwx e, hwy e]⟩
  obtain ⟨t, ht, hT⟩ := hM.F3' I x hxI u hu w hw
  have htx : t ≠ x := fun e => ht.2 (e ▸ hxI)
  obtain ⟨Tt, hTt, -⟩ := hM.F1 I x hxI t ht.1 htx
  exact htx (hdis' (hT Iu J Tt hIu hJ hTt (hM.right_mem hTt.2)))

/-- **Corollaire 1, page 7: the shape of a failure.** Let `x` be regular, `∂I = {x, y}`, and
`Kv = K_{x,v}` a segment issued from `x` meeting `I_{x,u}` only in `x`, as F3 provides
(`exists_branch_disjoint`). If Corollaire 1 fails at `(I, x)`, every initial piece
`P = (K_{x,v})_{x,v'}`, `v' ≠ x`, contains a lieu `w ≠ x` of `I` and a lieu `z` off `I`. -/
theorem interleave_of_not_cor1At {I Iu Kv P : S} {x y u v' : L} (hx : M.Regular x)
    (hI : M.bd I = {x, y}) (hc : ¬ M.Cor1At I x y) (hIu : M.IsSub I x u Iu) (hux : u ≠ x)
    (hdis : M.car Iu ∩ M.car Kv = {x}) (hP : M.IsSub Kv x v' P) (hv'x : v' ≠ x) :
    (∃ w ∈ M.car P, w ∈ M.car I ∧ w ≠ x) ∧ ∃ z ∈ M.car P, z ∉ M.car I := by
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    refine hc ((hM.cor1At_iff hx hI).2 ⟨P, v', hP.2, Subset.antisymm
      (fun t ht => hno t ht.1 ht.2) ?_⟩)
    rw [singleton_subset_iff]
    exact ⟨hM.left_mem hP.2, hM.left_mem hI⟩
  · by_contra hno
    push Not at hno
    exact hM.not_sub_of_branch_disjoint hI hIu hux ⟨fun t ht => hno t ht, hP.2⟩ hv'x hdis hP.1

end Axioms

end Data

end Grothendieck.Folder156_1
