/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Trihexagon
import Grothendieck.Attr

/-!
# Folder 74: the orbits of the group of a trihexagon on the triads (page 60)

`T0 = {X₀, X₁, X₂}` is a partition of the 27 lines into three bitriangles, and `stabT` its group
(of order `1296`, `Folder74Trihexagon.card_stabT`).

## Main results

* `page60_orbits`: `stabT` has four orbits on the 720 triads, of sizes `18`, `162`, `216`, `324`
  (« trois » corrected to « quatre » on the page): the 18 triads contained in one of the `X_α`
  (`orb_zero`), the 216 meeting each `X_α` in one line (`orb_two`), and two orbits of triads
  meeting one `X_α` in two lines and another in one (`orb_one_three`), told apart by `phc`.

## Implementation notes

Transitivity: spanning trees of the four orbits under three explicit generators of `stabT`
(`gtab`), checked by the kernel (`chk`). Separation: the invariant `kap`, a pair of numbers
computed from the intersections with the pavés of `T0`, is constant on each orbit with four
different values. The four computed orbits are disjoint and have `720` elements in all, hence
cover the triads (`card_triads`).

## Not formalised

The names « types I, II, III » of the page: its drawings are not reproduced, and the three
orbits outside the `X_α` are not matched with them.

## References

* A. Grothendieck, folder 74, p. 60; modernised reading `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74Orbits

open Function Folder69 Folder69Skew Folder74Lines Folder74Counts Folder74Hexagons
  Folder74 Folder74Orders Folder74Groups Folder74Positions Folder74Trihexagon

theorem mem_stabT_of_fwd {g : C ≃g C} (h : ∀ Z ∈ T0, Z.image g ∈ T0) : g ∈ stabT := by
  have sub : T0.image (Finset.image g) ⊆ T0 := fun W hW => by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hW
    exact h V hV
  have hs : T0.image (Finset.image g) = T0 := Finset.eq_of_subset_of_card_le sub
    (Finset.card_image_of_injective T0 (Finset.image_injective g.injective)).ge
  intro Z
  refine ⟨h Z, fun hZ => ?_⟩
  rw [← hs] at hZ
  obtain ⟨V, hV, e⟩ := Finset.mem_image.1 hZ
  rwa [← Finset.image_injective g.injective e]

theorem T0_image {g : C ≃g C} (hg : g ∈ stabT) : T0.image (Finset.image g) = T0 := by
  refine Finset.eq_of_subset_of_card_le (fun W hW => ?_)
    (Finset.card_image_of_injective T0 (Finset.image_injective g.injective)).ge
  obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hW
  exact (hg V).1 hV

/-- Three generators of the stabiliser of `T0` (`c3` and two others), as tables. -/
def gtab : Fin 3 → Fin 27 → Fin 27 :=
  ![![3, 9, 26, 15, 19, 22, 4, 10, 25, 14, 18, 21, 24, 11,
      6, 7, 8, 5, 0, 1, 2, 17, 13, 12, 23, 20, 16],
    ![2, 12, 8, 19, 20, 18, 1, 13, 7, 22, 23, 21, 6, 17,
      10, 11, 9, 0, 25, 24, 26, 4, 5, 3, 14, 16, 15],
    ![10, 9, 11, 12, 13, 17, 25, 26, 24, 2, 1, 0, 5, 3,
      22, 19, 15, 4, 21, 18, 14, 23, 20, 16, 6, 7, 8]]

/-- Spanning tree of the orbit 0: `(t, k, p)` means `t = gtab k (p)`. -/
def cert0 : List (ℕ × ℕ × ℕ) :=
  [(2456, 0, 29), (1686, 1, 29), (6842, 2, 29), (10627, 0, 2456), (11470, 1, 2456),
    (18197, 0, 1686), (4571, 1, 1686), (3966, 2, 1686), (10713, 0, 6842), (15926, 1, 6842),
    (931, 0, 11470), (13655, 2, 11470), (12227, 0, 18197), (3211, 0, 4571), (179, 2, 3966),
    (9116, 0, 15926), (2300, 1, 15926)]

/-- Spanning tree of the orbit 1: `(t, k, p)` means `t = gtab k (p)`. -/
def cert1 : List (ℕ × ℕ × ℕ) :=
  [(2447, 0, 48), (1578, 1, 48), (6854, 2, 48), (4038, 0, 2447), (535, 1, 2447), (14525, 0, 1578),
    (4610, 1, 1578), (3955, 2, 1578), (9144, 0, 6854), (2804, 1, 6854), (799, 2, 6854),
    (4585, 0, 4038), (7605, 1, 4038), (12928, 2, 4038), (823, 0, 535), (1617, 1, 535),
    (7796, 2, 535), (1184, 0, 14525), (10635, 1, 14525), (4608, 2, 14525), (1591, 0, 4610),
    (944, 1, 4610), (10879, 2, 4610), (8608, 0, 3955), (12900, 1, 3955), (98, 2, 3955),
    (186, 0, 9144), (4669, 1, 9144), (4234, 2, 9144), (9114, 0, 2804), (2341, 1, 2804),
    (9200, 2, 2804), (6101, 0, 799), (6087, 1, 799), (6873, 2, 799), (3199, 0, 4585),
    (877, 1, 4585), (15281, 2, 4585), (507, 0, 7605), (15955, 1, 7605), (159, 1, 12928),
    (3422, 2, 12928), (9226, 1, 823), (2442, 2, 823), (16685, 0, 1617), (6228, 1, 1617),
    (4688, 2, 1617), (72, 0, 7796), (17468, 1, 7796), (1128, 2, 7796), (6982, 2, 1184),
    (4586, 0, 10635), (7601, 1, 10635), (4909, 2, 10635), (133, 0, 4608), (943, 1, 4608),
    (15982, 2, 4608), (14417, 0, 1591), (6284, 1, 1591), (5413, 2, 1591), (6847, 0, 944),
    (4937, 0, 10879), (7684, 1, 10879), (9957, 0, 8608), (3072, 1, 8608), (563, 2, 8608),
    (152, 0, 12900), (3506, 2, 12900), (2337, 0, 98), (73, 1, 98), (3198, 2, 98), (2318, 0, 186),
    (797, 1, 186), (9958, 0, 4234), (3069, 1, 4234), (12956, 2, 4234), (5424, 0, 9114),
    (1156, 0, 2341), (13659, 1, 2341), (9225, 2, 2341), (1698, 0, 9200), (4643, 1, 9200),
    (10663, 0, 6101), (5530, 1, 6101), (5502, 0, 6873), (8524, 0, 3199), (6880, 0, 877),
    (1910, 0, 15281), (11393, 1, 15281), (5333, 2, 15281), (7880, 2, 507), (9227, 0, 15955),
    (2311, 1, 15955), (5558, 2, 15955), (1854, 1, 159), (4661, 2, 159), (9876, 2, 3422),
    (888, 0, 9226), (1605, 2, 2442), (9115, 0, 16685), (187, 0, 6228), (5398, 1, 6228),
    (15927, 2, 6228), (107, 0, 72), (1699, 1, 72), (7608, 2, 72), (2608, 1, 17468),
    (5335, 2, 17468), (4634, 0, 1128), (7178, 2, 1128), (1882, 2, 6982), (12365, 2, 4586),
    (4881, 0, 7601), (49, 2, 7601), (850, 0, 4909), (13687, 2, 4909), (2720, 0, 133),
    (5386, 2, 133), (6851, 0, 943), (5372, 2, 943), (3310, 1, 15982), (11609, 1, 14417),
    (798, 2, 6847), (836, 1, 4937), (3959, 0, 9957), (125, 1, 9957), (9959, 2, 3072),
    (1551, 0, 563), (1565, 1, 563), (2344, 0, 152), (3203, 2, 152), (2315, 1, 3506),
    (9932, 2, 3506), (9172, 0, 2318), (6114, 1, 797), (188, 2, 5424), (5359, 0, 1156),
    (3954, 1, 1156), (7094, 2, 1156), (50, 0, 13659), (4695, 2, 1698), (74, 2, 6880),
    (1700, 0, 1910), (8412, 2, 1910), (6256, 2, 11393), (16712, 2, 5333), (3065, 2, 9227),
    (2443, 1, 5558), (6127, 1, 1854), (862, 2, 4661), (6153, 0, 9115), (5334, 0, 2608),
    (6877, 1, 2608), (9113, 0, 7178), (9904, 1, 5372), (4609, 0, 3310), (6141, 1, 798),
    (4150, 1, 2344), (942, 0, 9172), (13795, 0, 6114), (4584, 0, 8412)]

/-- Spanning tree of the orbit 2: `(t, k, p)` means `t = gtab k (p)`. -/
def cert2 : List (ℕ × ℕ × ℕ) :=
  [(825, 0, 100), (1995, 1, 100), (7632, 2, 100), (5361, 0, 825), (8362, 1, 825), (6904, 2, 825),
    (1376, 0, 1995), (6234, 1, 1995), (4689, 2, 1995), (510, 0, 7632), (5020, 1, 7632),
    (885, 2, 7632), (5387, 0, 5361), (8392, 1, 5361), (1997, 2, 5361), (1320, 0, 8362),
    (4965, 1, 8362), (153, 2, 8362), (1131, 0, 6904), (4992, 1, 6904), (1611, 2, 6904),
    (6901, 0, 1376), (2526, 1, 1376), (6091, 2, 1376), (129, 0, 4689), (1321, 1, 4689),
    (592, 2, 4689), (104, 0, 510), (1861, 1, 510), (4665, 2, 510), (3260, 0, 5020), (826, 1, 5020),
    (5560, 2, 5020), (7042, 0, 885), (3258, 1, 885), (7043, 2, 885), (4662, 0, 5387),
    (7664, 1, 5387), (1349, 2, 5387), (8391, 0, 8392), (4125, 1, 8392), (101, 2, 8392),
    (1187, 0, 1997), (6261, 1, 1997), (6147, 2, 1997), (3254, 1, 1320), (4640, 2, 1320),
    (3398, 0, 4965), (851, 1, 4965), (103, 0, 153), (1969, 1, 153), (7770, 2, 153),
    (7628, 1, 1131), (4639, 2, 1131), (3290, 0, 4992), (878, 1, 4992), (4939, 2, 4992),
    (620, 0, 1611), (6343, 1, 1611), (8499, 2, 1611), (1608, 2, 6901), (5532, 0, 2526),
    (4690, 1, 2526), (3988, 2, 2526), (6235, 0, 6091), (5368, 1, 6091), (1887, 2, 6091),
    (2665, 0, 129), (1586, 1, 129), (7040, 0, 1321), (3256, 1, 1321), (5369, 2, 1321),
    (2666, 0, 592), (1582, 1, 592), (5396, 2, 592), (1558, 1, 104), (7630, 2, 104),
    (4940, 0, 1861), (6118, 1, 1861), (5422, 2, 1861), (3393, 0, 4665), (860, 1, 4665),
    (1375, 2, 4665), (4010, 2, 3260), (6090, 0, 826), (6900, 2, 826), (6122, 0, 5560),
    (6928, 1, 5560), (5534, 2, 5560), (157, 1, 7042), (537, 0, 3258), (4017, 2, 3258),
    (3983, 0, 7043), (126, 0, 4662), (8361, 0, 7664), (2669, 1, 7664), (3984, 1, 1349),
    (6095, 2, 1349), (3396, 1, 8391), (4126, 0, 4125), (1554, 0, 101), (5749, 0, 6261),
    (5414, 1, 6261), (4911, 2, 6261), (5695, 1, 6147), (591, 2, 6147), (4664, 1, 3254),
    (4018, 2, 3254), (832, 1, 4640), (1915, 2, 4640), (3283, 2, 3398), (4636, 0, 851),
    (7634, 1, 851), (6934, 2, 851), (2553, 0, 103), (1612, 1, 103), (566, 0, 1969),
    (6289, 1, 1969), (5421, 2, 1969), (4122, 0, 7770), (131, 1, 7770), (4884, 0, 7628),
    (4667, 1, 7628), (886, 2, 7628), (3281, 0, 4639), (2023, 2, 4639), (2554, 2, 3290),
    (5506, 2, 4939), (565, 0, 6343), (5694, 2, 6343), (5723, 0, 1608), (8497, 2, 1608),
    (8384, 1, 5532), (4913, 2, 5532), (858, 0, 4690), (511, 2, 4690), (1347, 0, 3988),
    (5389, 1, 6235), (5721, 2, 6235), (7655, 0, 5368), (2024, 2, 5368), (5750, 0, 1887),
    (6143, 1, 1887), (879, 0, 2665), (6398, 1, 1586), (1607, 0, 7040), (1580, 2, 7040),
    (6369, 0, 3256), (4637, 1, 3256), (4011, 2, 3256), (2560, 1, 5369), (1916, 2, 5369),
    (539, 1, 2666), (6371, 0, 1582), (8385, 2, 1582), (2561, 1, 5396), (1160, 0, 1558),
    (6342, 0, 7630), (1158, 2, 6118), (7662, 0, 5422), (154, 0, 3393), (3288, 2, 3393),
    (2531, 1, 860), (6905, 0, 1375), (2527, 1, 1375), (5362, 2, 1375), (4693, 0, 4010),
    (7767, 1, 4010), (2668, 2, 4010), (5505, 0, 6900), (7769, 2, 157), (833, 0, 537),
    (1860, 1, 537), (8500, 0, 4017), (4966, 1, 8361), (156, 2, 8361), (4123, 2, 3984),
    (128, 1, 3396), (3395, 2, 4126), (6148, 1, 1554), (5561, 2, 5749), (4885, 2, 4911),
    (1584, 0, 4664), (1132, 2, 4664), (6927, 0, 832), (5415, 2, 1915), (1968, 0, 7634),
    (5021, 1, 7634), (1559, 2, 6934), (2530, 2, 2553), (8496, 2, 1612), (1555, 0, 566),
    (1889, 1, 566), (6116, 2, 566), (6397, 0, 6289), (647, 2, 5421), (7657, 2, 131),
    (1186, 2, 4667), (3987, 1, 886), (6290, 1, 2023), (6144, 0, 2554), (7039, 1, 2554),
    (7772, 0, 5694), (4692, 0, 8384), (853, 0, 4913), (6935, 2, 858), (5394, 2, 511),
    (6120, 0, 5389), (6263, 1, 2024), (618, 2, 6143), (4994, 0, 1607), (8358, 0, 2561),
    (6094, 2, 1160), (646, 0, 6342), (8357, 1, 1158)]

/-- Spanning tree of the orbit 3: `(t, k, p)` means `t = gtab k (p)`. -/
def cert3 : List (ℕ × ℕ × ℕ) :=
  [(2445, 0, 30), (1801, 1, 30), (6843, 2, 30), (5496, 0, 2445), (8554, 1, 2445), (1403, 0, 1801),
    (4614, 1, 1801), (3960, 2, 1801), (10716, 0, 6843), (4991, 1, 6843), (788, 2, 6843),
    (4573, 0, 5496), (7600, 1, 5496), (14471, 2, 5496), (1101, 0, 8554), (4236, 1, 8554),
    (506, 2, 8554), (7016, 0, 1403), (9141, 1, 1403), (4599, 2, 1403), (3562, 0, 4614),
    (932, 1, 4614), (5047, 2, 4614), (589, 0, 3960), (13714, 1, 3960), (480, 2, 3960),
    (185, 0, 10716), (7693, 1, 10716), (4963, 2, 10716), (3253, 0, 4991), (815, 1, 4991),
    (12229, 2, 4991), (7181, 0, 788), (6174, 1, 788), (6875, 2, 788), (3204, 0, 4573),
    (1103, 1, 4573), (1430, 2, 4573), (8526, 0, 7600), (12983, 1, 7600), (1096, 0, 14471),
    (4074, 1, 14471), (6338, 2, 14471), (3257, 1, 1101), (2453, 2, 1101), (13010, 0, 4236),
    (3312, 1, 4236), (4856, 2, 4236), (57, 0, 506), (2159, 1, 506), (7689, 2, 506),
    (6170, 0, 7016), (2452, 1, 7016), (1879, 2, 7016), (4587, 0, 9141), (4655, 1, 9141),
    (4180, 2, 9141), (3319, 0, 4599), (940, 1, 4599), (2131, 2, 4599), (9281, 0, 3562),
    (2639, 1, 3562), (5470, 2, 3562), (4627, 0, 932), (7627, 1, 932), (3479, 0, 5047),
    (1123, 1, 5047), (4588, 2, 5047), (2555, 0, 589), (1571, 1, 589), (7853, 2, 589),
    (479, 0, 13714), (3373, 1, 13714), (5693, 2, 13714), (2339, 0, 480), (58, 1, 480),
    (3209, 2, 480), (2307, 0, 185), (786, 1, 185), (7747, 2, 185), (4880, 0, 7693),
    (7745, 1, 7693), (3284, 0, 4963), (842, 1, 4963), (15226, 2, 4963), (8556, 0, 3253),
    (4853, 1, 3253), (2335, 2, 3253), (6988, 0, 815), (9253, 1, 815), (6902, 2, 815),
    (1694, 0, 12229), (7019, 1, 12229), (9871, 0, 7181), (4072, 1, 7181), (673, 0, 6174),
    (4044, 0, 6875), (505, 0, 3204), (6870, 0, 1103), (2528, 1, 1103), (2446, 2, 1103),
    (7013, 0, 1430), (9169, 1, 1430), (5328, 2, 1430), (3508, 1, 8526), (590, 2, 8526),
    (3986, 0, 12983), (85, 1, 12983), (3371, 2, 12983), (6086, 0, 1096), (5720, 0, 4074),
    (8415, 1, 4074), (4852, 2, 4074), (79, 0, 6338), (5804, 1, 6338), (10797, 2, 6338),
    (4182, 0, 3257), (182, 1, 3257), (3064, 2, 3257), (2722, 1, 2453), (1798, 2, 2453),
    (3982, 0, 13010), (86, 1, 13010), (3368, 2, 13010), (181, 0, 3312), (7855, 1, 3312),
    (10066, 2, 3312), (3063, 0, 4856), (2618, 0, 57), (1693, 1, 57), (7599, 2, 57),
    (12230, 0, 2159), (6253, 1, 2159), (5330, 2, 2159), (4851, 0, 7689), (1346, 2, 7689),
    (4263, 2, 6170), (9870, 0, 2452), (1802, 2, 2452), (5345, 0, 1879), (8443, 2, 1879),
    (1094, 1, 4587), (5075, 2, 4587), (3423, 0, 4655), (1319, 1, 4655), (52, 2, 4655),
    (1102, 0, 4180), (4155, 1, 4180), (12899, 2, 4180), (4907, 0, 3319), (7742, 1, 3319),
    (5476, 2, 3319), (6844, 0, 940), (7127, 2, 940), (15227, 0, 2131), (6226, 1, 2131),
    (4574, 2, 2131), (807, 0, 9281), (5048, 1, 9281), (4041, 2, 9281), (1689, 0, 2639),
    (7100, 1, 2639), (6113, 0, 5470), (6929, 1, 5470), (808, 2, 4627), (8529, 0, 7627),
    (2753, 1, 3479), (3206, 0, 4588), (3957, 0, 2555), (478, 1, 2555), (8387, 2, 1571),
    (1800, 0, 7853), (2834, 1, 7853), (1544, 0, 479), (80, 1, 479), (3200, 2, 479),
    (6365, 0, 3373), (5469, 2, 3373), (7631, 0, 5693), (2308, 1, 5693), (12311, 2, 5693),
    (2726, 0, 58), (2750, 1, 3209), (11472, 0, 2307), (6992, 0, 786), (6175, 1, 786),
    (933, 2, 7747), (10798, 2, 4880), (1150, 2, 7745), (3961, 0, 3284), (7096, 0, 842),
    (9254, 1, 842), (2645, 1, 15226), (5497, 2, 15226), (180, 2, 8556), (53, 1, 4853),
    (8446, 0, 2335), (12898, 1, 2335), (5468, 0, 6988), (3964, 1, 6988), (1991, 2, 6988),
    (51, 0, 9253), (4152, 2, 9253), (4047, 0, 6902), (184, 1, 6902), (8421, 2, 1694),
    (4601, 0, 9871), (6848, 1, 9871), (2614, 2, 9871), (12926, 2, 4072), (1852, 1, 673),
    (4855, 0, 4044), (7797, 2, 505), (59, 2, 6870), (6225, 0, 2446), (1797, 2, 2446),
    (1688, 0, 7013), (1851, 2, 7013), (5343, 0, 9169), (4628, 1, 9169), (4069, 2, 9169),
    (2132, 2, 5328), (5477, 2, 3508), (1543, 1, 590), (3068, 2, 3986), (2611, 0, 85),
    (2450, 1, 3371), (9898, 2, 3371), (5692, 1, 6086), (78, 2, 6086), (183, 0, 8415),
    (7882, 1, 8415), (3427, 2, 4852), (1690, 1, 79), (5384, 2, 79), (809, 1, 182), (1095, 0, 2722),
    (6506, 0, 1798), (8637, 0, 3982), (1963, 1, 86), (814, 0, 181), (7801, 2, 181),
    (1964, 0, 7855), (14469, 0, 3063), (4013, 2, 3063), (5524, 0, 2618), (13713, 0, 7599),
    (4964, 1, 7599), (32, 2, 7599), (5344, 0, 6253), (5357, 1, 6253), (5475, 1, 5330),
    (674, 2, 5330), (113, 0, 4851), (6898, 0, 1346), (2334, 1, 1346), (10094, 0, 4263),
    (7604, 1, 9870), (4616, 1, 1802), (3956, 2, 1802), (939, 0, 8443), (8610, 1, 8443),
    (3481, 1, 3423), (10067, 2, 3423), (5356, 2, 52), (6871, 0, 1102), (617, 0, 4155),
    (10717, 1, 4155), (4854, 2, 4155), (701, 1, 12899), (3315, 2, 12899), (787, 0, 4907),
    (1692, 0, 7742), (7208, 1, 7742), (1122, 2, 7742), (11555, 1, 7127), (4615, 0, 6226),
    (11553, 2, 6226), (3207, 0, 4574), (12982, 2, 4041), (481, 1, 6929), (6172, 1, 808),
    (11474, 1, 2753), (3963, 0, 8387), (6337, 1, 1544), (8360, 2, 1544), (4879, 0, 3200),
    (5777, 1, 6365), (2524, 2, 2308), (9142, 2, 2750), (941, 0, 11472), (1402, 0, 6175),
    (8356, 1, 933), (3202, 1, 10798), (6985, 2, 1150), (1318, 0, 3961), (477, 2, 3961),
    (6171, 2, 2645), (4600, 0, 5497), (6085, 2, 53), (533, 2, 8446), (7658, 1, 5468),
    (2807, 2, 5468), (1796, 1, 51), (7686, 1, 4047), (5329, 1, 1688), (4589, 0, 1851),
    (7936, 0, 5343), (2312, 0, 183), (6533, 0, 1690), (8448, 2, 1690), (2449, 2, 1095),
    (12310, 0, 6506), (6505, 1, 1963), (8418, 2, 1964), (482, 0, 13713), (2642, 0, 674),
    (31, 2, 7604), (6176, 1, 787), (4572, 0, 1122), (934, 1, 4615), (5776, 2, 4615),
    (7124, 0, 1402)]


theorem gtab_spec : ∀ k, (∀ u v, gtab k u = gtab k v → u = v) ∧
    ∀ u v, mt (gtab k u) (gtab k v) = mt u v := by
  decide +kernel

/-- The generator `gtab k` as an automorphism. -/
noncomputable def gen (k : Fin 3) : C ≃g C :=
  isoOfFun C (gtab k) (fun u v h => (gtab_spec k).1 u v h) fun u v => by
    rw [adj_iff, adj_iff, (gtab_spec k).2]

/-- The permutation of the pavés of `T0` by the generators. -/
def gperm : Fin 3 → Fin 3 → Fin 3 := ![![1, 2, 0], ![2, 1, 0], ![0, 2, 1]]

theorem gtab_Zk : ∀ k l, (Zk l).image (gtab k) = Zk (gperm k l) := by
  decide

theorem gtab_T0 (k : Fin 3) : ∀ Z ∈ T0, Z.image (gtab k) ∈ T0 := fun Z hZ => by
  obtain ⟨l, rfl⟩ := mem_T0.1 hZ
  rw [gtab_Zk]
  exact mem_T0.2 ⟨_, rfl⟩

theorem gen_mem (k : Fin 3) : gen k ∈ stabT :=
  mem_stabT_of_fwd (gtab_T0 k)

/-- The triad of code `n = 729 a + 27 b + c`. -/
def dec (n : ℕ) : Finset (Fin 27) := {Fin.ofNat 27 (n / 729), Fin.ofNat 27 (n / 27), Fin.ofNat 27 n}

/-- Check of a spanning tree: each entry `(t, k, p)` has its parent `p` already reached and
`t = gtab k (p)`. -/
def chk : List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | (t, k, p) :: L, seen =>
    (decide (p ∈ seen) && decide ((dec p).image (gtab (Fin.ofNat 3 k)) = dec t)) &&
      chk L (t :: seen)

theorem chk_sound (r : Finset (Fin 27)) : ∀ (L : List (ℕ × ℕ × ℕ)) (seen : List ℕ),
    chk L seen = true → (∀ s ∈ seen, ∃ g ∈ stabT, dec s = r.image g) →
      ∀ e ∈ L, ∃ g ∈ stabT, dec e.1 = r.image g := by
  intro L
  induction L with
  | nil => intro _ _ _ e he; exact absurd he List.not_mem_nil
  | cons e L ih =>
    intro seen h hs
    obtain ⟨t, k, p⟩ := e
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, himg⟩, hL⟩ := h
    have ht : ∃ g ∈ stabT, dec t = r.image g := by
      obtain ⟨g, hg, e⟩ := hs p hp
      refine ⟨gen (Fin.ofNat 3 k) * g, mul_mem (gen_mem _) hg, ?_⟩
      rw [← himg, e]
      change (r.image g).image (gen (Fin.ofNat 3 k)) = r.image (gen (Fin.ofNat 3 k) ∘ g)
      rw [Finset.image_image]
    have hs' : ∀ s ∈ t :: seen, ∃ g ∈ stabT, dec s = r.image g := fun s hs' => by
      rcases List.mem_cons.1 hs' with rfl | hs'
      exacts [ht, hs s hs']
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    exacts [ht, ih (t :: seen) hL hs' e he]

/-- Codes of the four representatives. -/
def root : Fin 4 → ℕ := ![29, 48, 100, 30]

/-- The four spanning trees. -/
def cert : Fin 4 → List (ℕ × ℕ × ℕ) := ![cert0, cert1, cert2, cert3]

/-- The codes of the four orbits. -/
def orbL (i : Fin 4) : List ℕ := root i :: (cert i).map Prod.fst

/-- The four orbits, as computed. -/
def orb (i : Fin 4) : Finset (Finset (Fin 27)) := ((orbL i).map dec).toFinset

theorem mem_orb {i : Fin 4} {t : Finset (Fin 27)} : t ∈ orb i ↔ ∃ n ∈ orbL i, dec n = t := by
  rw [orb, List.mem_toFinset, List.mem_map]

theorem chk_all : ∀ i, chk (cert i) [root i] = true := by
  decide +kernel

theorem orb_sub {i : Fin 4} {t : Finset (Fin 27)} (ht : t ∈ orb i) :
    ∃ g ∈ stabT, t = (dec (root i)).image g := by
  obtain ⟨n, hn, rfl⟩ := mem_orb.1 ht
  rcases List.mem_cons.1 hn with rfl | hn
  · exact ⟨1, one_mem _, Finset.image_id.symm⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
    refine chk_sound (dec (root i)) (cert i) [root i] (chk_all i) (fun s hs => ?_) e he
    rw [List.mem_singleton.1 hs]
    exact ⟨1, one_mem _, Finset.image_id.symm⟩

/-- A code with three increasing digits. -/
def Valid (n : ℕ) : Prop := n < 19683 ∧ n / 729 < n / 27 % 27 ∧ n / 27 % 27 < n % 27

instance : DecidablePred Valid := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem dec_inj {n m : ℕ} (hn : Valid n) (hm : Valid m) (e : dec n = dec m) : n = m := by
  have mem : ∀ x, x ∈ dec n ↔ x ∈ dec m := fun x => by rw [e]
  have h1 := (mem (Fin.ofNat 27 (n / 729))).1 (by
    simp only [dec, Finset.mem_insert, Finset.mem_singleton, true_or])
  have h2 := (mem (Fin.ofNat 27 (n / 27))).1 (by
    simp only [dec, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have h3 := (mem (Fin.ofNat 27 n)).1 (by
    simp only [dec, Finset.mem_insert, Finset.mem_singleton, or_true])
  have h4 := (mem (Fin.ofNat 27 (m / 729))).2 (by
    simp only [dec, Finset.mem_insert, Finset.mem_singleton, true_or])
  have h5 := (mem (Fin.ofNat 27 (m / 27))).2 (by
    simp only [dec, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have h6 := (mem (Fin.ofNat 27 m)).2 (by
    simp only [dec, Finset.mem_insert, Finset.mem_singleton, or_true])
  clear mem e
  simp only [dec, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_ofNat] at *
  obtain ⟨n1, n2, n3⟩ := hn
  obtain ⟨m1, m2, m3⟩ := hm
  have dn : n / 27 / 27 = n / 729 := Nat.div_div_eq_div_mul n 27 27
  have dm : m / 27 / 27 = m / 729 := Nat.div_div_eq_div_mul m 27 27
  have dn' : n / 729 / 27 = 0 := Nat.div_eq_of_lt (by omega)
  have dm' : m / 729 / 27 = 0 := Nat.div_eq_of_lt (by omega)
  omega

theorem orbL_ok : ∀ i, (orbL i).Nodup ∧ ∀ n ∈ orbL i, Valid n := by
  decide +kernel

theorem card_orb' (i : Fin 4) : (orb i).card = (orbL i).length := by
  rw [orb, List.toFinset_card_of_nodup, List.length_map]
  exact (orbL_ok i).1.map_on fun n hn m hm e => dec_inj ((orbL_ok i).2 n hn) ((orbL_ok i).2 m hm) e

theorem card_orb : (orb 0).card = 18 ∧ (orb 1).card = 162 ∧ (orb 2).card = 216 ∧
    (orb 3).card = 324 := by
  rw [card_orb', card_orb', card_orb', card_orb']
  decide +kernel

/-! ## The invariant -/

/-- `∑_{Z ∈ T0} |t ∩ Z|²`. -/
def sqc (t : Finset (Fin 27)) : ℕ := ∑ Z ∈ T0, (t ∩ Z).card ^ 2

/-- The number of pavés `Z` of `T0` meeting `t` in two lines whose third line `c` in `Z` (linked to
neither) is linked to a line of `t`. -/
def phc (t : Finset (Fin 27)) : ℕ :=
  (T0.filter fun Z => (t ∩ Z).card = 2 ∧
    ∃ c ∈ Z, c ∉ t ∧ (∀ y ∈ t ∩ Z, ¬ C.Adj c y) ∧ ∃ w ∈ t, C.Adj w c).card

/-- The invariant separating the four orbits. -/
def kap (t : Finset (Fin 27)) : ℕ × ℕ := (sqc t, phc t)

/-- Its values on the four orbits. -/
def vals : Fin 4 → ℕ × ℕ := ![(9, 0), (5, 1), (3, 0), (5, 0)]

theorem kap_orbL : ∀ i, ∀ n ∈ orbL i, kap (dec n) = vals i := by
  decide +kernel

theorem kap_orb (i : Fin 4) (t : Finset (Fin 27)) (ht : t ∈ orb i) : kap t = vals i := by
  obtain ⟨n, hn, rfl⟩ := mem_orb.1 ht
  exact kap_orbL i n hn

theorem vals_inj : Injective vals := fun i j h => by
  revert i j
  decide

theorem inter_img (g : C ≃g C) (t Z : Finset (Fin 27)) :
    t.image g ∩ Z.image g = (t ∩ Z).image g :=
  (Finset.image_inter t Z g.injective).symm

theorem kap_image {g : C ≃g C} (hg : g ∈ stabT) (t : Finset (Fin 27)) :
    kap (t.image g) = kap t := by
  have hT := T0_image hg
  have inj : Set.InjOn (Finset.image g) T0 := fun _ _ _ _ e =>
    Finset.image_injective g.injective e
  refine Prod.ext ?_ ?_
  · change ∑ Z ∈ T0, (t.image g ∩ Z).card ^ 2 = ∑ Z ∈ T0, (t ∩ Z).card ^ 2
    conv_lhs => rw [← hT]
    rw [Finset.sum_image inj]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [inter_img, Finset.card_image_of_injective _ g.injective]
  · change (T0.filter _).card = (T0.filter _).card
    conv_lhs => rw [← hT]
    rw [Finset.filter_image, Finset.card_image_of_injOn (fun _ _ _ _ e =>
      Finset.image_injective g.injective e)]
    refine congrArg Finset.card (Finset.filter_congr fun Z _ => ?_)
    rw [inter_img, Finset.card_image_of_injective _ g.injective]
    simp only [Finset.exists_mem_image, Finset.forall_mem_image, g.injective.mem_finset_image,
      g.map_adj_iff]

/-! ## The four orbits -/

theorem root_triads : ∀ i, dec (root i) ∈ triads := by
  intro i
  rw [mem_triads]
  revert i
  decide

theorem orb_triads {i : Fin 4} {t : Finset (Fin 27)} (ht : t ∈ orb i) : t ∈ triads := by
  obtain ⟨g, -, rfl⟩ := orb_sub ht
  exact image_mem_triads g (root_triads i)

theorem orb_disj {i j : Fin 4} (hij : i ≠ j) : Disjoint (orb i) (orb j) :=
  Finset.disjoint_left.2 fun t hi hj =>
    hij (vals_inj ((kap_orb i t hi).symm.trans (kap_orb j t hj)))

theorem triads_eq : triads = Finset.univ.biUnion orb := by
  refine (Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_).symm
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 ht
    exact orb_triads hi
  · rw [card_triads, Finset.card_biUnion fun i _ j _ hij => orb_disj hij, Fin.sum_univ_four,
      card_orb.1, card_orb.2.1, card_orb.2.2.1, card_orb.2.2.2]

theorem orb_closed {i : Fin 4} {t : Finset (Fin 27)} (ht : t ∈ orb i) {g : C ≃g C}
    (hg : g ∈ stabT) : t.image g ∈ orb i := by
  have h := image_mem_triads g (orb_triads ht)
  rw [triads_eq] at h
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 h
  have e := (kap_orb j _ hj).symm.trans ((kap_image hg t).trans (kap_orb i t ht))
  rwa [← vals_inj e]

theorem orb_trans {i : Fin 4} {t t' : Finset (Fin 27)} (ht : t ∈ orb i) (ht' : t' ∈ orb i) :
    ∃ g ∈ stabT, t' = t.image g := by
  obtain ⟨g₁, h₁, rfl⟩ := orb_sub ht
  obtain ⟨g₂, h₂, rfl⟩ := orb_sub ht'
  refine ⟨g₂ * g₁⁻¹, mul_mem h₂ (inv_mem h₁), ?_⟩
  rw [Finset.image_image]
  refine Finset.image_congr fun x _ => ?_
  change g₂ x = g₂ (g₁.symm (g₁ x))
  rw [g₁.symm_apply_apply]

theorem orbL_zero : ∀ n ∈ orbL 0, ∃ k, dec n ⊆ Zk k := by
  decide +kernel

theorem root_zero : ∀ j, (∃ k, dec (root j) ⊆ Zk k) → j = 0 := by
  decide +kernel

/-- `orb 0` is formed of the triads contained in one of the pavés of `T0`. -/
theorem orb_zero {t : Finset (Fin 27)} (ht : t ∈ triads) : t ∈ orb 0 ↔ ∃ k, t ⊆ Zk k := by
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := mem_orb.1 h
    exact orbL_zero n hn
  · rintro ⟨k, hk⟩
    rw [triads_eq] at ht
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 ht
    obtain ⟨g, hg, e⟩ := orb_trans hj (show dec (root j) ∈ orb j from
      mem_orb.2 ⟨root j, List.mem_cons_self, rfl⟩)
    have hsub : dec (root j) ⊆ Zk (πf g k) := by
      rw [e, πf_spec hg]
      exact Finset.image_subset_image hk
    rwa [root_zero j ⟨_, hsub⟩] at hj

theorem orbL_two : ∀ n ∈ orbL 2, ∀ k, (dec n ∩ Zk k).card = 1 := by
  decide +kernel

/-- `orb 2` is formed of triads meeting each pavé of `T0` in one line. -/
theorem orb_two {t : Finset (Fin 27)} (ht : t ∈ orb 2) (k : Fin 3) : (t ∩ Zk k).card = 1 := by
  obtain ⟨n, hn, rfl⟩ := mem_orb.1 ht
  exact orbL_two n hn k

theorem orbL_one_three : ∀ n ∈ orbL 1 ++ orbL 3, ∃ k l, k ≠ l ∧ (dec n ∩ Zk k).card = 2 ∧
    (dec n ∩ Zk l).card = 1 := by
  decide +kernel

/-- `orb 1` and `orb 3` are formed of triads meeting one pavé of `T0` in two lines and another in
one; `phc` tells them apart. -/
theorem orb_one_three {t : Finset (Fin 27)} (ht : t ∈ orb 1 ∨ t ∈ orb 3) :
    ∃ k l, k ≠ l ∧ (t ∩ Zk k).card = 2 ∧ (t ∩ Zk l).card = 1 := by
  rcases ht with ht | ht <;> obtain ⟨n, hn, rfl⟩ := mem_orb.1 ht
  · exact orbL_one_three n (List.mem_append_left _ hn)
  · exact orbL_one_three n (List.mem_append_right _ hn)

/-- **Page 60.** The group `G ≃ 𝔖₃ · 𝔖₃³` of a partition of the 27 lines into three bitriangles
`X_α` has four orbits on the triads (« quatre », corrected from « trois »): the computed sets
`orb 0`, `orb 1`, `orb 2`, `orb 3`, of `18`, `162`, `216` and `324` triads, partition the triads,
each is stable under `G`, and `G` is transitive on each. `orb 0` is formed of the triads contained
in one of the `X_α` (`orb_zero`). -/
@[montpellier "74, 60"]
theorem page60_orbits : triads = Finset.univ.biUnion orb ∧
    (∀ i j, i ≠ j → Disjoint (orb i) (orb j)) ∧
    (∀ i, ∀ t ∈ orb i, ∀ g ∈ stabT, t.image g ∈ orb i) ∧
    (∀ i, ∀ t ∈ orb i, ∀ t' ∈ orb i, ∃ g ∈ stabT, t' = t.image g) ∧
    (orb 0).card = 18 ∧ (orb 1).card = 162 ∧ (orb 2).card = 216 ∧ (orb 3).card = 324 :=
  ⟨triads_eq, fun _ _ => orb_disj, fun _ _ ht _ hg => orb_closed ht hg,
    fun _ _ ht _ ht' => orb_trans ht ht', card_orb⟩

end Grothendieck.Folder74Orbits
