module

import Mathlib.Tactic
public import MoserWormCover.FiniteArcReduction
public import MoserWormCover.QuadrilateralK4
public import MoserWormCover.AgendaPart0
public import MoserWormCover.AgendaPart1
public import MoserWormCover.AgendaPart2
public import MoserWormCover.AgendaPart3
public import MoserWormCover.AgendaPart4
public import MoserWormCover.AgendaPart5
public import MoserWormCover.AgendaPart6
public import MoserWormCover.AgendaPart7
public import MoserWormCover.AgendaPart8
public import MoserWormCover.AgendaPart9
public import MoserWormCover.AgendaPart10
public import MoserWormCover.AgendaPart11


@[expose] public section

namespace MoserWorm.Cert

def top_0 : List AgendaStep := .sp 99 :: (sub_7_0 ++ sub_4_0)
theorem top_0_ok : runAgenda normTable erowTable [⟨[(277, 0), (20, 1), (249, 1), (14, 1), (103, 1), (131, 0), (94, 0)],56,77,33,50⟩] top_0 = some [] :=
  runAgenda_sp (by decide) sub_7_0_ok sub_4_0_ok
def top_1 : List AgendaStep := .sp 277 :: (top_0 ++ sub_8_1)
theorem top_1_ok : runAgenda normTable erowTable [⟨[(20, 1), (249, 1), (14, 1), (103, 1), (131, 0), (94, 0)],56,77,33,50⟩] top_1 = some [] :=
  runAgenda_sp (by decide) top_0_ok sub_8_1_ok
def top_2 : List AgendaStep := .gr [(56,77,33,50),(56,77,51,52)] :: (top_1 ++ sub_2_1)
theorem top_2_ok : runAgenda normTable erowTable [⟨[(20, 1), (249, 1), (14, 1), (103, 1), (131, 0), (94, 0)],56,77,33,52⟩] top_2 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons top_1_ok (sub_2_1_ok))
def top_3 : List AgendaStep := .sp 20 :: (sub_0_4 ++ top_2)
theorem top_3_ok : runAgenda normTable erowTable [⟨[(249, 1), (14, 1), (103, 1), (131, 0), (94, 0)],56,77,33,52⟩] top_3 = some [] :=
  runAgenda_sp (by decide) sub_0_4_ok top_2_ok
def top_4 : List AgendaStep := .gr [(56,77,33,52),(56,77,53,53),(56,77,54,55)] :: (top_3 ++ (sub_4_2 ++ sub_5_2))
theorem top_4_ok : runAgenda normTable erowTable [⟨[(249, 1), (14, 1), (103, 1), (131, 0), (94, 0)],56,77,33,55⟩] top_4 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons top_3_ok (runAgenda_cons sub_4_2_ok (sub_5_2_ok)))
def top_5 : List AgendaStep := .sp 249 :: (sub_6_7 ++ top_4)
theorem top_5_ok : runAgenda normTable erowTable [⟨[(14, 1), (103, 1), (131, 0), (94, 0)],56,77,33,55⟩] top_5 = some [] :=
  runAgenda_sp (by decide) sub_6_7_ok top_4_ok
def top_6 : List AgendaStep := .gr [(56,77,33,55),(56,77,56,67)] :: (top_5 ++ sub_0_1)
theorem top_6_ok : runAgenda normTable erowTable [⟨[(14, 1), (103, 1), (131, 0), (94, 0)],56,77,33,67⟩] top_6 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons top_5_ok (sub_0_1_ok))
def top_7 : List AgendaStep := .sp 14 :: (sub_6_8 ++ top_6)
theorem top_7_ok : runAgenda normTable erowTable [⟨[(103, 1), (131, 0), (94, 0)],56,77,33,67⟩] top_7 = some [] :=
  runAgenda_sp (by decide) sub_6_8_ok top_6_ok
def top_8 : List AgendaStep := .sp 103 :: (sub_4_4 ++ top_7)
theorem top_8_ok : runAgenda normTable erowTable [⟨[(131, 0), (94, 0)],56,77,33,67⟩] top_8 = some [] :=
  runAgenda_sp (by decide) sub_4_4_ok top_7_ok
def top_9 : List AgendaStep := .gr [(56,77,24,31),(56,77,32,32),(56,77,33,67)] :: (sub_9_5 ++ (sub_1_3 ++ top_8))
theorem top_9_ok : runAgenda normTable erowTable [⟨[(131, 0), (94, 0)],56,77,24,67⟩] top_9 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_9_5_ok (runAgenda_cons sub_1_3_ok (top_8_ok)))
def top_10 : List AgendaStep := .gr [(48,54,24,67),(55,55,24,67),(56,77,24,67)] :: (sub_5_6 ++ (sub_6_9 ++ top_9))
theorem top_10_ok : runAgenda normTable erowTable [⟨[(131, 0), (94, 0)],48,77,24,67⟩] top_10 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_5_6_ok (runAgenda_cons sub_6_9_ok (top_9_ok)))
def top_11 : List AgendaStep := .sp 114 :: (sub_6_0 ++ sub_3_2)
theorem top_11_ok : runAgenda normTable erowTable [⟨[(219, 0), (244, 1), (7, 0), (131, 1), (94, 0)],58,77,42,67⟩] top_11 = some [] :=
  runAgenda_sp (by decide) sub_6_0_ok sub_3_2_ok
def top_12 : List AgendaStep := .sp 102 :: (sub_10_0 ++ sub_2_2)
theorem top_12_ok : runAgenda normTable erowTable [⟨[(44, 0), (219, 1), (244, 1), (7, 0), (131, 1), (94, 0)],59,77,43,67⟩] top_12 = some [] :=
  runAgenda_sp (by decide) sub_10_0_ok sub_2_2_ok
def top_13 : List AgendaStep := .gr [(59,77,42,42),(59,77,43,67)] :: (sub_11_3 ++ top_12)
theorem top_13_ok : runAgenda normTable erowTable [⟨[(44, 0), (219, 1), (244, 1), (7, 0), (131, 1), (94, 0)],59,77,42,67⟩] top_13 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_11_3_ok (top_12_ok))
def top_14 : List AgendaStep := .gr [(58,58,42,67),(59,77,42,67)] :: (sub_5_7 ++ top_13)
theorem top_14_ok : runAgenda normTable erowTable [⟨[(44, 0), (219, 1), (244, 1), (7, 0), (131, 1), (94, 0)],58,77,42,67⟩] top_14 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_5_7_ok (top_13_ok))
def top_15 : List AgendaStep := .sp 44 :: (top_14 ++ sub_0_7)
theorem top_15_ok : runAgenda normTable erowTable [⟨[(219, 1), (244, 1), (7, 0), (131, 1), (94, 0)],58,77,42,67⟩] top_15 = some [] :=
  runAgenda_sp (by decide) top_14_ok sub_0_7_ok
def top_16 : List AgendaStep := .sp 219 :: (top_11 ++ top_15)
theorem top_16_ok : runAgenda normTable erowTable [⟨[(244, 1), (7, 0), (131, 1), (94, 0)],58,77,42,67⟩] top_16 = some [] :=
  runAgenda_sp (by decide) top_11_ok top_15_ok
def top_17 : List AgendaStep := .sp 244 :: (sub_0_8 ++ top_16)
theorem top_17_ok : runAgenda normTable erowTable [⟨[(7, 0), (131, 1), (94, 0)],58,77,42,67⟩] top_17 = some [] :=
  runAgenda_sp (by decide) sub_0_8_ok top_16_ok
def top_18 : List AgendaStep := .gr [(58,77,33,41),(58,77,42,67)] :: (sub_3_1 ++ top_17)
theorem top_18_ok : runAgenda normTable erowTable [⟨[(7, 0), (131, 1), (94, 0)],58,77,33,67⟩] top_18 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_3_1_ok (top_17_ok))
def top_19 : List AgendaStep := .gr [(56,57,33,67),(58,77,33,67)] :: (sub_1_8 ++ top_18)
theorem top_19_ok : runAgenda normTable erowTable [⟨[(7, 0), (131, 1), (94, 0)],56,77,33,67⟩] top_19 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_1_8_ok (top_18_ok))
def top_20 : List AgendaStep := .sp 7 :: (top_19 ++ sub_6_6)
theorem top_20_ok : runAgenda normTable erowTable [⟨[(131, 1), (94, 0)],56,77,33,67⟩] top_20 = some [] :=
  runAgenda_sp (by decide) top_19_ok sub_6_6_ok
def top_21 : List AgendaStep := .gr [(56,77,24,31),(56,77,32,32),(56,77,33,67)] :: (sub_1_5 ++ (sub_10_3 ++ top_20))
theorem top_21_ok : runAgenda normTable erowTable [⟨[(131, 1), (94, 0)],56,77,24,67⟩] top_21 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_1_5_ok (runAgenda_cons sub_10_3_ok (top_20_ok)))
def top_22 : List AgendaStep := .gr [(48,54,24,67),(55,55,24,67),(56,77,24,67)] :: (sub_11_5 ++ (sub_0_9 ++ top_21))
theorem top_22_ok : runAgenda normTable erowTable [⟨[(131, 1), (94, 0)],48,77,24,67⟩] top_22 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_11_5_ok (runAgenda_cons sub_0_9_ok (top_21_ok)))
def top_23 : List AgendaStep := .sp 131 :: (top_10 ++ top_22)
theorem top_23_ok : runAgenda normTable erowTable [⟨[(94, 0)],48,77,24,67⟩] top_23 = some [] :=
  runAgenda_sp (by decide) top_10_ok top_22_ok
def top_24 : List AgendaStep := .sp 131 :: (sub_4_1 ++ sub_1_1)
theorem top_24_ok : runAgenda normTable erowTable [⟨[(94, 0)],48,77,68,68⟩] top_24 = some [] :=
  runAgenda_sp (by decide) sub_4_1_ok sub_1_1_ok
def top_25 : List AgendaStep := .gr [(56,77,69,69),(56,77,70,70),(56,77,71,75)] :: (sub_8_2 ++ (sub_9_2 ++ sub_7_1))
theorem top_25_ok : runAgenda normTable erowTable [⟨[(277, 0), (267, 1), (249, 1), (14, 1), (103, 1), (131, 0), (94, 0)],56,77,69,75⟩] top_25 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_8_2_ok (runAgenda_cons sub_9_2_ok (sub_7_1_ok)))
def top_26 : List AgendaStep := .sp 277 :: (top_25 ++ sub_3_3)
theorem top_26_ok : runAgenda normTable erowTable [⟨[(267, 1), (249, 1), (14, 1), (103, 1), (131, 0), (94, 0)],56,77,69,75⟩] top_26 = some [] :=
  runAgenda_sp (by decide) top_25_ok sub_3_3_ok
def top_27 : List AgendaStep := .sp 267 :: (sub_0_6 ++ top_26)
theorem top_27_ok : runAgenda normTable erowTable [⟨[(249, 1), (14, 1), (103, 1), (131, 0), (94, 0)],56,77,69,75⟩] top_27 = some [] :=
  runAgenda_sp (by decide) sub_0_6_ok top_26_ok
def top_28 : List AgendaStep := .sp 249 :: (sub_9_6 ++ top_27)
theorem top_28_ok : runAgenda normTable erowTable [⟨[(14, 1), (103, 1), (131, 0), (94, 0)],56,77,69,75⟩] top_28 = some [] :=
  runAgenda_sp (by decide) sub_9_6_ok top_27_ok
def top_29 : List AgendaStep := .sp 14 :: (sub_9_7 ++ top_28)
theorem top_29_ok : runAgenda normTable erowTable [⟨[(103, 1), (131, 0), (94, 0)],56,77,69,75⟩] top_29 = some [] :=
  runAgenda_sp (by decide) sub_9_7_ok top_28_ok
def top_30 : List AgendaStep := .sp 103 :: (sub_5_4 ++ top_29)
theorem top_30_ok : runAgenda normTable erowTable [⟨[(131, 0), (94, 0)],56,77,69,75⟩] top_30 = some [] :=
  runAgenda_sp (by decide) sub_5_4_ok top_29_ok
def top_31 : List AgendaStep := .gr [(48,54,69,75),(55,55,69,75),(56,77,69,75)] :: (sub_6_10 ++ (sub_9_8 ++ top_30))
theorem top_31_ok : runAgenda normTable erowTable [⟨[(131, 0), (94, 0)],48,77,69,75⟩] top_31 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_6_10_ok (runAgenda_cons sub_9_8_ok (top_30_ok)))
def top_32 : List AgendaStep := .sp 219 :: (sub_0_0 ++ sub_9_0)
theorem top_32_ok : runAgenda normTable erowTable [⟨[(244, 1), (7, 0), (131, 1), (94, 0)],58,77,69,75⟩] top_32 = some [] :=
  runAgenda_sp (by decide) sub_0_0_ok sub_9_0_ok
def top_33 : List AgendaStep := .sp 244 :: (sub_1_6 ++ top_32)
theorem top_33_ok : runAgenda normTable erowTable [⟨[(7, 0), (131, 1), (94, 0)],58,77,69,75⟩] top_33 = some [] :=
  runAgenda_sp (by decide) sub_1_6_ok top_32_ok
def top_34 : List AgendaStep := .gr [(56,57,69,75),(58,77,69,75)] :: (sub_1_9 ++ top_33)
theorem top_34_ok : runAgenda normTable erowTable [⟨[(7, 0), (131, 1), (94, 0)],56,77,69,75⟩] top_34 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_1_9_ok (top_33_ok))
def top_35 : List AgendaStep := .sp 7 :: (top_34 ++ sub_5_5)
theorem top_35_ok : runAgenda normTable erowTable [⟨[(131, 1), (94, 0)],56,77,69,75⟩] top_35 = some [] :=
  runAgenda_sp (by decide) top_34_ok sub_5_5_ok
def top_36 : List AgendaStep := .gr [(48,54,69,75),(55,55,69,75),(56,77,69,75)] :: (sub_11_6 ++ (sub_0_10 ++ top_35))
theorem top_36_ok : runAgenda normTable erowTable [⟨[(131, 1), (94, 0)],48,77,69,75⟩] top_36 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_11_6_ok (runAgenda_cons sub_0_10_ok (top_35_ok)))
def top_37 : List AgendaStep := .sp 131 :: (top_31 ++ top_36)
theorem top_37_ok : runAgenda normTable erowTable [⟨[(94, 0)],48,77,69,75⟩] top_37 = some [] :=
  runAgenda_sp (by decide) top_31_ok top_36_ok
def top_38 : List AgendaStep := .gr [(48,77,0,22),(48,77,23,23),(48,77,24,67),(48,77,68,68),(48,77,69,75)] :: (sub_6_4 ++ (sub_11_4 ++ (top_23 ++ (top_24 ++ top_37))))
theorem top_38_ok : runAgenda normTable erowTable [⟨[(94, 0)],48,77,0,75⟩] top_38 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_6_4_ok (runAgenda_cons sub_11_4_ok (runAgenda_cons top_23_ok (runAgenda_cons top_24_ok (top_37_ok)))))
def top_39 : List AgendaStep := .gr [(0,46,0,75),(47,47,0,75),(48,77,0,75)] :: (sub_0_3 ++ (sub_1_7 ++ top_38))
theorem top_39_ok : runAgenda normTable erowTable [⟨[(94, 0)],0,77,0,75⟩] top_39 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_0_3_ok (runAgenda_cons sub_1_7_ok (top_38_ok)))
def top_40 : List AgendaStep := .gr [(0,0,0,18),(1,1,0,18)] :: (sub_11_1 ++ sub_10_1)
theorem top_40_ok : runAgenda normTable erowTable [⟨[(35, 1), (8, 0), (94, 1)],0,1,0,18⟩] top_40 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_11_1_ok (sub_10_1_ok))
def top_41 : List AgendaStep := .sp 35 :: (sub_5_0 ++ top_40)
theorem top_41_ok : runAgenda normTable erowTable [⟨[(8, 0), (94, 1)],0,1,0,18⟩] top_41 = some [] :=
  runAgenda_sp (by decide) sub_5_0_ok top_40_ok
def top_42 : List AgendaStep := .gr [(0,1,0,18),(0,1,19,22)] :: (top_41 ++ sub_5_8)
theorem top_42_ok : runAgenda normTable erowTable [⟨[(8, 0), (94, 1)],0,1,0,22⟩] top_42 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons top_41_ok (sub_5_8_ok))
def top_43 : List AgendaStep := .sp 8 :: (top_42 ++ sub_6_11)
theorem top_43_ok : runAgenda normTable erowTable [⟨[(94, 1)],0,1,0,22⟩] top_43 = some [] :=
  runAgenda_sp (by decide) top_42_ok sub_6_11_ok
def top_44 : List AgendaStep := .gr [(0,1,0,22),(0,1,23,23),(0,1,24,75)] :: (top_43 ++ (sub_9_9 ++ sub_9_4))
theorem top_44_ok : runAgenda normTable erowTable [⟨[(94, 1)],0,1,0,75⟩] top_44 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons top_43_ok (runAgenda_cons sub_9_9_ok (sub_9_4_ok)))
def top_45 : List AgendaStep := .sp 35 :: (sub_6_2 ++ sub_9_1)
theorem top_45_ok : runAgenda normTable erowTable [⟨[(8, 0), (94, 1)],2,2,0,18⟩] top_45 = some [] :=
  runAgenda_sp (by decide) sub_6_2_ok sub_9_1_ok
def top_46 : List AgendaStep := .gr [(2,2,0,18),(2,2,19,22)] :: (top_45 ++ sub_11_7)
theorem top_46_ok : runAgenda normTable erowTable [⟨[(8, 0), (94, 1)],2,2,0,22⟩] top_46 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons top_45_ok (sub_11_7_ok))
def top_47 : List AgendaStep := .sp 8 :: (top_46 ++ sub_0_11)
theorem top_47_ok : runAgenda normTable erowTable [⟨[(94, 1)],2,2,0,22⟩] top_47 = some [] :=
  runAgenda_sp (by decide) top_46_ok sub_0_11_ok
def top_48 : List AgendaStep := .gr [(2,2,0,22),(2,2,23,23),(2,2,24,75)] :: (top_47 ++ (sub_1_10 ++ sub_1_4))
theorem top_48_ok : runAgenda normTable erowTable [⟨[(94, 1)],2,2,0,75⟩] top_48 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons top_47_ok (runAgenda_cons sub_1_10_ok (sub_1_4_ok)))
def top_49 : List AgendaStep := .gr [(3,16,0,18),(17,17,0,18),(18,40,0,18)] :: (sub_9_3 ++ (sub_6_3 ++ sub_1_0))
theorem top_49_ok : runAgenda normTable erowTable [⟨[(347, 0), (88, 0), (35, 0), (8, 0), (94, 1)],3,40,0,18⟩] top_49 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_9_3_ok (runAgenda_cons sub_6_3_ok (sub_1_0_ok)))
def top_50 : List AgendaStep := .sp 347 :: (top_49 ++ sub_5_3)
theorem top_50_ok : runAgenda normTable erowTable [⟨[(88, 0), (35, 0), (8, 0), (94, 1)],3,40,0,18⟩] top_50 = some [] :=
  runAgenda_sp (by decide) top_49_ok sub_5_3_ok
def top_51 : List AgendaStep := .sp 87 :: (sub_11_2 ++ sub_3_0)
theorem top_51_ok : runAgenda normTable erowTable [⟨[(88, 1), (35, 0), (8, 0), (94, 1)],3,40,0,18⟩] top_51 = some [] :=
  runAgenda_sp (by decide) sub_11_2_ok sub_3_0_ok
def top_52 : List AgendaStep := .sp 88 :: (top_50 ++ top_51)
theorem top_52_ok : runAgenda normTable erowTable [⟨[(35, 0), (8, 0), (94, 1)],3,40,0,18⟩] top_52 = some [] :=
  runAgenda_sp (by decide) top_50_ok top_51_ok
def top_53 : List AgendaStep := .sp 291 :: (sub_10_2 ++ sub_2_0)
theorem top_53_ok : runAgenda normTable erowTable [⟨[(292, 1), (293, 1), (288, 0), (35, 1), (8, 0), (94, 1)],3,40,0,18⟩] top_53 = some [] :=
  runAgenda_sp (by decide) sub_10_2_ok sub_2_0_ok
def top_54 : List AgendaStep := .sp 292 :: (sub_7_2 ++ top_53)
theorem top_54_ok : runAgenda normTable erowTable [⟨[(293, 1), (288, 0), (35, 1), (8, 0), (94, 1)],3,40,0,18⟩] top_54 = some [] :=
  runAgenda_sp (by decide) sub_7_2_ok top_53_ok
def top_55 : List AgendaStep := .sp 293 :: (sub_11_0 ++ top_54)
theorem top_55_ok : runAgenda normTable erowTable [⟨[(288, 0), (35, 1), (8, 0), (94, 1)],3,40,0,18⟩] top_55 = some [] :=
  runAgenda_sp (by decide) sub_11_0_ok top_54_ok
def top_56 : List AgendaStep := .sp 288 :: (top_55 ++ sub_8_0)
theorem top_56_ok : runAgenda normTable erowTable [⟨[(35, 1), (8, 0), (94, 1)],3,40,0,18⟩] top_56 = some [] :=
  runAgenda_sp (by decide) top_55_ok sub_8_0_ok
def top_57 : List AgendaStep := .sp 35 :: (top_52 ++ top_56)
theorem top_57_ok : runAgenda normTable erowTable [⟨[(8, 0), (94, 1)],3,40,0,18⟩] top_57 = some [] :=
  runAgenda_sp (by decide) top_52_ok top_56_ok
def top_58 : List AgendaStep := .gr [(3,40,0,18),(3,40,19,22)] :: (top_57 ++ sub_5_9)
theorem top_58_ok : runAgenda normTable erowTable [⟨[(8, 0), (94, 1)],3,40,0,22⟩] top_58 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons top_57_ok (sub_5_9_ok))
def top_59 : List AgendaStep := .gr [(43,44,0,18),(45,45,0,18),(46,46,0,18)] :: (sub_5_1 ++ (sub_7_3 ++ sub_2_3))
theorem top_59_ok : runAgenda normTable erowTable [⟨[(301, 1), (287, 0), (8, 0), (94, 1)],43,46,0,18⟩] top_59 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_5_1_ok (runAgenda_cons sub_7_3_ok (sub_2_3_ok)))
def top_60 : List AgendaStep := .sp 301 :: (sub_0_5 ++ top_59)
theorem top_60_ok : runAgenda normTable erowTable [⟨[(287, 0), (8, 0), (94, 1)],43,46,0,18⟩] top_60 = some [] :=
  runAgenda_sp (by decide) sub_0_5_ok top_59_ok
def top_61 : List AgendaStep := .gr [(41,41,0,18),(42,42,0,18),(43,46,0,18)] :: (sub_1_2 ++ (sub_8_3 ++ top_60))
theorem top_61_ok : runAgenda normTable erowTable [⟨[(287, 0), (8, 0), (94, 1)],41,46,0,18⟩] top_61 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons sub_1_2_ok (runAgenda_cons sub_8_3_ok (top_60_ok)))
def top_62 : List AgendaStep := .sp 287 :: (top_61 ++ sub_6_5)
theorem top_62_ok : runAgenda normTable erowTable [⟨[(8, 0), (94, 1)],41,46,0,18⟩] top_62 = some [] :=
  runAgenda_sp (by decide) top_61_ok sub_6_5_ok
def top_63 : List AgendaStep := .gr [(41,46,0,18),(41,46,19,22)] :: (top_62 ++ sub_6_12)
theorem top_63_ok : runAgenda normTable erowTable [⟨[(8, 0), (94, 1)],41,46,0,22⟩] top_63 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons top_62_ok (sub_6_12_ok))
def top_64 : List AgendaStep := .gr [(3,40,0,22),(41,46,0,22)] :: (top_58 ++ top_63)
theorem top_64_ok : runAgenda normTable erowTable [⟨[(8, 0), (94, 1)],3,46,0,22⟩] top_64 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons top_58_ok (top_63_ok))
def top_65 : List AgendaStep := .sp 8 :: (top_64 ++ sub_9_10)
theorem top_65_ok : runAgenda normTable erowTable [⟨[(94, 1)],3,46,0,22⟩] top_65 = some [] :=
  runAgenda_sp (by decide) top_64_ok sub_9_10_ok
def top_66 : List AgendaStep := .gr [(3,46,0,22),(3,46,23,23),(3,46,24,75)] :: (top_65 ++ (sub_11_8 ++ sub_4_3))
theorem top_66_ok : runAgenda normTable erowTable [⟨[(94, 1)],3,46,0,75⟩] top_66 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons top_65_ok (runAgenda_cons sub_11_8_ok (sub_4_3_ok)))
def top_67 : List AgendaStep := .gr [(0,1,0,75),(2,2,0,75),(3,46,0,75),(47,47,0,75),(48,77,0,75)] :: (top_44 ++ (top_48 ++ (top_66 ++ (sub_0_2 ++ sub_6_1))))
theorem top_67_ok : runAgenda normTable erowTable [⟨[(94, 1)],0,77,0,75⟩] top_67 = some [] :=
  runAgenda_gr (by decide) (runAgenda_cons top_44_ok (runAgenda_cons top_48_ok (runAgenda_cons top_66_ok (runAgenda_cons sub_0_2_ok (sub_6_1_ok)))))
def fullAgenda : List AgendaStep := .sp 94 :: (top_39 ++ top_67)
theorem fullAgenda_ok : runAgenda normTable erowTable [⟨[],0,77,0,75⟩] fullAgenda = some [] :=
  runAgenda_sp (by decide) top_39_ok top_67_ok

end MoserWorm.Cert

section ContactAPI
noncomputable section

namespace MoserWorm.UpperBound.Certificate

open Set Finset

lemma labelsOK_props (T : LabelTables) (h : labelsOK T = true) :
    T.right.size = T.kR ∧ T.left.size = T.kL ∧
    (∀ i < T.kR, 0 < (T.right.getD i (0, 0)).1 ∧ qnorm2 (T.right.getD i (0, 0)) = 1) ∧
    (∀ i, i + 1 < T.kR → (T.right.getD i (0, 0)).2 < (T.right.getD (i + 1) (0, 0)).2) ∧
    (∀ j < T.kL, (T.left.getD j (0, 0)).1 < 0 ∧ qnorm2 (T.left.getD j (0, 0)) = 1) ∧
    (∀ j, j + 1 < T.kL → (T.left.getD (j + 1) (0, 0)).2 < (T.left.getD j (0, 0)).2) := by
  unfold labelsOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h3, h6, fun i hi => h1 i hi, fun i hi => h2 i (by omega),
    fun j hj => h4 j hj, fun j hj => h5 j (by omega)⟩

lemma support_conic {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {u w₁ w₂ : Plane}
    (hu : u = a • w₁ + b • w₂) :
    support C u ≤ a * support C w₁ + b * support C w₂ := by
  obtain ⟨x, hx, hxs⟩ := support_attained hC hne u
  rw [← hxs, hu, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_support hC hx _) ha)
    (mul_le_mul_of_nonneg_left (le_support hC hx _) hb)

structure ContactData (T : LabelTables) (C : Set Plane) (z : ℕ → Plane) : Prop where
  mem : ∀ l, l < T.nLab → z l ∈ C
  supp : ∀ l, l < T.nLab →
    (inner ℝ (qPlane (T.normalOf l)) (z l) : ℝ) = support C (qPlane (T.normalOf l))

def labelBlock (offset a b : ℕ) : Finset ℕ := (Finset.Ico a b).image (offset + ·)

def PrefixFamily (T : LabelTables) (p q : ℕ) (S : Finset ℕ) : Prop :=
  (∃ a b, q ≤ a ∧ a ≤ b ∧ b ≤ T.kL ∧ S = labelBlock (3 + T.kR) a b) ∨
  (∃ j, j ≤ q ∧ S = insert 0 (labelBlock (3 + T.kR) j T.kL)) ∨
  (∃ j, p ≤ j ∧ j ≤ T.kR ∧ S = insert 1 (labelBlock 3 0 j)) ∨
  (∃ a b, a ≤ b ∧ b ≤ p ∧ S = labelBlock 3 a b)

def ContactPrefixes (T : LabelTables) (p q : ℕ) (rank : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ j < m, let S := (range T.nLab).filter (fun l => rank l ≤ j)
    S = ∅ ∨ S = range T.nLab ∨ PrefixFamily T p q S ∨
      PrefixFamily T p q (range T.nLab \ S)

structure ContactModel (T : LabelTables) (C : Set Plane) (v : ℕ → Plane) (m : ℕ) where
  rank : ℕ → ℕ
  p : ℕ
  q : ℕ
  rank_le : ∀ l < T.nLab, rank l ≤ m
  contacts : ContactData T C (fun l => v (rank l))
  floor_order : (v (rank 0)).re ≤ (v (rank 1)).re
  p_le : p ≤ T.kR
  q_le : q ≤ T.kL
  prefixes : ContactPrefixes T p q rank m

end MoserWorm.UpperBound.Certificate

end
end ContactAPI

section ContactOrderPart
noncomputable section


open Set


namespace MoserWorm.UpperBound

open Certificate

theorem cross_pos_of_right_unit {u v : Plane}
    (hu : 0 < u.re) (hv : 0 < v.re)
    (hunitu : u.re ^ 2 + u.im ^ 2 = 1)
    (hunitv : v.re ^ 2 + v.im ^ 2 = 1) (hy : u.im < v.im) :
    0 < cross u v := by
  have hx : 0 < u.re + v.re := add_pos hu hv
  have hs : 0 < (u.re + v.re) ^ 2 + (u.im + v.im) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg _)
  have hid :
      2 * (u.re + v.re) * cross u v =
        (v.im - u.im) * ((u.re + v.re) ^ 2 + (u.im + v.im) ^ 2) := by
    unfold cross
    linear_combination (u.im + v.im) * hunitu - (u.im + v.im) * hunitv
  have hprod := mul_pos (sub_pos.mpr hy) hs
  have hc : 0 < 2 * (u.re + v.re) * cross u v := hid ▸ hprod
  exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num) hx)).mp hc

theorem cross_pos_of_left_unit {u v : Plane}
    (hu : u.re < 0) (hv : v.re < 0)
    (hunitu : u.re ^ 2 + u.im ^ 2 = 1)
    (hunitv : v.re ^ 2 + v.im ^ 2 = 1) (hy : v.im < u.im) :
    0 < cross u v := by
  have h := cross_pos_of_right_unit (u := -u) (v := -v)
    (by simpa using neg_pos.mpr hu) (by simpa using neg_pos.mpr hv)
    (by simpa using hunitu) (by simpa using hunitv)
    (by simpa using neg_lt_neg hy)
  simpa [cross] using h

namespace Certificate.LabelTables

def rightNormal (T : LabelTables) (i : Fin T.kR) : Plane :=
  qPlane (T.right.getD i.val (0, 0))

def leftNormal (T : LabelTables) (j : Fin T.kL) : Plane :=
  qPlane (T.left.getD j.val (0, 0))

theorem rightNormal_re_pos (T : LabelTables) (hT : labelsOK T = true) (i : Fin T.kR) :
    0 < (T.rightNormal i).re := by
  change 0 < ((T.right.getD i.val (0, 0)).1 : ℝ)
  exact_mod_cast ((labelsOK_props T hT).2.2.1 i.val i.isLt).1

theorem leftNormal_re_neg (T : LabelTables) (hT : labelsOK T = true) (j : Fin T.kL) :
    (T.leftNormal j).re < 0 := by
  change ((T.left.getD j.val (0, 0)).1 : ℝ) < 0
  exact_mod_cast ((labelsOK_props T hT).2.2.2.2.1 j.val j.isLt).1

private theorem qPlane_unit_coords {u : Q2} (hu : qnorm2 u = 1) :
    (qPlane u).re ^ 2 + (qPlane u).im ^ 2 = 1 := by
  change (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2 = 1
  norm_cast
  simpa [qnorm2, sq] using hu

theorem rightNormal_unit_coords (T : LabelTables) (hT : labelsOK T = true)
    (i : Fin T.kR) : (T.rightNormal i).re ^ 2 + (T.rightNormal i).im ^ 2 = 1 :=
  qPlane_unit_coords ((labelsOK_props T hT).2.2.1 i.val i.isLt).2

theorem leftNormal_unit_coords (T : LabelTables) (hT : labelsOK T = true)
    (j : Fin T.kL) : (T.leftNormal j).re ^ 2 + (T.leftNormal j).im ^ 2 = 1 :=
  qPlane_unit_coords ((labelsOK_props T hT).2.2.2.2.1 j.val j.isLt).2

theorem rightNormal_im_strictMono (T : LabelTables) (hT : labelsOK T = true) :
    StrictMono (fun i => (T.rightNormal i).im) := by
  have hadj := (labelsOK_props T hT).2.2.2.1
  have hh : ∀ n, T.kR = n → StrictMono (fun i : Fin n =>
      (T.right.getD i.val (0, 0)).2) := by
    intro n hn
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact hadj i.val (by omega)
  intro i j hij
  change ((T.right.getD i.val (0, 0)).2 : ℝ) <
    ((T.right.getD j.val (0, 0)).2 : ℝ)
  exact_mod_cast hh T.kR rfl hij

theorem leftNormal_im_strictAnti (T : LabelTables) (hT : labelsOK T = true) :
    StrictAnti (fun j => (T.leftNormal j).im) := by
  have hadj := (labelsOK_props T hT).2.2.2.2.2
  have hh : ∀ n, T.kL = n → StrictAnti (fun i : Fin n =>
      (T.left.getD i.val (0, 0)).2) := by
    intro n hn
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      exact hadj i.val (by omega)
  intro i j hij
  change ((T.left.getD j.val (0, 0)).2 : ℝ) <
    ((T.left.getD i.val (0, 0)).2 : ℝ)
  exact_mod_cast hh T.kL rfl hij

theorem rightNormal_cross_pos (T : LabelTables) (hT : labelsOK T = true)
    (i j : Fin T.kR) (hij : i < j) :
    0 < cross (T.rightNormal i) (T.rightNormal j) :=
  cross_pos_of_right_unit (T.rightNormal_re_pos hT i) (T.rightNormal_re_pos hT j)
    (T.rightNormal_unit_coords hT i) (T.rightNormal_unit_coords hT j)
    (T.rightNormal_im_strictMono hT hij)

theorem leftNormal_cross_pos (T : LabelTables) (hT : labelsOK T = true)
    (i j : Fin T.kL) (hij : i < j) :
    0 < cross (T.leftNormal i) (T.leftNormal j) :=
  cross_pos_of_left_unit (T.leftNormal_re_neg hT i) (T.leftNormal_re_neg hT j)
    (T.leftNormal_unit_coords hT i) (T.leftNormal_unit_coords hT j)
    (T.leftNormal_im_strictAnti hT hij)

def boundaryEquiv (T : LabelTables) : ContactIndex T.kR T.kL ≃ Fin T.nLab where
  toFun a := ⟨if a.val < 2 then a.val
    else if a.val < T.kR + 2 then a.val + 1
    else if a.val = T.kR + 2 then 2 else a.val, by
      have := a.isLt
      unfold nLab
      split_ifs <;> omega⟩
  invFun a := ⟨if a.val < 2 then a.val
    else if a.val = 2 then T.kR + 2
    else if a.val < T.kR + 3 then a.val - 1 else a.val, by
      have := a.isLt
      unfold nLab at *
      split_ifs <;> omega⟩
  left_inv a := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega
  right_inv a := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega

@[simp] theorem boundaryEquiv_minus (T : LabelTables) :
    T.boundaryEquiv (floorMinus T.kR T.kL) = ⟨0, by unfold nLab; omega⟩ := by
  apply Fin.ext
  simp [boundaryEquiv, floorMinus]

@[simp] theorem boundaryEquiv_plus (T : LabelTables) :
    T.boundaryEquiv (floorPlus T.kR T.kL) = ⟨1, by unfold nLab; omega⟩ := by
  apply Fin.ext
  simp [boundaryEquiv, floorPlus]

@[simp] theorem boundaryEquiv_top (T : LabelTables) :
    T.boundaryEquiv (topIndex T.kR T.kL) = ⟨2, by unfold nLab; omega⟩ := by
  apply Fin.ext
  simp [boundaryEquiv, topIndex]

@[simp] theorem boundaryEquiv_right (T : LabelTables) (i : Fin T.kR) :
    T.boundaryEquiv (rightIndex T.kL i) =
      ⟨3 + i.val, by have := i.isLt; unfold nLab; omega⟩ := by
  apply Fin.ext
  simp only [boundaryEquiv, rightIndex, Equiv.coe_fn_mk, Fin.val_mk]
  split_ifs <;> omega

@[simp] theorem boundaryEquiv_left (T : LabelTables) (j : Fin T.kL) :
    T.boundaryEquiv (leftIndex T.kR j) =
      ⟨3 + T.kR + j.val, by have := j.isLt; unfold nLab; omega⟩ := by
  apply Fin.ext
  simp only [boundaryEquiv, leftIndex, Equiv.coe_fn_mk, Fin.val_mk]
  split_ifs <;> omega

theorem label_cases (T : LabelTables) (l : Fin T.nLab) :
    l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨
      (∃ i : Fin T.kR, l.val = 3 + i.val) ∨
      (∃ j : Fin T.kL, l.val = 3 + T.kR + j.val) := by
  have := l.isLt
  unfold nLab at *
  by_cases h0 : l.val = 0
  · exact Or.inl h0
  by_cases h1 : l.val = 1
  · exact Or.inr (Or.inl h1)
  by_cases h2 : l.val = 2
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases hR : l.val < 3 + T.kR
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨l.val - 3, by omega⟩, by simp only; omega⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr
    ⟨⟨l.val - (3 + T.kR), by omega⟩, by simp only; omega⟩)))

@[simp] theorem normalOf_right (T : LabelTables) (i : Fin T.kR) :
    qPlane (T.normalOf (3 + i.val)) = T.rightNormal i := by
  have hi := i.isLt
  simp [normalOf, rightNormal,
    show 3 + i.val ≠ 1 by omega, show 3 + i.val ≠ 2 by omega,
    show 3 + i.val < 3 + T.kR by omega]

@[simp] theorem normalOf_left (T : LabelTables) (j : Fin T.kL) :
    qPlane (T.normalOf (3 + T.kR + j.val)) = T.leftNormal j := by
  simp [normalOf, leftNormal,
    show 3 + T.kR + j.val ≠ 1 by omega, show 3 + T.kR + j.val ≠ 2 by omega,
    show ¬3 + T.kR + j.val < 3 + T.kR by omega,
    show 3 + T.kR + j.val - 3 - T.kR = j.val by omega]

end Certificate.LabelTables

namespace FloorPolygon

variable {n : ℕ} (F : FloorPolygon n)

def certificateContact (top : Fin n) (T : LabelTables) (l : Fin T.nLab) : Fin n :=
  if l.val = 0 then F.base
  else if l.val = 1 then F.tip
  else if l.val = 2 then top
  else Classical.choose (F.exists_support (qPlane (T.normalOf l.val)))

@[simp] theorem certificateContact_minus (top : Fin n) (T : LabelTables) :
    F.certificateContact top T (T.boundaryEquiv (floorMinus T.kR T.kL)) = F.base := by
  simp [certificateContact]

@[simp] theorem certificateContact_plus (top : Fin n) (T : LabelTables) :
    F.certificateContact top T (T.boundaryEquiv (floorPlus T.kR T.kL)) = F.tip := by
  simp [certificateContact]

@[simp] theorem certificateContact_top (top : Fin n) (T : LabelTables) :
    F.certificateContact top T (T.boundaryEquiv (topIndex T.kR T.kL)) = top := by
  simp [certificateContact]

theorem certificateContact_support (top : Fin n)
    (hmax : ∀ i, (F.vertex i).im ≤ (F.vertex top).im)
    (T : LabelTables) (l : Fin T.nLab) :
    F.Supports (qPlane (T.normalOf l.val)) (F.certificateContact top T l) := by
  unfold certificateContact
  split_ifs with h0 h1 h2
  · intro j
    simpa [h0, LabelTables.normalOf, qPlane, F.base_zero] using F.nonneg j
  · intro j
    simpa [h1, LabelTables.normalOf, qPlane, F.tip_im] using F.nonneg j
  · intro j
    simpa [h2, LabelTables.normalOf, qPlane] using hmax j
  · exact Classical.choose_spec (F.exists_support _)

theorem certificateContact_right_support (top : Fin n)
    (hmax : ∀ i, (F.vertex i).im ≤ (F.vertex top).im)
    (T : LabelTables) (i : Fin T.kR) :
    F.Supports (T.rightNormal i)
      (F.certificateContact top T (T.boundaryEquiv (rightIndex T.kL i))) := by
  have h := F.certificateContact_support top hmax T
    (T.boundaryEquiv (rightIndex T.kL i))
  simpa only [LabelTables.boundaryEquiv_right, LabelTables.normalOf_right] using h

theorem certificateContact_left_support (top : Fin n)
    (hmax : ∀ i, (F.vertex i).im ≤ (F.vertex top).im)
    (T : LabelTables) (j : Fin T.kL) :
    F.Supports (T.leftNormal j)
      (F.certificateContact top T (T.boundaryEquiv (leftIndex T.kR j))) := by
  have h := F.certificateContact_support top hmax T
    (T.boundaryEquiv (leftIndex T.kR j))
  simpa only [LabelTables.boundaryEquiv_left, LabelTables.normalOf_left] using h

theorem Supports.hull {u : Plane} {i : Fin n} (h : F.Supports u i)
    {x : Plane} (hx : x ∈ convexHull ℝ (Set.range F.vertex)) :
    inner ℝ u x ≤ inner ℝ u (F.vertex i) := by
  apply convexHull_min ?_ (convex_halfSpace_le (innerSL ℝ u).isLinear _) hx
  rintro _ ⟨j, rfl⟩
  exact (F.supports_iff_inner u i).mp h j

theorem certificateContact_support_eq (top : Fin n)
    (hmax : ∀ i, (F.vertex i).im ≤ (F.vertex top).im)
    (T : LabelTables) (l : Fin T.nLab) :
    support (convexHull ℝ (Set.range F.vertex)) (qPlane (T.normalOf l.val)) =
      inner ℝ (qPlane (T.normalOf l.val)) (F.vertex (F.certificateContact top T l)) := by
  have hc := (Set.finite_range F.vertex).isCompact_convexHull ℝ
  have hm : F.vertex (F.certificateContact top T l) ∈
      convexHull ℝ (Set.range F.vertex) :=
    subset_convexHull ℝ _ (Set.mem_range_self _)
  apply le_antisymm
  · exact (support_le_iff hc ⟨_, hm⟩ _ _).mpr fun x hx =>
      (F.certificateContact_support top hmax T l).hull F hx
  · exact le_support hc hm _

theorem certificateContact_completed_prefix {V : Set Plane} (P : ShortestVertexPath V)
    (F : FloorPolygon (P.edges + 1)) (hvertex : ∀ i, P.vertex i = F.vertex i)
    (top : Fin (P.edges + 1)) (htop : 0 < (F.vertex top).im)
    (hmax : ∀ i, (F.vertex i).im ≤ (F.vertex top).im)
    (T : LabelTables) (hT : labelsOK T = true) (r : ℕ) :
    IsBoundaryInterval (completedPrefix
      (fun l => (F.certificateContact top T (T.boundaryEquiv l)).val) r) := by
  exact F.support_completed_prefix P hvertex top htop hmax
    (fun l => F.certificateContact top T (T.boundaryEquiv l))
    (F.certificateContact_minus top T) (F.certificateContact_plus top T)
    (F.certificateContact_top top T) T.rightNormal T.leftNormal
    (T.rightNormal_re_pos hT) (T.leftNormal_re_neg hT)
    (T.rightNormal_cross_pos hT) (T.leftNormal_cross_pos hT)
    (F.certificateContact_right_support top hmax T)
    (F.certificateContact_left_support top hmax T) r

end FloorPolygon

namespace Certificate.LabelTables

def FourFamily (T : LabelTables) (pLo pHi qLo qHi : ℕ) (S : Set (Fin T.nLab)) : Prop :=
  (∃ a b : ℕ, qLo ≤ a ∧ a < b ∧ b ≤ T.kL ∧
    S = {l | 3 + T.kR + a ≤ l.val ∧ l.val < 3 + T.kR + b}) ∨
  (∃ j : ℕ, j ≤ qHi ∧ j ≤ T.kL ∧
    S = {l | l.val = 0 ∨ 3 + T.kR + j ≤ l.val}) ∨
  (∃ s : ℕ, pLo ≤ s ∧ s ≤ T.kR ∧
    S = {l | l.val = 1 ∨ 3 ≤ l.val ∧ l.val < 3 + s}) ∨
  (∃ a b : ℕ, a ≤ b ∧ b ≤ pHi ∧
    S = {l | 3 + a ≤ l.val ∧ l.val < 3 + b})

theorem fourFamily_reindex (T : LabelTables) {pLo pHi qLo qHi : ℕ}
    (hpHi : pHi ≤ T.kR) {S : Set (Fin T.nLab)} (hne : S.Nonempty)
    (hS : UpperBound.FourFamily T.kR T.kL pLo pHi qLo qHi
      (T.boundaryEquiv ⁻¹' S)) :
    T.FourFamily pLo pHi qLo qHi S := by
  rcases hS with ⟨a, b, hqa, hab, hbm, he⟩ | ⟨j, hjq, he⟩ |
    ⟨s, hps, hsk, he⟩ | ⟨a, b, hab, hbp, he⟩
  · have hab' : a < b := by
      obtain ⟨l, hl⟩ := hne
      have hh : T.boundaryEquiv.symm l ∈ T.boundaryEquiv ⁻¹' S := by simpa using hl
      rw [he] at hh
      change _ ≤ _ ∧ _ < _ at hh
      omega
    refine Or.inl ⟨a, b, hqa, hab', hbm, ?_⟩
    ext l
    obtain ⟨c, rfl⟩ := T.boundaryEquiv.surjective l
    have hh : T.boundaryEquiv c ∈ S ↔
        T.kR + 3 + a ≤ c.val ∧ c.val < T.kR + 3 + b := by
      change c ∈ T.boundaryEquiv ⁻¹' S ↔ _
      rw [he]; rfl
    rw [hh]
    simp only [mem_ofPred_eq]
    rcases contactIndex_cases c with rfl | rfl | ⟨i, rfl⟩ | rfl | ⟨j, rfl⟩ <;>
      simp only [boundaryEquiv_minus, boundaryEquiv_plus, boundaryEquiv_right,
        boundaryEquiv_top, boundaryEquiv_left, Fin.val_mk] <;>
      dsimp only [floorMinus, floorPlus, topIndex, rightIndex, leftIndex] <;> omega
  · refine Or.inr (Or.inl ⟨min j T.kL, (min_le_left _ _).trans hjq,
      min_le_right _ _, ?_⟩)
    ext l
    obtain ⟨c, rfl⟩ := T.boundaryEquiv.surjective l
    have hh : T.boundaryEquiv c ∈ S ↔ c.val = 0 ∨ T.kR + 3 + j ≤ c.val := by
      change c ∈ T.boundaryEquiv ⁻¹' S ↔ _
      rw [he]; rfl
    rw [hh]
    simp only [mem_ofPred_eq]
    rcases contactIndex_cases c with rfl | rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ <;>
      simp only [boundaryEquiv_minus, boundaryEquiv_plus, boundaryEquiv_right,
        boundaryEquiv_top, boundaryEquiv_left, Fin.val_mk] <;>
      dsimp only [floorMinus, floorPlus, topIndex, rightIndex, leftIndex] <;>
      (first | omega | simp only [eq_self, true_or])
  · refine Or.inr (Or.inr (Or.inl ⟨s, hps, hsk, ?_⟩))
    ext l
    obtain ⟨c, rfl⟩ := T.boundaryEquiv.surjective l
    have hh : T.boundaryEquiv c ∈ S ↔ c.val = 1 ∨ 2 ≤ c.val ∧ c.val < 2 + s := by
      change c ∈ T.boundaryEquiv ⁻¹' S ↔ _
      rw [he]; rfl
    rw [hh]
    simp only [mem_ofPred_eq]
    rcases contactIndex_cases c with rfl | rfl | ⟨i, rfl⟩ | rfl | ⟨j, rfl⟩ <;>
      simp only [boundaryEquiv_minus, boundaryEquiv_plus, boundaryEquiv_right,
        boundaryEquiv_top, boundaryEquiv_left, Fin.val_mk] <;>
      dsimp only [floorMinus, floorPlus, topIndex, rightIndex, leftIndex] <;>
      (first | omega | simp only [eq_self, true_or])
  · refine Or.inr (Or.inr (Or.inr ⟨a, b, hab, hbp, ?_⟩))
    ext l
    obtain ⟨c, rfl⟩ := T.boundaryEquiv.surjective l
    have hh : T.boundaryEquiv c ∈ S ↔ 2 + a ≤ c.val ∧ c.val < 2 + b := by
      change c ∈ T.boundaryEquiv ⁻¹' S ↔ _
      rw [he]; rfl
    rw [hh]
    simp only [mem_ofPred_eq]
    rcases contactIndex_cases c with rfl | rfl | ⟨i, rfl⟩ | rfl | ⟨j, rfl⟩ <;>
      simp only [boundaryEquiv_minus, boundaryEquiv_plus, boundaryEquiv_right,
        boundaryEquiv_top, boundaryEquiv_left, Fin.val_mk] <;>
      dsimp only [floorMinus, floorPlus, topIndex, rightIndex, leftIndex] <;> omega

def CompletionProperty (T : LabelTables) (rank : Fin T.nLab → ℕ)
    (pLo pHi qLo qHi : ℕ) : Prop :=
  ∀ r, completedPrefix rank r = ∅ ∨ completedPrefix rank r = Set.univ ∨
    T.FourFamily pLo pHi qLo qHi (completedPrefix rank r) ∨
    T.FourFamily pLo pHi qLo qHi (completedPrefix rank r)ᶜ

theorem CompletionProperty.prefixForce_le {T : LabelTables}
    {rank : Fin T.nLab → ℕ} {pLo pHi qLo qHi : ℕ}
    (hcomp : T.CompletionProperty rank pLo pHi qLo qHi)
    (f : Fin T.nLab → Plane) (hbalance : ∑ l, f l = 0)
    (hfamily : ∀ S : Finset (Fin T.nLab), T.FourFamily pLo pHi qLo qHi (S : Set _) →
      ‖∑ l ∈ S, f l‖ ≤ 1) (r : ℕ) :
    ‖prefixForce f rank r‖ ≤ 1 := by
  classical
  let S := Finset.univ.filter (fun l => rank l ≤ r)
  have hS : (S : Set _) = completedPrefix rank r := by
    ext l
    simp [S, completedPrefix]
  change ‖∑ l ∈ S, f l‖ ≤ 1
  rcases hcomp r with he | he | hf | hf
  · have heS : S = ∅ := Finset.coe_injective (by simpa using hS.trans he)
    simp [heS]
  · have heS : S = Finset.univ := Finset.coe_injective (by simpa using hS.trans he)
    simp [heS, hbalance]
  · exact hfamily S (hS ▸ hf)
  · have hh := hfamily Sᶜ (by simpa only [Finset.coe_compl, hS] using hf)
    rw [norm_sum_compl f S hbalance] at hh
    exact hh

end Certificate.LabelTables

namespace NormalizedWitness

variable {K : Set Plane} (W : NormalizedWitness K)

def contactVertex (T : LabelTables) : Fin T.nLab → Fin (W.path.edges + 1) :=
  W.polygon.certificateContact W.top T

def contactPoint (T : LabelTables) (l : Fin T.nLab) : Plane :=
  W.polygon.vertex (W.contactVertex T l)

def contactRank (T : LabelTables) (l : Fin T.nLab) : ℕ :=
  (W.contactVertex T l).val

def boundaryRank (T : LabelTables) : ContactIndex T.kR T.kL → ℕ :=
  W.contactRank T ∘ T.boundaryEquiv

@[simp] theorem contactVertex_minus (T : LabelTables) :
    W.contactVertex T ⟨0, by unfold LabelTables.nLab; omega⟩ = W.polygon.base := by
  simp [contactVertex, FloorPolygon.certificateContact]

@[simp] theorem contactVertex_plus (T : LabelTables) :
    W.contactVertex T ⟨1, by unfold LabelTables.nLab; omega⟩ = W.polygon.tip := by
  simp [contactVertex, FloorPolygon.certificateContact]

@[simp] theorem contactVertex_top (T : LabelTables) :
    W.contactVertex T ⟨2, by unfold LabelTables.nLab; omega⟩ = W.top := by
  simp [contactVertex, FloorPolygon.certificateContact]

theorem contactPoint_eq_path (T : LabelTables) (l : Fin T.nLab) :
    W.contactPoint T l = W.path.vertex (W.contactVertex T l) :=
  (W.vertex_eq _).symm

theorem contactRank_le (T : LabelTables) (l : Fin T.nLab) :
    W.contactRank T l ≤ W.path.edges := Nat.le_of_lt_succ (W.contactVertex T l).isLt

theorem contactRank_tied (T : LabelTables) {a b : Fin T.nLab}
    (h : W.contactPoint T a = W.contactPoint T b) :
    W.contactRank T a = W.contactRank T b :=
  congrArg Fin.val (W.polygon.injective h)

theorem completedPrefix_tied (T : LabelTables) {a b : Fin T.nLab}
    (h : W.contactPoint T a = W.contactPoint T b) (r : ℕ) :
    a ∈ completedPrefix (W.contactRank T) r ↔ b ∈ completedPrefix (W.contactRank T) r := by
  change W.contactRank T a ≤ r ↔ W.contactRank T b ≤ r
  rw [W.contactRank_tied T h]

theorem contact_support_eq (T : LabelTables) (l : Fin T.nLab) :
    support (convexHull ℝ W.vertices) (qPlane (T.normalOf l.val)) =
      inner ℝ (qPlane (T.normalOf l.val)) (W.contactPoint T l) := by
  have hF : Set.range W.polygon.vertex = W.vertices := by
    exact (congrArg Set.range (funext fun i => (W.vertex_eq i).symm)).trans W.path.range_eq
  simpa only [hF, contactPoint, contactVertex] using
    W.polygon.certificateContact_support_eq W.top W.top_max T l

theorem boundaryRank_minus_lt_top (T : LabelTables) :
    W.boundaryRank T (floorMinus T.kR T.kL) <
      W.boundaryRank T (topIndex T.kR T.kL) := by
  simpa [boundaryRank, contactRank] using W.base_before_top

theorem boundaryRank_top_lt_plus (T : LabelTables) :
    W.boundaryRank T (topIndex T.kR T.kL) <
      W.boundaryRank T (floorPlus T.kR T.kL) := by
  simpa [boundaryRank, contactRank] using W.top_before_tip

theorem contact_prefix (T : LabelTables) (hT : labelsOK T = true) (r : ℕ) :
    IsBoundaryInterval (completedPrefix (W.boundaryRank T) r) :=
  FloorPolygon.certificateContact_completed_prefix W.path W.polygon W.vertex_eq
    W.top W.top_pos W.top_max T hT r

theorem contact_splits (T : LabelTables) (hT : labelsOK T = true) :
    ∃ p q, p ≤ T.kR ∧ q ≤ T.kL ∧
      (∀ i : Fin T.kR, i.val < p ↔
        W.boundaryRank T (floorPlus T.kR T.kL) ≤ W.boundaryRank T (rightIndex T.kL i)) ∧
      (∀ j : Fin T.kL, j.val < q ↔
        W.boundaryRank T (floorMinus T.kR T.kL) < W.boundaryRank T (leftIndex T.kR j)) :=
  exists_contact_split (W.boundaryRank T) (W.contact_prefix T hT)
    (W.boundaryRank_minus_lt_top T) (W.boundaryRank_top_lt_plus T)

theorem certificate_contacts (T : LabelTables) (hT : labelsOK T = true) :
    ∃ p q, p ≤ T.kR ∧ q ≤ T.kL ∧
      (∀ i : Fin T.kR, i.val < p ↔
        W.boundaryRank T (floorPlus T.kR T.kL) ≤ W.boundaryRank T (rightIndex T.kL i)) ∧
      (∀ j : Fin T.kL, j.val < q ↔
        W.boundaryRank T (floorMinus T.kR T.kL) < W.boundaryRank T (leftIndex T.kR j)) ∧
      ∀ pLo pHi qLo qHi, pLo ≤ p → p ≤ pHi → pHi ≤ T.kR →
        qLo ≤ q → q ≤ qHi → T.CompletionProperty (W.contactRank T) pLo pHi qLo qHi := by
  obtain ⟨p, q, hp, hq, hR, hL⟩ := W.contact_splits T hT
  refine ⟨p, q, hp, hq, hR, hL, ?_⟩
  intro pLo pHi qLo qHi hpLo hpHi hpK hqLo hqHi r
  let S := completedPrefix (W.contactRank T) r
  by_cases hne : S.Nonempty
  · by_cases hcne : Sᶜ.Nonempty
    · have hcyc : (completedPrefix (W.boundaryRank T) r).Nonempty := by
        obtain ⟨l, hl⟩ := hne
        exact ⟨T.boundaryEquiv.symm l, by simpa [boundaryRank, completedPrefix, S] using hl⟩
      have hccyc : (completedPrefix (W.boundaryRank T) r)ᶜ.Nonempty := by
        obtain ⟨l, hl⟩ := hcne
        exact ⟨T.boundaryEquiv.symm l, by simpa [boundaryRank, completedPrefix, S] using hl⟩
      have hh := completedPrefix_four_families (W.boundaryRank T) (W.contact_prefix T hT)
        (W.boundaryRank_minus_lt_top T) (W.boundaryRank_top_lt_plus T)
        hp hq hpLo hpHi hqLo hqHi hR hL r hcyc hccyc
      rcases hh with hh | hh
      · exact Or.inr (Or.inr (Or.inl (T.fourFamily_reindex hpK hne hh)))
      · exact Or.inr (Or.inr (Or.inr (T.fourFamily_reindex hpK hcne hh)))
    · exact Or.inr (Or.inl (Set.eq_univ_iff_forall.mpr fun l => by
        by_contra hl; exact hcne ⟨l, hl⟩))
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

end NormalizedWitness

namespace Certificate

theorem mem_labelBlock_iff (o a b l : ℕ) :
    l ∈ labelBlock o a b ↔ o + a ≤ l ∧ l < o + b := by
  simp only [labelBlock, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨l - o, by omega, by omega⟩

theorem LabelTables.fourFamily_prefixFamily (T : LabelTables) {p q : ℕ}
    (hp : p ≤ T.kR) {S : Finset ℕ} (hS : S ⊆ Finset.range T.nLab)
    (hf : T.FourFamily p p q q {l | l.val ∈ S}) : PrefixFamily T p q S := by
  have hin (l : ℕ) (hl : ¬l < T.nLab) : l ∉ S := by
    intro hm
    exact hl (Finset.mem_range.mp (hS hm))
  rcases hf with ⟨a, b, hqa, hab, hbk, he⟩ | ⟨j, hjq, hjk, he⟩ |
    ⟨j, hpj, hjk, he⟩ | ⟨a, b, hab, hbp, he⟩
  · refine Or.inl ⟨a, b, hqa, hab.le, hbk, ?_⟩
    ext l
    rw [mem_labelBlock_iff]
    by_cases hl : l < T.nLab
    · have hh := Set.ext_iff.mp he ⟨l, hl⟩
      exact hh
    · have hh := hin l hl
      unfold LabelTables.nLab at hl
      simp only [hh, false_iff]
      omega
  · refine Or.inr (Or.inl ⟨j, hjq, ?_⟩)
    ext l
    simp only [Finset.mem_insert, mem_labelBlock_iff]
    by_cases hl : l < T.nLab
    · have hh := Set.ext_iff.mp he ⟨l, hl⟩
      change (l ∈ S ↔ l = 0 ∨ 3 + T.kR + j ≤ l) at hh
      unfold LabelTables.nLab at hl
      simpa only [hl, and_true] using hh
    · have hh := hin l hl
      unfold LabelTables.nLab at hl
      simp only [hh, false_iff]
      omega
  · refine Or.inr (Or.inr (Or.inl ⟨j, hpj, hjk, ?_⟩))
    ext l
    simp only [Finset.mem_insert, mem_labelBlock_iff]
    by_cases hl : l < T.nLab
    · have hh := Set.ext_iff.mp he ⟨l, hl⟩
      change (l ∈ S ↔ l = 1 ∨ 3 ≤ l ∧ l < 3 + j) at hh
      omega
    · have hh := hin l hl
      unfold LabelTables.nLab at hl
      simp only [hh, false_iff]
      omega
  · refine Or.inr (Or.inr (Or.inr ⟨a, b, hab, hbp, ?_⟩))
    ext l
    rw [mem_labelBlock_iff]
    by_cases hl : l < T.nLab
    · have hh := Set.ext_iff.mp he ⟨l, hl⟩
      exact hh
    · have hh := hin l hl
      unfold LabelTables.nLab at hl
      simp only [hh, false_iff]
      omega

theorem LabelTables.CompletionProperty.contactPrefixes {T : LabelTables}
    {p q : ℕ} (hp : p ≤ T.kR) {rank : Fin T.nLab → ℕ} {rankNat : ℕ → ℕ}
    (hrank : ∀ l : Fin T.nLab, rankNat l.val = rank l)
    (hc : T.CompletionProperty rank p p q q) (m : ℕ) :
    ContactPrefixes T p q rankNat m := by
  intro r _
  let S := (Finset.range T.nLab).filter (fun l => rankNat l ≤ r)
  have hS : S ⊆ Finset.range T.nLab := Finset.filter_subset _ _
  have hset : {l : Fin T.nLab | l.val ∈ S} = completedPrefix rank r := by
    ext l
    simp [S, completedPrefix, hrank l]
  change S = ∅ ∨ S = Finset.range T.nLab ∨ PrefixFamily T p q S ∨
    PrefixFamily T p q (Finset.range T.nLab \ S)
  rcases hc r with he | he | hf | hf
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    have hh : (⟨l, Finset.mem_range.mp (hS hl)⟩ : Fin T.nLab) ∈
        completedPrefix rank r := hset ▸ hl
    simp only [he, Set.mem_empty_iff_false] at hh
  · right; left
    apply Finset.Subset.antisymm hS
    intro l hl
    have hh : (⟨l, Finset.mem_range.mp hl⟩ : Fin T.nLab) ∈
        completedPrefix rank r := by rw [he]; trivial
    rw [← hset] at hh
    exact hh
  · exact Or.inr (Or.inr (Or.inl (T.fourFamily_prefixFamily hp hS (hset ▸ hf))))
  · have hcompl :
        {l : Fin T.nLab | l.val ∈ Finset.range T.nLab \ S} =
          (completedPrefix rank r)ᶜ := by
      rw [← hset]
      ext l
      simp
    exact Or.inr (Or.inr (Or.inr
      (T.fourFamily_prefixFamily hp Finset.sdiff_subset (hcompl ▸ hf))))

end Certificate

namespace NormalizedWitness

variable {K : Set Plane} (W : NormalizedWitness K)

def contactRankNat (T : LabelTables) (l : ℕ) : ℕ :=
  if h : l < T.nLab then W.contactRank T ⟨l, h⟩ else 0

@[simp] theorem contactRankNat_coe (T : LabelTables) (l : Fin T.nLab) :
    W.contactRankNat T l.val = W.contactRank T l := by
  simp [contactRankNat, l.isLt]

theorem contactRankNat_le (T : LabelTables) (l : ℕ) (hl : l < T.nLab) :
    W.contactRankNat T l ≤ W.path.edges := by
  simpa only [contactRankNat, dite_eq_left hl] using W.contactRank_le T ⟨l, hl⟩

theorem contact_natExt (T : LabelTables) (l : Fin T.nLab) :
    natExt W.path.vertex (W.contactRankNat T l.val) = W.contactPoint T l := by
  rw [W.contactRankNat_coe, natExt_of_le _ (W.contactRank_le T l)]
  exact (W.contactPoint_eq_path T l).symm

theorem certificate_contactData (T : LabelTables) :
    ContactData T (convexHull ℝ W.vertices)
      (fun l => natExt W.path.vertex (W.contactRankNat T l)) := by
  constructor
  · intro l hl
    rw [W.contact_natExt T ⟨l, hl⟩, W.contactPoint_eq_path]
    exact subset_convexHull ℝ _ (W.path.range_eq.subset (Set.mem_range_self _))
  · intro l hl
    rw [W.contact_natExt T ⟨l, hl⟩]
    exact (W.contact_support_eq T ⟨l, hl⟩).symm

theorem certificate_contactPrefixes (T : LabelTables) (hT : labelsOK T = true) :
    ∃ p q, p ≤ T.kR ∧ q ≤ T.kL ∧
      ContactPrefixes T p q (W.contactRankNat T) W.path.edges := by
  obtain ⟨p, q, hp, hq, _, _, hc⟩ := W.certificate_contacts T hT
  refine ⟨p, q, hp, hq, ?_⟩
  exact Certificate.LabelTables.CompletionProperty.contactPrefixes hp
    (W.contactRankNat_coe T)
    (hc p p q q le_rfl le_rfl hp le_rfl le_rfl) W.path.edges

end NormalizedWitness

end MoserWorm.UpperBound
end
end ContactOrderPart

section ContactModelBridge
noncomputable section

namespace MoserWorm.UpperBound.Certificate

open Set

theorem contactModel_exists {K : Set Plane} (W : NormalizedWitness K)
    (T : LabelTables) (hT : labelsOK T = true) :
    Nonempty (ContactModel T (convexHull ℝ W.vertices) (natExt W.path.vertex) W.path.edges) := by
  obtain ⟨p, q, hp, hq, hprefix⟩ := W.certificate_contactPrefixes T hT
  refine ⟨{
    rank := W.contactRankNat T
    p := p
    q := q
    rank_le := W.contactRankNat_le T
    contacts := W.certificate_contactData T
    floor_order := ?_
    p_le := hp
    q_le := hq
    prefixes := hprefix }⟩
  have h0 : 0 < T.nLab := by unfold LabelTables.nLab; omega
  have h1 : 1 < T.nLab := by unfold LabelTables.nLab; omega
  rw [W.contact_natExt T ⟨0, h0⟩, W.contact_natExt T ⟨1, h1⟩]
  change (W.polygon.vertex (W.contactVertex T ⟨0, h0⟩)).re ≤
    (W.polygon.vertex (W.contactVertex T ⟨1, h1⟩)).re
  rw [W.contactVertex_minus, W.contactVertex_plus, W.polygon.base_zero]
  exact W.polygon.tip_re.le

theorem Kquad_containsUnitSegment : ContainsUnitSegment Kquad := by
  obtain ⟨ha, hb, hab⟩ := Kquad_long_chord
  exact containsUnitSegment_of_dist_ge_one convex_Kquad ha hb hab.le

end MoserWorm.UpperBound.Certificate

end
end ContactModelBridge


section SparseCertSound
noncomputable section

open Finset MeasureTheory
open MoserWorm MoserWorm.UpperBound MoserWorm.UpperBound.Certificate MoserWorm.Cert

namespace MoserWorm.UpperBound


def nToQ2 (t : ℕ × ℤ × ℤ) : Q2 :=
  ((t.2.1 : ℚ) / (t.1 : ℚ), (t.2.2 : ℚ) / (t.1 : ℚ))

def iPlane (xy : ℤ × ℤ) : Plane := ⟨(xy.1 : ℝ), (xy.2 : ℝ)⟩

@[simp] lemma iPlane_zero : iPlane (0, 0) = 0 := by
  apply Complex.ext <;> simp [iPlane]

lemma iPlane_add (x1 y1 x2 y2 : ℤ) : iPlane (x1 + x2, y1 + y2) = iPlane (x1, y1) + iPlane (x2, y2) := by
  apply Complex.ext <;> simp [iPlane]

lemma iPlane_sub (x1 y1 x2 y2 : ℤ) : iPlane (x1 - x2, y1 - y2) = iPlane (x1, y1) - iPlane (x2, y2) := by
  apply Complex.ext <;> simp [iPlane]

lemma iPlane_smul (c x y : ℤ) : iPlane (c * x, c * y) = (c : ℝ) • iPlane (x, y) := by
  apply Complex.ext <;> simp [iPlane]

lemma iPlane_norm_sq (a : ℤ × ℤ) : ‖iPlane a‖ ^ 2 = ((a.1 * a.1 + a.2 * a.2 : ℤ) : ℝ) := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, iPlane]

lemma qPlane_nToQ2 {t : ℕ × ℤ × ℤ} :
    qPlane (nToQ2 t) = ((t.1 : ℝ)⁻¹) • iPlane (t.2.1, t.2.2) := by
  apply Complex.ext <;> simp only [qPlane, nToQ2, iPlane, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] <;> ring

lemma iPlane_eq_smul_qPlane {t : ℕ × ℤ × ℤ} (hd : 0 < t.1) :
    iPlane (t.2.1, t.2.2) = (t.1 : ℝ) • qPlane (nToQ2 t) := by
  have hne : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  rw [qPlane_nToQ2, smul_smul, mul_inv_cancel₀ hne, one_smul]

lemma allNatBelow_spec : ∀ (n : ℕ) (p : ℕ → Bool), allNatBelow n p = true → ∀ k < n, p k = true := by
  intro n
  induction n with
  | zero => intro _ _ k hk; omega
  | succ m ih =>
      intro p h k hk
      unfold allNatBelow at h
      simp only [Bool.and_eq_true] at h
      by_cases he : k = m
      · subst he; exact h.1
      · exact ih p h.2 k (by omega)

lemma allInRange_go_spec : ∀ (rem cur : ℕ) (f : ℕ → Bool),
    allInRange.go f rem cur = true → ∀ x, cur ≤ x → x < cur + rem → f x = true := by
  intro rem
  induction rem with
  | zero => intro cur f _ x hx1 hx2; omega
  | succ r ih =>
      intro cur f h x hx1 hx2
      unfold allInRange.go at h
      simp only [Bool.and_eq_true] at h
      by_cases he : x = cur
      · subst he; exact h.1
      · exact ih (cur + 1) f h.2 x (by omega) (by omega)

lemma allInRange_spec (lo hi : ℕ) (f : ℕ → Bool) (h : allInRange lo hi f = true) :
    ∀ x, lo ≤ x → x ≤ hi → f x = true := by
  intro x hx1 hx2
  unfold allInRange at h
  have hnl : ¬(hi < lo) := by omega
  simp only [hnl, ↓reduceIte] at h
  exact allInRange_go_spec (hi - lo + 1) lo f h x hx1 (by omega)


def T_star : LabelTables where
  kR := KR
  kL := KL
  right := Array.ofFn fun i : Fin KR => nToQ2 (normTable.get (3 + i.1))
  left := Array.ofFn fun j : Fin KL => nToQ2 (normTable.get (3 + KR + j.1))

lemma normTable_anchors :
    normTable.get 0 = (1, 0, -1) ∧ normTable.get 1 = (1, 0, -1) ∧ normTable.get 2 = (1, 0, 1) := by
  have h := normTable_ok
  unfold checkNormTable at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2⟩

lemma normTable_right_props :
    ∀ i < KR,
      let t := normTable.get (3 + i)
      0 < t.1 ∧ 0 < t.2.1 ∧ t.2.1 * t.2.1 + t.2.2 * t.2.2 = Int.ofNat (t.1 * t.1) := by
  have h := normTable_ok
  unfold checkNormTable at h
  simp only [Bool.and_eq_true] at h
  intro i hi
  have hp := allNatBelow_spec KR _ h.1.1.1.2 i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2⟩

lemma normTable_right_mono :
    ∀ i < KR - 1,
      let t1 := normTable.get (3 + i)
      let t2 := normTable.get (3 + i + 1)
      t1.2.2 * Int.ofNat t2.1 < t2.2.2 * Int.ofNat t1.1 := by
  have h := normTable_ok
  unfold checkNormTable at h
  simp only [Bool.and_eq_true] at h
  intro i hi
  have hp := allNatBelow_spec (KR - 1) _ h.1.1.2 i hi
  simp only [decide_eq_true_eq] at hp
  exact hp

lemma normTable_left_props :
    ∀ j < KL,
      let t := normTable.get (3 + KR + j)
      0 < t.1 ∧ t.2.1 < 0 ∧ t.2.1 * t.2.1 + t.2.2 * t.2.2 = Int.ofNat (t.1 * t.1) := by
  have h := normTable_ok
  unfold checkNormTable at h
  simp only [Bool.and_eq_true] at h
  intro j hj
  have hp := allNatBelow_spec KL _ h.1.2 j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2⟩

lemma normTable_left_anti :
    ∀ j < KL - 1,
      let t1 := normTable.get (3 + KR + j)
      let t2 := normTable.get (3 + KR + j + 1)
      t2.2.2 * Int.ofNat t1.1 < t1.2.2 * Int.ofNat t2.1 := by
  have h := normTable_ok
  unfold checkNormTable at h
  simp only [Bool.and_eq_true] at h
  intro j hj
  have hp := allNatBelow_spec (KL - 1) _ h.2 j hj
  simp only [decide_eq_true_eq] at hp
  exact hp

lemma normTable_pos : ∀ l < NLAB, 0 < (normTable.get l).1 := by
  intro l hl
  dsimp [NLAB] at hl
  by_cases h0 : l = 0
  · subst h0; rw [normTable_anchors.1]; decide
  by_cases h1 : l = 1
  · subst h1; rw [normTable_anchors.2.1]; decide
  by_cases h2 : l = 2
  · subst h2; rw [normTable_anchors.2.2]; decide
  by_cases hR : l < 3 + KR
  · have hi : l - 3 < KR := by dsimp [KR] at *; omega
    have h := (normTable_right_props (l - 3) hi).1
    rwa [show 3 + (l - 3) = l by omega] at h
  · have hj : l - (3 + KR) < KL := by dsimp [KR, KL] at *; omega
    have h := (normTable_left_props (l - (3 + KR)) hj).1
    rwa [show 3 + KR + (l - (3 + KR)) = l by omega] at h

lemma T_star_right_getD {i : ℕ} (hi : i < KR) :
    T_star.right.getD i (0, 0) = nToQ2 (normTable.get (3 + i)) := by
  simp [T_star, Array.getD, hi]

lemma T_star_left_getD {j : ℕ} (hj : j < KL) :
    T_star.left.getD j (0, 0) = nToQ2 (normTable.get (3 + KR + j)) := by
  simp [T_star, Array.getD, hj]

lemma T_star_normalOf : ∀ l < NLAB, T_star.normalOf l = nToQ2 (normTable.get l) := by
  intro l hl
  dsimp [NLAB] at hl
  unfold LabelTables.normalOf
  by_cases h0 : l = 0
  · subst h0; rw [normTable_anchors.1]; norm_num [nToQ2]
  by_cases h1 : l = 1
  · subst h1; rw [normTable_anchors.2.1]; norm_num [nToQ2]
  by_cases h2 : l = 2
  · subst h2; rw [normTable_anchors.2.2]; norm_num [nToQ2]
  by_cases hR : l < 3 + KR
  · have hi : l - 3 < KR := by dsimp [KR] at *; omega
    simp only [beq_iff_eq, h0, h1, h2, ↓reduceIte, T_star, hR]
    rw [show (Array.ofFn fun i : Fin KR => nToQ2 (normTable.get (3 + i.1))).getD (l - 3) (0, 0) =
      nToQ2 (normTable.get (3 + (l - 3))) by simp [Array.getD, hi]]
    rw [show 3 + (l - 3) = l by omega]
  · have hj : l - 3 - KR < KL := by dsimp [KR, KL] at *; omega
    simp only [beq_iff_eq, h0, h1, h2, ↓reduceIte, T_star, hR]
    rw [show (Array.ofFn fun j : Fin KL => nToQ2 (normTable.get (3 + KR + j.1))).getD (l - 3 - KR) (0, 0) =
      nToQ2 (normTable.get (3 + KR + (l - 3 - KR))) by simp [Array.getD, hj]]
    rw [show 3 + KR + (l - 3 - KR) = l by omega]

lemma qnorm2_nToQ2_one {t : ℕ × ℤ × ℤ} (hd : 0 < t.1)
    (hsq : t.2.1 * t.2.1 + t.2.2 * t.2.2 = Int.ofNat (t.1 * t.1)) :
    qnorm2 (nToQ2 t) = 1 := by
  have hdq : (t.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hsqq : (t.2.1 : ℚ) * (t.2.1 : ℚ) + (t.2.2 : ℚ) * (t.2.2 : ℚ) = (t.1 : ℚ) * (t.1 : ℚ) := by
    exact_mod_cast hsq
  simp only [qnorm2, nToQ2]
  field_simp [hdq]
  linarith

lemma T_star_labelsOK : labelsOK T_star = true := by
  unfold labelsOK
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro i hi
    rw [T_star_right_getD hi]
    obtain ⟨hd, hx, hsq⟩ := normTable_right_props i hi
    have hdq : (0 : ℚ) < ((normTable.get (3 + i)).1 : ℚ) := Nat.cast_pos.mpr hd
    have hxq : (0 : ℚ) < ((normTable.get (3 + i)).2.1 : ℚ) := Int.cast_pos.mpr hx
    exact ⟨div_pos hxq hdq, qnorm2_nToQ2_one hd hsq⟩
  · intro i hi
    have hi1 : i < KR := by dsimp [T_star, KR] at *; omega
    have hi2 : i + 1 < KR := by dsimp [T_star, KR] at *; omega
    rw [T_star_right_getD hi1, T_star_right_getD hi2]
    have hd1 : (0 : ℚ) < ((normTable.get (3 + i)).1 : ℚ) := Nat.cast_pos.mpr (normTable_right_props i hi1).1
    have hd2 : (0 : ℚ) < ((normTable.get (3 + (i + 1))).1 : ℚ) := Nat.cast_pos.mpr (normTable_right_props (i + 1) hi2).1
    have hm := normTable_right_mono i hi
    have hmq : ((normTable.get (3 + i)).2.2 : ℚ) * ((normTable.get (3 + i + 1)).1 : ℚ) <
        ((normTable.get (3 + i + 1)).2.2 : ℚ) * ((normTable.get (3 + i)).1 : ℚ) := by
      exact_mod_cast hm
    rw [show 3 + i + 1 = 3 + (i + 1) by omega] at hmq
    change ((normTable.get (3 + i)).2.2 : ℚ) / ((normTable.get (3 + i)).1 : ℚ) <
      ((normTable.get (3 + (i + 1))).2.2 : ℚ) / ((normTable.get (3 + (i + 1))).1 : ℚ)
    exact (div_lt_div_iff₀ hd1 hd2).mpr hmq
  · simp [T_star]
  · intro j hj
    rw [T_star_left_getD hj]
    obtain ⟨hd, hx, hsq⟩ := normTable_left_props j hj
    have hdq : (0 : ℚ) < ((normTable.get (3 + KR + j)).1 : ℚ) := Nat.cast_pos.mpr hd
    have hxq : ((normTable.get (3 + KR + j)).2.1 : ℚ) < 0 := Int.cast_lt_zero.mpr hx
    exact ⟨div_neg_of_neg_of_pos hxq hdq, qnorm2_nToQ2_one hd hsq⟩
  · intro j hj
    have hj1 : j < KL := by dsimp [T_star, KL] at *; omega
    have hj2 : j + 1 < KL := by dsimp [T_star, KL] at *; omega
    rw [T_star_left_getD hj1, T_star_left_getD hj2]
    have hd1 : (0 : ℚ) < ((normTable.get (3 + KR + j)).1 : ℚ) := Nat.cast_pos.mpr (normTable_left_props j hj1).1
    have hd2 : (0 : ℚ) < ((normTable.get (3 + KR + (j + 1))).1 : ℚ) := Nat.cast_pos.mpr (normTable_left_props (j + 1) hj2).1
    have hm := normTable_left_anti j hj
    have hmq : ((normTable.get (3 + KR + j + 1)).2.2 : ℚ) * ((normTable.get (3 + KR + j)).1 : ℚ) <
        ((normTable.get (3 + KR + j)).2.2 : ℚ) * ((normTable.get (3 + KR + j + 1)).1 : ℚ) := by
      exact_mod_cast hm
    rw [show 3 + KR + j + 1 = 3 + KR + (j + 1) by omega] at hmq
    change ((normTable.get (3 + KR + (j + 1))).2.2 : ℚ) / ((normTable.get (3 + KR + (j + 1))).1 : ℚ) <
      ((normTable.get (3 + KR + j)).2.2 : ℚ) / ((normTable.get (3 + KR + j)).1 : ℚ)
    exact (div_lt_div_iff₀ hd2 hd1).mpr hmq
  · simp [T_star]


def _root_.MoserWorm.Cert.PList.StrictFrom (lo : ℕ) : PList → Prop
  | .nil => True
  | .cons l _ _ rest => lo ≤ l ∧ l < NLAB ∧ rest.StrictFrom (l + 1)

def checkPListStrict (lo : ℕ) : PList → Bool
  | .nil => true
  | .cons l _ _ rest => lo <= l && l < NLAB && checkPListStrict (l + 1) rest

lemma checkPListStrict_sound : ∀ (fs : PList) (lo : ℕ),
    checkPListStrict lo fs = true → fs.StrictFrom lo := by
  intro fs
  induction fs with
  | nil => intro _ _; trivial
  | cons l x y rest ih =>
      intro lo h
      simp only [checkPListStrict, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, ih (l + 1) h.2⟩

theorem erowTable_packed_strict_check :
    allInRange 0 (2 * NSPECS - 1) (fun i => checkPListStrict 0 (erowTable.get i).packed) = true := by
  decide +kernel

lemma erowTable_packed_strict {eidx : ℕ} (he : eidx < 2 * NSPECS) :
    (erowTable.get eidx).packed.StrictFrom 0 := by
  have h := allInRange_spec 0 (2 * NSPECS - 1)
    (fun i => checkPListStrict 0 (erowTable.get i).packed) erowTable_packed_strict_check eidx
    (Nat.zero_le _) (by dsimp [NSPECS] at *; omega)
  exact checkPListStrict_sound _ 0 h

lemma _root_.MoserWorm.Cert.PList.StrictFrom.mono {fs : PList} {a b : ℕ} (h : fs.StrictFrom b) (hab : a ≤ b) :
    fs.StrictFrom a := by
  cases fs with
  | nil => trivial
  | cons l x y rest => exact ⟨le_trans hab h.1, h.2.1, h.2.2⟩

lemma getAt_lt_zero : ∀ {fs : PList} {lo k : ℕ}, fs.StrictFrom lo → k < lo → getAt k fs = (0, 0) := by
  intro fs
  induction fs with
  | nil => intros; rfl
  | cons l x y rest _ =>
      intro lo k hs hk
      have hkl : k < l := lt_of_lt_of_le hk hs.1
      have hne : (l == k) = false := beq_false_of_ne (by omega)
      simp [getAt, hne, hkl]

lemma addForce_strictFrom : ∀ (fs : PList) (lo lbl : ℕ) (dx dy : ℤ),
    fs.StrictFrom lo → lo ≤ lbl → lbl < NLAB → (addForce lbl dx dy fs).StrictFrom lo := by
  intro fs
  induction fs with
  | nil =>
      intro lo lbl dx dy _ hlo hhi
      exact ⟨hlo, hhi, trivial⟩
  | cons i x y rest ih =>
      intro lo lbl dx dy hs hlo hhi
      unfold addForce
      by_cases hlt : lbl < i
      · simp only [hlt, ↓reduceIte]
        exact ⟨hlo, hhi, by omega, hs.2.1, hs.2.2⟩
      · by_cases heq : lbl = i
        · have hb : (lbl == i) = true := beq_iff_eq.mpr heq
          simp only [hlt, hb, ↓reduceIte]
          exact hs
        · have hb : (lbl == i) = false := beq_false_of_ne heq
          simp only [hlt, hb, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hs.1, hs.2.1, ih (i + 1) lbl dx dy hs.2.2 (by omega) hhi⟩

lemma getAt_addForce : ∀ (fs : PList) (lo lbl k : ℕ) (dx dy : ℤ),
    fs.StrictFrom lo →
    getAt k (addForce lbl dx dy fs) =
      if k = lbl then ((getAt k fs).1 + dx, (getAt k fs).2 + dy) else getAt k fs := by
  intro fs
  induction fs with
  | nil =>
      intro lo lbl k dx dy _
      by_cases hk : k = lbl
      · subst hk; simp [addForce, getAt]
      · have hb : (lbl == k) = false := beq_false_of_ne (Ne.symm hk)
        by_cases hlt : k < lbl <;> simp [addForce, getAt, hk, hb, hlt]
  | cons i x y rest ih =>
      intro lo lbl k dx dy hs
      unfold addForce
      by_cases hlt : lbl < i
      · simp only [hlt, ↓reduceIte]
        by_cases hk : k = lbl
        · subst hk
          have hne : (i == k) = false := beq_false_of_ne (by omega)
          simp [getAt, hne, hlt]
        · have hne1 : (lbl == k) = false := beq_false_of_ne (Ne.symm hk)
          by_cases hkl : k < lbl
          · have hki : k < i := lt_trans hkl hlt
            have hne2 : (i == k) = false := beq_false_of_ne (by omega)
            simp [getAt, hk, hne1, hkl, hne2, hki]
          · simp [getAt, hk, hne1, hkl]
      · by_cases heq : lbl = i
        · subst heq
          simp only [hlt, beq_self_eq_true, ↓reduceIte]
          by_cases hk : k = lbl
          · subst hk; simp [getAt]
          · have hne : (lbl == k) = false := beq_false_of_ne (Ne.symm hk)
            by_cases hkl : k < lbl <;> simp [getAt, hk, hne, hkl]
        · have hb : (lbl == i) = false := beq_false_of_ne heq
          simp only [hlt, hb, Bool.false_eq_true, ↓reduceIte]
          have hgt : i < lbl := by omega
          by_cases hki : i = k
          · subst hki
            have hk : i ≠ lbl := by omega
            simp [getAt, hk]
          · have hbi : (i == k) = false := beq_false_of_ne hki
            by_cases hlt2 : k < i
            · have hk : k ≠ lbl := by omega
              simp [getAt, hbi, hlt2, hk]
            · simp only [getAt, hbi, hlt2, Bool.false_eq_true, ↓reduceIte]
              exact ih (i + 1) lbl k dx dy hs.2.2

lemma applyPacked_strictFrom (mult : ℤ) : ∀ (packed acc : PList),
    acc.StrictFrom 0 → checkPListBounds packed = true →
    (applyPacked mult acc packed).StrictFrom 0 := by
  intro packed
  induction packed with
  | nil => intro acc ha _; exact ha
  | cons l ix iy rest ih =>
      intro acc ha hb
      simp only [checkPListBounds, Bool.and_eq_true, decide_eq_true_eq] at hb
      exact ih _ (addForce_strictFrom acc 0 l (mult * ix) (mult * iy) ha (Nat.zero_le _) hb.1) hb.2

def plistDot (fs : PList) (z : ℕ → Plane) : ℝ :=
  ∑ l ∈ range NLAB, inner ℝ (iPlane (getAt l fs)) (z l)

def rawPackedDot (packed : PList) (z : ℕ → Plane) : ℝ :=
  match packed with
  | .nil => 0
  | .cons l ix iy rest => inner ℝ (iPlane (ix, iy)) (z l) + rawPackedDot rest z

lemma plistDot_addForce {fs : PList} {lbl : ℕ} (hs : fs.StrictFrom 0) (hlbl : lbl < NLAB)
    (dx dy : ℤ) (z : ℕ → Plane) :
    plistDot (addForce lbl dx dy fs) z = plistDot fs z + inner ℝ (iPlane (dx, dy)) (z lbl) := by
  unfold plistDot
  have hpt : ∀ l ∈ range NLAB,
      inner ℝ (iPlane (getAt l (addForce lbl dx dy fs))) (z l) =
      inner ℝ (iPlane (getAt l fs)) (z l) +
        (if l = lbl then inner ℝ (iPlane (dx, dy)) (z l) else 0) := by
    intro l _
    rw [getAt_addForce fs 0 lbl l dx dy hs]
    by_cases h : l = lbl
    · subst h; simp only [↓reduceIte]; rw [iPlane_add, inner_add_left]
    · simp [h]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  simp [hlbl]

lemma plistDot_applyPacked (mult : ℤ) : ∀ (packed acc : PList) (z : ℕ → Plane),
    acc.StrictFrom 0 → checkPListBounds packed = true →
    plistDot (applyPacked mult acc packed) z =
      plistDot acc z + (mult : ℝ) * rawPackedDot packed z := by
  intro packed
  induction packed with
  | nil => intro acc z _ _; simp [applyPacked, rawPackedDot]
  | cons l ix iy rest ih =>
      intro acc z ha hb
      simp only [checkPListBounds, Bool.and_eq_true, decide_eq_true_eq] at hb
      rw [applyPacked, ih _ z (addForce_strictFrom acc 0 l _ _ ha (Nat.zero_le _) hb.1) hb.2,
        plistDot_addForce ha hb.1, rawPackedDot, iPlane_smul, real_inner_smul_left]
      ring

lemma rawPackedDot_eq_plistDot : ∀ (packed : PList) (lo : ℕ) (z : ℕ → Plane),
    packed.StrictFrom lo →
    rawPackedDot packed z = ∑ l ∈ Ico lo NLAB, inner ℝ (iPlane (getAt l packed)) (z l) := by
  intro packed
  induction packed with
  | nil =>
      intro lo z _
      simp [rawPackedDot, getAt]
  | cons l ix iy rest ih =>
      intro lo z hs
      have hlo : lo ≤ l := hs.1
      have hhi : l < NLAB := hs.2.1
      rw [rawPackedDot, ih (l + 1) z hs.2.2]
      have hsplit : Ico lo NLAB = Ico lo l ∪ ({l} ∪ Ico (l + 1) NLAB) := by
        ext k; simp only [mem_union, mem_singleton, mem_Ico]; omega
      have hd1 : Disjoint (Ico lo l) ({l} ∪ Ico (l + 1) NLAB) := by
        rw [disjoint_left]; intro k hk1 hk2
        simp only [mem_Ico, mem_union, mem_singleton] at hk1 hk2; omega
      have hd2 : Disjoint ({l} : Finset ℕ) (Ico (l + 1) NLAB) := by
        rw [disjoint_left]; intro k hk1 hk2
        simp only [mem_singleton, mem_Ico] at hk1 hk2; omega
      rw [hsplit, sum_union hd1, sum_union hd2, sum_singleton]
      have hzero : ∑ k ∈ Ico lo l, inner ℝ (iPlane (getAt k (.cons l ix iy rest))) (z k) = 0 := by
        apply sum_eq_zero; intro k hk
        simp only [mem_Ico] at hk
        have hne : (l == k) = false := beq_false_of_ne (by omega)
        simp [getAt, hne, hk.2]
      have hmid : getAt l (.cons l ix iy rest) = (ix, iy) := by simp [getAt]
      have htail : ∑ k ∈ Ico (l + 1) NLAB, inner ℝ (iPlane (getAt k (.cons l ix iy rest))) (z k) =
          ∑ k ∈ Ico (l + 1) NLAB, inner ℝ (iPlane (getAt k rest)) (z k) := by
        apply sum_congr rfl; intro k hk
        simp only [mem_Ico] at hk
        have hne : (l == k) = false := beq_false_of_ne (by omega)
        have hnotlt : ¬(k < l) := by omega
        simp [getAt, hne, hnotlt]
      rw [hzero, zero_add, hmid, htail]

lemma sumAllAux_eq : ∀ (fs : PList) (lo : ℕ) (sx sy : ℤ),
    fs.StrictFrom lo →
    sumAllAux sx sy fs =
      (sx + ∑ l ∈ Ico lo NLAB, (getAt l fs).1, sy + ∑ l ∈ Ico lo NLAB, (getAt l fs).2) := by
  intro fs
  induction fs with
  | nil =>
      intro lo sx sy _
      simp [sumAllAux, getAt]
  | cons l ix iy rest ih =>
      intro lo sx sy hs
      have hlo : lo ≤ l := hs.1
      have hhi : l < NLAB := hs.2.1
      rw [sumAllAux, ih (l + 1) (sx + ix) (sy + iy) hs.2.2]
      have hsplit : Ico lo NLAB = Ico lo l ∪ ({l} ∪ Ico (l + 1) NLAB) := by
        ext k; simp only [mem_union, mem_singleton, mem_Ico]; omega
      have hd1 : Disjoint (Ico lo l) ({l} ∪ Ico (l + 1) NLAB) := by
        rw [disjoint_left]; intro k hk1 hk2
        simp only [mem_Ico, mem_union, mem_singleton] at hk1 hk2; omega
      have hd2 : Disjoint ({l} : Finset ℕ) (Ico (l + 1) NLAB) := by
        rw [disjoint_left]; intro k hk1 hk2
        simp only [mem_singleton, mem_Ico] at hk1 hk2; omega
      have hx0 : ∑ k ∈ Ico lo l, (getAt k (.cons l ix iy rest)).1 = 0 := by
        apply sum_eq_zero; intro k hk; simp only [mem_Ico] at hk
        have hne : (l == k) = false := beq_false_of_ne (by omega)
        simp [getAt, hne, hk.2]
      have hy0 : ∑ k ∈ Ico lo l, (getAt k (.cons l ix iy rest)).2 = 0 := by
        apply sum_eq_zero; intro k hk; simp only [mem_Ico] at hk
        have hne : (l == k) = false := beq_false_of_ne (by omega)
        simp [getAt, hne, hk.2]
      have hxt : ∑ k ∈ Ico (l + 1) NLAB, (getAt k (.cons l ix iy rest)).1 =
          ∑ k ∈ Ico (l + 1) NLAB, (getAt k rest).1 := by
        apply sum_congr rfl; intro k hk; simp only [mem_Ico] at hk
        have hne : (l == k) = false := beq_false_of_ne (by omega)
        have hnl : ¬(k < l) := by omega
        simp [getAt, hne, hnl]
      have hyt : ∑ k ∈ Ico (l + 1) NLAB, (getAt k (.cons l ix iy rest)).2 =
          ∑ k ∈ Ico (l + 1) NLAB, (getAt k rest).2 := by
        apply sum_congr rfl; intro k hk; simp only [mem_Ico] at hk
        have hne : (l == k) = false := beq_false_of_ne (by omega)
        have hnl : ¬(k < l) := by omega
        simp [getAt, hne, hnl]
      rw [hsplit, sum_union hd1, sum_union hd2, sum_singleton,
          sum_union hd1, sum_union hd2, sum_singleton,
          hx0, hy0, hxt, hyt]
      simp only [getAt, beq_self_eq_true, ↓reduceIte, zero_add]
      ext <;> ring

lemma checkBalanced_sum_zero {fs : PList} (hs : fs.StrictFrom 0) (hb : checkBalanced fs = true) :
    (∑ l ∈ range NLAB, iPlane (getAt l fs)) = 0 := by
  unfold checkBalanced at hb
  rw [sumAllAux_eq fs 0 0 0 hs] at hb
  simp only [zero_add, Nat.Ico_zero_eq_range, Bool.and_eq_true, beq_iff_eq] at hb
  apply Complex.ext
  · simp only [Complex.re_sum, iPlane, Complex.zero_re]
    have : (∑ l ∈ range NLAB, ((getAt l fs).1 : ℝ)) = ((∑ l ∈ range NLAB, (getAt l fs).1 : ℤ) : ℝ) := by
      push_cast; rfl
    rw [this, hb.1, Int.cast_zero]
  · simp only [Complex.im_sum, iPlane, Complex.zero_im]
    have : (∑ l ∈ range NLAB, ((getAt l fs).2 : ℝ)) = ((∑ l ∈ range NLAB, (getAt l fs).2 : ℤ) : ℝ) := by
      push_cast; rfl
    rw [this, hb.2, Int.cast_zero]


def specMatToQMat (M : SpecMat) : QMat :=
  (((M.m00 : ℚ) / (M.md : ℚ), (M.m01 : ℚ) / (M.md : ℚ)),
   ((M.m10 : ℚ) / (M.md : ℚ), (M.m11 : ℚ) / (M.md : ℚ)))

lemma checkOrthoMat_sound {M : SpecMat} (h : checkOrthoMat M = true) :
    0 < M.md ∧ isOrtho (specMatToQMat M) = true ∧ isDetOne (specMatToQMat M) = true := by
  unfold checkOrthoMat at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hmd, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ := h
  have hmdq : (M.md : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmd)
  have h1q : (M.m00 : ℚ) * M.m00 + M.m10 * M.m10 = (M.md : ℚ) * M.md := by exact_mod_cast h1
  have h2q : (M.m01 : ℚ) * M.m01 + M.m11 * M.m11 = (M.md : ℚ) * M.md := by exact_mod_cast h2
  have h3q : (M.m00 : ℚ) * M.m01 + M.m10 * M.m11 = 0 := by exact_mod_cast h3
  have h4q : (M.m00 : ℚ) * M.m11 - M.m01 * M.m10 = (M.md : ℚ) * M.md := by exact_mod_cast h4
  refine ⟨hmd, ?_, ?_⟩
  · unfold isOrtho specMatToQMat
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · field_simp [hmdq]; linear_combination h1q
    · field_simp [hmdq]; linear_combination h2q
    · field_simp [hmdq]; linear_combination h3q
  · unfold isDetOne specMatToQMat
    simp only [beq_iff_eq]
    field_simp [hmdq]; linear_combination h4q

lemma wallNorm_eq (i : Fin 4) : nToQ2 (wallNorm i.1) = nLit i := by
  fin_cases i <;> norm_num [wallNorm, nToQ2, nLit, tLit, unitFromHalftan]

lemma wallNorm_pos (i : Fin 4) : 0 < (wallNorm i.1).1 := by
  fin_cases i <;> decide

lemma rayCoeffs_eq (r : Fin 2) :
    let rc := rayCoeffs r.1
    0 < rc.1 ∧
    ((rc.2.1 : ℚ) / (rc.1 : ℚ) = ray r 0) ∧
    ((rc.2.2.1 : ℚ) / (rc.1 : ℚ) = ray r 1) ∧
    ((rc.2.2.2 : ℚ) / (rc.1 : ℚ) = ray r ⟨r.1 + 2, by omega⟩) := by
  fin_cases r <;> norm_num [rayCoeffs, ray, rayA, rayB]

lemma rayRhs_eq (r : Fin 2) :
    let rr := rayRhs r.1
    0 < rr.1 ∧ ((rr.2 : ℚ) / (rr.1 : ℚ) = Dray r) := by
  fin_cases r <;> norm_num [rayRhs, Dray, hLit]

lemma checkConeExp_support {M : SpecMat} {wi : Fin 4} {ce : ConeExp}
    {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    {z : ℕ → Plane} (hz : ContactData T_star C z)
    (hmd : 0 < M.md) (hce : checkConeExp normTable M wi.1 ce = true) :
    ce.l1 < NLAB ∧ ce.l2 < NLAB ∧ 0 < ce.cd ∧
    support C (qPlane (mApply (specMatToQMat M) (nLit wi))) ≤
      ((ce.c1 : ℝ) / (ce.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce.l1)) (z ce.l1) +
      ((ce.c2 : ℝ) / (ce.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce.l2)) (z ce.l2) := by
  unfold checkConeExp at hce
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hce
  obtain ⟨⟨⟨⟨⟨hl1, hl2⟩, hcd⟩, hc1⟩, hc2⟩, ⟨hx, hy⟩⟩ := hce
  refine ⟨hl1, hl2, hcd, ?_⟩
  have hd1 := normTable_pos ce.l1 hl1
  have hd2 := normTable_pos ce.l2 hl2
  have hdw := wallNorm_pos wi
  have hmdR : (0 : ℝ) < (M.md : ℝ) := Nat.cast_pos.mpr hmd
  have hcdR : (0 : ℝ) < (ce.cd : ℝ) := Nat.cast_pos.mpr hcd
  have hd1R : (0 : ℝ) < ((normTable.get ce.l1).1 : ℝ) := Nat.cast_pos.mpr hd1
  have hd2R : (0 : ℝ) < ((normTable.get ce.l2).1 : ℝ) := Nat.cast_pos.mpr hd2
  have hdwR : (0 : ℝ) < ((wallNorm wi.1).1 : ℝ) := Nat.cast_pos.mpr hdw
  have hxR :
      (((ce.c1 : ℝ) * ((normTable.get ce.l1).2.1 : ℝ) * ((normTable.get ce.l2).1 : ℝ) +
        (ce.c2 : ℝ) * ((normTable.get ce.l2).2.1 : ℝ) * ((normTable.get ce.l1).1 : ℝ)) *
        ((M.md : ℝ) * ((wallNorm wi.1).1 : ℝ))) =
      (((M.m00 : ℝ) * ((wallNorm wi.1).2.1 : ℝ) + (M.m01 : ℝ) * ((wallNorm wi.1).2.2 : ℝ)) *
        ((ce.cd : ℝ) * ((normTable.get ce.l1).1 : ℝ) * ((normTable.get ce.l2).1 : ℝ))) := by
    exact_mod_cast hx
  have hyR :
      (((ce.c1 : ℝ) * ((normTable.get ce.l1).2.2 : ℝ) * ((normTable.get ce.l2).1 : ℝ) +
        (ce.c2 : ℝ) * ((normTable.get ce.l2).2.2 : ℝ) * ((normTable.get ce.l1).1 : ℝ)) *
        ((M.md : ℝ) * ((wallNorm wi.1).1 : ℝ))) =
      (((M.m10 : ℝ) * ((wallNorm wi.1).2.1 : ℝ) + (M.m11 : ℝ) * ((wallNorm wi.1).2.2 : ℝ)) *
        ((ce.cd : ℝ) * ((normTable.get ce.l1).1 : ℝ) * ((normTable.get ce.l2).1 : ℝ))) := by
    exact_mod_cast hy
  have hvec : qPlane (mApply (specMatToQMat M) (nLit wi)) =
      ((ce.c1 : ℝ) / (ce.cd : ℝ)) • qPlane (T_star.normalOf ce.l1) +
      ((ce.c2 : ℝ) / (ce.cd : ℝ)) • qPlane (T_star.normalOf ce.l2) := by
    rw [← wallNorm_eq wi, T_star_normalOf ce.l1 hl1, T_star_normalOf ce.l2 hl2]
    apply Complex.ext
    · simp only [qPlane, mApply, specMatToQMat, nToQ2, Complex.add_re, Complex.smul_re, smul_eq_mul]
      push_cast
      field_simp [hmdR.ne', hcdR.ne', hd1R.ne', hd2R.ne', hdwR.ne']
      linarith
    · simp only [qPlane, mApply, specMatToQMat, nToQ2, Complex.add_im, Complex.smul_im, smul_eq_mul]
      push_cast
      field_simp [hmdR.ne', hcdR.ne', hd1R.ne', hd2R.ne', hdwR.ne']
      linarith
  have hle := support_conic hC hne
    (div_nonneg (by exact_mod_cast hc1) hcdR.le)
    (div_nonneg (by exact_mod_cast hc2) hcdR.le) hvec
  have hs1 := hz.supp ce.l1 (by simpa [T_star, LabelTables.nLab, NLAB, KR, KL] using hl1)
  have hs2 := hz.supp ce.l2 (by simpa [T_star, LabelTables.nLab, NLAB, KR, KL] using hl2)
  rw [← hs1, ← hs2] at hle
  exact hle

lemma erow_strict {m : ℕ} (hm : m < NSPECS) (r : Fin 2)
    {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    {z : ℕ → Plane} (hz : ContactData T_star C z)
    (hesc : (Dray r : ℝ) <
      ∑ i : Fin 4, (ray r i : ℝ) *
        support C (qPlane (mApply (specMatToQMat (specMatTable.get m)) (nLit i)))) :
    let row := erowTable.get (2 * m + r.1)
    0 < row.rd ∧ checkPListBounds row.packed = true ∧
    (row.irhs : ℝ) < rawPackedDot row.packed z := by
  have heidx : 2 * m + r.1 < 2 * NSPECS := by have := r.isLt; omega
  have hok := erowTable_all_ok (2 * m + r.1) heidx
  unfold checkERowAt at hok
  have hdiv : (2 * m + r.1) / 2 = m := by have := r.isLt; omega
  have hmod : (2 * m + r.1) % 2 = r.1 := by have := r.isLt; omega
  rw [hdiv, hmod] at hok
  set M := specMatTable.get m
  set row := erowTable.get (2 * m + r.1)
  set ce0 := (erowWitTable.get (2 * m + r.1)).1
  set ce1 := (erowWitTable.get (2 * m + r.1)).2.1
  set ce2 := (erowWitTable.get (2 * m + r.1)).2.2
  unfold checkERowWitness at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hrd, hpb⟩, hortho⟩, hce0⟩, hce1⟩, hce2⟩, hrhs⟩, heq⟩ := hok
  refine ⟨hrd, hpb, ?_⟩
  have hmd := (checkOrthoMat_sound hortho).1
  set w2 : Fin 4 := ⟨r.1 + 2, by have := r.isLt; omega⟩
  have hw2_eq : (if r.1 = 0 then 2 else 3) = w2.1 := by
    fin_cases r <;> rfl
  rw [hw2_eq] at hce2
  obtain ⟨hl01, hl02, hcd0, hs0⟩ := checkConeExp_support (wi := 0) hC hne hz hmd hce0
  obtain ⟨hl11, hl12, hcd1, hs1⟩ := checkConeExp_support (wi := 1) hC hne hz hmd hce1
  obtain ⟨hl21, hl22, hcd2, hs2⟩ := checkConeExp_support (wi := w2) hC hne hz hmd hce2
  obtain ⟨hrc_pos, ha0_eq, ha1_eq, ha2_eq⟩ := rayCoeffs_eq r
  obtain ⟨hrr_pos, hrr_eq⟩ := rayRhs_eq r
  have hra_nn0 : (0 : ℝ) ≤ (ray r 0 : ℝ) := by exact_mod_cast ray_nonneg r 0
  have hra_nn1 : (0 : ℝ) ≤ (ray r 1 : ℝ) := by exact_mod_cast ray_nonneg r 1
  have hra_nn2 : (0 : ℝ) ≤ (ray r w2 : ℝ) := by exact_mod_cast ray_nonneg r w2
  have hsum_eq :
      (∑ i : Fin 4, (ray r i : ℝ) * support C (qPlane (mApply (specMatToQMat M) (nLit i)))) =
      (ray r 0 : ℝ) * support C (qPlane (mApply (specMatToQMat M) (nLit 0))) +
      (ray r 1 : ℝ) * support C (qPlane (mApply (specMatToQMat M) (nLit 1))) +
      (ray r w2 : ℝ) * support C (qPlane (mApply (specMatToQMat M) (nLit w2))) := by
    fin_cases r <;> simp [Fin.sum_univ_four, w2, ray, rayA, rayB]
  have hlt_exp : (Dray r : ℝ) <
      (ray r 0 : ℝ) * (((ce0.c1 : ℝ) / (ce0.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce0.l1)) (z ce0.l1) +
                       ((ce0.c2 : ℝ) / (ce0.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce0.l2)) (z ce0.l2)) +
      (ray r 1 : ℝ) * (((ce1.c1 : ℝ) / (ce1.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce1.l1)) (z ce1.l1) +
                       ((ce1.c2 : ℝ) / (ce1.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce1.l2)) (z ce1.l2)) +
      (ray r w2 : ℝ) * (((ce2.c1 : ℝ) / (ce2.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce2.l1)) (z ce2.l1) +
                        ((ce2.c2 : ℝ) / (ce2.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce2.l2)) (z ce2.l2)) := by
    rw [hsum_eq] at hesc
    have h0' := mul_le_mul_of_nonneg_left hs0 hra_nn0
    have h1' := mul_le_mul_of_nonneg_left hs1 hra_nn1
    have h2' := mul_le_mul_of_nonneg_left hs2 hra_nn2
    linarith
  set rayD := (rayCoeffs r.1).1
  set a0 := (rayCoeffs r.1).2.1
  set a1 := (rayCoeffs r.1).2.2.1
  set a2 := (rayCoeffs r.1).2.2.2
  set t0a := rayD * ce0.cd * (normTable.get ce0.l1).1
  set t0b := rayD * ce0.cd * (normTable.get ce0.l2).1
  set t1a := rayD * ce1.cd * (normTable.get ce1.l1).1
  set t1b := rayD * ce1.cd * (normTable.get ce1.l2).1
  set t2a := rayD * ce2.cd * (normTable.get ce2.l1).1
  set t2b := rayD * ce2.cd * (normTable.get ce2.l2).1
  set dLcm := Nat.lcm (Nat.lcm (Nat.lcm t0a t0b) (Nat.lcm t1a t1b)) (Nat.lcm t2a t2b)
  have ht0a_pos : 0 < t0a := Nat.mul_pos (Nat.mul_pos hrc_pos hcd0) (normTable_pos ce0.l1 hl01)
  have ht0b_pos : 0 < t0b := Nat.mul_pos (Nat.mul_pos hrc_pos hcd0) (normTable_pos ce0.l2 hl02)
  have ht1a_pos : 0 < t1a := Nat.mul_pos (Nat.mul_pos hrc_pos hcd1) (normTable_pos ce1.l1 hl11)
  have ht1b_pos : 0 < t1b := Nat.mul_pos (Nat.mul_pos hrc_pos hcd1) (normTable_pos ce1.l2 hl12)
  have ht2a_pos : 0 < t2a := Nat.mul_pos (Nat.mul_pos hrc_pos hcd2) (normTable_pos ce2.l1 hl21)
  have ht2b_pos : 0 < t2b := Nat.mul_pos (Nat.mul_pos hrc_pos hcd2) (normTable_pos ce2.l2 hl22)
  have hdLcm_pos : 0 < dLcm := by
    apply Nat.lcm_pos
    · apply Nat.lcm_pos <;> exact Nat.lcm_pos (by assumption) (by assumption)
    · exact Nat.lcm_pos ht2a_pos ht2b_pos
  have hdvd0a : t0a ∣ dLcm := dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_left _ _)
  have hdvd0b : t0b ∣ dLcm := dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_left _ _)
  have hdvd1a : t1a ∣ dLcm := dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_left _ _)
  have hdvd1b : t1b ∣ dLcm := dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_left _ _)
  have hdvd2a : t2a ∣ dLcm := dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  have hdvd2b : t2b ∣ dLcm := dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
  set acc0 := addForce ce0.l1 (a0 * ce0.c1 * Int.ofNat (dLcm / t0a) * (normTable.get ce0.l1).2.1)
                              (a0 * ce0.c1 * Int.ofNat (dLcm / t0a) * (normTable.get ce0.l1).2.2) .nil
  set acc1 := addForce ce0.l2 (a0 * ce0.c2 * Int.ofNat (dLcm / t0b) * (normTable.get ce0.l2).2.1)
                              (a0 * ce0.c2 * Int.ofNat (dLcm / t0b) * (normTable.get ce0.l2).2.2) acc0
  set acc2 := addForce ce1.l1 (a1 * ce1.c1 * Int.ofNat (dLcm / t1a) * (normTable.get ce1.l1).2.1)
                              (a1 * ce1.c1 * Int.ofNat (dLcm / t1a) * (normTable.get ce1.l1).2.2) acc1
  set acc3 := addForce ce1.l2 (a1 * ce1.c2 * Int.ofNat (dLcm / t1b) * (normTable.get ce1.l2).2.1)
                              (a1 * ce1.c2 * Int.ofNat (dLcm / t1b) * (normTable.get ce1.l2).2.2) acc2
  set acc4 := addForce ce2.l1 (a2 * ce2.c1 * Int.ofNat (dLcm / t2a) * (normTable.get ce2.l1).2.1)
                              (a2 * ce2.c1 * Int.ofNat (dLcm / t2a) * (normTable.get ce2.l1).2.2) acc3
  set acc5 := addForce ce2.l2 (a2 * ce2.c2 * Int.ofNat (dLcm / t2b) * (normTable.get ce2.l2).2.1)
                              (a2 * ce2.c2 * Int.ofNat (dLcm / t2b) * (normTable.get ce2.l2).2.2) acc4
  have hs_acc0 : acc0.StrictFrom 0 := addForce_strictFrom .nil 0 _ _ _ trivial (Nat.zero_le _) hl01
  have hs_acc1 : acc1.StrictFrom 0 := addForce_strictFrom acc0 0 _ _ _ hs_acc0 (Nat.zero_le _) hl02
  have hs_acc2 : acc2.StrictFrom 0 := addForce_strictFrom acc1 0 _ _ _ hs_acc1 (Nat.zero_le _) hl11
  have hs_acc3 : acc3.StrictFrom 0 := addForce_strictFrom acc2 0 _ _ _ hs_acc2 (Nat.zero_le _) hl12
  have hs_acc4 : acc4.StrictFrom 0 := addForce_strictFrom acc3 0 _ _ _ hs_acc3 (Nat.zero_le _) hl21
  have hterm : ∀ (av cv : ℤ) (cdv : ℕ) (l : ℕ) (hl : l < NLAB) (tv : ℕ)
      (htv : tv = rayD * cdv * (normTable.get l).1) (hcdv : 0 < cdv) (hdvd : tv ∣ dLcm),
      inner ℝ (iPlane (av * cv * Int.ofNat (dLcm / tv) * (normTable.get l).2.1,
                       av * cv * Int.ofNat (dLcm / tv) * (normTable.get l).2.2)) (z l) =
      (dLcm : ℝ) * (((av : ℝ) / (rayD : ℝ)) * (((cv : ℝ) / (cdv : ℝ)) *
        inner ℝ (qPlane (T_star.normalOf l)) (z l))) := by
    intro av cv cdv l hl tv htv hcdv hdvd
    rw [T_star_normalOf l hl, iPlane_smul, real_inner_smul_left,
      iPlane_eq_smul_qPlane (normTable_pos l hl), real_inner_smul_left]
    have hmul : (dLcm / tv : ℕ) * tv = dLcm := Nat.div_mul_cancel hdvd
    have hmulR : ((dLcm / tv : ℕ) : ℝ) * (tv : ℝ) = (dLcm : ℝ) := by exact_mod_cast hmul
    have htvR : (tv : ℝ) = (rayD : ℝ) * (cdv : ℝ) * ((normTable.get l).1 : ℝ) := by
      rw [htv]; push_cast; rfl
    have hrne : (rayD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrc_pos)
    have hcne : (cdv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcdv)
    have hdne : ((normTable.get l).1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (normTable_pos l hl))
    push_cast
    rw [← hmulR, htvR]
    field_simp [hrne, hcne, hdne]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    ring
  have hdot_acc5 : plistDot acc5 z =
      (dLcm : ℝ) * (
        (ray r 0 : ℝ) * (((ce0.c1 : ℝ) / (ce0.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce0.l1)) (z ce0.l1) +
                         ((ce0.c2 : ℝ) / (ce0.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce0.l2)) (z ce0.l2)) +
        (ray r 1 : ℝ) * (((ce1.c1 : ℝ) / (ce1.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce1.l1)) (z ce1.l1) +
                         ((ce1.c2 : ℝ) / (ce1.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce1.l2)) (z ce1.l2)) +
        (ray r w2 : ℝ) * (((ce2.c1 : ℝ) / (ce2.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce2.l1)) (z ce2.l1) +
                          ((ce2.c2 : ℝ) / (ce2.cd : ℝ)) * inner ℝ (qPlane (T_star.normalOf ce2.l2)) (z ce2.l2))) := by
    rw [plistDot_addForce hs_acc4 hl22, plistDot_addForce hs_acc3 hl21,
        plistDot_addForce hs_acc2 hl12, plistDot_addForce hs_acc1 hl11,
        plistDot_addForce hs_acc0 hl02, plistDot_addForce (fs := .nil) trivial hl01]
    have hnil : plistDot .nil z = 0 := by simp [plistDot, getAt]
    rw [hnil, zero_add,
        hterm a0 ce0.c1 ce0.cd ce0.l1 hl01 t0a rfl hcd0 hdvd0a,
        hterm a0 ce0.c2 ce0.cd ce0.l2 hl02 t0b rfl hcd0 hdvd0b,
        hterm a1 ce1.c1 ce1.cd ce1.l1 hl11 t1a rfl hcd1 hdvd1a,
        hterm a1 ce1.c2 ce1.cd ce1.l2 hl12 t1b rfl hcd1 hdvd1b,
        hterm a2 ce2.c1 ce2.cd ce2.l1 hl21 t2a rfl hcd2 hdvd2a,
        hterm a2 ce2.c2 ce2.cd ce2.l2 hl22 t2b rfl hcd2 hdvd2b]
    have ha0R : (a0 : ℝ) / (rayD : ℝ) = (ray r 0 : ℝ) := by exact_mod_cast ha0_eq
    have ha1R : (a1 : ℝ) / (rayD : ℝ) = (ray r 1 : ℝ) := by exact_mod_cast ha1_eq
    have ha2R : (a2 : ℝ) / (rayD : ℝ) = (ray r w2 : ℝ) := by exact_mod_cast ha2_eq
    rw [ha0R, ha1R, ha2R]
    ring
  have hrat_eq : (row.rd : ℝ) * plistDot acc5 z = (dLcm : ℝ) * plistDot row.packed z := by
    unfold plistDot
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hlt : l < NLAB := Finset.mem_range.mp hl
    have hp := allNatBelow_spec NLAB _ heq l hlt
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hpx : ((getAt l acc5).1 : ℝ) * (row.rd : ℝ) = ((getAt l row.packed).1 : ℝ) * (dLcm : ℝ) := by
      exact_mod_cast hp.1
    have hpy : ((getAt l acc5).2 : ℝ) * (row.rd : ℝ) = ((getAt l row.packed).2 : ℝ) * (dLcm : ℝ) := by
      exact_mod_cast hp.2
    rw [inner_plane, inner_plane]
    simp only [iPlane]
    linear_combination (z l).re * hpx + (z l).im * hpy
  have hraw_eq : rawPackedDot row.packed z = plistDot row.packed z := by
    rw [rawPackedDot_eq_plistDot row.packed 0 z (erowTable_packed_strict heidx),
      Nat.Ico_zero_eq_range]
    rfl
  rw [hraw_eq]
  have hdrayR : (Dray r : ℝ) = (row.irhs : ℝ) / (row.rd : ℝ) := by
    have hrhsR : (row.irhs : ℝ) * ((rayRhs r.1).1 : ℝ) = ((rayRhs r.1).2 : ℝ) * (row.rd : ℝ) := by
      exact_mod_cast hrhs
    have hrrR : ((rayRhs r.1).2 : ℝ) / ((rayRhs r.1).1 : ℝ) = (Dray r : ℝ) := by exact_mod_cast hrr_eq
    rw [← hrrR]
    have h1 : ((rayRhs r.1).1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrr_pos)
    have h2 : (row.rd : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrd)
    field_simp [h1, h2]
    linarith
  have hdLcmR : (0 : ℝ) < (dLcm : ℝ) := Nat.cast_pos.mpr hdLcm_pos
  have hrdR : (0 : ℝ) < (row.rd : ℝ) := Nat.cast_pos.mpr hrd
  have h1 : (dLcm : ℝ) * (Dray r : ℝ) < plistDot acc5 z := by
    rw [hdot_acc5]
    exact mul_lt_mul_of_pos_left hlt_exp hdLcmR
  have h2 : (dLcm : ℝ) * (row.irhs : ℝ) < (dLcm : ℝ) * plistDot row.packed z := by
    have h1' := mul_lt_mul_of_pos_left h1 hrdR
    rw [hrat_eq, hdrayR] at h1'
    have h3 : (row.rd : ℝ) * ((dLcm : ℝ) * ((row.irhs : ℝ) / (row.rd : ℝ))) = (dLcm : ℝ) * (row.irhs : ℝ) := by
      field_simp [hrdR.ne']
    linarith
  exact lt_of_mul_lt_mul_left h2 hdLcmR.le


def psumInt (fs : PList) (o t : ℕ) : ℤ × ℤ :=
  (∑ i ∈ range t, (getAt (o + i) fs).1, ∑ i ∈ range t, (getAt (o + i) fs).2)

lemma psumInt_zero (fs : PList) (o : ℕ) : psumInt fs o 0 = (0, 0) := by
  simp [psumInt]

lemma psumInt_succ (fs : PList) (o t : ℕ) :
    psumInt fs o (t + 1) =
      ((psumInt fs o t).1 + (getAt (o + t) fs).1, (psumInt fs o t).2 + (getAt (o + t) fs).2) := by
  simp [psumInt, sum_range_succ]

lemma psumInt_const_of_zero {fs : PList} {o a b : ℕ} (hab : a ≤ b)
    (hz : ∀ j, a ≤ j → j < b → getAt (o + j) fs = (0, 0)) :
    psumInt fs o b = psumInt fs o a := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; rfl
  | succ k ih =>
      by_cases hk : a = k + 1
      · subst hk; rfl
      · have hak : a ≤ k := by omega
        rw [psumInt_succ, hz k hak (Nat.lt_succ_self k), ih hak (fun j hj1 hj2 => hz j hj1 (by omega))]
        simp

def _root_.MoserWorm.Cert.PList.IsStep (g : ℕ → ℤ × ℤ) (N : ℕ) : PList → Prop
  | .nil => False
  | .cons idx x y .nil =>
      idx ≤ N ∧ (x, y) = g idx ∧ (∀ t, idx ≤ t → t ≤ N → g t = (x, y))
  | .cons idx x y (.cons idx' x' y' rest) =>
      idx < idx' ∧ idx' ≤ N ∧ (x, y) = g idx ∧
      (∀ t, idx ≤ t → t < idx' → g t = (x, y)) ∧
      MoserWorm.Cert.PList.IsStep g N (.cons idx' x' y' rest)

def _root_.MoserWorm.Cert.PList.headIdx : PList → ℕ
  | .nil => 0
  | .cons idx _ _ _ => idx

lemma lastVal_eq_of_isStep {g : ℕ → ℤ × ℤ} {N : ℕ} :
    ∀ {ps : PList} (dx dy : ℤ), ps.IsStep g N → lastVal dx dy ps = g N := by
  intro ps
  induction ps with
  | nil => intro _ _ h; exact False.elim h
  | cons idx x y rest ih =>
      intro dx dy h
      cases rest with
      | nil =>
          simp only [lastVal]
          exact (h.2.2 N h.1 le_rfl).symm
      | cons idx' x' y' rest' =>
          simp only [lastVal]
          exact ih x y h.2.2.2.2

lemma collectAsc_isStep {fs : PList} {o hi : ℕ} (hohi : o ≤ hi) :
    ∀ (cur : PList) (curMin : ℕ) (idx0 : ℕ) (px0 py0 : ℤ),
      cur.StrictFrom curMin →
      idx0 ≤ hi - o →
      (idx0 = 0 ∨ o + idx0 ≤ curMin) →
      (∀ j, idx0 ≤ j → o + j < curMin → j < hi - o → getAt (o + j) fs = (0, 0)) →
      (∀ l, curMin ≤ l → l < hi → getAt l cur = getAt l fs) →
      (px0, py0) = psumInt fs o idx0 →
      (PList.cons idx0 px0 py0 (collectAsc o hi px0 py0 cur)).IsStep (psumInt fs o) (hi - o) := by
  intro cur
  induction cur with
  | nil =>
      intro curMin idx0 px0 py0 _ hidx0 _ hzero hagree hval
      simp only [collectAsc, PList.IsStep]
      refine ⟨hidx0, hval, fun t ht1 ht2 => ?_⟩
      rw [hval]
      refine psumInt_const_of_zero ht1 (fun j hj1 hj2 => ?_)
      by_cases hlt : o + j < curMin
      · exact hzero j hj1 hlt (by omega)
      · rw [← hagree (o + j) (by omega) (by omega)]; rfl
  | cons i x y rest ih =>
      intro curMin idx0 px0 py0 hs hidx0 hcm hzero hagree hval
      unfold collectAsc
      by_cases hlo : i < o
      · simp only [hlo, ↓reduceIte]
        have hidx0_eq : idx0 = 0 := by
          rcases hcm with h0 | hle
          · exact h0
          · have := hs.1; omega
        have hagree' : ∀ l, i + 1 ≤ l → l < hi → getAt l rest = getAt l fs := by
          intro l hl1 hl2
          have h1 := hagree l (le_trans hs.1 (by omega)) hl2
          have hne : (i == l) = false := beq_false_of_ne (by omega)
          have hnl : ¬(l < i) := by omega
          simpa [getAt, hne, hnl] using h1
        have hzero' : ∀ j, idx0 ≤ j → o + j < i + 1 → j < hi - o → getAt (o + j) fs = (0, 0) := by
          intro j _ hj _; omega
        exact ih (i + 1) idx0 px0 py0 hs.2.2 hidx0 (Or.inl hidx0_eq) hzero' hagree' hval
      · by_cases hlt : i < hi
        · simp only [hlo, hlt, ↓reduceIte]
          set idx1 := i - o + 1
          have hidx01 : idx0 < idx1 := by
            rcases hcm with h0 | hle
            · omega
            · have := hs.1; omega
          have hidx1le : idx1 ≤ hi - o := by omega
          have hzero_before : ∀ j, idx0 ≤ j → j < i - o → getAt (o + j) fs = (0, 0) := by
            intro j hj1 hj2
            by_cases hjc : o + j < curMin
            · exact hzero j hj1 hjc (by omega)
            · have h1 := hagree (o + j) (by omega) (by omega)
              have hne : (i == o + j) = false := beq_false_of_ne (by omega)
              have hjl : o + j < i := by omega
              rw [← h1]; simp [getAt, hne, hjl]
          have hconst : ∀ t, idx0 ≤ t → t < idx1 → psumInt fs o t = (px0, py0) := by
            intro t ht1 ht2
            rw [hval]
            exact psumInt_const_of_zero ht1 (fun j hj1 hj2 => hzero_before j hj1 (by omega))
          have hget_i : getAt (o + (i - o)) fs = (x, y) := by
            have h1 := hagree i hs.1 hlt
            rw [show o + (i - o) = i by omega, ← h1]
            simp [getAt]
          have hval1 : (px0 + x, py0 + y) = psumInt fs o idx1 := by
            have hprev : psumInt fs o (i - o) = (px0, py0) := hconst (i - o) (by omega) (by omega)
            change (px0 + x, py0 + y) = psumInt fs o ((i - o) + 1)
            rw [psumInt_succ, hprev, hget_i]
          have hagree' : ∀ l, i + 1 ≤ l → l < hi → getAt l rest = getAt l fs := by
            intro l hl1 hl2
            have h1 := hagree l (le_trans hs.1 (by omega)) hl2
            have hne : (i == l) = false := beq_false_of_ne (by omega)
            have hnl : ¬(l < i) := by omega
            simpa [getAt, hne, hnl] using h1
          have hzero' : ∀ j, idx1 ≤ j → o + j < i + 1 → j < hi - o → getAt (o + j) fs = (0, 0) := by
            intro j hj1 hj2 _; omega
          have hrec := ih (i + 1) idx1 (px0 + x) (py0 + y) hs.2.2 hidx1le (Or.inr (by omega)) hzero' hagree' hval1
          exact ⟨hidx01, hidx1le, hval, hconst, hrec⟩
        · simp only [hlo, hlt, ↓reduceIte, PList.IsStep]
          refine ⟨hidx0, hval, fun t ht1 ht2 => ?_⟩
          rw [hval]
          refine psumInt_const_of_zero ht1 (fun j hj1 hj2 => ?_)
          by_cases hjc : o + j < curMin
          · exact hzero j hj1 hjc (by omega)
          · have h1 := hagree (o + j) (by omega) (by omega)
            have hne : (i == o + j) = false := beq_false_of_ne (by omega)
            have hjl : o + j < i := by omega
            rw [← h1]; simp [getAt, hne, hjl]

lemma collectAsc_root_isStep {fs : PList} {o hi : ℕ} (hs : fs.StrictFrom 0) (hohi : o ≤ hi) :
    (PList.cons 0 0 0 (collectAsc o hi 0 0 fs)).IsStep (psumInt fs o) (hi - o) :=
  collectAsc_isStep hohi fs 0 0 0 0 hs (Nat.zero_le _) (Or.inl rfl)
    (fun _ _ h _ => absurd h (by omega)) (fun _ _ _ => rfl) (psumInt_zero fs o).symm

def _root_.MoserWorm.Cert.PList.MemVal (x y : ℤ) : PList → Prop
  | .nil => False
  | .cons _ a b rest => (a = x ∧ b = y) ∨ rest.MemVal x y

def _root_.MoserWorm.Cert.PList.OrdPair (x1 y1 x2 y2 : ℤ) : PList → Prop
  | .nil => False
  | .cons _ a b rest => ((a = x1 ∧ b = y1) ∧ rest.MemVal x2 y2) ∨ rest.OrdPair x1 y1 x2 y2

lemma activeRange_mem_of_isStep {g : ℕ → ℤ × ℤ} {N loB hiB : ℕ} :
    ∀ {ps : PList} {t : ℕ},
      ps.IsStep g N → ps.headIdx ≤ t → loB ≤ t → t ≤ hiB → t ≤ N →
      (activeRange loB hiB ps).MemVal (g t).1 (g t).2 := by
  intro ps
  induction ps with
  | nil => intro _ h; exact False.elim h
  | cons idx x y rest ih =>
      intro t hs hhead hlo hhi htN
      dsimp [PList.headIdx] at hhead
      cases rest with
      | nil =>
          simp only [activeRange]
          have hidx_hi : idx ≤ hiB := le_trans hhead hhi
          simp only [hidx_hi, ↓reduceIte, PList.MemVal]
          have hgt : g t = (x, y) := hs.2.2 t hhead htN
          left; rw [hgt]; exact ⟨rfl, rfl⟩
      | cons idx' x' y' rest' =>
          simp only [activeRange]
          by_cases hlt : t < idx'
          · have h1 : idx ≤ hiB := le_trans hhead hhi
            have h2 : loB < idx' := lt_of_le_of_lt hlo hlt
            simp only [h1, h2, Bool.and_self, decide_true, ↓reduceIte, PList.MemVal]
            have hgt : g t = (x, y) := hs.2.2.2.1 t hhead hlt
            left; rw [hgt]; exact ⟨rfl, rfl⟩
          · have htail := ih hs.2.2.2.2 (by dsimp [PList.headIdx]; omega) hlo hhi htN
            split_ifs
            · exact Or.inr htail
            · exact htail

lemma activeRange_pair_of_isStep {g : ℕ → ℤ × ℤ} {N loB hiB : ℕ} :
    ∀ {ps : PList} {a b : ℕ},
      ps.IsStep g N → ps.headIdx ≤ a → loB ≤ a → a ≤ b → b ≤ hiB → b ≤ N →
      g a = g b ∨ (activeRange loB hiB ps).OrdPair (g a).1 (g a).2 (g b).1 (g b).2 := by
  intro ps
  induction ps with
  | nil => intro _ _ h; exact False.elim h
  | cons idx x y rest ih =>
      intro a b hs hhead hlo hab hhi hbN
      dsimp [PList.headIdx] at hhead
      cases rest with
      | nil =>
          left
          rw [hs.2.2 a hhead (le_trans hab hbN), hs.2.2 b (le_trans hhead hab) hbN]
      | cons idx' x' y' rest' =>
          by_cases ha : a < idx'
          · by_cases hb : b < idx'
            · left
              rw [hs.2.2.2.1 a hhead ha, hs.2.2.2.1 b (le_trans hhead hab) hb]
            · right
              simp only [activeRange]
              have h1 : idx ≤ hiB := le_trans hhead (le_trans hab hhi)
              have h2 : loB < idx' := lt_of_le_of_lt hlo ha
              simp only [h1, h2, Bool.and_self, decide_true, ↓reduceIte, PList.OrdPair]
              left
              refine ⟨?_, activeRange_mem_of_isStep hs.2.2.2.2 (by dsimp [PList.headIdx]; omega) (le_trans hlo hab) hhi hbN⟩
              rw [hs.2.2.2.1 a hhead ha]; exact ⟨rfl, rfl⟩
          · rcases ih hs.2.2.2.2 (by dsimp [PList.headIdx]; omega) hlo hab hhi hbN with heq | hord
            · exact Or.inl heq
            · right
              simp only [activeRange]
              split_ifs
              · exact Or.inr hord
              · exact hord

lemma checkOrderedPairs_inner_sound {B2 xi yi : ℤ} :
    ∀ {ps : PList} {xj yj : ℤ},
      checkOrderedPairs.inner B2 xi yi ps = true → ps.MemVal xj yj →
      (xj - xi) * (xj - xi) + (yj - yi) * (yj - yi) ≤ B2 := by
  intro ps
  induction ps with
  | nil => intro _ _ _ h; exact False.elim h
  | cons _ a b rest ih =>
      intro xj yj h hm
      unfold checkOrderedPairs.inner at h
      simp only [Bool.and_eq_true, normOk, decide_eq_true_eq] at h
      rcases hm with ⟨rfl, rfl⟩ | hm'
      · exact h.1
      · exact ih h.2 hm'

lemma checkOrderedPairs_sound {B2 : ℤ} :
    ∀ {ps : PList} {xi yi xj yj : ℤ},
      checkOrderedPairs B2 ps = true → ps.OrdPair xi yi xj yj →
      (xj - xi) * (xj - xi) + (yj - yi) * (yj - yi) ≤ B2 := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ _ h; exact False.elim h
  | cons _ a b rest ih =>
      intro xi yi xj yj h ho
      unfold checkOrderedPairs at h
      simp only [Bool.and_eq_true] at h
      rcases ho with ⟨⟨rfl, rfl⟩, hm⟩ | ho'
      · exact checkOrderedPairs_inner_sound h.1 hm
      · exact ih h.2 ho'

lemma checkAllSub_sound {B2 tx ty : ℤ} :
    ∀ {ps : PList} {xj yj : ℤ},
      checkAllSub B2 tx ty ps = true → ps.MemVal xj yj →
      (tx - xj) * (tx - xj) + (ty - yj) * (ty - yj) ≤ B2 := by
  intro ps
  induction ps with
  | nil => intro _ _ _ h; exact False.elim h
  | cons _ a b rest ih =>
      intro xj yj h hm
      unfold checkAllSub at h
      simp only [Bool.and_eq_true, normOk, decide_eq_true_eq] at h
      rcases hm with ⟨rfl, rfl⟩ | hm'
      · exact h.1
      · exact ih h.2 hm'

lemma checkAllAdd_sound {B2 ax ay : ℤ} :
    ∀ {ps : PList} {xj yj : ℤ},
      checkAllAdd B2 ax ay ps = true → ps.MemVal xj yj →
      (ax + xj) * (ax + xj) + (ay + yj) * (ay + yj) ≤ B2 := by
  intro ps
  induction ps with
  | nil => intro _ _ _ h; exact False.elim h
  | cons _ a b rest ih =>
      intro xj yj h hm
      unfold checkAllAdd at h
      simp only [Bool.and_eq_true, normOk, decide_eq_true_eq] at h
      rcases hm with ⟨rfl, rfl⟩ | hm'
      · exact h.1
      · exact ih h.2 hm'

lemma norm_iPlane_le_of_sq {B : ℤ} (hB : 0 < B) {dx dy : ℤ}
    (hsq : dx * dx + dy * dy ≤ B * B) :
    ‖iPlane (dx, dy)‖ ≤ (B : ℝ) := by
  have hBR : (0 : ℝ) < (B : ℝ) := Int.cast_pos.mpr hB
  have hsqR : ((dx * dx + dy * dy : ℤ) : ℝ) ≤ ((B * B : ℤ) : ℝ) := by exact_mod_cast hsq
  have hnorm : ‖iPlane (dx, dy)‖ ^ 2 ≤ (B : ℝ) ^ 2 := by
    rw [iPlane_norm_sq]
    simpa [sq, Int.cast_mul] using hsqR
  nlinarith [norm_nonneg (iPlane (dx, dy))]

lemma sum_labelBlock_iPlane (fs : PList) (o a b : ℕ) (hab : a ≤ b) :
    (∑ l ∈ labelBlock o a b, iPlane (getAt l fs)) =
      iPlane ((psumInt fs o b).1 - (psumInt fs o a).1,
              (psumInt fs o b).2 - (psumInt fs o a).2) := by
  rw [labelBlock, Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
  apply Complex.ext
  · simp only [Complex.re_sum, iPlane, psumInt, Int.cast_sub]
    have h1 : (∑ x ∈ Ico a b, ((getAt (o + x) fs).1 : ℝ)) =
        (∑ x ∈ range b, ((getAt (o + x) fs).1 : ℝ)) -
        (∑ x ∈ range a, ((getAt (o + x) fs).1 : ℝ)) :=
      Finset.sum_Ico_eq_sub (fun x => ((getAt (o + x) fs).1 : ℝ)) hab
    rw [h1]; push_cast; rfl
  · simp only [Complex.im_sum, iPlane, psumInt, Int.cast_sub]
    have h1 : (∑ x ∈ Ico a b, ((getAt (o + x) fs).2 : ℝ)) =
        (∑ x ∈ range b, ((getAt (o + x) fs).2 : ℝ)) -
        (∑ x ∈ range a, ((getAt (o + x) fs).2 : ℝ)) :=
      Finset.sum_Ico_eq_sub (fun x => ((getAt (o + x) fs).2 : ℝ)) hab
    rw [h1]; push_cast; rfl


def AssignEscapes (C : Set Plane) (assign : List (ℕ × ℕ)) : Prop :=
  ∀ m r, (m, r) ∈ assign →
    m < NSPECS ∧ ∃ hr : r < 2,
      (Dray ⟨r, hr⟩ : ℝ) <
        ∑ i : Fin 4, (ray ⟨r, hr⟩ i : ℝ) *
          support C (qPlane (mApply (specMatToQMat (specMatTable.get m)) (nLit i)))

lemma lookupRow_sound {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    {z : ℕ → Plane} (hz : ContactData T_star C z) (hfloor : (z 0).re ≤ (z 1).re)
    {assign : List (ℕ × ℕ)} (hesc : AssignEscapes C assign)
    {k : ℕ} {row : IntRow} (hlook : lookupRow normTable erowTable assign k = some row) :
    0 < row.rd ∧ checkPListBounds row.packed = true ∧
    ((row.irhs = 0 ∧ (0 : ℝ) ≤ rawPackedDot row.packed z) ∨
     (row.irhs : ℝ) < rawPackedDot row.packed z) := by
  unfold lookupRow at hlook
  by_cases hlt : k < FLOOR
  · simp only [hlt, ↓reduceIte] at hlook
    set d := k / NLAB
    set p := k % NLAB
    by_cases hdp : d = p
    · have hb : (d == p) = true := beq_iff_eq.mpr hdp
      simp [hb] at hlook
    · have hb : (d == p) = false := beq_false_of_ne hdp
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlook
      subst hlook
      have hd : d < NLAB := by dsimp [d, FLOOR, NLAB] at *; omega
      have hp : p < NLAB := by dsimp [p, NLAB] at *; omega
      have hpos : 0 < (normTable.get d).1 := normTable_pos d hd
      refine ⟨hpos, ?_, Or.inl ⟨rfl, ?_⟩⟩
      · simp [checkPListBounds, hd, hp]
      · simp only [rawPackedDot, add_zero]
        have hneg : iPlane (-(normTable.get d).2.1, -(normTable.get d).2.2) =
            -iPlane ((normTable.get d).2.1, (normTable.get d).2.2) := by
          apply Complex.ext <;> simp [iPlane]
        rw [hneg, inner_neg_left, iPlane_eq_smul_qPlane hpos, ← T_star_normalOf d hd,
            real_inner_smul_left, real_inner_smul_left]
        have hs1 := hz.supp d (by simpa [T_star, LabelTables.nLab, NLAB, KR, KL] using hd)
        have hs2 := le_support hC (hz.mem p (by simpa [T_star, LabelTables.nLab, NLAB, KR, KL] using hp))
          (qPlane (T_star.normalOf d))
        have hposR : (0 : ℝ) < ((normTable.get d).1 : ℝ) := Nat.cast_pos.mpr hpos
        nlinarith
  · by_cases heq : k = FLOOR
    · have hb : (k == FLOOR) = true := beq_iff_eq.mpr heq
      simp only [hlt, hb, ↓reduceIte, Option.some.injEq] at hlook
      subst hlook
      refine ⟨by decide, by decide, Or.inl ⟨rfl, ?_⟩⟩
      simp only [rawPackedDot, add_zero, inner_plane, iPlane]
      norm_num
      linarith
    · have hb : (k == FLOOR) = false := beq_false_of_ne heq
      simp only [hlt, hb, Bool.false_eq_true, ↓reduceIte] at hlook
      set eidx := k - FLOOR - 1
      set m := eidx / 2
      set r := eidx % 2
      by_cases hcont : assign.contains (m, r) = true
      · simp only [hcont, ↓reduceIte, Option.some.injEq] at hlook
        subst hlook
        have hmem : (m, r) ∈ assign := List.contains_iff_mem.mp hcont
        obtain ⟨hm, hr, hstrict⟩ := hesc m r hmem
        have heq_idx : 2 * m + r = eidx := by dsimp [m, r]; omega
        have hres := erow_strict hm ⟨r, hr⟩ hC hne hz hstrict
        rw [heq_idx] at hres
        exact ⟨hres.1, hres.2.1, Or.inr hres.2.2⟩
      · simp at hlook
        exact absurd (List.contains_iff_mem.mpr hlook.1) hcont

lemma resolveRows_sound {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    {z : ℕ → Plane} (hz : ContactData T_star C z) (hfloor : (z 0).re ≤ (z 1).re)
    {assign : List (ℕ × ℕ)} (hesc : AssignEscapes C assign) :
    ∀ {pairs : List (ℕ × ℕ)} {dLeaf : ℕ} {rows : List (ℕ × IntRow)},
      resolveRows normTable erowTable assign pairs = some (dLeaf, rows) →
      0 < dLeaf ∧
      ∀ wr ∈ rows, 0 < wr.1 ∧ 0 < wr.2.rd ∧ wr.2.rd ∣ dLeaf ∧
        checkPListBounds wr.2.packed = true ∧
        ((wr.2.irhs = 0 ∧ (0 : ℝ) ≤ rawPackedDot wr.2.packed z) ∨
         (wr.2.irhs : ℝ) < rawPackedDot wr.2.packed z) := by
  intro pairs
  induction pairs with
  | nil =>
      intro dLeaf rows h
      simp only [resolveRows, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.one_pos, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | cons kw rest ih =>
      rcases kw with ⟨k, w⟩
      intro dLeaf rows h
      unfold resolveRows at h
      by_cases hw : w = 0
      · simp [hw] at h
      · have hwb : (w == 0) = false := beq_false_of_ne hw
        simp only [hwb, Bool.false_eq_true, ↓reduceIte] at h
        cases hlk : lookupRow normTable erowTable assign k with
        | none => rw [hlk] at h; simp at h
        | some row =>
            rw [hlk] at h
            obtain ⟨hrd_pos, hpb, hval⟩ := lookupRow_sound hC hne hz hfloor hesc hlk
            have hrd0 : (row.rd == 0) = false := beq_false_of_ne (Nat.ne_of_gt hrd_pos)
            simp only [hrd0, Bool.false_eq_true, ↓reduceIte] at h
            cases hres : resolveRows normTable erowTable assign rest with
            | none => rw [hres] at h; simp at h
            | some dr =>
                rcases dr with ⟨dRest, rRest⟩
                rw [hres] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨hdRest_pos, hrest_ok⟩ := ih hres
                refine ⟨Nat.lcm_pos hrd_pos hdRest_pos, ?_⟩
                intro wr hwr
                rcases List.mem_cons.mp hwr with rfl | hwr'
                · exact ⟨Nat.pos_of_ne_zero hw, hrd_pos, Nat.dvd_lcm_left _ _, hpb, hval⟩
                · obtain ⟨h1, h2, h3, h4, h5⟩ := hrest_ok wr hwr'
                  exact ⟨h1, h2, dvd_trans h3 (Nat.dvd_lcm_right _ _), h4, h5⟩

lemma evalResolved_sound {z : ℕ → Plane} {dLeaf : ℕ} (hdLeaf : 0 < dLeaf) :
    ∀ (rows : List (ℕ × IntRow)) (acc : PList) (B : ℤ),
      acc.StrictFrom 0 →
      (B : ℝ) ≤ plistDot acc z →
      (0 < B → (B : ℝ) < plistDot acc z) →
      (∀ wr ∈ rows, 0 < wr.1 ∧ 0 < wr.2.rd ∧ wr.2.rd ∣ dLeaf ∧
        checkPListBounds wr.2.packed = true ∧
        ((wr.2.irhs = 0 ∧ (0 : ℝ) ≤ rawPackedDot wr.2.packed z) ∨
         (wr.2.irhs : ℝ) < rawPackedDot wr.2.packed z)) →
      let out := evalResolved dLeaf acc B rows
      out.1.StrictFrom 0 ∧
      (out.2 : ℝ) ≤ plistDot out.1 z ∧
      (0 < out.2 → (out.2 : ℝ) < plistDot out.1 z) := by
  intro rows
  induction rows with
  | nil =>
      intro acc B hs hle hlt _
      exact ⟨hs, hle, hlt⟩
  | cons wr rest ih =>
      rcases wr with ⟨w, row⟩
      intro acc B hs hle hlt hall
      obtain ⟨hw, hrd, hdvd, hpb, hval⟩ := hall (w, row) List.mem_cons_self
      have hall' : ∀ wr ∈ rest, _ := fun wr hm => hall wr (List.mem_cons_of_mem _ hm)
      set mult : ℤ := Int.ofNat (w * (dLeaf / row.rd))
      have hdiv_pos : 0 < dLeaf / row.rd := by
        obtain ⟨q, hq⟩ := hdvd
        have hqpos : 0 < q := by nlinarith
        rw [hq, Nat.mul_div_cancel_left _ hrd]
        exact hqpos
      have hmult_pos : (0 : ℝ) < (mult : ℝ) := by
        dsimp [mult]; exact_mod_cast Nat.mul_pos hw hdiv_pos
      have hs' : (applyPacked mult acc row.packed).StrictFrom 0 :=
        applyPacked_strictFrom mult row.packed acc hs hpb
      have hdot' : plistDot (applyPacked mult acc row.packed) z =
          plistDot acc z + (mult : ℝ) * rawPackedDot row.packed z :=
        plistDot_applyPacked mult row.packed acc z hs hpb
      have hB' : ((B + mult * row.irhs : ℤ) : ℝ) = (B : ℝ) + (mult : ℝ) * (row.irhs : ℝ) := by
        push_cast; rfl
      apply ih (applyPacked mult acc row.packed) (B + mult * row.irhs) hs' _ _ hall'
      · rw [hdot', hB']
        rcases hval with ⟨hr0, hrge⟩ | hrlt
        · rw [hr0]; simp only [Int.cast_zero, mul_zero, add_zero]
          nlinarith
        · nlinarith
      · intro hpos
        rw [hdot', hB']
        rcases hval with ⟨hr0, hrge⟩ | hrlt
        · rw [hr0] at hpos ⊢
          simp only [mul_zero, add_zero, Int.cast_zero] at hpos ⊢
          have := hlt hpos
          nlinarith
        · nlinarith

lemma checkSparseLeaf_sound {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (v : ℕ → Plane) (m : ℕ) (model : ContactModel T_star C v m)
    {assign : List (ℕ × ℕ)} (hesc : AssignEscapes C assign)
    {lo hi qlo qhi bits : ℕ}
    (hp : lo ≤ model.p ∧ model.p ≤ hi) (hhi : hi ≤ KR)
    (hq : qlo ≤ model.q ∧ model.q ≤ qhi) (hqhi : qhi ≤ KL)
    (hleaf : checkSparseLeaf normTable erowTable assign lo hi qlo qhi bits = true)
    (hlen : (∑ j ∈ range m, dist (v j) (v (j + 1))) ≤ 1) : False := by
  unfold checkSparseLeaf at hleaf
  cases hres : resolveRows normTable erowTable assign (decodeLeaf bits) with
  | none => rw [hres] at hleaf; simp at hleaf
  | some dr =>
      rcases dr with ⟨dLeaf, rows⟩
      rw [hres] at hleaf
      dsimp only at hleaf
      obtain ⟨hdLeaf, hrows⟩ := resolveRows_sound hC hne model.contacts model.floor_order hesc hres
      set out := evalResolved dLeaf .nil 0 rows
      set fs := out.1
      set B := out.2
      have heval := evalResolved_sound (z := fun l => v (model.rank l)) hdLeaf rows .nil 0
        trivial (by simp [plistDot, getAt]) (fun h => by omega) hrows
      obtain ⟨hfs_strict, _, hB_strict⟩ := heval
      by_cases hbad : (B <= 0 || !(checkBalanced fs)) = true
      · simp [out, fs, B, hbad] at hleaf
      · have hbadF : (B <= 0 || !(checkBalanced fs)) = false := Bool.eq_false_iff.mpr hbad
        simp only [out, fs, B, hbadF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hleaf
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, not_le] at hbadF
        obtain ⟨hB_pos, hbal⟩ := hbadF
        obtain ⟨⟨⟨hchk1, hchk2⟩, hchk3⟩, hchk4⟩ := hleaf
        have hdot_gt : (B : ℝ) < plistDot fs (fun l => v (model.rank l)) := hB_strict hB_pos
        have hsum_zero : (∑ l ∈ range NLAB, iPlane (getAt l fs)) = 0 :=
          checkBalanced_sum_zero hfs_strict hbal
        set leftP := PList.cons 0 0 0 (collectAsc (3 + KR) NLAB 0 0 fs)
        set rightP := PList.cons 0 0 0 (collectAsc 3 (3 + KR) 0 0 fs)
        have hleftStep : leftP.IsStep (psumInt fs (3 + KR)) KL := by
          have h := collectAsc_root_isStep hfs_strict (o := 3 + KR) (hi := NLAB) (by decide)
          rwa [show NLAB - (3 + KR) = KL by decide] at h
        have hrightStep : rightP.IsStep (psumInt fs 3) KR := by
          have h := collectAsc_root_isStep hfs_strict (o := 3) (hi := 3 + KR) (by decide)
          rwa [show 3 + KR - 3 = KR by decide] at h
        have hlastLeft : lastVal 0 0 leftP = psumInt fs (3 + KR) KL :=
          lastVal_eq_of_isStep 0 0 hleftStep
        have hqhi'_eq : (if qhi < KL then qhi else KL) = qhi := by split_ifs <;> omega
        rw [hqhi'_eq] at hchk2
        have hfam : ∀ S, PrefixFamily T_star model.p model.q S →
            ‖∑ l ∈ S, iPlane (getAt l fs)‖ ≤ (B : ℝ) := by
          intro S hS
          rcases hS with ⟨a, b, hqa, hab, hbK, rfl⟩ | ⟨j, hjq, rfl⟩ |
            ⟨j, hpj, hjK, rfl⟩ | ⟨a, b, hab, hbp, rfl⟩
          ·
            change ‖∑ l ∈ labelBlock (3 + KR) a b, iPlane (getAt l fs)‖ ≤ (B : ℝ)
            rw [sum_labelBlock_iPlane fs (3 + KR) a b hab]
            have hpair := activeRange_pair_of_isStep hleftStep (Nat.zero_le a)
              (le_trans hq.1 hqa) hab hbK hbK
            rcases hpair with heq | hord
            · rw [heq]; simp only [sub_self, iPlane_zero, norm_zero]
              exact_mod_cast hB_pos.le
            · exact norm_iPlane_le_of_sq hB_pos (checkOrderedPairs_sound hchk1 hord)
          ·
            change ‖∑ l ∈ insert 0 (labelBlock (3 + KR) j KL), iPlane (getAt l fs)‖ ≤ (B : ℝ)
            have h0not : 0 ∉ labelBlock (3 + KR) j KL := by
              simp only [labelBlock, Finset.mem_image, Finset.mem_Ico]; rintro ⟨x, _, hx⟩; omega
            rw [Finset.sum_insert h0not, sum_labelBlock_iPlane fs (3 + KR) j KL (by dsimp [T_star] at *; omega)]
            have hmem := activeRange_mem_of_isStep hleftStep (Nat.zero_le j) (Nat.zero_le j)
              (le_trans hjq hq.2) (by dsimp [T_star] at *; omega)
            have hsq := checkAllSub_sound hchk2 hmem
            rw [hlastLeft] at hsq
            have hvec : iPlane (getAt 0 fs) +
                iPlane ((psumInt fs (3 + KR) KL).1 - (psumInt fs (3 + KR) j).1,
                        (psumInt fs (3 + KR) KL).2 - (psumInt fs (3 + KR) j).2) =
                iPlane ((psumInt fs (3 + KR) KL).1 + (getAt 0 fs).1 - (psumInt fs (3 + KR) j).1,
                        (psumInt fs (3 + KR) KL).2 + (getAt 0 fs).2 - (psumInt fs (3 + KR) j).2) := by
              apply Complex.ext <;> simp [iPlane] <;> ring
            rw [hvec]
            exact norm_iPlane_le_of_sq hB_pos hsq
          ·
            have h1not : 1 ∉ labelBlock 3 0 j := by
              simp only [labelBlock, Finset.mem_image, Finset.mem_Ico]; rintro ⟨x, _, hx⟩; omega
            rw [Finset.sum_insert h1not, sum_labelBlock_iPlane fs 3 0 j (Nat.zero_le j), psumInt_zero]
            have hmem := activeRange_mem_of_isStep hrightStep (Nat.zero_le j)
              (le_trans hp.1 hpj) hjK hjK
            have hsq := checkAllAdd_sound hchk3 hmem
            have hvec : iPlane (getAt 1 fs) +
                iPlane ((psumInt fs 3 j).1 - 0, (psumInt fs 3 j).2 - 0) =
                iPlane ((getAt 1 fs).1 + (psumInt fs 3 j).1, (getAt 1 fs).2 + (psumInt fs 3 j).2) := by
              apply Complex.ext <;> simp [iPlane]
            rw [hvec]
            exact norm_iPlane_le_of_sq hB_pos hsq
          ·
            rw [sum_labelBlock_iPlane fs 3 a b hab]
            have hpair := activeRange_pair_of_isStep hrightStep (Nat.zero_le a)
              (Nat.zero_le a) hab (le_trans hbp hp.2) (le_trans (le_trans hbp hp.2) hhi)
            rcases hpair with heq | hord
            · rw [heq]; simp only [sub_self, iPlane_zero, norm_zero]
              exact_mod_cast hB_pos.le
            · exact norm_iPlane_le_of_sq hB_pos (checkOrderedPairs_sound hchk4 hord)
        have hBR : (0 : ℝ) < (B : ℝ) := Int.cast_pos.mpr hB_pos
        let f : Fin T_star.nLab → Plane := fun l => ((B : ℝ)⁻¹) • iPlane (getAt l.1 fs)
        have hnLab_eq : T_star.nLab = NLAB := rfl
        have hbalF : ∑ l : Fin T_star.nLab, f l = 0 := by
          simp only [f, ← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun l => iPlane (getAt l fs))]
          rw [hnLab_eq, hsum_zero, smul_zero]
        have hprefF : ∀ j < m, ‖prefixForce f (fun l => model.rank l.1) j‖ ≤ 1 := by
          intro j hj
          have hpfx : prefixForce f (fun l => model.rank l.1) j =
              ((B : ℝ)⁻¹) • ∑ l ∈ (range T_star.nLab).filter (fun l => model.rank l ≤ j),
                iPlane (getAt l fs) := by
            simp only [prefixForce, f, ← Finset.smul_sum, Finset.sum_filter]
            rw [Fin.sum_univ_eq_sum_range (fun l => if model.rank l ≤ j then iPlane (getAt l fs) else 0)]
          rw [hpfx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hBR)]
          set S := (range T_star.nLab).filter (fun l => model.rank l ≤ j)
          have hnormS : ‖∑ l ∈ S, iPlane (getAt l fs)‖ ≤ (B : ℝ) := by
            have hpj := model.prefixes j hj
            change S = ∅ ∨ S = range T_star.nLab ∨ PrefixFamily T_star model.p model.q S ∨
              PrefixFamily T_star model.p model.q (range T_star.nLab \ S) at hpj
            rcases hpj with hE | hFull | hF | hComp
            · rw [hE, Finset.sum_empty, norm_zero]; exact hBR.le
            · rw [hFull, hnLab_eq, hsum_zero, norm_zero]; exact hBR.le
            · exact hfam S hF
            · have hsub := Finset.sum_sdiff_eq_sub (f := fun l => iPlane (getAt l fs))
                (Finset.filter_subset (fun l => model.rank l ≤ j) (range T_star.nLab))
              have hc := hfam _ hComp
              rw [hsub, hnLab_eq, hsum_zero, zero_sub, norm_neg] at hc
              exact hc
          calc (B : ℝ)⁻¹ * ‖∑ l ∈ S, iPlane (getAt l fs)‖
              ≤ (B : ℝ)⁻¹ * (B : ℝ) := mul_le_mul_of_nonneg_left hnormS (inv_nonneg.mpr hBR.le)
            _ = 1 := inv_mul_cancel₀ hBR.ne'
        have hbound := completed_prefix_length_bound f (fun l => model.rank l.1) v m
          (fun l => model.rank_le l.1 l.isLt) hbalF hprefF
        have hsum_f : (∑ l : Fin T_star.nLab, inner ℝ (f l) (v (model.rank l.1))) =
            (B : ℝ)⁻¹ * plistDot fs (fun l => v (model.rank l)) := by
          simp only [f, real_inner_smul_left, ← Finset.mul_sum,
            Fin.sum_univ_eq_sum_range (fun l => inner ℝ (iPlane (getAt l fs)) (v (model.rank l)))]
          rfl
        rw [hsum_f] at hbound
        have hleB : plistDot fs (fun l => v (model.rank l)) ≤ (B : ℝ) := by
          have h1 : (B : ℝ) * ((B : ℝ)⁻¹ * plistDot fs (fun l => v (model.rank l))) ≤ (B : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (le_trans hbound hlen) hBR.le
          rwa [← mul_assoc, mul_inv_cancel₀ hBR.ne', one_mul, mul_one] at h1
        linarith

lemma specMat_ortho {m : ℕ} (hm : m < NSPECS) :
    isOrtho (specMatToQMat (specMatTable.get m)) = true ∧
    isDetOne (specMatToQMat (specMatTable.get m)) = true := by
  have heidx : 2 * m < 2 * NSPECS := by omega
  have hok := erowTable_all_ok (2 * m) heidx
  unfold checkERowAt at hok
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hdiv] at hok
  unfold checkERowWitness at hok
  simp only [Bool.and_eq_true] at hok
  exact (checkOrthoMat_sound hok.1.1.1.1.1.2).2

private lemma rectsContains_mem {pv qv : ℕ} :
    ∀ (rects : List (ℕ × ℕ × ℕ × ℕ)),
      rectsBoundsOk rects = true →
      rectsContains pv qv rects = true →
      ∃ r ∈ rects, r.1 ≤ pv ∧ pv ≤ r.2.1 ∧ r.2.1 ≤ KR ∧ r.2.2.1 ≤ qv ∧ qv ≤ r.2.2.2 ∧ r.2.2.2 ≤ KL := by
  intro rects
  induction rects with
  | nil => intro _ h; simp [rectsContains] at h
  | cons r rest ih =>
      rcases r with ⟨a, b, c, d⟩
      intro hbnd hcont
      unfold rectsBoundsOk at hbnd
      unfold rectsContains at hcont
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbnd hcont
      rcases hcont with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ | hrest
      · exact ⟨(a, b, c, d), List.mem_cons_self .., ha, hb, hbnd.1.1.1.2, hc, hd, hbnd.1.2⟩
      · obtain ⟨r', hmem, hspec⟩ := ih hbnd.2 hrest
        exact ⟨r', List.mem_cons_of_mem _ hmem, hspec⟩

def GoalHolds (C : Set Plane) {v : ℕ → Plane} {m : ℕ} (model : ContactModel T_star C v m)
    (g : RefuteGoal) : Prop :=
  AssignEscapes C g.assign ∧
  (g.lo ≤ model.p ∧ model.p ≤ g.hi) ∧ g.hi ≤ KR ∧
  (g.qlo ≤ model.q ∧ model.q ≤ g.qhi) ∧ g.qhi ≤ KL

lemma runAgenda_sound {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (hmiss : ¬ ∃ g : Plane ≃ᵢ Plane, IsRigidMotion g ∧ g '' C ⊆ Kquad)
    (v : ℕ → Plane) (m : ℕ) (model : ContactModel T_star C v m)
    (hlen : (∑ j ∈ range m, dist (v j) (v (j + 1))) ≤ 1) :
    ∀ (steps : List AgendaStep) (ag : List RefuteGoal),
      (∃ g ∈ ag, GoalHolds C model g) →
      runAgenda normTable erowTable ag steps = some [] → False := by
  intro steps
  induction steps with
  | nil =>
      intro ag hex hrun
      simp only [runAgenda, Option.some.injEq] at hrun
      subst hrun
      rcases hex with ⟨g, hg, _⟩
      exact List.not_mem_nil hg
  | cons st rest ih =>
      intro ag hex hrun
      cases ag with
      | nil => simp [runAgenda] at hrun
      | cons g gs =>
          rcases hex with ⟨g0, hg0, hholds⟩
          cases st with
          | cf bits =>
              simp only [runAgenda] at hrun
              split at hrun
              · rename_i hleaf
                rcases List.mem_cons.mp hg0 with rfl | htail
                · exact checkSparseLeaf_sound hC hne v m model
                    hholds.1 hholds.2.1 hholds.2.2.1 hholds.2.2.2.1 hholds.2.2.2.2 hleaf hlen
                · exact ih gs ⟨g0, htail, hholds⟩ hrun
              · cases hrun
          | sp idx =>
              simp only [runAgenda] at hrun
              split at hrun
              · rename_i hidx
                have hidx' : idx < NSPECS := hidx
                rcases List.mem_cons.mp hg0 with rfl | htail
                · obtain ⟨r, hr⟩ := Kquad_escape_matrix hC hne hmiss _ (specMat_ortho hidx').1 (specMat_ortho hidx').2
                  fin_cases r
                  · refine ih _ ⟨⟨(idx, 0) :: g0.assign, g0.lo, g0.hi, g0.qlo, g0.qhi⟩,
                      List.mem_cons_self .., ?_, hholds.2⟩ hrun
                    intro mm rr hmem
                    rcases List.mem_cons.mp hmem with hpair | hrest
                    · injection hpair with h1 h2; subst h1; subst h2
                      exact ⟨hidx', by omega, hr⟩
                    · exact hholds.1 mm rr hrest
                  · refine ih _ ⟨⟨(idx, 1) :: g0.assign, g0.lo, g0.hi, g0.qlo, g0.qhi⟩,
                      List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, hholds.2⟩ hrun
                    intro mm rr hmem
                    rcases List.mem_cons.mp hmem with hpair | hrest
                    · injection hpair with h1 h2; subst h1; subst h2
                      exact ⟨hidx', by omega, hr⟩
                    · exact hholds.1 mm rr hrest
                · exact ih _ ⟨g0, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail), hholds⟩ hrun
              · cases hrun
          | gr rects =>
              simp only [runAgenda] at hrun
              split at hrun
              · rename_i hcov
                rcases List.mem_cons.mp hg0 with rfl | htail
                · unfold rectsCover at hcov
                  simp only [Bool.and_eq_true] at hcov
                  have hcont := allInRange_spec g0.qlo g0.qhi _
                    (allInRange_spec g0.lo g0.hi _ hcov.2 model.p hholds.2.1.1 hholds.2.1.2)
                    model.q hholds.2.2.2.1.1 hholds.2.2.2.1.2
                  obtain ⟨r, hr_mem, ha, hb, hbKR, hc, hd, hdKL⟩ :=
                    rectsContains_mem rects hcov.1 hcont
                  refine ih _ ⟨⟨g0.assign, r.1, r.2.1, r.2.2.1, r.2.2.2⟩,
                    List.mem_append_left gs (List.mem_map.mpr ⟨r, hr_mem, rfl⟩),
                    hholds.1, ⟨ha, hb⟩, hbKR, ⟨hc, hd⟩, hdKL⟩ hrun
                · exact ih _ ⟨g0, List.mem_append_right _ htail, hholds⟩ hrun
              · cases hrun


theorem Kquad_universalCover_wr : IsRigidUniversalCover Kquad := by
  intro γ hγ
  by_contra hmiss
  obtain ⟨W⟩ := normalized_witness_exists isCompact_Kquad convex_Kquad
    Kquad_containsUnitSegment hγ hmiss
  obtain ⟨model⟩ := contactModel_exists W T_star T_star_labelsOK
  have hC : IsCompact (convexHull ℝ W.vertices) := W.finite.isCompact_convexHull ℝ
  have hne : (convexHull ℝ W.vertices).Nonempty :=
    ⟨W.path.vertex 0, subset_convexHull ℝ _ (W.path.range_eq.subset (Set.mem_range_self 0))⟩
  exact runAgenda_sound hC hne W.uncovered
    (natExt W.path.vertex) W.path.edges model W.length_le
    fullAgenda [⟨[], 0, KR, 0, KL⟩]
    ⟨⟨[], 0, KR, 0, KL⟩, List.mem_cons_self ..,
      (fun _ _ hm => False.elim (List.not_mem_nil hm)),
      ⟨Nat.zero_le _, model.p_le⟩, le_rfl,
      ⟨Nat.zero_le _, model.q_le⟩, le_rfl⟩
    fullAgenda_ok

theorem Kquad_convexUniversalCover_wr : IsConvexRigidUniversalCover Kquad :=
  ⟨convex_Kquad, Kquad_universalCover_wr⟩

theorem Kquad_upper_bound_wr :
    IsConvexRigidUniversalCover Kquad ∧ volume Kquad = ENNReal.ofReal (areaExact : ℝ) :=
  ⟨Kquad_convexUniversalCover_wr, volume_Kquad⟩

theorem optimalArea_upper_bound_wr :
    optimalRigidArea ≤ ENNReal.ofReal (areaExact : ℝ) := by
  rw [show areaExact = areaK from rfl, ← volume_Kquad]
  exact optimalRigidArea_le Kquad_convexUniversalCover_wr

end MoserWorm.UpperBound

end
end SparseCertSound
