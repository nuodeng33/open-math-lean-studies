import QuadStep

/-! Exact reduction in the binary degree class 2 modulo five. -/
noncomputable section
namespace FourEnds
namespace Block2
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {v : ℕ → ℕ → V}

set_option maxHeartbeats 1600000

theorem r5_2 (h : Rows v) : v 5 2 =
      (11/144:ℚ) • v 0 2 +
      (-25/144:ℚ) • v 1 1 := by
  have hyp := left_eq h 0 1 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r9_3 (h : Rows v) : v 9 3 =
      (55/4992:ℚ) • v 0 2 +
      (-125/4992:ℚ) • v 1 1 +
      (41/104:ℚ) • v 4 3 := by
  have hyp := left_eq h 4 2 (by decide)
  norm_num [scale] at hyp
  rw [r5_2 h] at hyp
  linear_combination (norm := module) hyp

theorem r8_4 (h : Rows v) : v 8 4 =
      (31/104:ℚ) • v 3 4 +
      (5/104:ℚ) • v 4 3 := by
  have hyp := left_eq h 3 3 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r13_4 (h : Rows v) : v 13 4 =
      (3025/319488:ℚ) • v 0 2 +
      (-6875/319488:ℚ) • v 1 1 +
      (2201/6656:ℚ) • v 3 4 +
      (1305/3328:ℚ) • v 4 3 := by
  have hyp := left_eq h 8 3 (by decide)
  norm_num [scale] at hyp
  rw [r9_3 h, r8_4 h] at hyp
  linear_combination (norm := module) hyp

theorem r2_5 (h : Rows v) : v 2 5 =
      (25/2304:ℚ) • v 1 1 +
      (-11/2304:ℚ) • v 2 0 := by
  have hyp := right_eq h 1 0 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r7_5 (h : Rows v) : v 7 5 =
      (175/79872:ℚ) • v 1 1 +
      (-77/79872:ℚ) • v 2 0 +
      (-5/104:ℚ) • v 3 4 := by
  have hyp := left_eq h 2 4 (by decide)
  norm_num [scale] at hyp
  rw [r2_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r1_6 (h : Rows v) : v 1 6 =
      (5/768:ℚ) • v 0 2 +
      (-7/768:ℚ) • v 1 1 := by
  have hyp := right_eq h 0 1 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r6_6 (h : Rows v) : v 6 6 =
      (55/79872:ℚ) • v 0 2 +
      (-101/39936:ℚ) • v 1 1 +
      (55/79872:ℚ) • v 2 0 := by
  have hyp := left_eq h 1 5 (by decide)
  norm_num [scale] at hyp
  rw [r2_5 h, r1_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r11_6 (h : Rows v) : v 11 6 =
      (935/1703936:ℚ) • v 0 2 +
      (-4177/5111808:ℚ) • v 1 1 +
      (55/2555904:ℚ) • v 2 0 +
      (-175/6656:ℚ) • v 3 4 := by
  have hyp := left_eq h 6 5 (by decide)
  norm_num [scale] at hyp
  rw [r7_5 h, r6_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r0_7 (h : Rows v) : v 0 7 =
      (1/16:ℚ) • v 0 2 +
      (5/16:ℚ) • v 4 3 := by
  have hyp := pure_right h 2 (by decide)
  norm_num at hyp
  linear_combination (norm := module) hyp

theorem r5_7 (h : Rows v) : v 5 7 =
      (-77/79872:ℚ) • v 0 2 +
      (175/79872:ℚ) • v 1 1 +
      (5/1664:ℚ) • v 4 3 := by
  have hyp := left_eq h 0 6 (by decide)
  norm_num [scale] at hyp
  rw [r1_6 h, r0_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r4_8 (h : Rows v) : v 4 8 =
      (-5/1664:ℚ) • v 3 4 +
      (-31/1664:ℚ) • v 4 3 := by
  have hyp := right_eq h 3 3 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r9_8 (h : Rows v) : v 9 8 =
      (-385/1703936:ℚ) • v 0 2 +
      (875/1703936:ℚ) • v 1 1 +
      (-155/106496:ℚ) • v 3 4 +
      (-443/53248:ℚ) • v 4 3 := by
  have hyp := left_eq h 4 7 (by decide)
  norm_num [scale] at hyp
  rw [r5_7 h, r4_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r3_9 (h : Rows v) : v 3 9 =
      (-125/1277952:ℚ) • v 1 1 +
      (55/1277952:ℚ) • v 2 0 +
      (-41/1664:ℚ) • v 3 4 := by
  have hyp := right_eq h 2 4 (by decide)
  norm_num [scale] at hyp
  rw [r2_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r2_10 (h : Rows v) : v 2 10 =
      (-125/1277952:ℚ) • v 0 2 +
      (-125/638976:ℚ) • v 1 1 +
      (187/1277952:ℚ) • v 2 0 := by
  have hyp := right_eq h 1 5 (by decide)
  norm_num [scale] at hyp
  rw [r2_5 h, r1_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r7_10 (h : Rows v) : v 7 10 =
      (-1375/81788928:ℚ) • v 0 2 +
      (-2125/81788928:ℚ) • v 1 1 +
      (297/13631488:ℚ) • v 2 0 +
      (205/106496:ℚ) • v 3 4 := by
  have hyp := left_eq h 2 9 (by decide)
  norm_num [scale] at hyp
  rw [r3_9 h, r2_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r1_11 (h : Rows v) : v 1 11 =
      (-1985/1277952:ℚ) • v 0 2 +
      (427/1277952:ℚ) • v 1 1 +
      (-175/26624:ℚ) • v 4 3 := by
  have hyp := right_eq h 0 6 (by decide)
  norm_num [scale] at hyp
  rw [r1_6 h, r0_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r0_12 (h : Rows v) : v 0 12 =
      (1/256:ℚ) • v 0 2 +
      (-25/26624:ℚ) • v 3 4 +
      (365/26624:ℚ) • v 4 3 := by
  have hyp := pure_right h 7 (by decide)
  norm_num at hyp
  rw [r0_7 h, r4_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r5_12 (h : Rows v) : v 5 12 =
      (4697/81788928:ℚ) • v 0 2 +
      (-10675/81788928:ℚ) • v 1 1 +
      (225/1703936:ℚ) • v 3 4 +
      (545/851968:ℚ) • v 4 3 := by
  have hyp := left_eq h 0 11 (by decide)
  norm_num [scale] at hyp
  rw [r1_11 h, r0_12 h] at hyp
  linear_combination (norm := module) hyp

theorem test0 (h : Rows v) :
      (-319/159744:ℚ) • v 0 2 +
      (2251/159744:ℚ) • v 1 1 +
      (-473/79872:ℚ) • v 2 0 +
      (127/832:ℚ) • v 3 4 +
      (-101/416:ℚ) • v 4 3 = 0 := by
  have hyp := h.test 1 0 (by decide)
  norm_num at hyp
  rw [r13_4 h, r11_6 h, r9_8 h, r7_10 h, r5_12 h] at hyp
  linear_combination (norm := module) hyp

theorem r12_5 (h : Rows v) : v 12 5 =
      (10675/5111808:ℚ) • v 1 1 +
      (-4697/5111808:ℚ) • v 2 0 +
      (545/3328:ℚ) • v 3 4 +
      (225/6656:ℚ) • v 4 3 := by
  have hyp := left_eq h 7 4 (by decide)
  norm_num [scale] at hyp
  rw [r8_4 h, r7_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r10_7 (h : Rows v) : v 10 7 =
      (-297/851968:ℚ) • v 0 2 +
      (2125/5111808:ℚ) • v 1 1 +
      (1375/5111808:ℚ) • v 2 0 +
      (205/106496:ℚ) • v 4 3 := by
  have hyp := left_eq h 5 6 (by decide)
  norm_num [scale] at hyp
  rw [r6_6 h, r5_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r8_9 (h : Rows v) : v 8 9 =
      (-875/27262976:ℚ) • v 1 1 +
      (385/27262976:ℚ) • v 2 0 +
      (-443/53248:ℚ) • v 3 4 +
      (-155/106496:ℚ) • v 4 3 := by
  have hyp := left_eq h 3 8 (by decide)
  norm_num [scale] at hyp
  rw [r4_8 h, r3_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r6_11 (h : Rows v) : v 6 11 =
      (-55/40894464:ℚ) • v 0 2 +
      (4177/81788928:ℚ) • v 1 1 +
      (-935/27262976:ℚ) • v 2 0 +
      (-175/1703936:ℚ) • v 4 3 := by
  have hyp := left_eq h 1 10 (by decide)
  norm_num [scale] at hyp
  rw [r2_10 h, r1_11 h] at hyp
  linear_combination (norm := module) hyp

theorem r4_13 (h : Rows v) : v 4 13 =
      (6875/1308622848:ℚ) • v 1 1 +
      (-3025/1308622848:ℚ) • v 2 0 +
      (1305/851968:ℚ) • v 3 4 +
      (2201/1703936:ℚ) • v 4 3 := by
  have hyp := right_eq h 3 8 (by decide)
  norm_num [scale] at hyp
  rw [r4_8 h, r3_9 h] at hyp
  linear_combination (norm := module) hyp

theorem test1 (h : Rows v) :
      (473/79872:ℚ) • v 0 2 +
      (-12379/638976:ℚ) • v 1 1 +
      (2761/638976:ℚ) • v 2 0 +
      (-101/416:ℚ) • v 3 4 +
      (733/3328:ℚ) • v 4 3 = 0 := by
  have hyp := h.test 0 1 (by decide)
  norm_num at hyp
  rw [r12_5 h, r10_7 h, r8_9 h, r6_11 h, r4_13 h] at hyp
  linear_combination (norm := module) hyp

theorem r6_1 (h : Rows v) : v 6 1 =
      (7/48:ℚ) • v 1 1 +
      (-5/48:ℚ) • v 2 0 := by
  have hyp := left_eq h 1 0 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r10_2 (h : Rows v) : v 10 2 =
      (187/4992:ℚ) • v 0 2 +
      (-125/2496:ℚ) • v 1 1 +
      (-125/4992:ℚ) • v 2 0 := by
  have hyp := left_eq h 5 1 (by decide)
  norm_num [scale] at hyp
  rw [r6_1 h, r5_2 h] at hyp
  linear_combination (norm := module) hyp

theorem r14_3 (h : Rows v) : v 14 3 =
      (8305/159744:ℚ) • v 0 2 +
      (-26375/319488:ℚ) • v 1 1 +
      (-625/24576:ℚ) • v 2 0 +
      (3321/6656:ℚ) • v 4 3 := by
  have hyp := left_eq h 9 2 (by decide)
  norm_num [scale] at hyp
  rw [r10_2 h, r9_3 h] at hyp
  linear_combination (norm := module) hyp

theorem r18_4 (h : Rows v) : v 18 4 =
      (693275/2555904:ℚ) • v 0 2 +
      (-98125/212992:ℚ) • v 1 1 +
      (-21875/196608:ℚ) • v 2 0 +
      (81437/53248:ℚ) • v 3 4 +
      (212805/53248:ℚ) • v 4 3 := by
  have hyp := left_eq h 13 3 (by decide)
  norm_num [scale] at hyp
  rw [r14_3 h, r13_4 h] at hyp
  linear_combination (norm := module) hyp

theorem r16_6 (h : Rows v) : v 16 6 =
      (6545/3145728:ℚ) • v 0 2 +
      (43939/10223616:ℚ) • v 1 1 +
      (-129745/40894464:ℚ) • v 2 0 +
      (25575/53248:ℚ) • v 3 4 +
      (6375/53248:ℚ) • v 4 3 := by
  have hyp := left_eq h 11 5 (by decide)
  norm_num [scale] at hyp
  rw [r12_5 h, r11_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r14_8 (h : Rows v) : v 14 8 =
      (-65945/40894464:ℚ) • v 0 2 +
      (81125/30670848:ℚ) • v 1 1 +
      (6875/9437184:ℚ) • v 2 0 +
      (-11005/2555904:ℚ) • v 3 4 +
      (-16527/851968:ℚ) • v 4 3 := by
  have hyp := left_eq h 9 7 (by decide)
  norm_num [scale] at hyp
  rw [r10_7 h, r9_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r12_10 (h : Rows v) : v 12 10 =
      (-23375/654311424:ℚ) • v 0 2 +
      (-18875/163577856:ℚ) • v 1 1 +
      (1221/16777216:ℚ) • v 2 0 +
      (-9805/851968:ℚ) • v 3 4 +
      (-2325/851968:ℚ) • v 4 3 := by
  have hyp := left_eq h 7 9 (by decide)
  norm_num [scale] at hyp
  rw [r8_9 h, r7_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r10_12 (h : Rows v) : v 10 12 =
      (1221/16777216:ℚ) • v 0 2 +
      (-18875/163577856:ℚ) • v 1 1 +
      (-23375/654311424:ℚ) • v 2 0 +
      (2325/13631488:ℚ) • v 3 4 +
      (9805/13631488:ℚ) • v 4 3 := by
  have hyp := left_eq h 5 11 (by decide)
  norm_num [scale] at hyp
  rw [r6_11 h, r5_12 h] at hyp
  linear_combination (norm := module) hyp

theorem test2 (h : Rows v) :
      (141757/1277952:ℚ) • v 0 2 +
      (-917/3328:ℚ) • v 1 1 +
      (-23437/1277952:ℚ) • v 2 0 +
      (-23821/6656:ℚ) • v 3 4 +
      (7331/6656:ℚ) • v 4 3 = 0 := by
  have hyp := h.test 6 0 (by decide)
  norm_num at hyp
  rw [r18_4 h, r16_6 h, r14_8 h, r12_10 h, r10_12 h] at hyp
  linear_combination (norm := module) hyp

theorem r17_5 (h : Rows v) : v 17 5 =
      (287375/7667712:ℚ) • v 0 2 +
      (-9371825/122683392:ℚ) • v 1 1 +
      (-474397/122683392:ℚ) • v 2 0 +
      (106395/53248:ℚ) • v 3 4 +
      (90225/53248:ℚ) • v 4 3 := by
  have hyp := left_eq h 12 4 (by decide)
  norm_num [scale] at hyp
  rw [r13_4 h, r12_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r15_7 (h : Rows v) : v 15 7 =
      (7337/13631488:ℚ) • v 0 2 +
      (-23525/20447232:ℚ) • v 1 1 +
      (39875/40894464:ℚ) • v 2 0 +
      (-4375/53248:ℚ) • v 3 4 +
      (5535/851968:ℚ) • v 4 3 := by
  have hyp := left_eq h 10 6 (by decide)
  norm_num [scale] at hyp
  rw [r11_6 h, r10_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r13_9 (h : Rows v) : v 13 9 =
      (-21175/40894464:ℚ) • v 0 2 +
      (18375/16777216:ℚ) • v 1 1 +
      (23485/654311424:ℚ) • v 2 0 +
      (-20857/851968:ℚ) • v 3 4 +
      (-19395/851968:ℚ) • v 4 3 := by
  have hyp := left_eq h 8 8 (by decide)
  norm_num [scale] at hyp
  rw [r9_8 h, r8_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r11_11 (h : Rows v) : v 11 11 =
      (-17545/654311424:ℚ) • v 0 2 +
      (16147/327155712:ℚ) • v 1 1 +
      (-17545/654311424:ℚ) • v 2 0 +
      (7175/2555904:ℚ) • v 3 4 +
      (-7175/40894464:ℚ) • v 4 3 := by
  have hyp := left_eq h 6 10 (by decide)
  norm_num [scale] at hyp
  rw [r7_10 h, r6_11 h] at hyp
  linear_combination (norm := module) hyp

theorem r9_13 (h : Rows v) : v 9 13 =
      (23485/654311424:ℚ) • v 0 2 +
      (-268625/3489660928:ℚ) • v 1 1 +
      (-21175/10468982784:ℚ) • v 2 0 +
      (19395/13631488:ℚ) • v 3 4 +
      (20857/13631488:ℚ) • v 4 3 := by
  have hyp := left_eq h 4 12 (by decide)
  norm_num [scale] at hyp
  rw [r5_12 h, r4_13 h] at hyp
  linear_combination (norm := module) hyp

theorem test3 (h : Rows v) :
      (-18359/3833856:ℚ) • v 0 2 +
      (227261/15335424:ℚ) • v 1 1 +
      (-148379/15335424:ℚ) • v 2 0 +
      (12143/19968:ℚ) • v 3 4 +
      (-12647/79872:ℚ) • v 4 3 = 0 := by
  have hyp := h.test 5 1 (by decide)
  norm_num at hyp
  rw [r17_5 h, r15_7 h, r13_9 h, r11_11 h, r9_13 h] at hyp
  linear_combination (norm := module) hyp

theorem r3_14 (h : Rows v) : v 3 14 =
      (625/100663296:ℚ) • v 0 2 +
      (26375/1308622848:ℚ) • v 1 1 +
      (-8305/654311424:ℚ) • v 2 0 +
      (3321/1703936:ℚ) • v 3 4 := by
  have hyp := right_eq h 2 9 (by decide)
  norm_num [scale] at hyp
  rw [r3_9 h, r2_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r8_14 (h : Rows v) : v 8 14 =
      (6875/2415919104:ℚ) • v 0 2 +
      (81125/7851737088:ℚ) • v 1 1 +
      (-65945/10468982784:ℚ) • v 2 0 +
      (16527/13631488:ℚ) • v 3 4 +
      (11005/40894464:ℚ) • v 4 3 := by
  have hyp := left_eq h 3 13 (by decide)
  norm_num [scale] at hyp
  rw [r4_13 h, r3_14 h] at hyp
  linear_combination (norm := module) hyp

theorem test4 (h : Rows v) :
      (100441/15335424:ℚ) • v 0 2 +
      (-21617/1277952:ℚ) • v 1 1 +
      (-4741/15335424:ℚ) • v 2 0 +
      (-23077/79872:ℚ) • v 3 4 +
      (4223/79872:ℚ) • v 4 3 = 0 := by
  have hyp := h.test 4 2 (by decide)
  norm_num at hyp
  rw [r16_6 h, r14_8 h, r12_10 h, r10_12 h, r8_14 h] at hyp
  linear_combination (norm := module) hyp

theorem base0 (h : Rows v) : v 0 2 = 0 := by
  linear_combination (norm := module)
      (171898664/253935:ℚ) • (test0 h) +
      (69868927/84645:ℚ) • (test1 h) +
      (-534568/223155:ℚ) • (test2 h) +
      (-226168/7695:ℚ) • (test3 h) +
      (-1825792/4959:ℚ) • (test4 h)

theorem base1 (h : Rows v) : v 1 1 = 0 := by
  linear_combination (norm := module)
      (-18639224/115425:ℚ) • (test0 h) +
      (-776197/1539:ℚ) • (test1 h) +
      (104328488/1115775:ℚ) • (test2 h) +
      (-400072/1539:ℚ) • (test3 h) +
      (-33891328/24795:ℚ) • (test4 h)

theorem base2 (h : Rows v) : v 2 0 = 0 := by
  linear_combination (norm := module)
      (24721144/23085:ℚ) • (test0 h) +
      (15583757/7695:ℚ) • (test1 h) +
      (-51355048/223155:ℚ) • (test2 h) +
      (3800072/7695:ℚ) • (test3 h) +
      (13657088/4959:ℚ) • (test4 h)

theorem base3 (h : Rows v) : v 3 4 = 0 := by
  linear_combination (norm := module)
      (401368/23085:ℚ) • (test0 h) +
      (52927/1539:ℚ) • (test1 h) +
      (-821656/223155:ℚ) • (test2 h) +
      (15832/1539:ℚ) • (test3 h) +
      (218624/4959:ℚ) • (test4 h)

theorem base4 (h : Rows v) : v 4 3 = 0 := by
  linear_combination (norm := module)
      (-3953096/115425:ℚ) • (test0 h) +
      (-98245/1539:ℚ) • (test1 h) +
      (9757352/1115775:ℚ) • (test2 h) +
      (-31432/1539:ℚ) • (test3 h) +
      (-2870272/24795:ℚ) • (test4 h)

end Block2
end FourEnds
end
