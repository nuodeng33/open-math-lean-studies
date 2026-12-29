import QuadStep

/-! Exact reduction in the binary degree class 4 modulo five. -/
noncomputable section
namespace FourEnds
namespace Block4
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {v : ℕ → ℕ → V}

set_option maxHeartbeats 1600000

theorem r7_2 (h : Rows v) : v 7 2 =
      (27/128:ℚ) • v 2 2 +
      (-5/128:ℚ) • v 3 1 := by
  have hyp := left_eq h 2 1 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r6_3 (h : Rows v) : v 6 3 =
      (17/128:ℚ) • v 1 3 +
      (-15/128:ℚ) • v 2 2 := by
  have hyp := left_eq h 1 2 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r11_3 (h : Rows v) : v 11 3 =
      (969/11264:ℚ) • v 1 3 +
      (45/5632:ℚ) • v 2 2 +
      (-175/11264:ℚ) • v 3 1 := by
  have hyp := left_eq h 6 2 (by decide)
  norm_num [scale] at hyp
  rw [r7_2 h, r6_3 h] at hyp
  linear_combination (norm := module) hyp

theorem r5_4 (h : Rows v) : v 5 4 =
      (7/128:ℚ) • v 0 4 +
      (-25/128:ℚ) • v 1 3 := by
  have hyp := left_eq h 0 3 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r10_4 (h : Rows v) : v 10 4 =
      (329/11264:ℚ) • v 0 4 +
      (-375/5632:ℚ) • v 1 3 +
      (-375/11264:ℚ) • v 2 2 := by
  have hyp := left_eq h 5 3 (by decide)
  norm_num [scale] at hyp
  rw [r6_3 h, r5_4 h] at hyp
  linear_combination (norm := module) hyp

theorem r15_4 (h : Rows v) : v 15 4 =
      (9541/180224:ℚ) • v 0 4 +
      (225/16384:ℚ) • v 1 3 +
      (-8625/180224:ℚ) • v 2 2 +
      (-4375/180224:ℚ) • v 3 1 := by
  have hyp := left_eq h 10 3 (by decide)
  norm_num [scale] at hyp
  rw [r11_3 h, r10_4 h] at hyp
  linear_combination (norm := module) hyp

theorem r4_5 (h : Rows v) : v 4 5 =
      (25/2048:ℚ) • v 3 1 +
      (-7/2048:ℚ) • v 4 0 := by
  have hyp := right_eq h 3 0 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r9_5 (h : Rows v) : v 9 5 =
      (105/11264:ℚ) • v 0 4 +
      (-375/11264:ℚ) • v 1 3 +
      (925/180224:ℚ) • v 3 1 +
      (-259/180224:ℚ) • v 4 0 := by
  have hyp := left_eq h 4 4 (by decide)
  norm_num [scale] at hyp
  rw [r5_4 h, r4_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r3_6 (h : Rows v) : v 3 6 =
      (15/2048:ℚ) • v 2 2 +
      (-17/2048:ℚ) • v 3 1 := by
  have hyp := right_eq h 2 1 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r8_6 (h : Rows v) : v 8 6 =
      (405/180224:ℚ) • v 2 2 +
      (-167/90112:ℚ) • v 3 1 +
      (-35/180224:ℚ) • v 4 0 := by
  have hyp := left_eq h 3 5 (by decide)
  norm_num [scale] at hyp
  rw [r4_5 h, r3_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r13_6 (h : Rows v) : v 13 6 =
      (175/16384:ℚ) • v 0 4 +
      (-625/16384:ℚ) • v 1 3 +
      (9045/2883584:ℚ) • v 2 2 +
      (9499/2883584:ℚ) • v 3 1 +
      (-2765/1441792:ℚ) • v 4 0 := by
  have hyp := left_eq h 8 5 (by decide)
  norm_num [scale] at hyp
  rw [r9_5 h, r8_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r2_7 (h : Rows v) : v 2 7 =
      (5/2048:ℚ) • v 1 3 +
      (-27/2048:ℚ) • v 2 2 := by
  have hyp := right_eq h 1 2 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r7_7 (h : Rows v) : v 7 7 =
      (85/180224:ℚ) • v 1 3 +
      (-267/90112:ℚ) • v 2 2 +
      (85/180224:ℚ) • v 3 1 := by
  have hyp := left_eq h 2 6 (by decide)
  norm_num [scale] at hyp
  rw [r3_6 h, r2_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r1_8 (h : Rows v) : v 1 8 =
      (-5/2048:ℚ) • v 0 4 +
      (-37/2048:ℚ) • v 1 3 := by
  have hyp := right_eq h 0 3 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r6_8 (h : Rows v) : v 6 8 =
      (-35/180224:ℚ) • v 0 4 +
      (-167/90112:ℚ) • v 1 3 +
      (405/180224:ℚ) • v 2 2 := by
  have hyp := left_eq h 1 7 (by decide)
  norm_num [scale] at hyp
  rw [r2_7 h, r1_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r11_8 (h : Rows v) : v 11 8 =
      (-1645/8650752:ℚ) • v 0 4 +
      (-4241/2883584:ℚ) • v 1 3 +
      (115/2883584:ℚ) • v 2 2 +
      (2975/8650752:ℚ) • v 3 1 := by
  have hyp := left_eq h 6 7 (by decide)
  norm_num [scale] at hyp
  rw [r7_7 h, r6_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r0_9 (h : Rows v) : v 0 9 =
      (1/16:ℚ) • v 0 4 +
      (125/32768:ℚ) • v 3 1 +
      (-35/32768:ℚ) • v 4 0 := by
  have hyp := pure_right h 4 (by decide)
  norm_num at hyp
  rw [r4_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r5_9 (h : Rows v) : v 5 9 =
      (-259/180224:ℚ) • v 0 4 +
      (925/180224:ℚ) • v 1 3 +
      (-375/2883584:ℚ) • v 3 1 +
      (105/2883584:ℚ) • v 4 0 := by
  have hyp := left_eq h 0 8 (by decide)
  norm_num [scale] at hyp
  rw [r1_8 h, r0_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r4_10 (h : Rows v) : v 4 10 =
      (-375/2883584:ℚ) • v 2 2 +
      (-375/1441792:ℚ) • v 3 1 +
      (329/2883584:ℚ) • v 4 0 := by
  have hyp := right_eq h 3 5 (by decide)
  norm_num [scale] at hyp
  rw [r4_5 h, r3_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r9_10 (h : Rows v) : v 9 10 =
      (-1295/2883584:ℚ) • v 0 4 +
      (4625/2883584:ℚ) • v 1 3 +
      (-3375/46137344:ℚ) • v 2 2 +
      (-8625/46137344:ℚ) • v 3 1 +
      (1743/23068672:ℚ) • v 4 0 := by
  have hyp := left_eq h 4 9 (by decide)
  norm_num [scale] at hyp
  rw [r5_9 h, r4_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r3_11 (h : Rows v) : v 3 11 =
      (-175/2883584:ℚ) • v 1 3 +
      (45/1441792:ℚ) • v 2 2 +
      (969/2883584:ℚ) • v 3 1 := by
  have hyp := right_eq h 2 6 (by decide)
  norm_num [scale] at hyp
  rw [r3_6 h, r2_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r2_12 (h : Rows v) : v 2 12 =
      (225/2883584:ℚ) • v 0 4 +
      (665/1441792:ℚ) • v 1 3 +
      (1809/2883584:ℚ) • v 2 2 := by
  have hyp := right_eq h 1 7 (by decide)
  norm_num [scale] at hyp
  rw [r2_7 h, r1_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r7_12 (h : Rows v) : v 7 12 =
      (525/46137344:ℚ) • v 0 4 +
      (3395/46137344:ℚ) • v 1 3 +
      (4071/46137344:ℚ) • v 2 2 +
      (-1615/46137344:ℚ) • v 3 1 := by
  have hyp := left_eq h 2 11 (by decide)
  norm_num [scale] at hyp
  rw [r3_11 h, r2_12 h] at hyp
  linear_combination (norm := module) hyp

theorem test0 (h : Rows v) :
      (-413/22528:ℚ) • v 0 4 +
      (2053/22528:ℚ) • v 1 3 +
      (-4767/90112:ℚ) • v 2 2 +
      (-457/90112:ℚ) • v 3 1 +
      (511/45056:ℚ) • v 4 0 = 0 := by
  have hyp := h.test 3 0 (by decide)
  norm_num at hyp
  rw [r15_4 h, r13_6 h, r11_8 h, r9_10 h, r7_12 h] at hyp
  linear_combination (norm := module) hyp

theorem r14_5 (h : Rows v) : v 14 5 =
      (14735/270336:ℚ) • v 0 4 +
      (-25875/180224:ℚ) • v 1 3 +
      (-8125/180224:ℚ) • v 2 2 +
      (6475/786432:ℚ) • v 3 1 +
      (-1813/786432:ℚ) • v 4 0 := by
  have hyp := left_eq h 9 4 (by decide)
  norm_num [scale] at hyp
  rw [r10_4 h, r9_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r12_7 (h : Rows v) : v 12 7 =
      (1615/2883584:ℚ) • v 1 3 +
      (-4071/2883584:ℚ) • v 2 2 +
      (-3395/2883584:ℚ) • v 3 1 +
      (-525/2883584:ℚ) • v 4 0 := by
  have hyp := left_eq h 7 6 (by decide)
  norm_num [scale] at hyp
  rw [r8_6 h, r7_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r10_9 (h : Rows v) : v 10 9 =
      (-1743/1441792:ℚ) • v 0 4 +
      (8625/2883584:ℚ) • v 1 3 +
      (3375/2883584:ℚ) • v 2 2 +
      (-4625/46137344:ℚ) • v 3 1 +
      (1295/46137344:ℚ) • v 4 0 := by
  have hyp := left_eq h 5 8 (by decide)
  norm_num [scale] at hyp
  rw [r6_8 h, r5_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r8_11 (h : Rows v) : v 8 11 =
      (-2975/138412032:ℚ) • v 1 3 +
      (-115/46137344:ℚ) • v 2 2 +
      (4241/46137344:ℚ) • v 3 1 +
      (1645/138412032:ℚ) • v 4 0 := by
  have hyp := left_eq h 3 10 (by decide)
  norm_num [scale] at hyp
  rw [r4_10 h, r3_11 h] at hyp
  linear_combination (norm := module) hyp

theorem r1_13 (h : Rows v) : v 1 13 =
      (-605/262144:ℚ) • v 0 4 +
      (259/262144:ℚ) • v 1 3 +
      (-625/4194304:ℚ) • v 3 1 +
      (175/4194304:ℚ) • v 4 0 := by
  have hyp := right_eq h 0 8 (by decide)
  norm_num [scale] at hyp
  rw [r1_8 h, r0_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r6_13 (h : Rows v) : v 6 13 =
      (2765/23068672:ℚ) • v 0 4 +
      (-9499/46137344:ℚ) • v 1 3 +
      (-9045/46137344:ℚ) • v 2 2 +
      (625/67108864:ℚ) • v 3 1 +
      (-175/67108864:ℚ) • v 4 0 := by
  have hyp := left_eq h 1 12 (by decide)
  norm_num [scale] at hyp
  rw [r2_12 h, r1_13 h] at hyp
  linear_combination (norm := module) hyp

theorem test1 (h : Rows v) :
      (-1043/33792:ℚ) • v 0 4 +
      (23629/270336:ℚ) • v 1 3 +
      (3633/90112:ℚ) • v 2 2 +
      (-4001/1081344:ℚ) • v 3 1 +
      (-147/360448:ℚ) • v 4 0 = 0 := by
  have hyp := h.test 2 1 (by decide)
  norm_num at hyp
  rw [r14_5 h, r12_7 h, r10_9 h, r8_11 h, r6_13 h] at hyp
  linear_combination (norm := module) hyp

theorem r0_14 (h : Rows v) : v 0 14 =
      (1/256:ℚ) • v 0 4 +
      (-1875/46137344:ℚ) • v 2 2 +
      (3625/23068672:ℚ) • v 3 1 +
      (-1435/46137344:ℚ) • v 4 0 := by
  have hyp := pure_right h 9 (by decide)
  norm_num at hyp
  rw [r0_9 h, r4_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r5_14 (h : Rows v) : v 5 14 =
      (1813/12582912:ℚ) • v 0 4 +
      (-6475/12582912:ℚ) • v 1 3 +
      (8125/738197504:ℚ) • v 2 2 +
      (25875/738197504:ℚ) • v 3 1 +
      (-14735/1107296256:ℚ) • v 4 0 := by
  have hyp := left_eq h 0 13 (by decide)
  norm_num [scale] at hyp
  rw [r1_13 h, r0_14 h] at hyp
  linear_combination (norm := module) hyp

theorem test2 (h : Rows v) :
      (413/90112:ℚ) • v 0 4 +
      (-3031/270336:ℚ) • v 1 3 +
      (-8757/360448:ℚ) • v 2 2 +
      (-2401/1081344:ℚ) • v 3 1 +
      (1043/540672:ℚ) • v 4 0 = 0 := by
  have hyp := h.test 1 2 (by decide)
  norm_num at hyp
  rw [r13_6 h, r11_8 h, r9_10 h, r7_12 h, r5_14 h] at hyp
  linear_combination (norm := module) hyp

theorem r4_15 (h : Rows v) : v 4 15 =
      (4375/738197504:ℚ) • v 1 3 +
      (8625/738197504:ℚ) • v 2 2 +
      (-225/67108864:ℚ) • v 3 1 +
      (-9541/738197504:ℚ) • v 4 0 := by
  have hyp := right_eq h 3 10 (by decide)
  norm_num [scale] at hyp
  rw [r4_10 h, r3_11 h] at hyp
  linear_combination (norm := module) hyp

theorem test3 (h : Rows v) :
      (-511/45056:ℚ) • v 0 4 +
      (1753/360448:ℚ) • v 1 3 +
      (11823/360448:ℚ) • v 2 2 +
      (8663/1441792:ℚ) • v 3 1 +
      (-3073/1441792:ℚ) • v 4 0 = 0 := by
  have hyp := h.test 0 3 (by decide)
  norm_num at hyp
  rw [r12_7 h, r10_9 h, r8_11 h, r6_13 h, r4_15 h] at hyp
  linear_combination (norm := module) hyp

theorem r8_1 (h : Rows v) : v 8 1 =
      (37/128:ℚ) • v 3 1 +
      (5/128:ℚ) • v 4 0 := by
  have hyp := left_eq h 3 0 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r12_2 (h : Rows v) : v 12 2 =
      (1809/11264:ℚ) • v 2 2 +
      (665/5632:ℚ) • v 3 1 +
      (225/11264:ℚ) • v 4 0 := by
  have hyp := left_eq h 7 1 (by decide)
  norm_num [scale] at hyp
  rw [r8_1 h, r7_2 h] at hyp
  linear_combination (norm := module) hyp

theorem r16_3 (h : Rows v) : v 16 3 =
      (31331/180224:ℚ) • v 1 3 +
      (54165/180224:ℚ) • v 2 2 +
      (32025/180224:ℚ) • v 3 1 +
      (6375/180224:ℚ) • v 4 0 := by
  have hyp := left_eq h 11 2 (by decide)
  norm_num [scale] at hyp
  rw [r12_2 h, r11_3 h] at hyp
  linear_combination (norm := module) hyp

theorem r20_4 (h : Rows v) : v 20 4 =
      (1211707/1441792:ℚ) • v 0 4 +
      (1057675/360448:ℚ) • v 1 3 +
      (2837625/720896:ℚ) • v 2 2 +
      (861875/360448:ℚ) • v 3 1 +
      (796875/1441792:ℚ) • v 4 0 := by
  have hyp := left_eq h 15 3 (by decide)
  norm_num [scale] at hyp
  rw [r16_3 h, r15_4 h] at hyp
  linear_combination (norm := module) hyp

theorem r18_6 (h : Rows v) : v 18 6 =
      (1237425/1441792:ℚ) • v 0 4 +
      (-863125/360448:ℚ) • v 1 3 +
      (-12682185/23068672:ℚ) • v 2 2 +
      (877317/5767168:ℚ) • v 3 1 +
      (-1289715/23068672:ℚ) • v 4 0 := by
  have hyp := left_eq h 13 5 (by decide)
  norm_num [scale] at hyp
  rw [r14_5 h, r13_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r16_8 (h : Rows v) : v 16 8 =
      (-47705/23068672:ℚ) • v 0 4 +
      (-57923/5767168:ℚ) • v 1 3 +
      (-168015/11534336:ℚ) • v 2 2 +
      (-50575/5767168:ℚ) • v 3 1 +
      (-44625/23068672:ℚ) • v 4 0 := by
  have hyp := left_eq h 11 7 (by decide)
  norm_num [scale] at hyp
  rw [r12_7 h, r11_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r14_10 (h : Rows v) : v 14 10 =
      (-313355/23068672:ℚ) • v 0 4 +
      (217625/5767168:ℚ) • v 1 3 +
      (3283875/369098752:ℚ) • v 2 2 +
      (-219625/92274688:ℚ) • v 3 1 +
      (317737/369098752:ℚ) • v 4 0 := by
  have hyp := left_eq h 9 9 (by decide)
  norm_num [scale] at hyp
  rw [r10_9 h, r9_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r12_12 (h : Rows v) : v 12 12 =
      (24675/369098752:ℚ) • v 0 4 +
      (28735/92274688:ℚ) • v 1 3 +
      (93081/184549376:ℚ) • v 2 2 +
      (28735/92274688:ℚ) • v 3 1 +
      (24675/369098752:ℚ) • v 4 0 := by
  have hyp := left_eq h 7 11 (by decide)
  norm_num [scale] at hyp
  rw [r8_11 h, r7_12 h] at hyp
  linear_combination (norm := module) hyp

theorem test4 (h : Rows v) :
      (-1729371/180224:ℚ) • v 0 4 +
      (1383359/45056:ℚ) • v 1 3 +
      (6621771/720896:ℚ) • v 2 2 +
      (-1603/8192:ℚ) • v 3 1 +
      (762889/720896:ℚ) • v 4 0 = 0 := by
  have hyp := h.test 8 0 (by decide)
  norm_num at hyp
  rw [r20_4 h, r18_6 h, r16_8 h, r14_10 h, r12_12 h] at hyp
  linear_combination (norm := module) hyp

theorem base0 (h : Rows v) : v 0 4 = 0 := by
  linear_combination (norm := module)
      (-29790409/4916457:ℚ) • (test0 h) +
      (-11579920/182091:ℚ) • (test1 h) +
      (-288759152/1638819:ℚ) • (test2 h) +
      (-110000/1053:ℚ) • (test3 h) +
      (106216/702351:ℚ) • (test4 h)

theorem base1 (h : Rows v) : v 1 3 = 0 := by
  linear_combination (norm := module)
      (843448013/24582285:ℚ) • (test0 h) +
      (2574352/182091:ℚ) • (test1 h) +
      (-215179408/1638819:ℚ) • (test2 h) +
      (-2695760/169533:ℚ) • (test3 h) +
      (-544136/3511755:ℚ) • (test4 h)

theorem base2 (h : Rows v) : v 2 2 = 0 := by
  linear_combination (norm := module)
      (-331199689/4916457:ℚ) • (test0 h) +
      (-10566160/182091:ℚ) • (test1 h) +
      (14794960/126063:ℚ) • (test2 h) +
      (-6060976/169533:ℚ) • (test3 h) +
      (12632/30537:ℚ) • (test4 h)

theorem base3 (h : Rows v) : v 3 1 = 0 := by
  linear_combination (norm := module)
      (186843451/1068795:ℚ) • (test0 h) +
      (2709520/182091:ℚ) • (test1 h) +
      (-778320016/1638819:ℚ) • (test2 h) +
      (20866480/169533:ℚ) • (test3 h) +
      (-2648456/3511755:ℚ) • (test4 h)

theorem base4 (h : Rows v) : v 4 0 = 0 := by
  linear_combination (norm := module)
      (-304376239/702351:ℚ) • (test0 h) +
      (-87476752/182091:ℚ) • (test1 h) +
      (139333840/126063:ℚ) • (test2 h) +
      (-1126352/7371:ℚ) • (test3 h) +
      (2164456/702351:ℚ) • (test4 h)

end Block4
end FourEnds
end
