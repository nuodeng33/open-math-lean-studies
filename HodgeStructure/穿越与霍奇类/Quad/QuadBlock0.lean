import QuadStep

/-! Exact reduction in the binary degree class 0 modulo five. -/
noncomputable section
namespace FourEnds
namespace Block0
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {v : ℕ → ℕ → V}

set_option maxHeartbeats 1600000

theorem r8_2 (h : Rows v) : v 8 2 =
      (7/24:ℚ) • v 3 2 +
      (1/24:ℚ) • v 4 1 := by
  have hyp := left_eq h 3 1 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r7_3 (h : Rows v) : v 7 3 =
      (5/24:ℚ) • v 2 3 +
      (-1/24:ℚ) • v 3 2 := by
  have hyp := left_eq h 2 2 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r12_3 (h : Rows v) : v 12 3 =
      (65/384:ℚ) • v 2 3 +
      (25/192:ℚ) • v 3 2 +
      (3/128:ℚ) • v 4 1 := by
  have hyp := left_eq h 7 2 (by decide)
  norm_num [scale] at hyp
  rw [r8_2 h, r7_3 h] at hyp
  linear_combination (norm := module) hyp

theorem r6_4 (h : Rows v) : v 6 4 =
      (1/8:ℚ) • v 1 4 +
      (-1/8:ℚ) • v 2 3 := by
  have hyp := left_eq h 1 3 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r11_4 (h : Rows v) : v 11 4 =
      (11/128:ℚ) • v 1 4 +
      (1/192:ℚ) • v 2 3 +
      (-7/384:ℚ) • v 3 2 := by
  have hyp := left_eq h 6 3 (by decide)
  norm_num [scale] at hyp
  rw [r7_3 h, r6_4 h] at hyp
  linear_combination (norm := module) hyp

theorem r16_4 (h : Rows v) : v 16 4 =
      (209/1024:ℚ) • v 1 4 +
      (381/1024:ℚ) • v 2 3 +
      (239/1024:ℚ) • v 3 2 +
      (51/1024:ℚ) • v 4 1 := by
  have hyp := left_eq h 11 3 (by decide)
  norm_num [scale] at hyp
  rw [r12_3 h, r11_4 h] at hyp
  linear_combination (norm := module) hyp

theorem r0_5 (h : Rows v) : v 0 5 =
      (1/16:ℚ) • v 0 0 +
      (5/16:ℚ) • v 4 1 := by
  have hyp := pure_right h 0 (by decide)
  norm_num at hyp
  linear_combination (norm := module) hyp

theorem r5_5 (h : Rows v) : v 5 5 =
      (1/384:ℚ) • v 0 0 +
      (-5/24:ℚ) • v 1 4 +
      (5/384:ℚ) • v 4 1 := by
  have hyp := left_eq h 0 4 (by decide)
  norm_num [scale] at hyp
  rw [r0_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r10_5 (h : Rows v) : v 10 5 =
      (3/2048:ℚ) • v 0 0 +
      (-5/64:ℚ) • v 1 4 +
      (-5/128:ℚ) • v 2 3 +
      (15/2048:ℚ) • v 4 1 := by
  have hyp := left_eq h 5 4 (by decide)
  norm_num [scale] at hyp
  rw [r6_4 h, r5_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r4_6 (h : Rows v) : v 4 6 =
      (1/128:ℚ) • v 3 2 +
      (-1/128:ℚ) • v 4 1 := by
  have hyp := right_eq h 3 1 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r9_6 (h : Rows v) : v 9 6 =
      (1/2048:ℚ) • v 0 0 +
      (-5/128:ℚ) • v 1 4 +
      (7/2048:ℚ) • v 3 2 +
      (-1/1024:ℚ) • v 4 1 := by
  have hyp := left_eq h 4 5 (by decide)
  norm_num [scale] at hyp
  rw [r5_5 h, r4_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r14_6 (h : Rows v) : v 14 6 =
      (27/8192:ℚ) • v 0 0 +
      (-205/1024:ℚ) • v 1 4 +
      (-65/1024:ℚ) • v 2 3 +
      (105/16384:ℚ) • v 3 2 +
      (165/16384:ℚ) • v 4 1 := by
  have hyp := left_eq h 9 5 (by decide)
  norm_num [scale] at hyp
  rw [r10_5 h, r9_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r3_7 (h : Rows v) : v 3 7 =
      (1/384:ℚ) • v 2 3 +
      (-5/384:ℚ) • v 3 2 := by
  have hyp := right_eq h 2 2 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r8_7 (h : Rows v) : v 8 7 =
      (5/6144:ℚ) • v 2 3 +
      (-11/3072:ℚ) • v 3 2 +
      (-1/2048:ℚ) • v 4 1 := by
  have hyp := left_eq h 3 6 (by decide)
  norm_num [scale] at hyp
  rw [r4_6 h, r3_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r2_8 (h : Rows v) : v 2 8 =
      (-1/384:ℚ) • v 1 4 +
      (-7/384:ℚ) • v 2 3 := by
  have hyp := right_eq h 1 3 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r7_8 (h : Rows v) : v 7 8 =
      (-1/2048:ℚ) • v 1 4 +
      (-11/3072:ℚ) • v 2 3 +
      (5/6144:ℚ) • v 3 2 := by
  have hyp := left_eq h 2 7 (by decide)
  norm_num [scale] at hyp
  rw [r3_7 h, r2_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r12_8 (h : Rows v) : v 12 8 =
      (-11/16384:ℚ) • v 1 4 +
      (-197/49152:ℚ) • v 2 3 +
      (-143/49152:ℚ) • v 3 2 +
      (-9/16384:ℚ) • v 4 1 := by
  have hyp := left_eq h 7 7 (by decide)
  norm_num [scale] at hyp
  rw [r8_7 h, r7_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r1_9 (h : Rows v) : v 1 9 =
      (-1/2048:ℚ) • v 0 0 +
      (-3/128:ℚ) • v 1 4 +
      (-5/2048:ℚ) • v 4 1 := by
  have hyp := right_eq h 0 4 (by decide)
  norm_num [scale] at hyp
  rw [r0_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r6_9 (h : Rows v) : v 6 9 =
      (-1/32768:ℚ) • v 0 0 +
      (-1/1024:ℚ) • v 1 4 +
      (7/2048:ℚ) • v 2 3 +
      (-5/32768:ℚ) • v 4 1 := by
  have hyp := left_eq h 1 8 (by decide)
  norm_num [scale] at hyp
  rw [r2_8 h, r1_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r0_10 (h : Rows v) : v 0 10 =
      (1/256:ℚ) • v 0 0 +
      (5/2048:ℚ) • v 3 2 +
      (35/2048:ℚ) • v 4 1 := by
  have hyp := pure_right h 5 (by decide)
  norm_num at hyp
  rw [r0_5 h, r4_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r5_10 (h : Rows v) : v 5 10 =
      (-3/32768:ℚ) • v 0 0 +
      (15/2048:ℚ) • v 1 4 +
      (-5/32768:ℚ) • v 3 2 +
      (-5/16384:ℚ) • v 4 1 := by
  have hyp := left_eq h 0 9 (by decide)
  norm_num [scale] at hyp
  rw [r1_9 h, r0_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r10_10 (h : Rows v) : v 10 10 =
      (-13/131072:ℚ) • v 0 0 +
      (95/16384:ℚ) • v 1 4 +
      (35/16384:ℚ) • v 2 3 +
      (-35/262144:ℚ) • v 3 2 +
      (-95/262144:ℚ) • v 4 1 := by
  have hyp := left_eq h 5 9 (by decide)
  norm_num [scale] at hyp
  rw [r6_9 h, r5_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r4_11 (h : Rows v) : v 4 11 =
      (-7/98304:ℚ) • v 2 3 +
      (1/49152:ℚ) • v 3 2 +
      (11/32768:ℚ) • v 4 1 := by
  have hyp := right_eq h 3 6 (by decide)
  norm_num [scale] at hyp
  rw [r4_6 h, r3_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r3_12 (h : Rows v) : v 3 12 =
      (3/32768:ℚ) • v 1 4 +
      (25/49152:ℚ) • v 2 3 +
      (65/98304:ℚ) • v 3 2 := by
  have hyp := right_eq h 2 7 (by decide)
  norm_num [scale] at hyp
  rw [r3_7 h, r2_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r8_12 (h : Rows v) : v 8 12 =
      (9/262144:ℚ) • v 1 4 +
      (143/786432:ℚ) • v 2 3 +
      (197/786432:ℚ) • v 3 2 +
      (11/262144:ℚ) • v 4 1 := by
  have hyp := left_eq h 3 11 (by decide)
  norm_num [scale] at hyp
  rw [r4_11 h, r3_12 h] at hyp
  linear_combination (norm := module) hyp

theorem test0 (h : Rows v) :
      (-7/256:ℚ) • v 0 0 +
      (239/128:ℚ) • v 1 4 +
      (193/384:ℚ) • v 2 3 +
      (-77/1536:ℚ) • v 3 2 +
      (-31/512:ℚ) • v 4 1 = 0 := by
  have hyp := h.test 4 0 (by decide)
  norm_num at hyp
  rw [r16_4 h, r14_6 h, r12_8 h, r10_10 h, r8_12 h] at hyp
  linear_combination (norm := module) hyp

theorem r15_5 (h : Rows v) : v 15 5 =
      (51/16384:ℚ) • v 0 0 +
      (-5/1024:ℚ) • v 1 4 +
      (-75/1024:ℚ) • v 2 3 +
      (-35/1024:ℚ) • v 3 2 +
      (255/16384:ℚ) • v 4 1 := by
  have hyp := left_eq h 10 4 (by decide)
  norm_num [scale] at hyp
  rw [r11_4 h, r10_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r13_7 (h : Rows v) : v 13 7 =
      (11/16384:ℚ) • v 0 0 +
      (-55/1024:ℚ) • v 1 4 +
      (65/49152:ℚ) • v 2 3 +
      (-55/49152:ℚ) • v 3 2 +
      (-35/16384:ℚ) • v 4 1 := by
  have hyp := left_eq h 8 6 (by decide)
  norm_num [scale] at hyp
  rw [r9_6 h, r8_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r11_9 (h : Rows v) : v 11 9 =
      (-9/262144:ℚ) • v 0 0 +
      (-25/16384:ℚ) • v 1 4 +
      (35/49152:ℚ) • v 2 3 +
      (35/49152:ℚ) • v 3 2 +
      (-45/262144:ℚ) • v 4 1 := by
  have hyp := left_eq h 6 8 (by decide)
  norm_num [scale] at hyp
  rw [r7_8 h, r6_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r9_11 (h : Rows v) : v 9 11 =
      (-9/262144:ℚ) • v 0 0 +
      (45/16384:ℚ) • v 1 4 +
      (-35/786432:ℚ) • v 2 3 +
      (-35/786432:ℚ) • v 3 2 +
      (25/262144:ℚ) • v 4 1 := by
  have hyp := left_eq h 4 10 (by decide)
  norm_num [scale] at hyp
  rw [r5_10 h, r4_11 h] at hyp
  linear_combination (norm := module) hyp

theorem r2_13 (h : Rows v) : v 2 13 =
      (11/524288:ℚ) • v 0 0 +
      (19/16384:ℚ) • v 1 4 +
      (35/32768:ℚ) • v 2 3 +
      (55/524288:ℚ) • v 4 1 := by
  have hyp := right_eq h 1 8 (by decide)
  norm_num [scale] at hyp
  rw [r2_8 h, r1_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r7_13 (h : Rows v) : v 7 13 =
      (11/4194304:ℚ) • v 0 0 +
      (35/262144:ℚ) • v 1 4 +
      (55/786432:ℚ) • v 2 3 +
      (-65/786432:ℚ) • v 3 2 +
      (55/4194304:ℚ) • v 4 1 := by
  have hyp := left_eq h 2 12 (by decide)
  norm_num [scale] at hyp
  rw [r3_12 h, r2_13 h] at hyp
  linear_combination (norm := module) hyp

theorem test1 (h : Rows v) :
      (-3/2048:ℚ) • v 0 0 +
      (5/128:ℚ) • v 1 4 +
      (5/1536:ℚ) • v 2 3 +
      (65/1536:ℚ) • v 3 2 +
      (25/2048:ℚ) • v 4 1 = 0 := by
  have hyp := h.test 3 1 (by decide)
  norm_num at hyp
  rw [r15_5 h, r13_7 h, r11_9 h, r9_11 h, r7_13 h] at hyp
  linear_combination (norm := module) hyp

theorem r1_14 (h : Rows v) : v 1 14 =
      (-87/524288:ℚ) • v 0 0 +
      (51/32768:ℚ) • v 1 4 +
      (-65/524288:ℚ) • v 3 2 +
      (-185/262144:ℚ) • v 4 1 := by
  have hyp := right_eq h 0 9 (by decide)
  norm_num [scale] at hyp
  rw [r1_9 h, r0_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r6_14 (h : Rows v) : v 6 14 =
      (27/2097152:ℚ) • v 0 0 +
      (-165/262144:ℚ) • v 1 4 +
      (-105/262144:ℚ) • v 2 3 +
      (65/4194304:ℚ) • v 3 2 +
      (205/4194304:ℚ) • v 4 1 := by
  have hyp := left_eq h 1 13 (by decide)
  norm_num [scale] at hyp
  rw [r2_13 h, r1_14 h] at hyp
  linear_combination (norm := module) hyp

theorem test2 (h : Rows v) :
      (-3/1024:ℚ) • v 0 0 +
      (101/512:ℚ) • v 1 4 +
      (29/512:ℚ) • v 2 3 +
      (-41/2048:ℚ) • v 3 2 +
      (-29/2048:ℚ) • v 4 1 = 0 := by
  have hyp := h.test 2 2 (by decide)
  norm_num at hyp
  rw [r14_6 h, r12_8 h, r10_10 h, r8_12 h, r6_14 h] at hyp
  linear_combination (norm := module) hyp

theorem r0_15 (h : Rows v) : v 0 15 =
      (1/4096:ℚ) • v 0 0 +
      (-35/1572864:ℚ) • v 2 3 +
      (125/786432:ℚ) • v 3 2 +
      (615/524288:ℚ) • v 4 1 := by
  have hyp := pure_right h 10 (by decide)
  norm_num at hyp
  rw [r0_10 h, r4_11 h] at hyp
  linear_combination (norm := module) hyp

theorem r5_15 (h : Rows v) : v 5 15 =
      (51/4194304:ℚ) • v 0 0 +
      (-255/262144:ℚ) • v 1 4 +
      (35/4194304:ℚ) • v 2 3 +
      (75/4194304:ℚ) • v 3 2 +
      (5/4194304:ℚ) • v 4 1 := by
  have hyp := left_eq h 0 14 (by decide)
  norm_num [scale] at hyp
  rw [r1_14 h, r0_15 h] at hyp
  linear_combination (norm := module) hyp

theorem test3 (h : Rows v) :
      (3/8192:ℚ) • v 0 0 +
      (-25/512:ℚ) • v 1 4 +
      (-185/6144:ℚ) • v 2 3 +
      (55/6144:ℚ) • v 3 2 +
      (55/8192:ℚ) • v 4 1 = 0 := by
  have hyp := h.test 1 3 (by decide)
  norm_num at hyp
  rw [r13_7 h, r11_9 h, r9_11 h, r7_13 h, r5_15 h] at hyp
  linear_combination (norm := module) hyp

theorem r4_16 (h : Rows v) : v 4 16 =
      (-51/4194304:ℚ) • v 1 4 +
      (-239/4194304:ℚ) • v 2 3 +
      (-381/4194304:ℚ) • v 3 2 +
      (-209/4194304:ℚ) • v 4 1 := by
  have hyp := right_eq h 3 11 (by decide)
  norm_num [scale] at hyp
  rw [r4_11 h, r3_12 h] at hyp
  linear_combination (norm := module) hyp

theorem test4 (h : Rows v) :
      (-7/4096:ℚ) • v 0 0 +
      (139/2048:ℚ) • v 1 4 +
      (413/6144:ℚ) • v 2 3 +
      (-97/24576:ℚ) • v 3 2 +
      (-131/8192:ℚ) • v 4 1 = 0 := by
  have hyp := h.test 0 4 (by decide)
  norm_num at hyp
  rw [r12_8 h, r10_10 h, r8_12 h, r6_14 h, r4_16 h] at hyp
  linear_combination (norm := module) hyp

theorem base0 (h : Rows v) : v 0 0 = 0 := by
  linear_combination (norm := module)
      (-7525/27:ℚ) • (test0 h) +
      (100352/81:ℚ) • (test1 h) +
      (153920/81:ℚ) • (test2 h) +
      (-300928/81:ℚ) • (test3 h) +
      (-33520/27:ℚ) • (test4 h)

theorem base1 (h : Rows v) : v 1 4 = 0 := by
  linear_combination (norm := module)
      (-767/135:ℚ) • (test0 h) +
      (10624/405:ℚ) • (test1 h) +
      (19264/405:ℚ) • (test2 h) +
      (-24704/405:ℚ) • (test3 h) +
      (-3536/135:ℚ) • (test4 h)

theorem base2 (h : Rows v) : v 2 3 = 0 := by
  linear_combination (norm := module)
      (373/27:ℚ) • (test0 h) +
      (-3968/81:ℚ) • (test1 h) +
      (-49216/405:ℚ) • (test2 h) +
      (4480/81:ℚ) • (test3 h) +
      (5552/135:ℚ) • (test4 h)

theorem base3 (h : Rows v) : v 3 2 = 0 := by
  linear_combination (norm := module)
      (-3467/135:ℚ) • (test0 h) +
      (9728/81:ℚ) • (test1 h) +
      (78016/405:ℚ) • (test2 h) +
      (-16000/81:ℚ) • (test3 h) +
      (-1744/27:ℚ) • (test4 h)

theorem base4 (h : Rows v) : v 4 1 = 0 := by
  linear_combination (norm := module)
      (9461/135:ℚ) • (test0 h) +
      (-103936/405:ℚ) • (test1 h) +
      (-226624/405:ℚ) • (test2 h) +
      (169856/405:ℚ) • (test3 h) +
      (19952/135:ℚ) • (test4 h)

end Block0
end FourEnds
end
