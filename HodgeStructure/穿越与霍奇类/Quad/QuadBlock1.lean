import QuadStep

/-! Exact reduction in the binary degree class 1 modulo five. -/
noncomputable section
namespace FourEnds
namespace Block1
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {v : ℕ → ℕ → V}

set_option maxHeartbeats 1600000

theorem r8_3 (h : Rows v) : v 8 3 =
      (33/112:ℚ) • v 3 3 +
      (5/112:ℚ) • v 4 2 := by
  have hyp := left_eq h 3 2 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r7_4 (h : Rows v) : v 7 4 =
      (23/112:ℚ) • v 2 4 +
      (-5/112:ℚ) • v 3 3 := by
  have hyp := left_eq h 2 3 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r12_4 (h : Rows v) : v 12 4 =
      (23/128:ℚ) • v 2 4 +
      (65/448:ℚ) • v 3 3 +
      (25/896:ℚ) • v 4 2 := by
  have hyp := left_eq h 7 3 (by decide)
  norm_num [scale] at hyp
  rw [r8_3 h, r7_4 h] at hyp
  linear_combination (norm := module) hyp

theorem r1_5 (h : Rows v) : v 1 5 =
      (25/2432:ℚ) • v 0 1 +
      (-13/2432:ℚ) • v 1 0 := by
  have hyp := right_eq h 0 0 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r6_5 (h : Rows v) : v 6 5 =
      (325/272384:ℚ) • v 0 1 +
      (-169/272384:ℚ) • v 1 0 +
      (-15/112:ℚ) • v 2 4 := by
  have hyp := left_eq h 1 4 (by decide)
  norm_num [scale] at hyp
  rw [r1_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r0_6 (h : Rows v) : v 0 6 =
      (1/16:ℚ) • v 0 1 +
      (5/16:ℚ) • v 4 2 := by
  have hyp := pure_right h 1 (by decide)
  norm_num at hyp
  linear_combination (norm := module) hyp

theorem r5_6 (h : Rows v) : v 5 6 =
      (-169/272384:ℚ) • v 0 1 +
      (325/272384:ℚ) • v 1 0 +
      (15/1792:ℚ) • v 4 2 := by
  have hyp := left_eq h 0 5 (by decide)
  norm_num [scale] at hyp
  rw [r1_5 h, r0_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r10_6 (h : Rows v) : v 10 6 =
      (143/3268608:ℚ) • v 0 1 +
      (1625/3268608:ℚ) • v 1 0 +
      (-125/2688:ℚ) • v 2 4 +
      (215/43008:ℚ) • v 4 2 := by
  have hyp := left_eq h 5 5 (by decide)
  norm_num [scale] at hyp
  rw [r6_5 h, r5_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r4_7 (h : Rows v) : v 4 7 =
      (5/1792:ℚ) • v 3 3 +
      (-23/1792:ℚ) • v 4 2 := by
  have hyp := right_eq h 3 2 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r3_8 (h : Rows v) : v 3 8 =
      (-5/1792:ℚ) • v 2 4 +
      (-33/1792:ℚ) • v 3 3 := by
  have hyp := right_eq h 2 3 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r8_8 (h : Rows v) : v 8 8 =
      (-115/129024:ℚ) • v 2 4 +
      (-367/64512:ℚ) • v 3 3 +
      (-115/129024:ℚ) • v 4 2 := by
  have hyp := left_eq h 3 7 (by decide)
  norm_num [scale] at hyp
  rw [r4_7 h, r3_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r2_9 (h : Rows v) : v 2 9 =
      (-375/4358144:ℚ) • v 0 1 +
      (195/4358144:ℚ) • v 1 0 +
      (-43/1792:ℚ) • v 2 4 := by
  have hyp := right_eq h 1 4 (by decide)
  norm_num [scale] at hyp
  rw [r1_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r1_10 (h : Rows v) : v 1 10 =
      (-5125/4358144:ℚ) • v 0 1 +
      (689/4358144:ℚ) • v 1 0 +
      (-125/28672:ℚ) • v 4 2 := by
  have hyp := right_eq h 0 5 (by decide)
  norm_num [scale] at hyp
  rw [r1_5 h, r0_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r6_10 (h : Rows v) : v 6 10 =
      (-1625/52297728:ℚ) • v 0 1 +
      (-143/52297728:ℚ) • v 1 0 +
      (215/43008:ℚ) • v 2 4 +
      (-125/688128:ℚ) • v 4 2 := by
  have hyp := left_eq h 1 9 (by decide)
  norm_num [scale] at hyp
  rw [r2_9 h, r1_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r4_12 (h : Rows v) : v 4 12 =
      (25/229376:ℚ) • v 2 4 +
      (65/114688:ℚ) • v 3 3 +
      (23/32768:ℚ) • v 4 2 := by
  have hyp := right_eq h 3 7 (by decide)
  norm_num [scale] at hyp
  rw [r4_7 h, r3_8 h] at hyp
  linear_combination (norm := module) hyp

theorem test0 (h : Rows v) :
      (13/1792:ℚ) • v 0 1 +
      (-13/1792:ℚ) • v 1 0 +
      (-139/336:ℚ) • v 2 4 +
      (-43/168:ℚ) • v 3 3 +
      (17/192:ℚ) • v 4 2 = 0 := by
  have hyp := h.test 0 0 (by decide)
  norm_num at hyp
  rw [r12_4 h, r10_6 h, r8_8 h, r6_10 h, r4_12 h] at hyp
  linear_combination (norm := module) hyp

theorem r5_1 (h : Rows v) : v 5 1 =
      (13/152:ℚ) • v 0 1 +
      (-25/152:ℚ) • v 1 0 := by
  have hyp := left_eq h 0 0 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r9_2 (h : Rows v) : v 9 2 =
      (195/17024:ℚ) • v 0 1 +
      (-375/17024:ℚ) • v 1 0 +
      (43/112:ℚ) • v 4 2 := by
  have hyp := left_eq h 4 1 (by decide)
  norm_num [scale] at hyp
  rw [r5_1 h] at hyp
  linear_combination (norm := module) hyp

theorem r13_3 (h : Rows v) : v 13 3 =
      (3575/408576:ℚ) • v 0 1 +
      (-6875/408576:ℚ) • v 1 0 +
      (803/2688:ℚ) • v 3 3 +
      (65/192:ℚ) • v 4 2 := by
  have hyp := left_eq h 8 2 (by decide)
  norm_num [scale] at hyp
  rw [r9_2 h, r8_3 h] at hyp
  linear_combination (norm := module) hyp

theorem r17_4 (h : Rows v) : v 17 4 =
      (17875/688128:ℚ) • v 0 1 +
      (-34375/688128:ℚ) • v 1 0 +
      (2369/4096:ℚ) • v 2 4 +
      (116455/86016:ℚ) • v 3 3 +
      (94175/86016:ℚ) • v 4 2 := by
  have hyp := left_eq h 12 3 (by decide)
  norm_num [scale] at hyp
  rw [r13_3 h, r12_4 h] at hyp
  linear_combination (norm := module) hyp

theorem r11_5 (h : Rows v) : v 11 5 =
      (17225/19611648:ℚ) • v 0 1 +
      (-8957/19611648:ℚ) • v 1 0 +
      (5/4032:ℚ) • v 2 4 +
      (-25/1152:ℚ) • v 3 3 := by
  have hyp := left_eq h 6 4 (by decide)
  norm_num [scale] at hyp
  rw [r7_4 h, r6_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r15_6 (h : Rows v) : v 15 6 =
      (64909/29884416:ℚ) • v 0 1 +
      (15275/69730304:ℚ) • v 1 0 +
      (-3375/28672:ℚ) • v 2 4 +
      (-625/12288:ℚ) • v 3 3 +
      (17845/1376256:ℚ) • v 4 2 := by
  have hyp := left_eq h 10 5 (by decide)
  norm_num [scale] at hyp
  rw [r11_5 h, r10_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r9_7 (h : Rows v) : v 9 7 =
      (-845/6537216:ℚ) • v 0 1 +
      (1625/6537216:ℚ) • v 1 0 +
      (55/43008:ℚ) • v 3 3 +
      (-89/21504:ℚ) • v 4 2 := by
  have hyp := left_eq h 4 6 (by decide)
  norm_num [scale] at hyp
  rw [r5_6 h, r4_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r13_8 (h : Rows v) : v 13 8 =
      (-46475/209190912:ℚ) • v 0 1 +
      (89375/209190912:ℚ) • v 1 0 +
      (-115/65536:ℚ) • v 2 4 +
      (-12389/1376256:ℚ) • v 3 3 +
      (-12205/1376256:ℚ) • v 4 2 := by
  have hyp := left_eq h 8 7 (by decide)
  norm_num [scale] at hyp
  rw [r9_7 h, r8_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r7_9 (h : Rows v) : v 7 9 =
      (-1625/104595456:ℚ) • v 0 1 +
      (845/104595456:ℚ) • v 1 0 +
      (-89/21504:ℚ) • v 2 4 +
      (55/43008:ℚ) • v 3 3 := by
  have hyp := left_eq h 2 8 (by decide)
  norm_num [scale] at hyp
  rw [r3_8 h, r2_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r11_10 (h : Rows v) : v 11 10 =
      (-196625/3347054592:ℚ) • v 0 1 +
      (5759/1115684864:ℚ) • v 1 0 +
      (1005/458752:ℚ) • v 2 4 +
      (275/196608:ℚ) • v 3 3 +
      (-5375/22020096:ℚ) • v 4 2 := by
  have hyp := left_eq h 6 9 (by decide)
  norm_num [scale] at hyp
  rw [r7_9 h, r6_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r0_11 (h : Rows v) : v 0 11 =
      (1/256:ℚ) • v 0 1 +
      (25/28672:ℚ) • v 3 3 +
      (445/28672:ℚ) • v 4 2 := by
  have hyp := pure_right h 6 (by decide)
  norm_num at hyp
  rw [r0_6 h, r4_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r5_11 (h : Rows v) : v 5 11 =
      (8957/313786368:ℚ) • v 0 1 +
      (-17225/313786368:ℚ) • v 1 0 +
      (-25/294912:ℚ) • v 3 3 +
      (5/1032192:ℚ) • v 4 2 := by
  have hyp := left_eq h 0 10 (by decide)
  norm_num [scale] at hyp
  rw [r1_10 h, r0_11 h] at hyp
  linear_combination (norm := module) hyp

theorem r9_12 (h : Rows v) : v 9 12 =
      (44785/3347054592:ℚ) • v 0 1 +
      (-86125/3347054592:ℚ) • v 1 0 +
      (575/7340032:ℚ) • v 2 4 +
      (8095/22020096:ℚ) • v 3 3 +
      (11159/22020096:ℚ) • v 4 2 := by
  have hyp := left_eq h 4 11 (by decide)
  norm_num [scale] at hyp
  rw [r5_11 h, r4_12 h] at hyp
  linear_combination (norm := module) hyp

theorem test1 (h : Rows v) :
      (-25363/2179072:ℚ) • v 0 1 +
      (-133051/6537216:ℚ) • v 1 0 +
      (6281/3584:ℚ) • v 2 4 +
      (11177/10752:ℚ) • v 3 3 +
      (9817/43008:ℚ) • v 4 2 = 0 := by
  have hyp := h.test 5 0 (by decide)
  norm_num at hyp
  rw [r17_4 h, r15_6 h, r13_8 h, r11_10 h, r9_12 h] at hyp
  linear_combination (norm := module) hyp

theorem r16_5 (h : Rows v) : v 16 5 =
      (533975/209190912:ℚ) • v 0 1 +
      (-277667/209190912:ℚ) • v 1 0 +
      (41365/86016:ℚ) • v 2 4 +
      (27725/86016:ℚ) • v 3 3 +
      (2125/28672:ℚ) • v 4 2 := by
  have hyp := left_eq h 11 4 (by decide)
  norm_num [scale] at hyp
  rw [r12_4 h, r11_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r14_7 (h : Rows v) : v 14 7 =
      (-14365/69730304:ℚ) • v 0 1 +
      (47125/29884416:ℚ) • v 1 0 +
      (-8125/86016:ℚ) • v 2 4 +
      (4015/1376256:ℚ) • v 3 3 +
      (327/458752:ℚ) • v 4 2 := by
  have hyp := left_eq h 9 6 (by decide)
  norm_num [scale] at hyp
  rw [r10_6 h, r9_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r12_9 (h : Rows v) : v 12 9 =
      (-86125/3347054592:ℚ) • v 0 1 +
      (44785/3347054592:ℚ) • v 1 0 +
      (-11159/1376256:ℚ) • v 2 4 +
      (-8095/1376256:ℚ) • v 3 3 +
      (-575/458752:ℚ) • v 4 2 := by
  have hyp := left_eq h 7 8 (by decide)
  norm_num [scale] at hyp
  rw [r8_8 h, r7_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r10_11 (h : Rows v) : v 10 11 =
      (5759/1115684864:ℚ) • v 0 1 +
      (-196625/3347054592:ℚ) • v 1 0 +
      (5375/1376256:ℚ) • v 2 4 +
      (-275/3145728:ℚ) • v 3 3 +
      (-1005/7340032:ℚ) • v 4 2 := by
  have hyp := left_eq h 5 10 (by decide)
  norm_num [scale] at hyp
  rw [r6_10 h, r5_11 h] at hyp
  linear_combination (norm := module) hyp

theorem r3_13 (h : Rows v) : v 3 13 =
      (6875/1673527296:ℚ) • v 0 1 +
      (-3575/1673527296:ℚ) • v 1 0 +
      (65/49152:ℚ) • v 2 4 +
      (803/688128:ℚ) • v 3 3 := by
  have hyp := right_eq h 2 8 (by decide)
  norm_num [scale] at hyp
  rw [r3_8 h, r2_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r8_13 (h : Rows v) : v 8 13 =
      (89375/53552873472:ℚ) • v 0 1 +
      (-46475/53552873472:ℚ) • v 1 0 +
      (12205/22020096:ℚ) • v 2 4 +
      (12389/22020096:ℚ) • v 3 3 +
      (115/1048576:ℚ) • v 4 2 := by
  have hyp := left_eq h 3 12 (by decide)
  norm_num [scale] at hyp
  rw [r4_12 h, r3_13 h] at hyp
  linear_combination (norm := module) hyp

theorem test2 (h : Rows v) :
      (3419/1376256:ℚ) • v 0 1 +
      (-4797/458752:ℚ) • v 1 0 +
      (3827/10752:ℚ) • v 2 4 +
      (-5273/43008:ℚ) • v 3 3 +
      (79/14336:ℚ) • v 4 2 = 0 := by
  have hyp := h.test 4 1 (by decide)
  norm_num at hyp
  rw [r16_5 h, r14_7 h, r12_9 h, r10_11 h, r8_13 h] at hyp
  linear_combination (norm := module) hyp

theorem r2_14 (h : Rows v) : v 2 14 =
      (182125/2510290944:ℚ) • v 0 1 +
      (-4355/358612992:ℚ) • v 1 0 +
      (3569/2064384:ℚ) • v 2 4 +
      (8125/33030144:ℚ) • v 4 2 := by
  have hyp := right_eq h 1 9 (by decide)
  norm_num [scale] at hyp
  rw [r2_9 h, r1_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r7_14 (h : Rows v) : v 7 14 =
      (47125/7650410496:ℚ) • v 0 1 +
      (-14365/17850957824:ℚ) • v 1 0 +
      (-327/7340032:ℚ) • v 2 4 +
      (-4015/22020096:ℚ) • v 3 3 +
      (8125/352321536:ℚ) • v 4 2 := by
  have hyp := left_eq h 2 13 (by decide)
  norm_num [scale] at hyp
  rw [r3_13 h, r2_14 h] at hyp
  linear_combination (norm := module) hyp

theorem test3 (h : Rows v) :
      (-15353/8716288:ℚ) • v 0 1 +
      (6799/26148864:ℚ) • v 1 0 +
      (1279/14336:ℚ) • v 2 4 +
      (3727/43008:ℚ) • v 3 3 +
      (1307/172032:ℚ) • v 4 2 = 0 := by
  have hyp := h.test 3 2 (by decide)
  norm_num at hyp
  rw [r15_6 h, r13_8 h, r11_10 h, r9_12 h, r7_14 h] at hyp
  linear_combination (norm := module) hyp

theorem r1_15 (h : Rows v) : v 1 15 =
      (-266725/1673527296:ℚ) • v 0 1 +
      (-21359/1673527296:ℚ) • v 1 0 +
      (-625/11010048:ℚ) • v 3 3 +
      (-3625/5505024:ℚ) • v 4 2 := by
  have hyp := right_eq h 0 10 (by decide)
  norm_num [scale] at hyp
  rw [r1_10 h, r0_11 h] at hyp
  linear_combination (norm := module) hyp

theorem r6_15 (h : Rows v) : v 6 15 =
      (15275/17850957824:ℚ) • v 0 1 +
      (64909/7650410496:ℚ) • v 1 0 +
      (-17845/22020096:ℚ) • v 2 4 +
      (625/50331648:ℚ) • v 3 3 +
      (3375/117440512:ℚ) • v 4 2 := by
  have hyp := left_eq h 1 14 (by decide)
  norm_num [scale] at hyp
  rw [r2_14 h, r1_15 h] at hyp
  linear_combination (norm := module) hyp

theorem test4 (h : Rows v) :
      (51571/104595456:ℚ) • v 0 1 +
      (-65637/34865152:ℚ) • v 1 0 +
      (2617/43008:ℚ) • v 2 4 +
      (-8983/172032:ℚ) • v 3 3 +
      (-751/57344:ℚ) • v 4 2 = 0 := by
  have hyp := h.test 2 3 (by decide)
  norm_num at hyp
  rw [r14_7 h, r12_9 h, r10_11 h, r8_13 h, r6_15 h] at hyp
  linear_combination (norm := module) hyp

theorem base0 (h : Rows v) : v 0 1 = 0 := by
  linear_combination (norm := module)
      (-234685177/1879605:ℚ) • (test0 h) +
      (540840352/3903795:ℚ) • (test1 h) +
      (-125803520/483327:ℚ) • (test2 h) +
      (-1822839808/780759:ℚ) • (test3 h) +
      (360732160/3383289:ℚ) • (test4 h)

theorem base1 (h : Rows v) : v 1 0 = 0 := by
  linear_combination (norm := module)
      (-5150101/28917:ℚ) • (test0 h) +
      (-105848672/780759:ℚ) • (test1 h) +
      (30860288/37179:ℚ) • (test2 h) +
      (402979840/780759:ℚ) • (test3 h) +
      (-759499264/260253:ℚ) • (test4 h)

theorem base2 (h : Rows v) : v 2 4 = 0 := by
  linear_combination (norm := module)
      (-103963/28917:ℚ) • (test0 h) +
      (-1852448/780759:ℚ) • (test1 h) +
      (627200/37179:ℚ) • (test2 h) +
      (7710208/780759:ℚ) • (test3 h) +
      (-13749760/260253:ℚ) • (test4 h)

theorem base3 (h : Rows v) : v 3 3 = 0 := by
  linear_combination (norm := module)
      (295619/144585:ℚ) • (test0 h) +
      (26804128/3903795:ℚ) • (test1 h) +
      (-1183232/37179:ℚ) • (test2 h) +
      (-44944384/780759:ℚ) • (test3 h) +
      (22566400/260253:ℚ) • (test4 h)

theorem base4 (h : Rows v) : v 4 2 = 0 := by
  linear_combination (norm := module)
      (-114379/28917:ℚ) • (test0 h) +
      (-10693280/780759:ℚ) • (test1 h) +
      (2831360/37179:ℚ) • (test2 h) +
      (88468480/780759:ℚ) • (test3 h) +
      (-63510016/260253:ℚ) • (test4 h)

end Block1
end FourEnds
end
