import QuadStep

/-! Exact reduction in the binary degree class 3 modulo five. -/
noncomputable section
namespace FourEnds
namespace Block3
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {v : ℕ → ℕ → V}

set_option maxHeartbeats 1600000

theorem r6_2 (h : Rows v) : v 6 2 =
      (19/136:ℚ) • v 1 2 +
      (-15/136:ℚ) • v 2 1 := by
  have hyp := left_eq h 1 1 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r5_3 (h : Rows v) : v 5 3 =
      (9/136:ℚ) • v 0 3 +
      (-25/136:ℚ) • v 1 2 := by
  have hyp := left_eq h 0 2 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r10_3 (h : Rows v) : v 10 3 =
      (147/4352:ℚ) • v 0 3 +
      (-125/2176:ℚ) • v 1 2 +
      (-125/4352:ℚ) • v 2 1 := by
  have hyp := left_eq h 5 2 (by decide)
  norm_num [scale] at hyp
  rw [r6_2 h, r5_3 h] at hyp
  linear_combination (norm := module) hyp

theorem r9_4 (h : Rows v) : v 9 4 =
      (45/4352:ℚ) • v 0 3 +
      (-125/4352:ℚ) • v 1 2 +
      (13/32:ℚ) • v 4 4 := by
  have hyp := left_eq h 4 3 (by decide)
  norm_num [scale] at hyp
  rw [r5_3 h] at hyp
  linear_combination (norm := module) hyp

theorem r14_4 (h : Rows v) : v 14 4 =
      (6555/121856:ℚ) • v 0 3 +
      (-26125/243712:ℚ) • v 1 2 +
      (-8125/243712:ℚ) • v 2 1 +
      (1027/1792:ℚ) • v 4 4 := by
  have hyp := left_eq h 9 3 (by decide)
  norm_num [scale] at hyp
  rw [r10_3 h, r9_4 h] at hyp
  linear_combination (norm := module) hyp

theorem r3_5 (h : Rows v) : v 3 5 =
      (25/2176:ℚ) • v 2 1 +
      (-9/2176:ℚ) • v 3 0 := by
  have hyp := right_eq h 2 0 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r8_5 (h : Rows v) : v 8 5 =
      (725/208896:ℚ) • v 2 1 +
      (-87/69632:ℚ) • v 3 0 +
      (5/96:ℚ) • v 4 4 := by
  have hyp := left_eq h 3 4 (by decide)
  norm_num [scale] at hyp
  rw [r3_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r2_6 (h : Rows v) : v 2 6 =
      (15/2176:ℚ) • v 1 2 +
      (-19/2176:ℚ) • v 2 1 := by
  have hyp := right_eq h 1 1 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r7_6 (h : Rows v) : v 7 6 =
      (95/69632:ℚ) • v 1 2 +
      (-81/34816:ℚ) • v 2 1 +
      (15/69632:ℚ) • v 3 0 := by
  have hyp := left_eq h 2 5 (by decide)
  norm_num [scale] at hyp
  rw [r3_5 h, r2_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r12_6 (h : Rows v) : v 12 6 =
      (5605/3899392:ℚ) • v 1 2 +
      (1317/3899392:ℚ) • v 2 1 +
      (-1515/1949696:ℚ) • v 3 0 +
      (75/1792:ℚ) • v 4 4 := by
  have hyp := left_eq h 7 5 (by decide)
  norm_num [scale] at hyp
  rw [r8_5 h, r7_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r1_7 (h : Rows v) : v 1 7 =
      (5/2176:ℚ) • v 0 3 +
      (-29/2176:ℚ) • v 1 2 := by
  have hyp := right_eq h 0 2 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r6_7 (h : Rows v) : v 6 7 =
      (15/69632:ℚ) • v 0 3 +
      (-81/34816:ℚ) • v 1 2 +
      (95/69632:ℚ) • v 2 1 := by
  have hyp := left_eq h 1 6 (by decide)
  norm_num [scale] at hyp
  rw [r2_6 h, r1_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r0_8 (h : Rows v) : v 0 8 =
      (1/16:ℚ) • v 0 3 +
      (5/16:ℚ) • v 4 4 := by
  have hyp := pure_right h 3 (by decide)
  norm_num at hyp
  linear_combination (norm := module) hyp

theorem r5_8 (h : Rows v) : v 5 8 =
      (-87/69632:ℚ) • v 0 3 +
      (725/208896:ℚ) • v 1 2 +
      (-5/1536:ℚ) • v 4 4 := by
  have hyp := left_eq h 0 7 (by decide)
  norm_num [scale] at hyp
  rw [r1_7 h, r0_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r10_8 (h : Rows v) : v 10 8 =
      (-1509/1949696:ℚ) • v 0 3 +
      (5375/3899392:ℚ) • v 1 2 +
      (2375/3899392:ℚ) • v 2 1 +
      (-65/28672:ℚ) • v 4 4 := by
  have hyp := left_eq h 5 7 (by decide)
  norm_num [scale] at hyp
  rw [r6_7 h, r5_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r4_9 (h : Rows v) : v 4 9 =
      (-125/1114112:ℚ) • v 2 1 +
      (45/1114112:ℚ) • v 3 0 +
      (-13/512:ℚ) • v 4 4 := by
  have hyp := right_eq h 3 4 (by decide)
  norm_num [scale] at hyp
  rw [r3_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r3_10 (h : Rows v) : v 3 10 =
      (-125/1114112:ℚ) • v 1 2 +
      (-125/557056:ℚ) • v 2 1 +
      (147/1114112:ℚ) • v 3 0 := by
  have hyp := right_eq h 2 5 (by decide)
  norm_num [scale] at hyp
  rw [r3_5 h, r2_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r8_10 (h : Rows v) : v 8 10 =
      (-2375/62390272:ℚ) • v 1 2 +
      (-5375/62390272:ℚ) • v 2 1 +
      (1509/31195136:ℚ) • v 3 0 +
      (-65/28672:ℚ) • v 4 4 := by
  have hyp := left_eq h 3 9 (by decide)
  norm_num [scale] at hyp
  rw [r4_9 h, r3_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r2_11 (h : Rows v) : v 2 11 =
      (-175/3342336:ℚ) • v 0 3 +
      (65/1671168:ℚ) • v 1 2 +
      (1121/3342336:ℚ) • v 2 1 := by
  have hyp := right_eq h 1 6 (by decide)
  norm_num [scale] at hyp
  rw [r2_6 h, r1_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r1_12 (h : Rows v) : v 1 12 =
      (-2155/1114112:ℚ) • v 0 3 +
      (667/1114112:ℚ) • v 1 2 +
      (-75/8192:ℚ) • v 4 4 := by
  have hyp := right_eq h 0 7 (by decide)
  norm_num [scale] at hyp
  rw [r1_7 h, r0_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r6_12 (h : Rows v) : v 6 12 =
      (1515/31195136:ℚ) • v 0 3 +
      (-1317/62390272:ℚ) • v 1 2 +
      (-5605/62390272:ℚ) • v 2 1 +
      (75/458752:ℚ) • v 4 4 := by
  have hyp := left_eq h 1 11 (by decide)
  norm_num [scale] at hyp
  rw [r2_11 h, r1_12 h] at hyp
  linear_combination (norm := module) hyp

theorem test0 (h : Rows v) :
      (-123/15232:ℚ) • v 0 3 +
      (789/121856:ℚ) • v 1 2 +
      (327/17408:ℚ) • v 2 1 +
      (3/60928:ℚ) • v 3 0 +
      (69/224:ℚ) • v 4 4 = 0 := by
  have hyp := h.test 2 0 (by decide)
  norm_num at hyp
  rw [r14_4 h, r12_6 h, r10_8 h, r8_10 h, r6_12 h] at hyp
  linear_combination (norm := module) hyp

theorem r13_5 (h : Rows v) : v 13 5 =
      (2475/243712:ℚ) • v 0 3 +
      (-6875/243712:ℚ) • v 1 2 +
      (16675/3899392:ℚ) • v 2 1 +
      (-6003/3899392:ℚ) • v 3 0 +
      (415/896:ℚ) • v 4 4 := by
  have hyp := left_eq h 8 4 (by decide)
  norm_num [scale] at hyp
  rw [r9_4 h, r8_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r11_7 (h : Rows v) : v 11 7 =
      (105/557056:ℚ) • v 0 3 +
      (-659/557056:ℚ) • v 1 2 +
      (-145/557056:ℚ) • v 2 1 +
      (75/557056:ℚ) • v 3 0 := by
  have hyp := left_eq h 6 6 (by decide)
  norm_num [scale] at hyp
  rw [r7_6 h, r6_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r9_9 (h : Rows v) : v 9 9 =
      (-1305/3899392:ℚ) • v 0 3 +
      (3625/3899392:ℚ) • v 1 2 +
      (-3625/62390272:ℚ) • v 2 1 +
      (1305/62390272:ℚ) • v 3 0 +
      (-201/14336:ℚ) • v 4 4 := by
  have hyp := left_eq h 4 8 (by decide)
  norm_num [scale] at hyp
  rw [r5_8 h, r4_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r7_11 (h : Rows v) : v 7 11 =
      (-75/8912896:ℚ) • v 0 3 +
      (145/8912896:ℚ) • v 1 2 +
      (659/8912896:ℚ) • v 2 1 +
      (-105/8912896:ℚ) • v 3 0 := by
  have hyp := left_eq h 2 10 (by decide)
  norm_num [scale] at hyp
  rw [r3_10 h, r2_11 h] at hyp
  linear_combination (norm := module) hyp

theorem r0_13 (h : Rows v) : v 0 13 =
      (1/256:ℚ) • v 0 3 +
      (-625/17825792:ℚ) • v 2 1 +
      (225/17825792:ℚ) • v 3 0 +
      (95/8192:ℚ) • v 4 4 := by
  have hyp := pure_right h 8 (by decide)
  norm_num at hyp
  rw [r0_8 h, r4_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r5_13 (h : Rows v) : v 5 13 =
      (6003/62390272:ℚ) • v 0 3 +
      (-16675/62390272:ℚ) • v 1 2 +
      (6875/998244352:ℚ) • v 2 1 +
      (-2475/998244352:ℚ) • v 3 0 +
      (415/229376:ℚ) • v 4 4 := by
  have hyp := left_eq h 0 12 (by decide)
  norm_num [scale] at hyp
  rw [r1_12 h, r0_13 h] at hyp
  linear_combination (norm := module) hyp

theorem test1 (h : Rows v) :
      (219/121856:ℚ) • v 0 3 +
      (899/121856:ℚ) • v 1 2 +
      (-6971/487424:ℚ) • v 2 1 +
      (339/487424:ℚ) • v 3 0 +
      (-47/112:ℚ) • v 4 4 = 0 := by
  have hyp := h.test 1 1 (by decide)
  norm_num at hyp
  rw [r13_5 h, r11_7 h, r9_9 h, r7_11 h, r5_13 h] at hyp
  linear_combination (norm := module) hyp

theorem r4_14 (h : Rows v) : v 4 14 =
      (8125/998244352:ℚ) • v 1 2 +
      (26125/998244352:ℚ) • v 2 1 +
      (-6555/499122176:ℚ) • v 3 0 +
      (1027/458752:ℚ) • v 4 4 := by
  have hyp := right_eq h 3 9 (by decide)
  norm_num [scale] at hyp
  rw [r4_9 h, r3_10 h] at hyp
  linear_combination (norm := module) hyp

theorem test2 (h : Rows v) :
      (-3/60928:ℚ) • v 0 3 +
      (-8181/487424:ℚ) • v 1 2 +
      (837/69632:ℚ) • v 2 1 +
      (123/243712:ℚ) • v 3 0 +
      (351/896:ℚ) • v 4 4 = 0 := by
  have hyp := h.test 0 2 (by decide)
  norm_num at hyp
  rw [r12_6 h, r10_8 h, r8_10 h, r6_12 h, r4_14 h] at hyp
  linear_combination (norm := module) hyp

theorem r7_1 (h : Rows v) : v 7 1 =
      (29/136:ℚ) • v 2 1 +
      (-5/136:ℚ) • v 3 0 := by
  have hyp := left_eq h 2 0 (by decide)
  norm_num [scale] at hyp
  linear_combination (norm := module) hyp

theorem r11_2 (h : Rows v) : v 11 2 =
      (1121/13056:ℚ) • v 1 2 +
      (65/6528:ℚ) • v 2 1 +
      (-175/13056:ℚ) • v 3 0 := by
  have hyp := left_eq h 6 1 (by decide)
  norm_num [scale] at hyp
  rw [r7_1 h, r6_2 h] at hyp
  linear_combination (norm := module) hyp

theorem r15_3 (h : Rows v) : v 15 3 =
      (1869/34816:ℚ) • v 0 3 +
      (825/34816:ℚ) • v 1 2 +
      (-1125/34816:ℚ) • v 2 1 +
      (-625/34816:ℚ) • v 3 0 := by
  have hyp := left_eq h 10 2 (by decide)
  norm_num [scale] at hyp
  rw [r11_2 h, r10_3 h] at hyp
  linear_combination (norm := module) hyp

theorem r19_4 (h : Rows v) : v 19 4 =
      (437805/557056:ℚ) • v 0 3 +
      (-174625/278528:ℚ) • v 1 2 +
      (-66875/139264:ℚ) • v 2 1 +
      (-71875/557056:ℚ) • v 3 0 +
      (17459/4096:ℚ) • v 4 4 := by
  have hyp := left_eq h 14 3 (by decide)
  norm_num [scale] at hyp
  rw [r15_3 h, r14_4 h] at hyp
  linear_combination (norm := module) hyp

theorem r17_6 (h : Rows v) : v 17 6 =
      (235125/3899392:ℚ) • v 0 3 +
      (-582065/3670016:ℚ) • v 1 2 +
      (428627/15597568:ℚ) • v 2 1 +
      (-870255/62390272:ℚ) • v 3 0 +
      (12325/4096:ℚ) • v 4 4 := by
  have hyp := left_eq h 12 5 (by decide)
  norm_num [scale] at hyp
  rw [r13_5 h, r12_6 h] at hyp
  linear_combination (norm := module) hyp

theorem r15_8 (h : Rows v) : v 15 8 =
      (-183297/62390272:ℚ) • v 0 3 +
      (39325/31195136:ℚ) • v 1 2 +
      (27875/15597568:ℚ) • v 2 1 +
      (5625/8912896:ℚ) • v 3 0 +
      (-5135/458752:ℚ) • v 4 4 := by
  have hyp := left_eq h 10 7 (by decide)
  norm_num [scale] at hyp
  rw [r11_7 h, r10_8 h] at hyp
  linear_combination (norm := module) hyp

theorem r13_10 (h : Rows v) : v 13 10 =
      (-71775/62390272:ℚ) • v 0 3 +
      (3049875/998244352:ℚ) • v 1 2 +
      (-129125/249561088:ℚ) • v 2 1 +
      (35691/142606336:ℚ) • v 3 0 +
      (-25945/458752:ℚ) • v 4 4 := by
  have hyp := left_eq h 8 9 (by decide)
  norm_num [scale] at hyp
  rw [r9_9 h, r8_10 h] at hyp
  linear_combination (norm := module) hyp

theorem r11_12 (h : Rows v) : v 11 12 =
      (99795/998244352:ℚ) • v 0 3 +
      (-7919/499122176:ℚ) • v 1 2 +
      (-14285/249561088:ℚ) • v 2 1 +
      (-3675/142606336:ℚ) • v 3 0 +
      (2925/7340032:ℚ) • v 4 4 := by
  have hyp := left_eq h 6 11 (by decide)
  norm_num [scale] at hyp
  rw [r7_11 h, r6_12 h] at hyp
  linear_combination (norm := module) hyp

theorem test3 (h : Rows v) :
      (-68619/487424:ℚ) • v 0 3 +
      (2428271/1949696:ℚ) • v 1 2 +
      (-307331/487424:ℚ) • v 2 1 +
      (163909/1949696:ℚ) • v 3 0 +
      (-108869/3584:ℚ) • v 4 4 = 0 := by
  have hyp := h.test 7 0 (by decide)
  norm_num at hyp
  rw [r19_4 h, r17_6 h, r15_8 h, r13_10 h, r11_12 h] at hyp
  linear_combination (norm := module) hyp

theorem r18_5 (h : Rows v) : v 18 5 =
      (1646325/3899392:ℚ) • v 0 3 +
      (-873125/974848:ℚ) • v 1 2 +
      (-696025/3670016:ℚ) • v 2 1 +
      (-654327/62390272:ℚ) • v 3 0 +
      (198305/28672:ℚ) • v 4 4 := by
  have hyp := left_eq h 13 4 (by decide)
  norm_num [scale] at hyp
  rw [r14_4 h, r13_5 h] at hyp
  linear_combination (norm := module) hyp

theorem r16_7 (h : Rows v) : v 16 7 =
      (9345/8912896:ℚ) • v 0 3 +
      (16467/15597568:ℚ) • v 1 2 +
      (10805/31195136:ℚ) • v 2 1 +
      (-210825/62390272:ℚ) • v 3 0 +
      (6375/28672:ℚ) • v 4 4 := by
  have hyp := left_eq h 11 6 (by decide)
  norm_num [scale] at hyp
  rw [r12_6 h, r11_7 h] at hyp
  linear_combination (norm := module) hyp

theorem r14_9 (h : Rows v) : v 14 9 =
      (-286215/62390272:ℚ) • v 0 3 +
      (149875/15597568:ℚ) • v 1 2 +
      (317125/142606336:ℚ) • v 2 1 +
      (90045/998244352:ℚ) • v 3 0 +
      (-31963/458752:ℚ) • v 4 4 := by
  have hyp := left_eq h 9 8 (by decide)
  norm_num [scale] at hyp
  rw [r10_8 h, r9_9 h] at hyp
  linear_combination (norm := module) hyp

theorem r12_11 (h : Rows v) : v 12 11 =
      (-3675/142606336:ℚ) • v 0 3 +
      (-14285/249561088:ℚ) • v 1 2 +
      (-7919/499122176:ℚ) • v 2 1 +
      (99795/998244352:ℚ) • v 3 0 +
      (-2925/458752:ℚ) • v 4 4 := by
  have hyp := left_eq h 7 10 (by decide)
  norm_num [scale] at hyp
  rw [r8_10 h, r7_11 h] at hyp
  linear_combination (norm := module) hyp

theorem r10_13 (h : Rows v) : v 10 13 =
      (35691/142606336:ℚ) • v 0 3 +
      (-129125/249561088:ℚ) • v 1 2 +
      (-2042625/15971909632:ℚ) • v 2 1 +
      (-71775/15971909632:ℚ) • v 3 0 +
      (25945/7340032:ℚ) • v 4 4 := by
  have hyp := left_eq h 5 12 (by decide)
  norm_num [scale] at hyp
  rw [r6_12 h, r5_13 h] at hyp
  linear_combination (norm := module) hyp

theorem test4 (h : Rows v) :
      (69591/1949696:ℚ) • v 0 3 +
      (-7513/69632:ℚ) • v 1 2 +
      (-81019/7798784:ℚ) • v 2 1 +
      (198831/7798784:ℚ) • v 3 0 +
      (-2841/3584:ℚ) • v 4 4 = 0 := by
  have hyp := h.test 6 1 (by decide)
  norm_num at hyp
  rw [r18_5 h, r16_7 h, r14_9 h, r12_11 h, r10_13 h] at hyp
  linear_combination (norm := module) hyp

theorem base0 (h : Rows v) : v 0 3 = 0 := by
  linear_combination (norm := module)
      (-929242934/7577955:ℚ) • (test0 h) +
      (-43868795/72171:ℚ) • (test1 h) +
      (-799905184/1515591:ℚ) • (test2 h) +
      (-335536/841995:ℚ) • (test3 h) +
      (178256/6237:ℚ) • (test4 h)

theorem base1 (h : Rows v) : v 1 2 = 0 := by
  linear_combination (norm := module)
      (-377497454/1515591:ℚ) • (test0 h) +
      (-166906463/360855:ℚ) • (test1 h) +
      (217049440/1515591:ℚ) • (test2 h) +
      (1002896/168399:ℚ) • (test3 h) +
      (-26576/2835:ℚ) • (test4 h)

theorem base2 (h : Rows v) : v 2 1 = 0 := by
  linear_combination (norm := module)
      (3590607586/7577955:ℚ) • (test0 h) +
      (27591793/72171:ℚ) • (test1 h) +
      (-1163704096/1515591:ℚ) • (test2 h) +
      (-9654256/841995:ℚ) • (test3 h) +
      (259856/6237:ℚ) • (test4 h)

theorem base3 (h : Rows v) : v 3 0 = 0 := by
  linear_combination (norm := module)
      (-2147462246/1515591:ℚ) • (test0 h) +
      (-670991483/360855:ℚ) • (test1 h) +
      (2962106080/1515591:ℚ) • (test2 h) +
      (6470096/168399:ℚ) • (test3 h) +
      (-206096/2835:ℚ) • (test4 h)

theorem base4 (h : Rows v) : v 4 4 = 0 := by
  linear_combination (norm := module)
      (-35465714/1515591:ℚ) • (test0 h) +
      (-191771/6561:ℚ) • (test1 h) +
      (44959168/1515591:ℚ) • (test2 h) +
      (93872/168399:ℚ) • (test3 h) +
      (-9872/6237:ℚ) • (test4 h)

end Block3
end FourEnds
end
