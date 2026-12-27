module
public import StructureCompetition.Physical45.FiveReductionDual
public import StructureCompetition.Physical45.FiveReducedData
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45 RawPolynomial
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
noncomputable section
def lit (s : Fin 11→K) (l r:Fin 13→K) (p q t:K) : Input→K
 | .shared i => s i | .left i => l i | .right i => r i | .p => p | .q=>q | .half=>1459 | .target=>t
def arm151_1008 : Fin 13→K := ![93,728,87,1544,488,1663,2728,1091,786,1114,2122,2510,2222]
theorem arm151_1008_ok : scaleData 151 (markMod 1008) = arm151_1008 := by rw [mark1008];funext i;fin_cases i <;> decide +kernel
def arm151_1085 : Fin 13→K := ![1229,1963,2415,344,805,2492,909,663,470,1422,2507,2864,2052]
theorem arm151_1085_ok : scaleData 151 (markMod 1085) = arm151_1085 := by rw [mark1085];funext i;fin_cases i <;> decide +kernel
def arm151_1549 : Fin 13→K := ![460,505,1473,1854,2470,385,892,2662,1913,361,1910,1171,2516]
theorem arm151_1549_ok : scaleData 151 (markMod 1549) = arm151_1549 := by rw [mark1549];funext i;fin_cases i <;> decide +kernel
def arm151_2022 : Fin 13→K := ![2021,1676,1638,2358,842,1559,310,2771,1563,2253,1358,1262,2420]
theorem arm151_2022_ok : scaleData 151 (markMod 2022) = arm151_2022 := by rw [mark2022];funext i;fin_cases i <;> decide +kernel
def arm151_2399 : Fin 13→K := ![120,607,1658,813,1023,913,1176,378,685,844,326,798,2405]
theorem arm151_2399_ok : scaleData 151 (markMod 2399) = arm151_2399 := by rw [mark2399];funext i;fin_cases i <;> decide +kernel
def arm473_1008 : Fin 13→K := ![93,728,87,2132,1490,2381,2906,1091,786,1114,2122,1758,438]
theorem arm473_1008_ok : scaleData 473 (markMod 1008) = arm473_1008 := by rw [mark1008];funext i;fin_cases i <;> decide +kernel
def arm473_1085 : Fin 13→K := ![1229,1963,2415,2198,1633,37,2831,663,470,1422,2507,1476,2203]
theorem arm473_1085_ok : scaleData 473 (markMod 1085) = arm473_1085 := by rw [mark1085];funext i;fin_cases i <;> decide +kernel
def arm473_1549 : Fin 13→K := ![460,505,1473,1094,10,1751,1549,2662,1913,361,1910,1292,131]
theorem arm473_1549_ok : scaleData 473 (markMod 1549) = arm473_1549 := by rw [mark1549];funext i;fin_cases i <;> decide +kernel
def arm473_2022 : Fin 13→K := ![2021,1676,1638,1533,1208,29,728,2771,1563,2253,1358,2060,2672]
theorem arm473_2022_ok : scaleData 473 (markMod 2022) = arm473_2022 := by rw [mark2022];funext i;fin_cases i <;> decide +kernel
def arm473_2399 : Fin 13→K := ![120,607,1658,2566,75,902,1689,378,685,844,326,452,1884]
theorem arm473_2399_ok : scaleData 473 (markMod 2399) = arm473_2399 := by rw [mark2399];funext i;fin_cases i <;> decide +kernel
def arm2293_1008 : Fin 13→K := ![93,728,87,2158,939,1790,200,1091,786,1114,2122,1566,257]
theorem arm2293_1008_ok : scaleData 2293 (markMod 1008) = arm2293_1008 := by rw [mark1008];funext i;fin_cases i <;> decide +kernel
def arm2293_1085 : Fin 13→K := ![1229,1963,2415,375,479,388,2094,663,470,1422,2507,1494,1579]
theorem arm2293_1085_ok : scaleData 2293 (markMod 1085) = arm2293_1085 := by rw [mark1085];funext i;fin_cases i <;> decide +kernel
def arm2293_1549 : Fin 13→K := ![460,505,1473,2886,437,781,476,2662,1913,361,1910,454,270]
theorem arm2293_1549_ok : scaleData 2293 (markMod 1549) = arm2293_1549 := by rw [mark1549];funext i;fin_cases i <;> decide +kernel
def arm2293_2022 : Fin 13→K := ![2021,1676,1638,1943,867,1329,1879,2771,1563,2253,1358,2512,742]
theorem arm2293_2022_ok : scaleData 2293 (markMod 2022) = arm2293_2022 := by rw [mark2022];funext i;fin_cases i <;> decide +kernel
def arm2293_2399 : Fin 13→K := ![120,607,1658,2455,1819,1102,52,378,685,844,326,1667,1545]
theorem arm2293_2399_ok : scaleData 2293 (markMod 2399) = arm2293_2399 := by rw [mark2399];funext i;fin_cases i <;> decide +kernel
def lit151_1008_1085 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_1008 arm151_1085 1008 1085 (targetAt i)
theorem lit151_1008_1085_ok (i:Fin 39) : residueInputs 151 1008 1085 i = lit151_1008_1085 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_1008_ok j
 | right j => exact congrFun arm151_1085_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_1008_1549 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_1008 arm151_1549 1008 1549 (targetAt i)
theorem lit151_1008_1549_ok (i:Fin 39) : residueInputs 151 1008 1549 i = lit151_1008_1549 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_1008_ok j
 | right j => exact congrFun arm151_1549_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_1008_2022 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_1008 arm151_2022 1008 2022 (targetAt i)
theorem lit151_1008_2022_ok (i:Fin 39) : residueInputs 151 1008 2022 i = lit151_1008_2022 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_1008_ok j
 | right j => exact congrFun arm151_2022_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_1008_2399 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_1008 arm151_2399 1008 2399 (targetAt i)
theorem lit151_1008_2399_ok (i:Fin 39) : residueInputs 151 1008 2399 i = lit151_1008_2399 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_1008_ok j
 | right j => exact congrFun arm151_2399_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_1085_1008 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_1085 arm151_1008 1085 1008 (targetAt i)
theorem lit151_1085_1008_ok (i:Fin 39) : residueInputs 151 1085 1008 i = lit151_1085_1008 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_1085_ok j
 | right j => exact congrFun arm151_1008_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_1085_1549 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_1085 arm151_1549 1085 1549 (targetAt i)
theorem lit151_1085_1549_ok (i:Fin 39) : residueInputs 151 1085 1549 i = lit151_1085_1549 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_1085_ok j
 | right j => exact congrFun arm151_1549_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_1085_2022 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_1085 arm151_2022 1085 2022 (targetAt i)
theorem lit151_1085_2022_ok (i:Fin 39) : residueInputs 151 1085 2022 i = lit151_1085_2022 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_1085_ok j
 | right j => exact congrFun arm151_2022_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_1085_2399 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_1085 arm151_2399 1085 2399 (targetAt i)
theorem lit151_1085_2399_ok (i:Fin 39) : residueInputs 151 1085 2399 i = lit151_1085_2399 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_1085_ok j
 | right j => exact congrFun arm151_2399_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_1549_1008 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_1549 arm151_1008 1549 1008 (targetAt i)
theorem lit151_1549_1008_ok (i:Fin 39) : residueInputs 151 1549 1008 i = lit151_1549_1008 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_1549_ok j
 | right j => exact congrFun arm151_1008_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_1549_1085 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_1549 arm151_1085 1549 1085 (targetAt i)
theorem lit151_1549_1085_ok (i:Fin 39) : residueInputs 151 1549 1085 i = lit151_1549_1085 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_1549_ok j
 | right j => exact congrFun arm151_1085_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_1549_2022 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_1549 arm151_2022 1549 2022 (targetAt i)
theorem lit151_1549_2022_ok (i:Fin 39) : residueInputs 151 1549 2022 i = lit151_1549_2022 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_1549_ok j
 | right j => exact congrFun arm151_2022_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_1549_2399 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_1549 arm151_2399 1549 2399 (targetAt i)
theorem lit151_1549_2399_ok (i:Fin 39) : residueInputs 151 1549 2399 i = lit151_1549_2399 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_1549_ok j
 | right j => exact congrFun arm151_2399_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_2022_1008 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_2022 arm151_1008 2022 1008 (targetAt i)
theorem lit151_2022_1008_ok (i:Fin 39) : residueInputs 151 2022 1008 i = lit151_2022_1008 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_2022_ok j
 | right j => exact congrFun arm151_1008_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_2022_1085 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_2022 arm151_1085 2022 1085 (targetAt i)
theorem lit151_2022_1085_ok (i:Fin 39) : residueInputs 151 2022 1085 i = lit151_2022_1085 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_2022_ok j
 | right j => exact congrFun arm151_1085_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_2022_1549 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_2022 arm151_1549 2022 1549 (targetAt i)
theorem lit151_2022_1549_ok (i:Fin 39) : residueInputs 151 2022 1549 i = lit151_2022_1549 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_2022_ok j
 | right j => exact congrFun arm151_1549_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_2022_2399 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_2022 arm151_2399 2022 2399 (targetAt i)
theorem lit151_2022_2399_ok (i:Fin 39) : residueInputs 151 2022 2399 i = lit151_2022_2399 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_2022_ok j
 | right j => exact congrFun arm151_2399_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_2399_1008 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_2399 arm151_1008 2399 1008 (targetAt i)
theorem lit151_2399_1008_ok (i:Fin 39) : residueInputs 151 2399 1008 i = lit151_2399_1008 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_2399_ok j
 | right j => exact congrFun arm151_1008_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_2399_1085 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_2399 arm151_1085 2399 1085 (targetAt i)
theorem lit151_2399_1085_ok (i:Fin 39) : residueInputs 151 2399 1085 i = lit151_2399_1085 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_2399_ok j
 | right j => exact congrFun arm151_1085_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_2399_1549 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_2399 arm151_1549 2399 1549 (targetAt i)
theorem lit151_2399_1549_ok (i:Fin 39) : residueInputs 151 2399 1549 i = lit151_2399_1549 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_2399_ok j
 | right j => exact congrFun arm151_1549_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit151_2399_2022 (i:Fin 39) := lit ![151,922,1460,531,2740,1762,402,299,2916,2912,3] arm151_2399 arm151_2022 2399 2022 (targetAt i)
theorem lit151_2399_2022_ok (i:Fin 39) : residueInputs 151 2399 2022 i = lit151_2399_2022 i := by
 funext x;cases x with
 | shared j => exact congrFun shared151 j
 | left j => exact congrFun arm151_2399_ok j
 | right j => exact congrFun arm151_2022_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_1008_1085 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_1008 arm473_1085 1008 1085 (targetAt i)
theorem lit473_1008_1085_ok (i:Fin 39) : residueInputs 473 1008 1085 i = lit473_1008_1085 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_1008_ok j
 | right j => exact congrFun arm473_1085_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_1008_1549 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_1008 arm473_1549 1008 1549 (targetAt i)
theorem lit473_1008_1549_ok (i:Fin 39) : residueInputs 473 1008 1549 i = lit473_1008_1549 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_1008_ok j
 | right j => exact congrFun arm473_1549_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_1008_2022 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_1008 arm473_2022 1008 2022 (targetAt i)
theorem lit473_1008_2022_ok (i:Fin 39) : residueInputs 473 1008 2022 i = lit473_1008_2022 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_1008_ok j
 | right j => exact congrFun arm473_2022_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_1008_2399 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_1008 arm473_2399 1008 2399 (targetAt i)
theorem lit473_1008_2399_ok (i:Fin 39) : residueInputs 473 1008 2399 i = lit473_1008_2399 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_1008_ok j
 | right j => exact congrFun arm473_2399_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_1085_1008 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_1085 arm473_1008 1085 1008 (targetAt i)
theorem lit473_1085_1008_ok (i:Fin 39) : residueInputs 473 1085 1008 i = lit473_1085_1008 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_1085_ok j
 | right j => exact congrFun arm473_1008_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_1085_1549 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_1085 arm473_1549 1085 1549 (targetAt i)
theorem lit473_1085_1549_ok (i:Fin 39) : residueInputs 473 1085 1549 i = lit473_1085_1549 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_1085_ok j
 | right j => exact congrFun arm473_1549_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_1085_2022 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_1085 arm473_2022 1085 2022 (targetAt i)
theorem lit473_1085_2022_ok (i:Fin 39) : residueInputs 473 1085 2022 i = lit473_1085_2022 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_1085_ok j
 | right j => exact congrFun arm473_2022_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_1085_2399 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_1085 arm473_2399 1085 2399 (targetAt i)
theorem lit473_1085_2399_ok (i:Fin 39) : residueInputs 473 1085 2399 i = lit473_1085_2399 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_1085_ok j
 | right j => exact congrFun arm473_2399_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_1549_1008 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_1549 arm473_1008 1549 1008 (targetAt i)
theorem lit473_1549_1008_ok (i:Fin 39) : residueInputs 473 1549 1008 i = lit473_1549_1008 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_1549_ok j
 | right j => exact congrFun arm473_1008_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_1549_1085 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_1549 arm473_1085 1549 1085 (targetAt i)
theorem lit473_1549_1085_ok (i:Fin 39) : residueInputs 473 1549 1085 i = lit473_1549_1085 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_1549_ok j
 | right j => exact congrFun arm473_1085_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_1549_2022 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_1549 arm473_2022 1549 2022 (targetAt i)
theorem lit473_1549_2022_ok (i:Fin 39) : residueInputs 473 1549 2022 i = lit473_1549_2022 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_1549_ok j
 | right j => exact congrFun arm473_2022_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_1549_2399 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_1549 arm473_2399 1549 2399 (targetAt i)
theorem lit473_1549_2399_ok (i:Fin 39) : residueInputs 473 1549 2399 i = lit473_1549_2399 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_1549_ok j
 | right j => exact congrFun arm473_2399_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_2022_1008 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_2022 arm473_1008 2022 1008 (targetAt i)
theorem lit473_2022_1008_ok (i:Fin 39) : residueInputs 473 2022 1008 i = lit473_2022_1008 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_2022_ok j
 | right j => exact congrFun arm473_1008_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_2022_1085 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_2022 arm473_1085 2022 1085 (targetAt i)
theorem lit473_2022_1085_ok (i:Fin 39) : residueInputs 473 2022 1085 i = lit473_2022_1085 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_2022_ok j
 | right j => exact congrFun arm473_1085_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_2022_1549 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_2022 arm473_1549 2022 1549 (targetAt i)
theorem lit473_2022_1549_ok (i:Fin 39) : residueInputs 473 2022 1549 i = lit473_2022_1549 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_2022_ok j
 | right j => exact congrFun arm473_1549_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_2022_2399 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_2022 arm473_2399 2022 2399 (targetAt i)
theorem lit473_2022_2399_ok (i:Fin 39) : residueInputs 473 2022 2399 i = lit473_2022_2399 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_2022_ok j
 | right j => exact congrFun arm473_2399_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_2399_1008 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_2399 arm473_1008 2399 1008 (targetAt i)
theorem lit473_2399_1008_ok (i:Fin 39) : residueInputs 473 2399 1008 i = lit473_2399_1008 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_2399_ok j
 | right j => exact congrFun arm473_1008_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_2399_1085 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_2399 arm473_1085 2399 1085 (targetAt i)
theorem lit473_2399_1085_ok (i:Fin 39) : residueInputs 473 2399 1085 i = lit473_2399_1085 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_2399_ok j
 | right j => exact congrFun arm473_1085_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_2399_1549 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_2399 arm473_1549 2399 1549 (targetAt i)
theorem lit473_2399_1549_ok (i:Fin 39) : residueInputs 473 2399 1549 i = lit473_2399_1549 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_2399_ok j
 | right j => exact congrFun arm473_1549_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit473_2399_2022 (i:Fin 39) := lit ![473,1787,2545,2809,36,581,402,299,2916,2912,3] arm473_2399 arm473_2022 2399 2022 (targetAt i)
theorem lit473_2399_2022_ok (i:Fin 39) : residueInputs 473 2399 2022 i = lit473_2399_2022 i := by
 funext x;cases x with
 | shared j => exact congrFun shared473 j
 | left j => exact congrFun arm473_2399_ok j
 | right j => exact congrFun arm473_2022_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_1008_1085 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_1008 arm2293_1085 1008 1085 (targetAt i)
theorem lit2293_1008_1085_ok (i:Fin 39) : residueInputs 2293 1008 1085 i = lit2293_1008_1085 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_1008_ok j
 | right j => exact congrFun arm2293_1085_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_1008_1549 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_1008 arm2293_1549 1008 1549 (targetAt i)
theorem lit2293_1008_1549_ok (i:Fin 39) : residueInputs 2293 1008 1549 i = lit2293_1008_1549 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_1008_ok j
 | right j => exact congrFun arm2293_1549_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_1008_2022 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_1008 arm2293_2022 1008 2022 (targetAt i)
theorem lit2293_1008_2022_ok (i:Fin 39) : residueInputs 2293 1008 2022 i = lit2293_1008_2022 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_1008_ok j
 | right j => exact congrFun arm2293_2022_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_1008_2399 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_1008 arm2293_2399 1008 2399 (targetAt i)
theorem lit2293_1008_2399_ok (i:Fin 39) : residueInputs 2293 1008 2399 i = lit2293_1008_2399 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_1008_ok j
 | right j => exact congrFun arm2293_2399_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_1085_1008 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_1085 arm2293_1008 1085 1008 (targetAt i)
theorem lit2293_1085_1008_ok (i:Fin 39) : residueInputs 2293 1085 1008 i = lit2293_1085_1008 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_1085_ok j
 | right j => exact congrFun arm2293_1008_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_1085_1549 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_1085 arm2293_1549 1085 1549 (targetAt i)
theorem lit2293_1085_1549_ok (i:Fin 39) : residueInputs 2293 1085 1549 i = lit2293_1085_1549 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_1085_ok j
 | right j => exact congrFun arm2293_1549_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_1085_2022 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_1085 arm2293_2022 1085 2022 (targetAt i)
theorem lit2293_1085_2022_ok (i:Fin 39) : residueInputs 2293 1085 2022 i = lit2293_1085_2022 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_1085_ok j
 | right j => exact congrFun arm2293_2022_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_1085_2399 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_1085 arm2293_2399 1085 2399 (targetAt i)
theorem lit2293_1085_2399_ok (i:Fin 39) : residueInputs 2293 1085 2399 i = lit2293_1085_2399 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_1085_ok j
 | right j => exact congrFun arm2293_2399_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_1549_1008 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_1549 arm2293_1008 1549 1008 (targetAt i)
theorem lit2293_1549_1008_ok (i:Fin 39) : residueInputs 2293 1549 1008 i = lit2293_1549_1008 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_1549_ok j
 | right j => exact congrFun arm2293_1008_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_1549_1085 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_1549 arm2293_1085 1549 1085 (targetAt i)
theorem lit2293_1549_1085_ok (i:Fin 39) : residueInputs 2293 1549 1085 i = lit2293_1549_1085 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_1549_ok j
 | right j => exact congrFun arm2293_1085_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_1549_2022 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_1549 arm2293_2022 1549 2022 (targetAt i)
theorem lit2293_1549_2022_ok (i:Fin 39) : residueInputs 2293 1549 2022 i = lit2293_1549_2022 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_1549_ok j
 | right j => exact congrFun arm2293_2022_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_1549_2399 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_1549 arm2293_2399 1549 2399 (targetAt i)
theorem lit2293_1549_2399_ok (i:Fin 39) : residueInputs 2293 1549 2399 i = lit2293_1549_2399 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_1549_ok j
 | right j => exact congrFun arm2293_2399_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_2022_1008 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_2022 arm2293_1008 2022 1008 (targetAt i)
theorem lit2293_2022_1008_ok (i:Fin 39) : residueInputs 2293 2022 1008 i = lit2293_2022_1008 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_2022_ok j
 | right j => exact congrFun arm2293_1008_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_2022_1085 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_2022 arm2293_1085 2022 1085 (targetAt i)
theorem lit2293_2022_1085_ok (i:Fin 39) : residueInputs 2293 2022 1085 i = lit2293_2022_1085 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_2022_ok j
 | right j => exact congrFun arm2293_1085_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_2022_1549 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_2022 arm2293_1549 2022 1549 (targetAt i)
theorem lit2293_2022_1549_ok (i:Fin 39) : residueInputs 2293 2022 1549 i = lit2293_2022_1549 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_2022_ok j
 | right j => exact congrFun arm2293_1549_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_2022_2399 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_2022 arm2293_2399 2022 2399 (targetAt i)
theorem lit2293_2022_2399_ok (i:Fin 39) : residueInputs 2293 2022 2399 i = lit2293_2022_2399 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_2022_ok j
 | right j => exact congrFun arm2293_2399_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_2399_1008 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_2399 arm2293_1008 2399 1008 (targetAt i)
theorem lit2293_2399_1008_ok (i:Fin 39) : residueInputs 2293 2399 1008 i = lit2293_2399_1008 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_2399_ok j
 | right j => exact congrFun arm2293_1008_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_2399_1085 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_2399 arm2293_1085 2399 1085 (targetAt i)
theorem lit2293_2399_1085_ok (i:Fin 39) : residueInputs 2293 2399 1085 i = lit2293_2399_1085 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_2399_ok j
 | right j => exact congrFun arm2293_1085_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_2399_1549 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_2399 arm2293_1549 2399 1549 (targetAt i)
theorem lit2293_2399_1549_ok (i:Fin 39) : residueInputs 2293 2399 1549 i = lit2293_2399_1549 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_2399_ok j
 | right j => exact congrFun arm2293_1549_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
def lit2293_2399_2022 (i:Fin 39) := lit ![2293,208,1829,2494,141,574,402,299,2916,2912,3] arm2293_2399 arm2293_2022 2399 2022 (targetAt i)
theorem lit2293_2399_2022_ok (i:Fin 39) : residueInputs 2293 2399 2022 i = lit2293_2399_2022 i := by
 funext x;cases x with
 | shared j => exact congrFun shared2293 j
 | left j => exact congrFun arm2293_2399_ok j
 | right j => exact congrFun arm2293_2022_ok j
 | p | q | target => rfl
 | half => change (1/2:K)=1459;decide +kernel
#print axioms lit151_1008_1085_ok
end
end StructureCompetition.Physical45.Radial.FiveReduction
