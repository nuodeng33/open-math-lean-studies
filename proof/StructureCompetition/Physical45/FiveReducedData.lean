module
public import StructureCompetition.Physical45.FiveReductionMatrix
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
noncomputable section
theorem shared151 : sharedMod 151 = ![151,922,1460,531,2740,1762,402,299,2916,2912,3] := by funext j;fin_cases j <;> decide +kernel
theorem shared473 : sharedMod 473 = ![473,1787,2545,2809,36,581,402,299,2916,2912,3] := by funext j;fin_cases j <;> decide +kernel
theorem shared2293 : sharedMod 2293 = ![2293,208,1829,2494,141,574,402,299,2916,2912,3] := by funext j;fin_cases j <;> decide +kernel
theorem mark1008 : markMod 1008 = ![93,728,87,2792,293,1300,2443,1091,786,1114,2122,2045,1637] := by funext j;fin_cases j <;> decide +kernel
theorem mark1085 : markMod 1085 = ![1229,1963,2415,350,836,1064,1863,663,470,1422,2507,811,2646] := by funext j;fin_cases j <;> decide +kernel
theorem mark1549 : markMod 1549 = ![460,505,1473,360,2547,2262,2839,2662,1913,361,1910,1785,1402] := by funext j;fin_cases j <;> decide +kernel
theorem mark2022 : markMod 2022 = ![2021,1676,1638,1619,1976,1780,1935,2771,1563,2253,1358,2539,50] := by funext j;fin_cases j <;> decide +kernel
theorem mark2399 : markMod 2399 = ![120,607,1658,1319,142,947,1977,378,685,844,326,778,568] := by funext j;fin_cases j <;> decide +kernel
theorem target_exact : targetMod = ![2057,1099,2550,1290,990,1090,46,1850,2287,4] := by funext j;fin_cases j <;> decide +kernel
#print axioms shared151
#print axioms mark2399
#print axioms target_exact
end
end StructureCompetition.Physical45.Radial.FiveReduction
