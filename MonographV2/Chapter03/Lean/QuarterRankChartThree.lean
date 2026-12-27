import QuarterRankHead
namespace MultiplicationBudget.BReflection.QuarterRank
open Polynomial
noncomputable section
-- Generated triangular substitution intentionally attempts some redundant rewrites.
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
variable {E:Type} [Field E] [CharZero E]

def threeSol5 (_z:Source E):E := 0
theorem threeSol5_eq (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=0) (h25:z 25=1) : z 5=threeSol5 z := by
  have H := hz.1 (4:Fin 8)
  change mRow z 4=0 at H
  have H' : mRow z 4=(1:E)*(z 5-threeSol5 z) := by
    simp only [mRow,threeSol5]
    try rw [head_eq21 z hz]
    try dsimp only [head21]
    try rw [head_eq22 z hz]
    try dsimp only [head22]
    try rw [head_eq26 z hz]
    try dsimp only [head26]
    try rw [head_eq27 z hz]
    try dsimp only [head27]
    try rw [head_eq28 z hz]
    try dsimp only [head28]
    try rw [head_eq29 z hz]
    try dsimp only [head29]
    try rw [head_eq30 z hz]
    try dsimp only [head30]
    try rw [h23]
    try rw [h24]
    try rw [h25]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (1:E)≠0))

def threeSol6 (z:Source E):E := -(z 1)*(z 7) + (z 4)*(z 7)
theorem threeSol6_eq (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=0) (h25:z 25=1) : z 6=threeSol6 z := by
  have H := hz.1 (2:Fin 8)
  change mRow z 2=0 at H
  have H' : mRow z 2=(1:E)*(z 6-threeSol6 z) := by
    simp only [mRow,threeSol6]
    try rw [head_eq21 z hz]
    try dsimp only [head21]
    try rw [head_eq22 z hz]
    try dsimp only [head22]
    try rw [head_eq26 z hz]
    try dsimp only [head26]
    try rw [head_eq27 z hz]
    try dsimp only [head27]
    try rw [head_eq28 z hz]
    try dsimp only [head28]
    try rw [head_eq29 z hz]
    try dsimp only [head29]
    try rw [head_eq30 z hz]
    try dsimp only [head30]
    try rw [h23]
    try rw [h24]
    try rw [h25]
    try rw [threeSol5_eq z hz h23 h24 h25]
    try dsimp only [threeSol5]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (1:E)≠0))

def threeSol9 (z:Source E):E := -(z 0)*(z 7) + ((z 1)) ^ 2*(z 7) - (z 1)*(z 4)*(z 7) + (z 3)*(z 7)
theorem threeSol9_eq (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=0) (h25:z 25=1) : z 9=threeSol9 z := by
  have H := hz.1 (1:Fin 8)
  change mRow z 1=0 at H
  have H' : mRow z 1=(1:E)*(z 9-threeSol9 z) := by
    simp only [mRow,threeSol9]
    try rw [head_eq21 z hz]
    try dsimp only [head21]
    try rw [head_eq22 z hz]
    try dsimp only [head22]
    try rw [head_eq26 z hz]
    try dsimp only [head26]
    try rw [head_eq27 z hz]
    try dsimp only [head27]
    try rw [head_eq28 z hz]
    try dsimp only [head28]
    try rw [head_eq29 z hz]
    try dsimp only [head29]
    try rw [head_eq30 z hz]
    try dsimp only [head30]
    try rw [h23]
    try rw [h24]
    try rw [h25]
    try rw [threeSol5_eq z hz h23 h24 h25]
    try dsimp only [threeSol5]
    try rw [threeSol6_eq z hz h23 h24 h25]
    try dsimp only [threeSol6]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (1:E)≠0))

def threeSol18 (z:Source E):E := -(z 13)*(z 7) + (z 15)*(z 7)
theorem threeSol18_eq (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=0) (h25:z 25=1) : z 18=threeSol18 z := by
  have H := hz.2 (2:Fin 7)
  change hRow z 2=0 at H
  have H' : hRow z 2=(1:E)*(z 18-threeSol18 z) := by
    simp only [hRow,threeSol18]
    try rw [head_eq21 z hz]
    try dsimp only [head21]
    try rw [head_eq22 z hz]
    try dsimp only [head22]
    try rw [head_eq26 z hz]
    try dsimp only [head26]
    try rw [head_eq27 z hz]
    try dsimp only [head27]
    try rw [head_eq28 z hz]
    try dsimp only [head28]
    try rw [head_eq29 z hz]
    try dsimp only [head29]
    try rw [head_eq30 z hz]
    try dsimp only [head30]
    try rw [h23]
    try rw [h24]
    try rw [h25]
    try rw [threeSol5_eq z hz h23 h24 h25]
    try dsimp only [threeSol5]
    try rw [threeSol6_eq z hz h23 h24 h25]
    try dsimp only [threeSol6]
    try rw [threeSol9_eq z hz h23 h24 h25]
    try dsimp only [threeSol9]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (1:E)≠0))

def threeSol19 (z:Source E):E := (z 0)*(z 13)*(z 7) - (z 0)*(z 15)*(z 7) + (z 1)*(z 14)*(z 7) - (z 14)*(z 4)*(z 7) + (z 17)*(z 7)
theorem threeSol19_eq (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=0) (h25:z 25=1) : z 19=threeSol19 z := by
  have H := hz.2 (0:Fin 7)
  change hRow z 0=0 at H
  have H' : hRow z 0=(1:E)*(z 19-threeSol19 z) := by
    simp only [hRow,threeSol19]
    try rw [head_eq21 z hz]
    try dsimp only [head21]
    try rw [head_eq22 z hz]
    try dsimp only [head22]
    try rw [head_eq26 z hz]
    try dsimp only [head26]
    try rw [head_eq27 z hz]
    try dsimp only [head27]
    try rw [head_eq28 z hz]
    try dsimp only [head28]
    try rw [head_eq29 z hz]
    try dsimp only [head29]
    try rw [head_eq30 z hz]
    try dsimp only [head30]
    try rw [h23]
    try rw [h24]
    try rw [h25]
    try rw [threeSol5_eq z hz h23 h24 h25]
    try dsimp only [threeSol5]
    try rw [threeSol6_eq z hz h23 h24 h25]
    try dsimp only [threeSol6]
    try rw [threeSol9_eq z hz h23 h24 h25]
    try dsimp only [threeSol9]
    try rw [threeSol18_eq z hz h23 h24 h25]
    try dsimp only [threeSol18]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (1:E)≠0))

def threeResidual1 (z:Source E):E := -2*(z 1)*(z 13)*(z 7) + (z 1)*(z 15)*(z 7) + (z 13)*(z 4)*(z 7) + (z 14)*(z 7) - (z 16)*(z 7)
theorem threeResidual1_zero (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=0) (h25:z 25=1) : threeResidual1 z=0 := by
  have H := hz.2 (1:Fin 7)
  change hRow z 1=0 at H
  have H' : hRow z 1=threeResidual1 z := by
    simp only [hRow,threeResidual1]
    try rw [head_eq21 z hz]
    try dsimp only [head21]
    try rw [head_eq22 z hz]
    try dsimp only [head22]
    try rw [head_eq26 z hz]
    try dsimp only [head26]
    try rw [head_eq27 z hz]
    try dsimp only [head27]
    try rw [head_eq28 z hz]
    try dsimp only [head28]
    try rw [head_eq29 z hz]
    try dsimp only [head29]
    try rw [head_eq30 z hz]
    try dsimp only [head30]
    try rw [h23]
    try rw [h24]
    try rw [h25]
    try rw [threeSol5_eq z hz h23 h24 h25]
    try dsimp only [threeSol5]
    try rw [threeSol6_eq z hz h23 h24 h25]
    try dsimp only [threeSol6]
    try rw [threeSol9_eq z hz h23 h24 h25]
    try dsimp only [threeSol9]
    try rw [threeSol18_eq z hz h23 h24 h25]
    try dsimp only [threeSol18]
    try rw [threeSol19_eq z hz h23 h24 h25]
    try dsimp only [threeSol19]
    ring
  exact H'.symm.trans H

#print axioms threeResidual1_zero
end
end MultiplicationBudget.BReflection.QuarterRank
