import QuarterRankHead
namespace MultiplicationBudget.BReflection.QuarterRank
open Polynomial
noncomputable section
-- Generated triangular substitution intentionally attempts some redundant rewrites.
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
variable {E:Type} [Field E] [CharZero E]

def twoSol7 (z:Source E):E := 2*(z 0) - 2*((z 1)) ^ 2 + 2*(z 1)*(z 4) + (z 1)*(z 5) + (z 25)*(z 5) - 2*(z 3) - (z 4)*(z 5)
theorem twoSol7_eq (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=1) : z 7=twoSol7 z := by
  have H := hz.1 (4:Fin 8)
  change mRow z 4=0 at H
  have H' : mRow z 4=(-1:E)*(z 7-twoSol7 z) := by
    simp only [mRow,twoSol7]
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
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (-1:E)≠0))

def twoSol9 (z:Source E):E := -2*((z 0)) ^ 2 + 2*(z 0)*((z 1)) ^ 2 - 2*(z 0)*(z 1)*(z 25) - 3*(z 0)*(z 1)*(z 5) + 2*(z 0)*(z 25)*(z 4) - 3*(z 0)*(z 25)*(z 5) + 4*(z 0)*(z 3) - 2*(z 0)*((z 4)) ^ 2 + 3*(z 0)*(z 4)*(z 5) + 2*((z 1)) ^ 3*(z 25) - 2*((z 1)) ^ 3*(z 4) - 4*((z 1)) ^ 2*(z 25)*(z 4) - 2*((z 1)) ^ 2*(z 25)*(z 5) - 2*((z 1)) ^ 2*(z 3) + 4*((z 1)) ^ 2*((z 4)) ^ 2 + 2*((z 1)) ^ 2*(z 4)*(z 5) - (z 1)*((z 25)) ^ 2*(z 5) + 2*(z 1)*(z 25)*(z 3) + 2*(z 1)*(z 25)*((z 4)) ^ 2 + 5*(z 1)*(z 25)*(z 4)*(z 5) + 3*(z 1)*(z 3)*(z 5) - 2*(z 1)*((z 4)) ^ 3 - 4*(z 1)*((z 4)) ^ 2*(z 5) - (z 1)*(z 6) + (z 2)*(z 5) + ((z 25)) ^ 2*(z 4)*(z 5) - 2*(z 25)*(z 3)*(z 4) + 2*(z 25)*(z 3)*(z 5) - 3*(z 25)*((z 4)) ^ 2*(z 5) - (z 25)*(z 6) - 2*((z 3)) ^ 2 + 2*(z 3)*((z 4)) ^ 2 - 3*(z 3)*(z 4)*(z 5) + 2*((z 4)) ^ 3*(z 5) + (z 4)*(z 6)
theorem twoSol9_eq (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=1) : z 9=twoSol9 z := by
  have H := hz.1 (2:Fin 8)
  change mRow z 2=0 at H
  have H' : mRow z 2=(1:E)*(z 9-twoSol9 z) := by
    simp only [mRow,twoSol9]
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
    try rw [twoSol7_eq z hz h23 h24]
    try dsimp only [twoSol7]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (1:E)≠0))

def twoSol8 (z:Source E):E := -((z 0)) ^ 2*(z 5) + 2*(z 0)*(z 1)*((z 25)) ^ 2 - 2*(z 0)*(z 1)*(z 25)*(z 4) + 2*(z 0)*(z 1)*(z 3) + 2*(z 0)*(z 2) - 2*(z 0)*((z 25)) ^ 2*(z 4) + 2*(z 0)*((z 25)) ^ 2*(z 5) + 2*(z 0)*(z 25)*((z 4)) ^ 2 - 2*(z 0)*(z 25)*(z 4)*(z 5) - 2*(z 0)*(z 3)*(z 4) + 2*(z 0)*(z 3)*(z 5) - (z 0)*(z 6) - 2*((z 1)) ^ 3*((z 25)) ^ 2 + 2*((z 1)) ^ 3*(z 25)*(z 4) - 2*((z 1)) ^ 3*(z 3) - 2*((z 1)) ^ 2*(z 2) + 4*((z 1)) ^ 2*((z 25)) ^ 2*(z 4) + 2*((z 1)) ^ 2*((z 25)) ^ 2*(z 5) - 4*((z 1)) ^ 2*(z 25)*((z 4)) ^ 2 - 2*((z 1)) ^ 2*(z 25)*(z 4)*(z 5) + 4*((z 1)) ^ 2*(z 3)*(z 4) + 2*((z 1)) ^ 2*(z 3)*(z 5) + 2*(z 1)*(z 2)*(z 4) + 3*(z 1)*(z 2)*(z 5) + (z 1)*((z 25)) ^ 3*(z 5) - 2*(z 1)*((z 25)) ^ 2*(z 3) - 2*(z 1)*((z 25)) ^ 2*((z 4)) ^ 2 - 5*(z 1)*((z 25)) ^ 2*(z 4)*(z 5) + 2*(z 1)*(z 25)*(z 3)*(z 4) + (z 1)*(z 25)*(z 3)*(z 5) + 2*(z 1)*(z 25)*((z 4)) ^ 3 + 4*(z 1)*(z 25)*((z 4)) ^ 2*(z 5) - 2*(z 1)*((z 3)) ^ 2 - 2*(z 1)*(z 3)*((z 4)) ^ 2 - 4*(z 1)*(z 3)*(z 4)*(z 5) + (z 2)*(z 25)*(z 5) - 2*(z 2)*(z 3) - 2*(z 2)*(z 4)*(z 5) - ((z 25)) ^ 3*(z 4)*(z 5) + 2*((z 25)) ^ 2*(z 3)*(z 4) - ((z 25)) ^ 2*(z 3)*(z 5) + 3*((z 25)) ^ 2*((z 4)) ^ 2*(z 5) + ((z 25)) ^ 2*(z 6) - 2*(z 25)*(z 3)*((z 4)) ^ 2 - 2*(z 25)*((z 4)) ^ 3*(z 5) - (z 25)*(z 4)*(z 6) + 2*((z 3)) ^ 2*(z 4) - ((z 3)) ^ 2*(z 5) + 2*(z 3)*((z 4)) ^ 2*(z 5) + (z 3)*(z 6)
theorem twoSol8_eq (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=1) : z 8=twoSol8 z := by
  have H := hz.1 (1:Fin 8)
  change mRow z 1=0 at H
  have H' : mRow z 1=(1:E)*(z 8-twoSol8 z) := by
    simp only [mRow,twoSol8]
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
    try rw [twoSol7_eq z hz h23 h24]
    try dsimp only [twoSol7]
    try rw [twoSol9_eq z hz h23 h24]
    try dsimp only [twoSol9]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (1:E)≠0))

def twoSol14 (z:Source E):E := 2*(z 1)*(z 13) - (z 1)*(z 15) - (z 13)*(z 4) + (z 16)
theorem twoSol14_eq (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=1) : z 14=twoSol14 z := by
  have H := hz.2 (4:Fin 7)
  change hRow z 4=0 at H
  have H' : hRow z 4=(2:E)*(z 14-twoSol14 z) := by
    simp only [hRow,twoSol14]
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
    try rw [twoSol7_eq z hz h23 h24]
    try dsimp only [twoSol7]
    try rw [twoSol9_eq z hz h23 h24]
    try dsimp only [twoSol9]
    try rw [twoSol8_eq z hz h23 h24]
    try dsimp only [twoSol8]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (2:E)≠0))

def twoSol18 (z:Source E):E := -2*(z 0)*(z 13) + 2*(z 0)*(z 15) - 4*((z 1)) ^ 2*(z 13) + 2*((z 1)) ^ 2*(z 15) + 6*(z 1)*(z 13)*(z 4) + 2*(z 1)*(z 13)*(z 5) - 2*(z 1)*(z 15)*(z 4) - (z 1)*(z 15)*(z 5) - 2*(z 1)*(z 16) + 2*(z 13)*(z 25)*(z 5) - 2*(z 13)*((z 4)) ^ 2 - 2*(z 13)*(z 4)*(z 5) - (z 15)*(z 25)*(z 5) + (z 15)*(z 4)*(z 5) + 2*(z 16)*(z 4) - 2*(z 17)
theorem twoSol18_eq (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=1) : z 18=twoSol18 z := by
  have H := hz.2 (3:Fin 7)
  change hRow z 3=0 at H
  have H' : hRow z 3=(-1:E)*(z 18-twoSol18 z) := by
    simp only [hRow,twoSol18]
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
    try rw [twoSol7_eq z hz h23 h24]
    try dsimp only [twoSol7]
    try rw [twoSol9_eq z hz h23 h24]
    try dsimp only [twoSol9]
    try rw [twoSol8_eq z hz h23 h24]
    try dsimp only [twoSol8]
    try rw [twoSol14_eq z hz h23 h24]
    try dsimp only [twoSol14]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (-1:E)≠0))

def twoSol19 (z:Source E):E := 2*((z 0)) ^ 2*(z 13) - 2*((z 0)) ^ 2*(z 15) + 4*(z 0)*((z 1)) ^ 2*(z 13) - 2*(z 0)*((z 1)) ^ 2*(z 15) - 4*(z 0)*(z 1)*(z 13)*(z 25) - 4*(z 0)*(z 1)*(z 13)*(z 4) - 6*(z 0)*(z 1)*(z 13)*(z 5) + 2*(z 0)*(z 1)*(z 15)*(z 25) + 3*(z 0)*(z 1)*(z 15)*(z 5) + 4*(z 0)*(z 1)*(z 16) + 4*(z 0)*(z 13)*(z 25)*(z 4) - 6*(z 0)*(z 13)*(z 25)*(z 5) + 6*(z 0)*(z 13)*(z 4)*(z 5) - 2*(z 0)*(z 15)*(z 25)*(z 4) + 3*(z 0)*(z 15)*(z 25)*(z 5) + 2*(z 0)*(z 15)*((z 4)) ^ 2 - 3*(z 0)*(z 15)*(z 4)*(z 5) - 4*(z 0)*(z 16)*(z 4) + 4*(z 0)*(z 17) + 10*((z 1)) ^ 3*(z 13)*(z 25) - 2*((z 1)) ^ 3*(z 13)*(z 4) - 6*((z 1)) ^ 3*(z 15)*(z 25) + 2*((z 1)) ^ 3*(z 15)*(z 4) - 2*((z 1)) ^ 3*(z 16) - 16*((z 1)) ^ 2*(z 13)*(z 25)*(z 4) - 10*((z 1)) ^ 2*(z 13)*(z 25)*(z 5) - 6*((z 1)) ^ 2*(z 13)*(z 3) + 4*((z 1)) ^ 2*(z 13)*((z 4)) ^ 2 + 2*((z 1)) ^ 2*(z 13)*(z 4)*(z 5) + 8*((z 1)) ^ 2*(z 15)*(z 25)*(z 4) + 6*((z 1)) ^ 2*(z 15)*(z 25)*(z 5) + 4*((z 1)) ^ 2*(z 15)*(z 3) - 4*((z 1)) ^ 2*(z 15)*((z 4)) ^ 2 - 2*((z 1)) ^ 2*(z 15)*(z 4)*(z 5) + 2*((z 1)) ^ 2*(z 16)*(z 25) + 4*((z 1)) ^ 2*(z 16)*(z 4) + 2*((z 1)) ^ 2*(z 16)*(z 5) - 2*((z 1)) ^ 2*(z 17) - 5*(z 1)*(z 13)*((z 25)) ^ 2*(z 5) + 6*(z 1)*(z 13)*(z 25)*(z 3) + 6*(z 1)*(z 13)*(z 25)*((z 4)) ^ 2 + 12*(z 1)*(z 13)*(z 25)*(z 4)*(z 5) + 6*(z 1)*(z 13)*(z 3)*(z 4) + 9*(z 1)*(z 13)*(z 3)*(z 5) - 2*(z 1)*(z 13)*((z 4)) ^ 3 - 4*(z 1)*(z 13)*((z 4)) ^ 2*(z 5) - 2*(z 1)*(z 13)*(z 6) + 3*(z 1)*(z 15)*((z 25)) ^ 2*(z 5) - 4*(z 1)*(z 15)*(z 25)*(z 3) - 2*(z 1)*(z 15)*(z 25)*((z 4)) ^ 2 - 7*(z 1)*(z 15)*(z 25)*(z 4)*(z 5) - 2*(z 1)*(z 15)*(z 3)*(z 4) - 6*(z 1)*(z 15)*(z 3)*(z 5) + 2*(z 1)*(z 15)*((z 4)) ^ 3 + 4*(z 1)*(z 15)*((z 4)) ^ 2*(z 5) + (z 1)*(z 15)*(z 6) - 2*(z 1)*(z 16)*(z 25)*(z 4) + (z 1)*(z 16)*(z 25)*(z 5) - 4*(z 1)*(z 16)*(z 3) - 2*(z 1)*(z 16)*((z 4)) ^ 2 - 4*(z 1)*(z 16)*(z 4)*(z 5) + 2*(z 1)*(z 17)*(z 25) + 2*(z 1)*(z 17)*(z 4) + 3*(z 1)*(z 17)*(z 5) + 2*(z 13)*(z 2)*(z 5) + 2*(z 13)*((z 25)) ^ 2*(z 4)*(z 5) - 4*(z 13)*(z 25)*(z 3)*(z 4) + 6*(z 13)*(z 25)*(z 3)*(z 5) - 4*(z 13)*(z 25)*((z 4)) ^ 2*(z 5) - 2*(z 13)*(z 25)*(z 6) - 2*(z 13)*((z 3)) ^ 2 - 8*(z 13)*(z 3)*(z 4)*(z 5) + 2*(z 13)*((z 4)) ^ 3*(z 5) + 2*(z 13)*(z 4)*(z 6) - (z 15)*(z 2)*(z 5) - (z 15)*((z 25)) ^ 2*(z 4)*(z 5) + 2*(z 15)*(z 25)*(z 3)*(z 4) - 4*(z 15)*(z 25)*(z 3)*(z 5) + 3*(z 15)*(z 25)*((z 4)) ^ 2*(z 5) + (z 15)*(z 25)*(z 6) + 2*(z 15)*((z 3)) ^ 2 - 2*(z 15)*(z 3)*((z 4)) ^ 2 + 5*(z 15)*(z 3)*(z 4)*(z 5) - 2*(z 15)*((z 4)) ^ 3*(z 5) - (z 15)*(z 4)*(z 6) - 2*(z 16)*(z 25)*(z 4)*(z 5) + 4*(z 16)*(z 3)*(z 4) + 2*(z 16)*((z 4)) ^ 2*(z 5) + 2*(z 17)*(z 25)*(z 5) - 4*(z 17)*(z 3) - 2*(z 17)*(z 4)*(z 5)
theorem twoSol19_eq (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=1) : z 19=twoSol19 z := by
  have H := hz.2 (1:Fin 7)
  change hRow z 1=0 at H
  have H' : hRow z 1=(1:E)*(z 19-twoSol19 z) := by
    simp only [hRow,twoSol19]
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
    try rw [twoSol7_eq z hz h23 h24]
    try dsimp only [twoSol7]
    try rw [twoSol9_eq z hz h23 h24]
    try dsimp only [twoSol9]
    try rw [twoSol8_eq z hz h23 h24]
    try dsimp only [twoSol8]
    try rw [twoSol14_eq z hz h23 h24]
    try dsimp only [twoSol14]
    try rw [twoSol18_eq z hz h23 h24]
    try dsimp only [twoSol18]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (1:E)≠0))

def twoResidual2 (z:Source E):E := -6*((z 1)) ^ 3*(z 13) + 4*((z 1)) ^ 3*(z 15) - 6*((z 1)) ^ 2*(z 13)*(z 25) + 14*((z 1)) ^ 2*(z 13)*(z 4) + 6*((z 1)) ^ 2*(z 13)*(z 5) + 4*((z 1)) ^ 2*(z 15)*(z 25) - 8*((z 1)) ^ 2*(z 15)*(z 4) - 4*((z 1)) ^ 2*(z 15)*(z 5) - 2*((z 1)) ^ 2*(z 16) + 8*(z 1)*(z 13)*(z 25)*(z 4) + 12*(z 1)*(z 13)*(z 25)*(z 5) - 2*(z 1)*(z 13)*(z 3) - 10*(z 1)*(z 13)*((z 4)) ^ 2 - 12*(z 1)*(z 13)*(z 4)*(z 5) - 4*(z 1)*(z 15)*(z 25)*(z 4) - 8*(z 1)*(z 15)*(z 25)*(z 5) + 2*(z 1)*(z 15)*(z 3) + 4*(z 1)*(z 15)*((z 4)) ^ 2 + 8*(z 1)*(z 15)*(z 4)*(z 5) - 2*(z 1)*(z 16)*(z 25) + 4*(z 1)*(z 16)*(z 4) - 2*(z 1)*(z 17) + 3*(z 13)*((z 25)) ^ 2*(z 5) - 2*(z 13)*(z 25)*(z 3) - 2*(z 13)*(z 25)*((z 4)) ^ 2 - 10*(z 13)*(z 25)*(z 4)*(z 5) + 2*(z 13)*(z 3)*(z 4) - (z 13)*(z 3)*(z 5) + 2*(z 13)*((z 4)) ^ 3 + 6*(z 13)*((z 4)) ^ 2*(z 5) - 2*(z 15)*((z 25)) ^ 2*(z 5) + 2*(z 15)*(z 25)*(z 3) + 6*(z 15)*(z 25)*(z 4)*(z 5) - 2*(z 15)*(z 3)*(z 4) + (z 15)*(z 3)*(z 5) - 4*(z 15)*((z 4)) ^ 2*(z 5) + 2*(z 16)*(z 25)*(z 4) + (z 16)*(z 25)*(z 5) - 2*(z 16)*((z 4)) ^ 2 - 2*(z 17)*(z 25) + 2*(z 17)*(z 4) - (z 17)*(z 5)
theorem twoResidual2_zero (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=1) : twoResidual2 z=0 := by
  have H := hz.2 (2:Fin 7)
  change hRow z 2=0 at H
  have H' : hRow z 2=twoResidual2 z := by
    simp only [hRow,twoResidual2]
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
    try rw [twoSol7_eq z hz h23 h24]
    try dsimp only [twoSol7]
    try rw [twoSol9_eq z hz h23 h24]
    try dsimp only [twoSol9]
    try rw [twoSol8_eq z hz h23 h24]
    try dsimp only [twoSol8]
    try rw [twoSol14_eq z hz h23 h24]
    try dsimp only [twoSol14]
    try rw [twoSol18_eq z hz h23 h24]
    try dsimp only [twoSol18]
    try rw [twoSol19_eq z hz h23 h24]
    try dsimp only [twoSol19]
    ring
  exact H'.symm.trans H

#print axioms twoResidual2_zero
end
end MultiplicationBudget.BReflection.QuarterRank
