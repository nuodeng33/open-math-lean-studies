import QuarterRankRowsM
import QuarterRankRowsH
namespace MultiplicationBudget.BReflection.QuarterRank
open Polynomial
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
variable {E:Type} [Field E] [CharZero E]

def ZeroRows (x:Source E) : Prop := (∀ j:Fin 8,mRow x j.val=0) ∧ (∀ j:Fin 7,hRow x j.val=0)

def head21 (z:Source E):E := -2*(z 23)
theorem head_eq21 (z:Source E) (hz:ZeroRows z) : z 21=head21 z := by
  have H := hz.1 (7:Fin 8)
  change mRow z 7=0 at H
  have H' : mRow z 7=(1:E)*(z 21-head21 z) := by
    simp only [mRow,head21]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (1:E)≠0))

def head22 (z:Source E):E := -2*(z 1)*(z 23) + 2*(z 23)*(z 4) + 3*(z 23)*(z 5) - 2*(z 24)
theorem head_eq22 (z:Source E) (hz:ZeroRows z) : z 22=head22 z := by
  have H := hz.1 (6:Fin 8)
  change mRow z 6=0 at H
  have H' : mRow z 6=(1:E)*(z 22-head22 z) := by
    simp only [mRow,head22]
    rw [head_eq21 z hz]
    dsimp only [head21]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (1:E)≠0))

def head26 (z:Source E):E := -2*(z 0)*(z 23) + 2*(z 1)*(z 23)*(z 4) + 6*(z 1)*(z 23)*(z 5) - 2*(z 1)*(z 24) + 2*(z 23)*(z 3) - 2*(z 23)*((z 4)) ^ 2 - 6*(z 23)*(z 4)*(z 5) - 6*(z 23)*((z 5)) ^ 2 + (z 23)*(z 7) + 2*(z 24)*(z 4) + 3*(z 24)*(z 5) - 2*(z 25)
theorem head_eq26 (z:Source E) (hz:ZeroRows z) : z 26=head26 z := by
  have H := hz.1 (5:Fin 8)
  change mRow z 5=0 at H
  have H' : mRow z 5=(1:E)*(z 26-head26 z) := by
    simp only [mRow,head26]
    rw [head_eq21 z hz]
    dsimp only [head21]
    rw [head_eq22 z hz]
    dsimp only [head22]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (1:E)≠0))

def head27 (z:Source E):E := 2*((z 0)) ^ 2*(z 23) - 4*(z 0)*(z 1)*(z 23)*(z 5) + 2*(z 0)*(z 1)*(z 24) - 2*(z 0)*(z 23)*(z 3) + 2*(z 0)*(z 23)*((z 4)) ^ 2 + 6*(z 0)*(z 23)*(z 4)*(z 5) - 2*(z 0)*(z 23)*(z 7) - 4*(z 0)*(z 24)*(z 4) - (z 0)*(z 24)*(z 5) - 2*((z 1)) ^ 2*(z 23)*((z 4)) ^ 2 - 2*((z 1)) ^ 2*(z 23)*(z 4)*(z 5) + 2*((z 1)) ^ 2*(z 24)*(z 4) - ((z 1)) ^ 2*(z 24)*(z 5) + 2*(z 1)*(z 2)*(z 23) + 2*(z 1)*(z 23)*(z 3)*(z 5) + 2*(z 1)*(z 23)*((z 4)) ^ 3 + 2*(z 1)*(z 23)*((z 4)) ^ 2*(z 5) + (z 1)*(z 23)*(z 4)*(z 7) + (z 1)*(z 23)*(z 6) - 2*(z 1)*(z 24)*((z 4)) ^ 2 + (z 1)*(z 24)*(z 4)*(z 5) - (z 1)*(z 24)*(z 7) - 2*(z 1)*(z 25)*(z 5) - 2*(z 2)*(z 23)*(z 5) + 2*(z 2)*(z 24) - 2*(z 23)*(z 3)*((z 4)) ^ 2 - 4*(z 23)*(z 3)*(z 4)*(z 5) + (z 23)*(z 3)*(z 7) - 2*(z 23)*((z 4)) ^ 2*(z 7) - 3*(z 23)*(z 4)*(z 5)*(z 7) - 3*(z 23)*(z 5)*(z 6) - (z 23)*(z 9) + 2*(z 24)*(z 3)*(z 4) + (z 24)*(z 3)*(z 5) + 2*(z 24)*(z 4)*(z 7) + (z 24)*(z 6) - (z 25)*(z 7)
theorem head_eq27 (z:Source E) (hz:ZeroRows z) : z 27=head27 z := by
  have H := hz.1 (3:Fin 8)
  change mRow z 3=0 at H
  have H' : mRow z 3=(1:E)*(z 27-head27 z) := by
    simp only [mRow,head27]
    rw [head_eq21 z hz]
    dsimp only [head21]
    rw [head_eq22 z hz]
    dsimp only [head22]
    rw [head_eq26 z hz]
    dsimp only [head26]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (1:E)≠0))

def head28 (z:Source E):E := -((z 0)) ^ 2*(z 25)*(z 5) - 2*(z 0)*(z 1)*(z 2)*(z 23)*(z 4) + 2*(z 0)*(z 1)*(z 2)*(z 23)*(z 5) - 4*(z 0)*(z 2)*(z 23)*(z 4)*(z 5) + (z 0)*(z 2)*(z 23)*(z 7) + 2*(z 0)*(z 2)*(z 24)*(z 4) + 2*(z 0)*(z 2)*(z 24)*(z 5) - (z 0)*(z 25)*(z 6) + 2*((z 1)) ^ 2*(z 2)*(z 23)*((z 4)) ^ 2 + 2*((z 1)) ^ 2*(z 2)*(z 23)*(z 4)*(z 5) - 2*((z 1)) ^ 2*(z 2)*(z 24)*(z 4) + ((z 1)) ^ 2*(z 2)*(z 24)*(z 5) + 2*(z 1)*(z 10)*(z 23) - 2*(z 1)*(z 2)*(z 23)*(z 3)*(z 5) - 2*(z 1)*(z 2)*(z 23)*((z 4)) ^ 3 - 2*(z 1)*(z 2)*(z 23)*((z 4)) ^ 2*(z 5) - (z 1)*(z 2)*(z 23)*(z 4)*(z 7) + (z 1)*(z 2)*(z 23)*(z 6) + 2*(z 1)*(z 2)*(z 24)*((z 4)) ^ 2 - (z 1)*(z 2)*(z 24)*(z 4)*(z 5) + (z 1)*(z 2)*(z 24)*(z 7) + 2*(z 1)*(z 2)*(z 25)*(z 5) - 2*(z 10)*(z 23)*(z 4) - 3*(z 10)*(z 23)*(z 5) + 2*(z 10)*(z 24) - 2*((z 2)) ^ 2*(z 23)*(z 4) - ((z 2)) ^ 2*(z 23)*(z 5) + 2*(z 2)*(z 23)*(z 3)*((z 4)) ^ 2 + 4*(z 2)*(z 23)*(z 3)*(z 4)*(z 5) - (z 2)*(z 23)*(z 3)*(z 7) + 2*(z 2)*(z 23)*((z 4)) ^ 2*(z 7) + 3*(z 2)*(z 23)*(z 4)*(z 5)*(z 7) - 2*(z 2)*(z 23)*(z 4)*(z 6) + (z 2)*(z 23)*(z 9) - 2*(z 2)*(z 24)*(z 3)*(z 4) - (z 2)*(z 24)*(z 3)*(z 5) - 2*(z 2)*(z 24)*(z 4)*(z 7) + (z 2)*(z 24)*(z 6) + (z 2)*(z 25)*(z 7) - (z 25)*(z 8)
theorem head_eq28 (z:Source E) (hz:ZeroRows z) : z 28=head28 z := by
  have H := hz.1 (0:Fin 8)
  change mRow z 0=0 at H
  have H' : mRow z 0=(1:E)*(z 28-head28 z) := by
    simp only [mRow,head28]
    rw [head_eq22 z hz]
    dsimp only [head22]
    rw [head_eq26 z hz]
    dsimp only [head26]
    rw [head_eq27 z hz]
    dsimp only [head27]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (1:E)≠0))

def head29 (z:Source E):E := -4*(z 13)*(z 23) + 2*(z 15)*(z 23)
theorem head_eq29 (z:Source E) (hz:ZeroRows z) : z 29=head29 z := by
  have H := hz.2 (6:Fin 7)
  change hRow z 6=0 at H
  have H' : hRow z 6=(3:E)*(z 29-head29 z) := by
    simp only [hRow,head29]
    rw [head_eq21 z hz]
    dsimp only [head21]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (3:E)≠0))

def head30 (z:Source E):E := -(z 1)*(z 13)*(z 23) + (z 1)*(z 15)*(z 23) + 2*(z 13)*(z 23)*(z 4) + 9*(z 13)*(z 23)*(z 5)/2 - (z 13)*(z 24) - (z 14)*(z 23) - 2*(z 15)*(z 23)*(z 4) - 3*(z 15)*(z 23)*(z 5) + (z 15)*(z 24) + (z 16)*(z 23)
theorem head_eq30 (z:Source E) (hz:ZeroRows z) : z 30=head30 z := by
  have H := hz.2 (5:Fin 7)
  change hRow z 5=0 at H
  have H' : hRow z 5=(2:E)*(z 30-head30 z) := by
    simp only [hRow,head30]
    rw [head_eq21 z hz]
    dsimp only [head21]
    rw [head_eq22 z hz]
    dsimp only [head22]
    rw [head_eq29 z hz]
    dsimp only [head29]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H'.symm.trans H)).resolve_left (by norm_num : (2:E)≠0))

#print axioms head_eq30
end
end MultiplicationBudget.BReflection.QuarterRank
