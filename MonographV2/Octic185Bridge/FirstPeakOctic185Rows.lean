import FirstPeakOctic185Base
import FirstPeakOcticRankNormal

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Q185
open MultiplicationBudget.BReflection.TransferWide
open MultiplicationBudget.BReflection.TransferWide.Reduction
noncomputable section
set_option maxRecDepth 90000
set_option maxHeartbeats 14000000
/- Use the actual affine coordinates after normalization to v=b=1 and P=0.
The last entry m is Q. An arbitrary multiple of the direction is allowed. -/
variable {K : Type} [Field K] [CharP K 10007]

def point (a f g x t u c s r n m : K) : ℕ → K
  | 0 => a
  | 1 => f
  | 2 => g
  | 3 => x
  | 4 => t
  | 5 => u
  | 6 => c
  | 7 => s
  | 8 => r
  | 9 => n
  | 10 => m
  | _ => 0

theorem inv2 (v : K) : v/2=5004*v := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have hn : ((2:ℕ):K) ≠ 0 := fun h =>
    (by decide : ¬10007 ∣ 2) ((CharP.cast_eq_zero_iff K 10007 2).mp h)
  norm_num at hn
  rw [div_eq_iff hn]
  linear_combination (-1*v)*hp

theorem inv3 (v : K) : v/3=3336*v := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have hn : ((3:ℕ):K) ≠ 0 := fun h =>
    (by decide : ¬10007 ∣ 3) ((CharP.cast_eq_zero_iff K 10007 3).mp h)
  norm_num at hn
  rw [div_eq_iff hn]
  linear_combination (-1*v)*hp

theorem inv6 (v : K) : v/6=1668*v := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have hn : ((6:ℕ):K) ≠ 0 := fun h =>
    (by decide : ¬10007 ∣ 6) ((CharP.cast_eq_zero_iff K 10007 6).mp h)
  norm_num at hn
  rw [div_eq_iff hn]
  linear_combination (-1*v)*hp

theorem inv9 (v : K) : v/9=1112*v := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have hn : ((9:ℕ):K) ≠ 0 := fun h =>
    (by decide : ¬10007 ∣ 9) ((CharP.cast_eq_zero_iff K 10007 9).mp h)
  norm_num at hn
  rw [div_eq_iff hn]
  linear_combination (-1*v)*hp

theorem inv27 (v : K) : v/27=7042*v := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have hn : ((27:ℕ):K) ≠ 0 := fun h =>
    (by decide : ¬10007 ∣ 27) ((CharP.cast_eq_zero_iff K 10007 27).mp h)
  norm_num at hn
  rw [div_eq_iff hn]
  linear_combination (-19*v)*hp

variable {x t c u a f s g r n m : K}

theorem equation0 (h : Matrix x t c 1 u a f s 1 g r n 0 m) :
    evalSPoly 11 (point a f g x t u c s r n m) (unpackSPoly 512 (orig[0]!))=0 := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have e := h.row2
  simp only [inv3] at e
  rw [show unpackSPoly 512 (orig[0]!)=[(0,9967),(1024,2),(32768,9947),(33792,5),(65536,9967),(66560,6673),(98304,9999),(33555456,1),(1099511660544,10006)] by decide +kernel]
  norm_num [evalSPoly,evalMKey,point]
  linear_combination e + (1+1*x+1*x*r+1*x^2+1*x^3-1*g*x^2)*hp

theorem equation1 (h : Matrix x t c 1 u a f s 1 g r n 0 m) :
    evalSPoly 11 (point a f g x t u c s r n m) (unpackSPoly 512 (orig[1]!))=0 := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have e := h.row6
  simp only [inv3] at e
  rw [show unpackSPoly 512 (orig[1]!)=[(0,9975),(1024,3338),(1048576,40),(1049600,10005),(2098176,10006),(1099511627776,4),(1100585369600,2)] by decide +kernel]
  norm_num [evalSPoly,evalMKey,point]
  linear_combination e + (1-2*g+1*g*t+1*g*t^2)*hp

theorem equation2 (h : Matrix x t c 1 u a f s 1 g r n 0 m) :
    evalSPoly 11 (point a f g x t u c s r n m) (unpackSPoly 512 (orig[2]!))=0 := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have e := h.row9
  simp only [inv3] at e
  rw [show unpackSPoly 512 (orig[2]!)=[(0,12),(1024,3335),(1048576,56),(1049600,3333),(2097152,36),(2098176,10001),(3145728,9999),(1073741824,40),(1073742848,10005),(1074791424,10005),(1099511627776,10006),(1099512676352,10001),(1099513724928,10004),(1100585369600,10003)] by decide +kernel]
  norm_num [evalSPoly,evalMKey,point]
  linear_combination e + (1*r+1*c*r+1*t*r+1*t^2*r+1*t^3+1*g+1*g*c+3*g*t+1*g*t*c+1*g*t^2)*hp

theorem equation3 (h : Matrix x t c 1 u a f s 1 g r n 0 m) :
    evalSPoly 11 (point a f g x t u c s r n m) (unpackSPoly 512 (orig[3]!))=0 := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have e := h.row1
  simp only [inv3] at e
  rw [show unpackSPoly 512 (orig[3]!)=[(1,9967),(32,2),(32769,9947),(32800,5),(65537,9967),(65568,6673),(98305,9999),(33554464,1),(34359771136,10006),(1125899906842624,10006),(1125899906875392,10006),(1125899906908160,6671)] by decide +kernel]
  norm_num [evalSPoly,evalMKey,point]
  linear_combination e + (1*m+1*x*m+1*x*s+1*x^2*m-1*f*x^2+1*a+1*a*x+1*a*x^2+1*a*x^3)*hp

theorem equation4 (h : Matrix x t c 1 u a f s 1 g r n 0 m) :
    evalSPoly 11 (point a f g x t u c s r n m) (unpackSPoly 512 (orig[4]!))=0 := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have e := h.row5
  simp only [inv3] at e
  rw [show unpackSPoly 512 (orig[4]!)=[(1,9975),(32,3338),(1048577,40),(1048608,10005),(2097184,10006),(34359738368,4),(35433480192,2),(1125899906842624,3335),(1125899907891200,1)] by decide +kernel]
  norm_num [evalSPoly,evalMKey,point]
  linear_combination e + (1*m-2*f+1*f*t+1*f*t^2+1*a)*hp

theorem equation5 (h : Matrix x t c 1 u a f s 1 g r n 0 m) :
    evalSPoly 11 (point a f g x t u c s r n m) (unpackSPoly 512 (orig[5]!))=0 := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have e := h.row8
  simp only [inv3,inv9] at e
  rw [show unpackSPoly 512 (orig[5]!)=[(1,12),(32,3335),(1048577,56),(1048608,3333),(2097153,36),(2097184,10001),(3145729,9999),(1073741825,40),(1073741856,10005),(1074790432,10005),(34359738368,10006),(34360786944,10001),(34361835520,10004),(35433480192,10003),(1125899906842624,3336),(1125899907891200,3337),(1125899908939776,1),(1125900980584448,1)] by decide +kernel]
  norm_num [evalSPoly,evalMKey,point]
  linear_combination e + (1*s+1*c*s-1*t*m+1*t*s+1*t^2*s+1*f+1*f*c+3*f*t+1*f*t*c+1*f*t^2+1*a*t^3)*hp

theorem equation6 (h : Matrix x t c 1 u a f s 1 g r n 0 m) :
    evalSPoly 11 (point a f g x t u c s r n m) (unpackSPoly 512 (orig[6]!))=0 := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have e := h.row0
  simp only [inv3,inv6] at e
  rw [show unpackSPoly 512 (orig[6]!)=[(1,9887),(1056,6672),(32769,9887),(65537,9987),(35184372088832,10006),(35184372121600,10006),(35184372154368,8339),(1125899906842624,10005),(1125899906875392,10006)] by decide +kernel]
  norm_num [evalSPoly,evalMKey,point]
  linear_combination e + (1*m+1*n+1*x*m+1*x*n+1*x^2*n+1*a+1*a*x+1*a*x^2)*hp

theorem equation7 (h : Matrix x t c 1 u a f s 1 g r n 0 m) :
    evalSPoly 11 (point a f g x t u c s r n m) (unpackSPoly 512 (orig[7]!))=0 := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have e := h.row3
  simp only [inv2,inv3] at e
  rw [show unpackSPoly 512 (orig[7]!)=[(1,600),(32,9973),(1025,9973),(1056,2),(32769,480),(32800,9982),(33793,9982),(33824,3337),(65537,200),(65568,6663),(66561,6663),(98305,40),(33554433,9887),(33554464,3),(33555457,3),(33587201,9947),(34359771136,5),(1099511660545,5),(35184372088832,6673),(35184372121600,10006),(35184372154368,3334),(35184372187136,6671),(35184405643264,10006),(35184405676032,5003),(1125899906842624,9),(1125899906843648,3335),(1125899906875392,5),(1125899906876416,6671),(1125899906908160,6673),(1125899940397056,10006)] by decide +kernel]
  norm_num [evalSPoly,evalMKey,point]
  linear_combination e + (-1*n+1*u*m+1*u*n+1*x*n+1*x*u*n-1*x^2*m+2*x^2*n+1*x^3*n+1*g*m+1*g*x*m+1*f+1*f*x+9*f*x^2-1*f*g*x+1*a*u+1*a*x*u+1*a*g+1*a*g*x+9*a*g*x^2)*hp

theorem equation8 (h : Matrix x t c 1 u a f s 1 g r n 0 m) :
    evalSPoly 11 (point a f g x t u c s r n m) (unpackSPoly 512 (orig[8]!))=0 := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have e := h.row4
  simp only [inv3,inv27] at e
  rw [show unpackSPoly 512 (orig[8]!)=[(1,9767),(32,3349),(1025,3349),(1056,3335),(32769,9927),(1048577,120),(1049632,3335),(1073774593,9967),(1133871366144,2),(35184372088832,3335),(35184372121600,3335),(35184373137408,1),(35185445863424,6671),(1125899906842624,3331),(1125899906843648,3336),(1125899907891200,2)] by decide +kernel]
  norm_num [evalSPoly,evalMKey,point]
  linear_combination e + (5*m+1*n+1*x*n+1*x*c*n-13*f+1*f*g+1*f*g*t+1*a+1*a*x+1*a*x*c-13*a*g)*hp

theorem equation9 (h : Matrix x t c 1 u a f s 1 g r n 0 m) :
    evalSPoly 11 (point a f g x t u c s r n m) (unpackSPoly 512 (orig[9]!))=0 := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have e := h.row7
  simp only [inv2,inv3,inv6,inv9] at e
  rw [show unpackSPoly 512 (orig[9]!)=[(1,9791),(32,14),(1025,14),(1056,1111),(32769,20),(1048608,28),(1049601,28),(1049632,10003),(1081345,120),(2097153,120),(2097184,10001),(2098177,10001),(2129921,60),(1073741825,120),(1073742880,3335),(1073774593,80),(34359738368,32),(34359739392,10005),(34360787968,10005),(35433480192,10003),(1099511627777,32),(1099511627808,10005),(1099512676384,10005),(1100585369601,10003),(1133871366144,10003),(35184372088832,3336),(35184372121600,1668),(35184373137408,3337),(35184373170176,1),(35184374185984,1),(35184374218752,5004),(35185445830656,1),(35185445863424,6672),(1125899906842624,10000),(1125899906843648,4448),(1125899907892224,6672),(1125899908939776,1),(1125900980584448,2),(1126999418470400,1)] by decide +kernel]
  norm_num [evalSPoly,evalMKey,point]
  linear_combination e + (1*m+1*s*r+1*c*s-1*t*n+1*g*s+1*g*t*s+1*f*r+1*f*t*r+1*f*t^2+1*f*g+1*f*g*c+1*f*g*t+1*a+1*a*c*r+1*a*g*t^2)*hp

theorem equation10 (h : Matrix x t c 1 u a f s 1 g r n 0 m) :
    evalSPoly 11 (point a f g x t u c s r n m) (unpackSPoly 512 (orig[10]!))=0 := by
  have hp : (10007:K)=0 := CharP.cast_eq_zero K 10007
  have e := h.row10
  simp only [inv2,inv3,inv6] at e
  rw [show unpackSPoly 512 (orig[10]!)=[(1,512),(32,9965),(1025,9965),(1056,3339),(32769,9987),(1048577,8023),(1048608,112),(1049601,112),(1049632,10001),(1081345,9727),(2097153,696),(2097184,9989),(2098177,9989),(2129921,180),(3145729,9999),(1073741825,9407),(1073741856,34),(1073742849,34),(1073742880,10005),(1073774593,9887),(1074790401,240),(1074790432,10001),(1074791425,10001),(1074823169,80),(34359738368,9948),(34359739392,6676),(34360786944,102),(34360787968,10001),(34361835520,9998),(35433480192,20),(35433481216,6670),(1099511627777,9948),(1099511627808,6676),(1099512676353,102),(1099512676384,10001),(1099513724929,9998),(1100585369601,20),(1100585369632,6670),(1133871366144,6),(1133872414720,10003),(35184372088832,6671),(35184372121600,8339),(35184373137408,6668),(35184373170176,6669),(35184374185984,4),(35184374218752,5005),(35184375234560,3336),(35185445830656,3334),(35185445863424,10006),(35185446879232,2),(35185446912000,6672),(1125899906842624,4),(1125899906843648,6671),(1125899907891200,9979),(1125899907892224,2),(1125899908939776,6),(1125900980584448,9998),(1125900980585472,6672),(1125900981633024,2),(1126999418470400,6671),(1126999419518976,2),(1127000492212224,6672)] by decide +kernel]
  norm_num [evalSPoly,evalMKey,point]
  linear_combination e + (1*n+1*r*m+1*s+1*c*m+2*c*n+1*t*m+4*t*n+1*t*s*r+1*t^2*s+1*x*n+1*x*c*n+3*x*t*n-1*x*t^2*n+1*g*m-4*g*s+2*g*c*s+1*g*t*s+1*f-4*f*r+2*f*c*r+1*f*t*r+1*f*t*c+1*f*t^2-3*f*g+1*f*g*c+1*f*g*t+1*a*r+1*a*c+1*a*t+1*a*t^2*r+1*a*t^3+1*a*x+1*a*x*c+1*a*x*t+1*a*g+1*a*g*t*c+1*a*g*t^2)*hp

theorem equations (h : Matrix x t c 1 u a f s 1 g r n 0 m) :
    ∀ raw ∈ orig.take 11, evalSPoly 11 (point a f g x t u c s r n m) (unpackSPoly 512 raw)=0 := by
  have head : orig.take 11=[orig[0]!,orig[1]!,orig[2]!,orig[3]!,orig[4]!,orig[5]!,orig[6]!,orig[7]!,orig[8]!,orig[9]!,orig[10]!] := by decide +kernel
  intro raw hr
  rw [head] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact equation0 h
  · exact equation1 h
  · exact equation2 h
  · exact equation3 h
  · exact equation4 h
  · exact equation5 h
  · exact equation6 h
  · exact equation7 h
  · exact equation8 h
  · exact equation9 h
  · exact equation10 h

theorem vanish (done : Excluded) (h : Matrix x t c 1 u a f s 1 g r n 0 m) :
    a=0 ∧ f=0 ∧ s=0 ∧ n=0 ∧ m=0 := by
  let _ : Algebra (ZMod 10007) K := (ZMod.castHom (dvd_refl 10007) K).toAlgebra
  exact done _ (equations h)

theorem no_Q (done : Excluded) (h : Matrix x t c 1 u a f s 1 g r n 0 1) : False :=
  one_ne_zero (vanish done h).2.2.2.2

#print axioms equations
#print axioms vanish
#print axioms no_Q
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Q185
