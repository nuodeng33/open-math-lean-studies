module

public import AQuadricResultant.SampleMain
public import AResultantRegular.Generic
public import ARealIndexLocal.SampleSharp

@[expose] public section
open Polynomial Matrix Filter Topology MultiplicationBudget.AResultant MultiplicationBudget.AQuadric
namespace MultiplicationBudget.Ch2Signed4
noncomputable section
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable (K : Type*) [Field K] [CharZero K]

def inp : AQuadric.Input K where
  κ := 1
  a := -1
  b := -2
  S := fun n => if n = 0 then (-3:K) else if n = 1 then (3:K) else if n = 2 then (1:K) else if n = 3 then (1:K) else if n = 4 then (-2:K) else if n = 5 then (-3:K) else if n = 6 then (-3:K) else if n = 7 then (-3:K) else if n = 8 then (1:K) else if n = 9 then (2:K) else if n = 10 then (-1:K) else if n = 11 then (-3:K) else if n = 12 then (-2:K) else if n = 13 then (2:K) else if n = 14 then (2:K) else 0
  R := fun n => if n = 3 then (-1:K) else if n = 4 then (-1:K) else if n = 5 then (-2:K) else if n = 6 then (-3:K) else if n = 7 then (-1:K) else if n = 8 then (-2:K) else if n = 9 then (-3:K) else if n = 10 then (3:K) else if n = 11 then (-1:K) else if n = 12 then (-1:K) else if n = 13 then (-2:K) else if n = 14 then (-2:K) else if n = 15 then (-1:K) else 0
theorem val_p : (inp K).p = (6:K) := by norm_num [inp,AQuadric.Input.p]
theorem val_q : (inp K).q = (10:K) := by norm_num [inp,AQuadric.Input.q]
theorem val_D10 : (inp K).D10 = (3:K) := by norm_num [inp,AQuadric.Input.D10]
theorem val_T : (inp K).T = (39:K) := by norm_num [inp,AQuadric.Input.T]
theorem val_B : (inp K).B = (116:K) := by norm_num [inp,AQuadric.Input.B]
theorem val_M : (inp K).M = (152:K) := by norm_num [inp,AQuadric.Input.M]
theorem val_A : (inp K).A = (5:K) := by norm_num [inp,AQuadric.Input.A]
theorem val_middle : (inp K).middle = (115:K) := by norm_num [inp,AQuadric.Input.middle,AQuadric.Input.T,AQuadric.Input.B,AQuadric.Input.M,AQuadric.Input.A]
theorem val_offset : (inp K).offset = ((627/4):K) := by norm_num [inp,AQuadric.Input.offset,AQuadric.Input.T,AQuadric.Input.B,AQuadric.Input.M,AQuadric.Input.A]
theorem val_rU : (inp K).rU = (-546:K) := by norm_num [inp,AQuadric.Input.rU]
theorem val_rW : (inp K).rW = ((-1019/4):K) := by norm_num [inp,AQuadric.Input.rW]
theorem val_rL : (inp K).rL = ((11115/4):K) := by norm_num [inp,AQuadric.Input.rL]
theorem val_cUU : (inp K).cUU = (-115:K) := by norm_num [inp,AQuadric.Input.cUU]
theorem val_cUW : (inp K).cUW = (-47:K) := by norm_num [inp,AQuadric.Input.cUW]
theorem val_cUL : (inp K).cUL = ((971/2):K) := by norm_num [inp,AQuadric.Input.cUL]
theorem val_cWL : (inp K).cWL = ((437/2):K) := by norm_num [inp,AQuadric.Input.cWL]
theorem val_cLL : (inp K).cLL = (-2918:K) := by norm_num [inp,AQuadric.Input.cLL]
theorem val_cULW : (inp K).cULW = (10:K) := by norm_num [inp,AQuadric.Input.cULW]
theorem val_cULL : (inp K).cULL = (-140:K) := by norm_num [inp,AQuadric.Input.cULL]
theorem val_cWLL : (inp K).cWLL = (-51:K) := by norm_num [inp,AQuadric.Input.cWLL]
theorem val_cLLL : (inp K).cLLL = (1037:K) := by norm_num [inp,AQuadric.Input.cLLL]
theorem val_axis : (inp K).axis = (-8:K) := by norm_num [inp,AQuadric.Input.axis]
theorem val_mixed : (inp K).mixed = (-3:K) := by norm_num [inp,AQuadric.Input.mixed,AQuadric.Input.D10]
theorem disc : (inp K).disc = (-11228:K) := by rw [AQuadric.Input.disc,val_middle,val_T,val_offset]; norm_num
theorem general : (inp K).General := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [inp]
  · rw [val_T]; norm_num
  · rw [val_p]; norm_num
  · rw [val_q]; norm_num
  · rw [val_p,val_q,val_T]; norm_num
  · norm_num [inp]
  · rw [disc]; norm_num
def pc : K[X] := C ((627/8):K) * X^0 + C ((-115/2):K) * X^1 + C ((39/2):K) * X^2
def pa0 : K[X] := C ((11115/4):K) * X^1 + C (-1459:K) * X^2 + C ((1037/3):K) * X^3 + C (-30:K) * X^4
def pa1 : K[X] := C (-546:K) * X^0 + C ((971/2):K) * X^1 + C (-140:K) * X^2 + C (10:K) * X^3
def pa2 : K[X] := C ((-115/2):K) * X^0 + C (39:K) * X^1
def pb : K[X] := C ((-1019/4):K) * X^0 + C ((437/2):K) * X^1 + C (-51:K) * X^2 + C (6:K) * X^3
def pJ : K[X] := C (-47:K) * X^0 + C (10:K) * X^1 + C (-2:K) * X^2
def pen : Pencil K where
  c:=pc K
  a₀:=pa0 K
  a₁:=pa1 K
  a₂:=pa2 K
  b:=pb K
  J:=pJ K
  κ:=1
  axis:=-8
  mixed:=-3
theorem pencil_eq : (inp K).resultantPencil = pen K := by
  unfold AQuadric.Input.resultantPencil pen
  rw [val_offset,val_middle,val_T,val_rL,val_cLL,val_cLLL,val_p,val_q,val_rU,val_cUL,val_cULL,val_cUU,val_rW,val_cWL,val_cWLL,val_cUW,val_cULW,val_axis,val_mixed]
  change Pencil.mk _ _ _ _ _ _ (1:K) _ _ = _
  congr 1 <;> apply Polynomial.funext <;> intro x <;> simp [inp,pc,pa0,pa1,pa2,pb,pJ,AQuadricResultant.eval_ofFn_scalar,Fin.sum_univ_succ,eval_C,eval_X,eval_pow,eval_add,eval_mul] <;> ring
end
end MultiplicationBudget.Ch2Signed4
