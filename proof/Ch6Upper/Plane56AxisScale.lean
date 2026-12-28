module
public import Ch6Upper.Plane56Thin
public import Hist56.WordExclusions
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section
namespace Ch6Upper.Plane56.Axis
open Polynomial StructureCompetition.IsolatedGaps
open scoped Polynomial
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

/-! BoundaryScale56, expressed in Euclidean coefficient space. -/
abbrev BoundarySpace := MultiplicationBudget.DropUnion.AvoidEucl 57

def axisR (x:BoundarySpace):ℝ:=3*x 56/(2*x 55)
def axisScale (x:BoundarySpace) (i:Fin 57):ℝ:=x i/(x 56)*(axisR x)^(56-i.val)
def axisRef (i:Fin 57):ℝ:=if i.val=56 then 1 else if i.val=55 then 3/2 else 0
def axisD : ℝ[X] := (X-C (3/112:ℝ))^55*(X+C (165/112:ℝ))
def axisCentered (x:BoundarySpace):ℝ[X]:=taylor (-3/112:ℝ) (make (axisScale x))
theorem axisScale_head (x:BoundarySpace) (ha:x 56≠0) (hb:x 55≠0):
 axisScale x 56=1 ∧ axisScale x 55=3/2:=by
 constructor
 · simp [axisScale,ha]
 · norm_num [axisScale,axisR]
   field_simp [ha,hb]
theorem axisScale_bound (x:BoundarySpace) (ha:x 56≠0) (hb:x 55≠0)
 (i:Fin 57) (hi:3 ≤ i.val) (hj:i.val ≤ 54)
 (h:|x i| * |x 56| ^(55-i.val) ≤ (1/2^132)*|x 55| ^(56-i.val)):
 |axisScale x i| ≤ (1/2^132:ℝ)*(3/2)^(56-i.val):=by
 let a:=|x 56|
 let b:=|x 55|
 have ap:0<a:=abs_pos.mpr ha
 have bp:0<b:=abs_pos.mpr hb
 let n:=56-i.val
 have hn:n=55-i.val+1:=by dsimp [n];omega
 have e : |axisR x|=(3/2:ℝ)*a/b := by unfold axisR;rw [abs_div,abs_mul,abs_mul];norm_num;ring
 rw [axisScale,abs_mul,abs_div,abs_pow,e]
 change |x i| / a*((3/2:ℝ)*a/b)^n ≤ _
 rw [div_pow,mul_pow]
 have eq : |x i| / a*((3/2:ℝ)^n*a^n/b^n) =
   (|x i| * a^(55-i.val)/b^n)*(3/2)^n:=by
   rw [show a^n=a^(55-i.val)*a by rw [hn,pow_succ]]
   field_simp [ap.ne',bp.ne']
 rw [eq]
 have h' : |x i| * a^(55-i.val)/b^n ≤ (1/2^132:ℝ) := by
   apply (div_le_iff₀ (pow_pos bp _)).mpr
   exact h
 exact mul_le_mul_of_nonneg_right h' (by positivity)
theorem axisRef_pol : make axisRef=(X:ℝ[X])^56+C (3/2:ℝ)*X^55:=by
 ext n
 by_cases h:n < 57
 · let j:Fin 57:=⟨n,h⟩
   change (make axisRef).coeff j.val=_
   rw [make_get]
   simp only [axisRef,j,coeff_add,coeff_C_mul,coeff_X_pow]
   split_ifs <;> norm_num; omega
 · rw [make_high _ (by omega),coeff_add,coeff_C_mul,coeff_X_pow,coeff_X_pow]
   have n56:n≠56:=by omega
   have n55:n≠55:=by omega
   simp [n56,n55]
theorem axisRef_center : taylor (-3/112:ℝ) (make axisRef)=axisD:=by
 rw [axisRef_pol]
 simp only [map_add,taylor_mul,taylor_C,taylor_X_pow]
 unfold axisD
 rw [pow_succ]
 have eq:(X+C (-3/112:ℝ))=X-C (3/112:ℝ):=by rw [sub_eq_add_neg,←map_neg];congr 2;norm_num
 rw [eq]
 have he : (X-C (3/112:ℝ)+C (3/2:ℝ))=X+C (165/112:ℝ):=by
   rw [sub_eq_add_neg,←map_neg,add_assoc,←map_add];norm_num
 rw [←he];ring
theorem axisCentered_coeff (x:BoundarySpace) (j:ℕ):
 (axisCentered x).coeff j-axisD.coeff j=
 ∑i:Fin 57,(axisScale x i-axisRef i)*((-3/112:ℝ)^(i.val-j)*(i.val.choose j:ℝ)):=by
 rw [←axisRef_center]
 simp only [axisCentered,taylor_apply,make,sum_comp,mul_comp,C_comp,pow_comp,X_comp,finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow,←Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
theorem binom_axis_bound {i j:ℕ} (hi:i ≤ 56) :
 |(-3/112:ℝ)^(i-j)*(i.choose j:ℝ)| ≤ 8:=by
 rw [abs_mul,abs_pow,abs_of_nonneg (show 0≤(i.choose j:ℝ) by positivity)]
 norm_num only [abs_neg,abs_of_nonneg (show 0≤(3/112:ℝ) by norm_num)]
 by_cases hj:j ≤ i
 · have hs := Finset.single_le_sum (s:=Finset.range (i+1))
     (f:=fun k=>(1:ℝ)^k*(3/112:ℝ)^(i-k)*(i.choose k:ℝ))
     (fun k _=>by positivity) (show j∈Finset.range (i+1) from Finset.mem_range.mpr (by omega))
   rw [←add_pow] at hs
   simp only [one_pow,one_mul] at hs
   exact hs.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1+3/112) hi).trans (by norm_num))
 · rw [Nat.choose_eq_zero_of_lt (by omega : i < j),Nat.cast_zero,mul_zero]
   norm_num
theorem axisCentered_close (x:BoundarySpace) (ha:x 56≠0) (hb:x 55≠0)
 (h:∀i:Fin 57,3 ≤ i.val → i.val ≤ 54 → |x i| * |x 56| ^(55-i.val) ≤ (1/2^132)*|x 55| ^(56-i.val))
 (j:ℕ) (hj:3 ≤ j) (hj':j ≤ 54):
 |(axisCentered x).coeff j-axisD.coeff j| ≤ 1/2^92:=by
 rw [axisCentered_coeff]
 calc
  _ ≤ ∑i:Fin 57, |(axisScale x i-axisRef i)*((-3/112:ℝ)^(i.val-j)*(i.val.choose j:ℝ))| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑_i:Fin 57, (1/2^132:ℝ)*(3/2)^53*8 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi:i.val < j
    · rw [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,mul_zero,mul_zero,abs_zero]
      positivity
    by_cases h54:i.val ≤ 54
    · have hi3:3 ≤ i.val:=by omega
      have refzero:axisRef i=0:=by simp [axisRef, show i.val≠56 by omega,show i.val≠55 by omega]
      rw [refzero,sub_zero,abs_mul]
      apply mul_le_mul _ (binom_axis_bound (by omega)) (abs_nonneg _) (by positivity)
      exact (axisScale_bound x ha hb i hi3 h54 (h i hi3 h54)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) (by omega : 56-i.val ≤ 53)) (by positivity))
    · have e:axisScale x i=axisRef i:=by
        rcases (by omega : i.val=55 ∨ i.val=56) with h55|h56
        · have ie:i=55:=Fin.ext h55
          subst i
          exact (axisScale_head x ha hb).2
        · have ie:i=56:=Fin.ext h56
          subst i
          exact (axisScale_head x ha hb).1
      rw [e,sub_self,zero_mul,abs_zero]
      positivity
  _ ≤ _ := by norm_num
#print axioms axisScale_bound
#print axioms axisCentered_close
end
end Ch6Upper.Plane56.Axis
