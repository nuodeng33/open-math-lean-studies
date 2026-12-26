import RecursiveDependence
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace MF01.General
open Polynomial
noncomputable section

def recoverT (Y R:P) : P :=
  let q := (C (-(1/2):ℝ)*R) /ₘ Y
  q-C (q.coeff 0)

/-- The recovered quotient is independent of the original lift, even if
e=0, since this identity only uses the degree cap in (7). -/
theorem recoverT_exact (Y R T:P) (hY:Y.Monic)
    (hcap:(R+C 2*Y*T).natDegree≤Y.natDegree) (h0:T.coeff 0=0) :
    recoverT Y R=T := by
  let M := C (-(1/2):ℝ)*(R+C 2*Y*T)
  have hM : M.natDegree ≤ Y.natDegree := natDegree_mul_le.trans (by simpa using hcap)
  have heq : C (-(1/2):ℝ)*R=Y*T+M := by
    unfold M
    have h : C (-(1/2):ℝ) * C 2 = (-1:P) := by rw [← map_mul]; norm_num
    calc
      C (-(1/2):ℝ)*R = Y*T+C (-(1/2):ℝ)*R + (C (-(1/2):ℝ)*C 2)*(Y*T) := by rw [h]; ring
      _ = Y*T+C (-(1/2):ℝ)*(R+C 2*Y*T) := by ring
  have hQ : (M /ₘ Y).natDegree=0 := by rw [natDegree_divByMonic _ hY,Nat.sub_eq_zero_of_le hM]
  have hc := eq_C_of_natDegree_eq_zero hQ
  unfold recoverT
  rw [heq,add_divByMonic,mul_divByMonic_cancel_left _ hY]
  conv_lhs => rw [hc]
  simp [h0,coeff_C_zero]

def minor (A B:R3) (i j:Fin 3) : ℝ := A i*B j-A j*B i

def recoverY (A B Cc:R3) (i j:Fin 3) : ℝ := minor Cc B i j/minor A B i j

theorem recoverY_exact (A B Cc:R3) (i j:Fin 3) (y:ℝ)
    (h:minor A B i j≠0) (he:Cc=y•A-y⁻¹•B) : recoverY A B Cc i j=y := by
  unfold recoverY
  apply (div_eq_iff h).mpr
  rw [he]
  simp [minor,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem recoverY_continuousAt (A B Cc:R3) (i j:Fin 3) (h:minor A B i j≠0) :
    ContinuousAt (fun w:R3 × R3 × R3 => recoverY w.1 w.2.1 w.2.2 i j) (A,B,Cc) := by
  unfold recoverY minor
  apply ContinuousAt.div
  · change ContinuousAt (fun w : R3 × R3 × R3 => w.2.2 i * w.2.1 j - w.2.2 j*w.2.1 i) (A,B,Cc)
    fun_prop
  · change ContinuousAt (fun w : R3 × R3 × R3 => w.1 i * w.2.1 j - w.1 j*w.2.1 i) (A,B,Cc)
    fun_prop
  · exact h

def recoverScale (positive:Bool) (A B Cc:R3) (i j:Fin 3) : ℝ :=
  if positive then Real.sqrt (recoverY A B Cc i j) else -Real.sqrt (recoverY A B Cc i j)

theorem recoverScale_continuousAt (positive:Bool) (A B Cc:R3) (i j:Fin 3) (h:minor A B i j≠0) :
    ContinuousAt (fun w:R3 × R3 × R3 => recoverScale positive w.1 w.2.1 w.2.2 i j) (A,B,Cc) := by
  have H := Real.continuous_sqrt.continuousAt.comp (recoverY_continuousAt A B Cc i j h)
  cases positive
  · exact H.neg
  · exact H

theorem recoverScale_exact (positive:Bool) (A B Cc:R3) (i j:Fin 3) (e:ℝ)
    (h:minor A B i j≠0) (he:Cc=e^2•A-(e^2)⁻¹•B)
    (hs : if positive then 0<e else e<0) :
    recoverScale positive A B Cc i j=e := by
  unfold recoverScale
  rw [recoverY_exact _ _ _ _ _ _ h he,Real.sqrt_sq_eq_abs]
  cases positive
  · rw [abs_of_neg hs,neg_neg]
    rfl
  · exact abs_of_pos hs

def recoverD (e:ℝ) (Y T:P) : P := C e*(Y-C (Y.coeff 0))+C e⁻¹*T

theorem recoverD_exact {e:ℝ} (he:e≠0) (Y K:P) :
    recoverD e Y (C e*K)=C e*(Y-C (Y.coeff 0))+K := by
  unfold recoverD
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ he,map_one,one_mul]

theorem zero_scale_excluded (B:R3) (A:R3) (i j:Fin 3) (h:minor A B i j≠0)
    {e:ℝ} (hB : B=e^2 • (fun _ : Fin 3 => 0)) : e≠0 := by
  intro he
  subst e
  apply h
  simp [hB,minor]

/-- More generally, the actual B=e²Φ(K) identity rules out any zero-scale
lift as soon as the chosen minor is nonzero. -/
theorem nonzero_scale_from_minor (A B V:R3) (i j:Fin 3) (h:minor A B i j≠0)
    {e:ℝ} (hB:B=e^2•V) : e≠0 := by
  intro he
  subst e
  apply h
  simp [hB,minor]

#print axioms recoverT_exact
#print axioms recoverScale_exact
#print axioms recoverScale_continuousAt
#print axioms nonzero_scale_from_minor
end
end MF01.General
