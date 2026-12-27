import FirstPoleColumns
import SecondPoleLinkLowSlots

/-! The seven projected equations are affine in the constant shift.
The coefficient of its square is the octic, which cancels exactly.
Only indices strictly above four are used in the displayed slope. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Tail
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000

variable {K : Type} [Field K]

theorem change_aux (O P D H L E V B J z u : K[X]) :
    O-(E+z)*P-(H+u*z)*(E+z+L)+(B+z)*(B+z)*V-(D+z)*J =
    O-E*P-H*(E+L)+B*B*V-D*J + z*(2*B*V-P-u*L)+z*(z*V)-
      z*(H+u*E+u*z+J) := by ring

def delta (V L P : K[X]) (t s r : K) :=
  2*small 0 s r*V-P-C (2*t)*L

def main (T V W L P O : K[X]) (t c s r : K) :=
  let B := small c s r
  let E := C t*W+B
  let D := dFactor T W t c s r
  let p := P.coeff 11
  O-E*P-(C (t^2)*W+C (2*t)*B)*(E+L)+B*B*V-
    D*(C (-(t*p))*X^3+C (-(s*p))*X+C (s^2-t*(P.coeff 8-V.coeff 5*p)-r*p))

theorem main_cut {T V W : K[X]} (L P O : K[X]) (t c s r : K) (i : ℕ) (hi : 4 < i)
    (hv : Centered V 8) (hw : Centered W 4) :
    cut V i (main T V W L P O t c s r)=
      cut V i (main T V W L P O t 0 s r)+c*cut V i (delta V L P t s r) := by
  let B := small 0 s r
  let E := C t*W+B
  let D := dFactor T W t 0 s r
  let p := P.coeff 11
  let J := C (-(t*p))*X^3+C (-(s*p))*X+C (s^2-t*(P.coeff 8-V.coeff 5*p)-r*p)
  let H := C (t^2)*W+C (2*t)*B
  have eb : small c s r=B+C c := by simp [B,small]
  have ed : dFactor T W t c s r=D+C c := by simp [D,dFactor]
  have ee : C t*W+small c s r=E+C c := by rw [eb,←add_assoc]
  have eh : C (t^2)*W+C (2*t)*small c s r=H+C (2*t)*C c := by
    rw [eb,mul_add,←add_assoc]
  have eq : main T V W L P O t c s r=main T V W L P O t 0 s r +
      C c*delta V L P t s r+C c*(C c*V)-C c*(H+C (2*t)*E+C (2*t)*C c+J) := by
    dsimp only [main]
    rw [ee,eh,eb,ed]
    exact change_aux O P D H L E V B J (C c) (C (2*t))
  have low : (H+C (2*t)*E+C (2*t)*C c+J).natDegree≤4 := by
    have b : B.natDegree≤4 := (small_bound 0 s r).trans (by decide)
    have e : E.natDegree≤4 := bound_add_same ((natDegree_C_mul_le ..).trans hw.degree.le) b
    have l : H.natDegree≤4 := bound_add_same ((natDegree_C_mul_le ..).trans hw.degree.le)
      ((natDegree_C_mul_le ..).trans b)
    have j : J.natDegree≤4 := by unfold J;compute_degree!
    exact bound_add_same (bound_add_same (bound_add_same l ((natDegree_C_mul_le ..).trans e))
      ((natDegree_C_mul_le ..).trans (by simp))) j
  have cutlow {Q : K[X]} (b : Q.natDegree≤4) : cut V i Q=0 := by
    rw [cut,coeff_eq_zero_above b hi,coeff_eq_zero_above b (by decide : 4<8),
      zero_mul,sub_zero]
  have vv : cut V i V=0 := by rw [cut,hv.top,one_mul,sub_self]
  rw [eq,cut_sub,cut_add,cut_add,cut_scale,cut_scale,cut_scale,cut_scale,vv,
    cutlow low,mul_zero,mul_zero,add_zero,sub_zero]

theorem delta_coeff (V L P : K[X]) (t s r : K) (i : ℕ) (hi : 2 ≤ i) :
    (delta V L P t s r).coeff i =
      2*(s*V.coeff (i-2)+r*V.coeff (i-1))-P.coeff i-2*t*L.coeff i := by
  have e : 2*small 0 s r*V=C 2*(C s*(X^2*V)+C r*(X^1*V)) := by
    rw [small,map_zero,map_ofNat,pow_one,add_zero]
    ring
  rw [delta,e,coeff_sub,coeff_sub,coeff_C_mul,coeff_add,coeff_C_mul,coeff_C_mul,
    coeff_C_mul,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left hi,ite_eq_left (by omega : 1 ≤ i)]

theorem delta_cut {V L : K[X]} (P : K[X]) (t s r : K) (i : ℕ) (hi : 2 ≤ i)
    (hv : Centered V 8) (hl : L.natDegree≤6) :
    cut V i (delta V L P t s r)=
      2*(s*V.coeff (i-2)+r*V.coeff (i-1))-P.coeff i-2*t*L.coeff i-
        (2*s*V.coeff 6-P.coeff 8)*V.coeff i := by
  rw [cut,delta_coeff _ _ _ _ _ _ _ hi,delta_coeff _ _ _ _ _ _ 8 (by decide),
    hv.prev (by decide),coeff_eq_zero_above hl (by decide : 6<8)]
  ring

#print axioms change_aux
#print axioms main_cut
#print axioms delta_coeff
#print axioms delta_cut
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
