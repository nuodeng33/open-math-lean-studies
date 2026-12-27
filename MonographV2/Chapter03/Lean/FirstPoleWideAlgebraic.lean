import FirstPoleWideOriginal

/-! Separate the first variation at a large constant ratio. The error is a polynomial in the two bounded products with that ratio. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]


open Peak.Wide

def variation (T V W L P O : K[X]) (z s r a b p : K) : K[X] :=
  3*(W*Peak.Wide.B s r)+C (2*z)*(Peak.Wide.B s r*Peak.Wide.B s r)+
  C (z*s^2)*E W 1 (z*s) (z*r)-Peak.Wide.lower T V W L P O z 1 (z*s) (z*r)-
  2*Peak.Wide.B a b*V+C p*X^3

theorem scaled_axis (s r z : K) :
    Peak.Wide.B (z*s) (z*r)=C z*Peak.Wide.B s r := by
  simp only [Peak.Wide.B,map_mul]
  ring

theorem scaled_cube (W : K[X]) (s r z : K) :
    cube W 1 (z*s) (z*r)=W*W+C z*(3*(W*Peak.Wide.B s r)+
        C (2*z)*(Peak.Wide.B s r*Peak.Wide.B s r)+C (z*s^2)*E W 1 (z*s) (z*r)) := by
  simp only [cube,scaled_axis s r z,map_mul,map_pow,map_ofNat,map_one]
  ring

theorem scaled_slope (V L P : K[X]) (z s r c : K) :
    let q := z^2*c
    C q * Peak.Wide.slope V L P z 1 (z*s) (z*r) =
      C z*(2*Peak.Wide.B (q*s) (q*r)*V-C (z*c*P.coeff 11)*X^3)-
      C (q*z)*P-C (2*q)*(L-C (P.coeff 11)*X^3) := by
  intro q
  rw [scaled_axis s r q]
  unfold Peak.Wide.slope
  rw [scaled_axis s r z]
  unfold q
  simp only [map_mul,map_pow,map_ofNat,map_one]
  ring

theorem scaled_main (T V W L P O : K[X]) (t s r c z : K) (e : z*t=1)
    (hv : Centered V 8) (hw : Centered W 4) (hl : L.natDegree≤6)
    (i : ℕ) (hi : 4 < i ∨ i=3) (eq : cut V i (Peak.main T V W L P O t c s r)=0) :
    let q := z^2*c
    let R := variation T V W L P O z s r (q*s) (q*r) (z*c*P.coeff 11);
    (-cut V i (W*W)) =
      2*q*(L.coeff i-(if i=3 then P.coeff 11 else 0))+q*z*cut V i P+z*cut V i R := by
  intro q R
  have y := scale_cut (T:=T) L P O z t c s r i hi.symm hv hw
  have m : cut V i (L-C (P.coeff 11)*X^3)=L.coeff i-(if i=3 then P.coeff 11 else 0) := by
    rw [cut,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,
      coeff_eq_zero_above hl (by decide : 6<8),coeff_X_pow,coeff_X_pow,
      ite_eq_right (by decide : (8:ℕ)≠3),mul_zero,sub_zero,zero_mul,sub_zero]
    by_cases h : i=3 <;> simp [h]
  rw [eq,mul_zero,e,scaled_cube,←cut_scale V i (z^2*c),scaled_slope,
    cut_sub,cut_sub,cut_scale,cut_scale,cut_scale,m,cut_add,cut_scale] at y
  unfold R variation q
  simp only [cut_sub,cut_add,cut_scale] at y ⊢
  linear_combination -y

#print axioms scaled_cube
#print axioms scaled_slope
#print axioms scaled_main
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
