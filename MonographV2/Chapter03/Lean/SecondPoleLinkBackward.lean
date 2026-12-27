import SecondPoleLinkWindowBase

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
variable {R : Type} [CommRing R] [Nontrivial R]

/-- The unknown degree-two and degree-one slots can also be recovered
from the mixed slot 19 when one of the directions loses its labels. -/
theorem backward_window {Y T U : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hu : Centered U 12) (y z : R) (h : T=U+(C y*X^2+C z*X)) :
    let V := vOf Y T
    let P := pOf Y T
    let B := U*U*V
    let a := T.coeff 10
    let b := T.coeff 9
    let A := V.coeff 6+a
    let D := V.coeff 5+b
    Y.coeff 22=B.coeff 22+2*y+P.coeff 10 ∧
    Y.coeff 21=B.coeff 21+2*z+a*P.coeff 11+P.coeff 9 ∧
    Y.coeff 19=B.coeff 19+2*(y*D+z*A)+T.coeff 8*P.coeff 11+
      b*P.coeff 10+a*P.coeff 9+P.coeff 7 := by
  let V := vOf Y T
  let P := pOf Y T
  let E := C y*X^2+C z*X
  let B := U*U*V
  let D := U*V
  have hv : Centered V 8 := v_top hy ht
  have hd : Centered D 20 := hu.mul hv
  have hp : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ht)
  have he : E.natDegree≤2 :=
    bound_add_same (monomial_bound y 2) ((natDegree_C_mul_le ..).trans (by rw [natDegree_X];decide))
  have he' : (E*E*V).natDegree≤12 := by
    have h' : (E*E).natDegree≤4 := natDegree_mul_le.trans (by omega)
    exact natDegree_mul_le.trans (by rw [hv.degree];omega)
  have hr : (Y%ₘT).natDegree<12 := rem_bound ht.monic ht.degree (by decide)
  have h1 : E.coeff 1=z := by unfold E;norm_num [coeff_C_mul,coeff_X_pow]
  have h2 : E.coeff 2=y := by unfold E;norm_num [coeff_C_mul,coeff_X_pow,coeff_X]
  have h0 : E.coeff 0=0 := by unfold E;norm_num [coeff_C_mul,coeff_X_pow]
  have h10 : T.coeff 10=U.coeff 10 := by
    rw [show T=U+E from h,coeff_add,coeff_eq_zero_above he (by decide : 2<10),add_zero]
  have h9 : T.coeff 9=U.coeff 9 := by
    rw [show T=U+E from h,coeff_add,coeff_eq_zero_above he (by decide : 2<9),add_zero]
  have h18 : D.coeff 18=V.coeff 6+T.coeff 10 := by
    unfold D
    rw [h10,coeff_window hu.degree.le hv.degree.le 18 (by decide)]
    norm_num [divWindow,hu.top,hv.top,show U.coeff 11=0 from hu.prev (by decide)]
    ring
  have h17 : D.coeff 17=V.coeff 5+T.coeff 9 := by
    unfold D
    rw [h9,coeff_window hu.degree.le hv.degree.le 17 (by decide)]
    norm_num [divWindow,hu.top,hv.top,show U.coeff 11=0 from hu.prev (by decide),
      show V.coeff 7=0 from hv.prev (by decide)]
    ring
  have hs (k : ℕ) (hk : 12<k) : Y.coeff k = B.coeff k+(T*P).coeff k+2*(E*D).coeff k := by
    have hY : Y=Y%ₘT+E*E*V+B+T*P+C 2*(E*D) := by
      have hp' : Y%ₘT+T*P+T*T*V=Y := v_decompose Y T
      rw [map_ofNat]
      unfold B D
      change T=U+E at h
      linear_combination -hp'+(T+U+E)*V*h
    conv_lhs => rw [hY]
    simp only [coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (hr.trans hk),
      coeff_eq_zero_above he' hk,zero_add]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have hh := hs 22 (by decide)
    rw [coeff_window ht.degree.le hp 22 (by decide),coeff_window he hd.degree.le 22 (by decide)] at hh
    norm_num [divWindow,ht.top,show T.coeff 11=0 from ht.prev (by decide),hd.top,h2] at hh
    linear_combination hh
  · have hh := hs 21 (by decide)
    rw [coeff_window ht.degree.le hp 21 (by decide),coeff_window he hd.degree.le 21 (by decide)] at hh
    norm_num [divWindow,ht.top,show T.coeff 11=0 from ht.prev (by decide),hd.top,h2,h1,show D.coeff 19=0 from hd.prev (by decide)] at hh
    linear_combination hh
  · have hh := hs 19 (by decide)
    rw [coeff_window ht.degree.le hp 19 (by decide),coeff_window he hd.degree.le 19 (by decide)] at hh
    norm_num [divWindow,ht.top,show T.coeff 11=0 from ht.prev (by decide),h0,h1,h2,h18,h17,show D.coeff 19=0 from hd.prev (by decide)] at hh
    linear_combination hh

#print axioms backward_window
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
