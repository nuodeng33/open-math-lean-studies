import SecondPoleLinkLowPair
import SixthReciprocalTruncation

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 1300000
variable {R : Type} [CommRing R] [Nontrivial R]

/-- Exact comparison of the low constant coefficient and the actual
high intercept, valid before any specialization. -/
theorem low_cut_intercept {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11) (j : ℕ) :
    let V := vOf Y T
    let P := pOf Y T
    let R₀ := shiftR0 (Y/ₘT) V
    cut V P (3+j) = R₀.coeff (3+j)+P.coeff 11*(V.coeff j-V.coeff 5*V.coeff (3+j)) := by
  let V := vOf Y T
  let P := pOf Y T
  let e := P.coeff 11
  let x := P.coeff 8-e*V.coeff 5
  let D := C e*X^3+C x
  let B := P-D*V
  have hc (k : ℕ) : B.coeff (3+k)=P.coeff (3+k)-e*V.coeff k-x*V.coeff (3+k) := by
    unfold B D
    rw [add_mul,mul_assoc,coeff_sub,coeff_add,coeff_C_mul,Nat.add_comm 3 k,coeff_X_pow_mul,coeff_C_mul]
    ring
  have hV : Centered V 8 := v_top hy ht
  have hP : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ht)
  have hD : D.natDegree≤3 := bound_add_same (monomial_bound e 3) (by rw [natDegree_C];decide)
  have hu : B.natDegree≤11 :=
    bound_sub_same hP (natDegree_mul_le.trans (by rw [hV.degree];omega))
  have h₁ : B.natDegree≤10 := by
    refine degree_drop_of_coeff hu ?_ (by decide)
    rw [show (11:ℕ)=3+8 by decide,hc,hV.top,coeff_eq_zero_above hV.degree.le (by decide : 8<3+8)]
    change e-e*1-x*0=0
    ring
  have h₂ : B.natDegree≤9 := by
    refine degree_drop_of_coeff h₁ ?_ (by decide)
    rw [show (10:ℕ)=3+7 by decide,hc,show V.coeff 7=0 from hV.prev (by decide),
      coeff_eq_zero_above hV.degree.le (by decide : 8<3+7),show P.coeff (3+7)=0 from h10]
    ring
  have h₃ : B.natDegree≤8 := by
    refine degree_drop_of_coeff h₂ ?_ (by decide)
    rw [show (9:ℕ)=3+6 by decide,hc,coeff_eq_zero_above hV.degree.le (by decide : 8<3+6),
      show P.coeff (3+6)=V.coeff 6*e from h9]
    ring
  have h₄ : B.natDegree≤7 := by
    refine degree_drop_of_coeff h₃ ?_ (by decide)
    rw [show (8:ℕ)=3+5 by decide,hc,show V.coeff (3+5)=1 from hV.top]
    change P.coeff 8-e*V.coeff 5-x*1=0
    unfold x
    ring
  have hR : shiftR0 (Y/ₘT) V=B := by
    have h : P+T*V=Y/ₘT := modByMonic_add_div _ _
    exact (div_modByMonic_unique (T+D) B hV.monic
      ⟨by unfold B;linear_combination h,degree_lt_of_bound h₄ hV.monic hV.degree (by decide)⟩).2
  change cut V P (3+j)=(shiftR0 (Y/ₘT) V).coeff (3+j)+e*(V.coeff j-V.coeff 5*V.coeff (3+j))
  rw [hR,hc,cut]
  unfold x
  ring

#print axioms low_cut_intercept

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
