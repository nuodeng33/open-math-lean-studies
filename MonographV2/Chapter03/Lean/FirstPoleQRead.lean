import FirstPoleProjectMap
import SixthReciprocalTruncation

/-! Explicit constant term of the reciprocal cubic. The coefficient of
P in slot j enters with coefficient one, even in degree three. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 17000

variable {K : Type} [Field K]

def freeQuot (V P : K[X]) :=
  C (P.coeff 11)*X^3+C (P.coeff 8-P.coeff 11*V.coeff 5)

theorem residual_product (V P : K[X]) (i : ℕ) (hi : 3 ≤ i) :
    (freeQuot V P*V).coeff i = P.coeff 11*V.coeff (i-3) +
      (P.coeff 8-P.coeff 11*V.coeff 5)*V.coeff i := by
  rw [freeQuot,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',ite_eq_left hi]

theorem reciprocal_const {P V T Q : K[X]} (hV : Centered V 8)
    (hp : P.natDegree≤11) (hQ : P+T*V=Q)
    (h10 : P.coeff 10=0) (h9 : P.coeff 9=V.coeff 6*P.coeff 11) :
    shiftR0 Q V=P-freeQuot V P*V := by
  let B := P-freeQuot V P*V
  have q : (freeQuot V P).natDegree≤3 := by
    unfold freeQuot
    compute_degree!
  have b11 : B.natDegree≤11 :=
    bound_sub_same hp (natDegree_mul_le.trans (by rw [hV.degree];omega))
  have v7 : V.coeff 7=0 := hV.prev (by decide)
  have b10 : B.natDegree≤10 := by
    refine degree_drop_of_coeff b11 ?_ (by decide)
    rw [show B=P-freeQuot V P*V from rfl,coeff_sub,residual_product _ _ 11 (by decide),
      coeff_eq_zero_above hV.degree.le (by decide : 8<11)]
    rw [show V.coeff (11-3)=1 from hV.top]
    ring
  have b9 : B.natDegree≤9 := by
    refine degree_drop_of_coeff b10 ?_ (by decide)
    rw [show B=P-freeQuot V P*V from rfl,coeff_sub,residual_product _ _ 10 (by decide),
      coeff_eq_zero_above hV.degree.le (by decide : 8<10)]
    rw [h10,show V.coeff (10-3)=0 from v7]
    ring
  have b8 : B.natDegree≤8 := by
    refine degree_drop_of_coeff b9 ?_ (by decide)
    rw [show B=P-freeQuot V P*V from rfl,coeff_sub,residual_product _ _ 9 (by decide),
      coeff_eq_zero_above hV.degree.le (by decide : 8<9)]
    change P.coeff 9-(P.coeff 11*V.coeff 6+(P.coeff 8-P.coeff 11*V.coeff 5)*0)=0
    rw [h9]
    ring
  have b7 : B.natDegree≤7 := by
    refine degree_drop_of_coeff b8 ?_ (by decide)
    rw [show B=P-freeQuot V P*V from rfl,coeff_sub,residual_product _ _ 8 (by decide),
      hV.top]
    change P.coeff 8-(P.coeff 11*V.coeff 5+(P.coeff 8-P.coeff 11*V.coeff 5)*1)=0
    ring
  exact (div_modByMonic_unique (T+freeQuot V P) B hV.monic
    ⟨by rw [←hQ];unfold B;ring,degree_lt_of_bound b7 hV.monic hV.degree (by decide)⟩).2

theorem slot_R0 {Y T : K[X]} (hy : Centered Y 32) (hT : Centered T 12)
    (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (i : ℕ) (hi : 3 ≤ i) :
    let V := vOf Y T
    let P := pOf Y T
    (shiftR0 (Y/ₘT) V).coeff i =
      P.coeff i - (P.coeff 11*V.coeff (i-3) +
        (P.coeff 8-P.coeff 11*V.coeff 5)*V.coeff i) := by
  have h : pOf Y T+T*vOf Y T=Y/ₘT := modByMonic_add_div _ _
  dsimp only
  rw [reciprocal_const (v_top hy hT) (Nat.le_of_lt_succ (p_bound hT)) h h10 h9,
    coeff_sub,residual_product _ _ _ hi]

#print axioms reciprocal_const
#print axioms slot_R0
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
