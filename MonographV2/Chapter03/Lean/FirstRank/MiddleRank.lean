import FirstRank.MiddleMem

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

open QuarterRank
variable {E : Type} [Field E] [CharZero E]

def middleConstraint {R : Type} [CommRing R] (v : Fin 16 → R) : R :=
  -2*v 0^5*v 2 + 4*v 0^5*v 7 + 6*v 0^4*v 2*v 1 - 9*v 0^4*v 1*v 7 + 4*v 0^3*v 2^2 - 6*v 0^3*v 2*v 1^2 - 4*v 0^3*v 2*v 3 - 10*v 0^3*v 2*v 7 + 2*v 0^3*v 2*v 15 - 2*v 0^3*v 4*v 1 + 2*v 0^3*v 6 + 5*v 0^3*v 1^2*v 7 + 10*v 0^3*v 3*v 7 - 7*v 0^3*v 7*v 15 - 8*v 0^2*v 2^2*v 1 + 2*v 0^2*v 2*v 4 + 2*v 0^2*v 2*v 1^3 + 8*v 0^2*v 2*v 1*v 3 + 15*v 0^2*v 2*v 1*v 7 - 4*v 0^2*v 2*v 1*v 15 + 4*v 0^2*v 4*v 1^2 - 2*v 0^2*v 4*v 3 - v 0^2*v 4*v 7 - 4*v 0^2*v 6*v 1 + 2*v 0^2*v 8 + v 0^2*v 1^3*v 7 - 15*v 0^2*v 1*v 3*v 7 + 10*v 0^2*v 1*v 7*v 15 - 2*v 0*v 2^3 + 4*v 0*v 2^2*v 1^2 + 4*v 0*v 2^2*v 3 + 6*v 0*v 2^2*v 7 - 2*v 0*v 2^2*v 15 - 2*v 0*v 2*v 6 - 4*v 0*v 2*v 1^2*v 3 - 4*v 0*v 2*v 1^2*v 7 + 2*v 0*v 2*v 1^2*v 15 - 2*v 0*v 2*v 3^2 - 12*v 0*v 2*v 3*v 7 + 2*v 0*v 2*v 3*v 15 + 10*v 0*v 2*v 7*v 15 - 2*v 0*v 4*v 1^3 + 2*v 0*v 4*v 1*v 7 + 2*v 0*v 4*v 1*v 15 + 2*v 0*v 6*v 1^2 + 2*v 0*v 6*v 3 - v 0*v 6*v 7 - 2*v 0*v 6*v 15 - 2*v 0*v 8*v 1 - v 0*v 1^4*v 7 + 4*v 0*v 1^2*v 3*v 7 - 2*v 0*v 1^2*v 7*v 15 + 6*v 0*v 3^2*v 7 - 9*v 0*v 3*v 7*v 15 + 3*v 0*v 7*v 15^2 + 2*v 2^3*v 1 - 2*v 2^2*v 4 - 4*v 2^2*v 1*v 3 - 4*v 2^2*v 1*v 7 + 2*v 2^2*v 1*v 15 - 2*v 2*v 4*v 1^2 + 4*v 2*v 4*v 3 - 2*v 2*v 4*v 15 + 2*v 2*v 6*v 1 - 2*v 2*v 8 - v 2*v 1^3*v 7 + 2*v 2*v 1*v 3^2 + 8*v 2*v 1*v 3*v 7 - 2*v 2*v 1*v 3*v 15 - 7*v 2*v 1*v 7*v 15 + 2*v 4*v 1^2*v 3 - v 4*v 1^2*v 7 - 2*v 4*v 1^2*v 15 - 2*v 4*v 3^2 + 2*v 4*v 3*v 15 + v 4*v 7*v 15 - 2*v 6*v 1*v 3 + v 6*v 1*v 7 + 2*v 6*v 1*v 15 + 2*v 8*v 3 - v 8*v 7 - 2*v 8*v 15 + v 1^3*v 3*v 7 - v 1^3*v 7*v 15 - 4*v 1*v 3^2*v 7 + 6*v 1*v 3*v 7*v 15 - 2*v 1*v 7*v 15^2

theorem middle_restrict (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1) :
    middleConstraint (middleInputs z) = 0 := by
  have he := H.r5
  rw [row5,hm,hy,middle_h z H hm hy,middle_j z H hm hy,middle_w z H hm hy,middle_x z H hm hy,middle_N z H hm hy,middle_p z H hm hy,middle_q z H hm hy,middle_o z H hm hy,middle_r z H hm hy,middle_s z H hm hy] at he
  change -2*z.A^5*z.B + 4*z.A^5*z.a + 6*z.A^4*z.B*z.K - 9*z.A^4*z.K*z.a + 4*z.A^3*z.B^2 - 6*z.A^3*z.B*z.K^2 - 4*z.A^3*z.B*z.M - 10*z.A^3*z.B*z.a + 2*z.A^3*z.B*z.f - 2*z.A^3*z.C1*z.K + 2*z.A^3*z.I + 5*z.A^3*z.K^2*z.a + 10*z.A^3*z.M*z.a - 7*z.A^3*z.a*z.f - 8*z.A^2*z.B^2*z.K + 2*z.A^2*z.B*z.C1 + 2*z.A^2*z.B*z.K^3 + 8*z.A^2*z.B*z.K*z.M + 15*z.A^2*z.B*z.K*z.a - 4*z.A^2*z.B*z.K*z.f + 4*z.A^2*z.C1*z.K^2 - 2*z.A^2*z.C1*z.M - z.A^2*z.C1*z.a - 4*z.A^2*z.I*z.K + 2*z.A^2*z.J + z.A^2*z.K^3*z.a - 15*z.A^2*z.K*z.M*z.a + 10*z.A^2*z.K*z.a*z.f - 2*z.A*z.B^3 + 4*z.A*z.B^2*z.K^2 + 4*z.A*z.B^2*z.M + 6*z.A*z.B^2*z.a - 2*z.A*z.B^2*z.f - 2*z.A*z.B*z.I - 4*z.A*z.B*z.K^2*z.M - 4*z.A*z.B*z.K^2*z.a + 2*z.A*z.B*z.K^2*z.f - 2*z.A*z.B*z.M^2 - 12*z.A*z.B*z.M*z.a + 2*z.A*z.B*z.M*z.f + 10*z.A*z.B*z.a*z.f - 2*z.A*z.C1*z.K^3 + 2*z.A*z.C1*z.K*z.a + 2*z.A*z.C1*z.K*z.f + 2*z.A*z.I*z.K^2 + 2*z.A*z.I*z.M - z.A*z.I*z.a - 2*z.A*z.I*z.f - 2*z.A*z.J*z.K - z.A*z.K^4*z.a + 4*z.A*z.K^2*z.M*z.a - 2*z.A*z.K^2*z.a*z.f + 6*z.A*z.M^2*z.a - 9*z.A*z.M*z.a*z.f + 3*z.A*z.a*z.f^2 + 2*z.B^3*z.K - 2*z.B^2*z.C1 - 4*z.B^2*z.K*z.M - 4*z.B^2*z.K*z.a + 2*z.B^2*z.K*z.f - 2*z.B*z.C1*z.K^2 + 4*z.B*z.C1*z.M - 2*z.B*z.C1*z.f + 2*z.B*z.I*z.K - 2*z.B*z.J - z.B*z.K^3*z.a + 2*z.B*z.K*z.M^2 + 8*z.B*z.K*z.M*z.a - 2*z.B*z.K*z.M*z.f - 7*z.B*z.K*z.a*z.f + 2*z.C1*z.K^2*z.M - z.C1*z.K^2*z.a - 2*z.C1*z.K^2*z.f - 2*z.C1*z.M^2 + 2*z.C1*z.M*z.f + z.C1*z.a*z.f - 2*z.I*z.K*z.M + z.I*z.K*z.a + 2*z.I*z.K*z.f + 2*z.J*z.M - z.J*z.a - 2*z.J*z.f + z.K^3*z.M*z.a - z.K^3*z.a*z.f - 4*z.K*z.M^2*z.a + 6*z.K*z.M*z.a*z.f - 2*z.K*z.a*z.f^2 = 0
  linear_combination he

theorem middle_dependent (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1) :
    ¬AlgebraicIndependent ℚ (middleInputs z) := by
  intro hi
  let P := middleConstraint (MvPolynomial.X : Fin 16 → MvPolynomial (Fin 16) ℚ)
  have hor : MvPolynomial.aeval (middleInputs z) P = 0 := by
    have he := middle_restrict z H hm hy
    simpa only [P,middleConstraint,map_add,map_neg,map_mul,map_sub,map_ofNat,map_pow,MvPolynomial.aeval_X] using he
  have hz : P = 0 := algebraicIndependent_iff.mp hi P hor
  have he := congrArg (MvPolynomial.aeval (![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] : Fin 16 → ℚ)) hz
  norm_num [P,middleConstraint] at he

theorem middle_impossible (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1)
    (hi : AlgebraicIndependent ℚ (fixed z)) : False := by
  let T := IntermediateField.adjoin ℚ (Set.range (middleInputs z))
  have Hf := middle_mem T z H hm hy (fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))
  have hk := readout_rank hi (fixed_mem T z Hf)
  exact (rank_range_dep _ (middle_dependent z H hm hy)).not_ge hk

#print axioms middle_restrict
#print axioms middle_impossible

end
end MultiplicationBudget.BReflection.FirstRank
