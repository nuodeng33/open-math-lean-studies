import FirstRank.LastMem

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

open QuarterRank
variable {E : Type} [Field E] [CharZero E]

def lastConstraint {R : Type} [CommRing R] (v : Fin 16 → R) : R :=
  v 0^3*v 8 - v 0^2*v 1*v 8 - 2*v 0*v 2*v 8 + v 0*v 3*v 8 + v 2*v 1*v 8 + v 4*v 8 - v 5*v 8

theorem last_restrict (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1) :
    lastConstraint (lastInputs z) = 0 := by
  have he := H.r3
  rw [row3,hm,hy,hf,last_h z H hm hy hf,last_j z H hm hy hf,last_w z H hm hy hf,last_x z H hm hy hf,last_a z H hm hy hf,last_o z H hm hy hf,last_q z H hm hy hf,last_b z H hm hy hf,last_r z H hm hy hf,last_s z H hm hy hf] at he
  change z.A^3*z.p - z.A^2*z.K*z.p - 2*z.A*z.B*z.p + z.A*z.M*z.p + z.B*z.K*z.p + z.C1*z.p - z.N*z.p = 0
  linear_combination he

theorem last_dependent (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1) :
    ¬AlgebraicIndependent ℚ (lastInputs z) := by
  intro hi
  let P := lastConstraint (MvPolynomial.X : Fin 16 → MvPolynomial (Fin 16) ℚ)
  have hor : MvPolynomial.aeval (lastInputs z) P = 0 := by
    have he := last_restrict z H hm hy hf
    simpa only [P,lastConstraint,map_add,map_neg,map_mul,map_sub,map_ofNat,map_pow,MvPolynomial.aeval_X] using he
  have hz : P = 0 := algebraicIndependent_iff.mp hi P hor
  have he := congrArg (MvPolynomial.aeval (![1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1] : Fin 16 → ℚ)) hz
  norm_num [P,lastConstraint] at he

theorem last_impossible (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1)
    (hi : AlgebraicIndependent ℚ (fixed z)) : False := by
  let T := IntermediateField.adjoin ℚ (Set.range (lastInputs z))
  have Hf := last_mem T z H hm hy hf (fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))
  have hk := readout_rank hi (fixed_mem T z Hf)
  exact (rank_range_dep _ (last_dependent z H hm hy hf)).not_ge hk

#print axioms last_restrict
#print axioms last_impossible

end
end MultiplicationBudget.BReflection.FirstRank
