import SecondFiniteIdealCertificate
import SixthRatJetLiteral

namespace MF25.ReflectionSixthPacket.RatJet
noncomputable section
variable {E:Type*} [Field E] [Algebra ℚ E]

/-- The actual chart variable in the proven radix-64 rational evaluator. -/
def secondChartVar (j:ℕ):RP:=[(64^j,1)]

theorem secondChartVar_eval (n j:ℕ) (hj:j<n) (x:ℕ→E):evalR n x (secondChartVar j)=x j:=by
  unfold secondChartVar
  have H:=evalMKey_single x 1 (by decide) n 0 j hj
  simp only [one_mul,pow_one,zero_add] at H
  rw [evalR_literal x n (64^j) 1 (x j) H,map_one,one_mul]

/-- Exact divisor equality, including the pivot replacement expression. -/
def secondChartDivisorCheck (j:ℕ) (replacement divisor:RP):Bool:=
  decide (mergeRat (secondChartVar j) (negRat replacement)=divisor)

theorem secondChartDivisorCheck_sound (n j:ℕ) (hj:j<n) (x:ℕ→E) (replacement divisor:RP)
    (h:secondChartDivisorCheck j replacement divisor=true):
    evalR n x divisor=x j-evalR n x replacement:=by
  have H:mergeRat (secondChartVar j) (negRat replacement)=divisor:=of_decide_eq_true h
  rw [←H,evalR_merge,evalR_neg,secondChartVar_eval n j hj,sub_eq_add_neg]

/-- A recorded original nonzero rational pivot is a checked identity with
its explicit divisor, not an assumed formal substitution. -/
def secondChartPivotCheck (j:ℕ) (c:ℚ) (row replacement divisor:RP):Bool:=
  secondChartDivisorCheck j replacement divisor && decide (scaleRat c divisor=row) && decide (c≠0)

theorem secondChartPivotCheck_sound (n j:ℕ) (hj:j<n) (x:ℕ→E) (c:ℚ) (row replacement divisor:RP)
    (h:secondChartPivotCheck j c row replacement divisor=true) (hz:evalR n x row=0):
    x j=evalR n x replacement ∧ evalR n x divisor=0:=by
  simp only [secondChartPivotCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,hr⟩,hc⟩:=h
  have hh:algebraMap ℚ E c*evalR n x divisor=0:=by rw [←evalR_scale,hr,hz]
  have hdz:evalR n x divisor=0:=(mul_eq_zero.mp hh).resolve_left
    ((_root_.map_ne_zero (algebraMap ℚ E)).2 hc)
  have H:=secondChartDivisorCheck_sound n j hj x replacement divisor hd
  rw [hdz] at H
  exact ⟨sub_eq_zero.mp H.symm,hdz⟩

#print axioms secondChartVar_eval
#print axioms secondChartDivisorCheck_sound
#print axioms secondChartPivotCheck_sound
end
end MF25.ReflectionSixthPacket.RatJet
