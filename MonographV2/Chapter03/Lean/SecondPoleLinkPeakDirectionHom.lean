import SecondPoleLinkPeakDirectionAffine

/- Weighted homogenization and the second normalization at infinity.
The a-exponent is restored term by term. The gain of two powers of the
secondary scale in the w-column holds only for the adjusted rows. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

def wt : Fin 11→ℕ := ![2,2,3,4,4,5,6,0,0,2,4]
def wtRow : Fin 11→ℕ := ![5,7,6,7,9,11,10,11,13,12,13]
def upper : Fin 11→ℕ := ![0,0,1,0,0,1,0,0,0,0,0]
def lower : Fin 11→ℕ := ![0,0,0,0,0,0,0,2,0,0,0]
def mainWt (e : Fin 11→ℕ) :=
  2*e 0+2*e 1+3*e 2+4*e 3+4*e 4+5*e 5+6*e 6+2*e 9+4*e 10

theorem three_degrees (e : Fin 11→ℕ) :
    weightedNatDegree wt e=mainWt e ∧
    weightedNatDegree upper e=e 2+e 5 ∧
    weightedNatDegree lower e=2*e 7 := by
  have base (q : Fin 11→ℕ) : weightedNatDegree q e=
      q 0*e 0+(q 1*e 1+(q 2*e 2+(q 3*e 3+(q 4*e 4+(q 5*e 5+
        (q 6*e 6+(q 7*e 7+(q 8*e 8+(q 9*e 9+(q 10*e 10+0)))))))))) := by
    simp only [weightedNatDegree,Fin.sum_univ_succ,Fin.sum_univ_zero]
    rfl
  rw [base,base,base]
  change 2*e 0+(2*e 1+(3*e 2+(4*e 3+(4*e 4+(5*e 5+
    (6*e 6+(0*e 7+(0*e 8+(2*e 9+(4*e 10+0))))))))))=mainWt e ∧
    0*e 0+(0*e 1+(1*e 2+(0*e 3+(0*e 4+(1*e 5+
    (0*e 6+(0*e 7+(0*e 8+(0*e 9+(0*e 10+0))))))))))=e 2+e 5 ∧
    0*e 0+(0*e 1+(0*e 2+(0*e 3+(0*e 4+(0*e 5+
    (0*e 6+(2*e 7+(0*e 8+(0*e 9+(0*e 10+0))))))))))=2*e 7
  simp only [mainWt,zero_mul,zero_add,one_mul,add_zero,add_assoc,and_self]

def powerA (j : Fin 11) (t : Term) := wtRow j-mainWt t.e
def powerL (j : Fin 11) (t : Term) :=
  (powerA j t+t.e 2+t.e 5-2*t.e 7)/2
def useU (j : Fin 11) : Bool := decide (1≤j.val ∧ j.val≤3)
def useC (j : Fin 11) : Bool := decide (4≤j.val)

def good (j : Fin 11) (t : Term) := decide (
    powerA j t+mainWt t.e=wtRow j ∧
    powerA j t+(t.e 2+t.e 5)=2*t.e 7+wtRow j%2+2*powerL j t ∧
    t.e 4≤(if useU j then 1 else 0) ∧
    t.e 6≤(if useC j then 1 else 0))

theorem exact_weights (j : Fin 11) : (polys j).all (good j)=true := by
  fin_cases j <;> decide +kernel

theorem degrees (j : Fin 11) (t : Term) (h : t∈polys j) :
    powerA j t+weightedNatDegree wt t.e=wtRow j ∧
    powerA j t+weightedNatDegree upper t.e=
      weightedNatDegree lower t.e+wtRow j%2+2*powerL j t ∧
    t.e 4≤(if useU j then 1 else 0) ∧ t.e 6≤(if useC j then 1 else 0) := by
  obtain ⟨w,u,l⟩ := three_degrees t.e
  rw [w,u,l]
  exact of_decide_eq_true (List.all_eq_true.mp (exact_weights j) t h)

def liftTerm {K : Type} [CommRing K] (a l : K) (x : Fin 11→K) (j : Fin 11) (t : Term) :=
  a^(powerA j t)*l^(powerL j t)*termEval x t
def liftRow {K : Type} [CommRing K] (a l : K) (x : Fin 11→K) (j : Fin 11) :=
  ((polys j).map (liftTerm a l x j)).sum

theorem physical_scale {K : Type} [Field K] {ρ : K} (nz : ρ≠0) (x y : Fin 11→K)
    (h : ∀ i, x i=ρ^(wt i)*y i) (j : Fin 11) :
    evalTerms (polys j) x=ρ^(wtRow j)*liftRow ρ⁻¹ 1 y j := by
  have e (t : Term) (ht : t∈polys j) :
      termEval x t=ρ^(wtRow j)*liftTerm ρ⁻¹ 1 y j t := by
    unfold liftTerm termEval
    rw [weighted_monomial_scale ρ wt t.e x y h,one_pow,mul_one,inv_pow,
      ←(degrees j t ht).1,pow_add]
    field_simp
  unfold evalTerms liftRow
  rw [List.map_congr_left e,List.sum_map_mul_left]

#print axioms wt
#print axioms wtRow
#print axioms upper
#print axioms lower
#print axioms mainWt
#print axioms three_degrees
#print axioms powerA
#print axioms powerL
#print axioms useU
#print axioms useC
#print axioms good
#print axioms exact_weights
#print axioms degrees
#print axioms liftTerm
#print axioms liftRow
#print axioms physical_scale

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
