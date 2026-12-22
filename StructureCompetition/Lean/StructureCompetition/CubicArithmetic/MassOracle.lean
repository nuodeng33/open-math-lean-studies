module

public import StructureCompetition.CubicArithmetic.Radicals
public import StructureCompetition.CubicMenus.Solver

@[expose] public section

namespace StructureCompetition.CubicArithmetic

open StructureCompetition.CubicMenus

def exactOracle (F : ℕ → ℕ → Term) : MassOracle where
  step p i := testSum [F p (i+1),opposite (F p i)]
  bindStep p q g i :=
    testSum [F p (i+1),F q (g-(i+1)),opposite (F p i),opposite (F q (g-i))]
  single p i := testSum [F p i,⟨-1,0,0⟩]
  pair p q i j := testSum [F p i,F q j,⟨-1,0,0⟩]

theorem exactOracle_correct {F : ℕ → ℕ → Term} {b t w : ℝ}
    (hF : ∀ p i, 1 ≤ i → readTerm (F p i) = signCost b t w p i) :
    OracleCorrect (exactOracle F) b t w := by
  have hone : readTerm ⟨-1,0,0⟩ = -1 := by simp [readTerm]
  constructor
  · intro p i hi
    simp only [exactOracle,testSum_correct,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,read_opposite,hF p i hi,hF p (i+1) (by omega)]
    constructor <;> intro h <;> linarith
  · intro p q g i hi hig
    simp only [exactOracle,testSum_correct,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,read_opposite,hF p i hi,hF p (i+1) (by omega),
      hF q (g-i) (by omega),hF q (g-(i+1)) (by omega)]
    constructor <;> intro h <;> linarith
  · intro p i hi
    simp only [exactOracle,testSum_correct,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,hone,hF p i hi]
    constructor <;> intro h <;> linarith
  · intro p q i j hi hj
    simp only [exactOracle,testSum_correct,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,hone,hF p i hi,hF q j hj]
    constructor <;> intro h <;> linarith

def massOne (b w : ℚ) (p u : ℕ) : Term :=
  ⟨(p+u : ℚ)*(b+w/u),0,0⟩

def massTwo (b w : ℚ) (p u : ℕ) : Term :=
  ⟨(p+u : ℚ)*(b*b+w*w/u),2*b*w*(p+u : ℚ)/u,u⟩

theorem massOne_eval (b w : ℚ) (p u : ℕ) :
    readTerm (massOne b w p u) = signCost b 1 w p u := by
  simp [readTerm,massOne,signCost,div_eq_mul_inv,Real.rpow_neg_one]

theorem massTwo_eval (b w : ℚ) (p u : ℕ) (hu : 1 ≤ u) :
    readTerm (massTwo b w p u) = signCost b 2 w p u := by
  have hu' : 0 < (u:ℝ) := by positivity
  have hs : 0 < Real.sqrt (u:ℝ) := Real.sqrt_pos.mpr hu'
  have he : Real.sqrt (u:ℝ)^2 = (u:ℝ) := Real.sq_sqrt hu'.le
  have hr : (u:ℝ)^(-(1/(2:ℝ))) = 1/Real.sqrt (u:ℝ) := by
    rw [Real.rpow_neg hu'.le,← Real.sqrt_eq_rpow,one_div (Real.sqrt _)]
  unfold readTerm massTwo signCost
  push_cast
  rw [hr, Real.rpow_two]
  have he3 : Real.sqrt (u:ℝ)^3 = (u:ℝ)*Real.sqrt (u:ℝ) := by rw [pow_succ, he]
  field_simp
  ring_nf
  simp only [he,he3]
  ring

theorem oracleOne_correct (b w : ℚ) :
    OracleCorrect (exactOracle (massOne b w)) b 1 w :=
  exactOracle_correct fun p i _ => massOne_eval b w p i

theorem oracleTwo_correct (b w : ℚ) :
    OracleCorrect (exactOracle (massTwo b w)) b 2 w :=
  exactOracle_correct (massTwo_eval b w)

end StructureCompetition.CubicArithmetic
