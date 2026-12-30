import KSFullGramPair

namespace KSGram
open KSClifford Finset
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N]

def rankOne (D : Mat ℝ N) : Op N where
  toFun X := (inner D X / 2) • D
  map_add' X Y := by rw [innerAdd,add_div,add_smul]
  map_smul' r X := by rw [innerScale,mul_div_assoc,←smul_smul,RingHom.id_apply]

theorem oneApply (D X : Mat ℝ N) : rankOne D X = (inner D X / 2) • D := rfl

theorem oneAtom (D : Mat ℝ N) (h : Dᵀ = -D) (i j : N) :
    rankOne D (atom i j) = D i j • D := by
  rw [oneApply,innerComm,innerAtom _ _ _ h]
  congr 1
  ring

theorem oneWedge (D : Mat ℝ N) (h : Dᵀ = -D) (a b c d : N) :
    alternate (rankOne D) a b c d = sq4 D a b c d := by
  simp only [alternate,oneAtom _ h,Matrix.smul_apply,smul_eq_mul,sq4]
  ring

theorem diffWedge (P Q : Op N) (a b c d : N) :
    alternate (P-Q) a b c d = alternate P a b c d - alternate Q a b c d := by
  simp only [alternate,LinearMap.sub_apply,Matrix.sub_apply]
  abel

theorem deleteAverage {D : Mat ℝ N} {P : Op N} (g : Average P 16)
    (h : Dᵀ = -D) (s : inner D D = 32) (m : P D = (16:ℝ) • D) :
    Average (P - rankOne D) 16 := by
  refine ⟨?_,?_,?_⟩
  · intro X Y
    have k (A B C : Mat ℝ N) : inner (A-B) C = inner A C - inner B C := by
      rw [inner,Matrix.transpose_sub,sub_mul,Matrix.trace_sub,inner,inner]
    rw [LinearMap.sub_apply,LinearMap.sub_apply,k,innerComm X,k,g.selfAdjoint,innerComm (P Y) X,
        oneApply,oneApply,innerComm ((_ : ℝ) • D) Y,innerScale,innerComm ((_ : ℝ) • D) X,innerScale,
        innerComm Y D,innerComm X D]
    ring
  · intro X hx
    rw [LinearMap.sub_apply,Matrix.transpose_sub,g.skew X hx,oneApply,
        Matrix.transpose_smul,h,smul_neg,neg_sub_neg,neg_sub]
  intro X
  have e : P (rankOne D X) = (16:ℝ) • rankOne D X := by
    rw [oneApply,map_smul,m,smul_comm]
  have f : rankOne D (P X) = (16:ℝ) • rankOne D X := by
    rw [oneApply,oneApply,←g.selfAdjoint,m,innerComm,innerScale,innerComm X D,smul_smul]
    congr 1
    ring
  have r : rankOne D (rankOne D X) = (16:ℝ) • rankOne D X := by
    rw [oneApply,oneApply,innerScale,s,smul_smul]
    congr 1
    ring
  rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_sub,g.square,e,f,r,
      sub_self,sub_zero,smul_sub]

end
end KSGram
