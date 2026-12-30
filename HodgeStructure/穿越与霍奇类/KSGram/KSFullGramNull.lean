import KSFullGramReal

namespace KSGram
open KSFull KSClifford KSClifford.System Finset
open scoped Matrix
noncomputable section

def bridge (w : V6) := -(negVec w * A)

theorem bridgeSymmetric (w : V6) : (bridge w)ᵀ = bridge w :=
  (Matrix.transpose_neg _).trans (congrArg Neg.neg
    (symmetricProduct (vecCommutes w).1 quat.a.1 (vecCommutes w).2.1))

theorem bridgeSpin (w : V6) :
    (fibre ℝ).vec (liftNeg w) * (fibre ℝ).vec ch = bridge w := by
  have a : (fibre ℝ).plane ch = A := by simp [plane_apply,ch,A,Fin.sum_univ_succ]
  have b : (fibre ℝ).plane (liftNeg w) = negVec w := by
    have z : tail6 (liftNeg w) = w := by funext i; fin_cases i <;> rfl
    rw [planeAll,z]
    simp [liftNeg]
  rw [vecByPlane,vecByPlane,a,b,neg_mul_neg,Matrix.mul_assoc,←Matrix.mul_assoc D,quat.da,
     Matrix.mul_assoc A,quat.d.2,mul_neg,mul_one,mul_neg,bridge]

theorem vecScales (x : VR) :
    scales ((fibre ℝ).vec x) ((fibre ℝ).dot x x ^ 2) (zL ℝ) := by
  rw [overField]
  exact linearScale _ _ ((fibre ℝ).scaleOmega x) (quadraticScale ((fibre ℝ).scaleChi x))

theorem bridgeScale {w : V6} (h : vdot w w = 1) :
    scales (bridge w) 1 (zL ℝ) ∧ scales (1+bridge w) 0 (zL ℝ) ∧ scales (1-bridge w) 0 (zL ℝ) := by
  have p : (fibre ℝ).dot (liftNeg w) (liftNeg w) = -1 := by
    simp [dotF,liftNeg]
    simp [vdot,Fin.sum_univ_succ] at h
    linarith
  have t : (fibre ℝ).dot ch (liftNeg w) = 0 := by simp [dotF,ch,liftNeg]
  have r := ((fibre ℝ).dot_swap (liftNeg w) ch).trans t
  have m := centerFrame.2.1
  have a := composeScale (vecScales (liftNeg w)) (vecScales ch)
  have b := composeScale (vecScales (ch+liftNeg w)) (vecScales ch)
  have c := composeScale (vecScales (ch-liftNeg w)) (vecScales ch)
  have y : (fibre ℝ).vec (ch+liftNeg w) = (fibre ℝ).vec ch + (fibre ℝ).vec (liftNeg w) := by
    simp only [vec,Pi.add_apply,add_smul,sum_add_distrib]
  rw [bridgeSpin,p,m] at a
  rw [y,add_mul,vecSquare,bridgeSpin,dotMore,dot_a,dot_a,t,r,p,m] at b
  rw [vecSub,sub_mul,vecSquare,bridgeSpin,dotLeft,dot_s,dot_s,t,r,p,m] at c
  norm_num at a b c
  exact ⟨a,b,c⟩

theorem bridgeZ {w : V6} (h : vdot w w = 1) : quarter (bridge w) (zL ℝ) = zL ℝ := by
  obtain ⟨a,b,c⟩ := bridgeScale h
  exact fixes a b c

end
end KSGram
