import KSFullGramSigned

namespace KSGram
open KSFull KSEnergy KSClifford KSClifford.System Finset
open scoped Matrix
noncomputable section

def F := factors A B D S

theorem frameTotal : Fintype.card (Family C) = 4120 := by
  simp [Family,C]

theorem standardAxis : (fibre ℝ).rotation cp cq = A := by
  rw [A,liftP,centerRotation]
  rfl

theorem standardInverse : (fibre ℝ).invPlane ch = -A := by
  have e := ((fibre ℝ).matched centerFrame).inverse
  rw [centerMetric,one_mul,standardAxis] at e
  exact neg_eq_iff_eq_neg.mp e.symm

theorem signsOn : (fibre ℝ).ν = ![1,1,1,-1,-1,-1,-1,-1,-1] := by
  funext i
  rw [fibreNu]
  change Rat.castHom ℝ (eps i:ℚ) = _
  rw [signs]
  fin_cases i <;> norm_num

theorem splitOmega (a b c d : C) :
    (fibre ℝ).omega a b c d = sq4 A a b c d + sq4 B a b c d + sq4 (B*A) a b c d -
       ∑ k, sq4 (S k) a b c d := by
  rw [thirdAxis]
  simp [System.omega,signsOn,A,B,S,rest,Fin.sum_univ_succ]
  ring

theorem centerZ : uSquare F = zL ℝ := by
  funext a b c d
  rw [F,actualMass quat,overField]
  change _ = -5632 * (fibre ℝ).omega a b c d + -1536 * sq4 D a b c d
  rw [splitOmega]
  ring

theorem centerGood (i : Family C) :
    (F i)ᵀ = -F i ∧ primitive ((fibre ℝ).rotation cp cq) ((fibre ℝ).invPlane ch) (F i) := by
  rw [standardAxis,standardInverse]
  exact goodFactors quat S turnsFixed i

theorem centerSum : intensity (1:M ℝ) F = 4096000 := by
  have v := (fibre ℝ).matched centerFrame
  rw [centerMetric] at v
  have k := (sharp v faithfulOne F (fun i => (centerGood i).1)).mpr (fun i => (centerGood i).2)
  rw [centerZ,chargeExact ch centerFrame.2.1] at k
  linarith

end
end KSGram
