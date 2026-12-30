import KSFullRatLines

namespace KSGram
open KSFull
open scoped Matrix
noncomputable section

variable {X H : M ℝ} {u v w : V6}

theorem qPlus {P : Op C} (x : QMatrix (P X)) (h : QLine H) : QMatrix (plus H P X) := by
  rw [plusApply]
  exact x.add (h.conj x)

theorem qMinus {P : Op C} (x : QMatrix (P X)) (h : QLine H) : QMatrix (minus H P X) := by
  rw [minusApply]
  exact x.sub (h.conj x)

theorem qCore (a : QRay u) (b : QRay v) (i j : C) :
    QMatrix (core A B D (negVec u) (negVec v) (atom i j)) := by
  rw [core,LinearMap.sub_apply,oneAtom D quat.d.1]
  apply QMatrix.sub _ (qD.scale (qD.entry _ _))
  apply qMinus _ b.line
  apply qMinus _ a.line
  apply qPlus _ qB.line
  apply qPlus _ qA.line
  exact qAtom i j

theorem qResidual (a : QRay u) (b : QRay v) (i : Fin 6) :
    QMatrix (residual u v i) :=
  ((qS i).sub (a.conjugateSum i)).sub (b.conjugateSum i)

theorem qPieces (a : QRay u) (b : QRay v) (t : Positions) : QLine (pieces u v t) := by
  rcases t with ⟨i,j⟩|_|_|i
  · exact (qCore a b i j).line
  · exact qD.line
  · exact b.line.mul a.line
  exact (qResidual a b i).line

theorem qBridge (c : QRay w) : QLine (bridge w) := (c.line.mul qA.line).neg

theorem qShifted (a : QRay u) (b : QRay v) (c : QRay w) (t : Paired) :
    QLine (shifted u v w t) := by
  rcases t with i|i
  · exact (qBridge c).real (qPieces a b _)
  exact (qBridge c).imag (qPieces a b _)

theorem qLine : QRay line := by
  refine ⟨Real.sqrt 3,⟨by positivity,?_⟩,?_⟩
  · rw [Real.sq_sqrt (by norm_num)]
    exact ⟨3,by norm_num⟩
  rw [line,smul_smul,mul_inv_cancel₀ (by positivity : Real.sqrt 3 ≠ 0),one_smul]
  intro i
  fin_cases i <;> simp [diagonal,QCoeff.zero,QCoeff.one,QCoeff.one.neg]

theorem qBasis : QRay ray0 ∧ QRay ray1 ∧ QRay ray2 := by
  refine ⟨QAxis.ray ?_,QAxis.ray ?_,QAxis.ray ?_⟩
  all_goals intro i; fin_cases i <;> simp [ray0,ray1,ray2,QCoeff.zero,QCoeff.one]

end
end KSGram
