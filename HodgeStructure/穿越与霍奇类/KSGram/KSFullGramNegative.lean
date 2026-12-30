import KSFullGramShared

namespace KSGram
open KSFull NineTable
open scoped Matrix
noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

theorem restSquare (i : Fin 6) : P (rest i)*P (rest i) = -1 := by
  have k : ∀ j x, applyAfter (pcol (rest j)) (pcol (rest j)) x = diag (-1) x :=
    by decide +kernel
  rw [P,signedComp,funext (k i),signedDiag,neg_smul,one_smul]

theorem restAnti (i : Fin 6) : P (rest i)*chi = -(chi*P (rest i)) := by
  have k : ∀ j x, applyAfter (pcol (rest j)) chiS x =
       applyAfter (diag (-1)) (applyAfter chiS (pcol (rest j))) x :=
    by decide +kernel
  rw [P,chi,signedComp,funext (k i),←signedComp,←signedComp,signedDiag,neg_smul,
      one_smul,neg_mul,one_mul]

theorem restDistinct (i j : Fin 6) (h : i ≠ j) :
    P (rest i)*P (rest j) = -(P (rest j)*P (rest i)) := by
  have k : ∀ i j : Fin 6, i ≠ j → ∀ x, applyAfter (pcol (rest i)) (pcol (rest j)) x =
       applyAfter (diag (-1)) (applyAfter (pcol (rest j)) (pcol (rest i))) x :=
    by decide +kernel
  rw [P,P,signedComp,funext (k i j h),←signedComp,←signedComp,signedDiag,neg_smul,
      one_smul,neg_mul,one_mul]

theorem negAxis (i : Fin 6) : Negative A B D (S i) := by
  refine ⟨⟨(turnsFixed i).1,?_⟩,(ordinaryFrom quat.a (turnsFixed i).2.1).symm,
    (ordinaryFrom quat.b (turnsFixed i).2.2).symm,?_⟩
  · rw [S,liftP,←map_mul,restSquare,map_neg,map_one]
  rw [S,liftP,liftD,←map_mul,←map_mul,restAnti,map_neg]

theorem negAnti (i j : Fin 6) (h : i ≠ j) : S i * S j = -(S j * S i) := by
  rw [S,S,liftP,liftP,←map_mul,←map_mul,restDistinct i j h,map_neg]

theorem sympLength {T : M ℝ} (t : symplectic T) : inner T T = 32 := by
  rw [inner,t.1,neg_mul,t.2,neg_neg,Matrix.trace_one]
  simp [C]

end
end KSGram
