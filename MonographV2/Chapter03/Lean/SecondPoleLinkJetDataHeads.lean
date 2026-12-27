import SecondFiniteActualConstantProjection

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 120000
set_option maxRecDepth 15000

theorem finite_scale_determined {D K : Type} [CommRing D] [Field K] (ι : D →+* K)
    (hi : Function.Injective ι) (A B : K) (hA : A≠0) (hB : B≠0) (j : ℕ) :
    Function.Injective fun y : D =>
      finiteDualScaleMap (eval₂RingHom ι A) B (finiteScaleMonomial j y) := by
  intro x y h
  have hf := congrArg TrivSqZeroExt.fst h
  have hs := congrArg TrivSqZeroExt.snd h
  have hj : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases hj with hj|hj|hj|hj
  · simp only [finiteScaleMonomial,hj] at hf
    change (C x).eval₂ ι A=(C y).eval₂ ι A at hf
    rw [eval₂_C,eval₂_C] at hf
    exact hi hf
  · simp only [finiteScaleMonomial,hj] at hs
    change B*(C x).eval₂ ι A=B*(C y).eval₂ ι A at hs
    rw [eval₂_C,eval₂_C] at hs
    exact hi (mul_left_cancel₀ hB hs)
  · simp only [finiteScaleMonomial,hj] at hf
    change (C x*X).eval₂ ι A=(C y*X).eval₂ ι A at hf
    rw [eval₂_mul,eval₂_mul,eval₂_C,eval₂_C,eval₂_X] at hf
    exact hi (mul_right_cancel₀ hA hf)
  simp only [finiteScaleMonomial,hj] at hs
  change B*(C x*X).eval₂ ι A=B*(C y*X).eval₂ ι A at hs
  rw [eval₂_mul,eval₂_mul,eval₂_C,eval₂_C,eval₂_X] at hs
  exact hi (mul_right_cancel₀ hA (mul_left_cancel₀ hB hs))

theorem prefix_cons {R : Type} {m ℓ : ℕ} (a : R) (u v : Fin m→R)
    (j : Fin (m+1)) (hj : j.val<ℓ+1) (h : ∀ i : Fin m, i.val<ℓ → u i=v i) :
    Matrix.vecCons a u j=Matrix.vecCons a v j := by
  revert hj
  refine Fin.cases ?_ (fun i hi=>?_) j
  · intro _
    rfl
  rw [Matrix.cons_val_succ,Matrix.cons_val_succ]
  exact h i (Nat.lt_of_succ_lt_succ hi)

#print axioms prefix_cons

theorem finite_head_prefix {R : Type} [Zero R] (w : RowInput R) (e s r : R)
    (j : Fin 10) (hj : j.val<6) :
    finiteLowFieldValues {w with c:=0} e j=
      finiteLowFieldValues {w with x:=0,u:=0,c:=0,s:=s,r:=r} 0 j := by
  unfold finiteLowFieldValues
  refine prefix_cons (ℓ:=5) _ _ _ j hj (fun j hj=>?_)
  refine prefix_cons (ℓ:=4) _ _ _ j hj (fun j hj=>?_)
  refine prefix_cons (ℓ:=3) _ _ _ j hj (fun j hj=>?_)
  refine prefix_cons (ℓ:=2) _ _ _ j hj (fun j hj=>?_)
  refine prefix_cons (ℓ:=1) _ _ _ j hj (fun j hj=>?_)
  refine prefix_cons (ℓ:=0) _ _ _ j hj (fun j hj=>?_)
  exact (Nat.not_lt_zero _ hj).elim

#print axioms finite_scale_determined
#print axioms finite_head_prefix

end
end MultiplicationBudget.BReflection.Semilinear

