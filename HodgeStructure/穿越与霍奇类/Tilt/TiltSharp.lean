import TiltHeight

namespace TiltChoice
open Matrix Finset
noncomputable section
variable {n : ℕ} {M : ℤ} {Q : Matrix (Fin n) (Fin n) ℤ}

def contrast (n : ℕ) (M : ℤ) : Fin (n+2) → ℤ :=
  fun i => if i.val = 0 then M else if i.val = 1 then -1 else 0

def screen (n : ℕ) (M : ℤ) := vecMulVec (contrast n M) (contrast n M)

theorem symmetric_screen (n : ℕ) (M : ℤ) : (atReal (screen n M)).IsSymm := by
  ext i j
  simp [atReal,screen,vecMulVec,mul_comm]

theorem trace_screen (n : ℕ) (M : ℤ) : (screen n M).trace = M^2+1 := by
  simp [Matrix.trace,Matrix.diag,screen,vecMulVec,contrast,Fin.sum_univ_succ,sq]

theorem real_screen (n : ℕ) (M : ℤ) :
    atReal (screen n M) = vecMulVec (fun i => (contrast n M i : ℝ))
      (fun i => (contrast n M i : ℝ)) := by
  ext i j
  simp [atReal,screen,vecMulVec]

theorem cost_screen (n : ℕ) (M : ℤ) (x : Fin (n+2) → ℝ) :
    cost (atReal (screen n M)) x = ((M : ℝ) * x 0 - x (Fin.succ 0))^2 := by
  let a := fun i => (contrast n M i : ℝ)
  have hc : a ⬝ᵥ x = (M : ℝ) * x 0 - x (Fin.succ 0) := by
    simp [a,dotProduct,contrast,Fin.sum_univ_succ, sub_eq_add_neg]
  unfold cost
  rw [real_screen,Matrix.vecMulVec_mulVec,dotProduct_smul,dotProduct_comm x]
  change (a ⬝ᵥ x) * (a ⬝ᵥ x) = _
  rw [hc,sq]

theorem sharp (n : ℕ) (M : ℤ) :
    (atReal (screen n M)).IsSymm ∧ (∀ x, 0 ≤ cost (atReal (screen n M)) x) ∧
    cost (atReal (screen n M)) (radix _ M) = 0 ∧
    screen n M ≠ 0 ∧ (screen n M).trace = M^2+1 := by
  refine ⟨symmetric_screen n M,fun x => ?_,?_,?_,trace_screen n M⟩
  · rw [cost_screen]; positivity
  · simp [cost_screen,radix]
  · intro h
    have he := trace_screen n M
    rw [h,Matrix.trace_zero] at he
    nlinarith [sq_nonneg M]

theorem sharp_threshold (n : ℕ) (hm : M ≠ 0) (R : ℤ) :
    (∀ Q : Matrix (Fin (n+2)) (Fin (n+2)) ℤ,
      (atReal Q).IsSymm → Around (atReal Q) (radix _ M) → Q.trace ≤ R →
      cost (atReal Q) (radix _ M) = 0 → Q = 0) ↔ R < M^2+1 := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨hs,hp,he,hne,ht⟩ := sharp n M
    exact hne (h _ hs (worldwide hp _) (ht.le.trans hn) he)
  · intro hr D hs ha ht he
    exact rigidity hm hs ha he (ht.trans_lt hr)

end
end TiltChoice
