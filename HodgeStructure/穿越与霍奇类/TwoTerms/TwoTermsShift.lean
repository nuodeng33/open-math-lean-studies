import TwoTermsLeft

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem shift {d : ℕ} {f : ℚ → A} (h : Bound d f) :
    Bound (d+1) (fun t => t • f t) := by
  intro l
  obtain ⟨p,hp,ep⟩ := h l
  refine ⟨p*X, ?_, fun t => ?_⟩
  · exact natDegree_mul_le.trans (by simp [hp])
  · rw [eval_mul,eval_X,ep,map_smul,smul_eq_mul,mul_comm]

end TwoTerms
