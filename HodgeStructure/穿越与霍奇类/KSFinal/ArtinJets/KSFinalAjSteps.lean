import KSFinalAjRealize

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

theorem tri_step (n : ℕ) : tri (n+1)=tri n+(n+1) := by
  rw [tri,tri,Nat.choose_succ_succ,Nat.choose_one_right,add_comm]

theorem total_zero (r : ℕ) : total r 0=2*tri r := by simp [total,bound,two_mul]

theorem total_end (r : ℕ) : total r r=tri r+r := by simp [total,bound,tri]

variable {r i j : ℕ}

theorem step (h : j<r) : total r j=total r (j+1)+(r-(j+1)) := by
  unfold total bound
  rw [show r-j=r-(j+1)+1 by omega,tri_step]
  omega

theorem antitone (hi : i≤j) (hj : j≤r) : total r j≤total r i := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have ht := step (show j<r by omega)
    have := ih (show j≤r by omega)
    omega

theorem strict (hi : i<j) (hj : j≤r) (hx : i+1<r) : total r j<total r i := by
  have he := step (show i<r by omega)
  have hm := antitone (show i+1≤j from hi) hj
  omega

theorem ceiling (hj : j≤r) : total r j≤2*tri r :=
  (antitone (Nat.zero_le _) hj).trans_eq (total_zero _)

theorem gap (hi : 0 < i) (hj : i<r) :
    total r (i-1)=total r i+(r-i) ∧ total r i=total r (i+1)+(r-i-1) := by
  have h := step (show i-1<r by omega)
  rw [Nat.sub_add_cancel hi] at h
  refine ⟨h,?_⟩
  rw [Nat.sub_sub]
  exact step hj

end ArtinJets
end
end KSFinal
