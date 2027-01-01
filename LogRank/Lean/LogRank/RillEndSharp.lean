module

public import LogRank.RillEndSchedule
public import LogRank.RillEndCoefficient

/-! The exact infimum of cost ratios subject to the schedule inequalities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun.Budget

open Real

/-- These are numerical ratios, independent of any communication problem. -/
def costs : Set ℝ :=
  {x | ∃ A W p j G : ℕ, 0 < p ∧ 0 < A ∧ Budget p W j G ∧ A*p ≤ 2*G ∧
    x = (W:ℝ) / √(2*(A:ℝ))}

theorem above {x : ℝ} (hx : x ∈ costs) : √8 < x := by
  obtain ⟨A,W,p,j,G,hp,ha,h,hi,rfl⟩ := hx
  exact h.barrier hp ha hi

theorem realized {n : ℕ} (hn : 8 ≤ n) :
    (output n:ℝ) / √(2*(input n:ℝ)) ∈ costs := by
  let p := 4*n^2
  have hw : energy n ≤ output n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show n+3 ≤ n+4 by omega) _)
  have ha : 0 < n-1 := by omega
  exact ⟨input n,output n,p,duration n p,first n p-10,by unfold p; positivity,
    by unfold input; positivity,schedule_budget hn le_rfl hw,
    (Nat.mul_le_mul_right p (input_le_capacity n)).trans (total_gain n p),rfl⟩

theorem sharp : IsGLB costs (√8) := by
  refine ⟨fun _ hx => (above hx).le,?_⟩
  intro c hc
  by_contra! h
  obtain ⟨n,hn,hlt⟩ := coefficient_lt h
  exact hlt.not_ge (hc (realized hn))

end LogRank.RillRun.Budget
