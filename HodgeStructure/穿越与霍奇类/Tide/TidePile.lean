import TideFirst

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

variable {I : Type} [Fintype I]

def bundle (u v w : I → Vec n) : ℚ := ∑ i, length (u i) (v i) (w i)
def feasible (p c : ℕ) (u v w : I → Vec n) := ∀ i,
  relation p c (u i) (v i) (w i) ∧ integral (u i) ∧ integral (v i) ∧ integral (w i)
def exclusive (p c : ℕ) (u v w : I → Vec n) := ∃ i,
  probe p c (u i) (v i) (w i) ∧ ∀ j, j ≠ i → u j=0 ∧ v j=0 ∧ w j=0

theorem length_pos (u v w : Vec n) : 0 ≤ length u v w :=
  add_nonneg (add_nonneg (size_pos u) (size_pos v)) (size_pos w)

theorem length_zero {u v w : Vec n} (h : length u v w ≤ 0) : u=0 ∧ v=0 ∧ w=0 := by
  have := size_pos u
  have := size_pos v
  have := size_pos w
  unfold length at h
  exact ⟨size_zero (by linarith),size_zero (by linarith),size_zero (by linarith)⟩

theorem lift_one {u v w : I → Vec n} (i : I) : length (u i) (v i) (w i) ≤ bundle u v w :=
  single_le_sum (f:=fun j => length (u j) (v j) (w j))
    (fun _ _ => length_pos _ _ _) (mem_univ i)

theorem others_zero {u v w : I → Vec n} (i j : I) (hj : j ≠ i)
    (hb : bundle u v w ≤ length (u i) (v i) (w i)) : u j=0 ∧ v j=0 ∧ w j=0 := by
  classical
  have he := sum_le_sum_of_subset_of_nonneg (f:=fun k => length (u k) (v k) (w k))
    (subset_univ ({j,i}:Finset I)) (fun _ _ _ => length_pos _ _ _)
  rw [sum_pair hj] at he
  unfold bundle at hb
  exact length_zero (by linarith)

theorem only {p c : ℕ} (hp : 3 ≤ p) (hc : 2 ≤ c) (hn : 9*p^2 ≤ n)
    {u v w : I → Vec n} (he : feasible p c u v w) (hb : bundle u v w ≤ limit p c) :
    (u=w ∧ v=w) ∨ exclusive p c u v w := by
  by_cases h : ∀ i, u i=w i ∧ v i=w i
  · exact Or.inl ⟨funext fun i => (h i).1,funext fun i => (h i).2⟩
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨hr,hu,hv,hw⟩ := he i
  have hd := (classify hp hc hn (u i) (v i) (w i)).mp
    ⟨⟨hr,hu,hv,hw,hi⟩,(lift_one i).trans hb⟩
  have hl := (budget_probe hp hc (by nlinarith) hd).2.2.2.2.1
  exact Or.inr ⟨i,hd,fun j hj => others_zero i j hj (hb.trans_eq hl.symm)⟩

theorem exclusive_cost {p c : ℕ} (hp : 3 ≤ p) (hc : 2 ≤ c) (hn : 9*p^2 ≤ n)
    {u v w : I → Vec n} (h : exclusive p c u v w) :
    bundle u v w = limit p c ∧ ¬ (u=w ∧ v=w) := by
  obtain ⟨i,hi,hj⟩ := h
  obtain ⟨_,_,_,_,hl,hne⟩ := budget_probe hp hc (by nlinarith) hi
  refine ⟨?_,fun h => hne (congrFun h.1 i)⟩
  rw [bundle,sum_eq_single i]
  · exact hl
  · intro j _ hneq
    obtain ⟨ha,hb,hd⟩ := hj j hneq
    simp [length,ha,hb,hd,size]
  · simp

end
end ShortLevel
