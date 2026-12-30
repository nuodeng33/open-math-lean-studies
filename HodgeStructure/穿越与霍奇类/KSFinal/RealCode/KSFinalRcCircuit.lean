import KSFinalRcParity

namespace KSFinal
namespace RealCode

open RealPairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem distance_witness (w : Counts ι) (s t : Choice ι) (i : ι) (h : s i ≠ t i) :
    w i ≤ distance w s t := by
  have h' : loss (s i) (t i) (w i) ≤ distance w s t :=
    Finset.single_le_sum (f := fun j => loss (s j) (t j) (w j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa [loss,h] using h'

theorem flip_distance (w : Counts ι) (s : Choice ι) (i : ι) :
    distance w (flip s i) s = w i := by
  unfold distance
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [loss,flip]
  · intro j _ hj; simp [loss,flip,hj]

theorem any_proper (u v : Counts ι) (i : ι) (e : u i = v i) :
    ∃ s ∈ evenCode ι, gain u v s = score u v := by
  obtain ⟨s,hs,h⟩ := puncture (winner u v) i
  refine ⟨s,hs,?_⟩
  unfold gain score
  apply Finset.sum_congr rfl
  intro j _
  by_cases z : j = i
  · subst j; simp [pick,e]
  · rw [h j z]; exact pick_best _ _

theorem odd_distance (u v : Counts ι) (odd : ones (winner u v) % 2 = 1) :
    ∃ i : ι, (∀ j, weight u v i ≤ weight u v j) ∧
      flip (winner u v) i ∈ evenCode ι ∧
      gain u v (flip (winner u v) i) + weight u v i = score u v ∧
      ∀ s ∈ evenCode ι, gain u v s + weight u v i ≤ score u v := by
  have ex : Nonempty ι := by
    by_contra! he
    simp [ones] at odd
  obtain ⟨i,_,lo⟩ := Finset.exists_min_image Finset.univ (weight u v) Finset.univ_nonempty
  have bestAt (j : ι) := lo j (Finset.mem_univ j)
  refine ⟨i,bestAt,flip_odd odd i,?_,?_⟩
  · simpa only [flip_distance] using missing_weight u v (flip (winner u v) i)
  intro s hs
  obtain ⟨k, hk⟩ : ∃ k, s k ≠ winner u v k := by
    by_contra! h
    rw [funext h,mem_even] at hs
    omega
  have := (bestAt k).trans (distance_witness (weight u v) s (winner u v) k hk)
  have := missing_weight u v s
  omega

def demandA (s : Choice ι) (n : ℕ) : Counts ι := fun i => if s i then 0 else 2*n
def demandB (s : Choice ι) (n : ℕ) : Counts ι := fun i => if s i then 2*n else 0

omit [DecidableEq ι] [Fintype ι] in
theorem demands (s : Choice ι) {n : ℕ} (hn : 0 < n) :
    winner (demandA s n) (demandB s n) = s ∧
    weight (demandA s n) (demandB s n) = (fun _ => 2*n) := by
  constructor <;> funext i
  · simp only [winner,demandA,demandB,best]
    rcases Bool.eq_false_or_eq_true (s i) with h|h <;> simp [h,hn]
  · simp only [weight,demandA,demandB,width]
    cases s i <;> simp

omit [DecidableEq ι] in
theorem demand_score (s : Choice ι) (n : ℕ) :
    score (demandA s n) (demandB s n) = Fintype.card ι * (2*n) := by
  have eq (i : ι) : max (demandA s n i) (demandB s n i) = 2*n := by
    unfold demandA demandB; cases s i <;> simp
  simp [score,eq]

end RealCode
end KSFinal
