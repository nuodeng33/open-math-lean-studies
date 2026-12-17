module

public import MAISDecayPointLaws

@[expose] public section

/-! Exact finite kernel rows of the two tilted laws, left and right.
All arithmetic below uses ordinary kernel reduction. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay
variable {X : Type} [MulAction S5 X] [DecidableEq X]

def ticket (p : Bool) (x y : X) := ∑ s ∈ permutations, if s • x = y then tiltWeight p s else 0

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem point_ticket :
    ticket false (0:Fin 5) 0 = 21600 ∧ ∀ y : Fin 5, y ≠ 0 →
      ticket false 0 y = 600 ∧ ticket false y 0 = 600 := by decide

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem pair_ticket :
    ticket true pair01 pair01 = 6300 ∧ ∀ y : TwoSet, y ≠ pair01 →
      ticket true pair01 y = 300 ∧ ticket true y pair01 = 300 := by decide

theorem ticket_law (p : Bool) (x y : X) :
    channel (tiltScore p) x y = ticket p x y / (totalWeight (tiltWeight p):ℝ) := by
  unfold ticket
  rw [Nat.cast_sum,permutations_eq_univ, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  by_cases he : s • x = y
  · simp only [he,if_true]
    exact tiltLaw_eq p s
  · simp only [if_neg he,Nat.cast_zero,zero_div]

theorem profile_tilt_point :
    Profile (0:Fin 5) (tiltScore false) (1/5) (10*(1/100)) := by
  have ht := (tilt_totals false).1
  apply constant_profile count_points
  · rw [ticket_law,point_ticket.1,ht]; norm_num
  · norm_num
  · intro y hy
    rw [ticket_law,(point_ticket.2 y hy).1,ht]; norm_num
  · intro y hy
    rw [ticket_law,(point_ticket.2 y hy).2,ht]; norm_num

theorem profile_tilt_pair :
    Profile pair01 (tiltScore true) (1/10) (30*(1/100)) := by
  have ht := (tilt_totals true).1
  apply constant_profile
  · apply action_count (x:=pair01)
    · intro y
      obtain ⟨s,_,hs⟩ := pair_trans y
      exact ⟨s,hs⟩
    · rw [orbit_certificates.1]; norm_num
  · rw [ticket_law,pair_ticket.1,ht]; norm_num
  · norm_num
  · intro y hy
    rw [ticket_law,(pair_ticket.2 y hy).1,ht]; norm_num
  · intro y hy
    rw [ticket_law,(pair_ticket.2 y hy).2,ht]; norm_num

#print axioms profile_tilt_point
#print axioms profile_tilt_pair
end
end MAIS.CosetSelection
