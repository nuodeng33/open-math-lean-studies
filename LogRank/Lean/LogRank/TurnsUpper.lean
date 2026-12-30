module

public import LogRank.TurnsUniversal
public import LogRank.TurnsRate

/-! Unconditional budget for every prescribed message count of at least two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

open LogRankConjecture

theorem schedule_length (hk : 2 ≤ k) (w : ℕ) :
    (schedule (k-2) w).length = k := by
  simp only [schedule,tail,List.length_cons,List.length_replicate]
  omega

theorem schedule_sum (hk : 2 ≤ k) (b d : ℕ) :
    (schedule (k-2) (2*b*(d+1))).sum ≤ 2^110*k*b*(d+1) := by
  simp only [schedule,tail,List.sum_cons,List.sum_replicate,smul_eq_mul]
  have he : 4 + (k-2+1)*2^101 ≤ 2^109*k := by omega
  apply le_trans _ (by
    exact le_of_eq (show 2^109*k*(2*b*(d+1)) = 2^110*k*b*(d+1) by ring))
  apply le_trans _ (Nat.mul_le_mul_right (2*b*(d+1)) he)
  exact le_of_eq (by ring)

/-- For fixed k the worst-case exponent of the k-message problem
is at most 1/k, including the single output announcement in the cost. -/
theorem upper (k : ℕ) (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ∃ l : List ℕ,
      l.length = k ∧ ((l.sum:ℝ)+1) ≤ C*((r:ℝ)+1)^((k:ℝ)⁻¹+ε) ∧ Universal l r := by
  obtain ⟨C,hC,h⟩ := rates k hk hε
  refine ⟨C,hC,fun r => ?_⟩
  obtain ⟨d,b,hd,hh,_,hr,hb,he⟩ := h r
  refine ⟨_,schedule_length hk _,?_,by_power hk hb hr hh hd⟩
  apply le_trans _ he
  exact add_le_add_left (by exact_mod_cast schedule_sum hk b d) 1

end LogRank.Turns
