module

public import LogRank.SquareSlotChain

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d n s N : ℕ} {v f : Key Z d → ℝ}
    {X A ε : ℝ}

/-- One bound for the endpoint and all interior increments.
The shared-slot price uses the product of the two actual read energies. -/
theorem increment (hv : central v) (j m : ℕ)
    {G P : Op Z d} (hp : FilterStep (hankel v) (reg m) P)
    (p : Pattern n) (hn : n ≤ d) :
    en (rawAt G (stage v j) p f - rawAt (G*P) (stage v j) p f) ≤
      routeFee d * (reg m * amp j ^ 2) *
      (en (read G f p.l)*en (read G f p.r)) := by
  have hw := reg_pos m
  refine (rawAt_step (stage_probe _ j) hv hp G p f).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (route_le hn) (by positivity)) (mul_nonneg (en_nn _) (en_nn _))

theorem terminal_piece (hv : central v) (hf : en f ≤ 1) (j : ℕ)
    (p : Pattern n) (hn : n ≤ d) :
    en (raw (stage v j) p f f - rawAt (stage v N) (stage v j) p f) ≤
      fee d * amp j ^ 2 * reg N := by
  have hi : Moment.Contractive (1 : Op Z d) := by
    intro x
    simp [Moment.test]
  have hm := increment (f := f) hv j N (G := 1) (step_of_shrink (stage_shrink _ N)) p hn
  rw [Matrix.one_mul] at hm
  apply hm.trans
  have hw := reg_pos N
  have hh : 0 ≤ routeFee d := zero_le_one.trans (routeFee_ge d)
  have hg : 0 ≤ cutFee d := zero_le_one.trans (cutFee_ge d)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (read_cap hi hf (p.limits.1.trans hn))
    (read_cap hi hf (p.limits.2.1.trans hn)) (en_nn _) hg)
    (by positivity)).trans_eq (by rw [fee]; ring)

theorem inside_piece (hv : central v) (j : ℕ) (hx : controlled v f N X)
    (ha : higher v f N s A) (hd : s+s ≤ d)
    (p : Pattern (s+s)) (hp : s < p.l ∨ s < p.r) (m : ℕ) (hm : m < N) :
    en (rawAt (stage v (m+1)) (stage v j) p f - rawAt (stage v m) (stage v j) p f) ≤
      16 * fee d * amp j ^ 2 * (X*A) * (reg m * amp m) := by
  obtain ⟨P,hP,he⟩ := stage_transition v m
  have hu := increment (f := f) hv j m (G := stage v (m+1)) hP p hd
  rw [he] at hu
  apply hu.trans
  have hw := reg_pos m
  have hh : 0 ≤ fee d := zero_le_one.trans (fee_ge d)
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (route_fee _) (by positivity))
    (pair_bound hx ha hd p hp _ hm) (mul_nonneg (en_nn _) (en_nn _))
    (by positivity)).trans_eq (by rw [amp_succ]; ring)

end LogRank.Square
