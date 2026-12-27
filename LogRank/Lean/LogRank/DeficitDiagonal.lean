module

public import LogRank.CalibratedRows

/-! For a retained row its own agreement set witnesses a
large diagonal entry in the deficit matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {K p : ℕ} {e : ℝ}

def agree (f : X → Y → Bool) (b : Bool) (x : X) : Finset Y :=
  univ.filter fun y => f x y = b

omit [Fintype X] in
theorem gap_agree [Nonempty Y] (he : 0 < e) (x : X) :
    gap f b K e (agree f b x) x =
      K - e*(K-gap f b K e univ x) := by
  have h1 : (∑ y ∈ agree f b x, SparsePhase.error f b x y) = 0 := by
    exact sum_eq_zero (fun y hy => by rw [SparsePhase.entry,
      ite_eq_left (show f x y = b from (mem_filter.mp hy).2)])
  have h2 : ((agree f b x).card:ℝ) + (∑ y, SparsePhase.error f b x y) =
      Fintype.card Y := by
    rw [agree,card_filter,Nat.cast_sum,← sum_add_distrib]
    conv_rhs => rw [← card_univ,← mul_one ((↑(univ : Finset Y).card):ℝ),
      ← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro y _
    rw [SparsePhase.entry]
    split <;> norm_num
  unfold gap
  rw [h1,card_univ,eq_sub_of_add_eq h2]
  field_simp
  ring

theorem Calibrated.diag [Nonempty Y] (h : Calibrated f b K p e) (hk : 8 ≤ K)
    (x : X) (hx : -4 ≤ gap f b K e univ x) :
    (K:ℝ)/4 ≤ gap f b K e (agree f b x) x := by
  rw [gap_agree h.pos]
  have hn : (8:ℝ) ≤ K := by exact_mod_cast hk
  nlinarith only [hn,h.half,mul_le_mul_of_nonneg_left h.half (Nat.cast_nonneg (α := ℝ) K),
    mul_le_mul_of_nonneg_left hx h.pos.le]

end LogRank.Correlation
