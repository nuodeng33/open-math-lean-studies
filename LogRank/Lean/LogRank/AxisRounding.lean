module

public import LogRank.AxisLift

/-! Rounding the restrictions on an axis uses inverse-linear precision, independently of the number of columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}


def target (a : ℕ) := 64*(a+1)
def fan (a : ℕ) := 8*(a+1)*(target a+1)

theorem target_room (a : ℕ) : 4 * height (target a) + 2 ≤ target a := by
  have hs : target a ≤ 2^(6+(a+1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left 64 Nat.lt_two_pow_self.le
  have ht := height_mono hs
  rw [show height (2^(6+(a+1))) = 6+(a+1)+1 by rw [height,Nat.log_pow (by decide)]] at ht
  unfold target at *
  omega

variable [Fintype X] [Fintype Y]

theorem round_low {f : X → Y → Bool} (R : Matrix X Y ℝ)
    (hr : R.rank ≤ a+1) (he : ∀ x y, |bitMatrix f x y - R x y| < linearRadius (target a)) :
    (bitMatrix f).rank ≤ target a := by
  let L := Submodule.span ℝ (Set.range R.row)
  have hh : finrank ℝ L ≤ (target a+1)/2 := R.finrank_span_range_row.trans_le
    (hr.trans (by unfold target;omega))
  have ht : Thin f (trimmedRank (target a)) univ := by
    apply linear_thin (target_room a) L hh
    intro x _
    refine ⟨R.row x,Submodule.subset_span (Set.mem_range_self x),?_⟩
    rw [dist_pi_lt_iff (linearRadius_pos _)]
    exact fun y => by rw [Real.dist_eq]; exact he _ _
  exact ((thin_univ_iff f _).mp ht).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))

omit [Fintype X] in
theorem rounded_axis (g : X → Y → Bool) (R : Matrix X Y ℝ)
    (hr : R.rank ≤ a) (l : Z → X) [Fintype Z] (x₀ : X)
    (he : ∀ z y, |(bitMatrix g - R) (l z) y - (bitMatrix g - R) x₀ y| <
      linearRadius (target a)) :
    (bitMatrix fun z y => g (l z) y).rank ≤ target a := by
  let T := vecMulVec (fun _ : Z => (1:ℝ)) (fun y => R x₀ y - bitMatrix g x₀ y)
  apply round_low (R.submatrix l id - T)
  · exact (rank_sub _ _).trans (Nat.add_le_add ((R.rank_submatrix_le _ _).trans hr)
      (rank_vecMulVec_le _ _))
  intro z y
  apply lt_of_eq_of_lt _ (he z y)
  congr 1
  change bitMatrix g (l z) y - (R (l z) y - 1 * (R x₀ y - bitMatrix g x₀ y)) = _
  simp only [Matrix.sub_apply]
  ring

end LogRank.Axis
