module

public import RankCompetition.NR01.TransferSource
public import RankCompetition.NR01.TransferWindow

/-! Lower bound for the leading coefficient of a profile off the
source. Each unit interval contributes at least the sampled weight
evaluated at the furthest possible separation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Filter
open scoped Topology

namespace RankCompetition.NR01.Transfer

lemma half_bound {x c : ℝ} (h : x ∈ Set.Ioo (left c) (right c)) : |x-c| ≤ 1/2 := by
  obtain ⟨hl,hr⟩ := h
  unfold left right at *
  rw [abs_le]
  constructor <;> linarith

lemma beam_lower {x t D c : ℝ} (ht : 0 < t) (hd : |x-c| + 1/2 ≤ D) :
    1/(2*(rad D t)^3) ≤ (beam c).F (x,t)/t^2 := by
  have hz : 0 < (x,t).2 := ht
  obtain ⟨y,hy,he⟩ := beam_eval c hz
  have hxy : |x-y| ≤ |D| := by
    have ht' := abs_add_le (x-c) (c-y)
    rw [sub_add_sub_cancel,abs_sub_comm c y] at ht'
    exact (ht'.trans ((add_le_add_right (half_bound hy) _).trans hd)).trans (le_abs_self D)
  rw [he]
  dsimp only
  rw [div_right_comm, div_self (by positivity)]
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) (pow_pos (rad_pos _ ht) 3))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rad_pos _ ht).le (rad_le hxy) 3)
      (by norm_num))

namespace Profile

variable {x A : ℝ} {n : ℕ} {a b : Profile n} {i : Fin n}

def weightAt (a b : Profile n) (i : Fin n) : ℝ :=
  ∑ j ∈ b.idx, a.ht i * b.ht j * cellCost |a.center i - b.center j|

lemma weight_lower {D : Fin n → ℝ} (h : a.wave.Centered x 0 A)
    (hd : ∀ j ∈ a.idx, |x - a.center j| + 1/2 ≤ D j) :
    (∑ j ∈ a.idx, a.ht j * (1/(2*(D j)^3))) ≤ A := by
  have hD (j) (hj : j ∈ a.idx) : 0 < D j := by linarith [hd j hj,abs_nonneg (x-a.center j)]
  have hl (j) (hj : j ∈ a.idx) :
      Trace (fun t => a.ht j * (1/(2*(rad (D j) t)^3))) (a.ht j * (1/(2*(D j)^3))) := by
    have hq := trace_rad (D j)
    rw [abs_of_pos (hD j hj)] at hq
    exact (tendsto_const_nhds.div ((hq.pow 3).const_mul 2)
      (mul_pos (by norm_num : (0:ℝ) < 2) (pow_pos (hD j hj) 3)).ne').const_mul _
  apply le_of_tendsto_of_tendsto (tendsto_finsetSum a.idx hl) h.f
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [wave,mix,sub_zero,sum_div,mul_div_assoc]
  exact sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (beam_lower ht' (hd j hj)) (a.positive _ hj).le

lemma coefficient_pos (h : a.wave.Centered x 0 A) : 0 < A := by
  let D := fun j => |x - a.center j| + 1/2
  apply lt_of_lt_of_le _ (weight_lower (D := D) h (fun _ _ => le_rfl))
  apply Finset.sum_pos _ a.nonempty
  intro j hj
  apply mul_pos (a.positive _ hj)
  unfold D
  positivity

lemma Live.weight_le (hx : a.Live x i) (h : b.wave.Centered x 0 A) :
    a.weightAt b i / 2 ≤ a.ht i * A := by
  let D := fun j => |a.center i-b.center j| + 1
  have he (j) (_ : j ∈ b.idx) : |x-b.center j| + 1/2 ≤ D j := by
    have hp := abs_add_le (x - a.center i) (a.center i - b.center j)
    rw [sub_add_sub_cancel] at hp
    unfold D
    linarith [half_bound hx.2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_lower h he) (a.positive _ hx.1).le)
  unfold weightAt
  rw [sum_div,mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  unfold cellCost D
  field_simp

end Profile

end RankCompetition.NR01.Transfer
