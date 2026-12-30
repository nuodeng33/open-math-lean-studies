import WeaveGraph

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {M : List (I → ℤ)} {B H K : ℤ} {t : I → ℤ}
/-- One unit in every place. -/
def midpoint (H : ℤ) : ℕ → ℤ
  | 0 => 1
  | n+1 => H * midpoint H n + 2

def fees (H : ℤ) (M : List (I → ℤ)) (i : I) := 2*weight H M i
def rate (H : ℤ) (n : ℕ) := 6*midpoint H n - 2

theorem rateBound (hp : 1 ≤ H) (hk : 0 < K)
    (hg : 4*K < H) (n : ℕ) :
    H^n ≤ midpoint H n ∧ K * (midpoint H n - H^n) + 1 ≤ H^n := by
  induction n with
  | zero => simp [midpoint]
  | succ n ih =>
    rw [midpoint,pow_succ']
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ H by omega)]
    · have h := mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ H by omega)
      nlinarith [show 2*K+1 ≤ H by omega]

theorem rates (hk : 0 < K) (hg : 4*K < H) (n : ℕ) :
    0 < rate H n ∧ K * rate H n < (K+1) * (6 * H^n - 2) := by
  have hp : 1 ≤ H := by omega
  have h : 0 < H^n := pow_pos (show 0 < H by omega) _
  obtain ⟨h0,h1⟩ := rateBound hp hk hg n
  unfold rate
  constructor
  · linarith
  · nlinarith

omit [Fintype I] in
theorem parameters (hk : 0 < K) (hg : 4*K < H) (hm : digits M 2) (i : I) :
    2 ≤ fees H M i ∧ 6 * H^M.length - 2 ≤ curveSlots (fees H M) i := by
  have hp : 1 ≤ H := by omega
  have hp' : 0 < H ^ M.length := pow_pos (show 0 < H by omega) _
  have hl := (bounds hp hk (B:=2) (by omega) hm i).1
  unfold fees curveSlots
  constructor <;> linarith

theorem longExcluded (hk : 0 < K) (hg : 4*K < H) (hm : digits M 2)
    (hc : cost (curveSlots (fees H M)) t ≤ K * rate H M.length) :
    size t ≤ K := by
  have hl : (6 * H^M.length - 2) * size t ≤ cost (curveSlots (fees H M)) t := by
    unfold cost size
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (parameters hk hg hm i).2 (abs_nonneg _)
  have hp : 0 < H^M.length := pow_pos (show 0 < H by omega) _
  have hb := (hl.trans hc).trans_lt (rates hk hg M.length).2
  rw [mul_comm (6 * H^M.length - 2)] at hb
  have h := lt_of_mul_lt_mul_right hb (show 0 ≤ 6*H^M.length-2 by omega)
  omega

end
end FiniteHodge
