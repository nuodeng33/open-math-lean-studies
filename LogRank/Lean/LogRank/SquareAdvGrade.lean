module

public import LogRank.SquareAdvWeighted

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {Z L : Type} {d n : ℕ}

def dilate (r : ℝ) (p : Key Z d → ℝ) : Key Z d → ℝ :=
  fun a => r^a.val.length * p a

theorem compensate (r : ℝ) (hr : 0 ≤ r) (a b : ℕ) :
    ((r+1)⁻¹ ^ a * (r / (r+1))^b) * (r+1)^(a+b) = r^b := by
  have hh : r+1 ≠ 0 := by positivity
  rw [pow_add,mul_mul_mul_comm,← mul_pow,← mul_pow,inv_mul_cancel₀ hh,
    div_mul_cancel₀ _ hh,one_pow,one_mul]

variable [Fintype Z]

theorem weightedCut_apply (r : ℝ) (hr : 0 ≤ r) (p : Key Z d → ℝ) :
    weightedCut Z d (r+1)⁻¹ (r/(r+1)) *ᵥ dilate (r+1) p =
      fun y => dilate r (slice p y.1) y.2 := by
  funext ⟨a,b⟩
  simp only [weightedCut,dilate,slice,mulVec,dotProduct,of_apply,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : a.val.length + b.val.length = w.val.length
  · rw [← h]
    have he := compensate r hr a.val.length b.val.length
    rw [mul_assoc,← mul_assoc _ _ (p w),he,mul_left_comm]
  simp only [cut_length _ _ _ h,zero_mul,mul_zero]

theorem weighted_slices (r : ℝ) (hr : 0 ≤ r) (p : Key Z d → ℝ) :
    ∑ a, en (dilate r (slice p a)) ≤ en (dilate (r+1) p) := by
  have he : (r+1)⁻¹ + r/(r+1) = 1 := by
    rw [← one_div,← add_div,add_comm (1:ℝ),div_self (by positivity)]
  have h := weightedCut_cost Z d _ _ (by positivity) (by positivity) he (dilate (r+1) p)
  rw [weightedCut_apply _ hr,en_prod,one_mul] at h
  exact h

omit [Fintype Z] in
theorem dilate_zero (p : Key Z d → ℝ) : dilate 0 p = p (empty Z d) • Jet.one Z d := by
  funext a
  by_cases ha : a = empty Z d
  · rw [ha]
    simp [dilate,Jet.one,empty]
  have ht : a.val.length ≠ 0 :=
    fun h => ha (Subtype.ext (List.length_eq_zero_iff.mp h))
  simp [dilate,Jet.one,ha,zero_pow ht]

variable [Fintype L]

theorem read_slice_energy {H : Matrix (Key Z d) L ℝ} (hh : Moment.Contractive H)
    (p : Key Z d → ℝ) (n : ℕ) :
    en (read H p (n+1)) ≤ ∑ a, en (read H (slice p a) n) := by
  rw [en_sum,Match.sum_cons,sum_comm]
  have hn (y : Tape L n) : ∑ i, read H p (n+1) (Match.cons i y)^2 ≤
      ∑ a, read H (slice p a) n y ^ 2 := by
    simp only [read_step]
    have ha : en (Hᵀ *ᵥ fun a => read H (slice p a) n y) ≤
        en (fun a => read H (slice p a) n y) := hh.trans _
    rw [en_sum,en_sum] at ha
    exact ha
  refine (sum_le_sum fun y _ => hn y).trans_eq ?_
  rw [sum_comm]
  simp only [en_sum]

theorem read_grade {H : Matrix (Key Z d) L ℝ} (hh : Moment.Contractive H)
    (p : Key Z d → ℝ) (n : ℕ) :
    en (read H p n) ≤ en (dilate n p) := by
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero,dilate_zero,en_factor,one_en,mul_one,en_sum,
      Fintype.sum_unique,read_nil]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (read_slice_energy hh p n).trans ((sum_le_sum fun a _ => ih (slice p a)).trans
      (weighted_slices _ (by positivity) p))

end LogRank.Square
