module

public import LogRank.CutRankSupport

/-! Parameters for a detector using (d+1)a distinguished positions
and requiring da matches. The number of tensor positions per required
match depends on d alone. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.MatchScale

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d p t a e r : ℕ}


def spread (d : ℕ) := 18^(d+1)*4*2^d

def length (d : ℕ) := 256*(spread d + 1)

def height (d e : ℕ) := length d * (2*e+4*d+2)

structure Room (d e t : ℕ) : Prop where
  order : 16 ≤ d
  base : (2*d+28)*d+16 ≤ t
  depth : 2^(height d e) ≤ t

theorem long (d : ℕ) : 1 ≤ length d := by unfold length;omega

theorem Room.large (h : Room d e t) : 16 ≤ t := by have := h.base; omega

theorem Room.real (h : Room d e t) : 16 ≤ (t:ℝ) := by exact_mod_cast h.large

theorem Room.pos (h : Room d e t) : 0 < t := by have := h.large;omega

theorem length_le (hd : 16 ≤ d) (a : ℕ) :
    (spread d+1)*((d+1)*a) ≤ length d*(d*a) := by
  have h : d+1 ≤ 256*d := by omega
  exact (Nat.mul_le_mul_left (spread d+1) (Nat.mul_le_mul_right a h)).trans_eq
    (by unfold length;ring)

theorem match_error (ha : (t^d)^2 ≤ a) :
    (18:ℝ)^((d+1)*a) * ((spread d:ℝ)^((d+1)*a-d*a))⁻¹ ^ 2 *
      exp (((t^d:ℕ):ℝ)^2) ≤ 1/2^(d*a) := by
  have hx : exp (((t^d:ℕ):ℝ)^2) ≤ (4:ℝ)^a := by
    apply le_trans (exp_le_exp.mpr (by rw [mul_one]; exact_mod_cast ha :
      ((t^d:ℕ):ℝ)^2 ≤ (a:ℝ)*1))
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_unit_bound _
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [show (d+1)*a-d*a = a by rw [Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel_left]]
  have hu : (1:ℝ) ≤ spread d := by exact_mod_cast (show 0 < spread d by unfold spread;positivity)
  rw [le_div_iff₀ (by positivity),← inv_pow,← pow_mul,Nat.mul_comm a 2,pow_mul,pow_mul ((spread d:ℝ)⁻¹),
    inv_pow, pow_mul (2:ℝ),← mul_pow,← mul_pow,← mul_pow]
  apply pow_le_one₀ (by positivity)
  rw [show (18:ℝ)^(d+1) * ((spread d:ℝ)^2)⁻¹ * 4 * 2^d =
    (spread d:ℝ) / (spread d:ℝ)^2 by unfold spread;push_cast;rw [div_eq_mul_inv];ring]
  exact div_le_one_of_le₀ (le_self_pow₀ hu (by decide)) (by positivity)

end LogRank.MatchScale
