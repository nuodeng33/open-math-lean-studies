module

public import LogRank.MicaLegal

/-! The bare packet has an exponential energy allowance in the degree, uniformly in the alphabet and the read scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N j : ℕ}
    {u g : Key Z h → ℝ} {P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {r a b R ρ ε δ α μ η ξ : ℝ} {τ : T → ℝ} {old F : T → Op Z h}

open Brook (letter letter_short letter_zero)

theorem bare_read (hf : en (dilate ((h:ℝ)*α) g) ≤ 1)
    (ha : 1 ≤ α) (hs : s ≤ h) :
    α^(2*s) * en (read (letter (1 : Op Z h)) g s) ≤ 1 := by
  let A := letter (1 : Op Z h)
  have hA : Contractive A := letter_short (by rw [transpose_one,Matrix.one_mul])
  have hl := DoubleMark.boost_short ha hA (letter_zero 1)
  have hl' := read_grade hl (dilate α g) s
  rw [DoubleMark.boost_dilate ha,en_factor,← pow_mul,Nat.mul_comm s 2] at hl'
  apply hl'.trans
  apply le_trans _ hf
  rw [en_sum,en_sum]
  refine sum_le_sum fun i _ => ?_
  rw [dilate,dilate,dilate,← mul_assoc,← mul_pow,mul_pow _ (g i),mul_pow _ (g i)]
  have h₀ : 0 ≤ α := zero_le_one.trans ha
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) h₀) _) _) (sq_nonneg _)

theorem packet_size (hf : en (dilate ((h:ℝ)*α) g) ≤ 1)
    (ha : 1 ≤ α) (hs : s+1 ≤ h) :
    en ((physicalPacket (√(h:ℝ)*α) g).form s) ≤ (h:ℝ)^(s+1) := by
  rw [physicalPacket,en_factor,mul_pow,mul_pow,← pow_mul,← pow_mul,
    Nat.mul_comm (s+1) 2,pow_mul _ 2,sq_sqrt (by positivity),mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (bare_read hf ha hs)

theorem bare_upper (hf : en (dilate ((h:ℝ)*α) g) ≤ 1)
    (ha : 1 ≤ α) (he : ξ ≤ 1) :
    upper h ξ (physicalPacket (√(h:ℝ)*α) g) ≤ exp (2*(h:ℝ)) := by
  apply le_trans _ (sum_le_exp_of_nonneg (by positivity) (h+1))
  rw [upper,Finset.sum_range_succ',add_comm _ ((2*(h:ℝ))^0 / _)]
  refine add_le_add (by simpa using he) (sum_le_sum fun i hi => ?_)
  rw [mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (packet_size hf ha (mem_range.mp hi)) (by positivity)) (by positivity)

end LogRank.Mica
