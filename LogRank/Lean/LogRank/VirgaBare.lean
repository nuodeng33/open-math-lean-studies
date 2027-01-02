module

public import LogRank.VirgaPacket

/-! Bare Fock estimate for a genuine square before selecting any slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Virga

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u g : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j}

theorem bare_square (hf : en (dilate ((h:ℝ)*α) g) ≤ 1)
    (hl : 1 ≤ α) (hs : s ≤ h) :
    α^(2*s) * en (read (letter (1 : Op Z h)) (concat g g) s) ≤ (h:ℝ)+1 := by
  have hA : Contractive (letter (1 : Op Z h)) :=
    letter_short (by rw [transpose_one,Matrix.one_mul])
  have hr := read_grade (DoubleMark.boost_short hl hA (letter_zero 1))
    (dilate α (concat g g)) s
  rw [DoubleMark.boost_dilate hl,en_factor,← pow_mul,Nat.mul_comm s 2] at hr
  apply hr.trans
  have hL := zero_le_one.trans hl
  have hu : en (dilate s (dilate α g)) ≤ 1 := by
    apply le_trans _ hf
    rw [en_sum,en_sum]
    refine sum_le_sum fun a _ => ?_
    rw [dilate,dilate,dilate,← mul_assoc,← mul_pow,mul_pow _ (g a),mul_pow _ (g a)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hL) _
  rw [grade_concat,grade_concat]
  exact (concat_cost _ _).trans (mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_right (en_nn _) hu).trans hu))

theorem bare_price (hf : en (dilate ((h:ℝ)*α) g) ≤ 1) (hl : 1 ≤ α) :
    Mica.score h 0 (physicalPacket (√(h:ℝ)*α) (concat g g)) 1 ≤ exp h * (h+1) := by
  apply packet_price 1 _ (by positivity)
  intro i _ hi
  have h₀ := Nimbus.read_gram (1 : Op Z h) (letter 1) (concat g g) i
  rw [transpose_one,Matrix.one_mul,Matrix.mul_one] at h₀
  rw [h₀]
  exact bare_square hf hl hi

end LogRank.Virga
