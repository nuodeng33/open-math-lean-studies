module

public import LogRank.FlintOffset

/-! The observable projection can be removed at the operator cost of its defect on the actual test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}


open Drift (coefficient regularizer)
open Square.Fast
open Square.Fast.DoubleMark (boost boost_short boost_mass boost_energy)
variable {ρ δ ε θ α R t₀ η : ℝ} {a₀ : ℕ → ℝ} {f : Key Z d → ℝ} {v : Key Z n → ℝ}
    {s : ℕ} {H₀ B₀ : Op Z h}

open Grade.DoubleMark (lowBand_scale squeeze_empty)
open Grade.TraceCap (Scaled missed central_low)
open Grade.BasinCap (band_damping)


theorem read_defect {g : Key Z h → ℝ} {H J : Op Z h}
    (hl : 1 ≤ α) (hs : s ≤ h) (hf : en (dilate (h*α) g) ≤ 1)
    (hh : Contractive H) (hj : Contractive J)
    (hz : ∀ i, H (empty Z h) i = 0) (hz' : ∀ i, J (empty Z h) i = 0)
    {a : ℝ} (ha : 0 ≤ a) (hp : Cost (H-J) a) :
    α^(2*s) * en (read H (concat g g) s - read J (concat g g) s) ≤
      4^s * a * ((h:ℝ)+1) := by
  have hb := Square.Fast.DoubleMark.boost_cost hl hp
    (fun i => by rw [Matrix.sub_apply,hz,hz',sub_zero])
  rw [boost_sub] at hb
  have ht := read_sensitivity (boost_short hl hh hz)
    (boost_short hl hj hz') ha hb (dilate α (concat g g)) s
  rw [Square.Fast.DoubleMark.boost_dilate hl,Square.Fast.DoubleMark.boost_dilate hl,
    ← smul_sub,en_factor,← pow_mul,Nat.mul_comm s 2] at ht
  apply ht.trans
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hi : Moment.Contractive (1 : Op Z h) := by intro x; simp [Moment.test]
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
  apply (read_grade hi _ _).trans
  rw [grade_concat,grade_concat]
  exact (concat_cost _ _).trans (mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_right (en_nn _) hu).trans hu))

end LogRank.Fold
