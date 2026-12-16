import ParityRegular

noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real

def running (f : State → ℝ) (Y : ℕ → State) (n : ℕ) := ∑ i ∈ range n, f (Y i)
theorem running_step (f : State → ℝ) (Y : ℕ → State) (n : ℕ) :
    running f Y (n+1)-running f Y n = f (Y n) := by
  rw [running,running,sum_range_succ,add_sub_cancel_left]

def meter_mono (Y : ℕ → State) : Monotone (meter Y) :=
  monotone_nat_of_le_succ fun i => sub_nonneg.mp (by rw [meter_inc]; exact R_nn _)

variable {η M₀ K W k M : ℝ} {Y : ℕ → State} {l r : ℕ}

def Ceiling (M : ℝ) (Y : ℕ → State) (l r : ℕ) := ∀ i, l ≤ i → i < r → |a (Y i)| ≤ M
theorem Ceiling.avg {S : State} (h : |a S| ≤ M) : a S^2*R S ≤ M^2*R S := by
  rw [←sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 2) (R_nn _)

def reserve (h : Smooth M₀ K W k η) (Y : ℕ → State) (n : ℕ) :=
  regularI h (Y n)+spent η Y n

def fuel (S : State) := |a S*G S|+(G S)^2/4
theorem fuel_nn (S : State) : 0 ≤ fuel S := add_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))

theorem running_mono {f : State → ℝ} (hf : ∀ S, 0 ≤ f S) (Y : ℕ → State) :
    Monotone (running f Y) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (by rw [running_step];exact hf _)

theorem payout_rough (h : Smooth M₀ K W k η) (hl : l ≤ r) (hb : Ceiling M Y l r) :
    -(cost K W*M^2)*(meter Y r-meter Y l) ≤
      running (payout K W η) Y r - running (payout K W η) Y l := by
  rw [mul_sub]
  apply chain_le (f:=fun i => -(cost K W*M^2)*meter Y i) hl
  intro i hi hi'
  rw [←mul_sub,meter_inc,running_step]
  have hu := mul_le_mul_of_nonneg_left (Ceiling.avg (hb i hi hi')) (cost_pos h.km W).le
  linarith only [hu,payout_lower h.step h.km h.wm (Y i),abs_nonneg (a (Y i)*G (Y i)),
    mul_nonneg (sq_nonneg (a (Y i))) (R_nn (Y i))]

theorem reserve_le (h : Smooth M₀ K W k η) (hy : motion η Y)
    (hl : l ≤ r) (hb : Ceiling M Y l r) (hm : M ≤ M₀) :
    reserve h Y r-reserve h Y l ≤ η^2*(3000010*M^2*(meter Y r-meter Y l) -
      (running (payout K W η) Y r-running (payout K W η) Y l)) := by
  let f := running (payout K W η) Y
  let g := fun i => η^2*(3000010*M^2*meter Y i - f i)
  have hh : reserve h Y r - reserve h Y l ≤ g r - g l := by
    apply chain_le hl
    intro i hi hi'
    unfold g reserve f
    rw [←mul_sub,sub_sub_sub_comm,← mul_sub,meter_inc,running_step,
      add_sub_add_comm,spent_inc,hy]
    linarith only [regular_step h _ ((hb i hi hi').trans hm),
      mul_le_mul_of_nonneg_left (Ceiling.avg (hb i hi hi')) (sq_nonneg η),
      mul_nonneg (sq_nonneg η) (sq_nonneg (G (Y i)))]
  exact hh.trans_eq (by unfold g f;ring)

theorem fuel_le (h : Smooth M₀ K W k η) (hy : motion η Y)
    (hl : l ≤ r) (hb : Ceiling M Y l r) (hm : M ≤ M₀) :
    reserve h Y r-reserve h Y l ≤ η^2*(cost K W*M^2*(meter Y r-meter Y l) -
      (running fuel Y r-running fuel Y l)) := by
  let g := fun i => η^2*(cost K W*M^2*meter Y i - running fuel Y i)
  have hh : reserve h Y r - reserve h Y l ≤ g r - g l := by
    apply chain_le hl
    intro i hi hi'
    unfold g reserve
    rw [←mul_sub,sub_sub_sub_comm,←mul_sub,meter_inc,running_step,
      add_sub_add_comm,spent_inc,hy,fuel]
    linarith only [regular_step h _ ((hb i hi hi').trans hm),
      mul_le_mul_of_nonneg_left (Ceiling.avg (hb i hi hi'))
        (mul_nonneg (sq_nonneg η) (cost_pos h.km W).le),
      mul_le_mul_of_nonneg_left (payout_lower h.step h.km h.wm (Y i)) (sq_nonneg η)]
  exact hh.trans_eq (by unfold g;ring)

theorem reserve_short {T : ℝ} (h : Smooth M₀ K W k η) (hy : motion η Y)
    (ht : η^2*cost K W*T ≤ 1/8)
    (hl : l ≤ r) (hb : LowRun M₀ Y l r) (ht' : meter Y r-meter Y l < T) :
    reserve h Y r ≤ reserve h Y l + M₀^2/8 := by
  have hu := fuel_le h hy hl (M:=M₀) (fun i hi hi' => (hb i hi hi'.le).le) le_rfl
  linarith only [hu,mul_le_mul_of_nonneg_left (sub_nonneg.mpr (running_mono fuel_nn Y hl))
    (sq_nonneg η),mul_le_mul_of_nonneg_right ht (sq_nonneg M₀),
    mul_le_mul_of_nonneg_left ht'.le
      (mul_nonneg (mul_nonneg (sq_nonneg η) (cost_pos h.km W).le) (sq_nonneg M₀))]

end MAIS.CoinLine.Parity
