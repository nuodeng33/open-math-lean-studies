module

public import CostTransport.Intervals

@[expose] public section
namespace MultiplicationBudget.CostTransport
open ReverseBounds StableProfiles CostFlatness Finset MeasureTheory Filter
noncomputable section

def share (P : Sample) (t : ℝ) (i : ℕ) := 2*(P.g i).ρ t/P.field t
def start (P : Sample) (i : ℕ) (t : ℝ) := left P.s (share P t) i
def stop (P : Sample) (i : ℕ) (t : ℝ) := start P i t + share P t i

def density (P : Sample) (i : ℕ) (p : ℝ × ℝ) :=
  P.field p.1/2 * band (start P i p.1) (stop P i p.1) p.2

variable (P : Sample) {i : ℕ}

lemma share_nonneg (t : ℝ) (i : ℕ) : 0 ≤ share P t i :=
  div_nonneg (mul_nonneg (by norm_num) ((P.g i).bounds _).1) (P.field_pos _)

lemma start_nonneg (i : ℕ) (t : ℝ) : 0 ≤ start P i t := sum_nonneg fun _ _ => share_nonneg ..

lemma stop_ge (i : ℕ) (t : ℝ) : start P i t ≤ stop P i t :=
  le_add_of_nonneg_right (share_nonneg ..)

lemma sum_share (t : ℝ) (pos : 0 < P.field t) : ∑ i ∈ P.s, share P t i = 2 := by
  unfold share
  rw [←sum_div,←mul_sum,←Sample.field,mul_div_cancel_right₀ _ pos.ne']

lemma start_eq (i : ℕ) (t : ℝ) :
    start P i t = 2*past P i t/P.field t := by
  unfold start left share
  rw [←sum_div,←mul_sum]
  rfl

lemma share_one (hi : i ∈ P.s) (t : ℝ) : P.field t/2 * share P t i = (P.g i).ρ t := by
  rcases (P.field_pos t).eq_or_lt with hz|hp
  · rw [←hz,zero_div,zero_mul,row_zero P hi t hz.symm]
  unfold share
  field_simp

lemma density_nonneg (i : ℕ) (p : ℝ × ℝ) : 0 ≤ density P i p :=
  mul_nonneg (div_nonneg (P.field_pos _) (by norm_num)) (band_bounds ..).1

lemma density_sum (t v : ℝ) :
    ∑ i ∈ P.s, density P i (t,v) = P.field t/2 * band 0 2 v := by
  simp only [density,stop,start,←mul_sum,partition P.s (share P t) (share_nonneg P t)]
  rcases (P.field_pos t).eq_or_lt with hz|hp
  · rw [←hz,zero_div,zero_mul,zero_mul]
  rw [sum_share P t hp]

lemma density_le (hi : i ∈ P.s) (t v : ℝ) :
    density P i (t,v) ≤ P.field t/2 * band 0 2 v := by
  rw [←density_sum]
  exact single_le_sum (f := fun j => density P j (t,v)) (fun _ _ => density_nonneg ..) hi

lemma integral_slice (hi : i ∈ P.s) (t : ℝ) :
    (∫ v, density P i (t,v)) = (P.g i).ρ t := by
  simp only [density,integral_const_mul,band_area (stop_ge P i t)]
  rw [stop,add_sub_cancel_left,share_one P hi]

end
end MultiplicationBudget.CostTransport
