import FermatWordTest

namespace FermatWord
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def mass (h : I → ℤ) : ℤ := ∑ i, |h i|

def values (h : I → ℤ) (N : ℕ) : Set ℚ :=
  (fun u : ℤ × ℕ => (u.1 : ℚ) / u.2) ''
    (Set.Icc (-(mass h * N)) (mass h * N) ×ˢ Set.Iic N)

theorem values_finite (h : I → ℤ) (N : ℕ) : (values h N).Finite :=
  ((Set.finite_Icc _ _).prod (Set.finite_Iic _)).image _

theorem point_bound {d : ℕ} [NeZero d] (a : I → ZMod d) (h : I → ℤ) :
    |dot h (point a)| ≤ (mass h : ℝ) := by
  have hm : (mass h : ℝ) = ∑ i, |(h i : ℝ)| := by
    simp [mass]
  rw [hm, dot]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro i _
  have hi := (Int.fract_eq_self.mp (place_fract (a i)))
  rw [abs_mul, show point a i = place (a i) from rfl, abs_of_nonneg hi.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hi.2.le

theorem small_value {d : ℕ} [NeZero d] (a : I → ZMod d) (h : I → ℤ) (N : ℕ)
    (hn : (freq a h).den ≤ N) : freq a h ∈ values h N := by
  let r := freq a h
  refine ⟨(r.num,r.den), ⟨?_,hn⟩, Rat.num_div_den r⟩
  change - (mass h * (N:ℤ)) ≤ r.num ∧ r.num ≤ mass h * (N:ℤ)
  rw [← abs_le]
  have hp : |(r:ℝ)| ≤ (mass h : ℝ) := by
    rw [show r = freq a h from rfl, freq_dot]
    exact point_bound _ _
  have ht : (r:ℝ) * r.den = r.num := by exact_mod_cast r.mul_den_eq_num
  have hh : |(r.num:ℝ)| ≤ (mass h : ℝ) * N := by
    rw [← ht,abs_mul, abs_of_nonneg (Nat.cast_nonneg r.den : 0 ≤ (r.den : ℝ))]
    exact mul_le_mul hp (Nat.cast_le.mpr hn) (Nat.cast_nonneg _) ((abs_nonneg _).trans hp)
  exact_mod_cast hh

end
end FermatWord
