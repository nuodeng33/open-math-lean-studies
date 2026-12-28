module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
noncomputable section

/-- Chosen depth is the least natural d satisfying the actual original
H*2^d >= 2^71 L log₂ L. The numerical target is left explicit so the
formal statement applies to every source size. -/
theorem exists_minimal_depth (H T : ℝ) (hH : 0 < H) :
    ∃ d : ℕ, T ≤ H*2^d ∧ ∀ e < d, H*2^e < T := by
  have h : ∃ d : ℕ, T ≤ H*2^d := by
    obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (T/H) (by norm_num : (1:ℝ) < 2)
    exact ⟨d, (div_le_iff₀ hH).1 hd.le |>.trans_eq (mul_comm _ _)⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun e he => lt_of_not_ge (Nat.find_min h he)⟩

/-- Minimality supplies the upper factor of two, provided d>0.
This is the exact bound needed to estimate all exponents h_j. -/
theorem minimal_depth_upper (H T : ℝ) (d : ℕ) (hd : 0 < d)
    (hmin : ∀ e < d, H*2^e < T) :
    H*2^d < 2*T := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ]
  linarith [hmin e (Nat.lt_succ_self e)]

/-- Backward exponent recursion in a same-law sum level:
h_j*2^j = H*2^d. This identity gives h_j ≤ 2^{72} L u·2^{-j}
after the preceding minimal-depth estimate. -/
theorem depth_exponent_identity (H : ℝ) (d j : ℕ) (hj : j ≤ d) :
    (H*2^(d-j))*2^j = H*2^d := by
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hj]

theorem depth_exponent_upper (H T : ℝ) (d j : ℕ) (hd : 0 < d) (hj : j ≤ d)
    (hmin : ∀ e < d, H*2^e < T) :
    H*2^(d-j) < 2*T/(2:ℝ)^j := by
  apply (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^j)).2
  rw [depth_exponent_identity H d j hj]
  exact minimal_depth_upper H T d hd hmin

end
end MultiplicationBudget.RollingFourier
