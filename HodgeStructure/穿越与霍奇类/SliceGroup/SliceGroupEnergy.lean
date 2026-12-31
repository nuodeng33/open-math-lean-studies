import SliceGroupFinite

namespace SliceGroup
open Sum
variable {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]

def energy (f : (I ⊕ J) → (I ⊕ J) → N → ℝ) (x y : I ⊕ J) : ℝ :=
  ∑ t, (f x y t)^2

variable (f : (I ⊕ J) → (I ⊕ J) → N → ℝ)

omit [Fintype I] [Fintype J] in
theorem energy_pos (x y : I ⊕ J) : 0 ≤ energy f x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype I] [Fintype J] in
theorem energy_swap {s : ℝ} (h : s*s=1) (flip : ∀ x y t, f x y t = s * f y x t)
    (x y : I ⊕ J) : energy f x y = energy f y x := by
  unfold energy
  apply Finset.sum_congr rfl
  intro t _
  rw [flip x y t,mul_pow,sq s,h,one_mul]

omit [Fintype I] [Fintype J] in
theorem energy_zero (kill : ∀ i k : I, f (inl i) (inl k) = 0) (i k : I) :
    energy f (inl i) (inl k) = 0 := by simp [energy,kill]

omit [Fintype I] [Fintype J] in
theorem coordinate (x y : I ⊕ J) (t : N) : f x y t ^ 2 ≤ energy f x y :=
  Finset.single_le_sum (f:=fun z => (f x y z)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ t)

theorem scalar_kills {s : ℝ} (h : s*s=1) (flip : ∀ x y t, f x y t = s * f y x t)
    (hh : Fintype.card J < Fintype.card I)
    (kill : ∀ i k : I, f (inl i) (inl k) = 0)
    (z : ℝ) (hz : ∀ x, rows (energy f) x = z) : f = 0 := by
  have ha := propagate_zero (energy f) (energy_pos f) (energy_swap f h flip) hh
    (energy_zero f kill) z hz
  funext x y t
  have hw := coordinate f x y t
  rw [ha] at hw
  change f x y t = 0
  nlinarith only [hw]

theorem detect {s : ℝ} (h : s*s=1) (flip : ∀ x y t, f x y t = s * f y x t)
    (hh : Fintype.card J < Fintype.card I)
    (kill : ∀ i k : I, f (inl i) (inl k) = 0)
    (z : ℝ) (hz : ∀ i : I, rows (energy f) (inl i) = z) (hne : f ≠ 0) :
    ∃ j : J, z < rows (energy f) (inr j) := by
  apply more_on_small (energy_pos f) (energy_swap f h flip) hh (energy_zero f kill) z hz
  by_contra! h0
  apply hne
  funext x y t
  have h1 := le_trans (coordinate f x y t) (h0 x y)
  change f x y t = 0
  nlinarith only [h1]

end SliceGroup
