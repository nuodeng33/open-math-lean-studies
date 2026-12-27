module

public import LogRank.CompleteWeights

/-! Every rectangle pays at most the total filler mass times its
reward rate. The first distributions ran with twice the parameter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Coupling

open LogRank.Positive Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
    {u v : X → Y → ℝ} {f : X → Y → Bool} {H B J m : ℕ}

omit [Fintype X] [Fintype Y] in
theorem box_mono {w z : X → Y → ℝ} (h : ∀ x y, w x y ≤ z x y)
    (A : Finset X) (D : Finset Y) : box w A D ≤ box z A D :=
  sum_le_sum fun x _ => sum_le_sum fun y _ => h x y

omit [Fintype X] [Fintype Y] in
theorem box_scale (w : X → Y → ℝ) (c : ℝ) (A : Finset X) (D : Finset Y) :
    box (fun x y => c*w x y) A D = c * box w A D := by
  simp only [box,mul_sum]

theorem submass (hv : ∀ x y, 0 ≤ v x y) (A : Finset X) (D : Finset Y) :
    box v A D ≤ mass v := by
  exact (sum_le_sum fun x (_ : x ∈ A) => sum_le_sum_of_subset_of_nonneg
    (f := v x) (subset_univ D) (fun y _ _ => hv x y)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun x _ _ => sum_nonneg fun y _ => hv x y))

theorem filler_bound (hv : ∀ x y, 0 ≤ v x y)
    (H : ℕ) (f : X → Y → Bool) (b : Bool) (A : Finset X) (D : Finset Y) :
    box (reward H f b v) A D ≤ H*mass v := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (submass hv A D) (Nat.cast_nonneg H))
  rw [← box_scale]
  apply box_mono
  intro x y
  rw [reward,mul_comm]
  exact mul_le_mul_of_nonneg_right (by split <;> linarith [Nat.cast_nonneg (α := ℝ) H]) (hv x y)

omit [Fintype X] [Fintype Y] in
theorem half_score (hu : ∀ x y, 0 ≤ u x y)
    (H : ℕ) (f : X → Y → Bool) (b : Bool) (A : Finset X) (D : Finset Y) :
    2*box (reward H f b u) A D ≤ box (reward (2*H) f b u) A D := by
  rw [← box_scale]
  apply box_mono
  intro x y
  rw [reward,reward,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hu x y)
  push_cast
  split <;> linarith

theorem finish_vote (h : Partial f H B J m p q u) (hj : 0 < J) (hm : m+2*J=B*J)
    (hb : 4*(2^H)*H ≤ B) (hv : ∀ x y, 0 ≤ v x y) (hn : mass v = 2*(J:ℝ))
    (b : Bool) (A : Finset X) (D : Finset Y) :
    (2:ℝ)^H * box (reward H f b (u+v)) A D < (B:ℝ)*J := by
  have h₁ := (mul_le_mul_of_nonneg_left (half_score h.pos H f b A D)
    (show (0:ℝ) ≤ 2^(2*H) by positivity)).trans (h.test b A D)
  have h₂ := mul_le_mul_of_nonneg_left (filler_bound hv H f b A D) (show (0:ℝ) ≤ 2^H by positivity)
  rw [hn] at h₂
  have h₃ : (4:ℝ)*2^H*H ≤ B := by exact_mod_cast hb
  have h₄ : (m:ℝ) < (B:ℝ)*J := by exact_mod_cast (show m < B*J by omega)
  have h₅ : 1 ≤ (2:ℝ)^H := one_le_pow₀ (by norm_num)
  rw [show 2*H = H+H by omega,pow_add] at h₁
  have h₆ : 2*(2:ℝ)^H*box (reward H f b u) A D ≤ m := by
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^H by positivity)
    linarith only [h₁,le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) m) h₅]
  rw [reward_add,box_add]
  linarith only [h₆,h₂,h₄,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg J)]

end LogRank.Coupling
