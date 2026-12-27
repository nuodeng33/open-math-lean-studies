module

public import LogRank.GridAverage

/-! The probability of a monochromatic sample grid. Repetitions of
labels are allowed on both sides of the original table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

open Signal

def common (f : X → Y → Bool) (b : Bool) (a : Fin k → X) :=
  univ.filter fun y => ∀ i, f (a i) y = b

def moment (f : X → Y → Bool) (b : Bool) (m k : ℕ) :=
  avg (fun a : Fin k → X => frac (common f b a)^m)

omit [Fintype X] [Nonempty X] [Nonempty Y] in
theorem common_cons (f : X → Y → Bool) (b : Bool) (x : X) (a : Fin k → X) :
    common f b (Fin.cons x a) = neighbors f b x (common f b a) := by
  ext y
  simp [common,neighbors,Fin.forall_fin_succ,and_comm]

theorem DenseErrors.step (h : DenseErrors f b D n) (hn : 0 < n) (hd : 0 < D) (k : ℕ) :
    moment f b (side D n) (k+1) ≤ (scale n)⁻¹ * moment f b (side D n) k +
      ((scale n)⁻¹ ^ 2)^side D n := by
  unfold moment
  rw [avg_cons,← avg_affine]
  simp only [common_cons]
  exact avg_le fun a => h.shrink hn hd _

theorem DenseErrors.bound (h : DenseErrors f b D n) (hn : 0 < n) (hd : 0 < D)
    (k : ℕ) :
    moment f b (side D n) k ≤ (scale n)⁻¹ ^ k + (scale n)⁻¹ ^ side D n := by
  let t := (scale n)⁻¹
  let m := side D n
  have ht : 0 ≤ t := inv_nonneg.mpr (scale_pos _).le
  have he : 2*t ≤ 1 := by
    unfold t
    rw [← div_eq_mul_inv,div_le_one (scale_pos _)]
    exact scale_two hn
  have hm : 0 < m := by unfold m side; positivity
  induction k with
  | zero =>
    have hx : moment f b m 0 ≤ 1 := by
      unfold moment
      apply le_trans _ (avg_const (Fin 0 → X) 1).le
      exact avg_le fun a => pow_le_one₀ (frac_range _).1 (frac_range _).2
    rw [pow_zero]
    exact hx.trans (le_add_of_nonneg_right (pow_nonneg ht _))
  | succ k ih =>
    apply (h.step hn hd k).trans
    change t * moment f b m k + (t^2)^m ≤ t^(k+1)+t^m
    have hs : t^m ≤ t := pow_le_of_le_one ht (by linarith only [he]) hm.ne'
    rw [← pow_mul,Nat.mul_comm 2,pow_mul,pow_succ t k]
    change moment f b m k ≤ t^k+t^m at ih
    linarith only [mul_le_mul_of_nonneg_left ih ht,
      mul_le_mul_of_nonneg_right hs (pow_nonneg ht m),
      mul_le_mul_of_nonneg_right he (pow_nonneg ht m)]

def allColor (f : X → Y → Bool) (b : Bool) (a : Fin k → X) (c : Fin m → Y) : ℝ :=
  if ∀ i j, f (a i) (c j) = b then 1 else 0

omit [Nonempty X] [Nonempty Y] in
theorem moment_eq (f : X → Y → Bool) (b : Bool) (m k : ℕ) :
    avg (fun a : Fin k → X => avg (fun c : Fin m → Y => allColor f b a c)) = moment f b m k := by
  unfold moment
  apply congrArg avg
  funext a
  rw [← avg_list]
  apply congrArg avg
  funext c
  simp only [allColor,common,mem_filter,mem_univ,true_and]
  exact if_congr forall_comm rfl rfl

end LogRank.Grid
