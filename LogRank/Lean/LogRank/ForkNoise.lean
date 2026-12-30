module

public import LogRank.ForkPower

/-! Adding a uniform coset and enlarging it. All noise laws live on the original group. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Real
open scoped Classical
open LogRank.Spread
variable {A B C D I J G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype G] [AddCommGroup G]
variable {u b t a e l m : ℝ} {n k : ℕ}

theorem flat_entropy (v : Law G) (h : R v v = 0) : H (plus v v) = H v := by
  unfold R at h
  linarith only [h]

theorem absorb (p v w : Law G) (h : H (plus v w) = H w) :
    H (plus (plus p v) w) = H (plus p w) := by
  rw [plus_assoc,plus_comm v w,← plus_assoc]
  have h' := sum_drop p w v
  rw [plus_comm w v] at h'
  exact le_antisymm (by linarith only [h,h']) (H_plus_left _ _)

theorem absorb_same (p v : Law G) (h : R v v = 0) :
    H (plus (plus p v) v) = H (plus p v) := absorb p v v (flat_entropy v h)

theorem extends_noise (p v : Law G) (h : R v v = 0) :
    H (plus v (plus p v)) = H (plus p v) := by
  rw [plus_comm v,absorb_same p v h]

theorem commute (p q v w : Law G) :
    plus (plus p v) (plus q w) = plus (plus p q) (plus v w) := by
  rw [plus_assoc,← plus_assoc v,plus_comm v q,plus_assoc,plus_assoc]

theorem add_flat (v w : Law G) (hv : R v v = 0) (hw : R w w = 0) :
    R (plus v w) (plus v w) = 0 := by
  have ht : H (plus (plus v w) (plus v w)) = H (plus v w) := by
    rw [commute,plus_comm (plus v v),← plus_assoc,absorb_same _ _ hv,
      plus_comm,← plus_assoc,absorb_same _ _ hw]
  rw [R,ht]
  ring

theorem noise_monotone (p v w : Law G) :
    H (plus p (plus v w)) - H (plus v w) ≤ H (plus p v) - H v := by
  rw [← plus_assoc]
  linarith only [sum_drop p v w]

theorem noise_ignored (p v : Law G) (hv : R v v = 0) (j : ℕ) :
    H (plus p (doubled v j)) = H (plus p v) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [doubled,← plus_assoc,ih,plus_assoc,plus_comm (doubled v j),← plus_assoc,ih,
      absorb_same _ _ hv]

theorem doubled_add (p v : Law G) (j : ℕ) :
    doubled (plus p v) j = plus (doubled p j) (doubled v j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [doubled,ih,commute];rfl

theorem bare (p v : Law G) (hv : R v v = 0) (j : ℕ) :
    H (doubled (plus p v) j) = H (plus (doubled p j) v) := by
  rw [doubled_add,noise_ignored _ _ hv]

theorem exposed (p v : Law G) (hv : R v v = 0) (j : ℕ) (w : Law G) :
    H (plus (doubled (plus p v) j) w) = H (plus (doubled p j) (plus v w)) := by
  rw [doubled_add,plus_assoc,plus_comm (doubled v j),← plus_assoc,noise_ignored _ _ hv,
    plus_assoc,plus_comm w v]

end LogRank.Fork
