module

public import LogRank.EvenPanel

/-! Averaging over one side preserves the even power.
This permits restrictions on the other side with no cancellation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open scoped Classical

variable [Fintype X] [Fintype Y]

def cutMean (f : X → Y → Bool) (B : Finset Y) (a : Fin t → X) :=
  avg fun y => if y ∈ B then ∏ i, sign (f (a i) y) else 0

theorem powers (h : X → ℝ) (t : ℕ) :
    avg (fun a : Fin t → X => ∏ i, h (a i)) = (avg h)^t := by
  rw [avg_pi (I := Fin t) (fun _ => h),prod_const,card_univ,Fintype.card_fin]

omit [Fintype X] [Fintype Y] in
theorem swap_evaluation (f : X → Y → Bool) (B : Finset Y) (a : Fin t → X) (c : Fin t → Y) :
    (∏ j, if c j ∈ B then ∏ i, sign (f (a i) (c j)) else 0) =
      if ∀ j, c j ∈ B then (∏ i, ∏ j, sign (f (a i) (c j))) else 0 := by
  split
  next h =>
    simp only [h,ite_true]
    rw [prod_comm]
  next h =>
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

theorem cut_power_eq (f : X → Y → Bool) (B : Finset Y) (t : ℕ) :
    avg (fun a : Fin t → X => (cutMean f B a)^t) =
      avg fun c : Fin t → Y => if ∀ j, c j ∈ B then (productMean f c)^t else 0 := by
  let h (a : Fin t → X) (y : Y) := if y ∈ B then ∏ i, sign (f (a i) y) else 0
  have he (a : Fin t → X) : (cutMean f B a)^t =
      avg (fun c : Fin t → Y => ∏ j, h a (c j)) := (powers _ t).symm
  simp only [he]
  rw [avg_comm (fun a (c : Fin t → Y) => ∏ j, h a (c j))]
  congr 1
  funext c
  simp only [h,swap_evaluation]
  split
  next =>
    exact powers (fun x => ∏ j, sign (f x (c j))) t
  next =>
    simp [avg]

theorem cut_power_le (f : X → Y → Bool) (B : Finset Y) (ht : Even t) :
    avg (fun a : Fin t → X => (cutMean f B a)^t) ≤ moment f t := by
  rw [cut_power_eq]
  exact avg_le fun c => by split; exact le_rfl; exact ht.pow_nonneg _

end LogRank.ParityGrid
