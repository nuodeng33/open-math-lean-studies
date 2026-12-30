module

public import LogRank.RelayGrid

/-! A weighted test for the common address. The two sides of a cover
are charged by their respective means on the retained sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointSelect

open Finset Signal Grid FourTree

variable {s : ℕ}

def score (z w : Fin s → Bool) : ℝ :=
  ∏ i, if w i = z i then (1:ℝ) else 1/4

def Costs {X Y : Type} (f : X → Y → Bool) (U : Finset (Fin s → X))
    (V : Finset (Fin s → Y)) (n : ℕ) : Prop :=
  ∀ (z : Fin s → Bool) (a : (Fin s → X) → ℝ) (b : (Fin s → Y) → ℝ),
    (∀ x, 0 ≤ a x) → (∀ y, 0 ≤ b y) →
    (∀ x ∈ U, ∀ y ∈ V, score z (RelayGrid.addr f x y) ≤ a x + b y) →
    (3/4:ℝ)^s ≤ 2^(2*n) * ((∑ x ∈ U, a x)/(U.card:ℝ) + (∑ y ∈ V, b y)/(V.card:ℝ))

theorem score_nonneg (z w : Fin s → Bool) : 0 ≤ score z w :=
  prod_nonneg fun _ _ => by split <;> norm_num

theorem score_avg (w : Fin s → Bool) :
    avg (fun z => score z w) = (5/8:ℝ)^s := by
  have h (u : Bool) : avg (fun v : Bool => if u = v then (1:ℝ) else 1/4) = 5/8 := by
    cases u <;> norm_num [avg,Fintype.sum_bool,Fintype.card_bool]
  unfold score
  rw [avg_pi (fun i v => if w i = v then (1:ℝ) else 1/4)]
  simp only [h,prod_const,card_univ,Fintype.card_fin]

end LogRank.JointSelect
