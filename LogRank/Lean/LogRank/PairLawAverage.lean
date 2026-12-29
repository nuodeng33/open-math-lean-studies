module

public import LogRank.JointPickWitness

/-! Uniform averages over either input, also when the other input is already fixed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairLaw

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick
variable {a b c p δ ε t : ℝ}

variable [Fintype X] [Fintype Y] {S T : Finset X} {g h : X → ℝ}

def mean (g : X → ℝ) : ℝ := Moment.avg univ g
def prob (S : Finset X) := (S.card:ℝ) / (Fintype.card X:ℝ)
def ind (S : Finset X) (x : X) : ℝ := if x ∈ S then 1 else 0

theorem eq_of (h₀ : ∀ x, g x = h x) : mean g = mean h := congrArg mean (funext h₀)

theorem mono (h₀ : ∀ x, g x ≤ h x) : mean g ≤ mean h :=
  avg_mono fun i _ => h₀ i

theorem nn_of (h₀ : ∀ x, 0 ≤ g x) : 0 ≤ mean g :=
  avg_nonneg fun i _ => h₀ i

@[simp] theorem const [Nonempty X] (a : ℝ) : mean (fun _ : X => a) = a := avg_const univ_nonempty _

theorem cap [Nonempty X] (h₀ : ∀ x, g x ≤ a) : mean g ≤ a := (mono h₀).trans_eq (const a)

theorem plus (g h : X → ℝ) : mean (fun i => g i + h i) = mean g + mean h :=
  avg_add _ _ _

theorem diff (g h : X → ℝ) : mean (fun i => g i - h i) = mean g - mean h := by
  simp only [mean,Moment.avg,sum_sub_distrib,sub_div]

theorem times (a : ℝ) (g : X → ℝ) : mean (fun i => a*g i) = a*mean g :=
  avg_mul _ _ _

theorem times' (g : X → ℝ) (a : ℝ) : mean (fun i => g i*a) = mean g*a := by
  simpa only [mul_comm a] using times a g

theorem flip (F : X → Y → ℝ) :
    mean (fun i => mean (F i)) = mean (fun j => mean (fun i => F i j)) :=
  avg_comm univ univ F

theorem swap (F : X → Y → ℝ) :
    mean (fun i => mean (fun j => F i j)) = mean (fun j => mean (fun i => F i j)) :=
  flip F

theorem sum_out (F : X → Y → ℝ) :
    mean (fun x => ∑ y, F x y) = ∑ y, mean (fun x => F x y) :=
  avg_sum univ univ F

theorem as_sum (g : X → ℝ) : mean g = (∑ x, g x) / Fintype.card X := by
  rw [mean,Moment.avg,card_univ]

theorem sum_eq [Nonempty X] (g : X → ℝ) : (∑ x, g x) = Fintype.card X * mean g := by
  simpa only [mean,card_univ] using (avg_times univ_nonempty g).symm

theorem abs_mean (g : X → ℝ) : |mean g| ≤ mean (fun x => |g x|) := by
  rw [as_sum,as_sum,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card X))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

end LogRank.PairLaw
