module

public import BudgetAsymptotics.Counts

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section


/-- Length of each of the first u template chains, before multiplication by M₀. -/
def initial (i : Fin 8) (j : ℕ) := (template i + j) / u i

theorem template_count (i : Fin 8) :
    template i = ![1220,1072,932,1334,1342,547,1123,1905] i ∧
    (∑ j ∈ Finset.range (u i), initial i j) = template i ∧
    ∀ j : Fin (u i), N i ≤ initial i j ∧ initial i j ≤ (table i).cap := by
  fin_cases i <;> decide +kernel

/-- Successive levels after the template. Index z corresponds to level 7+z. -/
def stepWidth (n a z : ℕ) := 2*(n + z*a) + a

theorem level_sum (n a k : ℕ) :
    n^2 + a * ∑ z ∈ Finset.range k, stepWidth n a z = (n + k*a)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.mul_add,← Nat.add_assoc,ih,stepWidth]
    ring

def firstLength (m : ℕ) (i : Fin 8) :=
  (∑ j ∈ Finset.range (u i), initial i j) * M₀ m i ^ 2 +
    (A m i - u i * M₀ m i) * n₇ m i

def actual (m : ℕ) (i : Fin 8) := firstLength m i +
  A m i * ∑ z ∈ Finset.range (depth m - 6), stepWidth (n₇ m i) (A m i) z

def free (m : ℕ) (i : Fin 8) := A m i * U m i
def B (m : ℕ) (i : Fin 8) := actual m i + free m i

theorem firstLength_count {m : ℕ} {i : Fin 8} (h : u i * M₀ m i ≤ A m i) :
    firstLength m i + sumSq i * M₀ m i ^ 2 = A m i * n₇ m i + n₇ m i ^ 2 := by
  rw [firstLength,(template_count i).2.1, Nat.add_right_comm,← Nat.add_mul,template_eq,n₇]
  calc
    _ = ((A m i - u i * M₀ m i) + u i * M₀ m i) * (N i * M₀ m i) + (N i * M₀ m i)^2 := by ring
    _ = _ := by rw [Nat.sub_add_cancel h]

theorem actual_count {m : ℕ} {i : Fin 8} (h : u i * M₀ m i ≤ A m i) :
    actual m i + sumSq i * M₀ m i ^ 2 = U m i ^ 2 + A m i * n₇ m i := by
  rw [actual, Nat.add_right_comm,firstLength_count h,Nat.add_assoc,level_sum,Nat.add_comm,U]

theorem actual_cast {m : ℕ} {i : Fin 8} (h : u i * M₀ m i ≤ A m i) (hd : 6 ≤ depth m) :
    (actual m i:ℝ) = chainBudget m i ^ 2 + width m i ^ 2 * (H₀ m i - H₂ m i) := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (actual_count h)
  push_cast at he
  rw [sumSq_cast,M₀_cast,U_cast i hd,A_cast,n₇_cast] at he
  rw [H₀,Profile.errorSum_expand,H₂,Profile.errorSquare_expand]
  rw [H₀,Profile.errorSum_expand] at he
  linarith

theorem B_cast {m : ℕ} {i : Fin 8} (hm : 1 ≤ base m) (hi : active m i) (hd : 6 ≤ depth m) :
    (B m i : ℝ) = covered m i := by
  rw [B,free,Nat.cast_add,Nat.cast_mul,A_cast,U_cast i hd,actual_cast (width_capacity hm hi).2 hd]
  rfl

theorem B_eq : ∀ᶠ m : ℕ in atTop, (B m (choice m) : ℝ) = length m := by
  filter_upwards [base_large,depth_large] with m hm hd
  exact B_cast hm (chosen hm).1 hd

theorem B_liminf : 613/1000 ≤
    liminf (fun m : ℕ => (m:ℝ)^2/((m:ℝ)^2-B m (choice m)) - (T m + V m)) atTop := by
  refine length_liminf_strong.trans_eq (liminf_congr ?_)
  filter_upwards [B_eq] with m h
  rw [h,remainder]

end
end MultiplicationBudget.BudgetAsymptotics.Segment
