module
public import ShellLaw
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
private theorem p_nonnegative (s r j : ℕ) : 0 ≤ inclusionProb s r j := by
  unfold inclusionProb; split_ifs <;> positivity
theorem inclusion_step_half {s r : ℕ} (hr : 2*r≤s) (j : ℕ) :
    2*inclusionProb s r (j+1) ≤ inclusionProb s r j := by
  by_cases h : j+1 ≤ r
  · have hjs : j+1 ≤ s := by omega
    let n:=s-(j+1)
    let k:=r-(j+1)
    have hn : n+1=s-j := by dsimp [n];omega
    have hk : k+1=r-j := by dsimp [k];omega
    have he:=Nat.add_one_mul_choose_eq n k
    rw [hn,hk] at he
    have hc : 2*(r-j) ≤ s-j := by omega
    have hpos : 0<s-j := by omega
    have hnat : 2*n.choose k ≤ (s-j).choose (r-j) := by
      apply Nat.le_of_mul_le_mul_left (c:=s-j) _ hpos
      calc
        _ = 2*((s-j)*n.choose k) := by ring
        _ = (s-j).choose (r-j) * (2*(r-j)) := by rw [he];ring
        _ ≤ _ := by rw [Nat.mul_comm (s-j)]; exact Nat.mul_le_mul_left _ hc
    have hc' : 2*(n.choose k:ℝ) ≤ ((s-j).choose (r-j):ℝ) := by exact_mod_cast hnat
    rw [inclusionProb,ite_eq_left h,inclusionProb,ite_eq_left (by omega : j≤r),←mul_div_assoc]
    exact div_le_div_of_nonneg_right hc' (Nat.cast_nonneg _)
  · rw [inclusionProb,ite_eq_right h,mul_zero]
    exact p_nonnegative _ _ _

theorem inclusion_one {s r : ℕ} (hr : 0<r) (hrs : r≤s) :
    inclusionProb s r 1 = (r:ℝ)/s := by
  have hs : 0<s := by omega
  have he:=Nat.add_one_mul_choose_eq (s-1) (r-1)
  rw [show s-1+1=s by omega,show r-1+1=r by omega] at he
  have he' := congrArg (fun t : ℕ => (t:ℝ)) he
  simp only [Nat.cast_mul] at he'
  rw [inclusionProb,ite_eq_left (by omega : 1≤r)]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hrs).ne') (Nat.cast_ne_zero.mpr hs.ne')).mpr
  linarith
end StructureCompetition.Angular.WeightedCube
