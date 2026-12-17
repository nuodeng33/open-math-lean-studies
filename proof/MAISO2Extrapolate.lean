module

public import MAISO2Information

@[expose] public section

/-! Integer extrapolation from 0,…,k to an arbitrary nonnegative
integer M. Newton differences need no analytic extension and give
total variation ≤ 3^M, adequate for M=O(k). -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}


def increment {k : ℕ} (v : Fin (k+1) → ℝ) (j : Fin (k+2)) :=
  Fin.cons (α:=fun _ => ℝ) 0 v j - Fin.snoc (α:=fun _ => ℝ) v 0 j

theorem increment_sum {k : ℕ} (v : Fin (k+1) → ℝ) (f : ℕ → ℝ) :
    ∑ i : Fin (k+2), increment v i * f i.val =
      ∑ i : Fin (k+1), v i * (f (i.val+1) - f i.val) := by
  simp only [increment,sub_mul,Finset.sum_sub_distrib]
  conv_lhs =>
    lhs
    rw [Fin.sum_univ_succ]
  conv_lhs =>
    rhs
    rw [Fin.sum_univ_castSucc]
  simp [mul_sub,Finset.sum_sub_distrib]

theorem increment_abs {k : ℕ} (v : Fin (k+1) → ℝ) :
    ∑ i : Fin (k+2), |increment v i| ≤ 2 * ∑ j, |v j| := by
  unfold increment
  apply (Finset.sum_le_sum (fun i _ => abs_sub _ _)).trans
  rw [Finset.sum_add_distrib]
  conv_lhs =>
    lhs
    rw [Fin.sum_univ_succ]
  conv_lhs =>
    rhs
    rw [Fin.sum_univ_castSucc]
  simp [two_mul]

theorem moment_diff {m k : ℕ} (v : Fin (k+1) → ℝ)
    (h : ∀ d ≤ k, ∑ i, v i * (i.val:ℝ)^d = (m:ℝ)^d) (d : ℕ) (hd : d ≤ k+1) :
    ∑ i : Fin (k+2), increment v i * (i.val:ℝ)^d =
      ((m:ℝ)+1)^d - (m:ℝ)^d := by
  have hh (x : ℝ) : (x+1)^d - x^d = ∑ j ∈ Finset.range d, x^j*(d.choose j:ℝ) := by
    rw [add_pow, Finset.sum_range_succ]
    simp
  rw [increment_sum v (fun i => (i:ℝ)^d)]
  simp only [Nat.cast_add,Nat.cast_one,hh,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [←mul_assoc,←Finset.sum_mul]
  rw [h j (by have := Finset.mem_range.mp hj; omega)]

#print axioms moment_diff

theorem extrapolateWeights (k M : ℕ) :
    ∃ v : Fin (k+1) → ℝ, (∑ i, |v i|) ≤ 3^M ∧
      ∀ d ≤ k, ∑ i, v i * (i.val:ℝ)^d = (M:ℝ)^d := by
  induction k generalizing M with
  | zero =>
    refine ⟨fun _ => 1,?_,?_⟩
    · simpa using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=M))
    · intro d h; have : d=0 := by omega
      simp [this]
  | succ k ih =>
    choose v hv hm using ih
    let V := fun i : Fin (k+2) => (if i=0 then (1:ℝ) else 0) +
      ∑ j ∈ Finset.range M, increment (v j) i
    refine ⟨V,?_,?_⟩
    · have h (i : Fin (k+2)) :
          |V i| ≤ (if i=0 then (1:ℝ) else 0) + ∑ j ∈ Finset.range M, |increment (v j) i| := by
        unfold V
        apply (abs_add_le _ _).trans
        exact add_le_add (by split <;> simp) (Finset.abs_sum_le_sum_abs _ _)
      apply (Finset.sum_le_sum (fun i _ => h i)).trans
      rw [Finset.sum_add_distrib,Finset.sum_comm (s:=Finset.univ) (t:=Finset.range M)]
      have hg : ∑ j ∈ Finset.range M, 2*(3:ℝ)^j = 3^M-1 := by
        clear h V
        induction M with
        | zero => simp
        | succ m h => rw [Finset.sum_range_succ,h,pow_succ]; ring
      have hh := Finset.sum_le_sum (s:=Finset.range M) (fun j _ =>
        (increment_abs (v j)).trans (mul_le_mul_of_nonneg_left (hv j) zero_le_two))
      rw [hg] at hh
      simpa using add_le_add_right hh (1:ℝ)
    · intro d hd
      simp only [V,add_mul,Finset.sum_add_distrib,Finset.sum_mul,ite_mul,one_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ,if_true,Fin.val_zero,Nat.cast_zero]
      rw [Finset.sum_comm]
      simp_rw [fun j => moment_diff (v j) (hm j) d hd]
      have hh := Finset.sum_range_sub (fun j : ℕ => (j:ℝ)^d) M
      push_cast at hh
      rw [hh]; ring

#print axioms extrapolateWeights

end
end MAIS.O2.Radius
