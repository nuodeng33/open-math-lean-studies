module

public import ShiftedKrylov

@[expose] public section

/-! The scalar mark needs only one right and one left Krylov table. The
rank-one formula is proved from the actual Hessenberg superdiagonal,
not presumed from approximate spectra. -/
open Matrix
open scoped BigOperators

namespace IE28
noncomputable section

theorem hess_null_first_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hA : upperBand 1 A)
    (hE : ∀ i j, i.val+1 = j.val → A i j = j.val)
    {v : Fin (n+1) → ℝ} (hv : A*ᵥv = 0) (hv0 : v 0 = 0) : v = 0 := by
  have h (k : ℕ) : ∀ i : Fin (n+1), i.val = k → v i = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi
      by_cases hk : k = 0
      · have he : i = 0 := Fin.ext (hi.trans hk)
        exact he ▸ hv0
      · let j : Fin (n+1) := ⟨k-1,by have := i.isLt; omega⟩
        have he : j.val+1 = i.val := by dsimp [j]; omega
        have H := congrFun hv j
        change (∑ a, A j a * v a) = 0 at H
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at H
        · rw [hE j i he] at H
          refine (mul_eq_zero.mp H).resolve_left ?_
          exact_mod_cast show i.val ≠ 0 by omega
        · intro a _ ha
          by_cases ha' : a.val < k
          · rw [ih a.val ha' a rfl,mul_zero]
          · have hne : a.val ≠ i.val := fun hh => ha (Fin.ext hh)
            rw [hA j a (by omega),zero_mul]
  exact funext (fun i => h i.val i rfl)

theorem hess_top_power_rank_one {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hA : upperBand 1 A)
    (hE : ∀ i j, i.val+1=j.val → A i j = j.val)
    (h : ∀ i, (A^(n+1)) i (Fin.last n) = 0) :
    ∀ i j, (A^n) i j = (A^n) i (Fin.last n) * ((A^n) 0 j/(n.factorial : ℝ)) := by
  let P := A^n
  let v : Fin (n+1) → ℝ := fun i => P i (Fin.last n)
  have h0 : v 0 = n.factorial := by
    simpa [P,v,Nat.descFactorial_self] using
      hessenberg_superdiag_power hA hE n (0 : Fin (n+1)) (Fin.last n) (by simp)
  have hZ := hessenberg_nilpotent_from_last_column A hA hE h
  have hP : A*P = 0 := by rwa [← pow_succ']
  intro i j
  let r := P 0 j/(n.factorial : ℝ)
  let w : Fin (n+1) → ℝ := fun i => P i j - v i*r
  have hw₀ : w 0 = 0 := by
    dsimp only [w,r]
    rw [h0,mul_comm,div_mul_cancel₀ _ (by positivity : (n.factorial : ℝ) ≠ 0),sub_self]
  have hw : A*ᵥw = 0 := by
    funext a
    change (∑ b, A a b * (P b j - v b*r)) = 0
    simp only [mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
    change (A*P) a j - (A*P) a (Fin.last n)*r = 0
    rw [hP,Matrix.zero_apply,Matrix.zero_apply,zero_mul,sub_self]
  exact sub_eq_zero.mp (congrFun (hess_null_first_zero A hA hE hw hw₀) i)

theorem hess_trace_rank_one_contraction {n : ℕ} (A D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hA : upperBand 1 A)
    (hE : ∀ i j, i.val+1=j.val → A i j = j.val)
    (h : ∀ i, (A^(n+1)) i (Fin.last n) = 0) :
    trace (A^n*D) =
      (∑ j, (A^n) 0 j*(∑ i, D j i*(A^n) i (Fin.last n)))/(n.factorial : ℝ) := by
  unfold Matrix.trace Matrix.diag
  conv_lhs =>
    simp only [Matrix.mul_apply]
    arg 2; ext i
    arg 2; ext j
    rw [hess_top_power_rank_one A hA hE h i j]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end IE28
