import EulerBranchScale

/-! Exact invertibility of the real analytic g-coordinate Jacobian. -/
open Matrix Polynomial
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

theorem triangular_linear_substitute {n : ℕ} (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hdiag : ∀ j : Fin n, A (Pi.single j 1) j ≠ 0)
    (hhigher : ∀ i j : Fin n, j < i → A (Pi.single i 1) j = 0) :
    Function.Injective A := by
  classical
  have hzero (w : Fin n → ℝ) (hw : A w = 0) : w = 0 := by
    by_contra h
    let S := Finset.univ.filter (fun i : Fin n => w i ≠ 0)
    have hS : S.Nonempty := by
      by_contra H
      apply h
      funext i
      by_contra hwi
      exact H ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwi⟩⟩
    let j := S.min' hS
    have hj := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hL (i : Fin n) (hi : i < j) : w i = 0 := by
      by_contra H
      exact (not_le_of_gt hi) (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩))
    have heq : w = ∑ k : Fin n, w k • (Pi.single k 1 : Fin n → ℝ) := by
      funext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne (Ne.symm hk)]
    have H : (∑ k : Fin n, w k * A (Pi.single k 1) j) = 0 := by
      have H := congrFun hw j
      nth_rewrite 1 [heq] at H
      simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using H
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at H
    · exact mul_ne_zero hj (hdiag j) H
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hkj | hjk
      · rw [hL _ hkj,zero_mul]
      · rw [hhigher k j hjk,mul_zero]
  intro x y h
  exact sub_eq_zero.mp (hzero (x-y) (by rw [map_sub,h,sub_self]))

def collisionFirst {n : ℕ} (ρ : ℝ) (u : Fin n → ℝ) (j : Fin n) : ℝ :=
    plusCoefficient (shiftedCollision (Fin.cons 1 u)) (j.val+1) -
      ((n+1).choose (j.val+1) : ℝ)*ρ^(j.val+1)

open private IE28.cons_single_direction from ConfluentRayLift in
theorem collisionFirst_regular {n : ℕ} (ρ : ℝ) (u : Fin n → ℝ)
    (hS : ContDiffAt ℝ ω (collisionFirst ρ) u) :
    ∃ A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      HasFDerivAt (collisionFirst ρ) (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) u := by
  let F : (Fin n → ℝ) → Fin n → ℝ := collisionFirst ρ
  let A := fderiv ℝ F u
  have hA : HasFDerivAt F A u := (hS.differentiableAt (by simp)).hasFDerivAt
  have hline (k j : Fin n) : HasDerivAt
      (fun s : ℝ => plusCoefficient (shiftedCollision (Fin.cons 1 u+Pi.single k.succ s)) (j.val+1))
      (A (Pi.single k 1) j) 0 := by
    have hL : HasDerivAt (fun s : ℝ => u+s • (Pi.single k 1 : Fin n → ℝ)) (Pi.single k 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1 : Fin n → ℝ)).const_add u
    have H := hA.comp_hasDerivAt_of_eq 0 hL (by simp)
    have H' := ((ContinuousLinearMap.proj j) : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 H
    change HasDerivAt (fun s => F (u+s • (Pi.single k 1 : Fin n → ℝ)) j) (A (Pi.single k 1) j) 0 at H'
    have H'' := H'.add_const (((n+1).choose (j.val+1) : ℝ)*ρ^(j.val+1))
    simpa only [F,collisionFirst,sub_add_cancel,IE28.cons_single_direction] using H''
  have hdiag (j : Fin n) : A (Pi.single j 1) j = confluentPivotScalar (n+1) (j.val+1) :=
    (hline j j).unique (shiftedCollision_pivot_derivative (Fin.cons 1 u) rfl j.succ (Nat.succ_pos _))
  have hhigh (k j : Fin n) (hkj : j < k) : A (Pi.single k 1) j = 0 :=
    (hline k j).unique (shiftedCollision_higher_derivative (Fin.cons 1 u) k.succ j.val
      (show j.val+1 < k.val+1 from Nat.add_lt_add_right hkj 1))
  have hi := triangular_linear_substitute A (fun j => by rw [hdiag]; exact confluentPivotScalar_ne_zero j.succ.isLt) hhigh
  let L := (A.toLinearMap.linearEquivOfInjective hi rfl).toContinuousLinearEquiv
  refine ⟨L,?_⟩
  have HH : (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = A := by
    apply ContinuousLinearMap.ext
    intro i
    rfl
  simpa only [HH] using hA

#print axioms IE28.collisionFirst_regular

end
end IE28
