module

public import ConfluentTriangular

@[expose] public section

/-! The true scaled first m−1 equations have an analytic ε-lift at every
finite real last-row parameter τ. The square Jacobian is proved
invertible from the already verified exact triangular pivots. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

def rayEquations {n : ℕ} (c : Fin (n+1) → ℝ) (τ : ℝ) (z : (Fin n → ℝ) × ℝ) (j : Fin n) : ℝ :=
  plusCoefficient (confluentMatrix c (z.2,Fin.cons 1 z.1,τ)) (j.val+1)

private theorem plusCoefficient_reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℝ) (j : ℕ) :
    plusCoefficient (reindex e e M) j = plusCoefficient M j := by
  have H : 1 + (X : ℝ[X]) • polyLift (reindex e e M) =
      reindex e e (1 + (X : ℝ[X]) • polyLift M) := by
    ext i k : 1
    simp only [Matrix.add_apply,Matrix.smul_apply,polyLift,RingHom.mapMatrix_apply,
      Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.map_apply,Matrix.one_apply,e.symm.injective.eq_iff]
  unfold plusCoefficient
  rw [H,Matrix.det_reindex_self]

theorem rayEquations_at_zero {n : ℕ} (c : Fin (n+1) → ℝ) (τ : ℝ) (p : Fin n → ℝ) (j : Fin n) :
    rayEquations c τ (p,0) j = plusCoefficient (confluentOrdered (Fin.cons 1 p) τ) (j.val+1) := by
  unfold rayEquations confluentMatrix confluentOrdered
  have H : confluentNodes c (0, Fin.cons 1 p, τ) = (0 : Fin (n+1) → ℝ) := by
    funext i
    simp [confluentNodes]
  rw [H]
  exact (plusCoefficient_reindex (confluentIndex (n+1))
    (splitChartMatrix 0 (Fin.cons 1 p) τ) (j.val+1)).symm

theorem local_rayEquations {n : ℕ} (c : Fin (n+1) → ℝ) (τ : ℝ) (a : Fin n → ℝ) :
    ContDiffAt ℝ ω (rayEquations c τ) (a,0) := by
  apply contDiffAt_pi.mpr
  intro j
  let E : ((Fin n → ℝ) × ℝ) → ConfluentParams (n+1) := fun z => (z.2, Fin.cons 1 z.1, τ)
  have hE : ContDiffAt ℝ ω E (a,0) := by
    apply ContDiffAt.prodMk contDiff_snd.contDiffAt
    apply ContDiffAt.prodMk _ contDiffAt_const
    apply contDiffAt_pi.mpr
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact contDiffAt_const
    · exact ((contDiff_apply ℝ (fun _ => ℝ) k).comp contDiff_fst).contDiffAt
  have H := local_confluentCoefficient c (Fin.cons 1 a) τ (j.val+1)
  exact H.comp (a,0) hE

theorem cons_single_direction {n : ℕ} (p : Fin n → ℝ) (k : Fin n) (s : ℝ) :
    Fin.cons 1 (p + s • (Pi.single k 1 : Fin n → ℝ)) =
      Fin.cons 1 p + (Pi.single k.succ s : Fin (n+1) → ℝ) := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp
  · by_cases h : l = k
    · subst l
      simp
    · simp [h]

theorem rayEquations_invertible_derivative {n : ℕ}
    (c : Fin (n+1) → ℝ) (τ : ℝ) (a : Fin n → ℝ) :
    ∃ A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      HasFDerivAt (fun p => rayEquations c τ (p,0)) (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) a := by
  let f : (Fin n → ℝ) → Fin n → ℝ := fun p => rayEquations c τ (p,0)
  let A := fderiv ℝ f a
  have hf : ContDiffAt ℝ ω f a := (local_rayEquations c τ a).comp a
    (contDiff_id.contDiffAt.prodMk contDiffAt_const)
  have hA : HasFDerivAt f A a := (hf.differentiableAt (by simp)).hasFDerivAt
  have hline (k j : Fin n) : HasDerivAt
      (fun s : ℝ => plusCoefficient (confluentOrdered
        (Fin.cons 1 a + (Pi.single k.succ s : Fin (n+1) → ℝ)) τ) (j.val+1))
      (A (Pi.single k 1) j) 0 := by
    have hL : HasDerivAt (fun s : ℝ => a + s • (Pi.single k 1 : Fin n → ℝ)) (Pi.single k 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1 : Fin n → ℝ)).const_add a
    have H := hA.comp_hasDerivAt_of_eq 0 hL (by simp)
    have H' := ((ContinuousLinearMap.proj j) : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 H
    change HasDerivAt (fun s : ℝ => rayEquations c τ (a+s • (Pi.single k 1 : Fin n → ℝ),0) j)
      (A (Pi.single k 1) j) 0 at H'
    simpa only [rayEquations_at_zero,cons_single_direction] using H'
  have hdiag (j : Fin n) : A (Pi.single j 1) j = confluentPivotScalar (n+1) (j.val+1) :=
    (hline j j).unique (confluent_pivot_derivative (Fin.cons 1 a) τ rfl j.succ (Nat.succ_pos _))
  have hhigh (k j : Fin n) (hkj : j < k) : A (Pi.single k 1) j = 0 :=
    (hline k j).unique (confluent_higher_derivative_zero (Fin.cons 1 a) τ k.succ j.val
      (show j.val+1 < k.val+1 from Nat.add_lt_add_right hkj 1))
  have hzero (w : Fin n → ℝ) (hw : A w = 0) : w = 0 := by
    classical
    by_contra h
    let S := Finset.univ.filter (fun i : Fin n => w i ≠ 0)
    have hS : S.Nonempty := by
      by_contra H
      apply h
      funext i
      by_contra hwi
      exact H ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩⟩
    let j := S.min' hS
    have hx : j ∈ S := Finset.min'_mem _ _
    have hj := (Finset.mem_filter.mp hx).2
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
    · rw [hdiag] at H
      exact mul_ne_zero hj (confluentPivotScalar_ne_zero j.succ.isLt) H
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hkj | hjk
      · rw [hL _ hkj,zero_mul]
      · rw [hhigh k j hjk,mul_zero]
  have hi : Function.Injective A := by
    intro x y h
    exact sub_eq_zero.mp (hzero (x-y) (by rw [map_sub,h,sub_self]))
  let L := (A.toLinearMap.linearEquivOfInjective hi rfl).toContinuousLinearEquiv
  refine ⟨L,?_⟩
  have HH : (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = A := by
    apply ContinuousLinearMap.ext
    intro i
    rfl
  simpa only [HH] using hA

theorem actual_ray_lift {n : ℕ} (c : Fin (n+1) → ℝ) (τ : ℝ) :
    ∃ (a : Fin n → ℝ) (g : ℝ → Fin n → ℝ), g 0 = a ∧ ContDiffAt ℝ ω g 0 ∧
      (∀ᶠ ε : ℝ in 𝓝 0, rayEquations c τ (g ε,ε) = 0) ∧
      ∀ j : Fin n, plusCoefficient (confluentOrdered (Fin.cons 1 a) τ) (j.val+1) = 0 := by
  obtain ⟨p,⟨hp,hp'⟩,_⟩ := confluent_full_solution n τ
  let a := fun i : Fin n => p i.succ
  have ha : (Fin.cons 1 a : Fin (n+1) → ℝ) = p := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hp.symm
    · rfl
  have hz : rayEquations c τ (a,0) = 0 := by
    funext j
    rw [rayEquations_at_zero, ha,Pi.zero_apply]
    exact hp' j.succ (Nat.succ_pos _)
  obtain ⟨A, hA⟩ := rayEquations_invertible_derivative c τ a
  obtain ⟨g,hg,hd,he,_⟩ := regular_zero_graph (rayEquations c τ) a 0 (local_rayEquations c τ a) hz A hA
  exact ⟨a,g,hg,hd,he,fun j => by rw [ha]; exact hp' j.succ (Nat.succ_pos _)⟩

#print axioms IE28.rayEquations_invertible_derivative
#print axioms IE28.actual_ray_lift

end
end IE28
