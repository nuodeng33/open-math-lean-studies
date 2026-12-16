import O44Moments
import O44Compact

/-! # O44: the explicit two-dimensional trial for five features.
Rows outside the triangle are constant at their means. No assumptions
on the existence of an optimal network enter the comparison. -/

open IntegralAscent.MAIS.O47 MeasureTheory Set Matrix

namespace O44
noncomputable section

variable {S : ℝ}

def trialW : Matrix (Fin 2) (Fin 5) ℝ :=
  !![1, -1/2, -1/2, 0, 0; 0, Real.sqrt 3/2, -(Real.sqrt 3)/2, 0, 0]

def trial (S : ℝ) : Params 2 5 :=
  (trialW, ![0, 0, 0, (1-S)/2, (1-S)/2])

private def triangle : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, -1/2, -1/2, 0, 0; -1/2, 1, -1/2, 0, 0; -1/2, -1/2, 1, 0, 0;
      0, 0, 0, 0, 0; 0, 0, 0, 0, 0]

private theorem trial_gram : trialWᵀ * trialW = triangle := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, trialW, triangle, Fin.sum_univ_succ] <;> nlinarith

theorem trial_R : interference trialW = 3/2 := by
  rw [interference_eq_gram, trial_gram]
  norm_num [triangle, Fin.sum_univ_succ, show (0 : Fin 5) ≠ 2 by decide,
    show (1 : Fin 5) ≠ 2 by decide, show (2 : Fin 5) ≠ 1 by decide]

private theorem trial_stored (S : ℝ) (x : Fin 5 → ℝ) (i : Fin 5) (hi : i.val < 3) :
    network (trial S) x i =
      max (x i - (x (i.succAbove 0) + x (i.succAbove 1))/2) 0 := by
  simp only [network, trial, trial_gram, Pi.add_apply, Matrix.mulVec, dotProduct]
  congr 1
  fin_cases i <;> simp at hi <;> norm_num [triangle, Fin.sum_univ_succ, Fin.succAbove,
    show (0 : Fin 5) < ⟨2, by decide⟩ by decide,
    show (1 : Fin 5) < ⟨2, by decide⟩ by decide] <;> ring!

private theorem trial_dropped (h1 : S ≤ 1) (x : Fin 5 → ℝ) (i : Fin 5) (hi : ¬i.val < 3) :
    network (trial S) x i = (1-S)/2 := by
  simp only [network, trial, trial_gram, Pi.add_apply, Matrix.mulVec, dotProduct]
  have hm : max ((1-S)/2) 0 = (1-S)/2 := max_eq_left (by linarith)
  fin_cases i <;> simp at hi <;> norm_num [triangle, Fin.sum_univ_succ, hm]

theorem trial_loss (h0 : 0 ≤ S) (h1 : S ≤ 1) :
    taskLoss S (trial S) ≤ 2 * coordVar S + (1-S)^2/2 + 3*(1-S)^3/8 := by
  unfold taskLoss
  rw [integral_finset_sum _ (fun j _ => integrable_dataLaw h0 h1
    (by simp only [network]; fun_prop))]
  let u := (1-S)^2/6 + (1-S)^3/8
  calc
    _ ≤ ∑ i : Fin 5, if i.val < 3 then u else coordVar S := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · simp_rw [fun x => trial_stored S x i h]
        exact stored_row h0 h1 i 0 1 (by decide)
      · simp_rw [fun x => trial_dropped h1 x i h]
        rw [integral_dataLaw_eval h0 h1 (g := fun y => (y - (1-S)/2)^2)
          (by fun_prop) i, coordLaw_variance h0 h1]
    _ = _ := by norm_num [u, Fin.sum_univ_succ]; ring

/-- The exact threshold in the body of #64. -/
def edge (S : ℝ) : ℝ := (2/3)*(coordVar S - (1-S)^2/2 - 3*(1-S)^3/8)

theorem edge_positive : 0 < edge (999/1000) := by norm_num [edge, coordVar]

theorem trial_slice (h0 : 0 < S) (h1 : S < 1) {t : ℝ} (ht : 0 < t) (h : t < edge S) :
    (argminSet (n:=2) (m:=5) S t).Nonempty ∧
      ∀ p ∈ argminSet (n:=2) (m:=5) S t, taskLoss S p < 3 * coordVar S := by
  refine ⟨(physical_endpoint (n:=2) (m:=5) (by decide) h0 h1).1 t ht.le, ?_⟩
  intro p hp
  have hb := hp (trial S)
  unfold objective at hb
  have hr : interference (trial S).1 = 3/2 := trial_R
  rw [hr] at hb
  unfold edge at h
  linarith [mul_nonneg ht.le (interference_nonneg p.1), trial_loss h0.le h1.le]

theorem small_penalty :
    0 < edge (999/1000) ∧ ∀ t, 0 < t → t < edge (999/1000) →
      (argminSet (n:=2) (m:=5) (999/1000) t).Nonempty ∧
        ∀ p ∈ argminSet (n:=2) (m:=5) (999/1000) t,
          taskLoss (999/1000) p < 3 * coordVar (999/1000) :=
  ⟨edge_positive, fun _ ht h => trial_slice (by norm_num) (by norm_num) ht h⟩


/-- The numerical comparison is also a direct comparison with every
orthogonal network; no direction or bias is fixed here. -/
theorem orthogonal_loss {n m : ℕ} (h0 : 0 ≤ S) (h1 : S ≤ 1)
    (q : Params n m) (hq : ∀ i j, i ≠ j → q.1.col i ⬝ᵥ q.1.col j = 0) :
    ((m : ℝ) - n) * coordVar S ≤ taskLoss S q := by
  have hr : interference q.1 = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · rfl
    · rw [hq i j h]; norm_num
  simpa only [objective, hr, mul_zero, add_zero] using
    objective_lower_bound h0 h1 le_rfl q

/-- The unconditional results of #64, on the original parameter space:
global attainment, least-interference derivative, strict tail and a
nonempty, explicitly bounded, low-penalty interval beating all orthogonal models. -/
theorem issue64 :
    (∀ (n m : ℕ), 2 ≤ n → n < m → ∀ s : ℝ, 0 < s → s < 1 →
      (∀ t : ℝ, 0 ≤ t → (argminSet (n:=n) (m:=m) s t).Nonempty) ∧
      (∃ u ∈ argminSet (n:=n) (m:=m) s 0,
        (∀ p ∈ argminSet (n:=n) (m:=m) s 0, interference u.1 ≤ interference p.1) ∧
        HasDerivWithinAt (value (taskLoss (n:=n) (m:=m) s) (fun p => interference p.1))
          (interference u.1) (Ici 0) 0) ∧
      (∀ t : ℝ, coordVar s < t →
        ∀ p ∈ argminSet (n:=n) (m:=m) s t, coherence p.1 = 0)) ∧
    (0 < edge (999/1000) ∧ ∀ t, 0 < t → t < edge (999/1000) →
      (argminSet (n:=2) (m:=5) (999/1000) t).Nonempty ∧
      ∀ p ∈ argminSet (n:=2) (m:=5) (999/1000) t,
        taskLoss (999/1000) p < 3 * coordVar (999/1000) ∧
        ∀ q : Params 2 5, (∀ i j, i ≠ j → q.1.col i ⬝ᵥ q.1.col j = 0) →
          taskLoss (999/1000) p < taskLoss (999/1000) q) := by
  constructor
  · intro n m _ hnm s h0 h1
    obtain ⟨ha,hd⟩ := physical_endpoint hnm h0 h1
    exact ⟨ha,hd,fun _ ht => (strict_tail h0.le h1 hnm.le ht).2⟩
  refine ⟨small_penalty.1, ?_⟩
  intro t ht he
  obtain ⟨ha,hb⟩ := small_penalty.2 t ht he
  refine ⟨ha, fun p hp => ⟨hb p hp, ?_⟩⟩
  intro q hq
  have hq' := orthogonal_loss (S:=999/1000) (by norm_num) (by norm_num) q hq
  norm_num only [Nat.cast_ofNat, show (5:ℝ)-2 = 3 by norm_num] at hq'
  exact (hb p hp).trans_le hq'

end
end O44

#print axioms O44.trial_R
#print axioms O44.trial_loss
#print axioms O44.small_penalty
#print axioms O44.issue64
