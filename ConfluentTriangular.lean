module

public import ConfluentAffine

@[expose] public section

/-! Solve all first n equations of the actual confluent chart, uniformly in
the real last weight t. The exact nonzero binomial pivots give uniqueness;
no sample verification, rank assumption or numerical solve is used. -/
open Matrix
open scoped BigOperators

namespace IE28
noncomputable section

def confluentPivotScalar (m l : ℕ) : ℝ :=
  (-1 : ℝ)^(l-1) * (l.factorial * m.choose (l+1) : ℕ)

theorem confluentPivotScalar_ne_zero {m l : ℕ} (hl : l < m) : confluentPivotScalar m l ≠ 0 := by
  unfold confluentPivotScalar
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  exact Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.ne_of_gt (Nat.choose_pos hl)))

private theorem confluent_partial_solution (n : ℕ) (t : ℝ) (k : ℕ) (hk : k ≤ n) :
    ∃ p : Fin (n+1) → ℝ, p 0 = 1 ∧ ∀ j : Fin (n+1), 0 < j.val → j.val ≤ k →
      plusCoefficient (confluentOrdered p t) j.val = 0 := by
  induction k with
  | zero =>
    refine ⟨1,rfl,?_⟩
    intro j h₁ h₂
    omega
  | succ k ih =>
    obtain ⟨p,hp,hprev⟩ := ih (by omega)
    let l : Fin (n+1) := ⟨k+1, by omega⟩
    let e := plusCoefficient (confluentOrdered p t) l.val
    let w := -e / confluentPivotScalar (n+1) l.val
    have h0 : (0 : Fin (n+1)) ≠ l := by
      intro H
      have h := congrArg Fin.val H
      change 0 = k+1 at h
      omega
    refine ⟨p+(Pi.single l w : Fin (n+1) → ℝ), by simp [hp, Pi.single_eq_of_ne h0], ?_⟩
    intro j hj hJ
    by_cases h : j = l
    · subst j
      rw [confluent_pivot_affine p t hp l (Nat.succ_pos _) w]
      change e + confluentPivotScalar (n+1) l.val * w = 0
      change e + confluentPivotScalar (n+1) l.val * (-e / confluentPivotScalar (n+1) l.val) = 0
      rw [mul_comm (confluentPivotScalar (n+1) l.val),
        div_mul_cancel₀ _ (confluentPivotScalar_ne_zero l.isLt),add_neg_cancel]
    · have hk' : j.val ≤ k := by
        have hne : j.val ≠ k+1 := fun he => h (Fin.ext he)
        omega
      have hh : j.val-1+1 < l.val := by
        change j.val-1+1 < k+1
        omega
      have H := confluent_higher_affine p t l (j.val-1) hh w
      rw [Nat.sub_add_cancel hj] at H
      rw [H]
      exact hprev j hj hk' 

private def changeCoords {m : ℕ} (s : Finset (Fin m)) (p p' : Fin m → ℝ) : Fin m → ℝ :=
  fun i => if i ∈ s then p' i else p i

private theorem higher_set_irrelevant {n : ℕ} (p p' : Fin (n+1) → ℝ) (t : ℝ) (q : ℕ)
    (s : Finset (Fin (n+1))) (hs : ∀ i ∈ s, q+1 < i.val) :
    plusCoefficient (confluentOrdered (changeCoords s p p') t) (q+1) =
      plusCoefficient (confluentOrdered p t) (q+1) := by
  induction s using Finset.induction_on with
  | empty =>
    have H : changeCoords ∅ p p' = p := by funext i; simp [changeCoords]
    rw [H]
  | @insert a s ha ih =>
    have H : changeCoords (insert a s) p p' =
        changeCoords s p p' + (Pi.single a (p' a-p a) : Fin (n+1) → ℝ) := by
      funext i
      by_cases hi : i = a
      · subst i
        simp [changeCoords,ha]
      · simp [changeCoords,hi,Finset.mem_insert]
    rw [H, confluent_higher_affine _ t a q (hs a (Finset.mem_insert_self _ _))]
    exact ih (fun i h => hs i (Finset.mem_insert_of_mem h))

theorem confluent_low_dependence {n : ℕ} (p p' : Fin (n+1) → ℝ) (t : ℝ) (q : ℕ)
    (h : ∀ i : Fin (n+1), i.val ≤ q+1 → p i = p' i) :
    plusCoefficient (confluentOrdered p t) (q+1) = plusCoefficient (confluentOrdered p' t) (q+1) := by
  let s := Finset.univ.filter (fun i : Fin (n+1) => q+1 < i.val)
  have H : changeCoords s p p' = p' := by
    funext i
    by_cases hi : q+1 < i.val
    · simp [changeCoords,s,hi]
    · simp [changeCoords,s,hi,h i (by omega)]
  rw [← H]
  exact (higher_set_irrelevant p p' t q s (fun i hi => (Finset.mem_filter.mp hi).2)).symm

theorem confluent_full_solution (n : ℕ) (t : ℝ) :
    ∃! p : Fin (n+1) → ℝ, p 0 = 1 ∧ ∀ j : Fin (n+1), 0 < j.val →
      plusCoefficient (confluentOrdered p t) j.val = 0 := by
  classical
  obtain ⟨p,hp,hP⟩ := confluent_partial_solution n t n le_rfl
  refine ⟨p,⟨hp,fun j hj => hP j hj (Nat.le_of_lt_succ j.isLt)⟩, ?_⟩
  intro q ⟨hq,hQ⟩
  by_contra hne
  let S := Finset.univ.filter (fun i : Fin (n+1) => p i ≠ q i)
  have hS : S.Nonempty := by
    by_contra! h
    apply hne
    funext i
    by_contra! hn
    have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hn⟩
    rw [h] at hm
    exact Finset.notMem_empty i hm
  let j := S.min' hS
  have hj : j ∈ S := Finset.min'_mem _ _
  have hn : p j ≠ q j := (Finset.mem_filter.mp hj).2
  have hj0 : 0 < j.val := by
    by_contra! hh
    have hj0 : j = 0 := Fin.ext (by change j.val = 0; omega)
    apply hn
    rw [hj0,hp,hq]
  have hB : ∀ i : Fin (n+1), i < j → p i = q i := by
    intro i hi
    by_contra! H
    exact (not_le_of_gt hi) (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩))
  let u := p+(Pi.single j (q j-p j) : Fin (n+1) → ℝ)
  have hu (i : Fin (n+1)) (hi : i.val ≤ j.val-1+1) : u i = q i := by
    have hi' : i ≤ j := by change i.val ≤ j.val; omega
    by_cases h : i = j
    · subst i
      simp [u]
    · simp [u,Pi.single_eq_of_ne h,hB _ (lt_of_le_of_ne hi' h)]
  have H := confluent_low_dependence u q t (j.val-1) hu
  rw [Nat.sub_add_cancel hj0,hQ j hj0] at H
  have H' := confluent_pivot_affine p t hp j hj0 (q j-p j)
  change plusCoefficient (confluentOrdered u t) j.val =
    plusCoefficient (confluentOrdered p t) j.val + confluentPivotScalar (n+1) j.val*(q j-p j) at H'
  rw [H,hP j hj0 (Nat.le_of_lt_succ j.isLt),zero_add] at H'
  exact hn (sub_eq_zero.mp ((mul_eq_zero.mp H'.symm).resolve_left
    (confluentPivotScalar_ne_zero j.isLt))).symm

#print axioms IE28.confluent_low_dependence
#print axioms IE28.confluent_full_solution

end
end IE28
