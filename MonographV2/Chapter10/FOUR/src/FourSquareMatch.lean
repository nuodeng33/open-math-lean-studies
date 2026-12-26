import FourBoundarySecond
open Polynomial Filter SignBudget Set
open scoped Topology
namespace MF01.FourBoundary
noncomputable section

theorem inputJ_coeff (j : Fin 7 → ℝ) (i : ℕ) :
    (inputJ j).coeff i = if h : i < 7 then j ⟨i,h⟩ else 0 := by
  classical
  unfold inputJ
  rw [finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow]
  by_cases h : i < 7
  · rw [dite_eq_left h,Finset.sum_eq_single (⟨i,h⟩ : Fin 7)]
    · simp
    · intro b _ hb
      have hn : i ≠ b.val := by
        intro he
        exact hb (Fin.ext he.symm)
      simp [hn]
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro b _
    have hn : i ≠ b.val := by have := b.isLt; omega
    simp [hn]

theorem inputK_coeff (k : Fin 6 → ℝ) (i : ℕ) :
    (inputK k).coeff i = if h : i < 6 then k ⟨i,h⟩ else 0 := by
  classical
  unfold inputK
  rw [finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow]
  by_cases h : i < 6
  · rw [dite_eq_left h,Finset.sum_eq_single (⟨i,h⟩ : Fin 6)]
    · simp
    · intro b _ hb
      have hn : i ≠ b.val := by
        intro he
        exact hb (Fin.ext he.symm)
      simp [hn]
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro b _
    have hn : i ≠ b.val := by have := b.isLt; omega
    simp [hn]

theorem inputJ_square_coeffs (j : Fin 7 → ℝ) :
    ((inputJ j)^2).coeff 12 = j 6^2 ∧
    ((inputJ j)^2).coeff 11 = 2*j 6*j 5 ∧
    ((inputJ j)^2).coeff 10 = 2*j 6*j 4+j 5^2 ∧
    ((inputJ j)^2).coeff 9 = 2*j 6*j 3+2*j 5*j 4 ∧
    ((inputJ j)^2).coeff 8 = 2*j 6*j 2+2*j 5*j 3+j 4^2 ∧
    ((inputJ j)^2).coeff 7 = 2*j 6*j 1+2*j 5*j 2+2*j 4*j 3 ∧
    ((inputJ j)^2).coeff 6 = 2*j 6*j 0+2*j 5*j 1+2*j 4*j 2+j 3^2 := by
  norm_num [pow_two,coeff_mul,Finset.Nat.antidiagonal_succ,inputJ_coeff]
  repeat' first | constructor | ring

theorem square_match_positive (p : Poly) (hp : p.natDegree ≤ 12) (hP : 0 < p.coeff 12) :
    ∃ j : Fin 7 → ℝ, ∃ k : Fin 6 → ℝ, p = (inputJ j)^2+inputK k := by
  let c6 := Real.sqrt (p.coeff 12)
  have hc6 : 0 < c6 := Real.sqrt_pos.2 hP
  have hc6sq : c6^2 = p.coeff 12 := Real.sq_sqrt hP.le
  let c5 := p.coeff 11/(2*c6)
  let c4 := (p.coeff 10-c5^2)/(2*c6)
  let c3 := (p.coeff 9-2*c5*c4)/(2*c6)
  let c2 := (p.coeff 8-2*c5*c3-c4^2)/(2*c6)
  let c1 := (p.coeff 7-2*c5*c2-2*c4*c3)/(2*c6)
  let c0 := (p.coeff 6-2*c5*c1-2*c4*c2-c3^2)/(2*c6)
  let j : Fin 7 → ℝ := ![c0,c1,c2,c3,c4,c5,c6]
  let k : Fin 6 → ℝ := fun i => p.coeff i-((inputJ j)^2).coeff i
  -- k is defined coefficientwise below in an explicit type-correct form
  refine ⟨j,k,?_⟩
  ext i
  by_cases hi : i<6
  · rw [coeff_add,inputK_coeff,dite_eq_left hi]
    dsimp [k]
    ring
  have hc : ((inputJ j)^2).natDegree ≤ 12 := by
    rw [natDegree_pow]
    have := inputJ_degree j
    omega
  by_cases hi' : i ≤ 12
  · rw [coeff_add,inputK_coeff,dite_eq_right hi,add_zero]
    have hi6 : 6 ≤ i := by omega
    interval_cases i
    all_goals
      obtain ⟨h12,h11,h10,h9,h8,h7,h6⟩ := inputJ_square_coeffs j
      simp [j] at h12 h11 h10 h9 h8 h7 h6
    · rw [h6]; dsimp [c0]; field_simp [hc6.ne']; ring
    · rw [h7]; dsimp [c1]; field_simp [hc6.ne']; ring
    · rw [h8]; dsimp [c2]; field_simp [hc6.ne']; ring
    · rw [h9]; dsimp [c3]; field_simp [hc6.ne']; ring
    · rw [h10]; dsimp [c4]; field_simp [hc6.ne']; ring
    · rw [h11]; dsimp [c5]; field_simp [hc6.ne']
    · rw [h12,hc6sq]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),coeff_add,
      coeff_eq_zero_of_natDegree_lt (by omega : ((inputJ j)^2).natDegree < i),
      inputK_coeff,dite_eq_right hi,add_zero]

#print axioms square_match_positive
end
end MF01.FourBoundary
