import Ch4.Singular

/-! Chapter 4 §4.5. The smaller singular value is the exact distance
to the rank-at-most-one locus in Euclidean matrix coordinates. -/
namespace MultiplicationBudget.RegularB
open Set Metric PairB
noncomputable section

def frobenius (v w : Triple) := Real.sqrt (‖eucl v‖^2 + ‖eucl w‖^2)

theorem frobenius_bound (v w : Triple) {q : ℝ × ℝ} (hq : q ∈ circle) :
    ‖eucl (combination v w q)‖ ≤ frobenius v w := by
  change q.1^2+q.2^2=1 at hq
  rw [combination,map_add,map_smul,map_smul]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,frobenius]
  apply Real.le_sqrt_of_sq_le
  have h : |q.1|^2+|q.2|^2=1 := by rwa [sq_abs,sq_abs]
  have hh := sq_nonneg (|q.1| * ‖eucl w‖ - |q.2| * ‖eucl v‖)
  linear_combination (‖eucl v‖^2 + ‖eucl w‖^2)*h + hh

theorem sigma_sub_le (v w v' w' : Triple) :
    sigma v w - sigma v' w' ≤ frobenius (v-v') (w-w') := by
  obtain ⟨q,hq,he,_⟩ := sigma_attained v' w'
  obtain ⟨_,_,_,hm⟩ := sigma_attained v w
  rw [←he]
  refine (sub_le_sub (hm _ hq) le_rfl).trans ?_
  refine (norm_sub_norm_le ..).trans ?_
  rw [←map_sub,combination,combination,←sub_add_sub_comm,←smul_sub,←smul_sub]
  exact frobenius_bound _ _ hq

theorem sigma_lipschitz (v w v' w' : Triple) :
    |sigma v w - sigma v' w'| ≤ frobenius (v-v') (w-w') := by
  rw [abs_sub_le_iff]
  refine ⟨sigma_sub_le ..,?_⟩
  have h := sigma_sub_le v' w' v w
  rwa [←neg_sub v v',←neg_sub w w',frobenius,map_neg,map_neg,norm_neg,norm_neg] at h

theorem zero_column_allowed {v w : Triple} (hp : parallel v w) : sigma v w = 0 := by
  obtain ⟨q,hq,he⟩ := unit_kernel hp
  obtain ⟨_,_,_,hm⟩ := sigma_attained v w
  refine le_antisymm ?_ (sigma_nonneg ..)
  simpa [he] using hm _ hq

theorem nearest_rank_one (v w : Triple) :
    ∃ v' w', parallel v' w' ∧ frobenius (v-v') (w-w') = sigma v w ∧
      ∀ a b, parallel a b → sigma v w ≤ frobenius (v-a) (w-b) := by
  obtain ⟨⟨a,b⟩,hq,he,_⟩ := sigma_attained v w
  change a^2+b^2=1 at hq
  let u := combination v w (a,b)
  refine ⟨v-a • u,w-b • u,?_,?_,?_⟩
  · intro i j
    simp only [u,combination,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination (v j*w i-v i*w j)*hq
  · rw [sub_sub_cancel,sub_sub_cancel,frobenius,map_smul,map_smul,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,←add_mul,hq,
      one_mul,Real.sqrt_sq (norm_nonneg _)]
    exact he
  intro c d hp
  simpa [zero_column_allowed hp] using sigma_sub_le v w c d

theorem sigma_zero_iff (v w : Triple) : sigma v w = 0 ↔ parallel v w := by
  refine ⟨fun h => ?_,zero_column_allowed⟩
  obtain ⟨a,b,hp,he,_⟩ := nearest_rank_one v w
  have hs : ‖eucl (v-a)‖^2+‖eucl (w-b)‖^2=0 :=
    (Real.sqrt_eq_zero (by positivity)).mp (he.trans h)
  have hv : ‖eucl (v-a)‖=0 := by nlinarith [sq_nonneg ‖eucl (w-b)‖]
  have hw : ‖eucl (w-b)‖=0 := by nlinarith [sq_nonneg ‖eucl (v-a)‖]
  have hh : v=a := sub_eq_zero.mp (eucl.map_eq_zero_iff.mp (norm_eq_zero.mp hv))
  have hk : w=b := sub_eq_zero.mp (eucl.map_eq_zero_iff.mp (norm_eq_zero.mp hw))
  rwa [hh,hk]

#print axioms frobenius
#print axioms frobenius_bound
#print axioms sigma_sub_le
#print axioms sigma_lipschitz
#print axioms zero_column_allowed
#print axioms nearest_rank_one
#print axioms sigma_zero_iff
end
end MultiplicationBudget.RegularB
