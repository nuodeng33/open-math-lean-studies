import BezoutContent

namespace IntegerAssembly
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable [DecidableEq I]

def edge (v : I → ℤ) (i j k : I) :=
  (if k=i then v j else 0) - (if k=j then v i else 0)

omit [Fintype I] in
theorem localEdge (v : I → ℤ) (i j k : I) (hik : k ≠ i) (hjk : k ≠ j) :
    edge v i j k = 0 := by simp [edge,hik,hjk]

theorem weighsZero {v w : I → ℤ} {m : ℤ} (hw : ∀ i, w i = m*v i) (i j : I) :
    total w (edge v i j) = 0 := by
  simp only [total, edge,mul_sub,mul_ite,mul_zero,sum_sub_distrib,Fintype.sum_ite_eq']
  rw [hw i,hw j]
  ring

theorem edgeCost {v : I → ℤ} (hv : ∀ i, 0 < v i) (i j : I) :
    ∑ k, |edge v i j k| ≤ v i+v j := by
  calc
    _ ≤ ∑ k, ((if k=i then v j else 0) + (if k=j then v i else 0)) := by
      apply sum_le_sum
      intro k _
      have h := abs_sub (if k=i then v j else 0) (if k=j then v i else 0)
      apply h.trans
      simp only [abs_of_nonneg (show 0 ≤ (if k=i then v j else 0) by split;exact (hv j).le;exact le_rfl),
        abs_of_nonneg (show 0 ≤ (if k=j then v i else 0) by split;exact (hv i).le;exact le_rfl)]
      exact le_rfl
    _ = _ := by rw [sum_add_distrib];simp [add_comm]

theorem expand (v t c : I → ℤ) (k : I) :
    (∑ i, ∑ j, t i * c j * edge v i j k) =
    t k * total v c - total v t * c k := by
  simp only [edge,mul_sub,mul_ite,mul_zero,sum_sub_distrib]
  have h (i : I) :
      (∑ j, if k=i then t i * c j * v j else 0) =
        if k=i then t i * total v c else 0 := by
    split
    · simp only [total,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    · simp
  simp only [h,Fintype.sum_ite_eq]
  unfold total
  rw [sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

end
end IntegerAssembly
