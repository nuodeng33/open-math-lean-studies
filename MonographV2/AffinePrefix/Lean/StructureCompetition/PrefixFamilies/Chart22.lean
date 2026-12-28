module

public import StructureCompetition.PrefixFamilies.Kernel
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! PREFIX-CONTACT §5. An unrestricted ordinary 23-by-23 coefficient chart. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

abbrev Arm5 := Fin 5 → ℝ
abbrev Input22 := VectorAt 11 × Arm5 × ℝ × Arm5

def arm (θ : Parameters) (v : Arm5) : ℝ[X] :=
  C (v 0)*X + C (v 1)*X^2 + C (v 2)*A θ + C (v 3)*B θ + C (v 4)*S θ

def tail (θ : Parameters) (v : ℝ × Arm5) : ℝ[X] := C v.1 + arm θ v.2

def chart22 (θ : Parameters) (v : Input22) : ℝ[X] :=
  (pivot11 θ + polynomial v.1)^2 - (S θ + arm θ v.2.1)^2 + C 2 * tail θ v.2.2

def first22 (θ : Parameters) (v : Input22) : ℝ[X] :=
  pivot11 θ*polynomial v.1 - S θ*arm θ v.2.1 + tail θ v.2.2

def coeff22 (θ : Parameters) (v : Input22) := vector 22 (chart22 θ v)

variable (θ : Parameters)

theorem arm_mem (v : Arm5) : arm θ v ∈ space θ :=
  (space θ).add_mem ((space θ).add_mem ((space θ).add_mem
    ((space θ).add_mem (mul_C_mem _ (X_mem θ)) (mul_C_mem _ (square_mem θ)))
    (mul_C_mem _ (A_mem θ))) (mul_C_mem _ (B_mem θ))) (mul_C_mem _ (S_mem θ))

theorem tail_mem (v : ℝ × Arm5) : tail θ v ∈ space θ :=
  (space θ).add_mem (small_mem θ (by simp)) (arm_mem θ v.2)

theorem arm_zero (v : Arm5) : (arm θ v).coeff 0 = 0 := by
  simp only [arm,A,B,S,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  norm_num

theorem arm_trivial {v : Arm5} (eq : arm θ v = 0) : v = 0 := by
  have slots (i : ℕ) := congrArg (fun p : ℝ[X] => p.coeff i) eq
  have h1 := slots 1
  have h2 := slots 2
  have h4 := slots 4
  have h5 := slots 5
  have h6 := slots 6
  simp only [arm,A,B,S,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_zero]
    at h1 h2 h4 h5 h6
  norm_num at h1 h2 h4 h5 h6
  funext i
  fin_cases i
  · exact h1
  · exact h2
  · exact h4
  · exact h5
  exact h6

theorem tail_trivial {v : ℝ × Arm5} (eq : tail θ v = 0) : v = 0 := by
  have h : v.1 = 0 := by
    have e := congrArg (fun p : ℝ[X] => p.coeff 0) eq
    simpa [tail,arm_zero] using e
  rw [tail,h,map_zero,zero_add] at eq
  exact Prod.ext h (arm_trivial θ eq)

theorem polynomial_bound (v : VectorAt 11) : (polynomial v).natDegree ≤ 11 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow];omega)

theorem first22_cap (v : Input22) : (first22 θ v).natDegree ≤ 22 := by
  have top := natDegree_mul_le.trans (Nat.add_le_add (pivot_spec θ).2.le (polynomial_bound v.1))
  have lo := natDegree_mul_le.trans (Nat.add_le_add (space_bound _ _ (S_mem θ))
    (space_bound _ _ (arm_mem θ v.2.1)))
  exact (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans
    (max_le top (lo.trans (by decide)))) ((space_bound _ _ (tail_mem θ _)).trans (by decide)))

theorem first22_injective {v : Input22} (eq : vector 22 (first22 θ v) = 0) : v = 0 := by
  have zero : first22 θ v = 0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : i < 22+1
    · exact congrFun eq ⟨i,hi⟩
    exact coeff_eq_zero_of_natDegree_lt ((first22_cap θ v).trans_lt (by omega))
  rw [first22,add_eq_zero_iff_eq_neg] at zero
  have mem := (space θ).neg_mem (tail_mem θ v.2.2)
  rw [←zero] at mem
  obtain ⟨hm,hn⟩ := kernel_trivial (arm_mem θ v.2.1) (arm_zero θ v.2.1) mem
  rw [hm,hn,mul_zero,mul_zero,sub_zero,eq_neg_iff_add_eq_zero,zero_add] at zero
  refine Prod.ext ?_ (Prod.ext (arm_trivial θ hn) (tail_trivial θ zero))
  funext i
  exact (polynomial_coeff v.1 i).symm.trans (by rw [hm,coeff_zero];rfl)

end
end StructureCompetition.PrefixFamilies
