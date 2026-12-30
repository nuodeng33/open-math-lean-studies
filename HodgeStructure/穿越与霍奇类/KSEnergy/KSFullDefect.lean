import KSFullEnergy

namespace KSEnergy
open KSClifford Finset
open scoped Matrix
noncomputable section

variable {N L : Type*} [Fintype N] [Fintype L]

def faithful (G : Mat ℝ N) := ∀ F : Mat ℝ N, F ≠ 0 → 0 < energy G F

def primitive (J B F : Mat ℝ N) := turn J F = F ∧ (B * F).trace = 0

def defect (G J B F : Mat ℝ N) := (B * F).trace ^ 2 + energy G (F-turn J F)

def uSquare (F : L → Mat ℝ N) : Tensor ℝ N :=
   fun i j k l => ∑ s, sq4 (F s) i j k l

def intensity (G : Mat ℝ N) (F : L → Mat ℝ N) := ∑ s, energy G (F s)

def hyper (J B : Mat ℝ N) (F : L → Mat ℝ N) := ∀ s, primitive J B (F s)

variable {G J B : Mat ℝ N}

theorem energyZero (G : Mat ℝ N) : energy G 0 = 0 := by simp [energy,scalar]

theorem noLoss (g : faithful G) (F : Mat ℝ N) :
    0 ≤ energy G F := by
  by_cases e : F = 0
  · rw [e,energyZero]
  exact (g F e).le

theorem vanishes (g : faithful G) (F : Mat ℝ N) : energy G F = 0 ↔ F=0 := by
  constructor
  · intro h
    by_contra e
    exact (g F e).ne' h
  rintro rfl
  exact energyZero _

theorem defectNonnegative (g : faithful G) (J B F : Mat ℝ N) :
    0 ≤ defect G J B F := add_nonneg (sq_nonneg _) (noLoss g _)

theorem defectZero (g : faithful G) (J B F : Mat ℝ N) :
    defect G J B F = 0 ↔ primitive J B F := by
  rw [defect,add_eq_zero_iff_of_nonneg (sq_nonneg _) (noLoss g _),
    vanishes g,sub_eq_zero,sq_eq_zero_iff,primitive,eq_comm (a:=F),and_comm]

theorem aggregate (B : Mat ℝ N) (F : L → Mat ℝ N) :
    charge (uSquare F) B = ∑ s, charge (sq4 (F s)) B := by
  have h : con (uSquare F) B = ∑ s, con (sq4 (F s)) B := by
    ext i j
    simp only [uSquare,con,Matrix.of_apply,Matrix.sum_apply,sum_mul]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  simp only [charge,h,mul_sum,Matrix.trace_sum,sum_neg_distrib]

theorem linearCharge (B : Mat ℝ N) (q : Tensor ℝ N) (s : ℝ) :
    charge (fun i j k l => s*q i j k l) B = s * charge q B := by
  have e : con (fun i j k l => s*q i j k l) B = s • con q B := by
    ext i j
    simp only [con,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
  rw [charge,charge,e,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,mul_neg]

theorem jointCharge (B : Mat ℝ N) (q r : Tensor ℝ N) (s t : ℝ) :
    charge (fun i j k l => s*q i j k l+t*r i j k l) B = s * charge q B + t * charge r B := by
  rw [←linearCharge,←linearCharge]
  have e : con (fun i j k l => s*q i j k l+t*r i j k l) B =
      con (fun i j k l => s*q i j k l) B + con (fun i j k l => t*r i j k l) B := by
    ext i j
    simp only [con,Matrix.of_apply,add_mul,Matrix.add_apply,sum_add_distrib]
  rw [charge,charge,charge,e,mul_add,Matrix.trace_add,neg_add]

variable [DecidableEq N]

theorem identity (a : Adapted G J B) (F : L → Mat ℝ N) (hf : ∀ s, (F s)ᵀ = -F s) :
   charge (uSquare F) B + 2 * intensity G F = ∑ s, defect G J B (F s) := by
  rw [aggregate,intensity,mul_sum,←sum_add_distrib]
  exact sum_congr rfl (fun s _ => a.decomposition _ (hf s))

theorem lowerBound (a : Adapted G J B) (g : faithful G)
    (F : L → Mat ℝ N) (hf : ∀ s, (F s)ᵀ = -F s) :
    0 ≤ charge (uSquare F) B + 2 * intensity G F := by
  rw [identity a F hf]
  exact sum_nonneg (fun _ _ => defectNonnegative g _ _ _)

theorem sharp (a : Adapted G J B) (g : faithful G)
    (F : L → Mat ℝ N) (hf : ∀ s, (F s)ᵀ = -F s) :
    charge (uSquare F) B + 2 * intensity G F = 0 ↔ hyper J B F := by
  rw [identity a F hf,sum_eq_zero_iff_of_nonneg (fun _ _ => defectNonnegative g _ _ _)]
  simp [defectZero g,hyper]

end
end KSEnergy
