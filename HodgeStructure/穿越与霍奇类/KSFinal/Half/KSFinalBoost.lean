import KSFinalScaling

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



def D : QMat := south * north

theorem D_sq : D*D = 1 := by
  rw [D,mul_assoc,← mul_assoc north,polar_anti,neg_mul,mul_assoc south north,north_sq,
    mul_one,mul_neg,south_sq,neg_neg]

theorem D_symm : D.transpose = D := by
  rw [D,Matrix.transpose_mul,north_t,south_t,mul_neg,polar_anti,neg_neg]

theorem D_directions :
    D*plus=plus ∧ D*minus = -minus ∧ plus*D = -plus ∧ minus*D = minus := by
  have h1 : D * north = south := by rw [D,mul_assoc,north_sq,mul_one]
  have h2 : D * south = north := by
    rw [D,mul_assoc,polar_anti,mul_neg,← mul_assoc,south_sq,neg_mul,one_mul,neg_neg]
  have h3 : north * D = -south := by rw [D,← mul_assoc,polar_anti,neg_mul,mul_assoc,north_sq,mul_one]
  have h4 : south * D = -north := by rw [D,← mul_assoc,south_sq,neg_mul,one_mul]
  simp only [plus,minus,mul_add,mul_sub,add_mul,sub_mul,h1,h2,h3,h4]
  exact ⟨by abel,by abel,by abel,by abel⟩

def boost (t : ℚ) := ((t+1)/2) • (1:QMat) + ((t-1)/2) • D
def transport (t : ℚ) : O :=
  LinearMap.mulLeft ℚ (boost t) * LinearMap.mulRight ℚ (boost t⁻¹)

theorem boost_symm (t : ℚ) : (boost t).transpose = boost t := by
  rw [boost,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,
    Matrix.transpose_one,D_symm]

theorem boost_comp (t r : ℚ) : boost t * boost r = boost (t*r) := by
  rw [boost,boost,boost]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,D_sq,mul_one,one_mul]
  module

theorem boost_inv (t : ℚ) (ht : t ≠ 0) : boost t * boost t⁻¹ = 1 := by
  rw [boost_comp,mul_inv_cancel₀ ht]
  norm_num [boost]

theorem transport_val (t : ℚ) (x : QMat) :
    transport t x = boost t*x*boost t⁻¹ := (mul_assoc _ _ _).symm

theorem transport_adj (t : ℚ) (x y : QMat) :
    euclidean.B x (transport t y) = euclidean.B (transport t x) y := by
  rw [Energy.frobenius_val,Energy.frobenius_val,transport_val,transport_val,
    Matrix.transpose_mul,Matrix.transpose_mul,boost_symm,boost_symm]
  rw [← mul_assoc x.transpose _ (boost t⁻¹),Matrix.trace_mul_comm _ (boost t⁻¹)]
  simp only [mul_assoc]

theorem transport_directions (t : ℚ) :
    transport t plus = t • plus ∧ transport t minus = t⁻¹ • minus := by
  obtain ⟨a,b,c,d⟩ := D_directions
  have hl : boost t * plus = t • plus := by
    rw [boost,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,a]
    module
  have hr : boost t * minus = minus := by
    rw [boost,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,b]
    module
  rw [transport_val,transport_val,hl,hr,smul_mul_assoc,boost]
  simp only [mul_add,mul_smul_comm,mul_one,c,d]
  constructor <;> module

end Actual

end
end KSFinal
