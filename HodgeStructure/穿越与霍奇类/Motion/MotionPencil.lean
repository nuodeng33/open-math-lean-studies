import MotionLine

noncomputable section
namespace PeriodMotion
open Matrix Finset

def multiplier (a : ℚ) (x : Idx → ℚ) : Table := -(rot * (a • (1:Table) - action x))

def quadratic (a : ℚ) (x : Idx → ℚ) : ℚ := a^2 - metric x x

theorem diffSquare (a : ℚ) (x : Idx → ℚ) :
    ((a • (1:Table) + action x) * (a • (1:Table) - action x) =
      quadratic a x • (1:Table)) ∧
    ((a • (1:Table) - action x) * (a • (1:Table) + action x) =
      quadratic a x • (1:Table)) := by
  have hc : (a • (1:Table)) * action x = action x * (a • (1:Table)) := by
    rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  have hs : (a • (1:Table)) * (a • (1:Table)) = a^2 • (1:Table) := by
    rw [smul_mul_assoc,one_mul,pow_two,SemigroupAction.mul_smul]
  constructor
  · rw [mul_sub,add_mul,add_mul,hc,hs,actionSquare,quadratic,sub_smul]
    abel
  · rw [mul_add,sub_mul,sub_mul,hc,hs,actionSquare,quadratic,sub_smul]
    abel

theorem inversePencil (a : ℚ) (x : Idx → ℚ) :
    form a x * multiplier a x = quadratic a x • (1:Table) ∧
    multiplier a x * form a x = quadratic a x • (1:Table) := by
  constructor
  · rw [form,multiplier,mul_neg,mul_assoc,←mul_assoc rot,rotateTwice,
      neg_one_mul,mul_neg,neg_neg,(diffSquare a x).1]
  · rw [form,multiplier,neg_mul,mul_assoc,←mul_assoc _ _ rot,
      (diffSquare a x).2,smul_mul_assoc,one_mul,mul_smul_comm,rotateTwice,
      smul_neg,neg_neg]

theorem twoColumns : (Γ 0 * rot) = Γ 1 ∧ (Γ 1 * rot) = -Γ 0 :=
  ⟨rightZero,rightOne⟩

theorem allTables (a : ℚ) (x : Idx → ℚ) :
    Fintype.card Point = 1024 ∧ rotᵀ = -rot ∧ rot * rot = -1 ∧
    (form a x)ᵀ = -(form a x) ∧
    form a x * multiplier a x = quadratic a x • (1:Table) ∧
    multiplier a x * form a x = quadratic a x • (1:Table) :=
  ⟨pointSize,skewRot,rotateTwice,skewForm a x,inversePencil a x⟩

end PeriodMotion
