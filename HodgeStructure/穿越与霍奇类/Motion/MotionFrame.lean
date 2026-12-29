import MotionTable

noncomputable section
namespace PeriodMotion
open Matrix Finset
abbrev Idx := Fin 21
abbrev Table := Matrix Point Point ℚ

def Γ (i : Idx) : Table := signed (phase i) (displace i)
def eps (i : Idx) : ℚ := if i.val < 2 then -1 else 1
def rot : Table := -(Γ 0*Γ 1)

theorem squareTable (i : Idx) : Γ i * Γ i = eps i • (1:Table) := by
  rw [Γ,signedSquare,tableSquare]
  by_cases h : i.val < 2 <;> simp [negPart,eps,h,shade]

theorem transposeTable (i : Idx) : (Γ i)ᵀ = eps i • Γ i := by
  rw [Γ,signedTranspose,tableSquare]
  by_cases h : i.val < 2 <;> simp [negPart,eps,h,shade]

theorem anticomm {i j : Idx} (h : i ≠ j) : Γ i * Γ j = -(Γ j*Γ i) :=
  signedAnti _ _ _ _ (tableOff i j h)

theorem square0 : Γ 0 * Γ 0 = -1 := by
  rw [squareTable,show eps 0 = -1 from rfl,neg_one_smul]

theorem square1 : Γ 1 * Γ 1 = -1 := by
  rw [squareTable,show eps 1 = -1 from rfl,neg_one_smul]

theorem rotate0 : rot * Γ 0 = -Γ 1 := by
  unfold rot
  rw [neg_mul,mul_assoc,anticomm (i:=1) (j:=0) (by decide),mul_neg,neg_neg,
    ←mul_assoc,square0,neg_one_mul]

theorem rotate1 : rot * Γ 1 = Γ 0 := by
  unfold rot
  rw [neg_mul,mul_assoc,square1,mul_neg_one,neg_neg]

theorem rotateTwice : rot * rot = -1 := by
  change rot * -(Γ 0*Γ 1) = -1
  rw [mul_neg,←mul_assoc,rotate0,neg_mul,neg_neg,square1]

theorem skewRot : rotᵀ = -rot := by
  rw [rot,transpose_neg,transpose_mul,transposeTable,transposeTable,
    show eps 0 = -1 from rfl,show eps 1 = -1 from rfl,neg_one_smul,neg_one_smul,
    neg_mul_neg,anticomm (i:=1) (j:=0) (by decide)]

end PeriodMotion
