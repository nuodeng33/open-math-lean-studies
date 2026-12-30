import KSFinalDefectValue
import Mathlib.Basic.Complex.Basic

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual KSFinal.Forms KSClifford
variable {d : ℚ} {x y : Fin 8 → ℝ}

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


def cx (x : Fin 8 → ℝ) : Fin 8 → ℂ := fun i => x i

def Jc (d : ℚ) (x y : Fin 8 → ℝ) := periodV ℂ d (cx x) (cx y)

def complexMat : M ℝ →+* M ℂ := Complex.ofRealHom.mapMatrix

theorem cx_dot (d : ℚ) (x y : Fin 8 → ℝ) :
    vDot ℂ d (cx x) (cx y) = (vDot ℝ d x y:ℂ) := by
  simp [cx,vDot]

theorem cx_basis (a : QMat) : complexMat (base ℝ a) = base ℂ a := by
  ext i j
  change ((Rat.castHom ℝ (a i j):ℝ):ℂ) = Rat.castHom ℂ (a i j)
  change ((a i j:ℝ):ℂ)=(a i j:ℂ)
  simp

theorem cx_scale (a : ℝ) (M : KSFull.M ℝ) :
    complexMat (a • M) = (a:ℂ) • complexMat M := by
  ext i j
  change ((a * M i j:ℝ):ℂ) = (a:ℂ) * (M i j:ℂ)
  rw [Complex.ofReal_mul]

theorem cx_period (d : ℚ) (x y : Fin 8 → ℝ) :
    complexMat (periodV ℝ d x y) = Jc d x y := by
  simp only [Jc,periodV,KSClifford.System.rotation,expandV,map_mul,map_sum,cx_scale,cx_basis,cx]

theorem complex_weights (hx : vDot ℝ d x x = 1) (hy : vDot ℝ d y y = 1)
    (he : vDot ℝ d x y = 0) :
    Jc d x y * Jc d x y = -1 ∧
    Pure₄ (Jc d x y) (fibre ℂ).omega ∧ Pure₄ (Jc d x y) (zL ℂ) := by
  obtain ⟨h₁,_,_,h₂,h₃⟩ := allFrames ℂ d (cx x) (cx y)
    (by rw [cx_dot,hx,Complex.ofReal_one]) (by rw [cx_dot,hy,Complex.ofReal_one])
    (by rw [cx_dot,he,Complex.ofReal_zero])
  exact ⟨h₁,h₂,h₃⟩

end Quartic
end
end KSFinal
