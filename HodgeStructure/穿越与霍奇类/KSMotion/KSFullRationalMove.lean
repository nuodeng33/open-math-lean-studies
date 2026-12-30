import KSFullConformal
import KSFullDense
import KSFullPeriodV

namespace KSFull
open KSClifford KSClifford.System Finset
noncomputable section

abbrev VQ := Axis → ℚ
abbrev VR := Axis → ℝ
abbrev FourWord := Fin 4 → VQ

theorem liftDot (x y : VQ) :
    (fibre ℝ).dot (liftDir x) (liftDir y) = (actual.dot x y:ℝ) := by
  simp [dot,liftDir,fibreNu,Rat.cast_sum]

theorem liftFlip (x y : VQ) :
    (fibre ℝ).flipV (liftDir x) (liftDir y) = liftDir (actual.flipV x y) := by
  rw [flipV,flipV,liftDot,liftDot]
  funext i
  simp [liftDir]

theorem liftMove (w : FourWord) (x : VQ) :
    (fibre ℝ).move (liftWord w) (liftDir x) = liftDir (actual.move w x) := by
  simp only [move,twiceV,liftWord,liftFlip]

theorem liftNormal (d : ℚ) : liftDir (normal ℚ d) = normal ℝ d := by
  funext i
  fin_cases i <;> simp [liftDir,normal]

theorem liftRegular (w : FourWord) (h : (fibre ℝ).regular (liftWord w)) : actual.regular w := by
  intro i
  have q := h i
  rw [liftWord,liftDot] at q
  exact fun e => q (by rw [e,Rat.cast_zero])

theorem liftMatrix (x : VQ) :
    (fibre ℝ).vec (liftDir x) = base ℝ (actual.vec x) := by
  have h (i : Axis) : (fibre ℝ).E i = base ℝ (actual.E i) := rfl
  simp [vec,map_sum,change_smul,h,liftDir]

theorem liftOperator (w : FourWord) :
    (fibre ℝ).operator (liftWord w) = base ℝ (actual.operator w) := by
  simp only [operator,liftWord,liftMatrix,map_mul]

theorem liftMultiplier (w : FourWord) :
    (fibre ℝ).multiplier (liftWord w) = (actual.multiplier w:ℝ) := by
  simp only [multiplier,liftWord,liftDot,Rat.cast_mul]

def targetQ (a b c d : C) : ℚ := (lift4 transformed a b c d:ℚ)

theorem targetEq :
    targetQ = fun a b c d =>
      (-5632:ℚ)*actual.omega a b c d + (-1536:ℚ)*sq4 actual.χ a b c d := by
  funext a b c d
  have h := congrFun (congrFun (congrFun (congrFun (overField ℚ) a) b) c) d
  rw [fibreOmega, actualOmega] at h
  have k : (fibre ℚ).χ = actual.χ := by
    ext i j
    rw [fibreChi]
    rfl
  rw [k] at h
  simpa [zL,targetQ] using h

theorem rationalQuartic (w : FourWord) :
    scales (actual.operator w) (actual.multiplier w ^ 2) targetQ := by
  rw [targetEq]
  exact actual.scaleCombination _ _ _

theorem rationalIntertwine (w : FourWord) (h : (fibre ℝ).regular (liftWord w)) (x y : VR) :
    base ℝ (actual.operator w) * (fibre ℝ).rotation x y =
      (fibre ℝ).rotation ((fibre ℝ).move (liftWord w) x)
        ((fibre ℝ).move (liftWord w) y) * base ℝ (actual.operator w) := by
  rw [←liftOperator]
  exact (fibre ℝ).intertwine _ h _ _

end
end KSFull
