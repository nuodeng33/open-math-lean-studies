import KSFullRationalMove

namespace KSFull
open KSClifford KSClifford.System Filter Topology
noncomputable section

def cp : VR := ![0,1,0,0,0,0,0,0,0]
def cq : VR := ![0,0,1,0,0,0,0,0,0]
def ch : VR := ![1,0,0,0,0,0,0,0,0]

theorem centerFrame : (fibre ℝ).orthonormal cp cq ∧
   (fibre ℝ).dot ch ch = 1 ∧ (fibre ℝ).dot cp ch = 0 ∧ (fibre ℝ).dot cq ch = 0 := by
  simp [orthonormal,dotF,cp,cq,ch]

def polarizedAt (d : ℚ) (n : VQ) (x y : VR) : Prop :=
   (fibre ℝ).orthonormal x y ∧ actual.dot n n = d ∧
   (fibre ℝ).dot x (liftDir n) = 0 ∧ (fibre ℝ).dot y (liftDir n) = 0

theorem starting (d : ℚ) (x y : Fin 8 → ℝ) (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0) :
    polarizedAt d (normal ℚ d) (includeV ℝ d x) (includeV ℝ d y) := by
  refine ⟨⟨(isometryV _ _ _ _).trans hx,(isometryV _ _ _ _).trans hy,
    (isometryV _ _ _ _).trans h⟩,?_,?_,?_⟩
  · have e := normalSquare ℝ d
    rw [← liftNormal, liftDot] at e
    exact_mod_cast e
  · rw [liftNormal]
    exact perpNormal _ _ _
  · rw [liftNormal]
    exact perpNormal _ _ _

def mv (w : FourWord) (x : VR) := (fibre ℝ).move (liftWord w) x

theorem preservePolar {d : ℚ} {n : VQ} {x y : VR} (h : polarizedAt d n x y)
    {w : FourWord} (hw : (fibre ℝ).regular (liftWord w)) :
    polarizedAt d (actual.move w n) (mv w x) (mv w y) := by
  refine ⟨(fibre ℝ).moveFrames _ hw h.1, (actual.movePres w (liftRegular w hw) _ _).trans h.2.1,?_⟩
  rw [←liftMove,mv,mv,(fibre ℝ).movePres _ hw,(fibre ℝ).movePres _ hw]
  exact h.2.2

theorem centerDense (x y : VR) (hxy : (fibre ℝ).orthonormal x y)
    (U : Set (VR × VR)) (hu : U ∈ 𝓝 (cp,cq)) :
    ∃ w : FourWord, (fibre ℝ).regular (liftWord w) ∧ (mv w x,mv w y) ∈ U :=
  (fibre ℝ).denseFrames x y cp cq ch hxy centerFrame.1 centerFrame.2.1
    centerFrame.2.2.1 centerFrame.2.2.2 U hu

/-- From an arbitrary marked period to any neighborhood of the
center. Rational normal, conjugating matrix and similitude factor
are provided simultaneously. No geometric existence assumption. -/
theorem rationalTransport (d : ℚ) (x y : Fin 8 → ℝ) (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0)
    (U : Set (VR × VR)) (hu : U ∈ 𝓝 (cp,cq)) :
    ∃ w : FourWord, ∃ u v : VR, ∃ n : VQ,
      (u,v) ∈ U ∧ polarizedAt d n u v ∧
      actual.regular w ∧ IsUnit (actual.operator w) ∧
      actual.multiplier w ≠ 0 ∧
      base ℝ (actual.operator w) * periodV ℝ d x y =
        (fibre ℝ).rotation u v * base ℝ (actual.operator w) ∧
      scales (actual.operator w) (actual.multiplier w ^ 2) targetQ := by
  have p := starting d x y hx hy h
  obtain ⟨w,hw,huv⟩ := centerDense _ _ p.1 U hu
  have a := liftRegular w hw
  exact ⟨w,_,_,_,huv,preservePolar p hw,a,actual.unitOp w a,actual.mulNZ w a,
    rationalIntertwine w hw _ _,rationalQuartic w⟩

end
end KSFull
