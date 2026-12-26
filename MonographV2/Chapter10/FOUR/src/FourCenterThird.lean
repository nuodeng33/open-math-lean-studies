import FourCenterFirstTwo
open Polynomial SignBudget
namespace MF01.FourBoundary
set_option maxHeartbeats 1000000
noncomputable section
abbrev Three := Fin 3 → ℝ

def g1Coeff (c : Six) : Three := ![c 1*c 2,c 1+c 2,1]
def g2Coeff (c : Six) : Three := ![c 4*c 5,c 3*(c 5-c 4),c 4+c 5-(c 3)^2]
-- lower raw row indexed constant, x, g1
def thirdRowCenter (c : Six) (r : Three) : Three :=
  ![g2Coeff c 0+r 2*g1Coeff c 0-c 0*r 1+r 0,
    g2Coeff c 1+r 2*g1Coeff c 1+r 1,g2Coeff c 2+r 2]
def thirdRowUncenter (c : Six) (u : Three) : Three :=
  let l2 := u 2-g2Coeff c 2
  let l1 := u 1-g2Coeff c 1-l2*g1Coeff c 1
  ![u 0-g2Coeff c 0-l2*g1Coeff c 0+c 0*l1,l1,l2]

theorem thirdRowLeft (c : Six) (r : Three) : thirdRowUncenter c (thirdRowCenter c r)=r := by
  funext i; fin_cases i <;> simp [thirdRowCenter,thirdRowUncenter] <;> ring
theorem thirdRowRight (c : Six) (u : Three) : thirdRowCenter c (thirdRowUncenter c u)=u := by
  funext i; fin_cases i <;> simp [thirdRowCenter,thirdRowUncenter]

theorem continuous_thirdRowCenter : Continuous fun x : Six×Three => thirdRowCenter x.1 x.2 := by
  unfold thirdRowCenter g1Coeff g2Coeff
  apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
theorem continuous_thirdRowUncenter : Continuous fun x : Six×Three => thirdRowUncenter x.1 x.2 := by
  unfold thirdRowUncenter g1Coeff g2Coeff
  apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop

def g1Centered (c : Six) : Poly := let Y : Poly := X+C (c 0); (Y+C (c 1))*(Y+C (c 2))
def g2Centered (c : Six) : Poly := let Y : Poly := X+C (c 0)
  (Y^2+C (c 3)*Y+C (c 4))*(Y^2-C (c 3)*Y+C (c 5))

theorem third_row_identity (c : Six) (r : Three) :
    let Y : Poly := X+C (c 0)
    let u := thirdRowCenter c r
    g2Centered c+C (r 2)*g1Centered c+C (r 1)*X+C (r 0)
      =Y^4+C (u 2)*Y^2+C (u 1)*Y+C (u 0) := by
  dsimp
  apply Polynomial.funext; intro x
  simp [g2Centered,g1Centered,thirdRowCenter,g1Coeff,g2Coeff]
  ring

-- third pair stored as (A,B,s,t,k+,k−)
def thirdPair (l r : Three) : Six :=
  ![l 2+r 2,l 1+r 1,(l 2-r 2)/2,(l 1-r 1)/2,l 0,r 0]
def thirdPairL (p : Six) : Three := ![p 4,p 1/2+p 3,p 0/2+p 2]
def thirdPairR (p : Six) : Three := ![p 5,p 1/2-p 3,p 0/2-p 2]

theorem thirdPair_left (l r : Three) :
    thirdPairL (thirdPair l r)=l ∧ thirdPairR (thirdPair l r)=r := by
  constructor <;> funext i <;> fin_cases i <;> simp [thirdPair,thirdPairL,thirdPairR] <;> ring
theorem thirdPair_right (p : Six) : thirdPair (thirdPairL p) (thirdPairR p)=p := by
  funext i; fin_cases i <;> simp [thirdPair,thirdPairL,thirdPairR]

theorem continuous_thirdPair : Continuous (fun x : Three×Three => thirdPair x.1 x.2) := by
  unfold thirdPair
  apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
theorem continuous_thirdPairL : Continuous thirdPairL := by
  unfold thirdPairL; apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
theorem continuous_thirdPairR : Continuous thirdPairR := by
  unfold thirdPairR; apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop

def thirdForward (x : Six×Three×Three) : Six×Six :=
  (x.1,thirdPair (thirdRowCenter x.1 x.2.1) (thirdRowCenter x.1 x.2.2))
def thirdBackward (x : Six×Six) : Six×Three×Three :=
  (x.1,thirdRowUncenter x.1 (thirdPairL x.2),thirdRowUncenter x.1 (thirdPairR x.2))

theorem continuous_thirdForward : Continuous thirdForward := by
  have hL : Continuous (fun x : Six×Three×Three => thirdRowCenter x.1 x.2.1) :=
    continuous_thirdRowCenter.comp (continuous_fst.prodMk continuous_snd.fst)
  have hR : Continuous (fun x : Six×Three×Three => thirdRowCenter x.1 x.2.2) :=
    continuous_thirdRowCenter.comp (continuous_fst.prodMk continuous_snd.snd)
  have hh : Continuous (fun x : Six×Three×Three => thirdPair (thirdRowCenter x.1 x.2.1) (thirdRowCenter x.1 x.2.2)) :=
    continuous_thirdPair.comp (hL.prodMk hR)
  exact continuous_fst.prodMk hh

theorem continuous_thirdBackward : Continuous thirdBackward := by
  have hL : Continuous (fun x : Six×Six => thirdPairL x.2) :=
    continuous_thirdPairL.comp continuous_snd
  have hR : Continuous (fun x : Six×Six => thirdPairR x.2) :=
    continuous_thirdPairR.comp continuous_snd
  have hlpair : Continuous (fun x : Six×Six => (x.1,thirdPairL x.2)) :=
    continuous_fst.prodMk hL
  have hrpair : Continuous (fun x : Six×Six => (x.1,thirdPairR x.2)) :=
    continuous_fst.prodMk hR
  have hLL := continuous_thirdRowUncenter.comp hlpair
  have hRR := continuous_thirdRowUncenter.comp hrpair
  unfold thirdBackward
  exact continuous_fst.prodMk (hLL.prodMk hRR)

def thirdHomeo : (Six×Three×Three) ≃ₜ (Six×Six) where
  toFun := thirdForward
  invFun := thirdBackward
  left_inv x := by simp [thirdForward,thirdBackward,thirdPair_left,thirdRowLeft]
  right_inv x := by simp [thirdForward,thirdBackward,thirdRowRight,thirdPair_right]
  continuous_toFun := continuous_thirdForward
  continuous_invFun := continuous_thirdBackward

#print axioms thirdHomeo
#print axioms third_row_identity
end
end MF01.FourBoundary
