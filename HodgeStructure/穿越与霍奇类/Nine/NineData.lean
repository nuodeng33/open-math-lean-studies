import NineCuts

namespace NineTable

def flowL : V → Edge → ℤ :=
  ![![287,1,78,257,48,1,1,1,1,1,1,1],
    ![31,1,80,31,80,1,1,1,52,48,5,1],
    ![16,1,1,1,1,1,1,1,1,1,1,1],
    ![30,1,68,1,39,1,68,39,80,1,16,1],
    ![30,1,68,1,39,1,39,68,31,50,16,1],
    ![1,16,1,1,1,1,1,1,1,1,1,1],
    ![1,1,1,1,1,1,1,1,1,1,1,1],
    ![29,1,58,1,30,1,354,16,31,1,399,1]]

def flowR : V → Edge → ℤ :=
  ![![31,1,31,80,1,80,52,48,1,1,5,1],
    ![287,1,257,78,1,48,1,1,1,1,1,1],
    ![16,1,1,1,1,1,1,1,1,1,1,1],
    ![30,1,68,1,39,1,132,54,1,1,1,1],
    ![30,1,68,1,39,1,69,117,1,1,31,1],
    ![1,16,1,1,1,1,1,1,1,1,1,1],
    ![1,1,1,1,1,1,1,1,1,1,1,1],
    ![29,1,58,1,30,1,117,1,283,1,399,1]]

def charges : V → V → ℤ :=
  ![![-24,0,-10,6,6,-10,-4,36],
    ![0,24,-6,10,10,-6,-36,4],
    ![6,10,0,5,5,0,-2,4],
    ![-10,-6,-5,0,0,-5,-4,2],
    ![-10,-6,-5,0,0,-5,-4,2],
    ![6,10,0,5,5,0,-2,4],
    ![36,4,2,4,4,2,0,4],
    ![-4,-36,-4,-2,-2,-4,-4,0]]

theorem posL : ∀ j e, 0 < flowL j e := by decide
theorem posR : ∀ j e, 0 < flowR j e := by decide

set_option maxHeartbeats 1600000 in
theorem balance : ∀ i j, net flowL flowR i j = 8*charges i j := by decide

theorem allCuts (x : V → V → ℤ) (cl : Closed x) (different : ∃ i j, x i j ≠ x 0 0) :
    total charges x < 0 := by
  have h := strictCut flowL flowR x posL posR cl different
  unfold total at *
  simp_rw [balance,mul_assoc,← Finset.mul_sum] at h
  omega

end NineTable
