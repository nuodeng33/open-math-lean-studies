import SevenResidueArmCore
import ArmContact

/-! The common eleven entries and the actual secant values on the
three simple marks and at the diagonal mark. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
open SevenActual
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 2000000

def dualDen (v Y : Dual) := ((((((Dual.val 2763673).mul Y).mul v).add ((Dual.val 491896022).mul (v.mul v))).sub ((Dual.val 425396426).mul v)).sub (Dual.val 136949198))
def dualOff (v Y : Dual) := ((((((Dual.val 2763673).mul (Y.mul Y)).add (((Dual.val 491896022).mul Y).mul v)).sub ((Dual.val 466196548).mul Y)).add ((Dual.val 730216683).mul v)).sub (Dual.val 670336542))
def dualY (a : K) := (Dual.val 359).sub ((Dual.val 68).mul (Dual.point a))
def dualZ (a : K) := (dualOff (Dual.point a) (dualY a)).neg.div (dualDen (Dual.point a) (dualY a))
def nmod (k : K) := 314 * rev k
def dualMark (k a : K) :=
  dualArm (Dual.val k) (Dual.val (nmod k)) (Dual.point a) (dualY a) (dualZ a)

theorem red_lineY {u y : ℝ} {a : K} (hr : FRed u a) (hp : Phi y = 0) :
    Dual.At u (lineY y) (dualY a) :=
  (Dual.At.const (FRed.root hp)).sub ((Dual.At.const (red_tangentSlope hp)).mul (Dual.At.point hr))

theorem red_lineZ {u y : ℝ} {a : K} (hr : FRed u a) (hp : Phi y = 0) (ha : a = 0 ∨ a ∈ residues) :
    Dual.At u (lineZ y) (dualZ a) := by
  have hv := Dual.At.point hr
  have hY := red_lineY hr hp
  have hden := ((((((Dual.At.num (u:=u) 2763673).mul hY).mul hv).add ((Dual.At.num (u:=u) 491896022).mul (hv.sq))).sub ((Dual.At.num (u:=u) 425396426).mul hv)).sub (Dual.At.num (u:=u) 136949198))
  have hoff := ((((((Dual.At.num (u:=u) 2763673).mul (hY.sq)).add (((Dual.At.num (u:=u) 491896022).mul hY).mul hv)).sub ((Dual.At.num (u:=u) 466196548).mul hY)).add ((Dual.At.num (u:=u) 730216683).mul hv)).sub (Dual.At.num (u:=u) 670336542))
  have hd : (dualDen (Dual.point a) (dualY a)).base ≠ 0 := by
    simp only [residues,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> decide +kernel
  exact hoff.neg.div hden hd

theorem red_second {y : ℝ} {k : K} (hp : Phi y = 0) (hr : FRed (cubeScale y) k)
    (hk : k ∈ scales) : FRed (secondScale y) (nmod k) := by
  have h : k ≠ 0 := by
    simp only [scales,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> decide
  rw [nmod,rev_eq h,← div_eq_mul_inv]
  exact (red_sollambda hp).div hr h

theorem red_mark {u y : ℝ} {a k : K} (hr : FRed u a) (hp : Phi y = 0)
    (ha : a = 0 ∨ a ∈ residues) (hc : FRed (cubeScale y) k) (hk : k ∈ scales) (i : Fin 13) :
    Dual.At u (fun v => mark y v i) (dualMark k a i) := by
  have hd : 1-4*a*(-1-(dualY a).base) ≠ 0 := by
    simp only [residues,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> decide +kernel
  exact dual_arm (Dual.At.const hc) (Dual.At.const (red_second hp hc hk))
    (Dual.At.point hr) (red_lineY hr hp) (red_lineZ hr hp ha) hd i

theorem red_mark_slope {y : ℝ} {k : K} (hp : Phi y = 0) (hc : FRed (cubeScale y) k)
    (hk : k ∈ scales) (i : Fin 13) :
    FRed (markSlope y 0 0 i) (dualMark k 0 i).tangent := by
  have h := red_mark (u:=0) (a:=0) (FRed.of_nat 0) hp (Or.inl rfl) hc hk i
  rw [markSlope,ite_eq_left rfl]
  have e := hasDerivAt_pi.mp (mark_diff y).hasDerivAt i
  rw [← e.deriv]
  exact h.tangent

def frameK (k : K) : Fin 11 → K :=
  let n := nmod k
  ![k,-k*rev 3,(-671*rev 516)*k,n,-n*rev 3,
    (-671*rev 516)*n+(-783751277*rev 183184128)*k^2,1+7*(k*n)*rev 3,83,-1,-5,3]

theorem red_frame {y : ℝ} {k : K} (hp : Phi y = 0) (hc : FRed (cubeScale y) k)
    (hk : k ∈ scales) (i : Fin 11) : FRed (SevenActual.frame y i) (frameK k i) := by
  have hn := red_second hp hc hk
  have he := red_solell hp
  have div {x z : ℝ} {a b : K} (h : FRed x a) (j : FRed z b) (hb : b ≠ 0) :
      FRed (x/z) (a*rev b) := by
    rw [rev_eq hb,← div_eq_mul_inv]
    exact h.div j hb
  have a := div (FRed.of_nat 671).neg (FRed.of_nat 516) (by decide)
  have c := div (FRed.of_nat 783751277).neg (FRed.of_nat 183184128) (by decide)
  fin_cases i
  · exact hc
  · exact div hc.neg (FRed.of_nat 3) (by decide)
  · exact a.mul hc
  · exact hn
  · exact div hn.neg (FRed.of_nat 3) (by decide)
  · exact (a.mul hn).add (c.mul (hc.pow 2))
  · exact (FRed.of_nat 1).add (div ((FRed.of_nat 7).mul (hc.mul hn)) (FRed.of_nat 3) (by decide))
  · exact he
  · exact (FRed.of_nat 1).neg
  · exact (FRed.of_nat 5).neg
  exact FRed.of_nat 3

#print axioms red_frame
#print axioms red_mark
#print axioms red_mark_slope
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
