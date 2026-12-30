import KSFullSigmaFull
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace KSSmooth
open Complex KSSeed Filter Topology
open scoped Matrix ContDiff
noncomputable section

def good (r : ℤ) (z : ℂ) := -1 < 3*(z.im+r) ∧ 3*(z.im+r)<4

theorem covers (z : ℂ) : ∃ r : ℤ, good r z := by
  refine ⟨-⌊z.im⌋,?_⟩
  have a := Int.floor_le z.im
  have b := Int.lt_floor_add_one z.im
  unfold good
  push_cast
  constructor <;> linarith

def weight (r : ℤ) (z : ℂ) : ℂ := Real.smoothTransition (3*(z.im+r)-1)

theorem weighted (r : ℤ) : ContDiff ℝ ∞ (weight r) := by
  unfold weight
  exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (Complex.imCLM.contDiff.add contDiff_const)).sub contDiff_const))

def strip (r : ℤ) (z : ℂ) :=
  -((1-weight r z)*ladder r z + weight r z*ladder (r-1) z)

theorem stripSmooth (r : ℤ) : ContDiff ℝ ∞ (strip r) := by
  have a (n : ℤ) : ContDiff ℝ ∞ (ladder n) := ((ladderAnalytic n).of_le (by simp)).restrict_scalars ℝ
  exact (((contDiff_const.sub (weighted r)).mul (a r)).add ((weighted r).mul (a (r-1)))).neg

theorem agreeNext {z : ℂ} {r : ℤ} (h : good r z) (k : good (r+1) z) :
    strip r z = strip (r+1) z := by
  unfold good at h k
  push_cast at k
  have u : weight r z = 0 := by rw [weight,Real.smoothTransition.zero_of_nonpos (by linarith)];simp
  have v : weight (r+1) z = 1 := by
    rw [weight,Real.smoothTransition.one_of_one_le (by push_cast;linarith)];simp
  simp [strip,u,v]

theorem agree {z : ℂ} {r s : ℤ} (h : good r z) (k : good s z) :
    strip r z = strip s z := by
  have e : (r:ℝ)-s<2 ∧ (s:ℝ)-r<2 := by
    unfold good at h k
    constructor <;> linarith
  have p : r-s<2 ∧ s-r<2 := by exact_mod_cast e
  rcases (by omega : r=s ∨ s=r+1 ∨ r=s+1) with t|t|t
  · rw [t]
  · subst s;exact agreeNext h k
  subst r
  exact (agreeNext k h).symm

def splice (z : ℂ) := strip (Classical.choose (covers z)) z

theorem expresses {z : ℂ} {r : ℤ} (h : good r z) : splice z = strip r z :=
  agree (Classical.choose_spec (covers z)) h

theorem smooth : ContDiff ℝ ∞ splice := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨r,h⟩ := covers z
  apply (stripSmooth r).contDiffAt.congr_of_eventuallyEq
  have o : IsOpen {x | good r x} :=
    (isOpen_lt (continuous_const (y:=(-1:ℝ))) (show Continuous (fun x : ℂ => 3*(x.im+r)) by fun_prop)).inter
      (isOpen_lt (show Continuous (fun x : ℂ => 3*(x.im+r)) by fun_prop) (continuous_const (y:=(4:ℝ))))
  filter_upwards [o.mem_nhds h] with x hx using expresses hx

end
end KSSmooth