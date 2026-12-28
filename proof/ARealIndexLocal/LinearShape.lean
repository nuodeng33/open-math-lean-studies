module

public import ARealIndexLocal.LinearMatrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open Set Filter Topology
noncomputable section

-- Reconstructed source from the mathematical interfaces; fresh strict check required.
def firstLen (a c : ℝ) := Real.sqrt (a^2+c^2)
def along (a b c d : ℝ) := (a*b+c*d)/firstLen a c
def across (a b c d : ℝ) := det2 a b c d/firstLen a c
def orient (a b c d : ℝ) : ℝ := if 0<det2 a b c d then 1 else -1

theorem firstLen_sq (a c : ℝ) : firstLen a c^2=a^2+c^2 :=
  Real.sq_sqrt (by positivity)

theorem firstLen_pos (a b c d : ℝ) (h : det2 a b c d≠0) : 0<firstLen a c := by
  have h0 : 0<a^2+c^2 := by
    by_cases ha : a=0
    · have hc : c≠0 := by intro hc; exact h (by simp [det2,ha,hc])
      rw [ha]; simpa using sq_pos_of_ne_zero hc
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg c)
  exact Real.sqrt_pos.2 h0

def deform (a b c d s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let x := ((1-s)*firstLen a c+s)*p.1+(1-s)*along a b c d*p.2
  let y := ((1-s)*across a b c d+s*orient a b c d)*p.2
  (a/firstLen a c*x-c/firstLen a c*y,c/firstLen a c*x+a/firstLen a c*y)

theorem deform_cont (a b c d : ℝ) : Continuous (fun p : ℝ × (ℝ × ℝ) => deform a b c d p.1 p.2) := by
  unfold deform
  fun_prop

theorem deform_zero (a b c d : ℝ) (h : det2 a b c d≠0) (p : ℝ × ℝ) :
    deform a b c d 0 p=lin2 a b c d p := by
  have hl := firstLen_pos a b c d h
  have hs := firstLen_sq a c
  unfold deform along across det2
  rw [lin2_apply]
  dsimp only
  apply Prod.ext <;> dsimp only
  all_goals field_simp [hl.ne']
  all_goals nlinarith [congrArg (fun x : ℝ => b*p.2*x) hs,congrArg (fun x : ℝ => d*p.2*x) hs]

theorem deform_one (a b c d : ℝ) (p : ℝ × ℝ) :
    deform a b c d 1 p=
    (a/firstLen a c*p.1-c/firstLen a c*orient a b c d*p.2,
      c/firstLen a c*p.1+a/firstLen a c*orient a b c d*p.2) := by
  unfold deform
  simp
  constructor <;> ring

theorem orient_sq (a b c d : ℝ) : orient a b c d^2=1 := by unfold orient; split <;> norm_num

theorem mixed_across_ne (a b c d s : ℝ) (h : det2 a b c d≠0) (hs : s∈Icc (0:ℝ) 1) :
    (1-s)*across a b c d+s*orient a b c d≠0 := by
  have hl := firstLen_pos a b c d h
  unfold orient across
  by_cases hd : 0<det2 a b c d
  · rw [ite_eq_left hd]
    have hac := div_pos hd hl
    by_cases h1 : s=1
    · simp [h1]
    · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne hs.2 h1)) hac) (mul_nonneg hs.1 (by norm_num))).ne'
  · rw [ite_eq_right hd]
    have hac := div_neg_of_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hd) h) hl
    by_cases h1 : s=1
    · simp [h1]
    · exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne hs.2 h1)) hac)
        (mul_nonpos_of_nonneg_of_nonpos hs.1 (by norm_num))).ne

theorem deform_nonzero (a b c d : ℝ) (h : det2 a b c d≠0) (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (p : ℝ × ℝ) (hp : p≠0) : deform a b c d s p≠0 := by
  have hl := firstLen_pos a b c d h
  let x := ((1-s)*firstLen a c+s)*p.1+(1-s)*along a b c d*p.2
  let y := ((1-s)*across a b c d+s*orient a b c d)*p.2
  have hxpos : 0<(1-s)*firstLen a c+s := by
    by_cases h1 : s=1
    · simp [h1]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne hs.2 h1)) hl) hs.1
  have hyn := mixed_across_ne a b c d s h hs
  intro hz
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  change a/firstLen a c*x-c/firstLen a c*y=0 at h₁
  change c/firstLen a c*x+a/firstLen a c*y=0 at h₂
  have hL : (a/firstLen a c)^2+(c/firstLen a c)^2=1 := by
    field_simp [hl.ne']
    exact (firstLen_sq a c).symm
  have hxe : x=0 := by nlinarith [congrArg (fun z : ℝ => a/firstLen a c*z) h₁,congrArg (fun z : ℝ => c/firstLen a c*z) h₂,congrArg (fun z : ℝ => z*x) hL]
  have hye : y=0 := by nlinarith [congrArg (fun z : ℝ => c/firstLen a c*z) h₁,congrArg (fun z : ℝ => a/firstLen a c*z) h₂,congrArg (fun z : ℝ => z*y) hL]
  have hp2 := (mul_eq_zero.mp (show ((1-s)*across a b c d+s*orient a b c d)*p.2=0 from hye)).resolve_left hyn
  have hx' : ((1-s)*firstLen a c+s)*p.1=0 := by simpa [x,hp2] using hxe
  exact hp (Prod.ext ((mul_eq_zero.mp hx').resolve_left hxpos.ne') hp2)

end
end MultiplicationBudget.ARealIndexLocal
