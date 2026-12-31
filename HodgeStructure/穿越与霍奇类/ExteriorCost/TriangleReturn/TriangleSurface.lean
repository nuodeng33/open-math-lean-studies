import TriangleEquality

namespace TriangleReturn
open Finset CubicReturn

variable {I : Type*} [Fintype I] [DecidableEq I]

def sample (a : I → ℝ) : Cube (Option I) := column (-a) 0

def once (t : Cube I) (i : I) := ∑ j, t i j j

theorem onceZero (a : I → ℝ) (h : ∑ i, a i = 1) : once (sample a)=0 := by
  funext i
  cases i <;> simp [once,sample,Fintype.sum_option,column,diag,h]

theorem sampleCost (a : I → ℝ) : energy (sample a) = 1+3*vMass a := by
  rw [sample,normColumn]
  simp [vMass,energy,mass]

theorem sampleRead (a : I → ℝ) : graph (sample a) none = 1+vMass a-2*cubic a := by
  rw [sample,graphHead]
  simp only [vMass,cubic,rowMass,Pi.neg_apply,Pi.zero_apply,mass,
    zero_pow (by decide : 2≠0),sum_const_zero,mul_zero,add_zero]
  simp only [even_two.neg_pow,show ∀ x : ℝ, (-x)^3= -(x^3) from fun x => by ring,sum_neg_distrib]
  ring

theorem sampleTail (a : I → ℝ) (i : I) : graph (sample a) (some i) = 0 := by
  rw [sample,graphRow]
  simp [graph,gram]

theorem sampleFormula (a : I → ℝ) (h : ∑ i, a i = 1) :
    graph (sample a) none = ∑ i, a i*(1-a i)*(1+2*a i) := by
  rw [sampleRead]
  have he (x : ℝ) : x*(1-x)*(1+2*x) = x+x^2-2*x^3 := by ring
  simp only [he,sum_sub_distrib,sum_add_distrib,←mul_sum,h,vMass,cubic]

theorem samplePositive (a : I → ℝ) (h : ∑ i, a i = 1)
    (ha : ∀ i, 0 ≤ a i) (hi : ∃ i, 0 < a i ∧ a i < 1) :
    0 < graph (sample a) none := by
  rw [sampleFormula _ h]
  apply sum_pos'
  · intro i _
    have hx : a i ≤ 1 := (single_le_sum (s:=univ) (f:=a) (fun j _ => ha j)
      (mem_univ i)).trans_eq h
    exact mul_nonneg (mul_nonneg (ha _) (sub_nonneg.mpr hx)) (by linarith [ha i])
  · obtain ⟨i,hi,hj⟩ := hi
    exact ⟨i,mem_univ _,mul_pos (mul_pos hi (sub_pos.mpr hj)) (by linarith)⟩

def binary (t : ℝ) : Option Unit → ℝ := adjoin (1-t) fun _ => t

theorem binaryJump {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    once (sample (binary t))=0 ∧
    graph (sample (binary t)) none = 4*t*(1-t) ∧ 0 < graph (sample (binary t)) none ∧
    energy (sample (binary t)) = 4-6*t+6*t^2 ∧ energy (sample (binary t)) < 4 := by
  have h0 : ∑ i, binary t i = 1 := by simp [Fintype.sum_option,binary,adjoin]
  have h1 : graph (sample (binary t)) none = 4*t*(1-t) := by
    rw [sampleRead,binary,normAdjoin,cubicAdjoin]
    simp [vMass,cubic]
    ring
  have h2 : energy (sample (binary t)) = 4-6*t+6*t^2 := by
    rw [sampleCost,binary,normAdjoin]
    simp [vMass]
    ring
  exact ⟨onceZero _ h0,h1,by rw [h1];exact mul_pos (by positivity) (sub_pos.mpr hu),
    h2,by nlinarith⟩

theorem binaryEdge :
    graph (sample (binary 0))=0 ∧ energy (sample (binary 0))=4 := by
  have he : sample (binary 0) = triangle Unit := by
    rw [sample,triangle]
    congr 1
    funext i
    cases i <;> simp [binary,adjoin]
  rw [he]
  exact ⟨triangleZero _,triangleNorm _⟩

end TriangleReturn
