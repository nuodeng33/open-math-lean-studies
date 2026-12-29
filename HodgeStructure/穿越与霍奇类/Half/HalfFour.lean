import HalfUpper

noncomputable section
open Finset StructureCompetition
namespace HalfTest

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def A (i j k l : ι) (z : V ι) := 2*z i+z j-z k-2*z l
def B (i j k l : ι) (z : V ι) := z i-2*z j+2*z k-z l

omit [Fintype ι] in
theorem four (i j k l : ι) (s : Finset ι) :
    ‖A i j k l (bits s)‖ ≤ 1 ∨ ‖B i j k l (bits s)‖ ≤ 1 := by
  unfold A B
  rcases zeroOrOne s i with hi|hi <;> rcases zeroOrOne s j with hj|hj <;>
    rcases zeroOrOne s k with hk|hk <;> rcases zeroOrOne s l with hl|hl <;>
    norm_num [hi,hj,hk,hl]

def step (i j : ι) : V ι := fun k => if k=i ∨ k=j then 1 else -1

theorem shift (i j : ι) (x : V ι) (a : ℂ) (h : ‖a‖ ≤ 1) :
    dist x (x - (a / 6) • step i j) ≤ 1 / 6 := by
  apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1/6)).mpr
  intro k
  rw [dist_eq_norm,Pi.sub_apply,sub_sub_cancel,Pi.smul_apply,norm_smul,norm_div]
  have hn : ‖step i j k‖ = 1 := by unfold step; split <;> simp
  rw [hn,mul_one]
  norm_num
  linarith

def Apart (i j k l : ι) : Prop := i≠j ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l

omit [Fintype ι] in
theorem correctionA {i j k l : ι} (h : Apart i j k l) (x : V ι) :
    A i j k l (x - (A i j k l x / 6) • step i j) = 0 := by
  obtain ⟨-,a,b,c,d,-⟩ := h
  simp only [A,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,step]
  simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  ring

omit [Fintype ι] in
theorem correctionB {i j k l : ι} (h : Apart i j k l) (x : V ι) :
    B i j k l (x - (B i j k l x / 6) • step i k) = 0 := by
  obtain ⟨a,-,b,c,-,d⟩ := h
  simp only [B,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,step]
  simp [Ne.symm a,Ne.symm b,c,Ne.symm d]
  ring

end HalfTest
