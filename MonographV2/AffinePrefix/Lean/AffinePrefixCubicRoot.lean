import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
namespace StructureCompetition.PrefixFamilies
open Set Topology
noncomputable section
theorem depressed_real_root (p q : ℝ) : ∃ x : ℝ, x^3+p*x+q=0 := by
  let M : ℝ := 1+|p|+|q|
  have h1 : 1≤M := by unfold M; linarith [abs_nonneg p,abs_nonneg q]
  have hp : 0<M := by linarith
  have hM : |p|+|q|+1=M := by unfold M;ring
  have hM2 : M^2 ≤ M^3 := by
    have b := mul_le_mul_of_nonneg_right h1 (sq_nonneg M)
    nlinarith only [b]
  have hu : p*M ≤ |p| * M := mul_le_mul_of_nonneg_right (le_abs_self _) hp.le
  have hl : -|p| * M ≤ p*M := mul_le_mul_of_nonneg_right (neg_abs_le _) hp.le
  have hq1 : q≤|q| * M := (le_abs_self q).trans (by simpa using mul_le_mul_of_nonneg_left h1 (abs_nonneg q))
  have hq2 : -q≤|q| * M := (neg_le_abs q).trans (by simpa using mul_le_mul_of_nonneg_left h1 (abs_nonneg q))
  have hM3 : M^3 ≥ (|p|+|q|+1)*M := by rw [hM];nlinarith only [hM2]
  have hi : 0≤M^3+p*M+q := by nlinarith only [hM3,hl,hq2,h1]
  have lo : (-M)^3+p*(-M)+q≤0 := by nlinarith only [hM3,hl,hq1,h1]
  have hc : Continuous (fun x:ℝ => x^3+p*x+q) := by fun_prop
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by linarith : -M≤M) hc.continuousOn
    (show (0:ℝ) ∈ Icc ((-M)^3+p*(-M)+q) (M^3+p*M+q) from ⟨lo,hi⟩)
  exact ⟨x,hx⟩
theorem real_cubic20 (B C D : ℝ) : ∃ x:ℝ,20*x^3+B*x^2+C*x+D=0 := by
  let p := C/20-B^2/1200
  let q := D/20-B*C/1200+B^3/108000
  obtain ⟨t,ht⟩ := depressed_real_root p q
  refine ⟨t-B/60,?_⟩
  have eq : 20*(t-B/60)^3+B*(t-B/60)^2+C*(t-B/60)+D=
      20*(t^3+p*t+q) := by
    unfold p q
    ring
  rw [eq,ht,mul_zero]
#print axioms real_cubic20
end
end StructureCompetition.PrefixFamilies
