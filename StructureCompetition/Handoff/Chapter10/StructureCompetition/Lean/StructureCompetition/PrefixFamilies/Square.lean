module

public import StructureCompetition.PrefixFamilies.Normalization

/-! PREFIX-CONTACT §3, equation (1). Complete the square, keeping the full first extension. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

def squareData (θ : Parameters) (Y M N : ℝ[X]) :=
  M.Monic ∧ 10 ≤ M.natDegree ∧ M.natDegree ≤ 12 ∧ Y.natDegree = 2*M.natDegree ∧
  N ∈ space θ ∧ N.coeff 0 = 0 ∧ Y-(M^2-N^2) ∈ space θ

variable {θ : Parameters} {Y M N : ℝ[X]}

theorem runs.square (h : runs θ 2 Y) (high : 18 < Y.natDegree) (mon : Y.Monic) :
    ∃ M N, squareData θ Y M N ∧ runs θ 1 M := by
  obtain ⟨U,p,_,hu,_,hv,r⟩ := runs_succ.mp h
  obtain ⟨f,hf,mf,big,deg,g,low,rest⟩ := normalized p hu hv r high mon
  let s := C (1/2 : ℝ) * (g-f)
  have hs : s ∈ space θ := mul_C_mem _ low
  have sm : s.natDegree < f.natDegree := (space_bound θ _ hs).trans_lt (by omega)
  have hm := mf.add_of_left (degree_lt_degree sm)
  have hd := natDegree_add_eq_left_of_natDegree_lt sm
  let c := s.coeff 0
  have hc : C c ∈ space θ := small_mem θ (by simp)
  refine ⟨f+s,s-C c,⟨hm,by omega,?_,by omega,(space θ).sub_mem hs hc,?_,?_⟩,
    U,p,U.add_mem hf (program_contains p hs)⟩
  · rw [hd]
    exact first_bound p _ hf
  · rw [coeff_sub,coeff_C_zero]
    exact sub_self _
  have same : Y-((f+s)^2-(s-C c)^2) =
      (Y-f*g) - C (2*c)*s + C (c^2) := by
    have two : C (2:ℝ) = 2 := by rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one];ring
    have half : (2:ℝ[X])*s = g-f := by
      unfold s
      rw [←two,←mul_assoc,←map_mul,show (2:ℝ)*(1/2)=1 by norm_num,map_one,one_mul]
    rw [map_mul,map_pow,two]
    linear_combination -f * half
  rw [same]
  exact (space θ).add_mem ((space θ).sub_mem rest (mul_C_mem _ hs))
    (small_mem θ (by simp))

theorem squareData.runs_two (h : squareData θ Y M N) (first : runs θ 1 M) :
    runs θ 2 Y := by
  obtain ⟨U,p,mem⟩ := first
  have hn := program_contains p h.2.2.2.2.1
  apply runs_succ.mpr
  refine ⟨U,p,M+N,U.add_mem mem hn,M-N,U.sub_mem mem hn,?_⟩
  rw [←sq_sub_sq]
  exact program_contains p h.2.2.2.2.2.2

end
end StructureCompetition.PrefixFamilies
