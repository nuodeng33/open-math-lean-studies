module

public import StructureCompetition.PrefixFamilies.High
public import StructureCompetition.PencilSelection.ChartMarks

/-! PREFIX-CONTACT §3. Normalize the high factors and absorb the last linear readout. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable {θ : Parameters} {U : Reg} {Y f g u v : ℝ[X]}

theorem common_head (p : Program (space θ) 1 U) (hf : f ∈ U) (hg : g ∈ U)
    (mf : f.Monic) (mg : g.Monic) (du : 6 < f.natDegree)
    (dv : g.natDegree = f.natDegree) : g-f ∈ space θ := by
  have h := gate_generated p hf (above_bound (space_bound θ) du)
  rw [h] at hg
  obtain ⟨w,hw,c,e⟩ := mem_augment.mp hg
  have high := coeff_eq_zero_of_natDegree_lt ((space_bound θ w hw).trans_lt du)
  have eq := congrArg (fun y : ℝ[X] => y.coeff f.natDegree) e
  rw [coeff_add,high,smul_eq_C_mul,coeff_C_mul,mf.coeff_natDegree,←dv,
    mg.coeff_natDegree,zero_add,mul_one] at eq
  rwa [← e,eq,one_smul,add_sub_cancel_right]

theorem normalized (p : Program (space θ) 1 U) (hu : u ∈ U) (hv : v ∈ U)
    (hr : Y-u*v ∈ U) (high : 18 < Y.natDegree) (mon : Y.Monic) :
    ∃ f ∈ U, f.Monic ∧ 9 < f.natDegree ∧ Y.natDegree = 2*f.natDegree ∧
      ∃ g, g-f ∈ space θ ∧ Y-f*g ∈ space θ := by
  obtain ⟨du,same,dY,top⟩ := high_inputs p hu hv hr high
  let F := monicAt u.natDegree u
  let G := monicAt u.natDegree v
  have hf : F ∈ U := mul_C_mem _ hu
  have hg : G ∈ U := mul_C_mem _ hv
  have mf : F.Monic ∧ F.natDegree = u.natDegree :=
    monicAt_row rfl (by omega)
  have mg : G.Monic ∧ G.natDegree = u.natDegree :=
    monicAt_row same.symm (by omega)
  have eq : F*G = u*v := by
    have deg := natDegree_sub_eq_left_of_natDegree_lt (p := Y)
      (show (Y-u*v).natDegree < Y.natDegree from (first_bound p _ hr).trans_lt (by omega))
    rw [sub_sub_cancel,dY,two_mul] at deg
    unfold F G
    rw [←monicAt_split rfl same.symm,monicAt,←deg,coeff_natDegree,top,
      show Y.leadingCoeff = 1 from mon,inv_one,map_one,one_mul]
  have big : 6 < F.natDegree := by omega
  have diff := common_head p hf hg mf.1 mg.1 big (mg.2.trans mf.2.symm)
  have left := gate_generated p hf (above_bound (space_bound θ) big)
  rw [←eq,left] at hr
  obtain ⟨w,hw,c,r⟩ := mem_augment.mp hr
  refine ⟨_,hf,mf.1,by omega,by omega,G+C c,?_,?_⟩
  · rw [add_sub_right_comm]
    exact (space θ).add_mem diff (small_mem θ (by simp))
  have id : Y-F*(G+C c) = w := by
    rw [smul_eq_C_mul] at r
    linear_combination -r
  rwa [id]

end
end StructureCompetition.PrefixFamilies
