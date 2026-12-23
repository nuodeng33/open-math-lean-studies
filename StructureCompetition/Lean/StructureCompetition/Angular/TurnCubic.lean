module

public import StructureCompetition.Angular.SixDerivative

/-! The cubic in the sextic determinant has one real root, strictly between −5 and −4. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {u v : ℝ}

theorem cubic_right (hu : -4≤u) : 0<turnCubic u := by
  unfold turnCubic
  have hn := mul_nonneg (sq_nonneg u) (show 0≤u+4 by linarith only [hu])
  rcases lt_or_ge u 1 with he|he
  · linarith only [hn,he]
  linarith only [he,sq_nonneg (2*u-1),pow_nonneg (show 0≤u by linarith only [he]) 3]

theorem cubic_left (hu : u<v) (hv : v≤ -4) : turnCubic u<turnCubic v := by
  have hh : u≤ -4 := hu.le.trans hv
  have hp : 0<u^2+u*v+v^2+4*(u+v)-2 := by
    linarith only [mul_nonneg_of_nonpos_of_nonpos
      (show u≤0 by linarith only [hh]) (show u+4≤0 by linarith only [hh]),
      mul_nonneg_of_nonpos_of_nonpos (show v≤0 by linarith only [hv])
        (show v+4≤0 by linarith only [hv]),
      mul_le_mul (show 4≤ -u by linarith only [hh]) (show 4≤ -v by linarith only [hv])
        (by norm_num) (by linarith only [hh])]
  unfold turnCubic
  linarith only [mul_pos (sub_pos.mpr hu) hp]

theorem cubic_root :
    ∃ c∈Ioo (-5:ℝ) (-4), turnCubic c=0 ∧
      (∀ u<c, turnCubic u<0) ∧ (∀ u>c, 0<turnCubic u) := by
  have hc : Continuous turnCubic := by unfold turnCubic;fun_prop
  obtain ⟨c,ht,he⟩ := intermediate_value_Ioo (by norm_num : (-5:ℝ)≤ -4) hc.continuousOn
    (show (0:ℝ)∈Ioo (turnCubic (-5)) (turnCubic (-4)) by norm_num [turnCubic])
  refine ⟨c,ht,he,fun u hu => (cubic_left hu ht.2.le).trans_eq he,?_⟩
  intro u hu
  rcases le_total u (-4) with hv|hv
  · exact he.symm.trans_lt (cubic_left hu hv)
  exact cubic_right hv

theorem ratio_strict (hu : 0<u) (hv : u<v) : ratioDiff u<ratioDiff v :=
  sub_lt_sub hv (one_div_lt_one_div_of_lt hu hv)

def golden := (Real.sqrt 5-1)/2

theorem golden_bounds : golden∈Ioo (1/10:ℝ) 1 := by
  have hp : 2<Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hu : Real.sqrt 5<3 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold golden
  exact ⟨by linarith only [hp],by linarith only [hu]⟩

theorem golden_pos : 0<golden := by linarith only [golden_bounds.1]

theorem golden_relation : golden^2+golden=1 := by
  unfold golden
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]

theorem golden_ratio : ratioDiff golden= -1 := by
  have := golden_pos
  rw [ratioDiff]
  field_simp
  linarith only [golden_relation]

end
end StructureCompetition.Angular
