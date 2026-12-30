import KSFinalSMatrix

namespace KSFinal
noncomputable section
namespace Signal
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


variable (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)

def marked_test (i k : Port) : Actual.O :=
  enter (system hd) χ skew B 0 i*wanted d*leave (system hd) χ skew B 0 k

theorem entry_test (i k p q : Port) :
    encode hd B (marked_test hd B i k) p q=if p=i ∧ q=k then 1 else 0 := by
  rw [encode_val,marked_test,
    cell_unit (system hd) χ skew (system_adj hd) B (by decide) (by decide) 0]
  rw [apply_ite gap,restriction_gap hd B,map_zero]

theorem project_equivariant (h : 0<d) : wanted d∈equivariant (system hd) 0 := by
  obtain ⟨F,hF⟩ := rationals_four h
  have hh := common_equivariant F h hF observedQ (Layer.omega_passes F)
  obtain ⟨U,hu,V,hv,he⟩ := (exact_original ℝ hd).2
  rw [he]
  let E := equivariant (system hd) 0
  exact E.mul_mem (all_equivariant hd hu) (E.add_mem hh (all_equivariant hd hv))

theorem test_equivariant (h : 0<d) (i k : Port) :
    marked_test hd B i k∈equivariant (system hd) 0 :=
  let E := equivariant (system hd) 0
  E.mul_mem (E.mul_mem (all_equivariant hd (actual_ports hd B i).1)
    (project_equivariant hd h)) (all_equivariant hd (actual_ports hd B k).2)

def construct : Encoding →ₗ[ℚ] Actual.O where
  toFun A := ∑ i, ∑ k, A i k • marked_test hd B i k
  map_add' A D := by
    simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum,RingHom.id_apply]

theorem construct_val (A : Encoding) :
    construct hd B A=∑ i, ∑ k, A i k • marked_test hd B i k := rfl

theorem construct_equivariant (h : 0<d) (A : Encoding) :
    construct hd B A∈equivariant (system hd) 0 := by
  let E := equivariant (system hd) 0
  rw [construct_val]
  exact E.sum_mem fun i _ => E.sum_mem fun k _ =>
    E.smul_mem (test_equivariant hd B h i k) _

theorem decode_exact (A : Encoding) : encode hd B (construct hd B A)=A := by
  rw [construct_val]
  ext p q
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,entry_test]
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _) (by
    intro i _ hi
    simp [hi.symm]),Finset.sum_eq_single_of_mem q (Finset.mem_univ _) (by
    intro k _ hk
    simp [hk.symm])]
  simp

end Signal
end
end KSFinal
