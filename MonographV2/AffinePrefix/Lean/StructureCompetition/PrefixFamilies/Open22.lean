import RegOpen
import StructureCompetition.PrefixFamilies.Derivative22

noncomputable section
open Polynomial Filter
open scoped Topology Polynomial
namespace StructureCompetition.PrefixFamilies
open PencilSelection

/-- For this fixed prefix every chart value sufficiently near its specified
center is an actual output of exactly two further gates; all 23 coordinates
are the original, unnormalized ordinary polynomial coefficients. -/
private theorem real_chart_output (θ : Parameters) (v : Input22)
    (hc : 1 + v.1 (Fin.last 11) ≠ 0) :
    (chart22 θ v).natDegree = 22 ∧ runs θ 2 (chart22 θ v) := by
  let m := pivot11 θ + polynomial v.1
  let n := S θ + arm θ v.2.1
  let c := C 2 * tail θ v.2.2
  have d : m.natDegree = 11 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact (natDegree_add_le ..).trans (max_le (pivot_spec θ).2.le (polynomial_bound _))
    change (pivot11 θ + polynomial v.1).coeff 11 ≠ 0
    rw [coeff_add, show (pivot11 θ).coeff 11 = 1 from
      (pivot_spec θ).2 ▸ (pivot_spec θ).1.coeff_natDegree,
      show (polynomial v.1).coeff 11 = v.1 (Fin.last 11) from polynomial_coeff v.1 (Fin.last 11)]
    exact hc
  have hn : n ∈ space θ := (space θ).add_mem (S_mem θ) (arm_mem θ v.2.1)
  have hh : c ∈ space θ := mul_C_mem _ (tail_mem θ _)
  have capN := space_bound θ _ hn
  have capC := space_bound θ _ hh
  have top : (m^2).natDegree = 22 := by rw [natDegree_pow,d]
  have sub : (m^2 - n^2).natDegree = 22 :=
    (natDegree_sub_eq_left_of_natDegree_lt (show (n^2).natDegree < (m^2).natDegree by
      rw [natDegree_pow,top];omega)).trans top
  change (m^2-n^2+c).natDegree = 22 ∧ runs θ 2 (m^2-n^2+c)
  refine ⟨(natDegree_add_eq_left_of_natDegree_lt (by omega : c.natDegree < (m^2-n^2).natDegree)).trans sub,?_⟩
  obtain ⟨W,prog,hw⟩ := exact_one θ (by omega : 10 ≤ m.natDegree) (by omega : m.natDegree ≤ 12)
  have hw' := program_contains prog hn
  apply runs_succ.mpr
  refine ⟨W,prog,m+n,W.add_mem hw hw',m-n,W.sub_mem hw hw',?_⟩
  rw [←sq_sub_sq]
  simpa only [add_sub_cancel_left] using (program_contains prog hh)

theorem fixed_prefix_open22 (θ : Parameters) {Θ : Set Parameters} (hθ : θ ∈ Θ) : hasOpen Θ 2 22 := by
  let T : Set Input22 := {v | 1 + v.1 (Fin.last 11) ≠ 0}
  have c : Continuous (fun v : Input22 => 1 + v.1 (Fin.last 11)) :=
    continuous_const.add ((continuous_apply _).comp continuous_fst)
  have hT : T ∈ 𝓝 0 := (isOpen_ne_fun c continuous_const).mem_nhds (by simp)
  have hnear := MF25.RegOpen.image_nhds (coeff22 θ) (coeff22_analytic θ) (chart_regular θ) hT
  refine ⟨coeff22 θ 0, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnear ?_)⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨d,h⟩ := real_chart_output θ v hv
  exact ⟨_,d,fun hz => by simp [hz] at d,⟨θ,hθ,h⟩,rfl⟩

#print axioms fixed_prefix_open22
end StructureCompetition.PrefixFamilies
