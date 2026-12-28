import OrbitRuns

/-! A single product and its old readout. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 10000
variable {V : Reg} {h : ℕ} {Y M : ℝ[X]}

theorem line.first_product (run : line V 1 Y) :
    ∃ U W R : ℝ[X], U ∈ V ∧ W ∈ V ∧ R ∈ V ∧ Y = U*W+R := by
  obtain ⟨S,hS,hY⟩ := run
  cases hS with
  | gate first hf hg =>
    cases first
    obtain ⟨r,hr,a,rfl⟩ := mem_augment.mp hY
    exact ⟨_,_,_,mul_C_mem a hf,hg,hr,by rw [smul_eq_C_mul,mul_assoc,add_comm]⟩

theorem line.one_bound (hv : bounded V h) (run : line V 1 Y) : Y.natDegree ≤ 2*h := by
  obtain ⟨u,v,r,hu,hv',hr,rfl⟩ := run.first_product
  exact (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans
    ((Nat.add_le_add (hv _ hu) (hv _ hv')).trans (by omega))) ((hv _ hr).trans (by omega)))

theorem line.one_monic (hv : bounded V h) (run : line V 1 M)
    (hm : M.Monic) (hi : h < M.natDegree) :
    ∃ U W R : ℝ[X], U ∈ V ∧ W ∈ V ∧ U.Monic ∧ W.Monic ∧
      U.natDegree + W.natDegree = M.natDegree ∧ R ∈ V ∧ M = U*W + R := by
  obtain ⟨u,v,r,hu,hv',hr,he⟩ := run.first_product
  have hlow := hv _ hr
  have high : h < (u*v).natDegree := by
    have b := natDegree_add_le (u*v) r
    rw [←he] at b
    omega
  have hp : u*v ≠ 0 := by intro H;rw [H,natDegree_zero] at high;omega
  have ha := leadingCoeff_ne_zero.mpr (left_ne_zero_of_mul hp)
  have hb := leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul hp)
  have hc : u.leadingCoeff * v.leadingCoeff = 1 := by
    rw [←leadingCoeff_mul,←leadingCoeff_add_of_degree_lt' (degree_lt_degree (hlow.trans_lt high)),←he]
    exact hm
  refine ⟨_,_,_,mul_C_mem (u.leadingCoeff)⁻¹ hu,mul_C_mem (v.leadingCoeff)⁻¹ hv',
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ ha),
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hb),?_,hr,?_⟩
  · rw [natDegree_C_mul (inv_ne_zero ha),natDegree_C_mul (inv_ne_zero hb),he,
      natDegree_add_eq_left_of_natDegree_lt (hlow.trans_lt high),
      natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)]
  rw [mul_mul_mul_comm,←map_mul,←mul_inv, hc,inv_one,map_one,one_mul,he]

#print axioms line.one_bound
#print axioms line.one_monic
end
end MF25.FullOrbit
