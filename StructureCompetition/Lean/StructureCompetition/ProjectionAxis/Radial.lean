module

public import StructureCompetition.SemiGeometry.Parameters
public import StructureCompetition.RealProjection.Maps
public import StructureCompetition.RealProjection.AtZero
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Topology.Algebra.Order.Polynomial

/-! A radial expansion extracts the highest nonzero homogeneous component, independently of the affine offset. -/
@[expose] public section
namespace StructureCompetition.ProjectionAxis
open Polynomial RealProjection SemiGeometry Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem radial_exists (p : PolyRing E) :
    ∃ P : Param E, ∀ x t, value (point x) t P = p.val (t • x) :=
  split_polynomial (IsPoly.comp (f := p.val) p.property
    (PMap.smul PMap.snd.scalar PMap.fst))

def radial (p : PolyRing E) := (radial_exists p).choose

omit [FiniteDimensional ℝ E] in
theorem radial_eval (p : PolyRing E) (x : E) (t : ℝ) :
    value (point x) t (radial p) = p.val (t • x) := (radial_exists p).choose_spec x t

omit [FiniteDimensional ℝ E] in
theorem radial_nonzero {p : PolyRing E} (hp : p ≠ 0) : (radial p).leadingCoeff ≠ 0 := by
  apply leadingCoeff_ne_zero.mpr
  intro hz
  apply hp
  apply Subtype.ext
  funext x
  have h := radial_eval p x 1
  rw [hz,value,Polynomial.map_zero,eval_zero,one_smul] at h
  exact h.symm

theorem asymptotic (p : PolyRing E) (v a : E) :
    Tendsto (fun t : ℝ => p.val (a+t • v) / t^(radial p).natDegree)
      atTop (𝓝 (point v (radial p).leadingCoeff)) := by
  let P := radial p
  have e : value (point v) 0 P.reverse = point v P.leadingCoeff := by
    rw [value,←coeff_zero_eq_eval_zero,coeff_map,coeff_zero_reverse]
  have arg : Tendsto (fun t : ℝ => (v+t⁻¹ • a,t⁻¹)) atTop (𝓝 (v,(0:ℝ))) := by
    have inv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using (tendsto_const_nhds (x:=v) |>.add (inv.smul (tendsto_const_nhds (x:=a)))).prodMk_nhds inv
  rw [show point v (radial p).leadingCoeff = _ from e.symm]
  apply ((value_joint P.reverse).continuousAt.tendsto.comp arg).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  let _ : Invertible t := invertibleOfNonzero ht.ne'
  have eq := eval₂_reverse_mul_pow (point (v+t⁻¹ • a)) t P
  rw [invOf_eq_inv,←eval_map,←eval_map] at eq
  have he := radial_eval p (v+t⁻¹ • a) t
  rw [smul_add,smul_inv_smul₀ ht.ne',add_comm (t • v) a] at he
  exact (eq_div_iff (pow_ne_zero _ ht.ne')).mpr (eq.trans he)

theorem degree_of_limit (q : ℝ[X]) (k : ℕ) {c : ℝ} (hc : c ≠ 0)
    (h : Tendsto (fun t => q.eval t / t^k) atTop (𝓝 c)) :
    q.natDegree = k ∧ q.leadingCoeff = c := by
  have h' : Tendsto (fun t => q.eval t / (X^k : ℝ[X]).eval t) atTop (𝓝 c) := by simpa using h
  rcases lt_trichotomy q.degree (X^k : ℝ[X]).degree with lo|eq|hi
  · exact (hc (tendsto_nhds_unique h' (div_tendsto_atTop_zero_of_degree_lt lo))).elim
  · have top := tendsto_nhds_unique (div_tendsto_atTop_leadingCoeff_div_of_degree_eq eq) h'
    simpa only [natDegree_X_pow,leadingCoeff_X_pow,div_one] using
      And.intro (natDegree_eq_of_degree_eq eq) top
  have rev := h'.inv₀ hc
  simp only [inv_div] at rev
  exact (inv_ne_zero hc (tendsto_nhds_unique rev
    (div_tendsto_atTop_zero_of_degree_lt hi))).elim

end
end StructureCompetition.ProjectionAxis
