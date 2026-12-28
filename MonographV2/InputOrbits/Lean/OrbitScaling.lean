import OrbitBridge
import OrbitOpenCover
import Mathlib.Tactic.FieldSimp

/-! A chart around a pure power gives exact attainment at every leading coefficient. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000


open Filter Topology
variable {V : Reg} {j r : ℕ}

theorem from_power
    (h : ∀ᶠ y in 𝓝 (vector r (X^r)), ∃ p : ℝ[X],
        reach V j p ∧ p.natDegree ≤ r ∧ vector r p = y) :
    domain r ⊆ attainable V j r := by
  intro x hx
  have hn : x (Fin.last r) ≠ 0 := hx
  let u : ℝ → VectorAt r :=
    fun t i => x i / x (Fin.last r) * t ^ (r - i.val)
  have u0 : u 0 = vector r (X^r) := by
    funext i
    change x i / x (Fin.last r) * 0 ^ (r - i.val) = (X^r : ℝ[X]).coeff i.val
    rw [coeff_X_pow]
    by_cases hi : i.val = r
    · have e : i = Fin.last r := Fin.ext hi
      subst i
      simp [div_self hn]
    have d : r - i.val ≠ 0 := by omega
    simp [hi,zero_pow d]
  have ct : Continuous u := by
    apply continuous_pi
    intro i
    exact continuous_const.mul (continuous_id.pow _)
  have tend : Tendsto u (𝓝[≠] (0:ℝ)) (𝓝 (vector r (X^r))) :=
    u0 ▸ (ct.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,⟨q,hq,dq,eq⟩,ht⟩ := ((tend.eventually h).and
    (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin)).exists
  obtain ⟨deg,nz⟩ := polynomial_degree hx
  refine ⟨polynomial x,deg,nz,?_,funext (polynomial_coeff x)⟩
  have e : C (x (Fin.last r) / t^r) * q.comp (C t*X + C 0) = polynomial x := by
    ext k
    rw [map_zero,add_zero,coeff_C_mul,OrbitZero.move_scale_coeff]
    by_cases hk : k ≤ r
    · let i : Fin (r+1) := ⟨k,Nat.lt_succ_of_le hk⟩
      have row : q.coeff k = x i / x (Fin.last r) * t^(r-k) := congrFun eq i
      have restore : t^(r-k) * t^k = t^r := by rw [←pow_add,Nat.sub_add_cancel hk]
      have tar : (polynomial x).coeff k = x i := polynomial_coeff x i
      rw [row,tar]
      field_simp
      rw [←restore]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (dq.trans_lt (not_le.mp hk)),
        coeff_eq_zero_of_natDegree_lt (deg.trans_lt (not_le.mp hk)),mul_zero,mul_zero]
  rw [← e]
  exact (hq.move ht 0).smulC _

theorem jet_power {f df : VectorAt r → ℝ[X]}
    (hf : Jet f df) (hp : f 0 = X^r) (hd : ∀ x, (f x).natDegree ≤ r)
    (hc : ∀ x, reach V j (f x))
    (hk : ∀ v, (∀ i : Fin (r+1), (df v).eval (i.val : ℝ) = 0) → v = 0) :
    domain r ⊆ attainable V j r := by
  apply from_power
  have near := hf.eval_cover hd hk (U := Set.univ) Filter.univ_mem
  rw [hp] at near
  filter_upwards [near] with y hy
  obtain ⟨x,_,eq⟩ := hy
  exact ⟨f x,hc x,hd x,eq⟩

#print axioms from_power
#print axioms jet_power
end
end MF25.FullOrbit
