module

public import EvenAnchor.Program
public import EvenAnchor.Determinant
public import Mathlib.Algebra.Polynomial.Expand

/-! From the monic 16 by 16 derivative to all degree-sixteen polynomials and even degree 32. -/
@[expose] public section
namespace MultiplicationBudget.Even32.Manuscript
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
noncomputable section


theorem neighbourhood : Set.range (lowMap value) ∈ 𝓝 (0:V) := by
  let L := fderiv ℝ (lowMap value) 0
  have hd : L.toLinearMap.det ≠ 0 := by
    rw [← LinearMap.det_toMatrix',manuscript_det]
    norm_num
  have hs : Function.Surjective L := by
    intro y
    obtain ⟨x,hx⟩ := (L.toContinuousLinearEquivOfDetNeZero hd).surjective y
    exact ⟨x,(L.toContinuousLinearEquivOfDetNeZero_apply hd x) ▸ hx⟩
  have h0 : lowMap value 0 = 0 := by
    funext i
    rw [lowMap,anchor,coeff_X_pow,ite_eq_right (by omega : i.val ≠ 16)]
    rfl
  have h : Set.range (lowMap value) ∈ 𝓝 (lowMap value 0) := by
    rw [← derivative_columns.1.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)]
    exact Filter.mem_map.mpr (Filter.univ_mem' fun t => ⟨t,rfl⟩)
  rwa [h0] at h

def normalized (p : ℝ[X]) (t : ℝ) : ℝ[X] :=
  (t^16 / p.leadingCoeff) • p.comp (C t⁻¹ * X)

/-- The same chart works for every sufficiently small positive scale,
with unrestricted original leading coefficient. -/
theorem scaled_in_chart (p : ℝ[X]) (hp : p.natDegree = 16) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ v, value v = normalized p t := by
  have hn : p ≠ 0 := by intro he; simp [he] at hp
  have hL := leadingCoeff_ne_zero.mpr hn
  let f : ℝ → V := fun t i => p.coeff i.val / p.leadingCoeff * t^(16-i.val)
  have hc : Continuous f := continuous_pi fun i => continuous_const.mul (continuous_id.pow _)
  have h0 : f 0 = 0 := by
    funext i
    unfold f
    rw [zero_pow (by omega : 16-i.val ≠ 0),mul_zero]
    rfl
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [h0] at h
  filter_upwards [h.eventually neighbourhood,self_mem_nhdsWithin] with t he ht
  have ht' : 0 < t := ht
  obtain ⟨v,hv⟩ := he
  refine ⟨v,?_⟩
  ext i
  have hf : (normalized p t).coeff i = t^16 / p.leadingCoeff * (p.coeff i * t⁻¹^i) := by
    simp [normalized]
  rw [hf]
  rcases lt_trichotomy i 16 with hi|hi|hi
  · have e : (value v).coeff i = p.coeff i / p.leadingCoeff * t^(16-i) :=
      congrFun hv ⟨i,hi⟩
    rw [e,inv_pow,show t^16 = t^(16-i)*t^i by rw [← pow_add,Nat.sub_add_cancel hi.le]]
    field_simp
  · subst i
    rw [(value_degree v).2,show p.coeff 16 = p.leadingCoeff from hp ▸ coeff_natDegree,
      inv_pow]
    field_simp
  · rw [coeff_eq_zero_of_natDegree_lt ((value_degree v).1.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi),zero_mul,mul_zero]

theorem five_products (p : ℝ[X]) (hp : p.natDegree = 16) :
    Computes (inputs ℝ) 5 p := by
  have hn : p ≠ 0 := by intro he; simp [he] at hp
  have hL := leadingCoeff_ne_zero.mpr hn
  obtain ⟨t,⟨v,hv⟩,ht⟩ := ((scaled_in_chart p hp).and self_mem_nhdsWithin).exists
  have ht' : 0 < t := ht
  have h := ((value_program v).rescaleInput t).scaleOutput (p.leadingCoeff/t^16)
  rw [hv] at h
  have he : (p.leadingCoeff/t^16) • (normalized p t).comp (C t * X) = p := by
    ext i
    simp only [normalized,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,
      comp_C_mul_X_coeff,inv_pow]
    field_simp
  rwa [he] at h

theorem six_products (q : ℝ[X]) (hq : q.natDegree = 16) :
    Computes (inputs ℝ) 6 (q.comp (X^2)) := by
  have hx : (X : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  apply Computes.gate hx hx
  rw [comp_eq_aeval]
  apply (five_products q hq).linearImage
  change inputs ℝ ≤ Submodule.comap (aeval (X^2 : ℝ[X])).toLinearMap
    (inputs ℝ ⊔ Submodule.span ℝ {X*X})
  apply Submodule.span_le.mpr
  intro z hz
  rcases hz with h | h
  · subst z
    change aeval (X^2 : ℝ[X]) 1 ∈ (inputs ℝ ⊔ Submodule.span ℝ {X*X})
    rw [map_one]
    exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
  · obtain rfl : z = X := h
    change aeval (X^2 : ℝ[X]) X ∈ (inputs ℝ ⊔ Submodule.span ℝ {X*X})
    rw [aeval_X,pow_two]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

theorem six_products_even (p : ℝ[X]) (hp : p.natDegree = 32)
    (hodd : ∀ n : ℕ, p.coeff (2*n+1) = 0) : Computes (inputs ℝ) 6 p := by
  have he : p = (contract 2 p).comp (X^2) := by
    ext i
    rw [← expand_eq_comp_X_pow,coeff_expand (by decide : 0 < 2)]
    by_cases hi : 2 ∣ i
    · rw [ite_eq_left hi,coeff_contract (by decide : 2 ≠ 0),Nat.div_mul_cancel hi]
    · rw [ite_eq_right hi]
      have he' : i = 2*(i/2)+1 := by omega
      exact (congrArg p.coeff he').trans (hodd (i/2))
  rw [he] at hp ⊢
  rw [natDegree_comp,natDegree_X_pow] at hp
  exact six_products _ (by omega)

end
end MultiplicationBudget.Even32.Manuscript
