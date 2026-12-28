import OrbitHighSquare

/-! Above three times the old degree cap, the leading quadratic term is
nondegenerate, and its central factor can be normalized. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 10000
variable {V : Reg} {h : ℕ} {Y M : ℝ[X]}

theorem line.completed_nonzero (hv : bounded V h) (one : (1:ℝ[X])∈V)
    (run : line V 2 Y) (high : 3*h < Y.natDegree) :
    ∃ (l : ℝ) (M N K : ℝ[X]), l ≠ 0 ∧ M.Monic ∧ Y.natDegree = 2*M.natDegree ∧
    line V 1 M ∧ N∈V ∧ N.coeff 0=0 ∧ K∈V ∧ Y = C l*(M^2-N^2)+K := by
  obtain ⟨r,A,N,K,hr,hA,hN,h0,hK,he⟩ := line.scaled hv one run high
  have low : (-(N^2) + K).natDegree ≤ 2*h := by
    apply (natDegree_add_le ..).trans
    rw [natDegree_neg,natDegree_pow]
    have := hv _ hN
    have := hv _ hK
    omega
  rw [sub_eq_add_neg,add_assoc] at he
  have eq : Y.natDegree = (A^2 + (-(N^2)+K)).natDegree := by
    rw [←he,natDegree_C_mul hr]
  have higher : 2*h < (A^2).natDegree := by
    have := natDegree_add_le (A^2) (-(N^2)+K)
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt (low.trans_lt higher),natDegree_pow] at eq
  have hn : A ≠ 0 := by intro hz;rw [hz,natDegree_zero] at eq;omega
  let d := A.leadingCoeff
  have hd : d ≠ 0 := leadingCoeff_ne_zero.mpr hn
  refine ⟨r⁻¹*d^2,_,_,_,mul_ne_zero (inv_ne_zero hr) (pow_ne_zero _ hd),
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hd),?_,
    hA.smulC d⁻¹,mul_C_mem d⁻¹ hN,?_,mul_C_mem r⁻¹ hK,?_⟩
  · rw [natDegree_C_mul (inv_ne_zero hd),eq]
  · rw [coeff_C_mul,h0,mul_zero]
  have cancel : (C d * C d⁻¹ : ℝ[X]) = 1 := by rw [←map_mul,mul_inv_cancel₀ hd,map_one]
  calc
    Y = C r⁻¹ * (C r*Y) := by rw [←mul_assoc,←map_mul,inv_mul_cancel₀ hr,map_one,one_mul]
    _ = C r⁻¹ * (A^2+(-(N^2)+K)) := by rw [he]
    _ = C r⁻¹ * (C d * C d⁻¹)^2 * (A^2-N^2) + C r⁻¹*K := by rw [cancel];ring
    _ = _ := by rw [map_mul,map_pow];ring

theorem line.completed (hv : bounded V h) (one : (1:ℝ[X])∈V)
    (run : line V 2 Y) (high : 3*h < Y.natDegree) :
    ∃ (l : ℝ) (M N K : ℝ[X]), M.Monic ∧ Y.natDegree = 2*M.natDegree ∧
    line V 1 M ∧ N∈V ∧ N.coeff 0=0 ∧ K∈V ∧ Y = C l*(M^2-N^2)+K := by
  obtain ⟨l,M,N,K,_,hs⟩ := line.completed_nonzero hv one run high
  exact ⟨l,M,N,K,hs⟩

theorem line.high_form (hv : bounded V h) (one : (1:ℝ[X])∈V)
    (run : line V 2 Y) (high : 3*h < Y.natDegree) :
    ∃ (l : ℝ) (M N A U W R : ℝ[X]), l ≠ 0 ∧ M.Monic ∧ 2*M.natDegree = Y.natDegree ∧
      M ∈ augment V (U*W) ∧ N ∈ V ∧ N.coeff 0 = 0 ∧ A ∈ V ∧
      U ∈ V ∧ W ∈ V ∧ U.Monic ∧ W.Monic ∧ U.natDegree + W.natDegree = M.natDegree ∧
      R ∈ V ∧ M = U*W + R ∧ Y = C l * (M^2 - N^2 + A) := by
  obtain ⟨l,M,N,K,hl,hm,deg,prog,hn,h0,hk,eq⟩ := line.completed_nonzero hv one run high
  obtain ⟨U,W,R,hu,hw,mu,mw,d,hr,e⟩ := line.one_monic hv prog hm (by omega)
  refine ⟨l,M,N,_,U,W,R,hl,hm,deg.symm,?_,hn,h0,mul_C_mem l⁻¹ hk,
    hu,hw,mu,mw,d,hr,e,?_⟩
  · rw [e]
    exact (augment V _).add_mem (new_mem _ _) (old_mem hr)
  rw [mul_add,←mul_assoc (C l) (C l⁻¹),←map_mul,mul_inv_cancel₀ hl,map_one,one_mul,eq]

#print axioms line.completed
#print axioms line.high_form
end
end MF25.FullOrbit
