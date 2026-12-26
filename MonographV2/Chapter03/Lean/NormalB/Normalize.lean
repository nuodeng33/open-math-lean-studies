module

public import NormalB.Fibers

/-! Normalization is inverse to adding a free translation and a nonzero scalar on the entire target space. -/
@[expose] public section
namespace MultiplicationBudget.NormalB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] {p : K[X]} {d : ℕ}

lemma top_pair (hp : p.natDegree ≤ d+1) (u : K) :
    (taylor u p).coeff (d+1) = p.coeff (d+1) ∧
    (taylor u p).coeff d = p.coeff d + (↑d+1)*p.coeff (d+1)*u := by
  have h₁ : hasseDeriv (d+1) p = C (p.coeff (d+1)) := by
    ext j
    rw [hasseDeriv_coeff,coeff_C]
    by_cases h : j = 0
    · simp [h]
    rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j+(d+1) by omega)]
    simp [h]
  have h₂ : hasseDeriv d p = C (p.coeff d) + C ((↑d+1)*p.coeff (d+1))*X := by
    ext j
    rw [hasseDeriv_coeff,coeff_add,coeff_C,coeff_C_mul,coeff_X]
    by_cases h : j = 0
    · simp [h]
    by_cases h' : j = 1
    · subst j
      rw [add_comm 1 d,← Nat.choose_symm (show d ≤ d+1 by omega),show d+1-d=1 by omega]
      simp
    rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j+d by omega)]
    simp [h,h']
  simp [taylor_coeff,h₁,h₂]

lemma top32 (hp : p.natDegree ≤ 32) (u : K) :
    (taylor u p).coeff 32 = p.coeff 32 ∧
    (taylor u p).coeff 31 = p.coeff 31 + 32*p.coeff 32*u := by
  convert top_pair (d := 31) hp u using 3
  norm_num

lemma undo (hp : p.coeff 32 ≠ 0) : p.coeff 32 • taylor (-(offset p)) (normalized p) = p := by
  rw [normalized,scale,map_smul,taylor_taylor,neg_add_cancel,taylor_zero,smul_inv_smul₀ hp]

variable [CharZero K]

lemma normalized_centered (hd : p.natDegree ≤ 32) (hp : p.coeff 32 ≠ 0) :
    Centered (normalized p) 32 := by
  obtain ⟨ht,hs⟩ := top32 hd (offset p)
  have hi : (normalized p).coeff 32 = 1 := by
    rw [normalized,scale,smul_eq_C_mul,coeff_C_mul,ht,inv_mul_cancel₀ hp]
  have h : (normalized p).natDegree = 32 := le_antisymm
    ((natDegree_smul_le ..).trans ((natDegree_taylor ..).trans_le hd))
    (le_natDegree_of_ne_zero (hi.trans_ne one_ne_zero))
  refine ⟨by rw [Monic.def,← coeff_natDegree,h,hi],h,?_⟩
  rw [nextCoeff_of_natDegree_pos (by omega : 0 < (normalized p).natDegree),h,normalized,
    smul_eq_C_mul,coeff_C_mul,hs,offset]
  have hn : 32 * p.coeff 32 ≠ 0 := mul_ne_zero (by norm_num) hp
  rw [mul_div_cancel₀ _ hn,add_neg_cancel,mul_zero]

end
end MultiplicationBudget.NormalB
