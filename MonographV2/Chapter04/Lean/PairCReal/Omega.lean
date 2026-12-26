module

public import PairCReal.Initial

/-! PAIR-CHARTS. The triangular change in the three remaining high rows of a true product. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

variable {z : Base}

lemma omega_mul (hf : Head 12 f) (p : Base) :
    (f*Ω p).coeff 18 = p 5 ∧
    (f*Ω p).coeff 17 = p 6 ∧
    (f*Ω p).coeff 15 = p 5*(f*L p).coeff 13 + p 6*(f*L p).coeff 14 + p 7 := by
  have hg : Head 16 (f*L p) := hf.mul (L_head p) (by decide) (by decide)
  have he : f*Ω p =
      C (p 5)*((f*L p)*X^2) + C (p 6)*((f*L p)*X) + C (p 7)*(f*X^3) := by
    unfold Ω;ring
  rw [he]
  norm_num [coeff_mul_X_pow',coeff_mul_X,hg.top,show (f*L p).coeff 15 = 0 from hg.center,
    hf.top,hg.coeff_zero (by decide : 16 < 17),hf.coeff_zero (by decide : 12 < 15),
    hf.coeff_zero (by decide : 12 < 14)]

def lowError (p z : Base) (j : ℝ) := C j*(Ω p*H z)-Ω p^2

lemma lowError_cap (p z : Base) (j : ℝ) : (lowError p z j).natDegree ≤ 14 := by
  have he : (Ω p*H z).natDegree ≤ (Ω p).natDegree+(H z).natDegree := natDegree_mul_le
  have hh := (H_head z).degree
  have ho := omega_cap p
  have hi := natDegree_C_mul_le j (Ω p*H z)
  have hs := natDegree_pow (Ω p) 2
  exact (natDegree_sub_le ..).trans (max_le (by omega) (by omega))

lemma shift_core (hh : H p = H z) (ht : T p = T z-Ω p) (P : ℝ[X]) (j : ℝ) :
    P - core p j = (P-core z j) + C 2*(T z*Ω p) + lowError p z j := by
  rw [core,core,lowError,hh,ht,map_ofNat]
  ring

lemma shift_rows (hh : H p = H z) (hl : L p = L z) (ht : T p = T z-Ω p)
    (P : ℝ[X]) (j : ℝ) :
    (P-core p j).coeff 18 = (P-core z j).coeff 18 + 2*p 5 ∧
    (P-core p j).coeff 17 = (P-core z j).coeff 17 + 2*p 6 ∧
    (P-core p j).coeff 15 = (P-core z j).coeff 15 +
      2*(p 5*(T z*L z).coeff 13 + p 6*(T z*L z).coeff 14 + p 7) := by
  have he := lowError_cap p z j
  obtain ⟨h₁,h₂,h₃⟩ := omega_mul (T_head z) p
  rw [hl] at h₃
  rw [shift_core hh ht]
  simp only [coeff_add,coeff_C_mul,h₁,h₂,h₃,coeff_eq_zero_of_natDegree_lt
    (he.trans_lt (by decide : 14 < 18)),coeff_eq_zero_of_natDegree_lt
    (he.trans_lt (by decide : 14 < 17)),coeff_eq_zero_of_natDegree_lt
    (he.trans_lt (by decide : 14 < 15)),add_zero,and_self]

lemma shift_cap (hh : H p = H z) (ht : T p = T z-Ω p)
    (h : (P-core z j).natDegree ≤ 18) : (P-core p j).natDegree ≤ 18 := by
  have ho := omega_cap p
  have hh' := (T_head z).degree
  have hu : (T z*Ω p).natDegree ≤ (T z).natDegree+(Ω p).natDegree := natDegree_mul_le
  rw [shift_core hh ht]
  exact (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
    (max_le h ((natDegree_C_mul_le ..).trans (by omega)))) ((lowError_cap ..).trans (by decide)))

end
end MultiplicationBudget.PairCReal
