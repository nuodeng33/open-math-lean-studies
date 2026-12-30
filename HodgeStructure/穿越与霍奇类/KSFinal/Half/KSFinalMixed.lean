import KSFinalTransportLaw

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



def atom (a x : QMat) : QMat :=
  tr ℚ KSFull.C (a*x) • a - (2:ℚ) • (a*x*a)

def polarTerm (a b x : QMat) : QMat :=
  tr ℚ KSFull.C (a*x) • b + tr ℚ KSFull.C (b*x) • a -
    (2:ℚ) • (a*x*b + b*x*a)

theorem polarDiff (a b x : QMat) :
    (2:ℚ) • (atom a x - atom b x) = polarTerm (a+b) (a-b) x := by
  simp only [atom,polarTerm,add_mul,sub_mul,mul_sub,mul_add,map_add,map_sub,
    smul_add,smul_sub,add_smul,sub_smul,two_smul]
  abel

theorem polarScale (t : ℚ) (ht : t ≠ 0) (a b x : QMat) :
    polarTerm (t • a) (t⁻¹ • b) x = polarTerm a b x := by
  simp only [polarTerm,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,
    smul_smul,inv_mul_cancel₀ ht,mul_inv_cancel₀ ht,one_smul]
  rw [mul_comm t _,mul_assoc,mul_inv_cancel₀ ht,mul_one,
    mul_comm t⁻¹ _,mul_assoc,inv_mul_cancel₀ ht,mul_one]

theorem transported_pair (t : ℚ) (ht : t ≠ 0) (x : QMat) :
    atom (transport t north) x - atom (transport t south) x = atom north x - atom south x := by
  apply smul_right_injective QMat (by norm_num : (2:ℚ) ≠ 0)
  dsimp only
  rw [polarDiff,polarDiff,← map_add,← map_sub,← show plus = north + south from rfl,← show minus = north - south from rfl,
    (transport_directions t).1,(transport_directions t).2,polarScale _ ht]

theorem transport_atom (t : ℚ) (ht : t ≠ 0) (a x : QMat) :
    transport t (atom a x) = atom (transport t a) (transport t x) := by
  rw [atom,atom,map_sub,map_smul,map_smul,← transport_mul _ ht,
    ← transport_mul _ ht,transport_trace _ ht]

theorem response_sum (x : QMat) :
    table.response (tr ℚ KSFull.C) x =
      ∑ i, (table.ν i)⁻¹ • atom (table.E i) x := by
  have h1 : tr ℚ KSFull.C 1 = (32:ℕ) := by
    exact (Matrix.trace_one (n := KSFull.C) (R := ℚ)).trans (by norm_num [KSFull.C])
  have hv : tr ℚ KSFull.C 1 ≠ 0 := by rw [h1];norm_num
  rw [Family.response_raw _ _ hv,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [atom,smul_sub,smul_comm (2:ℚ),smul_smul _ (tr ℚ KSFull.C (table.E i * x))]

theorem transport_response (t : ℚ) (ht : t ≠ 0) (x : QMat) :
    transport t (table.response (tr ℚ KSFull.C) x) =
      table.response (tr ℚ KSFull.C) (transport t x) := by
  rw [response_sum,response_sum,map_sum]
  simp only [map_smul,transport_atom _ ht]
  conv_lhs => rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  have h (i : Fin 7) : transport t (table.E i.succ.succ) = table.E i.succ.succ := by
    apply transport_fixed t ht
    exact D_crossing _ (Fin.succ_ne_zero _) (by
      intro he
      exact (Fin.succ_ne_zero i) (Fin.succ_injective _ he))
  simp only [h,show table.ν 0=1 from rfl, show table.ν (Fin.succ 0) = -1 from rfl,
    inv_one,inv_neg,one_smul,neg_smul,← add_assoc,← sub_eq_add_neg]
  exact congrArg (· + _) (transported_pair t ht _)

theorem transport_read (t : ℚ) (ht : t ≠ 0) (x : QMat) :
    transport t (measure χ skew observedQ x) = measure χ skew observedQ (transport t x) := by
  have h1 : tr ℚ KSFull.C 1 = (32:ℕ) := by
    exact (Matrix.trace_one (n := KSFull.C) (R := ℚ)).trans (by norm_num [KSFull.C])
  have hv : tr ℚ KSFull.C 1 ≠ 0 := by rw [h1];norm_num
  rw [← packet_measured one_ne_zero,observe_packet table χ skew (compatible one_ne_zero) hv,
      mul_apply_eq_comp,mul_apply_eq_comp,transport_response _ ht,transport_H _ ht]

end Actual

end
end KSFinal
