module

public import AHistory.Half

/-! Matching the same octic on the two short remainders. This includes dependent seventh and eighth rows. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma Tower.adjust (t : Tower V b H) (S : ℝ[X]) (hs : S-H ∈ E₂ b)
    (hd : D ∈ mid b H) : ∃ L : ℝ[X], (D-S*L).natDegree ≤ 6 := by
  obtain ⟨A,hA,low⟩ := hd
  have he : D-S*A ∈ ABCCommon.thin b := by
    rw [show D-S*A = (D-H*A)-(S-H)*A by ring]
    exact (ABCCommon.thin b).sub_mem low (thin_mul hs hA)
  let r := (D-S*A).coeff 8
  refine ⟨A+C r,?_⟩
  rw [mul_add,mul_comm S (C r),← smul_eq_C_mul,← sub_sub]
  exact thin_lower (t.change hs) he

lemma quartic_quotient (hs : H.Monic) (dh : H.natDegree = 8)
    (hd : D.Monic) (dd : D.natDegree = 12) (low : (D-H*f).natDegree ≤ 6) :
    f.Monic ∧ f.natDegree = 4 := by
  obtain ⟨hm,he⟩ := high_move hd (show (D-H*f).natDegree < D.natDegree by omega)
  have hf : f ≠ 0 := by intro hz;apply hm.ne_zero;rw [hz,mul_zero]
  rw [natDegree_mul hs.ne_zero hf] at he
  rw [Monic.def,leadingCoeff_mul,hs.leadingCoeff,one_mul] at hm
  exact ⟨hm,by omega⟩

theorem Tower.second (t : Tower V b H) (hm : M.Monic) (hd : D.Monic)
    (em : M.natDegree = 16) (ed : D.natDegree = 12)
    (hM : M ∈ upper b H) (hD : D ∈ upper b H) : Second M D := by
  have hs : (H^2).natDegree = 16 := by rw [natDegree_pow,t.degree]
  have h₁ := high_rep t.mid_cap hM (by omega) hm (t.monic.pow 2)
  have h₂ := cut t.mid_cap (by omega) hD (by omega)
  obtain ⟨R,tR,hR,rM⟩ := t.half h₁
  obtain ⟨S,tS,hS,sM⟩ := tR.shift rM
  have sH : S-H ∈ E₂ b := by simpa using (E₂ b).add_mem hS hR
  obtain ⟨L,lo⟩ := t.adjust _ sH h₂
  obtain ⟨mL,dL⟩ := quartic_quotient tS.monic tS.degree hd ed lo
  exact ⟨S,L,tS.monic,tS.degree,mL,dL,sM,lo⟩

end
end MultiplicationBudget.ABCCommon
