module

public import AScalar.Frame

/-! MEAN-PAIR. Rows ten, nine and seven modulo the product space of the early quartics. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


lemma E_thin : E ≤ thin 0 := fun _ h => six_thin _ ((grow_E.cap _ h).trans (by decide))

lemma quart_thin (hf : f ∈ E) (a b : ℝ) : f * quart a b ∈ thin 0 := by
  have hf' : f.natDegree ≤ 4 := grow_E.cap _ hf
  refine thin_iff.mpr ⟨natDegree_mul_le.trans
    (Nat.add_le_add hf' (quart_center a b).cap),?_⟩
  rw [mul_quart]
  simp only [coeff_add,coeff_C_mul,coeff_mul_X_pow']
  norm_num [PairPrefix.E_cubic hf,coeff_eq_zero_of_natDegree_lt (hf'.trans_lt
    (by decide : 4 < 5)),coeff_eq_zero_of_natDegree_lt (hf'.trans_lt (by decide : 4 < 6))]

lemma oct_thin (hh : Centered 8 H) : addRow E H ≤ thin 0 := by
  apply extendRow _ E_thin
  exact thin_iff.mpr ⟨hh.cap,by rw [hh.center,mul_zero,zero_mul]⟩

def reduced (H : ℝ[X]) := stem (H.coeff 6) (H.coeff 5) (H.coeff 3)

lemma reduced_mod (hh : Centered 8 H) : H - reduced H ∈ E := by
  apply low_rows ((natDegree_sub_le ..).trans (max_le hh.cap (stem_center _ _ _).cap))
  all_goals norm_num [reduced,stem,coeff_X_pow,hh.center,hh.coeff]

lemma three_equal (h : p - q ∈ thin 0) :
    p.coeff 10 = q.coeff 10 ∧ p.coeff 9 = q.coeff 9 ∧ p.coeff 7 = q.coeff 7 := by
  obtain ⟨ha,hb⟩ := thin_iff.mp h
  rw [coeff_sub,mul_zero,zero_mul] at hb
  exact ⟨equal_rows (ha.trans_lt (by decide)),equal_rows (ha.trans_lt (by decide)),
    sub_eq_zero.mp hb⟩

lemma oct_rows (hh : Centered 8 H) (a b : ℝ) :
    (H*quart a b).coeff 10 = H.coeff 6+a ∧
    (H*quart a b).coeff 9 = H.coeff 5+b ∧
    (H*quart a b).coeff 7 = H.coeff 3+H.coeff 6*b+H.coeff 5*a := by
  have h := quart_thin (reduced_mod hh) a b
  rw [sub_mul] at h
  obtain ⟨i,j,k⟩ := three_equal h
  rw [i,j,k]
  exact stem_rows _ _ _ _ _

def entry (H : ℝ[X]) (d e z : ℝ) : Recipe := ⟨H.coeff 6,H.coeff 5,H.coeff 3,d,e,z⟩

lemma rows_fit (hh : Centered 8 H) (hd : D-H*quart d e ∈ thin 0)
    (hr : r-C z*(H*quart a b-D) ∈ thin 0) :
    (entry H d e z).Fits D r a b := by
  obtain ⟨i,j,k⟩ := three_equal hd
  obtain ⟨u,v,w⟩ := oct_rows hh d e
  obtain ⟨l,m,n⟩ := three_equal hr
  obtain ⟨s,t,p⟩ := oct_rows hh a b
  simp only [coeff_C_mul,coeff_sub,s,t,p] at l m n
  exact ⟨i.trans u,j.trans v,k.trans w,l,m,by
    simp only [entry,l,m,n,i,j,k,u,v,w];ring⟩

end
end MultiplicationBudget.AScalar
