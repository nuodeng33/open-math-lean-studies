module

public import AScalar.Forced

/-! MEAN-PAIR. A nonzero twelfth coefficient of the half-difference gives an honest monic partner. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section



def Frame.D (x : Frame) := x.T + C (x.γ/x.c)*x.H + C x.c⁻¹*x.q
def Frame.z (x : Frame) := x.s - x.γ/x.c

variable (x : Frame)

lemma Frame.T_center : Centered 12 x.T := mul_high x.hH _ _

lemma Frame.M_center : Centered 16 x.M := by
  have hy := hdY (hdF x.hH x.T_center x.hf x.s) x.a x.b
  exact hy.plus ((natDegree_add_le ..).trans_lt (max_lt
    ((natDegree_C_mul_le ..).trans_lt (x.T_center.cap.trans_lt (by decide)))
    (((oct_cap x.hH) _ x.hg).trans_lt (by decide))))

lemma Frame.D_center : Centered 12 x.D :=
  hdF x.hH x.T_center (cMul _ x.hq) _

lemma Frame.D_mod : x.D-x.T ∈ addRow E x.H := by
  rw [D,add_sub_right_comm,add_sub_cancel_left]
  exact (addRow E x.H).add_mem (cMul _ (newRow _ _)) (oldRow (cMul _ x.hq))

lemma Frame.T_mem : x.T ∈ addRow (addRow E x.H) x.D := by
  rw [sameRow x.D_mod]
  exact newRow _ _

lemma Frame.W_mem : x.W ∈ addRow (addRow E x.H) x.D :=
  (addRow _ _).add_mem (cMul _ x.T_mem) (oldRow x.hw)

lemma Frame.B_eq (hc : x.c ≠ 0) : x.B = C x.c*x.D := by
  rw [B,D,mul_add,mul_add,←mul_assoc _ _ x.H,←mul_assoc _ _ x.q,←map_mul,←map_mul,
    mul_div_cancel₀ _ hc,mul_inv_cancel₀ hc,map_one,one_mul]

lemma Frame.output_eq (hc : x.c ≠ 0) : x.output = scalar x.M x.D x.W (x.c^2) := by
  rw [output,x.B_eq hc,mul_pow,scalar,map_pow]

lemma Frame.fit :
    resR x.M x.D = 0 ∧ qa x.M x.D = x.a ∧ qb x.M x.D = x.b ∧
      FitsPair x.H x.M x.D x.d x.e x.z := by
  have hf := E.sub_mem x.hf (cMul x.c⁻¹ x.hq)
  apply fit_data x.hH x.M_center x.D_center (oct_thin x.hH x.D_mod) hf
  rw [show x.D+C x.z*x.H+(x.f-C x.c⁻¹*x.q) = x.F by
        rw [D,z,F,map_sub];ring,M,Y,add_sub_cancel_left]
  exact (addRow _ _).add_mem (cMul _ x.T_mem) (oldRow x.hg)

def Frame.Regular : Prop := x.c ≠ 0 ∧ x.s*x.c ≠ x.γ ∧ x.a ≠ x.d ∧ x.b ≠ x.e ∧
  residue x.H x.d x.e ≠ 0 ∧ residue x.H x.a x.b ≠ 0

lemma Frame.guarded_pair (h : x.Regular) : guarded x.M x.D ∧ x.W ∈ supplied x.M x.D := by
  obtain ⟨hc,hs,ha,hb,hl,hq⟩ := h
  have hz : x.z ≠ 0 := sub_ne_zero.mpr (fun he => hs ((eq_div_iff hc).mp he))
  obtain ⟨_,i,j,hfit⟩ := x.fit
  have hg := fit_guard hfit (by rwa [i]) (by rwa [j]) hz hl (by rwa [i,j])
  exact ⟨hg,by rw [(fit_space x.hH hfit hg.1).2];exact x.W_mem⟩

end
end MultiplicationBudget.AScalar
