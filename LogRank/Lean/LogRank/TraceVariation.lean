module

public import LogRank.RootVariation

/-! A trace estimate for the full difference, with no
eigenvalue threshold. The bound uses any real factorization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real

theorem pair_trace (A U V : Matrix I I ℝ) :
    (A * (U*Vᵀ)).trace = ∑ i, V.col i ⬝ᵥ A *ᵥ U.col i := by
  rw [trace_mul_cycle']
  rw [← Matrix.mul_assoc]
  simp only [Matrix.trace,diag_apply,Matrix.mul_assoc]
  rfl

theorem wedge {a b z : I → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hle : ∀ i, b i ≤ a i)
    (hc : ∀ i, |z i| ≤ 3*(√(a i + b i)*√(a i - b i))) :
    (∑ i, z i)^2 ≤ 9*((∑ i, a i)^2 - (∑ i, b i)^2) := by
  have hu := (abs_sum_le_sum_abs z univ).trans (sum_le_sum fun i _ => hc i)
  rw [← mul_sum] at hu
  have hp (i) := add_nonneg (ha i) (hb i)
  have hq (i) := sub_nonneg.mpr (hle i)
  have h := pow_le_pow_left₀ (abs_nonneg _) (hu.trans
    (mul_le_mul_of_nonneg_left (sum_sqrt_mul_sqrt_le univ hp hq) (by norm_num))) 2
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt (sum_nonneg fun i _ => hp i),
    sq_sqrt (sum_nonneg fun i _ => hq i),sum_add_distrib,sum_sub_distrib] at h
  linarith only [h]

theorem trace_gap (hb : B.PosSemidef) (hc : C.PosSemidef) (hd : short D)
    (hh : C*C = H) (hp : P.PosSemidef) (he : (H*B)ᵀ * (H*B) = P*P) :
    (D * (B*H - C*B*C)).trace^2 ≤ 9*(P.trace^2 - (B*H).trace^2) := by
  have ht : Hᵀ = H := by rw [← hh,transpose_mul,sym hc]
  obtain ⟨V,s,hv,hs,hu,hm⟩ := split_axes hb hp he
  have h₁ : B*H = V*(H*V)ᵀ := by
    rw [transpose_mul,ht,← Matrix.mul_assoc,hv]
  have h₂ : C*B*C = C*V*(C*V)ᵀ := by
    rw [transpose_mul,sym hc,Matrix.mul_assoc C V,← Matrix.mul_assoc V,hv,Matrix.mul_assoc]
  have h₃ : (B*H).trace = ∑ i, V.col i ⬝ᵥ H *ᵥ V.col i := by
    rw [trace_mul_comm,← hv,trace_mul_cycle']
    simp only [Matrix.trace,diag_apply]
    rfl
  have hg (i) : 0 ≤ V.col i ⬝ᵥ H *ᵥ V.col i := by
    rw [← hh,← mulVec_mulVec,adj hc]
    exact nn _
  have hk (i) : V.col i ⬝ᵥ H *ᵥ V.col i ≤ s i * (V.col i ⬝ᵥ V.col i) := by
    apply le_of_sq_le_sq _ (mul_nonneg (hs i) (nn _))
    apply (cs _ _).trans
    rw [hu]
    exact le_of_eq (by ring)
  rw [h₃,← hm,h₁,h₂,Matrix.mul_sub,trace_sub,pair_trace,pair_trace,← sum_sub_distrib]
  simp only [act]
  exact wedge (fun i => mul_nonneg (hs i) (nn _)) hg hk
    (fun i => mismatch hc hh hd (hu i) (hs i))

theorem factor_gap (hb : B.PosSemidef) (hc : C.PosSemidef) (hd : short D)
    (hh : C*C=H) (X Y : Matrix J I ℝ) (hf : H*B = Xᵀ*Y) :
    (D * (B*H-C*B*C)).trace^2 ≤ 9*(mass X*mass Y - (B*H).trace^2) := by
  classical
  have hn : ((H*B)ᵀ*(H*B)).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (H*B)
  obtain ⟨P,hp,he⟩ := root_exists hn
  exact (trace_gap hb hc hd hh hp he.symm).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub (charge hp he.symm X Y hf) le_rfl)
      (by norm_num))

end LogRank.Angle
