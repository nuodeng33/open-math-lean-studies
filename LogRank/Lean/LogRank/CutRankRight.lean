module

public import LogRank.JetRankFree
public import LogRank.SquareSlotMass

/-! Right truncation with an exact decomposition of all left-hand Gram tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Matrix Moment
variable {H I J K : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    {m : ℕ} {δ : ℝ}

omit [Fintype H] in
theorem cut_rank_step (A : Matrix H I ℝ) (u : I → ℝ) (hu : u ⬝ᵥ u = 1) :
    let B := A - vecMulVec (A *ᵥ u) u
    A * Aᵀ = vecMulVec (A *ᵥ u) (A *ᵥ u) + B * Bᵀ := by
  dsimp only
  rw [transpose_sub,transpose_vecMulVec,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    vecMulVec_mul_vecMulVec,hu,one_smul,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
  abel

private def cutCons (v : H → ℝ) (B : Matrix H (Fin m) ℝ) : Matrix H (Fin (m+1)) ℝ :=
  Matrix.of fun i => Fin.cons (v i) (B i)

omit [Fintype H] in
private theorem cut_cons_gram (v : H → ℝ) (B : Matrix H (Fin m) ℝ) :
    cutCons v B * (cutCons v B)ᵀ = vecMulVec v v + B * Bᵀ := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [transpose_apply,cutCons,of_apply,Fin.cons_zero,Fin.cons_succ,
    Matrix.add_apply,vecMulVec_apply,Matrix.mul_apply]

private theorem cut_direction (A : Matrix H I ℝ) (hδ : 0 ≤ δ)
    (h : ¬ Square.Cost A δ) : ∃ u : I → ℝ, u ⬝ᵥ u = 1 ∧ δ < test A u := by
  have hn : ¬ opLE A (Real.sqrt δ) := by
    intro he
    rw [opLE,Real.sq_sqrt hδ] at he
    exact h he
  obtain ⟨s,u,hs,hu,hv,_⟩ := top_direction hn
  refine ⟨u,hu,?_⟩
  rw [test_cov,hv,dotProduct_smul,smul_eq_mul,hu,mul_one]
  exact (Real.sq_sqrt hδ).symm.trans_lt (pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by decide))

theorem cut_rank_gram (A : Matrix H I ℝ) (hδ : 0 ≤ δ)
    (hA : Angle.mass A ≤ (m:ℝ) * δ) :
    ∃ B : Matrix H (Fin m) ℝ, ∃ T : Matrix H I ℝ,
      A * Aᵀ = B * Bᵀ + T * Tᵀ ∧ Square.Cost T δ := by
  induction m generalizing A with
  | zero =>
    refine ⟨0,A,by simp, (Square.mass_cost A).weaken ?_⟩
    simpa only [Nat.cast_zero,zero_mul] using hA.trans (by simp [hδ] : ((0:ℕ):ℝ) * δ ≤ δ)
  | succ m ih =>
    by_cases hc : Square.Cost A δ
    · exact ⟨0,A,by simp,hc⟩
    obtain ⟨u,hu,hg⟩ := cut_direction A hδ hc
    let W := A - vecMulVec (A *ᵥ u) u
    have he : A * Aᵀ = vecMulVec (A *ᵥ u) (A *ᵥ u) + W * Wᵀ := cut_rank_step A u hu
    have hm : Angle.mass A = test A u + Angle.mass W := by
      rw [Angle.mass,he,trace_add,trace_vecMulVec]
      rfl
    have hw : Angle.mass W ≤ (m:ℝ) * δ := by
      rw [Nat.cast_succ,add_mul,one_mul] at hA
      linarith only [hA,hm,hg]
    obtain ⟨B,T,hB,hT⟩ := ih W hw
    exact ⟨cutCons (A *ᵥ u) B,T,by rw [he,hB,cut_cons_gram,add_assoc],hT⟩

theorem cut_rank_right (A : Matrix H I ℝ) (hm : 0 < m) (hA : Angle.mass A ≤ 1) :
    ∃ B : Matrix H (Fin m) ℝ, ∃ T : Matrix H I ℝ,
      A * Aᵀ = B * Bᵀ + T * Tᵀ ∧ Angle.mass B ≤ 1 ∧ Square.Cost T (m:ℝ)⁻¹ := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨B,T,hg,hT⟩ := cut_rank_gram (m := m) A (inv_nonneg.mpr hp.le)
    (hA.trans_eq (mul_inv_cancel₀ hp.ne').symm)
  refine ⟨B,T,hg,?_,hT⟩
  rw [Angle.mass,hg,trace_add] at hA
  exact (le_add_of_nonneg_right (Angle.mass_nn T)).trans hA

end LogRank.Jet
