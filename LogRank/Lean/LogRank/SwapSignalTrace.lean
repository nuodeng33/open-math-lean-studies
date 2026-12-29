module

public import LogRank.SwapSignalColumn

/-! An operator bound and positive trace comparison for arbitrary real tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapSignal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm BlockMoment SwapBasis SwapDual
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J]

def SmallMap (D : Matrix I J ℝ) (l : ℝ) :=
  ∀ u, (Dᵀ *ᵥ u) ⬝ᵥ (Dᵀ *ᵥ u) ≤ l * (u ⬝ᵥ u)

theorem SmallMap.mass_mul {D : Matrix I J ℝ} (h : SmallMap D l)
    [Fintype Z] (B : Matrix Z I ℝ) : mass (B*D) ≤ l * mass B := by
  rw [mass_sum,mass_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have he (j : J) : (B * D) i j = (Dᵀ *ᵥ B i) j := by rw [mulVec_transpose]; rfl
  simpa only [he,sq,dotProduct] using h (B i)

theorem SmallMap.bound {D : Matrix I J ℝ} (h : SmallMap D k)
    (M : Matrix I J ℝ) :
    (D * Mᵀ).trace ≤ √k * nuclear M := by
  obtain ⟨_,_,B,C,hm,hb,hc⟩ := nuclear_factors M
  have hv := trace_cauchy C (Bᵀ*D)
  rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,
    ← hm] at hv
  have hn : mass (Bᵀ*D) ≤ k * nuclear M :=
    (h.mass_mul Bᵀ).trans_eq (by rw [mass_trans B,hb])
  rw [← trace_transpose,transpose_mul,transpose_transpose]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (nuclear_nn _))
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact hv.trans ((mul_le_mul hc hn (mass_nn _) (nuclear_nn _)).trans_eq (by ring))

omit [Fintype J] in
theorem positive_trace {P Q : Matrix I I ℝ} (hp : P.PosSemidef) (hq : (Q-1).PosSemidef) :
    P.trace ≤ (Q*Pᵀ).trace := by
  obtain ⟨L,hl,he⟩ := root_exists hp
  obtain ⟨R,hr,hf⟩ := root_exists hq
  have hh := mass_nn (L * R)
  rw [mass,transpose_mul,sym hr,sym hl,Matrix.mul_assoc,← Matrix.mul_assoc R,
    hf,Matrix.trace_mul_comm,Matrix.mul_assoc,he,Matrix.sub_mul,Matrix.one_mul,trace_sub] at hh
  rw [sym hp]
  exact sub_nonneg.mp hh

end LogRank.SwapSignal
