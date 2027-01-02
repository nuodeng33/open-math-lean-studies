module

public import LogRank.Skylark
public import LogRank.JetRankFrame

/-! Compress both the test range and an arbitrary response into a common span. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


open Module

theorem span_two (A B : Matrix I I ℝ) :
    ∃ D : Matrix I I ℝ, Contractive D ∧ Dᵀ = D ∧
      Angle.mass D ≤ (A.rank:ℝ)+B.rank ∧ D*A = A ∧ D*B = B := by
  let S := Submodule.span ℝ (Set.range A.col)
  let T := Submodule.span ℝ (Set.range B.col)
  obtain ⟨D⟩ := Angle.frameOfSpace (S ⊔ T)
  refine ⟨D.op,dim_frame_short D,D.trans,?_,?_,?_⟩
  · rw [dim_frame_mass,← finrank_span_range_col,← finrank_span_range_col]
    have he : finrank ℝ ↥(S ⊔ T) ≤ finrank ℝ S + finrank ℝ T :=
      (Nat.le_add_right _ _).trans (Submodule.finrank_sup_add_finrank_inf_eq S T).le
    exact_mod_cast he
  · ext i j
    have h : A.col j ∈ S := Submodule.subset_span (Set.mem_range_self _)
    exact congrFun (D.fix (Submodule.mem_sup_left h)) i
  ext i j
  have h : B.col j ∈ T := Submodule.subset_span (Set.mem_range_self _)
  exact congrFun (D.fix (Submodule.mem_sup_right h)) i

theorem capture {A B : Matrix I I ℝ} (ha : PairBand.Ortho A)
    (hb : PairBand.Ortho B) (h : A*B = A) (T : Matrix I I ℝ) :
    ∃ C : Matrix I I ℝ, Contractive C ∧ B*C = C ∧ Angle.mass C ≤ 2*Angle.mass A ∧
      A*(Cᵀ*T*C) = A*T*B := by
  obtain ⟨D,hd,hs,hm,h₁,h₂⟩ := span_two A (A*T*B)ᵀ
  have hl := congrArg Matrix.transpose h₁
  rw [transpose_mul,hs,ha.symm] at hl
  have hr := congrArg Matrix.transpose h₂
  rw [transpose_mul,hs,transpose_transpose] at hr
  refine ⟨B*D,dim_compose hb.short hd,by rw [← Matrix.mul_assoc,hb.sq],?_,?_⟩
  · have hh : (A*T*B)ᵀ.rank ≤ A.rank := by
      rw [rank_transpose]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)
    rw [ha.mass,two_mul]
    exact (adv_mass_left hb.short D).trans (hm.trans (add_le_add le_rfl (Nat.cast_le.mpr hh)))
  rw [transpose_mul,hs,hb.symm,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← Matrix.mul_assoc A D,hl,h,hr]

end LogRank.Skylark
