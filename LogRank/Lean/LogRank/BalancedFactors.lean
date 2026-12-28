module

public import LogRank.GrowthProtocol
public import LogRank.TraceFactor

/-! Optimal square-root factorization of a rectangular matrix,
compressed to at most its real rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


theorem left_on_range (he : M * Mᵀ = P * P) (hr : P * R * P = P) :
    P * R * M = M := by
  let L := P * R * M - M
  have hu : L*Mᵀ = 0 := by
    unfold L
    rw [Matrix.sub_mul,Matrix.mul_assoc,he,← Matrix.mul_assoc,hr,sub_self]
  have hv : L * Lᵀ = 0 := by
    change L * (P * R * M - M)ᵀ = 0
    rw [transpose_sub,transpose_mul,Matrix.mul_sub,← Matrix.mul_assoc,hu,Matrix.zero_mul,sub_zero]
  have ht : Lᵀ = 0 := vanish (by rwa [transpose_transpose])
  exact sub_eq_zero.mp ((transpose_eq_zero.mp ht) : P * R * M - M = 0)

theorem factor_roots {P : Matrix I I ℝ} (hp : P.PosSemidef) (he : M * Mᵀ = P * P) :
    ∃ B : Matrix I I ℝ, ∃ C : Matrix I J ℝ, M = B * C ∧
      mass B = P.trace ∧ mass C = P.trace ∧ B.rank = M.rank := by
  classical
  obtain ⟨B,hb,hb'⟩ := root_exists hp
  obtain ⟨L,hl,hk,hcomm⟩ := inverse_range hp
  have h₁ := left_on_range he hk
  let C := B * L * M
  have ht : M = B * C := by
    unfold C
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hb',h₁]
  refine ⟨B,C,ht,?_,?_,?_⟩
  · rw [mass,sym hb,hb']
  · unfold C
    have hv : L * (P*P) * L = L * P := by
      rw [← Matrix.mul_assoc L,← hcomm,hk,hcomm]
    rw [mass,transpose_mul,transpose_mul,hl,sym hb,Matrix.mul_assoc,
      ← Matrix.mul_assoc M,he,← Matrix.mul_assoc,Matrix.mul_assoc B,
      ← Matrix.mul_assoc _ L B,Matrix.mul_assoc B,hv,Matrix.trace_mul_comm,← Matrix.mul_assoc,
      hb',← Matrix.mul_assoc,hk]
  apply le_antisymm _ ((congrArg Matrix.rank ht).le.trans (rank_mul_le_left _ _))
  have hbr : B.rank = P.rank := by
    simpa only [conjTranspose_eq_transpose_of_trivial,sym hb,hb'] using
      (rank_self_mul_conjTranspose B).symm
  have hpr : P.rank = (P*P).rank := by
    simpa only [conjTranspose_eq_transpose_of_trivial,sym hp] using
      (rank_self_mul_conjTranspose P).symm
  rw [hbr,hpr,← he]
  exact rank_mul_le_left _ _

theorem thin_factors {P : Matrix I I ℝ} (hp : P.PosSemidef) (he : M * Mᵀ = P * P) :
    ∃ n ≤ M.rank, ∃ B : Matrix I (Fin n) ℝ, ∃ C : Matrix (Fin n) J ℝ,
      M = B * C ∧ mass B = P.trace ∧ mass C ≤ P.trace := by
  classical
  obtain ⟨B,C,h,hb,hc,hr⟩ := factor_roots hp he
  obtain ⟨F⟩ := frameOfSpace Bᵀ.mulVecLin.range
  have hh : F.op * Bᵀ = Bᵀ := by
    ext i j
    have hv : Bᵀ.col j ∈ Bᵀ.mulVecLin.range := ⟨Pi.single j 1,mulVec_single_one _ _⟩
    exact congrFun (F.fix hv) i
  have hm : B * (F.B * F.Bᵀ) = B := by
    have hv := congrArg transpose hh
    rwa [transpose_mul,F.trans,transpose_transpose] at hv
  refine ⟨_,?_,B*F.B,F.Bᵀ*C,?_,?_,?_⟩
  · rw [finrank_range_mulVecLin,rank_transpose,hr]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc B,hm,h]
  · rw [mass,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc B F.B,hm]
    exact hb
  · rw [← mass_trans,transpose_mul,transpose_transpose,← hc,← mass_trans C]
    have hi : F.op * F.op = F.op := F.idem
    have hx := mass_drop (V := F.op) Cᵀ (by rw [F.trans,hi,hi])
    rw [mass,transpose_mul,F.trans,← Matrix.mul_assoc,Matrix.mul_assoc Cᵀ F.op,hi] at hx
    rw [mass,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Cᵀ F.B]
    exact hx

open scoped Classical in
def nuclear (M : Matrix I J ℝ) : ℝ :=
  (Classical.choose (root_exists (A := M*Mᵀ) (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose M))).trace

theorem nuclear_factors (M : Matrix I J ℝ) :
    ∃ n ≤ M.rank, ∃ B : Matrix I (Fin n) ℝ, ∃ C : Matrix (Fin n) J ℝ,
      M = B * C ∧ mass B = nuclear M ∧ mass C ≤ nuclear M := by
  classical
  have hp : (M*Mᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose M
  have he := Classical.choose_spec (root_exists hp)
  exact thin_factors he.1 he.2.symm

end LogRank.Angle
