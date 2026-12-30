module

public import LogRank.MatrixShrink
public import LogRank.SubspaceFrame

/-! Restrict one dictionary block to the projected minimum-norm lifts of
the targets. The same restriction works on the entire target space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Matrix Angle Compression
open scoped Classical

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

private theorem refit (C : Matrix X J ℝ) :
    ∃ T : Matrix J X ℝ, ∀ v : J → ℝ,
      C *ᵥ (T *ᵥ (C *ᵥ v)) = C *ᵥ v ∧ en (T *ᵥ (C *ᵥ v)) ≤ en v := by
  obtain ⟨U,hu,he⟩ := Angle.projection Cᵀ
  have ht := congrArg Matrix.transpose he
  simp only [transpose_mul,transpose_transpose] at ht
  have hs : (Uᵀ*C)ᵀ = Uᵀ*C := by
    rw [transpose_mul,transpose_transpose,← hu,transpose_mul,transpose_transpose]
  have hi : Uᵀ*C*(Uᵀ*C) = Uᵀ*C := by rw [Matrix.mul_assoc,ht]
  refine ⟨Uᵀ,fun v => ?_⟩
  rw [mulVec_mulVec v,mulVec_mulVec,ht]
  refine ⟨rfl,?_⟩
  have hk : en ((Uᵀ*C) *ᵥ v) = v ⬝ᵥ ((Uᵀ*C) *ᵥ v) := by
    unfold en
    rw [adjoint,hs,mulVec_mulVec,hi,dotProduct_comm]
  have hh := en_nn (v-(Uᵀ*C) *ᵥ v)
  rw [en_sub,← hk] at hh
  linarith only [hh]

private theorem joint_energy (w : J ⊕ I → ℝ) :
    en w = en (w ∘ Sum.inl) + en (w ∘ Sum.inr) := by
  rw [en_sum,Fintype.sum_sum_type,en_sum,en_sum]
  rfl

theorem mass_proj (H : Matrix X I ℝ) {P : Matrix I I ℝ}
    (hp : Pᵀ = P) (he : P*P = P) :
    mass (H*P)^2 ≤ (P.rank:ℝ) * mass (H*Hᵀ) := by
  have hm : mass P = (P.rank:ℝ) := by rw [mass,hp,he,OrthogonalBound.trace P he]
  have hl : mass (H*P) = (P*(Hᵀ*H)ᵀ).trace := by
    rw [mass,transpose_mul,hp,← Matrix.mul_assoc,Matrix.mul_assoc H P P,he,
      transpose_mul,transpose_transpose,Matrix.mul_assoc H P Hᵀ,trace_mul_comm H (P*Hᵀ),
      Matrix.mul_assoc]
  have hh : mass (Hᵀ*H) = mass (H*Hᵀ) := by
    rw [mass,mass,transpose_mul,transpose_mul,transpose_transpose,
      Matrix.mul_assoc,trace_mul_comm Hᵀ]
    simp only [Matrix.mul_assoc]
  rw [hl,← hm,← hh]
  exact trace_cauchy _ _

theorem compress_projected (A : Matrix X J ℝ) (H : Matrix X I ℝ) (M : Matrix X Y ℝ) :
    ∃ P : Matrix I I ℝ, Pᵀ = P ∧ P*P = P ∧ P.rank ≤ M.rank ∧
      LinearMap.range (H*P).mulVecLin ≤ LinearMap.range M.mulVecLin ⊔ LinearMap.range A.mulVecLin ∧
      ∀ (f : X → ℝ), f ∈ LinearMap.range M.mulVecLin →
        ∀ (a : J → ℝ) (b : I → ℝ), A *ᵥ a + H *ᵥ b = f →
          ∃ (c : J → ℝ) (d : I → ℝ), A *ᵥ c + (H*P) *ᵥ d = f ∧ en c + en d ≤ en a + en b := by
  let C := Matrix.fromCols A H
  obtain ⟨T,ht⟩ := refit C
  let V : Matrix I Y ℝ := (T*M).submatrix Sum.inr id
  let S := LinearMap.range M.mulVecLin ⊔ LinearMap.range A.mulVecLin
  let W := LinearMap.range V.mulVecLin ⊓ S.comap H.mulVecLin
  obtain ⟨P⟩ := Angle.frameOfSpace W
  have hv : V.rank ≤ M.rank :=
    (rank_submatrix_le _ _ _).trans (rank_mul_le_right T M)
  have hr : P.op.rank ≤ V.rank := by
    rw [← finrank_range_mulVecLin,← finrank_range_mulVecLin V,Angle.Frame.op,P.image]
    exact Submodule.finrank_mono inf_le_left
  refine ⟨P.op,P.trans,P.idem,hr.trans hv,?_,?_⟩
  · rintro _ ⟨w,rfl⟩
    have hp : P.op *ᵥ w ∈ W := P.image.le ⟨w,rfl⟩
    rw [mulVecLin_apply,← mulVec_mulVec]
    exact hp.2
  rintro _ ⟨w,rfl⟩ a b hw
  change A *ᵥ a + H *ᵥ b = M *ᵥ w at hw
  let z := Sum.elim a b
  have hz : C *ᵥ z = M *ᵥ w := by
    rw [← hw,show C = Matrix.fromCols A H from rfl,fromCols_mulVec]
    rfl
  obtain ⟨hf,hn⟩ := ht z
  rw [hz,mulVec_mulVec] at hn
  rw [hz,mulVec_mulVec w] at hf
  let t := (T*M) *ᵥ w
  have hs : A *ᵥ (t ∘ Sum.inl) + H *ᵥ (t ∘ Sum.inr) = M *ᵥ w :=
    (Matrix.fromCols_mulVec A H t).symm.trans hf
  have hm : t ∘ Sum.inr ∈ W := by
    refine ⟨⟨w,rfl⟩,?_⟩
    change H *ᵥ (t ∘ Sum.inr) ∈ S
    rw [eq_sub_of_add_eq' hs]
    exact S.sub_mem (Submodule.mem_sup_left ⟨w,rfl⟩)
      (Submodule.mem_sup_right ⟨t ∘ Sum.inl,rfl⟩)
  refine ⟨t ∘ Sum.inl,t ∘ Sum.inr,?_,?_⟩
  · rw [← mulVec_mulVec,P.fix hm]
    exact hs
  rw [joint_energy,joint_energy z] at hn
  exact hn

theorem compress (A : Matrix X J ℝ) (H : Matrix X I ℝ) (M : Matrix X Y ℝ) :
    ∃ L : Matrix X I ℝ, L.rank ≤ M.rank ∧ (Angle.mass L)^2 ≤ (M.rank:ℝ)*Angle.mass (H*Hᵀ) ∧
      ∀ (f : X → ℝ), f ∈ LinearMap.range M.mulVecLin →
        ∀ (a : J → ℝ) (b : I → ℝ), A *ᵥ a + H *ᵥ b = f →
          ∃ (c : J → ℝ) (d : I → ℝ), A *ᵥ c + L *ᵥ d = f ∧ en c + en d ≤ en a + en b := by
  obtain ⟨P,hp,he,hr,_,hf⟩ := compress_projected A H M
  exact ⟨H*P,(rank_mul_le_right _ _).trans hr,(mass_proj H hp he).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (mass_nn _)),hf⟩

end LogRank.Vineyard
