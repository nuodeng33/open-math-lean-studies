module

public import LogRank.LinearMask

/-! An orthogonal projection stored in its true dimension.
The row lengths are the leverage scores of the subspace. -/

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
abbrev Functions (X : Type) := Submodule ℝ (X → ℝ)
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}

theorem basis_matrix (V : Functions X) :
    ∃ M : Matrix X (Fin (finrank ℝ V)) ℝ, LinearMap.range M.mulVecLin = V := by
  let b := finBasis ℝ V
  let M : Matrix X (Fin (finrank ℝ V)) ℝ := Matrix.of fun i j => (b j).val i
  refine ⟨M,?_⟩
  have hh := Submodule.map_span V.subtype (Set.range b)
  rw [b.span_eq,Submodule.map_subtype_top,← Set.range_comp] at hh
  rw [Matrix.range_mulVecLin]
  exact hh.symm

structure Frame (V : Functions X) where
  B : Matrix X (Fin (finrank ℝ V)) ℝ
  image : LinearMap.range (B*Bᵀ).mulVecLin = V
  idem : B * Bᵀ * (B * Bᵀ) = B * Bᵀ

theorem frameOfSpace (V : Functions X) : Nonempty (Frame V) := by
  classical
  obtain ⟨M,hm⟩ := basis_matrix V
  obtain ⟨U,hs,he⟩ := projection M
  have hh : (U*Uᵀ).PosSemidef := by
    simpa only [transpose_transpose] using transpose_pos Uᵀ
  obtain ⟨R,hr,hr'⟩ := root_exists hh
  have hu : M * R * (M * R)ᵀ = M * U := by
    rw [transpose_mul,sym hr,← Matrix.mul_assoc,Matrix.mul_assoc M,hr',
      ← Matrix.mul_assoc,Matrix.mul_assoc (M*U),← transpose_mul,hs,← Matrix.mul_assoc,he]
  refine ⟨⟨M * R,?_,?_⟩⟩
  · rw [hu]
    apply le_antisymm
    · intro v hv
      obtain ⟨w,rfl⟩ := hv
      apply hm.le
      exact ⟨U *ᵥ w,by rw [mulVecLin_apply,mulVec_mulVec];rfl⟩
    apply hm.ge.trans
    rintro v ⟨w,rfl⟩
    exact ⟨M *ᵥ w,by rw [mulVecLin_apply,mulVec_mulVec,he];rfl⟩
  rw [hu,← Matrix.mul_assoc,he]

def Frame.op (F : Frame V₀) := F.B * F.Bᵀ
def Frame.lev (F : Frame V₀) (i : X) := F.B i ⬝ᵥ F.B i

theorem Frame.nonneg (F : Frame V₀) (i : X) : 0 ≤ F.lev i := nn _

theorem Frame.trans (F : Frame V₀) : F.opᵀ = F.op := by
  rw [op,transpose_mul,transpose_transpose]

theorem Frame.sum (F : Frame V₀) : ∑ i, F.lev i = (finrank ℝ V₀:ℝ) := by
  have h := OrthogonalBound.trace _ F.idem
  rw [← Matrix.finrank_range_mulVecLin,F.image] at h
  exact h

theorem Frame.member (F : Frame V₀) (i : X) : F.op.col i ∈ V₀ := by
  classical
  exact F.image.le ⟨Pi.single i 1,mulVec_single_one _ _⟩

theorem Frame.len (F : Frame V₀) (i : X) :
    F.op.col i ⬝ᵥ F.op.col i = F.lev i := by
  change (F.opᵀ * F.op) i i = _
  rw [F.trans,show F.op * F.op = F.op from F.idem]
  rfl

theorem Frame.fix (F : Frame V₀) {v : X → ℝ} (h : v ∈ V₀) :
    F.op *ᵥ v = v := by
  obtain ⟨w,rfl⟩ := F.image.ge h
  rw [mulVecLin_apply,mulVec_mulVec]
  exact congrArg (· *ᵥ w) F.idem

theorem Frame.bill (F : Frame V₀) {v : X → ℝ} (h : v ∈ V₀) :
    (F.Bᵀ *ᵥ v) ⬝ᵥ (F.Bᵀ *ᵥ v) = v ⬝ᵥ v := by
  rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose,mulVec_mulVec,
    show (F.B * F.Bᵀ) *ᵥ v = v from F.fix h]

theorem Frame.evaluate (F : Frame V₀) {v : X → ℝ} (h : v ∈ V₀) (x : X) :
    F.B x ⬝ᵥ (F.Bᵀ *ᵥ v) = v x := by
  have hh : F.B *ᵥ F.Bᵀ *ᵥ v = v := by rw [mulVec_mulVec]; exact F.fix h
  exact congrFun hh x

theorem Frame.eval_sq (F : Frame V₀) {v : X → ℝ} (h : v ∈ V₀) (x : X) :
    (v x)^2 ≤ F.lev x * (v ⬝ᵥ v) := by
  have hh := cs (F.B x) (F.Bᵀ *ᵥ v)
  rw [F.evaluate h,F.bill h] at hh
  exact hh

end LogRank.Angle
