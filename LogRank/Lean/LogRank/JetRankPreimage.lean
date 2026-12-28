module

public import LogRank.JetRankRefit

/-! A later adjoint representation can be put in a span no larger than the original matrix list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {H I K L Y : Type} [Fintype H] [Fintype I] [Fintype K] [Fintype L]
  {U : Finset Y}

theorem listRank_transpose (A : Y → Matrix H I ℝ) :
    listRank (fun y => flat ((A y)ᵀ)) ≤ listRank (fun y => flat (A y)) :=
  listRank_reindex (Prod.swap : I × H → H × I) (fun y => flat (A y))

theorem listRank_post (A : Y → Matrix H I ℝ) (S : Matrix L I ℝ) :
    listRank (fun y => flat (A y * Sᵀ)) ≤ listRank (fun y => flat (A y)) := by
  have hh := (listRank_transpose (fun y => S * (A y)ᵀ)).trans
    ((listRank_matrix S (fun y => (A y)ᵀ)).trans (listRank_transpose A))
  simpa only [transpose_mul,transpose_transpose] using hh

theorem rank_preimage (A : Y → Matrix H I ℝ) (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ)
    (b : Y → K → ℝ) (he : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) :
    ∃ c : Y → K → ℝ,
      listRank c ≤ listRank (fun i => flat (A i)) ∧
      (∀ i ∈ U, c i ⬝ᵥ c i ≤ b i ⬝ᵥ b i) ∧
      ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ c i := by
  obtain ⟨M,hs,hm⟩ := Angle.projection Q
  have hc : Contractive (Q * M) := proj_contractive hs (by rw [← Matrix.mul_assoc,hm])
  let c (i : Y) := Mᵀ *ᵥ flat (A i * Sᵀ)
  have hh (i : Y) (hi : i ∈ U) : c i = (Q * M) *ᵥ b i := by
    unfold c
    rw [he i hi,mulVec_mulVec,← transpose_mul,hs]
  have ht : Qᵀ * (Q * M) = Qᵀ := by
    have ht := congrArg transpose hm
    rwa [transpose_mul,hs] at ht
  refine ⟨c,(listRank_mulVec Mᵀ (fun i => flat (A i * Sᵀ))).trans (listRank_post A S),?_,?_⟩
  · intro i hi
    rw [hh i hi]
    exact hc _
  intro i hi
  rw [he i hi,hh i hi,mulVec_mulVec,ht]

end LogRank.Jet
