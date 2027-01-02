module

public import LogRank.AurigaControl

/-! A masked output has a bounded preimage while the heavy distinguished input has small residual support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Auriga

open Real Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J L H D Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
    [Fintype D] [Fintype Z]
    {d h n N : ℕ} {a t κ τ U V W : ℝ}

variable {p ρ k : I → ℝ} {side : I → Prop} {B C : ℝ}
    {A : Matrix I (I × J) ℝ}

theorem mask_eq (S F : Finset I) (A : Matrix I (I × J) ℝ) :
    Thermo.mask S F A = diagonal (PairLaw.ind S) * A *
      kronecker (diagonal (PairLaw.ind F)) (1 : Matrix J J ℝ) := by
  apply Exchange.triple_ext
  intro x y z
  conv_rhs => rw [← mulVec_mulVec,kron_tens,one_mulVec,← mulVec_mulVec]
  have hv : diagonal (PairLaw.ind F) *ᵥ x = fun i => PairLaw.ind F i * x i := by
    funext i
    rw [mulVec_diagonal]
  rw [hv]
  simp only [dotProduct,mulVec_diagonal]
  simp only [Thermo.mask,mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.of_apply,PairLaw.ind,Moment.tens,Finset.mul_sum]
  refine sum_congr rfl fun o _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases ho : o ∈ S <;> by_cases hi : i ∈ F <;> simp [ho,hi]

theorem diag_gram (p : I → ℝ) :
    diagonal p * (diagonal p)ᵀ = diagonal (fun i => p i ^ 2) := by
  simp only [diagonal_transpose,diagonal_mul_diagonal,sq]

theorem mask_input (hb : 0 ≤ B) (F : Finset I) (hh : ∀ i ∈ F, p i ^ 2 ≤ B) :
    Cost ((diagonal (PairLaw.ind F))ᵀ * diagonal p) B := by
  rw [diagonal_transpose,← sq_sqrt hb]
  apply RateGram.left (diag_gram _)
  intro i
  rw [sq_sqrt hb]
  by_cases hi : i ∈ F
  · simpa [PairLaw.ind,hi] using hh i hi
  simpa [PairLaw.ind,hi] using hb

theorem mask_output (hc : 0 ≤ C) (S : Finset I)
    (hh : ∀ i ∈ S, 1 ≤ C * p i ^ 2) :
    ∃ D : Matrix I I ℝ, (diagonal (PairLaw.ind S))ᵀ = diagonal p * D ∧ Cost D C := by
  rw [diagonal_transpose,← sq_sqrt hc]
  apply RateGram.lift (diag_gram _) (fun i => sq_nonneg _)
  intro i
  rw [sq_sqrt hc]
  by_cases hi : i ∈ S
  · simpa [PairLaw.ind,hi] using hh i hi
  simpa [PairLaw.ind,hi] using mul_nonneg hc (sq_nonneg (p i))

theorem half [DecidableEq I] {y : ℝ} (h : ChainBound (diagonal p) A y)
    (hp : Control side p ρ k) (ha : 0 < a) (ha' : a ≤ 1)
    (S F : Finset I) (hu : ∀ i ∈ S, side i)
    (hs : ∀ i ∈ S, ρ i < a) (hf : ∀ i ∈ F, a ≤ k i) :
    Cost (Exchange.turn (Thermo.mask S F A)) ((2^8*y*a)^2) := by
  obtain ⟨B,C,hb,hc,he,hi,ho⟩ := hp a ha ha'
  obtain ⟨D,hD,h₀⟩ := mask_output hc S (fun i hv => ho i (hu i hv) (hs i hv))
  have hm := mask_input hb F (fun i hv => hi i (hf i hv))
  have hu' : diagonal p =
      @diagonal I ℝ (fun x y => Classical.propDecidable (x = y)) _ p := by
    ext i j
    by_cases hh : i = j <;> simp [hh]
  rw [hu'] at h
  rw [mask_eq]
  apply (h.turn hD hm h₀ hb).weaken
  calc
    _ = B*C*y^2 := by ring
    _ ≤ 2^16*a^2*y^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = _ := by ring

end LogRank.Auriga
