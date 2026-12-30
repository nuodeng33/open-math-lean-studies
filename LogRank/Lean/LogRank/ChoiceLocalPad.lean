module

public import LogRank.ChoiceWeightCore
public import LogRank.SlotDualRobust
public import LogRank.ChoiceTreeSubcritical

/-! Retaining a subset of real mask rows charges precisely its density in the covariance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceLocal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle SlotEntropy PairLaw SlotMove SlotMix SlotVariance PairBlock ChoiceWeight
open scoped Kronecker
variable {D T : Type} {s j ℓ : ℕ} {M t ε p : ℝ}

/-- The sampled rows are used unchanged, with zero at every other index. -/
def pad (U : Finset X) (P : Matrix ↥U I ℝ) : Matrix X I ℝ :=
  Matrix.of fun x => if hx : x ∈ U then P ⟨x,hx⟩ else 0

variable [Fintype X] [Fintype I] {U : Finset X} {P : Matrix ↥U I ℝ}

omit [Fintype X] [Fintype I] in
theorem pad_apply (P : Matrix ↥U I ℝ) (x : X) :
    pad U P x = if hx : x ∈ U then P ⟨x,hx⟩ else 0 := rfl

omit [Fintype X] in
theorem pad_rank (P : Matrix ↥U I ℝ) : (pad U P).rank ≤ P.rank := by
  let A : Matrix X ↥U ℝ := Matrix.of fun i j => if i = j.val then 1 else 0
  have he : pad U P = A * P := by
    ext x i
    rw [Matrix.mul_apply]
    by_cases hx : x ∈ U
    · rw [sum_eq_single_of_mem (⟨x,hx⟩ : ↥U) (mem_univ _)]
      · simp [pad,hx,A]
      intro y _ hy
      simp [A,show x ≠ y.val from fun h => hy (Subtype.ext h.symm)]
    have hz (y : ↥U) : x ≠ y.val := fun h => hx (h.symm ▸ y.property)
    simp [pad,hx,A,hz]
  rw [he]
  exact rank_mul_le_right _ _

omit [Fintype X] in
theorem pad_cap (hp : ∀ i, P i ⬝ᵥ P i = 1) (x : X) :
    pad U P x ⬝ᵥ pad U P x ≤ 1 := by
  by_cases hx : x ∈ U
  · simpa [pad_apply,hx] using (hp (⟨x,hx⟩ : ↥U)).le
  simp [pad_apply,hx]

omit [Fintype I] in
theorem pad_density (hu : U.Nonempty) (P : Matrix ↥U I ℝ) :
    density (pad U P) = PairLaw.prob U • density P := by
  have hh : (U.card:ℝ) ≠ 0 := by exact_mod_cast hu.card_pos.ne'
  ext i j
  rw [density_entry,Matrix.smul_apply,smul_eq_mul,density_entry,as_sum,as_sum,
    Fintype.card_coe,PairLaw.prob]
  have he : ∑ x, pad U P x i * pad U P x j = ∑ x, P x i * P x j := by
    rw [← sum_subset (subset_univ U),← sum_attach U,attach_eq_univ]
    · exact sum_congr rfl fun x _ => by simp [pad,x.property]
    intro x _ hx
    simp [pad,hx]
  rw [he]
  field_simp

end LogRank.ChoiceLocal
