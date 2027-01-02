import PoleRankExtract

namespace PoleRank
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def small (S : Set (ι → ℤ)) (x : ι → ℝ) (H e : ℝ) : Prop :=
  ∀ z ∈ S, (∀ i, |(z i : ℝ)| ≤ H) ∧ |row z ⬝ᵥ x| ≤ e

theorem correct (S : Set (ι → ℤ)) (x : ι → ℝ) (H e : ℝ)
    (hH : 1 ≤ H) (he : 0 ≤ e) (hs : small S x H e) :
    ∃ y : ι → ℝ, (∀ z ∈ S, row z ⬝ᵥ y = 0) ∧
      ∀ i, |x i - y i| ≤ ((Fintype.card ι).factorial : ℝ) *
        (H^(Fintype.card ι - 1) * e) := by
  obtain ⟨I, M, hM, hswap⟩ := select S
  let A := realM M
  let b := fun i => if i ∈ I then (A *ᵥ x) i else 0
  have hn := gap_ne A (gap hM.1)
  have hb : ∀ i ∈ I, b i = (A *ᵥ x) i := fun i hi => ite_eq_left hi
  refine ⟨x - A.det⁻¹ • A.cramer b, ?_, ?_⟩
  · intro z hz
    exact left_test A I _ _ hn (fun i hi => swap M z i (hswap z hz i hi))
      (cancel A I x b hn hb)
  · refine cancelBound A b x H e ?_ ?_ (gap hM.1)
    · intro i j
      change |(M i j : ℝ)| ≤ H
      by_cases hi : i ∈ I
      · exact (hs _ (hM.2.1 i hi)).1 j
      rw [hM.2.2 i hi, Matrix.one_apply]
      split
      · simpa using hH
      · simpa using (le_trans zero_le_one hH : 0 ≤ H)
    · intro i
      by_cases hi : i ∈ I
      · rw [hb i hi]
        exact (hs _ (hM.2.1 i hi)).2
      · rw [show b i = 0 from ite_eq_right hi, abs_zero]
        exact he

end PoleRank
