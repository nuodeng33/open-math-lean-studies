module

public import LogRank.SieveExact

/-! Choose row signs after the probe so the squared cost is no larger than the diagonal contribution. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



private theorem flip {I : Type} [Fintype I] (x y : I → ℝ) :
    ∃ a : ℝ, a^2 = 1 ∧ en (a • y + x) ≤ en y + en x := by
  have he : en (y+x) + en (-y+x) = 2*(en y+en x) := by
    simp only [en,add_dotProduct,dotProduct_add,neg_dotProduct,dotProduct_neg]
    ring
  rcases le_or_gt (en (y+x)) (en y+en x) with h|h
  · exact ⟨1,by norm_num,by simpa using h⟩
  exact ⟨-1,by norm_num,by rw [neg_smul,one_smul];linarith only [he,h]⟩

omit [Fintype H] in
private theorem balance (X : H → J → ℝ) (s : Finset H) :
    ∃ a : H → ℝ, (∀ i, a i ^2 = 1) ∧ en (∑ i ∈ s, a i • X i) ≤ ∑ i ∈ s, en (X i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp,by simp [en]⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,hx⟩ := ih
    obtain ⟨b,hb,he⟩ := flip (∑ j ∈ s, a j • X j) (X i)
    refine ⟨Function.update a i b,fun j => ?_,?_⟩
    · by_cases hj : j = i
      · simpa [hj] using hb
      · rw [Function.update_of_ne hj]
        exact ha j
    · rw [sum_insert hi,sum_insert hi,Function.update_self]
      have hu : (∑ j ∈ s, Function.update a i b j • X j) = ∑ j ∈ s, a j • X j :=
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (show j ≠ i from
          fun hh => hi (hh ▸ hj))]
      rw [hu]
      exact he.trans (add_le_add le_rfl hx)

theorem signs (R : Matrix H J ℝ) (q : H → ℝ) {p : ℝ}
    (hq : ∀ i, (q i)^2 ≤ p) (hp : 0 ≤ p) (hR : LogRank.Angle.mass R ≤ 1) :
    ∃ a : H → ℝ, (∀ i, a i^2 = 1) ∧
      (∑ j, (∑ i, (a i*q i)*R i j)^2) ≤ p := by
  obtain ⟨a,ha,hx⟩ := balance (fun i => q i • R i) univ
  refine ⟨a,ha,?_⟩
  simp only [en_sum,Finset.sum_apply, Pi.smul_apply,smul_eq_mul,← mul_assoc] at hx
  apply hx.trans
  apply le_trans _ (mul_le_of_le_one_right hp hR)
  rw [LogRank.Angle.mass_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hq i) (sq_nonneg _)

end LogRank.Sieve
