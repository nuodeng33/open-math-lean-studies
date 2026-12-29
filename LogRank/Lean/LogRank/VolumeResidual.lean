module

public import LogRank.VolumeBound
public import LogRank.ProjectionTrace
public import LogRank.PolarTest

/-! A nuclear norm inequality for arbitrary real approximations. Orthogonal projection keeps the true rank in the error term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable [Fintype X] [Fintype Y]

theorem scale (Q : Matrix X X ℝ) (hq : Qᵀ = Q) (hi : Q*Q = Q) :
    mass Q = Q.rank := by
  rw [mass,hq,hi,OrthogonalBound.trace Q hi]

theorem rank_mass (M : Matrix X Y ℝ) (hr : M.rank ≤ r) :
    nuclear M ≤ √r*√(mass M) := by
  obtain ⟨U,hu,he⟩ := Angle.projection M
  have hi : M*U*(M*U) = M*U := by rw [← Matrix.mul_assoc,he]
  have hh := nuclear_charge (M*U) M
  rw [he,scale _ hu hi] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (mass_nn M)]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((rank_mul_le_left _ _).trans hr)) (mass_nn _))

theorem approximate (M N : Matrix X Y ℝ) (hr : M.rank ≤ r) (hs : N.rank ≤ q) :
    nuclear M ≤ √q*√(mass M)+√r*√(mass (M-N)) := by
  classical
  obtain ⟨U,hu,he⟩ := Angle.projection N
  let P := N*U
  let Q : Matrix X X ℝ := 1-P
  have hi : P*P = P := by unfold P;rw [← Matrix.mul_assoc,he]
  have hv : Pᵀ = P := hu
  have hq : Qᵀ = Q := by unfold Q;rw [transpose_sub,transpose_one,hv]
  have hj : Q*Q = Q := by
    unfold Q
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]
  have ht : mass (Q*M) ≤ mass (M-N) := by
    have h₀ : Q*N = 0 := by unfold Q P;rw [Matrix.sub_mul,Matrix.one_mul,he,sub_self]
    have hw := mass_drop (V := Q) (M-N)ᵀ (by rw [hq,hj,hj])
    rw [← mass_trans (Q*M),← mass_trans (M-N)]
    rw [← sub_zero (Q*M),← h₀,← Matrix.mul_sub,transpose_mul,hq]
    exact hw
  have hp : nuclear (P*M) ≤ √q*√(mass M) := by
    have h := nuclear_charge P M
    rw [scale P hv hi] at h
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (mass_nn _)]
    exact h.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((rank_mul_le_left _ _).trans hs)) (mass_nn _))
  have hq' := (rank_mass (Q*M) ((rank_mul_le_right _ _).trans hr)).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht) (sqrt_nonneg _))
  have ha := nuclear_add (P*M) (Q*M)
  rw [← Matrix.add_mul,show P+Q = 1 from add_sub_cancel ..,Matrix.one_mul] at ha
  exact ha.trans (add_le_add hp hq')

end LogRank.Volume
