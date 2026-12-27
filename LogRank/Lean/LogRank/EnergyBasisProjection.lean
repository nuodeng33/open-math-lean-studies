module

public import LogRank.Criteria
public import LogRank.RowCodes

/-! A greedy rank-one approximation of a real matrix product. The
right factor loses squared energy whenever a row of the product has
large squared norm. The argument needs no spectral decomposition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Energy

variable {X Y Z : Type} [Fintype Y] [Fintype Z]

def total (V : Matrix Z Y ℝ) : ℝ := ∑ y, ∑ z, (V z y)^2

theorem total_nonneg (V : Matrix Z Y ℝ) : 0 ≤ total V :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype Y] in
/-- Coefficients of the orthogonal projection onto the chosen row.
The zero row is treated without division. -/
theorem coefficients (V : Matrix Z Y ℝ) (u : Z → ℝ) :
    ∃ p : Y → ℝ, ∀ y, (∑ z, (u z)^2) * p y = ∑ z, u z * V z y := by
  by_cases h : ∑ z, (u z)^2 = 0
  · have hz (i : Z) : u i = 0 := by
      have hi : (u i)^2 ≤ ∑ z, (u z)^2 :=
        Finset.single_le_sum (f := fun z => (u z)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp (le_antisymm (hi.trans_eq h) (sq_nonneg _))
    exact ⟨0,fun y => by simp [hz]⟩
  exact ⟨fun y => (∑ z, u z * V z y) / (∑ z, (u z)^2),fun _ => mul_div_cancel₀ _ h⟩

theorem projection_one (u v : Z → ℝ) (p : ℝ)
    (hp : (∑ z, (u z)^2)*p = ∑ z, u z * v z) :
    (∑ z, (u z)^2) * (∑ z, (v z - u z*p)^2) + (∑ z, u z * v z)^2 =
      (∑ z, (u z)^2) * (∑ z, (v z)^2) := by
  have he : (∑ z, (v z - u z*p)^2) =
      (∑ z, (v z)^2) - (∑ z, u z * v z)*(2*p) + (∑ z, (u z)^2)*p^2 := by
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [he,← hp]
  ring

/-- Orthogonal energy identity with the denominator cleared. -/
theorem projection (U : Matrix X Z ℝ) (V : Matrix Z Y ℝ) (x : X)
    (p : Y → ℝ) (hp : ∀ y, (∑ z, (U x z)^2)*p y = ∑ z, U x z * V z y) :
    (∑ z, (U x z)^2) * total (V - Matrix.vecMulVec (U x) p) + (∑ y, ((U*V) x y)^2) =
      (∑ z, (U x z)^2) * total V := by
  rw [total,total,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Matrix.sub_apply,Matrix.vecMulVec_apply,Matrix.mul_apply]
  exact projection_one (U x) (fun z => V z y) (p y) (hp y)

/-- A large row removes strictly more than s from the right-factor
energy, and costs at most one additional rank on the left. -/
theorem step [Fintype X] (A : Matrix X Y ℝ) (U : Matrix X Z ℝ) (V : Matrix Z Y ℝ)
    {C s : ℝ} (hs : 0 ≤ s) (x : X) (hu : ∑ z, (U x z)^2 ≤ C)
    (hx : C*s < ∑ y, ((U*V) x y)^2) :
    ∃ (A' : Matrix X Y ℝ) (V' : Matrix Z Y ℝ),
      A'.rank ≤ A.rank+1 ∧ A' + U*V' = A + U*V ∧ total V' + s < total V := by
  obtain ⟨p,hp⟩ := coefficients V (U x)
  let T := Matrix.vecMulVec (U.mulVec (U x)) (-p)
  refine ⟨A-T,V-Matrix.vecMulVec (U x) p,
    (rank_sub _ _).trans (Nat.add_le_add_left (Matrix.rank_vecMulVec_le _ _) _),?_,?_⟩
  · rw [Matrix.mul_sub,Matrix.mul_vecMulVec]
    ext i j
    simp only [T,Matrix.add_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,Pi.neg_apply]
    ring
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ∑ z, (U x z)^2 from
    Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [mul_add,← projection U V x p hp]
  exact add_lt_add_right ((mul_le_mul_of_nonneg_right hu hs).trans_lt hx) _

end LogRank.Energy
