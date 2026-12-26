module

public import RankCompetition.NR01.TransferUnit

/-! Neighboring vertices and neighboring edge normals have
midpoints in the two staggered angular grids. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Feedback
open RankCompetition.NR01.Odd Odd.Gon

variable {n : ℕ}

def after (i : Fin n) : Fin n :=
  if h : i.val+1 < n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

lemma after_angle (i : Fin n) :
    cos (ray (after i)) = cos (ray i + 2*theta n) ∧
    sin (ray (after i)) = sin (ray i + 2*theta n) := by
  by_cases h : i.val+1 < n
  · have he : ray (after i) = ray i + 2*theta n := by
      simp [ray,after,h]
      ring
    rw [he]
    exact ⟨rfl,rfl⟩
  have he : ray i + 2*theta n = 2 * π := by
    unfold ray
    have hi : (i.val:ℝ) + 1 = n := by exact_mod_cast (show i.val+1=n by omega)
    linear_combination 2 * full_turn (n := n) (by omega) + 2 * theta n * hi
  rw [he]
  simp [ray,after,h]

lemma before_angle (i : Fin n) :
    cos (axis (before i)) = cos (ray i - theta n) ∧
    sin (axis (before i)) = sin (ray i - theta n) := by
  by_cases h : i.val = 0
  · have he : axis (before i) = ray i - theta n + 2 * π := by
      have hi : ((before i).val:ℝ) = n-1 := by
        simp [before,h,Nat.cast_sub (by omega : 1 ≤ n)]
      unfold axis ray
      rw [hi,h]
      push_cast
      linear_combination 2 * full_turn (n := n) (by omega)
    rw [he,cos_add_two_pi,sin_add_two_pi]
    exact ⟨rfl,rfl⟩
  have he : axis (before i) = ray i - theta n := by
    have hi : ((before i).val:ℝ) = i.val-1 := by
      simp [before,h,Nat.cast_sub (by omega : 1 ≤ i.val)]
    unfold axis ray
    rw [hi]
    ring
  rw [he]
  exact ⟨rfl,rfl⟩

lemma axis_mid (i : Fin n) :
    cos (axis (before i)) + cos (axis i) = 2*cos (theta n)*cos (ray i) ∧
    sin (axis (before i)) + sin (axis i) = 2*cos (theta n)*sin (ray i) := by
  rw [(before_angle i).1,(before_angle i).2,axis,cos_add,cos_sub,sin_add,sin_sub]
  constructor <;> ring

lemma root_mid (i : Fin n) :
    cos (ray i) + cos (ray (after i)) = 2*cos (theta n)*cos (axis i) ∧
    sin (ray i) + sin (ray (after i)) = 2*cos (theta n)*sin (axis i) := by
  have he : ray i + 2*theta n = (ray i + theta n) + theta n := by ring
  rw [(after_angle i).1,(after_angle i).2,he,axis]
  simp only [cos_add,sin_add]
  constructor
  · linear_combination -cos (ray i) * Real.cos_sq_add_sin_sq (theta n)
  linear_combination -sin (ray i) * Real.cos_sq_add_sin_sq (theta n)

lemma scalar (i j : Fin n) :
    slack n i j = cos (theta n) -
      (cos (axis i)*cos (ray j) + sin (axis i)*sin (ray j)) := by
  rw [← cos_sub]
  unfold slack entry axis ray
  push_cast
  congr 2
  ring

end RankCompetition.NR01.Transfer.Feedback
