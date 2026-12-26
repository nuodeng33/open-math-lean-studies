module

public import RankCompetition.NR01.TransferScaleAngles

/-! Measure a positive entry by the number of intervening
vertex steps on its shorter arc. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale
open OddPower Diagonals Arc

variable {n k d : ℕ} {i j : Fin n}

def length (i j : Fin n) :=
  let t := upperSite (i,j) - lowerSite (i,j)
  min t (2*n-t) / 2

lemma gap (i j : Fin n) :
    upperSite (i,j)-lowerSite (i,j) = 2*length i j + 1 ∨
    2*n-(upperSite (i,j)-lowerSite (i,j)) = 2*length i j + 1 := by
  unfold length upperSite lowerSite
  simp only
  omega

lemma short (i j : Fin n) : 2*length i j+1 ≤ n := by
  unfold length upperSite lowerSite
  simp only
  omega

lemma length_pos (hn : 3 ≤ n) (hp : 0 < slack n i j) : 0 < length i j := by
  have hi : ¬incident i j := fun h => hp.ne' ((zero_iff hn i j).mpr h)
  unfold length upperSite lowerSite
  unfold incident at hi
  simp only
  omega

lemma original (hn : 0 < n) (i j : Fin n) :
    2*cos (theta n) * slack n i j = scaled (theta n) (length i j) := by
  rw [raw_angle (i,j),angle,scaled]
  rw [← Nat.cast_sub (bounds (i,j)).1.le]
  rcases gap i j with h|h
  · rw [h]
    push_cast
    rfl
  have ht : upperSite (i,j) - lowerSite (i,j) ≤ 2*n := by have := (bounds (i,j)).2;omega
  have hh : ((upperSite (i,j) - lowerSite (i,j) : ℕ):ℝ)*theta n =
      2*π-(2*length i j + 1)*theta n := by
    have ha := congrArg (fun t : ℕ => (t:ℝ)) h
    rw [Nat.cast_sub ht] at ha
    push_cast at ha
    linear_combination 2 * full_turn hn - theta n * ha
  rw [hh,cos_two_pi_sub]

lemma entry (hn : 0 < n) (k : ℕ) (i j : Fin n) :
    Rel n k (2*cos (theta n) * slack n i j) (scaled (k*theta n) (length i j)) := by
  rw [original hn]
  exact turn hn _ _

end RankCompetition.NR01.Transfer.Scale
