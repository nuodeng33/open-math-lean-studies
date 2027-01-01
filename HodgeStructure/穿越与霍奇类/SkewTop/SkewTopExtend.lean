import SkewTopFrame

namespace SkewTop

open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Form V}
variable {n : ℕ}

theorem prolong (h : Skew B) {x y : V} (hp : B x y = 1)
    {w : Fin n → Bool → rest B x y} (hw : Standard (onRest B x y) w) :
    Standard B (extend B x y w) := by
  intro i j b c
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [at_first, cell_test h hp]
  · simp [at_first, after, no_cross, Ne.symm (Fin.succ_ne_zero _)]
  · rw [after, at_first, h.flip _ (cell x y c), no_cross x y]
    simp
  · simp only [after, Fin.succ_inj]
    exact hw _ _ b c

theorem frame [FiniteDimensional ℚ V] (h : Skew B) (hn : 2*n ≤ finrank ℚ V) :
    ∃ w : Fin n → Bool → V, Standard B w := by
  induction n generalizing V with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,y,hp⟩ := choose_pair h (by omega)
    have hq := room (B := B) x y
    obtain ⟨w,hw⟩ := ih (V := rest B x y) (remaining_skew h hp) (by omega)
    exact ⟨_, prolong h hp hw⟩

end SkewTop
