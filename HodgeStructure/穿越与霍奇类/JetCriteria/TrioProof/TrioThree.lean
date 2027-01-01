import TrioExternal

namespace TrioThree
open TrioCore TrioSpan TrioExternal

theorem thresholds {d : ℤ} (hd : 1024 ≤ d) :
    let p := 24*d^2+72*d+56
    relation d (basic 1) ∧ basic 1 ≠ basic 0 ∧ cost d (basic 1) = p ∧
    (∀ v, relation d v → v ≠ basic 0 → p ≤ cost d v) ∧
    (∀ b, enough d b → d^3 ≤ 14*b) ∧ enough d (576*d^3) ∧
    (∀ b, allExternal d b → d^4 ≤ b) ∧ allExternal d (2304*d^4) ∧
    14*p < d^3 ∧ 576*d^3 < d^4 := by
  dsimp only
  have h3 : 3 ≤ d := by omega
  obtain ⟨r,c,h⟩ := TrioFirst.exactMin (show 512 ≤ d by omega)
  rw [c] at h
  refine ⟨r,?_,c,h,fun _ => necessary h3,TrioReduce.sufficesFee h3,
    fun _ => costBound h3,assemble h3,?_,?_⟩
  · intro hh
    have ha := congrArg Row.a hh
    simp [basic] at ha
  · have hq := mul_le_mul_of_nonneg_left hd (sq_nonneg d)
    have hl := mul_le_mul_of_nonneg_left hd (show 0 ≤ d by omega)
    linarith only [hd,hq,hl]
  · have hd3 := mul_pos (show 0 < d by omega) (show 0 < d^2 by nlinarith)
    have h3' := mul_lt_mul_of_pos_left (show 576 < d by omega) hd3
    linarith only [h3']

end TrioThree
