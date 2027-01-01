import JetLengthMotions

namespace JetLength

variable {K B I J : Type} [Field K] [DecidableEq I] {Q : Type} [AddCommGroup Q] [Module K Q]
  {v : J → B → I → K} (M : Model v Q)

theorem move_word (w : List J) :
    Starts w.length (M.read (word M w)) ∧
    part w.length (M.read (word M w)) = row v w := by
  induction w with
  | nil =>
    rw [word, M.at_start]
    refine ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim, ?_⟩
    exact pure_return (row_pure v [])
  | cons j w ih =>
    rw [List.length_cons,word,row]
    exact ⟨M.advance j _ _ ih.1,(M.principal j _ _ ih.1).trans (by rw [ih.2])⟩

def levels (j : ℕ) : Q →ₗ[K] Faces B I K := (part j).comp M.read

theorem row_seen [Fintype I] (w : List J) :
    row v w ∈ seen (levels M) (Fintype.card I + 1) := by
  by_cases h : w.length < Fintype.card I + 1
  · obtain ⟨ha,he⟩ := move_word M w
    rw [← he]
    exact term_seen (levels M) h (word M w) (zero_below ha)
  rw [pure_stop (row_pure v w) (by omega)]
  exact Submodule.zero_mem _

theorem lower [Fintype I] [Fintype B] [FiniteDimensional K Q] (m : Model v Q) :
    Module.finrank K (profile v) ≤ Module.finrank K Q := by
  apply rank_bound (levels m) (Fintype.card I+1)
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact row_seen m w

end JetLength
