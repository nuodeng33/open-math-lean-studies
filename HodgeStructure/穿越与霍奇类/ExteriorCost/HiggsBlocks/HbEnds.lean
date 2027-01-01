import HbExponents

namespace HiggsBlocks

def marker (inf : Bool) (j : ℕ) : ℕ := if inf then (3+j)%6 else (15-j)%6

def read (inf : Bool) (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 12, if i = marker inf j then x j else 0

def profile (inf : Bool) (i : ℕ) : ℕ := read inf (tally inf) (i%6)

theorem measure (inf : Bool) (i : ℕ) : read inf (tally inf) i = read inf (fast inf) i := by
  unfold read
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [show tally inf j = fast inf j from count_rows inf ⟨j,Finset.mem_range.mp hj⟩]

theorem special (inf : Bool) (i : Fin 6) :
    read inf (fast inf) i.val = data inf i.val := by cases inf <;> fin_cases i <;> decide

theorem formula (inf : Bool) : profile inf = data inf := by
  funext i
  rw [profile,measure,show read inf (fast inf) (i%6) = data inf (i%6)
     from special inf ⟨_,Nat.mod_lt i (by decide : 0 < 6)⟩]
  simp only [data,Nat.mod_mod]

theorem no_levels (inf : Bool) (c : Fin 6) (m b : ℕ → ℕ) :
    ¬ Levels (profile inf) inf c m b := by
  rw [formula]
  exact no_shift inf c m b

end HiggsBlocks
