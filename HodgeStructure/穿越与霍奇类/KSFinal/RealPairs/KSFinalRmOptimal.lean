import KSFinalRmCut

namespace KSFinal
namespace RealPairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem simultaneous (a b : Counts ι) (h : Aligned a b) :
    ∃ k, separate a b = level a b + 2*k ∧ Uses a b (level a b) k ∧
      ∀ j, j ≤ k → Uses a b (separate a b - 2*j) j := by
  rcases (level_le a b).eq_or_lt with e | gap
  · refine ⟨0,by omega,?_,?_⟩
    · rw [e]; exact local_solution _ _ h
    · intro j hj
      have : j = 0 := by omega
      simpa [this] using local_solution _ _ h
  obtain ⟨i,j,u,v,n,h',eu,ev,el,es⟩ := cut h gap
  obtain ⟨k,eq,p,t⟩ := simultaneous u v h'
  refine ⟨k+1,by omega,?_,?_⟩
  · have q := p.add (.cross n)
    rwa [eu,ev,← el] at q
  · rintro (_|l) hl
    · simpa using local_solution _ _ h
    have q := (t l (by omega)).add (.cross n)
    have ew : separate u v - 2*l + 2 = separate a b - 2*(l+1) := by omega
    rwa [eu,ev,ew] at q
termination_by separate a b
decreasing_by omega

/-- At each crossing budget this proves the lower bound and a matching recipe. -/
theorem budget_exact {a b : Counts ι} (h : Aligned a b) (budget : ℕ) :
    let r := max (level a b) (separate a b - 2*budget)
    (∃ k ≤ budget, Uses a b r k) ∧
    ∀ m k, Uses a b m k → k ≤ budget → r ≤ m := by
  obtain ⟨j,eq,p,steps⟩ := simultaneous _ _ h
  dsimp only
  constructor
  · rcases le_total j budget with l | l
    · exact ⟨j,l,by rw [max_eq_left (by omega)]; exact p⟩
    · exact ⟨budget,le_rfl,by rw [max_eq_right (by omega)]; exact steps _ l⟩
  · intro m k q hk
    have q' := q.lower
    unfold level at *
    omega

theorem crossing_minimum {a b : Counts ι} (h : Aligned a b) :
    ∃ k, Uses a b (level a b) k ∧ 2*k = separate a b - level a b ∧
      (∀ m j, Uses a b m j → level a b ≤ m) ∧
      (∀ j, Uses a b (level a b) j → k ≤ j) := by
  obtain ⟨k,eq,p,_⟩ := simultaneous _ _ h
  refine ⟨k,p,by omega,?_,?_⟩
  · intro m j q; exact max_le q.lower.1 q.lower.2.1
  · intro j q; have := q.lower; omega

theorem strict_example {i j : ι} (n : i ≠ j) :
    Uses (spike i 2) (spike j 2) 2 1 ∧
    (∀ m, Uses (spike i 2) (spike j 2) m 0 → 4 ≤ m) := by
  refine ⟨.cross n,fun m h => ?_⟩
  have a : separate (spike i 2) (spike j 2) = 4 := by
    calc
      _ = total (spike i 2) + total (spike j 2) := by
        unfold separate total
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro k _
        by_cases e : k = i
        · subst k; simp [spike,n]
        simp [spike,e]
      _ = 4 := by simp
  have q := h.lower.2.2
  omega

end RealPairs
end KSFinal
