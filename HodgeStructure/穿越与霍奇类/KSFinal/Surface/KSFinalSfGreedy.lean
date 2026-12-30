import KSFinalSfPaint

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {k i : Key a} {f t : Value a} {b : Bool}

theorem score_reduce (t f : Value a) (k : Key a) (b : Bool) :
    score t f=score t (reduce f k b)+t k*multiplier b := by
  rw [← unit_score,← score_add,reduce_restore]

theorem paint_improves (ht : Test t) (hk : favors b (f k)) :
    score t (reduce f k b)+1≤score (paint t k b) f := by
  rw [score_reduce (paint t k b) f k b,paint_self,color_square]
  refine add_le_add ?_ (le_refl _)
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : k=i
  · subst i
    rw [paint_self,reduce_apply]
    have hh := ht.1 k
    rw [abs_eq_max_neg] at hh
    have hs : t k= -1 ∨ t k=0 ∨ t k=1 := by omega
    rcases hs with hs|hs|hs <;> cases b <;> simp [favors,multiplier,hs] at hk ⊢ <;> omega
  rw [paint_other _ hi]

theorem can_extend (ht : Test t) (ha : Aligned f t) (hz : tip f k)
    (hk : favors b (f k)) (hd : clear t k b) :
    ∃ s : Value a, Test s ∧ Aligned f s ∧ score t (reduce f k b)+1≤score s f :=
  ⟨_,paint_test ht ha hz hd,paint_aligned ha hk,paint_improves ht hk⟩

theorem can_pair (ht : Test t) (ha : Aligned f t) (hz : tip f k)
    (hk : favors b (f k)) (hp : Up i k) (hi : favors b (f i)) :
    ∃ s : Value a, Test s ∧ Aligned f s ∧
        score t (reduce (reduce f k b) i b)+1≤score s f := by
  by_cases h : t i=multiplier b
  · refine ⟨t,ht,ha,?_⟩
    have hx := aligned_nonneg ht ha hk
    rw [score_reduce t f k b,score_reduce t (reduce f k b) i b,h,color_square]
    omega
  have hd : clear t k b := by
    intro j hj
    rw [hj.unique hp]
    exact h
  obtain ⟨s,hs,hsa,he⟩ := can_extend ht ha hz hk hd
  refine ⟨s,hs,hsa,?_⟩
  have hx := aligned_nonneg ht ha hi
  rw [score_reduce t (reduce f k b) i b] at he
  omega

end Surface
end
end KSFinal
