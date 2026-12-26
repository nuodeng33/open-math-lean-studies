module

public import StableProfiles.Row

@[expose] public section
namespace MultiplicationBudget.StableProfiles
open ReverseBounds LocalFlags Finset MeasureTheory
noncomputable section

namespace Row

/-- Local prices, checked on a singleton and on a single pair.
The selected family may omit either member of a pair. -/
structure Price (p : Row) (w : Row → ℝ) : Prop where
  all : ∀ q, w q ≤ 1
  low : ∀ q, q.z ≤ p.a → w q ≤ 1/2
  early : ∀ q, q.z ≤ p.a → p.a+q.z ≤ p.z → w q ≤ 0
  pair : ∀ q r, q.z ≤ p.a → p.z < r.z → r.z = p.a+q.z → w q + w r ≤ 1

variable {p : Row} {w : Row → ℝ} {v : ℕ → ℝ} {D : Finset ℕ}

/-- Clipping the test at twice the larger input has no effect on
the list of low rows. This includes the case of a long lift. -/
lemma clipped (D : Finset ℕ) (a z : ℕ) : cost D a (min z (2*a)) = cost D a z := by
  have same : charged D a (min z (2*a)) = charged D a z := by
    ext j
    simp only [charged,firstRows,mem_filter,min_lt_iff]
    grind
  rw [cost,cost,same]

theorem Price.affordable (h : Price p w)
    (given : ∀ d : ℕ, v d = 0 ∨ ∃ q : Row, q.z = d ∧ v d = w q) :
    Affordable D p.a (min p.z (2*p.a)) v := by
  constructor
  · rcases given 0 with zero|⟨q,eq,_⟩
    · exact zero.le
    exact (q.pos.ne' eq).elim
  · intro j _
    rcases given j with zero|⟨q,rfl,eq⟩
    · exact zero.trans_le zero_le_one
    exact eq.trans_le (h.all _)
  · intro j _ le
    rcases given j with zero|⟨q,rfl,eq⟩
    · rw [zero];norm_num
    exact eq.trans_le (h.low _ le)
  · intro j _ early
    rcases given j with zero|⟨q,rfl,eq⟩
    · exact zero.le
    exact eq.trans_le (h.early _ (by omega) (by omega))
  intro j _ _ le late _
  rcases given j with zero|⟨q,rfl,eq⟩
  · rw [zero,zero_add]
    rcases given (p.a+j) with hz|⟨r,_,hr⟩
    · exact hz.trans_le zero_le_one
    exact hr.trans_le (h.all r)
  rw [eq]
  rcases given (p.a+q.z) with hz|⟨r,hr,hv⟩
  · rw [hz,add_zero]
    exact h.all _
  rw [hv]
  exact h.pair q r le (by omega) hr

theorem Price.sum_bound (h : Price p w) (I : Finset ℕ) (f : ℕ → Row)
    (inj : Set.InjOn (fun i => (f i).z) ↑I) (mem : ∀ i ∈ I, (f i).z ∈ D) :
    2*∑ i ∈ I, w (f i) ≤ cost D p.a p.z := by
  let v := fun d => ∑ i ∈ I, if (f i).z = d then w (f i) else 0
  have given (d : ℕ) : v d = 0 ∨ ∃ q : Row, q.z = d ∧ v d = w q := by
    by_cases occurs : ∃ i ∈ I, (f i).z = d
    · obtain ⟨i,hi,rfl⟩ := occurs
      right
      refine ⟨f i,rfl,?_⟩
      unfold v
      rw [sum_eq_single_of_mem i hi,ite_eq_left rfl]
      exact fun j hj ne => ite_eq_right (fun eq => ne (inj hj hi eq))
    left
    exact sum_eq_zero (fun j hj => ite_eq_right (fun eq => occurs ⟨j,hj,eq⟩))
  have paid := (h.affordable (D := D) given).bound
  rw [clipped] at paid
  have eq : ∑ d ∈ D, v d = ∑ i ∈ I, w (f i) := by
    unfold v
    rw [sum_comm]
    exact sum_congr rfl fun i hi => by rw [sum_ite_eq,ite_eq_left (mem i hi)]
  rwa [eq] at paid

end Row

end
end MultiplicationBudget.StableProfiles
