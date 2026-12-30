import KSFullSeriesTotal

namespace KSSeries
open KSUnary KSBar KSCap Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

open KSDg (neg)

variable (F : Array M N) (G : Array N P)

def bucket (d p : ℕ) : Array M P :=
  fun n => if p ≤ n then multiply (d+p) p (n-p) (F p) (G (n-p)) else 0

def cup (d : ℕ) : Array M P :=
  ∑ p ∈ range 3, bucket F G d p

theorem weight (d p q : ℕ) :
    bucket F G d p (p+q) = multiply (d+p) p q (F p) (G q) := by
  rw [bucket,ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem bucketZero (d p q : ℕ) (h : G q = 0) : bucket F G d p (p+q)=0 := by
  rw [weight,h]
  funext s
  apply AddMonoidHom.ext
  intro x
  simp [multiply]

theorem contribution (d p : ℕ) (h : p<3) (e : ∀ q, 3≤q → G q = 0) :
    total A 5 (bucket F G d p) =
      ∑ q ∈ range 3, op A (p+q) (multiply (d+p) p q (F p) (G q)) := by
  unfold total
  have z : 5=p+(5-p) := by omega
  rw [z,sum_range_add]
  have left : ∑ i ∈ range p, op A i (bucket F G d p i) = 0 := by
    apply sum_eq_zero
    intro i t
    rw [bucket,ite_eq_right (not_le_of_gt (mem_range.mp t)),map_zero]
  rw [left,zero_add]
  trans ∑ q ∈ range 3, op A (p+q) (bucket F G d p (p+q))
  · symm
    refine sum_subset (range_mono (by omega)) ?_
    intro q _ v
    rw [bucketZero F G d _ _ (e _ (Nat.le_of_not_lt (mt mem_range.mpr v))),map_zero]
  apply sum_congr rfl
  intro i _
  rw [weight]

end
end KSSeries