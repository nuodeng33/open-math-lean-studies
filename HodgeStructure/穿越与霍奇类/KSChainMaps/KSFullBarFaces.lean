import KSFullBarMaps

namespace KSBar
open KSUnary Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

def boundary : Group M →+ Group M := extend face

theorem boundaryZero (w : Word) (x : M) : boundary (atom 0 w x) = 0 :=
  applied _ reads 0 w x

theorem boundarySucc (n : ℕ) (w : Word) (x : M) :
    boundary (atom (n+1) w x) =
      ∑ i ∈ range (n+2), KSDg.neg i • atom n (omitAt i w) x := by
  rw [boundary,applied face reads]
  change (∑ i ∈ range (n+2), dropFace (M:=M) n i w) x = _
  rw [AddMonoidHom.finsetSum_apply]
  rfl

theorem twice {i j : ℕ} (h : i≤j) (w : Word) :
    omitAt i (omitAt (j+1) w) = omitAt j (omitAt i w) := by
  funext k
  unfold omitAt
  apply congrArg w
  split_ifs <;> omega

theorem cancel (a : ℕ → ℕ → M) (q : ∀ i j, i≤j → a (j+1) i = -a i j)
    (n : ℕ) : ∑ i ∈ range (n+1), ∑ j ∈ range n, a i j = 0 := by
  induction n with
  | zero => simp
  | succ n t =>
    rw [sum_range_succ]
    have e : (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), a i j) =
        ∑ i ∈ range (n+1), a i n := by
      simp only [sum_range_succ (n:=n) (fun j => a _ j),sum_add_distrib,t,zero_add]
    rw [e]
    have r : (∑ j ∈ range (n+1), a (n+1) j) = -∑ j ∈ range (n+1), a j n := by
      rw [←sum_neg_distrib]
      exact sum_congr rfl (fun j u => q _ _ (Nat.le_of_lt_succ (mem_range.mp u)))
    rw [r,add_neg_cancel]

end
end KSBar