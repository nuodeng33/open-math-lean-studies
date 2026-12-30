import KSFinalRmBudget
import Mathlib.Algebra.BigOperators.Pi

namespace KSFinal
namespace RealPairs

variable {ι : Type*} [DecidableEq ι]

@[simp] theorem zero_spike (i : ι) : spike i 0 = 0 := by funext j; simp [spike]

theorem spike_add (i : ι) (a b : ℕ) :
    spike i (a+b) = spike i a + spike i b := by
  funext j
  simp [spike]
  split <;> simp

theorem stacked (i : ι) (a b r : ℕ) (p : Uses (spike i a) (spike i b) r 0) (n : ℕ) :
    Uses (spike i (n*a)) (spike i (n*b)) (n*r) 0 := by
  induction n with
  | zero => simpa using (Uses.empty (ι := ι))
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,spike_add,spike_add]
    exact ih.add p

theorem local_bound (i : ι) (a b : ℕ) (h : a%2 = b%2) :
    Uses (spike i a) (spike i b) (max a b) 0 := by
  let m := min a b
  have start : Uses (spike i m) (spike i m) m 0 := by
    simpa using stacked i 1 1 1 (.one i) m
  have p := stacked i 2 0 2 (by simpa using Uses.left i) ((a-m)/2)
  have q := stacked i 0 2 2 (by simpa using Uses.right i) ((b-m)/2)
  have v := (start.add p).add q
  rw [← spike_add,← spike_add,← spike_add,← spike_add] at v
  have ha : m+(a-m)/2*2+(b-m)/2*0 = a := by unfold m; omega
  have hb : m+(a-m)/2*0+(b-m)/2*2 = b := by unfold m; omega
  have hc : m+(a-m)/2*2+(b-m)/2*2 = max a b := by unfold m; omega
  rwa [ha,hb,hc] at v

theorem local_sum (a b : Counts ι) (h : Aligned a b) (s : Finset ι) :
    Uses (∑ i ∈ s, spike i (a i)) (∑ i ∈ s, spike i (b i))
      (∑ i ∈ s, max (a i) (b i)) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using (Uses.empty (ι := ι))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (local_bound i _ _ (h i)).add ih

variable [Fintype ι]

theorem spikes (x : Counts ι) : (∑ i, spike i (x i)) = x := by
  funext j
  simp [Finset.sum_apply,spike]

theorem local_solution (a b : Counts ι) (h : Aligned a b) :
    Uses a b (separate a b) 0 := by
  have p := local_sum a b h Finset.univ
  rwa [spikes,spikes] at p

end RealPairs
end KSFinal
