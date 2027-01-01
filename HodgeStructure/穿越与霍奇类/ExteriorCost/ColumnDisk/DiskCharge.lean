import DiskFilter
import DiskExt

namespace ColumnDisk
theorem sum_lower (f : ℕ → ℕ) (n k : ℕ) (hf : ∀ i, i<n → k≤f i) :
    n*k ≤ ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
       List.sum_singleton, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => hf i (by omega))) (hf n (by omega))

theorem full_charge (f g : ℕ → ℕ) (n k j : ℕ)
    (hf : ∀ i, i<n → 2 ≤ f i) (hg : ∀ i, i<k → 1 ≤ g i)
    (hj : ((List.range n).map f).sum + ((List.range k).map g).sum ≤ j) :
    2*n + k ≤ j := by
  have v := sum_lower f n 2 hf
  have w := sum_lower g k 1 hg
  omega

theorem min_length (f g : ℕ → ℕ) (n k h : ℕ)
    (hf : ∀ i, i<n → 2 ≤ f i) (hg : ∀ i, i<k → 1 ≤ g i)
    (hh : ((List.range n).map f).sum + ((List.range k).map g).sum < h)
    (hu : h ≤ 2*n+k+1) :
    h = 2*n+k+1 := by
  have v := full_charge f g n k _ hf hg (Nat.le_refl _)
  omega

end ColumnDisk
