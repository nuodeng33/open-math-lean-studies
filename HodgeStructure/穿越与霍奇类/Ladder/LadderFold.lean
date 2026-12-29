import LadderStep

noncomputable section
namespace SlopeOrders
variable {r m c μ N k f e : ℚ}
variable {t : ℚ} {E : Type*} [AddCommGroup E] [Module ℚ E]
open Finset

def total (n : ℕ) (x : ℕ → ℚ) (X : ℕ → E) : E := ∑ i ∈ range n, (x i) • X i

theorem next (x : ℕ → ℚ) (X : ℕ → E) (n : ℕ) :
    total (n+1) x X = total n x X + x n • X n := sum_range_succ _ _

theorem combine (x : ℕ → ℚ) (L : E →ₗ[ℚ] E) (X P Z : ℕ → E) (n : ℕ)
    (h : L (X 0) = Z 0 + t • P 0)
    (hs : ∀ i < n, L (X (i+1)) =
       Z (i+1) + t • P (i+1) + (k*d (i+1)) • P i) :
    L (total (n+1) x X) = total (n+1) x Z + total n (trend k t x) P +
      (t*x n) • P n := by
  induction n with
  | zero =>
    rw [next x X 0,next x Z 0]
    simp only [show ∀ (q : ℕ → ℚ) (B : ℕ → E),total 0 q B = 0 from
      fun q B => by simp [total],map_add,map_smul,map_zero,h]
    module
  | succ n ih =>
    have he := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    rw [next x X,map_add,map_smul,he,hs n (Nat.lt_succ_self n),next x Z (n+1),
      next (trend k t x) P n]
    simp only [trend]
    module

theorem foldRows (x z : ℕ → ℚ) (L : E →ₗ[ℚ] E) (X P Z : ℕ → E)
    (h : L (X 0) = Z 0 + t • P 0)
    (hs : ∀ i < 256, L (X (i+1)) =
       Z (i+1) + t • P (i+1) + (k*d (i+1)) • P i) (hp : P 256 = 0)
    (hz : ∀ i < 256, trend k t x i = z i) :
    L (total 257 x X) = total 257 x Z + total 257 z P := by
  have ht : total 256 (trend k t x) P = total 256 z P := by
    unfold total
    exact sum_congr rfl fun i hi => by rw [hz i (mem_range.mp hi)]
  rw [combine x L X P Z 256 h hs, ht, next z P 256,hp,smul_zero,smul_zero,add_zero,add_zero]

end SlopeOrders
