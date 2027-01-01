import DiskCore

namespace ColumnDisk
universe u

structure Pullback where
  space : ℕ → ℕ → Type u
  zero : ∀ i n, space i n
  connect : ∀ i n, space i n → space (i+1) n
  extend : ∀ i n, space i n → space i (n+1)
  square : ∀ i n (x : space i n),
    connect i (n+1) (extend i n x) = extend (i+1) n (connect i n x)
  vanish : ∀ i n (x : space i n),
    connect i n x = zero (i+1) n → extend i n x = zero i (n+1)

variable (p : Pullback)
def tower (i n : ℕ) (x : p.space i n) : (k : ℕ) → p.space i (n+k)
  | 0 => x
  | k+1 => p.extend i (n+k) (tower i n x k)

theorem cross_tower (i n : ℕ) (x : p.space i n) (k : ℕ) :
    p.connect i (n+k) (tower p i n x k) =
    tower p (i+1) n (p.connect i n x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (p.square i (n+k) (tower p i n x k)).trans (congrArg (p.extend (i+1) (n+k)) ih)

theorem clear (b i n : ℕ)
    (top : ∀ j m, j = i+b → ∀ x : p.space j m, x = p.zero j m)
    (x : p.space i n) :
    tower p i n x b = p.zero i (n+b) := by
  induction b generalizing i with
  | zero => exact top _ _ rfl _
  | succ b ih =>
    rw [tower]
    apply p.vanish
    rw [cross_tower]
    exact ih (i+1) (fun j m hj => top j m (by omega)) _

end ColumnDisk
