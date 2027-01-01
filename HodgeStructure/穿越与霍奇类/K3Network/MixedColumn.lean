import MixedPrice

namespace KSMixed
variable {R : MatrixCost} {n m : ℕ}

theorem bound {c t : ℕ → ℤ} (hn : n ≤ m) (hf : feasible R n m c t)
    (σ : Equiv.Perm (Fin n)) :
    (∑ j : Fin n, R j (σ j)) ≤ (∑ j : Fin n, c j) + ∑ b : Fin n, t b := by
  calc
    _ ≤ ∑ j : Fin n, (c j + t (σ j)) := by
      apply Finset.sum_le_sum
      exact fun j _ => hf j (σ j) j.isLt (lt_of_lt_of_le (σ j).isLt hn)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      exact congrArg ((∑ j : Fin n, c j) + ·) (Equiv.sum_comp σ (fun j => t j.val))

theorem priced (R : MatrixCost) (n : ℕ) :
    (∑ j : Fin n, cost R n j) + (∑ b : Fin n, price R n b) =
    ∑ j : Fin n, R j j := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => exactDiagonal R n j)

theorem minimal {c t : ℕ → ℤ} (hn : n ≤ m) (hf : feasible R n m c t) :
    (∑ j : Fin n, cost R n j) + (∑ b : Fin n, price R n b) ≤
    (∑ j : Fin n, c j) + ∑ b : Fin n, t b := by
  rw [priced]
  exact bound hn hf (Equiv.refl (Fin n))

def initial (n : ℕ) : Fin n → ℕ := Fin.val

def value (t : ℕ → ℤ) (σ : Fin n → ℕ) (v : ℤ) := v - ∑ j : Fin n, t (σ j)

namespace Ordered
variable (h : Ordered R n m)
include h

theorem maximal (σ : Equiv.Perm (Fin n)) :
    (∑ j : Fin n, R j (σ j)) ≤ ∑ j : Fin n, R j j := by
  rw [← priced]
  exact bound h.short h.fit σ

theorem last (hn : 0 < n) {a b : ℕ} (hab : a ≤ b) (hb : b < m) :
    R (n-1) a - price R n a ≤ R (n-1) b - price R n b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have hh := h.diff (min b (n-1)) (n-1) b (by omega) (by omega) hb
    have he := ih (by omega)
    rw [price]
    omega

theorem leading (hn : 0 < n) (σ : Fin n → ℕ) (hs : ∀ j, j.val ≤ σ j)
    (hb : ∀ j, σ j < m) (u v : ℤ)
    (hv : value (R (n-1)) (initial n) u ≤ value (R (n-1)) σ v) :
    value (price R n) (initial n) u ≤ value (price R n) σ v := by
  have hu := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (f := fun j : Fin n => R (n-1) j - price R n j)
    (g := fun j : Fin n => R (n-1) (σ j) - price R n (σ j))
    (fun j _ => h.last hn (hs j) (hb j))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hu
  unfold value initial at *
  omega

theorem unitCoefficient :
    (∑ j : Fin n, (cost R n j + price R n j - R j j)) = 0 ∧
    feasible R n m (cost R n) (price R n) := by
  refine ⟨?_, h.fit⟩
  exact Finset.sum_eq_zero (fun j _ => sub_eq_zero.mpr (exactDiagonal R n j))

end Ordered
end KSMixed