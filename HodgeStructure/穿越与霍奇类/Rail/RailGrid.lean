import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Order.Int.LeastGreatest

namespace QuiverTransport
open Module Finset
noncomputable section

variable {α : Type*} {n r : ℕ} {f d : α → ℕ}

/-- Doubled midpoint scores on the common grid with denominator n!. -/
def line (n : ℕ) (f d : α → ℕ) (j : ℕ) (u : α) : ℤ :=
  (n.factorial : ℤ) * f u - (j : ℤ) * d u

def mid (n : ℕ) (f d : α → ℕ) (j : ℕ) (u : α) : ℤ :=
  line n f d j u + line n f d (j+1) u

def Wins (n : ℕ) (f d : α → ℕ) (j : ℕ) (u : α) : Prop :=
  ∀ v, mid n f d j v ≤ mid n f d j u

theorem grid_step (a b : ℕ) (x y : ℤ)
    (hxy : y = x - ((a : ℤ) - b))
    (hd : (a : ℤ) - b ≠ 0 → (a : ℤ) - b ∣ x)
    (hs : 0 ≤ x + y) :
    0 ≤ x ∧ 0 ≤ y ∧ (x + y = 0 → a = b) := by
  by_cases hz : (a : ℤ) - b = 0
  · omega
  have hu := hd hz
  have hv : (a : ℤ) - b ∣ y := hxy ▸ dvd_sub hu (dvd_refl _)
  by_cases hx : x = 0
  · omega
  by_cases hy : y = 0
  · omega
  have hx' := Int.natAbs_le_of_dvd_ne_zero hu hx
  have hy' := Int.natAbs_le_of_dvd_ne_zero hv hy
  omega

theorem ends {u : α} {j : ℕ} (hd : ∀ v, d v ≤ n) (h : Wins n f d j u) (v : α) :
    line n f d j v ≤ line n f d j u ∧
    line n f d (j+1) v ≤ line n f d (j+1) u ∧
    (mid n f d j v = mid n f d j u → d u = d v) := by
  let x := line n f d j u - line n f d j v
  let y := line n f d (j+1) u - line n f d (j+1) v
  have hy : y = x - ((d u : ℤ) - d v) := by
    simp only [x,y,line,Nat.cast_add,Nat.cast_one]
    ring
  have hm := h v
  unfold mid at hm ⊢
  have hdiv : (d u : ℤ) - d v ≠ 0 → (d u : ℤ) - d v ∣ x := by
    intro hn
    have hbound : ((d u : ℤ) - d v).natAbs ≤ n := by
      have := hd u
      have := hd v
      omega
    have hfac : (d u : ℤ) - d v ∣ (n.factorial : ℤ) :=
      Int.natAbs_dvd.mp (Nat.cast_dvd_cast (Nat.dvd_factorial (Int.natAbs_pos.mpr hn) hbound))
    have heq : x = (n.factorial : ℤ) * ((f u : ℤ) - f v) - (j : ℤ) * ((d u : ℤ) - d v) := by
      unfold x line
      ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_left hfac _) (dvd_mul_left _ _)
  have hs : 0 ≤ x + y := by unfold x y; omega
  obtain ⟨h₁,h₂,h₃⟩ := grid_step (d u) (d v) x y hy hdiv hs
  simp only [x,y] at h₁ h₂ h₃
  omega

theorem select {a : α} (hf : ∀ v, f v ≤ f a) (n j : ℕ) (d : α → ℕ) :
    ∃ u, Wins n f d j u := by
  have hle (v : α) (k : ℕ) : line n f d k v ≤ (n.factorial : ℤ) * f a := by
    unfold line
    apply le_trans (sub_le_self _ (by positivity))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hf v) (by positivity)
  let P := fun z : ℤ => ∃ v, mid n f d j v = z
  have hb : ∃ b : ℤ, ∀ z : ℤ, P z → z ≤ b := by
    refine ⟨(n.factorial : ℤ) * f a + (n.factorial : ℤ) * f a, ?_⟩
    rintro _ ⟨v,rfl⟩
    exact add_le_add (hle v _) (hle v _)
  obtain ⟨_, ⟨v,rfl⟩, hu⟩ := Int.exists_greatest_of_bdd (P := P) hb ⟨_,a,rfl⟩
  exact ⟨v, fun w => hu _ ⟨w,rfl⟩⟩

end
end QuiverTransport
