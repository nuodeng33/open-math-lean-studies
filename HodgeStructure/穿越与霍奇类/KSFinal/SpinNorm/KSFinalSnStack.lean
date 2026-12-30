import KSFinalSnPieces
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KSFinal
namespace SpinNorm

theorem tight_zero (S T : Mask) : Tight S T 0 0 :=
  ⟨⟨0, .zero S T, by simp [width]⟩, .zero⟩

theorem tight_six {S T : Mask} {i j : Slot} (n : i ≠ j)
    (hs : ∀ k, S k) (ht : T i) (hj : T j) : Tight S T (comp i i) (duo i i) := by
  have su (v : Bag) : Supported S v := fun k _ => hs k
  have h1 : Supported T (duo i j) := by
    intro k hk
    by_cases a : k = i
    · exact a.symm ▸ ht
    by_cases b : k = j
    · exact b.symm ▸ hj
    exact (hk (by simp [duo, unitAt, a, b])).elim
  have h2 : Supported T (diff i j) := by
    intro k hk
    by_cases a : k = i
    · exact a.symm ▸ ht
    by_cases b : k = j
    · exact b.symm ▸ hj
    exact (hk (by simp [diff, unitAt, a, b])).elim
  have p := Paid.tile (su _) h1 (tile_duo n)
  have q := Paid.tile (su _) h2 (tile_diff n)
  have u : comp i j + diff i j = comp i i := by
    funext k; simp only [Pi.add_apply, comp, duo, diff, Pi.sub_apply]; ring
  have v : duo i j + diff i j = duo i i := by unfold duo diff; abel
  have r := p.add q
  rw [u,v] at r
  exact ⟨⟨_, r, by norm_num [width, comp_self]⟩,
    .atom (comp_tied i i) (by norm_num [comp_self])⟩

theorem mass_times (n : ℕ) (x : Bag) : mass (n • x) = (n:ℤ) * mass x := by
  simp [mass, abs_mul, Finset.mul_sum]

theorem Tight.times {S T : Mask} {x y : Bag} (p : Tight S T x y) (n : ℕ) :
    Tight S T (n • x) (n • y) := by
  induction n with
  | zero => simpa using tight_zero S T
  | succ n ih =>
    obtain ⟨⟨k, h, e⟩, c⟩ := ih
    obtain ⟨⟨l, g, f⟩, b⟩ := p
    rw [succ_nsmul, succ_nsmul]
    have eq (v : Bag) : mass (n • v + v) = mass (n • v) + mass v := by
      rw [← succ_nsmul, mass_times, mass_times, Nat.cast_succ]
      ring
    refine ⟨⟨_, h.add g, ?_⟩, c.add b (eq x) (eq y)⟩
    unfold width at e f ⊢
    rw [eq, eq, mass_times, mass_times]
    rw [mass_times, mass_times] at e
    rcases le_total (mass x) (mass y) with u | u
    · have v := mul_le_mul_of_nonneg_left u (Int.natCast_nonneg n)
      omega
    · have v := mul_le_mul_of_nonneg_left u (Int.natCast_nonneg n)
      omega

end SpinNorm
end KSFinal
