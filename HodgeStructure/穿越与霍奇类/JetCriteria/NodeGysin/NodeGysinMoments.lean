import NodeGysinSegre

noncomputable section
open PowerSeries
namespace NodeGysin.Bundle
variable {R S : Type*} [CommRing R] [CommRing S] (M : Bundle R S)

def expansion (c : ℕ → R) (n : ℕ) : S :=
  ∑ i ∈ Finset.range n, M.pull (c i) * M.ξ ^ i

def Spans : Prop :=
  ∀ u : S, ∃ c : ℕ → R, M.expansion c (M.d + 1) = u

theorem last (c : ℕ → R) {n : ℕ} (hn : n ≤ M.d) (unit : coeff 0 M.seg = 1) :
    M.push (M.expansion c (n + 1) * M.ξ ^ (M.d - n)) = c n := by
  unfold expansion
  rw [Finset.sum_range_succ, add_mul, map_add, Finset.sum_mul, map_sum]
  have h : ∑ i ∈ Finset.range n,
      M.push (M.pull (c i) * M.ξ ^ i * M.ξ ^ (M.d - n)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have lt : i < n := Finset.mem_range.mp hi
    rw [mul_assoc, ← pow_add, M.pushmul, M.lower _ (by omega), mul_zero]
  have he : n + (M.d - n) = 0 + M.d := by omega
  rw [h, zero_add, mul_assoc, ← pow_add, he, M.pushmul, M.upper, unit, mul_one]

theorem all_zero (c : ℕ → R) (n : ℕ) (hn : n ≤ M.d + 1)
    (unit : coeff 0 M.seg = 1)
    (h : ∀ j : ℕ, M.push (M.expansion c n * M.ξ ^ j) = 0) :
    M.expansion c n = 0 := by
  induction n with
  | zero => simp [expansion]
  | succ n ih =>
    have eq : c n = 0 := (M.last c (n := n) (by omega) unit).symm.trans (h _)
    have cut : M.expansion c (n + 1) = M.expansion c n := by
      simp [expansion, Finset.sum_range_succ, eq]
    rw [cut] at h ⊢
    exact ih (by omega) h

theorem kill (u : S) (span : M.Spans) (unit : coeff 0 M.seg = 1)
    (ann : u * M.ξ = 0) (vanish : M.push u = 0) : u = 0 := by
  obtain ⟨c,rfl⟩ := span u
  apply M.all_zero c _ le_rfl unit
  intro j
  cases j with
  | zero => simpa using vanish
  | succ j => rw [pow_succ', ← mul_assoc, ann, zero_mul, map_zero]

end NodeGysin.Bundle
