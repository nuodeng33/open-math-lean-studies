import BinaryThreshold

/-! The charge is the total number of unmatched positive volumes.
    It is subadditive under merging, even with cancellations. -/
namespace Binary
variable {I : Type} [Fintype I] {u v : I → ℕ} {q : ℕ}

def load (q : ℕ) (u v : I → ℕ) := ∑ i, excess q u v i

theorem positive_mass (h : valid q u v) (i : I) :
    q * excess q u v i = u i - v i := by
  have hc := count_at h i
  omega

theorem no_charge (q : ℕ) (u : I → ℕ) : load q u u = 0 := by
  simp [load,excess]

theorem no_charge_iff (h : valid q u v) : load q u v = 0 ↔ u = v := by
  refine ⟨fun he => ?_,fun he => he ▸ no_charge q u⟩
  have hh := count_all h
  change _ = _ + q * load q u v at hh
  rw [he, mul_zero,add_zero] at hh
  have hg := count_all (shared h)
  have hm : (∑ i, min (v i) (u i)) = ∑ i, min (u i) (v i) :=
    Finset.sum_congr rfl fun _ _ => min_comm ..
  rw [hm, ← hh, ← h.2] at hg
  have z : q * (∑ i, excess q v u i) = 0 := by omega
  funext i
  have ha := one_at_most (excess q u v) i
  have hb := Nat.mul_le_mul_left q (one_at_most (excess q v u) i)
  change _ ≤ load q u v at ha
  have ed : excess q u v i = 0 := by omega
  rw [positive_mass (shared h)] at hb
  have ec := count_at h i
  rw [ed, mul_zero] at ec
  omega

theorem charge_fit (h : valid q u v) :
    2*q * load q u v ≤ (∑ i, u i) + ∑ i, v i := by
  have hh := count_all h
  change _ = _ + q * load q u v at hh
  rw [mul_assoc,← h.2]
  omega

variable {J : Type} [Fintype J] {x y : J → I → ℕ}

theorem charge_coordinate (hq : 0 < q) (h : valid q u v)
    (parts : ∀ j, valid q (x j) (y j))
    (hx : ∀ i, (∑ j, x j i) = u i) (hy : ∀ i, (∑ j, y j i) = v i) (i : I) :
    excess q u v i ≤ ∑ j, excess q (x j) (y j) i := by
  apply Nat.le_of_mul_le_mul_left _ hq
  rw [positive_mass h, ← hx, ← hy, Finset.mul_sum]
  apply Nat.sub_le_iff_le_add.mpr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [positive_mass (parts j)]
  omega

theorem charge_bound (hq : 0 < q) (h : valid q u v)
    (parts : ∀ j, valid q (x j) (y j))
    (hx : ∀ i, (∑ j, x j i) = u i) (hy : ∀ i, (∑ j, y j i) = v i) :
    load q u v ≤ ∑ j, load q (x j) (y j) := by
  unfold load
  rw [Finset.sum_comm (f:=fun j i => excess q (x j) (y j) i)]
  exact Finset.sum_le_sum fun i _ => charge_coordinate hq h parts hx hy i

end Binary
