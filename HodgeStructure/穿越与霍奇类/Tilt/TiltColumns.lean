import TiltBalance

namespace TiltChoice
open Matrix Finset
noncomputable section
variable {n : ℕ} {M : ℤ} {Q : Matrix (Fin n) (Fin n) ℤ}

def atReal (Q : Matrix (Fin n) (Fin n) ℤ) := Q.map (fun z => (z : ℝ))

def radix (n : ℕ) (M : ℤ) : Fin n → ℝ := fun i => (M : ℝ)^i.val

def columnZero (M : ℤ) (Q : Matrix (Fin n) (Fin n) ℤ) :=
  ∀ j, ∑ i, Q j i * M^i.val = 0

theorem to_integer (hs : (atReal Q).IsSymm) (ha : Around (atReal Q) (radix n M))
    (he : cost (atReal Q) (radix n M) = 0) : columnZero M Q := by
  intro j
  apply Int.cast_injective (α := ℝ)
  simpa [Matrix.mulVec,dotProduct,radix,atReal] using congrFun (radical hs ha he) j

theorem symmetry (hs : (atReal Q).IsSymm) (i j : Fin n) : Q i j = Q j i := by
  apply Int.cast_injective (α := ℝ)
  exact congrArg (fun C : Matrix (Fin n) (Fin n) ℝ => C j i) hs.eq

theorem int_nonneg (hp : ∀ z, 0 ≤ cost (atReal Q) z) (i : Fin n) : 0 ≤ Q i i := by
  exact_mod_cast (show (0 : ℝ) ≤ (Q i i : ℝ) from diagonal_nonneg hp i)

theorem int_row (hs : (atReal Q).IsSymm) (hp : ∀ z, 0 ≤ cost (atReal Q) z)
    {i : Fin n} (hi : Q i i = 0) (j : Fin n) : Q i j = 0 := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_zero]
  exact cross_zero hs hp (show atReal Q i i = 0 by simp [atReal,hi]) j

theorem first_nonzero (hs : (atReal Q).IsSymm) (hp : ∀ z, 0 ≤ cost (atReal Q) z) (h : Q ≠ 0) :
    ∃ i, 0 < Q i i ∧ ∀ j k, k < i → Q j k = 0 := by
  let s := univ.filter (fun i => 0 < Q i i)
  have hn : s.Nonempty := by
    by_contra hn
    apply h
    ext i j
    have hi : Q i i = 0 :=
      le_antisymm (le_of_not_gt (fun e => hn ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩)) (int_nonneg hp i)
    exact int_row hs hp hi j
  let i := s.min' hn
  refine ⟨i,(mem_filter.mp (s.min'_mem hn)).2,?_⟩
  intro j k hk
  have he : Q k k = 0 := le_antisymm (le_of_not_gt fun e =>
    hk.not_ge (s.min'_le k (mem_filter.mpr ⟨mem_univ _,e⟩))) (int_nonneg hp k)
  exact (symmetry hs j k).trans (int_row hs hp he j)

theorem tail_zero (h : columnZero M Q) (i j : Fin n) :
    Q j i * M ^ i.val = -∑ k ∈ univ.erase i, Q j k * M^k.val :=
  eq_neg_of_add_eq_zero_left (by rw [Finset.add_sum_erase _ (fun k => Q j k * M^k.val) (mem_univ i),h j])

theorem cancel_power {x : ℤ} {a b : ℕ} (hm : M ≠ 0)
    (h : M^(a+b) ∣ x * M^a) : M^b ∣ x := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t,mul_right_cancel₀ (pow_ne_zero a hm) ?_⟩
  rw [ht,pow_add]
  ring

end
end TiltChoice
