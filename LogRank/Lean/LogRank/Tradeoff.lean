module

public import LogRank.CubeDensity
public import LogRank.TwinMinorStrips

/-!
A basis-dependent structural bound for tables with many distinct rows.
The same argument after transposition exchanges the two players.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Every table has one parameter controlling both the exponential loss
in distinct rows and the ranks in an explicit cover of the column side. -/
theorem twin_tradeoff (f : X → Y → Bool) :
    let r := (bitMatrix f).rank
    ∃ k : ℕ, k+k ≤ r ∧
      Fintype.card (Set.range f) ^ 2 * 4^k ≤ 4^r * 3^k ∧
      Library (Thin (Function.swap f) (2*k+1)) Finset.univ (r-2*k+1) ∧
      Fintype.card (Set.range (Function.swap f)) ≤ (r+1)*2^(2*k+1) ∧
      Computes f (height (r-2*k)+(2*k+2)) := by
  obtain ⟨c,A,k,_,he,⟨W⟩,_,hs,hL,hc,hP⟩ := TwinMinor.basis_summary f
  exact ⟨k,hs,W.rows_bound (fun x i => f x (c i)) he,hL,hc,hP⟩

/-- Integer form of log base 4/3 of 4 being less than 5. -/
theorem packing_exponent {N t k r : ℕ} (h : N^2 * 4^k ≤ 4^r * 3^k)
    (hc : 2^r ≤ 2^t * N) : k ≤ 5*t := by
  have hp : 0 < N := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.two_pow_pos r) hc)
  have h4 : 4^r ≤ 4^t * N^2 := by
    have hu := Nat.pow_le_pow_left hc 2
    rw [mul_pow, ← pow_mul, Nat.mul_comm r 2, pow_mul, ← pow_mul 2 t,
      Nat.mul_comm t 2, pow_mul, show (2:ℕ)^2 = 4 by decide] at hu
    exact hu
  have ht : 4^k ≤ 4^t * 3^k := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 2)
    exact h.trans ((Nat.mul_le_mul_right (3^k) h4).trans (le_of_eq (by ring)))
  by_contra! hn
  obtain ⟨l,he⟩ := Nat.exists_eq_add_of_lt hn
  have h5 : (4:ℕ) * 3^5 ≤ 4^5 := by decide
  have hpos : 0 < 4^t * (3^5)^t := Nat.mul_pos (by positivity) (by positivity)
  have hu : 4^t * 3^k < 4^k := by
    rw [he, Nat.add_assoc, pow_add 3, pow_add 4, pow_mul 3, pow_mul 4, ← mul_assoc]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by decide : 3 < 4) (Nat.succ_ne_zero l)) hpos)
    exact Nat.mul_le_mul_right _ (by rw [← mul_pow]; exact Nat.pow_le_pow_left h5 t)
  exact hu.not_ge ht

/-- With deficit t from the full row cube in bits, the columns are
covered by at most r+1 sets of rank at most 10t+1. -/
theorem rich_rows (f : X → Y → Bool) {t : ℕ}
    (ht : 2^(bitMatrix f).rank ≤ 2^t * Fintype.card (Set.range f)) :
    Library (Thin (Function.swap f) (10*t+1)) Finset.univ ((bitMatrix f).rank+1) ∧
      Computes f (10*t + height (bitMatrix f).rank + 2) := by
  obtain ⟨k,_,h,hL,_,hP⟩ := twin_tradeoff f
  have hk := packing_exponent h ht
  have hh := height_mono (Nat.sub_le (bitMatrix f).rank (2*k))
  exact ⟨hL.weaken (fun _ hq => Nat.le_trans hq (show 2*k+1 ≤ 10*t+1 by omega)) (by omega),
    hP.weaken (by omega)⟩

theorem rich_either (f : X → Y → Bool) {t : ℕ}
    (ht : 2^(bitMatrix f).rank ≤ 2^t * max (Fintype.card (Set.range f))
      (Fintype.card (Set.range (Function.swap f)))) :
    Computes f (10*t + height (bitMatrix f).rank + 2) := by
  rw [mul_max_of_nonneg _ _ (Nat.zero_le _)] at ht
  rcases le_max_iff.mp ht with hl | hr
  · exact (rich_rows f hl).2
  · rw [← swap_rank f] at hr ⊢
    exact (rich_rows _ hr).2.swap

end LogRank
