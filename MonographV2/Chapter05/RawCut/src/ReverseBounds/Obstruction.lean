module

public import ReverseBounds.Scale

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section


open Filter SecondTerm AlgebraicBoundary

variable {m n c b r B : ℕ} {D : Finset ℕ}

theorem Large.upper (h : Large m) (hB : 0 < B)
    (le : b ≤ m^2 * B) (hp : IndependentPoint b m r) :
    (r:ℝ) ≤ (m:ℝ)^2-expansion m+(5+level B)*scale m :=
  (hp.capped h.cut_bounds.1 (h.range hB) le h.u_pos.le h.u_le).trans (h.window hB)

theorem Large.upper_one (h : Large m) (le : b ≤ m^2) (hp : IndependentPoint b m r) :
    (r:ℝ) ≤ (m:ℝ)^2-expansion m+5*scale m := by
  have he : level 1 = 0 := by simp [level]
  simpa only [he,add_zero] using h.upper (by decide : 0 < 1) (by simpa using le) hp

/-- ENERGY section four. Above the displayed bound there is a rational
relation on every real program satisfying the indicated raw product cap. -/
theorem capped_obstruction {C : ℝ} (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ∀ b r : ℕ, (b:ℝ) ≤ C*(m:ℝ)^2 →
      (m:ℝ)^2-expansion m+(5+level ⌈C⌉₊)*scale m < r →
        ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
          ∀ v ∈ attainable b m r, MvPolynomial.aeval v q = 0 := by
  filter_upwards [large_eventually] with m hm
  intro b r le high
  have hb : b ≤ m^2*⌈C⌉₊ := by
    have hu := le.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (sq_nonneg _))
    rw [mul_comm] at hu
    exact_mod_cast hu
  have hc : 0 < ⌈C⌉₊ := by exact_mod_cast hC.trans_le (Nat.le_ceil C)
  by_contra! bad
  apply high.not_ge
  exact hm.upper hc hb (point_of_no_relation fun q van => by
    by_contra nq
    obtain ⟨v,hv,nv⟩ := bad q nq
    exact nv (van _ hv))

theorem Ledger.excess (h : Ledger b D n c) (pay : r+c ≤ n^2+4*n+1)
    (hn : n ≤ m) (hm : Large m) (hB : 0 < B) :
    (r:ℝ) ≤ (m:ℝ)^2-expansion m+(5+level B)*scale m +
      2*unitSize m*(n-count (m^2*B) D : ℝ) :=
  (h.tail_bound pay hn hm.cut_bounds.1 (hm.range hB) hm.u_pos.le hm.u_le).trans
    (add_le_add_left (hm.window hB) _)

/-- A necessary tail size for *unrestricted* algebraic independence.
The same chronological record is used at every cutoff. -/
theorem actual_tail (hm : Large m) (h : NoIdentity m r) :
    ∃ n ≤ m, ∃ D c, Ledger (2^m) D n c ∧ r+c ≤ n^2+4*n+1 ∧
      ∀ B : ℕ, 0 < B → ∀ A : ℝ,
        (m:ℝ)^2-expansion m+(5+level B+2*A)*scale m < r →
        A*unitSize m < (n-count (m^2*B) D : ℝ) := by
  obtain ⟨n,hn,D,c,led,pay⟩ := (point_of_noIdentity h).ledger
  refine ⟨n,hn,D,c,led,pay,fun B hB A high => ?_⟩
  apply lt_of_mul_lt_mul_left _ hm.u_pos.le
  have id : unitSize m * (A*unitSize m) = A * scale m := by
    unfold unitSize scale;ring
  rw [id]
  linarith only [high,led.excess pay hn hm hB]

end
end MultiplicationBudget.ReverseBounds
