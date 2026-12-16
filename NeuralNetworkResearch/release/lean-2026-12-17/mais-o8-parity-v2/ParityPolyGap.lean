import ParityPolyForest

/-! Appendix C gap for every finite system satisfying the one-block
conditions. Liminf is not estimated by an infimum: an exact recurrence
and concentration on the actual finite survivor sets suffice. -/
noncomputable section
namespace MAIS.CoinLine.Parity.PolySize
open MeasureTheory Set Filter Finset Metric Real
open scoped ENNReal Classical Topology

variable {ι : Type} [Fintype ι] {S : System ι} {H : Bounds S}


theorem forest_nn (n : ℕ) (P : Piece H) : 0 ≤ forest n P := by
  induction n generalizing P with
  | zero => exact cost_nn P
  | succ n ih => exact sum_nonneg fun i _ => ih (step P i)

def gap (C : ℝ) := (1/(4*C+1))^2 / 2

theorem gap_pos {C : ℝ} (hc : 0 ≤ C) : 0 < gap C := by
  unfold gap
  positivity

theorem reaches_low {R : ℕ → ℝ} {C p : ℝ} (hp : 0 < p) (hr : ∀ n, 0 ≤ R n)
    (hs : ∀ᶠ n in atTop, R (n+1) ≤ R n / 2 + C*(2*p)) :
    ∃ n, R n ≤ (4*C+1)*p := by
  by_contra! hn
  obtain ⟨m,hm⟩ := eventually_atTop.mp hs
  obtain ⟨k,hk⟩ := exists_nat_gt (R m / (p/2))
  have h (j : ℕ) : R (m+j) ≤ R m - j*(p/2) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ,Nat.cast_succ]
      linarith only [ih,hn (m+j),hm (m+j) (by omega)]
  have hu := (div_lt_iff₀ (half_pos hp)).mp hk
  linarith only [hu,h k,hr (m+k)]

theorem gap_of_bounds (H : Bounds S) {C : ℝ} (hc : loss H ≤ C) :
    survivor S = 0 ∨ gap C ≤ survivor S := by
  have hC := (loss_nn H).trans hc
  have h0 : 0 ≤ survivor S := by unfold survivor;positivity
  rcases h0.eq_or_lt with h|hp
  · exact Or.inl h.symm
  right
  have ha : ∀ᶠ n in atTop, area S n < 2*survivor S :=
    (area_limit S).eventually (gt_mem_nhds (by linarith only [hp]))
  have hb : ∀ᶠ n in atTop, forest (n+1) (start H) ≤
      forest n (start H) / 2 + C*(2*survivor S) := by
    filter_upwards [ha] with n hn
    have hh := recurrence H n
    rw [one_div, inv_mul_eq_div] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul hc hn.le (h0.trans (survivor_le S n)) hC))
  obtain ⟨n,hn⟩ := reaches_low hp (fun n => forest_nn n (start H)) hb
  obtain ⟨m,hm⟩ := ha.exists
  have hi := (survivor_le S (m+n)).trans ((concentration H n m).trans
    (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)))
  have hd : 0 < 4*C+1 := by positivity
  have hs : 1/(4*C+1) ≤ √(area S m) := by
    apply (div_le_iff₀ hd).mpr
    apply le_of_mul_le_mul_right _ hp
    linarith only [hi]
  have hsq := pow_le_pow_left₀ (by positivity) hs 2
  rw [Real.sq_sqrt (by unfold area;positivity)] at hsq
  unfold gap
  linarith only [hsq,hm]

/-- One bound for a whole family, allowing different alphabet sizes
and different block lengths, and no quantitative regularity of the
survivor indicator as a function of the parameter. -/
theorem gap_uniform {A : Type*} (I : A → Type) [∀ a, Fintype (I a)]
    (S : ∀ a, System (I a)) (H : ∀ a, Bounds (S a))
    {C : ℝ} (hc : 0 ≤ C) (hu : ∀ a, loss (H a) ≤ C) :
    ∃ g : ℝ, 0 < g ∧ ∀ a, survivor (S a) = 0 ∨ g ≤ survivor (S a) :=
  ⟨gap C,gap_pos hc,fun a => gap_of_bounds (H a) (hu a)⟩

end MAIS.CoinLine.Parity.PolySize
