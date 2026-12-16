import ParityFund
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

variable {C ρ δ M₀ H η T : ℝ} {Y : ℕ → State} {V : ℕ → ℝ}

theorem splice_next (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 4000000*η ≤ ρ)
    (hy : motion η Y) (ha : ∀ n, a (Y n) ≠ 0) (hr : Reverses Y)
    (b : LowBudget M₀ H T η Y V) (hlarge : 3000001 ≤ H*ρ*unitFee) (l : ℕ) :
    ∃ r, l < r ∧ splice M₀ H η Y V r ≤ splice M₀ H η Y V l := by
  classical
  rcases lt_or_ge (|a (Y l)|) M₀ with hl|hl
  swap
  · exact ⟨l+1,Nat.lt_succ_self _,splice_high h he ht hy hr hl b hlarge⟩
  have ex : ∃ k, l ≤ k ∧ (M₀ ≤ |a (Y k)| ∨ T ≤ meter Y k - meter Y l) := by
    obtain ⟨j,hj,hq⟩ := meter_cross he hy ha hr l T
    exact ⟨j,hj,Or.inr hq⟩
  let r := Nat.find ex
  have hx : l ≤ r ∧ (M₀ ≤ |a (Y r)| ∨ T ≤ meter Y r - meter Y l) := Nat.find_spec ex
  have hlr : l < r := by
    refine lt_of_le_of_ne hx.1 ?_
    intro e
    rw [←e] at hx
    rcases hx.2 with h'|h' <;> linarith [b.Tpos]
  have hprev (k : ℕ) (hk : l ≤ k) (hk' : k < r) :
      |a (Y k)| < M₀ ∧ meter Y k-meter Y l < T := by
    have h0 : ¬ (M₀ ≤ |a (Y k)| ∨ T ≤ meter Y k - meter Y l) :=
      fun hv => Nat.find_min ex hk' ⟨hk,hv⟩
    exact ⟨lt_of_not_ge (mt Or.inl h0),lt_of_not_ge (mt Or.inr h0)⟩
  have hk : l ≤ r-1 := by omega
  have hk' : r-1 < r := by omega
  have hstep : r-1+1=r := by omega
  refine ⟨r,hlr,?_⟩
  conv_rhs => rw [splice,if_pos hl]
  by_cases hh : |a (Y r)| < M₀
  · rw [splice,if_pos hh]
    have hq := meter_inc Y (r-1)
    rw [hstep] at hq
    apply b.long l r hx.1 _ (hx.2.resolve_left hh.not_ge)
    · linarith [R_le (Y (r-1)),(hprev _ hk hk').2]
    · intro k h1 h2
      rcases h2.eq_or_lt with e|h'
      · exact e.symm ▸ hh
      · exact (hprev _ h1 h').1
  · have h1 := b.short l (r-1) hk (fun i hi hi' =>
      (hprev i hi (hi'.trans_lt hk')).1) (hprev _ hk hk').2
    have h2 := splice_enter h he ht hy hr (hprev _ hk hk').1
      (show M₀ ≤ |a (Y (r-1+1))| by rw [hstep];exact not_lt.mp hh) b
    rw [hstep] at h2
    linarith

theorem cofinal_lower {w c : ℕ → ℝ} {B : ℝ} (hm : Monotone c)
    (hx : ∀ j, ∃ k ≥ j, c k ≤ w k+B)
    (hh : ∀ i, c i ≤ w i+B ∨ w (i+1) ≤ w i) (n : ℕ) : c n ≤ w n+B := by
  obtain ⟨k,hk,hc⟩ := hx n
  by_contra! e
  have q (i : ℕ) (hi : n ≤ i) : w i+B < c i := by
    induction i,hi using Nat.le_induction with
    | base => exact e
    | succ i hi ih =>
      have h := (hh i).resolve_left ih.not_ge
      linarith [hm (Nat.le_succ i)]
  exact hc.not_gt (q k hk)

theorem cofinal_upper {w c : ℕ → ℝ} {B : ℝ} (hm : Monotone c)
    (hh : ∀ i, c i ≤ w i+B)
    (h : ∀ j, ∃ k, j < k ∧ w k ≤ w j) (n : ℕ) : c n ≤ w 0+B := by
  have q (i : ℕ) : ∃ k, i ≤ k ∧ w k ≤ w 0 := by
    induction i with
    | zero => exact ⟨0,le_rfl,le_rfl⟩
    | succ i ih =>
      obtain ⟨j,hj,hj'⟩ := ih
      obtain ⟨k,hk,hk'⟩ := h j
      exact ⟨k,hj.trans_lt hk,hk'.trans hj'⟩
  obtain ⟨k,hk,hk'⟩ := q n
  linarith [hm hk,hh k]

theorem splice_bound (h : Barrier C ρ δ M₀) (he : 0 < η) (he' : η ≤ ηA)
    (ht : 4000000*η ≤ ρ) (hy : motion η Y) (ha : ∀ n, a (Y n) ≠ 0) (hr : Reverses Y)
    (b : LowBudget M₀ H T η Y V) (hlarge : 3000001 ≤ H*ρ*unitFee) :
    ∃ B : ℝ, ∀ n, spent η Y n ≤ B := by
  let w := splice M₀ H η Y V
  have low (j : ℕ) (hj : |a (Y j)| < M₀) : spent η Y j ≤ w j + 2*M₀^2 := by
    have h0 := b.lo j hj
    unfold w splice
    rw [if_pos hj]
    have hu := pow_le_pow_left₀ (abs_nonneg _) hj.le 2
    rw [sq_abs] at hu
    unfold imbalance at h0
    linarith [sq_nonneg (u (Y j)).1,sq_nonneg (u (Y j)).2.1,
      sq_nonneg (u (Y j)).2.2,sq_nonneg M₀]
  have hf (j : ℕ) : ∃ k ≥ j, spent η Y k ≤ w k + 2*M₀^2 := by
    obtain ⟨k,hk,hk'⟩ := hr j
    refine ⟨k,hk,?_⟩
    by_cases hx : |a (Y k)| < M₀
    · exact low k hx
    unfold w splice
    rw [if_neg hx,liftI]
    rw [hy k] at hk'
    have h0 := coercive he he' (Y k) hk'
    have hp := mul_nonneg (mul_pos b.Hpos he).le (sq_nonneg (a (Y k)))
    linarith [sq_nonneg ‖u (Y k)‖,sq_nonneg M₀]
  have hg (j : ℕ) : spent η Y j ≤ w j + 2*M₀^2 ∨ w (j+1) ≤ w j := by
    rcases lt_or_ge (|a (Y j)|) M₀ with hh|hh
    · exact Or.inl (low j hh)
    · exact Or.inr (splice_high h he ht hy hr hh b hlarge)
  exact ⟨w 0+2*M₀^2,cofinal_upper (spent_mono η Y) (cofinal_lower (spent_mono η Y) hf hg)
    (splice_next h he ht hy ha hr b hlarge)⟩

end MAIS.CoinLine.Parity
