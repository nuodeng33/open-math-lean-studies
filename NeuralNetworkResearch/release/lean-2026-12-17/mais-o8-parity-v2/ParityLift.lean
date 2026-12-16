import ParityHigh
/-! A single spliced Lyapunov function can pay for high states one step
    at a time. This does not assume that high runs are bounded in length. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

variable {C ρ δ M₀ H η s : ℝ} {Y : ℕ → State} {l : ℕ} {S : State}

theorem pick_sign (S : State) : ∃ s, Align s S := by
  rcases le_total 0 (a S) with h|h
  · exact ⟨1,Or.inl rfl,by rw [abs_of_nonneg h,one_mul]⟩
  · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos h];ring⟩

theorem high_not_capped (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 4000000*η ≤ ρ)
    (hy : motion η Y) (hr : Reverses Y) (hs : Align s (Y l)) (hm : M₀ ≤ |a (Y l)|) :
    ¬ Capped s (Y l) (ρ*|a (Y l)|) := by
  intro hc
  have hx := high_stays h he ht hy hs hm hc
  obtain ⟨n,hn,hf⟩ := hr l
  have h1 := hx n hn
  have h2 := hx _ (hn.trans (Nat.le_succ _))
  rcases hs.1 with e|e
  · rw [e] at h1 h2
    exact (hf.mp (by linarith [h.base])) (by linarith [h.base])
  · rw [e] at h1 h2
    have h3 : ¬0 < a (Y n) := by linarith [h.base]
    linarith [hf.mpr h3,h.base]

theorem high_slope (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 4000000*η ≤ ρ)
    (hy : motion η Y) (hr : Reverses Y) (hm : M₀ ≤ |a (Y l)|) :
    2*a (Y l)*G (Y l) ≤ -(ρ*unitFee)*(a (Y l))^2 := by
  obtain ⟨s,hs⟩ := pick_sign (Y l)
  have hx := high_not_capped h he ht hy hr hs hm
  unfold Capped at hx
  push_neg at hx
  obtain ⟨i,hi,hz⟩ := hx
  have hb := wrong_lower hs hi ((mul_nonneg h.small.le (abs_nonneg _)).trans_lt hz)
  have h0 := (mul_le_mul_of_nonneg_left hz.le fee_pos.le).trans hb
  have hv : a (Y l)*G (Y l) = |a (Y l)| * (P s (Y l)-P (-s) (Y l)) := by
    rw [←P_diff hs.1]
    conv_lhs => rw [hs.2]
    ring
  have hk := mul_le_mul_of_nonneg_left h0 (abs_nonneg (a (Y l)))
  have hh := h.scaled hm
  rw [sq_abs] at hh
  have hsq := congrArg ((ρ*unitFee)*·) (sq_abs (a (Y l)))
  rw [mul_assoc,hv]
  linarith only [correct_le hs,hk,hh,h.unit,hsq]

theorem entrance_cost (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 4000000*η ≤ ρ)
    (hy : motion η Y) (hr : Reverses Y)
    (hl : |a (Y l)| < M₀) (hm : M₀ ≤ |a (Y (l+1))|) :
    |a (Y (l+1))|/2 ≤ |a (Y (l+1))-a (Y l)| := by
  obtain ⟨s,hs⟩ := pick_sign (Y (l+1))
  by_contra! hsmall
  have hv : M₀/2 ≤ s*a (Y l) := by
    have hh := abs_le.mp hsmall.le
    have hu := hs.read
    rcases hs.1 with e|e <;> rw [e] at hu ⊢ <;> linarith
  have ha := hs.1.align_of_pos ((show 0 < M₀/2 by linarith [h.base]).trans_le hv)
  apply high_not_capped h he ht hy hr hs hm
  rw [ha.read] at hv
  exact rise_cap h he ht hm hy ha hv (hl.le.trans hm)
    (by rw [ha.read,hs.read];exact hl.le.trans hm)

theorem imbalance_residual (he : 0 < η) (S : State) :
    imbalance (update L eps η S)-imbalance S+(η*G S)^2 ≤ 3000000*(τ η S)^2 := by
  have h0 := cancellation η S
  rw [←show a (update L eps η S)-a S = η*G S by rw [G_step,add_sub_cancel_left]]
  apply le_trans _ (size_cap he S)
  simp only [size,Prod.fst_sub,Prod.snd_sub,imbalance]
  linarith only [h0]

def liftI (H η : ℝ) (S : State) := imbalance S+H*η*(a S)^2

theorem high_lift (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 4000000*η ≤ ρ)
    (hy : motion η Y) (hr : Reverses Y) (hm : M₀ ≤ |a (Y l)|)
    (hH : 0 < H) (hlarge : 3000001 ≤ H*ρ*unitFee) (hsmall : H*η ≤ 1/2) :
    liftI H η (Y (l+1)) + η^2*(a (Y l))^2 + (η*G (Y l))^2/2 ≤ liftI H η (Y l) := by
  have hi := imbalance_residual he (Y l)
  have hq := pow_le_pow_left₀ (τ_nn he (Y l)) (τ_le he (le_refl _)) 2
  rw [mul_pow,sq_abs] at hq
  have h1 := mul_le_mul_of_nonneg_left (high_slope h he ht hy hr hm) (mul_nonneg hH.le (sq_nonneg η))
  have h2 := mul_le_mul_of_nonneg_right hlarge (mul_nonneg (sq_nonneg η) (sq_nonneg (a (Y l))))
  have h3 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (η*G (Y l)))
  unfold liftI
  rw [hy l,G_step]
  linarith only [hi,hq,h1,h2,h3]

end MAIS.CoinLine.Parity
