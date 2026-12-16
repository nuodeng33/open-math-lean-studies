import ParityTerminal

noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real Filter
open scoped Topology
variable {C ρ δ η M₀ K W k M H σ T : ℝ} {Y : ℕ → State} {U : Hidden}

/- The terminal bound needs the actual smooth potential witness, not just
the opaque V that sufficed for finite action. All threshold choices are
the same as in low_event. -/
theorem low_witness (h : Barrier C ρ δ M₀) : ∀ᶠ η : ℝ in 𝓝 (0:ℝ), 0 < η →
    ∀ Y : ℕ → State, motion η Y → (∀ n, a (Y n) ≠ 0) → Reverses Y →
    ∃ K W k H T, ∃ hx : Smooth M₀ K W k η, 3000001 ≤ H*ρ*unitFee ∧
      LowBudget M₀ H T η Y (fun i => regularI hx (Y i)) := by
  obtain ⟨K,W,σ,hh⟩ := scales_exist h.base
  obtain ⟨T,hT,hp⟩ := pays_exists hh
  let k := 4000000*K
  have hk : 0 < k := mul_pos (by norm_num) hh.Kpos
  obtain ⟨H,hH,hH',hH''⟩ := height_choice h.small hh.Kpos hk
  have hM : 0 < M₀ := by linarith only [h.base]
  filter_upwards [below (b:=1/2) (fun e => K*e*k) (by fun_prop) (by norm_num),
    below (b:=1) (fun e => 4000000000000*K*e*M₀^2) (by fun_prop) (by norm_num),
    below (b:=M₀^2/64) (fun e => K*e+W/2*e*M₀^2) (by fun_prop) (by simp;positivity),
    below (b:=1/64) (fun e => H*e) (by fun_prop) (by norm_num),
    below (b:=1/64) (fun e => 3000001*e^2) (by fun_prop) (by norm_num),
    below (b:=1/8) (fun e => e^2*cost K W*T) (by fun_prop) (by norm_num),
    below (b:=σ) (fun e => 8*e*cost K W*(T+1)) (by fun_prop) (by simpa using hh.tiny),
    below (b:=σ) (fun e => 2000000*e*M₀^2*(T+1)) (by fun_prop) (by simpa using hh.tiny),
    below (b:=1) (fun e => 2000000*W*e*(T+1)) (by fun_prop) (by norm_num),
    gt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with η h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  intro he Y hy ha hr
  have hx : Smooth M₀ K W k η := ⟨h.base,hh.Kpos,hh.Wpos,le_rfl,h1,h2,he⟩
  refine ⟨K,W,k,H,T,hx,hH'',hT,hH,h4,h5,?_,?_,?_,?_⟩
  · exact fun n hn => regular_lo hx _ hn.le h3
  · exact fun n _ => regular_hi hx _ hH'
  · exact fun _ _ hl hb ht => reserve_short hx hy h6 hl hb ht
  · exact fun _ _ hl hb hd hg => reserve_long hx hh hy ha hr hT hp h10.le h7 h8 h9 hl hb hd hg


theorem cofinal_trade {V w c : ℕ → ℝ} {e : ℝ}
    (hv : Tendsto V atTop (𝓝 e)) (hm : Monotone c)
    (ht : ∀ᶠ n in atTop, w n = V n+c n)
    (hs : ∀ j, ∃ r, j < r ∧ w r ≤ w j) (i : ℕ) :
    e + c i ≤ w 0 := by
  have hh (n : ℕ) : ∃ j ≥ n, w j ≤ w 0 := by
    induction n with
    | zero => exact ⟨0,le_rfl,le_rfl⟩
    | succ n ih =>
      obtain ⟨j,hj,hj'⟩ := ih
      obtain ⟨k,hk,hk'⟩ := hs j
      exact ⟨k,Nat.succ_le_of_lt (hj.trans_lt hk),hk'.trans hj'⟩
  by_contra! h
  have ht' := (hv.add_const (c i)).eventually (lt_mem_nhds h)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.and ht')
  obtain ⟨j,hj,hj'⟩ := hh (max i n)
  obtain ⟨he,hf⟩ := hn j ((le_max_right i n).trans hj)
  exact not_le.mpr hf ((add_le_add le_rfl (hm ((le_max_left i n).trans hj))).trans (he ▸ hj'))

theorem terminal_account (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 4000000*η ≤ ρ)
    (hy : motion η Y) (ha : ∀ n, a (Y n) ≠ 0) (hr : Reverses Y)
    (hx : Smooth M₀ K W k η) (hg : 3000001 ≤ H*ρ*unitFee)
    (hb : LowBudget M₀ H T η Y (fun i => regularI hx (Y i)))
    (hz : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (n : ℕ) :
    size U+spent η Y n+127/64*(a (Y 0))^2 ≤ energy (unpack (Y 0)) := by
  have hv := regular_terminal hx hz hu (finite_balance he hy hz hu)
  let F := fun i => regularI hx (Y i)
  have hm : 0 < M₀ := by linarith [h.base]
  have hV : ∀ᶠ j in atTop, splice M₀ H η Y F j = F j+spent η Y j := by
    filter_upwards [hz.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < M₀ by simpa using hm))] with j hj
    rw [splice,if_pos hj]
  have h1 := cofinal_trade hv (spent_mono η Y) hV (splice_next h he ht hy ha hr hb hg) n
  have h2 : splice M₀ H η Y F 0 ≤ liftI H η (Y 0) := by
    rw [splice, show spent η Y 0=0 by simp [spent],add_zero]
    split
    · next hj => exact hb.hi 0 hj
    · exact le_rfl
  have h3 := h1.trans h2
  rw [energy_row]
  unfold liftI imbalance at h3
  unfold size at h3 ⊢
  linarith only [h3,mul_le_mul_of_nonneg_right hb.Hsmall (sq_nonneg (a (Y 0)))]

end MAIS.CoinLine.Parity
