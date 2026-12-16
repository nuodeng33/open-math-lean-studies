import ParitySparseCode
/-! Multiplicative drift forces sparse switching for every shifted prefix,
including any finite number of initial exceptions. -/
/-! Unequal-neutral exits, projection note §4. Only kernel-checked finite
coding and ordinary Haar change of variables; no stationarity assumption. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open History Filter Set Finset
open scoped Classical Topology

def jump (s : ℕ → Bool) (i : ℕ) : ℕ :=
  if 0 < i ∧ s i = s (i-1) then 0 else 1
def cost (s : ℕ → Bool) (n : ℕ) := ∑ i ∈ Finset.range n, jump s i

theorem word_cost (s : ℕ → Bool) (n : ℕ) :
    (marks (edits (fun i : Fin n => s i.val))).card = cost s n := by
  unfold cost marks
  rw [←Fin.sum_univ_eq_sum_range,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold jump edits
  by_cases hi : 0 < i.val <;> by_cases hs : s i.val = s (i.val-1) <;> simp [hi,hs]

theorem cost_succ (s : ℕ → Bool) (n : ℕ) :
    cost s (n+1+1) = cost s (n+1) + if s n = s (n+1) then 0 else 1 := by
  rw [cost,cost,Finset.sum_range_succ]
  simp only [jump,Nat.succ_pos,Nat.add_sub_cancel,true_and,show s (n+1) = s n ↔ s n = s (n+1) from eq_comm]

def Growth (s : ℕ → Bool) (W : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∀ a : ℝ, 0<a → a<1 → ∀ᶠ n : ℕ in atTop,
    a * γ^(if s n = s (n+1) then 0 else 1 : ℕ) * W n ≤ W (n+1)

theorem rare_of_growth {s : ℕ → Bool} {W : ℕ → ℝ} {γ : ℝ}
    (hg : 1 < γ) (hp : ∀ᶠ n in atTop, 0 < W n)
    (ht : Tendsto W atTop (𝓝 0)) (hh : Growth s W γ) : Rare s := by
  intro K hK
  have hg0 := zero_lt_one.trans hg
  obtain ⟨a,ha,ha1,hag⟩ : ∃ a : ℝ, 0<a ∧ a<1 ∧ 1<a^K*γ := by
    have ht' : Tendsto (fun a : ℝ => a^K*γ) (𝓝[<] 1) (𝓝 (1^K*γ)) :=
      (show ContinuousAt (fun a : ℝ => a^K*γ) 1 by fun_prop).continuousWithinAt
    rw [one_pow,one_mul] at ht'
    exact (show ∀ᶠ a : ℝ in 𝓝[<] 1, 0<a ∧ a<1 ∧ 1<a^K*γ from
      ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
        (eventually_mem_nhdsWithin.and (ht'.eventually (lt_mem_nhds hg))))).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.and (hh a ha ha1))
  let C := a^N * γ^(cost s (N+1)) / W N
  have hpN := (hN N le_rfl).1
  have hc (n : ℕ) (h : N ≤ n) : a^n * γ^(cost s (n+1)) ≤ C * W n := by
    induction n,h using Nat.le_induction with
    | base => unfold C;rw [div_mul_cancel₀ _ hpN.ne']
    | succ n h ih =>
      rw [cost_succ s n,pow_succ,pow_add]
      have hnext := (hN n h).2
      calc
        _ = (a * γ^(if s n = s (n+1) then 0 else 1 : ℕ)) * (a^n * γ^(cost s (n+1))) := by ring
        _ ≤ (a * γ^(if s n = s (n+1) then 0 else 1 : ℕ)) * (C * W n) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = C * ((a * γ^(if s n = s (n+1) then 0 else 1 : ℕ)) * W n) := by ring
        _ ≤ C * W (n+1) := mul_le_mul_of_nonneg_left hnext (by unfold C;positivity)
  have hn : Tendsto (fun n : ℕ => K*n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => Nat.le_mul_of_pos_left n hK) tendsto_id
  have hlim := (ht.comp hn).const_mul C
  rw [mul_zero] at hlim
  filter_upwards [hn.eventually (eventually_ge_atTop N),hlim.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hlt
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [word_cost]
  by_contra! hbad
  have hmore : cost s (K*n) ≤ cost s (K*n+1) := by rw [cost,cost,sum_range_succ];omega
  have hbad' := pow_le_pow_right₀ hg.le (hbad.le.trans hmore)
  have h1 := one_le_pow₀ (n:=n) hag.le
  rw [mul_pow,←pow_mul] at h1
  exact (not_le.mpr hlt) (h1.trans ((mul_le_mul_of_nonneg_left hbad' (by positivity)).trans (hc _ hn)))

#print axioms rare_of_growth
end MAIS.CoinLine.Parity.Sparse

/-! Unequal-neutral exits, projection note §4. Only kernel-checked finite
coding and ordinary Haar change of variables; no stationarity assumption. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open History Filter Set Finset
open scoped Classical Topology

/-- Only one kind of exit needs a fixed positive gain. The weight on the
two letters shares this gain symmetrically, also controlling the opposite
exit. There is no assumed uniform upper bound on W/P. -/
theorem rare_of_exits {s : ℕ → Bool} {W : ℕ → ℝ} {b : ℝ}
    (hb : 1 < b) (hp : ∀ᶠ n in atTop, 0 < W n)
    (ht : Tendsto W atTop (𝓝 0))
    (hl : ∀ a : ℝ, 0<a → a<1 → ∀ᶠ n : ℕ in atTop, a*W n ≤ W (n+1))
    (hu : ∀ᶠ n : ℕ in atTop, s n=true → s (n+1)=false → b*W n ≤ W (n+1)) :
    ∀ N : ℕ, Rare (fun n => s (N+n)) := by
  let γ := Real.sqrt b
  have hg : 1 < γ := (Real.lt_sqrt zero_le_one).mpr (by simpa only [one_pow] using hb)
  have hg0 := zero_lt_one.trans hg
  have hg2 : γ^2 = b := Real.sq_sqrt (by linarith)
  let V := fun n => (if s n then γ else 1) * W n
  have hpV : ∀ᶠ n in atTop, 0 < V n := hp.mono fun n hn => by
    unfold V;split <;> positivity
  have hv : Tendsto V atTop (𝓝 0) := by
    have hlim := ht.const_mul γ
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim (hpV.mono fun _ h => h.le) ?_
    filter_upwards [hp] with n hn
    exact mul_le_mul_of_nonneg_right (by split <;> first | exact le_rfl | exact hg.le) hn.le
  have hG : Growth s V γ := by
    intro a ha ha1
    filter_upwards [hp,hu,hl a ha ha1] with n hn hhn hlo
    cases h : s n <;> cases h' : s (n+1) <;> simp [V,h,h']
    · exact hlo
    · nlinarith [mul_le_mul_of_nonneg_left hlo hg0.le]
    · have hj := hhn h h'
      rw [←hg2] at hj
      nlinarith [mul_le_mul_of_nonneg_right ha1.le (show 0 ≤ γ^2 * W n by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_left hlo hg0.le]
  intro N
  have hN : Tendsto (fun n : ℕ => N+n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => Nat.le_add_left n N) tendsto_id
  exact rare_of_growth hg (hN.eventually hpV) (hv.comp hN)
    (fun a ha ha1 => hN.eventually (hG a ha ha1))

/-- First-order normal form (8) plus its two pointwise comparisons. -/
theorem projection_rare {s : ℕ → Bool} {W P : ℕ → ℝ} {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d)
    (hp : ∀ᶠ n in atTop, 0 < P n ∧ P n/2 ≤ W n)
    (ht : Tendsto W atTop (𝓝 0))
    (hx : ∀ᶠ n : ℕ in atTop, s n=true → s (n+1)=false → W n ≤ d*P n)
    (hr : Tendsto (fun n => (W (n+1)-W n)/P n - (if s n then c else 0)) atTop (𝓝 0)) :
    ∀ N : ℕ, Rare (fun n => s (N+n)) := by
  have hW : ∀ᶠ n in atTop, 0 < W n := hp.mono fun n hn => (half_pos hn.1).trans_le hn.2
  refine rare_of_exits (b:=1+c/(2*d)) (by linarith [show 0<c/(2*d) by positivity]) hW ht ?_ ?_
  · intro a ha ha1
    filter_upwards [hp,hr.eventually (lt_mem_nhds (show (a-1)/2 < 0 by linarith))]
      with n hn h
    have hq : (a-1)/2 < (W (n+1)-W n)/P n := by
      split at h <;> linarith
    rw [lt_div_iff₀ hn.1] at hq
    nlinarith [mul_le_mul_of_nonpos_left hn.2 (sub_nonpos.mpr ha1.le)]
  · filter_upwards [hp,hx,hr.eventually (lt_mem_nhds (show -(c/2)<0 by linarith))]
      with n hn h hq
    intro h1 h2
    specialize h h1 h2
    simp only [h1,↓reduceIte] at hq
    have hh : c/2 < (W (n+1)-W n)/P n := by linarith
    rw [lt_div_iff₀ hn.1] at hh
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    have hl : c*W n/(2*d) ≤ c/2*P n := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h hc.le]
    linarith

#print axioms projection_rare
end MAIS.CoinLine.Parity.Sparse

/-! No limsup of the imbalance is needed. If the reserve drops below a
fixed fraction of the actual positive readout, the reserve inequality
persists and the next readout grows, contradicting convergence. -/
/-! Unequal-neutral exits, projection note §4. Only kernel-checked finite
coding and ordinary Haar change of variables; no stationarity assumption. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open History Filter Set Finset
open scoped Classical Topology

theorem reserve_floor {P W D L : ℕ → ℝ} {κ θ : ℝ}
    (hk : 0 < κ) (hh : 0 < θ) (he : θ*κ ≤ 1)
    (hp : ∀ n, 0 < P n) (ht : Tendsto P atTop (𝓝 0))
    (hl : ∀ᶠ n in atTop, 0 ≤ L n)
    (hd : ∀ᶠ n in atTop, P n - W n ≤ θ*(D n + κ/4*P n))
    (hr : Tendsto (fun n => (W (n+1)-W n)/P n - (1-θ*κ)*L n) atTop (𝓝 0))
    (ha : Tendsto (fun n => (P (n+1)-P n-κ*D n)/P n - L n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, P n/2 ≤ W n := by
  let α := 1-θ*κ/2
  have hα : 1/2 ≤ α := by unfold α; linarith
  have hα' : 1-θ*κ ≤ α := by unfold α; nlinarith
  have hα0 : 0 < α := by linarith
  have hStep : ∀ᶠ n in atTop, W n < α*P n →
      W (n+1) < α*P (n+1) ∧ P n ≤ P (n+1) := by
    filter_upwards [hl,hd,
      hr.eventually (gt_mem_nhds (show 0 < α*κ^2/8 by positivity)),
      ha.eventually (lt_mem_nhds (show -(κ^2/8) < 0 by exact neg_neg_of_pos (by positivity)))]
      with n hl' hd' hr' ha' hw
    have hD : κ/4 * P n < D n := by
      apply lt_of_mul_lt_mul_left _ hh.le
      unfold α at hw
      linarith only [hw,hd']
    have hP : (1+L n+κ^2/8)*P n < P (n+1) := by
      have ho : L n-κ^2/8 < (P (n+1)-P n-κ*D n)/P n := by
        linarith
      rw [lt_div_iff₀ (hp n)] at ho
      linarith only [ho,mul_lt_mul_of_pos_left hD hk]
    constructor
    · have hW : W (n+1)-W n < (α*L n+α*κ^2/8)*P n := by
        apply (div_lt_iff₀ (hp n)).mp
        linarith only [hr',mul_le_mul_of_nonneg_right hα' hl']
      linarith only [hW,hw,mul_lt_mul_of_pos_left hP hα0]
    · exact le_trans (le_mul_of_one_le_left (hp n).le (by nlinarith)) hP.le
  obtain ⟨N,hN⟩ := eventually_atTop.mp hStep
  filter_upwards [eventually_ge_atTop N] with n hn
  by_contra! h
  have hg (m : ℕ) (hm : n ≤ m) : W m < α*P m ∧ P n ≤ P m := by
    induction m,hm using Nat.le_induction with
    | base => exact ⟨by linarith [mul_le_mul_of_nonneg_right hα (hp n).le],le_rfl⟩
    | succ m hm ih =>
      have he' := hN m (hn.trans hm) ih.1
      exact ⟨he'.1,ih.2.trans he'.2⟩
  exact (hp n).not_ge (ge_of_tendsto ht ((eventually_ge_atTop n).mono fun m hm => (hg m hm).2))

#print axioms reserve_floor
end MAIS.CoinLine.Parity.Sparse
