import ParityRun

noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

structure Barrier (C ρ δ M₀ : ℝ) : Prop where
  charge : ChargeOK C
  unit : 1 ≤ C
  small : 0 < ρ
  max : ρ ≤ 1
  pos : 0 < δ
  gain : C*δ ≤ 1/100
  buffer : ρ+12000000*C*ρ ≤ δ
  base : 1 ≤ M₀
  scale : 8*C ≤ ρ*M₀^2*unitFee

theorem barrier_exists : ∃ C ρ δ M₀, Barrier C ρ δ M₀ := by
  obtain ⟨C,hC,h⟩ := all_appearances
  have hc : 0 < C := by linarith
  let δ := 1/(100*C)
  have hd : 0 < δ := by unfold δ;positivity
  let ρ := δ/(1+12000000*C)
  have hr : 0 < ρ := by unfold ρ;positivity
  let A := 8*C/(ρ*unitFee)
  have ha : 0 < A := by have := fee_pos;unfold A;positivity
  refine ⟨C,ρ,δ,A+1,h,hC,hr,?_,hd,?_,?_,by linarith,?_⟩
  · unfold ρ
    apply (div_le_iff₀ (by positivity)).mpr
    have hh : δ ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ)<100*C)).mpr (by linarith)
    linarith
  · unfold δ
    apply le_of_eq
    field_simp
  · have h0 : ρ*(1+12000000*C)=δ := div_mul_cancel₀ _ (by positivity)
    linarith
  · have hh : A ≤ (A+1)^2 := by nlinarith
    have hh' := (div_le_iff₀ (mul_pos hr fee_pos)).mp hh
    linarith

variable {C ρ δ M₀ M η s : ℝ} {Y : ℕ → State} {l r : ℕ} {S : State}

theorem Barrier.scaled (h : Barrier C ρ δ M₀) (hm : M₀ ≤ M) :
    8*C ≤ ρ*M^2*unitFee := by
  have hl : 0 ≤ M₀ := by linarith [h.base]
  exact h.scale.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hm 2) h.small.le) fee_pos.le)

theorem wrong_charge (h : Barrier C ρ δ M₀) (he : 0 < η) (hm : M₀ ≤ M)
    (ha : Align s S) (hb : M/2 ≤ |a S|) (hw : ¬ Capped s S 0) :
    (C*(1/ρ))*(η*P s S) ≤ (1/2)*τ η S := by
  have hr := h.small
  have hc : 0 < C := by linarith [h.unit]
  have hp : 0 < M := by linarith [h.base]
  have hs : 0 < |a S| := by linarith
  have ht : M^2 ≤ 4*|a S| ^2 := by nlinarith
  have hu := mul_le_mul ht (wrong_mass ha hw) fee_pos.le (by positivity)
  have hv : C*(1/ρ) ≤ |a S| ^2*R S/2 := by
    rw [←div_eq_mul_one_div,(div_le_iff₀ hr)]
    linarith [h.scaled hm,mul_le_mul_of_nonneg_left hu hr.le]
  apply le_of_mul_le_mul_left _ hs
  have hj := mul_le_mul_of_nonneg_left (correct_le ha) (show 0 ≤ C*(1/ρ)*η by positivity)
  unfold τ
  linarith only [hj,mul_le_mul_of_nonneg_left hv he.le]

theorem wrong_run (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : η ≤ ρ)
    (hm : M₀ ≤ M) (hy : motion η Y) (hs : Signs s) (hl : l ≤ r)
    (hb : Band s M Y l r) (hc : Capped s (Y l) (ρ*M))
    (hw : ∀ i, l ≤ i → i < r → ¬ Capped s (Y i) 0) :
    time η Y r-time η Y l ≤ 6*C*ρ*M := by
  have hr := h.small
  have hp : 0 < M := by linarith [h.base]
  have hC : 0 ≤ C := by linarith [h.unit]
  have hx := h.charge he (show 0 < 1/ρ by positivity) hp (mul_pos hr hp).le hy hs hl hb hc
  rw [Charge,show M/(1/ρ) = M*ρ by rw [one_div,div_inv_eq_mul]] at hx
  have hu : (C*(1/ρ))*(bank η s Y r-bank η s Y l) ≤ (1/2)*(time η Y r-time η Y l) := by
    rw [mul_sub,mul_sub]
    apply chain_le (f:=fun n => (C*(1/ρ))*bank η s Y n) (g:=fun n => (1/2)*time η Y n) hl
    intro i hi hi'
    rw [←mul_sub,←mul_sub,db,dt]
    exact wrong_charge h he hm (hb i hi hi').1 (hb i hi hi').2.1 (hw i hi hi')
  linarith only [hx,hu,mul_le_mul_of_nonneg_left ht (mul_nonneg hC hp.le)]

theorem cap_restart (he : 0 < η) (ht : 2000000*η ≤ ρ) (hy : motion η Y) (hl : l ≤ r)
    (hb : Band s M Y l r) (hc : Capped s (Y l) (ρ*M)) :
    ∃ j, l ≤ j ∧ j ≤ r ∧ Capped s (Y j) (ρ*M) ∧
      ∀ i, j ≤ i → i < r → ¬ Capped s (Y i) 0 := by
  induction r,hl using Nat.le_induction with
  | base => exact ⟨l,le_rfl,le_rfl,hc,by intro i hi hi';omega⟩
  | succ k hk ih =>
    by_cases hw : Capped s (Y k) 0
    · refine ⟨k+1,hk.trans (Nat.le_succ _),le_rfl,?_,by intro i hi hi';omega⟩
      intro i hi
      have hx := (abs_le.mp (trip he hy i (Nat.le_succ k))).2
      rw [dt] at hx
      have hv := (hb k hk (Nat.lt_succ_self _)).2.2
      linarith [τ_le he hv,hw i hi,mul_le_mul_of_nonneg_right ht ((abs_nonneg _).trans hv)]
    · obtain ⟨j,hj,hj',hp,hq⟩ := ih (hb.sub le_rfl (Nat.le_succ _))
      refine ⟨j,hj,hj'.trans (Nat.le_succ _),hp,?_⟩
      intro i hi hi'
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with h|h
      · exact hq i hi h
      · exact h.symm ▸ hw

theorem cap_all (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 2000000*η ≤ ρ)
    (hm : M₀ ≤ M) (hy : motion η Y) (hs : Signs s) (hl : l ≤ r)
    (hb : Band s M Y l r) (hc : Capped s (Y l) (ρ*M)) :
    Capped s (Y r) (δ*M) := by
  obtain ⟨j,hj,hj',hp,hq⟩ := cap_restart he ht hy hl hb hc
  have hu := wrong_run h he (by linarith) hm hy hs hj' (hb.sub hj le_rfl) hp hq
  have hM : 0 < M := by linarith [h.base]
  intro i hi
  linarith [(abs_le.mp (trip he hy i hj')).2, hp i hi,mul_le_mul_of_nonneg_right h.buffer hM.le]

end MAIS.CoinLine.Parity
