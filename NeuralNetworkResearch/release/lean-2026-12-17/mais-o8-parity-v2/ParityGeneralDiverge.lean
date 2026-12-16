import ParityGeneralFinite
/-! # Exact step bound on the divergent separator branch -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


def mass (L : ℕ) (ε : ℝ) (S : State) := ∑ i ∈ live L (u S), Mixed.residual ε S i
def imbalance (S : State) :=
  (u S).1^2+(u S).2.1^2+(u S).2.2^2-(a S)^2

theorem cap_positive (L : ℕ) : 0 < B L := by unfold B; positivity
theorem cap_large (L : ℕ) : 1 ≤ B L := by unfold B; linarith [Nat.cast_nonneg (α:=ℝ) L]
theorem mass_nonneg (hp : Epsilon ε) (S : State) : 0 ≤ mass L ε S :=
  sum_nonneg fun i _ => (res_pos hp.1 hp.2 S i).le
theorem mass_le_diss (hp : Epsilon ε) (S : State) : mass L ε S ≤ diss L ε S :=
  sum_le_sum fun i _ => flux_lower hp S i
theorem mass_le_one (hp : Epsilon ε) (hL : 0 < L) (S : State) : mass L ε S ≤ 1 :=
  res_mass hL hp.1 hp.2 S (u S)
theorem diss_ge_zero (hp : Epsilon ε) (S : State) : 0 ≤ diss L ε S :=
  (mass_nonneg hp S).trans (mass_le_diss hp S)

theorem raw_control (hp : Epsilon ε) (S : State) (v : Datum L→ℝ) {F : ℝ}
    (hf : ∀ i, |v i| ≤ F) :
    |∑ i ∈ live L (u S), flow ε S i*v i| ≤ F*mass L ε S := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mass, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_flow hp,mul_comm F]
  exact mul_le_mul_of_nonneg_left (hf i) (res_pos hp.1 hp.2 S i).le

theorem absolute_caps (hp : Epsilon ε) (hL : 0 < L) {η : ℝ} (hη : 0 < η)
    (hs : η ≤ stepsize L) : η*(B L)^3 ≤ 1/512 ∧ η*2*(L:ℝ) ≤ 1 := by
  have hd : 0 < (512:ℝ)*(B L)^3 := by have := cap_positive L; positivity
  unfold stepsize at hs
  have hc := (le_div_iff₀ hd).mp hs
  have hb : (2:ℝ)*L ≤ (B L)^3 := by
    have hl := cap_large L
    have hz := (cap_positive L).le
    have h₁ := mul_le_mul_of_nonneg_right hl hz
    have h₂ := mul_le_mul_of_nonneg_right hl (sq_nonneg (B L))
    have hv : B L ≤ (B L)^3 := by linarith only [h₁,h₂]
    unfold B at hv ⊢
    linarith
  exact ⟨by linarith only [hc],by linarith only [hc,mul_le_mul_of_nonneg_left hb hη.le]⟩

theorem large_coords (hp : Epsilon ε) {η : ℝ} (hη : 0 < η)
    {Y : ℕ → State} (hy : motion L ε η Y) (ha : ∀ n, 0 < a (Y n))
    (ht : Tendsto (ts Y) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 ≤ ts Y n ∧ |(u (Y n)).1| ≤ (1+δ)*ts Y n ∧
      |(u (Y n)).2.1| ≤ ((L:ℝ)+1)*ts Y n ∧ |(u (Y n)).2.2| ≤ ((L:ℝ)+2)*ts Y n := by
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((|(u (Y 0)).1|-ts Y 0)/δ)),
    ht.eventually (eventually_ge_atTop (|(u (Y 0)).2.1|-(L:ℝ)*ts Y 0))] with n hn h0 h1
  have hx := dominated_increment (x:=fun i => (u (Y i)).1)
    zero_le_one (coord_control hp hη hy ha) 0 n (Nat.zero_le n)
  have hf := dominated_increment (x:=fun i => (u (Y i)).2.1)
    (B:=(L:ℝ)) (by positivity) (price_control hp hη hy ha) 0 n (Nat.zero_le n)
  have hxx : |(u (Y n)).1| ≤ (1+δ)*ts Y n := by
    linarith only [hx,abs_sub_abs_le_abs_sub (u (Y n)).1 (u (Y 0)).1,(div_le_iff₀ hδ).mp h0]
  have hpp : |(u (Y n)).2.1| ≤ ((L:ℝ)+1)*ts Y n := by
    linarith only [hf,abs_sub_abs_le_abs_sub (u (Y n)).2.1 (u (Y 0)).2.1,h1]
  refine ⟨hn,hxx,hpp,?_⟩
  have heq : (u (Y n)).2.2 = ts Y n+(u (Y n)).2.1 := by unfold ts sep; ring
  rw [heq]
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (zero_le_one.trans hn)]; linarith only [hpp])

theorem large_logit (hp : Epsilon ε) (hL : 8 ≤ L) {η : ℝ} (hη : 0 < η)
    {Y : ℕ → State} (hy : motion L ε η Y) (ha : ∀ n, 0 < a (Y n))
    (ht : Tendsto (ts Y) atTop atTop) :
    ∀ᶠ n in atTop, ∀ i : Datum L, |g (u (Y n)) i| ≤ 2*B L*(L:ℝ)*ts Y n := by
  filter_upwards [large_coords hp hη hy ha ht (δ:=1) zero_lt_one] with n hn
  obtain ⟨htn,h0,h1,h2⟩ := hn
  intro i
  have hp' := mul_le_mul h1 (show (p i:ℝ) ≤ (L:ℝ) by exact_mod_cast (encoded i).1)
    (Nat.cast_nonneg _) ((abs_nonneg _).trans h1)
  have hc' := mul_le_mul h2 (show (c i:ℝ) ≤ (L:ℝ) by exact_mod_cast (encoded i).2.2.1)
    (Nat.cast_nonneg _) ((abs_nonneg _).trans h2)
  simp only [g,gate,x]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add_right (abs_add_le _ _) _)
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  unfold B
  have hLn : (8:ℝ) ≤ L := by exact_mod_cast hL
  have hf := mul_nonneg (show (0:ℝ) ≤ ((L:ℝ)-2)*(2*L+3) from mul_nonneg (by linarith) (by positivity)) (zero_le_one.trans htn)
  nlinarith only [hp',hc',h0,hf,zero_le_one.trans htn]

theorem read_ceiling (hp : Epsilon ε) (hL : 8 ≤ L) {η : ℝ} (hη : 0 < η)
    (hs : η ≤ stepsize L) {Y : ℕ → State} (hy : motion L ε η Y)
    (ha : ∀ n, 0 < a (Y n)) (ht : Tendsto (ts Y) atTop atTop) :
    ∀ᶠ n in atTop, a (Y n) ≤ 3*B L*ts Y n := by
  have hl : 0 < L := by omega
  have hC := cap_positive L
  have hηL := (absolute_caps hp hl hη hs).2
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    ((large_logit hp hL hη hy ha ht).and (ht.eventually (eventually_gt_atTop 0)))
  have hA (n : ℕ) (hn : k ≤ n) : a (Y n) ≤ 2*B L*ts Y n+a (Y k) := by
    induction n,hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_left (by have := (hk k le_rfl).2; positivity)
    | succ n hn ih =>
      obtain ⟨hg,htn⟩ := hk n hn
      have hm : 0 < 2*B L*(L:ℝ)*ts Y n := by positivity
      obtain ⟨h1,h2⟩ := read_increment hp hl hη hm hg
      rw [← hy n] at h1 h2
      have hmono := increasing_sep hp hη hy ha (Nat.le_succ n)
      have hinc : ts Y (n+1) = ts Y n + η*a (Y n)*diss L ε (Y n) := by
        unfold ts; rw [hy,sep_step]
      rcases le_or_gt (a (Y n)) (B L*ts Y n) with h|h
      · linarith only [h,ha k,(abs_le.mp h1).2,
          mul_le_mul_of_nonneg_right hηL (show 0 ≤ B L*ts Y n by positivity),
          mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2*B L by positivity)]
      · have hv := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.le (show 0 ≤ 2*(L:ℝ) by positivity)) hη.le)
          (diss_ge_zero (L:=L) hp (Y n))
        have hb : (L:ℝ) ≤ B L := by unfold B;linarith [Nat.cast_nonneg (α:=ℝ) L]
        have hc := mul_le_mul_of_nonneg_right hb
          (show 0 ≤ 2*(η*a (Y n)*diss L ε (Y n)) by
            exact mul_nonneg (by norm_num) (mul_nonneg (mul_pos hη (ha n)).le (diss_ge_zero hp _)))
        linarith only [ih,congrArg (fun x => 2*B L*x) hinc,(abs_le.mp h2).2,hv,hc]
  filter_upwards [eventually_ge_atTop k,ht.eventually (eventually_ge_atTop (a (Y k)/(B L)))]
    with n hn hh
  linarith only [hA n hn,(div_le_iff₀ hC).mp hh]

#print axioms read_ceiling


end MAIS.CoinLine.ParityGeneral
