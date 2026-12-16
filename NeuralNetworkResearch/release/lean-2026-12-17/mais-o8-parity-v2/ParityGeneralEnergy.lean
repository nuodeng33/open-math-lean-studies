import ParityGeneralDiverge
/-! # Energy controls absolute growth at the original step threshold -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


theorem cancellation (η : ℝ) (S : State) :
    (u S).1 * ((u (update L ε η S)).1 - (u S).1) +
    (u S).2.1 * ((u (update L ε η S)).2.1 - (u S).2.1) +
    (u S).2.2 * ((u (update L ε η S)).2.2 - (u S).2.2) =
    a S * (a (update L ε η S) - a S) := by
  let I := live L (u S)
  let D0 := ∑ i ∈ I, flow ε S i
  let D1 := ∑ i ∈ I, flow ε S i * (p i:ℝ)
  let D2 := ∑ i ∈ I, flow ε S i * (c i:ℝ)
  have he : (∑ i ∈ I, flow ε S i * g (u S) i) =
      (u S).1*D0 + (u S).2.1*D1 + (u S).2.2*D2 := by
    unfold D0 D1 D2
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [g,gate,x]
    ring
  change (u S).1 * ((u S).1 + η*a S*D0 - (u S).1) +
    (u S).2.1 * ((u S).2.1 + η*a S*D1 - (u S).2.1) +
    (u S).2.2 * ((u S).2.2 + η*a S*D2 - (u S).2.2) =
    a S * (a S + η*(∑ i ∈ I, flow ε S i * g (u S) i) - a S)
  rw [he]
  ring


theorem price_flux (hp : Epsilon ε) (S : State) :
    |∑ i ∈ live L (u S), flow ε S i*(p i:ℝ)| ≤ (L:ℝ)*mass L ε S :=
  raw_control hp S (fun i => p i) (by intro i; rw [Nat.abs_cast]; exact_mod_cast (encoded i).1)

theorem coin_flux (hp : Epsilon ε) (S : State) :
    |∑ i ∈ live L (u S), flow ε S i*(c i:ℝ)| ≤ (L:ℝ)*mass L ε S :=
  raw_control hp S (fun i => c i) (by intro i; rw [Nat.abs_cast]; exact_mod_cast (encoded i).2.2.1)

theorem zero_flux (hp : Epsilon ε) (S : State) :
    |∑ i ∈ live L (u S), flow ε S i| ≤ mass L ε S := by
  simpa only [mul_one,one_mul] using raw_control (L:=L) hp S (fun _ => 1) (F:=1) (by simp)

theorem energy_step (hp : Epsilon ε) (hL : 0 < L) {η : ℝ} (hη : 0 < η)
    {Y : ℕ → State} (hy : motion L ε η Y) (ha : ∀ n, 0 < a (Y n)) (n : ℕ) :
    imbalance (Y (n+1))-imbalance (Y n) ≤
      η * a (Y n) * (B L)^2 * (ts Y (n+1)-ts Y n) := by
  let S := Y n
  let j := η*a S
  let M := mass L ε S
  have hj : 0 < j := mul_pos hη (ha n)
  have hm : 0 ≤ M := mass_nonneg hp S
  have he : (M)^2 ≤ diss L ε S :=
    (by nlinarith only [mul_le_mul_of_nonneg_left (mass_le_one hp hL S) hm] : M^2 ≤ M).trans
      (mass_le_diss hp S)
  have h₀ := (zero_flux (L:=L) hp S)
  have h₁ := price_flux (L:=L) hp S
  have h₂ := coin_flux (L:=L) hp S
  let f₀ := ∑ i ∈ live L (u S), flow ε S i
  let f₁ := ∑ i ∈ live L (u S), flow ε S i*(p i:ℝ)
  let f₂ := ∑ i ∈ live L (u S), flow ε S i*(c i:ℝ)
  have bg : f₀^2+f₁^2+f₂^2 ≤ (B L)^2*diss L ε S := by
    have sq' {a b : ℝ} (h : |a| ≤ b) : a^2 ≤ b^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) h 2
    have hs := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+2*(L:ℝ)^2 by positivity)
    have hb : 1+2*(L:ℝ)^2 ≤ (B L)^2 := by
      unfold B
      nlinarith only [sq_nonneg (L:ℝ),Nat.cast_nonneg (α:=ℝ) L]
    linarith only [sq' h₀,sq' h₁,sq' h₂,hs,mul_le_mul_of_nonneg_right hb (diss_ge_zero (L:=L) hp S)]
  have heq : ts Y (n+1)-ts Y n = j*diss L ε S := by
    unfold ts
    rw [hy n,sep_step,add_sub_cancel_left]
  have hC := cancellation (L:=L) (ε:=ε) η S
  rw [hy n]
  change _ ≤ j*(B L)^2*(ts Y (n+1)-ts Y n)
  rw [heq]
  change _ ≤ _
  have hdis :
    imbalance (update L ε η S)-imbalance S =
      j^2*(f₀^2+f₁^2+f₂^2) - (a (update L ε η S)-a S)^2 := by
    have h₀ : (u (update L ε η S)).1 = (u S).1 + j*f₀ := rfl
    have h₁ : (u (update L ε η S)).2.1 = (u S).2.1 + j*f₁ := rfl
    have h₂ : (u (update L ε η S)).2.2 = (u S).2.2 + j*f₂ := rfl
    rw [h₀,h₁,h₂] at hC
    unfold imbalance
    rw [h₀,h₁,h₂]
    linear_combination 2*hC
  rw [hdis]
  linarith only [mul_le_mul_of_nonneg_left bg (sq_nonneg j),sq_nonneg (a (update L ε η S)-a S)]

theorem read_floor (hp : Epsilon ε) (hL : 8 ≤ L) {η : ℝ} (hη : 0 < η)
    (hs : η ≤ stepsize L) {Y : ℕ → State} (hy : motion L ε η Y)
    (ha : ∀ n, 0 < a (Y n)) (ht : Tendsto (ts Y) atTop atTop) :
    ∀ᶠ n in atTop, ts Y n/2 ≤ a (Y n) := by
  have hl : 0 < L := by omega
  have hηB := (absolute_caps hp hl hη hs).1
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    ((read_ceiling hp hL hη hs hy ha ht).and (ht.eventually (eventually_ge_atTop 1)))
  have hI (n : ℕ) (hn : k ≤ n) :
      imbalance (Y n) ≤ imbalance (Y k) + (ts Y n)^2/8 := by
    induction n,hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ n hn ih =>
      have htpos := (hk n hn).2
      have htmono := sub_nonneg.mpr (increasing_sep hp hη hy ha (Nat.le_succ n))
      have hz := mul_le_mul_of_nonneg_right (hk n hn).1
        (show 0 ≤ η*(B L)^2*(ts Y (n+1)-ts Y n) by positivity)
      have hv := mul_le_mul_of_nonneg_right hηB
        (show 0 ≤ 3*ts Y n*(ts Y (n+1)-ts Y n) by positivity)
      linarith only [ih,energy_step hp hl hη hy ha n,hz,hv,
        sq_nonneg (ts Y (n+1)-ts Y n),mul_nonneg (zero_le_one.trans htpos) htmono]
  filter_upwards [eventually_ge_atTop k,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (8*imbalance (Y k)))] with n hn h1 h2
  have he : imbalance (Y n) ≤ (ts Y n)^2/4 := by
    nlinarith only [hI n hn,h2,mul_le_mul_of_nonneg_left h1 (zero_le_one.trans h1)]
  have hf : (ts Y n)^2/2 ≤ imbalance (Y n)+(a (Y n))^2 := by
    unfold imbalance ts sep
    linarith only [sq_nonneg (u (Y n)).1,sq_nonneg ((u (Y n)).2.1+(u (Y n)).2.2)]
  by_contra! hh
  nlinarith only [he,hf,h1,ha n,mul_pos (sub_pos.mpr hh)
    (show 0 < ts Y n/2+a (Y n) by linarith only [h1,ha n])]

#print axioms energy_step
#print axioms read_floor


end MAIS.CoinLine.ParityGeneral
