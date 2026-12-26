module

public import SignBudget.LagTrigger

@[expose] public section

/-!
# Tail estimate after the first large entry

One block has length `r+2`. A deficit first grows geometrically across
blocks. Once it is at least a half, the residual decreases geometrically.
-/

set_option autoImplicit false
noncomputable section
namespace SignBudget.Lag

variable {r L t j s : ℕ} {B x : ℝ}

theorem d_after (hc : weight r ≤ 1/32) (hx : |x| ≤ 1)
    (hw : W r x j ≤ B) : 1-B^2 ≤ D r x (j+1) := by
  have h := safe hc hx j
  have h₁ := (h.r_step hc).trans (pow_le_pow_left₀ h.wpos hw 2)
  unfold R at h₁
  linarith

theorem t_after (hc : weight r ≤ 1/32) (hx : |x| ≤ 1)
    (hj : s+1 ≤ j) (hw : ∀ i, i ≤ j → j ≤ i+s+1 → W r x i ≤ B) :
    mass s*(1-B^2) ≤ T r x j s := by
  induction s generalizing j with
  | zero => simp
  | succ s ih =>
    obtain ⟨i,rfl⟩ : ∃ i, j=i+1+1 := ⟨j-2,by omega⟩
    have he := ih (j:=i+1) (by omega) (fun k hk hki => hw k (by omega) (by omega))
    have hd := d_after hc hx (hw i (by omega) (by omega))
    rw [T_step,mass_step]
    linarith [mul_le_mul_of_nonneg_left he rate_pos.le]

theorem block_step (hc : weight r ≤ 1/32) (hx : |x| ≤ 1)
    (hj : r+1 ≤ j) (hw : ∀ i, i ≤ j → j ≤ i+r+1 → W r x i ≤ B) :
    W r x (j+1) ≤ (B+B^2)/2 := by
  have ht := t_after hc hx hj hw
  obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
  have hd := d_after hc hx (hw k (by omega) (by omega))
  have hm := hw (k+1) le_rfl (by omega)
  have hp := weight_pos r
  have hn := congrArg (fun z : ℝ => z*(1-B^2)) (mass_norm r)
  unfold W at hm ⊢
  rw [M_step]
  linarith [mul_le_mul_of_nonneg_left ht hp.le,mul_le_mul_of_nonneg_left hd hp.le]

def Upper (r : ℕ) (x : ℝ) (J : ℕ) (B : ℝ) : Prop :=
  ∀ j, J ≤ j → W r x j ≤ B

theorem Upper.inc {J : ℕ} (h : Upper r x J B)
    (hc : weight r ≤ 1/32) (hx : |x| ≤ 1) :
    Upper r x (J+(r+2)) ((B+B^2)/2) := by
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  exact block_step hc hx (by omega) fun k _ hk => h k (by omega)

theorem Upper.weaken {J : ℕ} {B' : ℝ} (h : Upper r x J B) (he : B ≤ B') :
    Upper r x J B' := fun j hj => (h j hj).trans he

theorem Upper.extend {J : ℕ} (hc : weight r ≤ 1/32) (hx : |x| ≤ 1)
    (hB : B ≤ 1)
    (h : ∀ i, J ≤ i → i < J+(r+2) → W r x i ≤ B) :
    Upper r x J B := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases hsmall : i < J+(r+2)
    · exact h i hi hsmall
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
    have hp := (safe hc hx J).wpos.trans (h J le_rfl (by omega))
    exact (block_step hc hx (show r+1 ≤ j by omega)
      (fun k hk hkj => ih k (by omega) (by omega))).trans (by nlinarith)

theorem Trigger.initial (hh : Trigger r L x t)
    (hc : weight r ≤ 1/32) (hx : |x| ≤ 1) (i : ℕ) :
    weight r/16 ≤ M r x (t+1+i) * (2:ℝ)^i := by
  induction i with
  | zero =>
    have h := safe hc hx t
    rw [pow_zero,mul_one,Nat.add_zero]
    linarith [h.h0,h.m_lower,mul_le_mul_of_nonneg_left hh.hit (weight_pos r).le]
  | succ i ih =>
    have h := safe hc hx (t+1+i)
    have hu : M r x (t+1+i) / 2 ≤ M r x (t+1+i+1) :=
      (le_add_of_nonneg_right (mul_nonneg (weight_pos r).le h.dpos)).trans h.m_lower
    rw [pow_succ,←Nat.add_assoc]
    linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ (2:ℝ)^i by positivity)]

def initialDeficit (r : ℕ) : ℝ := ((2:ℝ)^(2*r+8))⁻¹

theorem Trigger.start (hh : Trigger r L x t)
    (hc : weight r ≤ 1/32) (hx : |x| ≤ 1) :
    Upper r x (t+1) (1-initialDeficit r) := by
  apply Upper.extend hc hx (by unfold initialDeficit; exact sub_le_self _ (by positivity))
  intro j hj hj'
  obtain ⟨i,rfl⟩ : ∃ i, j=t+1+i := ⟨j-(t+1),by omega⟩
  have h := hh.initial hc hx i
  have he : (2:ℝ)^i ≤ 2^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hf := h.trans (mul_le_mul_of_nonneg_left he (safe hc hx _).h0)
  have hg := mul_le_mul_of_nonneg_right hf (show 0 ≤ (2:ℝ)^r by positivity)
  rw [pow_succ] at hg
  unfold W initialDeficit
  apply sub_le_sub_left
  rw [inv_le_iff_one_le_mul₀ (by positivity),show 2*r+8=r+r+8 by omega,
    pow_add,pow_add]
  linarith [weight_lower r]

theorem Trigger.blocks (hh : Trigger r L x t) (hc : weight r ≤ 1/32)
    (hx : |x| ≤ 1) (n : ℕ) :
    Upper r x (t+1+n*(r+2)) (1-min (1/2) (rate^n * initialDeficit r)) := by
  induction n with
  | zero =>
    simp only [zero_mul,Nat.add_zero,pow_zero,one_mul]
    exact (hh.start hc hx).weaken (sub_le_sub_left (min_le_right _ _) _)
  | succ n ih =>
    rw [Nat.succ_mul n,←Nat.add_assoc,pow_succ,mul_right_comm]
    apply (ih.inc hc hx).weaken
    have hpos : 0 ≤ rate^n * initialDeficit r := by
      have hp := rate_pos
      unfold initialDeficit
      positivity
    rcases le_total (1/2) (rate^n * initialDeficit r) with ha|ha
    · rw [min_eq_left ha]
      linarith [min_le_left ((1:ℝ)/2) (rate^n * initialDeficit r * rate)]
    · rw [min_eq_right ha]
      apply le_trans _ (sub_le_sub_left (min_le_right _ _) _)
      generalize rate^n * initialDeficit r = y at *
      rw [rate]
      nlinarith

theorem Trigger.half (hh : Trigger r L x t) (hc : weight r ≤ 1/32)
    (hx : |x| ≤ 1) :
    Upper r x (t+1+(8*r+32)*(r+2)) (1/2) := by
  apply (hh.blocks hc hx (8*r+32)).weaken
  have h : (2:ℝ)^(2*r+8) ≤ rate^(8*r+32) := by
    rw [show 8*r+32=4*(2*r+8) by omega,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [rate]) _
  have he : 1 ≤ rate^(8*r+32)*initialDeficit r := by
    rw [initialDeficit, ← div_eq_mul_inv, le_div_iff₀ (by positivity),one_mul]
    exact h
  rw [min_eq_left (by linarith : 1/2 ≤ rate^(8*r+32)*initialDeficit r)]
  norm_num

theorem Trigger.decay (hh : Trigger r L x t) (hc : weight r ≤ 1/32)
    (hx : |x| ≤ 1) (n : ℕ) :
    Upper r x (t+1+(8*r+32)*(r+2)+n*(r+2)) ((3/4)^n/2) := by
  induction n with
  | zero => simpa using hh.half hc hx
  | succ n ih =>
    rw [Nat.succ_mul n,←Nat.add_assoc,pow_succ]
    apply (ih.inc hc hx).weaken
    have hu : (3/4:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [show 0 ≤ (3/4:ℝ)^n by positivity]

theorem Trigger.tail (hh : Trigger r L x t) (hc : weight r ≤ 1/32)
    (hx : |x| ≤ 1) {S : ℕ} (hS : 16*(r+2)^2 ≤ S)
    (k : ℕ) (hj : t+k*S ≤ j) : R r x j ≤ ((4:ℝ)^k)⁻¹ := by
  by_cases hz : k = 0
  · subst k
    rw [pow_zero,inv_one]
    have h := safe hc hx j
    exact h.rle.trans h.wle
  obtain ⟨i,hi⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  have hsize : 2+(8*r+32)*(r+2)+(8*k)*(r+2) ≤ k*S := by
    rw [hi]
    have hrt : 2 ≤ r := by
      by_contra! he
      interval_cases r <;> norm_num [weight,rate] at hc
    have h₁ : 2+(8*r+32)*(r+2)+8*(r+2) ≤ S := by nlinarith [Nat.mul_le_mul hrt hrt]
    have h₂ := Nat.mul_le_mul_left i (show 8*(r+2) ≤ S by omega)
    nlinarith
  have hmin : 1 ≤ j := by omega
  obtain ⟨v,rfl⟩ : ∃ v, j=v+1 := ⟨j-1,by omega⟩
  have hw := hh.decay hc hx (8*k) v (by omega)
  have h := safe hc hx v
  have hr := (h.r_step hc).trans (pow_le_pow_left₀ h.wpos hw 2)
  have hs : (3/4:ℝ)^(8*k) ≤ ((4:ℝ)^k)⁻¹ := by
    rw [pow_mul,←inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact hr.trans (le_trans
    (show ((3/4:ℝ)^(8*k)/2)^2 ≤ (3/4:ℝ)^(8*k) by
      nlinarith [pow_le_one₀ (show (0:ℝ) ≤ 3/4 by norm_num)
        (show (3:ℝ)/4 ≤ 1 by norm_num) (n:=8*k),
        show 0 ≤ (3/4:ℝ)^(8*k) by positivity]) hs)


end SignBudget.Lag
