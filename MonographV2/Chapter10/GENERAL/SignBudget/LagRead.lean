module

public import SignBudget.LagDecay

@[expose] public section

/-!
# Free readings of the earlier products

The scalar `ratio k` is the positive real `(2^k)`-th root of two.
The readings at two consecutive scales permit a square to initialize
all later reciprocal calculations.
-/

set_option autoImplicit false
open Finset
noncomputable section
namespace SignBudget.Lag

def ratio : ℕ → ℝ
  | 0 => 2
  | k+1 => Real.sqrt (ratio k)

theorem ratio_gt (k : ℕ) : 1 < ratio k := by
  induction k with
  | zero => norm_num [ratio]
  | succ k ih =>
    rw [ratio]
    have hs := Real.sq_sqrt (show 0 ≤ ratio k by linarith)
    nlinarith [Real.sqrt_nonneg (ratio k)]

theorem ratio_pos (k : ℕ) : 0 < ratio k := by linarith [ratio_gt k]

theorem ratio_succ (k : ℕ) : ratio (k+1)^2 = ratio k := by
  rw [ratio,Real.sq_sqrt (ratio_pos k).le]

theorem ratio_last (k : ℕ) : ratio k ^ (2^k : ℕ) = 2 := by
  induction k with
  | zero => simp [ratio]
  | succ k ih => rw [pow_succ 2 k,mul_comm, pow_mul,ratio_succ,ih]

theorem ratio_le (k : ℕ) : ratio k ≤ 2 := by
  have h := pow_le_pow_right₀ (ratio_gt k).le
    (show 1 ≤ (2:ℕ)^k by exact Nat.one_le_two_pow)
  simpa [ratio_last] using h

theorem inv_geom (k n : ℕ) : ∑ i ∈ range n, (ratio k)⁻¹^i ≤ 2 * (2:ℝ)^k := by
  let a := (ratio k)⁻¹
  have hp : 0 < a := inv_pos.mpr (ratio_pos k)
  have hu : a < 1 := inv_lt_one_of_one_lt₀ (ratio_gt k)
  have he : a^(2^k : ℕ) = 1/2 := by unfold a; rw [inv_pow,ratio_last]; norm_num
  have hs : ∑ i ∈ range (2^k), a^i ≤ (2:ℝ)^k := by
    calc
      _ ≤ ∑ _i ∈ range (2^k), (1:ℝ) :=
        sum_le_sum fun _ _ => pow_le_one₀ hp.le hu.le
      _ = _ := by simp
  change ∑ i ∈ range n, a^i ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
  apply le_of_mul_le_mul_right _ (show 0 < 1-a by linarith)
  rw [mul_assoc 2, geom_sum_mul_neg,geom_sum_mul_neg,he]
  linarith [show 0 ≤ a^n by positivity]

def readingA (r L k : ℕ) (x : ℝ) : ℝ := 1 + ∑ j ∈ range (L+1), ratio k ^ j * R r x j
def readingB (r L k : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range (L+1), (ratio k)⁻¹ ^ j * D r x j

variable {r L j t : ℕ} {x : ℝ}

theorem Trigger.before_weight (hh : Trigger r L x t) (hc : weight r ≤ 1/32)
    (hx : |x| ≤ 1) (k : ℕ) (hjt : j ≤ t) :
    ratio k ^ t * ((ratio k)⁻¹ ^ j * D r x j) ≤ ((2:ℝ)⁻¹)^(t-j) := by
  have rp := ratio_pos k
  have hD := (safe hc hx j).dpos
  have hhi : (4:ℝ)^t*x^2 ≤ 1 := by
    have h₂ := pow_le_pow_left₀ (show 0 ≤ (2:ℝ)^t*|x| by positivity) hh.hi 2
    rw [mul_pow,sq_abs,←pow_mul,mul_comm t,pow_mul] at h₂
    norm_num at h₂
    exact h₂
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hjt
  have htop := d_upper hc hx j
  rw [pow_add] at hhi
  rw [pow_add,inv_pow,mul_assoc,←mul_assoc _ (ratio k ^ i),mul_comm (ratio k ^ j),
    mul_assoc,←mul_assoc (ratio k ^ j),mul_inv_cancel₀ (by positivity),one_mul,
    Nat.add_sub_cancel_left]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ rp.le (ratio_le k) i) htop hD
    (by positivity)) ?_
  rw [inv_pow,←one_div,le_div_iff₀ (by positivity)]
  have hs : ((2:ℝ)^i)^2=4^i := by
    rw [←pow_mul,mul_comm i,pow_mul,show (2:ℝ)^2=4 by norm_num]
  rw [←hs] at hhi
  linarith

theorem Trigger.B_bounds (hh : Trigger r L x t) (hc : weight r ≤ 1/32)
    (hx : |x| ≤ 1) (k : ℕ) :
    1/16 ≤ ratio k ^ t * readingB r L k x ∧
    ratio k ^ t * readingB r L k x ≤ 4*(2:ℝ)^k := by
  have hp := ratio_pos k
  unfold readingB
  rw [mul_sum]
  constructor
  · refine le_trans ?_ (single_le_sum
      (fun i _ => mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (safe hc hx i).dpos)) (mem_range.mpr (Nat.lt_succ_of_le hh.bound)))
    rw [inv_pow,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    exact hh.hit
  · rw [show L+1=t+(L+1-t) by have := hh.bound; omega,sum_range_add]
    have h₁ : ∑ j ∈ range t, ratio k ^ t * ((ratio k)⁻¹^j * D r x j) ≤ 2 := by
      refine le_trans (sum_le_sum fun j hj =>
        hh.before_weight hc hx k (mem_range.mp hj).le) ?_
      rw [← sum_range_reflect]
      have haux : ∑ j ∈ range t, (2:ℝ)⁻¹^(t-(t-1-j)) =
          ∑ j ∈ range t, (2:ℝ)⁻¹^(j+1) := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [show t-(t-1-j)=j+1 by omega]
      rw [haux]
      have hsum := inv_geom 0 t
      rw [ratio, pow_zero,mul_one] at hsum
      exact le_trans (sum_le_sum (fun i _ =>
        show ((2:ℝ)⁻¹)^(i+1) ≤ ((2:ℝ)⁻¹)^i by
          rw [pow_succ]; nlinarith [show 0 ≤ ((2:ℝ)⁻¹)^i by positivity])) hsum
    have h₂ : ∑ j ∈ range (L+1-t), ratio k ^ t *
        ((ratio k)⁻¹^(t+j) * D r x (t+j)) ≤ 2*(2:ℝ)^k := by
      apply le_trans _ (inv_geom k (L+1-t))
      apply sum_le_sum
      intro j _
      rw [pow_add,inv_pow,←mul_assoc,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
      exact mul_le_of_le_one_right (by positivity) (safe hc hx _).h1
    linarith [show 1 ≤ (2:ℝ)^k by exact one_le_pow₀ (by norm_num)]

theorem Trigger.after_weight (hh : Trigger r L x t) (hc : weight r ≤ 1/32)
    (hx : |x| ≤ 1) {k : ℕ} (hk : 16*(r+2)^2 ≤ 2^k) (j : ℕ) :
    ratio k ^ (t+j) * R r x (t+j) ≤ 4*ratio k^t * ((ratio k)⁻¹^j) := by
  let s := (2:ℕ)^k
  let q := j/s
  have hp := ratio_pos k
  have hs : 0 < s := by unfold s; positivity
  have jq : q*s ≤ j := Nat.div_mul_le_self _ _
  have ju : j ≤ s*(q+1) := (Nat.lt_mul_div_succ j hs).le
  have ht := hh.tail hc hx hk q (j:=t+j) (Nat.add_le_add_left jq _)
  have he : (ratio k ^ j)^2 ≤ 4*4^(q:ℕ) := by
    have h₁ := pow_le_pow_right₀ (ratio_gt k).le ju
    rw [pow_mul,show ratio k^s=2 from ratio_last k] at h₁
    apply le_trans (pow_le_pow_left₀ (by positivity) h₁ 2)
    rw [←pow_mul,mul_comm (q+1),pow_mul,pow_succ (2^2:ℝ)]
    norm_num
    exact le_of_eq (mul_comm _ _)
  rw [pow_add,inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hr := (safe hc hx (t+j)).rpos
  have h₂ := mul_le_mul he ht hr (by positivity)
  rw [mul_assoc (4:ℝ),mul_inv_cancel₀ (by positivity),mul_one] at h₂
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ratio k^t by positivity)]

theorem Trigger.A_bounds (hh : Trigger r L x t) (hc : weight r ≤ 1/32)
    (hx : |x| ≤ 1) {k : ℕ} (hk : 16*(r+2)^2 ≤ 2^k) :
    ratio k ^ t / 4 ≤ readingA r L k x ∧
    readingA r L k x ≤ 16*(2:ℝ)^k * ratio k^t := by
  have hp := ratio_pos k
  have hnn : ∀ i ∈ range (L+1), 0 ≤ ratio k^i * R r x i :=
    fun i _ => mul_nonneg (by positivity) (safe hc hx i).rpos
  unfold readingA
  constructor
  · cases t with
    | zero => rw [pow_zero]; linarith [sum_nonneg hnn]
    | succ t =>
      have hti : t ∈ range (L+1) := mem_range.mpr (by have := hh.bound; omega)
      have hj := hh.early t (by omega)
      have hr : 1/2 ≤ R r x t := by unfold R; linarith
      have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ ratio k^t by positivity)
      rw [pow_succ]
      linarith [single_le_sum hnn hti,
        mul_le_mul_of_nonneg_left (ratio_le k) (show 0 ≤ ratio k^t by positivity)]
  · rw [show L+1=t+(L+1-t) by have := hh.bound; omega,sum_range_add]
    have h₁ : ∑ j ∈ range t, ratio k ^ j * R r x j ≤
        ratio k ^ t * (2*(2:ℝ)^k) := by
      rw [← sum_range_reflect]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (inv_geom k t) (show 0 ≤ ratio k^t by positivity))
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hlt := mem_range.mp hj
      have hR := (safe hc hx (t-1-j)).rle.trans (safe hc hx _).wle
      rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) hR) (by positivity))
      rw [←pow_add]
      exact pow_le_pow_right₀ (ratio_gt k).le (by omega)
    have h₂ : ∑ j ∈ range (L+1-t), ratio k ^ (t+j) * R r x (t+j) ≤
        4*ratio k^t*(2*(2:ℝ)^k) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (inv_geom k (L+1-t))
        (show 0 ≤ 4*ratio k^t by positivity))
      rw [mul_sum]
      exact sum_le_sum fun j _ => hh.after_weight hc hx hk j
    have h₃ : 1 ≤ (2:ℝ)^k * ratio k^t :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (ratio_gt k).le)
    linarith


end SignBudget.Lag
