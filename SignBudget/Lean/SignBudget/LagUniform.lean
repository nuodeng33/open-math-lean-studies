module

public import SignBudget.LaggedGap
public import SignBudget.Composition

@[expose] public section

/-!
# One polynomial for every smaller input gap

A positive terminal term is added to the decaying readings.
This keeps every correction well scaled even when the input
lies below the resolution of the last trigger.
-/

set_option autoImplicit false
open Polynomial Set Finset
noncomputable section
namespace SignBudget.Lag.Uniform

variable {r L t k m p : ℕ} {x δ : ℝ} {S : Pool} {U : Poly}

def denominator (r L k : ℕ) : Poly :=
  C (1/2) * polyB r L k + C (((ratio k)^L)⁻¹/16)

theorem mem_denominator (h : Holds r L S) (k : ℕ) :
    denominator r L k ∈ S :=
  S.add_mem (scale _ (h.memB k)) (h.cost.const_mem _)

theorem eval_denominator (r L k : ℕ) (x : ℝ) :
    (denominator r L k).eval x = readingB r L k x / 2 + ((ratio k)^L)⁻¹/16 := by
  rw [denominator,eval_add,eval_mul,eval_C,eval_C,eval_B]
  ring

structure Profile (r L p : ℕ) (x : ℝ) (t : ℕ) : Prop where
  A : ratio p ^ t / 4 ≤ (polyA r L p).eval x ∧
    (polyA r L p).eval x ≤ 16*(2:ℝ)^p * ratio p^t
  B : ∀ k, 1/32 ≤ ratio k ^ t * (denominator r L k).eval x ∧
    ratio k ^ t * (denominator r L k).eval x ≤ 4*(2:ℝ)^k
  lo : min 1 ((2:ℝ)^L * |x|)/4 ≤ (2:ℝ)^t * |x|
  hi : (2:ℝ)^t * |x| ≤ 1

theorem profile_hit (hh : Trigger r L x t) (hc : weight r ≤ 1/32)
    (hx : |x| ≤ 1) (hp : 16*(r+2)^2 ≤ 2^p) : Profile r L p x t := by
  constructor
  · rw [eval_A]
    exact hh.A_bounds hc hx hp
  · intro k
    obtain ⟨hl,hu⟩ := hh.B_bounds hc hx k
    rw [eval_denominator]
    have hr := ratio_pos k
    have he : ratio k ^ t * ((ratio k)^L)⁻¹ ≤ 1 := by
      rw [←div_eq_mul_inv,div_le_one (by positivity)]
      exact pow_le_pow_right₀ (ratio_gt k).le hh.bound
    have hf : 0 ≤ ratio k ^ t * ((ratio k)^L)⁻¹ := by positivity
    have h₁ : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    constructor <;> linarith
  · linarith [min_le_left 1 ((2:ℝ)^L * |x|),hh.lo]
  · exact hh.hi

theorem initial_d (hc : weight r ≤ 1/32) (hx : |x| ≤ 1)
    (hsmall : (2:ℝ)^L * |x| ≤ 1) (j : ℕ) (hj : j ≤ L) :
    D r x j * (4:ℝ)^(L-j) ≤ 1 := by
  have h₁ : (4:ℝ)^L*x^2 ≤ 1 := by
    have h₂ := pow_le_pow_left₀ (show 0 ≤ (2:ℝ)^L*|x| by positivity) hsmall 2
    rw [mul_pow,sq_abs,←pow_mul,mul_comm L,pow_mul] at h₂
    norm_num at h₂
    exact h₂
  apply le_trans (mul_le_mul_of_nonneg_right (d_upper hc hx j) (by positivity))
  rw [mul_right_comm,←pow_add, Nat.add_sub_of_le hj]
  exact h₁

theorem quiet_A (hc : weight r ≤ 1/32) (hx : |x| ≤ 1)
    (hsmall : (2:ℝ)^L * |x| ≤ 1) (k : ℕ) :
    ratio k ^ L / 4 ≤ readingA r L k x ∧
    readingA r L k x ≤ 16*(2:ℝ)^k * ratio k^L := by
  have hp := ratio_pos k
  have hnn : ∀ i ∈ Finset.range (L+1), 0 ≤ ratio k^i * R r x i :=
    fun i _ => mul_nonneg (by positivity) (safe hc hx i).rpos
  unfold readingA
  constructor
  · cases L with
    | zero => rw [pow_zero]; linarith [sum_nonneg hnn]
    | succ t =>
      have hti : t ∈ Finset.range (t+1+1) := Finset.mem_range.mpr (by omega)
      have hj := initial_d hc hx hsmall t (by omega)
      rw [show t+1-t=1 by omega,pow_one] at hj
      have hr : 1/2 ≤ R r x t := by unfold R; linarith
      have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ ratio k^t by positivity)
      rw [pow_succ]
      linarith [single_le_sum hnn hti,
        mul_le_mul_of_nonneg_left (ratio_le k) (show 0 ≤ ratio k^t by positivity)]
  · have h₁ : ∑ j ∈ Finset.range (L+1), ratio k ^ j * R r x j ≤
        ratio k ^ L * (2*(2:ℝ)^k) := by
      rw [← sum_range_reflect]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (inv_geom k (L+1)) (show 0 ≤ ratio k^L by positivity))
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hlt := Finset.mem_range.mp hj
      have hR := (safe hc hx (L+1-1-j)).rle.trans (safe hc hx _).wle
      rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) hR) (by positivity))
      rw [←pow_add]
      exact pow_le_pow_right₀ (ratio_gt k).le (by omega)
    have h₃ : 1 ≤ (2:ℝ)^k * ratio k^L :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (ratio_gt k).le)
    linarith

theorem quiet_B (hc : weight r ≤ 1/32) (hx : |x| ≤ 1)
    (hsmall : (2:ℝ)^L * |x| ≤ 1) (k : ℕ) :
    1/32 ≤ ratio k ^ L * (denominator r L k).eval x ∧
    ratio k ^ L * (denominator r L k).eval x ≤ 4*(2:ℝ)^k := by
  have hp := ratio_pos k
  have ha : 0 ≤ readingB r L k x := sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (safe hc hx j).dpos
  have hb : ratio k^L * readingB r L k x ≤ 2 := by
    unfold readingB
    rw [mul_sum, ← sum_range_reflect]
    have he := inv_geom 0 (L+1)
    rw [ratio,pow_zero,mul_one] at he
    apply le_trans _ he
    apply sum_le_sum
    intro j hj
    have hlt : j ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    let i := L+1-1-j
    have hi : i+j=L := by unfold i;omega
    have hd := initial_d hc hx hsmall i (by omega)
    rw [show L-i=j by omega] at hd
    change ratio k^L * ((ratio k)⁻¹^i * D r x i) ≤ _
    rw [←hi,pow_add,inv_pow,mul_assoc,←mul_assoc _ (ratio k ^ j),mul_comm (ratio k ^ i),
      mul_assoc,←mul_assoc (ratio k ^ i),mul_inv_cancel₀ (by positivity),one_mul]
    have hr := pow_le_pow_left₀ hp.le (ratio_le k) j
    apply le_trans (mul_le_mul_of_nonneg_right hr (safe hc hx i).dpos)
    rw [inv_pow,←one_div,le_div_iff₀ (by positivity)]
    have hs : ((2:ℝ)^j)^2=4^j := by
      rw [←pow_mul,mul_comm j,pow_mul,show (2:ℝ)^2=4 by norm_num]
    rw [←hs] at hd
    linarith
  rw [eval_denominator]
  have he := mul_inv_cancel₀ (show ratio k^L ≠ 0 by positivity)
  have hg : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  constructor <;> linarith [mul_nonneg (pow_pos hp L).le ha]

theorem has_profile (hc : weight r*(32*(L+1:ℝ)) ≤ 1)
    (hp : 16*(r+2)^2 ≤ 2^p) (hx : |x| ≤ 1) : ∃ t, Profile r L p x t := by
  rcases le_total (((2:ℝ)^L)⁻¹) |x| with hg|hg
  · obtain ⟨t,ht⟩ := first_trigger hc ⟨hg,hx⟩
    exact ⟨t,profile_hit ht (trigger_guard hc) hx hp⟩
  · have hl : (2:ℝ)^L*|x| ≤ 1 := by
      rw [←one_div,le_div_iff₀ (by positivity)] at hg
      linarith
    refine ⟨L,⟨?_,quiet_B (trigger_guard hc) hx hl,?_,hl⟩⟩
    · rw [eval_A]
      exact quiet_A (trigger_guard hc) hx hl p
    · rw [min_eq_right hl]
      linarith [show 0 ≤ (2:ℝ)^L * |x| by positivity]

def Valid (r L k : ℕ) (x : ℝ) (U : Poly) : Prop :=
  1/2 ≤ (denominator r L k).eval x * U.eval x ∧
  (denominator r L k).eval x * U.eval x ≤ 1

theorem Profile.good_bounds (hh : Profile r L p x t) {U : Poly} (hu : Valid r L k x U) :
    ratio k^t ≤ 8*(2:ℝ)^k * U.eval x ∧ U.eval x ≤ 32 * ratio k^t := by
  obtain ⟨h₁,h₂⟩ := hh.B k
  unfold Valid at hu
  have hp : 0 < ratio k^t := pow_pos (ratio_pos k) _
  have hb : 0 < (denominator r L k).eval x := pos_of_mul_pos_right (by linarith : 0 <
      ratio k ^ t * (denominator r L k).eval x) hp.le
  have hz : 0 < U.eval x := pos_of_mul_pos_right
    (show 0 < (denominator r L k).eval x * U.eval x by linarith [hu.1]) hb.le
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₂ hz.le,mul_le_mul_of_nonneg_left hu.1 hp.le]
  · linarith [mul_le_mul_of_nonneg_right h₁ hz.le,mul_le_mul_of_nonneg_left hu.2 hp.le]

def firstInv (r L k : ℕ) := normalize (budget k) (denominator r L k) (polyA r L k)

theorem Profile.first (hh : Profile r L k x t) :
    Valid r L k x (firstInv r L k) := by
  have hp := pow_pos (ratio_pos k) t
  obtain ⟨h₁,h₂⟩ := hh.B k
  obtain ⟨h₃,h₄⟩ := hh.A
  have hb : 0 < (denominator r L k).eval x := pos_of_mul_pos_right (by linarith : 0 <
      ratio k ^ t * (denominator r L k).eval x) hp.le
  have hbig : 1 ≤ ((2:ℝ)^k)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  apply normalize_good
  · refine le_trans (b := (128:ℝ)⁻¹) ?_ ?_
    · rw [inv_le_inv₀ (by positivity) (by positivity), budget_pow]
      linarith
    · linarith [mul_le_mul_of_nonneg_left h₃ hb.le]
  · rw [budget_pow]
    linarith [mul_le_mul_of_nonneg_left h₄ hb.le,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (2:ℝ)^k by positivity)]

def nextInv (r L k : ℕ) (U : Poly) :=
  normalize (budget k) (denominator r L k) (U*U)

theorem Profile.next (hh : Profile r L p x t) {U : Poly} (hu : Valid r L (k+1) x U) :
    Valid r L k x (nextInv r L k U) := by
  have hp := pow_pos (ratio_pos k) t
  obtain ⟨h₁,h₂⟩ := hh.B k
  obtain ⟨h₃,h₄⟩ := hh.good_bounds hu
  have hb : 0 < (denominator r L k).eval x := pos_of_mul_pos_right (by linarith : 0 <
      ratio k ^ t * (denominator r L k).eval x) hp.le
  have hpos := pow_pos (ratio_pos (k+1)) t
  have hfactor : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have heq : (ratio (k+1)^t)^2 = ratio k^t := by
    rw [←pow_mul,mul_comm t,pow_mul,ratio_succ]
  have hz : 0 < U.eval x := pos_of_mul_pos_right
    (hpos.trans_le h₃) (by positivity)
  rw [pow_succ 2 k] at h₃
  apply normalize_good
  · rw [eval_mul,budget_pow,inv_le_iff_one_le_mul₀ (by positivity)]
    have h := pow_le_pow_left₀ hpos.le h₃ 2
    rw [heq] at h
    linarith [mul_le_mul_of_nonneg_left h hb.le]
  · rw [eval_mul,budget_pow]
    have h := pow_le_pow_left₀ hz.le h₄ 2
    rw [mul_pow,heq] at h
    linarith [mul_le_mul_of_nonneg_left h hb.le,
      mul_le_mul_of_nonneg_left hfactor (show 0 ≤ (2:ℝ)^k by positivity)]

theorem Profile.last (hh : Profile r L p x t) (hu : Valid r L 0 x U) :
    |x| * U.eval x / 32 ∈ Icc (min 1 ((2:ℝ)^L * |x|)/1024) 1 := by
  obtain ⟨h₁,h₂⟩ := hh.good_bounds hu
  rw [ratio,pow_zero] at h₁
  rw [ratio] at h₂
  constructor
  · linarith [hh.lo,mul_le_mul_of_nonneg_left h₁ (abs_nonneg x)]
  · linarith [hh.hi,mul_le_mul_of_nonneg_left h₂ (abs_nonneg x)]

def All (r L p k : ℕ) (U : Poly) : Prop :=
  ∀ x t, Profile r L p x t → Valid r L k x U

def Response (L : ℕ) (P : Poly) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → Moves P δ (min 1 ((2:ℝ)^L * δ)/1024)

theorem profile_output (hu : All r L p 0 U) (hc : weight r*(32*(L+1:ℝ)) ≤ 1)
    (hp : 16*(r+2)^2 ≤ 2^p) :
    Response L (C (1/32)*(X*U)) := by
  intro δ hd x hx
  have hpos : 0 ≤ x := hd.trans hx.1
  obtain ⟨t,ht⟩ := has_profile hc hp (show |x| ≤ 1 by rw [abs_of_nonneg hpos]; exact hx.2)
  obtain ⟨s,hq⟩ := has_profile hc hp (show |-x| ≤ 1 by
    rw [abs_neg, abs_of_nonneg hpos]; exact hx.2)
  have h₁ := ht.last (hu x t ht)
  have h₂ := hq.last (hu (-x) s hq)
  rw [abs_of_nonneg hpos] at h₁
  rw [abs_neg,abs_of_nonneg hpos] at h₂
  have hmin : min 1 ((2:ℝ)^L*δ)/1024 ≤ min 1 ((2:ℝ)^L*x)/1024 :=
    div_le_div_of_nonneg_right
      (min_le_min le_rfl (mul_le_mul_of_nonneg_left hx.1 (by positivity))) (by norm_num)
  simp only [eval_mul,eval_C,eval_X]
  rw [show 1/32*(x*U.eval x) = x*U.eval x/32 by ring,
    show -(1/32*(-x*U.eval (-x))) = x*U.eval (-x)/32 by ring]
  exact ⟨⟨hmin.trans h₁.1,h₁.2⟩,⟨hmin.trans h₂.1,h₂.2⟩⟩

theorem downward (k : ℕ)
    (hc : weight r*(32*(L+1:ℝ)) ≤ 1) (hp : 16*(r+2)^2 ≤ 2^p)
    (hs : Built m S) (hbs : ∀ j, denominator r L j ∈ S)
    (hU : U ∈ S) (hu : All r L p k U) :
    ∃ P, Feasible (m+4*k^2+49*k+1) P ∧ Response L P := by
  induction k generalizing m S U with
  | zero =>
    have hg := hs.gate hs.x_mem hU
    refine ⟨_,?_,profile_output hu hc hp⟩
    rw [show m+4*0^2+49*0+1=m+1 by omega]
    exact ⟨_,hg,scale (1/32) (made _ _ _)⟩
  | succ k ih =>
    have hg := hs.gate hU hU
    obtain ⟨T,ht,hsub,hv⟩ := normalize_built hg
      (old (hbs k) _ _) (made S U U) (budget k)
    have hbt : ∀ j, denominator r L j ∈ T := fun j => hsub (old (hbs j) _ _)
    rw [show m+4*(k+1)^2+49*(k+1)+1 =
        m+1+4*budget k+4*k^2+49*k+1 by unfold budget; ring]
    exact ih ht hbt hv fun x t hh => hh.next (hu x t hh)

theorem construct (L r p : ℕ) (hc : weight r*(32*(L+1:ℝ)) ≤ 1)
    (hp : 16*(r+2)^2 ≤ 2^p) :
    ∃ P, Feasible (L+4*p^2+57*p+54) P ∧ Response L P := by
  obtain ⟨S,hs⟩ := circuit_built r L
  obtain ⟨T,ht,hsub,hu⟩ :=
    normalize_built hs.cost (mem_denominator hs p) (hs.memA p) (budget p)
  have he : All r L p p (firstInv r L p) := fun _ _ hh => hh.first
  rw [show L+4*p^2+57*p+54 = L+1+4*budget p+4*p^2+49*p+1 by
    unfold budget; ring]
  exact downward p hc hp ht (fun j => hsub (mem_denominator hs j)) hu he

end SignBudget.Lag.Uniform

namespace SignBudget

/-- The program depends on the budget parameters alone. It works even
for input gaps far below its nominal cutoff. -/
theorem lag_uniform (L b p : ℕ) (hb : L+1 ≤ 2^b)
    (hp : 16*(4*b+18)^2 ≤ 2^p) :
    ∃ P, Feasible (L+4*p^2+57*p+54) P ∧
    ∀ δ : ℝ, 0 ≤ δ → Moves P δ (min 1 ((2:ℝ)^L * δ)/1024) :=
  Lag.Uniform.construct L (4*b+16) p (Lag.weight_small hb) hp

/-- A lower bound on the improvement upon the zero polynomial,
uniform for every multiplication budget and every input gap. -/
theorem lag_score (m b p : ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (hb : m+1 ≤ 2^b) (hp : 16*(4*b+18)^2 ≤ 2^p) :
    min 1 ((2:ℝ)^m*δ / 2^(4*p^2+57*p+54)) / 1024 ≤ 1-E m δ := by
  let K := 4*p^2 + 57*p + 54
  change min 1 ((2:ℝ)^m*δ / 2^K) / 1024 ≤ _
  rcases le_total K m with h|h
  · let L := m-K
    obtain ⟨P,hP,hr⟩ := lag_uniform L b p (by unfold L; omega) hp
    have hf := E_le (hP.mono (show L+4*p^2+57*p+54 ≤ m by unfold L K at *; omega))
      ((hr δ hd).fits (by linarith [min_le_left 1 ((2:ℝ)^L*δ)]))
    have he : (2:ℝ)^m*δ/2^K = 2^L*δ := by
      rw [div_eq_iff (by positivity),show m=L+K by unfold L;omega,pow_add]
      ring
    rw [he]
    linarith
  · have hmin : min 1 ((2:ℝ)^m*δ / 2^K) / 1024 ≤ δ := by
      have hnm : (2:ℝ)^m*δ/2^K ≤ δ := by
        rw [div_le_iff₀ (by positivity),mul_comm δ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hd
      linarith [min_le_right 1 ((2:ℝ)^m*δ/2^K)]
    have hm : min 1 ((2:ℝ)^m*δ / 2^K) / 1024 ≤ 1 :=
      by linarith [min_le_left 1 ((2:ℝ)^m*δ/2^K)]
    have hx : Feasible m X := Feasible.mono (m:=0) ⟨_,.start,Built.start.x_mem⟩
      (Nat.zero_le m)
    have hs : Moves X δ (min 1 ((2:ℝ)^m*δ / 2^K) / 1024) := by
      intro x hxx
      simp only [eval_X,neg_neg]
      exact ⟨⟨hmin.trans hxx.1,hxx.2⟩,⟨hmin.trans hxx.1,hxx.2⟩⟩
    linarith [E_le hx (hs.fits hm)]

theorem lag_score_clog (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) :
    let b := Nat.clog 2 (m+1)
    let p := Nat.clog 2 (16*(4*b+18)^2)
    min 1 ((2:ℝ)^m*δ / 2^(4*p^2+57*p+54)) / 1024 ≤ 1-E m δ :=
  lag_score m _ _ hd (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

end SignBudget
