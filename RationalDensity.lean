module

public import RationalTest
public import Mathlib.Analysis.Real.Pi.Wallis

@[expose] public section

/-! Executable lower Riemann density. There is no oracle for π,
square roots or the Gaussian CDF. V encloses the variance, not its square root. -/
open Filter Real ProbabilityTheory Finset
open scoped NNReal Topology
namespace MAIS.CoinLine.Cert
open Box

def piHi (n : ℕ) : ℚ :=
  2 * (∏ i ∈ range n, ((2:ℚ)*i+2)/(2*i+1)*((2*i+2)/(2*i+3))) * (1+1/(2*n+1))

theorem piHi_eq (n : ℕ) : (piHi n : ℝ) = 2 * Wallis.W n * (1+1/(2*n+1)) := by
  unfold piHi Wallis.W
  push_cast
  rfl

theorem piHi_ge (n : ℕ) : π ≤ (piHi n : ℝ) := by
  rw [piHi_eq]
  have h := Wallis.le_W n
  field_simp at h ⊢
  nlinarith only [h]

theorem piHi_limit : Tendsto (fun n => (piHi n : ℝ)) atTop (𝓝 π) := by
  have h : Tendsto (fun n : ℕ => 2*(n : ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    change (n : ℝ) ≤ 2*n+1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hl := (Wallis.tendsto_W_nhds_pi_div_two.const_mul 2).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h |>.const_add 1)
  simpa [piHi_eq,show 2*(π/2)=π by ring] using hl

def rootLo (n : ℕ) (q : ℚ) : ℚ :=
  (Nat.sqrt ⌊(n:ℚ)^2*q⌋₊ : ℚ)/n

theorem rootLo_nonneg (n : ℕ) (q : ℚ) : 0 ≤ (rootLo n q : ℝ) := by
  unfold rootLo
  push_cast
  positivity

theorem rootLo_bounds {n : ℕ} (hn : 0 < n) {q : ℚ} (hq : 0 ≤ (q:ℝ)) :
    (rootLo n q : ℝ) ≤ √(q:ℝ) ∧ √(q:ℝ) - 1/n ≤ (rootLo n q : ℝ) := by
  have hn' : 0 < (n : ℝ) := by positivity
  let z := (n:ℚ)^2*q
  have hz : 0 ≤ z := mul_nonneg (sq_nonneg _) (by exact_mod_cast hq)
  let k := Nat.sqrt ⌊z⌋₊
  have hlo : (k:ℚ)^2 ≤ z := by
    rw [sq]
    exact le_trans (by exact_mod_cast Nat.sqrt_le ⌊z⌋₊) (Nat.floor_le hz)
  have hhi : z < ((k:ℚ)+1)^2 := by
    simpa only [Nat.cast_mul,Nat.cast_succ,sq,k] using
      ((Nat.floor_lt hz).mp (Nat.lt_succ_sqrt ⌊z⌋₊))
  have hlo' : (k:ℝ)^2 ≤ (n:ℝ)^2*(q:ℝ) := by exact_mod_cast hlo
  have hhi' : (n:ℝ)^2*(q:ℝ) < ((k:ℝ)+1)^2 := by exact_mod_cast hhi
  change (((k:ℚ)/n:ℚ) : ℝ) ≤ _ ∧ _ ≤ (((k:ℚ)/n:ℚ) : ℝ)
  push_cast
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow,div_le_iff₀ (by positivity),mul_comm]
    exact hlo'
  · rw [sub_le_iff_le_add,← add_div]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (by positivity),mul_comm]
    exact hhi'.le

theorem rootLo_le {q : ℚ} (hq : 0 ≤ (q : ℝ)) (n : ℕ) :
    (rootLo n q : ℝ) ≤ √(q:ℝ) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [rootLo]
  · exact (rootLo_bounds hn hq).1

theorem rootLo_limit {u : ℕ → ℚ} {x : ℝ} (hx : 0 < x)
    (h : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => (rootLo n (u n) : ℝ)) atTop (𝓝 √x) := by
  have hb : ∀ᶠ n in atTop, (rootLo n (u n) : ℝ) ≤ √(u n : ℝ) ∧
      √(u n : ℝ) - 1/n ≤ (rootLo n (u n) : ℝ) := by
    filter_upwards [eventually_gt_atTop 0,h.eventually_const_lt hx] with n hn hq
    exact rootLo_bounds hn hq.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h.sqrt.sub tendsto_one_div_atTop_nhds_zero_nat) h.sqrt (hb.mono fun _ h => h.2) (hb.mono fun _ h => h.1)

def dLo (n : ℕ) (V a : Box) : ℚ :=
  if 0 < V.l then
    rootLo n (2*piHi n*V.r)⁻¹ * expFloor n (-a.size^2/(2*V.l))
  else 0

theorem dLo_nonneg (n : ℕ) (V a : Box) : 0 ≤ (dLo n V a : ℝ) := by
  unfold dLo
  split
  · rw [Rat.cast_mul]
    exact mul_nonneg (rootLo_nonneg _ _) (by exact_mod_cast expFloor_nonneg _ _)
  · simp

variable {v : ℝ≥0} {V a : Box} {x : ℝ}

theorem dLo_le (n : ℕ) (hv : V.Holds v) (ha : a.Holds x) :
    (dLo n V a : ℝ) ≤ gaussianPDFReal 0 v x := by
  unfold dLo
  split
  · next h =>
    have h' : 0 < (V.l:ℝ) := by exact_mod_cast h
    have hp := h'.trans_le hv.1
    have ht := hp.trans_le hv.2
    have hh : 0 < (piHi n : ℝ) := Real.pi_pos.trans_le (piHi_ge n)
    rw [Rat.cast_mul, gaussianPDFReal, sub_zero, ← Real.sqrt_inv]
    refine mul_le_mul ((rootLo_le (by push_cast; positivity) _).trans ?_)
      ((expFloor_le _ _).trans ?_) (by exact_mod_cast expFloor_nonneg _ _) (by positivity)
    · push_cast
      apply Real.sqrt_le_sqrt
      exact inv_anti₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left (piHi_ge n) (by norm_num)) hv.2 hp.le (by positivity))
    · apply Real.exp_le_exp.mpr
      push_cast
      rw [neg_div,neg_div,neg_le_neg_iff]
      refine div_le_div₀ (sq_nonneg _) ?_ (by positivity) ?_
      · simpa using pow_le_pow_left₀ (abs_nonneg x) ha.size 2
      · exact mul_le_mul_of_nonneg_left hv.1 (by norm_num)
  · simpa using gaussianPDFReal_nonneg 0 v x

theorem dLo_limit {V a : ℕ → Box} (hv : 0 < (v:ℝ))
    (hV : Narrows V v) (ha : Narrows a x) :
    Tendsto (fun n => (dLo n (V n) (a n) : ℝ)) atTop (𝓝 (gaussianPDFReal 0 v x)) := by
  have hr := rootLo_limit (u := fun n => (2*piHi n*(V n).r)⁻¹)
    (x := (2*π*(v:ℝ))⁻¹) (by positivity) (by
      simpa using ((piHi_limit.const_mul 2).mul hV.2).inv₀ (by positivity))
  have he := expFloor_limit (u := fun n => -(a n).size^2/(2*(V n).l))
    (x := -x^2/(2*(v:ℝ))) (by
      have ht := (ha.size.pow 2).neg.div (hV.1.const_mul 2) (by positivity)
      change Tendsto (fun n => -((a n).size : ℝ)^2 / (2 * ((V n).l : ℝ))) atTop
        (𝓝 (-|x|^2 / (2 * (v : ℝ)))) at ht
      simpa using ht)
  rw [gaussianPDFReal,sub_zero,← Real.sqrt_inv]
  refine (hr.mul he).congr' ?_
  filter_upwards [hV.pos hv] with n hn
  simp only [dLo,if_pos hn,Rat.cast_mul]

#print axioms dLo_le
#print axioms dLo_limit
end MAIS.CoinLine.Cert
