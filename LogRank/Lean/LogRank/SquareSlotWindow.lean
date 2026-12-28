module

public import LogRank.SquareSlotApex

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d k N : ℕ} {v f : Key Z d → ℝ} {ε : ℝ}

theorem window_length (he : 0 < ε) (hε : ε ≤ 1) :
    ∃ N, 1 ≤ amp N * ε ∧ amp N * ε ≤ 16 := by
  have hg : 1 ≤ 1/ε := (one_le_div he).mpr hε
  obtain ⟨m,hl,hr⟩ := exists_nat_pow_near hg (by norm_num : (1:ℝ) < 16)
  have eq (j) : (16:ℝ)^j = amp j := by
    induction j with
    | zero => simp [amp,wt]
    | succ j ih => rw [pow_succ',ih,amp_succ]
  rw [eq] at hl hr
  refine ⟨m+1, ((div_lt_iff₀ he).mp hr).le,?_⟩
  rw [amp_succ,mul_assoc]
  exact mul_le_of_le_one_right (by norm_num) ((le_div_iff₀ he).mp hl)

def windowConstant (d k : ℕ) : ℝ := 2312*(1+peakCap d k)

theorem window_ge (d k : ℕ) : 1 ≤ windowConstant d k := by
  unfold windowConstant
  linarith [peakCap_ge d k]

theorem window_mono (d : ℕ) : Monotone (windowConstant d) := by
  intro a b h
  have hg := pow_le_pow_left₀ (tilt_pos d a).le (tilt_mono d h) 2
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg
      (zero_le_one.trans (absorbRate_ge d))) (zero_le_one.trans (basePrice_ge d))))
      (by norm_num)

/-- At most k (N+1) prescribed quadratic measurements suffice.
Only even slot counts are used. No dependence on the alphabet size enters the price. -/
theorem inversion_window (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : 2*k ≤ d)
    (he : 0 < ε) (hN : 1 ≤ amp N * ε) (hw : Window f v k N ε) :
    |f ⬝ᵥ v|^4 ≤ windowConstant d k * ε := by
  obtain ⟨X,hX,hx,hcap⟩ := window_control hc hf hz hk (by omega) he hw hN
  have hN' : 1 ≤ wt N * Real.sqrt ε := by
    apply (sq_le_sq₀ zero_le_one (mul_nonneg (wt_pos _).le (Real.sqrt_nonneg _))).mp
    rw [one_pow,mul_pow,Real.sq_sqrt he.le]
    exact hN
  have hb := dot_bound hx hd hf hv hz hX (Real.sqrt_pos.mpr he) hN'
  have hs := pow_le_pow_left₀ (sq_nonneg _) hb 2
  have hh := (scalar_square (Real.sqrt ε) X).trans (mul_le_mul_of_nonneg_left
    (add_le_add (Real.sq_sqrt he.le).le hcap) (by norm_num))
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
  apply hs.trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by
    unfold windowConstant
    ring)

theorem inversion_tilted (d : ℕ) (hd : 1 ≤ d) : Inverts d (windowConstant d (d/2)) := by
  intro Z hZ f v k hf hv hspan hz hk hkd ε he he' ht
  obtain ⟨N,hN,_⟩ := window_length he he'
  have hw : Window f v k N ε := window_of_tiny hf he ht (by omega) N
  exact (inversion_window hd hf hv (central_of_span hspan) hz hk hkd he hN hw).trans
    (mul_le_mul_of_nonneg_right (window_mono d (by omega)) he.le)

end LogRank.Square
