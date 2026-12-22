module

public import StructureCompetition.BinaryForms.LogCap

/-! A finite version of the elementary square-root obstruction, uniform in the number of missing directions. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d m r : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ}

theorem loss_arithmetic {D L R X Y M : ℝ} (hx : 0<X) (hx' : X^2=D)
    (hy : 0≤Y) (hy' : Y≤2*X) (hr : 0≤R) (hr' : R≤2*X) (hl : R≤2*L)
    (hm : M=D-R)
    (hb : M*(Y-7)≤R*(3+(R+2)*(Y/2)+X/2)) :
    (1-2*(L/X)^2)*Y≤16 := by
  have h₁ := mul_le_mul hr' hy' hy (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hr' hx.le
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hl 2) hy
  rw [hm] at hb
  apply le_of_mul_le_mul_right _ (by positivity : 0<X^2)
  rw [mul_right_comm,sub_mul,one_mul,div_pow,mul_assoc,div_mul_cancel₀ _ (by positivity)]
  linarith only [hb,h₁,h₂,h₃,hx',congrArg (·*Y) hx',hr]

theorem log_le_twice_sqrt (hd : 0<d) : log d≤2*Real.sqrt d := by
  have ht := Real.log_le_sub_one_of_pos (by positivity : 0<Real.sqrt d)
  rw [Real.log_sqrt (by positivity)] at ht
  linarith only [ht]

theorem CriticalFrame.loss_bound (h : CriticalFrame d P b S) (hd : 16≤d)
    (hb : Balanced d P) (hn : ¬Harmonic d P) :
    (1-2*(lostDirections d P/Real.sqrt d)^2)*log d≤16 := by
  let m := (fullArcs d P b S).card
  let r := d-m
  have hh : (16:ℝ)≤d := by exact_mod_cast hd
  have hp : 0<Real.sqrt d := by positivity
  have hy : 0≤log d := Real.log_nonneg (by linarith only [hh])
  have he := Real.sq_sqrt (show 0≤(d:ℝ) by positivity)
  by_cases hl : (lostDirections d P:ℝ)≤Real.sqrt d
  case neg =>
    have hv := (one_le_div hp).mpr (le_of_not_ge hl)
    have hg := one_le_pow₀ hv (n := 2)
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hg]) hy) (by norm_num)
  have hr : (r:ℝ)≤2*lostDirections d P := by exact_mod_cast h.missing.2
  have hm : (m:ℝ)=d-(r:ℝ) := by
    have hk : m≤d := h.missing.1
    rw [show r=d-m from rfl,Nat.cast_sub hk]
    ring
  have hs : 4≤Real.sqrt d := le_of_sq_le_sq (by linarith only [hh,he]) hp.le
  have ht : 4*Real.sqrt d≤d := by
    linarith only [mul_le_mul_of_nonneg_right hs hp.le,he]
  have hv : d≤2*m := by
    have hg : (d:ℝ)≤2*m := by linarith only [hr,hl,ht,hm]
    exact_mod_cast hg
  have hk : 2≤m := by omega
  obtain ⟨h₁,h₂⟩ := h.finite_restriction (by omega) hb hn hk
  exact loss_arithmetic hp he hy (log_le_twice_sqrt (by omega)) (Nat.cast_nonneg r)
    (by linarith only [hr,hl]) hr hm (log_restriction (by omega) hv (h₁.trans h₂))

end
end StructureCompetition.BinaryForms
