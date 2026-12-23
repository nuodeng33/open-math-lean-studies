module

public import StructureCompetition.BinaryForms.DoubledFrame

/-! On the punctured disk the cosine Laurent map avoids every feasible boundary value. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {A : ℕ → ℂ} {q z : ℂ}

def laurent (d : ℕ) (H : ℂ[X]) (z : ℂ) := H.eval z/(2*z^d)

def slitMap (d : ℕ) (q : ℂ) := (1+(q^d)^2)/(2*q^d)

theorem unit_cis (hz : ‖z‖=1) : cis z.arg=z := by
  simpa only [cis,hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z

theorem FourierData.laurent_trace (h : FourierData d P A) (t : ℝ) :
    laurent d (diskPolynomial d A) (cis t)=(traceForm d P t:ℂ) := by
  rw [laurent,h.disk_angle,cis_mul,mul_div_cancel_left₀ _
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (cis_ne _)))]

theorem slit_trace (d : ℕ) (t : ℝ) :
    slitMap d (cis t)=(cos (d*t):ℂ) := by
  rw [slitMap,←cis_mul,div_eq_iff (mul_ne_zero (by norm_num) (cis_ne _))]
  have he := cis_sym (d*t)
  rw [cis_neg] at he
  calc
    _ = ((cis (d*t))⁻¹+cis (d*t))*cis (d*t) := by
      rw [add_mul,inv_mul_cancel₀ (cis_ne _),sq]
    _ = _ := by rw [he];ring

theorem slit_equal {w : ℂ} (hq : q≠0) (hw : w≠0) (he : slitMap d q=slitMap d w) :
    q^d=w^d ∨ q^d*w^d=1 := by
  rw [slitMap,slitMap,div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hq))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hw))] at he
  apply or_iff_not_imp_left.mpr
  intro hn
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  rw [mul_zero]
  linear_combination he/2

theorem slit_exclusion (hd : 0<d) (hq : q≠0) (hn : ‖q‖<1) {x : ℝ} (hx : |x|≤1) :
    slitMap d q≠(x:ℂ) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  let t := arccos x/(d:ℝ)
  have ht : slitMap d (cis t)=(x:ℂ) := by
    rw [slit_trace,show (d:ℝ)*t=arccos x by unfold t;field_simp,cos_arccos hl hr]
  intro he
  have hh := pow_lt_one₀ (norm_nonneg _) hn hd.ne'
  rcases slit_equal hq (cis_ne _) (he.trans ht.symm) with hv|hv
  · have eq := congrArg norm hv
    rw [norm_pow,norm_pow,circle_norm,one_pow] at eq
    exact hh.ne eq
  have eq := congrArg norm hv
  rw [norm_mul,norm_pow,norm_pow,circle_norm,one_pow,mul_one,norm_one] at eq
  exact hh.ne eq

structure DiskData (d : ℕ) (H : ℂ[X]) : Prop where
  positive : 0<d
  center : H.eval 0≠0
  even : ∀ z, H.eval (-z)=H.eval z
  regular : ∀ z, ‖z‖<1 → (diskCritical d H).eval z≠0
  boundary : ∀ z, ‖z‖=1 → ∃ x : ℝ, |x|≤1 ∧ laurent d H z=(x:ℂ)

theorem CriticalFrame.disk_data {S : Finset ℝ} {b : ℝ}
    (h : CriticalFrame d P b S) (hd : 0<d) (ha : FourierData d P A) :
    DiskData d (diskPolynomial d A) := by
  refine ⟨hd,norm_pos_iff.mp (ha.disk_center.symm ▸ h.top_positive),disk_even d A,
    fun _ hz => h.disk_regular hd ha hz.ne,fun z hz => ?_⟩
  exact ⟨_,(trace_le d P z.arg).trans h.unit.le,by
    simpa only [unit_cis hz] using ha.laurent_trace z.arg⟩

end
end StructureCompetition.BinaryForms
