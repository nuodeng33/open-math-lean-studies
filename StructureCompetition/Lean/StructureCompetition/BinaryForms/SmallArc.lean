module

public import StructureCompetition.BinaryForms.SmallMonotone

/-! An independent low-degree exclusion by a feasible increasing Chebyshev arc in an actual coefficient neighborhood. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {a b : ℝ} {P : ℝ[X]}

theorem cheb_continuous (d j : ℕ) (s : ℝ) :
    Continuous (fun b => (cheb d b s).coeff j) := by
  induction d using Nat.twoStepInduction generalizing j with
  | zero => simp only [cheb]; exact continuous_const
  | one =>
    simp only [cheb,smul_eq_C_mul,coeff_C_mul]
    fun_prop
  | more d ih hg =>
    simp only [cheb,coeff_sub,smul_eq_C_mul,coeff_C_mul]
    simp only [coeff_mul]
    fun_prop

theorem cheb_distance (d : ℕ) (a s : ℝ) (P : ℝ[X]) :
    Continuous (fun b => energy d (a • cheb d b s-P)) := by
  simp only [energy_eq,coeff_sub,smul_eq_C_mul,coeff_C_mul]
  exact continuous_finsetSum _ fun j _ =>
    ((((cheb_continuous d j s).const_mul _).sub continuous_const).pow _).div_const _

theorem small_no_max (hd : 3≤d) (hu : d≤5) (ha : |a|=1) (hb : b∈Ioo (cos (step d)) 1)
    (s : ℝ) : ¬LocalMaximum d (a • cheb d b s) := by
  rintro ⟨_,_,r,hr,hm⟩
  have hv : energy d (a • cheb d b s-a • cheb d b s)<r := by
    simpa [energy_eq] using hr
  have hh := (cheb_distance d a s (a • cheb d b s)).continuousAt.eventually (gt_mem_nhds hv)
  have hi : ∀ᶠ c in 𝓝[>] b, c∈Ioo b 1 := Ioo_mem_nhdsGT hb.2
  obtain ⟨c,hc,he⟩ := (hi.and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  have ht := small_increasing hd hu ha s hb (show c∈Ioo (cos (step d)) 1 from
    ⟨hb.1.trans hc.1,hc.2⟩) hc.1
  apply ht.not_ge
  apply hm _ ((cheb_form _ _ _).scale _) _ he
  rw [Feasible,spectral_scale,ha,one_mul]
  exact cheb_feasible d ((abs_of_pos (((cos_step_pos hd).trans hb.1).trans hc.1)).trans_le hc.2.le) _

theorem codim_one_arc (hd : 3≤d) (hp : Form d P) (hf : Feasible d P)
    (hn : Nonconstant d P) (hg : (critical d P).ncard=d) (hc : (contacts d P).ncard+1=d) :
    ¬LocalMaximum d P := by
  rcases le_or_gt d 5 with hu|hu
  · obtain ⟨s,_,_,a,b,ha,hb,hv,rfl⟩ := one_inactive_normal hd hp hf hn hg hc
    exact small_no_max hd hu ha ⟨hb,hv⟩ _
  exact fun h => high_single_exclusion hu hp hf hn hg hc h.balanced

end
end StructureCompetition.BinaryForms
