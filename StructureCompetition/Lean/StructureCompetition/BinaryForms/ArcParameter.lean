module

public import StructureCompetition.BinaryForms.ClosedRatio

/-! Choose the orientation of the cosine parameter so its derivative is positive throughout a full angular arc. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {x y t : ℝ}

def signedTrace (d : ℕ) (P : ℝ[X]) (x t : ℝ) := traceForm d P x*traceForm d P t

theorem FullArc.oriented (h : FullArc d P x y) :
    signedTrace d P x x=1 ∧ signedTrace d P x y= -1 := by
  have ht := opposite_at_gap h.form h.left h.right h.lt h.regular
  unfold signedTrace
  rcases h.left.sign with hl|hl <;> rcases h.right.sign with hr|hr <;>
    rw [hl,hr] at ht ⊢ <;> norm_num at *

theorem FullArc.deriv_negative (h : FullArc d P x y) (ht : t∈Ioo x y) :
    ∃ c : ℝ, c<0 ∧ HasDerivAt (signedTrace d P x) c t := by
  let g (z) := traceForm d P x*traceForm d (rotor d P) z
  have hd (z) : HasDerivAt (signedTrace d P x) (g z) z :=
    (trace_derivative h.form z).const_mul _
  have hc : Continuous g := continuous_const.mul (trace_continuous _ _)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (signedTrace d P x) g h.lt
    (continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)).continuousOn
    (fun z _ => hd z)
  have hn : g z<0 := by
    rw [he,h.oriented.1,h.oriented.2]
    exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr h.lt)
  refine ⟨g t,?_,hd t⟩
  by_contra! hh
  obtain ⟨u,hu,he'⟩ := isPreconnected_Ioo.intermediate_value hz ht hc.continuousOn
    (show 0∈Icc (g z) (g t) from ⟨hn.le,hh⟩)
  exact mul_ne_zero (abs_pos.mp (by rw [show |traceForm d P x|=1 from h.left];norm_num))
    (h.regular u hu) he'

def arcParam (d : ℕ) (P : ℝ[X]) (x t : ℝ) :=
  arccos (signedTrace d P x t)/(d:ℝ)

theorem FullArc.param_deriv (h : FullArc d P x y) (hd : 0<d) (ht : t∈Ioo x y) :
    ∃ c : ℝ, 0<c ∧ HasDerivAt (arcParam d P x) c t := by
  have hv : |signedTrace d P x t|<1 := by
    rw [signedTrace,abs_mul,show |traceForm d P x|=1 from h.left,one_mul]
    exact h.inactive ht
  obtain ⟨ha,hb⟩ := abs_lt.mp hv
  obtain ⟨c,hc,hc'⟩ := h.deriv_negative ht
  have hh := ((hasDerivAt_arccos ha.ne' hb.ne).comp t hc').div_const (d:ℝ)
  have hs : 0<1-signedTrace d P x t^2 := sub_pos.mpr (by
    rw [←sq_abs]
    exact pow_lt_one₀ (abs_nonneg _) hv (by decide))
  exact ⟨_,div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) hc)
    (by positivity),hh⟩

structure Parametrizes (x y a h : ℝ) (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  left : φ x=a
  right : φ y=a+h
  deriv : ∀ t∈Ioo x y, ∃ c : ℝ, 0<c ∧ HasDerivAt φ c t

theorem FullArc.matching_cosine (h : FullArc d P x y) (hd : 0<d) :
    ∃ a φ, Parametrizes x y a (step d) φ ∧
      ∀ t∈Ioo x y, traceForm d P t=cos (d*φ t) := by
  have hc : Continuous (arcParam d P x) :=
    (continuous_arccos.comp (continuous_const.mul (trace_continuous _ _))).div_const _
  have hl : arcParam d P x x=0 := by rw [arcParam,h.oriented.1,arccos_one,zero_div]
  have hr : arcParam d P x y=step d := by rw [arcParam,h.oriented.2,arccos_neg_one,step]
  have he (t) (ht : t∈Ioo x y) : cos (d*arcParam d P x t)=signedTrace d P x t := by
    have hv : |signedTrace d P x t|<1 := by
      rw [signedTrace,abs_mul,show |traceForm d P x|=1 from h.left,one_mul]
      exact h.inactive ht
    obtain ⟨ha,hb⟩ := abs_lt.mp hv
    rw [arcParam,mul_div_cancel₀ _ (by positivity : (d:ℝ)≠0),cos_arccos ha.le hb.le]
  rcases h.left.sign with hh|hh
  · refine ⟨0,arcParam d P x,⟨hc,hl,hr.trans (zero_add _).symm,fun _ ht => h.param_deriv hd ht⟩,fun t ht => ?_⟩
    rw [he _ ht,signedTrace,hh,one_mul]
  refine ⟨step d,fun t => arcParam d P x t+step d,
    ⟨hc.add continuous_const,by rw [hl,zero_add],by rw [hr],fun t ht => ?_⟩,fun t ht => ?_⟩
  · obtain ⟨c,hc,hc'⟩ := h.param_deriv hd ht
    exact ⟨c,hc,hc'.add_const _⟩
  rw [mul_add,turns hd,cos_add_pi,he _ ht,signedTrace,hh,neg_one_mul,neg_neg]

end
end StructureCompetition.BinaryForms
