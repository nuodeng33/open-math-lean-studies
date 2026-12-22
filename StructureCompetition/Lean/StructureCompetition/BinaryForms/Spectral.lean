module

public import StructureCompetition.BinaryForms.Circle

/-! Spectral homogeneity, point separation, and the full norm comparison. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

open Real

theorem trace_add (d : ℕ) (P Q : ℝ[X]) (t : ℝ) :
    traceForm d (P+Q) t=traceForm d P t+traceForm d Q t :=
  hom_add _ _ _ _ _

theorem trace_sub (d : ℕ) (P Q : ℝ[X]) (t : ℝ) :
    traceForm d (P-Q) t=traceForm d P t-traceForm d Q t :=
  hom_sub _ _ _ _ _

theorem trace_scale (d : ℕ) (P : ℝ[X]) (a t : ℝ) :
    traceForm d (a • P) t=a*traceForm d P t :=
  hom_smul _ _ _ _ _

theorem trace_mul (h : Form d P) (h' : Form e Q) (t : ℝ) :
    traceForm (d+e) (P*Q) t=traceForm d P t * traceForm e Q t :=
  hom_mul h h' _ _

theorem trace_affine (h : Form d P) {t : ℝ} (hp : cos t≠0) :
    traceForm d P t=cos t^d * P.eval (tan t) := by
  rw [traceForm,hom_affine h hp,tan_eq_sin_div_cos]

theorem trace_ext (h : Form d P) (h' : Form d Q)
    (he : ∀ t ∈ period, traceForm d P t=traceForm d Q t) : P=Q := by
  apply P.eq_of_infinite_eval_eq Q
  refine Set.infinite_univ.mono (fun y _ => ?_)
  have hp := (cos_arctan_pos y).ne'
  have e := he (arctan y) (Ioo_subset_Ioc_self (arctan_mem_Ioo _))
  rw [trace_affine h hp,trace_affine h' hp,tan_arctan] at e
  exact mul_left_cancel₀ (pow_ne_zero _ hp) e

theorem spectral_pos (h : Form d P) (hne : P≠0) : 0<spectral d P := by
  apply lt_of_le_of_ne (spectral_nonneg _ _)
  intro e
  apply hne
  refine trace_ext h (show Form d 0 by simp [Form]) (fun t _ => ?_)
  have hx := (trace_le d P t).trans_eq e.symm
  rw [abs_nonpos_iff.mp hx]
  simp [traceForm,hom]

theorem ratio_pos (h : Form d P) (hne : P≠0) : 0<ratio d P :=
  div_pos (spectral_pos h hne) (bombieri_pos h hne)

theorem spectral_scale (d : ℕ) (P : ℝ[X]) (a : ℝ) :
    spectral d (a • P)=|a| *spectral d P := by
  apply le_antisymm
  · apply (spectral_le_iff _ _ _).mpr
    intro t
    rw [trace_scale,abs_mul]
    exact mul_le_mul_of_nonneg_left (trace_le _ _ _) (abs_nonneg _)
  obtain ⟨t,_,ht⟩ := spectral_contact d P
  have e := trace_le d (a • P) t
  rwa [trace_scale,abs_mul,ht] at e

theorem bombieri_scale (d : ℕ) (P : ℝ[X]) (a : ℝ) :
    bombieri d (a • P)=|a| *bombieri d P := by
  rw [bombieri,bombieri,energy_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem ratio_scale (d : ℕ) (P : ℝ[X]) {a : ℝ} (ha : a≠0) :
    ratio d (a • P)=ratio d P := by
  rw [ratio,ratio,spectral_scale,bombieri_scale,mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]

theorem ratio_sq (d : ℕ) (P : ℝ[X]) : ratio d P^2=spectral d P^2/energy d P := by
  rw [ratio,div_pow,bombieri_sq]

theorem spectral_distance (d : ℕ) (P Q : ℝ[X]) :
    |spectral d P-spectral d Q|≤bombieri d (P-Q) := by
  apply le_trans _ (spectral_le_bombieri d (P-Q))
  obtain ⟨x,_,hx⟩ := spectral_contact d P
  obtain ⟨y,_,hy⟩ := spectral_contact d Q
  have hx' := trace_le d (P-Q) x
  have hy' := trace_le d (P-Q) y
  rw [trace_sub] at hx' hy'
  have h₁ := (abs_sub_abs_le_abs_sub _ _).trans hx'
  rw [abs_sub_comm] at hy'
  have h₂ := (abs_sub_abs_le_abs_sub _ _).trans hy'
  rw [hx] at h₁
  rw [hy] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂,trace_le d P y],by linarith only [h₁,trace_le d Q x]⟩

theorem spectral_unit_ne (h : spectral d P=1) : P≠0 := by
  intro e
  obtain ⟨t,_,ht⟩ := spectral_contact d P
  rw [h,e] at ht
  simp [traceForm,hom] at ht

end
end StructureCompetition.BinaryForms
