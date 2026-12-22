module

public import StructureCompetition.BinaryForms.Powers

/-! A single projective period, with one endpoint representing the vertical line. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

open Real

def period := Set.Ioc (-(π/2)) (π/2)

def traceForm (d : ℕ) (P : ℝ[X]) (t : ℝ) := hom d P (cos t) (sin t)

def values (d : ℕ) (P : ℝ[X]) :=
  (fun t => |traceForm d P t|) '' Set.Icc (-(π/2)) (π/2)

def spectral (d : ℕ) (P : ℝ[X]) := sSup (values d P)

def ratio (d : ℕ) (P : ℝ[X]) := spectral d P / bombieri d P

def Feasible (d : ℕ) (P : ℝ[X]) := spectral d P ≤ 1

def Active (d : ℕ) (P : ℝ[X]) (t : ℝ) := |traceForm d P t|=1

theorem vertical_mem : π/2 ∈ period := ⟨by linarith [pi_pos],le_rfl⟩

theorem period_mem : period ⊆ Set.Icc (-(π/2)) (π/2) := Set.Ioc_subset_Icc_self

theorem projective_angle {x y : ℝ} (h : x^2+y^2=1) :
    ∃ t ∈ period, ∃ c : ℝ, |c|=1 ∧ x=c*cos t ∧ y=c*sin t := by
  by_cases hx : x=0
  · subst x
    refine ⟨_,vertical_mem,y,?_,by rw [cos_pi_div_two,mul_zero],by rw [sin_pi_div_two,mul_one]⟩
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    linarith only [h]
  let t := arctan (y/x)
  have ht := arctan_mem_Ioo (y/x)
  have cp : cos t≠0 := (cos_arctan_pos _).ne'
  have h₁ : x=x/cos t*cos t := (div_mul_cancel₀ _ cp).symm
  have h₂ : y=x/cos t*sin t := by
    have he : sin t/cos t=y/x := (tan_eq_sin_div_cos t).symm.trans (tan_arctan _)
    rw [div_mul_eq_mul_div,mul_div_assoc,he,mul_div_cancel₀ _ hx]
  refine ⟨t,⟨ht.1,ht.2.le⟩,x/cos t,?_,h₁,h₂⟩
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,one_pow]
  calc
    _ = (x/cos t)^2*(cos t^2+sin t^2) := by rw [cos_sq_add_sin_sq,mul_one]
    _ = 1 := by rw [mul_add,←mul_pow,←mul_pow,←h₁,←h₂,h]

theorem angle_value (d : ℕ) (P : ℝ[X]) {x y : ℝ} (h : x^2+y^2=1) :
    ∃ t ∈ period, |hom d P x y|=|traceForm d P t| := by
  obtain ⟨t,ht,c,hc,hx,hy⟩ := projective_angle h
  exact ⟨t,ht,by rw [hx,hy,hom_scale,abs_mul,abs_pow,hc,one_pow,one_mul];rfl⟩

theorem trace_continuous (d : ℕ) (P : ℝ[X]) : Continuous (traceForm d P) := by
  unfold traceForm hom
  fun_prop

theorem values_compact (d : ℕ) (P : ℝ[X]) : IsCompact (values d P) :=
  isCompact_Icc.image (trace_continuous d P).abs

theorem spectral_max (d : ℕ) (P : ℝ[X]) : IsGreatest (values d P) (spectral d P) :=
  (values_compact d P).isGreatest_sSup ⟨_,π/2,period_mem vertical_mem,rfl⟩

theorem hom_le (d : ℕ) (P : ℝ[X]) {x y : ℝ} (h : x^2+y^2=1) :
    |hom d P x y| ≤ spectral d P := by
  obtain ⟨t,ht,e⟩ := angle_value d P h
  exact e.trans_le ((spectral_max d P).2 ⟨t,period_mem ht,rfl⟩)

theorem trace_le (d : ℕ) (P : ℝ[X]) (t : ℝ) : |traceForm d P t| ≤ spectral d P :=
  hom_le d P (cos_sq_add_sin_sq t)

theorem spectral_contact (d : ℕ) (P : ℝ[X]) :
    ∃ t ∈ period, |traceForm d P t|=spectral d P := by
  obtain ⟨s,_,e⟩ := (spectral_max d P).1
  obtain ⟨t,ht,h⟩ := angle_value d P (cos_sq_add_sin_sq s)
  exact ⟨t,ht,h.symm.trans e⟩

theorem spectral_le_iff (d : ℕ) (P : ℝ[X]) (a : ℝ) :
    spectral d P≤a ↔ ∀ t, |traceForm d P t|≤a := by
  refine ⟨fun h t => (trace_le d P t).trans h,?_⟩
  intro h
  obtain ⟨t,_,ht⟩ := spectral_contact d P
  exact ht.symm.trans_le (h t)

theorem spectral_nonneg (d : ℕ) (P : ℝ[X]) : 0≤spectral d P :=
  (abs_nonneg _).trans (trace_le d P 0)

theorem spectral_le_bombieri (d : ℕ) (P : ℝ[X]) : spectral d P≤bombieri d P :=
  (spectral_le_iff _ _ _).mpr (fun t => hom_bound _ _ (cos_sq_add_sin_sq t))

end
end StructureCompetition.BinaryForms
