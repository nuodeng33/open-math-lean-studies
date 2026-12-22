module

public import StructureCompetition.BinaryForms.ArcComplete

/-! An if and only if normal form for all feasible binary forms with exactly one inactive critical direction. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {a b : ℝ}

theorem cheb_endpoint (hd : 3≤d) (hb : cos (step d)<b) (hu : b<1) (ha : |a|=1) (s : ℝ) :
    |traceForm d (a • cheb d b s) s|<1 := by
  have hp := (cos_step_pos hd).trans hb
  have hg : |b|≤1 := (abs_of_pos hp).trans_le hu.le
  have hx := step_positive (by omega : 0<d)
  have ht : arccos b<step d := by
    have he := arccos_lt_arccos (neg_one_le_cos _) hb hu.le
    rwa [arccos_cos hx.le (step_lt_pi hd).le] at he
  have hv := arccos_pos.mpr hu
  have h₁ : 0<(d:ℝ)*arccos b := by positivity
  have h₂ := (mul_lt_mul_of_pos_left ht (by positivity : 0<(d:ℝ))).trans_eq
    (turns (by omega : 0<d))
  rw [trace_scale,abs_mul,ha,one_mul,cheb_trace _ hg,sub_self,cos_zero,mul_one,abs_lt]
  exact ⟨cos_pi.symm.trans_lt (cos_lt_cos_of_nonneg_of_le_pi h₁.le le_rfl h₂),
    (cos_lt_cos_of_nonneg_of_le_pi le_rfl h₂.le h₁).trans_eq cos_zero⟩

theorem cheb_counts (hd : 3≤d) (hb : cos (step d)<b) (hu : b<1) (ha : |a|=1) (s : ℝ) :
    let P := a • cheb d b s
    spectral d P=1 ∧ Nonconstant d P ∧ (critical d P).ncard=d ∧ (contacts d P).ncard+1=d := by
  have hc := cheb_card hd hb s
  exact (cheb_chain hd hb hu.le ha s).counts hc (Finset.card_pos.mp (by omega))
    (by rw [sub_add_cancel];exact cheb_endpoint hd hb hu ha s)

theorem one_inactive_iff (hd : 3≤d) :
    (Form d P ∧ spectral d P=1 ∧ Nonconstant d P ∧
      (critical d P).ncard=d ∧ (contacts d P).ncard+1=d) ↔
      ∃ s a b : ℝ, |a|=1 ∧ cos (π/d)<b ∧ b<1 ∧ P=a • cheb d b s := by
  constructor
  · rintro ⟨hp,hu,hn,hg,hc⟩
    obtain ⟨s,_,_,h⟩ := one_inactive_normal hd hp hu.le hn hg hc
    exact ⟨s,h⟩
  rintro ⟨s,a,b,ha,hb,hu,rfl⟩
  exact ⟨(cheb_form _ _ _).scale _,cheb_counts hd hb hu ha s⟩

end
end StructureCompetition.BinaryForms
