module

public import StructureCompetition.BinaryForms.Constraint

/-! The contact identity forces an exact harmonic oscillator equation on the whole circle. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {c : ℝ}

theorem LocalMaximum.constraint (hm : LocalMaximum d P) (hn : Nonconstant d P)
    (hd : 3≤d) : ∃ c : ℝ, 0<c ∧ BinaryForms.constraint d P c=0 := by
  have hp := hm.1
  have hf := hm.2.1
  obtain ⟨t,ht,he⟩ := spectral_contact d (rotor d P)
  have hg : traceForm d (rotor d P) t≠0 :=
    abs_ne_zero.mp (he.trans_ne (spectral_pos hp.rotor (rotor_ne_zero hp hn)).ne')
  have hl : |traceForm d P t|<1 :=
    lt_of_le_of_ne ((trace_le _ _ _).trans hf) (fun h => hg (contact_stationary hp hf h))
  have hu : 0<1-traceForm d P t^2 := by
    have hh := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr hl
    rw [sq_abs] at hh
    linarith only [hh]
  let c := (1-traceForm d P t^2)/traceForm d (rotor d P) t^2
  obtain ⟨S,w,h⟩ := hm.balanced
  refine ⟨c,div_pos hu (sq_pos_of_ne_zero hg),double_plus_one (constraint_form hp c)
    h.location (h.full hm hn hd) (fun s hs => constraint_order hp hf (h.sign s hs) _)
      ht (fun hs => hl.ne (h.sign t hs)) ?_⟩
  rw [constraint_value hp]
  unfold c
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hg),sub_self]

theorem oscillator_poly (hp : Form d P) (hn : Nonconstant d P) (hc : constraint d P c=0) :
    P+c • rotor d (rotor d P)=0 := by
  have hz : traceForm (2*d) (constraint d P c)=fun _ => 0 := by
    funext x
    simp [hc,traceForm,hom]
  by_contra ne
  have h₁ := (direction_count hp.rotor (rotor_ne_zero hp hn)).1
  have h₂ := (direction_count (hp.add (hp.rotor.rotor.scale c)) ne).1
  have hu : period.Infinite := Set.Ioc_infinite (by linarith [pi_pos])
  apply hu
  refine (h₁.union h₂).subset (fun t ht => ?_)
  by_cases hg : traceForm d (rotor d P) t=0
  · exact Or.inl ⟨ht,hg⟩
  have hv := (constraint_derivative hp c t).deriv
  rw [hz,deriv_const'] at hv
  refine Or.inr ⟨ht,?_⟩
  rw [trace_add,trace_scale]
  exact (mul_eq_zero.mp hv.symm).resolve_left (mul_ne_zero (by norm_num) hg)

theorem LocalMaximum.oscillator (hm : LocalMaximum d P) (hn : Nonconstant d P)
    (hd : 3≤d) : ∃ u : ℝ, 0<u ∧ ∀ t,
      deriv (deriv (traceForm d P)) t = -(u^2)*traceForm d P t := by
  obtain ⟨c,hc,h⟩ := hm.constraint hn hd
  have he := oscillator_poly hm.1 hn h
  refine ⟨√(c⁻¹),sqrt_pos_of_pos (inv_pos.mpr hc),fun t => ?_⟩
  have hv : traceForm d P t+c*traceForm d (rotor d (rotor d P)) t=0 := by
    rw [←trace_scale,←trace_add,he]
    simp [traceForm,hom]
  rw [←rotor_deriv hm.1,←rotor_deriv hm.1.rotor,sq_sqrt (inv_pos.mpr hc).le]
  apply mul_left_cancel₀ hc.ne'
  rw [←mul_assoc,mul_neg,mul_inv_cancel₀ hc.ne']
  linarith only [hv]

end
end StructureCompetition.BinaryForms
