module

public import StructureCompetition.BinaryForms.LowestMode

/-! Both fundamental frequencies survive on a lower alternating grid and already supply more than eight units of binomial mass. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ}

theorem lower_choose (d j : ℕ) (hp : 1≤j) (hh : j≤d/2) : d≤d.choose j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j=0
    · simp [h]
    exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem mass_lower (h : Admissible d k (-1)) (hk : k<d) : 8<modeMass d k (-1) := by
  have h₀ := h.1
  obtain ⟨n,hn⟩ := h.alternating.2
  have hn' : d=k+(n+n) := by omega
  have he : mode d n=k := by rw [mode,hn'];push_cast;ring
  have hg : mode d (d-n)= -(k:ℝ) := by
    rw [mode,Nat.cast_sub (by omega : n≤d),hn'];push_cast;ring
  have hl : n∈modes d k (-1) := mem_modes.mpr ⟨by omega,by
    rw [he,turns h.grid_pos,cis_pi,Complex.ofReal_neg,Complex.ofReal_one]⟩
  have hr : d-n∈modes d k (-1) := mem_modes.mpr ⟨by omega,by
    rw [hg,neg_mul,turns h.grid_pos,cis_neg,cis_pi];norm_num⟩
  have hs : ({n,d-n} : Finset ℕ) ⊆ modes d k (-1) := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact hl
    exact hr
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := fun j => (d.choose j:ℝ)) (fun _ hj _ => (mode_positive hj).le)
  rw [Finset.sum_pair (by omega : n≠d-n),Nat.choose_symm (by omega : n≤d)] at hh
  refine lt_of_lt_of_le ?_ hh
  have hv := lower_choose d n (by omega) (by omega)
  exact_mod_cast (show 8<d.choose n+d.choose n by omega)

theorem small_grid_energy (h : Admissible d k (-1)) (hk : k<d) (s : ℝ) :
    energy d (regular d k (-1) s)<2^(d-1)/4 := by
  have hd : 1≤d := by omega
  rw [regular_energy h,criticalValue,inv_div,div_lt_div_iff₀ h.mass_pos (by norm_num)]
  have he : (2:ℝ)^d=2^(d-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel hd]
  rw [he]
  linarith only [mul_lt_mul_of_pos_left (mass_lower h hk) (by positivity : 0<(2:ℝ)^(d-1))]

end
end StructureCompetition.BinaryForms
