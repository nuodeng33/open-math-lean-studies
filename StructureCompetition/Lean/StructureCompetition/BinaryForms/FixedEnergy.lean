module

public import StructureCompetition.BinaryForms.SharpRates

/-! The same improvements can be realized at exactly the original positive Bombieri norm. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d q : ℕ} {P Q : ℝ[X]}

def ImprovesOnSphere (d : ℕ) (P : ℝ[X]) (q : ℕ) :=
  ∃ c r : ℝ, 0<c ∧ 0<r ∧ ∀ δ∈Ioc (0:ℝ) r, ∃ Q, Form d Q ∧ Q≠0 ∧
    energy d Q=energy d P ∧ bombieri d (Q-P)≤δ ∧ c*δ^q≤ratio d P-ratio d Q

theorem same_radius_distance (hp : Form d P) (hq : Form d Q) (hn : Q≠0) :
    bombieri d ((bombieri d P/bombieri d Q) • Q-P)≤2*bombieri d (Q-P) := by
  let b := bombieri d P/bombieri d Q
  have hh : b • Q-P=(b-1) • Q+(Q-P) := by
    rw [sub_smul,one_smul,←add_sub_assoc,sub_add_cancel]
  have h := bombieri_pos hq hn
  rw [hh]
  refine (bombieri_triangle (hq.scale _) (hq.sub hp)).trans ?_
  rw [bombieri_scale,←abs_of_pos h,←abs_mul,sub_mul,one_mul,
    show b*bombieri d Q=bombieri d P from div_mul_cancel₀ _ h.ne',abs_sub_comm,two_mul]
  exact add_le_add_left (bombieri_distance hq hp) _

theorem fixed_energy_iff (hp : Form d P) (hn : P≠0) :
    ImprovesOnSphere d P q ↔ Improves d P q := by
  constructor
  · rintro ⟨c,r,hc,hr,h⟩
    refine ⟨c,hc,?_⟩
    filter_upwards [Ioc_mem_nhdsGT hr] with δ hδ
    obtain ⟨Q,hq,hne,_,hd,he⟩ := h δ hδ
    exact ⟨Q,hq,hne,hd,he⟩
  rintro ⟨c,hc,h⟩
  obtain ⟨r,hr,hv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((shrink_radius (by norm_num : (0:ℝ)<2)).eventually h)
  refine ⟨c/2^q,r,by positivity,hr,fun δ hδ => ?_⟩
  obtain ⟨Q,hq,hne,hd,he⟩ := hv hδ
  have hs := bombieri_pos hq hne
  have ha := div_pos (bombieri_pos hp hn) hs
  refine ⟨_,hq.scale _,smul_ne_zero ha.ne' hne,?_,?_,?_⟩
  · rw [←bombieri_sq,←bombieri_sq,bombieri_scale,abs_of_pos ha,div_mul_cancel₀ _ hs.ne']
  · exact (same_radius_distance hp hq hne).trans (by linarith only [hd])
  rw [ratio_scale _ _ ha.ne']
  exact le_trans (by rw [div_pow];exact le_of_eq (by ring)) he

end
end StructureCompetition.BinaryForms
