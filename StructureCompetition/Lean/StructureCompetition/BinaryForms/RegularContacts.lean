module

public import StructureCompetition.BinaryForms.Regular

/-! All and only the equally spaced lines are contacts of each admissible signed grid. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {e s t : ℝ}

theorem regular_quantization (h : Admissible d k e) (ha : Active d (regular d k e s) t) :
    ∃ j : ℤ, (j:ℝ)*π=k*(t-s) := by
  rcases h.2 with ⟨rfl,he,hd⟩|⟨rfl,hd,he⟩
  · obtain ⟨i,hi,hv⟩ := mode_zero (k := k) he
    obtain ⟨j,hj,hw⟩ := mode_double h.grid_pos he hd
    have hh := (active_modes h ha hj).trans (active_modes h ha hi).symm
    rw [hv,zero_mul,cos_zero,hw,cos_eq_one_iff] at hh
    obtain ⟨z,hz⟩ := hh
    exact ⟨z,by linarith only [hz]⟩
  obtain ⟨j,hj,hw⟩ := mode_basic h.grid_pos hd he
  apply abs_cos_eq_one_iff.mp
  rw [←hw,active_modes h ha hj]
  exact ha

theorem quantized_site (hk : 0<k) (ht : t∈Ioc (s-step k) (s-step k+π))
    {j : ℤ} (he : (j:ℝ)*π=k*(t-s)) : t∈sites k s := by
  have hp : 0<(k:ℝ) := by exact_mod_cast hk
  have h₁ : (-1:ℝ)<j := by
    apply (mul_lt_mul_iff_left₀ pi_pos).mp
    linarith only [he,turns hk,mul_lt_mul_of_pos_left ht.1 hp]
  have h₂ : (j:ℝ)<k := by
    apply (mul_lt_mul_iff_left₀ pi_pos).mp
    linarith only [he,turns hk,mul_le_mul_of_nonneg_left ht.2 hp.le,pi_pos]
  have h₀ : 0≤j := by
    have hh : (-1:ℤ)<j := by exact_mod_cast h₁
    omega
  have hl : j<(k:ℤ) := by exact_mod_cast h₂
  have eq : (j.toNat:ℝ)=j := by exact_mod_cast Int.toNat_of_nonneg h₀
  have hu : node k s j.toNat=t := by
    apply mul_left_cancel₀ hp.ne'
    rw [node,eq]
    linarith only [he,congrArg (fun r : ℝ => j*r) (turns hk)]
  exact hu ▸ node_mem (by omega : j.toNat<k) s

theorem regular_contacts (h : Admissible d k e) (ht : t∈Ioc (s-step k) (s-step k+π)) :
    Active d (regular d k e s) t ↔ t∈sites k s := by
  constructor
  · intro ha
    obtain ⟨_,he⟩ := regular_quantization h ha
    exact quantized_site h.grid_pos ht he
  intro hs
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
  rw [Active,regular_node h,abs_pow,h.abs,one_pow]

theorem regular_lift (h : Admissible d k e) (s : ℝ) :
    Lift d (regular d k e s) (s-step k) (sites k s)
      (fun _ => ((k:ℝ)*criticalValue d k e)⁻¹) := by
  have loc (x) (hx : x∈sites k s) : x∈Ioc (s-step k) (s-step k+π) := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact node_location (Finset.mem_range.mp hj) _
  refine ⟨regular_spectral h s,loc,fun x hx => (regular_contacts h (loc x hx)).mpr hx,
    fun _ _ => inv_pos.mpr (mul_pos (Nat.cast_pos.mpr h.grid_pos) h.value_pos),?_⟩
  rw [mixture,sites,Finset.sum_image (node_strict h.grid_pos s).injective.injOn]
  conv_lhs => rw [regular,packet,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [regular_node h,smul_smul]

end
end StructureCompetition.BinaryForms
