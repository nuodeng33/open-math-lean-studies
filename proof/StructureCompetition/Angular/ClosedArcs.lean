module

public import StructureCompetition.Angular.MaximalPieces

/-! The closed cone over a compact interval consists of precisely the nonnegative multiples of its unit directions. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

def coneOver (T : Set ℝ) := {z : ℂ | ∃ t∈T, ∃ r : ℝ, 0≤r ∧ z=r • ray t}
def arcCone (a b : ℝ) := coneOver (Icc a b)

variable {T U : Set ℝ} {a b r t : ℝ} {z : ℂ}

theorem cone_zero (ht : T.Nonempty) : 0∈coneOver T := by
  obtain ⟨t,ht⟩ := ht
  exact ⟨t,ht,0,le_rfl,(zero_smul ℝ _).symm⟩

theorem cone_scale (hz : z∈coneOver T) (hr : 0≤r) : r • z∈coneOver T := by
  obtain ⟨t,ht,u,hu,rfl⟩ := hz
  exact ⟨t,ht,r*u,mul_nonneg hr hu,smul_smul _ _ _⟩

theorem cone_mono (h : T⊆U) : coneOver T⊆coneOver U := by
  rintro _ ⟨t,ht,u,hu,rfl⟩
  exact ⟨t,h ht,u,hu,rfl⟩

theorem cone_direction (hz : z≠0) :
    z∈coneOver T ↔ ‖z‖⁻¹ • z∈ray '' T := by
  constructor
  · rintro ⟨t,ht,r,hr,rfl⟩
    have hn : r≠0 := fun he => hz (by rw [he,zero_smul])
    exact ⟨t,ht,by rw [ray_scale_norm hr,inv_smul_smul₀ hn]⟩
  rintro ⟨t,ht,he⟩
  exact ⟨t,ht,‖z‖,norm_nonneg _,by rw [he,smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]⟩

theorem cone_ray : ray t∈coneOver T ↔ ray t∈ray '' T := by
  rw [cone_direction (ray_ne _),ray_norm,inv_one,one_smul]

theorem cone_closed (hc : IsCompact T) (hn : T.Nonempty) : IsClosed (coneOver T) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  have hne : z≠0 := fun he => hz (he.symm ▸ cone_zero hn)
  have hh := mt (cone_direction hne).mpr hz
  have hv : ContinuousAt (fun w : ℂ => ‖w‖⁻¹ • w) z :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hne)).smul continuousAt_id
  have hw : {w : ℂ | w≠0}∈𝓝 z :=
    (isOpen_ne_fun continuous_id continuous_const).mem_nhds hne
  apply Filter.mem_of_superset (inter_mem hw
    (hv.preimage_mem_nhds ((hc.image ray_continuous).isClosed.isOpen_compl.mem_nhds hh)))
  rintro w ⟨h₁,h₂⟩
  exact mt (cone_direction h₁).mp h₂

theorem arc_full_iff (a b : ℝ) : arcCone a b=univ ↔ 2*π≤b-a := by
  rw [←arc_closed_iff]
  constructor
  · intro h t
    exact cone_ray.mp (show ray t∈arcCone a b by rw [h];trivial)
  intro h
  exact eq_univ_of_forall (fun z => by
    rw [←ray_arg z]
    exact cone_scale (cone_ray.mpr (h _)) (norm_nonneg _))

end
end StructureCompetition.Angular
