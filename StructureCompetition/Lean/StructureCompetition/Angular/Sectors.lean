module

public import StructureCompetition.Angular.Neighbors

/-! Rays over an open interval form an open connected sector. Disjoint angular pieces in one turn give disjoint sectors. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

def raySet (T : Set ℝ) := {z : ℂ | ∃ t∈T, ∃ r : ℝ, 0<r ∧ z=r • ray t}
def sector (a b : ℝ) := raySet (Ioo a b)

variable {T : Set ℝ} {a b t r : ℝ} {z : ℂ}

theorem mem_rays (ht : t∈T) (hr : 0<r) : r • ray t∈raySet T := ⟨t,ht,r,hr,rfl⟩

theorem rays_nonzero (hz : z∈raySet T) : z≠0 := by
  obtain ⟨t,_,r,hr,rfl⟩ := hz
  exact ray_scale_ne hr t

theorem rays_open (ho : IsOpen T) : IsOpen (raySet T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t,ht,r,hr,rfl⟩
  have hv := (angle_at hr t).preimage_mem_nhds
    (ho.mem_nhds (show angleAt t (r • ray t)∈T by rw [angle_eq hr];exact ht))
  have he : {z : ℂ | z≠0}∈𝓝 (r • ray t) :=
    (isOpen_ne_fun continuous_id continuous_const).mem_nhds (ray_scale_ne hr t)
  apply Filter.mem_of_superset (inter_mem hv he)
  rintro p ⟨hp,hn⟩
  exact ⟨_,hp,_,norm_pos_iff.mpr hn,angle_directed _ _⟩

theorem rays_image (T : Set ℝ) :
    raySet T=(fun u : ℝ × ℝ => u.1 • ray u.2) '' (Ioi 0 ×ˢ T) := by
  ext z
  constructor
  · rintro ⟨t,ht,r,hr,rfl⟩
    exact ⟨(r,t),⟨hr,ht⟩,rfl⟩
  rintro ⟨⟨r,t⟩,⟨hr,ht⟩,rfl⟩
  exact mem_rays ht hr

theorem sector_connected (hab : a<b) : IsConnected (sector a b) := by
  rw [sector,rays_image]
  exact (isConnected_Ioi.prod (isConnected_Ioo hab)).image _
    (continuous_fst.smul (ray_continuous.comp continuous_snd)).continuousOn

theorem rays_meet {s t r q : ℝ} (ha : a<s) (hb : s<a+2*π) (hc : a<t) (hd : t<a+2*π)
    (hr : 0<r) (hq : 0<q) (he : r • ray s=q • ray t) : s=t := by
  have ht := positive_directed hq t
  rw [←he] at ht
  apply ray_period_inj ((positive_directed hr s).eq ht (ray_scale_ne hr s))
  exact abs_lt.mpr ⟨by linarith only [ha,hd],by linarith only [hb,hc]⟩

theorem rays_mono {U : Set ℝ} (h : T ⊆ U) : raySet T ⊆ raySet U := by
  rintro _ ⟨t,ht,r,hr,rfl⟩
  exact mem_rays (h ht) hr

end
end StructureCompetition.Angular
