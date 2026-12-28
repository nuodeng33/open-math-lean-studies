module

public import StructureCompetition.Angular.SixSigns

/-! A continuous argument starting at zero and staying in the upper half-plane reaches the negative real axis at angle π. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {φ : ℝ → ℝ} {a b t : ℝ}

theorem half_arc (hc : Continuous φ) (h₀ : φ a=0)
    (hs : ∀ s∈Ioo a b, 0<sin (φ s)) (ht : t∈Ioo a b) :
    φ t∈Ioo 0 π := by
  have hp := hs _ ht
  have hn : φ t≠0 := fun h => hp.ne (by rw [h,sin_zero])
  constructor
  · by_contra! hv
    have hi : max (φ t) (-π)<0 := max_lt (lt_of_le_of_ne hv hn) (neg_neg_of_pos pi_pos)
    obtain ⟨u,hu,hu'⟩ := exists_between hi
    obtain ⟨s,⟨hl,hr⟩,he⟩ := intermediate_value_Ioo' ht.1.le hc.continuousOn
      (show u∈Ioo (φ t) (φ a) from ⟨(le_max_left ..).trans_lt hu,hu'.trans_eq h₀.symm⟩)
    have hh := hs s ⟨hl,hr.trans ht.2⟩
    have hu'' := (le_max_right ..).trans_lt hu
    have he' := sin_pos_of_pos_of_lt_pi (neg_pos.mpr hu') (by linarith only [hu''])
    rw [he] at hh
    rw [sin_neg] at he'
    linarith only [hh,he']
  by_contra! hv
  have he : π<φ t := lt_of_le_of_ne hv (fun eq => hp.ne (by rw [←eq,sin_pi]))
  obtain ⟨s,⟨hl,hr⟩,he⟩ := intermediate_value_Ioo ht.1.le hc.continuousOn
    (show π∈Ioo (φ a) (φ t) from ⟨h₀.trans_lt pi_pos,he⟩)
  have hh := hs s ⟨hl,hr.trans ht.2⟩
  exact hh.ne (by rw [he,sin_pi])

theorem half_closed (hc : Continuous φ) (h₀ : φ a=0) (hl : a<b)
    (hs : ∀ s∈Ioo a b, 0<sin (φ s)) (ht : t∈Icc a b) :
    φ t∈Icc 0 π := by
  have he : t∈closure (Ioo a b) := by rwa [closure_Ioo hl.ne]
  have hh : MapsTo φ (Ioo a b) (Icc 0 π) :=
    fun _ h => Ioo_subset_Icc_self (half_arc hc h₀ hs h)
  have h := hh.closure hc he
  rwa [isClosed_Icc.closure_eq] at h

theorem half_endpoint (hc : Continuous φ) (h₀ : φ a=0) (hl : a<b)
    (hs : ∀ s∈Ioo a b, 0<sin (φ s)) (hi : sin (φ b)=0) (hr : cos (φ b)<0) :
    φ b=π := by
  obtain ⟨hx,hy⟩ := half_closed hc h₀ hl hs (right_mem_Icc.mpr hl.le)
  have hp : 0<φ b := lt_of_le_of_ne hx (by intro he;rw [←he,cos_zero] at hr;linarith)
  exact le_antisymm hy (le_of_not_gt (fun hh => (sin_pos_of_pos_of_lt_pi hp hh).ne' hi))

end
end StructureCompetition.Angular
