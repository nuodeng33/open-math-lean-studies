import KSFinalYWeight

namespace KSFinal
noncomputable section
namespace Layer
open Criterion
open Forms

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
    (F : FamilyData K d)

open KSClifford.System



theorem includes_original (p : Packet) (W : Set Packet) (hp : p∈W) :
    Quartic.read p ∈ depth F W := by
  let A := free Actual.χ Actual.skew (joint F)
  exact Submodule.subset_span (Or.inr ⟨p,hp,1,A.one_mem,1,A.one_mem,by rw [mul_one,one_mul]⟩)

theorem raw_turns [Nonempty I] :
    Quartic.read observedQ ∈ depth F {zL ℚ} := by
  have hm := includes_original F (zL ℚ) {zL ℚ} (Set.mem_singleton _)
  change Quartic.readMap (zL ℚ)∈_ at hm
  have hz := congrArg Quartic.readMap raw_entry
  rw [map_add,map_smul,map_smul] at hz
  rw [hz] at hm
  have hh := known F {zL ℚ} (F.square_in (D:=actual.χ) (fun i => chi_type (F.orthogonal i)))
  have ht := (depth F {zL ℚ}).sub_mem hm ((depth F {zL ℚ}).smul_mem (-1536:ℚ) hh)
  change (-5632:ℚ) • Quartic.readMap observedQ + (-1536:ℚ) •
    Quartic.readMap (halfWedge actual.χ) - (-1536:ℚ) •
    Quartic.readMap (halfWedge actual.χ) ∈ _ at ht
  rw [add_sub_cancel_right] at ht
  have he := (depth F {zL ℚ}).smul_mem (-5632:ℚ)⁻¹ ht
  rw [inv_smul_smul₀ (by norm_num : (-5632:ℚ)≠0)] at he
  exact he

/-- Actual integral Fourier class and actual eight-axis projection,
    for every nonempty period family. -/
theorem source_observation [Nonempty I] (hd : d≠0) :
    passes F (zL ℚ) ∧ passes F observedQ ∧
    (wanted d∈F.maps ↔ observedQ∈F.products) ∧
    (wanted d∈depth F {zL ℚ} ↔ observedQ∈(F.products ⊔ orbit (joint F) {zL ℚ})) ∧
    wanted d∈depth F {zL ℚ} := by
  refine ⟨raw_passes F,omega_passes F,(every_family F hd).1,
    projector F hd _ ?_,target_from_read F hd _ (raw_turns F)⟩
  rintro p hp
  rw [Set.mem_singleton_iff] at hp
  exact hp.symm ▸ raw_passes F

end Layer
end
end KSFinal
