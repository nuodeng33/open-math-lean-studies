import FourRawConnected
open Set Filter Topology MF01.General SignBudget
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 1500000

theorem Bsign_eq (b : Bool) : Bsign b=rawSignClosed 4 b := by
  unfold Bsign rawSignClosed
  congr 1
  ext v
  unfold signImage rawSignImage signPositive
  constructor
  · rintro ⟨z,rfl,h⟩; exact ⟨⟨z,rfl⟩,h⟩
  · rintro ⟨⟨z,rfl⟩,h⟩; exact ⟨z,rfl,h⟩

theorem actual_closed_union : outputClosure (rawMap 4)=Bsign false ∪ Bsign true := by
  rw [Bsign_eq,Bsign_eq]
  apply rawSign_union_of_cells rawChamber (fun b => b 0)
  · rw [rawChamber_union]; exact rawOpen_dense
  · intro i; rw [←Bsign_eq]; exact chamber_output_closure i

theorem Bsign_distinct : Bsign false≠Bsign true := by
  obtain ⟨z,hz⟩ := fullDegree_witness 4
  have hpos : rawMap 4 z∈Bsign true := subset_closure ⟨z,rfl,by norm_num [show rawMap 4 z 16=1 from hz]⟩
  have hneg : Bsign false⊆{v : Fin 17→ℝ | v 16≤0} :=
    closure_minimal (by rintro v ⟨x,rfl,h⟩; exact le_of_lt h)
      (isClosed_Iic.preimage (continuous_apply 16))
  intro he
  rw [←he] at hpos
  have h := hneg hpos
  change rawMap 4 z 16≤0 at h
  rw [show rawMap 4 z 16=1 from hz] at h
  norm_num at h

theorem chamber_profile_approx (b : Signs) (p : Fin 17→ℝ)
    (hp : p∈outputClosure (rawMap 4)) (η : ℝ) (hη : 0<η) :
    ∃ θ∈rawChamber b, ∀ δ : Gap, |profile δ (rawMap 4 θ)-profile δ p|<η := by
  apply cell_uniform_profile rawChamber (rawMap 4) Bsign (fun b=>b 0) signReflect profile
    actual_closed_union chamber_output_closure _ profile_reflect profile_uniform b p hp η hη
  intro b q hq
  rw [Bsign_eq] at hq ⊢
  exact rawSignClosed_reflect (by decide : 1≤4) b q hq

theorem chamber_uniform_profile (b : Signs) (p : Fin 17→ℝ)
    (hp : p∈outputClosure (rawMap 4)) (η : ℝ) (hη : 0<η) :
    ∃ θ∈rawChamber b, profileDistance (rawMap 4 θ) p<η := by
  obtain ⟨θ,hθ,h⟩ := chamber_profile_approx b p hp (η/2) (by positivity)
  exact ⟨θ,hθ,profileDistance_lt_of_all_lt_half hη h⟩

theorem chamber_infimum (b : Signs) (δ : Gap) :
    sInf ((fun z => profile δ (rawMap 4 z)) '' rawChamber b)=E 4 δ.val := by
  rw [←raw_inf_eq_E (rawMap 4) (rawMap_range 4)]
  exact component_infimum (rawMap 4) profile profile_nonneg (rawChamber_nonempty b)
    (chamber_profile_approx b) δ

theorem original_FOUR_full :
    openLocus (rawMap 4)=robustLocus (rawMap 4) ∧
    openLocus (rawMap 4)=maximalLocus (rawMap 4) ∧
    Nat.card rawComponentSet=1024 ∧ Nat.card connectedSet=1024 ∧
    Bsign false≠Bsign true ∧
    (∀ b : Signs, (rawChamber b).Nonempty ∧ IsPathConnected (rawChamber b) ∧
      IsOpen (rawChamber b) ∧ closure (rawMap 4 '' rawChamber b)=Bsign (b 0) ∧
      (∀ δ : Gap, sInf ((fun z=>profile δ (rawMap 4 z)) '' rawChamber b)=E 4 δ.val) ∧
      (∀ p∈outputClosure (rawMap 4), ∀ η>0, ∃ θ∈rawChamber b, profileDistance (rawMap 4 θ) p<η)) ∧
    (∀ z∈rawOpen, ∃ b : Signs, pathComponentIn rawOpen z=rawChamber b ∧
      connectedComponentIn rawOpen z=rawChamber b) := by
  refine ⟨raw_O_R_M.1,raw_O_R_M.2,raw_component_count,raw_connected_count,Bsign_distinct,?_,?_⟩
  · intro b
    exact ⟨rawChamber_nonempty b,rawChamber_pathConnected b,rawChamber_open b,
      chamber_output_closure b,chamber_infimum b,chamber_uniform_profile b⟩
  · intro z hz
    let b := signsOf (rawCoreHomeo ⟨z,hz⟩).val
    have hb : z∈rawChamber b := ⟨hz,mem_chamber_of_core (rawCoreHomeo ⟨z,hz⟩).property⟩
    exact ⟨b,raw_pathComponent b hb,raw_connectedComponent b hb⟩

#print axioms Bsign_distinct
#print axioms chamber_uniform_profile
#print axioms chamber_infimum
#print axioms original_FOUR_full
end
end MF01.FourBoundary
