import FourOpenLoci
open Set Filter Topology MF01.General
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 1500000

def rawChamber (b : Signs) : Set (RawWeights 4) :=
  {z | ∃ hz : z∈rawOpen, (rawCoreHomeo ⟨z,hz⟩).val∈chamber b}

theorem rawChamber_mem {b : Signs} {z : RawWeights 4} (hz : z∈rawOpen) :
    z∈rawChamber b ↔ (rawCoreHomeo ⟨z,hz⟩).val∈chamber b := by
  constructor
  · rintro ⟨h,hb⟩; exact hb
  · exact fun hb=>⟨hz,hb⟩

theorem rawChamber_subset (b : Signs) : rawChamber b⊆rawOpen := fun _ h=>h.1

theorem raw_pathComponent (b : Signs) {z : RawWeights 4} (hz : z∈rawChamber b) :
    pathComponentIn rawOpen z = rawChamber b := by
  let hzo := hz.1
  have hzc := (rawChamber_mem hzo).mp hz
  ext w
  constructor
  · intro hw
    have hwo : w∈rawOpen := pathComponentIn_subset hw
    refine ⟨hwo,?_⟩
    have hj := (joinedIn_iff_joined hzo hwo).mp hw
    have hj' := hj.map rawCoreHomeo.continuous
    have hpath : (rawCoreHomeo ⟨w,hwo⟩).val∈pathComponentIn coreOpen (rawCoreHomeo ⟨z,hzo⟩).val :=
      (joinedIn_iff_joined (rawCoreHomeo ⟨z,hzo⟩).property (rawCoreHomeo ⟨w,hwo⟩).property).mpr hj'
    rw [sign_fiber_pathComponent b hzc] at hpath
    exact hpath
  · rintro ⟨hwo,hwc⟩
    have hpath := sign_fiber_pathComponent b hzc
    have hj : JoinedIn coreOpen (rawCoreHomeo ⟨z,hzo⟩).val (rawCoreHomeo ⟨w,hwo⟩).val := by
      rw [←hpath] at hwc; exact hwc
    have h' := (joinedIn_iff_joined (rawCoreHomeo ⟨z,hzo⟩).property (rawCoreHomeo ⟨w,hwo⟩).property).mp hj
    have h'' := h'.map rawCoreHomeo.symm.continuous
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at h''
    exact (joinedIn_iff_joined hzo hwo).mpr h''

theorem rawChamber_inj : Function.Injective rawChamber := by
  intro b c h
  apply chambers_injective
  ext x
  constructor
  · intro hx
    let xx : ChartCore := ⟨x,chamber_subset_core b hx⟩
    let z := rawCoreHomeo.symm xx
    have hz : z.val∈rawChamber b := ⟨z.property,by rw [show rawCoreHomeo ⟨z.val,z.property⟩=xx from rawCoreHomeo.apply_symm_apply xx];exact hx⟩
    rw [h] at hz
    have hh := (rawChamber_mem z.property).mp hz
    rw [show rawCoreHomeo ⟨z.val,z.property⟩=xx from rawCoreHomeo.apply_symm_apply xx] at hh
    exact hh
  · intro hx
    let xx : ChartCore := ⟨x,chamber_subset_core c hx⟩
    let z := rawCoreHomeo.symm xx
    have hz : z.val∈rawChamber c := ⟨z.property,by rw [show rawCoreHomeo ⟨z.val,z.property⟩=xx from rawCoreHomeo.apply_symm_apply xx];exact hx⟩
    rw [←h] at hz
    have hh := (rawChamber_mem z.property).mp hz
    rw [show rawCoreHomeo ⟨z.val,z.property⟩=xx from rawCoreHomeo.apply_symm_apply xx] at hh
    exact hh

theorem rawChamber_nonempty (b : Signs) : (rawChamber b).Nonempty := by
  let x : ChSpace := (anchorSign b,0,((1,1),(1,1)))
  have hx : x∈chamber b := ⟨anchor_sign_mem b,mem_univ _,by norm_num [corePairs,x]⟩
  let xx : ChartCore := ⟨x,chamber_subset_core b hx⟩
  let z := rawCoreHomeo.symm xx
  exact ⟨z.val,z.property,by rw [show rawCoreHomeo ⟨z.val,z.property⟩=xx from rawCoreHomeo.apply_symm_apply xx];exact hx⟩

def rawComponentSet : Set (Set (RawWeights 4)) := {S | ∃ x ∈ rawOpen, S=pathComponentIn rawOpen x}
theorem raw_components_range : rawComponentSet = range rawChamber := by
  ext S
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := mem_chamber_of_core (rawCoreHomeo ⟨x,hx⟩).property
    exact ⟨_,(raw_pathComponent _ (show x∈rawChamber _ from ⟨hx,h⟩)).symm⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨x,hx⟩ := rawChamber_nonempty b
    exact ⟨x,hx.1,(raw_pathComponent b hx).symm⟩

theorem raw_component_count : Nat.card rawComponentSet = 1024 := by
  rw [raw_components_range,Nat.card_congr (Equiv.ofInjective rawChamber rawChamber_inj).symm,Nat.card_fun]
  norm_num

#print axioms raw_pathComponent
#print axioms raw_component_count
end
end MF01.FourBoundary
