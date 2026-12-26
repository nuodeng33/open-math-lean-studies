import FourRawImages
import RawMain
open Set Filter Topology MF01.General
open scoped Topology
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 1500000

theorem chamberSign_isOpen (b : Signs) : IsOpen (chamberSign b) := by
  have h : chamberSign b = ⋂ i : Fin 10, {x : Fin 10→ℝ | if b i then 0<x i else x i<0} := by
    ext x; simp [chamberSign]
  rw [h]
  apply isOpen_iInter_of_finite
  intro i
  cases hb : b i
  · simp only [Bool.false_eq_true,ite_false]
    change IsOpen ((fun x : Fin 10→ℝ => x i) ⁻¹' Iio (0:ℝ))
    exact isOpen_Iio.preimage (continuous_apply i)
  · simp only [ite_true]
    change IsOpen ((fun x : Fin 10→ℝ => x i) ⁻¹' Ioi (0:ℝ))
    exact isOpen_Ioi.preimage (continuous_apply i)

theorem corePairs_isOpen : IsOpen corePairs := by
  unfold corePairs
  exact (isOpen_ne.preimage (by fun_prop : Continuous fun q : (ℝ×ℝ)×(ℝ×ℝ) => q.1.1*q.1.2)).union
    (isOpen_ne.preimage (by fun_prop : Continuous fun q : (ℝ×ℝ)×(ℝ×ℝ) => q.2.1*q.2.2))

theorem chamber_isOpen (b : Signs) : IsOpen (chamber b) :=
  (chamberSign_isOpen b).prod (isOpen_univ.prod corePairs_isOpen)

theorem rawChamber_open (b : Signs) : IsOpen (rawChamber b) := by
  have h : rawChamber b = Subtype.val '' (rawCoreHomeo ⁻¹' (Subtype.val ⁻¹' chamber b)) := by
    ext z
    constructor
    · rintro ⟨hz,h⟩
      exact ⟨⟨z,hz⟩,h,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
  rw [h]
  exact rawOpen_isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (((chamber_isOpen b).preimage continuous_subtypeVal).preimage rawCoreHomeo.continuous)

theorem rawChamber_union : (⋃ b : Signs, rawChamber b)=rawOpen := by
  apply subset_antisymm
  · exact iUnion_subset rawChamber_subset
  · intro z hz
    let x := rawCoreHomeo ⟨z,hz⟩
    exact mem_iUnion.mpr ⟨signsOf x.val,hz,mem_chamber_of_core x.property⟩

theorem rawChamber_disjoint {b c : Signs} (h : b≠c) : Disjoint (rawChamber b) (rawChamber c) := by
  rw [Set.disjoint_left]
  intro z hb hc
  have hb' := hb.2
  have hc' := hc.2
  apply h
  funext i
  have p := hb'.1 i
  have q := hc'.1 i
  cases hh : b i <;> cases hh' : c i <;> simp_all <;> linarith

theorem rawChamber_pathConnected (b : Signs) : IsPathConnected (rawChamber b) := by
  obtain ⟨z,hz⟩ := rawChamber_nonempty b
  rw [←raw_pathComponent b hz]
  exact isPathConnected_pathComponentIn hz.1

theorem raw_connectedComponent (b : Signs) {z : RawWeights 4} (hz : z∈rawChamber b) :
    connectedComponentIn rawOpen z = rawChamber b := by
  apply subset_antisymm _ ((rawChamber_pathConnected b).isConnected.isPreconnected.subset_connectedComponentIn hz (rawChamber_subset b))
  let V := ⋃ c : {c : Signs // c≠b}, rawChamber c.val
  have hv : IsOpen V := isOpen_iUnion fun c => rawChamber_open c.val
  have hd : Disjoint (rawChamber b) V := by
    rw [Set.disjoint_left]
    intro p hp hV
    obtain ⟨c,hc⟩ := mem_iUnion.mp hV
    exact Set.disjoint_left.mp (rawChamber_disjoint (Ne.symm c.property)) hp hc
  have hs : connectedComponentIn rawOpen z ⊆ rawChamber b ∪ V := by
    intro p hp
    have hpo := connectedComponentIn_subset _ _ hp
    rw [←rawChamber_union] at hpo
    obtain ⟨c,hc⟩ := mem_iUnion.mp hpo
    by_cases hcb : c=b
    · exact Or.inl (hcb ▸ hc)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨c,hcb⟩,hc⟩)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union (rawChamber_open b) hv hd hs
    ⟨z,mem_connectedComponentIn hz.1,hz⟩

def connectedSet : Set (Set (RawWeights 4)) := {S | ∃ x∈rawOpen, S=connectedComponentIn rawOpen x}
theorem actual_connected_components : connectedSet=rawComponentSet := by
  ext T
  constructor <;> rintro ⟨z,hz,rfl⟩
  all_goals
    have hh := hz
    rw [←rawChamber_union] at hh
    obtain ⟨b,hb⟩ := mem_iUnion.mp hh
  · exact ⟨z,hz,(raw_connectedComponent b hb).trans (raw_pathComponent b hb).symm⟩
  · exact ⟨z,hz,(raw_pathComponent b hb).trans (raw_connectedComponent b hb).symm⟩

theorem raw_connected_count : Nat.card connectedSet=1024 := by rw [actual_connected_components,raw_component_count]

theorem rawOpen_dense : Dense rawOpen := by
  rw [dense_iff_closure_eq]
  apply eq_univ_of_univ_subset
  rw [← (fullDegree_dense 4).closure_eq]
  apply closure_minimal _ isClosed_closure
  intro z hz
  let q := fullProductHomeo ⟨z,hz⟩
  let path (t : ℝ) : ProductChart := (q.1,q.2.1,q.2.2.1+t,q.2.2.2.1+t,q.2.2.2.2.1+t,q.2.2.2.2.2.1,q.2.2.2.2.2.2)
  have hc : Continuous path := by unfold path; fun_prop
  let g (t : ℝ) := (fullProductHomeo.symm (path t)).val
  have hgc : Continuous g := continuous_subtypeVal.comp (fullProductHomeo.symm.continuous.comp hc)
  have hg0 : g 0=z := by
    unfold g path
    simp [q]
  have ht : Tendsto g (𝓝[>] 0) (𝓝 z) := by rw [←hg0]; exact hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, g t∈rawOpen := by
    filter_upwards [sum_nonzero_eventually q.2.2.1,sum_nonzero_eventually q.2.2.2.1,
      sum_nonzero_eventually q.2.2.2.2.1] with t hs ht he
    apply (rawOpen_in_domain (fullProductHomeo.symm (path t))).mpr
    rw [Homeomorph.apply_symm_apply]
    exact ⟨he,Or.inl (mul_ne_zero hs ht)⟩
  exact mem_closure_of_tendsto ht ev

#print axioms raw_connected_count
#print axioms rawOpen_dense
end
end MF01.FourBoundary
