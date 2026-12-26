import FourActualOpen
import Component
import TransportComponents
open Set Filter Topology MF01.General MF01.Transport
open scoped Topology
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 1500000

theorem openLocus_iff_rel (z : RawWeights 4) :
    z∈openLocus (rawMap 4) ↔ RelOpenAt (rawMap 4) z := by
  unfold openLocus RelOpenAt outputClosure
  simp only [mem_ofPred_eq,mem_nhdsWithin_iff_exists_mem_nhds_inter]

def rawOpen := openLocus (rawMap 4)

theorem rawOpen_fullDegree : rawOpen ⊆ fullDegree 4 := by
  intro z hz
  by_contra hn
  exact raw_lower_not_open z hn ((openLocus_iff_rel z).mp hz)

theorem goodProduct_open : IsOpen {x : ProductChart | chartGood x.2.2} := by
  change IsOpen {x : ProductChart | x.2.2.2.2.1≠0 ∧
    (x.2.2.1*x.2.2.2.1≠0 ∨ x.2.2.2.2.2.1*x.2.2.2.2.2.2≠0)}
  exact (isOpen_ne.preimage (by fun_prop : Continuous fun x : ProductChart => x.2.2.2.2.1)).inter
    ((isOpen_ne.preimage (by fun_prop : Continuous fun x : ProductChart => x.2.2.1*x.2.2.2.1)).union
      (isOpen_ne.preimage (by fun_prop : Continuous fun x : ProductChart => x.2.2.2.2.2.1*x.2.2.2.2.2.2)))

theorem rawOpen_in_domain (z : RawDomain) :
    z.val∈rawOpen ↔ chartGood (fullProductHomeo z).2.2 :=
  (openLocus_iff_rel z.val).trans (raw_full_open_iff z)

theorem rawOpen_isOpen : IsOpen rawOpen := by
  have h : rawOpen=Subtype.val '' (fullProductHomeo ⁻¹' {x : ProductChart | chartGood x.2.2}) := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨z,rawOpen_fullDegree hz⟩,(rawOpen_in_domain _).mp hz,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact (rawOpen_in_domain x).mpr hx
  rw [h]
  exact (fullDegree_open 4).isOpenEmbedding_subtypeVal.isOpenMap _ (goodProduct_open.preimage fullProductHomeo.continuous)

theorem raw_O_R_M :
    openLocus (rawMap 4)=robustLocus (rawMap 4) ∧
    openLocus (rawMap 4)=maximalLocus (rawMap 4) := by
  have h : robustLocus (rawMap 4)=openLocus (rawMap 4) := rawOpen_isOpen.interior_eq
  exact ⟨h.symm,subset_antisymm (h ▸ robust_subset_maximal _) (maximal_subset_open _)⟩

abbrev RawGood := {z : RawWeights 4 // z∈rawOpen}
def rawGoodForward (z : RawGood) : GoodProduct :=
  ⟨fullProductHomeo ⟨z.val,rawOpen_fullDegree z.property⟩,(rawOpen_in_domain _).mp z.property⟩
def rawGoodBackward (x : GoodProduct) : RawGood :=
  ⟨(fullProductHomeo.symm x.val).val,(rawOpen_in_domain _).mpr (by rw [Homeomorph.apply_symm_apply]; exact x.property)⟩

def rawGoodHomeo : RawGood ≃ₜ GoodProduct where
  toFun := rawGoodForward
  invFun := rawGoodBackward
  left_inv z := by apply Subtype.ext; simp [rawGoodForward,rawGoodBackward]
  right_inv x := by
    apply Subtype.ext
    change fullProductHomeo (fullProductHomeo.symm x.val)=x.val
    exact fullProductHomeo.apply_symm_apply _
  continuous_toFun := by
    unfold rawGoodForward
    apply Continuous.subtype_mk
    exact fullProductHomeo.continuous.comp (continuous_subtypeVal.subtype_mk _)
  continuous_invFun := by
    unfold rawGoodBackward
    apply Continuous.subtype_mk
    exact continuous_subtypeVal.comp (fullProductHomeo.symm.continuous.comp continuous_subtypeVal)

def rawCoreHomeo : RawGood ≃ₜ ChartCore := rawGoodHomeo.trans goodProductCoreHomeo

#print axioms raw_O_R_M
#print axioms rawCoreHomeo
end
end MF01.FourBoundary
