import ProbeOpen
import StructureCompetition.StableCore.CoreEquivalence

noncomputable section
namespace ThreeTests
open Matrix Set
open scoped Matrix.Norms.Elementwise
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open StructureCompetition

theorem fullCore : stableCore (output (ι:=ι)) = univ := by
  apply eq_univ_of_univ_subset
  apply subset_stableCore_of_isOpenMap
  exact (outputOpen.comp isOpen_univ.isOpenMap_subtypeVal).codRestrict
    fun x => subset_closure (Set.mem_range_self x.val)

theorem onePart {a b : ι} (hab : a ≠ b) :
    ∃ c, stableComponentSet (output (ι:=ι)) c = univ := by
  have : ConnectedSpace (Space ι) := spaceConnected hab
  obtain ⟨c,hc,_⟩ := connected_subset_stableCore_subset_component
    (output (ι:=ι)) isConnected_univ fullCore.symm.subset
  exact ⟨c,eq_univ_of_univ_subset hc⟩

theorem zeroError {a b c : ι} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (w : ι → ℕ) (hw : Function.Injective w)
    {K : Set (Sq ι)} (hK : IsCompact K) (hne : K.Nonempty) (h0 : 0 ∉ K)
    {j : ℕ} (hj : 1 ≤ j) :
    W_M output K j = 0 ∧ W_inf_M output K = 0 := by
  classical
  obtain ⟨C,hC⟩ := onePart hab
  have : Nonempty (ConnectedComponents (stableCore (output (ι:=ι)))) := ⟨C⟩
  let S := fun c => output (ι:=ι) '' stableComponentSet output c
  have hlow := W_inf_nonneg S hK hne
  have hm := W_inf_le_W S hK hne
    (fun c => (stableComponentSet_nonempty output c).image _) hj
  have hu : W S K j ≤ 0 := by
    apply (W_le_menuErr S hK hne {C} (Finset.singleton_nonempty _) (by simpa using hj)).trans
    apply csSup_le (hne.image _)
    rintro _ ⟨x,hx,rfl⟩
    simp only [menuPointErr,Finset.inf'_singleton,strategyErr]
    apply le_of_eq
    apply Metric.infDist_zero_of_mem
    apply subset_closure
    change x ∈ output '' stableComponentSet output C
    rw [hC,Set.image_univ]
    exact rangeCover hab hca hcb w hw (by
      intro h
      exact h0 (h ▸ hx))
  exact ⟨le_antisymm hu (hlow.trans hm),le_antisymm (hm.trans hu) hlow⟩

end ThreeTests
