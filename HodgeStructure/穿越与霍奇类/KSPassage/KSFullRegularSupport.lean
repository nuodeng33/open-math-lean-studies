import KSFullRegularMove

namespace KSRegular
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V nice reg)
open KSGerm (goodAt)
variable {M N R : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
    {I J : Type} {p : V}

variable {u : V → I →₀ M}

def bounded (p : V) (u : V → I →₀ M) :=
  ∃ t : Finset I, ∀ᶠ z in 𝓝 p, ∀ i ∉ t, u z i=0

theorem FiniteAt.bounded (h : FiniteAt p u) : KSRegular.bounded p u := by
  classical
  induction h with
  | constant a =>
    exact ⟨a.support,Eventually.of_forall fun _ _ e => Finsupp.notMem_support_iff.mp e⟩
  | add _ _ a b =>
    obtain ⟨s,e⟩ := a
    obtain ⟨t,g⟩ := b
    refine ⟨s∪t,?_⟩
    filter_upwards [e,g] with z x y
    intro i m
    rw [Pi.add_apply,add_apply,x i (fun r => m (Finset.mem_union_left _ r)),
      y i (fun r => m (Finset.mem_union_right _ r)),zero_add]
  | scale _ _ a =>
    obtain ⟨s,e⟩ := a
    refine ⟨s,?_⟩
    filter_upwards [e] with z m
    intro i b
    rw [smul_apply,m i b,smul_zero]
  | equal _ e a =>
    obtain ⟨s,g⟩ := a
    refine ⟨s,?_⟩
    filter_upwards [e,g] with z q w
    rwa [←q]

theorem components :
    FiniteAt p u ↔ bounded p u ∧ ∀ i, FiniteAt p (fun z => u z i) := by
  constructor
  · exact fun h => ⟨h.bounded,fun i => h.linear (FunLike.evalLinearMap ℂ (I →₀ M) i)⟩
  rintro ⟨⟨s,h⟩,v⟩
  have e := sum s (fun i z => Finsupp.single i (u z i))
    (fun i _ => (v i).linear (Finsupp.lsingle i))
  apply e.equal
  filter_upwards [h] with z a
  have b : (u z).support ⊆ s := by
    intro i h
    exact Classical.byContradiction fun w => Finsupp.mem_support_iff.mp h (a i w)
  have r : (∑ i ∈ (u z).support,Finsupp.single i (u z i))=u z := Finsupp.sum_single _
  exact (Finset.sum_subset b (fun i _ t => by
    rw [Finsupp.notMem_support_iff.mp t,Finsupp.single_zero])).symm.trans r

end
end KSRegular