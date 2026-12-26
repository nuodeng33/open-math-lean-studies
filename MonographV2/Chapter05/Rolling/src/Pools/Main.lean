module

public import Pools.Scheme

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

open CutRanks Variations Specialization AlgebraicBoundary Packing.Scale

def initialBound (m h : ℕ) := 32*(h:ℝ)/m

def atomBound (m h t : ℕ) := 1/((m:ℝ)^2*saving h t)

variable {m r h t slots d H a : ℕ} {w : ℝ}

/-- An explicit finite contradiction for every circuit admitting
an efficient scale and a valid sampling scheme at this scale. -/
theorem blocked (e : Efficient m r h t)
    (count : 4*slots ≤ 3*first m h) (deep : budget h * t ≤ 2^d)
    (fits : 2*a ≤ first m h) (large : (totalCost m-r)*(1+3*(H+1)) < a^2)
    (s : Scheme slots (allowance m h t) d H r a (initialBound m h) w (atomBound m h t)) :
    ¬NoIdentity m r := by
  intro no
  obtain ⟨ne,n,fees,initial,states,x,le,later,paid,game,law⟩ := Scale.necessary e no
  let U := available m h t fees
  have many : slots ≤ U.card := by
    have sz := enough e le later paid
    unfold U
    omega
  have gates : ∀ j ∈ U, Scale.start m h ≤ j ∧ j < cut m h ∧ fees j ≤ allowance m h t := by
    intro j hj
    obtain ⟨hi,hj',low⟩ := mem_filter.mp hj
    exact ⟨hj',mem_range.mp hi,low.le⟩
  obtain ⟨g,path⟩ := timeline (by have := e.before;omega) gates
  have stop : cut m h ≤ n := by unfold cut;omega
  have pos : 0 < m := by have := e.total;omega
  have save : 0 < saving h t := by unfold saving;positivity
  have cap : ∀ j, atom x j ≤ initialBound m h := fun j =>
    (le_div_iff₀ (by positivity : 0 < (m:ℝ))).mpr (law.small _)
  have tail : ∀ j, atom (samples x (2^d)) j ≤ atomBound m h t := fun j =>
    (le_div_iff₀ (by positivity : 0 < (m:ℝ)^2*saving h t)).mpr (law.diffuse _ deep _)
  obtain ⟨D,M,hit,sub,high,big,clean⟩ := s.success path many game stop
    (fun i => (mem_filter.mp (law.supported i)).1) cap tail
  exact clean (unavoidable e le later paid game hit sub high big fits large)

end
end MultiplicationBudget.Pools
