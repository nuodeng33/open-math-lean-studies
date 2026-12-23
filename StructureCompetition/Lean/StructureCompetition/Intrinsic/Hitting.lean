module

public import StructureCompetition.Intrinsic.Passive

/-! Finite target patterns and the distinct inclusion-maximal closed outputs suffice. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace FiniteMenus
open Classical
variable {X : Type} [PseudoMetricSpace X] {ι : Type}

def membership (S : ι → Set X) (t : ℝ) (x : X) : Set ι :=
  {i | strategyErr S i x ≤ t}

def patterns (S : ι → Set X) (K : Set X) (t : ℝ) := membership S t '' K

theorem finite_patterns [Finite ι] (S : ι → Set X) (K : Set X) (t : ℝ) :
    (patterns S K t).Finite := Set.toFinite _

theorem hitting [Finite ι] [Nonempty ι] (S : ι → Set X) {K : Set X}
    (hk : IsCompact K) (hn : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    W S K j ≤ t ↔ ∃ T : Finset ι, T.card ≤ j ∧
      ∀ B ∈ patterns S K t, ∃ i ∈ T, i ∈ B := by
  rw [W_le_iff_closed_nbhd_cover S hk hn hj]
  constructor
  · rintro ⟨T,_,le,sub⟩
    refine ⟨T,le,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (sub hx)
    exact ⟨i,hi,he⟩
  rintro ⟨T,le,hit⟩
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi,_⟩ := hit _ ⟨x,hx,rfl⟩
  refine ⟨T,⟨i,hi⟩,le,fun y hy => ?_⟩
  obtain ⟨k,hk,he⟩ := hit _ ⟨y,hy,rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨k,hk,he⟩

def maximal (S : ι → Set X) : Set (Set X) :=
  {U | ∃ i, U = closedAttainable S i ∧
    ∀ j, U ⊆ closedAttainable S j → closedAttainable S j = U}

theorem maximal_choices [Finite ι] [Nonempty ι] (S : ι → Set X)
    (hne : ∀ i, (S i).Nonempty) (K : Set X) (hk : IsCompact K) (hn : K.Nonempty) :
    (maximal S).Finite ∧ (maximal S).Nonempty ∧
      (∀ j ≥ 1, W S K j = W (fun u : maximal S => u.val) K j) ∧
      W_inf S K = W_inf (fun u : maximal S => u.val) K := by
  have inc (i : ι) : ∃ u ∈ maximal S, closedAttainable S i ⊆ u := by
    obtain ⟨p,sub,top⟩ := exists_maximal_closedAttainable S i
    exact ⟨_,⟨p,rfl,top⟩,sub⟩
  have fin : (maximal S).Finite :=
    (finite_range (closedAttainable S)).subset fun _ h => by
      obtain ⟨i,rfl,_⟩ := h
      exact mem_range_self _
  obtain ⟨u,hu,_⟩ := inc (Classical.arbitrary ι)
  have : Nonempty (maximal S) := ⟨⟨u,hu⟩⟩
  refine ⟨fin,⟨u,hu⟩,W_eq_of_mutual_domination S _ hk hn hne ?_ ?_ ?_⟩
  · rintro ⟨_,i,rfl,_⟩
    exact (hne i).mono subset_closure
  · intro i
    obtain ⟨v,hv,sub⟩ := inc i
    exact ⟨⟨v,hv⟩,sub.trans subset_closure⟩
  rintro ⟨_,i,rfl,_⟩
  exact ⟨i,closure_minimal Subset.rfl isClosed_closure⟩

end FiniteMenus

end
end StructureCompetition.Intrinsic
