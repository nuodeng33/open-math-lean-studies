module

public import StructureCompetition.Triangulation.GlaeserDistance
public import StructureCompetition.Intrinsic.SharpProjection

/-! Exact cardinality of a smallest covering menu, with witnesses that its closed members are distinct. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

variable {X ι : Type} [PseudoMetricSpace X] {K : Set X} {S : ι → Set X} {r : ℕ}

def Covers (S : ι → Set X) (K : Set X) (T : Finset ι) :=
  ∀ x ∈ K, ∃ i ∈ T, x ∈ closure (S i)

def LeastCover (S : ι → Set X) (K : Set X) (r : ℕ) :=
  ∃ T : Finset ι, T.card = r ∧ Covers S K T ∧
    (∀ U : Finset ι, Covers S K U → r ≤ U.card) ∧
    InjOn (fun i => closure (S i)) (T : Set ι) ∧
    ∀ i ∈ T, ∃ x ∈ K, x ∈ closure (S i) ∧ ∀ j ∈ T, j ≠ i → x ∉ closure (S j)

lemma least_cover [Finite ι] [Nonempty ι] (hk : IsCompact K) (hn : K.Nonempty)
    (ne : ∀ i, (S i).Nonempty) (hr : 1 ≤ r) (eq : W S K r = 0)
    (low : ∀ j, 1 ≤ j → j < r → 0 < W S K j) : LeastCover S K r := by
  have small (U : Finset ι) (hu : Covers S K U) : r ≤ U.card := by
    obtain ⟨x,hx⟩ := hn.mono (Subset.refl K)
    obtain ⟨i,hi,_⟩ := hu x hx
    have un : U.Nonempty := ⟨i,hi⟩
    have hc : 1 ≤ U.card := Finset.card_pos.mpr un
    by_contra! lt
    apply (low _ hc lt).not_ge
    refine (W_le_iff_closed_nbhd_cover S hk hn hc 0).mpr ⟨U,un,le_rfl,?_⟩
    intro y hy
    obtain ⟨j,hj,hm⟩ := hu y hy
    exact mem_iUnion₂.mpr ⟨j,hj,(Metric.infDist_zero_of_mem hm).le⟩
  obtain ⟨T,_,le,sub⟩ := (W_le_iff_closed_nbhd_cover S hk hn hr 0).mp eq.le
  have all : Covers S K T := by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (sub hx)
    have h0 := le_antisymm (show strategyErr S i x ≤ 0 from h) (strategyErr_nonneg S i x)
    exact ⟨i,hi,(isClosed_closure.mem_iff_infDist_zero (ne i).closure).mpr h0⟩
  have key (i : ι) (hi : i ∈ T) :
      ∃ x ∈ K, x ∈ closure (S i) ∧ ∀ j ∈ T, j ≠ i → x ∉ closure (S j) := by
    by_contra! miss
    have alt : Covers S K (T.erase i) := by
      intro x hx
      obtain ⟨j,hj,h⟩ := all x hx
      by_cases e : j = i
      · subst j
        obtain ⟨k,hk,ne',found⟩ := miss x hx h
        exact ⟨k,Finset.mem_erase.mpr ⟨ne',hk⟩,found⟩
      exact ⟨j,Finset.mem_erase.mpr ⟨e,hj⟩,h⟩
    exact (Finset.card_erase_lt_of_mem hi).not_ge (le.trans (small _ alt))
  refine ⟨T,le.antisymm (small _ all),all,small,?_,key⟩
  intro i hi j hj eqv
  obtain ⟨x,_,hx,only⟩ := key i hi
  change closure (S i) = closure (S j) at eqv
  exact (by_contra fun e => only j hj (Ne.symm e) (eqv ▸ hx))

end
end StructureCompetition.Triangulation
