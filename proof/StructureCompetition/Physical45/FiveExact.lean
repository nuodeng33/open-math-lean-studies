module
public import StructureCompetition.Physical45.FivePairFactors
public import StructureCompetition.Physical45.FiveRealRoots
public import StructureCompetition.Physical45.FiveOutput0
public import StructureCompetition.Physical45.FiveOutput1
public import StructureCompetition.Physical45.FiveOutput2
public import StructureCompetition.Physical45.FiveOutput3
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45
noncomputable section

theorem actual_five_outputs {k : ℝ} (hk : k^3=alpha5) :
 Rows (shared5 k) (sextic k) (quintic k) fiveTarget := by
 intro i j hj hlo hhi hne
 have hi : i≤10 := by omega
 interval_cases i <;> interval_cases j <;> try omega
 · exact fiveOutput3 hk
 · exact fiveOutput5 hk
 · exact fiveOutput6 hk
 · exact fiveOutput7 hk
 · exact fiveOutput8 hk
 · exact fiveOutput9 hk
 · exact fiveOutput10 hk
 · exact fiveOutput11 hk
 · exact fiveOutput12 hk
 · exact fiveOutput13 hk
 · exact fiveOutput14 hk
 · exact fiveOutput15 hk
 · exact fiveOutput16 hk
 · exact fiveOutput17 hk
 · exact fiveOutput18 hk
 · exact fiveOutput19 hk
 · exact fiveOutput20 hk
 · exact fiveOutput21 hk
 · exact fiveOutput22 hk
 · exact fiveOutput23 hk
 · exact fiveOutput24 hk
 · exact fiveOutput25 hk
 · exact fiveOutput26 hk
 · exact fiveOutput27 hk
 · exact fiveOutput28 hk
 · exact fiveOutput29 hk
 · exact fiveOutput30 hk
 · exact fiveOutput31 hk
 · exact fiveOutput32 hk
 · exact fiveOutput33 hk
 · exact fiveOutput34 hk
 · exact fiveOutput35 hk
 · exact fiveOutput36 hk
 · exact fiveOutput37 hk
 · exact fiveOutput38 hk
 · exact fiveOutput39 hk
 · exact fiveOutput40 hk
 · exact fiveOutput41 hk
 · exact fiveOutput42 hk

theorem pair_incidence {k p q : ℝ} (hk : k^3=alpha5) (hpq : p<q)
 (hp : marks5 p=0) (hq : marks5 q=0) : Incidence (pairChart k p q) fiveTarget := by
 let z := pairChart k p q
 have h (i : ℕ) (h : i<48) := pair_factors hk hpq hp hq i h
 refine ⟨pair_positive hpq,⟨?_,?_,?_,?_⟩,?_⟩
 · exact (h 4 (by decide)).2
 · exact (h 3 (by decide)).2
 · exact (h 2 (by decide)).2
 · exact (h 1 (by decide)).2
 intro i j hj hlo hhi hne
 let n := i+12*j
 have hn : n<48 := by dsimp [n];omega
 have he : convolution (hi z) (lo z) n=convolution (sextic k) (quintic k) n := by
  apply Finset.sum_congr rfl
  intro t ht
  have h1 : t<48 := by have hh := Finset.mem_range.mp ht;omega
  have h2 : n-t<48 := by omega
  unfold trim
  rw [(h t h1).1,(h (n-t) h2).2]
 have tar := actual_five_outputs hk i j hj hlo hhi hne
 unfold target at tar ⊢
 change convolution (hi z) (lo z) n+_ = _
 rw [he]
 exact tar

theorem real_pivot_exists : ∃ k : ℝ, k^3=alpha5 := by
 obtain ⟨k,_,hk⟩ := intermediate_value_Ioo (f := fun k : ℝ => k^3) (show (0:ℝ) ≤ 1 by norm_num)
   (by fun_prop) (show alpha5 ∈ Set.Ioo ((0:ℝ)^3) (1^3) by constructor <;> norm_num [alpha5])
 exact ⟨k,hk⟩

theorem rootPair_surjective : Function.Surjective rootPair := by
 classical
 intro t
 obtain ⟨ht,hs⟩ := Finset.mem_powersetCard.mp t.2
 obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hs
 have ma : marks5 a=0 := (candidate_spec a).mp (ht (by simp [he]))
 have mb : marks5 b=0 := (candidate_spec b).mp (ht (by simp [he]))
 obtain ⟨k,hk⟩ := real_pivot_exists
 rcases lt_or_gt_of_ne hab with h|h
 · refine ⟨⟨pairChart k a b,pair_incidence hk h ma mb⟩,Subtype.ext ?_⟩
   change ({minus (pairChart k a b),plus (pairChart k a b)} : Finset ℝ)=t.1
   rw [(pair_positions h).1,(pair_positions h).2,he]
 · refine ⟨⟨pairChart k b a,pair_incidence hk h mb ma⟩,Subtype.ext ?_⟩
   change ({minus (pairChart k b a),plus (pairChart k b a)} : Finset ℝ)=t.1
   rw [(pair_positions h).1,(pair_positions h).2,he,Finset.pair_comm]

/-- Exact exhaustive cardinality of the original physical chart at the five-mark target. -/
theorem physical_five_exact : Finite ChartFiber ∧ Nat.card ChartFiber=10 := by
 classical
 refine ⟨physical_five_upper.1,?_⟩
 rw [Nat.card_congr (Equiv.ofBijective rootPair ⟨rootPair_injective,rootPair_surjective⟩),
   Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard,candidate_card]
 decide
#print axioms physical_five_exact
end
end StructureCompetition.Physical45.Radial
