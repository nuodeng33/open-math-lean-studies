module

public import LogRank.BracketCover

/-! A common list for every real direction in the subspace.
All candidate lower sets come from a pool specified before sampling. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


variable [Fintype Y]

def breadth (m k : ℕ) := (m+1)^k * (2*m+1)^k

theorem total (hs : separates S W) (hw : finrank ℝ W ≤ k) :
    ∃ D ⊆ pool W k, D.card ≤ breadth S.card k ∧
      ∀ v ∈ W, ∃ a ∈ D, Bounds S v a := by
  choose B hb hc he using cover hs le_rfl hw
  refine ⟨(traces W S).biUnion B,?_,?_,?_⟩
  · intro q hq
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
    exact hb _ hi
  · exact (card_biUnion_le_card_mul _ _ _ fun i _ => hc i).trans
      (Nat.mul_le_mul_right _ (trace_bound hw _))
  intro v hv
  let P := S ∩ region v
  have ha : agrees S P v := by
    intro i hi
    exact ⟨fun h => (in_region.mp (mem_inter.mp h).2).le,
      fun h => le_of_not_gt (fun hh => h (mem_inter.mpr ⟨hi,in_region.mpr hh⟩))⟩
  obtain ⟨q,hq,hb'⟩ := he P v hv ha
  exact ⟨q,mem_biUnion.mpr ⟨_,trace_mem hv S,hq⟩,hb'⟩

def bits (r k : ℕ) := (r+1)*(k+k*2*k)+1

theorem pool_limit (hn : Fintype.card Y ≤ 2^r) (hw : finrank ℝ W ≤ k) :
    Fintype.card (↥(traces W univ) × ↥(pool W k)) < 2^bits r k := by
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe]
  have h := trace_bound hw univ
  rw [card_univ] at h
  apply (Nat.mul_le_mul h (pool_count hw k)).trans_lt
  rw [← pow_add,bits]
  apply lt_of_le_of_lt
    (Nat.pow_le_pow_left (by rw [pow_succ];have := Nat.two_pow_pos r; omega :
      Fintype.card Y+1 ≤ 2^(r+1)) _)
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end LogRank.Bracket
