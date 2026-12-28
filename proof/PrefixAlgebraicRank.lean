module
public import ReverseBounds.Parameters
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Combinatorics.Matroid.Rank.ENat

@[expose] public section
open MultiplicationBudget.ReverseBounds
namespace MF25.PrefixFreedom
noncomputable section
open scoped Classical
variable {F K : Type} [Field F] [Field K] [CharZero K] [Algebra ℚ F] [Algebra F K] [IsScalarTower ℚ F K]
variable {s u : Finset K} {x : K}
theorem generated_algebraic_over (hx : x∈generated s) : IsAlgebraic (Algebra.adjoin F (s:Set K)) x := by
  let A := Algebra.adjoin F (s:Set K)
  have known (a:K) (ha:a∈A) : IsAlgebraic A a := isAlgebraic_algebraMap (A:=K) (⟨a,ha⟩:A)
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha => exact known a (Algebra.subset_adjoin ha)
  | algebraMap c =>
    apply known
    rw [IsScalarTower.algebraMap_apply ℚ F K]
    exact A.algebraMap_mem _
  | add _ _ _ _ ha hb => exact ha.add hb
  | mul _ _ _ _ ha hb => exact ha.mul hb
  | inv _ _ ha => exact ha.inv
abbrev trRank (s : Finset K) := (AlgebraicIndependent.matroid F K).eRk (s:Set K)
omit [CharZero K] [Algebra ℚ F] [IsScalarTower ℚ F K] in
theorem trRank_add_new {a b : ℕ} (hs : trRank (F:=F) s≤a) (hu:u.card≤b) :
    trRank (F:=F) (s∪u)≤a+b := by
  classical
  let M:=AlgebraicIndependent.matroid F K
  have h1: M.eRk ((s:Set K)∪(u:Set K))≤M.eRk (s:Set K)+(u:Set K).encard := M.eRk_union_le_eRk_add_encard _ _
  rw [Set.encard_coe_eq_coe_finsetCard] at h1
  calc
    trRank (F:=F) (s∪u) ≤ trRank (F:=F) s+(u.card:ℕ∞) := by simpa only [trRank,Finset.coe_union,M] using h1
    _ ≤ (a:ℕ∞)+(b:ℕ∞) := add_le_add hs (by exact_mod_cast hu)
    _ = _ := by norm_cast
theorem trRank_readout {r : ℕ} {v : Fin r→K} (hi : AlgebraicIndependent F v)
    (hv : ∀ i,v i∈generated s) : (r:ℕ∞)≤trRank (F:=F) s := by
  let M:=AlgebraicIndependent.matroid F K
  have hI : M.Indep (Set.range v) := AlgebraicIndependent.matroid_indep_iff.mpr ((algebraicIndependent_subtype_range hi.injective).mpr hi)
  have hc : Set.range v⊆M.closure (s:Set K) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (generated_algebraic_over (F:=F) (hv i))
  have he:=M.eRk_mono hc
  rw [M.eRk_closure_eq,hI.eRk_eq_encard,hi.injective.encard_range,ENat.card_eq_coe_fintype_card,Fintype.card_fin] at he
  exact he
#print axioms trRank_readout
end
end MF25.PrefixFreedom
