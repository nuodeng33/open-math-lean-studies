import ChapterFiveRefinements
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.FieldTheory.Perfect

/-! Relate the rank of the derivative observations to the transcendence
rank of a finite list, inside an arbitrary field of characteristic zero. -/
open MultiplicationBudget.ReverseBounds MultiplicationBudget.CutRanks
open MultiplicationBudget.Variations
open Polynomial Module Submodule

namespace MultiplicationBudget.SlotResponse
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

variable {K : Type} [Field K] [CharZero K] {s : Finset K} {x : K} {d : Diff K}

private lemma fixed_algebraic (hd : ∀ y ∈ s, d y = 0)
    (hx : IsAlgebraic (Algebra.adjoin ℚ (s : Set K)) x) : d x = 0 := by
  let F := generated s
  have le : Algebra.adjoin ℚ (s : Set K) ≤ F.toSubalgebra :=
    Algebra.adjoin_le fun _ hy => IntermediateField.subset_adjoin _ _ hy
  have ha : IsAlgebraic F x := IsAlgebraic.tower_top_of_subalgebra_le le hx
  let D : Derivation F K K :=
    { toLinearMap := relative d (S:=F) (fun _ hy => fixed hd hy)
      map_one_eq_zero' := d.map_one_eq_zero
      leibniz' := d.leibniz }
  have sep := PerfectField.separable_of_irreducible (minpoly.irreducible ha.isIntegral)
  have nz := Polynomial.Separable.aeval_derivative_ne_zero sep (minpoly.aeval F x)
  have e := D.map_aeval (minpoly F x) x
  rw [minpoly.aeval,map_zero,smul_eq_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left nz

def transcendenceRank (s : Finset K) : ℕ :=
  ((AlgebraicIndependent.matroid ℚ K).eRk (s : Set K)).toNat

lemma observe_kernel (s : Finset K) (d : Diff K) :
    d ∈ (observe s).ker ↔ ∀ x ∈ s, d x = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h x hx => congrFun h ⟨x,hx⟩, fun h => funext fun x => h x x.property⟩

theorem observed_rank (s : Finset K) :
    Route.codim (observe s).ker = transcendenceRank s := by
  let M := AlgebraicIndependent.matroid ℚ K
  obtain ⟨B,hB⟩ := M.exists_isBasis (s:Set K)
    (by rw [show M.E=Set.univ from rfl];exact Set.subset_univ _)
  obtain ⟨t,eq⟩ := Set.Finite.exists_finset_coe (s.finite_toSet.subset hB.subset)
  have ht : M.IsBasis (t:Set K) (s:Set K) := eq.symm ▸ hB
  have hi := AlgebraicIndependent.matroid_indep_iff.mp ht.indep
  have surj : Function.Surjective (observe t) := by
    intro w
    obtain ⟨v,hv⟩ := prescribe hi w
    exact ⟨v,funext hv⟩
  have ker : (observe s).ker = (observe t).ker := by
    ext d
    rw [observe_kernel,observe_kernel]
    refine ⟨fun hd y hy => hd y (ht.subset hy),?_⟩
    intro hd x hx
    have mem := ht.subset_closure hx
    change x ∈ (AlgebraicIndependent.matroid ℚ K).closure (t:Set K) at mem
    rw [AlgebraicIndependent.matroid_closure_eq] at mem
    exact fixed_algebraic hd ((Subalgebra.mem_algebraicClosure _ _).mp mem)
  have dim := ((observe t).quotKerEquivOfSurjective surj).finrank_eq
  unfold Route.codim transcendenceRank
  rw [ker,dim,Module.finrank_pi,Fintype.card_coe,ht.eRk_eq_encard,
      Set.encard_coe_eq_coe_finsetCard,ENat.toNat_natCast]

#print axioms observed_rank
end
end MultiplicationBudget.SlotResponse
