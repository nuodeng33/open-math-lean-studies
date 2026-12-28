module

public import StructureCompetition.PencilSelection.ReducedBasis

/-!
# Reduced bases for weak and competing prefixes

PAIR-OBSTRUCTION.md §4. The same normalized basis construction
works for an arbitrary original weak prefix and for every centered
twelve-peak competitor. The latter comes from actual degree traces.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V : Reg} {P : Prefix} {H T f g : ℝ[X]} {k : ℕ}

theorem Prefix.reduced (P : Prefix) :
    ∃ H T, ReducedBasis H T ∧ P.V = basisSpace H T := by
  have hh : P.H.coeff 8 = 1 := (degree_H P) ▸ (monic_H P).coeff_natDegree
  have ht : P.T.coeff 12 = 1 := (degree_T P) ▸ (monic_T P).coeff_natDegree
  exact reduce_basis (octic_aligned P) hh (prefix_aligned P (T_mem P)) ht

theorem aligned_normalize (h : f ∈ alignedRows k 0) (hd : f.natDegree = 4*k)
    (hk : 0 < k) : monicAt (4*k) f ∈ alignedRows k 0 ∧ (monicAt (4*k) f).coeff (4*k) = 1 := by
  have hn : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hd; omega
  have ht : f.coeff (4*k) ≠ 0 := by rw [← hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn
  exact ⟨mul_C_mem _ h,monicAt_coeff ht⟩

theorem FastFour.reduced (S : FastFour V) (hh : S.H.height = 8)
    (ht : S.T.height = 12) (hz : S.slope = 0) :
    ∃ H T, ReducedBasis H T ∧ V = basisSpace H T := by
  have h₁ := S.third_aligned hh S.H.self
  have h₂ := S.fourth_twelve hh ht S.T.self
  rw [hz] at h₁ h₂
  obtain ⟨hp,hp'⟩ := aligned_normalize h₁ hh (by decide)
  obtain ⟨hq,hq'⟩ := aligned_normalize h₂ ht (by decide)
  obtain ⟨H,T,hr,he⟩ := reduce_basis hp hp' hq hq'
  have h₃ : S.third = augment S.second S.H.gen := S.H.last
  have h₄ : V = augment S.third S.T.gen := S.T.last
  have hl := S.second_eq (S.pattern.2.2.1 hh) hz
  have e₃ : S.third = augment early (monicAt 8 S.H.gen) := by
    exact h₃.trans ((congrArg (fun U => augment U S.H.gen) hl).trans
      (monicAt_span early hh (by decide)))
  refine ⟨H,T,hr,h₄.trans ?_⟩
  exact (monicAt_span S.third ht (by decide)).trans
    ((congrArg (fun U => augment U (monicAt 12 S.T.gen)) e₃).trans he)

theorem FastFour.one (S : FastFour V) : (1:ℝ[X]) ∈ V :=
  S.T.include (S.H.include (S.L.include (program_contains S.start initial_one)))

theorem SixPair.direct_square {A : SixPair V} (h : A.direct) : A.output ≤ V*V :=
  pair_span_le (within_square A.prefixData.one) (mul_mem_mul A.a A.b) (mul_mem_mul h.1 h.2)

theorem SixPair.twelve_basis {A : SixPair V}
    (ht : A.prefixData.T.height = 12) (hd : A.direct)
    (hf : f ∈ A.output) (hg : g ∈ A.output)
    (hs : StandardPair f g) (hc : f.coeff 23 = 0) :
    ∃ H T, ReducedBasis H T ∧ V = basisSpace H T ∧ f ∈ V*V ∧ g ∈ V*V := by
  have hz := (A.center (by omega) hf hg hs hc).1
  obtain ⟨H,T,hr,he⟩ := A.prefixData.reduced (A.third_eight ht) ht hz
  exact ⟨H,T,hr,he,A.direct_square hd hf,A.direct_square hd hg⟩

end
end StructureCompetition.PencilSelection
