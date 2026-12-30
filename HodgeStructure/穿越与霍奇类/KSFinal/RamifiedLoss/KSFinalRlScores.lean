import KSFinalRlCut

namespace KSFinal
noncomputable section
namespace RamifiedLoss
open RamifiedJet RamifiedPattern SpectralMenu StructureCompetition SupportChoice
open scoped Classical

variable {K : Type} [Field K] {q n e i m N H W B r k : ℕ}
variable {l : Bits n m W → K} {β : Fin m → K} {M : Costs n m W}
variable {F : Offers n} {s : ℕ}

/-- No inequalities involving jets or ramification remain in the output. -/
def Serves (M : Costs n m W) (s k : ℕ) : Prop :=
  ∃ T : Finset (Fin m), T.Nonempty ∧ T.card ≤ k ∧
    ∀ i, ∃ j ∈ T, (M i j).val ≤ s

theorem serves_iff :
    Feasible (atMost M s) H ((2*m)*H) k ↔ Serves M s k := by
  constructor
  · rintro ⟨T,ht,hk,_,h⟩
    refine ⟨T,ht,hk,fun i => ?_⟩
    obtain ⟨j,hj,hij⟩ := h i
    exact ⟨j,hj,(Finset.mem_filter.mp hij).2⟩
  · rintro ⟨T,ht,hk,h⟩
    refine ⟨T,ht,hk,fun _ _ => Nat.mul_le_mul_right _ (by unfold period; omega),?_⟩
    intro i
    obtain ⟨j,hj,hij⟩ := h i
    exact ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩

theorem covers_iff (hpos : 0 < n) (hl : Function.Injective l)
    (hβ : Function.Injective β) (ht : r * Fintype.card (Bits n m W) ≤ N)
    (hn : GoodOrder m N) (hH : N+N ≤ H)
    (hF : Comparison l β N H r B (l (encode M)) F) (hs : s ≤ W) :
    Covers (issued F m B s) k ↔ Serves M s k := by
  rw [at_full_depth hl hβ ht hn hH hF hs,
    coverage hpos hβ hn hH le_rfl, serves_iff]

theorem exact_score (hpos : 0 < n) (hk : 0 < k) (hl : Function.Injective l)
    (hβ : Function.Injective β) (ht : r * Fintype.card (Bits n m W) ≤ N)
    (hn : GoodOrder m N) (hH : N+N ≤ H)
    (hF : Comparison l β N H r B (l (encode M)) F) (hs : s ≤ W) :
    Intrinsic (issued F m B s) k (if Serves M s k then 0 else 1) :=
  intrinsic_of_iff _ hpos hk (fun _ => isClosed_discrete _)
    (covers_iff hpos hl hβ ht hn hH hF hs)

end RamifiedLoss
end
end KSFinal
