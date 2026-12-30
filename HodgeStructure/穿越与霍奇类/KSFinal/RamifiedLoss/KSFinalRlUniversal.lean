import KSFinalRlScores

namespace KSFinal
noncomputable section
namespace RamifiedLoss
open RamifiedJet RamifiedPattern SpectralMenu StructureCompetition SupportChoice
open scoped Classical

variable {K : Type} [Field K] {q n e i m N H W B r k : ℕ}
variable {l : Bits n m W → K} {β : Fin m → K} {M : Costs n m W}
variable {F : Offers n} {s : ℕ}

def Correct (M : Costs n m W) (F : Offers n) (B : ℕ) : Prop :=
  (∀ i j, Minimum F i (period j) (B + 2 * (M i j).val)) ∧
  (∀ s ≤ W, ∀ k > 0, Intrinsic (issued F m B s) k (if Serves M s k then 0 else 1)) ∧
  (∀ e, 0 < e → e ≤ 2*m → (∀ j : Fin m, e ≠ period j) →
    ∀ i, ¬ OpenAt F B W e i)

theorem correct_of_comparison (hpos : 0 < n) (hl : Function.Injective l)
    (hβ : Function.Injective β) (ht : r * Fintype.card (Bits n m W) ≤ N)
    (hn : GoodOrder m N) (hH : N+N ≤ H)
    (hF : Comparison l β N H r B (l (encode M)) F) :
    Correct M F B := by
  refine ⟨exact_price hl hβ ht hn hH hF, fun _ hs _ hk =>
    exact_score hpos hk hl hβ ht hn hH hF hs,?_⟩
  intro e he hu hnone i hv
  obtain ⟨j,_,hj⟩ := (exact_cut hl hβ ht hn hH hF le_rfl e i).mp ⟨he,hu,hv⟩
  exact hnone j hj

/-- A single family of bivariate polynomials, with one shared root per
row and arbitrary initial agreement, produces every matrix of given size. -/
theorem all_tables (K : Type) [Field K] [CharZero K] (hpos : 0 < n)
    (m W r B : ℕ) :
    ∃ (N H : ℕ) (l : Bits n m W → K) (β : Fin m → K),
      GoodOrder m N ∧ N+N = H ∧ Function.Injective (l ∘ encode) ∧
      (∀ A A' : Costs n m W, graph K r (r+1) (l (encode A)) (t K r) =
        graph K r (r+1) (l (encode A')) (t K r)) ∧
      (∀ M : Costs n m W, Correct M (Charge l β N H (r+1) B (l (encode M))) B) ∧
      (∀ (M : Costs n m W) F, Comparison l β N H (r+1) B (l (encode M)) F →
        Correct M F B) := by
  obtain ⟨N,ht,hn⟩ := good_order m ((r+1)*Fintype.card (Bits n m W))
  have hl := number_injective K (Bits n m W)
  have hb := number_injective K (Fin m)
  exact ⟨N,N+N,number K,number K,hn,rfl,hl.comp (encode_injective _ _ _),
    fun _ _ => same_jet K r (r+1) (by omega) _ _,
    fun _ => correct_of_comparison hpos hl hb ht hn le_rfl (paid _ _ _ _ _ _ _),
    fun _ _ => correct_of_comparison hpos hl hb ht hn le_rfl⟩

end RamifiedLoss
end
end KSFinal
