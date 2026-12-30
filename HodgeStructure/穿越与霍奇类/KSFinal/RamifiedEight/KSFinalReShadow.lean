import KSFinalRePresent

namespace KSFinal
noncomputable section
namespace RamifiedEight
open SpectralMenu StructureCompetition SupportChoice RamifiedJet
open scoped Classical

variable {K : Type} [Field K] {E H c j e i : ℕ}

def Missed (C : ℕ → ℕ → Prop) : Prop :=
  C 3 1536 ∧
    (∀ j c, C j c → j ≤ 3 → c ≤ 1536 → j = 3 ∧ c = 1536) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
      ∃ j c, C j c ∧ price a b j c < price a b 3 1536)

theorem missed_of_iff (K : Type) [Field K] {C : ℕ → ℕ → Prop}
    (hC : ∀ j c, C j c ↔ Good K j c) : Missed C := by
  have he : C = Good K := funext fun j => funext fun c => propext (hC j c)
  rw [he]
  exact unsupported K

/-- Allowing a new continuous surjective presentation in every cell
of the table still leaves the third point unreachable by scalarization. -/
theorem missed_both (K : Type) [Field K] : Missed (Robust K) ∧ Missed (Stable K) :=
  ⟨missed_of_iff K (fun _ _ => robust_iff K),missed_of_iff K (fun _ _ => stable_iff K)⟩

theorem actual_eight (K : Type) [Field K] :
    (Missed (Robust K) ∧ Missed (Stable K)) ∧
    (∀ j c, 0 < j → (Works K 8 64 (fun _ : Fin j => c) ↔ peak j * 64 ≤ c)) ∧
    (∀ c, 512 ≤ c → c < 53760 → Gamma (rows (axes (ok K 8 64 c))) (marks 8) = 1) :=
  ⟨missed_both K, fun _ _ hj => worst_peak K (by decide) hj,
    fun _ lo hi => gap_one K (by decide) lo hi⟩

end RamifiedEight
end
end KSFinal
