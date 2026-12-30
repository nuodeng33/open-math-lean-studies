import KSFinalQjTransverse

namespace KSFinal
noncomputable section
namespace QuarticJet
open Polynomial

variable {R : Type*} [CommRing R] {H : ℕ} {u b c d e : R}

open SpectralMenu SupportChoice StructureCompetition
open scoped Classical
variable {K : Type} [Field K] {j q : ℕ}

theorem horizontal_line (β : RamifiedJet.Jet K q) (a e : ℕ)
    (hH : 0 < H) :
    ((¬ ∃ b c d w, Lift H (RamifiedJet.t K q ^ e) b c d w) ∧
      ∃ z, (z - β) ^ a = RamifiedJet.t K q ^ e) ↔ e * H ≤ q ∧ a ∣ e := by
  constructor
  · rintro ⟨hn,hz⟩
    exact ⟨by rw [vertical,not_lt] at hn; exact hn, (horizontal K hH β hn).mp hz⟩
  · rintro ⟨hh,hd⟩
    have hn : ¬ ∃ b c d w, Lift H (RamifiedJet.t K q ^ e) b c d w := by
      rw [vertical,not_lt]; exact hh
    exact ⟨hn,(horizontal K hH β hn).2 hd⟩

def CanR (β : Fin 8 → K) (j q : ℕ) : Prop :=
  let U := axes (allowed 64 (fun i => RamifiedJet.jet K q (PowerSeries.C (β i))))
  0 < j ∧ ∃ (A : Type) (_ : TopologicalSpace A)
    (p : A → Pts U), Continuous p ∧ Function.Surjective p ∧
      Nonempty (ConnectedComponents (robustLocus (out U ∘ p))) ∧
      W_R (out U ∘ p) (marks 8) j = 0

def CanM (β : Fin 8 → K) (j q : ℕ) : Prop :=
  let U := axes (allowed 64 (fun i => RamifiedJet.jet K q (PowerSeries.C (β i))))
  0 < j ∧ ∃ (A : Type) (_ : TopologicalSpace A)
    (p : A → Pts U), Continuous p ∧ Function.Surjective p ∧
      Nonempty (ConnectedComponents (stableCore (out U ∘ p))) ∧
      W_M (out U ∘ p) (marks 8) j = 0

theorem canR_iff (β : Fin 8 → K) :
    CanR β j q ↔ RamifiedEight.Good K j q := by
  unfold CanR
  rw [allowed_eq]
  exact RamifiedEight.robust_iff K

theorem canM_iff (β : Fin 8 → K) :
    CanM β j q ↔ RamifiedEight.Good K j q := by
  unfold CanM
  rw [allowed_eq]
  exact RamifiedEight.stable_iff K

theorem quartic_missed (β : Fin 8 → K) :
    RamifiedEight.Missed (CanR β) ∧ RamifiedEight.Missed (CanM β) :=
  ⟨RamifiedEight.missed_of_iff K (fun _ _ => canR_iff β),
    RamifiedEight.missed_of_iff K (fun _ _ => canM_iff β)⟩

end QuarticJet
end
end KSFinal
