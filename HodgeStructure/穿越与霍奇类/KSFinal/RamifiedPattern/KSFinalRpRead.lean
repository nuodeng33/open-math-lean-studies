import KSFinalRpCommon

namespace KSFinal
noncomputable section
namespace RamifiedPattern
open RamifiedJet

variable {K : Type} [Field K] {q n e a b m N H : ℕ}
open scoped Classical
open SpectralMenu StructureCompetition SupportChoice

variable {A : Fin m → Finset (Fin n)} {β : Fin m → K} {k : ℕ}
variable {l : Table m n → K} {r : ℕ}

def graph (K : Type) [Field K] (q r : ℕ) (code : K) (u : Jet K q) : Jet K q :=
  constTerm K q code * u ^ r

theorem same_jet (K : Type) [Field K] (q r : ℕ) (h : q < r) (a b : K) :
    graph K q r a (t K q) = graph K q r b (t K q) := by
  rw [graph,graph,(monomial_zero K q r).2 h,mul_zero,mul_zero]

def atCode (l : Table m n → K) (β : Fin m → K) (H N r q : ℕ) (code : K)
    (e : ℕ) (i : Fin n) : Prop :=
  0 < e ∧ (¬ ∃ b c d w, QuarticJet.Lift H (t K q ^ e) b c d w) ∧
    ∃ z, common l β N r i z (t K q ^ e) (graph K q r code (t K q ^ e)) = 0

theorem specialise (hl : Function.Injective l) (ht : r * Fintype.card (Table m n) ≤ N)
    (β : Fin m → K) (A : Table m n) :
    atCode l β H N r q (l A) = active A β H N q := by
  funext e i
  simp only [atCode,graph,common_row hl ht,active]

theorem read_cell (hl : Function.Injective l) (hβ : Function.Injective β)
    (ht : r * Fintype.card (Table m n) ≤ N) (hn : GoodOrder m N)
    (hH : N+N ≤ H) (hq : q ≤ (2*m)*H) (i : Fin n) :
    atCode l β H N r q (l A) e i ↔ ∃ j, i ∈ A j ∧ e = period j ∧ e * H ≤ q := by
  rw [specialise hl ht]
  exact active_iff A hβ i hn hH hq

end RamifiedPattern
end
end KSFinal
