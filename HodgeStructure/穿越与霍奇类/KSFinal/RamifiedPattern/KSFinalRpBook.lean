import KSFinalRpRead

namespace KSFinal
noncomputable section
namespace RamifiedPattern
open RamifiedJet

variable {K : Type} [Field K] {q n e a b m N H : ℕ}
open scoped Classical
open SpectralMenu StructureCompetition SupportChoice

variable {A : Fin m → Finset (Fin n)} {β : Fin m → K} {k : ℕ}
variable {l : Table m n → K} {r : ℕ}

theorem read_support (hl : Function.Injective l) (hβ : Function.Injective β)
    (ht : r * Fintype.card (Table m n) ≤ N) (hn : GoodOrder m N)
    (hH : N+N ≤ H) (i : Fin n) (j : Fin m) :
    atCode l β H N r ((2*m)*H) (l A) (period j) i ↔ i ∈ A j := by
  rw [read_cell hl hβ ht hn hH le_rfl]
  constructor
  · rintro ⟨a,ha,hj,_⟩
    exact (period_injective m hj).symm ▸ ha
  · intro hi
    exact ⟨j,hi,rfl,Nat.mul_le_mul_right H (by unfold period; omega)⟩

theorem read_cover (hs : 0 < n) (hl : Function.Injective l) (hβ : Function.Injective β)
    (ht : r * Fintype.card (Table m n) ≤ N) (hn : GoodOrder m N)
    (hH : N+N ≤ H) (hq : q ≤ (2*m)*H) :
    Covers (atCode l β H N r q (l A)) k ↔ Feasible A H q k := by
  rw [specialise hl ht]
  exact coverage hs hβ hn hH hq

theorem intrinsic (hs : 0 < n) (hk : 0 < k)
    (hl : Function.Injective l) (hβ : Function.Injective β)
    (ht : r * Fintype.card (Table m n) ≤ N) (hn : GoodOrder m N)
    (hH : N+N ≤ H) (hq : q ≤ (2*m)*H) :
    Intrinsic (atCode l β H N r q (l A)) k (if Feasible A H q k then 0 else 1) :=
  intrinsic_of_iff _ hs hk (fun _ => isClosed_discrete _)
    (read_cover hs hl hβ ht hn hH hq)

theorem components (l : Table m n → K) (β : Fin m → K) (H N r q : ℕ)
    (z : K) :
    Nonempty (ConnectedComponents (robustLocus (out (axes (atCode l β H N r q z))))) ∧
    Nonempty (ConnectedComponents (stableCore (out (axes (atCode l β H N r q z))))) :=
  axes_components _

end RamifiedPattern
end
end KSFinal
