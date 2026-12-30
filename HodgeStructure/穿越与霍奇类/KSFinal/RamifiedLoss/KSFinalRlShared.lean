import KSFinalRlEncode

namespace KSFinal
noncomputable section
namespace RamifiedLoss
open RamifiedJet RamifiedPattern SpectralMenu StructureCompetition SupportChoice
open scoped Classical

variable {K : Type} [Field K] {q n e i m N H W B r k : ℕ}
variable {l : Bits n m W → K} {β : Fin m → K} {M : Costs n m W}

def z0 (β : Fin m → K) (N q : ℕ) (j : Fin m) : Jet K q :=
  t K q ^ N + constTerm K q (β j)

theorem take_row {s : ℕ} (A : Table m s) (i : Fin s)
    (β : Fin m → K) (j : Fin m) (hj : i ∈ A j) (N q : ℕ) :
    row A β i (z0 β N q j) ((t K q ^ period j) ^ N) = 0 := by
  unfold row
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [z0,add_sub_cancel_right,piece,ite_eq_left hj,
    ← pow_mul, ← pow_mul,Nat.mul_comm N,sub_self,zero_mul]

/-- Surviving blocks must share a single point. A charge set P can
remove optional constraints but never the zeroth one. -/
def Survives (l : Bits n m W → K) (β : Fin m → K) (N r q : ℕ) (code : K)
    (e : ℕ) (i : Fin n) (P : Finset (Fin (W+1))) : Prop :=
  0 ∉ P ∧ ∃ z : Jet K q, ∀ b ∉ P,
    common l β N r (slot i b) z (t K q ^ e) (graph K q r code (t K q ^ e)) = 0

theorem take_shared (hl : Function.Injective l)
    (ht : r * Fintype.card (Bits n m W) ≤ N) (β : Fin m → K)
    (M : Costs n m W) (q : ℕ) (i : Fin n) (j : Fin m)
    {P : Finset (Fin (W+1))} (hp : 0 ∉ P) (hP : miss M i j ⊆ P) :
    Survives l β N r q (l (encode M)) (period j) i P := by
  refine ⟨hp,z0 β N q j,?_⟩
  intro b hb
  rw [graph, common_row hl ht]
  exact take_row _ _ _ _ ((encoded _ _ _ _).2 (fun h => hb (hP h))) _ _

end RamifiedLoss
end
end KSFinal
