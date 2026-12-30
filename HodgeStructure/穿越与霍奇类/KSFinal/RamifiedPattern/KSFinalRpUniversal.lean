import KSFinalRpBook

namespace KSFinal
noncomputable section
namespace RamifiedPattern
open RamifiedJet

variable {K : Type} [Field K] {q n e a b m N H : ℕ}
open scoped Classical
open SpectralMenu StructureCompetition SupportChoice

variable {A : Fin m → Finset (Fin n)} {β : Fin m → K} {k : ℕ}
variable {l : Table m n → K} {r : ℕ}

def number (K : Type) [Field K] {T : Type} [Fintype T] (x : T) : K :=
  ((Fintype.equivFin T x).val + 1 : ℕ)

theorem number_injective (K : Type) [Field K] [CharZero K] (T : Type) [Fintype T] :
    Function.Injective (number K (T:=T)) := by
  intro a b h
  apply (Fintype.equivFin T).injective
  apply Fin.ext
  unfold number at h
  exact Nat.succ.inj (Nat.cast_injective (R:=K) h)

/-- One fixed system realises all tables of the given size.
Only a coefficient of the second base coordinate varies along the arcs. -/
theorem universal (K : Type) [Field K] [CharZero K] (m r : ℕ) (hs : 0 < n) :
    ∃ (N H : ℕ) (l : Table m n → K) (β : Fin m → K),
      GoodOrder m N ∧ N+N = H ∧ Function.Injective l ∧ Function.Injective β ∧
      (∀ A B, graph K r (r+1) (l A) (t K r) = graph K r (r+1) (l B) (t K r)) ∧
      (∀ A i j, atCode l β H N (r+1) ((2*m)*H) (l A) (period j) i ↔ i ∈ A j) ∧
      (∀ A q, q ≤ (2*m)*H → ∀ k > 0, Intrinsic (atCode l β H N (r+1) q (l A)) k
        (if Feasible A H q k then 0 else 1)) := by
  obtain ⟨N,ht,hn⟩ := good_order m ((r+1)*Fintype.card (Table m n))
  have hl := number_injective K (Table m n)
  have hb := number_injective K (Fin m)
  exact ⟨N,N+N,number K,number K,hn,rfl,hl,hb,
    fun _ _ => same_jet K r (r+1) (by omega) _ _,
    fun _ i j => read_support hl hb ht hn le_rfl i j,
    fun _ _ hq _ hk => intrinsic hs hk hl hb ht hn le_rfl hq⟩

end RamifiedPattern
end
end KSFinal
