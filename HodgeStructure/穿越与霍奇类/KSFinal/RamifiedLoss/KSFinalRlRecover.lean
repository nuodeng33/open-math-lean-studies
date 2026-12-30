import KSFinalRlShared

namespace KSFinal
noncomputable section
namespace RamifiedLoss
open RamifiedJet RamifiedPattern SpectralMenu StructureCompetition SupportChoice
open scoped Classical

variable {K : Type} [Field K] {q n e i m N H W B r k : ℕ}
variable {l : Bits n m W → K} {β : Fin m → K} {M : Costs n m W}

theorem row_of_survival (hl : Function.Injective l) (hβ : Function.Injective β)
    (ht : r * Fintype.card (Bits n m W) ≤ N) (hn : GoodOrder m N)
    (hH : N+N ≤ H) (he : 0 < e) (hu : e ≤ 2*m)
    {i : Fin n} {P : Finset (Fin (W+1))}
    (hp : Survives l β N r ((2*m)*H) (l (encode M)) e i P) (b : Fin (W+1))
    (hb : b ∉ P) :
    ∃ j, b ∉ miss M i j ∧ e = period j := by
  obtain ⟨_,z,hz⟩ := hp
  have hx : atCode l β H N r ((2*m)*H) (l (encode M)) e (slot i b) := by
    refine ⟨he,?_,z,hz b hb⟩
    rw [QuarticJet.exact_order, ← pow_mul, monomial_zero,not_lt]
    exact Nat.mul_le_mul_right H hu
  obtain ⟨j,hj,ej,_⟩ := (read_cell hl hβ ht hn hH le_rfl _).mp hx
  exact ⟨j,(encoded _ _ _ _).1 hj,ej⟩

theorem recover (hl : Function.Injective l) (hβ : Function.Injective β)
    (ht : r * Fintype.card (Bits n m W) ≤ N) (hn : GoodOrder m N)
    (hH : N+N ≤ H) (he : 0 < e) (hu : e ≤ 2*m)
    {i : Fin n} {P : Finset (Fin (W+1))}
    (hp : Survives l β N r ((2*m)*H) (l (encode M)) e i P) :
    ∃ j, e = period j ∧ miss M i j ⊆ P := by
  have hrow := row_of_survival hl hβ ht hn hH he hu hp
  obtain ⟨j,_,he⟩ := hrow 0 hp.1
  refine ⟨j,he,?_⟩
  intro b hb
  by_contra hne
  obtain ⟨a,ha,hea⟩ := hrow b hne
  have eq := period_injective m (he.symm.trans hea)
  subst a
  exact ha hb

theorem recover_at (hl : Function.Injective l) (hβ : Function.Injective β)
    (ht : r * Fintype.card (Bits n m W) ≤ N) (hn : GoodOrder m N)
    (hH : N+N ≤ H) {i : Fin n} {j : Fin m} {P : Finset (Fin (W+1))}
    (hp : Survives l β N r ((2*m)*H) (l (encode M)) (period j) i P) :
    miss M i j ⊆ P := by
  obtain ⟨a,h,ha⟩ := recover hl hβ ht hn hH (by unfold period; omega)
    (by unfold period; omega) hp
  have eq := period_injective m h
  subst a
  exact ha

end RamifiedLoss
end
end KSFinal
