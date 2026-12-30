import KSFinalRlCharge

namespace KSFinal
noncomputable section
namespace RamifiedLoss
open RamifiedJet RamifiedPattern SpectralMenu StructureCompetition SupportChoice
open scoped Classical

variable {K : Type} [Field K] {q n e i m N H W B r k : ℕ}
variable {l : Bits n m W → K} {β : Fin m → K} {M : Costs n m W}
variable {F : Offers n} {s : ℕ}

def atMost (M : Costs n m W) (s : ℕ) : Table m n := fun j =>
  Finset.univ.filter (fun i => (M i j).val ≤ s)

def issued (F : Offers n) (m B s : ℕ) (e : ℕ) (i : Fin n) : Prop :=
  0 < e ∧ e ≤ 2*m ∧ OpenAt F B s e i

theorem exact_cut (hl : Function.Injective l) (hβ : Function.Injective β)
    (ht : r * Fintype.card (Bits n m W) ≤ N) (hn : GoodOrder m N)
    (hH : N+N ≤ H) (hF : Comparison l β N H r B (l (encode M)) F)
    (hs : s ≤ W) (e : ℕ) (i : Fin n) :
    issued F m B s e i ↔ ∃ j, i ∈ atMost M s j ∧ e = period j := by
  constructor
  · rintro ⟨he,hu,c,hc,hc'⟩
    obtain ⟨P,hp,hp'⟩ := hF.descend i e c he hu (by omega) hc'
    obtain ⟨j,hj,hsub⟩ := recover hl hβ ht hn hH he hu hp
    have hl' := Finset.card_le_card hsub
    rw [count] at hl'
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,hj⟩
  · rintro ⟨j,hj,rfl⟩
    have h : (M i j).val ≤ s := (Finset.mem_filter.mp hj).2
    exact ⟨by unfold period; omega, by unfold period; omega, B+2*(M i j).val,
      by omega, (exact_price hl hβ ht hn hH hF i j).1⟩

theorem at_full_depth (hl : Function.Injective l) (hβ : Function.Injective β)
    (ht : r * Fintype.card (Bits n m W) ≤ N) (hn : GoodOrder m N)
    (hH : N+N ≤ H) (hF : Comparison l β N H r B (l (encode M)) F) (hs : s ≤ W) :
    issued F m B s = active (atMost M s) β H N ((2*m)*H) := by
  funext e i
  apply propext
  rw [exact_cut hl hβ ht hn hH hF hs, active_iff _ hβ _ hn hH le_rfl]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,hj,rfl,Nat.mul_le_mul_right H (by unfold period; omega)⟩
  · rintro ⟨j,hj,he,_⟩
    exact ⟨j,hj,he⟩

end RamifiedLoss
end
end KSFinal
