import KSFinalRpRow
import TurnBook

namespace KSFinal
noncomputable section
namespace RamifiedPattern
open RamifiedJet

variable {K : Type} [Field K] {q n e a b m N H : ℕ}
open scoped Classical
open SpectralMenu StructureCompetition SupportChoice

variable {A : Fin m → Finset (Fin n)} {β : Fin m → K} {k : ℕ}

/-- A support table at a given depth. Columns above the cutoff are not read. -/
def Feasible (A : Fin m → Finset (Fin n)) (H q k : ℕ) : Prop :=
  ∃ T : Finset (Fin m), T.Nonempty ∧ T.card ≤ k ∧
    (∀ j ∈ T, period j * H ≤ q) ∧ ∀ i, ∃ j ∈ T, i ∈ A j

theorem table_of_cover (hs : 0 < n) (hβ : Function.Injective β) (hn : GoodOrder m N)
    (hH : N+N ≤ H) (hq : q ≤ (2*m)*H)
    (h : Covers (active A β H N q) k) : Feasible A H q k := by
  obtain ⟨U,_,hu,hx⟩ := h
  let T := Finset.univ.filter (fun j : Fin m => period j ∈ U ∧ period j * H ≤ q)
  have hi : ∀ i, ∃ j ∈ T, i ∈ A j := by
    intro i
    obtain ⟨e,he,ha⟩ := hx i
    obtain ⟨j,hj,eq,hc⟩ := (active_iff A hβ i hn hH hq).1 ha
    subst e
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hc⟩,hj⟩
  have ht : T.image period ⊆ U := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hj).2.1
  have hl := Finset.card_le_card ht
  rw [Finset.card_image_of_injective _ (period_injective m)] at hl
  obtain ⟨j,hj,_⟩ := hi ⟨0,hs⟩
  exact ⟨T,⟨j,hj⟩,hl.trans hu,fun _ hz => (Finset.mem_filter.mp hz).2.2,hi⟩

theorem cover_of_table (hβ : Function.Injective β) (hn : GoodOrder m N)
    (hH : N+N ≤ H) (hq : q ≤ (2*m)*H) (h : Feasible A H q k) :
    Covers (active A β H N q) k := by
  obtain ⟨T,ht,hl,hc,hi⟩ := h
  refine ⟨T.image period, ht.image _, Finset.card_image_le.trans hl,?_⟩
  intro i
  obtain ⟨j,hj,ha⟩ := hi i
  exact ⟨period j,Finset.mem_image_of_mem _ hj,(active_iff A hβ i hn hH hq).2
    ⟨j,ha,rfl,hc _ hj⟩⟩

theorem coverage (hs : 0 < n) (hβ : Function.Injective β) (hn : GoodOrder m N)
    (hH : N+N ≤ H) (hq : q ≤ (2*m)*H) :
    Covers (active A β H N q) k ↔ Feasible A H q k :=
  ⟨table_of_cover hs hβ hn hH hq,cover_of_table hβ hn hH hq⟩

end RamifiedPattern
end
end KSFinal
