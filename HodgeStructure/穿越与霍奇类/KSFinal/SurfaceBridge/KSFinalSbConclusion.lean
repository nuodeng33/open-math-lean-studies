import KSFinalSbInstance

namespace KSFinal
noncomputable section
namespace SurfaceBridge
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {A : Type} [AddCommMonoid A] {C : A→ℕ→Prop} {N : ℕ} {X : Fin (N+1)→A}

open StructureCompetition SpectralMenu SupportChoice

theorem full_transfer (r : ℕ) :
    ∃ W : Tag r → Word,
      (∀ i,(W i).card=4 ∧ (∀ x∈W i, live (depth r) x) ∧ allSigns (depth r) (W i)) ∧
      (∀ n : Tag r→ℕ, ∀ i, (∀ j,n i≤n j) →
        IsLeast {m | Build (depth r) (packet W n) m} ((∑ j,n j)-n i)) ∧
      (∀ i, IsLeast {m | Build (depth r) (rest W i) m} (r+1)) ∧
      (∀ I : Finset (Tag r), ∀ ε : ℝ,
        (∃ p, ∀ i∈I, OK (Build (depth r)) W ε p i) ↔ (I.card:ℝ)*(1-ε)≤1) ∧
      (∀ i j : Tag r, i≠j → ∀ ε : ℝ,
        (∃ p, OK (Build (depth r)) W ε p i ∧ OK (Build (depth r)) W ε p j) ↔ 1/2≤ε) ∧
      (∀ ε : ℝ, ∀ j : ℕ, 0<j →
        Intrinsic (OK (Build (depth r)) W ε) j (if threshold (r+2) j ε then 0 else 1)) ∧
      (∀ j : ℕ, 0<j →
        Intrinsic (OK (Build (depth r)) W 0) j (if r+2≤j then 0 else 1) ∧
        Intrinsic (OK (Build (depth r)) W (1/2)) j (if r+2≤j*2 then 0 else 1)) ∧
      Gamma (rows (axes (OK (Build (depth r)) W 0))) (marks (r+2))=1 := by
  obtain ⟨W,h⟩ := family_exists r
  have d := dyadic_data h
  exact ⟨W,fun i => ⟨(h i).1,(h.one i).live_all,made_signs (h.one i).makes⟩,h.price,
    d.local_minimum,d.sharing,d.half,fun ε _ hj => dyadic_intrinsic h ε hj,
    fun _ hj => ⟨d.zero hj,d.pair hj⟩,d.gap_one (Nat.succ_pos _)⟩

end SurfaceBridge
end
end KSFinal
