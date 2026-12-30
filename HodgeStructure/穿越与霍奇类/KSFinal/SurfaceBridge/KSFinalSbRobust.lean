import KSFinalSbMenu

namespace KSFinal
noncomputable section
namespace SurfaceBridge
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {A : Type} [AddCommMonoid A] {C : A→ℕ→Prop} {N : ℕ} {X : Fin (N+1)→A}

open SpectralMenu StructureCompetition SupportChoice

local instance quoteSpace (C : A→ℕ→Prop) : Nonempty (Quotes C) := inhabited C

theorem Data.robust (d : Data C X) (ε : ℝ) {j : ℕ} (hj : 0<j) :
    Intrinsic (OK C X ε) j (if threshold (N+1) j ε then 0 else 1) ∧
    Nonempty (ConnectedComponents (robustLocus (out (axes (OK C X ε))))) ∧
    Nonempty (ConnectedComponents (stableCore (out (axes (OK C X ε))))) := by
  exact ⟨intrinsic_of_iff _ (Nat.succ_pos _) hj (d.closed ε) (d.cover hj),
    axes_components _⟩

theorem threshold_zero (N j : ℕ) : threshold N j 0 ↔ N≤j := by
  constructor
  · rintro ⟨s,hc,hs⟩
    have he : s≤1 := by simpa using hs
    exact hc.trans (by simpa using Nat.mul_le_mul_left j he)
  intro h
  exact ⟨1,by simpa using h,by simp⟩

theorem threshold_half (N j : ℕ) : threshold N j (1/2) ↔ N≤j*2 := by
  constructor
  · rintro ⟨s,hc,hs⟩
    have he : (s:ℝ)≤2 := by linarith
    exact hc.trans (Nat.mul_le_mul_left j (by exact_mod_cast he))
  intro h
  exact ⟨2,h,by norm_num⟩

theorem Data.zero (d : Data C X) {j : ℕ} (hj : 0<j) :
    Intrinsic (OK C X 0) j (if N+1≤j then 0 else 1) :=
  intrinsic_of_iff _ (Nat.succ_pos _) hj (d.closed 0)
    ((d.cover hj).trans (threshold_zero _ _))

theorem Data.pair (d : Data C X) {j : ℕ} (hj : 0<j) :
    Intrinsic (OK C X (1/2)) j (if N+1≤j*2 then 0 else 1) :=
  intrinsic_of_iff _ (Nat.succ_pos _) hj (d.closed _)
    ((d.cover hj).trans (threshold_half _ _))

theorem Data.gap_one (d : Data C X) (hN : 0<N) :
    Gamma (rows (axes (OK C X 0))) (marks (N+1))=1 := by
  apply axes_gap _ (Nat.succ_pos _)
  · intro i
    obtain ⟨p,hp⟩ := d.fit (I:={i}) (ε:=0) (by simp)
    exact ⟨p,hp i (by simp)⟩
  rw [d.cover Nat.one_pos,threshold_zero]
  omega

end SurfaceBridge
end
end KSFinal
