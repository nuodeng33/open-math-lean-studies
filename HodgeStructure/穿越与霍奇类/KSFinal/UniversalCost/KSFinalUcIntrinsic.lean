import KSFinalUcGame

namespace KSFinal
noncomputable section
namespace UniversalCost
open Rounding SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a r N : ℕ} {W : Tag r→Word}

open SpectralMenu

variable {L : ℕ} {v : Fin N→Tag r→ℕ} {ε : ℝ} {j : ℕ}

theorem game_intrinsic (h : Team r W) (hv : ∀ i,total (v i)≤L)
    (hN : 0<N) (hj : 0<j) (ε : ℝ) :
    Intrinsic (physical W L v ε) j (if Covers (mixed v ε) j then 0 else 1) := by
  have : Nonempty (Price (r+2)) := SurfaceBridge.inhabited _
  exact intrinsic_of_iff _ hN hj (incidence _ _ _ ε) (cover_game h hv)

theorem pure_intrinsic (h : Team r W) (hv : ∀ i,total (v i)≤L)
    (hN : 0<N) (hj : 0<j) :
    Intrinsic (physical W L v 0) j (if Covers (pure v) j then 0 else 1) := by
  have : Nonempty (Price (r+2)) := SurfaceBridge.inhabited _
  exact intrinsic_of_iff _ hN hj (incidence _ _ _ 0) (cover_zero h hv)

theorem form (h : Team r W) (hv : ∀ i,total (v i)≤L)
    (hz : ∀ i,∃ j,v i j=0) (i : Fin N) :
    (target W L (v i)).card=size r L ∧
    (∀ x∈target W L (v i), live (r+2) x) ∧
    allSigns (r+2) (target W L (v i)) ∧
    Best (r+2) (target W L (v i)) (price r L) := by
  obtain ⟨j,hj⟩ := hz i
  have hb := loaded h (hv i)
  exact ⟨lengths h (hv i),hb.live_all,made_signs hb.makes,attain h (hv i) hj⟩

/-- The same family of four-letter sources realizes every nonnegative
    integer loss matrix with at least one zero in each row. All targets
    in one realization have equal lengths and equal optimal costs. -/
theorem integer_games (r : ℕ) :
    ∃ W : Tag r→Word, Team r W ∧ ∀ N L : ℕ, ∀ v : Fin N→Tag r→ℕ,
      (∀ i,total (v i)≤L) → (∀ i,∃ j,v i j=0) →
      (∀ i, (target W L (v i)).card=size r L ∧
        (∀ x∈target W L (v i), live (r+2) x) ∧ allSigns (r+2) (target W L (v i)) ∧
        Best (r+2) (target W L (v i)) (price r L)) ∧
      (∀ ε : ℝ, ∀ I : Finset (Fin N), (∃ p,∀ i∈I, physical W L v ε p i) ↔
        (∃ d,∀ i∈I, mixed v ε d i)) ∧
      (∀ I : Finset (Fin N), (∃ p,∀ i∈I, physical W L v 0 p i) ↔
        (∃ k,∀ i∈I, pure v k i)) ∧
      (0<N → ∀ j : ℕ, 0<j →
        (∀ ε : ℝ, Intrinsic (physical W L v ε) j (if Covers (mixed v ε) j then 0 else 1)) ∧
        Intrinsic (physical W L v 0) j (if Covers (pure v) j then 0 else 1)) := by
  obtain ⟨W,h⟩ := team_exists r
  exact ⟨W,h,fun _ _ _ hv hz =>
    ⟨form h hv hz,fun _ => simultaneous h hv,common h hv,fun hN _ hj =>
      ⟨game_intrinsic h hv hN hj,pure_intrinsic h hv hN hj⟩⟩⟩

end UniversalCost
end
end KSFinal
