module

public import RankCompetition.TR05.JetCircuitRescale

/-!
Evaluate each factor motion with the other two factors fixed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

namespace Layout

variable (L : Layout I) (i : I) (t : ℝ) (w : Seed A B)

theorem extra_left (u : A → ℝ) :
    columnX u (lastSeed w).1.2 (L.extraRoute t i) 0 =
      Pi.single i (outer u w.2.2) + t • (Pi.single (L.side i) (outer u w.2.2) : I → Grid A B) := by
  funext j p
  simp only [columnX,extraRoute,lastSeed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  split_ifs <;> simp [outer] <;> ring

theorem extra_right (v : B → ℝ) :
    columnY v (lastSeed w).1.1 (L.extraRoute t i) 0 =
      Pi.single i (outer w.2.1 v) + t • (Pi.single (L.side i) (outer w.2.1 v) : I → Grid A B) := by
  funext j p
  simp only [columnY,extraRoute,lastSeed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  split_ifs <;> simp [outer] <;> ring

theorem atom_eq : line (lastSeed w) 0 = atom w := by
  funext p
  simp [line,term,lastSeed,atom,outer]

variable {L} {z : I → Seed A B} {W : ℝ → Bands I A B} (h : L.Sent z W)
include h

theorem Sent.main_left (u : A → ℝ) (k : ℕ) (hk : k < L.s i) :
    Pi.single i (outer u (dy (z i) k)) + t^2 •
      (Pi.single (L.target i) (lag (fun l => outer u (dy (z i) l)) k) : I → Grid A B) ∈ W t := by
  rw [← routed_left]
  exact (h.send t i).left _ _ hk

theorem Sent.main_right (v : B → ℝ) (k : ℕ) (hk : k < L.s i) :
    Pi.single i (outer (dx (z i) k) v) + t^2 •
      (Pi.single (L.target i) (lag (fun l => outer (dx (z i) l) v) k) : I → Grid A B) ∈ W t := by
  rw [← routed_right]
  exact (h.send t i).right _ _ hk

theorem Sent.small_left (he : L.extra i = true) (u : A → ℝ) :
    Pi.single i (outer u (z i).2.2) + t •
      (Pi.single (L.side i) (outer u (z i).2.2) : I → Grid A B) ∈ W t := by
  rw [← extra_left]
  exact (h.single t i he).left _ _ Nat.zero_lt_one

theorem Sent.small_right (he : L.extra i = true) (v : B → ℝ) :
    Pi.single i (outer (z i).2.1 v) + t •
      (Pi.single (L.side i) (outer (z i).2.1 v) : I → Grid A B) ∈ W t := by
  rw [← extra_right]
  exact (h.single t i he).right _ _ Nat.zero_lt_one

end Layout

end Circuit

end RankCompetition.TR05.Jet
