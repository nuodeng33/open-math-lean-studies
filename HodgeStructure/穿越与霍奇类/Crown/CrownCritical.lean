import CrownAll

namespace LocalArity
open Finset Polynomial
noncomputable section
variable {h n : ℕ} {z : Fin (n+1) → ℤ[X]}

def measured (h n : ℕ) (z : Fin (n+1) → ℤ[X]) : Prop :=
  (∃ e : (shifted (relations z (law h)) ⧸ spent (relations z (law h))) ≃ₗ[ℤ[X]]
      (ℤ[X] ⧸ congruent h n), ∀ v : shifted (relations z (law h)),
      e (Submodule.Quotient.mk v) = Submodule.Quotient.mk (v.val none)) ∧
    (∀ x : peaks h n → ℤ[X], ∃ v ∈ relations (opposite z) (law h),
      ∀ p : peaks h n, v none - x p ∈ stair p.val (h/p.val^n)) ∧
    (∀ v ∈ relations (opposite z) (law h),
      v ∈ localRows (relations (opposite z) (law h)) (n+1) ↔ commonTest h n (v none))

theorem read_all (hh : 0 < h) (hb : below h n) (hn : 0 < n) (hz : tuned h n z) :
    measured h n z := by
  refine ⟨?_,?_,fun _ hv => all_at_once hh hb hn hz hv⟩
  · rw [←ideal_exact hh hb hn hz]
    exact defect _
  · intro x
    obtain ⟨b,hb⟩ := all_residues h n x
    exact ⟨row _ b,by rw [opposite_space]; exact constant_row _ _,hb⟩

theorem critical (hh : 0 < h) (hb : below h n) (hn : 0 < n) :
    (∀ a : ℤ[X], (∀ (ι : Type) [Fintype ι] (u : ι → ℤ[X]),
      a ∈ multipliers (relations u (law h)) (n+1)) ↔ a ∈ congruent h n) ∧
    ∃ w : Fin (n+1) → ℤ[X], ∀ b : Fin (n+1) → ℤ[X],
      measured h n (fun i => w i + (h:ℤ[X])^2*b i) := by
  obtain ⟨w,hw⟩ := tune hh hn
  exact ⟨fun a => (exact_multiplier hh hb hn a).trans (common_iff hh hn a),
    w,fun b => read_all hh hb hn (adjust hn hw b)⟩

end
end LocalArity
