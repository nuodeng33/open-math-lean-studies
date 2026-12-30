module

public import LogRank.LayersAll
public import LogRank.RigidPrice

/-! A table reaching the worst first price at an interior level has a short explicit protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
open LogRank.Halo
variable {X Y I J : Type} {n d r k : ℕ} {f : X → Y → Bool}
variable {U V : Submodule ℝ (X → ℝ)}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem extremal_protocol (f : X → Y → Bool)
    (hr : (commMatrix f).rank ≤ r) (hd : 1 ≤ d) (hlt : d < r)
    (hc : ∀ a, viable f d a → rate r d ≤ a) :
    Fintype.card (Set.range (Function.swap f)) ≤ r + 1 ∧
      Computes f (Nat.clog 2 (r+1) + 1) := by
  have hp : 0 < (finrank ℝ (degree f d) : ℝ) := by exact_mod_cast degree_pos f d
  have hu : 0 < (volume r d : ℝ) := by exact_mod_cast volume_pos r d
  have hh := hc ((finrank ℝ (degree f (d+1)):ℝ) / finrank ℝ (degree f d))
    (support (degree_cover f d) (degree_pos f d)
      (le_of_eq (div_mul_cancel₀ _ hp.ne').symm))
  unfold rate at hh
  rw [div_le_div_iff₀ hu hp, mul_comm (volume r (d+1) : ℝ)] at hh
  have hl : finrank ℝ (degree f (d+1)) * volume r d =
      finrank ℝ (degree f d) * volume r (d+1) :=
    le_antisymm (degree_ratio (Nat.succ_pos r)
      ((Paths.signed_rank f).trans (Nat.succ_le_succ hr)) d) (by exact_mod_cast hh)
  exact ⟨rigid_columns hr hd hlt hl,rigid_protocol hr hd hlt hl⟩

theorem hard_discount (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r)
    (hd : 1 ≤ d) (hlt : d < r) (hh : ¬ Computes f (Nat.clog 2 (r+1)+1)) :
    ∃ a, a < rate r d ∧ viable f d a := by
  by_contra! hn
  exact hh (extremal_protocol f hr hd hlt (fun a h => le_of_not_gt fun ha => hn a ha h)).2

end LogRank.Layers
