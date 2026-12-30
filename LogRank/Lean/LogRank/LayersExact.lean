module

public import LogRank.LayersPrice
public import LogRank.LayersSharp

/-! Exact worst-case price at a given degree, with a witness of the prescribed ordinary bit rank. -/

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

def every (r d : ℕ) (a : ℝ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
    (commMatrix f).rank ≤ r → viable f d a

theorem threshold (r d : ℕ) (a : ℝ) :
    every r d a ↔ rate r d ≤ a := by
  constructor
  · intro h
    obtain ⟨E,O,hj,_,ho,he,hp⟩ := h (cubeTable r) (cube_rank r).le
    exact (div_le_iff₀ (by exact_mod_cast volume_pos r d : (0:ℝ) < volume r d)).mpr
      (cube_lower hj ho he hp)
  intro ha X Y _ _ _ _ f hr
  exact at_rate f hr ha

theorem saturates (r d : ℕ) :
    (commMatrix (cubeTable r)).rank = r ∧ ∀ a : ℝ,
      viable (cubeTable r) d a ↔ rate r d ≤ a := by
  refine ⟨cube_rank r,fun a => ⟨?_,fun h => (threshold r d a).mpr h _ (cube_rank r).le⟩⟩
  rintro ⟨E,O,hj,_,ho,he,hp⟩
  exact (div_le_iff₀ (by exact_mod_cast volume_pos r d : (0:ℝ) < volume r d)).mpr
    (cube_lower hj ho he hp)

end LogRank.Layers
