module

public import LogRank.RiverNeeded

/-! A relative error scale for every common linear interaction, with no output rank bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.River

open Finset Real
open scoped Classical
open Matrix Moment Angle Compression Equinox
variable {X Y H J Z W : Type} [Fintype H] [Fintype J] [Fintype Z] [Fintype W]
  {f : X → Y → Bool} {U : Finset X} {T : Finset Y}
  {x : X → H → ℝ} {y : Y → H → ℝ} {L c a b ε η : ℝ}
  {m n k r : ℕ}


variable {d : ℕ}

def level (x : X → H → ℝ) (m : ℕ) (i : X) := lifted x (half x) m i

def read (D : Matrix (Canopy.Deck H H m) (Canopy.Deck H H m) ℝ)
    (x : X → H → ℝ) (y : Y → H → ℝ) (i : X) (j : Y) :=
  (D *ᵥ level x m i) ⬝ᵥ level y m j

theorem relative [Fintype Y] (hf : (LogRankConjecture.commMatrix f).rank ≤ r)
    (h : Tied f L U T x y) (hd : 1 ≤ d) (hl : 2 ≤ L) (hp : needed r d m ≤ L)
    (hv : (d:ℝ) ≤ Equinox.norm f U T)
    {D : Matrix (Canopy.Deck H H m) (Canopy.Deck H H m) ℝ} (hD : Contractive D) :
    Moment.avg U (fun i => Moment.avg T (fun j => (read D x y i j)^2)) ≤
      2 * ((Equinox.norm f U T)⁻¹)^2 / (d:ℝ)^(2*m) := by
  have hc := norm_pos f h.row h.col
  have hh : (Equinox.norm f U T)⁻¹ ≤ 1/(d:ℝ) := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) hv
  have he := price_error hd hp hc (norm_bound hf h.row h.col)
  apply (all_orders h hl (by positivity) hh hD).trans
  unfold price
  apply (add_le_add le_rfl he).trans_eq
  rw [pow_mul,div_pow,one_pow,div_pow,one_pow]
  ring

end LogRank.River
