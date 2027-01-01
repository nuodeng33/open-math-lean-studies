module

public import LogRank.FacetFlowFiber
public import LogRank.TemperFlow
public import LogRank.Pulse

/-! Independent scores on a restricted label type and the size of each transformed frame. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {K e : ℕ} {x : Y → H → ℝ} {y : Y → L → ℝ}
    {z : Y → Z → ℝ} {Q F : Matrix Z (H × L) ℝ}

open HalveFlow PaneFlow

variable {p q : Pair H L} {i : Y}

variable {d g n : ℕ} {M : Y → Matrix H (Fin n) ℝ} {N : Y → Matrix L (Fin n) ℝ}
    {r : Y → ℝ}

theorem average (V : Finset Y) (f : Y → ℝ) :
    avg V f = avg univ (fun j : V => f j) := by
  unfold avg
  rw [card_univ,Fintype.card_coe,← sum_attach V,attach_eq_univ]

def family (V : Finset Y) (C : Matrix H H ℝ) (M : Y → Matrix H (Fin n) ℝ) :=
  fun j : V => Cᵀ * M j

theorem family_score (V : Finset Y) (Q : Matrix Z (H × L) ℝ)
    (C : Matrix H H ℝ) (D : Matrix L L ℝ) (M : Y → Matrix H (Fin n) ℝ)
    (N : Y → Matrix L (Fin n) ℝ) :
    avg V (fun i => avg V (fun j => test Q (flat (Cᵀ * M i * (Dᵀ * N j)ᵀ)))) =
      Graft.Score Q (family V C M) (family V D N) := by
  rw [average]
  exact avg_congr fun i _ => average _ _

theorem cost_steps (hk : 2 ≤ k) {i j l : ℕ} (hi : i < l) (hj : j < l) :
    k^i + k^j ≤ k^l := by
  have h1 : 1 ≤ k := by linarith
  calc
    _ ≤ k^(max i j) + k^(max i j) := by gcongr <;> omega
    _ = 2 * k^(max i j) := by ring
    _ ≤ _ := boost h1 hk (by omega)

theorem family_mass {C : Matrix H H ℝ} (hc : Contractive C)
    (h : ∀ i ∈ V, Angle.mass (M i) = 1) (j : V) :
    Angle.mass (family V C M j) ≤ 1 :=
  (Jet.adv_mass_left hc.trans _).trans_eq (h _ j.2)

theorem family_thin {C : Matrix H H ℝ} (hc : Contractive C)
    (h : ∀ i ∈ V, opLE (M i) (2 / √(n:ℝ))) :
    Graft.Thin (family V C M) := by
  intro j v
  rw [family,test,← mulVec_mulVec]
  refine (hc.trans _).trans ((h _ j.2 v).trans_eq ?_)
  rw [div_pow,sq_sqrt (Nat.cast_nonneg _)]
  norm_num

end LogRank.FacetFlow
