module

public import LogRank.FacetFlowCommon
public import LogRank.TaperFlow

/-! Retain labels paying for a marginal whose removed second moment is large. -/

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

open TemperFlow

variable {C : Matrix H H ℝ} {P : Matrix H H ℝ}

theorem heat_cost {D : Matrix H H ℝ} (h : Contractive D)
    (hc : Contractive C) (hm : ∀ i ∈ V, Angle.mass (M i) = 1) :
    ∀ i ∈ V, Angle.mass (D * Cᵀ * M i) ≤ 1 := by
  intro j hj
  rw [Matrix.mul_assoc]
  exact (Jet.adv_mass_left h _).trans ((Jet.adv_mass_left hc.trans _).trans_eq (hm _ hj))

theorem heat_eq (V : Finset Y) (C P : Matrix H H ℝ) (M : Y → Matrix H (Fin n) ℝ) :
    loss P (family V C M) = avg V (fun i => Angle.mass (P * Cᵀ * M i)) := by
  rw [loss,average V]
  simp only [family,Matrix.mul_assoc]

theorem hot (hK : 10^10 ≤ K) (h : Tail K U x) (hs : V ⊆ U) (hv : V.Nonempty)
    (hl : log ((U.card:ℝ)/V.card) ≤ (K:ℝ)^50000) (hc : Contractive C)
    (hm : ∀ i ∈ V, Angle.mass (M i) = 1)
    (hp : Trim K (family V C M) P) (hh : 1 / (K:ℝ)^12000 < loss P (family V C M)) :
    ∃ W ⊆ V, W.Nonempty ∧ log ((V.card:ℝ)/W.card) ≤ (K:ℝ)^13000 ∧
      ∃ u : ℝ, 1 / (K:ℝ)^12000 < u ∧ u ≤ 1 ∧ ∀ i ∈ W,
        u / 2 ≤ Angle.mass (P * Cᵀ * M i) ∧ test P (x i) ≤ 5*u / (K:ℝ)^4 := by
  have he := hp.small
  rw [heat_eq] at hh he
  have hu := heat_cost hp.short hc hm
  obtain ⟨W,hw,hn,hcost,hgood⟩ := TaperFlow.push hK h hs hv hl hp.short hu hh he
  exact ⟨W,hw,hn,hcost,_,hh,avg_le hv hu,hgood⟩

end LogRank.FacetFlow
