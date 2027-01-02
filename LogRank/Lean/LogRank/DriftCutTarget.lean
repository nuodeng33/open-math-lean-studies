module

public import LogRank.DriftCutBand
public import LogRank.HaloFrame
public import LogRank.JetAdvCost
public import LogRank.PaneFlowRegular

/-! A prescribed matrix list can be replaced on the common left range by a list of bounded rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DriftCut

open Matrix Jet Moment
open scoped Classical
variable {H J Y : Type} [Fintype H] [Fintype J] {P : Matrix H H ℝ} {r : ℕ}

theorem compress (R : Y → Matrix H J ℝ) (hp : Pᵀ = P) (hi : P * P = P) :
    ∃ D : Y → Matrix H (Fin P.rank) ℝ,
      listRank (fun i => flat (D i)) ≤ P.rank^2 ∧
      ∀ i, D i * (D i)ᵀ = (P * R i) * (P * R i)ᵀ := by
  have pos : P.PosSemidef := hi ▸ Angle.psd_square hp
  obtain ⟨V,hV⟩ := Halo.frame pos
  have gram (i : Y) : ((Vᵀ * R i) * (Vᵀ * R i)ᵀ).PosSemidef := by
    simpa only [transpose_transpose] using HalveFlow.gram_psd (Vᵀ * R i)ᵀ
  choose B hB he using fun i => Angle.root_exists (gram i)
  refine ⟨fun i => V * B i, (listRank_matrix V B).trans ?_, ?_⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
      PaneFlow.list_bound (fun i => flat (B i))
  intro i
  calc
    _ = V * (B i * B i) * Vᵀ := by
      simp only [transpose_mul,Angle.sym (hB i),Matrix.mul_assoc]
    _ = (V * Vᵀ * R i) * (V * Vᵀ * R i)ᵀ := by
      simp only [he,transpose_mul,Matrix.mul_assoc]
    _ = _ := by rw [hV]

theorem target (R : Y → Matrix H J ℝ) (hp : Pᵀ = P) (hi : P * P = P)
    (hc : Contractive P) (hR : ∀ i, Angle.mass (R i) ≤ 1)
    (hr : P.rank^2 ≤ r) :
    ∃ D : Y → Matrix H (Fin P.rank) ℝ,
      (∀ i, Angle.mass (D i) ≤ 1) ∧ listRank (fun i => flat (D i)) ≤ r ∧
      ∀ i, D i * (D i)ᵀ = (P * R i) * (P * R i)ᵀ := by
  obtain ⟨D,hd,he⟩ := compress R hp hi
  refine ⟨D,?_,hd.trans hr,he⟩
  intro i
  rw [Angle.mass,he]
  exact (adv_mass_left hc (R i)).trans (hR i)

end LogRank.DriftCut
