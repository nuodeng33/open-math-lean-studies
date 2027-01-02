module

public import LogRank.VirgaBare

/-! The old filter is squared, while the supplementary filter enters the test only to the first power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Virga

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u g : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j}

variable {U V : Op Z h} {R S D : ℝ}

theorem range_root (hc : central u) (hj : j ≤ N₀)
    (hz : (n:ℝ)*a^2 ≤ b^2) (hs : Shrink (slab atom z a) (S^2)⁻¹ V) :
    ∃ H : Op Z h, V = H*Hᵀ ∧ center Z h * H = H := by
  obtain ⟨C,he,_⟩ := Nimbus.cost_slab hj z hz
  obtain ⟨H,hH,hv⟩ := Angle.root_exists (shrink_pos hs)
  have hh : V = H*Hᵀ := by rw [Angle.sym hH,hv]
  obtain ⟨_,B,_,hb⟩ := AdjoinPlus.dominated (H := H) hs
    (by rw [← hh,sub_self]; exact PosSemidef.zero)
  refine ⟨H,hh,?_⟩
  rw [hb,he,← Matrix.mul_assoc,Matrix.mul_smul,← Matrix.mul_assoc,center_kernel hc]

theorem joint_price (hu : Jade.Target P ε u) (hj : j ≤ N₀)
    (hw : ∀ s, 1 ≤ s → s ≤ h → Fold.Screen K d s ρ ε δ α g u P)
    {τ : T → ℝ} (hz : Selected u g P α ε N₀ j t (b^2) τ old F z a)
    (hr : Shrink (kernel u) (R^2)⁻¹ U) (hs : Shrink (slab atom z a) (S^2)⁻¹ V)
    (hd : 0 ≤ D)
    (ht : ∀ i, 1 ≤ i → i ≤ h →
      AdjoinPlus.price K d h i ρ ε δ R S (b^2*8) (remainder h j ε b) ≤ D) :
    Mica.score h 0 (physicalPacket (√(h:ℝ)*α) (concat g g)) (U*Uᵀ+V) ≤ exp h * D := by
  obtain ⟨H,he,hH⟩ := range_root hu.symm hj hz.cap hs
  have h₀ : (U*Uᵀ-U*Uᵀ).PosSemidef := by rw [sub_self]; exact PosSemidef.zero
  have h₁ : (V-H*Hᵀ).PosSemidef := by rw [← he,sub_self]; exact PosSemidef.zero
  have hc : center Z h * U = U := by
    obtain ⟨_,B,hb,_⟩ := AdjoinPlus.original hr h₀
    rw [hb,← Matrix.mul_assoc,center_kernel hu.symm]
  rw [he]
  apply double_packet _ _ hc hH _ hd
  intro i hi hl
  exact (AdjoinPlus.ordered hr hs h₀ h₁ hu (hw i hi hl) hz.empty_row
    hz.trace hz.admissible).trans (ht i hi hl)

end LogRank.Virga
