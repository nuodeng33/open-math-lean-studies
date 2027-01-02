module

public import LogRank.MicaWindow
public import LogRank.Adjoin

/-! One supplementary spectrum works simultaneously for the directional derivative and the full two-copy square observation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N j : ℕ}
    {u g : Key Z h → ℝ} {P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {r a b R ρ ε δ α μ η ξ : ℝ} {τ : T → ℝ} {old F : T → Op Z h}

def ridge (R : T → ℝ) (i : T) := ((R i)^2)⁻¹

def Paired (K d : ℕ) (ρ ε δ α : ℝ) (g u : Key Z h → ℝ) (P : Op Z h) : Prop :=
  ∀ (T : Type) [Fintype T] (R₀ : T → ℝ), (∀ i, 0 < R₀ i) →
    ∃ old : T → Op Z h, Fits (kernel u) (ridge R₀) old ∧
      ∀ (N j : ℕ) (ξ b : ℝ) (R₁ : T → ℝ), j ≤ N → 0 < ξ → ξ ≤ 1 → 0 < b →
      (∀ i, 0 < R₁ i) →
      ∃ (n : ℕ) (z : Fin n → Ray u N j) (a : ℝ) (F : T → Op Z h),
        Selected u g P α ε N j ξ (b^2) (ridge R₁) old F z a ∧
        (∀ i (w : Key Z h → ℝ), en w ≤ 1 → Arc.G u N j *ᵥ w = w →
          let p := physicalPacket (√(h:ℝ)*α) g
          (b * R₁ i)^2 * response h p (old i + F i) (w - F i *ᵥ w) ≤
            4 * budget T h ξ * score h ξ p (old i + F i)) ∧
        ∀ i s, 1 ≤ s → s ≤ h →
          α^(2*s) * en (read (fromCols (down Z h * old i) (down Z h * F i))
            (concat g g) s) ≤
          Adjoin.price K d h s ρ ε δ (R₀ i) (R₁ i) (b^2*8) (remainder h j ε b)

theorem pair (ht : Jade.Target P ε u) (hf : en (dilate ((h:ℝ)*α) g) ≤ 1)
    (ha : 1 ≤ α) (hw : ∀ s, 1 ≤ s → s ≤ h → Fold.Screen K d s ρ ε δ α g u P) :
    Paired K d ρ ε δ α g u P := by
  intro J _ R₀ h₀
  have hq (i) : 0 < ridge R₀ i := inv_pos.mpr (sq_pos_of_pos (h₀ i))
  obtain ⟨old,ho⟩ := filters (kernel u) hq
  refine ⟨old,ho,?_⟩
  intro N j ξ b R₁ hj hx he hb h₁
  have hq' (i) : 0 < ridge R₁ i := inv_pos.mpr (sq_pos_of_pos (h₁ i))
  obtain ⟨n,z,a,F,hs⟩ := select ht hf ha hj hx he (sq_nonneg b) hq' ho.fixed
  refine ⟨n,z,a,F,hs,?_,?_⟩
  · intro i w hv hg
    have ht' : (b * R₁ i)^2 * ridge R₁ i = b^2 := by
      rw [ridge,mul_pow,mul_assoc,mul_inv_cancel₀ (sq_pos_of_pos (h₁ _)).ne',mul_one]
    exact hs.fast (sq_pos_of_pos hb) i ht' w hv hg
  intro i s h₁' h₂'
  exact Adjoin.observe (ho i) (hs.filters i) ht (hw s h₁' h₂') hs.empty_row hs.trace hs.admissible

end LogRank.Mica
