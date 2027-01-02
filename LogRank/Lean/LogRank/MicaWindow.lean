module

public import LogRank.MicaSelect

/-! Use a common time schedule to price the residual derivative and all measurements of the enlarged kernel. -/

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

def remainder (h j : ℕ) (ε b : ℝ) :=
  b * (weightOf h j ε * (4:ℝ)^h)

theorem Selected.admissible {z : Fin n → Ray u N j}
    (hs : Selected u g P α ε N j ξ (b^2) τ old F z a) :
    Cost (down Z h * slab atom z a - P * (down Z h * slab atom z a))
      ((remainder h j ε b)^2) := by
  rw [remainder,mul_pow,mul_pow]
  exact hs.defect

theorem Selected.fast {z : Fin n → Ray u N j}
    (hs : Selected u g P α ε N j ξ R τ old F z a) (hr : 0 < R)
    (i : T) {x : ℝ} (hx : x^2 * τ i = R) (w : Key Z h → ℝ)
    (hw : en w ≤ 1) (he : Arc.G u N j *ᵥ w = w) :
    let p := physicalPacket (√(h:ℝ)*α) g
    x^2 * Mica.response h p (old i + F i) (w - F i *ᵥ w) ≤
      4 * budget T h ξ * score h ξ p (old i + F i) := by
  intro p
  apply le_of_mul_le_mul_left _ hr
  have hm : (4 * budget T h ξ * τ i * score h ξ p (old i + F i)) * x^2 =
      R * (4 * budget T h ξ * score h ξ p (old i + F i)) := by
    rw [← hx]
    ring
  apply le_trans _ hm.le
  rw [← mul_assoc, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hs.unresolved i w hw he) (sq_nonneg _)

def Tunable (K d : ℕ) (ρ ε δ α : ℝ) (g u : Key Z h → ℝ) (P : Op Z h) : Prop :=
  ∀ (T : Type) [Fintype T] (N j : ℕ) (ξ b : ℝ) (τ : T → ℝ) (old : T → Op Z h),
    j ≤ N → 0 < ξ → ξ ≤ 1 → 0 < b → (∀ i, 0 < τ i) → Fixed old →
    ∃ (n : ℕ) (z : Fin n → Ray u N j) (a : ℝ) (F : T → Op Z h),
      Selected u g P α ε N j ξ (b^2) τ old F z a ∧
      ∀ R : ℝ, 0 < R → ∃ D, Flint.Joint (kernel u) (slab atom z a) R D ∧
        ∀ s, 1 ≤ s → s ≤ h →
          α^(2*s) * en (read (down Z h * D) (concat g g) s) ≤
            Flint.price K d h s ρ ε δ R (b^2*8) (remainder h j ε b)

theorem tune (ht : Jade.Target P ε u) (hf : en (dilate ((h:ℝ)*α) g) ≤ 1)
    (ha : 1 ≤ α) (hw : Flint.EveryFilter K d ρ ε δ α g u P) :
    Tunable K d ρ ε δ α g u P := by
  intro J _ N j ξ b τ old hj hx he _ hτ ho
  obtain ⟨n,z,a,F,hs⟩ := select ht hf ha hj hx he (sq_nonneg b) hτ ho
  exact ⟨n,z,a,F,hs,fun R hr =>
    hw _ _ R _ _ hr hs.empty_row hs.trace hs.admissible⟩

end LogRank.Mica
