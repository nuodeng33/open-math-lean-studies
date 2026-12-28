module

public import LogRank.CrossFrame

/-! Choose the retained set and its probe frame before either later operator. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z]
  {A : Y → Matrix H I ℝ} {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {t : ℝ}


structure Prepared (K : ℝ) (A : Y → Matrix H I ℝ) (U : Finset Y) (R : Matrix H H ℝ) : Prop where
  scale : 1 < K
  regular : Regular K (fun i => flat (A i)) U
  frame : ProbeFrame A U R

variable {R : Matrix H H ℝ}

theorem Prepared.nonempty (h : Prepared K A U R) : U.Nonempty := h.regular.1

theorem Prepared.cross (h : Prepared K A U R)
    (ht : 0 < t) (hQ : Contractive Q) (hS : Contractive S)
    {b : Y → Z → ℝ} (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (he : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ K⁻¹) :
    U.card ≤ 2 * (small U A S t).card ∨
      ∃ V ⊆ U, U.card ≤ 2 * V.card ∧ Nonempty (CrossWitness Q K t V) := by
  apply h.regular.cross h.scale ht hQ hS hb he
  intro w hw
  rw [← h.frame.measured Q w]
  exact hp w hw

theorem flat_mass (M : Matrix H I ℝ) :
    flat M ⬝ᵥ flat M = Angle.mass M := by
  simp only [flat,dotProduct,Fintype.sum_prod_type,Angle.mass_sum,sq]

theorem prepare_cross (hK : 1 < K) (hT : T.Nonempty) (ha : ∀ i, Angle.mass (A i) ≤ 1) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ,
      log ((T.card:ℝ) / U.card) ≤ K * log ((Fintype.card H:ℝ) * Fintype.card I + 1)
      ∧ Prepared K A U R := by
  obtain ⟨U,hs,hc,h⟩ := sample_regular (w := fun i => flat (A i)) hK hT
    (fun i => (flat_mass (A i)).trans_le (ha i))
  obtain ⟨R,hr⟩ := frame_for h.1 ha
  rw [Fintype.card_prod,Nat.cast_mul] at hc
  exact ⟨U,hs,R,hc,hK,h,hr⟩

end LogRank.Moment
