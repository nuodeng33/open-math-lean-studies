module

public import LogRank.SlotMixSample

/-! A small average approximation error forces the centered covariance to be small. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMix

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t M : ℝ}

open SlotVariance SlotMove SlotTable
variable [Fintype D] [Fintype I] [Fintype T] [Nonempty T] [Nonempty D]
  {a : T → D → D → ℝ} {P : Matrix (Words m (T × D)) I ℝ}

structure Family (a : T → D → D → ℝ) : Prop where
  basis : ∀ p i j, a p i ⬝ᵥ a p j = if i = j then 1 else 0
  unbiased : ∀ p q, p ≠ q → ∀ i j, (a p i ⬝ᵥ a q j)^2 = 1 / (Fintype.card D : ℝ)

omit [Nonempty T] [Nonempty D] [Fintype T] in
theorem Family.unit (ha : Family a) (p : T) (i : D) : a p i ⬝ᵥ a p i = 1 := by
  rw [ha.basis,ite_eq_left rfl]

omit [Nonempty T] [Nonempty D] [Fintype T] in
theorem Family.rows (ha : Family a) (U : Type) (i : (T × D) × U) :
    rowsAt a U i ⬝ᵥ rowsAt a U i = 1 := ha.unit _ _

variable [Fintype U] [Nonempty U]

theorem Family.small {P : Matrix U I ℝ} (ha : Family a)
    (hp : ∀ i, P i ⬝ᵥ P i = 1) {e : T × D → U → U}
    {W V : T × D → Matrix I I ℝ} {R : Matrix I I ℝ}
    (hr : mass R = 1) (hw : ∀ z, (W z).PosSemidef)
    (he : ∀ z, W z * W z = density (P.submatrix (e z) id))
    (hv : ∀ z, (M • (1 : Matrix I I ℝ) - (V z)ᵀ * V z).PosSemidef)
    (hM : 0 ≤ M) (hs : M / √(Fintype.card T:ℝ) ≤ 1/8)
    (h : mean (fun z => mass (W z - V z * R)) ≤ 1/16384) :
    deviation (rowsAt a U) (samples P e) ≤ 1/4 := by
  have hx (z : T × D) : mass (W z) = 1 := by
    rw [mass,sym (hw z),he]
    exact density_trace (fun i => hp (e z i))
  have h₁ := SlotPerturb.bound a W (fun z => V z * R) ha.unit hx h
  have h₂ := (SlotVariance.price a V R ha.basis ha.unbiased hr hM hv).trans hs
  have ht (A B : Matrix (D × I) (D × I) ℝ) (h₁ : nuclear (A-B) ≤ 1/8)
      (h₂ : nuclear B ≤ 1/8) : nuclear A ≤ 1/4 := by
    have hy := nuclear_add (A-B) B
    rw [sub_add_cancel] at hy
    linarith only [hy,h₁,h₂]
  rw [deviation_eq a P e hw he]
  exact ht _ _ h₁ h₂

end LogRank.SlotMix
