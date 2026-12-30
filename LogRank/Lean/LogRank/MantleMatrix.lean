module

public import LogRank.MantleWeights
public import LogRank.IsometricProbe
public import LogRank.CrossNorm

/-! Right composition of a Gaussian fit and linearity of the two prices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mantle

open Finset Matrix Angle

variable {I X Z : Type} [Fintype I] [Fintype X] [Fintype Z]
  {z : X → Z → ℝ} {t : ℝ} {F : Matrix X I ℝ} {A : X → Matrix X I ℝ}

theorem fit_mul (ha : Fit z t F A) (D : Matrix I I ℝ) :
    Fit z t (F * D) (fun x => A x * D) := by
  intro x i j
  rw [← Matrix.mul_assoc,Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply,Finset.mul_sum]
  exact sum_congr rfl fun k _ => by rw [ha x i k,mul_assoc]

theorem bill_mul (z : X → Z → ℝ) (t : ℝ) (A : X → Matrix X I ℝ) (D : Matrix I I ℝ) :
    bill z t (fun x => A x * D) = fun x => Dᵀ * bill z t A x * D := by
  funext x
  simp only [bill,transpose_mul,Matrix.mul_assoc]

theorem trace_short {M D : Matrix I I ℝ} (hm : M.PosSemidef) (hd : short D) :
    (Dᵀ * M * D).trace ≤ M.trace := by
  obtain ⟨W,hw⟩ := rep_pos hm
  have hc : Moment.Contractive D := hd
  have h := hc.trans.mass Wᵀ
  unfold Angle.mass at h
  rw [transpose_mul,transpose_transpose,transpose_transpose,← Matrix.mul_assoc,
    Matrix.mul_assoc Dᵀ Wᵀ W,show Wᵀ * W = M from hw] at h
  exact h

variable {p : X → ℝ} {L : Matrix X X ℝ}
  {Q M N : X → Matrix I I ℝ}

theorem fee_range (hp : Paths.Mass p) {D : Matrix I I ℝ} (hd : short D)
    (hm : ∀ x, (M x).PosSemidef) {a : ℝ} (ha : ∀ x, (M x).trace ≤ a) :
    0 ≤ price p (fun x => Dᵀ * M x * D) ∧
      price p (fun x => Dᵀ * M x * D) ≤ a := by
  constructor
  · apply sum_nonneg
    intro x _
    have hs : (Dᵀ * M x * D).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (hm x).conjTranspose_mul_mul_same D
    exact mul_nonneg (hp.1 x) hs.trace_nonneg
  calc
    _ ≤ ∑ x, p x * a := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left ((trace_short (hm x) hd).trans (ha x)) (hp.1 x)
    _ = a := by rw [← Finset.sum_mul,hp.2,one_mul]

def blend (l : ℕ) (B : ℕ → X → Matrix I I ℝ) (x : X) : Matrix I I ℝ :=
  ∑ j ∈ range l, ratio^j • B j x

omit [Fintype X] in
theorem blend_mul (l : ℕ) (B : ℕ → X → Matrix I I ℝ) (D : Matrix I I ℝ) :
    (fun x => Dᵀ * blend l B x * D) =
      blend l (fun j x => Dᵀ * B j x * D) := by
  funext x
  simp only [blend,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem blend_price (l : ℕ) (B : ℕ → X → Matrix I I ℝ) :
    price p (blend l B) = ∑ j ∈ range l, ratio^j * price p (B j) := by
  simp only [price,blend,Matrix.trace_sum,trace_smul,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring

omit [Fintype I] in
theorem blend_transfer (l : ℕ) (B : ℕ → X → Matrix I I ℝ) (x : X) :
    transfer L (blend l B) x = ∑ j ∈ range l, ratio^j • transfer L (B j) x := by
  simp only [transfer,blend,Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => smul_comm _ _ _

theorem blend_tilt (l : ℕ) (B : ℕ → X → Matrix I I ℝ) :
    tiltBill p L Q (blend l B) = ∑ j ∈ range l, ratio^j * tiltBill p L Q (B j) := by
  unfold tiltBill
  simp only [blend_transfer,blend,Finset.smul_sum,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_sub_distrib,Matrix.mul_sum,Matrix.trace_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_comm (p x),← smul_sub,Matrix.mul_smul,trace_smul,smul_eq_mul]

omit [Fintype X] in
theorem blend_value (l : ℕ) (B : ℕ → X → Matrix I I ℝ) (x : X) (v : I → ℝ) :
    v ⬝ᵥ blend l B x *ᵥ v = ∑ j ∈ range l, ratio^j * (v ⬝ᵥ B j x *ᵥ v) := by
  simp only [blend,Matrix.sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul,smul_eq_mul]

end LogRank.Mantle
