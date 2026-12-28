module

public import LogRank.KernelFrame

/-! From exact fits at any two positive scales to coupled Gram
matrices. The representatives may be singular. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def bill (z : X → Z → ℝ) (t : ℝ) (A : X → Matrix X I ℝ) (x : X) :=
  (A x)ᵀ * kernel t z * A x

def price (p : X → ℝ) (M : X → Matrix I I ℝ) := ∑ x, p x * (M x).trace

variable {F : Matrix X I ℝ} {S₀ S₁ : X → Matrix X I ℝ}

omit [Fintype I] in
theorem Fit.unique_bill (ht : 0 ≤ t) (h : Fit z t F S₀) (h' : Fit z t F S₁) :
    bill z t S₀ = bill z t S₁ := by
  funext x
  have he : kernel t z * S₀ x = kernel t z * S₁ x := by
    ext i j; rw [h,h']
  have ht' := congrArg Matrix.transpose he
  rw [transpose_mul,transpose_mul,sym (kernel_pos ht z)] at ht'
  rw [bill,bill,ht',Matrix.mul_assoc,he,Matrix.mul_assoc]

omit [Fintype I] in
theorem Fit.bill_psd (ht : 0 ≤ t) (_h : Fit z t F S₀) (x) :
    (bill z t S₀ x).PosSemidef := by
  simpa only [bill,conjTranspose_eq_transpose_of_trivial] using
    (kernel_pos ht z).conjTranspose_mul_mul_same (S₀ x)

omit [Fintype I] in
theorem frames (hb : 0 ≤ b) (hab : b < a)
    (hs : Fit z b F S₀) (ht : Fit z a F S₁) :
    ∃ U V : X → Matrix (X × ((X × X) ⊕ X)) I ℝ,
    Match (kernel (delta a b) z) U V ∧
      (∀ x, (U x)ᵀ * U x = bill z b S₀ x) ∧
      (∀ x, (V x)ᵀ * V x = bill z a S₁ x) := by
  obtain ⟨W,hw⟩ := rep_pos (kernel_pos hb z)
  obtain ⟨R,hr⟩ := rep_pos (kernel_pos (sub_nonneg.mpr hab.le) (tags a b z))
  let U x := frame W R (same x) * S₀ x
  let V x := frame W R (move x) * S₁ x
  have hv (x) : (V x)ᵀ * V x = bill z a S₁ x := by
    unfold V
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (frame _ _ _)ᵀ,
      move_gram hw hr,bill,Matrix.mul_assoc]
  refine ⟨U,V,?_,?_,hv⟩
  · intro x y
    rw [hv y]
    unfold V U
    rw [← Matrix.mul_assoc,left_frame hb hab hw hr hs ht,
      Matrix.smul_mul,bill]
  · intro x
    unfold U
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (frame _ _ _)ᵀ,
      same_gram hw hr,bill,Matrix.mul_assoc]

def transfer (L : Matrix X X ℝ) (M : X → Matrix I I ℝ) (x : X) :=
  ∑ y, (L x y)^2 • M y

def tiltBill (p : X → ℝ) (L : Matrix X X ℝ) (D M : X → Matrix I I ℝ) :=
  ∑ x, (D x * (p x • M x - transfer L M x)).trace

theorem transport {L : Matrix X X ℝ} (hb : 0 ≤ b) (hab : b < a)
    (hs : Fit z b F S₀) (ht : Fit z a F S₁)
    (hp : ∀ x, 0 ≤ p x) (hl : L.PosSemidef)
    (he : L * L = squareAt p (kernel (delta a b) z))
    (D : X → Matrix I I ℝ) (hd : ∀ x, short (D x)) :
    tiltBill p L D (bill z a S₁)^2 ≤
      9 * (price p (bill z a S₁) * (price p (bill z b S₀) - price p (bill z a S₁))) := by
  classical
  obtain ⟨U,V,h,hu,hv⟩ := frames hb hab hs ht
  have hh := h.test hp (fun _ => g_diag _ _) hl he D hd
  simpa only [expected,size,hv,hu,tiltBill,price,transfer] using hh

end LogRank.Angle
