module

public import LogRank.GaussianCopies

/-! A single symmetric coupling for every common compression of the
tensor Grams. Its marginal is the given prior, including zero atoms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {F : Matrix X I ℝ} {S₀ S₁ : X → Matrix X I ℝ} {L : Matrix X X ℝ}

def Bridge (p : X → ℝ) (t : ℝ) (z : X → Z → ℝ) (L : Matrix X X ℝ) :=
  L.PosSemidef ∧ L * L = squareAt p (kernel t z)

theorem bridge (ht : 0 ≤ t) (z : X → Z → ℝ) (p : X → ℝ) : ∃ L, Bridge p t z L := by
  classical
  obtain ⟨L,h,h'⟩ := root_exists (square_positive p (kernel_pos ht z))
  exact ⟨L,h,h'⟩

theorem Bridge.rows (h : Bridge p t z L) (hp : ∀ x, 0 ≤ p x) (x) :
    ∑ y, (L x y)^2 = p x := by
  have hh : L*Lᵀ = squareAt p (kernel t z) := by rw [sym h.1,h.2]
  simpa only [Matrix.mul_apply,transpose_apply,← sq] using
    (congrFun (congrFun hh x) x).trans (square_at _ _ hp (fun _ => g_diag _ _) x)

theorem Bridge.cols (h : Bridge p t z L) (hp : ∀ x, 0 ≤ p x) (y) :
    ∑ x, (L x y)^2 = p y := by
  have hh : Lᵀ*L = squareAt p (kernel t z) := by rw [sym h.1,h.2]
  simpa only [Matrix.mul_apply,transpose_apply,← sq] using
    (congrFun (congrFun hh y) y).trans (square_at _ _ hp (fun _ => g_diag _ _) y)

theorem Bridge.test {d : ℕ} (h : Bridge p (d*delta a b) z L)
    (hb : 0 ≤ b) (hab : b < a) (hp : ∀ x, 0 ≤ p x)
    (hs : Fit z b F S₀) (ht : Fit z a F S₁) (T : Matrix (Fin d → I) Y ℝ)
    (D : X → Matrix Y Y ℝ) (hd : ∀ x, short (D x)) :
    let B := testAt T (bill z a S₁)
    tiltBill p L D B ^ 2 ≤ 9 * (price p B * (price p (testAt T (bill z b S₀)) - price p B)) := by
  classical
  obtain ⟨U,V,hh,hu,hv⟩ := frames hb hab hs ht
  have hm := hh.view T
  rw [k_power] at hm
  have h' := hm.test hp (fun _ => g_diag _ _) h.1 h.2 D hd
  simpa only [tiltBill,transfer,price,testAt,expected,size,view_mul,hv,hu] using h'

end LogRank.Angle
