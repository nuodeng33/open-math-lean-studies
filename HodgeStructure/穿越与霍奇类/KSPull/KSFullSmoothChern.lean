import KSFullSmoothBar

namespace KSSmooth
open Complex KSSeed
open scoped Matrix ContDiff
noncomputable section

def response (g : Pair → R2) (u x : Pair) := (g x)⁻¹ * anti g x u
def skewPart (X : R2) := (2:ℂ)⁻¹ • (X-Xᴴ)
def chern (g : Pair → R2) (u x : Pair) := skewPart (response g u x)

def mix (A : Pair → Pair → R2) (v x : Pair) := A v x + I • A (I • v) x

theorem half : star ((2:ℂ)⁻¹) = (2:ℂ)⁻¹ := by
  rw [star_inv₀,star_ofNat]

theorem isSkew (X : R2) : (skewPart X)ᴴ = -skewPart X := by
  rw [skewPart,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose,half,←smul_neg,neg_sub]

theorem moves (X : R2) : skewPart X + I • skewPart (-I • X) = X := by
  rw [skewPart,skewPart,Matrix.conjTranspose_smul,star_neg,Complex.star_def,Complex.conj_I,
    neg_neg,smul_comm I,smul_sub I,smul_smul I,smul_smul I,mul_neg,I_mul_I,
    neg_neg,one_smul,neg_one_smul,←smul_add]
  rw [show X-Xᴴ+(X- -Xᴴ) = (2:ℂ) • X by rw [two_smul];abel]
  exact inv_smul_smul₀ two_ne_zero _

theorem extracts {X Y : R2} (a : Xᴴ = -X) (b : Yᴴ = -Y) :
    skewPart (X+I • Y) = X := by
  rw [skewPart,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
       a,b,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg,
       add_sub_add_right_eq_sub,sub_neg_eq_add,←two_smul ℂ X]
  exact inv_smul_smul₀ two_ne_zero _

theorem responseMix (g : Pair → R2) (v x : Pair) : mix (chern g) v x = response g v x := by
  rw [mix,chern,chern,response,response,diffI,mul_smul_comm,moves]

theorem compatibleFrame (g : Pair → R2) (h : ∀ x, IsUnit (g x)) (v x : Pair) :
    g x * mix (chern g) v x = anti g x v := by
  rw [responseMix,response,←mul_assoc]
  have t := h x
  rw [Matrix.isUnit_iff_isUnit_det] at t
  rw [Matrix.mul_nonsing_inv _ t,one_mul]

theorem chernRegular (g : Pair → R2) (h : regular g) (k : ∀ x, IsUnit (g x)) (u : Pair) :
    regular (chern g u) := by
  have m : regular (response g u) := (h.inv k).mul (antiSmooth h u)
  exact (m.sub m.star).scale _

theorem responseAdd (g : Pair → R2) (x v w : Pair) :
    response g (v+w) x = response g v x + response g w x := by
  rw [response,response,response,anti,anti,anti,smul_add,diffAdd,diffAdd,smul_add]
  simp only [mul_add]
  abel

theorem responseScale (g : Pair → R2) (x v : Pair) (r : ℝ) :
    response g (r • v) x = r • response g v x := by
  have m (u : Pair) : diff g x (r • u) = r • diff g x u := by
    ext i j
    simp [diff]
  rw [response,response,anti,anti,smul_comm I r,m,m,smul_comm I,←smul_add,mul_smul_comm]

theorem chernAdd (g : Pair → R2) (x v w : Pair) :
    chern g (v+w) x = chern g v x+chern g w x := by
  rw [chern,chern,chern,responseAdd,skewPart,skewPart,skewPart,Matrix.conjTranspose_add,←smul_add]
  congr 1
  abel

theorem chernScale (g : Pair → R2) (x v : Pair) (r : ℝ) :
    chern g (r • v) x = r • chern g v x := by
  rw [chern,chern,responseScale,skewPart,skewPart,Matrix.conjTranspose_smul,
    star_trivial,←smul_sub,smul_comm]

end
end KSSmooth