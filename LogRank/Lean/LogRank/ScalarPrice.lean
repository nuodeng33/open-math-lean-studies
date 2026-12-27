module

public import LogRank.SignClipping

/-! Scalar sign tests are controlled by the one-sided rectangle
bound, with the full signed sum retained as a separate term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SignTest

open LogRank.Positive Finset
variable {X Y : Type} {w : X → Y → ℝ} {B : ℝ}

theorem shifted (a : X → ℝ) (b : Y → ℝ) (ha : ∀ x, |a x| ≤ 8) (hb : ∀ y, |b y| ≤ 8) :
    Cost (fun x y => (8+a x)*(8+b y)) 256 := by
  refine Cost.separable _ _ (fun x => by linarith [(abs_le.mp (ha x)).1])
    (fun y => by linarith [(abs_le.mp (hb y)).1]) (fun x y => ?_) (by norm_num)
  have hx := abs_le.mp (ha x)
  have hy := abs_le.mp (hb y)
  exact (mul_le_mul (by linarith : 8+a x ≤ 16) (by linarith : 8+b y ≤ 16)
    (by linarith) (by norm_num)).trans_eq (by norm_num)

def score (w Z : X → Y → ℝ) (S : Finset X) (T : Finset Y) :=
  box (Z*w) S T

theorem scalar (hB : 0 ≤ B) (hw : ∀ S T, box w S T ≤ B)
    (a : X → ℝ) (b : Y → ℝ) (ha : ∀ x, |a x| ≤ 8) (hb : ∀ y, |b y| ≤ 8)
    (S : Finset X) (T : Finset Y) :
    score w (fun x y => a x*b y) S T ≤ 64*(4*B-box w S T) := by
  have h := (shifted a b ha hb).add (shifted (-a) (-b)
    (by simpa using ha) (by simpa using hb))
  have he : (fun x y => (8+a x)*(8+b y))+(fun x y => (8+(-a) x)*(8+(-b) y)) =
      fun x y => 128+2*(a x*b y) := by
    funext x y
    simp only [Pi.neg_apply,Pi.add_apply]
    ring
  rw [he] at h
  have hs := h w B hB hw S T
  have ht : ((fun x y => 128+2*(a x*b y))*w) = (fun x y => 128*w x y)+
      (fun x y => 2*(((fun x y => a x*b y)*w) x y)) := by
    funext x y
    simp only [Pi.mul_apply,Pi.add_apply,add_mul,mul_assoc]
  rw [ht,box_add,Coupling.box_scale,Coupling.box_scale] at hs
  unfold score
  linarith

end LogRank.SignTest
