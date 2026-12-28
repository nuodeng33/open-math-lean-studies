import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Gershgorin
namespace Perturbed.Interval
structure Ball where
  c : ℚ
  r : ℚ
namespace Ball
def point (q : ℚ) : Ball := ⟨q,0⟩
def add (a b : Ball) : Ball := ⟨a.c+b.c,a.r+b.r⟩
def neg (a : Ball) : Ball := ⟨-a.c,a.r⟩
def sub (a b : Ball) : Ball := a.add b.neg
def mul (a b : Ball) : Ball := ⟨a.c*b.c, a.r*b.r + a.r*|b.c| + |a.c| *b.r⟩
def holds (a : Ball) (x : ℝ) : Prop := |x-(a.c:ℝ)| ≤ (a.r:ℝ)
def inside (a b : Ball) : Prop := |a.c-b.c| + a.r ≤ b.r
instance (a b : Ball) : Decidable (inside a b) := inferInstanceAs (Decidable (_ ≤ _))
theorem point_ok (q : ℚ) : (point q).holds q := by simp [holds,point]
theorem add_ok {a b : Ball} {x y : ℝ} (hx : a.holds x) (hy : b.holds y) : (a.add b).holds (x+y) := by
  unfold holds add at *
  push_cast
  rw [show x+y-((a.c:ℝ)+b.c)=(x-a.c)+(y-b.c) by ring]
  exact (abs_add_le ..).trans (add_le_add hx hy)
theorem neg_ok {a : Ball} {x : ℝ} (h : a.holds x) : a.neg.holds (-x) := by
  unfold holds neg at *
  push_cast
  rwa [show -x-(-(a.c:ℝ))= -(x-a.c) by ring,abs_neg]
theorem sub_ok {a b : Ball} {x y : ℝ} (hx : a.holds x) (hy : b.holds y) : (a.sub b).holds (x-y) := by
  simpa only [sub,sub_eq_add_neg] using add_ok hx (neg_ok hy)
theorem mul_ok {a b : Ball} {x y : ℝ} (hx : a.holds x) (hy : b.holds y) : (a.mul b).holds (x*y) := by
  unfold holds mul at *
  push_cast
  let e:= x-(a.c:ℝ)
  let f:= y-(b.c:ℝ)
  have ez : |e|≤(a.r:ℝ) := hx
  have fz : |f|≤(b.r:ℝ) := hy
  have zz : |e*f| ≤ (a.r:ℝ)*b.r := by
    rw [abs_mul];exact mul_le_mul ez fz (abs_nonneg _) ((abs_nonneg _).trans ez)
  have za : |e*(b.c:ℝ)| ≤ (a.r:ℝ)*|(b.c:ℝ)| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ez (abs_nonneg _)
  have zb : |(a.c:ℝ)*f| ≤ |(a.c:ℝ)| *b.r := by rw [abs_mul];exact mul_le_mul_of_nonneg_left fz (abs_nonneg _)
  rw [show x*y-(a.c:ℝ)*b.c=e*f+e*b.c+a.c*f by dsimp [e,f];ring]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add zz za)) zb)
theorem enlarge {a b : Ball} {x : ℝ} (ha : a.holds x) (h : a.inside b) : b.holds x := by
  have hh : |(a.c:ℝ)-(b.c:ℝ)|+(a.r:ℝ) ≤ (b.r:ℝ) := by exact_mod_cast h
  unfold holds at *
  rw [show x-(b.c:ℝ)=((a.c:ℝ)-b.c)+(x-a.c) by ring]
  exact (abs_add_le ..).trans ((add_le_add (le_refl _) ha).trans hh)
def dot5 (x y : Fin 5 → Ball) : Ball :=
  ((((x 0).mul (y 0)).add ((x 1).mul (y 1))).add (((x 2).mul (y 2)).add ((x 3).mul (y 3)) )).add ((x 4).mul (y 4))
theorem dot_ok {x y : Fin 5 → Ball} {a b : Fin 5 → ℝ}
    (ha : ∀ i, (x i).holds (a i)) (hb : ∀ i,(y i).holds (b i)) :
    (dot5 x y).holds (∑ i, a i*b i) := by
  have h i := mul_ok (ha i) (hb i)
  have hh := add_ok (add_ok (add_ok (h 0) (h 1)) (add_ok (h 2) (h 3))) (h 4)
  have eq : (∑ i, a i*b i)=(a 0*b 0+a 1*b 1+(a 2*b 2+a 3*b 3))+a 4*b 4 := by
    simp only [Fin.sum_univ_succ]; norm_num; ring
  rw [eq]; exact hh
end Ball
open Matrix
theorem nonsing5 (A B : Matrix (Fin 5) (Fin 5) ℝ)
    (h : ∀ i j, |(B*A) i j - (if i=j then (1:ℝ) else 0)| ≤ 1/10) : A.det≠0 := by
  have hs : (B*A).det≠0 := det_ne_zero_of_sum_row_lt_diag (A:=B*A) (fun i => by
    have d:=h i i
    simp only [ite_true] at d
    have d' := (abs_le.mp d).1
    have hi : (9/10:ℝ)≤‖(B*A) i i‖ := by rw [Real.norm_eq_abs]; exact (by linarith : (9/10:ℝ) ≤ (B*A) i i) |>.trans (le_abs_self _)
    have off : ∑ j ∈ Finset.univ.erase i, ‖(B*A) i j‖ ≤ ∑ _j ∈ (Finset.univ.erase i), (1/10:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have ne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simpa [Real.norm_eq_abs,ne] using h i j
    have num : (∑ _j ∈ (Finset.univ.erase i), (1/10:ℝ)) = 4/10 := by
      simp [Finset.card_erase_of_mem]
      norm_num
    rw [num] at off
    linarith)
  rw [Matrix.det_mul] at hs
  exact right_ne_zero_of_mul hs
end Perturbed.Interval
