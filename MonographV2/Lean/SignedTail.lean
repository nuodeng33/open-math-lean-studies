import Mathlib.Tactic
open scoped BigOperators
namespace ChapterSixVolume
set_option maxHeartbeats 1200000
noncomputable section

theorem abs_sum_unit_bound {ι : Type*} [Fintype ι] (a v : ι → ℝ)
    (hv : ∀ i, |v i| ≤ 1) :
    |∑ i, a i*v i| ≤ ∑ i, |a i| := by
  calc
    _ ≤ ∑ i, |a i*v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |a i| := Finset.sum_le_sum (fun i _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hv i))

theorem abs_quadratic_unit_bound {ι : Type*} [Fintype ι] (H : ι → ι → ℝ) (v : ι → ℝ)
    (hv : ∀ i, |v i| ≤ 1) :
    |∑ i, ∑ j, H i j * v i * v j| ≤ ∑ i, ∑ j, |H i j| := by
  calc
    _ ≤ ∑ i, |∑ j, H i j * v i * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |H i j| := Finset.sum_le_sum (fun i _ => by
      simp_rw [mul_assoc]
      apply abs_sum_unit_bound
      intro j
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hv j) |>.trans (hv i))

/-- One fresh remainder symbol for a product.
Every old remainder can be retained with its signed coefficient.
The new tail bound is exactly the formula used in the interval certificate. -/
theorem signed_product_tail (cx cy lx ly bx by_ Ax Ay Bx By : ℝ)
    (hlx : |lx| ≤ Ax) (hly : |ly| ≤ Ay)
    (hbx : |bx| ≤ Bx) (hby : |by_| ≤ By) :
    ∃ u : ℝ, |u| ≤ 1 ∧
    (cx+lx+bx)*(cy+ly+by_) =
      cx*cy + cx*(ly+by_) + cy*(lx+bx) + lx*ly +
        (Ax*By+Ay*Bx+Bx*By)*u := by
  let e := lx*by_ + ly*bx + bx*by_
  let r := Ax*By + Ay*Bx + Bx*By
  have hAx : 0 ≤ Ax := (abs_nonneg _).trans hlx
  have hAy : 0 ≤ Ay := (abs_nonneg _).trans hly
  have hBx : 0 ≤ Bx := (abs_nonneg _).trans hbx
  have hBy : 0 ≤ By := (abs_nonneg _).trans hby
  have hR : 0 ≤ r := by dsimp [r]; positivity
  have he : |e| ≤ r := by
    calc
      _ ≤ |lx*by_ + ly*bx| + |bx*by_| := abs_add_le _ _
      _ ≤ (|lx*by_| + |ly*bx|) + |bx*by_| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ r := by
        dsimp [r]
        simp only [abs_mul]
        exact add_le_add (add_le_add (mul_le_mul hlx hby (abs_nonneg _) hAx) (mul_le_mul hly hbx (abs_nonneg _) hAy)) (mul_le_mul hbx hby (abs_nonneg _) hBx)
  rcases hR.eq_or_lt with h0 | hp
  · have hzero : e=0 := abs_eq_zero.mp (le_antisymm (by simpa [←h0] using he) (abs_nonneg _))
    refine ⟨0,by norm_num,?_⟩
    dsimp [e] at hzero
    linear_combination hzero
  · refine ⟨e/r, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hp]
      exact (div_le_one hp).mpr he
    · have heq : r * (e/r) = e := by field_simp
      calc
        _ = cx*cy + cx*(ly+by_) + cy*(lx+bx) + lx*ly + e := by dsimp [e]; ring
        _ = _ := by
          change _ = cx*cy + cx*(ly+by_) + cy*(lx+bx) + lx*ly + r*(e/r)
          rw [heq]

structure TaylorModel (ι κ : Type*) where
  c : ℝ
  a : ι → ℝ
  H : ι → ι → ℝ
  k : κ → ℝ

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def TaylorModel.linear (x : TaylorModel ι κ) (v : ι → ℝ) : ℝ := ∑ i, x.a i*v i
def TaylorModel.quadratic (x : TaylorModel ι κ) (v : ι → ℝ) : ℝ := ∑ i, ∑ j, x.H i j*v i*v j
def TaylorModel.tails (x : TaylorModel ι κ) (u : κ → ℝ) : ℝ := ∑ j, x.k j*u j
def TaylorModel.eval (x : TaylorModel ι κ) (v : ι → ℝ) (u : κ → ℝ) : ℝ :=
  x.c + x.linear v + (x.quadratic v + x.tails u)
def TaylorModel.linearNorm (x : TaylorModel ι κ) : ℝ := ∑ i, |x.a i|
def TaylorModel.otherNorm (x : TaylorModel ι κ) : ℝ := (∑ i, ∑ j, |x.H i j|)+(∑ j,|x.k j|)

omit [Fintype κ] in
theorem TaylorModel.abs_linear (x : TaylorModel ι κ) (v : ι → ℝ)
    (hv : ∀ i, |v i| ≤ 1) : |x.linear v| ≤ x.linearNorm :=
  abs_sum_unit_bound x.a _ hv

theorem TaylorModel.abs_other (x : TaylorModel ι κ) (v : ι → ℝ) (u : κ → ℝ)
    (hv : ∀ i, |v i| ≤ 1) (hu : ∀ j, |u j| ≤ 1) :
    |x.quadratic v + x.tails u| ≤ x.otherNorm := by
  calc
    _ ≤ |x.quadratic v|+|x.tails u| := abs_add_le _ _
    _ ≤ _ := add_le_add (abs_quadratic_unit_bound x.H _ hv) (abs_sum_unit_bound x.k _ hu)

theorem TaylorModel.abs_eval (x : TaylorModel ι κ) (v : ι → ℝ) (u : κ → ℝ)
    (hv : ∀ i, |v i| ≤ 1) (hu : ∀ j, |u j| ≤ 1) :
    |x.eval v u| ≤ |x.c| + x.linearNorm + x.otherNorm := by
  calc
    _ ≤ |x.c + x.linear v| + |x.quadratic v + x.tails u| := abs_add_le _ _
    _ ≤ (|x.c| + |x.linear v|) + |x.quadratic v + x.tails u| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add le_rfl (x.abs_linear _ hv)) (x.abs_other _ _ hv hu)

def TaylorModel.mul (x y : TaylorModel ι κ) : TaylorModel ι (Option κ) :=
  ⟨x.c*y.c,
   fun i => x.c*y.a i + y.c*x.a i,
   fun i j => x.c*y.H i j + y.c*x.H i j + x.a i*y.a j,
   fun o => match o with
     | none => x.linearNorm*y.otherNorm + y.linearNorm*x.otherNorm + x.otherNorm*y.otherNorm
     | some j => x.c*y.k j + y.c*x.k j⟩

theorem TaylorModel.mul_eval (x y : TaylorModel ι κ) (v : ι → ℝ) (u : κ → ℝ)
    (hv : ∀ i, |v i| ≤ 1) (hu : ∀ j, |u j| ≤ 1) :
    ∃ u' : Option κ → ℝ, (∀ o, |u' o| ≤ 1) ∧ (∀ j, u' (some j)=u j) ∧
       (x.mul y).eval v u' = x.eval v u * y.eval v u := by
  obtain ⟨e,he,hr⟩ := signed_product_tail x.c y.c (x.linear v) (y.linear v)
    (x.quadratic v+x.tails u) (y.quadratic v+y.tails u)
    x.linearNorm y.linearNorm x.otherNorm y.otherNorm
    (x.abs_linear _ hv) (y.abs_linear _ hv) (x.abs_other _ _ hv hu) (y.abs_other _ _ hv hu)
  let u' : Option κ → ℝ := fun o => match o with | none => e | some j => u j
  refine ⟨u',fun o => ?_,fun _=>rfl,?_⟩
  · cases o with
    | none => exact he
    | some j => exact hu j
  · rw [TaylorModel.eval,TaylorModel.eval,TaylorModel.eval,hr]
    unfold TaylorModel.linear TaylorModel.quadratic TaylorModel.tails TaylorModel.mul u'
    simp only [Fintype.sum_option, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hh : (∑ i, x.a i * ∑ j, y.a j * v i * v j) =
        (∑ j, y.a j*v j) * (∑ i, x.a i*v i) := by
      rw [mul_comm,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    ring_nf
    rw [hh]

#print axioms TaylorModel.mul_eval
#print axioms TaylorModel.abs_eval
end
end ChapterSixVolume
