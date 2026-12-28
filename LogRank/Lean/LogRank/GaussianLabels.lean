module

public import LogRank.GaussianBridge

/-! Fixed label weights and powers of quadratic forms. The sign
of a diagonal error can be selected separately at each row and label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def ports (d : ℕ) (q : Y → ℝ) (v : Y → I → ℝ) : Matrix (Fin d → I) Y ℝ :=
  Matrix.of fun i y => √(q y) * ∏ k, v y (i k)

variable {q : Y → ℝ} {v : Y → I → ℝ} {d : ℕ}

omit [Fintype X] [Fintype Y] in
theorem ports_apply (hq : ∀ y, 0 ≤ q y) (v : Y → I → ℝ)
    (M : X → Matrix I I ℝ) (x : X) (y : Y) (d : ℕ) :
    testAt (ports d q v) M x y y = q y * (v y ⬝ᵥ M x *ᵥ v y)^d := by
  let f (i j : I) := v y i * (M x i j * v y j)
  have he : v y ⬝ᵥ M x *ᵥ v y = ∑ i, ∑ j, f i j := by
    simp only [dotProduct,mulVec,Finset.mul_sum,f]
  have hh : (∑ i, ∑ j, f i j)^d =
      ∑ i : Fin d → I, ∑ j : Fin d → I, ∏ k, f (i k) (j k) := by
    rw [← show (∏ _ : Fin d, ∑ i, ∑ j, f i j) = (∑ i, ∑ j, f i j)^d by simp]
    rw [Fintype.prod_sum (κ := fun _ : Fin d => I) (fun _ i => ∑ j, f i j)]
    apply sum_congr rfl
    intro i _
    exact Fintype.prod_sum (κ := fun _ : Fin d => I) fun k j => f (i k) j
  rw [he,hh,testAt,Matrix.mul_assoc,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [ports,copies,Matrix.of_apply,transpose_apply,f,Finset.prod_mul_distrib]
  linear_combination
    (∏ k, v y (i k)) * (∏ k, M x (i k) (j k)) * (∏ k, v y (j k)) * sq_sqrt (hq y)

def whichSide (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

theorem which_abs (a : ℝ) : whichSide a * a = |a| := by
  unfold whichSide
  split
  · exact (one_mul _).trans (abs_of_nonneg ‹_›).symm
  · rw [neg_one_mul,abs_of_neg (lt_of_not_ge ‹_›)]

def orient [DecidableEq I] (M : Matrix I I ℝ) :=
  diagonal (fun i => whichSide (M i i))

theorem orient_short [DecidableEq I] (M : Matrix I I ℝ) : short (orient M) := by
  intro u
  have he (i) : (orient M *ᵥ u) i = whichSide (M i i) * u i := by
    simp [orient,mulVec,dotProduct,diagonal_apply,ite_mul]
  simp only [dotProduct,he]
  apply sum_le_sum
  intro i _
  unfold whichSide
  split <;> simp

theorem orient_trace [DecidableEq I] (M : Matrix I I ℝ) :
    (orient M * M).trace = ∑ i, |M i i| := by
  simp only [Matrix.trace,orient,diag_apply,diagonal_mul,which_abs]

def powerAt (d : ℕ) (v : Y → I → ℝ) (M : X → Matrix I I ℝ) (x : X) (y : Y) :=
  (v y ⬝ᵥ M x *ᵥ v y)^d

def avg (p : X → ℝ) (q : Y → ℝ) (u : X → Y → ℝ) :=
  ∑ x, p x * ∑ y, q y * u x y

def shiftCost (p : X → ℝ) (q : Y → ℝ) (L : Matrix X X ℝ) (u : X → Y → ℝ) :=
  ∑ x, ∑ y, q y * |p x * u x y - ∑ k, (L x k)^2 * u k y|

theorem avg_price (hq : ∀ y, 0 ≤ q y) (p : X → ℝ) (v : Y → I → ℝ)
    (M : X → Matrix I I ℝ) (d : ℕ) :
    price p (testAt (ports d q v) M) = avg p q (powerAt d v M) := by
  simp only [avg,price,Matrix.trace,diag_apply,ports_apply hq,powerAt]

theorem read_shift (hq : ∀ y, 0 ≤ q y) (p : X → ℝ) (L : Matrix X X ℝ)
    (v : Y → I → ℝ) (M : X → Matrix I I ℝ) (d : ℕ) :
    ∃ D : X → Matrix Y Y ℝ, (∀ x, short (D x)) ∧
      tiltBill p L D (testAt (ports d q v) M) = shiftCost p q L (powerAt d v M) := by
  classical
  let B := testAt (ports d q v) M
  refine ⟨fun x => orient (p x • B x - transfer L B x),fun _ => orient_short _,?_⟩
  unfold B
  simp only [tiltBill,shiftCost,orient_trace,Matrix.sub_apply,transfer,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,ports_apply hq,powerAt]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have eh (t : ℝ) : q y * |t| = |q y * t| := by rw [abs_mul,abs_of_nonneg (hq y)]
  rw [eh,mul_sub,Finset.mul_sum]
  congr 2
  · ring
  apply sum_congr rfl
  intro k _
  ring

variable {F : Matrix X I ℝ} {S₀ S₁ : X → Matrix X I ℝ} {L : Matrix X X ℝ}

theorem Bridge.labels (h : Bridge p (d*delta a b) z L)
    (hb : 0 ≤ b) (hab : b < a) (hp : ∀ x, 0 ≤ p x)
    (hs : Fit z b F S₀) (ht : Fit z a F S₁) (hq : ∀ y, 0 ≤ q y) (v : Y → I → ℝ) :
    let u := powerAt d v (bill z a S₁)
    shiftCost p q L u ^ 2 ≤
      9 * (avg p q u * (avg p q (powerAt d v (bill z b S₀)) - avg p q u)) := by
  obtain ⟨D,hd,he⟩ := read_shift hq p L v (bill z a S₁) d
  have hh := h.test hb hab hp hs ht (ports d q v) D hd
  simpa only [he,avg_price hq] using hh

end LogRank.Angle
